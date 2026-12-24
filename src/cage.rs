//! OS-sandboxed caged-agent wrapper (`verso run -- <cmd...>`).
//!
//! Clones the managed repository into an isolated ephemeral workspace, executes the coding agent
//! inside an OS-enforced workspace sandbox by default (macOS Seatbelt `(deny default)` or Linux
//! `bwrap`, confining all writes strictly to the ephemeral workspace and blocking the live repo),
//! runs fail-closed multi-language zero-test probes across ALL modified languages when `--probe`
//! is enabled, and gates the resulting diff through `verso check` before transactional apply.

use crate::manifest::VersoManifest;
use crate::probe::{format_probe_report, run_c_probe, run_rust_probe, ProbeReport};
use crate::probe_py::run_python_probe;
use crate::probe_zig::run_zig_probe;
use crate::runner::{
    copy_tree, format_terminal_report, run_check_with_options, CandidateSource, CheckOutcome,
};
use crate::sandbox::run_workspace_sandboxed;
use crate::scope::{evaluate_scope, snapshot_tree};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

/// Explicit agent process isolation mode (distinguishes OS enforcement from workspace copy).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AgentIsolation {
    /// OS-enforced Seatbelt/bwrap sandbox: writes confined to ephemeral workspace, live repo blocked, network DENIED.
    OsSandboxNoNet,
    /// OS-enforced Seatbelt/bwrap sandbox: writes confined to ephemeral workspace, live repo blocked, outbound network allowed (for API-backed coding agents).
    OsSandboxWithNet,
    /// Explicit opt-in legacy mode: separate working directory only, NO OS process sandbox.
    WorkspaceCopyUnsandboxed,
}

impl AgentIsolation {
    pub fn label(&self) -> &'static str {
        match self {
            Self::OsSandboxNoNet => "os-sandbox(no-net)",
            Self::OsSandboxWithNet => "os-sandbox(with-net)",
            Self::WorkspaceCopyUnsandboxed => "workspace-copy(UNSANDBOXED)",
        }
    }
}

/// Explicit per-language probe verdict — never collapses errors or unsupported inputs into PASS.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProbeStatus {
    Pass,
    Fault,
    Error,
    Unsupported,
}

impl ProbeStatus {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::Pass => "PASS",
            Self::Fault => "FAULT",
            Self::Error => "ERROR",
            Self::Unsupported => "UNSUPPORTED",
        }
    }
}

#[derive(Debug, Clone)]
pub struct ProbeStageEntry {
    pub language: String,
    pub files: Vec<String>,
    pub status: ProbeStatus,
    pub report: Option<ProbeReport>,
    pub detail: String,
}

pub(crate) fn is_c_source_rel(rel: &str) -> bool {
    rel.ends_with(".c")
        || rel.ends_with(".cpp")
        || rel.ends_with(".cc")
        || rel.ends_with(".cxx")
}

pub(crate) fn is_c_header_rel(rel: &str) -> bool {
    rel.ends_with(".h")
        || rel.ends_with(".hpp")
        || rel.ends_with(".hh")
        || rel.ends_with(".hxx")
}

/// Given modified C/C++ header paths, find non-test `.c`/`.cpp`/`.cc`/`.cxx` translation units
/// under `root` that `#include` any of those headers (falling back to all non-test C/C++ files).
pub(crate) fn find_c_units_for_headers(
    root: &Path,
    all_rels: &BTreeMap<String, String>,
    changed_headers: &[String],
) -> Vec<String> {
    if changed_headers.is_empty() {
        return Vec::new();
    }
    let needles: Vec<String> = changed_headers
        .iter()
        .flat_map(|h| {
            let mut v = vec![h.clone()];
            if let Some(base) = Path::new(h).file_name().map(|n| n.to_string_lossy().into_owned()) {
                if !v.contains(&base) {
                    v.push(base);
                }
            }
            v
        })
        .collect();

    let mut all_units = Vec::new();
    let mut matched = Vec::new();
    for rel in all_rels.keys() {
        if rel.starts_with("tests/") || rel.contains("/tests/") || !is_c_source_rel(rel) {
            continue;
        }
        all_units.push(rel.clone());
        if let Ok(src) = fs::read_to_string(root.join(rel)) {
            let hits = src.lines().any(|line| {
                let t = line.trim_start();
                t.starts_with("#include") && needles.iter().any(|n| t.contains(n.as_str()))
            });
            if hits {
                matched.push(rel.clone());
            }
        }
    }
    if matched.is_empty() {
        all_units
    } else {
        matched
    }
}

#[derive(Debug)]
pub struct CageOutcome {
    pub agent_isolation: AgentIsolation,
    pub agent_exit_code: i32,
    pub agent_duration_ms: u64,
    pub agent_stderr_tail: String,
    pub check: CheckOutcome,
    pub probe_entries: Vec<ProbeStageEntry>,
    pub probe_ok: bool,
    pub accepted: bool,
    pub applied: bool,
}

impl CageOutcome {
    pub fn all_probe_reports(&self) -> Vec<&ProbeReport> {
        self.probe_entries
            .iter()
            .filter_map(|e| e.report.as_ref())
            .collect()
    }
}

fn classify_probe_result(
    lang: &str,
    files: Vec<String>,
    res: Result<ProbeReport, String>,
) -> ProbeStageEntry {
    match res {
        Ok(pr) => {
            if pr.passed {
                ProbeStageEntry {
                    language: lang.into(),
                    files,
                    status: ProbeStatus::Pass,
                    detail: format!(
                        "{} function(s) CLEAN ({} inputs)",
                        pr.functions.len(),
                        pr.total_inputs
                    ),
                    report: Some(pr),
                }
            } else {
                ProbeStageEntry {
                    language: lang.into(),
                    files,
                    status: ProbeStatus::Fault,
                    detail: format!("{} fault(s) detected", pr.findings.len()),
                    report: Some(pr),
                }
            }
        }
        Err(e) => {
            let is_unsupported = e.contains("no probeable");
            ProbeStageEntry {
                language: lang.into(),
                files,
                status: if is_unsupported {
                    ProbeStatus::Unsupported
                } else {
                    ProbeStatus::Error
                },
                report: None,
                detail: e,
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub fn run_caged_agent(
    repo_root: &Path,
    manifest_path: &Path,
    agent_cmd: &[String],
    enable_probe: bool,
    probe_strict: bool,
    isolation: AgentIsolation,
    agent_extra_reads: &[PathBuf],
    agent_pass_env: &[String],
    apply: bool,
    shared_target_dir: Option<&Path>,
    sign_key: Option<&[u8]>,
) -> Result<CageOutcome, String> {
    if agent_cmd.is_empty() {
        return Err("verso run requires a command after `--`".into());
    }
    let real_repo = fs::canonicalize(repo_root)
        .map_err(|e| format!("invalid repo path {}: {e}", repo_root.display()))?;
    let (manifest, _) = VersoManifest::load(manifest_path)?;
    let ignore_set: BTreeSet<&str> = manifest.ignore_dirs.iter().map(|s| s.as_str()).collect();

    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let cage_root = std::env::temp_dir().join(format!("verso-cage-{}-{nonce}", std::process::id()));
    let cage_ws = cage_root.join("workspace");
    let agent_tmp = cage_root.join("tmp");
    fs::create_dir_all(&cage_ws).map_err(|e| format!("failed to create cage workspace: {e}"))?;
    fs::create_dir_all(&agent_tmp).map_err(|e| format!("failed to create agent tmp: {e}"))?;

    let result = (|| -> Result<CageOutcome, String> {
        copy_tree(&real_repo, &cage_ws, &ignore_set)?;

        let mut agent_env = BTreeMap::new();
        for var in agent_pass_env {
            if let Ok(val) = std::env::var(var) {
                agent_env.insert(var.clone(), val);
            }
        }
        agent_env.insert("VERSO_CAGED".into(), "1".into());
        agent_env.insert(
            "VERSO_WORKSPACE".into(),
            cage_ws.to_string_lossy().into_owned(),
        );
        agent_env.insert("VERSO_ISOLATION".into(), isolation.label().into());

        let (agent_exit_code, agent_duration_ms, agent_stderr_tail) = match isolation {
            AgentIsolation::OsSandboxNoNet | AgentIsolation::OsSandboxWithNet => {
                let allow_net = matches!(isolation, AgentIsolation::OsSandboxWithNet);
                let exec = run_workspace_sandboxed(
                    agent_cmd,
                    &cage_ws,
                    &[cage_ws.clone(), agent_tmp.clone()],
                    agent_extra_reads,
                    std::slice::from_ref(&real_repo),
                    &agent_env,
                    allow_net,
                    300,
                )?;
                let err_tail = String::from_utf8_lossy(&exec.stderr)
                    .trim()
                    .chars()
                    .take(400)
                    .collect();
                (exec.exit_code, exec.duration_ms, err_tail)
            }
            AgentIsolation::WorkspaceCopyUnsandboxed => {
                let t0 = Instant::now();
                let mut c = Command::new(&agent_cmd[0]);
                c.args(&agent_cmd[1..]).current_dir(&cage_ws);
                for (k, v) in &agent_env {
                    c.env(k, v);
                }
                let out = c.output().map_err(|e| {
                    format!("failed to spawn agent command '{}': {e}", agent_cmd[0])
                })?;
                let err_tail = String::from_utf8_lossy(&out.stderr)
                    .trim()
                    .chars()
                    .take(400)
                    .collect();
                (
                    out.status.code().unwrap_or(-1),
                    t0.elapsed().as_millis() as u64,
                    err_tail,
                )
            }
        };

        // Enforce host-owned scope & symlink policy BEFORE compiling or probing untrusted agent edits!
        let pre_scope = evaluate_scope(&manifest, &real_repo, &cage_ws)?;
        let scope_clean = pre_scope.violations.is_empty();

        // Fail-closed multi-language probing across ALL modified languages (including header-only edits!)
        let mut probe_entries: Vec<ProbeStageEntry> = Vec::new();
        if enable_probe && scope_clean {
            let base_snap = snapshot_tree(&real_repo, &manifest.ignore_dirs)?;
            let cand_snap = snapshot_tree(&cage_ws, &manifest.ignore_dirs)?;
            let mut changed_c: Vec<(String, PathBuf)> = Vec::new();
            let mut changed_c_set: BTreeSet<String> = BTreeSet::new();
            let mut changed_headers: Vec<String> = Vec::new();
            let mut changed_rs: Vec<(String, PathBuf)> = Vec::new();
            let mut changed_py: Vec<(String, PathBuf)> = Vec::new();
            let mut changed_zig: Vec<(String, PathBuf)> = Vec::new();
            for (rel, chash) in &cand_snap {
                let is_diff = match base_snap.get(rel) {
                    Some(bhash) => bhash != chash,
                    None => true,
                };
                if !is_diff || rel.starts_with("tests/") || rel.contains("/tests/") {
                    continue;
                }
                if is_c_source_rel(rel) {
                    if changed_c_set.insert(rel.clone()) {
                        changed_c.push((rel.clone(), cage_ws.join(rel)));
                    }
                } else if is_c_header_rel(rel) {
                    changed_headers.push(rel.clone());
                } else if rel.ends_with(".rs") {
                    changed_rs.push((rel.clone(), PathBuf::from(rel)));
                } else if rel.ends_with(".py") {
                    changed_py.push((rel.clone(), cage_ws.join(rel)));
                } else if rel.ends_with(".zig") {
                    changed_zig.push((rel.clone(), cage_ws.join(rel)));
                }
            }
            if !changed_headers.is_empty() {
                for unit in find_c_units_for_headers(&cage_ws, &cand_snap, &changed_headers) {
                    if changed_c_set.insert(unit.clone()) {
                        changed_c.push((unit.clone(), cage_ws.join(&unit)));
                    }
                }
            }

            if !changed_c.is_empty() {
                let mut incs = Vec::new();
                for sub in ["src", "include", "."] {
                    let p = cage_ws.join(sub);
                    if p.is_dir() {
                        incs.push(p);
                    }
                }
                for (_, p) in &changed_c {
                    if let Some(par) = p.parent() {
                        if par.is_dir() && !incs.contains(&par.to_path_buf()) {
                            incs.push(par.to_path_buf());
                        }
                    }
                }
                let rels: Vec<String> = changed_c.iter().map(|(r, _)| r.clone()).collect();
                let paths: Vec<PathBuf> = changed_c.iter().map(|(_, p)| p.clone()).collect();
                probe_entries.push(classify_probe_result("c", rels, run_c_probe(&paths, &incs, None)));
            }
            if !changed_rs.is_empty() {
                let rels: Vec<String> = changed_rs.iter().map(|(r, _)| r.clone()).collect();
                if cage_ws.join("Cargo.toml").is_file() {
                    let paths: Vec<PathBuf> = changed_rs.iter().map(|(_, p)| p.clone()).collect();
                    probe_entries.push(classify_probe_result(
                        "rust",
                        rels,
                        run_rust_probe(&cage_ws, &paths, shared_target_dir),
                    ));
                } else {
                    probe_entries.push(ProbeStageEntry {
                        language: "rust".into(),
                        files: rels,
                        status: ProbeStatus::Error,
                        report: None,
                        detail: "modified .rs files without Cargo.toml".into(),
                    });
                }
            }
            if !changed_py.is_empty() {
                let rels: Vec<String> = changed_py.iter().map(|(r, _)| r.clone()).collect();
                let paths: Vec<PathBuf> = changed_py.iter().map(|(_, p)| p.clone()).collect();
                probe_entries.push(classify_probe_result(
                    "python",
                    rels,
                    run_python_probe(&paths, None),
                ));
            }
            if !changed_zig.is_empty() {
                let rels: Vec<String> = changed_zig.iter().map(|(r, _)| r.clone()).collect();
                let paths: Vec<PathBuf> = changed_zig.iter().map(|(_, p)| p.clone()).collect();
                probe_entries.push(classify_probe_result(
                    "zig",
                    rels,
                    run_zig_probe(&paths, None),
                ));
            }

            if probe_entries.is_empty() {
                probe_entries.push(ProbeStageEntry {
                    language: "none".into(),
                    files: Vec::new(),
                    status: ProbeStatus::Unsupported,
                    report: None,
                    detail: "no modified C/C++/Rust/Python/Zig source files to probe".into(),
                });
            }
        }

        // Fail closed: ANY Fault or Error rejects. In strict mode, Unsupported also rejects.
        let mut probe_reject_reasons: Vec<String> = Vec::new();
        if enable_probe {
            for e in &probe_entries {
                if matches!(e.status, ProbeStatus::Fault | ProbeStatus::Error)
                    || (probe_strict && e.status == ProbeStatus::Unsupported)
                {
                    probe_reject_reasons.push(format!(
                        "PROBE_{}:{}:{}",
                        e.status.as_str(),
                        e.language,
                        e.detail
                    ));
                }
            }
        }
        let probe_ok = probe_reject_reasons.is_empty();

        let allow_apply_now = apply && probe_ok;

        let check = run_check_with_options(
            &real_repo,
            manifest_path,
            &CandidateSource::CandidateDir(cage_ws.clone()),
            allow_apply_now,
            shared_target_dir,
            sign_key,
            &probe_reject_reasons,
        )?;

        let accepted = check.accepted && probe_ok;
        let applied = check.applied;

        Ok(CageOutcome {
            agent_isolation: isolation,
            agent_exit_code,
            agent_duration_ms,
            agent_stderr_tail,
            check,
            probe_entries,
            probe_ok,
            accepted,
            applied,
        })
    })();

    let _ = fs::remove_dir_all(&cage_root);
    result
}

pub fn format_cage_report(out: &CageOutcome) -> String {
    let mut s = String::new();
    s.push_str(&format!(
        "VERSO CAGE · isolation={} | agent_exit={} | agent_time={}ms\n",
        out.agent_isolation.label(),
        out.agent_exit_code,
        out.agent_duration_ms
    ));
    if !out.agent_stderr_tail.is_empty() {
        s.push_str(&format!("  agent_stderr: {}\n", out.agent_stderr_tail));
    }
    s.push_str(&format_terminal_report(&out.check));
    if !out.probe_entries.is_empty() {
        s.push_str(&format!(
            "\nVERSO CAGE PROBE MATRIX (fail-closed, probe_ok={}):\n",
            out.probe_ok
        ));
        for e in &out.probe_entries {
            s.push_str(&format!(
                "  - [{}] {} ({}) :: {}\n",
                e.status.as_str(),
                e.language,
                if e.files.is_empty() {
                    "-".into()
                } else {
                    e.files.join(", ")
                },
                e.detail
            ));
            if let Some(ref pr) = e.report {
                s.push_str(&format_probe_report(pr));
            }
        }
    }
    if out.check.accepted && !out.accepted {
        s.push_str("CAGE OVERRIDE: REJECT (manifest profiles passed, but fail-closed probe stage did not pass; repo NOT mutated)\n");
    }
    s
}
