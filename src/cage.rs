//! Transparent caged-agent wrapper (`verso run -- <cmd...>`).
//!
//! Clones the managed repository into an isolated ephemeral workspace, executes ANY coding agent
//! or script inside that cage (so the real repository is never touched during generation), then
//! gates the resulting diff through `verso check` (plus optional zero-test `verso probe` on every
//! modified C/Rust file) before atomically applying accepted changes to the real repository.

use crate::manifest::VersoManifest;
use crate::probe::{format_probe_report, run_c_probe, run_rust_probe, ProbeReport};
use crate::probe_py::run_python_probe;
use crate::probe_zig::run_zig_probe;
use crate::runner::{copy_tree, format_terminal_report, run_check, CandidateSource, CheckOutcome};
use crate::scope::snapshot_tree;
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

#[derive(Debug)]
pub struct CageOutcome {
    pub agent_exit_code: i32,
    pub agent_duration_ms: u64,
    pub check: CheckOutcome,
    pub probe: Option<ProbeReport>,
    pub accepted: bool,
    pub applied: bool,
}

pub fn run_caged_agent(
    repo_root: &Path,
    manifest_path: &Path,
    agent_cmd: &[String],
    enable_probe: bool,
    apply: bool,
    shared_target_dir: Option<&Path>,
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
    fs::create_dir_all(&cage_ws).map_err(|e| format!("failed to create cage workspace: {e}"))?;

    let result = (|| -> Result<CageOutcome, String> {
        copy_tree(&real_repo, &cage_ws, &ignore_set)?;

        let t0 = Instant::now();
        let status = Command::new(&agent_cmd[0])
            .args(&agent_cmd[1..])
            .current_dir(&cage_ws)
            .env("VERSO_CAGED", "1")
            .env("VERSO_WORKSPACE", cage_ws.to_string_lossy().as_ref())
            .status()
            .map_err(|e| format!("failed to spawn agent command '{}': {e}", agent_cmd[0]))?;
        let agent_duration_ms = t0.elapsed().as_millis() as u64;
        let agent_exit_code = status.code().unwrap_or(-1);

        // Optional zero-test probe on changed C/Rust files inside the cage BEFORE deciding to apply!
        let mut probe_report: Option<ProbeReport> = None;
        if enable_probe {
            let base_snap = snapshot_tree(&real_repo, &manifest.ignore_dirs)?;
            let cand_snap = snapshot_tree(&cage_ws, &manifest.ignore_dirs)?;
            let mut changed_c: Vec<PathBuf> = Vec::new();
            let mut changed_rs: Vec<PathBuf> = Vec::new();
            let mut changed_py: Vec<PathBuf> = Vec::new();
            let mut changed_zig: Vec<PathBuf> = Vec::new();
            for (rel, chash) in &cand_snap {
                let is_diff = match base_snap.get(rel) {
                    Some(bhash) => bhash != chash,
                    None => true,
                };
                if !is_diff || rel.starts_with("tests/") || rel.contains("/tests/") {
                    continue;
                }
                if rel.ends_with(".c") || rel.ends_with(".cpp") || rel.ends_with(".cc") {
                    changed_c.push(cage_ws.join(rel));
                } else if rel.ends_with(".rs") {
                    changed_rs.push(PathBuf::from(rel));
                } else if rel.ends_with(".py") {
                    changed_py.push(cage_ws.join(rel));
                } else if rel.ends_with(".zig") {
                    changed_zig.push(cage_ws.join(rel));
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
                if let Ok(pr) = run_c_probe(&changed_c, &incs, None) {
                    probe_report = Some(pr);
                }
            } else if !changed_rs.is_empty() && cage_ws.join("Cargo.toml").is_file() {
                if let Ok(pr) = run_rust_probe(&cage_ws, &changed_rs, shared_target_dir) {
                    probe_report = Some(pr);
                }
            } else if !changed_py.is_empty() {
                if let Ok(pr) = run_python_probe(&changed_py, None) {
                    probe_report = Some(pr);
                }
            } else if !changed_zig.is_empty() {
                if let Ok(pr) = run_zig_probe(&changed_zig, None) {
                    probe_report = Some(pr);
                }
            }
        }

        let probe_ok = probe_report.as_ref().map(|p| p.passed).unwrap_or(true);
        let allow_apply_now = apply && probe_ok;

        let check = run_check(
            &real_repo,
            manifest_path,
            &CandidateSource::CandidateDir(cage_ws.clone()),
            allow_apply_now,
            shared_target_dir,
        )?;

        let accepted = check.accepted && probe_ok;
        let applied = check.applied;

        Ok(CageOutcome {
            agent_exit_code,
            agent_duration_ms,
            check,
            probe: probe_report,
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
        "VERSO CAGE · agent_exit={} | agent_time={}ms\n",
        out.agent_exit_code, out.agent_duration_ms
    ));
    s.push_str(&format_terminal_report(&out.check));
    if let Some(ref p) = out.probe {
        s.push('\n');
        s.push_str(&format_probe_report(p));
    }
    if out.check.accepted && !out.accepted {
        s.push_str("CAGE OVERRIDE: REJECT (manifest profiles passed, but zero-test probe detected a fault; repo NOT mutated)\n");
    }
    s
}
