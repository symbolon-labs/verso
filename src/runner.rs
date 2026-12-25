//! Staged patch verification pipeline, Rust/C sandboxed execution, receipts, and terminal matrix.

use crate::git::{extract_head_tree, extract_staged_tree};
use crate::json::Json;
use crate::manifest::{BuildProfile, VersoManifest};
use crate::sandbox::{run_command, run_workspace_sandboxed, verify_canary, CanaryResult};
use crate::scope::{evaluate_scope, normalize_rel, snapshot_tree, tree_digest, ScopeReport};
use crate::sha256::{ct_eq, hash_bytes, hash_file, hmac_sha256_hex, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

static TX_SEQ: AtomicU64 = AtomicU64::new(1);

/// Load optional HMAC-SHA256 signing key from `--sign-key <path>` or `VERSO_SIGN_KEY` env var.
pub fn load_sign_key(key_path: Option<&Path>) -> Result<Option<Vec<u8>>, String> {
    if let Some(p) = key_path {
        let raw = fs::read(p)
            .map_err(|e| format!("failed to read signing key {}: {e}", p.display()))?;
        let trimmed = trim_trailing_newlines(&raw);
        if trimmed.is_empty() {
            return Err(format!("signing key file {} is empty", p.display()));
        }
        return Ok(Some(trimmed.to_vec()));
    }
    if let Ok(env_k) = std::env::var("VERSO_SIGN_KEY") {
        let trimmed = env_k.trim_end_matches(&['\r', '\n'][..]);
        if !trimmed.is_empty() {
            return Ok(Some(trimmed.as_bytes().to_vec()));
        }
    }
    Ok(None)
}

fn trim_trailing_newlines(mut b: &[u8]) -> &[u8] {
    while let Some(&last) = b.last() {
        if last == b'\n' || last == b'\r' {
            b = &b[..b.len() - 1];
        } else {
            break;
        }
    }
    b
}

#[derive(Debug, Clone)]
pub enum CandidateSource {
    /// Directory of relative file paths to overlay onto a staged copy of the base repo.
    Overlay(PathBuf),
    /// Unified diff patch file applied with `patch -p1 --batch` onto a staged copy.
    UnifiedDiff(PathBuf),
    /// Complete candidate repository tree to compare against base repo.
    CandidateDir(PathBuf),
    /// Compare git `HEAD` against the current dirty working tree of `--repo`.
    GitWorktree,
    /// Compare git `HEAD` against the staged git index of `--repo` (for pre-commit hooks).
    GitStaged,
}

#[derive(Debug, Clone)]
pub struct ProfileOutcome {
    pub name: String,
    pub sandbox: bool,
    pub build_sandboxed: bool,
    pub sandboxed_binaries: usize,
    pub differential_group: Option<String>,
    pub build_exit: Option<i32>,
    pub run_exit: Option<i32>,
    pub timed_out: bool,
    pub duration_ms: u64,
    pub stdout_sha256: String,
    pub stderr_tail: String,
    pub passed: bool,
}

#[derive(Debug, Clone)]
pub struct DiffGroupOutcome {
    pub group: String,
    pub profiles: Vec<String>,
    pub matched: bool,
    pub stdout_hashes: BTreeMap<String, String>,
}

#[derive(Debug, Clone)]
pub struct CheckOutcome {
    pub project: String,
    pub accepted: bool,
    pub reasons: Vec<String>,
    pub scope_violations: Vec<String>,
    pub changed_files: Vec<String>,
    pub canary: Option<CanaryResult>,
    pub profiles: Vec<ProfileOutcome>,
    pub diffs: Vec<DiffGroupOutcome>,
    pub receipt_json: Json,
    pub receipt_sha256: String,
    pub applied: bool,
}

fn utc_epoch_string() -> String {
    let secs = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0);
    format!("{secs}")
}

/// Copy directory tree using fresh writes (never preserving stale source mtimes that confuse Cargo).
pub(crate) fn copy_tree(src: &Path, dst: &Path, ignore_dirs: &BTreeSet<&str>) -> Result<(), String> {
    fs::create_dir_all(dst)
        .map_err(|e| format!("failed to create staging dir {}: {e}", dst.display()))?;
    for entry in fs::read_dir(src).map_err(|e| format!("read_dir {}: {e}", src.display()))? {
        let entry = entry.map_err(|e| format!("dir entry error: {e}"))?;
        let sp = entry.path();
        let name = entry.file_name();
        let name_s = name.to_string_lossy();
        let meta = fs::symlink_metadata(&sp).map_err(|e| format!("meta {}: {e}", sp.display()))?;
        if meta.file_type().is_symlink() {
            return Err(format!("refusing symlink in repo: {}", sp.display()));
        }
        let dp = dst.join(&name);
        if meta.is_dir() {
            if ignore_dirs.contains(name_s.as_ref()) {
                continue;
            }
            copy_tree(&sp, &dp, ignore_dirs)?;
        } else if meta.is_file() {
            let bytes = fs::read(&sp).map_err(|e| format!("read {}: {e}", sp.display()))?;
            fs::write(&dp, &bytes).map_err(|e| format!("write {}: {e}", dp.display()))?;
        }
    }
    Ok(())
}

pub(crate) fn apply_overlay(overlay: &Path, dst: &Path) -> Result<(), String> {
    fn rec(root: &Path, cur: &Path, dst: &Path) -> Result<(), String> {
        for entry in fs::read_dir(cur).map_err(|e| format!("overlay read_dir: {e}"))? {
            let entry = entry.map_err(|e| format!("overlay entry: {e}"))?;
            let sp = entry.path();
            let meta = fs::symlink_metadata(&sp).map_err(|e| format!("overlay meta: {e}"))?;
            if meta.file_type().is_symlink() {
                return Err(format!("symlink rejected in overlay: {}", sp.display()));
            }
            if meta.is_dir() {
                rec(root, &sp, dst)?;
            } else if meta.is_file() {
                let rel = sp.strip_prefix(root).map_err(|e| e.to_string())?;
                let norm = normalize_rel(rel)?;
                let target = dst.join(&norm);
                if let Some(parent) = target.parent() {
                    fs::create_dir_all(parent).map_err(|e| e.to_string())?;
                }
                let bytes = fs::read(&sp).map_err(|e| format!("overlay read {norm}: {e}"))?;
                fs::write(&target, &bytes).map_err(|e| format!("overlay write {norm}: {e}"))?;
            }
        }
        Ok(())
    }
    rec(overlay, overlay, dst)
}

fn validate_patch_header_path(raw: &str, strip_p1: bool) -> Result<(), String> {
    let trimmed = raw
        .split('\t')
        .next()
        .unwrap_or(raw)
        .trim()
        .trim_matches('"');
    if trimmed == "/dev/null" {
        return Ok(());
    }
    if trimmed.is_empty() || trimmed.starts_with('/') || trimmed.starts_with('\\') || trimmed.starts_with('~') {
        return Err(format!("unsafe path in unified diff header: '{trimmed}'"));
    }
    let stripped = if strip_p1 {
        trimmed
            .split_once('/')
            .map(|(_, rest)| rest)
            .unwrap_or(trimmed)
    } else {
        trimmed
    };
    if stripped.starts_with('/') || stripped.starts_with('\\') {
        return Err(format!("unsafe stripped path in unified diff header: '{trimmed}'"));
    }
    normalize_rel(Path::new(stripped))
        .map(|_| ())
        .map_err(|_| format!("path traversal rejected in unified diff: '{trimmed}'"))
}

fn validate_unified_diff(patch_bytes: &[u8]) -> Result<(), String> {
    if patch_bytes.contains(&0) {
        return Err("binary NUL byte rejected in unified diff".into());
    }
    let text = std::str::from_utf8(patch_bytes)
        .map_err(|_| "non-UTF8 unified diff rejected".to_string())?;
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("--- ") {
            validate_patch_header_path(rest, true)?;
        } else if let Some(rest) = line.strip_prefix("+++ ") {
            validate_patch_header_path(rest, true)?;
        } else if let Some(rest) = line.strip_prefix("rename from ") {
            validate_patch_header_path(rest, false)?;
        } else if let Some(rest) = line.strip_prefix("rename to ") {
            validate_patch_header_path(rest, false)?;
        } else if let Some(rest) = line.strip_prefix("copy from ") {
            validate_patch_header_path(rest, false)?;
        } else if let Some(rest) = line.strip_prefix("copy to ") {
            validate_patch_header_path(rest, false)?;
        } else if line.starts_with("new file mode 120")
            || line.starts_with("new mode 120")
            || line.starts_with("old mode 120")
        {
            return Err("symlink mode (120000) rejected in unified diff".into());
        }
    }
    Ok(())
}

pub(crate) fn apply_unified_diff(patch_path: &Path, stage_repo: &Path) -> Result<(), String> {
    let patch_bytes = fs::read(patch_path)
        .map_err(|e| format!("failed to read patch {}: {e}", patch_path.display()))?;
    validate_unified_diff(&patch_bytes)?;

    let stage_parent = stage_repo.parent().unwrap_or(stage_repo);
    let patch_tmp = stage_parent.join("patch-tmp");
    let _ = fs::create_dir_all(&patch_tmp);
    let staged_patch = patch_tmp.join("candidate.patch");
    fs::write(&staged_patch, &patch_bytes)
        .map_err(|e| format!("failed to stage patch: {e}"))?;

    let patch_bin = if Path::new("/usr/bin/patch").is_file() {
        "/usr/bin/patch"
    } else {
        "patch"
    };
    let cmd = vec![
        patch_bin.to_string(),
        "-p1".into(),
        "--batch".into(),
        "--forward".into(),
        "--no-backup-if-mismatch".into(),
        "-r".into(),
        "/dev/null".into(),
        "-i".into(),
        staged_patch.to_string_lossy().into_owned(),
    ];
    let out = run_workspace_sandboxed(
        &cmd,
        stage_repo,
        &[stage_repo.to_path_buf(), patch_tmp.clone()],
        &[],
        &[],
        &BTreeMap::new(),
        false,
        15,
    )?;
    let _ = fs::remove_file(&staged_patch);
    if out.exit_code != 0 || out.timed_out {
        let err_s = truncate_tail(&out.stderr, 400);
        let out_s = truncate_tail(&out.stdout, 400);
        return Err(format!("patch application failed: {out_s} {err_s}"));
    }
    Ok(())
}

fn truncate_tail(bytes: &[u8], max_chars: usize) -> String {
    let s = String::from_utf8_lossy(bytes);
    let trimmed = s.trim();
    if trimmed.len() <= max_chars {
        trimmed.to_string()
    } else {
        let mut idx = trimmed.len().saturating_sub(max_chars);
        while !trimmed.is_char_boundary(idx) && idx < trimmed.len() {
            idx += 1;
        }
        format!("...{}", &trimmed[idx..])
    }
}

fn is_cargo_sandboxed_test(manifest: &VersoManifest, prof: &BuildProfile) -> bool {
    manifest.kind == "rust"
        && prof.sandbox
        && prof.run_cmd.is_empty()
        && prof.build_cmd.len() >= 2
        && prof.build_cmd[0] == "cargo"
        && prof.build_cmd[1] == "test"
}

/// Build Rust test binaries via `cargo test --no-run --message-format=json`, then execute
/// every compiled test executable inside the OS deny-default sandbox!
fn run_cargo_sandboxed_profile(
    prof: &BuildProfile,
    stage_repo: &Path,
    real_repo: &Path,
    build_tmp: &Path,
    env_map: &BTreeMap<String, String>,
    reasons: &mut Vec<String>,
) -> Result<ProfileOutcome, String> {
    // Split `cargo test <cargo_args> [-- <test_args>]`
    let tail = &prof.build_cmd[2..];
    let sep_pos = tail.iter().position(|a| a == "--");
    let (cargo_args, raw_test_args) = match sep_pos {
        Some(idx) => (&tail[..idx], &tail[idx + 1..]),
        None => (tail, &[][..]),
    };

    // Separate positional test filter (e.g. `cargo test kv_cache`) from flags!
    let mut build_cmd = vec![
        "cargo".to_string(),
        "test".to_string(),
        "--no-run".to_string(),
        "--message-format=json".to_string(),
    ];
    let mut test_filters: Vec<String> = Vec::new();
    let mut i = 0;
    while i < cargo_args.len() {
        let a = &cargo_args[i];
        if a == "--no-run" || a.starts_with("--message-format") {
            i += 1;
            continue;
        }
        if a == "--no-fail-fast" {
            // `--no-fail-fast` is a cargo runner flag, not accepted with `--no-run` on some versions; safe to omit.
            i += 1;
            continue;
        }
        if matches!(
            a.as_str(),
            "--test" | "--bin" | "--example" | "-p" | "--package" | "--features" | "--target" | "--manifest-path" | "--profile"
        ) {
            build_cmd.push(a.clone());
            if i + 1 < cargo_args.len() {
                build_cmd.push(cargo_args[i + 1].clone());
                i += 2;
                continue;
            }
        }
        if a.starts_with('-') {
            build_cmd.push(a.clone());
        } else {
            test_filters.push(a.clone());
        }
        i += 1;
    }

    // Sandbox build-time execution (`cargo test --no-run`) inside OS Seatbelt / bwrap so
    // untrusted build.rs scripts and proc-macros cannot write to host/live repo or open network.
    let mut build_writable = vec![stage_repo.to_path_buf(), build_tmp.to_path_buf()];
    if let Some(td_str) = env_map.get("CARGO_TARGET_DIR") {
        build_writable.push(PathBuf::from(td_str));
    }
    let bres = run_workspace_sandboxed(
        &build_cmd,
        stage_repo,
        &build_writable,
        &[],
        &[real_repo.to_path_buf()],
        env_map,
        false,
        prof.timeout_secs,
    )?;
    let mut total_ms = bres.duration_ms;
    let mut timed_out = bres.timed_out;

    if bres.exit_code != 0 || bres.timed_out {
        reasons.push(format!(
            "PROFILE_BUILD_FAILED:{}:exit={}",
            prof.name, bres.exit_code
        ));
        return Ok(ProfileOutcome {
            name: prof.name.clone(),
            sandbox: true,
            build_sandboxed: true,
            sandboxed_binaries: 0,
            differential_group: prof.differential_group.clone(),
            build_exit: Some(bres.exit_code),
            run_exit: None,
            timed_out,
            duration_ms: total_ms,
            stdout_sha256: hash_bytes(&[]),
            stderr_tail: truncate_tail(&bres.stderr, 480),
            passed: false,
        });
    }

    // Parse compiler-artifact executables emitted by cargo --message-format=json.
    let mut executables: Vec<String> = Vec::new();
    let stdout_str = String::from_utf8_lossy(&bres.stdout);
    for line in stdout_str.lines() {
        let trimmed = line.trim();
        if !trimmed.starts_with('{') {
            continue;
        }
        if let Ok(val) = crate::json::parse(trimmed) {
            if val.get("reason").and_then(|v| v.as_str()) == Some("compiler-artifact") {
                if let Some(exe) = val.get("executable").and_then(|v| v.as_str()) {
                    let is_test = val
                        .get("profile")
                        .and_then(|p| p.get("test"))
                        .and_then(|t| t.as_bool())
                        .unwrap_or(false);
                    if is_test && !executables.contains(&exe.to_string()) {
                        executables.push(exe.to_string());
                    }
                }
            }
        }
    }

    if executables.is_empty() {
        reasons.push(format!("PROFILE_NO_TEST_BINARIES:{}", prof.name));
        return Ok(ProfileOutcome {
            name: prof.name.clone(),
            sandbox: true,
            build_sandboxed: true,
            sandboxed_binaries: 0,
            differential_group: prof.differential_group.clone(),
            build_exit: Some(0),
            run_exit: Some(1),
            timed_out: false,
            duration_ms: total_ms,
            stdout_sha256: hash_bytes(&[]),
            stderr_tail: "cargo --no-run produced no test executables".into(),
            passed: false,
        });
    }

    let mut combined_hasher = Sha256::new();
    let mut last_stderr = Vec::new();
    let mut worst_exit = 0i32;

    for exe in &executables {
        let mut rcmd = vec![exe.clone()];
        for flt in &test_filters {
            rcmd.push(flt.clone());
        }
        for arg in raw_test_args {
            rcmd.push(arg.clone());
        }
        if !rcmd.iter().any(|a| a.starts_with("--test-threads")) {
            rcmd.push("--test-threads=1".into());
        }
        let rres = run_command(
            &rcmd,
            stage_repo,
            env_map,
            true,
            &prof.sandbox_read_dirs,
            prof.timeout_secs,
        )?;
        total_ms += rres.duration_ms;
        timed_out |= rres.timed_out;
        combined_hasher.update(&rres.stdout);
        if rres.exit_code != 0 || rres.timed_out {
            worst_exit = rres.exit_code;
            last_stderr = if !rres.stderr.is_empty() {
                rres.stderr
            } else {
                rres.stdout
            };
            break;
        }
    }

    let passed = worst_exit == 0 && !timed_out;
    if !passed {
        let tag = if timed_out {
            "PROFILE_TIMEOUT"
        } else {
            "PROFILE_RUN_FAILED"
        };
        reasons.push(format!("{tag}:{}:exit={worst_exit}", prof.name));
    }

    Ok(ProfileOutcome {
        name: prof.name.clone(),
        sandbox: true,
        build_sandboxed: true,
        sandboxed_binaries: executables.len(),
        differential_group: prof.differential_group.clone(),
        build_exit: Some(0),
        run_exit: Some(worst_exit),
        timed_out,
        duration_ms: total_ms,
        stdout_sha256: combined_hasher.finalize_hex(),
        stderr_tail: truncate_tail(&last_stderr, 480),
        passed,
    })
}

pub fn run_check(
    repo_root: &Path,
    manifest_path: &Path,
    source: &CandidateSource,
    apply: bool,
    shared_target_dir: Option<&Path>,
) -> Result<CheckOutcome, String> {
    run_check_with_key(repo_root, manifest_path, source, apply, shared_target_dir, None)
}

pub fn run_check_with_key(
    repo_root: &Path,
    manifest_path: &Path,
    source: &CandidateSource,
    apply: bool,
    shared_target_dir: Option<&Path>,
    sign_key: Option<&[u8]>,
) -> Result<CheckOutcome, String> {
    run_check_with_options(
        repo_root,
        manifest_path,
        source,
        apply,
        shared_target_dir,
        sign_key,
        &[],
    )
}

pub(crate) fn run_check_with_options(
    repo_root: &Path,
    manifest_path: &Path,
    source: &CandidateSource,
    apply: bool,
    shared_target_dir: Option<&Path>,
    sign_key: Option<&[u8]>,
    extra_reject_reasons: &[String],
) -> Result<CheckOutcome, String> {
    let real_repo = fs::canonicalize(repo_root)
        .map_err(|e| format!("invalid repo path {}: {e}", repo_root.display()))?;
    let (manifest, manifest_raw) = VersoManifest::load(manifest_path)?;
    let manifest_sha256 = hash_bytes(manifest_raw.as_bytes());

    let ignore_set: BTreeSet<&str> = manifest.ignore_dirs.iter().map(|s| s.as_str()).collect();
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let seq = TX_SEQ.fetch_add(1, Ordering::Relaxed);
    let stage_root = std::env::temp_dir().join(format!(
        "verso-stage-{}-{nonce}-{seq}",
        std::process::id()
    ));
    fs::create_dir_all(&stage_root).map_err(|e| format!("failed to create staging root: {e}"))?;
    let stage_repo = stage_root.join("repo");
    let build_tmp = stage_root.join("build-tmp");
    let _ = fs::create_dir_all(&build_tmp);
    let git_base_dir = stage_root.join("git_head");

    let run_result = (|| -> Result<CheckOutcome, String> {
        let base_root: PathBuf = match source {
            CandidateSource::Overlay(ov) => {
                copy_tree(&real_repo, &stage_repo, &ignore_set)?;
                apply_overlay(ov, &stage_repo)?;
                real_repo.clone()
            }
            CandidateSource::UnifiedDiff(patch_path) => {
                copy_tree(&real_repo, &stage_repo, &ignore_set)?;
                apply_unified_diff(patch_path, &stage_repo)?;
                real_repo.clone()
            }
            CandidateSource::CandidateDir(cdir) => {
                copy_tree(cdir, &stage_repo, &ignore_set)?;
                real_repo.clone()
            }
            CandidateSource::GitWorktree => {
                extract_head_tree(&real_repo, &git_base_dir)?;
                copy_tree(&real_repo, &stage_repo, &ignore_set)?;
                git_base_dir.clone()
            }
            CandidateSource::GitStaged => {
                extract_head_tree(&real_repo, &git_base_dir)?;
                extract_staged_tree(&real_repo, &stage_repo)?;
                git_base_dir.clone()
            }
        };

        // Stage 1: Host-owned Scope & Atomic-Pair Policy Gate (before any build/exec!)
        let scope = evaluate_scope(&manifest, &base_root, &stage_repo)?;
        let scope_violations = scope.violations.clone();
        let mut reasons = scope_violations.clone();

        // Check live OS sandbox canary if any profile requests sandbox execution.
        let needs_sandbox = manifest.profiles.iter().any(|p| p.sandbox);
        let canary = if needs_sandbox {
            Some(verify_canary())
        } else {
            None
        };
        if let Some(ref c) = canary {
            if !c.enforced {
                reasons.push(format!("SANDBOX_CANARY_FAILED:{}", c.detail));
            }
        }

        // Stage 2: Multi-Profile Build & Sandboxed Execution (only if scope + canary passed!)
        let mut profile_outcomes = Vec::new();
        let mut diff_outcomes = Vec::new();

        if reasons.is_empty() {
            let work_dir = stage_repo.join(".verso-work");
            let _ = fs::create_dir_all(&work_dir);

            for prof in &manifest.profiles {
                let mut env_map = prof.env.clone();
                if manifest.kind == "rust" && !env_map.contains_key("CARGO_TARGET_DIR") {
                    env_map
                        .entry("CARGO_INCREMENTAL".into())
                        .or_insert_with(|| "0".into());
                    if let Some(td) = shared_target_dir {
                        env_map.insert(
                            "CARGO_TARGET_DIR".into(),
                            td.to_string_lossy().into_owned(),
                        );
                    } else {
                        env_map.insert(
                            "CARGO_TARGET_DIR".into(),
                            work_dir.join("cargo-target").to_string_lossy().into_owned(),
                        );
                    }
                }

                if is_cargo_sandboxed_test(&manifest, prof) {
                    let po = run_cargo_sandboxed_profile(
                        prof,
                        &stage_repo,
                        &real_repo,
                        &build_tmp,
                        &env_map,
                        &mut reasons,
                    )?;
                    profile_outcomes.push(po);
                    continue;
                }

                let mut build_exit = None;
                let mut run_exit = None;
                let mut timed_out = false;
                let mut total_ms = 0u64;
                let mut final_stdout = Vec::new();
                let mut final_stderr = Vec::new();
                let mut passed = true;
                let mut build_sandboxed = false;

                if !prof.build_cmd.is_empty() {
                    let bres = if prof.sandbox {
                        build_sandboxed = true;
                        let mut b_writable = vec![stage_repo.clone()];
                        if let Some(td_str) = env_map.get("CARGO_TARGET_DIR") {
                            b_writable.push(PathBuf::from(td_str));
                        }
                        b_writable.push(build_tmp.clone());
                        let b_reads: Vec<PathBuf> = prof
                            .sandbox_read_dirs
                            .iter()
                            .map(PathBuf::from)
                            .collect();
                        run_workspace_sandboxed(
                            &prof.build_cmd,
                            &stage_repo,
                            &b_writable,
                            &b_reads,
                            std::slice::from_ref(&real_repo),
                            &env_map,
                            false,
                            prof.timeout_secs,
                        )?
                    } else {
                        run_command(
                            &prof.build_cmd,
                            &stage_repo,
                            &env_map,
                            false,
                            &[],
                            prof.timeout_secs,
                        )?
                    };
                    build_exit = Some(bres.exit_code);
                    total_ms += bres.duration_ms;
                    timed_out |= bres.timed_out;
                    if prof.run_cmd.is_empty() {
                        final_stdout = bres.stdout;
                    }
                    final_stderr = bres.stderr;
                    if bres.exit_code != 0 || bres.timed_out {
                        passed = false;
                        reasons.push(format!(
                            "PROFILE_BUILD_FAILED:{}:exit={}",
                            prof.name, bres.exit_code
                        ));
                    }
                }

                let mut sb_bins = 0usize;
                if passed && !prof.run_cmd.is_empty() {
                    let rres = run_command(
                        &prof.run_cmd,
                        &stage_repo,
                        &env_map,
                        prof.sandbox,
                        &prof.sandbox_read_dirs,
                        prof.timeout_secs,
                    )?;
                    if prof.sandbox {
                        sb_bins = 1;
                    }
                    run_exit = Some(rres.exit_code);
                    total_ms += rres.duration_ms;
                    timed_out |= rres.timed_out;
                    final_stdout = rres.stdout;
                    final_stderr = rres.stderr;
                    if rres.exit_code != 0 || rres.timed_out {
                        passed = false;
                        let tag = if rres.timed_out {
                            "PROFILE_TIMEOUT"
                        } else {
                            "PROFILE_RUN_FAILED"
                        };
                        reasons.push(format!("{tag}:{}:exit={}", prof.name, rres.exit_code));
                    }
                }

                profile_outcomes.push(ProfileOutcome {
                    name: prof.name.clone(),
                    sandbox: prof.sandbox,
                    build_sandboxed,
                    sandboxed_binaries: sb_bins,
                    differential_group: prof.differential_group.clone(),
                    build_exit,
                    run_exit,
                    timed_out,
                    duration_ms: total_ms,
                    stdout_sha256: hash_bytes(&final_stdout),
                    stderr_tail: truncate_tail(&final_stderr, 480),
                    passed,
                });
            }

            // Stage 3: Differential consistency checks across profiles sharing a differential_group.
            let mut groups: BTreeMap<String, Vec<&ProfileOutcome>> = BTreeMap::new();
            for po in &profile_outcomes {
                if let Some(ref g) = po.differential_group {
                    groups.entry(g.clone()).or_default().push(po);
                }
            }
            for (group, members) in groups {
                if members.len() < 2 {
                    continue;
                }
                let mut hashes = BTreeMap::new();
                let mut distinct = BTreeSet::new();
                let mut all_passed = true;
                let mut names = Vec::new();
                for m in &members {
                    names.push(m.name.clone());
                    hashes.insert(m.name.clone(), m.stdout_sha256.clone());
                    distinct.insert(m.stdout_sha256.clone());
                    if !m.passed {
                        all_passed = false;
                    }
                }
                let matched = all_passed && distinct.len() == 1;
                if all_passed && distinct.len() > 1 {
                    reasons.push(format!(
                        "DIFFERENTIAL_DIVERGENCE:{group}:{}",
                        names.join("!=")
                    ));
                }
                diff_outcomes.push(DiffGroupOutcome {
                    group,
                    profiles: names,
                    matched,
                    stdout_hashes: hashes,
                });
            }
        }

        reasons.extend(extra_reject_reasons.iter().cloned());
        let accepted = reasons.is_empty();
        let mut applied = false;

        if accepted
            && apply
            && !matches!(
                source,
                CandidateSource::GitWorktree | CandidateSource::GitStaged
            )
        {
            apply_verified_changes(&scope, &stage_repo, &real_repo)?;
            let post_tree = snapshot_tree(&real_repo, &manifest.ignore_dirs)?;
            let post_digest = tree_digest(&post_tree);
            if post_digest != scope.candidate_tree_sha256 {
                return Err(format!(
                    "post-apply digest mismatch: expected {}, got {post_digest}",
                    scope.candidate_tree_sha256
                ));
            }
            applied = true;
        }

        let (receipt_json, receipt_sha256) = build_receipt(
            &manifest,
            &manifest_sha256,
            &scope,
            canary.as_ref(),
            &profile_outcomes,
            &diff_outcomes,
            accepted,
            &reasons,
            applied,
            sign_key,
        );

        let changed_files = scope
            .changes
            .iter()
            .map(|c| format!("{} {} (+{}/-{})", c.status, c.path, c.lines_added, c.lines_removed))
            .collect();

        Ok(CheckOutcome {
            project: manifest.project.clone(),
            accepted,
            reasons,
            scope_violations,
            changed_files,
            canary,
            profiles: profile_outcomes,
            diffs: diff_outcomes,
            receipt_json,
            receipt_sha256,
            applied,
        })
    })();

    let _ = fs::remove_dir_all(&stage_root);
    run_result
}

enum UndoOp {
    RestoreFile { dst: PathBuf, backup: PathBuf },
    RemoveCreated { dst: PathBuf },
}

enum StagedAction {
    Replace {
        dst: PathBuf,
        staged_tmp: PathBuf,
        backup: Option<PathBuf>,
        rel: String,
    },
    Delete {
        dst: PathBuf,
        backup: PathBuf,
        rel: String,
    },
}

/// Journaled transactional multi-file patch application with automatic rollback.
///
/// Phase 1 backs up every affected target into a same-filesystem `.verso-tx-*` journal and
/// pre-stages replacement temp files. Phase 2 commits renames/deletes while recording an undo log.
/// If ANY step fails mid-patch, every previously applied change is rolled back byte-for-byte.
pub(crate) fn apply_verified_changes(
    scope: &ScopeReport,
    stage_repo: &Path,
    base_root: &Path,
) -> Result<(), String> {
    apply_verified_changes_impl(scope, stage_repo, base_root, None)
}

fn apply_verified_changes_impl(
    scope: &ScopeReport,
    stage_repo: &Path,
    base_root: &Path,
    fail_at_commit_idx: Option<usize>,
) -> Result<(), String> {
    if scope.changes.is_empty() {
        return Ok(());
    }
    let tx_seq = TX_SEQ.fetch_add(1, Ordering::Relaxed);
    let tx_dir = base_root.join(format!(".verso-tx-{}-{tx_seq}", std::process::id()));
    fs::create_dir_all(&tx_dir)
        .map_err(|e| format!("transactional apply failed to create journal: {e}"))?;

    let mut staged_tmps: Vec<PathBuf> = Vec::new();
    let mut actions: Vec<StagedAction> = Vec::new();
    let mut created_dirs: Vec<PathBuf> = Vec::new();

    // Phase 1: Backup originals and stage all replacement temp files before touching any live file
    let phase1: Result<(), String> = (|| {
        for (idx, ch) in scope.changes.iter().enumerate() {
            let dst = base_root.join(&ch.path);
            let dst_meta = match fs::symlink_metadata(&dst) {
                Ok(m) => {
                    if m.file_type().is_symlink() {
                        return Err(format!("tx refusing to touch symlink {}", ch.path));
                    }
                    Some(m)
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
                Err(e) => return Err(format!("tx stat {}: {e}", ch.path)),
            };
            match ch.status.as_str() {
                "added" | "modified" => {
                    if ch.status == "added" && dst_meta.is_some() {
                        return Err(format!(
                            "TOCTOU conflict: added file {} already exists on disk",
                            ch.path
                        ));
                    }
                    if ch.status == "modified" {
                        if let Some(ref expected_base) = ch.base_sha256 {
                            let cur_hash = hash_file(&dst)
                                .map_err(|e| format!("tx TOCTOU hash {}: {e}", ch.path))?;
                            if cur_hash != *expected_base {
                                return Err(format!(
                                    "TOCTOU conflict: {} changed on disk since verification (expected {}, got {cur_hash})",
                                    ch.path, expected_base
                                ));
                            }
                        }
                    }
                    let src = stage_repo.join(&ch.path);
                    let bytes =
                        fs::read(&src).map_err(|e| format!("tx read {}: {e}", ch.path))?;
                    if let Some(parent) = dst.parent() {
                        if !parent.exists() {
                            fs::create_dir_all(parent)
                                .map_err(|e| format!("tx mkdir {}: {e}", ch.path))?;
                            created_dirs.push(parent.to_path_buf());
                        }
                    }
                    let backup = if let Some(ref meta) = dst_meta {
                        let bpath = tx_dir.join(format!("orig_{idx}"));
                        let orig = fs::read(&dst)
                            .map_err(|e| format!("tx backup {}: {e}", ch.path))?;
                        fs::write(&bpath, &orig)
                            .map_err(|e| format!("tx write backup {}: {e}", ch.path))?;
                        let _ = fs::set_permissions(&bpath, meta.permissions());
                        Some(bpath)
                    } else {
                        None
                    };
                    let tmp_name = format!(
                        ".{}.verso-stage-{}-{tx_seq}-{idx}",
                        dst.file_name()
                            .map(|n| n.to_string_lossy().into_owned())
                            .unwrap_or_else(|| "file".into()),
                        std::process::id()
                    );
                    let staged_tmp = dst
                        .parent()
                        .unwrap_or(base_root)
                        .join(tmp_name);
                    fs::write(&staged_tmp, &bytes)
                        .map_err(|e| format!("tx stage {}: {e}", ch.path))?;
                    if let Some(ref meta) = dst_meta {
                        let _ = fs::set_permissions(&staged_tmp, meta.permissions());
                    } else if let Ok(smeta) = fs::metadata(&src) {
                        let _ = fs::set_permissions(&staged_tmp, smeta.permissions());
                    }
                    staged_tmps.push(staged_tmp.clone());
                    actions.push(StagedAction::Replace {
                        dst,
                        staged_tmp,
                        backup,
                        rel: ch.path.clone(),
                    });
                }
                "deleted" if dst_meta.is_some() => {
                    if let Some(ref expected_base) = ch.base_sha256 {
                        let cur_hash = hash_file(&dst)
                            .map_err(|e| format!("tx TOCTOU hash delete {}: {e}", ch.path))?;
                        if cur_hash != *expected_base {
                            return Err(format!(
                                "TOCTOU conflict: {} changed on disk before delete (expected {}, got {cur_hash})",
                                ch.path, expected_base
                            ));
                        }
                    }
                    let bpath = tx_dir.join(format!("orig_{idx}"));
                    let orig = fs::read(&dst)
                        .map_err(|e| format!("tx backup delete {}: {e}", ch.path))?;
                    fs::write(&bpath, &orig)
                        .map_err(|e| format!("tx write delete backup {}: {e}", ch.path))?;
                    if let Some(ref meta) = dst_meta {
                        let _ = fs::set_permissions(&bpath, meta.permissions());
                    }
                    actions.push(StagedAction::Delete {
                        dst,
                        backup: bpath,
                        rel: ch.path.clone(),
                    });
                }
                _ => {}
            }
        }
        Ok(())
    })();

    if let Err(err) = phase1 {
        for t in &staged_tmps {
            let _ = fs::remove_file(t);
        }
        for d in created_dirs.iter().rev() {
            let _ = fs::remove_dir(d);
        }
        let _ = fs::remove_dir_all(&tx_dir);
        return Err(format!("transactional apply aborted before commit: {err}"));
    }

    // Phase 2: Commit staged renames/deletes with ordered rollback log
    let mut undo_log: Vec<UndoOp> = Vec::new();
    let mut commit_err: Option<String> = None;

    for (step_idx, action) in actions.into_iter().enumerate() {
        if fail_at_commit_idx == Some(step_idx) {
            commit_err = Some(format!("injected mid-patch commit fault at step {step_idx}"));
            break;
        }
        match action {
            StagedAction::Replace {
                dst,
                staged_tmp,
                backup,
                rel,
            } => match fs::rename(&staged_tmp, &dst) {
                Ok(()) => {
                    if let Some(b) = backup {
                        undo_log.push(UndoOp::RestoreFile { dst, backup: b });
                    } else {
                        undo_log.push(UndoOp::RemoveCreated { dst });
                    }
                }
                Err(e) => {
                    commit_err = Some(format!("tx rename {rel}: {e}"));
                    break;
                }
            },
            StagedAction::Delete { dst, backup, rel } => match fs::remove_file(&dst) {
                Ok(()) => undo_log.push(UndoOp::RestoreFile { dst, backup }),
                Err(e) => {
                    commit_err = Some(format!("tx delete {rel}: {e}"));
                    break;
                }
            },
        }
    }

    if let Some(err) = commit_err {
        // Phase 3: Roll back every already-committed file in reverse order
        for op in undo_log.into_iter().rev() {
            match op {
                UndoOp::RestoreFile { dst, backup } => {
                    if fs::rename(&backup, &dst).is_err() {
                        if let Ok(bytes) = fs::read(&backup) {
                            let _ = fs::write(&dst, &bytes);
                        }
                    }
                }
                UndoOp::RemoveCreated { dst } => {
                    let _ = fs::remove_file(&dst);
                }
            }
        }
        for t in &staged_tmps {
            let _ = fs::remove_file(t);
        }
        for d in created_dirs.iter().rev() {
            let _ = fs::remove_dir(d);
        }
        let _ = fs::remove_dir_all(&tx_dir);
        return Err(format!(
            "transactional apply failed mid-patch and rolled back all changes: {err}"
        ));
    }

    let _ = fs::remove_dir_all(&tx_dir);
    Ok(())
}

/// Format a crisp human-readable verification matrix for terminal display.
pub fn format_terminal_report(out: &CheckOutcome) -> String {
    let mut s = String::new();
    s.push_str(&format!("VERSO GATE · {}\n", out.project));
    if out.changed_files.is_empty() {
        s.push_str("  changes : (none)\n");
    } else {
        s.push_str(&format!("  changes : {}\n", out.changed_files.join(", ")));
    }
    if out.scope_violations.is_empty() {
        s.push_str("  scope   : PASS\n");
    } else {
        s.push_str(&format!("  scope   : REJECT ({})\n", out.scope_violations.join(", ")));
    }
    if let Some(ref c) = out.canary {
        s.push_str(&format!(
            "  sandbox : {} [{}]\n",
            c.backend,
            if c.enforced { &c.detail } else { "FAILED" }
        ));
    }
    if !out.profiles.is_empty() {
        s.push_str("  ------------------------------------------------------------------------\n");
        s.push_str("  PROFILE                     SANDBOX     BUILD   RUN     TIME    STATUS\n");
        s.push_str("  ------------------------------------------------------------------------\n");
        for p in &out.profiles {
            let sb = if p.sandbox {
                format!("yes ({})", p.sandboxed_binaries)
            } else {
                "no".into()
            };
            let be = p
                .build_exit
                .map(|x| x.to_string())
                .unwrap_or_else(|| "-".into());
            let re = p
                .run_exit
                .map(|x| x.to_string())
                .unwrap_or_else(|| "-".into());
            let st = if p.passed {
                "PASS"
            } else if p.timed_out {
                "TIMEOUT"
            } else {
                "FAIL"
            };
            s.push_str(&format!(
                "  {:<27} {:<11} {:<7} {:<7} {:>5}ms  {}\n",
                p.name, sb, be, re, p.duration_ms, st
            ));
        }
    } else {
        s.push_str(
            "  profiles: none (scope-only manifest; pair with --probe for zero-test synthesis)\n",
        );
    }
    for d in &out.diffs {
        s.push_str(&format!(
            "  diff[{}] : {} ({})\n",
            d.group,
            if d.matched { "MATCH" } else { "MISMATCH" },
            d.profiles.join(" == ")
        ));
    }
    if out.accepted {
        s.push_str(&format!(
            "VERDICT: ACCEPT | applied={} | receipt_sha256={}\n",
            out.applied, out.receipt_sha256
        ));
    } else {
        s.push_str(&format!(
            "VERDICT: REJECT | reasons={} | receipt_sha256={}\n",
            out.reasons.join(", "),
            out.receipt_sha256
        ));
    }
    s
}

#[allow(clippy::too_many_arguments)]
fn build_receipt(
    manifest: &VersoManifest,
    manifest_sha256: &str,
    scope: &ScopeReport,
    canary: Option<&CanaryResult>,
    profiles: &[ProfileOutcome],
    diffs: &[DiffGroupOutcome],
    accepted: bool,
    reasons: &[String],
    applied: bool,
    sign_key: Option<&[u8]>,
) -> (Json, String) {
    let mut body = BTreeMap::new();
    body.insert("receipt_version".into(), Json::Int(1));
    body.insert(
        "manifest_schema_version".into(),
        Json::Int(manifest.schema_version),
    );
    body.insert("timestamp_epoch".into(), Json::Str(utc_epoch_string()));
    body.insert("project".into(), Json::Str(manifest.project.clone()));
    body.insert("kind".into(), Json::Str(manifest.kind.clone()));
    body.insert(
        "verdict".into(),
        Json::Str(if accepted { "ACCEPT" } else { "REJECT" }.into()),
    );
    body.insert("applied".into(), Json::Bool(applied));
    body.insert(
        "reasons".into(),
        Json::Arr(reasons.iter().cloned().map(Json::Str).collect()),
    );
    body.insert("manifest_sha256".into(), Json::Str(manifest_sha256.into()));
    body.insert(
        "base_tree_sha256".into(),
        Json::Str(scope.base_tree_sha256.clone()),
    );
    body.insert(
        "candidate_tree_sha256".into(),
        Json::Str(scope.candidate_tree_sha256.clone()),
    );
    body.insert("patch_sha256".into(), Json::Str(scope.patch_sha256.clone()));
    body.insert(
        "total_diff_lines".into(),
        Json::Int(scope.total_diff_lines as i64),
    );

    let mut ch_arr = Vec::new();
    for ch in &scope.changes {
        let mut m = BTreeMap::new();
        m.insert("path".into(), Json::Str(ch.path.clone()));
        m.insert("status".into(), Json::Str(ch.status.clone()));
        m.insert(
            "base_sha256".into(),
            ch.base_sha256
                .clone()
                .map(Json::Str)
                .unwrap_or(Json::Null),
        );
        m.insert(
            "candidate_sha256".into(),
            ch.candidate_sha256
                .clone()
                .map(Json::Str)
                .unwrap_or(Json::Null),
        );
        m.insert("lines_added".into(), Json::Int(ch.lines_added as i64));
        m.insert("lines_removed".into(), Json::Int(ch.lines_removed as i64));
        ch_arr.push(Json::Obj(m));
    }
    body.insert("changed_files".into(), Json::Arr(ch_arr));

    if let Some(c) = canary {
        let mut cm = BTreeMap::new();
        cm.insert("backend".into(), Json::Str(c.backend.clone()));
        cm.insert("enforced".into(), Json::Bool(c.enforced));
        cm.insert("read_blocked".into(), Json::Bool(c.read_blocked));
        cm.insert("write_blocked".into(), Json::Bool(c.write_blocked));
        cm.insert("net_blocked".into(), Json::Bool(c.net_blocked));
        cm.insert("detail".into(), Json::Str(c.detail.clone()));
        body.insert("sandbox_canary".into(), Json::Obj(cm));
    } else {
        body.insert("sandbox_canary".into(), Json::Null);
    }

    let mut prof_arr = Vec::new();
    for p in profiles {
        let mut pm = BTreeMap::new();
        pm.insert("name".into(), Json::Str(p.name.clone()));
        pm.insert("sandbox".into(), Json::Bool(p.sandbox));
        pm.insert("build_sandboxed".into(), Json::Bool(p.build_sandboxed));
        pm.insert(
            "sandboxed_binaries".into(),
            Json::Int(p.sandboxed_binaries as i64),
        );
        pm.insert(
            "differential_group".into(),
            p.differential_group
                .clone()
                .map(Json::Str)
                .unwrap_or(Json::Null),
        );
        pm.insert(
            "build_exit".into(),
            p.build_exit.map(|x| Json::Int(x as i64)).unwrap_or(Json::Null),
        );
        pm.insert(
            "run_exit".into(),
            p.run_exit.map(|x| Json::Int(x as i64)).unwrap_or(Json::Null),
        );
        pm.insert("timed_out".into(), Json::Bool(p.timed_out));
        pm.insert("duration_ms".into(), Json::Int(p.duration_ms as i64));
        pm.insert("stdout_sha256".into(), Json::Str(p.stdout_sha256.clone()));
        pm.insert("stderr_tail".into(), Json::Str(p.stderr_tail.clone()));
        pm.insert("passed".into(), Json::Bool(p.passed));
        prof_arr.push(Json::Obj(pm));
    }
    body.insert("profiles".into(), Json::Arr(prof_arr));

    let mut diff_arr = Vec::new();
    for d in diffs {
        let mut dm = BTreeMap::new();
        dm.insert("group".into(), Json::Str(d.group.clone()));
        dm.insert(
            "profiles".into(),
            Json::Arr(d.profiles.iter().cloned().map(Json::Str).collect()),
        );
        dm.insert("matched".into(), Json::Bool(d.matched));
        let mut hm = BTreeMap::new();
        for (k, v) in &d.stdout_hashes {
            hm.insert(k.clone(), Json::Str(v.clone()));
        }
        dm.insert("stdout_hashes".into(), Json::Obj(hm));
        diff_arr.push(Json::Obj(dm));
    }
    body.insert("differential_checks".into(), Json::Arr(diff_arr));

    let canonical_body = Json::Obj(body.clone()).to_canonical();
    let receipt_sha256 = hash_bytes(canonical_body.as_bytes());
    let mut auth = BTreeMap::new();
    if let Some(key) = sign_key {
        let key_id = hash_bytes(key)[..16].to_string();
        let mac = hmac_sha256_hex(key, canonical_body.as_bytes());
        auth.insert("scheme".into(), Json::Str("hmac-sha256".into()));
        auth.insert("key_id".into(), Json::Str(key_id));
        auth.insert("mac".into(), Json::Str(mac));
    } else {
        auth.insert(
            "scheme".into(),
            Json::Str("unauthenticated-sha256".into()),
        );
        auth.insert(
            "note".into(),
            Json::Str(
                "integrity digest only; pass --sign-key or VERSO_SIGN_KEY for HMAC-SHA256 provenance"
                    .into(),
            ),
        );
    }
    body.insert("auth".into(), Json::Obj(auth));
    body.insert("receipt_sha256".into(), Json::Str(receipt_sha256.clone()));
    (Json::Obj(body), receipt_sha256)
}

/// Independently verify receipt seal, optional HMAC-SHA256 authentication, manifest hash, and live repo state.
pub fn verify_receipt(
    receipt_path: &Path,
    manifest_path: Option<&Path>,
    repo_path: Option<&Path>,
) -> Result<String, String> {
    verify_receipt_with_key(receipt_path, manifest_path, repo_path, None)
}

pub fn verify_receipt_with_key(
    receipt_path: &Path,
    manifest_path: Option<&Path>,
    repo_path: Option<&Path>,
    sign_key: Option<&[u8]>,
) -> Result<String, String> {
    let raw = fs::read_to_string(receipt_path)
        .map_err(|e| format!("failed to read receipt {}: {e}", receipt_path.display()))?;
    let parsed = crate::json::parse(&raw).map_err(|e| e.to_string())?;
    let mut obj = parsed
        .as_obj()
        .ok_or_else(|| "receipt must be a JSON object".to_string())?
        .clone();
    let claimed_seal = obj
        .remove("receipt_sha256")
        .and_then(|v| v.as_str().map(|s| s.to_string()))
        .ok_or_else(|| "receipt missing receipt_sha256".to_string())?;
    let auth_val = obj.remove("auth");

    let canonical_body = Json::Obj(obj.clone()).to_canonical();
    let recomputed = hash_bytes(canonical_body.as_bytes());
    if !ct_eq(recomputed.as_bytes(), claimed_seal.as_bytes()) {
        return Err(format!(
            "TAMPERED_RECEIPT: seal mismatch (claimed {claimed_seal}, computed {recomputed})"
        ));
    }

    let mut summary = vec![format!("seal=OK ({})", &claimed_seal[..12])];

    if let Some(key) = sign_key {
        let auth_obj = auth_val
            .as_ref()
            .and_then(|v| v.as_obj())
            .ok_or_else(|| "INVALID_HMAC: receipt missing auth block".to_string())?;
        let scheme = auth_obj
            .get("scheme")
            .and_then(|v| v.as_str())
            .unwrap_or("");
        if scheme != "hmac-sha256" {
            return Err(format!(
                "INVALID_HMAC: receipt is not HMAC-signed (scheme={scheme})"
            ));
        }
        let claimed_mac = auth_obj
            .get("mac")
            .and_then(|v| v.as_str())
            .ok_or_else(|| "INVALID_HMAC: receipt auth missing mac".to_string())?;
        let expected_mac = hmac_sha256_hex(key, canonical_body.as_bytes());
        if !ct_eq(expected_mac.as_bytes(), claimed_mac.as_bytes()) {
            return Err("INVALID_HMAC: authentication tag mismatch (forged receipt or wrong key)".into());
        }
        let key_id = auth_obj
            .get("key_id")
            .and_then(|v| v.as_str())
            .unwrap_or("?");
        summary.push(format!("auth=HMAC_OK ({key_id})"));
    } else if let Some(scheme) = auth_val
        .as_ref()
        .and_then(|v| v.as_obj())
        .and_then(|o| o.get("scheme"))
        .and_then(|v| v.as_str())
    {
        if scheme == "hmac-sha256" {
            summary.push("auth=HMAC_PRESENT_UNVERIFIED".into());
        } else {
            summary.push("auth=UNAUTHENTICATED_SHA256".into());
        }
    }

    let mut ignore_dirs = vec![
        ".git".to_string(),
        "target".to_string(),
        "node_modules".to_string(),
        "__pycache__".to_string(),
        ".verso-work".to_string(),
        ".verso-receipts".to_string(),
    ];

    if let Some(mp) = manifest_path {
        let (m, mraw) = VersoManifest::load(mp)?;
        ignore_dirs = m.ignore_dirs;
        let actual_mhash = hash_bytes(mraw.as_bytes());
        let claimed_mhash = obj
            .get("manifest_sha256")
            .and_then(|v| v.as_str())
            .ok_or("receipt missing manifest_sha256")?;
        if actual_mhash != claimed_mhash {
            return Err(format!(
                "MANIFEST_MISMATCH: claimed {claimed_mhash}, actual {actual_mhash}"
            ));
        }
        summary.push("manifest=OK".into());
    }

    let verdict = obj
        .get("verdict")
        .and_then(|v| v.as_str())
        .unwrap_or("UNKNOWN");
    let applied = obj
        .get("applied")
        .and_then(|v| v.as_bool())
        .unwrap_or(false);

    if let Some(rp) = repo_path {
        let tree = snapshot_tree(rp, &ignore_dirs)?;
        let actual = tree_digest(&tree);
        let base_h = obj
            .get("base_tree_sha256")
            .and_then(|v| v.as_str())
            .unwrap_or("");
        let cand_h = obj
            .get("candidate_tree_sha256")
            .and_then(|v| v.as_str())
            .unwrap_or("");
        let diff_changed = !base_h.is_empty() && !cand_h.is_empty() && base_h != cand_h;
        if actual == cand_h && actual == base_h {
            summary.push(if applied {
                "repo=MATCHES_CANDIDATE_APPLIED".into()
            } else {
                "repo=MATCHES_BASE_UNAPPLIED".into()
            });
        } else if actual == cand_h {
            if verdict != "ACCEPT" && diff_changed {
                return Err(format!(
                    "REJECTED_CANDIDATE_APPLIED: receipt verdict is {verdict}, yet live repo matches rejected candidate_tree_sha256 ({cand_h})"
                ));
            }
            summary.push("repo=MATCHES_CANDIDATE_APPLIED".into());
        } else if actual == base_h {
            if applied && diff_changed {
                return Err(format!(
                    "APPLIED_STATE_MISMATCH: receipt claims applied=true ({cand_h}), yet live repo matches unapplied base_tree_sha256 ({base_h})"
                ));
            }
            summary.push("repo=MATCHES_BASE_UNAPPLIED".into());
        } else {
            return Err(format!(
                "REPO_TREE_MISMATCH: actual {actual} matches neither base ({base_h}) nor candidate ({cand_h})"
            ));
        }
    }

    summary.push(format!("verdict={verdict}"));
    Ok(summary.join(" | "))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::scope::FileChange;

    fn mk_tmp(tag: &str) -> PathBuf {
        let nonce = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let seq = TX_SEQ.fetch_add(1, Ordering::Relaxed);
        let d = std::env::temp_dir().join(format!(
            "verso-tx-test-{tag}-{}-{nonce}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&d).unwrap();
        d
    }

    fn has_tx_leftovers(dir: &Path) -> bool {
        fn walk(p: &Path) -> bool {
            if let Ok(rd) = fs::read_dir(p) {
                for e in rd.flatten() {
                    let name = e.file_name().to_string_lossy().into_owned();
                    if name.contains(".verso-tx-") || name.contains(".verso-stage-") {
                        return true;
                    }
                    if e.path().is_dir() && walk(&e.path()) {
                        return true;
                    }
                }
            }
            false
        }
        walk(dir)
    }

    #[test]
    fn transactional_apply_rolls_back_phase2_modify_delete_and_add_mid_commit() {
        let root = mk_tmp("phase2");
        let base = root.join("base");
        let stage = root.join("stage");
        fs::create_dir_all(base.join("src")).unwrap();
        fs::create_dir_all(stage.join("src")).unwrap();

        fs::write(base.join("src/a.txt"), b"orig-a-v1\n").unwrap();
        fs::write(base.join("src/b.txt"), b"orig-b-to-delete\n").unwrap();
        fs::write(base.join("src/d.txt"), b"orig-d-v1\n").unwrap();

        fs::write(stage.join("src/a.txt"), b"modified-a-v2\n").unwrap();
        fs::write(stage.join("src/c.txt"), b"newly-added-c\n").unwrap();
        fs::write(stage.join("src/d.txt"), b"modified-d-v2\n").unwrap();

        let scope = ScopeReport {
            base_tree_sha256: String::new(),
            candidate_tree_sha256: String::new(),
            patch_sha256: String::new(),
            changes: vec![
                FileChange {
                    path: "src/a.txt".into(),
                    status: "modified".into(),
                    base_sha256: None,
                    candidate_sha256: None,
                    lines_added: 1,
                    lines_removed: 1,
                },
                FileChange {
                    path: "src/b.txt".into(),
                    status: "deleted".into(),
                    base_sha256: None,
                    candidate_sha256: None,
                    lines_added: 0,
                    lines_removed: 1,
                },
                FileChange {
                    path: "src/c.txt".into(),
                    status: "added".into(),
                    base_sha256: None,
                    candidate_sha256: None,
                    lines_added: 1,
                    lines_removed: 0,
                },
                FileChange {
                    path: "src/d.txt".into(),
                    status: "modified".into(),
                    base_sha256: None,
                    candidate_sha256: None,
                    lines_added: 1,
                    lines_removed: 1,
                },
            ],
            total_diff_lines: 5,
            violations: Vec::new(),
        };

        // Fail at step 3 AFTER step 0 (modify a.txt), step 1 (delete b.txt), and step 2 (add c.txt)
        // have all already committed to disk!
        let err = apply_verified_changes_impl(&scope, &stage, &base, Some(3)).unwrap_err();
        assert!(err.contains("rolled back"), "unexpected error: {err}");

        assert_eq!(fs::read(base.join("src/a.txt")).unwrap(), b"orig-a-v1\n");
        assert_eq!(
            fs::read(base.join("src/b.txt")).unwrap(),
            b"orig-b-to-delete\n"
        );
        assert!(
            !base.join("src/c.txt").exists(),
            "added file c.txt was not removed during rollback"
        );
        assert_eq!(fs::read(base.join("src/d.txt")).unwrap(), b"orig-d-v1\n");
        assert!(
            !has_tx_leftovers(&base),
            "leftover .verso-tx-* or .verso-stage-* files remained after rollback"
        );

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn transactional_apply_aborts_cleanly_in_phase1_with_no_residue() {
        let root = mk_tmp("phase1");
        let base = root.join("base");
        let stage = root.join("stage");
        fs::create_dir_all(base.join("src/blocker_dir")).unwrap();
        fs::create_dir_all(stage.join("src")).unwrap();

        fs::write(base.join("src/a.txt"), b"orig-a\n").unwrap();
        fs::write(base.join("src/blocker_dir/keep.txt"), b"keep\n").unwrap();
        fs::write(stage.join("src/a.txt"), b"new-a\n").unwrap();
        // Stage tries to overwrite an existing directory with a regular file
        fs::write(stage.join("src/blocker_dir"), b"file-over-dir\n").unwrap();

        let scope = ScopeReport {
            base_tree_sha256: String::new(),
            candidate_tree_sha256: String::new(),
            patch_sha256: String::new(),
            changes: vec![
                FileChange {
                    path: "src/a.txt".into(),
                    status: "modified".into(),
                    base_sha256: None,
                    candidate_sha256: None,
                    lines_added: 1,
                    lines_removed: 1,
                },
                FileChange {
                    path: "src/blocker_dir".into(),
                    status: "modified".into(),
                    base_sha256: None,
                    candidate_sha256: None,
                    lines_added: 1,
                    lines_removed: 0,
                },
            ],
            total_diff_lines: 3,
            violations: Vec::new(),
        };

        let err = apply_verified_changes(&scope, &stage, &base).unwrap_err();
        assert!(err.contains("aborted before commit"), "unexpected error: {err}");
        assert_eq!(fs::read(base.join("src/a.txt")).unwrap(), b"orig-a\n");
        assert!(base.join("src/blocker_dir/keep.txt").is_file());
        assert!(!has_tx_leftovers(&base));

        let _ = fs::remove_dir_all(&root);
    }
}
