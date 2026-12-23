//! Git integration (`--git`, `--staged`, and managed `.git/hooks/pre-commit` gates).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

const HOOK_SENTINEL: &str = "# VERSO-MANAGED-PRE-COMMIT-HOOK";

fn ensure_git_repo(repo: &Path) -> Result<(), String> {
    let out = Command::new("git")
        .args(["rev-parse", "--is-inside-work-tree"])
        .current_dir(repo)
        .output()
        .map_err(|e| format!("failed to invoke git: {e}"))?;
    if !out.status.success() {
        return Err(format!("{} is not a git repository", repo.display()));
    }
    Ok(())
}

/// Extract the immutable `HEAD` tree into `dst` using `git archive HEAD | tar -x`.
pub fn extract_head_tree(repo: &Path, dst: &Path) -> Result<(), String> {
    ensure_git_repo(repo)?;
    fs::create_dir_all(dst).map_err(|e| format!("mkdir {}: {e}", dst.display()))?;

    let mut arch = Command::new("git")
        .args(["archive", "--format=tar", "HEAD"])
        .current_dir(repo)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("git archive HEAD failed: {e}"))?;

    let arch_stdout = arch.stdout.take().ok_or("missing git archive stdout")?;
    let tar_out = Command::new("tar")
        .args(["-x", "-C"])
        .arg(dst)
        .stdin(Stdio::from(arch_stdout))
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .map_err(|e| format!("tar extract failed: {e}"))?;

    let arch_status = arch.wait_with_output().map_err(|e| format!("git wait: {e}"))?;
    if !arch_status.status.success() {
        return Err(format!(
            "git archive HEAD failed (does repository have at least one commit?): {}",
            String::from_utf8_lossy(&arch_status.stderr).trim()
        ));
    }
    if !tar_out.status.success() {
        return Err(format!(
            "tar extract failed: {}",
            String::from_utf8_lossy(&tar_out.stderr).trim()
        ));
    }
    Ok(())
}

/// Extract the exact git staged index snapshot into `dst` (handles staged adds, edits, and deletes).
pub fn extract_staged_tree(repo: &Path, dst: &Path) -> Result<(), String> {
    ensure_git_repo(repo)?;
    fs::create_dir_all(dst).map_err(|e| format!("mkdir {}: {e}", dst.display()))?;
    let mut prefix = dst.to_string_lossy().into_owned();
    if !prefix.ends_with('/') {
        prefix.push('/');
    }
    let out = Command::new("git")
        .args(["checkout-index", "--all", "--force", &format!("--prefix={prefix}")])
        .current_dir(repo)
        .output()
        .map_err(|e| format!("git checkout-index failed: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "git checkout-index failed: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    Ok(())
}

/// Install a managed `.git/hooks/pre-commit` script enforcing `verso check --staged`.
pub fn install_pre_commit_hook(
    repo: &Path,
    manifest_rel: &str,
    verso_bin: &Path,
    force: bool,
) -> Result<PathBuf, String> {
    ensure_git_repo(repo)?;
    let out = Command::new("git")
        .args(["rev-parse", "--git-path", "hooks/pre-commit"])
        .current_dir(repo)
        .output()
        .map_err(|e| format!("git rev-parse hooks failed: {e}"))?;
    if !out.status.success() {
        return Err("failed to locate git hooks directory".into());
    }
    let rel_hook = String::from_utf8_lossy(&out.stdout).trim().to_string();
    let hook_path = if Path::new(&rel_hook).is_absolute() {
        PathBuf::from(rel_hook)
    } else {
        repo.join(rel_hook)
    };
    if let Some(parent) = hook_path.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("mkdir hooks: {e}"))?;
    }
    if hook_path.exists() && !force {
        let existing = fs::read_to_string(&hook_path).unwrap_or_default();
        if !existing.contains(HOOK_SENTINEL) {
            return Err(format!(
                "refusing to overwrite existing non-verso hook at {} (pass --force to replace)",
                hook_path.display()
            ));
        }
    }

    let bin_str = verso_bin.to_string_lossy();
    let script = format!(
        "#!/bin/sh\n\
         {HOOK_SENTINEL}\n\
         set -eu\n\
         VERSO_BIN=\"{bin_str}\"\n\
         if [ ! -x \"$VERSO_BIN\" ]; then VERSO_BIN=\"verso\"; fi\n\
         exec \"$VERSO_BIN\" check --repo . --manifest \"{manifest_rel}\" --staged\n"
    );
    fs::write(&hook_path, script)
        .map_err(|e| format!("failed to write hook {}: {e}", hook_path.display()))?;

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let mut perms = fs::metadata(&hook_path)
            .map_err(|e| format!("stat hook: {e}"))?
            .permissions();
        perms.set_mode(0o755);
        fs::set_permissions(&hook_path, perms).map_err(|e| format!("chmod hook: {e}"))?;
    }

    Ok(hook_path)
}

/// Remove `.git/hooks/pre-commit` only if it is managed by verso.
pub fn uninstall_pre_commit_hook(repo: &Path) -> Result<bool, String> {
    ensure_git_repo(repo)?;
    let out = Command::new("git")
        .args(["rev-parse", "--git-path", "hooks/pre-commit"])
        .current_dir(repo)
        .output()
        .map_err(|e| format!("git rev-parse hooks failed: {e}"))?;
    let rel_hook = String::from_utf8_lossy(&out.stdout).trim().to_string();
    let hook_path = if Path::new(&rel_hook).is_absolute() {
        PathBuf::from(rel_hook)
    } else {
        repo.join(rel_hook)
    };
    if !hook_path.exists() {
        return Ok(false);
    }
    let existing = fs::read_to_string(&hook_path).unwrap_or_default();
    if !existing.contains(HOOK_SENTINEL) {
        return Err(format!(
            "refusing to remove non-verso hook at {}",
            hook_path.display()
        ));
    }
    fs::remove_file(&hook_path).map_err(|e| format!("remove hook: {e}"))?;
    Ok(true)
}
