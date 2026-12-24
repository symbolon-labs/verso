//! Git integration (`--git`, `--staged`, and managed `.git/hooks/pre-commit` gates).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

const HOOK_SENTINEL: &str = "# VERSO-MANAGED-PRE-COMMIT-HOOK";
static GIT_SEQ: AtomicU64 = AtomicU64::new(1);

fn sh_single_quote(s: &str) -> String {
    format!("'{}'", s.replace('\'', "'\\''"))
}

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

/// Extract the exact immutable `HEAD` tree into `dst` using a temporary git index
/// (`git read-tree HEAD` + `git checkout-index`), avoiding `git archive` `.gitattributes`
/// `export-ignore` omissions and removing the external `tar` dependency.
pub fn extract_head_tree(repo: &Path, dst: &Path) -> Result<(), String> {
    ensure_git_repo(repo)?;
    fs::create_dir_all(dst).map_err(|e| format!("mkdir {}: {e}", dst.display()))?;

    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let seq = GIT_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp_idx = std::env::temp_dir().join(format!(
        "verso-git-idx-{}-{nonce}-{seq}",
        std::process::id()
    ));

    let res = (|| -> Result<(), String> {
        let rt = Command::new("git")
            .args(["read-tree", "HEAD"])
            .current_dir(repo)
            .env("GIT_INDEX_FILE", &tmp_idx)
            .output()
            .map_err(|e| format!("git read-tree HEAD failed: {e}"))?;
        if !rt.status.success() {
            return Err(format!(
                "git read-tree HEAD failed (does repository have at least one commit?): {}",
                String::from_utf8_lossy(&rt.stderr).trim()
            ));
        }
        let mut prefix = dst.to_string_lossy().into_owned();
        if !prefix.ends_with('/') {
            prefix.push('/');
        }
        let co = Command::new("git")
            .args([
                "checkout-index",
                "--all",
                "--force",
                &format!("--prefix={prefix}"),
            ])
            .current_dir(repo)
            .env("GIT_INDEX_FILE", &tmp_idx)
            .output()
            .map_err(|e| format!("git checkout-index HEAD failed: {e}"))?;
        if !co.status.success() {
            return Err(format!(
                "git checkout-index HEAD failed: {}",
                String::from_utf8_lossy(&co.stderr).trim()
            ));
        }
        Ok(())
    })();

    let _ = fs::remove_file(&tmp_idx);
    res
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

    let bin_q = sh_single_quote(&verso_bin.to_string_lossy());
    let manifest_q = sh_single_quote(manifest_rel);
    let script = format!(
        "#!/bin/sh\n\
         {HOOK_SENTINEL}\n\
         set -eu\n\
         VERSO_BIN={bin_q}\n\
         if [ ! -x \"$VERSO_BIN\" ]; then VERSO_BIN=\"verso\"; fi\n\
         exec \"$VERSO_BIN\" check --repo . --manifest {manifest_q} --staged\n"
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
