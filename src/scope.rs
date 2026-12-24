//! Tree hashing, diff computation, and host-owned scope / atomic-pair / pattern policy enforcement.

use crate::manifest::VersoManifest;
use crate::sha256::{hash_bytes, hash_file, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Component, Path};

#[derive(Debug, Clone)]
pub struct FileChange {
    pub path: String,
    pub status: String, // "added" | "modified" | "deleted"
    pub base_sha256: Option<String>,
    pub candidate_sha256: Option<String>,
    pub lines_added: usize,
    pub lines_removed: usize,
}

#[derive(Debug, Clone)]
pub struct ScopeReport {
    pub base_tree_sha256: String,
    pub candidate_tree_sha256: String,
    pub patch_sha256: String,
    pub changes: Vec<FileChange>,
    pub total_diff_lines: usize,
    pub violations: Vec<String>,
}

/// Walk all regular files in `root`, skipping ignored top-level/nested directories.
pub fn snapshot_tree(root: &Path, ignore_dirs: &[String]) -> Result<BTreeMap<String, String>, String> {
    let mut out = BTreeMap::new();
    let ignore: BTreeSet<&str> = ignore_dirs.iter().map(|s| s.as_str()).collect();
    walk_dir(root, root, &ignore, &mut out)?;
    Ok(out)
}

fn walk_dir(
    root: &Path,
    cur: &Path,
    ignore: &BTreeSet<&str>,
    out: &mut BTreeMap<String, String>,
) -> Result<(), String> {
    let entries = fs::read_dir(cur)
        .map_err(|e| format!("failed to read dir {}: {e}", cur.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("dir entry error: {e}"))?;
        let path = entry.path();
        let name = entry.file_name();
        let name_str = name.to_string_lossy();
        let meta = fs::symlink_metadata(&path)
            .map_err(|e| format!("metadata error on {}: {e}", path.display()))?;
        if meta.file_type().is_symlink() {
            return Err(format!(
                "symlink rejected inside managed repo tree: {}",
                path.display()
            ));
        }
        if meta.is_dir() {
            if ignore.contains(name_str.as_ref()) {
                continue;
            }
            walk_dir(root, &path, ignore, out)?;
        } else if meta.is_file() {
            let rel = path
                .strip_prefix(root)
                .map_err(|e| format!("strip_prefix error: {e}"))?;
            let rel_str = normalize_rel(rel)?;
            let digest = hash_file(&path)
                .map_err(|e| format!("hash error on {}: {e}", path.display()))?;
            out.insert(rel_str, digest);
        }
    }
    Ok(())
}

pub fn normalize_rel(p: &Path) -> Result<String, String> {
    let mut parts = Vec::new();
    for c in p.components() {
        match c {
            Component::Normal(s) => parts.push(s.to_string_lossy().into_owned()),
            Component::CurDir => {}
            _ => return Err(format!("illegal path component in {}", p.display())),
        }
    }
    if parts.is_empty() {
        return Err("empty relative path".into());
    }
    Ok(parts.join("/"))
}

pub fn tree_digest(tree: &BTreeMap<String, String>) -> String {
    let mut h = Sha256::new();
    for (rel, digest) in tree {
        h.update(rel.as_bytes());
        h.update(b"\0");
        h.update(digest.as_bytes());
        h.update(b"\n");
    }
    h.finalize_hex()
}

fn path_matches(rel: &str, rule: &str) -> bool {
    let clean = rule.trim_start_matches("./");
    if clean.ends_with('/') {
        rel.starts_with(clean)
    } else {
        rel == clean || rel.starts_with(&format!("{clean}/"))
    }
}

fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// Match a forbidden pattern against newly added text, catching both exact matches
/// AND trivial whitespace/newline evasions (e.g. `unsafe{` or `unsafe\n{` for `"unsafe "`,
/// `system ("sh")` or `system\n("sh")` for `"system("`, `std::process::\nCommand` for `"std::process::Command"`).
fn forbidden_pattern_matches(text: &str, pat: &str) -> bool {
    if pat.is_empty() {
        return false;
    }
    let tb = text.as_bytes();

    // 1. Trailing-space keyword patterns (e.g. `"unsafe "`): match identifier token at word boundaries
    //    so `unsafe{`, `unsafe\n{`, `unsafe(` are caught without false-positiving `is_unsafe`.
    if let Some(kw) = pat.strip_suffix(' ') {
        if !kw.is_empty() && kw.bytes().all(is_ident_byte) {
            let kb = kw.as_bytes();
            let mut pos = 0;
            while let Some(off) = text[pos..].find(kw) {
                let start = pos + off;
                let end = start + kb.len();
                let left_ok = start == 0 || !is_ident_byte(tb[start - 1]);
                let right_ok = end == tb.len() || !is_ident_byte(tb[end]);
                if left_ok && right_ok {
                    return true;
                }
                pos = start + 1;
            }
            return false;
        }
    }

    // 2. Call-prefix patterns ending with `(` (e.g. `"system("`, `"popen("`, `"socket("`):
    //    require left identifier boundary and allow whitespace/newlines before `(`.
    if let Some(callee) = pat.strip_suffix('(') {
        if !callee.is_empty() && callee.bytes().all(|b| is_ident_byte(b) || b == b':') {
            let cb = callee.as_bytes();
            let mut pos = 0;
            while let Some(off) = text[pos..].find(callee) {
                let start = pos + off;
                let end = start + cb.len();
                let left_ok = start == 0 || !is_ident_byte(tb[start - 1]);
                if left_ok {
                    let mut j = end;
                    while j < tb.len() && tb[j].is_ascii_whitespace() {
                        j += 1;
                    }
                    if j < tb.len() && tb[j] == b'(' {
                        return true;
                    }
                }
                pos = start + 1;
            }
            return false;
        }
    }

    if text.contains(pat) {
        return true;
    }

    // 3. Path patterns containing `::` (e.g. `"std::process::Command"`, `"std::net::"`):
    //    collapse whitespace around `::` to catch line-wrapped qualified paths.
    if pat.contains("::") {
        let mut collapsed = String::with_capacity(text.len());
        let mut chars = text.chars().peekable();
        while let Some(ch) = chars.next() {
            if ch.is_ascii_whitespace() {
                // Peek ahead: if next non-ws starts with "::" or collapsed ends with "::", skip ws
                let ends_colon = collapsed.ends_with("::");
                if ends_colon {
                    continue;
                }
                let mut clone_it = chars.clone();
                while let Some(&n) = clone_it.peek() {
                    if n.is_ascii_whitespace() {
                        clone_it.next();
                    } else {
                        break;
                    }
                }
                if clone_it.next() == Some(':') && clone_it.next() == Some(':') {
                    continue;
                }
                collapsed.push(' ');
            } else {
                collapsed.push(ch);
            }
        }
        if collapsed.contains(pat) {
            return true;
        }
    }

    false
}

fn line_delta(old_bytes: &[u8], new_bytes: &[u8]) -> (usize, usize) {
    let old_s = String::from_utf8_lossy(old_bytes);
    let new_s = String::from_utf8_lossy(new_bytes);
    let old_lines: Vec<&str> = old_s.lines().collect();
    let new_lines: Vec<&str> = new_s.lines().collect();
    // Multiset line diff is fast, deterministic, and sufficient for strict diff-budgeting.
    let mut old_counts: BTreeMap<&str, usize> = BTreeMap::new();
    for l in &old_lines {
        *old_counts.entry(*l).or_insert(0) += 1;
    }
    let mut common = 0usize;
    for l in &new_lines {
        if let Some(c) = old_counts.get_mut(*l) {
            if *c > 0 {
                *c -= 1;
                common += 1;
            }
        }
    }
    let added = new_lines.len().saturating_sub(common);
    let removed = old_lines.len().saturating_sub(common);
    (added, removed)
}

pub fn evaluate_scope(
    manifest: &VersoManifest,
    base_root: &Path,
    cand_root: &Path,
) -> Result<ScopeReport, String> {
    let base_tree = snapshot_tree(base_root, &manifest.ignore_dirs)?;
    let cand_tree = snapshot_tree(cand_root, &manifest.ignore_dirs)?;
    let base_tree_sha256 = tree_digest(&base_tree);
    let candidate_tree_sha256 = tree_digest(&cand_tree);

    let mut all_paths: BTreeSet<&String> = BTreeSet::new();
    all_paths.extend(base_tree.keys());
    all_paths.extend(cand_tree.keys());

    let mut changes = Vec::new();
    let mut patch_hasher = Sha256::new();
    let mut total_diff_lines = 0usize;
    let mut violations = Vec::new();

    for rel in all_paths {
        let b = base_tree.get(rel);
        let c = cand_tree.get(rel);
        if b == c {
            continue;
        }
        let status = match (b, c) {
            (None, Some(_)) => "added",
            (Some(_), None) => "deleted",
            (Some(_), Some(_)) => "modified",
            (None, None) => unreachable!(),
        };

        let old_bytes = if b.is_some() {
            fs::read(base_root.join(rel)).unwrap_or_default()
        } else {
            Vec::new()
        };
        let new_bytes = if c.is_some() {
            fs::read(cand_root.join(rel)).unwrap_or_default()
        } else {
            Vec::new()
        };

        patch_hasher.update(status.as_bytes());
        patch_hasher.update(b":");
        patch_hasher.update(rel.as_bytes());
        patch_hasher.update(b"\0");
        patch_hasher.update(hash_bytes(&old_bytes).as_bytes());
        patch_hasher.update(b"->");
        patch_hasher.update(hash_bytes(&new_bytes).as_bytes());
        patch_hasher.update(b"\n");

        let (lines_added, lines_removed) = line_delta(&old_bytes, &new_bytes);
        total_diff_lines += lines_added + lines_removed;

        // 1. Read-only hard deny takes precedence over writable_paths.
        if manifest.read_only_paths.iter().any(|r| path_matches(rel, r)) {
            violations.push(format!("SCOPE_READ_ONLY:{rel}"));
        }
        // 2. Writable allowlist check.
        if !manifest.writable_paths.is_empty()
            && !manifest.writable_paths.iter().any(|w| path_matches(rel, w))
        {
            violations.push(format!("SCOPE_OUT_OF_BOUNDS:{rel}"));
        }
        // 3. Forbidden patterns in newly introduced lines (multiset diff + whitespace/newline evasion check).
        if !manifest.forbidden_patterns.is_empty() && !new_bytes.is_empty() {
            let old_text = String::from_utf8_lossy(&old_bytes);
            let new_text = String::from_utf8_lossy(&new_bytes);
            let mut old_counts: BTreeMap<&str, usize> = BTreeMap::new();
            for l in old_text.lines() {
                *old_counts.entry(l).or_insert(0) += 1;
            }
            let mut added_lines: Vec<&str> = Vec::new();
            for line in new_text.lines() {
                if let Some(c) = old_counts.get_mut(line) {
                    if *c > 0 {
                        *c -= 1;
                        continue;
                    }
                }
                added_lines.push(line);
            }
            if !added_lines.is_empty() {
                let added_joined = added_lines.join("\n");
                for pat in &manifest.forbidden_patterns {
                    if forbidden_pattern_matches(&added_joined, pat.as_str()) {
                        violations.push(format!("FORBIDDEN_PATTERN:{rel}:{pat}"));
                    }
                }
            }
        }

        changes.push(FileChange {
            path: rel.clone(),
            status: status.to_string(),
            base_sha256: b.cloned(),
            candidate_sha256: c.cloned(),
            lines_added,
            lines_removed,
        });
    }

    if changes.is_empty() {
        violations.push("EMPTY_PATCH:no files modified".into());
    }

    // 4. Atomic paired-change enforcement (BW.16).
    let changed_set: BTreeSet<&str> = changes.iter().map(|c| c.path.as_str()).collect();
    for [a, b] in &manifest.atomic_pairs {
        let na = a.trim_start_matches("./");
        let nb = b.trim_start_matches("./");
        let has_a = changed_set.contains(na);
        let has_b = changed_set.contains(nb);
        if has_a != has_b {
            violations.push(format!("ATOMIC_PAIR_INCOMPLETE:{a}<->{b}"));
        }
    }

    // 5. Diff budgets.
    if let Some(max_f) = manifest.max_files_changed {
        if changes.len() > max_f {
            violations.push(format!(
                "MAX_FILES_EXCEEDED:{} > {max_f}",
                changes.len()
            ));
        }
    }
    if let Some(max_l) = manifest.max_diff_lines {
        if total_diff_lines > max_l {
            violations.push(format!(
                "MAX_DIFF_LINES_EXCEEDED:{total_diff_lines} > {max_l}"
            ));
        }
    }

    Ok(ScopeReport {
        base_tree_sha256,
        candidate_tree_sha256,
        patch_sha256: patch_hasher.finalize_hex(),
        changes,
        total_diff_lines,
        violations,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn forbidden_pattern_catches_whitespace_and_newline_evasions_without_fp() {
        // Keyword trailing-space pattern `"unsafe "` catches `unsafe{` and `unsafe\n{`
        assert!(forbidden_pattern_matches("unsafe{ *p }", "unsafe "));
        assert!(forbidden_pattern_matches("unsafe\n{ *p }", "unsafe "));
        assert!(forbidden_pattern_matches("unsafe fn bad()", "unsafe "));
        assert!(!forbidden_pattern_matches("let is_unsafe_mode = true;", "unsafe "));

        // Call-prefix pattern `"system("` catches `system ("sh")` and `system\n("sh")`
        assert!(forbidden_pattern_matches("system (\"sh\");", "system("));
        assert!(forbidden_pattern_matches("system\n(\"sh\");", "system("));
        assert!(!forbidden_pattern_matches("my_system(\"ok\");", "system("));

        // Qualified path pattern catches newline split around `::`
        assert!(forbidden_pattern_matches(
            "std::process::\nCommand::new(\"sh\")",
            "std::process::Command"
        ));
        assert!(forbidden_pattern_matches(
            "use std :: net :: TcpStream;",
            "std::net::"
        ));
    }
}
