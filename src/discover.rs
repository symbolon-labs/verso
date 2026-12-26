//! Zero-flag repository target auto-discovery for `verso probe` (`discover.rs`).
//!
//! Enables `cd any-repo && verso probe` or `verso probe ./path/to/repo` without requiring
//! explicit `--files`, `-I`, or `--rust`/`--zig`/`--python` flags.

use crate::probe::{
    build_handle_graphs, mine_c_typedefs, parse_c_all_functions_with_typedefs, parse_c_functions,
    parse_rust_assoc_functions, parse_rust_functions, parse_rust_impls, resolve_rust_file_exports,
};
use crate::probe_zig::parse_zig_functions;
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LangHint {
    Auto,
    Rust,
    Zig,
    Python,
    C,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DiscoveredTarget {
    Rust {
        repo: PathBuf,
        files: Vec<PathBuf>, // repo-relative paths
    },
    Zig {
        files: Vec<PathBuf>,
    },
    C {
        files: Vec<PathBuf>,
        include_dirs: Vec<PathBuf>,
    },
    Python {
        files: Vec<PathBuf>,
    },
}

fn is_ignored_dir_name(name: &str) -> bool {
    if name.starts_with('.') || name.starts_with("dist-") || name.starts_with("cmake-build-") {
        return true;
    }
    let low = name.to_ascii_lowercase();
    matches!(
        low.as_str(),
        "target"
            | "build"
            | "out"
            | "dist"
            | "node_modules"
            | "vendor"
            | "third_party"
            | "thirdparty"
            | "deps"
            | "external"
            | "submodules"
            | "zig-out"
            | "zig-cache"
            | "test"
            | "tests"
            | "testing"
            | "testing-tools"
            | "test-tools"
            | "scripts"
            | "unittest"
            | "unittests"
            | "spec"
            | "specs"
            | "fuzz"
            | "fuzzing"
            | "bench"
            | "benches"
            | "benchmarks"
            | "example"
            | "examples"
            | "sample"
            | "samples"
            | "demo"
            | "demos"
            | "docs"
            | "doc"
            | "programs"
            | "tools"
            | "cli"
            | "cmd"
            | "bin"
            | "contrib"
            | "cmake"
            | "__pycache__"
            | "venv"
            | "env"
    )
}

fn is_test_or_example_stem(stem: &str) -> bool {
    let low = stem.to_ascii_lowercase();
    low == "test"
        || low == "tests"
        || low == "unit_test"
        || low == "unittest"
        || low == "bench"
        || low == "benchmark"
        || low == "example"
        || low == "sample"
        || low == "setup"
        || low == "conftest"
        || low.starts_with("test_")
        || low.starts_with("test-")
        || low.starts_with("bench_")
        || low.starts_with("example_")
        || low.starts_with("fuzz_")
        || low.ends_with("_test")
        || low.ends_with("-test")
        || low.ends_with("_tests")
        || low.ends_with("_bench")
        || low.ends_with("_example")
        || low.ends_with("_fuzz")
        || low.ends_with("_main")
}

/// Detect whether a C/C++ file defines an unconditional top-level `main(...) {` entrypoint
/// (outside `#ifdef` / `#if` guards such as `#ifdef KE_MAIN`) so auto-discovery skips CLI tools.
pub fn c_source_defines_main(src: &str) -> bool {
    let mut pp_depth = 0usize;
    let mut brace_depth = 0usize;
    let mut in_block_comment = false;
    let mut pending_main_paren = false;

    for raw_line in src.lines() {
        let trimmed = raw_line.trim();
        if !in_block_comment {
            if trimmed.starts_with("#if") {
                pp_depth += 1;
                continue;
            }
            if trimmed.starts_with("#endif") {
                pp_depth = pp_depth.saturating_sub(1);
                continue;
            }
            if trimmed.starts_with('#') {
                continue;
            }
        }
        // Strip comments & string literals from this line
        let bytes = raw_line.as_bytes();
        let mut clean = String::with_capacity(bytes.len());
        let mut i = 0;
        let mut in_q: Option<u8> = None;
        while i < bytes.len() {
            if in_block_comment {
                if i + 1 < bytes.len() && bytes[i] == b'*' && bytes[i + 1] == b'/' {
                    in_block_comment = false;
                    i += 2;
                } else {
                    i += 1;
                }
                continue;
            }
            if let Some(q) = in_q {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    i += 2;
                    continue;
                }
                if bytes[i] == q {
                    in_q = None;
                }
                i += 1;
                continue;
            }
            if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
                in_block_comment = true;
                i += 2;
                continue;
            }
            if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'/' {
                break;
            }
            if bytes[i] == b'"' || bytes[i] == b'\'' {
                in_q = Some(bytes[i]);
                i += 1;
                continue;
            }
            clean.push(bytes[i] as char);
            i += 1;
        }

        if pp_depth == 0 && brace_depth == 0 {
            let ct = clean.trim();
            if pending_main_paren {
                if ct.starts_with('{') {
                    return true;
                }
                if ct.contains(';') {
                    pending_main_paren = false;
                }
            }
            if let Some(pos) = ct.find("main") {
                let before_ok = pos == 0
                    || !(ct.as_bytes()[pos - 1].is_ascii_alphanumeric()
                        || ct.as_bytes()[pos - 1] == b'_');
                let after = ct[pos + 4..].trim_start();
                if before_ok && after.starts_with('(') && !ct.contains(';') {
                    if ct.contains('{') {
                        return true;
                    }
                    if after.contains(')') {
                        pending_main_paren = true;
                    }
                }
            }
        }
        for ch in clean.chars() {
            match ch {
                '{' => brace_depth += 1,
                '}' => brace_depth = brace_depth.saturating_sub(1),
                _ => {}
            }
        }
    }
    false
}

fn walk_files(dir: &Path, depth: usize, max_depth: usize, out: &mut Vec<PathBuf>) {
    if depth > max_depth {
        return;
    }
    let Ok(rd) = fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<PathBuf> = rd.filter_map(|e| e.ok().map(|x| x.path())).collect();
    entries.sort();
    for p in entries {
        let Some(name) = p.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        if p.is_dir() {
            if !is_ignored_dir_name(name) {
                walk_files(&p, depth + 1, max_depth, out);
            }
        } else if p.is_file() {
            out.push(p);
        }
    }
}

/// Walk up parent directories from a `.rs` file to locate its enclosing Cargo crate root.
pub fn find_cargo_root_for_file(file: &Path) -> Option<PathBuf> {
    let canon = fs::canonicalize(file).unwrap_or_else(|_| file.to_path_buf());
    let mut cur = canon.parent();
    while let Some(d) = cur {
        if d.join("Cargo.toml").is_file() {
            return Some(d.to_path_buf());
        }
        cur = d.parent();
    }
    None
}

fn discover_rust_in_crate(crate_dir: &Path) -> Option<DiscoveredTarget> {
    let src_dir = crate_dir.join("src");
    if !crate_dir.join("Cargo.toml").is_file() || !src_dir.is_dir() {
        return None;
    }
    let mut all = Vec::new();
    walk_files(&src_dir, 0, 5, &mut all);
    let mut files = Vec::new();
    for p in all {
        if p.extension().and_then(|e| e.to_str()) != Some("rs") {
            continue;
        }
        if let Some(stem) = p.file_stem().and_then(|s| s.to_str()) {
            if is_test_or_example_stem(stem) {
                continue;
            }
        }
        let Ok(rel) = p.strip_prefix(crate_dir) else {
            continue;
        };
        let rel_str = rel.to_string_lossy().replace('\\', "/");
        if resolve_rust_file_exports(crate_dir, &rel_str).is_none() {
            continue;
        }
        let Ok(src) = fs::read_to_string(&p) else {
            continue;
        };
        if !parse_rust_functions("", &src).is_empty()
            || !parse_rust_impls("", &src).is_empty()
            || !parse_rust_assoc_functions("", &src).is_empty()
        {
            files.push(rel.to_path_buf());
        }
    }
    if files.is_empty() {
        None
    } else {
        files.truncate(16);
        Some(DiscoveredTarget::Rust {
            repo: crate_dir.to_path_buf(),
            files,
        })
    }
}

fn discover_rust(root: &Path) -> Option<DiscoveredTarget> {
    if let Some(t) = discover_rust_in_crate(root) {
        return Some(t);
    }
    // Check workspace member subdirectories (depth 1..2) when root Cargo.toml is a virtual workspace
    if root.join("Cargo.toml").is_file() {
        let Ok(rd) = fs::read_dir(root) else {
            return None;
        };
        let mut subdirs: Vec<PathBuf> = rd
            .filter_map(|e| e.ok().map(|x| x.path()))
            .filter(|p| {
                p.is_dir()
                    && p.file_name()
                        .and_then(|n| n.to_str())
                        .map(|n| !is_ignored_dir_name(n))
                        .unwrap_or(false)
            })
            .collect();
        subdirs.sort();
        for sd in subdirs {
            if let Some(t) = discover_rust_in_crate(&sd) {
                return Some(t);
            }
            if let Ok(rd2) = fs::read_dir(&sd) {
                let mut sub2: Vec<PathBuf> = rd2
                    .filter_map(|e| e.ok().map(|x| x.path()))
                    .filter(|p| p.is_dir())
                    .collect();
                sub2.sort();
                for sd2 in sub2 {
                    if let Some(t) = discover_rust_in_crate(&sd2) {
                        return Some(t);
                    }
                }
            }
        }
    }
    None
}

fn discover_zig(root: &Path) -> Option<DiscoveredTarget> {
    let mut all = Vec::new();
    walk_files(root, 0, 4, &mut all);
    let mut files = Vec::new();
    for p in all {
        if p.extension().and_then(|e| e.to_str()) != Some("zig") {
            continue;
        }
        let Some(fname) = p.file_name().and_then(|s| s.to_str()) else {
            continue;
        };
        if fname == "build.zig" {
            continue;
        }
        if let Some(stem) = p.file_stem().and_then(|s| s.to_str()) {
            if is_test_or_example_stem(stem) {
                continue;
            }
        }
        let Ok(src) = fs::read_to_string(&p) else {
            continue;
        };
        if !parse_zig_functions(&src, 0).is_empty() {
            files.push(p);
        }
    }
    if files.is_empty() {
        None
    } else {
        files.truncate(8);
        Some(DiscoveredTarget::Zig { files })
    }
}

fn discover_c(root: &Path) -> Option<DiscoveredTarget> {
    let mut all = Vec::new();
    walk_files(root, 0, 4, &mut all);

    let mut include_dirs: BTreeSet<PathBuf> = BTreeSet::new();
    for sub in ["include", "inc", "src", "lib", "."] {
        let d = root.join(sub);
        if d.is_dir() {
            include_dirs.insert(d);
        }
    }

    let mut c_cands = Vec::new();
    for p in &all {
        let ext = p.extension().and_then(|e| e.to_str()).unwrap_or("");
        if matches!(ext, "h" | "hpp" | "hh" | "hxx") {
            if let Some(parent) = p.parent() {
                include_dirs.insert(parent.to_path_buf());
            }
            continue;
        }
        if !matches!(ext, "c" | "cpp" | "cc" | "cxx") {
            continue;
        }
        if let Some(stem) = p.file_stem().and_then(|s| s.to_str()) {
            if is_test_or_example_stem(stem) {
                continue;
            }
        }
        let Ok(src) = fs::read_to_string(p) else {
            continue;
        };
        if c_source_defines_main(&src) {
            continue;
        }
        if let Some(parent) = p.parent() {
            include_dirs.insert(parent.to_path_buf());
        }
        c_cands.push((p.clone(), src));
    }
    if c_cands.is_empty() {
        return None;
    }

    let inc_vec: Vec<PathBuf> = include_dirs.into_iter().collect();
    let paths_only: Vec<PathBuf> = c_cands.iter().map(|(p, _)| p.clone()).collect();
    let tmap = mine_c_typedefs(&paths_only, &inc_vec);

    let mut probeable_files = Vec::new();
    for (p, src) in &c_cands {
        let stateless = !parse_c_functions(src).is_empty();
        let all_sigs = parse_c_all_functions_with_typedefs(src, &tmap);
        let has_graph = !build_handle_graphs(&all_sigs).is_empty();
        if stateless || has_graph {
            probeable_files.push(p.clone());
        }
    }
    if probeable_files.is_empty() {
        // Check if multiple files together form a handle graph (e.g. split constructor/consumer files)
        let mut combined = Vec::new();
        for (_, src) in &c_cands {
            combined.extend(parse_c_all_functions_with_typedefs(src, &tmap));
        }
        if build_handle_graphs(&combined).is_empty() {
            return None;
        }
        probeable_files = paths_only;
    }
    // Prioritize src/ and lib/ files before root/other files
    probeable_files.sort_by_key(|p| {
        let rel = p.strip_prefix(root).unwrap_or(p);
        let s = rel.to_string_lossy();
        let prio = if s.starts_with("src/") || s.starts_with("lib/") {
            0u8
        } else if !s.contains('/') {
            1u8
        } else {
            2u8
        };
        (prio, s.into_owned())
    });
    probeable_files.truncate(12);

    Some(DiscoveredTarget::C {
        files: probeable_files,
        include_dirs: inc_vec,
    })
}

fn discover_python(root: &Path) -> Option<DiscoveredTarget> {
    let mut all = Vec::new();
    walk_files(root, 0, 4, &mut all);
    let mut files = Vec::new();
    for p in all {
        if p.extension().and_then(|e| e.to_str()) != Some("py") {
            continue;
        }
        if let Some(stem) = p.file_stem().and_then(|s| s.to_str()) {
            if is_test_or_example_stem(stem) || stem == "__init__" {
                continue;
            }
        }
        let Ok(src) = fs::read_to_string(&p) else {
            continue;
        };
        let has_def = src.lines().any(|l| {
            l.strip_prefix("def ")
                .map(|r| !r.starts_with('_'))
                .unwrap_or(false)
        });
        if has_def {
            files.push(p);
        }
    }
    if files.is_empty() {
        None
    } else {
        files.truncate(12);
        Some(DiscoveredTarget::Python { files })
    }
}

/// Automatically discover probeable targets in `root` respecting any explicit `LangHint`.
pub fn discover_repo_targets(root: &Path, hint: LangHint) -> Result<DiscoveredTarget, String> {
    let root = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    if !root.is_dir() {
        return Err(format!("target directory does not exist: {}", root.display()));
    }
    match hint {
        LangHint::Rust => discover_rust(&root).ok_or_else(|| {
            format!(
                "no probeable Rust pub fn / impl targets found under {} (pass --files <src/foo.rs> explicitly)",
                root.display()
            )
        }),
        LangHint::Zig => discover_zig(&root).ok_or_else(|| {
            format!(
                "no probeable Zig pub fn targets found under {} (pass --files <src/foo.zig> explicitly)",
                root.display()
            )
        }),
        LangHint::Python => discover_python(&root).ok_or_else(|| {
            format!(
                "no probeable Python modules found under {} (pass --files <foo.py> explicitly)",
                root.display()
            )
        }),
        LangHint::C => discover_c(&root).ok_or_else(|| {
            format!(
                "no probeable C/C++ files found under {} (pass --files <foo.c> explicitly)",
                root.display()
            )
        }),
        LangHint::Auto => {
            if root.join("Cargo.toml").is_file() {
                return discover_rust(&root).ok_or_else(|| {
                    format!(
                        "Cargo.toml found in {}, but no probeable Rust pub fn / impl targets were discovered (pass --files <src/foo.rs> or --c/--zig/--python explicitly)",
                        root.display()
                    )
                });
            }
            if root.join("build.zig").is_file() {
                if let Some(t) = discover_zig(&root) {
                    return Ok(t);
                }
            }
            if let Some(t) = discover_c(&root) {
                return Ok(t);
            }
            if let Some(t) = discover_rust(&root) {
                return Ok(t);
            }
            if let Some(t) = discover_zig(&root) {
                return Ok(t);
            }
            if let Some(t) = discover_python(&root) {
                return Ok(t);
            }
            Err(format!(
                "no probeable C/C++, Rust, Zig, or Python files found in {} (pass --files <path> explicitly)",
                root.display()
            ))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn detects_unconditional_main_but_allows_ifdef_guarded_main() {
        let cli_src = r#"
            #include <stdio.h>
            int helper(int x) { return x + 1; }
            int main(int argc, char **argv) {
                (void)argc; (void)argv;
                return helper(1);
            }
        "#;
        assert!(c_source_defines_main(cli_src));

        let lib_with_ifdef_main = r#"
            int parse_expr(const char *s) { return s ? 1 : 0; }
            #ifdef KE_MAIN
            int main(void) { return parse_expr("1"); }
            #endif
        "#;
        assert!(!c_source_defines_main(lib_with_ifdef_main));

        let comment_only = "/* int main(void) { return 0; } */\nint ok(int x) { return x; }\n";
        assert!(!c_source_defines_main(comment_only));
    }
}
