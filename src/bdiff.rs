//! Old-vs-new semantic & behavioral regression diffing (`verso bdiff`).
//!
//! Runs the zero-test differential & sanitizer probe engine on BOTH the base tree (e.g. `HEAD`
//! or original file) and candidate tree (working tree, staged index, overlay, or unified diff)
//! using identical deterministic inputs inside the OS sandbox, then reports:
//!   - concrete `input : base_output -> candidate_output` behavioral transitions,
//!   - newly introduced faults (`NEW_FAULT`: UB, ASan crash, `-O0 != -O2`, panic, NaN),
//!   - eliminated faults (`FIXED_FAULT`: bugs present in base and fixed in candidate),
//!   - persisting faults.

use crate::cage::{find_c_units_for_headers, is_c_header_rel, is_c_source_rel};
use crate::git::{extract_head_tree, extract_staged_tree};
use crate::json::Json;
use crate::probe::{
    build_handle_graphs, mine_c_typedefs, parse_c_all_functions_with_typedefs, parse_c_functions,
    parse_rust_assoc_functions, parse_rust_functions, parse_rust_impls, run_c_probe_with_backend,
    run_rust_probe_filtered, CcBackend, ProbeFinding, ProbeReport,
};
use crate::probe_py::run_python_probe;
use crate::probe_zig::{parse_zig_functions, run_zig_probe};
use crate::runner::{apply_overlay, apply_unified_diff, copy_tree, CandidateSource};
use crate::scope::snapshot_tree;
use crate::sha256::hash_bytes;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

#[derive(Debug, Clone)]
pub struct BehaviorDelta {
    pub function: String,
    pub input: String,
    pub base_output: String,
    pub candidate_output: String,
}

#[derive(Debug, Clone)]
pub struct BDiffReport {
    pub kind: String,
    pub functions: Vec<String>,
    pub common_inputs: usize,
    pub unchanged_count: usize,
    pub changed_count: usize,
    pub changes: Vec<BehaviorDelta>,
    pub new_faults: Vec<ProbeFinding>,
    pub fixed_faults: Vec<ProbeFinding>,
    pub persisting_faults: Vec<ProbeFinding>,
    pub base_passed: bool,
    pub candidate_passed: bool,
    pub report_sha256: String,
}

fn default_ignore_dirs() -> Vec<String> {
    vec![
        ".git".into(),
        "target".into(),
        "node_modules".into(),
        "__pycache__".into(),
        ".verso-work".into(),
        ".verso-receipts".into(),
    ]
}

fn primary_results(report: &ProbeReport) -> &BTreeMap<usize, (String, String)> {
    if matches!(report.kind.as_str(), "c" | "cpp") {
        if let Some(p) = report.profiles.iter().find(|p| p.name.ends_with("_O0")) {
            return &p.results;
        }
    }
    let pref = match report.kind.as_str() {
        "python" => "python3_sandboxed",
        "zig" => "zig_ReleaseSafe",
        _ => "cargo_debug",
    };
    if let Some(p) = report.profiles.iter().find(|p| p.name == pref) {
        return &p.results;
    }
    report
        .profiles
        .first()
        .map(|p| &p.results)
        .expect("probe report always has profiles")
}

fn fault_key(f: &ProbeFinding) -> String {
    format!("{}:{}", f.function, f.kind)
}

fn parse_py_top_level_defs(src: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for line in src.lines() {
        if let Some(rest) = line.strip_prefix("def ") {
            if let Some(open) = rest.find('(') {
                let name = rest[..open].trim();
                if !name.is_empty()
                    && !name.starts_with('_')
                    && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                {
                    out.insert(name.to_string());
                }
            }
        }
    }
    out
}

pub(crate) fn compare_probe_reports(base: &ProbeReport, cand: &ProbeReport) -> BDiffReport {
    let base_map = primary_results(base);
    let cand_map = primary_results(cand);

    // Index deterministic candidate outputs by canonical input string so function reordering,
    // added/removed helper functions, or shifted mined-literal tables never misalign base vs cand!
    let mut cand_by_inp: BTreeMap<&str, &str> = BTreeMap::new();
    for (&cid, (inp, cv)) in cand_map {
        if (cid % 10000) >= 5000 {
            continue;
        }
        cand_by_inp.entry(inp.as_str()).or_insert(cv.as_str());
    }

    let mut common_inputs = 0usize;
    let mut unchanged_count = 0usize;
    let mut changed_count = 0usize;
    let mut changes = Vec::new();
    let mut seen_inputs: BTreeSet<&str> = BTreeSet::new();

    for (&cid, (inp, bv)) in base_map {
        // Align on deterministic inputs (< 5000 offset per fn); evolved paths still checked for faults.
        if (cid % 10000) >= 5000 {
            continue;
        }
        if !seen_inputs.insert(inp.as_str()) {
            continue;
        }
        let matched_cv = cand_map
            .get(&cid)
            .and_then(|(cinp, cv)| if cinp == inp { Some(cv.as_str()) } else { None })
            .or_else(|| cand_by_inp.get(inp.as_str()).copied());

        if let Some(cv) = matched_cv {
            common_inputs += 1;
            if bv.as_str() == cv {
                unchanged_count += 1;
            } else {
                changed_count += 1;
                let fname = inp.split('(').next().unwrap_or("<fn>").to_string();
                changes.push(BehaviorDelta {
                    function: fname,
                    input: inp.clone(),
                    base_output: bv.clone(),
                    candidate_output: cv.to_string(),
                });
            }
        }
    }

    let base_keys: BTreeSet<String> = base.findings.iter().map(fault_key).collect();
    let cand_keys: BTreeSet<String> = cand.findings.iter().map(fault_key).collect();

    let mut new_faults = Vec::new();
    let mut persisting_faults = Vec::new();
    let mut seen_new = BTreeSet::new();
    let mut seen_pers = BTreeSet::new();

    for f in &cand.findings {
        let k = fault_key(f);
        if !base_keys.contains(&k) {
            if seen_new.insert(k) {
                new_faults.push(f.clone());
            }
        } else if seen_pers.insert(k) {
            persisting_faults.push(f.clone());
        }
    }

    let mut fixed_faults = Vec::new();
    let mut seen_fixed = BTreeSet::new();
    for f in &base.findings {
        let k = fault_key(f);
        if !cand_keys.contains(&k) && seen_fixed.insert(k) {
            fixed_faults.push(f.clone());
        }
    }

    let digest_in = format!(
        "{}:{:?}:{}:{}:{}:{}:{}",
        cand.kind,
        cand.functions,
        common_inputs,
        changed_count,
        new_faults.len(),
        fixed_faults.len(),
        persisting_faults.len()
    );

    BDiffReport {
        kind: cand.kind.clone(),
        functions: cand.functions.clone(),
        common_inputs,
        unchanged_count,
        changed_count,
        changes,
        new_faults,
        fixed_faults,
        persisting_faults,
        base_passed: base.passed,
        candidate_passed: cand.passed,
        report_sha256: hash_bytes(digest_in.as_bytes()),
    }
}

/// Compare two concrete C/C++ source files (old vs new) semantically inside the OS sandbox.
pub fn run_bdiff_c_files(
    old_file: &Path,
    new_file: &Path,
    include_dirs: &[PathBuf],
    backend: CcBackend,
) -> Result<BDiffReport, String> {
    let old_src = fs::read_to_string(old_file)
        .map_err(|e| format!("failed to read {}: {e}", old_file.display()))?;
    let new_src = fs::read_to_string(new_file)
        .map_err(|e| format!("failed to read {}: {e}", new_file.display()))?;

    let old_fns: BTreeSet<String> = parse_c_functions(&old_src)
        .into_iter()
        .map(|s| s.name)
        .collect();
    let new_fns: BTreeSet<String> = parse_c_functions(&new_src)
        .into_iter()
        .map(|s| s.name)
        .collect();
    let common: BTreeSet<String> = old_fns.intersection(&new_fns).cloned().collect();
    if common.is_empty() {
        return Err("no common probeable C functions between --old and --new".into());
    }

    let mut old_incs = include_dirs.to_vec();
    if let Some(p) = old_file.parent() {
        if !p.as_os_str().is_empty() {
            old_incs.push(p.to_path_buf());
        }
    }
    let mut new_incs = include_dirs.to_vec();
    if let Some(p) = new_file.parent() {
        if !p.as_os_str().is_empty() {
            new_incs.push(p.to_path_buf());
        }
    }

    let (base_res, cand_res) = std::thread::scope(|s| {
        let h_base = s.spawn(|| {
            run_c_probe_with_backend(&[old_file.to_path_buf()], &old_incs, Some(&common), backend)
        });
        let h_cand = s.spawn(|| {
            run_c_probe_with_backend(&[new_file.to_path_buf()], &new_incs, Some(&common), backend)
        });
        (
            h_base
                .join()
                .unwrap_or_else(|_| Err("bdiff base thread panicked".into())),
            h_cand
                .join()
                .unwrap_or_else(|_| Err("bdiff candidate thread panicked".into())),
        )
    });
    let base_rep = base_res?;
    let cand_rep = cand_res?;
    Ok(compare_probe_reports(&base_rep, &cand_rep))
}

/// Compare two Zig source files (old vs new) semantically inside the OS sandbox.
pub fn run_bdiff_zig_files(old_file: &Path, new_file: &Path) -> Result<BDiffReport, String> {
    let old_src = fs::read_to_string(old_file)
        .map_err(|e| format!("failed to read {}: {e}", old_file.display()))?;
    let new_src = fs::read_to_string(new_file)
        .map_err(|e| format!("failed to read {}: {e}", new_file.display()))?;
    let old_fns: BTreeSet<String> = parse_zig_functions(&old_src, 0)
        .into_iter()
        .map(|s| s.name)
        .collect();
    let new_fns: BTreeSet<String> = parse_zig_functions(&new_src, 0)
        .into_iter()
        .map(|s| s.name)
        .collect();
    let common: BTreeSet<String> = old_fns.intersection(&new_fns).cloned().collect();
    if common.is_empty() {
        return Err("no common probeable Zig functions between --old and --new".into());
    }
    let (base_res, cand_res) = std::thread::scope(|s| {
        let h_base = s.spawn(|| run_zig_probe(&[old_file.to_path_buf()], Some(&common)));
        let h_cand = s.spawn(|| run_zig_probe(&[new_file.to_path_buf()], Some(&common)));
        (
            h_base
                .join()
                .unwrap_or_else(|_| Err("bdiff base thread panicked".into())),
            h_cand
                .join()
                .unwrap_or_else(|_| Err("bdiff candidate thread panicked".into())),
        )
    });
    let base_rep = base_res?;
    let cand_rep = cand_res?;
    Ok(compare_probe_reports(&base_rep, &cand_rep))
}

/// Compare two Python source files (old vs new) semantically inside the OS sandbox.
pub fn run_bdiff_py_files(old_file: &Path, new_file: &Path) -> Result<BDiffReport, String> {
    let old_src = fs::read_to_string(old_file)
        .map_err(|e| format!("failed to read {}: {e}", old_file.display()))?;
    let new_src = fs::read_to_string(new_file)
        .map_err(|e| format!("failed to read {}: {e}", new_file.display()))?;
    let old_fns = parse_py_top_level_defs(&old_src);
    let new_fns = parse_py_top_level_defs(&new_src);
    let common: BTreeSet<String> = old_fns.intersection(&new_fns).cloned().collect();
    let filter = if common.is_empty() { None } else { Some(&common) };
    let (base_res, cand_res) = std::thread::scope(|s| {
        let h_base = s.spawn(|| run_python_probe(&[old_file.to_path_buf()], filter));
        let h_cand = s.spawn(|| run_python_probe(&[new_file.to_path_buf()], filter));
        (
            h_base
                .join()
                .unwrap_or_else(|_| Err("bdiff base thread panicked".into())),
            h_cand
                .join()
                .unwrap_or_else(|_| Err("bdiff candidate thread panicked".into())),
        )
    });
    let base_rep = base_res?;
    let cand_rep = cand_res?;
    Ok(compare_probe_reports(&base_rep, &cand_rep))
}

/// Compare base vs candidate across a repository (`--git`, `--staged`, `--overlay`, `--patch`, `--candidate`).
pub fn run_bdiff_repo(
    repo_root: &Path,
    source: &CandidateSource,
    extra_includes: &[PathBuf],
    shared_target_dir: Option<&Path>,
) -> Result<BDiffReport, String> {
    let real_repo = fs::canonicalize(repo_root)
        .map_err(|e| format!("invalid repo path {}: {e}", repo_root.display()))?;
    let ignore_vec = default_ignore_dirs();
    let ignore_set: BTreeSet<&str> = ignore_vec.iter().map(|s| s.as_str()).collect();

    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let stage = std::env::temp_dir().join(format!("verso-bdiff-{}-{nonce}", std::process::id()));
    let stage_base = stage.join("base");
    let stage_cand = stage.join("cand");
    fs::create_dir_all(&stage).map_err(|e| e.to_string())?;

    let res = (|| -> Result<BDiffReport, String> {
        let base_root = match source {
            CandidateSource::Overlay(ov) => {
                copy_tree(&real_repo, &stage_cand, &ignore_set)?;
                apply_overlay(ov, &stage_cand)?;
                real_repo.clone()
            }
            CandidateSource::UnifiedDiff(patch_path) => {
                copy_tree(&real_repo, &stage_cand, &ignore_set)?;
                apply_unified_diff(patch_path, &stage_cand)?;
                real_repo.clone()
            }
            CandidateSource::CandidateDir(cdir) => {
                copy_tree(cdir, &stage_cand, &ignore_set)?;
                real_repo.clone()
            }
            CandidateSource::GitWorktree => {
                extract_head_tree(&real_repo, &stage_base)?;
                copy_tree(&real_repo, &stage_cand, &ignore_set)?;
                stage_base.clone()
            }
            CandidateSource::GitStaged => {
                extract_head_tree(&real_repo, &stage_base)?;
                extract_staged_tree(&real_repo, &stage_cand)?;
                stage_base.clone()
            }
        };

        let base_snap = snapshot_tree(&base_root, &ignore_vec)?;
        let cand_snap = snapshot_tree(&stage_cand, &ignore_vec)?;

        let mut changed_c: Vec<String> = Vec::new();
        let mut changed_c_set: BTreeSet<String> = BTreeSet::new();
        let mut changed_headers: Vec<String> = Vec::new();
        let mut changed_rs: Vec<String> = Vec::new();
        let mut changed_py: Vec<String> = Vec::new();
        let mut changed_zig: Vec<String> = Vec::new();

        for (rel, cand_hash) in &cand_snap {
            let changed = match base_snap.get(rel) {
                Some(base_hash) => base_hash != cand_hash,
                None => false, // bdiff requires function to exist in both base and candidate
            };
            if !changed {
                continue;
            }
            if rel.starts_with("tests/") || rel.contains("/tests/") {
                continue;
            }
            if is_c_source_rel(rel) {
                if changed_c_set.insert(rel.clone()) {
                    changed_c.push(rel.clone());
                }
            } else if is_c_header_rel(rel) {
                changed_headers.push(rel.clone());
            } else if rel.ends_with(".rs") {
                changed_rs.push(rel.clone());
            } else if rel.ends_with(".py") {
                changed_py.push(rel.clone());
            } else if rel.ends_with(".zig") {
                changed_zig.push(rel.clone());
            }
        }
        if !changed_headers.is_empty() {
            for unit in find_c_units_for_headers(&stage_cand, &cand_snap, &changed_headers) {
                if base_snap.contains_key(&unit) && changed_c_set.insert(unit.clone()) {
                    changed_c.push(unit);
                }
            }
        }

        if !changed_c.is_empty() {
            let base_files: Vec<PathBuf> = changed_c.iter().map(|r| base_root.join(r)).collect();
            let cand_files: Vec<PathBuf> = changed_c.iter().map(|r| stage_cand.join(r)).collect();

            let mut base_incs = extra_includes.to_vec();
            let mut cand_incs = extra_includes.to_vec();
            for sub in ["src", "include", "."] {
                let bp = base_root.join(sub);
                if bp.is_dir() {
                    base_incs.push(bp);
                }
                let cp = stage_cand.join(sub);
                if cp.is_dir() {
                    cand_incs.push(cp);
                }
            }

            let collect_c_names = |files: &[PathBuf], incs: &[PathBuf]| -> BTreeSet<String> {
                let mut set = BTreeSet::new();
                let tmap = mine_c_typedefs(files, incs);
                let mut all_sigs = Vec::new();
                for f in files {
                    if let Ok(src) = fs::read_to_string(f) {
                        for s in parse_c_functions(&src) {
                            set.insert(s.name);
                        }
                        all_sigs.extend(parse_c_all_functions_with_typedefs(&src, &tmap));
                    }
                }
                for g in build_handle_graphs(&all_sigs) {
                    for nm in g.all_function_names() {
                        set.insert(nm);
                    }
                }
                set
            };
            let base_fns = collect_c_names(&base_files, &base_incs);
            let cand_fns = collect_c_names(&cand_files, &cand_incs);
            let common: BTreeSet<String> = base_fns.intersection(&cand_fns).cloned().collect();
            if common.is_empty() {
                return Err(format!(
                    "no common probeable C functions found in modified files: {}",
                    changed_c.join(", ")
                ));
            }

            let (base_res, cand_res) = std::thread::scope(|s| {
                let h_base = s.spawn(|| {
                    run_c_probe_with_backend(
                        &base_files,
                        &base_incs,
                        Some(&common),
                        CcBackend::Auto,
                    )
                });
                let h_cand = s.spawn(|| {
                    run_c_probe_with_backend(
                        &cand_files,
                        &cand_incs,
                        Some(&common),
                        CcBackend::Auto,
                    )
                });
                (
                    h_base
                        .join()
                        .unwrap_or_else(|_| Err("bdiff base thread panicked".into())),
                    h_cand
                        .join()
                        .unwrap_or_else(|_| Err("bdiff candidate thread panicked".into())),
                )
            });
            let base_rep = base_res?;
            let cand_rep = cand_res?;
            return Ok(compare_probe_reports(&base_rep, &cand_rep));
        }

        if !changed_rs.is_empty() && base_root.join("Cargo.toml").is_file() {
            let rs_paths: Vec<PathBuf> = changed_rs.iter().map(PathBuf::from).collect();
            let collect_rs_names = |root_p: &Path| -> BTreeSet<String> {
                let mut set = BTreeSet::new();
                for r in &changed_rs {
                    if let Ok(src) = fs::read_to_string(root_p.join(r)) {
                        for s in parse_rust_functions("", &src) {
                            set.insert(s.name);
                        }
                        for (tname, s) in parse_rust_assoc_functions("", &src) {
                            set.insert(format!("{tname}::{}", s.name));
                        }
                        for imp in parse_rust_impls("", &src) {
                            for m in imp.methods {
                                set.insert(format!("{}::{}", imp.type_name, m.name));
                            }
                        }
                    }
                }
                set
            };
            let common_rs: BTreeSet<String> = collect_rs_names(&base_root)
                .intersection(&collect_rs_names(&stage_cand))
                .cloned()
                .collect();
            let filter = if common_rs.is_empty() {
                None
            } else {
                Some(&common_rs)
            };
            let (base_rep, cand_rep) = if shared_target_dir.is_none() {
                let (br, cr) = std::thread::scope(|s| {
                    let hb = s.spawn(|| run_rust_probe_filtered(&base_root, &rs_paths, None, filter));
                    let hc = s.spawn(|| run_rust_probe_filtered(&stage_cand, &rs_paths, None, filter));
                    (
                        hb.join().unwrap_or_else(|_| Err("bdiff rust base thread panicked".into())),
                        hc.join().unwrap_or_else(|_| Err("bdiff rust cand thread panicked".into())),
                    )
                });
                (br?, cr?)
            } else {
                (
                    run_rust_probe_filtered(&base_root, &rs_paths, shared_target_dir, filter)?,
                    run_rust_probe_filtered(&stage_cand, &rs_paths, shared_target_dir, filter)?,
                )
            };
            return Ok(compare_probe_reports(&base_rep, &cand_rep));
        }

        if !changed_py.is_empty() {
            let base_files: Vec<PathBuf> = changed_py.iter().map(|r| base_root.join(r)).collect();
            let cand_files: Vec<PathBuf> = changed_py.iter().map(|r| stage_cand.join(r)).collect();
            let mut base_fns = BTreeSet::new();
            for bf in &base_files {
                if let Ok(src) = fs::read_to_string(bf) {
                    base_fns.extend(parse_py_top_level_defs(&src));
                }
            }
            let mut cand_fns = BTreeSet::new();
            for cf in &cand_files {
                if let Ok(src) = fs::read_to_string(cf) {
                    cand_fns.extend(parse_py_top_level_defs(&src));
                }
            }
            let common: BTreeSet<String> = base_fns.intersection(&cand_fns).cloned().collect();
            let filter = if common.is_empty() { None } else { Some(&common) };
            let (base_res, cand_res) = std::thread::scope(|s| {
                let h_base = s.spawn(|| run_python_probe(&base_files, filter));
                let h_cand = s.spawn(|| run_python_probe(&cand_files, filter));
                (
                    h_base
                        .join()
                        .unwrap_or_else(|_| Err("bdiff base thread panicked".into())),
                    h_cand
                        .join()
                        .unwrap_or_else(|_| Err("bdiff candidate thread panicked".into())),
                )
            });
            let base_rep = base_res?;
            let cand_rep = cand_res?;
            return Ok(compare_probe_reports(&base_rep, &cand_rep));
        }

        if !changed_zig.is_empty() {
            let base_files: Vec<PathBuf> = changed_zig.iter().map(|r| base_root.join(r)).collect();
            let cand_files: Vec<PathBuf> = changed_zig.iter().map(|r| stage_cand.join(r)).collect();
            let mut base_fns = BTreeSet::new();
            for bf in &base_files {
                if let Ok(src) = fs::read_to_string(bf) {
                    for sig in parse_zig_functions(&src, 0) {
                        base_fns.insert(sig.name);
                    }
                }
            }
            let mut cand_fns = BTreeSet::new();
            for cf in &cand_files {
                if let Ok(src) = fs::read_to_string(cf) {
                    for sig in parse_zig_functions(&src, 0) {
                        cand_fns.insert(sig.name);
                    }
                }
            }
            let common: BTreeSet<String> = base_fns.intersection(&cand_fns).cloned().collect();
            let filter = if common.is_empty() { None } else { Some(&common) };
            let (base_res, cand_res) = std::thread::scope(|s| {
                let h_base = s.spawn(|| run_zig_probe(&base_files, filter));
                let h_cand = s.spawn(|| run_zig_probe(&cand_files, filter));
                (
                    h_base
                        .join()
                        .unwrap_or_else(|_| Err("bdiff base thread panicked".into())),
                    h_cand
                        .join()
                        .unwrap_or_else(|_| Err("bdiff candidate thread panicked".into())),
                )
            });
            let base_rep = base_res?;
            let cand_rep = cand_res?;
            return Ok(compare_probe_reports(&base_rep, &cand_rep));
        }

        Err("no modified probeable C/C++ (.c/.cpp), Rust (.rs), Python (.py), or Zig (.zig) source files found between base and candidate".into())
    })();

    let _ = fs::remove_dir_all(&stage);
    res
}

pub fn format_bdiff_report(r: &BDiffReport) -> String {
    let mut s = String::new();
    s.push_str(&format!(
        "VERSO BEHAVIORAL DIFF ({}) · {} function(s) · {} common inputs\n",
        r.kind,
        r.functions.len(),
        r.common_inputs
    ));
    s.push_str(&format!("  functions   : {}\n", r.functions.join(", ")));
    s.push_str(&format!(
        "  outputs     : {} changed, {} unchanged\n",
        r.changed_count, r.unchanged_count
    ));
    s.push_str(&format!(
        "  fault delta : +{} new, -{} fixed, {} persisting\n",
        r.new_faults.len(),
        r.fixed_faults.len(),
        r.persisting_faults.len()
    ));

    if !r.new_faults.is_empty() {
        s.push_str("  NEW FAULTS INTRODUCED BY CANDIDATE:\n");
        for f in &r.new_faults {
            s.push_str(&format!("    ! [{}] {} :: {}\n", f.kind, f.input, f.detail));
        }
    }
    if !r.fixed_faults.is_empty() {
        s.push_str("  FAULTS ELIMINATED BY CANDIDATE:\n");
        for f in &r.fixed_faults {
            s.push_str(&format!("    + [{}] {} :: {}\n", f.kind, f.input, f.detail));
        }
    }
    if !r.persisting_faults.is_empty() {
        s.push_str("  PERSISTING FAULTS (still present in candidate):\n");
        for f in &r.persisting_faults {
            s.push_str(&format!("    = [{}] {} :: {}\n", f.kind, f.input, f.detail));
        }
    }
    if !r.changes.is_empty() {
        let shown = r.changes.len().min(12);
        s.push_str(&format!(
            "  BEHAVIORAL TRANSITIONS (showing {shown} of {}):\n",
            r.changes.len()
        ));
        for ch in r.changes.iter().take(shown) {
            s.push_str(&format!(
                "    ~ {} : {} -> {}\n",
                ch.input, ch.base_output, ch.candidate_output
            ));
        }
    }

    let verdict = if r.candidate_passed {
        if r.changed_count == 0 && r.fixed_faults.is_empty() {
            "EQUIVALENT_CLEAN"
        } else {
            "CLEAN_DELTA"
        }
    } else if !r.new_faults.is_empty() {
        "REGRESSION_INTRODUCED"
    } else {
        "FAULT_PERSISTS"
    };

    s.push_str(&format!(
        "BDIFF VERDICT: {verdict} | candidate_clean={} | sha256={}\n",
        r.candidate_passed,
        &r.report_sha256[..16]
    ));
    s
}

pub fn bdiff_to_json(r: &BDiffReport) -> Json {
    let mut m = BTreeMap::new();
    m.insert("kind".into(), Json::Str(r.kind.clone()));
    m.insert(
        "functions".into(),
        Json::Arr(r.functions.iter().cloned().map(Json::Str).collect()),
    );
    m.insert("common_inputs".into(), Json::Int(r.common_inputs as i64));
    m.insert("unchanged_count".into(), Json::Int(r.unchanged_count as i64));
    m.insert("changed_count".into(), Json::Int(r.changed_count as i64));
    m.insert("base_passed".into(), Json::Bool(r.base_passed));
    m.insert("candidate_passed".into(), Json::Bool(r.candidate_passed));
    m.insert("report_sha256".into(), Json::Str(r.report_sha256.clone()));

    let map_faults = |fs: &[ProbeFinding]| -> Json {
        Json::Arr(
            fs.iter()
                .map(|f| {
                    let mut fm = BTreeMap::new();
                    fm.insert("function".into(), Json::Str(f.function.clone()));
                    fm.insert("kind".into(), Json::Str(f.kind.clone()));
                    fm.insert("input".into(), Json::Str(f.input.clone()));
                    fm.insert("detail".into(), Json::Str(f.detail.clone()));
                    Json::Obj(fm)
                })
                .collect(),
        )
    };
    m.insert("new_faults".into(), map_faults(&r.new_faults));
    m.insert("fixed_faults".into(), map_faults(&r.fixed_faults));
    m.insert("persisting_faults".into(), map_faults(&r.persisting_faults));
    m.insert(
        "sample_changes".into(),
        Json::Arr(
            r.changes
                .iter()
                .take(32)
                .map(|c| {
                    let mut cm = BTreeMap::new();
                    cm.insert("function".into(), Json::Str(c.function.clone()));
                    cm.insert("input".into(), Json::Str(c.input.clone()));
                    cm.insert("base_output".into(), Json::Str(c.base_output.clone()));
                    cm.insert(
                        "candidate_output".into(),
                        Json::Str(c.candidate_output.clone()),
                    );
                    Json::Obj(cm)
                })
                .collect(),
        ),
    );
    Json::Obj(m)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::probe::ProbeProfileRun;

    #[test]
    fn bdiff_aligns_by_input_even_when_function_order_and_call_ids_shift() {
        let mut base_res = BTreeMap::new();
        base_res.insert(0, ("foo(1)".into(), "10".into()));
        base_res.insert(1, ("foo(2)".into(), "20".into()));
        base_res.insert(10000, ("bar(5)".into(), "50".into()));

        // Candidate swapped function order AND inserted a new helper at id 0..10000
        let mut cand_res = BTreeMap::new();
        cand_res.insert(0, ("helper(0)".into(), "0".into()));
        cand_res.insert(10000, ("bar(5)".into(), "50".into()));
        cand_res.insert(20000, ("foo(1)".into(), "10".into()));
        cand_res.insert(20001, ("foo(2)".into(), "99".into()));

        let mk = |res: BTreeMap<usize, (String, String)>| ProbeReport {
            kind: "c".into(),
            functions: vec!["foo".into(), "bar".into()],
            total_inputs: res.len(),
            coverage: None,
            profiles: vec![ProbeProfileRun {
                name: "clang_O0".into(),
                build_exit: 0,
                run_exit: 0,
                timed_out: false,
                duration_ms: 1,
                calls_completed: res.len(),
                stderr_tail: String::new(),
                results: res,
            }],
            findings: vec![],
            repro_c: None,
            repro_verified: false,
            repro_calls: 0,
            repro_orig_trace: 0,
            passed: true,
            canary_ok: true,
            report_sha256: "0".repeat(64),
        };

        let bd = compare_probe_reports(&mk(base_res), &mk(cand_res));
        assert_eq!(bd.common_inputs, 3);
        assert_eq!(bd.unchanged_count, 2);
        assert_eq!(bd.changed_count, 1);
        assert_eq!(bd.changes[0].input, "foo(2)");
        assert_eq!(bd.changes[0].base_output, "20");
        assert_eq!(bd.changes[0].candidate_output, "99");
    }
}
