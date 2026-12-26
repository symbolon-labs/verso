//! C/C++ compiler orchestration (Clang / `zig cc` / dual), stream parsing, and finding classification.

use super::c_driver::synthesize_c_driver;
use super::c_graph::{
    build_handle_graphs, build_seed_episodes, parse_handle_episode_stream,
    synthesize_handle_graph_driver, HgStep,
};
use super::c_parse::{
    classify_c_sig, mine_c_typedefs, parse_c_all_functions_with_typedefs, CSigPattern,
};
use super::{
    CFuncSig, CoverageStats, EvoInput, ProbeFinding, ProbeProfileRun, ProbeReport, PROBE_SEQ,
};
use crate::literals::mine_c_files;
use crate::repro::{synthesize_and_minimize_handle_reproducer, synthesize_and_minimize_reproducer};
use crate::sandbox::{run_command, run_workspace_sandboxed, verify_canary};
use crate::sha256::hash_bytes;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::Ordering;
use std::time::{SystemTime, UNIX_EPOCH};

pub(crate) fn collect_c_read_dirs(c_files: &[PathBuf], include_dirs: &[PathBuf]) -> Vec<PathBuf> {
    let mut dirs = Vec::new();
    for cf in c_files {
        if let Some(p) = cf.parent() {
            if p.is_dir() {
                dirs.push(fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf()));
            }
        }
    }
    for inc in include_dirs {
        if inc.is_dir() {
            dirs.push(fs::canonicalize(inc).unwrap_or_else(|_| inc.clone()));
        }
    }
    dirs.sort();
    dirs.dedup();
    dirs
}

pub(crate) fn compile_c_sandboxed(
    cmd: &[String],
    td: &Path,
    tag: &str,
    extra_read_dirs: &[PathBuf],
    timeout_secs: u64,
) -> Result<crate::sandbox::ExecResult, String> {
    let cc_tmp = td.join(format!("cc-tmp-{tag}"));
    let zig_cache = td.join("zig-cache");
    let _ = fs::create_dir_all(&cc_tmp);
    let _ = fs::create_dir_all(&zig_cache);
    let mut env = BTreeMap::new();
    env.insert("TMPDIR".into(), cc_tmp.to_string_lossy().into_owned());
    env.insert(
        "ZIG_GLOBAL_CACHE_DIR".into(),
        zig_cache.to_string_lossy().into_owned(),
    );
    env.insert(
        "ZIG_LOCAL_CACHE_DIR".into(),
        zig_cache.to_string_lossy().into_owned(),
    );
    run_workspace_sandboxed(
        cmd,
        td,
        &[td.to_path_buf(), cc_tmp],
        extra_read_dirs,
        &[],
        &env,
        false,
        timeout_secs,
    )
}

fn decode_hex_str(h: &str) -> Option<Vec<u8>> {
    let trimmed = h.trim();
    if !trimmed.len().is_multiple_of(2) {
        return None;
    }
    let mut out = Vec::with_capacity(trimmed.len() / 2);
    let b = trimmed.as_bytes();
    let mut i = 0;
    while i < b.len() {
        let pair = std::str::from_utf8(&b[i..i + 2]).ok()?;
        out.push(u8::from_str_radix(pair, 16).ok()?);
        i += 2;
    }
    Some(out)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CcBackend {
    /// Prefer system `clang`/`clang++`; automatically fall back to `zig cc`/`zig c++` if absent.
    Auto,
    /// Force system `clang`/`clang++`.
    Clang,
    /// Force `zig cc`/`zig c++` (hermetic LLVM + static Zig `ubsan_rt`, zero Xcode/Clang needed).
    Zig,
    /// Multi-compiler differential mode: system `clang` (`-O0/-O2/-O3` + UBSan/ASan) PLUS `zig cc -O2`.
    Dual,
}

impl CcBackend {
    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.to_ascii_lowercase().as_str() {
            "auto" => Ok(Self::Auto),
            "clang" => Ok(Self::Clang),
            "zig" => Ok(Self::Zig),
            "dual" => Ok(Self::Dual),
            other => Err(format!(
                "unsupported --cc backend '{other}' (expected auto, clang, zig, or dual)"
            )),
        }
    }
}

fn tool_available(bin: &str, arg: &str) -> bool {
    std::process::Command::new(bin)
        .arg(arg)
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .status()
        .map(|s| s.success())
        .unwrap_or(false)
}

fn resolve_cc_backend(
    backend: CcBackend,
    is_cpp: bool,
) -> Result<(Vec<String>, &'static str, bool, bool), String> {
    let clang_bin = if is_cpp { "clang++" } else { "clang" };
    let zig_sub = if is_cpp { "c++" } else { "cc" };
    match backend {
        CcBackend::Clang => {
            if !tool_available(clang_bin, "--version") {
                return Err(format!("compiler '{clang_bin}' not found on PATH"));
            }
            Ok((vec![clang_bin.into()], "clang", false, false))
        }
        CcBackend::Zig => {
            if !tool_available("zig", "version") {
                return Err("compiler 'zig' not found on PATH (needed for --cc zig)".into());
            }
            Ok((vec!["zig".into(), zig_sub.into()], "zig", true, false))
        }
        CcBackend::Auto => {
            if tool_available(clang_bin, "--version") {
                Ok((vec![clang_bin.into()], "clang", false, false))
            } else if tool_available("zig", "version") {
                Ok((vec!["zig".into(), zig_sub.into()], "zig", true, false))
            } else {
                Err(format!(
                    "neither '{clang_bin}' nor 'zig' found on PATH for C/C++ probing"
                ))
            }
        }
        CcBackend::Dual => {
            if !tool_available(clang_bin, "--version") {
                return Err(format!("--cc dual requires '{clang_bin}' on PATH"));
            }
            if !tool_available("zig", "version") {
                return Err("--cc dual requires 'zig' on PATH".into());
            }
            Ok((vec![clang_bin.into()], "clang", false, true))
        }
    }
}

fn defined_external_c_symbols(objs: &[PathBuf]) -> Option<BTreeSet<String>> {
    if objs.is_empty() {
        return None;
    }
    let mut cmd = std::process::Command::new("nm");
    cmd.args(["-g", "-P"]);
    for o in objs {
        cmd.arg(o);
    }
    let out = cmd.output().ok()?;
    if !out.status.success() {
        return None;
    }
    let mut syms = BTreeSet::new();
    for line in String::from_utf8_lossy(&out.stdout).lines() {
        let mut parts = line.split_whitespace();
        let Some(raw_sym) = parts.next() else {
            continue;
        };
        let Some(kind) = parts.next() else {
            continue;
        };
        if matches!(kind, "T" | "W") {
            let name = if cfg!(target_os = "macos") {
                raw_sym.strip_prefix('_').unwrap_or(raw_sym)
            } else {
                raw_sym
            };
            if !name.is_empty() {
                syms.insert(name.to_string());
            }
        }
    }
    if syms.is_empty() {
        None
    } else {
        Some(syms)
    }
}

pub(crate) struct ParsedStream {
    pub(crate) completed: BTreeMap<usize, (String, String)>,
    pub(crate) call_trace: Vec<String>,
    pub(crate) last_call: Option<String>,
    evos: BTreeMap<usize, Vec<EvoInput>>,
    pub(crate) cov_hit: usize,
    pub(crate) cov_total: usize,
    pub(crate) evo_iters: usize,
    pub(crate) corpus_size: usize,
}

fn parse_last_call_to_evo(sig: &CFuncSig, last_call: &str) -> Option<EvoInput> {
    let open = last_call.find('(')?;
    let close = last_call.rfind(')')?;
    let inner = &last_call[open + 1..close];
    let parts: Vec<&str> = inner.split(',').map(str::trim).collect();
    match classify_c_sig(sig)? {
        CSigPattern::SingleCStr | CSigPattern::MutCStr => {
            let hex = parts.first()?.strip_prefix("hex:")?;
            Some(EvoInput::Str(decode_hex_str(hex)?))
        }
        CSigPattern::DualCStr => {
            let ha = parts.first()?.strip_prefix("hex:")?;
            let hb = parts.get(1)?.strip_prefix("hex:")?;
            Some(EvoInput::DualStr(decode_hex_str(ha)?, decode_hex_str(hb)?))
        }
        CSigPattern::DualBufTwoLens => {
            let ha = parts.first()?.strip_prefix("hex:")?;
            let hb = parts.get(2)?.strip_prefix("hex:")?;
            Some(EvoInput::DualBuf(decode_hex_str(ha)?, decode_hex_str(hb)?))
        }
        CSigPattern::BufLenScalar => {
            let ha = parts.first()?.strip_prefix("hex:")?;
            let sv = parts.get(2)?.parse::<i64>().ok()?;
            Some(EvoInput::BufScalar(decode_hex_str(ha)?, sv))
        }
        CSigPattern::SrcLenDstCap => {
            let ha = parts.first()?.strip_prefix("hex:")?;
            let cap = parts.get(3)?.parse::<usize>().ok()?;
            Some(EvoInput::SrcDstCap(decode_hex_str(ha)?, cap))
        }
        CSigPattern::SingleBufLen | CSigPattern::MutBufLen => {
            let hex = parts.first()?.strip_prefix("hex:")?;
            Some(EvoInput::Buf(decode_hex_str(hex)?))
        }
        CSigPattern::PureScalar => {
            let vals: Vec<i64> = parts
                .iter()
                .filter_map(|p| p.parse::<i64>().ok())
                .collect();
            if vals.len() == sig.params.len() {
                Some(EvoInput::Scalars(vals))
            } else {
                None
            }
        }
        _ => None,
    }
}

pub(crate) fn parse_probe_stream(stdout: &[u8]) -> ParsedStream {
    let text = String::from_utf8_lossy(stdout);
    let mut pending: BTreeMap<usize, String> = BTreeMap::new();
    let mut completed: BTreeMap<usize, (String, String)> = BTreeMap::new();
    let mut call_trace: Vec<String> = Vec::new();
    let mut last_started: Option<String> = None;
    let mut evos: BTreeMap<usize, Vec<EvoInput>> = BTreeMap::new();
    let mut cov_hit = 0usize;
    let mut cov_total = 0usize;
    let mut evo_iters = 0usize;
    let mut corpus_size = 0usize;

    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("CALL ") {
            if let Some((id_s, desc)) = rest.split_once(' ') {
                if let Ok(id) = id_s.parse::<usize>() {
                    pending.insert(id, desc.to_string());
                    call_trace.push(desc.to_string());
                    last_started = Some(desc.to_string());
                }
            }
        } else if let Some(rest) = line.strip_prefix("RET ") {
            if let Some((id_s, val)) = rest.split_once(' ') {
                if let Ok(id) = id_s.parse::<usize>() {
                    if let Some(desc) = pending.remove(&id) {
                        completed.insert(id, (desc, val.to_string()));
                    }
                }
            }
        } else if let Some(rest) = line.strip_prefix("EVO_BUF ") {
            if let Some((idx_s, hex_s)) = rest.split_once(' ') {
                if let (Ok(idx), Some(bytes)) = (idx_s.parse::<usize>(), decode_hex_str(hex_s)) {
                    evos.entry(idx).or_default().push(EvoInput::Buf(bytes));
                }
            }
        } else if let Some(rest) = line.strip_prefix("EVO_STR2 ") {
            let mut parts = rest.split(' ');
            if let (Some(idx_s), Some(ha), Some(hb)) = (parts.next(), parts.next(), parts.next()) {
                if let (Ok(idx), Some(ba), Some(bb)) =
                    (idx_s.parse::<usize>(), decode_hex_str(ha), decode_hex_str(hb))
                {
                    evos.entry(idx).or_default().push(EvoInput::DualStr(ba, bb));
                }
            }
        } else if let Some(rest) = line.strip_prefix("EVO_BUF2 ") {
            let mut parts = rest.split(' ');
            if let (Some(idx_s), Some(ha), Some(hb)) = (parts.next(), parts.next(), parts.next()) {
                if let (Ok(idx), Some(ba), Some(bb)) =
                    (idx_s.parse::<usize>(), decode_hex_str(ha), decode_hex_str(hb))
                {
                    evos.entry(idx).or_default().push(EvoInput::DualBuf(ba, bb));
                }
            }
        } else if let Some(rest) = line.strip_prefix("EVO_BUF_SC ") {
            let mut parts = rest.split(' ');
            if let (Some(idx_s), Some(ha), Some(sv_s)) = (parts.next(), parts.next(), parts.next())
            {
                if let (Ok(idx), Some(ba), Ok(sv)) =
                    (idx_s.parse::<usize>(), decode_hex_str(ha), sv_s.parse::<i64>())
                {
                    evos.entry(idx)
                        .or_default()
                        .push(EvoInput::BufScalar(ba, sv));
                }
            }
        } else if let Some(rest) = line.strip_prefix("EVO_SRC_DST ") {
            let mut parts = rest.split(' ');
            if let (Some(idx_s), Some(ha), Some(cap_s)) =
                (parts.next(), parts.next(), parts.next())
            {
                if let (Ok(idx), Some(ba), Ok(cap)) = (
                    idx_s.parse::<usize>(),
                    decode_hex_str(ha),
                    cap_s.parse::<usize>(),
                ) {
                    evos.entry(idx)
                        .or_default()
                        .push(EvoInput::SrcDstCap(ba, cap));
                }
            }
        } else if let Some(rest) = line.strip_prefix("EVO_STR ") {
            if let Some((idx_s, hex_s)) = rest.split_once(' ') {
                if let (Ok(idx), Some(bytes)) = (idx_s.parse::<usize>(), decode_hex_str(hex_s)) {
                    evos.entry(idx).or_default().push(EvoInput::Str(bytes));
                }
            }
        } else if let Some(rest) = line.strip_prefix("EVO_SCALAR ") {
            let mut parts = rest.split_whitespace();
            if let Some(idx_s) = parts.next() {
                if let Ok(idx) = idx_s.parse::<usize>() {
                    let vals: Vec<i64> = parts.filter_map(|p| p.parse::<i64>().ok()).collect();
                    if !vals.is_empty() {
                        evos.entry(idx).or_default().push(EvoInput::Scalars(vals));
                    }
                }
            }
        } else if let Some(rest) = line.strip_prefix("COV ") {
            let nums: Vec<usize> = rest
                .split_whitespace()
                .filter_map(|p| p.parse::<usize>().ok())
                .collect();
            if nums.len() >= 5 {
                cov_hit = cov_hit.max(nums[1]);
                cov_total = cov_total.max(nums[2]);
                evo_iters += nums[3];
                corpus_size += nums[4];
            }
        }
    }

    let crashed_on = if !pending.is_empty() {
        pending.values().last().cloned()
    } else {
        last_started
    };
    ParsedStream {
        completed,
        call_trace,
        last_call: crashed_on,
        evos,
        cov_hit,
        cov_total,
        evo_iters,
        corpus_size,
    }
}

pub(crate) fn extract_stderr_diagnostic(bytes: &[u8], max: usize) -> (String, bool) {
    let full = String::from_utf8_lossy(bytes);
    let is_san = full.contains("runtime error:")
        || full.contains("AddressSanitizer")
        || full.contains("UndefinedBehaviorSanitizer")
        || full.contains("panic:");
    let mut picked: Vec<&str> = Vec::new();
    for line in full.lines() {
        let t = line.trim();
        if t.contains("runtime error:")
            || t.contains("ERROR: AddressSanitizer")
            || t.contains("SUMMARY: AddressSanitizer")
            || t.contains("SUMMARY: UndefinedBehaviorSanitizer")
            || t.starts_with("panic:")
            || t.contains(" panic:")
        {
            picked.push(t);
            if picked.len() >= 2 {
                break;
            }
        }
    }
    let msg = if !picked.is_empty() {
        picked.join(" | ")
    } else {
        full.lines()
            .map(str::trim)
            .filter(|l| !l.is_empty())
            .take(3)
            .collect::<Vec<_>>()
            .join(" | ")
    };
    if msg.len() <= max {
        (msg, is_san)
    } else {
        let mut idx = max;
        while idx > 0 && !msg.is_char_boundary(idx) {
            idx -= 1;
        }
        (format!("{}...", &msg[..idx]), is_san)
    }
}

pub(crate) fn trim_tail(bytes: &[u8], max: usize) -> String {
    let s = String::from_utf8_lossy(bytes).trim().to_string();
    if s.len() <= max {
        s
    } else {
        let mut idx = s.len().saturating_sub(max);
        while !s.is_char_boundary(idx) && idx < s.len() {
            idx += 1;
        }
        format!("...{}", &s[idx..])
    }
}

/// Run zero-test coverage-guided + multi-profile C11/C++17 differential & UBSan/ASan synthesis
/// using the default auto-detected compiler backend (`clang` with automatic `zig cc` fallback).
pub fn run_c_probe(
    c_files: &[PathBuf],
    include_dirs: &[PathBuf],
    only_funcs: Option<&BTreeSet<String>>,
) -> Result<ProbeReport, String> {
    run_c_probe_with_backend(c_files, include_dirs, only_funcs, CcBackend::Auto)
}

/// Run zero-test coverage-guided + multi-profile C11/C++17 differential & UBSan/ASan synthesis
/// with an explicit compiler backend (`auto`, `clang`, `zig`, or `dual`).
pub fn run_c_probe_with_backend(
    c_files: &[PathBuf],
    include_dirs: &[PathBuf],
    only_funcs: Option<&BTreeSet<String>>,
    backend: CcBackend,
) -> Result<ProbeReport, String> {
    let abs_c_files: Vec<PathBuf> = c_files
        .iter()
        .map(|p| fs::canonicalize(p).unwrap_or_else(|_| p.clone()))
        .collect();
    let abs_include_dirs: Vec<PathBuf> = include_dirs
        .iter()
        .map(|p| fs::canonicalize(p).unwrap_or_else(|_| p.clone()))
        .collect();
    let c_files = abs_c_files.as_slice();
    let include_dirs = abs_include_dirs.as_slice();

    let typedefs = mine_c_typedefs(c_files, include_dirs);
    let mut all_sigs = Vec::new();
    let mut seen_all = BTreeSet::new();
    let mut sigs = Vec::new();
    let mut seen = BTreeSet::new();
    for cf in c_files {
        let src = fs::read_to_string(cf)
            .map_err(|e| format!("failed to read {}: {e}", cf.display()))?;
        for sig in parse_c_all_functions_with_typedefs(&src, &typedefs) {
            if seen_all.insert(sig.name.clone()) {
                if !sig.params.is_empty() && classify_c_sig(&sig).is_some() {
                    let keep = only_funcs.map(|f| f.contains(&sig.name)).unwrap_or(true);
                    if keep && seen.insert(sig.name.clone()) {
                        sigs.push(sig.clone());
                    }
                }
                all_sigs.push(sig);
            }
        }
    }
    let mut handle_graphs = build_handle_graphs(&all_sigs);
    if let Some(filter) = only_funcs {
        handle_graphs.retain(|g| {
            g.ops.iter().any(|o| filter.contains(&o.sig.name))
                || g.destructors
                    .iter()
                    .flatten()
                    .any(|d| filter.contains(&d.name))
        });
    }
    if sigs.is_empty() && handle_graphs.is_empty() {
        return Err("no probeable non-static C functions found in target files".into());
    }

    let canary = verify_canary();
    if !canary.enforced {
        return Err(format!("OS sandbox canary failed: {}", canary.detail));
    }

    let dict = mine_c_files(c_files, include_dirs);

    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let seq = PROBE_SEQ.fetch_add(1, Ordering::Relaxed);
    let td = std::env::temp_dir().join(format!(
        "verso-probe-c-{}-{nonce}-{seq}",
        std::process::id()
    ));
    fs::create_dir_all(&td).map_err(|e| e.to_string())?;

    let mut run_env = BTreeMap::new();
    run_env.insert(
        "ASAN_OPTIONS".into(),
        "detect_leaks=0:abort_on_error=1:halt_on_error=1:allocator_may_return_null=1".into(),
    );
    run_env.insert(
        "UBSAN_OPTIONS".into(),
        "print_stacktrace=1:halt_on_error=1:abort_on_error=1".into(),
    );
    let cc_read_dirs = collect_c_read_dirs(c_files, include_dirs);

    let is_cpp = c_files.iter().any(|p| {
        matches!(
            p.extension().and_then(|e| e.to_str()),
            Some("cpp" | "cc" | "cxx" | "C")
        )
    });
    let (cc_prefix, cc_label, primary_is_zig, add_zig_dual) =
        resolve_cc_backend(backend, is_cpp)?;
    let std_flag = if is_cpp { "-std=c++17" } else { "-std=c11" };
    let drv_ext = if is_cpp { "cpp" } else { "c" };
    let ubsan_name = format!("{cc_label}_ubsan_asan");
    let o0_name = format!("{cc_label}_O0");

    let res = (|| -> Result<ProbeReport, String> {
        let mut runs = Vec::new();
        let mut findings = Vec::new();
        let mut discovered_evos: BTreeMap<usize, Vec<EvoInput>> = BTreeMap::new();
        let mut discovered_hg_evos: BTreeMap<usize, Vec<Vec<HgStep>>> = BTreeMap::new();
        let mut fn_traces: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let mut hg_crash_episodes: BTreeMap<String, (usize, Vec<HgStep>, bool)> = BTreeMap::new();
        let mut total_cov = CoverageStats {
            edges_hit: 0,
            edges_total: 0,
            evo_iters: 0,
            corpus_size: 0,
        };

        // === STAGE A: Coverage-Guided Evolutionary UBSan+ASan Discovery (Stateless + Handle-Graph) ===
        let mut cov_objs = Vec::new();
        let mut cov_build_ok = true;
        let mut cov_build_ms = 0u64;
        let mut cov_build_err = String::new();
        let mut cov_build_exit = 0i32;

        for (i, cf) in c_files.iter().enumerate() {
            let obj = td.join(format!("target_cov_{i}.o"));
            let mut bcmd = cc_prefix.clone();
            bcmd.extend([
                std_flag.into(),
                "-O1".into(),
                "-g".into(),
                "-fsanitize=undefined,address".into(),
                "-fno-sanitize-recover=all".into(),
                "-fsanitize-coverage=trace-pc-guard".into(),
                "-c".into(),
            ]);
            for inc in include_dirs {
                bcmd.push(format!("-I{}", inc.display()));
            }
            bcmd.push(cf.to_string_lossy().into_owned());
            bcmd.push("-o".into());
            bcmd.push(obj.to_string_lossy().into_owned());
            let bres = compile_c_sandboxed(&bcmd, &td, &format!("cov_{i}"), &cc_read_dirs, 30)?;
            cov_build_ms += bres.duration_ms;
            if bres.exit_code != 0 {
                cov_build_ok = false;
                cov_build_exit = bres.exit_code;
                cov_build_err = trim_tail(&bres.stderr, 400);
                break;
            }
            cov_objs.push(obj);
        }

        // Filter parsed C signatures against the compiler's actual externally-defined `.o` symbols
        // so `#ifdef`-disabled functions or macro-made-`static` symbols (e.g. `JSON_STATIC`) never break linking.
        if cov_build_ok && !is_cpp {
            if let Some(ext_syms) = defined_external_c_symbols(&cov_objs) {
                sigs.retain(|s| ext_syms.contains(&s.name));
                all_sigs.retain(|s| ext_syms.contains(&s.name));
                handle_graphs = build_handle_graphs(&all_sigs);
                if let Some(filter) = only_funcs {
                    handle_graphs.retain(|g| {
                        g.ops.iter().any(|o| filter.contains(&o.sig.name))
                            || g.destructors
                                .iter()
                                .flatten()
                                .any(|d| filter.contains(&d.name))
                    });
                }
                if sigs.is_empty() && handle_graphs.is_empty() {
                    return Err(
                        "no externally linked C functions found in compiled object files".into(),
                    );
                }
            }
        }

        let cov_bin = td.join(format!("probe_{ubsan_name}"));
        if cov_build_ok && !sigs.is_empty() {
            let cov_driver_path = td.join(format!("verso_cov_driver.{drv_ext}"));
            let cov_driver_code = synthesize_c_driver(&sigs, &dict, true, is_cpp, &BTreeMap::new());
            fs::write(&cov_driver_path, &cov_driver_code).map_err(|e| e.to_string())?;
            let mut lcmd = cc_prefix.clone();
            lcmd.extend([
                std_flag.into(),
                "-O1".into(),
                "-g".into(),
                "-fsanitize=undefined,address".into(),
                "-fno-sanitize-recover=all".into(),
            ]);
            for obj in &cov_objs {
                lcmd.push(obj.to_string_lossy().into_owned());
            }
            lcmd.push(cov_driver_path.to_string_lossy().into_owned());
            lcmd.push("-lm".into());
            lcmd.push("-o".into());
            lcmd.push(cov_bin.to_string_lossy().into_owned());
            let lres = compile_c_sandboxed(&lcmd, &td, "cov_link", &cc_read_dirs, 30)?;
            cov_build_ms += lres.duration_ms;
            if lres.exit_code != 0 {
                cov_build_ok = false;
                cov_build_exit = lres.exit_code;
                cov_build_err = trim_tail(&lres.stderr, 400);
            }
        }

        let hg_cov_bin = td.join(format!("probe_hg_{ubsan_name}"));
        let mut hg_cov_ready = false;
        if cov_build_ok && !handle_graphs.is_empty() {
            let hg_driver_path = td.join(format!("verso_hg_cov_driver.{drv_ext}"));
            let hg_driver_code = synthesize_handle_graph_driver(
                &handle_graphs,
                &dict,
                true,
                is_cpp,
                &BTreeMap::new(),
            );
            fs::write(&hg_driver_path, &hg_driver_code).map_err(|e| e.to_string())?;
            let mut lcmd = cc_prefix.clone();
            lcmd.extend([
                std_flag.into(),
                "-O1".into(),
                "-g".into(),
                "-fsanitize=undefined,address".into(),
                "-fno-sanitize-recover=all".into(),
            ]);
            for obj in &cov_objs {
                lcmd.push(obj.to_string_lossy().into_owned());
            }
            lcmd.push(hg_driver_path.to_string_lossy().into_owned());
            lcmd.push("-lm".into());
            lcmd.push("-o".into());
            lcmd.push(hg_cov_bin.to_string_lossy().into_owned());
            let lres = compile_c_sandboxed(&lcmd, &td, "hg_cov_link", &cc_read_dirs, 30)?;
            cov_build_ms += lres.duration_ms;
            if lres.exit_code == 0 {
                hg_cov_ready = true;
            } else if sigs.is_empty() {
                cov_build_ok = false;
                cov_build_exit = lres.exit_code;
                cov_build_err = trim_tail(&lres.stderr, 400);
            }
        }

        let ubsan_run = if !cov_build_ok {
            findings.push(ProbeFinding {
                function: "<build>".into(),
                kind: "BUILD_FAILED".into(),
                input: ubsan_name.clone(),
                detail: cov_build_err.clone(),
            });
            ProbeProfileRun {
                name: ubsan_name.clone(),
                build_exit: cov_build_exit,
                run_exit: -1,
                timed_out: false,
                duration_ms: cov_build_ms,
                calls_completed: 0,
                stderr_tail: cov_build_err,
                results: BTreeMap::new(),
            }
        } else {
            let mut merged_results = BTreeMap::new();
            let mut worst_exit = 0i32;
            let mut any_timeout = false;
            let mut total_ms = cov_build_ms;
            let mut last_err = String::new();

            for (fn_idx, sig) in sigs.iter().enumerate() {
                let rcmd = vec![
                    cov_bin.to_string_lossy().into_owned(),
                    fn_idx.to_string(),
                ];
                let rres = run_command(&rcmd, &td, &run_env, true, &[], 15)?;
                total_ms += rres.duration_ms;
                let parsed = parse_probe_stream(&rres.stdout);
                merged_results.extend(parsed.completed);
                for (k, vs) in parsed.evos {
                    discovered_evos.entry(k).or_default().extend(vs);
                }
                total_cov.edges_hit = total_cov.edges_hit.max(parsed.cov_hit);
                total_cov.edges_total = total_cov.edges_total.max(parsed.cov_total);
                total_cov.evo_iters += parsed.evo_iters;
                total_cov.corpus_size += parsed.corpus_size;

                if rres.exit_code != 0 || rres.timed_out {
                    if worst_exit == 0 {
                        worst_exit = rres.exit_code;
                    }
                    any_timeout |= rres.timed_out;
                    let (diag, is_san) = extract_stderr_diagnostic(&rres.stderr, 360);
                    if !diag.is_empty() {
                        last_err = diag.clone();
                    }
                    let inp = parsed
                        .last_call
                        .unwrap_or_else(|| format!("{}(<startup>)", sig.name));
                    fn_traces.insert(sig.name.clone(), parsed.call_trace);
                    if let Some(ev) = parse_last_call_to_evo(sig, &inp) {
                        discovered_evos.entry(fn_idx).or_default().push(ev);
                    }
                    let kind = if is_san {
                        "SANITIZER_TRAP"
                    } else if rres.timed_out {
                        "TIMEOUT"
                    } else {
                        "RUNTIME_CRASH"
                    };
                    findings.push(ProbeFinding {
                        function: sig.name.clone(),
                        kind: kind.into(),
                        input: inp,
                        detail: if rres.timed_out && !is_san {
                            format!("{ubsan_name} timed out (possible infinite loop / algorithmic DoS)")
                        } else if diag.is_empty() {
                            format!("{ubsan_name} exited with code {}", rres.exit_code)
                        } else {
                            diag
                        },
                    });
                }
            }

            if hg_cov_ready {
                for (gidx, g) in handle_graphs.iter().enumerate() {
                    let rcmd = vec![
                        hg_cov_bin.to_string_lossy().into_owned(),
                        gidx.to_string(),
                    ];
                    let rres = run_command(&rcmd, &td, &run_env, true, &[], 20)?;
                    total_ms += rres.duration_ms;
                    let hg_parsed = parse_handle_episode_stream(&rres.stdout);
                    for (k, eps) in hg_parsed.evolved_episodes {
                        discovered_hg_evos.entry(k).or_default().extend(eps);
                    }
                    total_cov.edges_hit = total_cov.edges_hit.max(hg_parsed.cov_hit);
                    total_cov.edges_total = total_cov.edges_total.max(hg_parsed.cov_total);
                    total_cov.evo_iters += hg_parsed.evo_iters;
                    total_cov.corpus_size += hg_parsed.corpus_size;

                    if rres.exit_code != 0 || rres.timed_out {
                        if worst_exit == 0 {
                            worst_exit = rres.exit_code;
                        }
                        any_timeout |= rres.timed_out;
                        let (diag, is_san) = extract_stderr_diagnostic(&rres.stderr, 360);
                        if !diag.is_empty() {
                            last_err = diag.clone();
                        }
                        let crashed_in_cleanup = hg_parsed.crash_step_idx == Some(999);
                        let fname = if crashed_in_cleanup {
                            g.destructors
                                .iter()
                                .flatten()
                                .next()
                                .map(|d| d.name.clone())
                                .unwrap_or_else(|| format!("<cleanup:{}>", g.primary_type_name()))
                        } else if let Some(last_st) = hg_parsed.crash_steps.last() {
                            g.ops
                                .get(last_st.op_idx)
                                .map(|o| o.sig.name.clone())
                                .unwrap_or_else(|| format!("<handle:{}>", g.primary_type_name()))
                        } else {
                            format!("<handle:{}>", g.primary_type_name())
                        };
                        let chain: Vec<&str> = hg_parsed
                            .crash_steps
                            .iter()
                            .filter_map(|st| g.ops.get(st.op_idx).map(|o| o.sig.name.as_str()))
                            .collect();
                        let inp = if !chain.is_empty() {
                            let suffix = if crashed_in_cleanup { " -> <cleanup>" } else { "" };
                            format!(
                                "lifecycle[{} steps]: {}{suffix}",
                                chain.len(),
                                chain.join(" -> ")
                            )
                        } else {
                            format!("<handle:{}>(<startup>)", g.primary_type_name())
                        };
                        if !hg_parsed.crash_steps.is_empty() {
                            hg_crash_episodes.entry(fname.clone()).or_insert((
                                gidx,
                                hg_parsed.crash_steps.clone(),
                                crashed_in_cleanup,
                            ));
                            discovered_hg_evos
                                .entry(gidx)
                                .or_default()
                                .push(hg_parsed.crash_steps);
                        }
                        let kind = if is_san {
                            "SANITIZER_TRAP"
                        } else if rres.timed_out {
                            "TIMEOUT"
                        } else {
                            "RUNTIME_CRASH"
                        };
                        findings.push(ProbeFinding {
                            function: fname,
                            kind: kind.into(),
                            input: inp,
                            detail: if rres.timed_out && !is_san {
                                format!("{ubsan_name} timed out (possible infinite loop / algorithmic DoS)")
                            } else if diag.is_empty() {
                                format!("{ubsan_name} exited with code {}", rres.exit_code)
                            } else {
                                diag
                            },
                        });
                    }
                }
            }

            ProbeProfileRun {
                name: ubsan_name.clone(),
                build_exit: 0,
                run_exit: worst_exit,
                timed_out: any_timeout,
                duration_ms: total_ms,
                calls_completed: merged_results.len(),
                stderr_tail: last_err,
                results: merged_results,
            }
        };

        // === STAGE B: Multi-Profile Differential Replay (-O0, -O2, -O3 [, zig_O2]) with evolved corpus ===
        let diff_driver_path = if !sigs.is_empty() {
            let p = td.join(format!("verso_diff_driver.{drv_ext}"));
            let code = synthesize_c_driver(&sigs, &dict, false, is_cpp, &discovered_evos);
            fs::write(&p, &code).map_err(|e| e.to_string())?;
            Some(p)
        } else {
            None
        };

        let mut hg_cid_to_episode: BTreeMap<usize, (usize, Vec<HgStep>)> = BTreeMap::new();
        let hg_diff_driver_path = if !handle_graphs.is_empty() && (hg_cov_ready || sigs.is_empty()) {
            for (gidx, g) in handle_graphs.iter().enumerate() {
                let base_grid_cid = 50_000_000usize + gidx * 10000;
                for (ei, ep) in build_seed_episodes(g).into_iter().enumerate() {
                    let lim = ep.len().min(12);
                    for si in 0..lim {
                        hg_cid_to_episode
                            .insert(base_grid_cid + ei * 16 + si, (gidx, ep[..=si].to_vec()));
                    }
                }
                if let Some(evos) = discovered_hg_evos.get(&gidx) {
                    for (ei, ep) in evos.iter().take(128).enumerate() {
                        let lim = ep.len().min(12);
                        for si in 0..lim {
                            hg_cid_to_episode.insert(
                                base_grid_cid + 5000 + ei * 16 + si,
                                (gidx, ep[..=si].to_vec()),
                            );
                        }
                    }
                }
            }
            let p = td.join(format!("verso_hg_diff_driver.{drv_ext}"));
            let code = synthesize_handle_graph_driver(
                &handle_graphs,
                &dict,
                false,
                is_cpp,
                &discovered_hg_evos,
            );
            fs::write(&p, &code).map_err(|e| e.to_string())?;
            Some(p)
        } else {
            None
        };

        // Note: `zig cc` enables UBSan by default at -O0, so disable UBSan in Stage B
        // to isolate pure optimizer codegen differences (Stage A already ran UBSan+ASan).
        let mut opt_profiles: Vec<(String, Vec<String>, Vec<&str>)> = Vec::new();
        for opt in ["-O0", "-O2", "-O3"] {
            let mut flags = vec![std_flag, opt];
            if primary_is_zig {
                flags.push("-fno-sanitize=undefined");
            }
            opt_profiles.push((
                format!("{cc_label}_{}", &opt[1..]),
                cc_prefix.clone(),
                flags,
            ));
        }
        if add_zig_dual {
            let zig_sub = if is_cpp { "c++" } else { "cc" };
            opt_profiles.push((
                "zig_O2".into(),
                vec!["zig".into(), zig_sub.into()],
                vec![std_flag, "-O2", "-fno-sanitize=undefined"],
            ));
        }

        // Execute Stage B profiles (-O0, -O2, -O3 [, zig_O2]) in parallel via std::thread::scope
        let td_ref = &td;
        let diff_driver_ref = diff_driver_path.as_deref();
        let hg_diff_driver_ref = hg_diff_driver_path.as_deref();
        let sigs_ref = &sigs;
        let graphs_ref = &handle_graphs;
        let cc_read_ref = &cc_read_dirs;
        let stage_b_results: Vec<Result<(ProbeProfileRun, Vec<ProbeFinding>), String>> =
            std::thread::scope(|s| {
                let handles: Vec<_> = opt_profiles
                    .into_iter()
                    .map(|(pname, prof_cc, flags)| {
                        s.spawn(move || -> Result<(ProbeProfileRun, Vec<ProbeFinding>), String> {
                            let mut local_findings = Vec::new();
                            let mut total_ms = 0u64;

                            // Compile each target C/C++ unit once per profile, then link stateless + handle-graph drivers
                            let mut prof_objs = Vec::new();
                            for (i, cf) in c_files.iter().enumerate() {
                                let obj = td_ref.join(format!("b_{pname}_{i}.o"));
                                let mut ccmd = prof_cc.clone();
                                for fl in &flags {
                                    ccmd.push((*fl).to_string());
                                }
                                ccmd.push("-c".into());
                                for inc in include_dirs {
                                    ccmd.push(format!("-I{}", inc.display()));
                                }
                                ccmd.push(cf.to_string_lossy().into_owned());
                                ccmd.push("-o".into());
                                ccmd.push(obj.to_string_lossy().into_owned());
                                let bres = compile_c_sandboxed(
                                    &ccmd,
                                    td_ref,
                                    &format!("{pname}_obj_{i}"),
                                    cc_read_ref,
                                    30,
                                )?;
                                total_ms += bres.duration_ms;
                                if bres.exit_code != 0 {
                                    let err = trim_tail(&bres.stderr, 400);
                                    local_findings.push(ProbeFinding {
                                        function: "<build>".into(),
                                        kind: "BUILD_FAILED".into(),
                                        input: pname.clone(),
                                        detail: trim_tail(&bres.stderr, 260),
                                    });
                                    return Ok((
                                        ProbeProfileRun {
                                            name: pname,
                                            build_exit: bres.exit_code,
                                            run_exit: -1,
                                            timed_out: bres.timed_out,
                                            duration_ms: total_ms,
                                            calls_completed: 0,
                                            stderr_tail: err,
                                            results: BTreeMap::new(),
                                        },
                                        local_findings,
                                    ));
                                }
                                prof_objs.push(obj);
                            }

                            let mut merged_results = BTreeMap::new();
                            let mut worst_exit = 0i32;
                            let mut any_timeout = false;
                            let mut last_err = String::new();

                            if let Some(drv) = diff_driver_ref {
                                let bin_path = td_ref.join(format!("probe_{pname}"));
                                let mut lcmd = prof_cc.clone();
                                for fl in &flags {
                                    lcmd.push((*fl).to_string());
                                }
                                for obj in &prof_objs {
                                    lcmd.push(obj.to_string_lossy().into_owned());
                                }
                                lcmd.push(drv.to_string_lossy().into_owned());
                                lcmd.push("-lm".into());
                                lcmd.push("-o".into());
                                lcmd.push(bin_path.to_string_lossy().into_owned());
                                let bres = compile_c_sandboxed(
                                    &lcmd,
                                    td_ref,
                                    &format!("{pname}_link"),
                                    cc_read_ref,
                                    30,
                                )?;
                                total_ms += bres.duration_ms;
                                if bres.exit_code != 0 {
                                    let err = trim_tail(&bres.stderr, 400);
                                    local_findings.push(ProbeFinding {
                                        function: "<build>".into(),
                                        kind: "BUILD_FAILED".into(),
                                        input: pname.clone(),
                                        detail: trim_tail(&bres.stderr, 260),
                                    });
                                    return Ok((
                                        ProbeProfileRun {
                                            name: pname,
                                            build_exit: bres.exit_code,
                                            run_exit: -1,
                                            timed_out: bres.timed_out,
                                            duration_ms: total_ms,
                                            calls_completed: 0,
                                            stderr_tail: err,
                                            results: BTreeMap::new(),
                                        },
                                        local_findings,
                                    ));
                                }

                                for (fn_idx, sig) in sigs_ref.iter().enumerate() {
                                    let rcmd = vec![
                                        bin_path.to_string_lossy().into_owned(),
                                        fn_idx.to_string(),
                                    ];
                                    let rres =
                                        run_command(&rcmd, td_ref, &BTreeMap::new(), true, &[], 15)?;
                                    total_ms += rres.duration_ms;
                                    let parsed = parse_probe_stream(&rres.stdout);
                                    merged_results.extend(parsed.completed);

                                    if rres.exit_code != 0 || rres.timed_out {
                                        if worst_exit == 0 {
                                            worst_exit = rres.exit_code;
                                        }
                                        any_timeout |= rres.timed_out;
                                        let (diag, _) = extract_stderr_diagnostic(&rres.stderr, 360);
                                        if !diag.is_empty() {
                                            last_err = diag.clone();
                                        }
                                        let inp = parsed
                                            .last_call
                                            .unwrap_or_else(|| format!("{}(<startup>)", sig.name));
                                        local_findings.push(ProbeFinding {
                                            function: sig.name.clone(),
                                            kind: if rres.timed_out {
                                                "TIMEOUT".into()
                                            } else {
                                                "RUNTIME_CRASH".into()
                                            },
                                            input: inp,
                                            detail: if diag.is_empty() {
                                                format!("{pname} exited with code {}", rres.exit_code)
                                            } else {
                                                diag
                                            },
                                        });
                                    }
                                }
                            }

                            if let Some(hg_drv) = hg_diff_driver_ref {
                                let hg_bin = td_ref.join(format!("probe_hg_{pname}"));
                                let mut lcmd = prof_cc;
                                for fl in &flags {
                                    lcmd.push((*fl).to_string());
                                }
                                for obj in &prof_objs {
                                    lcmd.push(obj.to_string_lossy().into_owned());
                                }
                                lcmd.push(hg_drv.to_string_lossy().into_owned());
                                lcmd.push("-lm".into());
                                lcmd.push("-o".into());
                                lcmd.push(hg_bin.to_string_lossy().into_owned());
                                let bres = compile_c_sandboxed(
                                    &lcmd,
                                    td_ref,
                                    &format!("{pname}_hg_link"),
                                    cc_read_ref,
                                    30,
                                )?;
                                total_ms += bres.duration_ms;
                                if bres.exit_code == 0 {
                                    for (gidx, g) in graphs_ref.iter().enumerate() {
                                        let rcmd = vec![
                                            hg_bin.to_string_lossy().into_owned(),
                                            gidx.to_string(),
                                        ];
                                        let rres = run_command(
                                            &rcmd,
                                            td_ref,
                                            &BTreeMap::new(),
                                            true,
                                            &[],
                                            15,
                                        )?;
                                        total_ms += rres.duration_ms;
                                        let hg_parsed = parse_handle_episode_stream(&rres.stdout);
                                        merged_results.extend(hg_parsed.completed);

                                        if rres.exit_code != 0 || rres.timed_out {
                                            if worst_exit == 0 {
                                                worst_exit = rres.exit_code;
                                            }
                                            any_timeout |= rres.timed_out;
                                            let (diag, _) =
                                                extract_stderr_diagnostic(&rres.stderr, 360);
                                            if !diag.is_empty() {
                                                last_err = diag.clone();
                                            }
                                            let inp = hg_parsed.last_call.unwrap_or_else(|| {
                                                format!("<handle:{}>(<startup>)", g.primary_type_name())
                                            });
                                            let fname = inp
                                                .split('(')
                                                .next()
                                                .unwrap_or(g.primary_type_name())
                                                .to_string();
                                            local_findings.push(ProbeFinding {
                                                function: fname,
                                                kind: if rres.timed_out {
                                                    "TIMEOUT".into()
                                                } else {
                                                    "RUNTIME_CRASH".into()
                                                },
                                                input: inp,
                                                detail: if diag.is_empty() {
                                                    format!(
                                                        "{pname} exited with code {}",
                                                        rres.exit_code
                                                    )
                                                } else {
                                                    diag
                                                },
                                            });
                                        }
                                    }
                                } else if diff_driver_ref.is_none() {
                                    let err = trim_tail(&bres.stderr, 400);
                                    local_findings.push(ProbeFinding {
                                        function: "<build>".into(),
                                        kind: "BUILD_FAILED".into(),
                                        input: pname.clone(),
                                        detail: trim_tail(&bres.stderr, 260),
                                    });
                                    return Ok((
                                        ProbeProfileRun {
                                            name: pname,
                                            build_exit: bres.exit_code,
                                            run_exit: -1,
                                            timed_out: bres.timed_out,
                                            duration_ms: total_ms,
                                            calls_completed: 0,
                                            stderr_tail: err,
                                            results: BTreeMap::new(),
                                        },
                                        local_findings,
                                    ));
                                }
                            }

                            Ok((
                                ProbeProfileRun {
                                    name: pname,
                                    build_exit: 0,
                                    run_exit: worst_exit,
                                    timed_out: any_timeout,
                                    duration_ms: total_ms,
                                    calls_completed: merged_results.len(),
                                    stderr_tail: last_err,
                                    results: merged_results,
                                },
                                local_findings,
                            ))
                        })
                    })
                    .collect();
                handles
                    .into_iter()
                    .map(|h| {
                        h.join()
                            .unwrap_or_else(|_| Err("Stage B worker thread panicked".into()))
                    })
                    .collect()
            });

        for item in stage_b_results {
            let (prof_run, prof_findings) = item?;
            runs.push(prof_run);
            findings.extend(prof_findings);
        }
        runs.push(ubsan_run);

        // Differential comparison across -O0 vs -O2 / -O3 / zig_O2 (covering both stateless & handle-graph paths!)
        // Plus floating-point non-finite (NaN/Inf) output detection on finite inputs.
        let mut reported_div_funcs = BTreeSet::new();
        let mut reported_nan_funcs = BTreeSet::new();
        let mut div_cids: BTreeMap<String, usize> = BTreeMap::new();
        if let Some(o0) = runs.iter().find(|r| r.name == o0_name) {
            for (&cid, (inp, v0)) in &o0.results {
                // Only flag NAN/INF on pure stateless calls (opaque handle getters like
                // `cJSON_GetNumberValue(non_number)` intentionally return NAN as an error sentinel).
                if cid < 50_000_000
                    && matches!(v0.as_str(), "NAN" | "INF" | "-INF")
                    && !inp.contains("NAN")
                    && !inp.contains("INF")
                {
                    let fname = inp.split('(').next().unwrap_or("<fn>").to_string();
                    if reported_nan_funcs.insert(fname.clone()) {
                        findings.push(ProbeFinding {
                            function: fname,
                            kind: "NON_FINITE_OUTPUT".into(),
                            input: inp.clone(),
                            detail: format!("{o0_name} produced {v0} on finite input"),
                        });
                    }
                }
            }
            for other in runs
                .iter()
                .filter(|r| r.name != o0_name && r.name != ubsan_name)
            {
                for (&cid, (inp, v0)) in &o0.results {
                    if let Some((_, v1)) = other.results.get(&cid) {
                        if v0 != v1 {
                            let fname = inp.split('(').next().unwrap_or("<fn>").to_string();
                            let key = format!("{fname}:{}", other.name);
                            if reported_div_funcs.insert(key) {
                                div_cids.entry(fname.clone()).or_insert(cid);
                                findings.push(ProbeFinding {
                                    function: fname,
                                    kind: "COMPILER_DIVERGENCE".into(),
                                    input: inp.clone(),
                                    detail: format!(
                                        "{o0_name} returned {v0}, but {} returned {v1} on identical input",
                                        other.name
                                    ),
                                });
                            }
                        }
                    }
                }
            }
        }
        // In dual-compiler mode, also flag cross-compiler clang_O2 != zig_O2 divergence directly
        if add_zig_dual {
            if let (Some(c2), Some(z2)) = (
                runs.iter().find(|r| r.name == "clang_O2"),
                runs.iter().find(|r| r.name == "zig_O2"),
            ) {
                for (&cid, (inp, v0)) in &c2.results {
                    if let Some((_, v1)) = z2.results.get(&cid) {
                        if v0 != v1 {
                            let fname = inp.split('(').next().unwrap_or("<fn>").to_string();
                            let key = format!("{fname}:clang_O2_vs_zig_O2");
                            if reported_div_funcs.insert(key) {
                                div_cids.entry(fname.clone()).or_insert(cid);
                                findings.push(ProbeFinding {
                                    function: fname,
                                    kind: "COMPILER_DIVERGENCE".into(),
                                    input: inp.clone(),
                                    detail: format!(
                                        "clang_O2 returned {v0}, but zig_O2 returned {v1} on identical input"
                                    ),
                                });
                            }
                        }
                    }
                }
            }
        }

        // === STAGE C: Standalone Reproducer Synthesis + Stateful / Handle-Graph ddmin Minimization ===
        let repro_res = findings
            .iter()
            .find(|f| {
                f.kind == "SANITIZER_TRAP"
                    || f.kind == "COMPILER_DIVERGENCE"
                    || f.kind == "RUNTIME_CRASH"
                    || f.kind == "TIMEOUT"
            })
            .and_then(|f| {
                if let Some((gidx, steps, crashed_in_cleanup)) = hg_crash_episodes.get(&f.function)
                {
                    return synthesize_and_minimize_handle_reproducer(
                        &handle_graphs[*gidx],
                        steps,
                        *crashed_in_cleanup,
                        f,
                        c_files,
                        include_dirs,
                        is_cpp,
                        &cc_prefix,
                        &td,
                        &run_env,
                    );
                }
                if let Some(&cid) = div_cids.get(&f.function) {
                    if let Some((gidx, steps)) = hg_cid_to_episode.get(&cid) {
                        return synthesize_and_minimize_handle_reproducer(
                            &handle_graphs[*gidx],
                            steps,
                            false,
                            f,
                            c_files,
                            include_dirs,
                            is_cpp,
                            &cc_prefix,
                            &td,
                            &run_env,
                        );
                    }
                }
                let trace = fn_traces
                    .get(&f.function)
                    .map(|v| v.as_slice())
                    .unwrap_or(&[]);
                synthesize_and_minimize_reproducer(
                    &sigs,
                    f,
                    trace,
                    c_files,
                    include_dirs,
                    is_cpp,
                    &cc_prefix,
                    &td,
                    &run_env,
                )
            });

        let (repro_c, repro_verified, repro_calls, repro_orig_trace) = match repro_res {
            Some(rr) => (Some(rr.code), rr.verified, rr.call_count, rr.original_trace_len),
            None => (None, false, 0, 0),
        };

        let total_inputs = runs.iter().map(|r| r.calls_completed).max().unwrap_or(0);
        let passed = findings.is_empty();
        let mut func_names: Vec<String> = Vec::new();
        let mut seen_out = BTreeSet::new();
        for x in &sigs {
            if seen_out.insert(x.name.clone()) {
                func_names.push(x.name.clone());
            }
        }
        for g in &handle_graphs {
            for nm in g.all_function_names() {
                if seen_out.insert(nm.clone()) {
                    func_names.push(nm);
                }
            }
        }
        let kind_str = if is_cpp { "cpp" } else { "c" };
        let digest_input = format!(
            "{kind_str}:{:?}:{}:{}",
            func_names,
            total_inputs,
            findings.len()
        );
        Ok(ProbeReport {
            kind: kind_str.into(),
            functions: func_names,
            total_inputs,
            coverage: if total_cov.edges_total > 0 {
                Some(total_cov)
            } else {
                None
            },
            profiles: runs,
            findings,
            repro_c,
            repro_verified,
            repro_calls,
            repro_orig_trace,
            passed,
            canary_ok: canary.enforced,
            report_sha256: hash_bytes(digest_input.as_bytes()),
        })
    })();

    let _ = fs::remove_dir_all(&td);
    res
}

/* ================= RUST ZERO-TEST PROBE + STATEFUL IMPL SYNTHESIS ================= */

