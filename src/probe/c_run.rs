//! C/C++ compiler orchestration (Clang / `zig cc` / dual), stream parsing, and finding classification.

use super::c_driver::synthesize_c_driver;
use super::c_parse::{classify_c_sig, parse_c_functions, CSigPattern};
use super::{
    CFuncSig, CoverageStats, EvoInput, ProbeFinding, ProbeProfileRun, ProbeReport, PROBE_SEQ,
};
use crate::literals::mine_c_files;
use crate::repro::synthesize_and_minimize_reproducer;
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
    let _ = fs::create_dir_all(&cc_tmp);
    run_workspace_sandboxed(
        cmd,
        td,
        &[td.to_path_buf(), cc_tmp],
        extra_read_dirs,
        &[],
        &BTreeMap::new(),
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
            let hex = inner.trim().strip_prefix("hex:")?;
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

    let mut sigs = Vec::new();
    let mut seen = BTreeSet::new();
    for cf in c_files {
        let src = fs::read_to_string(cf)
            .map_err(|e| format!("failed to read {}: {e}", cf.display()))?;
        for sig in parse_c_functions(&src) {
            if let Some(filter) = only_funcs {
                if !filter.contains(&sig.name) {
                    continue;
                }
            }
            if seen.insert(sig.name.clone()) {
                sigs.push(sig);
            }
        }
    }
    if sigs.is_empty() {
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
        let mut fn_traces: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let mut total_cov = CoverageStats {
            edges_hit: 0,
            edges_total: 0,
            evo_iters: 0,
            corpus_size: 0,
        };

        // === STAGE A: Coverage-Guided Evolutionary UBSan+ASan Discovery ===
        let cov_driver_path = td.join(format!("verso_cov_driver.{drv_ext}"));
        let cov_driver_code = synthesize_c_driver(&sigs, &dict, true, is_cpp, &BTreeMap::new());
        fs::write(&cov_driver_path, &cov_driver_code).map_err(|e| e.to_string())?;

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

        let cov_bin = td.join(format!("probe_{ubsan_name}"));
        if cov_build_ok {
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
                        detail: if diag.is_empty() {
                            format!("{ubsan_name} exited with code {}", rres.exit_code)
                        } else {
                            diag
                        },
                    });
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
        let diff_driver_path = td.join(format!("verso_diff_driver.{drv_ext}"));
        let diff_driver_code = synthesize_c_driver(&sigs, &dict, false, is_cpp, &discovered_evos);
        fs::write(&diff_driver_path, &diff_driver_code).map_err(|e| e.to_string())?;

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
        let diff_driver_ref = &diff_driver_path;
        let sigs_ref = &sigs;
        let cc_read_ref = &cc_read_dirs;
        let stage_b_results: Vec<Result<(ProbeProfileRun, Vec<ProbeFinding>), String>> =
            std::thread::scope(|s| {
                let handles: Vec<_> = opt_profiles
                    .into_iter()
                    .map(|(pname, prof_cc, flags)| {
                        s.spawn(move || -> Result<(ProbeProfileRun, Vec<ProbeFinding>), String> {
                            let mut local_findings = Vec::new();
                            let bin_path = td_ref.join(format!("probe_{pname}"));
                            let mut bcmd = prof_cc;
                            for fl in flags {
                                bcmd.push(fl.to_string());
                            }
                            for inc in include_dirs {
                                bcmd.push(format!("-I{}", inc.display()));
                            }
                            for cf in c_files {
                                bcmd.push(cf.to_string_lossy().into_owned());
                            }
                            bcmd.push(diff_driver_ref.to_string_lossy().into_owned());
                            bcmd.push("-lm".into());
                            bcmd.push("-o".into());
                            bcmd.push(bin_path.to_string_lossy().into_owned());

                            let bres = compile_c_sandboxed(&bcmd, td_ref, &pname, cc_read_ref, 30)?;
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
                                        duration_ms: bres.duration_ms,
                                        calls_completed: 0,
                                        stderr_tail: err,
                                        results: BTreeMap::new(),
                                    },
                                    local_findings,
                                ));
                            }

                            let mut merged_results = BTreeMap::new();
                            let mut worst_exit = 0i32;
                            let mut any_timeout = false;
                            let mut total_ms = bres.duration_ms;
                            let mut last_err = String::new();

                            for (fn_idx, sig) in sigs_ref.iter().enumerate() {
                                let rcmd = vec![
                                    bin_path.to_string_lossy().into_owned(),
                                    fn_idx.to_string(),
                                ];
                                let rres = run_command(&rcmd, td_ref, &BTreeMap::new(), true, &[], 15)?;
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

        // Differential comparison across -O0 vs -O2 / -O3 / zig_O2 (covering both grid & evolved paths!)
        // Plus floating-point non-finite (NaN/Inf) output detection on finite inputs.
        let mut reported_div_funcs = BTreeSet::new();
        let mut reported_nan_funcs = BTreeSet::new();
        if let Some(o0) = runs.iter().find(|r| r.name == o0_name) {
            for (inp, v0) in o0.results.values() {
                if matches!(v0.as_str(), "NAN" | "INF" | "-INF")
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

        // === STAGE C: Standalone Reproducer Synthesis + Stateful ddmin Minimization ===
        let repro_res = findings
            .iter()
            .find(|f| {
                f.kind == "SANITIZER_TRAP"
                    || f.kind == "COMPILER_DIVERGENCE"
                    || f.kind == "RUNTIME_CRASH"
            })
            .and_then(|f| {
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
        let func_names: Vec<String> = sigs.iter().map(|x| x.name.clone()).collect();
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

