//! VERSO CLI v0.10.0: Zero-flag repo auto-discovery, C/C++ handle-graph lifecycle synthesis, upgraded Rust/Zig zero-test synthesis, allowlist OS-sandboxed agent cage & builds (read/write/net/env), transactional rollback apply, HMAC-SHA256 receipts, stateful ddmin, bdiff & SARIF/HTML.

mod bdiff;
mod cage;
mod demo;
mod discover;
mod git;
mod json;
mod literals;
mod manifest;
mod mcp;
mod probe;
mod probe_py;
mod probe_zig;
mod report;
mod repro;
mod runner;
mod sandbox;
mod scope;
mod sha256;

use bdiff::{
    bdiff_to_json, format_bdiff_report, run_bdiff_c_files, run_bdiff_py_files, run_bdiff_repo,
    run_bdiff_zig_files,
};
use cage::{format_cage_report, run_caged_agent, AgentIsolation};
use demo::run_demo;
use discover::{
    discover_repo_targets, find_cargo_root_for_file, DiscoveredTarget, LangHint,
};
use git::{install_pre_commit_hook, uninstall_pre_commit_hook};
use manifest::VersoManifest;
use mcp::serve_stdio;
use probe::{
    format_probe_report, probe_to_json, run_c_probe_with_backend, run_rust_probe, CcBackend,
};
use probe_py::run_python_probe;
use probe_zig::run_zig_probe;
use report::{bdiff_to_html, check_to_html, check_to_sarif, probe_to_html, probe_to_sarif};
use runner::{
    format_terminal_report, load_sign_key, run_check_with_key, verify_receipt_with_key,
    CandidateSource,
};
use sandbox::{run_internal_canary, verify_canary};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

fn usage() {
    let ver = env!("CARGO_PKG_VERSION");
    eprintln!(
        "verso {ver}: Host-owned OS-sandboxed verification gate, fail-closed 5-language synthesis, transactional apply & HMAC receipts (Symbolon Labs)\n\
         \n\
         USAGE:\n\
         \tverso demo\n\
         \tverso selftest\n\
         \tverso init [--repo <dir>] [--kind <c|rust>] [--project <name>] [--out <verso.json>]\n\
         \tverso probe [dir | file...] [--files <f1> [f2 ...] [-I <inc> ...] [--cc <auto|clang|zig|dual>] [--repro <out.c>]] [--repo <dir>] [--c|--rust|--zig|--python] [--target-dir <dir>] [--sarif <out.sarif>] [--html <out.html>] [--json]\n\
         \tverso bdiff (--old <old.c|cpp|py|zig> --new <new.c|cpp|py|zig> [-I <inc> ...] [--cc <auto|clang|zig|dual>] | --repo <dir> (--git | --staged | --overlay <dir> | --patch <file> | --candidate <dir>) [-I <inc> ...] [--target-dir <dir>]) [--html <out.html>] [--json]\n\
         \tverso run --repo <dir> --manifest <verso.json> [--probe] [--probe-strict] [--agent-net | --unsandboxed-agent] [--agent-read <dir> ...] [--agent-env <VAR> ...] [--apply] [--sign-key <path>] [--receipt <out.json>] [--sarif <out.sarif>] [--html <out.html>] [--target-dir <dir>] [--json] -- <cmd...>\n\
         \tverso check --repo <dir> --manifest <verso.json>\n\
         \t            (--git | --staged | --overlay <dir> | --patch <file> | --candidate <dir>)\n\
         \t            [--sign-key <path>] [--receipt <out.json>] [--sarif <out.sarif>] [--html <out.html>] [--apply] [--target-dir <cargo_target>] [--json]\n\
         \tverso hook install --repo <dir> [--manifest <verso.json>] [--force]\n\
         \tverso hook uninstall --repo <dir>\n\
         \tverso mcp --repo <dir> --manifest <verso.json> [--allow-apply] [--sign-key <path>] [--receipt-dir <dir>] [--target-dir <dir>]\n\
         \tverso verify-receipt <receipt.json> [--manifest <verso.json>] [--repo <dir>] [--sign-key <path>]\n"
    );
}

#[derive(Default)]
struct ParsedArgs {
    bools: std::collections::BTreeSet<String>,
    vals: std::collections::BTreeMap<String, Vec<String>>,
    files: Vec<PathBuf>,
    positionals: Vec<String>,
}

impl ParsedArgs {
    fn has(&self, name: &str) -> bool {
        self.bools.contains(name)
    }

    fn val(&self, name: &str) -> Option<String> {
        self.vals.get(name).and_then(|v| v.last().cloned())
    }

    fn all_vals(&self, name: &str) -> Vec<String> {
        self.vals.get(name).cloned().unwrap_or_default()
    }
}

/// Fail-closed CLI flag parser supporting `--flag val`, `--flag=val`, `-I dir`, `-Idir`,
/// and `--files f1 f2 ...`. Any unknown flag or missing value returns an explicit error
/// so typos like `--sign_key` or `--probe-stict` can never silently downgrade security.
fn parse_flags(
    args: &[String],
    bool_flags: &[&str],
    val_flags: &[&str],
    allow_files_list: bool,
    max_positionals: usize,
) -> Result<ParsedArgs, String> {
    let mut out = ParsedArgs::default();
    let mut i = 0usize;
    while i < args.len() {
        let a = &args[i];
        if allow_files_list && a == "--files" {
            i += 1;
            let start = out.files.len();
            while i < args.len() && !args[i].starts_with('-') {
                out.files.push(PathBuf::from(&args[i]));
                i += 1;
            }
            if out.files.len() == start {
                return Err("flag '--files' requires at least one file path".into());
            }
            continue;
        }
        if a.starts_with("-I") && a.len() > 2 && val_flags.contains(&"-I") {
            out.vals
                .entry("-I".into())
                .or_default()
                .push(a[2..].to_string());
            i += 1;
            continue;
        }
        if let Some((flag, inline_val)) = a.split_once('=') {
            if flag.starts_with("--") {
                if val_flags.contains(&flag) {
                    if inline_val.is_empty() {
                        return Err(format!("flag '{flag}' requires a non-empty value"));
                    }
                    out.vals
                        .entry(flag.to_string())
                        .or_default()
                        .push(inline_val.to_string());
                    i += 1;
                    continue;
                }
                if bool_flags.contains(&flag) {
                    return Err(format!("boolean flag '{flag}' does not take a value"));
                }
                return Err(format!("unknown flag '{flag}'"));
            }
        }
        if bool_flags.contains(&a.as_str()) {
            out.bools.insert(a.clone());
            i += 1;
            continue;
        }
        if val_flags.contains(&a.as_str()) {
            if i + 1 >= args.len() {
                return Err(format!("flag '{a}' requires a value"));
            }
            out.vals
                .entry(a.clone())
                .or_default()
                .push(args[i + 1].clone());
            i += 2;
            continue;
        }
        if a.starts_with('-') {
            return Err(format!("unknown flag '{a}'"));
        }
        if out.positionals.len() < max_positionals {
            out.positionals.push(a.clone());
            i += 1;
            continue;
        }
        return Err(format!("unexpected positional argument '{a}'"));
    }
    Ok(out)
}

fn write_artifact_file(path: &str, content: &str) -> Result<(), String> {
    if let Some(parent) = Path::new(path).parent() {
        if !parent.as_os_str().is_empty() {
            let _ = fs::create_dir_all(parent);
        }
    }
    fs::write(path, content).map_err(|e| format!("failed to write {path}: {e}"))
}

fn parse_candidate_source(p: &ParsedArgs) -> Result<CandidateSource, String> {
    let mut sources: Vec<CandidateSource> = Vec::new();
    if p.has("--git") {
        sources.push(CandidateSource::GitWorktree);
    }
    if p.has("--staged") {
        sources.push(CandidateSource::GitStaged);
    }
    if let Some(v) = p.val("--overlay") {
        sources.push(CandidateSource::Overlay(PathBuf::from(v)));
    }
    if let Some(v) = p.val("--patch") {
        sources.push(CandidateSource::UnifiedDiff(PathBuf::from(v)));
    }
    if let Some(v) = p.val("--candidate") {
        sources.push(CandidateSource::CandidateDir(PathBuf::from(v)));
    }
    match sources.len() {
        0 => Err("specify one of --git, --staged, --overlay, --patch, or --candidate".into()),
        1 => Ok(sources.into_iter().next().unwrap()),
        _ => Err("specify only ONE of --git, --staged, --overlay, --patch, or --candidate".into()),
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        usage();
        return ExitCode::from(2);
    }

    match args[1].as_str() {
        "--internal-canary" => {
            if args.len() != 5 {
                return ExitCode::from(2);
            }
            let port: u16 = args[4].parse().unwrap_or(0);
            let code = run_internal_canary(&args[2], &args[3], port);
            ExitCode::from(code as u8)
        }
        "-V" | "--version" | "version" => {
            println!("verso {}", env!("CARGO_PKG_VERSION"));
            ExitCode::SUCCESS
        }
        "demo" => {
            if args.len() > 2 {
                eprintln!("error: verso demo takes no arguments");
                return ExitCode::from(2);
            }
            match run_demo() {
                Ok(()) => ExitCode::SUCCESS,
                Err(e) => {
                    eprintln!("demo failed: {e}");
                    ExitCode::from(1)
                }
            }
        }
        "selftest" => {
            if args.len() > 2 {
                eprintln!("error: verso selftest takes no arguments");
                return ExitCode::from(2);
            }
            let c = verify_canary();
            println!(
                "sandbox_canary: backend={} enforced={} read_blocked={} write_blocked={} net_blocked={} detail={}",
                c.backend, c.enforced, c.read_blocked, c.write_blocked, c.net_blocked, c.detail
            );
            if c.enforced {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(1)
            }
        }
        "init" => {
            let parsed = match parse_flags(
                &args[2..],
                &[],
                &["--repo", "--kind", "--project", "--out"],
                false,
                0,
            ) {
                Ok(p) => p,
                Err(e) => {
                    eprintln!("error: {e}");
                    return ExitCode::from(2);
                }
            };
            let repo_arg = parsed.val("--repo");
            let kind_arg = parsed.val("--kind");
            let proj_arg = parsed.val("--project");
            let out = parsed.val("--out").unwrap_or_else(|| {
                if let Some(ref r) = repo_arg {
                    Path::new(r).join("verso.json").to_string_lossy().into_owned()
                } else {
                    "verso.json".into()
                }
            });

            let generated = if let Some(ref r) = repo_arg {
                VersoManifest::auto_init(Path::new(r), proj_arg.as_deref(), kind_arg.as_deref())
            } else {
                let kind = kind_arg.unwrap_or_else(|| "c".into());
                let project = proj_arg.unwrap_or_else(|| "project".into());
                match kind.as_str() {
                    "c" => Ok(("c".into(), VersoManifest::template_c(&project))),
                    "rust" => Ok(("rust".into(), VersoManifest::template_rust(&project))),
                    other => Err(format!("unsupported kind '{other}' (use c or rust)")),
                }
            };

            match generated {
                Ok((kind, content)) => {
                    if let Err(e) = fs::write(&out, content) {
                        eprintln!("error: failed to write {out}: {e}");
                        return ExitCode::from(1);
                    }
                    println!("wrote verso manifest ({kind}) to {out}");
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    eprintln!("error: {e}");
                    ExitCode::from(2)
                }
            }
        }
        "probe" => {
            let parsed = match parse_flags(
                &args[2..],
                &["--json", "--c", "--rust", "--python", "--zig"],
                &[
                    "--cc",
                    "--repo",
                    "--repro",
                    "--sarif",
                    "--html",
                    "--target-dir",
                    "-I",
                ],
                true,
                16,
            ) {
                Ok(p) => p,
                Err(e) => {
                    eprintln!("error: {e}");
                    return ExitCode::from(2);
                }
            };
            let json_mode = parsed.has("--json");
            let c_mode = parsed.has("--c");
            let rust_mode = parsed.has("--rust");
            let py_mode = parsed.has("--python");
            let zig_mode = parsed.has("--zig");
            let cc_backend = match parsed.val("--cc") {
                Some(ref raw) => match CcBackend::parse(raw) {
                    Ok(b) => b,
                    Err(e) => {
                        eprintln!("error: {e}");
                        return ExitCode::from(2);
                    }
                },
                None => CcBackend::Auto,
            };
            let mut repo_arg = parsed.val("--repo");
            let repro_out = parsed.val("--repro");
            let sarif_out = parsed.val("--sarif");
            let html_out = parsed.val("--html");
            let target_dir = parsed.val("--target-dir").map(PathBuf::from);
            let mut incs: Vec<PathBuf> = parsed
                .all_vals("-I")
                .into_iter()
                .map(PathBuf::from)
                .collect();
            let mut files = parsed.files;

            if !parsed.positionals.is_empty() {
                if !files.is_empty() {
                    eprintln!("error: cannot mix positional paths with --files");
                    return ExitCode::from(2);
                }
                if parsed.positionals.len() == 1 && Path::new(&parsed.positionals[0]).is_dir() {
                    if repo_arg.is_some() {
                        eprintln!("error: cannot pass both --repo and a positional directory");
                        return ExitCode::from(2);
                    }
                    repo_arg = Some(parsed.positionals[0].clone());
                } else {
                    for pos in &parsed.positionals {
                        let pp = Path::new(pos);
                        if !pp.exists() {
                            eprintln!("error: path does not exist: {pos}");
                            return ExitCode::from(2);
                        }
                        if pp.is_dir() {
                            eprintln!(
                                "error: pass a single directory (`verso probe <dir>`) or file paths, not mixed dirs and files"
                            );
                            return ExitCode::from(2);
                        }
                        files.push(pp.to_path_buf());
                    }
                }
            }

            let lang_flags = usize::from(c_mode)
                + usize::from(rust_mode)
                + usize::from(py_mode)
                + usize::from(zig_mode);
            if lang_flags > 1 {
                eprintln!("error: specify at most one of --c, --rust, --zig, or --python");
                return ExitCode::from(2);
            }

            let mut fallback_uri = files
                .first()
                .map(|p| p.to_string_lossy().into_owned())
                .unwrap_or_else(|| "target".into());

            let res = if files.is_empty() {
                let target_root = repo_arg
                    .as_deref()
                    .map(PathBuf::from)
                    .unwrap_or_else(|| PathBuf::from("."));
                let hint = if c_mode {
                    LangHint::C
                } else if rust_mode {
                    LangHint::Rust
                } else if zig_mode {
                    LangHint::Zig
                } else if py_mode {
                    LangHint::Python
                } else {
                    LangHint::Auto
                };
                match discover_repo_targets(&target_root, hint) {
                    Ok(DiscoveredTarget::Rust { repo, files: dfiles }) => {
                        if let Some(first) = dfiles.first() {
                            fallback_uri = first.to_string_lossy().into_owned();
                        }
                        if !json_mode {
                            let names: Vec<String> = dfiles
                                .iter()
                                .map(|p| p.to_string_lossy().into_owned())
                                .collect();
                            eprintln!(
                                "verso: auto-discovered rust targets in {}: {}",
                                repo.display(),
                                names.join(", ")
                            );
                        }
                        run_rust_probe(&repo, &dfiles, target_dir.as_deref())
                    }
                    Ok(DiscoveredTarget::Zig { files: dfiles }) => {
                        if let Some(first) = dfiles.first() {
                            fallback_uri = first.to_string_lossy().into_owned();
                        }
                        if !json_mode {
                            let names: Vec<String> = dfiles
                                .iter()
                                .map(|p| {
                                    p.strip_prefix(&target_root)
                                        .unwrap_or(p)
                                        .to_string_lossy()
                                        .into_owned()
                                })
                                .collect();
                            eprintln!("verso: auto-discovered zig targets: {}", names.join(", "));
                        }
                        run_zig_probe(&dfiles, None)
                    }
                    Ok(DiscoveredTarget::C {
                        files: dfiles,
                        include_dirs,
                    }) => {
                        if let Some(first) = dfiles.first() {
                            fallback_uri = first.to_string_lossy().into_owned();
                        }
                        for d in include_dirs {
                            if !incs.contains(&d) {
                                incs.push(d);
                            }
                        }
                        if !json_mode {
                            let names: Vec<String> = dfiles
                                .iter()
                                .map(|p| {
                                    p.strip_prefix(&target_root)
                                        .unwrap_or(p)
                                        .to_string_lossy()
                                        .into_owned()
                                })
                                .collect();
                            eprintln!("verso: auto-discovered c/c++ targets: {}", names.join(", "));
                        }
                        run_c_probe_with_backend(&dfiles, &incs, None, cc_backend)
                    }
                    Ok(DiscoveredTarget::Python { files: dfiles }) => {
                        if let Some(first) = dfiles.first() {
                            fallback_uri = first.to_string_lossy().into_owned();
                        }
                        if !json_mode {
                            let names: Vec<String> = dfiles
                                .iter()
                                .map(|p| {
                                    p.strip_prefix(&target_root)
                                        .unwrap_or(p)
                                        .to_string_lossy()
                                        .into_owned()
                                })
                                .collect();
                            eprintln!(
                                "verso: auto-discovered python targets: {}",
                                names.join(", ")
                            );
                        }
                        run_python_probe(&dfiles, None)
                    }
                    Err(e) => Err(e),
                }
            } else {
                let is_py = py_mode
                    || files
                        .iter()
                        .any(|p| p.extension().and_then(|e| e.to_str()) == Some("py"));
                let is_zig = zig_mode
                    || files
                        .iter()
                        .any(|p| p.extension().and_then(|e| e.to_str()) == Some("zig"));
                let is_rs = rust_mode
                    || files
                        .iter()
                        .any(|p| p.extension().and_then(|e| e.to_str()) == Some("rs"));

                if is_py {
                    run_python_probe(&files, None)
                } else if is_zig {
                    run_zig_probe(&files, None)
                } else if is_rs {
                    let resolved_repo = match repo_arg {
                        Some(ref r) => Some(PathBuf::from(r)),
                        None => find_cargo_root_for_file(&files[0]),
                    };
                    let Some(crate_root) = resolved_repo else {
                        eprintln!(
                            "error: Rust probe requires a Cargo.toml (pass --repo <dir>)"
                        );
                        return ExitCode::from(2);
                    };
                    let canon_root =
                        fs::canonicalize(&crate_root).unwrap_or_else(|_| crate_root.clone());
                    let rel_files: Vec<PathBuf> = files
                        .iter()
                        .map(|f| {
                            if f.is_absolute() || repo_arg.is_none() {
                                let cf = fs::canonicalize(f).unwrap_or_else(|_| f.clone());
                                cf.strip_prefix(&canon_root)
                                    .map(|p| p.to_path_buf())
                                    .unwrap_or_else(|_| f.clone())
                            } else {
                                f.clone()
                            }
                        })
                        .collect();
                    run_rust_probe(&crate_root, &rel_files, target_dir.as_deref())
                } else {
                    if let Some(ref r) = repo_arg {
                        for sdir in ["src", "include", "."] {
                            let p = Path::new(r).join(sdir);
                            if p.is_dir() {
                                incs.push(p);
                            }
                        }
                    }
                    for f in &files {
                        if let Some(parent) = f.parent() {
                            if !parent.as_os_str().is_empty() {
                                incs.push(parent.to_path_buf());
                            }
                        }
                    }
                    run_c_probe_with_backend(&files, &incs, None, cc_backend)
                }
            };

            match res {
                Ok(rep) => {
                    if let (Some(rp), Some(ref rc)) = (repro_out, &rep.repro_c) {
                        if let Err(e) = write_artifact_file(&rp, rc) {
                            eprintln!("error: {e}");
                            return ExitCode::from(1);
                        }
                    }
                    if let Some(sp) = sarif_out {
                        let sarif = probe_to_sarif(&rep, &fallback_uri).to_pretty();
                        if let Err(e) = write_artifact_file(&sp, &sarif) {
                            eprintln!("error: {e}");
                            return ExitCode::from(1);
                        }
                    }
                    if let Some(hp) = html_out {
                        let html = probe_to_html(&rep);
                        if let Err(e) = write_artifact_file(&hp, &html) {
                            eprintln!("error: {e}");
                            return ExitCode::from(1);
                        }
                    }
                    if json_mode {
                        print!("{}", probe_to_json(&rep).to_pretty());
                    } else {
                        print!("{}", format_probe_report(&rep));
                    }
                    if rep.passed {
                        ExitCode::SUCCESS
                    } else {
                        ExitCode::from(1)
                    }
                }
                Err(e) => {
                    eprintln!("PROBE ERROR: {e}");
                    ExitCode::from(2)
                }
            }
        }
        "bdiff" => {
            let parsed = match parse_flags(
                &args[2..],
                &["--json", "--git", "--staged"],
                &[
                    "--html",
                    "--cc",
                    "--old",
                    "--new",
                    "--repo",
                    "--overlay",
                    "--patch",
                    "--candidate",
                    "--target-dir",
                    "-I",
                ],
                false,
                0,
            ) {
                Ok(p) => p,
                Err(e) => {
                    eprintln!("error: {e}");
                    return ExitCode::from(2);
                }
            };
            let json_mode = parsed.has("--json");
            let html_out = parsed.val("--html");
            let incs: Vec<PathBuf> = parsed
                .all_vals("-I")
                .into_iter()
                .map(PathBuf::from)
                .collect();
            let target_dir = parsed.val("--target-dir").map(PathBuf::from);

            let cc_backend = match parsed.val("--cc") {
                Some(ref raw) => match CcBackend::parse(raw) {
                    Ok(b) => b,
                    Err(e) => {
                        eprintln!("error: {e}");
                        return ExitCode::from(2);
                    }
                },
                None => CcBackend::Auto,
            };

            let res = if let (Some(old_p), Some(new_p)) =
                (parsed.val("--old"), parsed.val("--new"))
            {
                if old_p.ends_with(".py") || new_p.ends_with(".py") {
                    run_bdiff_py_files(Path::new(&old_p), Path::new(&new_p))
                } else if old_p.ends_with(".zig") || new_p.ends_with(".zig") {
                    run_bdiff_zig_files(Path::new(&old_p), Path::new(&new_p))
                } else {
                    run_bdiff_c_files(Path::new(&old_p), Path::new(&new_p), &incs, cc_backend)
                }
            } else if let Some(repo) = parsed.val("--repo") {
                match parse_candidate_source(&parsed) {
                    Ok(source) => {
                        run_bdiff_repo(Path::new(&repo), &source, &incs, target_dir.as_deref())
                    }
                    Err(e) => Err(e),
                }
            } else {
                Err("specify either (--old <a.c|cpp|py|zig> --new <b.c|cpp|py|zig>) or (--repo <dir> --git|--staged|--overlay|--patch|--candidate)".into())
            };

            match res {
                Ok(rep) => {
                    if let Some(hp) = html_out {
                        let html = bdiff_to_html(&rep);
                        if let Err(e) = write_artifact_file(&hp, &html) {
                            eprintln!("error: {e}");
                            return ExitCode::from(1);
                        }
                    }
                    if json_mode {
                        print!("{}", bdiff_to_json(&rep).to_pretty());
                    } else {
                        print!("{}", format_bdiff_report(&rep));
                    }
                    if rep.candidate_passed {
                        ExitCode::SUCCESS
                    } else {
                        ExitCode::from(1)
                    }
                }
                Err(e) => {
                    eprintln!("BDIFF ERROR: {e}");
                    ExitCode::from(2)
                }
            }
        }
        "run" => {
            let sub = &args[2..];
            let Some(sep) = sub.iter().position(|a| a == "--") else {
                eprintln!("error: verso run requires `-- <command...>`");
                usage();
                return ExitCode::from(2);
            };
            let opts = &sub[..sep];
            let agent_cmd = &sub[sep + 1..];
            let parsed = match parse_flags(
                opts,
                &[
                    "--probe",
                    "--probe-strict",
                    "--agent-net",
                    "--unsandboxed-agent",
                    "--apply",
                    "--json",
                ],
                &[
                    "--repo",
                    "--manifest",
                    "--agent-read",
                    "--agent-env",
                    "--receipt",
                    "--sarif",
                    "--html",
                    "--target-dir",
                    "--sign-key",
                ],
                false,
                0,
            ) {
                Ok(p) => p,
                Err(e) => {
                    eprintln!("error: {e}");
                    return ExitCode::from(2);
                }
            };
            let Some(repo) = parsed.val("--repo") else {
                eprintln!("error: verso run requires --repo <dir>");
                return ExitCode::from(2);
            };
            let Some(manifest) = parsed.val("--manifest") else {
                eprintln!("error: verso run requires --manifest <verso.json>");
                return ExitCode::from(2);
            };
            let enable_probe = parsed.has("--probe");
            let probe_strict = parsed.has("--probe-strict");
            let agent_net = parsed.has("--agent-net");
            let unsandboxed_agent = parsed.has("--unsandboxed-agent");
            if agent_net && unsandboxed_agent {
                eprintln!("error: --agent-net and --unsandboxed-agent are mutually exclusive");
                return ExitCode::from(2);
            }
            let isolation = if unsandboxed_agent {
                AgentIsolation::WorkspaceCopyUnsandboxed
            } else if agent_net {
                AgentIsolation::OsSandboxWithNet
            } else {
                AgentIsolation::OsSandboxNoNet
            };
            let agent_reads: Vec<PathBuf> = parsed
                .all_vals("--agent-read")
                .into_iter()
                .map(PathBuf::from)
                .collect();
            let agent_envs = parsed.all_vals("--agent-env");
            let apply = parsed.has("--apply");
            let json_mode = parsed.has("--json");
            let receipt_out = parsed.val("--receipt");
            let sarif_out = parsed.val("--sarif");
            let html_out = parsed.val("--html");
            let target_dir = parsed.val("--target-dir").map(PathBuf::from);
            let sign_key_path = parsed.val("--sign-key").map(PathBuf::from);
            let sign_key = match load_sign_key(sign_key_path.as_deref()) {
                Ok(k) => k,
                Err(e) => {
                    eprintln!("error: {e}");
                    return ExitCode::from(2);
                }
            };

            match run_caged_agent(
                Path::new(&repo),
                Path::new(&manifest),
                agent_cmd,
                enable_probe,
                probe_strict,
                isolation,
                &agent_reads,
                &agent_envs,
                apply,
                target_dir.as_deref(),
                sign_key.as_deref(),
            ) {
                Ok(out) => {
                    let pretty = out.check.receipt_json.to_pretty();
                    if let Some(rp) = receipt_out {
                        if let Err(e) = write_artifact_file(&rp, &pretty) {
                            eprintln!("error: {e}");
                            return ExitCode::from(1);
                        }
                    }
                    let all_probes = out.all_probe_reports();
                    if let Some(sp) = sarif_out {
                        let sarif = check_to_sarif(&out.check, &all_probes).to_pretty();
                        if let Err(e) = write_artifact_file(&sp, &sarif) {
                            eprintln!("error: {e}");
                            return ExitCode::from(1);
                        }
                    }
                    if let Some(hp) = html_out {
                        let html = check_to_html(&out.check, &all_probes);
                        if let Err(e) = write_artifact_file(&hp, &html) {
                            eprintln!("error: {e}");
                            return ExitCode::from(1);
                        }
                    }
                    if json_mode {
                        print!("{pretty}");
                    } else {
                        print!("{}", format_cage_report(&out));
                    }
                    if out.accepted {
                        ExitCode::SUCCESS
                    } else {
                        ExitCode::from(1)
                    }
                }
                Err(e) => {
                    eprintln!("CAGE ERROR: {e}");
                    ExitCode::from(2)
                }
            }
        }
        "check" => {
            let parsed = match parse_flags(
                &args[2..],
                &["--git", "--staged", "--apply", "--json"],
                &[
                    "--repo",
                    "--manifest",
                    "--overlay",
                    "--patch",
                    "--candidate",
                    "--receipt",
                    "--sarif",
                    "--html",
                    "--target-dir",
                    "--sign-key",
                ],
                false,
                0,
            ) {
                Ok(p) => p,
                Err(e) => {
                    eprintln!("error: {e}");
                    return ExitCode::from(2);
                }
            };
            let Some(repo) = parsed.val("--repo") else {
                eprintln!("error: missing --repo");
                usage();
                return ExitCode::from(2);
            };
            let Some(manifest) = parsed.val("--manifest") else {
                eprintln!("error: missing --manifest");
                usage();
                return ExitCode::from(2);
            };
            let source = match parse_candidate_source(&parsed) {
                Ok(s) => s,
                Err(e) => {
                    eprintln!("error: {e}");
                    return ExitCode::from(2);
                }
            };
            let apply = parsed.has("--apply");
            let json_mode = parsed.has("--json");
            let receipt_out = parsed.val("--receipt");
            let sarif_out = parsed.val("--sarif");
            let html_out = parsed.val("--html");
            let target_dir = parsed.val("--target-dir").map(PathBuf::from);
            let sign_key_path = parsed.val("--sign-key").map(PathBuf::from);
            let sign_key = match load_sign_key(sign_key_path.as_deref()) {
                Ok(k) => k,
                Err(e) => {
                    eprintln!("error: {e}");
                    return ExitCode::from(2);
                }
            };

            match run_check_with_key(
                Path::new(&repo),
                Path::new(&manifest),
                &source,
                apply,
                target_dir.as_deref(),
                sign_key.as_deref(),
            ) {
                Ok(out) => {
                    let pretty = out.receipt_json.to_pretty();
                    if let Some(rp) = receipt_out {
                        if let Err(e) = write_artifact_file(&rp, &pretty) {
                            eprintln!("error: {e}");
                            return ExitCode::from(1);
                        }
                    }
                    if let Some(sp) = sarif_out {
                        let sarif = check_to_sarif(&out, &[]).to_pretty();
                        if let Err(e) = write_artifact_file(&sp, &sarif) {
                            eprintln!("error: {e}");
                            return ExitCode::from(1);
                        }
                    }
                    if let Some(hp) = html_out {
                        let html = check_to_html(&out, &[]);
                        if let Err(e) = write_artifact_file(&hp, &html) {
                            eprintln!("error: {e}");
                            return ExitCode::from(1);
                        }
                    }
                    if json_mode {
                        print!("{pretty}");
                    } else {
                        print!("{}", format_terminal_report(&out));
                    }
                    if out.accepted {
                        ExitCode::SUCCESS
                    } else {
                        ExitCode::from(1)
                    }
                }
                Err(e) => {
                    eprintln!("VERDICT: ERROR | {e}");
                    ExitCode::from(2)
                }
            }
        }
        "hook" => {
            if args.len() < 3 {
                usage();
                return ExitCode::from(2);
            }
            let action = args[2].as_str();
            match action {
                "install" => {
                    let parsed = match parse_flags(
                        &args[3..],
                        &["--force"],
                        &["--repo", "--manifest"],
                        false,
                        0,
                    ) {
                        Ok(p) => p,
                        Err(e) => {
                            eprintln!("error: {e}");
                            return ExitCode::from(2);
                        }
                    };
                    let repo = parsed.val("--repo").unwrap_or_else(|| ".".into());
                    let manifest = parsed.val("--manifest").unwrap_or_else(|| "verso.json".into());
                    let force = parsed.has("--force");
                    let exe = env::current_exe()
                        .and_then(fs::canonicalize)
                        .unwrap_or_else(|_| PathBuf::from("verso"));
                    match install_pre_commit_hook(Path::new(&repo), &manifest, &exe, force) {
                        Ok(p) => {
                            println!("installed verso pre-commit hook at {}", p.display());
                            ExitCode::SUCCESS
                        }
                        Err(e) => {
                            eprintln!("error: {e}");
                            ExitCode::from(1)
                        }
                    }
                }
                "uninstall" => {
                    let parsed = match parse_flags(&args[3..], &[], &["--repo"], false, 0) {
                        Ok(p) => p,
                        Err(e) => {
                            eprintln!("error: {e}");
                            return ExitCode::from(2);
                        }
                    };
                    let repo = parsed.val("--repo").unwrap_or_else(|| ".".into());
                    match uninstall_pre_commit_hook(Path::new(&repo)) {
                        Ok(true) => {
                            println!("removed verso pre-commit hook");
                            ExitCode::SUCCESS
                        }
                        Ok(false) => {
                            println!("no verso pre-commit hook installed");
                            ExitCode::SUCCESS
                        }
                        Err(e) => {
                            eprintln!("error: {e}");
                            ExitCode::from(1)
                        }
                    }
                }
                other => {
                    eprintln!("error: unknown hook action '{other}' (use install or uninstall)");
                    ExitCode::from(2)
                }
            }
        }
        "mcp" => {
            let parsed = match parse_flags(
                &args[2..],
                &["--allow-apply"],
                &[
                    "--repo",
                    "--manifest",
                    "--receipt-dir",
                    "--target-dir",
                    "--sign-key",
                ],
                false,
                0,
            ) {
                Ok(p) => p,
                Err(e) => {
                    eprintln!("error: {e}");
                    return ExitCode::from(2);
                }
            };
            let Some(repo) = parsed.val("--repo") else {
                eprintln!("error: verso mcp requires --repo <dir>");
                return ExitCode::from(2);
            };
            let Some(manifest) = parsed.val("--manifest") else {
                eprintln!("error: verso mcp requires --manifest <verso.json>");
                return ExitCode::from(2);
            };
            let allow_apply = parsed.has("--allow-apply");
            let receipt_dir = parsed.val("--receipt-dir").map(PathBuf::from);
            let target_dir = parsed.val("--target-dir").map(PathBuf::from);
            let sign_key_path = parsed.val("--sign-key").map(PathBuf::from);
            let sign_key = match load_sign_key(sign_key_path.as_deref()) {
                Ok(k) => k,
                Err(e) => {
                    eprintln!("error: {e}");
                    return ExitCode::from(2);
                }
            };
            match serve_stdio(
                Path::new(&repo),
                Path::new(&manifest),
                allow_apply,
                receipt_dir.as_deref(),
                target_dir.as_deref(),
                sign_key.as_deref(),
            ) {
                Ok(()) => ExitCode::SUCCESS,
                Err(e) => {
                    eprintln!("verso mcp error: {e}");
                    ExitCode::from(1)
                }
            }
        }
        "verify-receipt" => {
            let parsed = match parse_flags(
                &args[2..],
                &[],
                &["--manifest", "--repo", "--sign-key"],
                false,
                1,
            ) {
                Ok(p) => p,
                Err(e) => {
                    eprintln!("error: {e}");
                    return ExitCode::from(2);
                }
            };
            let Some(rpath_s) = parsed.positionals.first() else {
                usage();
                return ExitCode::from(2);
            };
            let rpath = PathBuf::from(rpath_s);
            let mpath = parsed.val("--manifest").map(PathBuf::from);
            let repopath = parsed.val("--repo").map(PathBuf::from);
            let sign_key_path = parsed.val("--sign-key").map(PathBuf::from);
            let sign_key = match load_sign_key(sign_key_path.as_deref()) {
                Ok(k) => k,
                Err(e) => {
                    eprintln!("error: {e}");
                    return ExitCode::from(2);
                }
            };
            match verify_receipt_with_key(
                &rpath,
                mpath.as_deref(),
                repopath.as_deref(),
                sign_key.as_deref(),
            ) {
                Ok(msg) => {
                    println!("RECEIPT VALID: {msg}");
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    eprintln!("RECEIPT INVALID: {e}");
                    ExitCode::from(1)
                }
            }
        }
        "-h" | "--help" | "help" => {
            usage();
            ExitCode::SUCCESS
        }
        other => {
            eprintln!("error: unknown subcommand '{other}'");
            usage();
            ExitCode::from(2)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn svec(items: &[&str]) -> Vec<String> {
        items.iter().map(|s| s.to_string()).collect()
    }

    #[test]
    fn cli_parser_rejects_typos_missing_values_and_supports_equals_syntax() {
        let p = parse_flags(
            &svec(&["--repo=/tmp/r", "--sign-key", "k.pem", "--apply"]),
            &["--apply"],
            &["--repo", "--sign-key"],
            false,
            0,
        )
        .unwrap();
        assert_eq!(p.val("--repo").as_deref(), Some("/tmp/r"));
        assert_eq!(p.val("--sign-key").as_deref(), Some("k.pem"));
        assert!(p.has("--apply"));

        // Typo like --sign_key MUST fail closed!
        assert!(parse_flags(
            &svec(&["--sign_key", "k.pem"]),
            &[],
            &["--sign-key"],
            false,
            0
        )
        .is_err());

        // Missing value MUST fail closed!
        assert!(parse_flags(&svec(&["--sign-key"]), &[], &["--sign-key"], false, 0).is_err());

        // Inline -Iinclude syntax supported
        let pi = parse_flags(&svec(&["-Isrc/inc"]), &[], &["-I"], false, 0).unwrap();
        assert_eq!(pi.all_vals("-I"), vec!["src/inc"]);
    }
}
