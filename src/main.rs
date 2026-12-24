//! VERSO CLI v0.8.2: allowlist OS-sandboxed agent cage & builds (read/write/net/env), fail-closed 5-language synthesis, transactional rollback apply, HMAC-SHA256 receipts, stateful ddmin, bdiff & SARIF/HTML.

mod bdiff;
mod cage;
mod demo;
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
    eprintln!(
        "verso 0.8.2 — Host-owned OS-sandboxed verification gate, fail-closed 5-language synthesis, transactional apply & HMAC receipts (Symbolon Labs)\n\
         \n\
         USAGE:\n\
         \tverso demo\n\
         \tverso selftest\n\
         \tverso init [--repo <dir>] [--kind <c|rust>] [--project <name>] [--out <verso.json>]\n\
         \tverso probe (--files <f1> [f2 ...] [-I <inc> ...] [--cc <auto|clang|zig|dual>] [--repro <out.c>] | --repo <dir> --rust --files <rel...> [--target-dir <dir>]) [--sarif <out.sarif>] [--html <out.html>] [--json]\n\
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

fn flag_val(args: &[String], name: &str) -> Option<String> {
    let mut i = 0;
    while i < args.len() {
        if args[i] == name && i + 1 < args.len() {
            return Some(args[i + 1].clone());
        }
        i += 1;
    }
    None
}

fn all_flag_vals(args: &[String], name: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < args.len() {
        if args[i] == name && i + 1 < args.len() {
            out.push(args[i + 1].clone());
            i += 2;
            continue;
        }
        i += 1;
    }
    out
}

fn collect_files_flag(args: &[String]) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--files" {
            i += 1;
            while i < args.len() && !args[i].starts_with('-') {
                out.push(PathBuf::from(&args[i]));
                i += 1;
            }
        } else {
            i += 1;
        }
    }
    out
}

fn has_flag(args: &[String], name: &str) -> bool {
    args.iter().any(|a| a == name)
}

fn write_artifact_file(path: &str, content: &str) -> Result<(), String> {
    if let Some(parent) = Path::new(path).parent() {
        if !parent.as_os_str().is_empty() {
            let _ = fs::create_dir_all(parent);
        }
    }
    fs::write(path, content).map_err(|e| format!("failed to write {path}: {e}"))
}

fn parse_candidate_source(sub: &[String]) -> Result<CandidateSource, String> {
    if has_flag(sub, "--git") {
        Ok(CandidateSource::GitWorktree)
    } else if has_flag(sub, "--staged") {
        Ok(CandidateSource::GitStaged)
    } else if let Some(p) = flag_val(sub, "--overlay") {
        Ok(CandidateSource::Overlay(PathBuf::from(p)))
    } else if let Some(p) = flag_val(sub, "--patch") {
        Ok(CandidateSource::UnifiedDiff(PathBuf::from(p)))
    } else if let Some(p) = flag_val(sub, "--candidate") {
        Ok(CandidateSource::CandidateDir(PathBuf::from(p)))
    } else {
        Err("specify one of --git, --staged, --overlay, --patch, or --candidate".into())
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
        "demo" => match run_demo() {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("demo failed: {e}");
                ExitCode::from(1)
            }
        },
        "selftest" => {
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
            let sub = &args[2..];
            let repo_arg = flag_val(sub, "--repo");
            let kind_arg = flag_val(sub, "--kind");
            let proj_arg = flag_val(sub, "--project");
            let out = flag_val(sub, "--out").unwrap_or_else(|| {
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
            let sub = &args[2..];
            let json_mode = has_flag(sub, "--json");
            let rust_mode = has_flag(sub, "--rust");
            let py_mode = has_flag(sub, "--python");
            let zig_mode = has_flag(sub, "--zig");
            let cc_backend = match flag_val(sub, "--cc") {
                Some(ref raw) => match CcBackend::parse(raw) {
                    Ok(b) => b,
                    Err(e) => {
                        eprintln!("error: {e}");
                        return ExitCode::from(2);
                    }
                },
                None => CcBackend::Auto,
            };
            let repo_arg = flag_val(sub, "--repo");
            let repro_out = flag_val(sub, "--repro");
            let sarif_out = flag_val(sub, "--sarif");
            let html_out = flag_val(sub, "--html");
            let target_dir = flag_val(sub, "--target-dir").map(PathBuf::from);
            let files = collect_files_flag(sub);
            let mut incs: Vec<PathBuf> = all_flag_vals(sub, "-I")
                .into_iter()
                .map(PathBuf::from)
                .collect();

            let is_py = py_mode
                || files
                    .iter()
                    .any(|p| p.extension().and_then(|e| e.to_str()) == Some("py"));
            let is_zig = zig_mode
                || files
                    .iter()
                    .any(|p| p.extension().and_then(|e| e.to_str()) == Some("zig"));
            let is_rs = rust_mode
                || (repo_arg.is_some()
                    && files
                        .iter()
                        .any(|p| p.extension().and_then(|e| e.to_str()) == Some("rs")));

            let res = if is_py {
                if files.is_empty() {
                    eprintln!("error: verso probe requires --files <file.py ...>");
                    return ExitCode::from(2);
                }
                run_python_probe(&files, None)
            } else if is_zig {
                if files.is_empty() {
                    eprintln!("error: verso probe requires --files <file.zig ...>");
                    return ExitCode::from(2);
                }
                run_zig_probe(&files, None)
            } else if is_rs {
                let Some(ref r) = repo_arg else {
                    eprintln!("error: Rust probe requires --repo <dir>");
                    return ExitCode::from(2);
                };
                if files.is_empty() {
                    eprintln!("error: specify target Rust files via --files <src/foo.rs ...>");
                    return ExitCode::from(2);
                }
                run_rust_probe(Path::new(r), &files, target_dir.as_deref())
            } else {
                if files.is_empty() {
                    eprintln!("error: verso probe requires --files <file1.c|cpp|py|zig ...>");
                    usage();
                    return ExitCode::from(2);
                }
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
            };

            let fallback_uri = files
                .first()
                .map(|p| p.to_string_lossy().into_owned())
                .unwrap_or_else(|| "target".into());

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
            let sub = &args[2..];
            let json_mode = has_flag(sub, "--json");
            let html_out = flag_val(sub, "--html");
            let incs: Vec<PathBuf> = all_flag_vals(sub, "-I")
                .into_iter()
                .map(PathBuf::from)
                .collect();
            let target_dir = flag_val(sub, "--target-dir").map(PathBuf::from);

            let cc_backend = match flag_val(sub, "--cc") {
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
                (flag_val(sub, "--old"), flag_val(sub, "--new"))
            {
                if old_p.ends_with(".py") || new_p.ends_with(".py") {
                    run_bdiff_py_files(Path::new(&old_p), Path::new(&new_p))
                } else if old_p.ends_with(".zig") || new_p.ends_with(".zig") {
                    run_bdiff_zig_files(Path::new(&old_p), Path::new(&new_p))
                } else {
                    run_bdiff_c_files(Path::new(&old_p), Path::new(&new_p), &incs, cc_backend)
                }
            } else if let Some(repo) = flag_val(sub, "--repo") {
                match parse_candidate_source(sub) {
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
            let Some(repo) = flag_val(opts, "--repo") else {
                eprintln!("error: verso run requires --repo <dir>");
                return ExitCode::from(2);
            };
            let Some(manifest) = flag_val(opts, "--manifest") else {
                eprintln!("error: verso run requires --manifest <verso.json>");
                return ExitCode::from(2);
            };
            let enable_probe = has_flag(opts, "--probe");
            let probe_strict = has_flag(opts, "--probe-strict");
            let agent_net = has_flag(opts, "--agent-net");
            let unsandboxed_agent = has_flag(opts, "--unsandboxed-agent");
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
            let agent_reads: Vec<PathBuf> = all_flag_vals(opts, "--agent-read")
                .into_iter()
                .map(PathBuf::from)
                .collect();
            let agent_envs = all_flag_vals(opts, "--agent-env");
            let apply = has_flag(opts, "--apply");
            let json_mode = has_flag(opts, "--json");
            let receipt_out = flag_val(opts, "--receipt");
            let sarif_out = flag_val(opts, "--sarif");
            let html_out = flag_val(opts, "--html");
            let target_dir = flag_val(opts, "--target-dir").map(PathBuf::from);
            let sign_key_path = flag_val(opts, "--sign-key").map(PathBuf::from);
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
                    if let Some(sp) = sarif_out {
                        let sarif = check_to_sarif(&out.check, out.probe.as_ref()).to_pretty();
                        if let Err(e) = write_artifact_file(&sp, &sarif) {
                            eprintln!("error: {e}");
                            return ExitCode::from(1);
                        }
                    }
                    if let Some(hp) = html_out {
                        let html = check_to_html(&out.check, out.probe.as_ref());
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
            let sub = &args[2..];
            let Some(repo) = flag_val(sub, "--repo") else {
                eprintln!("error: missing --repo");
                usage();
                return ExitCode::from(2);
            };
            let Some(manifest) = flag_val(sub, "--manifest") else {
                eprintln!("error: missing --manifest");
                usage();
                return ExitCode::from(2);
            };
            let source = match parse_candidate_source(sub) {
                Ok(s) => s,
                Err(e) => {
                    eprintln!("error: {e}");
                    return ExitCode::from(2);
                }
            };
            let apply = has_flag(sub, "--apply");
            let json_mode = has_flag(sub, "--json");
            let receipt_out = flag_val(sub, "--receipt");
            let sarif_out = flag_val(sub, "--sarif");
            let html_out = flag_val(sub, "--html");
            let target_dir = flag_val(sub, "--target-dir").map(PathBuf::from);
            let sign_key_path = flag_val(sub, "--sign-key").map(PathBuf::from);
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
                        let sarif = check_to_sarif(&out, None).to_pretty();
                        if let Err(e) = write_artifact_file(&sp, &sarif) {
                            eprintln!("error: {e}");
                            return ExitCode::from(1);
                        }
                    }
                    if let Some(hp) = html_out {
                        let html = check_to_html(&out, None);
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
            let sub = &args[3..];
            let repo = flag_val(sub, "--repo").unwrap_or_else(|| ".".into());
            match action {
                "install" => {
                    let manifest = flag_val(sub, "--manifest").unwrap_or_else(|| "verso.json".into());
                    let force = has_flag(sub, "--force");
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
                "uninstall" => match uninstall_pre_commit_hook(Path::new(&repo)) {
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
                },
                other => {
                    eprintln!("error: unknown hook action '{other}' (use install or uninstall)");
                    ExitCode::from(2)
                }
            }
        }
        "mcp" => {
            let sub = &args[2..];
            let Some(repo) = flag_val(sub, "--repo") else {
                eprintln!("error: verso mcp requires --repo <dir>");
                return ExitCode::from(2);
            };
            let Some(manifest) = flag_val(sub, "--manifest") else {
                eprintln!("error: verso mcp requires --manifest <verso.json>");
                return ExitCode::from(2);
            };
            let allow_apply = has_flag(sub, "--allow-apply");
            let receipt_dir = flag_val(sub, "--receipt-dir").map(PathBuf::from);
            let target_dir = flag_val(sub, "--target-dir").map(PathBuf::from);
            let sign_key_path = flag_val(sub, "--sign-key").map(PathBuf::from);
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
            if args.len() < 3 {
                usage();
                return ExitCode::from(2);
            }
            let rpath = PathBuf::from(&args[2]);
            let mpath = flag_val(&args[3..], "--manifest").map(PathBuf::from);
            let repopath = flag_val(&args[3..], "--repo").map(PathBuf::from);
            let sign_key_path = flag_val(&args[3..], "--sign-key").map(PathBuf::from);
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
