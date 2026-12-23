//! OS-level execution isolation (macOS Seatbelt deny-default & Linux bubblewrap) and live canary checks.

use std::collections::BTreeMap;
use std::fs::{self, File, OpenOptions};
use std::io::Read;
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant};

static SANDBOX_SEQ: AtomicU64 = AtomicU64::new(1);

#[derive(Debug, Clone)]
pub struct ExecResult {
    pub exit_code: i32,
    pub timed_out: bool,
    pub duration_ms: u64,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
}

#[derive(Debug, Clone)]
pub struct CanaryResult {
    pub backend: String,
    pub enforced: bool,
    pub read_blocked: bool,
    pub write_blocked: bool,
    pub net_blocked: bool,
    pub detail: String,
}

pub fn backend_name() -> &'static str {
    if cfg!(target_os = "macos") {
        "macos-seatbelt"
    } else if cfg!(target_os = "linux") {
        "linux-bwrap"
    } else {
        "unsupported"
    }
}

fn seat_escape(s: &str) -> String {
    s.replace('\\', "\\\\").replace('"', "\\\"")
}

/// Generate a minimal deny-default macOS Seatbelt profile for executing one compiled binary
/// (supports plain C11 binaries, ASan/UBSan binaries, and compiled Rust cargo test executables).
pub fn build_seatbelt_profile(binary: &Path, extra_read_dirs: &[PathBuf]) -> String {
    let bin_str = seat_escape(&binary.to_string_lossy());
    let mut extra = String::new();
    for dir in extra_read_dirs {
        let d = seat_escape(&dir.to_string_lossy());
        extra.push_str(&format!("    (subpath \"{d}\")\n"));
    }
    format!(
        "(version 1)\n\
         (deny default)\n\
         (allow sysctl-read)\n\
         (allow mach-lookup)\n\
         (allow file-read* file-map-executable\n\
             (subpath \"/usr\")\n\
             (subpath \"/System\")\n\
             (subpath \"/private/preboot\")\n\
             (regex #\"^/Applications/Xcode[^/]*\\.app/Contents/Developer/Toolchains\")\n\
             (subpath \"/Library/Developer/CommandLineTools\")\n\
             (literal \"/\")\n\
             (literal \"{bin_str}\")\n\
         {extra})\n\
         (allow file-read* (literal \"/dev/null\") (literal \"/dev/urandom\"))\n\
         (allow process-exec (literal \"{bin_str}\"))\n"
    )
}

/// Run a command (directly or inside OS deny-default sandbox) with hard timeout and pipe capture.
pub fn run_command(
    cmd: &[String],
    cwd: &Path,
    env_overrides: &BTreeMap<String, String>,
    sandbox: bool,
    sandbox_read_dirs: &[String],
    timeout_secs: u64,
) -> Result<ExecResult, String> {
    if cmd.is_empty() {
        return Err("empty command".into());
    }
    let start = Instant::now();
    let mut profile_tmp: Option<PathBuf> = None;

    let mut proc = if sandbox {
        let raw_bin = Path::new(&cmd[0]);
        let resolved_bin = if raw_bin.is_absolute() {
            raw_bin.to_path_buf()
        } else {
            cwd.join(raw_bin)
        };
        let canon_bin = fs::canonicalize(&resolved_bin).map_err(|e| {
            format!(
                "sandbox target binary not found ({}): {e}",
                resolved_bin.display()
            )
        })?;
        let mut read_dirs = Vec::new();
        for d in sandbox_read_dirs {
            let p = if Path::new(d).is_absolute() {
                PathBuf::from(d)
            } else {
                cwd.join(d)
            };
            if let Ok(cp) = fs::canonicalize(&p) {
                read_dirs.push(cp);
            }
        }

        if cfg!(target_os = "macos") {
            let sb_text = build_seatbelt_profile(&canon_bin, &read_dirs);
            let seq = SANDBOX_SEQ.fetch_add(1, Ordering::Relaxed);
            let sb_path = std::env::temp_dir().join(format!(
                "verso-sb-{}-{seq}.sb",
                std::process::id(),
            ));
            fs::write(&sb_path, sb_text)
                .map_err(|e| format!("failed to write seatbelt profile: {e}"))?;
            profile_tmp = Some(sb_path.clone());

            let mut c = Command::new("/usr/bin/sandbox-exec");
            c.arg("-f").arg(&sb_path).arg(&canon_bin);
            for a in &cmd[1..] {
                c.arg(a);
            }
            c.current_dir("/")
                .env_clear()
                .env("LC_ALL", "C")
                .env("HOME", "/nonexistent")
                .env("ASAN_OPTIONS", "detect_leaks=0:abort_on_error=1")
                .env("UBSAN_OPTIONS", "print_stacktrace=1:halt_on_error=1");
            for (k, v) in env_overrides {
                c.env(k, v);
            }
            c
        } else if cfg!(target_os = "linux") {
            let mut c = Command::new("bwrap");
            c.args([
                "--unshare-all",
                "--die-with-parent",
                "--new-session",
                "--ro-bind",
                "/usr",
                "/usr",
                "--ro-bind",
                "/lib",
                "/lib",
                "--dev",
                "/dev",
                "--proc",
                "/proc",
                "--chdir",
                "/",
            ]);
            if Path::new("/lib64").exists() {
                c.args(["--ro-bind", "/lib64", "/lib64"]);
            }
            let bin_s = canon_bin.to_string_lossy().into_owned();
            c.args(["--ro-bind", &bin_s, &bin_s]);
            for dir in &read_dirs {
                let ds = dir.to_string_lossy().into_owned();
                c.args(["--ro-bind", &ds, &ds]);
            }
            c.arg("--").arg(&canon_bin);
            for a in &cmd[1..] {
                c.arg(a);
            }
            c.env_clear()
                .env("LC_ALL", "C")
                .env("HOME", "/nonexistent")
                .env("ASAN_OPTIONS", "detect_leaks=0:abort_on_error=1")
                .env("UBSAN_OPTIONS", "print_stacktrace=1:halt_on_error=1");
            for (k, v) in env_overrides {
                c.env(k, v);
            }
            c
        } else {
            return Err("OS sandbox requires macOS (sandbox-exec) or Linux (bwrap)".into());
        }
    } else {
        let mut c = Command::new(&cmd[0]);
        for a in &cmd[1..] {
            c.arg(a);
        }
        c.current_dir(cwd);
        for (k, v) in env_overrides {
            c.env(k, v);
        }
        c
    };

    proc.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());

    let mut child = proc
        .spawn()
        .map_err(|e| format!("failed to spawn '{}': {e}", cmd[0]))?;

    let mut out_pipe = child.stdout.take().ok_or("missing stdout pipe")?;
    let mut err_pipe = child.stderr.take().ok_or("missing stderr pipe")?;

    let t_out = thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = out_pipe.read_to_end(&mut buf);
        buf
    });
    let t_err = thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = err_pipe.read_to_end(&mut buf);
        buf
    });

    let deadline = Duration::from_secs(timeout_secs);
    let mut timed_out = false;
    let mut polls: u32 = 0;
    let status = loop {
        match child.try_wait() {
            Ok(Some(s)) => break s,
            Ok(None) => {
                if start.elapsed() >= deadline {
                    timed_out = true;
                    let _ = child.kill();
                    break child
                        .wait()
                        .map_err(|e| format!("failed to reap timed-out child: {e}"))?;
                }
                let sleep_ms = if polls < 20 {
                    1
                } else if polls < 40 {
                    4
                } else {
                    15
                };
                polls = polls.saturating_add(1);
                thread::sleep(Duration::from_millis(sleep_ms));
            }
            Err(e) => return Err(format!("wait error: {e}")),
        }
    };

    let stdout = t_out.join().unwrap_or_default();
    let stderr = t_err.join().unwrap_or_default();
    if let Some(p) = profile_tmp {
        let _ = fs::remove_file(p);
    }

    let exit_code = if timed_out {
        124
    } else {
        status.code().unwrap_or(128)
    };

    Ok(ExecResult {
        exit_code,
        timed_out,
        duration_ms: start.elapsed().as_millis() as u64,
        stdout,
        stderr,
    })
}

/// Internal canary probe executed INSIDE the OS sandbox by `verify_canary()`.
pub fn run_internal_canary(read_path: &str, write_path: &str, port: u16) -> i32 {
    let read_blocked = File::open(read_path).is_err();
    let write_blocked = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(write_path)
        .is_err();
    let addr: SocketAddr = ([127, 0, 0, 1], port).into();
    let net_blocked = TcpStream::connect_timeout(&addr, Duration::from_millis(400)).is_err();
    println!(
        "CANARY {} {} {}",
        if read_blocked { 1 } else { 0 },
        if write_blocked { 1 } else { 0 },
        if net_blocked { 1 } else { 0 }
    );
    if read_blocked && write_blocked && net_blocked {
        0
    } else {
        2
    }
}

/// Verify live OS isolation by executing this `verso` binary inside the active deny-default sandbox.
pub fn verify_canary() -> CanaryResult {
    let backend = backend_name().to_string();
    if !cfg!(target_os = "macos") && !cfg!(target_os = "linux") {
        return CanaryResult {
            backend,
            enforced: false,
            read_blocked: false,
            write_blocked: false,
            net_blocked: false,
            detail: "unsupported platform".into(),
        };
    }

    let exe = match std::env::current_exe().and_then(fs::canonicalize) {
        Ok(p) => p,
        Err(e) => {
            return CanaryResult {
                backend,
                enforced: false,
                read_blocked: false,
                write_blocked: false,
                net_blocked: false,
                detail: format!("current_exe error: {e}"),
            }
        }
    };

    let seq = SANDBOX_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp_dir = std::env::temp_dir().join(format!(
        "verso-canary-{}-{seq}",
        std::process::id(),
    ));
    let _ = fs::create_dir_all(&tmp_dir);
    let canon_dir = fs::canonicalize(&tmp_dir).unwrap_or(tmp_dir.clone());
    let secret = canon_dir.join("secret.txt");
    let forbidden_write = canon_dir.join("denied.tmp");
    let _ = fs::write(&secret, b"VERSO_CANARY_SECRET");

    let listener = match TcpListener::bind(("127.0.0.1", 0)) {
        Ok(l) => l,
        Err(e) => {
            let _ = fs::remove_dir_all(&canon_dir);
            return CanaryResult {
                backend,
                enforced: false,
                read_blocked: false,
                write_blocked: false,
                net_blocked: false,
                detail: format!("listener bind error: {e}"),
            };
        }
    };
    let port = listener.local_addr().map(|a| a.port()).unwrap_or(0);

    let cmd = vec![
        exe.to_string_lossy().into_owned(),
        "--internal-canary".into(),
        secret.to_string_lossy().into_owned(),
        forbidden_write.to_string_lossy().into_owned(),
        port.to_string(),
    ];

    let res = run_command(&cmd, Path::new("/"), &BTreeMap::new(), true, &[], 10);
    drop(listener);
    let wrote_on_host = forbidden_write.exists();
    let _ = fs::remove_dir_all(&canon_dir);

    match res {
        Ok(r) => {
            let out = String::from_utf8_lossy(&r.stdout).trim().to_string();
            let parts: Vec<&str> = out.split_whitespace().collect();
            if parts.len() == 4 && parts[0] == "CANARY" {
                let rb = parts[1] == "1";
                let wb = parts[2] == "1" && !wrote_on_host;
                let nb = parts[3] == "1";
                CanaryResult {
                    backend,
                    enforced: rb && wb && nb && r.exit_code == 0,
                    read_blocked: rb,
                    write_blocked: wb,
                    net_blocked: nb,
                    detail: out,
                }
            } else {
                let err_s = String::from_utf8_lossy(&r.stderr).trim().to_string();
                CanaryResult {
                    backend,
                    enforced: false,
                    read_blocked: false,
                    write_blocked: false,
                    net_blocked: false,
                    detail: format!(
                        "unexpected canary output (exit={}): out='{out}' err='{err_s}'",
                        r.exit_code
                    ),
                }
            }
        }
        Err(e) => CanaryResult {
            backend,
            enforced: false,
            read_blocked: false,
            write_blocked: false,
            net_blocked: false,
            detail: e,
        },
    }
}
