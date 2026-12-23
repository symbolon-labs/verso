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

    spawn_and_capture(proc, &cmd[0], start, timeout_secs, profile_tmp)
}

fn spawn_and_capture(
    mut proc: Command,
    cmd_label: &str,
    start: Instant,
    timeout_secs: u64,
    profile_tmp: Option<PathBuf>,
) -> Result<ExecResult, String> {
    let mut child = proc
        .spawn()
        .map_err(|e| format!("failed to spawn '{cmd_label}': {e}"))?;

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

/// Generate a macOS Seatbelt `(deny default)` profile for multi-process workspace workloads
/// (build-time compilation such as `cargo test --no-run` / `clang`, or caged agent execution).
/// Writes are strictly confined to `writable_dirs`; `deny_paths` (e.g. live repo) are explicitly blocked.
fn build_workspace_seatbelt_profile(
    writable_dirs: &[PathBuf],
    extra_read_dirs: &[PathBuf],
    deny_paths: &[PathBuf],
    allow_network: bool,
) -> String {
    let mut reads = String::new();
    let mut writes = String::new();
    let mut denies = String::new();

    if let Ok(home) = std::env::var("HOME") {
        let hp = PathBuf::from(&home);
        for sub in [".rustup", ".cargo", ".cache/zig"] {
            let p = hp.join(sub);
            if let Ok(cp) = fs::canonicalize(&p) {
                reads.push_str(&format!(
                    "    (subpath \"{}\")\n",
                    seat_escape(&cp.to_string_lossy())
                ));
            }
        }
    }
    for dir in extra_read_dirs {
        let cp = fs::canonicalize(dir).unwrap_or_else(|_| dir.clone());
        reads.push_str(&format!(
            "    (subpath \"{}\")\n",
            seat_escape(&cp.to_string_lossy())
        ));
    }
    for dir in writable_dirs {
        let cp = fs::canonicalize(dir).unwrap_or_else(|_| dir.clone());
        let esc = seat_escape(&cp.to_string_lossy());
        reads.push_str(&format!("    (subpath \"{esc}\")\n"));
        writes.push_str(&format!("    (subpath \"{esc}\")\n"));
    }
    for dp in deny_paths {
        let cp = fs::canonicalize(dp).unwrap_or_else(|_| dp.clone());
        // Never deny an ancestor of a writable dir
        let overlaps_w = writable_dirs.iter().any(|w| {
            let cw = fs::canonicalize(w).unwrap_or_else(|_| w.clone());
            cw.starts_with(&cp) || cp.starts_with(&cw)
        });
        if !overlaps_w {
            let esc = seat_escape(&cp.to_string_lossy());
            denies.push_str(&format!(
                "(deny file-read* file-write* (subpath \"{esc}\"))\n"
            ));
        }
    }
    let net_rule = if allow_network {
        "(allow network*)\n"
    } else {
        ""
    };
    format!(
        "(version 1)\n\
         (deny default)\n\
         (allow process*)\n\
         (allow sysctl-read)\n\
         (allow mach-lookup)\n\
         (allow ipc-posix-shm*)\n\
         (allow signal (target self))\n\
         (allow signal (target children))\n\
         {net_rule}\
         (allow file-read-metadata)\n\
         (allow file-read* file-map-executable\n\
             (literal \"/\")\n\
             (literal \"/private\")\n\
             (literal \"/private/tmp\")\n\
             (literal \"/tmp\")\n\
             (literal \"/var\")\n\
             (literal \"/private/var\")\n\
             (subpath \"/usr\")\n\
             (subpath \"/bin\")\n\
             (subpath \"/sbin\")\n\
             (subpath \"/System\")\n\
             (subpath \"/Library\")\n\
             (subpath \"/private/etc\")\n\
             (subpath \"/private/preboot\")\n\
             (subpath \"/private/var/db\")\n\
             (subpath \"/opt/homebrew\")\n\
             (subpath \"/usr/local\")\n\
             (regex #\"^/Applications/Xcode[^/]*\\.app\")\n\
             (literal \"/dev/null\")\n\
             (literal \"/dev/urandom\")\n\
             (literal \"/dev/zero\")\n\
             (literal \"/dev/random\")\n\
         {reads})\n\
         (allow file-write*\n\
             (literal \"/dev/null\")\n\
         {writes})\n\
         {denies}"
    )
}

/// Execute a multi-process workspace workload (build step or caged agent) inside an OS sandbox
/// (macOS Seatbelt `(deny default)` or Linux `bwrap`), restricting ALL filesystem writes to
/// `writable_dirs`, blocking `deny_paths` (such as the live repository), and blocking network
/// unless `allow_network == true`.
#[allow(clippy::too_many_arguments)]
pub fn run_workspace_sandboxed(
    cmd: &[String],
    cwd: &Path,
    writable_dirs: &[PathBuf],
    extra_read_dirs: &[PathBuf],
    deny_paths: &[PathBuf],
    env_overrides: &BTreeMap<String, String>,
    allow_network: bool,
    timeout_secs: u64,
) -> Result<ExecResult, String> {
    if cmd.is_empty() {
        return Err("empty command".into());
    }
    let start = Instant::now();
    let canon_cwd = fs::canonicalize(cwd).unwrap_or_else(|_| cwd.to_path_buf());
    let mut canon_writable: Vec<PathBuf> = Vec::new();
    for d in writable_dirs {
        let _ = fs::create_dir_all(d);
        canon_writable.push(fs::canonicalize(d).unwrap_or_else(|_| d.clone()));
    }
    let build_tmp = canon_writable.last().cloned().unwrap_or_else(|| canon_cwd.clone());

    let mut profile_tmp: Option<PathBuf> = None;

    let mut proc = if cfg!(target_os = "macos") {
        let sb_text = build_workspace_seatbelt_profile(
            &canon_writable,
            extra_read_dirs,
            deny_paths,
            allow_network,
        );
        let seq = SANDBOX_SEQ.fetch_add(1, Ordering::Relaxed);
        let sb_path = std::env::temp_dir().join(format!(
            "verso-ws-sb-{}-{seq}.sb",
            std::process::id(),
        ));
        fs::write(&sb_path, sb_text)
            .map_err(|e| format!("failed to write workspace seatbelt profile: {e}"))?;
        profile_tmp = Some(sb_path.clone());

        let mut c = Command::new("/usr/bin/sandbox-exec");
        c.arg("-f").arg(&sb_path).arg(&cmd[0]);
        for a in &cmd[1..] {
            c.arg(a);
        }
        c.current_dir(&canon_cwd)
            .env("TMPDIR", &build_tmp);
        for (k, v) in env_overrides {
            c.env(k, v);
        }
        c
    } else if cfg!(target_os = "linux") {
        let mut c = Command::new("bwrap");
        c.args(["--die-with-parent", "--new-session"]);
        if !allow_network {
            c.arg("--unshare-net");
        }
        c.args(["--ro-bind", "/", "/", "--dev", "/dev", "--proc", "/proc"]);
        // Mask common host credential directories read/write inside bwrap
        if let Ok(home) = std::env::var("HOME") {
            let hp = PathBuf::from(&home);
            for secret_dir in [".ssh", ".aws", ".gnupg", ".config/gh"] {
                let sp = hp.join(secret_dir);
                if sp.is_dir() {
                    let s = sp.to_string_lossy().into_owned();
                    c.args(["--tmpfs", &s, "--remount-ro", &s]);
                }
            }
        }
        // Mask explicitly denied paths (e.g., live repository during builds and caged agent runs)
        for dp in deny_paths {
            let cp = fs::canonicalize(dp).unwrap_or_else(|_| dp.clone());
            let overlaps_w = canon_writable
                .iter()
                .any(|w| w.starts_with(&cp) || cp.starts_with(w));
            if !overlaps_w {
                let ds = cp.to_string_lossy().into_owned();
                if cp.is_dir() {
                    c.args(["--tmpfs", &ds, "--remount-ro", &ds]);
                } else if cp.is_file() {
                    c.args(["--ro-bind", "/dev/null", &ds]);
                }
            }
        }
        // Bind ONLY approved writable directories read-write
        for wd in &canon_writable {
            let ws = wd.to_string_lossy().into_owned();
            c.args(["--bind", &ws, &ws]);
        }
        let cwd_s = canon_cwd.to_string_lossy().into_owned();
        c.args(["--chdir", &cwd_s, "--"]);
        c.arg(&cmd[0]);
        for a in &cmd[1..] {
            c.arg(a);
        }
        c.env("TMPDIR", &build_tmp);
        for (k, v) in env_overrides {
            c.env(k, v);
        }
        c
    } else {
        return Err("OS workspace sandbox requires macOS (sandbox-exec) or Linux (bwrap)".into());
    };

    proc.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());

    spawn_and_capture(proc, &cmd[0], start, timeout_secs, profile_tmp)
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
