//! OS-level execution isolation (macOS Seatbelt deny-default & Linux bubblewrap) and live canary checks.

use std::collections::BTreeMap;
use std::fs::{self, File, OpenOptions};
use std::io::Read;
use std::net::{SocketAddr, TcpListener, TcpStream};
#[cfg(unix)]
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant};

static SANDBOX_SEQ: AtomicU64 = AtomicU64::new(1);

/// Maximum bytes retained per stdout/stderr pipe to prevent OOM from runaway child output.
const MAX_CAPTURE_BYTES: usize = 16 * 1024 * 1024;
/// Tail bytes preserved when a stream exceeds `MAX_CAPTURE_BYTES` so crash diagnostics survive.
const TRUNCATED_TAIL_BYTES: usize = 8 * 1024;

#[cfg(unix)]
extern "C" {
    fn kill(pid: i32, sig: i32) -> i32;
}

#[cfg(unix)]
fn kill_process_group(pid: u32) {
    if pid > 0 && pid <= i32::MAX as u32 {
        // SAFETY: POSIX kill(-pgid, SIGKILL) terminates the child's isolated process group
        // created via `CommandExt::process_group(0)`.
        unsafe {
            let _ = kill(-(pid as i32), 9);
        }
    }
}

#[cfg(not(unix))]
fn kill_process_group(_pid: u32) {}

fn read_capped<R: Read>(mut reader: R, cap: usize) -> Vec<u8> {
    let mut out = Vec::new();
    let mut chunk = [0u8; 8192];
    let mut truncated = false;
    let mut tail = Vec::new();

    loop {
        match reader.read(&mut chunk) {
            Ok(0) => break,
            Ok(n) => {
                if !truncated {
                    let rem = cap.saturating_sub(out.len());
                    if n <= rem {
                        out.extend_from_slice(&chunk[..n]);
                    } else {
                        out.extend_from_slice(&chunk[..rem]);
                        truncated = true;
                        tail.extend_from_slice(&chunk[rem..n]);
                        if tail.len() > TRUNCATED_TAIL_BYTES {
                            let drop_n = tail.len() - TRUNCATED_TAIL_BYTES;
                            tail.drain(..drop_n);
                        }
                    }
                } else {
                    tail.extend_from_slice(&chunk[..n]);
                    if tail.len() > TRUNCATED_TAIL_BYTES {
                        let drop_n = tail.len() - TRUNCATED_TAIL_BYTES;
                        tail.drain(..drop_n);
                    }
                }
            }
            Err(_) => break,
        }
    }

    if truncated {
        out.extend_from_slice(b"\n... [verso: output truncated] ...\n");
        out.extend_from_slice(&tail);
    }
    out
}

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
         (deny mach-lookup\n\
             (global-name \"com.apple.pasteboard.1\")\n\
             (global-name \"com.apple.pboard\")\n\
             (global-name \"com.apple.SecurityServer\")\n\
             (global-name \"com.apple.securityd.xpc\")\n\
             (global-name \"com.apple.security.agent\")\n\
             (global-name \"com.apple.coreservices.launchservicesd\"))\n\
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
            c.arg("-f").arg(&sb_path).arg("--").arg(&canon_bin);
            for a in &cmd[1..] {
                c.arg(a);
            }
            c.current_dir("/")
                .env_clear()
                .env("LC_ALL", "C")
                .env("HOME", "/nonexistent")
                .env("ASAN_OPTIONS", "detect_leaks=0:abort_on_error=1")
                .env(
                    "UBSAN_OPTIONS",
                    "print_stacktrace=1:halt_on_error=1:abort_on_error=1",
                );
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
                .env(
                    "UBSAN_OPTIONS",
                    "print_stacktrace=1:halt_on_error=1:abort_on_error=1",
                );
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
    #[cfg(unix)]
    {
        proc.process_group(0);
    }

    let mut child = proc
        .spawn()
        .map_err(|e| format!("failed to spawn '{cmd_label}': {e}"))?;
    let child_pid = child.id();

    let out_pipe = child.stdout.take().ok_or("missing stdout pipe")?;
    let err_pipe = child.stderr.take().ok_or("missing stderr pipe")?;

    let t_out = thread::spawn(move || read_capped(out_pipe, MAX_CAPTURE_BYTES));
    let t_err = thread::spawn(move || read_capped(err_pipe, MAX_CAPTURE_BYTES));

    let deadline = Duration::from_secs(timeout_secs);
    let mut timed_out = false;
    let mut polls: u32 = 0;
    let status = loop {
        match child.try_wait() {
            Ok(Some(s)) => break s,
            Ok(None) => {
                if start.elapsed() >= deadline {
                    timed_out = true;
                    kill_process_group(child_pid);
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

    // Reap any lingering backgrounded grandchildren in the child's process group so
    // inherited stdout/stderr pipe FDs cannot hang `t_out.join()` / `t_err.join()`.
    kill_process_group(child_pid);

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

/// Safe subdirectories/files inside Cargo home (`credentials` and `credentials.toml` are NEVER exposed).
const CARGO_SAFE_ENTRIES: &[&str] = &[
    "bin",
    "registry",
    "git",
    "config.toml",
    "config",
    ".package-cache",
    ".global-cache",
    ".package-cache-mutate",
];

fn collect_cargo_homes() -> Vec<PathBuf> {
    let mut homes = Vec::new();
    if let Ok(home) = std::env::var("HOME") {
        let p = PathBuf::from(home).join(".cargo");
        if p.exists() {
            homes.push(fs::canonicalize(&p).unwrap_or(p));
        }
    }
    if let Ok(ch) = std::env::var("CARGO_HOME") {
        let p = PathBuf::from(ch);
        if p.exists() {
            homes.push(fs::canonicalize(&p).unwrap_or(p));
        }
    }
    homes.sort();
    homes.dedup();
    homes
}

/// Generate a macOS Seatbelt `(deny default)` profile for multi-process workspace workloads
/// (build-time compilation such as `cargo test --no-run` / `clang`, or caged agent execution).
/// Writes are strictly confined to `writable_dirs`; `deny_paths` (e.g. live repo) and Cargo
/// credentials (`credentials`, `credentials.toml`) are explicitly blocked.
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
        for sub in [".rustup", ".cache/zig"] {
            let p = hp.join(sub);
            if let Ok(cp) = fs::canonicalize(&p) {
                reads.push_str(&format!(
                    "    (subpath \"{}\")\n",
                    seat_escape(&cp.to_string_lossy())
                ));
            }
        }
    }
    if let Ok(val) = std::env::var("RUSTUP_HOME") {
        if let Ok(cp) = fs::canonicalize(&val) {
            reads.push_str(&format!(
                "    (subpath \"{}\")\n",
                seat_escape(&cp.to_string_lossy())
            ));
        }
    }
    // Allow Cargo toolchain/cache subdirs while explicitly denying Cargo credential files!
    for ch in collect_cargo_homes() {
        let ch_esc = seat_escape(&ch.to_string_lossy());
        reads.push_str(&format!("    (literal \"{ch_esc}\")\n"));
        for sub in CARGO_SAFE_ENTRIES {
            let sub_p = ch.join(sub);
            if sub_p.exists() {
                let cp = fs::canonicalize(&sub_p).unwrap_or(sub_p);
                reads.push_str(&format!(
                    "    (subpath \"{}\")\n",
                    seat_escape(&cp.to_string_lossy())
                ));
            }
        }
        for cred in ["credentials", "credentials.toml", "credentials.d"] {
            let cp = ch.join(cred);
            let esc = seat_escape(&cp.to_string_lossy());
            denies.push_str(&format!(
                "(deny file-read* file-write* (subpath \"{esc}\") (literal \"{esc}\"))\n"
            ));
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
    let net_etc_reads = if allow_network {
        "    (literal \"/private/etc/hosts\")\n\
         \x20   (literal \"/private/etc/resolv.conf\")\n\
         \x20   (literal \"/private/var/run/resolv.conf\")\n"
    } else {
        ""
    };
    format!(
        "(version 1)\n\
         (deny default)\n\
         (allow process*)\n\
         (allow sysctl-read)\n\
         (allow mach-lookup)\n\
         (deny mach-lookup\n\
             (global-name \"com.apple.pasteboard.1\")\n\
             (global-name \"com.apple.pboard\")\n\
             (global-name \"com.apple.SecurityServer\")\n\
             (global-name \"com.apple.securityd.xpc\")\n\
             (global-name \"com.apple.security.agent\")\n\
             (global-name \"com.apple.coreservices.launchservicesd\"))\n\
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
             (literal \"/etc\")\n\
             (literal \"/private/etc\")\n\
             (subpath \"/private/etc/ssl\")\n\
             (subpath \"/private/etc/paths.d\")\n\
             (literal \"/private/etc/paths\")\n\
             (literal \"/private/etc/localtime\")\n\
             (literal \"/private/etc/protocols\")\n\
             (literal \"/private/etc/services\")\n\
             {net_etc_reads}\
             (subpath \"/usr\")\n\
             (subpath \"/bin\")\n\
             (subpath \"/sbin\")\n\
             (subpath \"/System\")\n\
             (subpath \"/Library/Developer/CommandLineTools\")\n\
             (subpath \"/Library/Frameworks\")\n\
             (subpath \"/Library/Apple\")\n\
             (literal \"/Library/Preferences/com.apple.dt.Xcode.plist\")\n\
             (literal \"/Library/Preferences/com.apple.dt.CommandLineTools.plist\")\n\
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

/// Apply a strict environment-variable allowlist for workspace-sandboxed processes
/// (builds and caged agents) so host secrets (e.g. AWS keys, GitHub tokens, `VERSO_SIGN_KEY`)
/// are never silently inherited into untrusted code on either macOS or Linux.
fn apply_sanitized_workspace_env(
    c: &mut Command,
    build_tmp: &Path,
    env_overrides: &BTreeMap<String, String>,
) {
    const SAFE_HOST_ENV: &[&str] = &[
        "PATH",
        "HOME",
        "USER",
        "LOGNAME",
        "LANG",
        "LC_ALL",
        "LC_CTYPE",
        "TERM",
        "RUSTUP_HOME",
        "CARGO_HOME",
        "RUSTUP_TOOLCHAIN",
        "CC",
        "CXX",
        "AR",
        "SDKROOT",
        "DEVELOPER_DIR",
        "SSL_CERT_FILE",
        "SSL_CERT_DIR",
    ];
    c.env_clear();
    for key in SAFE_HOST_ENV {
        if let Ok(val) = std::env::var(key) {
            c.env(key, val);
        }
    }
    let zig_cache = build_tmp.join("zig-cache");
    let _ = fs::create_dir_all(&zig_cache);
    c.env("TMPDIR", build_tmp)
        .env("TEMP", build_tmp)
        .env("TMP", build_tmp)
        .env("XDG_CACHE_HOME", build_tmp)
        .env("ZIG_GLOBAL_CACHE_DIR", &zig_cache)
        .env("ZIG_LOCAL_CACHE_DIR", &zig_cache);
    for (k, v) in env_overrides {
        c.env(k, v);
    }
}

/// Execute a multi-process workspace workload (build step or caged agent) inside an OS sandbox
/// (macOS Seatbelt `(deny default)` or Linux `bwrap` allowlist mount namespace), confining ALL
/// filesystem reads to OS runtime + toolchain + explicit `extra_read_dirs` + `writable_dirs`,
/// ALL writes strictly to `writable_dirs`, scrubbing inherited host env secrets, isolating
/// PID/IPC/UTS namespaces, and blocking outbound network unless `allow_network == true`.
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
        c.arg("-f").arg(&sb_path).arg("--").arg(&cmd[0]);
        for a in &cmd[1..] {
            c.arg(a);
        }
        c.current_dir(&canon_cwd);
        apply_sanitized_workspace_env(&mut c, &build_tmp, env_overrides);
        c
    } else if cfg!(target_os = "linux") {
        let mut c = Command::new("bwrap");
        // Always isolate PID/IPC/UTS/user/cgroup namespaces so `/proc/<host_pid>/environ`
        // (including `VERSO_SIGN_KEY` and scrubbed host secrets) is NEVER visible in the cage.
        c.args(["--unshare-all", "--die-with-parent", "--new-session"]);
        if allow_network {
            c.arg("--share-net");
        }
        c.args(["--dev", "/dev", "--proc", "/proc"]);

        let mut mounted_reads: Vec<PathBuf> = Vec::new();

        // 1. OS runtime and system toolchains (strict allowlist; never --ro-bind / /).
        // Preserve merged-/usr symlinks (/bin -> usr/bin, /lib -> usr/lib, etc.) cleanly.
        for sys in [
            "/usr", "/bin", "/sbin", "/lib", "/lib64", "/lib32", "/opt", "/nix",
        ] {
            let p = Path::new(sys);
            if let Ok(meta) = fs::symlink_metadata(p) {
                if meta.file_type().is_symlink() {
                    if let Ok(target) = fs::read_link(p) {
                        let ts = target.to_string_lossy().into_owned();
                        c.args(["--symlink", &ts, sys]);
                    }
                } else if meta.is_dir() {
                    c.args(["--ro-bind", sys, sys]);
                    mounted_reads.push(p.to_path_buf());
                }
            }
        }

        // 2. Minimal safe /etc subset (excludes /etc/passwd, /etc/shadow, host creds).
        let mut etc_allow: Vec<&str> = vec![
            "/etc/ld.so.cache",
            "/etc/ld.so.conf",
            "/etc/ld.so.conf.d",
            "/etc/alternatives",
            "/etc/ssl",
            "/etc/ca-certificates",
            "/etc/ca-certificates.conf",
            "/etc/nsswitch.conf",
            "/etc/localtime",
        ];
        if allow_network {
            etc_allow.extend(["/etc/resolv.conf", "/etc/hosts", "/etc/services", "/etc/protocols"]);
        }
        for ep in etc_allow {
            let p = Path::new(ep);
            if p.exists() {
                c.args(["--ro-bind", ep, ep]);
                mounted_reads.push(p.to_path_buf());
            }
        }

        // 3. Toolchain subdirectories ONLY (mirrors macOS Seatbelt; $HOME itself is NOT mounted,
        //    and Cargo credentials/credentials.toml are NEVER mounted).
        let mut tc_dirs: Vec<PathBuf> = Vec::new();
        if let Ok(home) = std::env::var("HOME") {
            let hp = PathBuf::from(&home);
            for sub in [".rustup", ".cache/zig"] {
                let p = hp.join(sub);
                if p.exists() {
                    tc_dirs.push(fs::canonicalize(&p).unwrap_or(p));
                }
            }
        }
        if let Ok(val) = std::env::var("RUSTUP_HOME") {
            let p = PathBuf::from(&val);
            if p.exists() {
                tc_dirs.push(fs::canonicalize(&p).unwrap_or(p));
            }
        }
        for ch in collect_cargo_homes() {
            for sub in CARGO_SAFE_ENTRIES {
                let p = ch.join(sub);
                if p.exists() {
                    tc_dirs.push(fs::canonicalize(&p).unwrap_or(p));
                }
            }
        }
        for rd in extra_read_dirs {
            if rd.exists() {
                tc_dirs.push(fs::canonicalize(rd).unwrap_or_else(|_| rd.clone()));
            }
        }
        tc_dirs.sort();
        tc_dirs.dedup();
        for rd in &tc_dirs {
            let overlaps_w = canon_writable
                .iter()
                .any(|w| w.starts_with(rd) || rd.starts_with(w));
            if !overlaps_w {
                let rs = rd.to_string_lossy().into_owned();
                c.args(["--ro-bind", &rs, &rs]);
                mounted_reads.push(rd.clone());
            }
        }

        // 4. Mask any deny_path (and any Cargo credential files) that fall inside an allowlisted read mount.
        let mut effective_denies: Vec<PathBuf> = deny_paths.to_vec();
        for ch in collect_cargo_homes() {
            for cred in ["credentials", "credentials.toml", "credentials.d"] {
                let cp = ch.join(cred);
                if cp.exists() {
                    effective_denies.push(cp);
                }
            }
        }
        for dp in &effective_denies {
            let cp = fs::canonicalize(dp).unwrap_or_else(|_| dp.clone());
            let overlaps_w = canon_writable
                .iter()
                .any(|w| w.starts_with(&cp) || cp.starts_with(w));
            let under_read = mounted_reads.iter().any(|r| cp.starts_with(r));
            if !overlaps_w && under_read {
                let ds = cp.to_string_lossy().into_owned();
                if cp.is_dir() {
                    c.args(["--tmpfs", &ds, "--remount-ro", &ds]);
                } else if cp.is_file() {
                    c.args(["--ro-bind", "/dev/null", &ds]);
                }
            }
        }

        // 5. Bind ONLY approved writable directories read-write, then lock root tmpfs read-only.
        for wd in &canon_writable {
            let ws = wd.to_string_lossy().into_owned();
            c.args(["--bind", &ws, &ws]);
        }
        c.args(["--remount-ro", "/"]);

        let cwd_s = canon_cwd.to_string_lossy().into_owned();
        c.args(["--chdir", &cwd_s, "--"]);
        c.arg(&cmd[0]);
        for a in &cmd[1..] {
            c.arg(a);
        }
        apply_sanitized_workspace_env(&mut c, &build_tmp, env_overrides);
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
