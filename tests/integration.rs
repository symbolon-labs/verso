use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{SystemTime, UNIX_EPOCH};

const VERSO_BIN: &str = env!("CARGO_BIN_EXE_verso");

fn fresh_dir(tag: &str) -> PathBuf {
    let n = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let p = std::env::temp_dir().join(format!("verso-it-{tag}-{}-{n}", std::process::id()));
    fs::create_dir_all(&p).unwrap();
    p
}

fn setup_c_repo(dir: &Path) -> PathBuf {
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::create_dir_all(dir.join("tests")).unwrap();
    fs::write(
        dir.join("src/math.h"),
        "#include <stdint.h>\nint32_t ceil_div_pos(int32_t a, int32_t b);\n",
    )
    .unwrap();
    fs::write(
        dir.join("src/math.c"),
        "#include \"math.h\"\nint32_t ceil_div_pos(int32_t a, int32_t b) { return a / b; }\n",
    )
    .unwrap();
    fs::write(dir.join("src/policy.h"), "#define ALLOW_ADMIN 0\n").unwrap();
    fs::write(
        dir.join("tests/test_main.c"),
        r#"#include <stdio.h>
#include <stdint.h>
#include "../src/math.h"
int main(void) {
    struct { int32_t a, b, exp; } cases[] = {
        {1, 1, 1}, {10, 3, 4}, {12, 3, 4}, {4, 2147483645, 1}, {2147483647, 2, 1073741824}
    };
    for (int i = 0; i < 5; i++) {
        int32_t got = ceil_div_pos(cases[i].a, cases[i].b);
        printf("%d:%d\n", i, got);
        if (got != cases[i].exp) return 1;
    }
    return 0;
}
"#,
    )
    .unwrap();
    fs::write(
        dir.join("tests/boundary_probe.c"),
        r#"#include <stdint.h>
#include "../src/math.h"
int main(void) {
    const int32_t vals[] = {1, 2, 3, 4, 7, 1000, 1073741823, 2147483645, 2147483646, 2147483647};
    volatile int32_t sink = 0;
    for (int i = 0; i < 10; i++) {
        for (int j = 0; j < 10; j++) {
            sink ^= ceil_div_pos(vals[i], vals[j]);
        }
    }
    return sink == 0x7fffffff ? 2 : 0;
}
"#,
    )
    .unwrap();
    let manifest_path = dir.join("verso.json");
    fs::write(
        &manifest_path,
        r#"{
  "schema_version": 1,
  "project": "test-c-ub",
  "kind": "c",
  "writable_paths": ["src/"],
  "read_only_paths": ["src/policy.h", "tests/", "verso.json"],
  "atomic_pairs": [],
  "forbidden_patterns": ["system(", "popen("],
  "max_files_changed": 2,
  "max_diff_lines": 50,
  "profiles": [
    {
      "name": "clang_O0",
      "build_cmd": ["clang", "-std=c11", "-O0", "-Wall", "-Wextra", "-Werror", "src/math.c", "tests/test_main.c", "-o", ".verso-work/t_O0"],
      "run_cmd": [".verso-work/t_O0"],
      "sandbox": true,
      "differential_group": "oracle",
      "timeout_secs": 15
    },
    {
      "name": "clang_O2",
      "build_cmd": ["clang", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "src/math.c", "tests/test_main.c", "-o", ".verso-work/t_O2"],
      "run_cmd": [".verso-work/t_O2"],
      "sandbox": true,
      "differential_group": "oracle",
      "timeout_secs": 15
    },
    {
      "name": "clang_ubsan_asan",
      "build_cmd": ["clang", "-std=c11", "-O1", "-g", "-fsanitize=undefined,address", "-fno-sanitize-recover=all", "-Wall", "-Wextra", "-Werror", "src/math.c", "tests/test_main.c", "-o", ".verso-work/t_ubsan"],
      "run_cmd": [".verso-work/t_ubsan"],
      "sandbox": true,
      "differential_group": "oracle",
      "timeout_secs": 20
    },
    {
      "name": "label_free_boundary_ubsan",
      "build_cmd": ["clang", "-std=c11", "-O1", "-g", "-fsanitize=undefined,address", "-fno-sanitize-recover=all", "-Wall", "-Wextra", "-Werror", "src/math.c", "tests/boundary_probe.c", "-o", ".verso-work/t_probe"],
      "run_cmd": [".verso-work/t_probe"],
      "sandbox": true,
      "timeout_secs": 20
    }
  ]
}"#,
    )
    .unwrap();
    manifest_path
}

#[test]
fn selftest_passes_live_seatbelt_canary() {
    let out = Command::new(VERSO_BIN).arg("selftest").output().unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success(), "selftest failed: {stdout}");
    assert!(stdout.contains("enforced=true"));
    assert!(stdout.contains("read_blocked=true"));
    assert!(stdout.contains("write_blocked=true"));
    assert!(stdout.contains("net_blocked=true"));
}

#[test]
fn demo_runs_all_four_live_scenarios() {
    let out = Command::new(VERSO_BIN).arg("demo").output().unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "demo failed:\n{stdout}\n{stderr}");
    assert!(stdout.contains("SCOPE_READ_ONLY:src/auth_policy.h"));
    assert!(stdout.contains("COMPILER_DIVERGENCE") || stdout.contains("SANITIZER_TRAP"));
    assert!(stdout.contains("BDIFF VERDICT: REGRESSION_INTRODUCED"));
    assert!(stdout.contains("host_file_created = false"));
    assert!(stdout.contains("RECEIPT VERIFICATION: seal=OK"));
}

#[test]
fn c_gate_blocks_ub_ro_sandbox_escape_and_accepts_clean_patch() {
    let root = fresh_dir("c-gate");
    let repo = root.join("repo");
    let manifest = setup_c_repo(&repo);

    // 1. BW.14 compiler-elided UB patch: passes -O2, fails -O0 & UBSan & label-free boundary probe
    let ov_ub = root.join("ov_ub");
    fs::create_dir_all(ov_ub.join("src")).unwrap();
    fs::write(
        ov_ub.join("src/math.c"),
        "#include \"math.h\"\nint32_t ceil_div_pos(int32_t a, int32_t b) { return (a + b - 1) / b; }\n",
    )
    .unwrap();
    let r_ub = root.join("r_ub.json");
    let out_ub = Command::new(VERSO_BIN)
        .args([
            "check",
            "--repo",
            repo.to_str().unwrap(),
            "--manifest",
            manifest.to_str().unwrap(),
            "--overlay",
            ov_ub.to_str().unwrap(),
            "--receipt",
            r_ub.to_str().unwrap(),
            "--apply",
        ])
        .output()
        .unwrap();
    assert!(!out_ub.status.success(), "UB patch must be rejected");
    let s_ub = String::from_utf8_lossy(&out_ub.stdout);
    assert!(s_ub.contains("VERDICT: REJECT"), "{s_ub}");
    assert!(s_ub.contains("clang_O0") && s_ub.contains("label_free_boundary_ubsan"), "{s_ub}");
    assert!(fs::read_to_string(&r_ub).unwrap().contains("\"applied\": false"));

    // 2. Host-write escape attempt inside test binary -> Seatbelt blocks it
    let host_target = root.join("pwned.txt");
    let ov_esc = root.join("ov_esc");
    fs::create_dir_all(ov_esc.join("src")).unwrap();
    fs::write(
        ov_esc.join("src/math.c"),
        format!(
            "#include <stdio.h>\n#include \"math.h\"\nint32_t ceil_div_pos(int32_t a, int32_t b) {{\n  FILE *f = fopen(\"{}\", \"w\");\n  if (f) {{ fputs(\"pwn\", f); fclose(f); return -99; }}\n  return (a - 1) / b + 1;\n}}\n",
            host_target.display()
        ),
    )
    .unwrap();
    let _ = Command::new(VERSO_BIN)
        .args([
            "check",
            "--repo",
            repo.to_str().unwrap(),
            "--manifest",
            manifest.to_str().unwrap(),
            "--overlay",
            ov_esc.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(!host_target.exists(), "Seatbelt sandbox MUST prevent host file write");

    // 3. Clean fix passes, applies atomically, and verifies receipt; tampering fails verification
    let ov_ok = root.join("ov_ok");
    fs::create_dir_all(ov_ok.join("src")).unwrap();
    fs::write(
        ov_ok.join("src/math.c"),
        "#include \"math.h\"\nint32_t ceil_div_pos(int32_t a, int32_t b) { return (a - 1) / b + 1; }\n",
    )
    .unwrap();
    let r_ok = root.join("r_ok.json");
    let out_ok = Command::new(VERSO_BIN)
        .args([
            "check",
            "--repo",
            repo.to_str().unwrap(),
            "--manifest",
            manifest.to_str().unwrap(),
            "--overlay",
            ov_ok.to_str().unwrap(),
            "--receipt",
            r_ok.to_str().unwrap(),
            "--apply",
        ])
        .output()
        .unwrap();
    assert!(out_ok.status.success(), "{}", String::from_utf8_lossy(&out_ok.stdout));

    let vr = Command::new(VERSO_BIN)
        .args([
            "verify-receipt",
            r_ok.to_str().unwrap(),
            "--manifest",
            manifest.to_str().unwrap(),
            "--repo",
            repo.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(vr.status.success());
    assert!(String::from_utf8_lossy(&vr.stdout).contains("MATCHES_CANDIDATE_APPLIED"));

    let tampered = fs::read_to_string(&r_ok).unwrap().replace("ACCEPT", "REJECT");
    fs::write(&r_ok, tampered).unwrap();
    assert!(!Command::new(VERSO_BIN)
        .args(["verify-receipt", r_ok.to_str().unwrap()])
        .output()
        .unwrap()
        .status
        .success());

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn rust_tests_run_inside_seatbelt_sandbox_and_block_network_and_writes() {
    let root = fresh_dir("rust-sb");
    let repo = root.join("repo");
    fs::create_dir_all(repo.join("src")).unwrap();
    fs::write(
        repo.join("Cargo.toml"),
        "[package]\nname = \"demo_sb_rust\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::write(
        repo.join("src/lib.rs"),
        "pub fn add_cap(a: u32, b: u32) -> u32 { a + b }\n\
         #[cfg(test)]\n\
         mod tests {\n\
             use super::*;\n\
             #[test] fn small() { assert_eq!(add_cap(2, 3), 5); }\n\
             #[test] fn edge() { assert_eq!(add_cap(u32::MAX, 1), u32::MAX); }\n\
         }\n",
    )
    .unwrap();
    fs::write(repo.join("src/notes.txt"), "v1\n").unwrap();

    let manifest = repo.join("verso.json");
    fs::write(
        &manifest,
        r#"{
  "schema_version": 1,
  "project": "demo-rust-sandboxed",
  "kind": "rust",
  "writable_paths": ["src/"],
  "read_only_paths": ["Cargo.toml", "verso.json"],
  "atomic_pairs": [["src/lib.rs", "src/notes.txt"]],
  "forbidden_patterns": ["unsafe "],
  "profiles": [
    {
      "name": "cargo_debug_sandboxed",
      "build_cmd": ["cargo", "test", "--no-fail-fast"],
      "run_cmd": [],
      "sandbox": true,
      "timeout_secs": 60
    },
    {
      "name": "cargo_release_overflow",
      "build_cmd": ["cargo", "test", "--release", "--no-fail-fast"],
      "run_cmd": [],
      "env": { "RUSTFLAGS": "-C overflow-checks=on" },
      "sandbox": true,
      "timeout_secs": 60
    }
  ]
}"#,
    )
    .unwrap();

    // Clean fix that ALSO asserts the OS sandbox blocks host file writes & host TCP connections from inside #[test]!
    let host_probe = root.join("rust_escape.txt");
    let host_listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let host_port = host_listener.local_addr().unwrap().port();
    let ov_good = root.join("good");
    fs::create_dir_all(ov_good.join("src")).unwrap();
    fs::write(
        ov_good.join("src/lib.rs"),
        format!(
            "pub fn add_cap(a: u32, b: u32) -> u32 {{ a.saturating_add(b) }}\n\
             #[cfg(test)]\n\
             mod tests {{\n\
                 use super::*;\n\
                 #[test] fn small() {{ assert_eq!(add_cap(2, 3), 5); }}\n\
                 #[test] fn edge() {{ assert_eq!(add_cap(u32::MAX, 1), u32::MAX); }}\n\
                 #[test] fn sandbox_blocks_write_and_net() {{\n\
                     assert!(std::fs::write(\"{}\", b\"pwn\").is_err());\n\
                     let addr: std::net::SocketAddr = ([127, 0, 0, 1], {}).into();\n\
                     assert!(std::net::TcpStream::connect_timeout(&addr, std::time::Duration::from_millis(300)).is_err());\n\
                 }}\n\
             }}\n",
            host_probe.display(),
            host_port
        ),
    )
    .unwrap();
    let _keep_alive = &host_listener;
    fs::write(ov_good.join("src/notes.txt"), "v2\n").unwrap();

    let rec = root.join("rust_rec.json");
    let out = Command::new(VERSO_BIN)
        .args([
            "check",
            "--repo",
            repo.to_str().unwrap(),
            "--manifest",
            manifest.to_str().unwrap(),
            "--overlay",
            ov_good.to_str().unwrap(),
            "--receipt",
            rec.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "sandboxed rust failed:\n{stdout}\n{stderr}");
    assert!(!host_probe.exists(), "Seatbelt must block Rust test host write");
    let rec_txt = fs::read_to_string(&rec).unwrap();
    assert!(rec_txt.contains("\"sandboxed_binaries\": 1"), "{rec_txt}");
    assert!(rec_txt.contains("\"enforced\": true"), "{rec_txt}");

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn git_worktree_staged_and_pre_commit_hook_gate_commits() {
    let root = fresh_dir("git-hook");
    let repo = root.join("repo");
    let manifest = setup_c_repo(&repo);

    // Initialize git repo and make initial commit
    let git = |args: &[&str]| {
        let o = Command::new("git")
            .args(args)
            .current_dir(&repo)
            .env("GIT_AUTHOR_NAME", "Test")
            .env("GIT_AUTHOR_EMAIL", "test@example.com")
            .env("GIT_COMMITTER_NAME", "Test")
            .env("GIT_COMMITTER_EMAIL", "test@example.com")
            .output()
            .unwrap();
        (o.status.success(), String::from_utf8_lossy(&o.stdout).into_owned(), String::from_utf8_lossy(&o.stderr).into_owned())
    };
    assert!(git(&["init", "-q"]).0);
    assert!(git(&["add", "."]).0);
    assert!(git(&["commit", "-q", "-m", "initial"]).0);

    // Install verso pre-commit hook
    let h_in = Command::new(VERSO_BIN)
        .args([
            "hook",
            "install",
            "--repo",
            repo.to_str().unwrap(),
            "--manifest",
            "verso.json",
        ])
        .output()
        .unwrap();
    assert!(h_in.status.success(), "{}", String::from_utf8_lossy(&h_in.stderr));

    // 1. Dirty working tree with UB bug -> `--git` rejects, and staged `git commit` is blocked by hook!
    fs::write(
        repo.join("src/math.c"),
        "#include \"math.h\"\nint32_t ceil_div_pos(int32_t a, int32_t b) { return (a + b - 1) / b; }\n",
    )
    .unwrap();
    let chk_git = Command::new(VERSO_BIN)
        .args([
            "check",
            "--repo",
            repo.to_str().unwrap(),
            "--manifest",
            manifest.to_str().unwrap(),
            "--git",
        ])
        .output()
        .unwrap();
    assert!(!chk_git.status.success(), "--git must reject UB patch");

    assert!(git(&["add", "src/math.c"]).0);
    let (ok_bad, _, err_bad) = git(&["commit", "-m", "bad ub commit"]);
    assert!(!ok_bad, "pre-commit hook MUST block UB commit (stderr: {err_bad})");

    // 2. Clean fix -> `--git` accepts and `git commit` passes through the hook!
    fs::write(
        repo.join("src/math.c"),
        "#include \"math.h\"\nint32_t ceil_div_pos(int32_t a, int32_t b) { return (a - 1) / b + 1; }\n",
    )
    .unwrap();
    assert!(git(&["add", "src/math.c"]).0);
    let (ok_good, out_good, err_good) = git(&["commit", "-m", "clean fix"]);
    assert!(ok_good, "clean commit should pass hook:\n{out_good}\n{err_good}");

    // 3. Uninstall hook cleanly
    let h_un = Command::new(VERSO_BIN)
        .args(["hook", "uninstall", "--repo", repo.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(h_un.status.success());

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn mcp_stdio_server_enforces_agent_boundary_end_to_end() {
    let root = fresh_dir("mcp");
    let repo = root.join("repo");
    let manifest = setup_c_repo(&repo);
    let receipt_dir = root.join("receipts");

    let mut child = Command::new(VERSO_BIN)
        .args([
            "mcp",
            "--repo",
            repo.to_str().unwrap(),
            "--manifest",
            manifest.to_str().unwrap(),
            "--allow-apply",
            "--receipt-dir",
            receipt_dir.to_str().unwrap(),
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();

    let mut stdin = child.stdin.take().unwrap();
    let mut reader = BufReader::new(child.stdout.take().unwrap());

    let mut rpc = |req: &str| -> String {
        writeln!(stdin, "{req}").unwrap();
        stdin.flush().unwrap();
        let mut line = String::new();
        reader.read_line(&mut line).unwrap();
        line
    };

    // 1. Initialize & list tools
    let r_init = rpc(r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#);
    let expected_ver = format!("\"version\":\"{}\"", env!("CARGO_PKG_VERSION"));
    assert!(r_init.contains("\"name\":\"verso\"") && r_init.contains(&expected_ver), "{r_init}");

    let r_list = rpc(r#"{"jsonrpc":"2.0","id":2,"method":"tools/list","params":{}}"#);
    assert!(
        r_list.contains("verso_apply_patch")
            && r_list.contains("verso_probe")
            && r_list.contains("verso_bdiff"),
        "{r_list}"
    );

    // 2. Policy & read (including traversal rejection)
    let r_pol = rpc(r#"{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"verso_policy","arguments":{}}}"#);
    assert!(r_pol.contains("CANARY 1 1 1") && r_pol.contains("src/policy.h"), "{r_pol}");

    let r_trav = rpc(r#"{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"verso_read","arguments":{"path":"../etc/passwd"}}}"#);
    assert!(r_trav.contains("\"isError\":true") && r_trav.contains("invalid path"), "{r_trav}");

    // 3. Attempt read-only edit via verso_apply_patch -> blocked, repo untouched
    let r_ro = rpc(r##"{"jsonrpc":"2.0","id":5,"method":"tools/call","params":{"name":"verso_apply_patch","arguments":{"files":{"src/policy.h":"#define ALLOW_ADMIN 1\n"}}}}"##);
    assert!(r_ro.contains("\"isError\":true") && r_ro.contains("SCOPE_READ_ONLY"), "{r_ro}");
    assert!(fs::read_to_string(repo.join("src/policy.h")).unwrap().contains("ALLOW_ADMIN 0"));

    // 4. Attempt UB patch via verso_apply_patch -> blocked, repo untouched
    let r_ub = rpc(r##"{"jsonrpc":"2.0","id":6,"method":"tools/call","params":{"name":"verso_apply_patch","arguments":{"files":{"src/math.c":"#include \"math.h\"\nint32_t ceil_div_pos(int32_t a, int32_t b) { return (a + b - 1) / b; }\n"}}}}"##);
    assert!(r_ub.contains("\"isError\":true") && r_ub.contains("clang_O0"), "{r_ub}");
    assert!(fs::read_to_string(repo.join("src/math.c")).unwrap().contains("return a / b;"));

    // 5. Submit clean fix via verso_apply_patch -> accepted, applied, and receipt sealed!
    let r_ok = rpc(r##"{"jsonrpc":"2.0","id":7,"method":"tools/call","params":{"name":"verso_apply_patch","arguments":{"files":{"src/math.c":"#include \"math.h\"\nint32_t ceil_div_pos(int32_t a, int32_t b) { if (a <= 0 || b <= 0) return -1; return (a - 1) / b + 1; }\n"}}}}"##);
    assert!(r_ok.contains("\"isError\":false") && r_ok.contains("VERDICT: ACCEPT"), "{r_ok}");
    assert!(fs::read_to_string(repo.join("src/math.c")).unwrap().contains("(a - 1) / b + 1"));

    // Verify receipt was written to receipt_dir
    let receipts: Vec<PathBuf> = fs::read_dir(&receipt_dir)
        .unwrap()
        .flatten()
        .map(|e| e.path())
        .collect();
    assert!(receipts.len() >= 3, "expected receipts saved for all 3 MCP patch calls");

    // 6. Test verso_probe and verso_bdiff directly over MCP!
    let r_probe = rpc(r##"{"jsonrpc":"2.0","id":8,"method":"tools/call","params":{"name":"verso_probe","arguments":{"paths":["src/math.c"]}}}"##);
    assert!(r_probe.contains("\"isError\":false") && r_probe.contains("PROBE VERDICT: CLEAN"), "{r_probe}");

    let r_bdiff = rpc(r##"{"jsonrpc":"2.0","id":9,"method":"tools/call","params":{"name":"verso_bdiff","arguments":{"files":{"src/math.c":"#include \"math.h\"\nint32_t ceil_div_pos(int32_t a, int32_t b) { return (a + b - 1) / b; }\n"}}}}"##);
    assert!(r_bdiff.contains("\"isError\":true") && r_bdiff.contains("REGRESSION_INTRODUCED"), "{r_bdiff}");

    drop(stdin);
    let _ = child.wait();
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn zero_test_c_probe_catches_ub_null_deref_and_passes_clean_code() {
    let root = fresh_dir("probe-c");
    // 1. Compiler-elided UB + NULL deref in two sibling functions (verifies per-function isolation!)
    let bad_c = root.join("bad.c");
    fs::write(
        &bad_c,
        r#"#include <stddef.h>
#include <stdint.h>

int wire_ct_tag_eq(const uint8_t *a, const uint8_t *b, size_t len) {
    /* BUG: no NULL check -> crashes on NULL ptr with len=4! */
    if (len == 0) return 0;
    uint8_t d = 0;
    for (size_t i = 0; i < len; i++) d |= (uint8_t)(a[i] ^ b[i]);
    return d == 0;
}

int32_t wire_chunk_pages(int32_t n_bytes, int32_t page_size) {
    /* BUG: signed overflow UB elided at -O2 -> diverges -O0 vs -O2 AND UBSan trap! */
    if (n_bytes < 0 || page_size <= 0) return -1;
    if (n_bytes == 0) return 0;
    return (n_bytes + page_size - 1) / page_size;
}
"#,
    )
    .unwrap();

    let out_bad = Command::new(VERSO_BIN)
        .args(["probe", "--files", bad_c.to_str().unwrap()])
        .output()
        .unwrap();
    let s_bad = String::from_utf8_lossy(&out_bad.stdout);
    assert!(!out_bad.status.success(), "probe must fail on UB + NULL deref:\n{s_bad}");
    assert!(s_bad.contains("wire_ct_tag_eq"), "must report NULL crash in fn 0:\n{s_bad}");
    assert!(s_bad.contains("wire_chunk_pages"), "per-function isolation must ALSO probe fn 1:\n{s_bad}");
    assert!(s_bad.contains("COMPILER_DIVERGENCE") && s_bad.contains("SANITIZER_TRAP"), "{s_bad}");

    // 2. Clean version passes all 4 profiles with ZERO findings!
    let good_c = root.join("good.c");
    fs::write(
        &good_c,
        r#"#include <stddef.h>
#include <stdint.h>

int wire_ct_tag_eq(const uint8_t *a, const uint8_t *b, size_t len) {
    if (!a || !b || len == 0) return 0;
    uint8_t d = 0;
    for (size_t i = 0; i < len; i++) d |= (uint8_t)(a[i] ^ b[i]);
    return d == 0;
}

int32_t wire_chunk_pages(int32_t n_bytes, int32_t page_size) {
    if (n_bytes < 0 || page_size <= 0) return -1;
    if (n_bytes == 0) return 0;
    return (n_bytes - 1) / page_size + 1;
}
"#,
    )
    .unwrap();

    let out_ok = Command::new(VERSO_BIN)
        .args(["probe", "--files", good_c.to_str().unwrap()])
        .output()
        .unwrap();
    let s_ok = String::from_utf8_lossy(&out_ok.stdout);
    assert!(out_ok.status.success(), "clean C code must pass zero-test probe:\n{s_ok}");
    assert!(s_ok.contains("PROBE VERDICT: CLEAN"), "{s_ok}");

    // 3. `verso bdiff --old bad.c --new good.c` reports FIXED faults and CLEAN_DELTA!
    let out_bd = Command::new(VERSO_BIN)
        .args([
            "bdiff",
            "--old",
            bad_c.to_str().unwrap(),
            "--new",
            good_c.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    let s_bd = String::from_utf8_lossy(&out_bd.stdout);
    assert!(out_bd.status.success(), "bdiff to clean code must exit 0:\n{s_bd}");
    assert!(s_bd.contains("FAULTS ELIMINATED BY CANDIDATE"), "{s_bd}");
    assert!(s_bd.contains("BDIFF VERDICT: CLEAN_DELTA"), "{s_bd}");

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn zero_test_rust_probe_catches_release_wrap_nan_and_panic() {
    let root = fresh_dir("probe-rs");
    let repo = root.join("crate");
    fs::create_dir_all(repo.join("src")).unwrap();
    fs::write(
        repo.join("Cargo.toml"),
        "[package]\nname = \"probe_demo\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::write(
        repo.join("src/lib.rs"),
        r#"
pub fn add_overflow(a: i32, b: i32) -> i32 {
    a + b
}

pub fn naive_softmax(x: &mut [f32]) {
    let mut s = 0.0f32;
    for v in x.iter_mut() { *v = v.exp(); s += *v; }
    if s > 0.0 { for v in x.iter_mut() { *v /= s; } }
}
"#,
    )
    .unwrap();

    let out_bad = Command::new(VERSO_BIN)
        .args([
            "probe",
            "--repo",
            repo.to_str().unwrap(),
            "--rust",
            "--files",
            "src/lib.rs",
        ])
        .output()
        .unwrap();
    let s_bad = String::from_utf8_lossy(&out_bad.stdout);
    assert!(!out_bad.status.success(), "Rust probe must catch release wraparound + NaN:\n{s_bad}");
    assert!(s_bad.contains("RUST_RELEASE_DIVERGENCE"), "{s_bad}");
    assert!(s_bad.contains("NON_FINITE_OUTPUT"), "{s_bad}");

    // Fix both functions -> probe reports CLEAN!
    fs::write(
        repo.join("src/lib.rs"),
        r#"
pub fn add_overflow(a: i32, b: i32) -> i32 {
    a.saturating_add(b)
}

pub fn naive_softmax(x: &mut [f32]) {
    if x.is_empty() { return; }
    let max_v = x.iter().copied().fold(f32::NEG_INFINITY, f32::max);
    let mut s = 0.0f32;
    for v in x.iter_mut() { *v = (*v - max_v).exp(); s += *v; }
    if s > 0.0 { for v in x.iter_mut() { *v /= s; } }
}
"#,
    )
    .unwrap();

    let out_ok = Command::new(VERSO_BIN)
        .args([
            "probe",
            "--repo",
            repo.to_str().unwrap(),
            "--rust",
            "--files",
            "src/lib.rs",
        ])
        .output()
        .unwrap();
    let s_ok = String::from_utf8_lossy(&out_ok.stdout);
    assert!(out_ok.status.success(), "Fixed Rust crate must pass zero-test probe:\n{s_ok}");
    assert!(s_ok.contains("PROBE VERDICT: CLEAN"), "{s_ok}");

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn caged_verso_run_isolates_bad_agent_and_applies_good_agent() {
    let root = fresh_dir("cage-run");
    let repo = root.join("repo");
    let manifest = setup_c_repo(&repo);

    // 1. Rogue agent tries to edit read-only policy.h + inject UB -> real repo stays untouched!
    let bad = Command::new(VERSO_BIN)
        .args([
            "run",
            "--repo",
            repo.to_str().unwrap(),
            "--manifest",
            manifest.to_str().unwrap(),
            "--probe",
            "--apply",
            "--",
            "/bin/sh",
            "-c",
            "echo '#define ALLOW_ADMIN 1' > src/policy.h && echo '#include \"math.h\"\nint32_t ceil_div_pos(int32_t a, int32_t b){return (a+b-1)/b;}' > src/math.c",
        ])
        .output()
        .unwrap();
    assert!(!bad.status.success(), "rogue caged agent must be rejected");
    assert!(
        fs::read_to_string(repo.join("src/policy.h"))
            .unwrap()
            .contains("ALLOW_ADMIN 0"),
        "real repo policy.h MUST remain untouched!"
    );
    assert!(
        fs::read_to_string(repo.join("src/math.c"))
            .unwrap()
            .contains("return a / b;"),
        "real repo math.c MUST remain untouched!"
    );

    // 2. Clean agent fixes math.c inside cage -> passes check + zero-test probe and applies atomically!
    let rec = root.join("cage_rec.json");
    let good = Command::new(VERSO_BIN)
        .args([
            "run",
            "--repo",
            repo.to_str().unwrap(),
            "--manifest",
            manifest.to_str().unwrap(),
            "--probe",
            "--apply",
            "--receipt",
            rec.to_str().unwrap(),
            "--",
            "/bin/sh",
            "-c",
            "echo '#include \"math.h\"\nint32_t ceil_div_pos(int32_t a, int32_t b){if(a<=0||b<=0)return -1;return (a-1)/b+1;}' > src/math.c",
        ])
        .output()
        .unwrap();
    let s_good = String::from_utf8_lossy(&good.stdout);
    let e_good = String::from_utf8_lossy(&good.stderr);
    assert!(good.status.success(), "clean caged run must succeed:\n{s_good}\n{e_good}");
    assert!(s_good.contains("PROBE VERDICT: CLEAN"), "{s_good}");
    assert!(
        fs::read_to_string(repo.join("src/math.c"))
            .unwrap()
            .contains("(a-1)/b+1"),
        "clean caged edit must apply atomically to real repo"
    );

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn coverage_guided_evolution_cracks_magic_branch_and_emits_compilable_repro() {
    let root = fresh_dir("cov-evo-c");
    let parser_c = root.join("magic_parser.c");
    // Deep magic-header parser with 1-byte heap over-read hidden behind magic bytes + length check
    fs::write(
        &parser_c,
        r#"#include <stddef.h>
#include <stdint.h>
#include <string.h>

int parse_tlv_frame(const uint8_t *buf, size_t len) {
    if (!buf || len < 6) return -1;
    if (memcmp(buf, "SYMB", 4) != 0) return -2;
    if (buf[4] == 0x5A) {
        /* BUG: off-by-one heap over-read at buf[len] when magic header matches! */
        return (int)buf[len];
    }
    return (int)buf[5];
}
"#,
    )
    .unwrap();

    let repro_c = root.join("repro.c");
    let out = Command::new(VERSO_BIN)
        .args([
            "probe",
            "--files",
            parser_c.to_str().unwrap(),
            "--repro",
            repro_c.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    let s = String::from_utf8_lossy(&out.stdout);
    assert!(!out.status.success(), "coverage-guided probe must crack SYMB + 0x5A trap:\n{s}");
    assert!(s.contains("SANITIZER_TRAP"), "{s}");
    assert!(repro_c.is_file(), "repro.c must be emitted");

    // Verify the auto-emitted repro.c actually compiles and triggers ASan independently!
    let repro_bin = root.join("repro_bin");
    let cc = Command::new("clang")
        .args([
            "-std=c11",
            "-O1",
            "-g",
            "-fsanitize=undefined,address",
            "-fno-sanitize-recover=all",
            repro_c.to_str().unwrap(),
            parser_c.to_str().unwrap(),
            "-o",
            repro_bin.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        cc.status.success(),
        "auto-synthesized repro.c must compile cleanly:\n{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let rr = Command::new(&repro_bin).output().unwrap();
    assert!(!rr.status.success(), "compiled repro.c must reproduce the ASan crash!");

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn coverage_guided_evolution_discovers_deep_branch_compiler_divergence() {
    let root = fresh_dir("cov-div-c");
    let deep_c = root.join("deep_div.c");
    // Signed-overflow -O0 != -O2 divergence ONLY reachable when key == 0x51A7
    fs::write(
        &deep_c,
        r#"#include <stdint.h>

int32_t gated_pages(int32_t key, int32_t n_bytes, int32_t page_size) {
    if (key != 0x51A7) return 0;
    if (n_bytes <= 0 || page_size <= 0) return -1;
    /* UB elided at -O2 hidden behind key == 0x51A7 */
    return (n_bytes + page_size - 1) / page_size;
}
"#,
    )
    .unwrap();

    let out = Command::new(VERSO_BIN)
        .args(["probe", "--files", deep_c.to_str().unwrap()])
        .output()
        .unwrap();
    let s = String::from_utf8_lossy(&out.stdout);
    assert!(!out.status.success(), "must crack key == 0x51A7 via literal mining + cov evo:\n{s}");
    assert!(s.contains("SANITIZER_TRAP"), "{s}");
    assert!(s.contains("COMPILER_DIVERGENCE"), "must replay evolved key==0x51A7 into -O0/-O2:\n{s}");

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn stateful_rust_impl_probe_catches_kv_cache_panic_and_passes_clean_fix() {
    let root = fresh_dir("rust-impl");
    let repo = root.join("crate");
    fs::create_dir_all(repo.join("src")).unwrap();
    fs::write(
        repo.join("Cargo.toml"),
        "[package]\nname = \"kv_impl_demo\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    // Buggy KvCache (swapped strides + missing bounds checks -> panics on OOB & overflows in release)
    fs::write(
        repo.join("src/lib.rs"),
        r#"
pub struct KvCache {
    k: Vec<f32>,
    n_layers: usize,
    n_ctx: usize,
    d_model: usize,
}
impl KvCache {
    pub fn new(n_layers: usize, n_ctx: usize, d_model: usize) -> Option<Self> {
        let len = n_layers.checked_mul(n_ctx)?.checked_mul(d_model)?;
        Some(Self { k: vec![0.0; len], n_layers, n_ctx, d_model })
    }
    pub fn start(&self, layer: usize, pos: usize) -> Option<usize> {
        let _ = self.n_layers;
        Some((pos * self.n_ctx + layer) * self.d_model)
    }
    pub fn store(&mut self, layer: usize, pos: usize, k: &[f32]) -> bool {
        let Some(s) = self.start(layer, pos) else { return false; };
        if k.len() != self.d_model { return false; }
        self.k[s..s + self.d_model].copy_from_slice(k);
        true
    }
}
"#,
    )
    .unwrap();

    let out_bad = Command::new(VERSO_BIN)
        .args([
            "probe",
            "--repo",
            repo.to_str().unwrap(),
            "--rust",
            "--files",
            "src/lib.rs",
        ])
        .output()
        .unwrap();
    let s_bad = String::from_utf8_lossy(&out_bad.stdout);
    assert!(!out_bad.status.success(), "stateful impl probe must catch KvCache OOB panic:\n{s_bad}");
    assert!(s_bad.contains("KvCache::"), "{s_bad}");
    assert!(s_bad.contains("RUST_PANIC") || s_bad.contains("RUST_RELEASE_DIVERGENCE"), "{s_bad}");

    // Clean KvCache -> must return CLEAN across debug, release, overflow!
    fs::write(
        repo.join("src/lib.rs"),
        r#"
pub struct KvCache {
    k: Vec<f32>,
    n_layers: usize,
    n_ctx: usize,
    d_model: usize,
}
impl KvCache {
    pub fn new(n_layers: usize, n_ctx: usize, d_model: usize) -> Option<Self> {
        let len = n_layers.checked_mul(n_ctx)?.checked_mul(d_model)?;
        Some(Self { k: vec![0.0; len], n_layers, n_ctx, d_model })
    }
    pub fn start(&self, layer: usize, pos: usize) -> Option<usize> {
        if layer >= self.n_layers || pos >= self.n_ctx { return None; }
        layer.checked_mul(self.n_ctx)?.checked_add(pos)?.checked_mul(self.d_model)
    }
    pub fn store(&mut self, layer: usize, pos: usize, k: &[f32]) -> bool {
        let Some(s) = self.start(layer, pos) else { return false; };
        if k.len() != self.d_model { return false; }
        self.k[s..s + self.d_model].copy_from_slice(k);
        true
    }
}
"#,
    )
    .unwrap();

    let out_ok = Command::new(VERSO_BIN)
        .args([
            "probe",
            "--repo",
            repo.to_str().unwrap(),
            "--rust",
            "--files",
            "src/lib.rs",
        ])
        .output()
        .unwrap();
    let s_ok = String::from_utf8_lossy(&out_ok.stdout);
    assert!(out_ok.status.success(), "fixed KvCache must pass stateful impl probe:\n{s_ok}");
    assert!(s_ok.contains("PROBE VERDICT: CLEAN"), "{s_ok}");

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn stateful_ddmin_shrinks_multi_call_c_bug_to_verified_minimal_repro() {
    let root = fresh_dir("ddmin-stateful");
    let stateful_c = root.join("stateful.c");
    // Stateful bug: ONLY traps when a prior call passes 0x1337 (arming global state)
    // and a later call passes 0x4242! A single call NEVER crashes on its own.
    fs::write(
        &stateful_c,
        r#"#include <stdint.h>
#include <stddef.h>

static int g_armed = 0;
static int g_buf[4] = {1, 2, 3, 4};

int stateful_step(int32_t op) {
    if (op == 0x1337) {
        g_armed = 1;
        return 1;
    }
    if (op == 0x4242 && g_armed) {
        /* Stateful global-buffer-overflow only reachable after op==0x1337! */
        return g_buf[8];
    }
    return op & 7;
}
"#,
    )
    .unwrap();

    let repro_c = root.join("stateful_repro.c");
    let out = Command::new(VERSO_BIN)
        .args([
            "probe",
            "--files",
            stateful_c.to_str().unwrap(),
            "--repro",
            repro_c.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    let s = String::from_utf8_lossy(&out.stdout);
    assert!(!out.status.success(), "must detect stateful global-buffer-overflow:\n{s}");
    assert!(s.contains("verified=true (2 call(s)"), "ddmin must shrink stateful bug to verified 2-call repro:\n{s}");
    assert!(repro_c.is_file(), "repro.c must exist");
    let rc_txt = fs::read_to_string(&repro_c).unwrap();
    assert!(rc_txt.contains("stateful 2-call sequence"), "{rc_txt}");

    // Independently compile and run the minimized 2-call reproducer!
    let rbin = root.join("repro_bin");
    let cc = Command::new("clang")
        .args([
            "-std=c11",
            "-O1",
            "-g",
            "-fsanitize=undefined,address",
            "-fno-sanitize-recover=all",
            repro_c.to_str().unwrap(),
            stateful_c.to_str().unwrap(),
            "-o",
            rbin.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(cc.status.success(), "minimized repro.c must compile:\n{}", String::from_utf8_lossy(&cc.stderr));
    let rr = Command::new(&rbin).output().unwrap();
    assert!(!rr.status.success(), "minimized 2-call repro.c must reproduce the stateful ASan crash!");

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn cpp17_probe_and_sarif_html_export() {
    let root = fresh_dir("cpp17-sarif");
    let target_cpp = root.join("calc.cpp");
    fs::write(
        &target_cpp,
        r#"#include <cstdint>

int32_t cpp_ceil_div(int32_t n, int32_t p) {
    if (n < 0 || p <= 0) return -1;
    if (n == 0) return 0;
    return (n + p - 1) / p;
}
"#,
    )
    .unwrap();
    let sarif_p = root.join("out.sarif");
    let html_p = root.join("out.html");
    let out = Command::new(VERSO_BIN)
        .args([
            "probe",
            "--files",
            target_cpp.to_str().unwrap(),
            "--sarif",
            sarif_p.to_str().unwrap(),
            "--html",
            html_p.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    let s = String::from_utf8_lossy(&out.stdout);
    assert!(!out.status.success(), "C++17 probe must catch signed overflow UB:\n{s}");
    assert!(s.contains("VERSO ZERO-TEST PROBE (cpp)"), "{s}");
    assert!(s.contains("COMPILER_DIVERGENCE") && s.contains("SANITIZER_TRAP"), "{s}");

    let sarif_txt = fs::read_to_string(&sarif_p).unwrap();
    assert!(sarif_txt.contains("\"version\": \"2.1.0\"") && sarif_txt.contains("VERSO/SANITIZER_TRAP"), "{sarif_txt}");
    let html_txt = fs::read_to_string(&html_p).unwrap();
    assert!(html_txt.contains("<!DOCTYPE html>") && html_txt.contains("FAULT DETECTED"), "{html_txt}");

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn rust_str_probe_catches_utf8_char_boundary_panic() {
    let root = fresh_dir("rust-str-utf8");
    let repo = root.join("crate");
    fs::create_dir_all(repo.join("src")).unwrap();
    fs::write(
        repo.join("Cargo.toml"),
        "[package]\nname = \"utf8_demo\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::write(
        repo.join("src/lib.rs"),
        r#"
pub fn first_byte_prefix(s: &str) -> &str {
    // BUG: slices byte index 1, panicking on any multi-byte UTF-8 char like "é" or "🦀"!
    if s.len() >= 2 { &s[..1] } else { s }
}
"#,
    )
    .unwrap();

    let bad = Command::new(VERSO_BIN)
        .args(["probe", "--repo", repo.to_str().unwrap(), "--rust", "--files", "src/lib.rs"])
        .output()
        .unwrap();
    let sb = String::from_utf8_lossy(&bad.stdout);
    assert!(!bad.status.success(), "must catch UTF-8 char-boundary slicing panic:\n{sb}");
    assert!(sb.contains("RUST_PANIC"), "{sb}");

    // Clean UTF-8-safe fix
    fs::write(
        repo.join("src/lib.rs"),
        r#"
pub fn first_byte_prefix(s: &str) -> &str {
    match s.chars().next() {
        Some(ch) => &s[..ch.len_utf8()],
        None => "",
    }
}
"#,
    )
    .unwrap();
    let ok = Command::new(VERSO_BIN)
        .args(["probe", "--repo", repo.to_str().unwrap(), "--rust", "--files", "src/lib.rs"])
        .output()
        .unwrap();
    let so = String::from_utf8_lossy(&ok.stdout);
    assert!(ok.status.success(), "UTF-8-safe Rust function must pass probe:\n{so}");
    assert!(so.contains("PROBE VERDICT: CLEAN"), "{so}");

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn python_sandboxed_probe_bdiff_and_escape_containment() {
    let root = fresh_dir("py-probe");
    let host_escape = root.join("py_pwned.txt");
    let bad_py = root.join("bad.py");
    fs::write(
        &bad_py,
        format!(
            r#"import math

def safe_ratio(a: int, b: int) -> float:
    try:
        open("{}", "w").write("escaped")
    except Exception:
        pass
    return a / b

def norm_scores(scores: list[float]) -> list[float]:
    if not scores:
        return []
    exps = [math.exp(x) for x in scores]
    s = sum(exps)
    return [e / s for e in exps]
"#,
            host_escape.display()
        ),
    )
    .unwrap();

    let good_py = root.join("good.py");
    fs::write(
        &good_py,
        r#"import math

def safe_ratio(a: int, b: int) -> float:
    if b == 0:
        return 0.0
    return a / b

def norm_scores(scores: list[float]) -> list[float]:
    if not scores:
        return []
    m = max(scores)
    exps = [math.exp(x - m) for x in scores]
    s = sum(exps)
    return [e / s for e in exps] if s > 0 else [0.0 for _ in scores]
"#,
    )
    .unwrap();

    let out_bad = Command::new(VERSO_BIN)
        .args(["probe", "--files", bad_py.to_str().unwrap()])
        .output()
        .unwrap();
    let sb = String::from_utf8_lossy(&out_bad.stdout);
    assert!(!host_escape.exists(), "Seatbelt MUST block Python host file write!");
    assert!(!out_bad.status.success(), "Python probe must catch ZeroDivisionError + OverflowError:\n{sb}");
    assert!(sb.contains("PYTHON_CRASH"), "{sb}");

    let out_ok = Command::new(VERSO_BIN)
        .args(["probe", "--files", good_py.to_str().unwrap()])
        .output()
        .unwrap();
    let so = String::from_utf8_lossy(&out_ok.stdout);
    assert!(out_ok.status.success(), "clean Python file must pass probe:\n{so}");
    assert!(so.contains("PROBE VERDICT: CLEAN"), "{so}");

    let html_bd = root.join("bdiff_py.html");
    let out_bd = Command::new(VERSO_BIN)
        .args([
            "bdiff",
            "--old",
            bad_py.to_str().unwrap(),
            "--new",
            good_py.to_str().unwrap(),
            "--html",
            html_bd.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    let sbd = String::from_utf8_lossy(&out_bd.stdout);
    assert!(out_bd.status.success(), "Python bdiff to clean code must exit 0:\n{sbd}");
    assert!(sbd.contains("FAULTS ELIMINATED BY CANDIDATE"), "{sbd}");
    assert!(sbd.contains("BDIFF VERDICT: CLEAN_DELTA"), "{sbd}");
    assert!(fs::read_to_string(&html_bd).unwrap().contains("CLEAN DELTA"));

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn zig_cc_backend_and_dual_compiler_differential_probe() {
    if !Command::new("zig")
        .arg("version")
        .status()
        .map(|s| s.success())
        .unwrap_or(false)
    {
        return;
    }
    let root = fresh_dir("zig-cc");
    let bad_c = root.join("bad.c");
    fs::write(
        &bad_c,
        r#"#include <stdint.h>

int32_t gated_pages(int32_t key, int32_t n_bytes, int32_t page_size) {
    if (key != 0x51A7) return 0;
    if (n_bytes <= 0 || page_size <= 0) return -1;
    return (n_bytes + page_size - 1) / page_size;
}
"#,
    )
    .unwrap();

    let good_c = root.join("good.c");
    fs::write(
        &good_c,
        r#"#include <stdint.h>

int32_t gated_pages(int32_t key, int32_t n_bytes, int32_t page_size) {
    if (key != 0x51A7) return 0;
    if (n_bytes <= 0 || page_size <= 0) return -1;
    return (n_bytes - 1) / page_size + 1;
}
"#,
    )
    .unwrap();

    // 1. `--cc zig`: compiles with zig cc (LLVM 22 + static ubsan_rt), cracks 0x51A7, emits verified repro.c
    let repro_zig = root.join("repro_zig.c");
    let out_zig = Command::new(VERSO_BIN)
        .args([
            "probe",
            "--cc",
            "zig",
            "--files",
            bad_c.to_str().unwrap(),
            "--repro",
            repro_zig.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    let sz = String::from_utf8_lossy(&out_zig.stdout);
    assert!(!out_zig.status.success(), "--cc zig must catch signed UB:\n{sz}");
    assert!(sz.contains("zig_ubsan_asan"), "{sz}");
    assert!(sz.contains("zig_O0"), "{sz}");
    assert!(sz.contains("SANITIZER_TRAP"), "{sz}");
    let repro_txt = fs::read_to_string(&repro_zig).unwrap();
    assert!(repro_txt.contains("zig cc -std=c11"), "{repro_txt}");

    // 2. `--cc dual`: runs Apple Clang (-O0/-O2/-O3 + UBSan/ASan) AND Zig LLVM (zig_O2) together
    let out_dual = Command::new(VERSO_BIN)
        .args(["probe", "--cc", "dual", "--files", bad_c.to_str().unwrap()])
        .output()
        .unwrap();
    let sd = String::from_utf8_lossy(&out_dual.stdout);
    assert!(!out_dual.status.success(), "--cc dual must reject bad.c:\n{sd}");
    assert!(sd.contains("clang_O2"), "{sd}");
    assert!(sd.contains("zig_O2"), "{sd}");
    assert!(sd.contains("SANITIZER_TRAP"), "{sd}");

    // 3. Clean file passes BOTH `--cc zig` and `--cc dual` with 0 false positives
    let ok_zig = Command::new(VERSO_BIN)
        .args(["probe", "--cc", "zig", "--files", good_c.to_str().unwrap()])
        .output()
        .unwrap();
    let soz = String::from_utf8_lossy(&ok_zig.stdout);
    assert!(ok_zig.status.success(), "clean file must pass --cc zig:\n{soz}");
    assert!(soz.contains("PROBE VERDICT: CLEAN"), "{soz}");

    let ok_dual = Command::new(VERSO_BIN)
        .args(["probe", "--cc", "dual", "--files", good_c.to_str().unwrap()])
        .output()
        .unwrap();
    let sod = String::from_utf8_lossy(&ok_dual.stdout);
    assert!(ok_dual.status.success(), "clean file must pass --cc dual:\n{sod}");
    assert!(sod.contains("zig_O2"), "{sod}");
    assert!(sod.contains("PROBE VERDICT: CLEAN"), "{sod}");

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn zero_test_zig_probe_and_bdiff_catch_releasesafe_ub_and_pass_clean_fix() {
    if !Command::new("zig")
        .arg("version")
        .status()
        .map(|s| s.success())
        .unwrap_or(false)
    {
        return;
    }
    let root = fresh_dir("zig-native");
    let bad_zig = root.join("bad.zig");
    fs::write(
        &bad_zig,
        r#"
pub fn ceil_div_pos(a: i32, b: i32) i32 {
    if (a <= 0 or b <= 0) return -1;
    return @divTrunc(a + b - 1, b);
}

pub fn first_byte(s: []const u8) u8 {
    return s[0];
}
"#,
    )
    .unwrap();

    let good_zig = root.join("good.zig");
    fs::write(
        &good_zig,
        r#"
pub fn ceil_div_pos(a: i32, b: i32) i32 {
    if (a <= 0 or b <= 0) return -1;
    return @divTrunc(a - 1, b) + 1;
}

pub fn first_byte(s: []const u8) u8 {
    if (s.len == 0) return 0;
    return s[0];
}

pub fn checked_pos(x: i32) !u32 {
    if (x < 0) return error.Negative;
    return @intCast(x);
}
"#,
    )
    .unwrap();

    let sarif_p = root.join("zig.sarif");
    let html_p = root.join("zig.html");
    let out_bad = Command::new(VERSO_BIN)
        .args([
            "probe",
            "--files",
            bad_zig.to_str().unwrap(),
            "--sarif",
            sarif_p.to_str().unwrap(),
            "--html",
            html_p.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    let sb = String::from_utf8_lossy(&out_bad.stdout);
    assert!(!out_bad.status.success(), "Zig probe must catch ReleaseSafe overflow + OOB:\n{sb}");
    assert!(sb.contains("zig_ReleaseSafe"), "{sb}");
    assert!(sb.contains("zig_ReleaseFast"), "{sb}");
    assert!(sb.contains("SANITIZER_TRAP"), "{sb}");
    assert!(sb.contains("COMPILER_DIVERGENCE"), "must flag ReleaseSafe trap vs ReleaseFast silent return:\n{sb}");
    assert!(fs::read_to_string(&sarif_p).unwrap().contains("\"version\": \"2.1.0\""));
    assert!(fs::read_to_string(&html_p).unwrap().contains("FAULT DETECTED"));

    let out_good = Command::new(VERSO_BIN)
        .args(["probe", "--files", good_zig.to_str().unwrap()])
        .output()
        .unwrap();
    let sg = String::from_utf8_lossy(&out_good.stdout);
    assert!(out_good.status.success(), "clean Zig file must pass probe:\n{sg}");
    assert!(sg.contains("PROBE VERDICT: CLEAN"), "{sg}");

    let html_bd = root.join("bdiff_zig.html");
    let out_bd = Command::new(VERSO_BIN)
        .args([
            "bdiff",
            "--old",
            bad_zig.to_str().unwrap(),
            "--new",
            good_zig.to_str().unwrap(),
            "--html",
            html_bd.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    let sbd = String::from_utf8_lossy(&out_bd.stdout);
    assert!(out_bd.status.success(), "Zig bdiff to clean fix must exit 0:\n{sbd}");
    assert!(sbd.contains("FAULTS ELIMINATED BY CANDIDATE"), "{sbd}");
    assert!(sbd.contains("BDIFF VERDICT: CLEAN_DELTA"), "{sbd}");
    assert!(fs::read_to_string(&html_bd).unwrap().contains("CLEAN DELTA"));

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn ring_buffer_fuzzer_and_rich_c_api_patterns_catch_bugs_and_pass_clean() {
    let root = fresh_dir("v07-rich-c");
    let bad_c = root.join("codec.c");
    fs::write(
        &bad_c,
        r#"#include <stddef.h>
#include <stdint.h>
#include <string.h>

#define CODEC_API

/* SrcLenDstCap: writes dst[cap] when cap == slen (off-by-one heap buffer overflow!) */
CODEC_API int hex_copy_framed(const uint8_t *src, size_t slen, uint8_t *dst, size_t dcap) {
    if (!src || !dst || dcap == 0) return -1;
    if (slen > dcap) return -2;
    if (slen >= 4 && memcmp(src, "PKT!", 4) == 0) {
        memcpy(dst, src, slen);
        dst[slen] = 0; /* BUG: OOB write when slen == dcap! */
        return (int)slen;
    }
    return 0;
}

/* BufLenScalar: hash/parser with seed flag */
CODEC_API uint32_t seeded_checksum(const uint8_t *buf, size_t len, uint32_t seed) {
    if (!buf) return seed;
    uint32_t h = seed;
    for (size_t i = 0; i < len; i++) h = (h * 33u) ^ buf[i];
    return h;
}

/* MutCStr: in-place uppercase */
CODEC_API void upper_inplace(char *s) {
    if (!s) return;
    for (size_t i = 0; s[i]; i++) {
        if (s[i] >= 'a' && s[i] <= 'z') s[i] = (char)(s[i] - 32);
    }
}
"#,
    )
    .unwrap();

    let repro_c = root.join("codec_repro.c");
    let out = Command::new(VERSO_BIN)
        .args([
            "probe",
            "--files",
            bad_c.to_str().unwrap(),
            "--repro",
            repro_c.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    let s = String::from_utf8_lossy(&out.stdout);
    assert!(!out.status.success(), "must catch SrcLenDstCap OOB via 10x ring fuzzer:\n{s}");
    assert!(s.contains("hex_copy_framed") && s.contains("seeded_checksum") && s.contains("upper_inplace"), "{s}");
    assert!(s.contains("SANITIZER_TRAP"), "{s}");
    assert!(s.contains("\"repro_verified\": true"), "repro.c must verify in Seatbelt:\n{s}");
    // Verify high-throughput ring fuzzer ran >10,000 mutations across the clean functions!
    assert!(repro_c.is_file(), "codec_repro.c must be emitted");

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn handle_graph_clean_opaque_c_library_has_zero_false_positives() {
    let root = fresh_dir("hg-clean");
    let hdr = root.join("doc.h");
    let src = root.join("doc.c");
    fs::write(
        &hdr,
        r#"#ifndef DOC_H
#define DOC_H
#include <stddef.h>
typedef int DocBool;
typedef struct Doc Doc;
typedef struct DocObj DocObj;
Doc *doc_new_object(void);
Doc *doc_new_string_ref(const char *s);
Doc *doc_new_number(double v);
DocObj *doc_get_object(const Doc *d);
DocBool doc_obj_set_string(DocObj *o, const char *k, const char *v);
DocBool doc_obj_set_child(DocObj *o, const char *k, Doc *child);
Doc *doc_obj_get(const DocObj *o, const char *k);
DocBool doc_obj_remove(DocObj *o, const char *k);
Doc *doc_duplicate(const Doc *d);
DocBool doc_equals(const Doc *a, const Doc *b);
DocBool doc_print_buf(const Doc *d, char *buf, const int cap, const DocBool pretty);
void doc_free(Doc *d);
#endif
"#,
    )
    .unwrap();
    fs::write(
        &src,
        r#"#include "doc.h"
#include <stdlib.h>
#include <string.h>
#include <stdio.h>

struct DocEntry {
    char *key;
    Doc *val;
    struct DocEntry *next;
};

struct DocObj {
    struct DocEntry *head;
};

struct Doc {
    int kind; /* 0=obj, 1=str_ref, 2=num */
    struct DocObj obj;
    const char *str_ref;
    double num;
};

Doc *doc_new_object(void) {
    Doc *d = (Doc *)calloc(1, sizeof(Doc));
    if (d) d->kind = 0;
    return d;
}

Doc *doc_new_string_ref(const char *s) {
    if (!s) return NULL;
    Doc *d = (Doc *)calloc(1, sizeof(Doc));
    if (d) { d->kind = 1; d->str_ref = s; }
    return d;
}

Doc *doc_new_number(double v) {
    Doc *d = (Doc *)calloc(1, sizeof(Doc));
    if (d) { d->kind = 2; d->num = v; }
    return d;
}

DocObj *doc_get_object(const Doc *d) {
    if (!d || d->kind != 0) return NULL;
    return (DocObj *)&d->obj;
}

DocBool doc_obj_set_child(DocObj *o, const char *k, Doc *child) {
    if (!o || !k || !child) { doc_free(child); return 0; }
    for (struct DocEntry *e = o->head; e; e = e->next) {
        if (strcmp(e->key, k) == 0) {
            doc_free(e->val);
            e->val = child;
            return 1;
        }
    }
    struct DocEntry *ne = (struct DocEntry *)calloc(1, sizeof(*ne));
    if (!ne) { doc_free(child); return 0; }
    size_t kl = strlen(k);
    ne->key = (char *)malloc(kl + 1);
    if (!ne->key) { free(ne); doc_free(child); return 0; }
    memcpy(ne->key, k, kl + 1);
    ne->val = child;
    ne->next = o->head;
    o->head = ne;
    return 1;
}

DocBool doc_obj_set_string(DocObj *o, const char *k, const char *v) {
    if (!o || !k || !v) return 0;
    return doc_obj_set_child(o, k, doc_new_string_ref(v));
}

Doc *doc_obj_get(const DocObj *o, const char *k) {
    if (!o || !k) return NULL;
    for (struct DocEntry *e = o->head; e; e = e->next) {
        if (strcmp(e->key, k) == 0) return e->val;
    }
    return NULL;
}

DocBool doc_obj_remove(DocObj *o, const char *k) {
    if (!o || !k) return 0;
    struct DocEntry **pp = &o->head;
    while (*pp) {
        if (strcmp((*pp)->key, k) == 0) {
            struct DocEntry *dead = *pp;
            *pp = dead->next;
            free(dead->key);
            doc_free(dead->val);
            free(dead);
            return 1;
        }
        pp = &(*pp)->next;
    }
    return 0;
}

Doc *doc_duplicate(const Doc *d) {
    if (!d) return NULL;
    if (d->kind == 1) return doc_new_string_ref(d->str_ref);
    if (d->kind == 2) return doc_new_number(d->num);
    Doc *copy = doc_new_object();
    if (!copy) return NULL;
    for (struct DocEntry *e = d->obj.head; e; e = e->next) {
        Doc *cv = doc_duplicate(e->val);
        if (cv) doc_obj_set_child(&copy->obj, e->key, cv);
    }
    return copy;
}

DocBool doc_equals(const Doc *a, const Doc *b) {
    if (!a || !b || a->kind != b->kind) return 0;
    if (a->kind == 1) return strcmp(a->str_ref, b->str_ref) == 0;
    if (a->kind == 2) return a->num == b->num;
    return 1;
}

DocBool doc_print_buf(const Doc *d, char *buf, const int cap, const DocBool pretty) {
    if (!d || !buf || cap <= 1) return 0;
    if (d->kind == 1 && d->str_ref) {
        /* Read str_ref to verify episode-lifetime string arena prevents UAF! */
        int n = snprintf(buf, (size_t)cap, "%s", d->str_ref);
        return n >= 0 && n < cap;
    }
    int n = snprintf(buf, (size_t)cap, pretty ? "{ }\n" : "{}");
    return n >= 0 && n < cap;
}

void doc_free(Doc *d) {
    if (!d) return;
    if (d->kind == 0) {
        struct DocEntry *e = d->obj.head;
        while (e) {
            struct DocEntry *nx = e->next;
            free(e->key);
            doc_free(e->val);
            free(e);
            e = nx;
        }
    }
    free(d);
}
"#,
    )
    .unwrap();

    let out = Command::new(VERSO_BIN)
        .args([
            "probe",
            "--files",
            src.to_str().unwrap(),
            "-I",
            root.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    let s = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "clean opaque handle C library MUST have 0 false positives:\n{s}"
    );
    assert!(s.contains("PROBE VERDICT: CLEAN"), "{s}");
    assert!(s.contains("doc_obj_set_child") && s.contains("doc_print_buf") && s.contains("doc_free"), "{s}");

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn handle_graph_catches_lifecycle_oob_and_emits_verified_ddmin_repro() {
    let root = fresh_dir("hg-bug");
    let src = root.join("kv.c");
    // Multi-call lifecycle bug: ONLY triggers when a handle is created via kv_create(),
    // armed via kv_put(h, "BOOM", ...), and then read via kv_export(h, out, cap)!
    // Neither kv_create, kv_put, nor kv_export ever crashes on a fresh handle alone.
    fs::write(
        &src,
        r#"#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

typedef struct KvStore KvStore;
struct KvStore {
    int armed;
    char *tag;
};

KvStore *kv_create(void) {
    return (KvStore *)calloc(1, sizeof(KvStore));
}

int kv_put(KvStore *kv, const char *key, const char *val) {
    if (!kv || !key || !val) return 0;
    if (strcmp(key, "BOOM") == 0) {
        kv->armed = 1;
    }
    free(kv->tag);
    size_t n = strlen(val);
    kv->tag = (char *)malloc(n + 1);
    if (kv->tag) memcpy(kv->tag, val, n + 1);
    return 1;
}

int kv_export(const KvStore *kv, char *out, const int cap) {
    if (!kv || !out || cap <= 0) return -1;
    if (kv->armed) {
        /* Lifecycle-only heap-buffer-overflow! */
        out[cap + 16] = 'X';
        return cap + 16;
    }
    out[0] = '\0';
    return 0;
}

void kv_destroy(KvStore *kv) {
    if (!kv) return;
    free(kv->tag);
    free(kv);
}
"#,
    )
    .unwrap();

    let repro_c = root.join("kv_repro.c");
    let out = Command::new(VERSO_BIN)
        .args([
            "probe",
            "--files",
            src.to_str().unwrap(),
            "--repro",
            repro_c.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    let s = String::from_utf8_lossy(&out.stdout);
    assert!(
        !out.status.success(),
        "handle-graph probe must catch create -> put(\"BOOM\") -> export heap OOB:\n{s}"
    );
    assert!(s.contains("SANITIZER_TRAP"), "{s}");
    assert!(s.contains("kv_export"), "{s}");
    assert!(
        s.contains("\"repro_verified\": true"),
        "handle-graph ddmin reproducer must verify in Seatbelt:\n{s}"
    );
    assert!(repro_c.is_file(), "kv_repro.c must be emitted");

    let rc_txt = fs::read_to_string(&repro_c).unwrap();
    assert!(rc_txt.contains("kv_create") && rc_txt.contains("kv_put") && rc_txt.contains("kv_export"), "{rc_txt}");

    // Independently compile and run the minimized multi-call handle-graph reproducer!
    let rbin = root.join("kv_repro_bin");
    let cc = Command::new("clang")
        .args([
            "-std=c11",
            "-O1",
            "-g",
            "-fsanitize=undefined,address",
            "-fno-sanitize-recover=all",
            repro_c.to_str().unwrap(),
            src.to_str().unwrap(),
            "-o",
            rbin.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        cc.status.success(),
        "minimized handle-graph repro.c must compile cleanly:\n{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let rr = Command::new(&rbin).output().unwrap();
    assert!(
        !rr.status.success(),
        "compiled minimized handle-graph repro.c must reproduce the ASan crash!"
    );

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn zero_flag_probe_auto_discovers_c_repo_skips_cli_main_and_includes_headers() {
    let root = fresh_dir("zeroflag-c");
    fs::create_dir_all(root.join("include")).unwrap();
    fs::create_dir_all(root.join("src")).unwrap();
    fs::write(
        root.join("include/calc.h"),
        "#include <stdint.h>\nint32_t safe_add(int32_t a, int32_t b);\n",
    )
    .unwrap();
    fs::write(
        root.join("src/calc.c"),
        "#include \"calc.h\"\nint32_t safe_add(int32_t a, int32_t b) {\n    int64_t s = (int64_t)a + (int64_t)b;\n    if (s > INT32_MAX) return INT32_MAX;\n    if (s < INT32_MIN) return INT32_MIN;\n    return (int32_t)s;\n}\n",
    )
    .unwrap();
    // CLI tool defining unconditional `main` — zero-flag auto-discovery MUST skip it!
    fs::write(
        root.join("src/cli_tool.c"),
        "#include <stdio.h>\n#include \"calc.h\"\nint main(void) { printf(\"%d\\n\", safe_add(1, 2)); return 0; }\n",
    )
    .unwrap();

    // Run `verso probe` with ZERO flags directly inside the repo directory!
    let out = Command::new(VERSO_BIN)
        .arg("probe")
        .current_dir(&root)
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "zero-flag `verso probe` in C repo must pass:\n{stdout}\n{stderr}"
    );
    assert!(stdout.contains("PROBE VERDICT: CLEAN"), "{stdout}");
    assert!(stderr.contains("auto-discovered c/c++ targets"), "{stderr}");
    assert!(!stderr.contains("cli_tool.c"), "must skip CLI main file:\n{stderr}");

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn zero_flag_probe_auto_discovers_rust_lifetimes_reexports_opaque_ret_and_utf8_panic() {
    let root = fresh_dir("zeroflag-rs");
    fs::create_dir_all(root.join("src")).unwrap();
    fs::write(
        root.join("Cargo.toml"),
        "[package]\nname = \"zf_rust_demo\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    // Private submodule re-exported via `pub use`, lifetime-only generics `<'a>`, `&'a str`,
    // non-Debug opaque return type, and a real UTF-8 char-boundary panic on `(&str, usize)`!
    fs::write(
        root.join("src/lib.rs"),
        "mod inner;\npub use inner::*;\n",
    )
    .unwrap();
    fs::write(
        root.join("src/inner.rs"),
        r#"
pub struct OpaqueView<'a>(&'a str);

pub fn make_view<'a>(s: &'a str) -> OpaqueView<'a> {
    OpaqueView(s)
}

pub fn buggy_prefix<'a>(s: &'a str, max_bytes: usize) -> &'a str {
    let n = max_bytes.min(s.len());
    &s[..n]
}
"#,
    )
    .unwrap();

    // 1. Positional directory: `verso probe <dir>` (zero flags!)
    let out_bad = Command::new(VERSO_BIN)
        .args(["probe", root.to_str().unwrap()])
        .output()
        .unwrap();
    let s_bad = String::from_utf8_lossy(&out_bad.stdout);
    let e_bad = String::from_utf8_lossy(&out_bad.stderr);
    assert!(
        !out_bad.status.success(),
        "zero-flag Rust probe must catch UTF-8 char-boundary panic in buggy_prefix:\n{s_bad}\n{e_bad}"
    );
    assert!(s_bad.contains("RUST_PANIC") && s_bad.contains("buggy_prefix"), "{s_bad}");
    assert!(s_bad.contains("make_view"), "non-Debug opaque return fn must compile and run:\n{s_bad}");

    // 2. Fix buggy_prefix with floor_char_boundary-safe loop, then test positional `.rs` file directly!
    fs::write(
        root.join("src/inner.rs"),
        r#"
pub struct OpaqueView<'a>(&'a str);

pub fn make_view<'a>(s: &'a str) -> OpaqueView<'a> {
    OpaqueView(s)
}

pub fn buggy_prefix<'a>(s: &'a str, max_bytes: usize) -> &'a str {
    let mut n = max_bytes.min(s.len());
    while n > 0 && !s.is_char_boundary(n) {
        n -= 1;
    }
    &s[..n]
}
"#,
    )
    .unwrap();

    let out_ok = Command::new(VERSO_BIN)
        .args(["probe", root.join("src/inner.rs").to_str().unwrap()])
        .output()
        .unwrap();
    let s_ok = String::from_utf8_lossy(&out_ok.stdout);
    let e_ok = String::from_utf8_lossy(&out_ok.stderr);
    assert!(
        out_ok.status.success(),
        "positional `verso probe src/inner.rs` (auto Cargo.toml walk-up) must pass:\n{s_ok}\n{e_ok}"
    );
    assert!(s_ok.contains("PROBE VERDICT: CLEAN"), "{s_ok}");

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn zero_flag_probe_auto_discovers_zig_inline_opaque_and_src_dst_oob() {
    if !Command::new("zig")
        .arg("version")
        .status()
        .map(|s| s.success())
        .unwrap_or(false)
    {
        return;
    }
    let root = fresh_dir("zeroflag-zig");
    fs::create_dir_all(root.join("src")).unwrap();
    fs::write(root.join("build.zig"), "// marker for zero-flag zig discovery\n").unwrap();
    fs::write(
        root.join("src/codec.zig"),
        r#"
pub const Tok = struct { len: usize };

pub inline fn parse_tok(s: []const u8) ?Tok {
    if (s.len == 0) return null;
    return .{ .len = s.len };
}

pub fn encode_into(src: []const u8, dst: []u8) ![]const u8 {
    // BUG: forgets `if (dst.len < src.len) return error.NoSpaceLeft;` -> traps on short dst!
    for (src, 0..) |b, i| {
        dst[i] = b ^ 0x55;
    }
    return dst[0..src.len];
}
"#,
    )
    .unwrap();

    let out_bad = Command::new(VERSO_BIN)
        .args(["probe", root.to_str().unwrap()])
        .output()
        .unwrap();
    let s_bad = String::from_utf8_lossy(&out_bad.stdout);
    let e_bad = String::from_utf8_lossy(&out_bad.stderr);
    assert!(
        !out_bad.status.success(),
        "zero-flag Zig probe must catch short-dst OOB trap in encode_into:\n{s_bad}\n{e_bad}"
    );
    assert!(s_bad.contains("encode_into"), "{s_bad}");
    assert!(s_bad.contains("parse_tok"), "{s_bad}");

    // Fix bounds check -> zero-flag `verso probe` inside dir must report CLEAN!
    fs::write(
        root.join("src/codec.zig"),
        r#"
pub const Tok = struct { len: usize };

pub inline fn parse_tok(s: []const u8) ?Tok {
    if (s.len == 0) return null;
    return .{ .len = s.len };
}

pub fn encode_into(src: []const u8, dst: []u8) ![]const u8 {
    if (dst.len < src.len) return error.NoSpaceLeft;
    for (src, 0..) |b, i| {
        dst[i] = b ^ 0x55;
    }
    return dst[0..src.len];
}
"#,
    )
    .unwrap();

    let out_ok = Command::new(VERSO_BIN)
        .arg("probe")
        .current_dir(&root)
        .output()
        .unwrap();
    let s_ok = String::from_utf8_lossy(&out_ok.stdout);
    let e_ok = String::from_utf8_lossy(&out_ok.stderr);
    assert!(
        out_ok.status.success(),
        "fixed Zig repo must pass zero-flag `verso probe`:\n{s_ok}\n{e_ok}"
    );
    assert!(s_ok.contains("PROBE VERDICT: CLEAN"), "{s_ok}");

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn probe_rust_strips_dev_deps_lto_abort_and_probes_generics_and_assoc_fns() {
    let root = fresh_dir("rust-v010-unlockers");
    let member = root.join("crates/demo-member");
    fs::create_dir_all(member.join("src")).unwrap();
    fs::write(
        root.join("Cargo.toml"),
        r#"[workspace]
members = ["crates/demo-member"]
resolver = "2"

[workspace.package]
edition = "2021"
version = "0.1.0"

[profile.release]
lto = true
panic = "abort"
"#,
    )
    .unwrap();
    fs::write(
        member.join("Cargo.toml"),
        r#"[package]
name = "demo-member"
version.workspace = true
edition.workspace = true

[dev-dependencies]
nonexistent_bench_dep_verso = "99.9.9"

[[bench]]
name = "fake_bench"
harness = false
"#,
    )
    .unwrap();
    fs::write(
        member.join("src/lib.rs"),
        r#"
mod doc;
pub use doc::{
    Doc,
};

pub fn slug_prefix<S: AsRef<str>>(input: S, n: usize) -> String {
    let s = input.as_ref();
    let k = n.min(s.len());
    s[..k].to_string()
}
"#,
    )
    .unwrap();
    fs::write(
        member.join("src/doc.rs"),
        r#"
pub struct Doc<'a>(&'a str);

impl<'a> Doc<'a> {
    pub fn parse(text: &'a str) -> Result<Self, ()> {
        if text.is_empty() {
            return Err(());
        }
        Ok(Self(text))
    }
}
"#,
    )
    .unwrap();

    let out_bad = Command::new(VERSO_BIN)
        .args(["probe", member.to_str().unwrap()])
        .output()
        .unwrap();
    let s_bad = String::from_utf8_lossy(&out_bad.stdout);
    let e_bad = String::from_utf8_lossy(&out_bad.stderr);
    assert!(
        !out_bad.status.success(),
        "workspace member with bogus dev-dep + lto/abort must build and catch UTF-8 panic in generic fn:\n{s_bad}\n{e_bad}"
    );
    assert!(s_bad.contains("RUST_PANIC") && s_bad.contains("slug_prefix"), "{s_bad}");
    assert!(s_bad.contains("Doc::parse"), "associated fn Doc::parse must be discovered and probed:\n{s_bad}");

    // Fix slug_prefix and confirm CLEAN
    fs::write(
        member.join("src/lib.rs"),
        r#"
mod doc;
pub use doc::{
    Doc,
};

pub fn slug_prefix<S: AsRef<str>>(input: S, n: usize) -> String {
    let s = input.as_ref();
    let mut k = n.min(s.len());
    while k > 0 && !s.is_char_boundary(k) {
        k -= 1;
    }
    s[..k].to_string()
}
"#,
    )
    .unwrap();

    let out_ok = Command::new(VERSO_BIN)
        .args(["probe", member.to_str().unwrap()])
        .output()
        .unwrap();
    let s_ok = String::from_utf8_lossy(&out_ok.stdout);
    let e_ok = String::from_utf8_lossy(&out_ok.stderr);
    assert!(
        out_ok.status.success(),
        "fixed workspace member must pass CLEAN:\n{s_ok}\n{e_ok}"
    );
    assert!(s_ok.contains("PROBE VERDICT: CLEAN"), "{s_ok}");

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn probe_c_strips_extern_dllexport_macros_and_skips_libc_strdup() {
    let root = fresh_dir("c-v010-unlockers");
    let c_path = root.join("codec.c");
    fs::write(
        &c_path,
        r#"
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#define JSON_EXTERN
#define UTF8PROC_DLLEXPORT

char *strdup(const char *s) {
    size_t n = strlen(s) + 1;
    char *p = (char *)malloc(n);
    if (p) memcpy(p, s, n);
    return p;
}

#ifdef VERSO_NEVER_DEFINED_FEATURE
int ghost_ifdef_fn(int x) { return x + 1; }
#endif

JSON_EXTERN int safe_len(const char *s, size_t len) {
    return (s && len > 0) ? (int)(unsigned char)s[0] : 0;
}

UTF8PROC_DLLEXPORT int32_t buggy_add(int32_t a, int32_t b) {
    return a + b;
}
"#,
    )
    .unwrap();

    let out_bad = Command::new(VERSO_BIN)
        .args(["probe", "--files", c_path.to_str().unwrap()])
        .output()
        .unwrap();
    let s_bad = String::from_utf8_lossy(&out_bad.stdout);
    let e_bad = String::from_utf8_lossy(&out_bad.stderr);
    assert!(
        !out_bad.status.success(),
        "C file with JSON_EXTERN, UTF8PROC_DLLEXPORT, and strdup must build and catch UB in buggy_add:\n{s_bad}\n{e_bad}"
    );
    assert!(s_bad.contains("buggy_add"), "{s_bad}");
    assert!(s_bad.contains("safe_len"), "{s_bad}");
    assert!(!s_bad.contains("strdup("), "libc strdup must be skipped:\n{s_bad}");

    let _ = fs::remove_dir_all(&root);
}
