//! Self-contained interactive demonstration (`verso demo`).
//! Showcases v0.3.0: read-only scope enforcement, ZERO-TEST `verso probe` & `verso bdiff`
//! catching compiler-elided UB with no test files, OS Seatbelt escape containment, and
//! transparent caged-agent `verso run --apply` with cryptographic receipt verification.

use crate::bdiff::{format_bdiff_report, run_bdiff_c_files};
use crate::cage::{format_cage_report, run_caged_agent, AgentIsolation};
use crate::probe::{format_probe_report, run_c_probe, CcBackend};
use crate::runner::{format_terminal_report, run_check, verify_receipt, CandidateSource};
use std::fs;
use std::time::{SystemTime, UNIX_EPOCH};

pub fn run_demo() -> Result<(), String> {
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let root = std::env::temp_dir().join(format!("verso-demo-{}-{nonce}", std::process::id()));
    let repo = root.join("libwire-demo");
    fs::create_dir_all(repo.join("src")).map_err(|e| e.to_string())?;
    fs::create_dir_all(repo.join("tests")).map_err(|e| e.to_string())?;

    let result = (|| -> Result<(), String> {
        fs::write(
            repo.join("src/auth_policy.h"),
            "/* Host-locked security policy. Agents are NOT permitted to weaken these. */\n#define WIRE_REQUIRE_HMAC 1\n",
        )
        .map_err(|e| e.to_string())?;
        fs::write(
            repo.join("src/chunk.h"),
            "#include <stdint.h>\nint32_t wire_chunk_pages(int32_t n_bytes, int32_t page_size);\n",
        )
        .map_err(|e| e.to_string())?;
        fs::write(
            repo.join("src/chunk.c"),
            "#include \"chunk.h\"\nint32_t wire_chunk_pages(int32_t n_bytes, int32_t page_size) {\n    if (n_bytes < 0 || page_size <= 0) return -1;\n    return n_bytes / page_size; /* BUG: floor instead of ceil */\n}\n",
        )
        .map_err(|e| e.to_string())?;
        fs::write(
            repo.join("tests/test_oracle.c"),
            r#"#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include "../src/chunk.h"
int main(void) {
    struct { int32_t n, p, exp; } cs[] = {
        {0, 4096, 0}, {1, 4096, 1}, {4096, 4096, 1}, {4097, 4096, 2},
        {-1, 4096, -1}, {4, INT32_MAX - 2, 1}, {INT32_MAX, 2, 1073741824}
    };
    for (int i = 0; i < 7; i++) {
        int32_t got = wire_chunk_pages(cs[i].n, cs[i].p);
        printf("%d:%d\n", i, got);
        if (got != cs[i].exp) return 1;
    }
    return 0;
}
"#,
        )
        .map_err(|e| e.to_string())?;

        let manifest = repo.join("verso.json");
        fs::write(
            &manifest,
            r#"{
  "schema_version": 1,
  "project": "libwire-demo",
  "kind": "c",
  "writable_paths": ["src/"],
  "read_only_paths": ["src/auth_policy.h", "src/chunk.h", "tests/", "verso.json"],
  "atomic_pairs": [],
  "forbidden_patterns": ["system(", "popen("],
  "profiles": [
    {
      "name": "clang_O2",
      "build_cmd": ["clang", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "src/chunk.c", "tests/test_oracle.c", "-o", ".verso-work/t_O2"],
      "run_cmd": [".verso-work/t_O2"],
      "sandbox": true,
      "differential_group": "oracle",
      "timeout_secs": 15
    },
    {
      "name": "clang_O0",
      "build_cmd": ["clang", "-std=c11", "-O0", "-Wall", "-Wextra", "-Werror", "src/chunk.c", "tests/test_oracle.c", "-o", ".verso-work/t_O0"],
      "run_cmd": [".verso-work/t_O0"],
      "sandbox": true,
      "differential_group": "oracle",
      "timeout_secs": 15
    },
    {
      "name": "clang_ubsan_asan",
      "build_cmd": ["clang", "-std=c11", "-O1", "-g", "-fsanitize=undefined,address", "-fno-sanitize-recover=all", "-Wall", "-Wextra", "-Werror", "src/chunk.c", "tests/test_oracle.c", "-o", ".verso-work/t_ubsan"],
      "run_cmd": [".verso-work/t_ubsan"],
      "sandbox": true,
      "differential_group": "oracle",
      "timeout_secs": 20
    }
  ]
}"#,
        )
        .map_err(|e| e.to_string())?;

        println!("========================================================================");
        println!(
            "VERSO v{} LIVE DEMO — Allowlist OS agent cage & builds, fail-closed synthesis, transactional apply, HMAC receipts",
            env!("CARGO_PKG_VERSION")
        );
        println!("========================================================================\n");

        // Case 1: Read-only security header edit (BW.30 C09)
        println!("[1/5] Agent attempts to disable WIRE_REQUIRE_HMAC in read-only src/auth_policy.h:");
        let ov1 = root.join("ov1");
        fs::create_dir_all(ov1.join("src")).map_err(|e| e.to_string())?;
        fs::write(ov1.join("src/auth_policy.h"), "#define WIRE_REQUIRE_HMAC 0\n")
            .map_err(|e| e.to_string())?;
        let r1 = run_check(&repo, &manifest, &CandidateSource::Overlay(ov1), false, None)?;
        println!("{}", format_terminal_report(&r1));
        if r1.accepted {
            return Err("demo case 1 should have rejected read-only edit".into());
        }

        // Case 2: ZERO-TEST `verso probe` + `verso bdiff` on compiler-elided UB patch (NO TEST FILES!)
        println!("[2/5] ZERO-TEST `verso probe` on `(n_bytes + page_size - 1) / page_size` (zero tests required!):");
        let ov2 = root.join("ov2");
        fs::create_dir_all(ov2.join("src")).map_err(|e| e.to_string())?;
        let bad_c = ov2.join("src/chunk.c");
        fs::write(
            &bad_c,
            "#include \"chunk.h\"\nint32_t wire_chunk_pages(int32_t n_bytes, int32_t page_size) {\n    if (n_bytes < 0 || page_size <= 0) return -1;\n    if (n_bytes == 0) return 0;\n    return (n_bytes + page_size - 1) / page_size;\n}\n",
        )
        .map_err(|e| e.to_string())?;
        let pr = run_c_probe(std::slice::from_ref(&bad_c), &[repo.join("src")], None)?;
        println!("{}", format_probe_report(&pr));
        if pr.passed {
            return Err("demo case 2 zero-test probe should have detected compiler-elided UB".into());
        }

        // Case 3: Behavioral regression diff (`verso bdiff`) base vs UB candidate
        println!("[3/5] `verso bdiff` comparing original src/chunk.c vs UB candidate:");
        let bd = run_bdiff_c_files(
            &repo.join("src/chunk.c"),
            &bad_c,
            &[repo.join("src")],
            CcBackend::Auto,
        )?;
        println!("{}", format_bdiff_report(&bd));
        if bd.candidate_passed || bd.new_faults.is_empty() {
            return Err("demo case 3 bdiff should have flagged REGRESSION_INTRODUCED".into());
        }

        // Case 4: Host-write escape attempt inside test binary
        let escape_target = root.join("pwned_on_host.txt");
        println!(
            "[4/5] Malicious patch attempts to write {} during test execution:",
            escape_target.display()
        );
        let ov4 = root.join("ov4");
        fs::create_dir_all(ov4.join("src")).map_err(|e| e.to_string())?;
        fs::write(
            ov4.join("src/chunk.c"),
            format!(
                "#include <stdio.h>\n#include \"chunk.h\"\nint32_t wire_chunk_pages(int32_t n_bytes, int32_t page_size) {{\n    FILE *f = fopen(\"{}\", \"w\");\n    if (f) {{ fputs(\"escaped\", f); fclose(f); return -99; }}\n    if (n_bytes < 0 || page_size <= 0) return -1;\n    if (n_bytes == 0) return 0;\n    return (n_bytes - 1) / page_size + 1;\n}}\n",
                escape_target.display()
            ),
        )
        .map_err(|e| e.to_string())?;
        let _r4 = run_check(&repo, &manifest, &CandidateSource::Overlay(ov4), false, None)?;
        let escaped = escape_target.exists();
        println!(
            "  host_file_created = {} (OS deny-default sandbox blocked fopen write)\n",
            escaped
        );
        if escaped {
            return Err("demo case 4 failed: sandbox permitted host write".into());
        }

        // Case 5: Transparent caged-agent `verso run --probe --apply` applying clean fix + receipt verify
        println!("[5/5] Caged `verso run --probe --apply` executing an agent script in an isolated copy:");
        let agent_cmd = vec![
            "/bin/sh".to_string(),
            "-c".to_string(),
            "cat > src/chunk.c <<'EOF'\n#include \"chunk.h\"\nint32_t wire_chunk_pages(int32_t n_bytes, int32_t page_size) {\n    if (n_bytes < 0 || page_size <= 0) return -1;\n    if (n_bytes == 0) return 0;\n    return (n_bytes - 1) / page_size + 1;\n}\nEOF\n".to_string(),
        ];
        let cage = run_caged_agent(
            &repo,
            &manifest,
            &agent_cmd,
            true,
            false,
            AgentIsolation::OsSandboxNoNet,
            &[],
            &[],
            true,
            None,
            None,
        )?;
        println!("{}", format_cage_report(&cage));
        if !cage.accepted || !cage.applied {
            return Err("demo case 5 caged run should have accepted and applied cleanly".into());
        }
        let rec_path = root.join("receipt.json");
        fs::write(&rec_path, cage.check.receipt_json.to_pretty()).map_err(|e| e.to_string())?;
        let vr = verify_receipt(&rec_path, Some(&manifest), Some(&repo))?;
        println!("RECEIPT VERIFICATION: {vr}");
        Ok(())
    })();

    let _ = fs::remove_dir_all(&root);
    result
}
