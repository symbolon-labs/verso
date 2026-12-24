# Verso — Host-Owned Verification & Zero-Test Differential Probing for Coding Agents

**Project:** Verso (`v0.8.3`) — Symbolon Labs ([github.com/symbolon-labs/verso](https://github.com/symbolon-labs/verso))  
**Artifact:** Single zero-dependency Rust binary (`std`-only, `~1.6 MB` macOS arm64 / static Linux `x86_64` & `aarch64` musl via `zig cc`, 0 clippy warnings, 43/43 unit + integration + adversarial self-tests, SHA-256-verified reusable GitHub Action)  
**Problem:** Coding-agent patches routinely pass `-Werror` and visible smoke tests while introducing compiler-elided undefined behavior (`-O0` vs `-O2` divergence), edge-case crashes, or unauthorized file edits. Asking another LLM to review or write expected outputs fails empirically.

---

## Why This Exists (25 Empirical Studies: `BW.06`–`BW.30`)

Across 25 controlled studies on C11 and Rust coding-agent workflows (`Qwen2.5-Coder 14B`, `Qwen3 8B`, `Phi-4 Mini`), we tested standard guardrails and model-based shortcuts:

- **Visible smoke tests miss real failures:** On `BW.30` (42 real C11 + Rust episodes), visible smoke tests admitted **16 broken patches** and **5 read-only policy edits** (including 5 broken + 1 policy edit from `Qwen2.5-Coder 14B`).
- **Compiler optimization hides UB:** Signed 32-bit overflow bugs passed `-O1`/`-O2` with `0` errors while failing hundreds to thousands of inputs under `-O0` and UBSan (`BW.13`, `BW.14`, `BW.17`).
- **Model reviewers and model oracles fail:** Masked `14B` code review falsely approved **13 / 25** broken patches (`BW.30`); `14B` model-authored expected outputs were wrong on **8 / 24** checks and falsely rejected **5 / 8** clean reference modules. Smaller 3-model quorums and prompt-order checks failed similarly (`BW.18`–`BW.29`).
- **Host-owned deterministic gating works:** The compiled `verso` gate admitted **11 / 11** valid patches with **0** broken escapes through policy/sanitizer/deterministic checks and **0** policy violations.

---

## What `verso v0.8.3` Actually Ships

`verso` is not a CI wrapper or prompt harness. It separates patch proposal from repository authority and confines untrusted agents, build steps, and probe/test binaries inside OS-enforced deny-default sandboxes:

1. **5-Language Coverage-Guided Zero-Test Probe Synthesis (`verso probe`)**
   - **C11 & C++17 (`--cc auto|clang|zig|dual`):** Mines integer constants (`±1`), hex magic values, and string literals from target source files and local headers; compiles targets with Clang/Clang++ or `zig cc`/`zig c++` `-fsanitize-coverage=trace-pc-guard` under `UBSan+ASan` inside macOS Seatbelt `(deny default)` (or Linux `bubblewrap`); drives a **zero-syscall 256-slot crash-ring-buffer fuzzer** (`20,000` muts/fn, `135,615` muts in `2.15 s` on `cJSON`); replays discovered branch paths in parallel across `-O0`, `-O2`, `-O3`, and (in `--cc dual`) cross-compiler `zig_O2`.
   - **Zig (`.zig` / `--zig`):** Mines Zig source literals, parses `pub fn` / `export fn` signatures (including optionals and error unions), and compiles BOTH `-OReleaseSafe` and `-OReleaseFast` in parallel inside Seatbelt to catch overflow/OOB traps and silent `ReleaseSafe`-vs-`ReleaseFast` UB divergence.
   - **Rust (`--rust`):** Probes top-level `pub fn`s (scalars, slices, `&str` UTF-8 char-boundary fuzzing, 2-slice ops) and stateful `impl Struct` lifecycles (`new(...)` + `&self`/`&mut self`) on both library and binary crates across `debug`, `--release`, and `-C overflow-checks=on` inside Seatbelt.
   - **Python (`.py`):** Runs AST-parsed, `sys.settrace` line-coverage-guided probing directly inside macOS Seatbelt `(deny default)` (zero host reads, zero writes, zero network) to catch unhandled runtime exceptions and `NaN`/`Inf` numeric blowups.
2. **Automated Stateful `ddmin` Reproducer Minimization (`--repro`)**
   - Compiles and verifies every C/C++ finding inside Seatbelt (with either `clang` or `zig cc`). When a bug depends on prior static/global state (single-call repro exits `0`), `verso` recovers the last `<= 256` calls from the async-signal-safe crash ring buffer and runs delta-minimization (`ddmin`) to shrink hundreds of fuzzing calls down to a verified, compiling minimal multi-call `repro.c`.
3. **Parallel Behavioral Regression Diff (`verso bdiff`), GitHub Action & Static Linux Cross-Builds**
   - Runs base and candidate probes in parallel across C, C++, Rust, Python, and Zig, reporting concrete `input : base_out -> candidate_out` shifts plus `NEW_FAULT` / `FIXED_FAULT` deltas.
   - Ships a reusable SHA-256-verified composite GitHub Action (`symbolon-labs/verso@v0.8.3`) uploading SARIF 2.1.0 (with full rule metadata) to GitHub Code Scanning, plus stripped static Linux `x86_64` and `aarch64` musl binaries cross-compiled from macOS via `zig cc`.
4. **Allowlist OS Agent Cage, Compile-Time Sandbox, Fail-Closed Probing, Transactional Apply & HMAC Receipts (`v0.8.3`)**
   - `verso run --probe --apply -- <agent-cmd>` confines the coding agent inside macOS Seatbelt `(deny default)` or a Linux `bwrap --unshare-all` strict allowlist mount + PID/IPC/UTS namespace (`$HOME`, host `/tmp`, sibling repos, `/etc/passwd`, `/Library/Keychains`, `~/.cargo/credentials.toml`, `/proc/*/environ`, and inherited host env secrets are excluded in both no-net and `--agent-net` modes, with explicit `--agent-read <dir>` and `--agent-env <VAR>` opt-ins), enforces scope before probing, supports probe-only empty `"profiles": []` manifests, probes **all** modified languages (including C/C++ headers) fail-closed (`PASS`/`FAULT`/`ERROR`/`UNSUPPORTED`, `--probe-strict`), sandboxes compile-time `cargo test --no-run` / `build_cmd` / `clang` / `zig` / `patch` execution against malicious `build.rs`, `#include`, and `@embedFile` reads, and commits multi-file patches via a TOCTOU-checked 3-phase rollback journal preserving `+x` modes.
   - Exports **SARIF 2.1.0** (`--sarif`), standalone offline **HTML** audit reports (`--html`), serves a locked 6-tool **JSON-RPC 2.0 MCP** server (`verso mcp`), installs pre-commit hooks (`verso hook`), and authenticates receipts with zero-dependency **RFC 2104 HMAC-SHA256** (`--sign-key` / `VERSO_SIGN_KEY`, verified in constant time via `verso verify-receipt`, with unsigned receipts explicitly labeled `unauthenticated-sha256`).

---

## Verified Empirical Results (Zero Test Files Written)

| Target | Probed | Result |
|---|---|---|
| Clean valid `BW.30` patches (C11 + Rust incl. `impl KvCache`) | `11 / 11` | **0 / 11 (0.0%) false positives** (`36 / 36` normal episodes probeable) |
| Broken `BW.30` patches passing `smoke_gate` (all 3 models) | `16` | **11 / 16 (68.8%) caught** with zero tests (`1.56s` median C) |
| Broken `BW.30` patches passing `smoke_gate` (`Qwen2.5-Coder 14B`) | `5` | **4 / 5 (80.0%) caught** with zero tests |
| Untouched upstream `DaveGamble/cJSON`, `lz4/lz4`, `cesanta/mjson`, `tidwall/match.c` | `14 fns` | **CLEAN (0 false positives)** across **255,615 mutations** inside Seatbelt (`cJSON` 135k muts in `2.15 s`) |
| Upstream open-source C catches (zero tests written) | `15 fns` | **2 net-new upstream PRs filed** ([cesanta/frozen#90](https://github.com/cesanta/frozen/pull/90) UB in `hexdec`/`json_unescape`, [clibs/wildcardcmp#3](https://github.com/clibs/wildcardcmp/pull/3) `SIGSEGV` NULL deref on `("a", "")`, both fixes verified `CLEAN` across 20k dual-compiler muts), plus 3 independently rediscovered open issues (`parson#238`, `tiny-regex-c#101` shrunk 370 → 2 calls via `ddmin`, `munit#30`) |

**Honest scope boundary:** Zero-test probes catch UB, sanitizer faults, panics, crashes, and `-O0`/`-O2`/`-O3` splits without tests, and `bdiff` surfaces semantic output changes for review; purely legal logic errors (e.g., unsigned wraparound or wrong business math) still require host-owned tests (`verso check`).

---

## Where Collaborators Can Plug In

1. **Linux `bubblewrap` & CI / GitHub Action parity:** Harden Linux CI runners and wire `--sarif` into GitHub Code Scanning workflows.
2. **Richer polyglot synthesis:** Deeper C struct/pointer graph synthesis, Go/TypeScript probe backends, and multi-method Rust state-machine scheduling.
3. **Real agent-loop evaluation:** Benchmark `verso run --probe` in front of frontier coding agents across real multi-file repositories and measure overhead vs prevented regressions.
4. **Formalizing receipts & policy specs:** Standardize the signed verification receipt schema for auditable agent-authored PRs.

---

## Short Copy-Paste DM / Intro Text

> Hey — I've been building **Verso**, a zero-dependency Rust verification gate and coverage-guided differential prober for coding-agent patches (C11, C++17, Rust, Python, Zig). The idea came out of 25 empirical studies showing that smoke tests and LLM code reviewers routinely miss compiler-elided UB (`-O0` vs `-O2` splits), sanitizer bugs, and policy violations. `verso` runs untrusted patches inside OS deny-default sandboxes (macOS Seatbelt / Linux bwrap), synthesizes coverage-guided tests from source literals with zero test files, supports dual-compiler C/C++ diffing (`clang` + `zig cc`) and Zig `ReleaseSafe` vs `ReleaseFast` checks, auto-minimizes stateful multi-call crashes via `ddmin` into compiling reproducers, diffs base vs candidate behavior (`bdiff`), and emits SARIF 2.1.0 + SHA-256 receipts (plus static Linux musl cross-builds via `zig cc`). Zero false positives on `cJSON` and `match.c`, caught 80% of smoke-escaping `14B` coding-agent bugs without test files, and independently surfaced two real memory-safety bugs in widely used open-source C libraries. Looking to jam with people interested in agent verification, differential testing, or sandboxed CI — happy to send the repo / run a live demo if you're interested.
