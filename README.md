# `verso` v0.8.3 — Host-Owned Verification Gate, 5-Language Zero-Test Synthesis & Allowlist Agent Cage

`verso` is a **zero-dependency** Rust binary (`std`-only, `~1.6 MB` macOS arm64 / static Linux `x86_64` & `aarch64` musl) built by **Symbolon Labs** out of 25 empirical studies (`BW.06`–`BW.30`) on coding-agent patch verification.

Instead of asking a language model whether its own patch is safe, `verso` separates patch proposal from repository authority and confines untrusted agents, build steps (`build.rs` / proc-macros / build commands), and test/probe executions inside OS-enforced deny-default sandboxes (**macOS Seatbelt `(deny default)`** / **Linux `bubblewrap`**).

## Capabilities

- **5-language zero-test probe synthesis (`verso probe`):**
  - **C11 & C++17 (`--cc auto|clang|zig|dual`):** Mines integer constants (`±1`), hex magic values, and string literals from target files and local headers (`literals.rs`); instruments target code with Clang/Clang++ or `zig cc`/`zig c++` `-fsanitize-coverage=trace-pc-guard` under `UBSan+ASan` inside the OS sandbox; runs a **zero-syscall 256-slot crash-ring-buffer evolutionary fuzzer** (`20,000` mutations/function, `>60,000` execs/s on `cJSON` including compiles); replays discovered branch paths and traps in parallel across `-O0`, `-O2`, `-O3`, and (in `--cc dual`) cross-compiler `zig_O2` (LLVM 22 vs Apple Clang 21). Supports `SingleCStr`, `MutCStr`, `DualCStr`, `SingleBufLen`, `MutBufLen`, `BufLenScalar`, `DualBufLen`, `DualBufTwoLens`, `DstCapSrcLen`, `SrcLenDstCap`, `PureScalar`, and API export macros.
  - **Zig (`.zig` / `--zig`):** Mines Zig source literals, parses `pub fn` / `export fn` signatures (ints, floats, bools, slices, optionals, error unions), and compiles BOTH `-OReleaseSafe` and `-OReleaseFast` (`-fsingle-threaded -fstrip`, parallel) inside Seatbelt/bwrap to catch overflow/OOB/null traps, non-finite floats, and silent `ReleaseSafe`-vs-`ReleaseFast` UB divergence.
  - **Rust (`--rust`):** Probes top-level `pub fn`s (scalars, slices, `&str` UTF-8 char-boundary fuzzing, 2-slice ops) and stateful `impl Struct` lifecycles (`new(...)` + `&self`/`&mut self`) on library (`src/lib.rs`) and binary (`src/main.rs`) crates across `debug`, `--release`, and `-C overflow-checks=on` inside Seatbelt/bwrap.
  - **Python (`.py` / `--python`):** Runs AST-parsed, `sys.settrace` line-coverage-guided fuzzing **directly inside macOS Seatbelt `(deny default)`** (zero host reads, zero writes, zero network) to catch unhandled exceptions and `NaN`/`Inf` blowups.
- **Automated stateful `ddmin` reproducer minimizer (`--repro <out.c>`):** Verifies every C/C++ finding inside the OS sandbox; when a bug depends on prior static/global state (1-call exits `0`), delta-minimizes the Stage A call trace (recovered cleanly via async-signal-safe crash-ring dumps) down to a compiling minimal multi-call `repro.c` (e.g. 370 calls → 2 calls).
- **Polyglot semantic behavioral regression diff (`verso bdiff`):** Compares base (`HEAD` or `--old`) vs candidate (`--git`, `--staged`, `--overlay`, `--patch`, or `--new`) in parallel across C, C++, Rust, Python, and Zig, reporting concrete `input : base_out -> candidate_out` shifts and `NEW_FAULT` / `FIXED_FAULT` deltas.
- **Hardened allowlist OS agent cage, compile-time sandboxing, fail-closed multi-language probing, transactional rollback & HMAC-SHA256 receipts (`v0.8.3`):**
  - **Allowlist OS-enforced agent sandbox (`verso run`):** Executes coding agents inside macOS Seatbelt `(deny default)` or a Linux `bubblewrap` **strict allowlist mount + PID/IPC/UTS namespace (`--unshare-all`)**: only OS runtime libs, minimal safe `/etc` entries (no `/etc/passwd`, `/etc/shadow`, `/Library/Keychains`, or host `/proc/*/environ`), safe toolchain subdirs (`.rustup`, `.cargo/{bin,registry,git,config*}` — **never** `credentials` / `credentials.toml`), explicit `--agent-read <dir>` paths, and the ephemeral workspace are visible; `$HOME`, sibling repos, host `/tmp`, and the live repo do not exist in the cage. Inherited host environment variables are scrubbed (`env_clear()` + safe toolchain baseline; pass individual API keys explicitly via `--agent-env <VAR>`), process groups are reaped cleanly on exit/timeout, stdout/stderr capture is bounded, and outbound network is denied by default (`--agent-net` for API-backed agents; `--unsandboxed-agent` for explicit workspace-copy-only opt-in).
  - **Compile-time sandboxing (`verso check`, `verso probe`, `verso repro`):** Runs `cargo test --no-run`, `build_cmd`, `clang`/`zig cc`, `zig build-exe`, and `patch` inside the allowlist OS workspace sandbox (no network, scrubbed env, isolated per-run cache dirs), mitigating malicious `build.rs` scripts, proc-macros, `#include` host reads, and Zig `@embedFile` exfiltration (`"build_sandboxed": true` in receipts).
  - **Fail-closed CLI, scope-before-probe, header-aware multi-language probing & probe-only manifests (`verso run --probe`):** Rejects unknown/misspelled CLI flags fail-closed; enforces scope, symlink, and whitespace/newline-evasion-resistant `forbidden_patterns` before compiling untrusted edits; probes **all** modified languages (including C/C++ header-only `.h`/`.hpp` edits via dependent translation units) with explicit `PASS` / `FAULT` / `ERROR` / `UNSUPPORTED` statuses, UBSan crash-ring dumps (`abort_on_error=1`), input-aligned `bdiff`, C/Rust/Python/Zig `NaN`/`Inf` checks, Rust 0-arg `new()` + `cargo_release_overflow` diffing, and empty `"profiles": []` manifests.
  - **Transactional multi-file apply with TOCTOU checks & rollback (`--apply`):** 3-phase journaled commit verifying `base_sha256` & non-symlink targets before commit, preserving executable (`+x`) file modes, with ordered reverse rollback on any mid-patch failure.
  - **Authenticated receipts (`--sign-key <path>` / `VERSO_SIGN_KEY`):** Zero-dependency RFC 2104 **HMAC-SHA256** signing and constant-time verification (`verso verify-receipt --sign-key`) rejecting forged receipts even if `receipt_sha256` is recomputed. Unsigned receipts are explicitly labeled `"scheme": "unauthenticated-sha256"`.
  - **Git hooks, hardened 6-tool MCP server, SARIF 2.1.0 (with rule metadata) & offline HTML dashboards:** Enforces host-owned `verso.json` policies (using `git read-tree` + `checkout-index` immune to `.gitattributes` `export-ignore`), exports **SARIF 2.1.0** (`--sarif`) and offline **HTML** reports (`--html`) across all probed languages, and serves 6 locked JSON-RPC 2.0 stdio tools (`verso mcp`) with bounded `Content-Length` framing.
- **Hermetic static Linux cross-builds (`scripts/cross_linux.sh`):** Uses `zig cc` as a drop-in musl cross-linker to produce stripped, statically linked Linux `x86_64` and `aarch64` ELF binaries from macOS with zero Docker.

## Empirical Zero-Test Results (Zero Test Files Written)

### 1. Untouched upstream GitHub C libraries
Pointed `verso probe --files <file.c> --repro repro.c --sarif out.sarif` directly at untouched production C repositories with **zero wrapper code and zero hand-written tests**:

| Upstream repository | Stars | Entrypoints | Coverage & evolution | Zero-test result | Time |
|---|---:|---:|---|---|---:|
| `DaveGamble/cJSON` | 13.1k | 8 | 164 / 1,144 edges · 135,615 muts | **CLEAN (0 false positives)** | 2.15 s |
| `lz4/lz4` (`lib/lz4.c`) | 13.0k | 4 | 80,000 muts | **CLEAN (0 false positives)** | 6.81 s |
| `cesanta/mjson` | 474 | 1 | 23 / 1,036 edges · 20,000 muts | **CLEAN (0 false positives)** | 1.57 s |
| `tidwall/match.c` | 26 | 1 | 19 / 32 edges · 20,000 muts | **CLEAN (0 false positives)** | 0.84 s |
| **`cesanta/frozen`** | 774 | 1 (`json_unescape`) | Evolved `\u00\x0a\x0d...` via 20k ring fuzzer | **Net-new upstream UB bug found & PR filed:** [cesanta/frozen#90](https://github.com/cesanta/frozen/pull/90) (missing hex validation + signed negative left-shift UB in `hexdec` + `NULL` ptr arithmetic; fix verified `CLEAN` across 20k dual-compiler muts & 282 ASan+UBSan unit tests) | 2.09 s |
| **`clibs/wildcardcmp`** | 21 | 1 (`wildcardcmp`) | Synthesized `("a", "")` in 1.45 s | **Net-new upstream `SIGSEGV` found & PR filed:** [clibs/wildcardcmp#3](https://github.com/clibs/wildcardcmp/pull/3) (unguarded NULL pointer dereference at `wildcardcmp.c:18` + trailing-wildcard false match; fix verified `CLEAN` across 20k dual-compiler muts & ASan+UBSan) | 1.45 s |
| `kgabis/parson` | 6.7k | 10 | 157 / 1,844 edges · 12,000 muts | **Independently rediscovered open bug** (`parson#238`, unguarded `NULL` SEGV in `json_parse_string_with_comments`, verified 1-call `repro.c`) | 4.46 s |
| `kokke/tiny-regex-c` | 1.4k | 1 (`re_match`) | Coverage-evolved stateful trap | **Independently rediscovered open bug** (`tiny-regex-c#101`, ASan `global-buffer-overflow` in `matchcharclass`, auto-shrunk via `ddmin` **370 → 2 calls** into compiling `repro.c`) | 8.65 s |
| `nemequ/munit` | 751 | 2 | Boundary grid (`0, 0`) | **Independently rediscovered open bug** (`munit#30`, divide-by-zero in `munit_rand_state_at_most`) | 2.26 s |

### 2. Real `BW.30` coding-agent patches (`Qwen2.5-Coder 14B`, `Qwen3 8B`, `Phi-4 Mini`)
- **36 / 36 (100%)** normal `BW.30` episodes probeable (including stateful Rust `impl KvCache`).
- **0 / 11 (0.0%) false positives** on valid C11 & Rust patches; **11 / 16 (68.8%)** smoke-escaping broken patches caught with zero test files (**4 / 5 = 80.0%** on `Qwen2.5-Coder 14B`).
- Honest scope boundary: legal-C unsigned wraparound (`C06`) and cryptographic XOR logic errors (`C08`) still require host-owned tests (`verso check`) or behavioral diff review (`verso bdiff`).

## Quick Start

```sh
# 1-command SHA-256-verified install (macOS arm64, Linux x86_64/aarch64 static musl)
curl -fsSL https://symbolonlabs.com/verso/install.sh | sh

# Or build from source (zero external Rust dependencies)
cargo build --release
verso selftest
verso demo

# C / C++17 coverage-guided probe (auto, clang, zig cc, or dual compiler diff) + ddmin repro + SARIF/HTML
verso probe --cc dual --files src/parser.c -I src --repro repro.c --sarif out.sarif --html report.html

# Zig (ReleaseSafe vs ReleaseFast), Rust (pub fn + impl Struct), & Python in Seatbelt/bwrap
verso probe --files src/math.zig --sarif zig.sarif --html zig.html
verso probe --repo ./my-crate --rust --files src/kv_cache.rs src/ops.rs
verso probe --files src/calc.py --sarif py.sarif --html py.html

# Parallel behavioral regression diff across C, C++, Rust, Python, or Zig
verso bdiff --repo ./myrepo --git --html bdiff.html
verso bdiff --old v1.zig --new v2.zig

# Cage ANY coding agent inside allowlist OS sandbox (no-net default; add --agent-net --agent-env API_KEY for API agents)
# Fails closed on multi-language probe faults/errors, signs receipt with HMAC-SHA256, transactional apply
verso run --repo ./myrepo --manifest ./myrepo/verso.json \
  --probe --probe-strict --sign-key ./verso.key --receipt receipt.json --apply -- <agent-cmd>

# Independently verify canonical SHA-256 seal + HMAC-SHA256 authentication + live repo state
verso verify-receipt receipt.json --manifest ./myrepo/verso.json --repo ./myrepo --sign-key ./verso.key

# Locked 6-tool MCP stdio server for coding agents (with optional HMAC signing key)
verso mcp --repo ./myrepo --manifest ./myrepo/verso.json --allow-apply --sign-key ./verso.key --receipt-dir ./myrepo/.verso-receipts

# Cross-compile static Linux x86_64 & aarch64 musl binaries from macOS via zig cc
./scripts/cross_linux.sh all
```

## GitHub Action (SARIF 2.1.0 → Code Scanning)

```yaml
- uses: symbolon-labs/verso@v0.8.3
  with:
    mode: probe
    files: src/parser.c
    include-dirs: src include
    sarif-file: verso.sarif
    upload-sarif: "true"
```

## Research & Full Evidence

See the full 25-study program write-up (`BW.06`–`BW.30`) at [symbolonlabs.com/verso](https://symbolonlabs.com/verso) (or [voidwest.dev](https://voidwest.dev)).

MIT License · Symbolon Labs
