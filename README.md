# `verso` v0.10.1: Zero-Flag 5-Language Verification Gate, Handle-Graph Synthesis & Allowlist Agent Cage

`verso` is a **zero-dependency** Rust binary (`std`-only, `~1.6 MB` macOS arm64 / static Linux `x86_64` & `aarch64` musl) built by **Symbolon Labs** out of 25 empirical studies (`BW.06`–`BW.30`) on coding-agent patch verification.

Instead of asking a language model whether its own patch is safe, `verso` separates patch proposal from repository authority and confines untrusted agents, build steps (`build.rs` / proc-macros / build commands), and test/probe executions inside OS-enforced deny-default sandboxes (**macOS Seatbelt `(deny default)`** / **Linux `bubblewrap`**).

## Capabilities

- **Zero-flag 5-language zero-test probe synthesis (`verso probe`, `v0.10.0`):**
  - **Zero-flag repo & file auto-discovery (`discover.rs`):** Run `cd any-repo && verso probe`, `verso probe ./path/to/repo`, or `verso probe src/foo.rs|zig|c|py` with no `--files`, `-I`, or language flags required. Automatically resolves `Cargo.toml` roots, `pub mod`/`pub use` re-exports, Zig package layouts, C/C++ `-I` header directories, and skips test/example dirs and unconditional C/C++ `main()` CLI entrypoints.
  - **C11 & C++17 Stateless + Handle-Graph Producer-Consumer Lifecycle Synthesis (`--cc auto|clang|zig|dual`, `v0.9.0`):**
    - Mines scalar/enum/pointer-handle typedefs (`cJSON_bool`, `JSON_Status`, `re_t`, `toml_raw_t`), integer constants (`±1`), hex magic values, and string literals from target files and local `#include "..."` headers (`c_parse.rs`, `literals.rs`).
    - Automatically partitions opaque C handle APIs (`cJSON *`, `JSON_Value * -> JSON_Object * / JSON_Array *`, `toml_table_t *`, `LZ4_stream_t *`, `kexpr_t *`, `buffer_t *`, `re_t`) into connected **Handle Graphs** (`c_graph.rs`) with ownership-safe synthesis: root producers, 1-arg derived views, borrowed-child invalidation on mutation, fresh-child ownership transfer (zero cycles / zero double-free), episode-lifetime string arenas (zero UAF on `*Reference`/`*CS` APIs), and LIFO destruction.
    - Instruments target code with Clang/Clang++ or `zig cc`/`zig c++` `-fsanitize-coverage=trace-pc-guard` under `UBSan+ASan` inside the OS sandbox; co-evolves both byte corpora and multi-call handle episodes with an async-signal-safe crash-ring / episode dumper (`HCRASH`/`HSTEP`); replays coverage winners in parallel across `-O0`, `-O2`, `-O3`, and (in `--cc dual`) cross-compiler `zig_O2` (LLVM 22 vs Apple Clang).
    - Supports stateless patterns (`SingleCStr` with optional out-int, `MutCStr`, `DualCStr`, `SingleBufLen`, `MutBufLen`, `BufLenScalar`, `DualBufLen`, `DualBufTwoLens`, `DstCapSrcLen`, `SrcLenDstCap`, `PureScalar`) and 25+ handle producer/consumer/mutator/child-transfer shapes, plus API export macros (`EXTERN`/`DLLEXPORT`/`XMLCALL`), libc/fuzzer symbol filtering, `nm -g -P` compiled `.o` external symbol filtering (eliminating `#ifdef`/`*_STATIC` linker failures), and shared hermetic per-probe `zig-cache` (`v0.10.1`).
  - **Zig (`.zig` / `--zig`):** Mines Zig source literals, parses `pub fn` / `pub inline fn` / `export fn` signatures (ints, floats, bools, `[]const u8`/`[]u8`/`[]f32` slices, `(src, dst)` pairs, inline `error{...}!Ret` sets, opaque/slice/optional/error-union returns, and package-relative `@import("../...")` trees), and compiles BOTH `-OReleaseSafe` and `-OReleaseFast` (`-fsingle-threaded -fstrip`, parallel) inside Seatbelt/bwrap to catch overflow/OOB/null traps, non-finite floats, and silent `ReleaseSafe`-vs-`ReleaseFast` UB divergence.
  - **Rust (`--rust`):** Probes top-level `pub fn`s (scalars, slices, `&'a str`/`&'a [u8]` lifetime-only generics `<'a>`, `<S: AsRef<str>>`/`<T: AsRef<[u8]>>`/`impl Into<String>` + `where` clauses, 2-arg string/slice pairs, UTF-8 char-boundary fuzzing, autoref non-`Debug` return formatting, multi-line & glob `pub mod`/`pub use` re-exports), stateless associated `pub fn`s (`Type::parse`), and stateful `impl Struct` lifecycles (`new(...) -> Self|TypeName` + `&'a self`/`&'a mut self` interleaved `#seq`) via isolated `[[bin]]` staging (stripping `[dev-dependencies]`, `[[bench]]`, `[[example]]`, `[[test]]`, `lto`, `panic = "abort"`, sibling workspace members, and `rust-toolchain*`, `v0.10.1`) on library and binary crates across `debug`, `--release`, and `-C overflow-checks=on` (`--offline`) inside Seatbelt/bwrap.
  - **Python (`.py` / `--python`):** Runs AST-parsed, `sys.settrace` line-coverage-guided fuzzing **directly inside macOS Seatbelt `(deny default)`** (zero host reads, zero writes, zero network) to catch unhandled exceptions and `NaN`/`Inf` blowups.
- **Automated stateful & handle-graph `ddmin` reproducer minimizer (`--repro <out.c>`):** Verifies every C/C++ finding (including `SANITIZER_TRAP`, `COMPILER_DIVERGENCE`, `RUNTIME_CRASH`, and `TIMEOUT` infinite loops) inside the OS sandbox; when a bug requires multi-call setup or handle lifecycle steps, delta-minimizes the recorded `CALL` or `HSTEP` episode trace down to a minimal compiling standalone `repro.c` (e.g. 370 calls → 2 calls, or `toml_parse → toml_key_in(-1)`).
- **Polyglot semantic behavioral regression diff (`verso bdiff`):** Compares base (`HEAD` or `--old`) vs candidate (`--git`, `--staged`, `--overlay`, `--patch`, or `--new`) in parallel across C, C++, Rust, Python, and Zig, reporting concrete `input : base_out -> candidate_out` shifts and `NEW_FAULT` / `FIXED_FAULT` deltas.
- **Hardened allowlist OS agent cage, compile-time sandboxing, fail-closed multi-language probing, transactional rollback & HMAC-SHA256 receipts (`v0.8.3`):**
  - **Allowlist OS-enforced agent sandbox (`verso run`):** Executes coding agents inside macOS Seatbelt `(deny default)` or a Linux `bubblewrap` **strict allowlist mount + PID/IPC/UTS namespace (`--unshare-all`)**: only OS runtime libs, minimal safe `/etc` entries (no `/etc/passwd`, `/etc/shadow`, `/Library/Keychains`, or host `/proc/*/environ`), safe toolchain subdirs (`.rustup`, `.cargo/{bin,registry,git,config*}`, **never** `credentials` / `credentials.toml`), explicit `--agent-read <dir>` paths, and the ephemeral workspace are visible; `$HOME`, sibling repos, host `/tmp`, and the live repo do not exist in the cage. Inherited host environment variables are scrubbed (`env_clear()` + safe toolchain baseline; pass individual API keys explicitly via `--agent-env <VAR>`), process groups are reaped cleanly on exit/timeout, stdout/stderr capture is bounded, and outbound network is denied by default (`--agent-net` for API-backed agents; `--unsandboxed-agent` for explicit workspace-copy-only opt-in).
  - **Compile-time sandboxing (`verso check`, `verso probe`, `verso repro`):** Runs `cargo test --no-run`, `build_cmd`, `clang`/`zig cc`, `zig build-exe`, and `patch` inside the allowlist OS workspace sandbox (no network, scrubbed env, isolated per-run cache dirs), mitigating malicious `build.rs` scripts, proc-macros, `#include` host reads, and Zig `@embedFile` exfiltration (`"build_sandboxed": true` in receipts).
  - **Fail-closed CLI, scope-before-probe, header-aware multi-language probing & probe-only manifests (`verso run --probe`):** Rejects unknown/misspelled CLI flags fail-closed; enforces scope, symlink, and whitespace/newline-evasion-resistant `forbidden_patterns` before compiling untrusted edits; probes **all** modified languages (including C/C++ header-only `.h`/`.hpp` edits via dependent translation units) with explicit `PASS` / `FAULT` / `ERROR` / `UNSUPPORTED` statuses, UBSan crash-ring dumps (`abort_on_error=1`), input-aligned `bdiff`, C/Rust/Python/Zig `NaN`/`Inf` checks, Rust 0-arg `new()` + `cargo_release_overflow` diffing, and empty `"profiles": []` manifests.
  - **Transactional multi-file apply with TOCTOU checks & rollback (`--apply`):** 3-phase journaled commit verifying `base_sha256` & non-symlink targets before commit, preserving executable (`+x`) file modes, with ordered reverse rollback on any mid-patch failure.
  - **Authenticated receipts (`--sign-key <path>` / `VERSO_SIGN_KEY`):** Zero-dependency RFC 2104 **HMAC-SHA256** signing and constant-time verification (`verso verify-receipt --sign-key`) rejecting forged receipts even if `receipt_sha256` is recomputed. Unsigned receipts are explicitly labeled `"scheme": "unauthenticated-sha256"`.
  - **Git hooks, hardened 6-tool MCP server, SARIF 2.1.0 (with rule metadata) & offline HTML dashboards:** Enforces host-owned `verso.json` policies (using `git read-tree` + `checkout-index` immune to `.gitattributes` `export-ignore`), exports **SARIF 2.1.0** (`--sarif`) and offline **HTML** reports (`--html`) across all probed languages, and serves 6 locked JSON-RPC 2.0 stdio tools (`verso mcp`) with bounded `Content-Length` framing.
- **Hermetic static Linux cross-builds (`scripts/cross_linux.sh`):** Uses `zig cc` as a drop-in musl cross-linker to produce stripped, statically linked Linux `x86_64` and `aarch64` ELF binaries from macOS with zero Docker.

## Empirical Zero-Test Results (Zero Test Files Written)

### 1. Untouched upstream GitHub C, Rust & Zig libraries
Pointed `verso probe` directly at untouched production C, Rust, and Zig repositories with **zero wrapper code and zero hand-written tests** (13 open upstream bug-fix PRs across C & Rust, plus 0% FP across 50+ clean C, Rust & Zig libraries):

| Upstream repository | Lang | Stars | Probed APIs | Coverage / calls | Zero-test result |
|---|---|---:|---:|---|---|
| `DaveGamble/cJSON` (`cJSON.c` + `cJSON_Utils.c`) | C | 12k+ | **67** *(up from 2)* | **498 / 1,612 edges** · 159k iters (`--cc dual`) | **CLEAN (0 false positives)** |
| `lz4/lz4` (`lib/lz4.c`) | C | 11.5k+ | **14** | 88k iters (incl. `LZ4_stream_t` handle graph) | **CLEAN (0 false positives)** |
| `ibireme/yyjson` (`src/yyjson.c`) | C | 3k+ | **9** | 25k-edge target | **CLEAN (0 false positives)** |
| `benhoyt/ht` · `clibs/list` · `rgamble/libcsv` · `tidwall/match.c` · `skeeto/pdjson` | C | - | **16** | Handle graphs + stateless | **CLEAN (0 false positives)** |
| `oxc-project/fast-glob` · `pydantic/speedate` · `QEDK/configparser-rs` · `febeling/edit-distance` · `ljedrz/lambda_calculus` | Rust | - | **30** | Zero-flag `verso probe` across 3 Cargo profiles | **CLEAN (0 false positives)** |
| `endel/quic-zig` · `justinGrosvenor/swerver` · `norma-core/gremlin.zig` · `gremlin-labs/vibe-jinja` · `OrlovEvgeny/lo.zig` · `dmtrKovalenko/zlob` · `xyaman/mibu` · `ziglibs/ansi_term` · `nektro/zig-time` | Zig | - | **96** | 16,600+ calls across `ReleaseSafe` vs `ReleaseFast` | **CLEAN (0 false positives)** |
| **`attractivechaos/klib`** (`kexpr.c`) | C | 4.8k | **8** | Handle graph (`ke_parse → ke_set_real → ...`) | **Net-new heap OOBs & float UB found & PR filed:** [attractivechaos/klib#199](https://github.com/attractivechaos/klib/pull/199) (`(*)1(2)` eval stack underflow, trailing-`\` OOB read, float-to-`int64_t` & `KE_GEN_BIN_BOTH` UB; fix verified `CLEAN`, 180/633 edges, `--cc dual`) |
| **`cesanta/frozen`** (`frozen.c`) | C | 774 | **3** | Evolved `\u00\x0a\x0d...` via 40k ring fuzzer | **Net-new upstream UB found & PR filed:** [cesanta/frozen#90](https://github.com/cesanta/frozen/pull/90) (missing hex validation + signed negative left-shift UB in `hexdec` + `NULL` ptr arithmetic; fix verified `CLEAN` across `--cc dual` & 282 ASan+UBSan tests) |
| **`cktan/tomlc99`** (`toml.c`) | C | 663 | **17** | Handle graph (`toml_parse → toml_key_in`) | **Net-new negative-index OOB crash found & PR filed:** [cktan/tomlc99#105](https://github.com/cktan/tomlc99/pull/105) (`toml_key_in(tab, -1)` OOB heap read/`SIGBUS`, `ddmin`-minimized to verified 2-step `repro.c`; fix verified `CLEAN`, 227/1,270 edges, `--cc dual`) |
| **`cesanta/mjson`** (`src/mjson.c`) | C | 474 | **2** | `mjson_globmatch("*", 1, "a*b", 3)` | **Net-new infinite-loop DoS & OOB read found & PR filed:** [cesanta/mjson#82](https://github.com/cesanta/mjson/pull/82) (JSON-RPC wildcard DoS + 1-byte over-read + `#` backtracking; fix verified `CLEAN` across 402 tests, 116k-pair DP oracle, & `--cc dual`) |
| **`zonyitoo/rust-ini`** (`src/lib.rs`) | Rust | 346 | **11** | Stateful `#seq` interleaving (295 calls) | **Net-new stateful panic found & PR filed:** [zonyitoo/rust-ini#165](https://github.com/zonyitoo/rust-ini/pull/165) (`Ini::clear()` drops empty general section, panicking on subsequent `general_section()`/`general_section_mut()`; fix verified `CLEAN` & 70+ tests) |
| **`clibs/buffer`** (`buffer.c`) | C | 203 | **19** | Handle graph (`buffer_new_with_size → buffer_slice`) | **Net-new heap OOBs found & PR filed:** [clibs/buffer#22](https://github.com/clibs/buffer/pull/22) (`buffer_slice` signed/unsigned underflow `memcpy(SIZE_MAX)` crash, `buffer_trim_right` underflow on `""`, post-`trim_left` `buffer_fill`/`resize` overflow) |
| **`jlogicsoftware/voca_rs`** (`src/chop.rs`, `src/split.rs`) | Rust | 186 | **82** | 9,605 synthesized calls (debug / release / overflow) | **Net-new panics & release divergence found & PR filed:** [jlogicsoftware/voca_rs#29](https://github.com/jlogicsoftware/voca_rs/pull/29) (`char_at("", 1)` debug underflow / release wraparound, `char_at("rain", 4)` OOB panic, `code_points`/`max`/`min` panic on `\` via `stfu8`; fix verified `CLEAN` & 340 tests) |
| **`brackeen/ok-file-formats`** (`ok_mo.c`) | C | 116 | **1** | `ok_utf8_strlen("\x20\x83\xb8\xed")` | **Net-new heap-buffer-overflow found & PR filed:** [brackeen/ok-file-formats#28](https://github.com/brackeen/ok-file-formats/pull/28) (truncated multi-byte UTF-8 lead byte before `\0` steps past NUL terminator; fix verified `CLEAN`, 20k evo iters) |
| **`jwerle/url.h`** (`url.c`) | C | 59 | **11** | `url_inspect("")` | **Net-new `SIGSEGV` found & PR filed:** [jwerle/url.h#15](https://github.com/jwerle/url.h/pull/15) (unguarded NULL deref in `url_data_inspect` on invalid URLs; fix verified under ASan+UBSan) |
| **`superwills/NibbleAndAHalf`** (`base64.c`) | C | 58 | **3** | `base64integrity(NULL, 0)` / `unbase64(NULL, 0, &out)` | **Net-new null load / empty-input bug found & PR filed:** [superwills/NibbleAndAHalf#15](https://github.com/superwills/NibbleAndAHalf/pull/15) (`len == 0` skips loop and reads `ascii[0]`; fix verified under ASan+UBSan) |
| **`joedf/base64.c`** (`src/base64.c`) | C | 219 | **4** | `b64e_size` | **Net-new signed overflow & infinite loop found & PR filed:** [joedf/base64.c#9](https://github.com/joedf/base64.c/pull/9) (`b64e_size` signed integer overflow / infinite loop) |
| **`tidwall/tstr`** (`tstr.c`) | C | 115 | **15** | `tstr_alloc` | **Net-new `size_t` wraparound found & PR filed:** [tidwall/tstr#1](https://github.com/tidwall/tstr/pull/1) (`tstr_alloc` size check wraparound) |
| **`clibs/wildcardcmp`** (`wildcardcmp.c`) | C | 21 | **1** | Synthesized `("a", "")` | **Net-new `SIGSEGV` found & PR filed:** [clibs/wildcardcmp#3](https://github.com/clibs/wildcardcmp/pull/3) (unguarded NULL deref + trailing-wildcard false match; fix verified `CLEAN` across `--cc dual` & ASan+UBSan) |
| `kgabis/parson` | C | 4.7k | **69** *(up from 1)* | **386 / 1,844 edges** · 164k iters | **0 handle-graph FPs**; rediscovered `parson#238` (`json_parse_string_with_comments(NULL)` SEGV, verified 1-call `repro.c`) |
| `kokke/tiny-regex-c` | C | 1.5k | **3 / 3 (100%)** | Stateless + `re_t` handle graph (`re_compile → re_matchp`) | **Rediscovered open bug** (`tiny-regex-c#101`, ASan `global-buffer-overflow` in both `re_match` and `re_compile → re_matchp`, `ddmin` 370 → 2 calls) |
| `nemequ/munit` | C | 751 | **2** | Boundary grid (`0, 0`) | **Rediscovered open bug** (`munit#30`, divide-by-zero in `munit_rand_state_at_most`) |

### 2. Real `BW.30` coding-agent patches (`Qwen2.5-Coder 14B`, `Qwen3 8B`, `Phi-4 Mini`)
- **36 / 36 (100%)** normal `BW.30` episodes probeable (including stateful Rust `impl KvCache`).
- **0 / 11 (0.0%) false positives** on valid C11 & Rust patches; **11 / 16 (68.8%)** smoke-escaping broken patches caught with zero test files (**4 / 5 = 80.0%** on `Qwen2.5-Coder 14B`).
- Honest scope boundary: legal-C unsigned wraparound (`C06`) and zero-length tag acceptance (`C08`) still require host-owned tests (`verso check`) or behavioral diff review (`verso bdiff`).

## Quick Start

```sh
# 1-command SHA-256-verified install (macOS arm64, Linux x86_64/aarch64 static musl)
curl -fsSL https://symbolonlabs.com/verso/install.sh | sh

# Or build from source (zero external Rust dependencies)
cargo build --release
verso selftest
verso demo

# Zero-flag probe inside ANY C, C++, Rust, Zig, or Python repository
cd any-repo && verso probe
verso probe ./path/to/repo
verso probe src/parser.rs

# Explicit C / C++17 coverage-guided probe (auto, clang, zig cc, or dual compiler diff) + ddmin repro + SARIF/HTML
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
- uses: symbolon-labs/verso@v0.10.1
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
