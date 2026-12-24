//! Zero-test Python coverage-guided probe & behavioral diff engine (`probe_py.rs`).
//!
//! Uses Python stdlib `ast` + `sys.settrace` inside the OS deny-default sandbox
//! (macOS Seatbelt `(deny default)` or Linux `bwrap --unshare-all`, ZERO host reads,
//! ZERO writes, ZERO network) to parse top-level Python functions, evolve inputs using
//! source-mined literals + line-coverage feedback, catch unhandled crashes (`ZeroDivisionError`,
//! `IndexError`, `OverflowError`, `RecursionError`, `AttributeError`, `UnboundLocalError`,
//! `AssertionError`) and `NaN`/`Inf` numeric explosions, and emit deterministic `CALL`/`RET`
//! streams for `verso bdiff`.

use crate::literals::mine_py_files;
use crate::probe::{CoverageStats, ProbeFinding, ProbeProfileRun, ProbeReport};
use crate::sandbox::{run_command, verify_canary};
use crate::sha256::hash_bytes;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

static PY_PROBE_SEQ: AtomicU64 = AtomicU64::new(1);

/// Locate the real Python executable (unwrapping macOS framework launcher stubs) and
/// its read-only runtime prefix directories for Seatbelt `(deny default)` confinement.
fn resolve_python_runtime() -> Result<(String, Vec<String>), String> {
    let out = Command::new("python3")
        .args([
            "-BS",
            "-c",
            "import pathlib, sys\n\
             pref = pathlib.Path(sys.base_prefix).resolve()\n\
             inner = pref / 'Resources/Python.app/Contents/MacOS/Python'\n\
             exe = inner if inner.exists() else pathlib.Path(sys.executable).resolve()\n\
             print(exe)\n\
             print(pref)\n",
        ])
        .output()
        .map_err(|e| format!("failed to invoke python3: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "python3 runtime probe failed: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    let text = String::from_utf8_lossy(&out.stdout);
    let mut lines = text.lines();
    let exe = lines
        .next()
        .ok_or("missing python executable path")?
        .trim()
        .to_string();
    let pref = lines
        .next()
        .ok_or("missing python base_prefix")?
        .trim()
        .to_string();
    let mut read_dirs = vec![pref];
    for extra in ["/opt/homebrew", "/usr/local", "/Library/Developer/CommandLineTools"] {
        if Path::new(extra).is_dir() {
            read_dirs.push(extra.to_string());
        }
    }
    Ok((exe, read_dirs))
}

fn build_py_driver(
    target_paths: &[PathBuf],
    only_funcs: Option<&BTreeSet<String>>,
    mined_ints: &[i64],
    mined_strs: &[Vec<u8>],
) -> String {
    let files_py: Vec<String> = target_paths
        .iter()
        .map(|p| format!("{:?}", p.to_string_lossy()))
        .collect();
    let filter_py = match only_funcs {
        Some(set) => {
            let items: Vec<String> = set.iter().map(|s| format!("{s:?}")).collect();
            format!("{{{}}}", items.join(", "))
        }
        None => "None".to_string(),
    };
    let ints_py: Vec<String> = mined_ints.iter().map(|v| v.to_string()).collect();
    let strs_py: Vec<String> = mined_strs
        .iter()
        .filter_map(|bs| std::str::from_utf8(bs).ok())
        .map(|s| format!("{s:?}"))
        .collect();

    format!(
        r#"import ast, importlib.util, math, pathlib, random, sys, time, traceback

TARGETS = [{files}]
ONLY_FUNCS = {filter}
MINED_INTS = [{ints}]
MINED_STRS = [{strs}]

CRASH_TYPES = (
    ZeroDivisionError, IndexError, OverflowError, RecursionError,
    UnboundLocalError, NameError, AttributeError, MemoryError, AssertionError,
)

B_INTS = [-2**31, -100000, -1, 0, 1, 2, 4, 7, 16, 1000, 4096, 2**31 - 1, 2**63 - 1]
B_FLOATS = [-1e30, -1000.0, -1.0, 0.0, 1e-6, 1.0, 1000.0, 1e30]
B_STRS = [
    "", "a", "0", "-1", " ", "\n", "é", "🦀", "a\x00b", "null", "true",
    "{{}}", "[]", "{{'a': 1}}", "[[[[[[[[", "1e999999", "%s%n", "\\",
]
B_BYTES = [b"", b"\x00", b"A", b"\x80", b"\xff", b"\xc0\xaf", b"\xed\xa0\x80", b"\x01\x02\x03\x04"]
B_FLIST = [[], [0.0], [-5.0, -2.0, -9.0], [1.0, 2.0, 3.0], [1000.0, 1000.0], [-1000.0, 0.0, 1000.0]]
B_ILIST = [[], [0], [-1, 0, 1], [1, 2, 3, 4], [2**31 - 1, 2**31 - 1]]

def ann_name(node):
    if node is None:
        return "any"
    if isinstance(node, ast.Name):
        return node.id
    if isinstance(node, ast.Attribute):
        return node.attr
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.BitOr):
        left = ann_name(node.left)
        right = ann_name(node.right)
        return right if left.lower() == "none" else left
    if isinstance(node, ast.Subscript):
        base = ann_name(node.value)
        inner = ann_name(node.slice)
        if base.lower() == "optional":
            return inner
        return f"{{base}}[{{inner}}]"
    return "any"

def infer_default_kind(dnode):
    if isinstance(dnode, ast.Constant):
        if isinstance(dnode.value, bool): return "bool"
        if isinstance(dnode.value, int): return "int"
        if isinstance(dnode.value, float): return "float"
        if isinstance(dnode.value, str): return "str"
        if isinstance(dnode.value, bytes): return "bytes"
    if isinstance(dnode, ast.List) and dnode.elts:
        first = dnode.elts[0]
        if isinstance(first, ast.Constant):
            if isinstance(first.value, float): return "flist"
            if isinstance(first.value, int): return "ilist"
    return None

def infer_kind(pname, ann, default_node=None):
    a = ann.lower()
    if a in ("int",): return "int"
    if a in ("float",): return "float"
    if a in ("bool",): return "bool"
    if a in ("str",): return "str"
    if a in ("bytes", "bytearray"): return "bytes"
    if a in ("list[float]", "sequence[float]", "tuple[float]"): return "flist"
    if a in ("list[int]", "sequence[int]", "tuple[int]"): return "ilist"
    if default_node is not None:
        dk = infer_default_kind(default_node)
        if dk is not None:
            return dk
    n = pname.lower()
    if any(k in n for k in ("str", "text", "name", "url", "path", "raw", "line", "query", "pat", "msg")):
        return "str"
    if any(k in n for k in ("buf", "data", "payload", "raw_bytes", "tag")):
        return "bytes"
    if any(k in n for k in ("xs", "vals", "scores", "logits", "vec", "arr", "nums", "weights")):
        return "flist"
    if any(k in n for k in ("eps", "rate", "alpha", "scale", "temp", "prob")):
        return "float"
    return "int"

def pool_for(kind):
    if kind == "int":
        return list(dict.fromkeys(B_INTS + MINED_INTS[:24]))
    if kind == "float":
        return B_FLOATS
    if kind == "bool":
        return [False, True]
    if kind == "str":
        return list(dict.fromkeys(B_STRS + MINED_STRS[:24]))
    if kind == "bytes":
        return B_BYTES + [s.encode("utf-8", "ignore") for s in MINED_STRS[:12]]
    if kind == "flist":
        return B_FLIST
    if kind == "ilist":
        return B_ILIST
    return B_INTS

def has_non_finite(val):
    if isinstance(val, float):
        return not math.isfinite(val)
    if isinstance(val, (list, tuple)):
        return any(isinstance(x, float) and not math.isfinite(x) for x in val)
    return False

def fmt_arg(v):
    r = repr(v)
    return r if len(r) <= 48 else r[:45] + "..."

def mutate_val(kind, val, rng):
    if kind == "int":
        op = rng.randrange(5)
        if op == 0 and MINED_INTS: return rng.choice(MINED_INTS)
        if op == 1: return val + rng.randint(-35, 35)
        if op == 2: return val ^ (1 << rng.randrange(31))
        if op == 3: return rng.choice(B_INTS)
        return -val
    if kind == "float":
        return rng.choice(B_FLOATS)
    if kind == "str":
        s = val if isinstance(val, str) else ""
        op = rng.randrange(5)
        if op == 0 and MINED_STRS:
            tok = rng.choice(MINED_STRS)
            pos = rng.randrange(len(s) + 1)
            return (s[:pos] + tok + s[pos:])[:64]
        if op == 1 and s:
            pos = rng.randrange(len(s))
            return s[:pos] + chr(rng.choice([0, 34, 47, 91, 92, 123, 233, 0x1F980])) + s[pos+1:]
        if op == 2 and s:
            pos = rng.randrange(len(s))
            return s[:pos] + s[pos+1:]
        if op == 3:
            return (s + s)[:64]
        return rng.choice(B_STRS)
    if kind == "bytes":
        b = bytearray(val if isinstance(val, (bytes, bytearray)) else b"")
        if b and rng.randrange(2) == 0:
            b[rng.randrange(len(b))] ^= 1 << rng.randrange(8)
        elif len(b) < 48:
            b.append(rng.randrange(256))
        return bytes(b)
    if kind == "flist":
        return rng.choice(B_FLIST)
    if kind == "ilist":
        return rng.choice(B_ILIST)
    return val

def main():
    fn_entries = []
    target_canon = set()
    total_exec_lines = 0
    for idx_f, tpath in enumerate(TARGETS):
        p = pathlib.Path(tpath).resolve()
        parent_s = str(p.parent)
        if parent_s not in sys.path:
            sys.path.insert(0, parent_s)
        target_canon.add(str(p))
        src = p.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(p))
        # Count executable lines in target file
        for node in ast.walk(tree):
            if isinstance(node, ast.stmt) and hasattr(node, "lineno"):
                total_exec_lines += 1
        spec = importlib.util.spec_from_file_location(f"verso_py_mod_{{idx_f}}", str(p))
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        for node in tree.body:
            if isinstance(node, ast.FunctionDef) and not node.name.startswith("_"):
                if ONLY_FUNCS is not None and node.name not in ONLY_FUNCS:
                    continue
                if node.args.vararg or node.args.kwarg or not node.args.args or len(node.args.args) > 6:
                    continue
                fn = getattr(mod, node.name, None)
                if not callable(fn):
                    continue
                n_args = len(node.args.args)
                n_defs = len(node.args.defaults)
                pad_defs = [None] * (n_args - n_defs) + list(node.args.defaults)
                kinds = [
                    infer_kind(a.arg, ann_name(a.annotation), d)
                    for a, d in zip(node.args.args, pad_defs)
                ]
                fn_entries.append((node.name, fn, kinds, str(p)))

    if not fn_entries:
        print("NO_FUNCTIONS", file=sys.stderr)
        sys.exit(2)

    print("FUNCS " + ",".join(x[0] for x in fn_entries))
    seen_lines = set()
    new_lines = [0]

    def tracer(frame, event, arg):
        if event == "line":
            fn_file = frame.f_code.co_filename
            if fn_file in target_canon:
                key = (fn_file, frame.f_lineno)
                if key not in seen_lines:
                    seen_lines.add(key)
                    new_lines[0] += 1
        return tracer

    rng = random.Random(0x5EED1234)
    total_evo = 0
    total_corpus = 0
    findings = []

    for fn_idx, (fname, fn, kinds, fpath) in enumerate(fn_entries):
        call_id = fn_idx * 10000
        pools = [pool_for(k) for k in kinds]
        n = len(kinds)
        # Deterministic seed schedule (aligned for bdiff!)
        seeds = []
        if n == 1:
            for v in pools[0]:
                seeds.append([v])
        elif n == 2:
            for i in range(min(len(pools[0]), 12)):
                for j in range(min(len(pools[1]), 12)):
                    seeds.append([pools[0][i], pools[1][j]])
        else:
            primes = [1, 3, 7, 11, 17, 23]
            for it in range(160):
                seeds.append([pools[k][(it // primes[k] + it * (k + 1)) % len(pools[k])] for k in range(n)])

        corpus = []
        reported_crash = False
        reported_nan = False

        def run_one(cid, args_list, record_ret):
            nonlocal reported_crash, reported_nan
            desc = f"{{fname}}({{', '.join(fmt_arg(a) for a in args_list)}})"
            if record_ret:
                print(f"CALL {{cid}} {{desc}}", flush=True)
            # Copy list args so in-place mutations don't corrupt pools
            call_args = [list(a) if isinstance(a, list) else a for a in args_list]
            new_lines[0] = 0
            sys.settrace(tracer)
            try:
                res = fn(*call_args)
            except CRASH_TYPES as exc:
                sys.settrace(None)
                tb = traceback.extract_tb(exc.__traceback__)
                loc = f"{{tb[-1].filename}}:{{tb[-1].lineno}}" if tb else fpath
                if record_ret:
                    print(f"RET {{cid}} CRASH:{{type(exc).__name__}}", flush=True)
                if not reported_crash:
                    reported_crash = True
                    findings.append((fname, "PYTHON_CRASH", desc, f"{{loc}}: {{type(exc).__name__}}: {{exc}}"))
                return False
            except Exception as exc:
                sys.settrace(None)
                if record_ret:
                    print(f"RET {{cid}} EXC:{{type(exc).__name__}}", flush=True)
                return new_lines[0] > 0
            finally:
                sys.settrace(None)

            mutated_lists = [a for a in call_args if isinstance(a, list)]
            bad_nan = has_non_finite(res) or any(has_non_finite(ml) for ml in mutated_lists)
            if bad_nan:
                if record_ret:
                    print(f"RET {{cid}} NON_FINITE:{{repr(res)[:80]}}", flush=True)
                if not reported_nan:
                    reported_nan = True
                    findings.append((fname, "NON_FINITE_OUTPUT", desc, f"produced NaN/Inf on finite input: {{repr(res)[:80]}}"))
            elif record_ret:
                out_repr = repr(res)
                if len(out_repr) > 100:
                    out_repr = out_repr[:97] + "..."
                print(f"RET {{cid}} {{out_repr}}", flush=True)
            return new_lines[0] > 0

        for s_args in seeds:
            if run_one(call_id, s_args, True) and len(corpus) < 48:
                corpus.append(s_args)
            call_id += 1

        if not corpus and seeds:
            corpus.append(seeds[0])

        # Coverage-guided evolutionary loop (100ms budget / 800 mutations per function)
        t0 = time.monotonic()
        evo_id = fn_idx * 10000 + 5000
        for it in range(800):
            if (it & 31) == 31 and (time.monotonic() - t0) > 0.10:
                break
            base = corpus[rng.randrange(len(corpus))]
            cand = list(base)
            k = rng.randrange(n)
            cand[k] = mutate_val(kinds[k], cand[k], rng)
            if run_one(evo_id, cand, False) and len(corpus) < 48:
                corpus.append(cand)
            evo_id += 1
            total_evo += 1
        total_corpus += len(corpus)

    print(f"COV 0 {{len(seen_lines)}} {{max(total_exec_lines, len(seen_lines))}} {{total_evo}} {{total_corpus}}")
    for fn_n, kind, inp, det in findings:
        safe_det = det.replace("\n", " | ")
        print(f"FINDING\t{{fn_n}}\t{{kind}}\t{{inp}}\t{{safe_det}}")

if __name__ == "__main__":
    main()
"#,
        files = files_py.join(", "),
        filter = filter_py,
        ints = ints_py.join(", "),
        strs = strs_py.join(", "),
    )
}

/// Run zero-test line-coverage-guided Python probe inside OS deny-default sandbox.
pub fn run_python_probe(
    py_files: &[PathBuf],
    only_funcs: Option<&BTreeSet<String>>,
) -> Result<ProbeReport, String> {
    let canary = verify_canary();
    if !canary.enforced {
        return Err(format!("OS sandbox canary failed: {}", canary.detail));
    }
    let (py_exe, mut py_read_dirs) = resolve_python_runtime()?;
    let dict = mine_py_files(py_files);

    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let seq = PY_PROBE_SEQ.fetch_add(1, Ordering::Relaxed);
    let td = std::env::temp_dir().join(format!(
        "verso-probe-py-{}-{nonce}-{seq}",
        std::process::id()
    ));
    fs::create_dir_all(&td).map_err(|e| e.to_string())?;
    let canon_td = fs::canonicalize(&td).unwrap_or_else(|_| td.clone());
    py_read_dirs.push(canon_td.to_string_lossy().into_owned());

    let res = (|| -> Result<ProbeReport, String> {
        // Stage target .py files (plus sibling .py modules per distinct parent dir) into isolated
        // per-dir subdirs inside canon_td so local imports work and identical basenames never collide.
        let mut staged = Vec::new();
        let mut dir_map: BTreeMap<PathBuf, PathBuf> = BTreeMap::new();
        for (i, pf) in py_files.iter().enumerate() {
            let parent_key = pf
                .parent()
                .and_then(|p| fs::canonicalize(p).ok())
                .unwrap_or_else(|| PathBuf::from(format!("_orphan_{i}")));
            let stage_dir = if let Some(existing) = dir_map.get(&parent_key) {
                existing.clone()
            } else {
                let d = canon_td.join(format!("pkg_{}", dir_map.len()));
                fs::create_dir_all(&d).map_err(|e| e.to_string())?;
                if parent_key.is_dir() {
                    if let Ok(rd) = fs::read_dir(&parent_key) {
                        for ent in rd.flatten() {
                            let sp = ent.path();
                            if let Ok(meta) = fs::symlink_metadata(&sp) {
                                if meta.is_file()
                                    && !meta.file_type().is_symlink()
                                    && sp.extension().and_then(|e| e.to_str()) == Some("py")
                                {
                                    if let Some(name) = sp.file_name() {
                                        let _ = fs::copy(&sp, d.join(name));
                                    }
                                }
                            }
                        }
                    }
                }
                dir_map.insert(parent_key, d.clone());
                d
            };
            let fname = pf
                .file_name()
                .map(|n| n.to_string_lossy().into_owned())
                .unwrap_or_else(|| format!("target_{i}.py"));
            let dst = stage_dir.join(&fname);
            let bytes = fs::read(pf)
                .map_err(|e| format!("failed to read {}: {e}", pf.display()))?;
            fs::write(&dst, &bytes).map_err(|e| e.to_string())?;
            staged.push(dst);
        }

        let driver_path = canon_td.join("verso_py_driver.py");
        let driver_src = build_py_driver(&staged, only_funcs, &dict.ints, &dict.strings);
        fs::write(&driver_path, &driver_src).map_err(|e| e.to_string())?;

        let cmd = vec![
            py_exe,
            "-BS".into(),
            driver_path.to_string_lossy().into_owned(),
        ];
        let rres = run_command(&cmd, &td, &BTreeMap::new(), true, &py_read_dirs, 20)?;
        if rres.exit_code == 2 && String::from_utf8_lossy(&rres.stderr).contains("NO_FUNCTIONS") {
            return Err("no probeable top-level Python functions found in target files".into());
        }

        let stdout_txt = String::from_utf8_lossy(&rres.stdout);
        let mut funcs = Vec::new();
        let mut results = BTreeMap::new();
        let mut pending = BTreeMap::new();
        let mut findings = Vec::new();
        let mut cov: Option<CoverageStats> = None;

        for line in stdout_txt.lines() {
            if let Some(rest) = line.strip_prefix("FUNCS ") {
                funcs = rest
                    .split(',')
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                    .map(String::from)
                    .collect();
            } else if let Some(rest) = line.strip_prefix("CALL ") {
                if let Some((id_s, desc)) = rest.split_once(' ') {
                    if let Ok(id) = id_s.parse::<usize>() {
                        pending.insert(id, desc.to_string());
                    }
                }
            } else if let Some(rest) = line.strip_prefix("RET ") {
                if let Some((id_s, val)) = rest.split_once(' ') {
                    if let Ok(id) = id_s.parse::<usize>() {
                        if let Some(desc) = pending.remove(&id) {
                            results.insert(id, (desc, val.to_string()));
                        }
                    }
                }
            } else if let Some(rest) = line.strip_prefix("COV ") {
                let nums: Vec<usize> = rest
                    .split_whitespace()
                    .filter_map(|x| x.parse::<usize>().ok())
                    .collect();
                if nums.len() >= 5 {
                    cov = Some(CoverageStats {
                        edges_hit: nums[1],
                        edges_total: nums[2],
                        evo_iters: nums[3],
                        corpus_size: nums[4],
                    });
                }
            } else if let Some(rest) = line.strip_prefix("FINDING\t") {
                let parts: Vec<&str> = rest.splitn(4, '\t').collect();
                if parts.len() == 4 {
                    findings.push(ProbeFinding {
                        function: parts[0].to_string(),
                        kind: parts[1].to_string(),
                        input: parts[2].to_string(),
                        detail: parts[3].to_string(),
                    });
                }
            }
        }

        if (rres.exit_code != 0 || rres.timed_out) && findings.is_empty() {
            let err_s = String::from_utf8_lossy(&rres.stderr).trim().to_string();
            findings.push(ProbeFinding {
                function: "<python>".into(),
                kind: if rres.timed_out { "TIMEOUT" } else { "RUNTIME_CRASH" }.into(),
                input: "python3".into(),
                detail: if err_s.is_empty() {
                    format!("python3 exited with code {}", rres.exit_code)
                } else {
                    err_s.chars().take(320).collect()
                },
            });
        }

        let total_inputs = results.len();
        let passed = findings.is_empty();
        let run = ProbeProfileRun {
            name: "python3_sandboxed".into(),
            build_exit: 0,
            run_exit: if passed { 0 } else { 1 },
            timed_out: rres.timed_out,
            duration_ms: rres.duration_ms,
            calls_completed: total_inputs,
            stderr_tail: String::from_utf8_lossy(&rres.stderr)
                .trim()
                .chars()
                .take(360)
                .collect(),
            results,
        };
        let digest_in = format!("python:{:?}:{}:{}", funcs, total_inputs, findings.len());
        Ok(ProbeReport {
            kind: "python".into(),
            functions: funcs,
            total_inputs,
            coverage: cov,
            profiles: vec![run],
            findings,
            repro_c: None,
            repro_verified: false,
            repro_calls: 0,
            repro_orig_trace: 0,
            passed,
            canary_ok: canary.enforced,
            report_sha256: hash_bytes(digest_in.as_bytes()),
        })
    })();

    let _ = fs::remove_dir_all(&td);
    res
}
