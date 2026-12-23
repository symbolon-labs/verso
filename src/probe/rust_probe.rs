//! Rust zero-test differential probe & stateful `impl` synthesis with OS-sandboxed builds.

use super::c_run::{parse_probe_stream, trim_tail};
use super::{
    CtorRetKind, ProbeFinding, ProbeProfileRun, ProbeReport, RustFuncSig, RustImplSig,
    RustMethodSig, RustParam, RustType, PROBE_SEQ,
};
use crate::literals::{mine_rust_files, LiteralDict};
use crate::sandbox::{run_command, run_workspace_sandboxed, verify_canary};
use crate::sha256::hash_bytes;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::Ordering;
use std::time::{SystemTime, UNIX_EPOCH};

fn parse_rust_type(raw: &str) -> Option<RustType> {
    let t = raw.trim().replace(' ', "");
    match t.as_str() {
        "bool" => Some(RustType::Bool),
        "i8" => Some(RustType::I8),
        "i16" => Some(RustType::I16),
        "i32" => Some(RustType::I32),
        "i64" => Some(RustType::I64),
        "u8" => Some(RustType::U8),
        "u16" => Some(RustType::U16),
        "u32" => Some(RustType::U32),
        "u64" => Some(RustType::U64),
        "usize" => Some(RustType::Usize),
        "isize" => Some(RustType::Isize),
        "f32" => Some(RustType::F32),
        "f64" => Some(RustType::F64),
        "&str" => Some(RustType::StrSlice),
        "&[u8]" => Some(RustType::ByteSlice),
        "&[f32]" => Some(RustType::F32Slice),
        "&mut[f32]" => Some(RustType::F32MutSlice),
        _ => None,
    }
}

/// Extract probeable top-level `pub fn` signatures from a Rust source file.
pub fn parse_rust_functions(module_path: &str, src: &str) -> Vec<RustFuncSig> {
    let mut out = Vec::new();
    let mut brace_depth = 0usize;
    let lines: Vec<&str> = src.lines().collect();
    let mut i = 0;

    while i < lines.len() {
        let trimmed = lines[i].trim();
        let before_paren = trimmed.split('(').next().unwrap_or("");
        if brace_depth == 0 && trimmed.starts_with("pub fn ") && !before_paren.contains('<') {
            let mut sig_buf = String::new();
            let mut j = i;
            while j < lines.len() {
                sig_buf.push_str(lines[j].trim());
                sig_buf.push(' ');
                if lines[j].contains('{') {
                    break;
                }
                j += 1;
            }
            if let Some(sig) = try_parse_rust_fn(module_path, &sig_buf) {
                out.push(sig);
            }
        }
        for ch in trimmed.chars() {
            match ch {
                '{' => brace_depth += 1,
                '}' => brace_depth = brace_depth.saturating_sub(1),
                _ => {}
            }
        }
        i += 1;
    }
    out
}

fn try_parse_rust_fn(module_path: &str, raw: &str) -> Option<RustFuncSig> {
    let rest = raw.trim().strip_prefix("pub fn ")?;
    let open = rest.find('(')?;
    let close = rest.find(')')?;
    let name = rest[..open].trim();
    if name.is_empty() || !name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
        return None;
    }
    let params_str = rest[open + 1..close].trim();
    if params_str.contains("self") {
        return None;
    }
    let after = rest[close + 1..].trim();
    let _brace = after.find('{')?;

    let mut params = Vec::new();
    if !params_str.is_empty() {
        for part in params_str.split(',') {
            let part = part.trim();
            if part.is_empty() {
                continue;
            }
            let (_pname, pty) = part.split_once(':')?;
            let ty = parse_rust_type(pty)?;
            params.push(RustParam { ty });
        }
    }
    if params.is_empty() || params.len() > 6 {
        return None;
    }
    Some(RustFuncSig {
        module_path: module_path.to_string(),
        name: name.to_string(),
        params,
    })
}

/// Extract stateful `impl TypeName { pub fn new(...) ... pub fn method(&self / &mut self, ...) }` blocks.
pub fn parse_rust_impls(module_path: &str, src: &str) -> Vec<RustImplSig> {
    let mut out = Vec::new();
    let lines: Vec<&str> = src.lines().collect();
    let mut brace_depth = 0usize;
    let mut active_impl: Option<String> = None;
    let mut ctor: Option<(Vec<RustParam>, CtorRetKind)> = None;
    let mut methods: Vec<RustMethodSig> = Vec::new();

    for (i, &line) in lines.iter().enumerate() {
        let trimmed = line.trim();
        if brace_depth == 0
            && trimmed.starts_with("impl ")
            && !trimmed.contains(" for ")
            && !trimmed.contains('<')
        {
            let rest = trimmed.trim_start_matches("impl ").trim();
            let tname = rest
                .split(|c: char| c.is_whitespace() || c == '{')
                .next()
                .unwrap_or("");
            if !tname.is_empty()
                && tname.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                && tname.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
            {
                active_impl = Some(tname.to_string());
                ctor = None;
                methods.clear();
            }
        } else if brace_depth == 1 && active_impl.is_some() {
            let before_paren = trimmed.split('(').next().unwrap_or("");
            if trimmed.starts_with("pub fn ") && !before_paren.contains('<') {
                let mut sig_buf = String::new();
                let mut j = i;
                while j < lines.len() {
                    sig_buf.push_str(lines[j].trim());
                    sig_buf.push(' ');
                    if lines[j].contains('{') {
                        break;
                    }
                    j += 1;
                }
                if let Some(rest) = sig_buf.trim().strip_prefix("pub fn ") {
                    if let (Some(open), Some(close)) = (rest.find('('), rest.find(')')) {
                        let mname = rest[..open].trim();
                        let pstr = rest[open + 1..close].trim();
                        let after = rest[close + 1..].trim();
                        let ret_part = after
                            .split('{')
                            .next()
                            .unwrap_or("")
                            .trim()
                            .strip_prefix("->")
                            .map(str::trim)
                            .unwrap_or("()");

                        if mname == "new" && !pstr.contains("self") {
                            let mut cparams = Vec::new();
                            let mut ok = true;
                            for part in pstr.split(',') {
                                let part = part.trim();
                                if part.is_empty() {
                                    continue;
                                }
                                if let Some((_, pty)) = part.split_once(':') {
                                    if let Some(ty) = parse_rust_type(pty) {
                                        if matches!(
                                            ty,
                                            RustType::Usize
                                                | RustType::U32
                                                | RustType::I32
                                                | RustType::Bool
                                        ) {
                                            cparams.push(RustParam { ty });
                                            continue;
                                        }
                                    }
                                }
                                ok = false;
                                break;
                            }
                            let ret_kind = if ret_part == "Self" {
                                Some(CtorRetKind::Direct)
                            } else if ret_part.starts_with("Option<Self>") {
                                Some(CtorRetKind::Option)
                            } else if ret_part.starts_with("Result<Self") {
                                Some(CtorRetKind::Result)
                            } else {
                                None
                            };
                            if ok && !cparams.is_empty() && cparams.len() <= 4 {
                                if let Some(rk) = ret_kind {
                                    ctor = Some((cparams, rk));
                                }
                            }
                        } else if pstr.starts_with("&self") || pstr.starts_with("&mut self") {
                            let is_mut = pstr.starts_with("&mut self");
                            let rest_p = pstr
                                .trim_start_matches("&mut self")
                                .trim_start_matches("&self")
                                .trim_start_matches(',')
                                .trim();
                            let mut mparams = Vec::new();
                            let mut ok = true;
                            if !rest_p.is_empty() {
                                for part in rest_p.split(',') {
                                    let part = part.trim();
                                    if part.is_empty() {
                                        continue;
                                    }
                                    if let Some((_, pty)) = part.split_once(':') {
                                        if let Some(ty) = parse_rust_type(pty) {
                                            mparams.push(RustParam { ty });
                                            continue;
                                        }
                                    }
                                    ok = false;
                                    break;
                                }
                            }
                            let fallible = ret_part.starts_with("Option<")
                                || ret_part.starts_with("Result<")
                                || ret_part == "bool";
                            if ok && mparams.len() <= 5 {
                                methods.push(RustMethodSig {
                                    name: mname.to_string(),
                                    is_mut,
                                    params: mparams,
                                    fallible,
                                });
                            }
                        }
                    }
                }
            }
        }

        for ch in trimmed.chars() {
            match ch {
                '{' => brace_depth += 1,
                '}' => {
                    brace_depth = brace_depth.saturating_sub(1);
                    if brace_depth == 0 {
                        if let Some(tname) = active_impl.take() {
                            if let Some((cp, rk)) = ctor.take() {
                                if !methods.is_empty() {
                                    out.push(RustImplSig {
                                        module_path: module_path.to_string(),
                                        type_name: tname,
                                        ctor_params: cp,
                                        ctor_ret: rk,
                                        methods: std::mem::take(&mut methods),
                                    });
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }
    out
}

fn synthesize_rust_probe_test(
    crate_ident: &str,
    sigs: &[RustFuncSig],
    impls: &[RustImplSig],
    dict: &LiteralDict,
) -> String {
    let mut s = String::new();
    s.push_str(
        "use std::panic::{catch_unwind, AssertUnwindSafe};\n\n\
         #[test]\n\
         fn verso_auto_probe_all() {\n",
    );

    let mined_str_lits: Vec<String> = dict
        .strings
        .iter()
        .filter_map(|b| std::str::from_utf8(b).ok())
        .take(16)
        .map(|st| format!("{st:?}"))
        .collect();
    let mined_int_lits: Vec<String> = dict.ints.iter().take(16).map(|v| format!("{v}i64")).collect();
    s.push_str(&format!(
        "    let _mined_strs: &[&str] = &[{}];\n    let _mined_ints: &[i64] = &[{}];\n",
        mined_str_lits.join(", "),
        mined_int_lits.join(", ")
    ));

    for (fn_idx, sig) in sigs.iter().enumerate() {
        let full_fn = if sig.module_path.is_empty() {
            format!("{crate_ident}::{}", sig.name)
        } else {
            format!("{crate_ident}::{}::{}", sig.module_path, sig.name)
        };
        s.push_str(&format!(
            "    // Probe {full_fn}\n    {{\n        let mut call_id: usize = {fn_idx} * 10000;\n"
        ));

        if sig.params.len() == 1 && sig.params[0].ty == RustType::F32MutSlice {
            s.push_str(&format!(
                r#"        let cases: &[(&str, &[f32])] = &[
            ("empty", &[]),
            ("single", &[42.0]),
            ("normal", &[1.0, 2.0, 3.0]),
            ("all_neg", &[-5.0, -2.0, -9.0]),
            ("large_1000", &[1000.0, 1000.0]),
            ("huge_neg", &[-1000.0, -1000.0]),
            ("mixed_extreme", &[-1000.0, 0.0, 1000.0]),
        ];
        for (tag, vals) in cases {{
            let mut v = vals.to_vec();
            println!("CALL {{}} {}({{}})", call_id, tag);
            let r = catch_unwind(AssertUnwindSafe(|| {{ {full_fn}(&mut v); }}));
            match r {{
                Ok(()) => {{
                    let non_finite = v.iter().any(|x| !x.is_finite());
                    if non_finite {{
                        println!("RET {{}} NON_FINITE:{{:?}}", call_id, v);
                    }} else {{
                        println!("RET {{}} OK:{{:?}}", call_id, v);
                    }}
                }}
                Err(_) => println!("RET {{}} PANIC", call_id),
            }}
            call_id += 1;
        }}
"#,
                sig.name
            ));
        } else if sig.params.len() == 1 && sig.params[0].ty == RustType::F32Slice {
            s.push_str(&format!(
                r#"        let cases: &[(&str, &[f32])] = &[
            ("empty", &[]),
            ("single_neg", &[-42.0]),
            ("all_neg", &[-5.0, -2.0, -9.0]),
            ("ties", &[3.0, 3.0, 1.0]),
            ("large", &[1e30, -1e30, 1e30]),
        ];
        for (tag, vals) in cases {{
            println!("CALL {{}} {}({{}})", call_id, tag);
            let r = catch_unwind(AssertUnwindSafe(|| {full_fn}(vals)));
            match r {{
                Ok(v) => println!("RET {{}} {{:?}}", call_id, v),
                Err(_) => println!("RET {{}} PANIC", call_id),
            }}
            call_id += 1;
        }}
"#,
                sig.name
            ));
        } else if sig.params.len() == 1 && sig.params[0].ty == RustType::StrSlice {
            s.push_str(&format!(
                r#"        let base_cases: &[&str] = &[
            "", " ", "a", "0", "-1", "99999999999999999999",
            "é", "🦀", "a🦀b", "ééé", "a\u{{0000}}b",
            "{{}}", "[]", "\"unterminated", "[[[[[[[[", "http://a:99999/x?y=1",
        ];
        let mut all_s: Vec<String> = base_cases.iter().map(|x| x.to_string()).collect();
        for ms in _mined_strs {{
            all_s.push(ms.to_string());
            all_s.push(format!("{{ms}}🦀"));
        }}
        for val in &all_s {{
            println!("CALL {{}} {}({{:?}})", call_id, val);
            let r = catch_unwind(AssertUnwindSafe(|| {full_fn}(val.as_str())));
            match r {{
                Ok(v) => println!("RET {{}} {{:?}}", call_id, v),
                Err(_) => println!("RET {{}} PANIC", call_id),
            }}
            call_id += 1;
        }}
"#,
                sig.name
            ));
        } else if sig.params.len() == 2
            && sig.params[0].ty == RustType::F32Slice
            && sig.params[1].ty == RustType::F32Slice
        {
            s.push_str(&format!(
                r#"        let cases: &[(&str, &[f32], &[f32])] = &[
            ("empty", &[], &[]),
            ("normal_3", &[1.0, 2.0, 3.0], &[4.0, 5.0, 6.0]),
            ("mismatch", &[1.0, 2.0], &[3.0]),
            ("large", &[1e20, 1e20], &[1e20, 1e20]),
        ];
        for (tag, a, b) in cases {{
            println!("CALL {{}} {}({{}})", call_id, tag);
            let r = catch_unwind(AssertUnwindSafe(|| {full_fn}(a, b)));
            match r {{
                Ok(v) => println!("RET {{}} {{:?}}", call_id, v),
                Err(_) => println!("RET {{}} PANIC", call_id),
            }}
            call_id += 1;
        }}
"#,
                sig.name
            ));
        } else if sig.params.len() == 2
            && sig.params[0].ty == RustType::F32MutSlice
            && sig.params[1].ty == RustType::F32Slice
        {
            s.push_str(&format!(
                r#"        let cases: &[(&str, &[f32], &[f32])] = &[
            ("empty", &[], &[]),
            ("normal_3", &[1.0, 2.0, 3.0], &[4.0, 5.0, 6.0]),
            ("mismatch", &[1.0, 2.0], &[3.0]),
        ];
        for (tag, a, b) in cases {{
            let mut av = a.to_vec();
            println!("CALL {{}} {}({{}})", call_id, tag);
            let r = catch_unwind(AssertUnwindSafe(|| {{ {full_fn}(&mut av, b); }}));
            match r {{
                Ok(()) => println!("RET {{}} OK:{{:?}}", call_id, av),
                Err(_) => println!("RET {{}} PANIC", call_id),
            }}
            call_id += 1;
        }}
"#,
                sig.name
            ));
        } else if sig.params.len() == 1 && sig.params[0].ty == RustType::ByteSlice {
            s.push_str(&format!(
                r#"        let mut b34 = vec![0u8; 34];
        b34[0] = 0x00; b34[1] = 0x38; b34[2] = 0xFE; b34[3] = 0x80;
        let b35 = vec![0u8; 35];
        let b1 = vec![0xFFu8; 1];
        let b68 = [b34.clone(), b34.clone()].concat();
        let cases: &[(&str, &[u8])] = &[
            ("empty", &[]),
            ("len1_ff", &b1),
            ("len34_signed_q8", &b34),
            ("len35_trailing", &b35),
            ("len68_two_blocks", &b68),
        ];
        for (tag, bytes) in cases {{
            println!("CALL {{}} {}({{}})", call_id, tag);
            let r = catch_unwind(AssertUnwindSafe(|| {full_fn}(bytes)));
            match r {{
                Ok(v) => println!("RET {{}} {{:?}}", call_id, v),
                Err(_) => println!("RET {{}} PANIC", call_id),
            }}
            call_id += 1;
        }}
"#,
                sig.name
            ));
        } else if sig.params.len() == 5
            && sig.params[0].ty == RustType::F32Slice
            && sig.params[1].ty == RustType::F32Slice
            && sig.params[2].ty == RustType::F32Slice
            && sig.params[3].ty == RustType::F32
            && sig.params[4].ty == RustType::F32MutSlice
        {
            s.push_str(&format!(
                r#"        let cases: &[(&str, &[f32], &[f32], &[f32], f32, usize)] = &[
            ("empty", &[], &[], &[], 1e-5, 0),
            ("len1_n_minus_1_trap", &[42.0], &[2.0], &[1.5], 1e-5, 1),
            ("const_zero_var", &[5.0, 5.0, 5.0], &[1.0, 1.0, 1.0], &[0.0, 0.0, 0.0], 1e-5, 3),
            ("normal_4", &[1.0, 2.0, 3.0, 4.0], &[1.0, 1.0, 1.0, 1.0], &[0.0, 0.0, 0.0, 0.0], 1e-5, 4),
            ("mismatch_len", &[1.0, 2.0], &[1.0], &[0.0, 0.0], 1e-5, 2),
        ];
        for (tag, x, w, b, eps, olen) in cases {{
            let mut out = vec![0.0f32; *olen];
            println!("CALL {{}} {}({{}})", call_id, tag);
            let r = catch_unwind(AssertUnwindSafe(|| {full_fn}(x, w, b, *eps, &mut out)));
            match r {{
                Ok(ret) => {{
                    let bad = out.iter().any(|v| !v.is_finite());
                    if bad {{
                        println!("RET {{}} NON_FINITE:{{:?}}:{{:?}}", call_id, ret, out);
                    }} else {{
                        println!("RET {{}} {{:?}}:{{:?}}", call_id, ret, out);
                    }}
                }}
                Err(_) => println!("RET {{}} PANIC", call_id),
            }}
            call_id += 1;
        }}
"#,
                sig.name
            ));
        } else if sig.params.iter().all(|p| {
            matches!(
                p.ty,
                RustType::Bool
                    | RustType::I8
                    | RustType::I16
                    | RustType::I32
                    | RustType::I64
                    | RustType::U8
                    | RustType::U16
                    | RustType::U32
                    | RustType::U64
                    | RustType::Usize
                    | RustType::Isize
                    | RustType::F32
                    | RustType::F64
            )
        }) {
            let n = sig.params.len();
            s.push_str("        for iter in 0usize..64 {\n");
            for (idx, p) in sig.params.iter().enumerate() {
                let d = 1 + idx * 5;
                let expr = match p.ty {
                    RustType::Bool => format!("            let a{idx}: bool = (iter + {idx}) % 2 == 0;\n"),
                    RustType::I8 => format!("            let a{idx}: i8 = [i8::MIN, -1, 0, 1, 16, i8::MAX - 1, i8::MAX][(iter / {d} + iter) % 7];\n"),
                    RustType::I16 => format!("            let a{idx}: i16 = [i16::MIN, -1, 0, 1, 256, i16::MAX - 1, i16::MAX][(iter / {d} + iter) % 7];\n"),
                    RustType::I32 => format!("            let a{idx}: i32 = [i32::MIN, -1, 0, 1, 4, 4096, i32::MAX - 2, i32::MAX][(iter / {d} + iter) % 8];\n"),
                    RustType::I64 => format!("            let a{idx}: i64 = [i64::MIN, -1, 0, 1, 4096, i64::MAX - 1, i64::MAX][(iter / {d} + iter) % 7];\n"),
                    RustType::U8 => format!("            let a{idx}: u8 = [0, 1, 2, 127, 128, 254, 255][(iter / {d} + iter) % 7];\n"),
                    RustType::U16 => format!("            let a{idx}: u16 = [0, 1, 0x3800, 0x3C00, 0x7BFF, 0x7C00, 0x7E00, 0xFFFF][(iter / {d} + iter) % 8];\n"),
                    RustType::U32 => format!("            let a{idx}: u32 = [0, 1, 2, 16, 4096, u32::MAX - 2, u32::MAX][(iter / {d} + iter) % 7];\n"),
                    RustType::U64 => format!("            let a{idx}: u64 = [0, 1, 16, 4096, u64::MAX - 1, u64::MAX][(iter / {d} + iter) % 6];\n"),
                    RustType::Usize => format!("            let a{idx}: usize = [0, 1, 2, 16, 4096, usize::MAX - 1, usize::MAX][(iter / {d} + iter) % 7];\n"),
                    RustType::Isize => format!("            let a{idx}: isize = [isize::MIN, -1, 0, 1, isize::MAX][(iter / {d} + iter) % 5];\n"),
                    RustType::F32 => format!("            let a{idx}: f32 = [-1000.0, -1.0, 0.0, 1e-6, 1.0, 1000.0][(iter / {d} + iter) % 6];\n"),
                    RustType::F64 => format!("            let a{idx}: f64 = [-1000.0, -1.0, 0.0, 1e-6, 1.0, 1000.0][(iter / {d} + iter) % 6];\n"),
                    _ => unreachable!(),
                };
                s.push_str(&expr);
            }
            let fmt_slots = vec!["{}"; n].join(", ");
            let args = (0..n).map(|k| format!("a{k}")).collect::<Vec<_>>().join(", ");
            s.push_str(&format!(
                "            println!(\"CALL {{}} {}({fmt_slots})\", call_id, {args});\n\
                             let r = catch_unwind(AssertUnwindSafe(|| {full_fn}({args})));\n\
                             match r {{\n\
                                 Ok(v) => println!(\"RET {{}} {{:?}}\", call_id, v),\n\
                                 Err(_) => println!(\"RET {{}} PANIC\", call_id),\n\
                             }}\n\
                             call_id += 1;\n\
                         }}\n",
                sig.name
            ));
        }

        s.push_str("    }\n");
    }

    // === Stateful `impl Struct` lifecycle probes ===
    for (imp_i, imp) in impls.iter().enumerate() {
        let base_idx = sigs.len() + imp_i;
        let full_ty = if imp.module_path.is_empty() {
            format!("{crate_ident}::{}", imp.type_name)
        } else {
            format!("{crate_ident}::{}::{}", imp.module_path, imp.type_name)
        };
        s.push_str(&format!(
            "    // Stateful impl probe: {full_ty}\n    {{\n        let mut call_id: usize = {base_idx} * 10000;\n"
        ));
        let cn = imp.ctor_params.len();
        s.push_str("        let ctor_grids: &[[usize; 4]] = &[\n\
                    [0, 0, 0, 0], [1, 1, 1, 1], [2, 4, 3, 2], [3, 2, 4, 1], [4, 3, 2, 3]\n\
                ];\n\
                for cg in ctor_grids {\n");
        let mut cargs = Vec::new();
        for (k, cp) in imp.ctor_params.iter().enumerate() {
            let expr = match cp.ty {
                RustType::Usize => format!("cg[{k}]"),
                RustType::U32 => format!("cg[{k}] as u32"),
                RustType::I32 => format!("cg[{k}] as i32"),
                RustType::Bool => format!("cg[{k}] % 2 == 1"),
                _ => "1".into(),
            };
            cargs.push(expr);
        }
        let cargs_s = cargs.join(", ");
        let ctor_unwrap = match imp.ctor_ret {
            CtorRetKind::Direct => format!("Some({full_ty}::new({cargs_s}))"),
            CtorRetKind::Option => format!("{full_ty}::new({cargs_s})"),
            CtorRetKind::Result => format!("{full_ty}::new({cargs_s}).ok()"),
        };
        s.push_str(&format!(
            "            let inst_res = catch_unwind(AssertUnwindSafe(|| {ctor_unwrap}));\n\
                         let Ok(Some(mut obj)) = inst_res else {{\n\
                             if inst_res.is_err() {{\n\
                                 println!(\"CALL {{}} {}::new({{:?}})\", call_id, &cg[..{cn}]);\n\
                                 println!(\"RET {{}} PANIC_FALLIBLE\", call_id);\n\
                                 call_id += 1;\n\
                             }}\n\
                             continue;\n\
                         }};\n",
            imp.type_name
        ));

        for meth in &imp.methods {
            let mn = meth.params.len();
            let panic_tag = if meth.fallible {
                "PANIC_FALLIBLE"
            } else {
                "PANIC"
            };
            s.push_str("            for iter in 0usize..24 {\n");
            let mut margs = Vec::new();
            let mut mdesc = Vec::new();
            for (k, mp) in meth.params.iter().enumerate() {
                let d = 1 + k * 3;
                match mp.ty {
                    RustType::Usize => {
                        s.push_str(&format!(
                            "                let m{k}: usize = [0, 1, 2, 3, 4, 8, usize::MAX][(iter / {d} + iter) % 7];\n"
                        ));
                        margs.push(format!("m{k}"));
                        mdesc.push(format!("m{k}"));
                    }
                    RustType::U32 => {
                        s.push_str(&format!(
                            "                let m{k}: u32 = [0, 1, 2, 4, u32::MAX][(iter / {d} + iter) % 5];\n"
                        ));
                        margs.push(format!("m{k}"));
                        mdesc.push(format!("m{k}"));
                    }
                    RustType::I32 => {
                        s.push_str(&format!(
                            "                let m{k}: i32 = [i32::MIN, -1, 0, 1, 4, i32::MAX][(iter / {d} + iter) % 6];\n"
                        ));
                        margs.push(format!("m{k}"));
                        mdesc.push(format!("m{k}"));
                    }
                    RustType::Bool => {
                        s.push_str(&format!("                let m{k}: bool = (iter + {k}) % 2 == 0;\n"));
                        margs.push(format!("m{k}"));
                        mdesc.push(format!("m{k}"));
                    }
                    RustType::F32 => {
                        s.push_str(&format!(
                            "                let m{k}: f32 = [-1.0, 0.0, 1.0, 1000.0][(iter + {k}) % 4];\n"
                        ));
                        margs.push(format!("m{k}"));
                        mdesc.push(format!("m{k}"));
                    }
                    RustType::F32Slice => {
                        s.push_str(&format!(
                            "                let s{k}_opts: &[&[f32]] = &[&[], &[1.0], &[1.0, 2.0], &[1.0, 2.0, 3.0], &[1.0, 2.0, 3.0, 4.0]];\n\
                                             let m{k}: &[f32] = s{k}_opts[(iter + {k}) % 5];\n"
                        ));
                        margs.push(format!("m{k}"));
                        mdesc.push(format!("m{k}.len()"));
                    }
                    RustType::F32MutSlice => {
                        s.push_str(&format!(
                            "                let mut mv{k} = vec![0.0f32; (iter + {k}) % 5];\n"
                        ));
                        margs.push(format!("&mut mv{k}"));
                        mdesc.push(format!("mv{k}.len()"));
                    }
                    RustType::ByteSlice => {
                        s.push_str(&format!(
                            "                let b{k}_opts: &[&[u8]] = &[&[], &[0u8], &[1, 2, 3, 4], &[0xFF; 8]];\n\
                                             let m{k}: &[u8] = b{k}_opts[(iter + {k}) % 4];\n"
                        ));
                        margs.push(format!("m{k}"));
                        mdesc.push(format!("m{k}.len()"));
                    }
                    RustType::StrSlice => {
                        s.push_str(&format!(
                            "                let str{k}_opts: &[&str] = &[\"\", \"a\", \"hello\", \"0\"];\n\
                                             let m{k}: &str = str{k}_opts[(iter + {k}) % 4];\n"
                        ));
                        margs.push(format!("m{k}"));
                        mdesc.push(format!("m{k}"));
                    }
                    _ => {
                        s.push_str(&format!("                let m{k} = 0;\n"));
                        margs.push(format!("m{k}"));
                        mdesc.push(format!("m{k}"));
                    }
                }
            }
            let margs_s = margs.join(", ");
            let slots = vec!["{:?}"; mn].join(", ");
            let mdesc_s = if mdesc.is_empty() {
                String::new()
            } else {
                format!(", {}", mdesc.join(", "))
            };
            let _ = meth.is_mut;
            s.push_str(&format!(
                "                println!(\"CALL {{}} {}::{}({{:?}} | {slots})\", call_id, &cg[..{cn}]{mdesc_s});\n\
                                 let r = catch_unwind(AssertUnwindSafe(|| obj.{}({margs_s})));\n\
                                 match r {{\n\
                                     Ok(v) => println!(\"RET {{}} {{:?}}\", call_id, v),\n\
                                     Err(_) => println!(\"RET {{}} {panic_tag}\", call_id),\n\
                                 }}\n\
                                 call_id += 1;\n\
                             }}\n",
                imp.type_name, meth.name, meth.name
            ));
        }

        s.push_str("        }\n    }\n");
    }

    s.push_str("}\n");
    s
}

fn crate_ident_from_cargo_toml(repo: &Path) -> Result<String, String> {
    let raw = fs::read_to_string(repo.join("Cargo.toml"))
        .map_err(|e| format!("failed to read Cargo.toml: {e}"))?;
    for line in raw.lines() {
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("name") {
            if let Some((_, rhs)) = rest.split_once('=') {
                let name = rhs.trim().trim_matches('"').trim_matches('\'');
                if !name.is_empty() {
                    return Ok(name.replace('-', "_"));
                }
            }
        }
    }
    Err("could not detect package name in Cargo.toml".into())
}

/// Run zero-test Rust differential (`debug` vs `--release` vs `-C overflow-checks=on`) probe inside OS sandbox.
pub fn run_rust_probe(
    repo_root: &Path,
    target_rs_files: &[PathBuf],
    shared_target_dir: Option<&Path>,
) -> Result<ProbeReport, String> {
    let canon_repo = fs::canonicalize(repo_root).map_err(|e| e.to_string())?;
    let crate_ident = crate_ident_from_cargo_toml(&canon_repo)?;
    let mut sigs = Vec::new();
    let mut impls = Vec::new();

    let mut abs_rs_files = Vec::new();
    for rf in target_rs_files {
        let abs = if rf.is_absolute() {
            rf.clone()
        } else {
            canon_repo.join(rf)
        };
        abs_rs_files.push(abs.clone());
        let rel = abs
            .strip_prefix(&canon_repo)
            .unwrap_or(&abs)
            .to_string_lossy()
            .into_owned();
        let mod_path = if rel == "src/lib.rs" {
            String::new()
        } else {
            rel.trim_start_matches("src/")
                .trim_end_matches(".rs")
                .replace('/', "::")
        };
        let src = fs::read_to_string(&abs)
            .map_err(|e| format!("failed to read {}: {e}", abs.display()))?;
        sigs.extend(parse_rust_functions(&mod_path, &src));
        impls.extend(parse_rust_impls(&mod_path, &src));
    }
    let rs_dict = mine_rust_files(&abs_rs_files);

    if sigs.is_empty() && impls.is_empty() {
        return Err("no probeable `pub fn` or `impl` blocks found in target Rust files".into());
    }

    let canary = verify_canary();
    if !canary.enforced {
        return Err(format!("OS sandbox canary failed: {}", canary.detail));
    }

    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let seq = PROBE_SEQ.fetch_add(1, Ordering::Relaxed);
    let stage = std::env::temp_dir().join(format!(
        "verso-probe-rs-{}-{nonce}-{seq}",
        std::process::id()
    ));
    let stage_repo = stage.join("repo");
    fs::create_dir_all(&stage_repo).map_err(|e| e.to_string())?;

    let res = (|| -> Result<ProbeReport, String> {
        copy_rust_repo(&canon_repo, &stage_repo)?;
        let is_lib_crate = stage_repo.join("src/lib.rs").is_file();
        let root_prefix = if is_lib_crate {
            crate_ident.as_str()
        } else {
            "crate"
        };
        let test_src = synthesize_rust_probe_test(root_prefix, &sigs, &impls, &rs_dict);

        let target_dir = shared_target_dir
            .map(|p| p.to_path_buf())
            .unwrap_or_else(|| stage.join("cargo-target"));

        let specs: [(&str, Vec<String>, Option<&str>); 3] = if is_lib_crate {
            fs::create_dir_all(stage_repo.join("tests")).map_err(|e| e.to_string())?;
            fs::write(stage_repo.join("tests/verso_auto_probe.rs"), &test_src)
                .map_err(|e| e.to_string())?;
            [
                (
                    "cargo_debug",
                    vec![
                        "cargo".into(),
                        "test".into(),
                        "--no-run".into(),
                        "--message-format=json".into(),
                        "--test".into(),
                        "verso_auto_probe".into(),
                    ],
                    None,
                ),
                (
                    "cargo_release",
                    vec![
                        "cargo".into(),
                        "test".into(),
                        "--release".into(),
                        "--no-run".into(),
                        "--message-format=json".into(),
                        "--test".into(),
                        "verso_auto_probe".into(),
                    ],
                    None,
                ),
                (
                    "cargo_release_overflow",
                    vec![
                        "cargo".into(),
                        "test".into(),
                        "--release".into(),
                        "--no-run".into(),
                        "--message-format=json".into(),
                        "--test".into(),
                        "verso_auto_probe".into(),
                    ],
                    Some("-C overflow-checks=on"),
                ),
            ]
        } else {
            // Binary-only crate (no src/lib.rs): append an isolated #[cfg(test)] module inside
            // the ephemeral staged src/main.rs so `crate::<mod>::<fn>` resolves cleanly!
            let main_rs = stage_repo.join("src/main.rs");
            let mut existing = fs::read_to_string(&main_rs)
                .map_err(|e| format!("binary crate missing src/main.rs: {e}"))?;
            existing.push_str("\n#[cfg(test)]\nmod verso_auto_probe_mod {\n");
            existing.push_str(&test_src);
            existing.push_str("\n}\n");
            fs::write(&main_rs, existing).map_err(|e| e.to_string())?;
            [
                (
                    "cargo_debug",
                    vec![
                        "cargo".into(),
                        "test".into(),
                        "--no-run".into(),
                        "--message-format=json".into(),
                        "--bins".into(),
                    ],
                    None,
                ),
                (
                    "cargo_release",
                    vec![
                        "cargo".into(),
                        "test".into(),
                        "--release".into(),
                        "--no-run".into(),
                        "--message-format=json".into(),
                        "--bins".into(),
                    ],
                    None,
                ),
                (
                    "cargo_release_overflow",
                    vec![
                        "cargo".into(),
                        "test".into(),
                        "--release".into(),
                        "--no-run".into(),
                        "--message-format=json".into(),
                        "--bins".into(),
                    ],
                    Some("-C overflow-checks=on"),
                ),
            ]
        };

        let mut runs = Vec::new();
        let mut findings = Vec::new();

        for (pname, bcmd, rflags) in specs {
            let mut env = BTreeMap::new();
            env.insert(
                "CARGO_TARGET_DIR".into(),
                target_dir.to_string_lossy().into_owned(),
            );
            env.insert("CARGO_INCREMENTAL".into(), "0".into());
            if let Some(rf) = rflags {
                env.insert("RUSTFLAGS".into(), rf.into());
            }
            let build_tmp = stage.join("build-tmp");
            let _ = fs::create_dir_all(&build_tmp);
            let bres = run_workspace_sandboxed(
                &bcmd,
                &stage_repo,
                &[stage_repo.clone(), target_dir.clone(), build_tmp],
                &[],
                std::slice::from_ref(&canon_repo),
                &env,
                false,
                60,
            )?;
            if bres.exit_code != 0 {
                runs.push(ProbeProfileRun {
                    name: pname.into(),
                    build_exit: bres.exit_code,
                    run_exit: -1,
                    timed_out: bres.timed_out,
                    duration_ms: bres.duration_ms,
                    calls_completed: 0,
                    stderr_tail: trim_tail(&bres.stderr, 400),
                    results: BTreeMap::new(),
                });
                findings.push(ProbeFinding {
                    function: "<build>".into(),
                    kind: "BUILD_FAILED".into(),
                    input: pname.into(),
                    detail: trim_tail(&bres.stderr, 260),
                });
                continue;
            }

            let mut exe_path: Option<String> = None;
            for line in String::from_utf8_lossy(&bres.stdout).lines() {
                if !line.trim_start().starts_with('{') {
                    continue;
                }
                if let Ok(v) = crate::json::parse(line) {
                    if v.get("reason").and_then(|x| x.as_str()) == Some("compiler-artifact") {
                        if let Some(e) = v.get("executable").and_then(|x| x.as_str()) {
                            exe_path = Some(e.to_string());
                        }
                    }
                }
            }
            let Some(exe) = exe_path else {
                return Err(format!("cargo built no test executable for {pname}"));
            };
            let rcmd = vec![
                exe,
                "verso_auto_probe_all".into(),
                "--nocapture".into(),
                "--test-threads=1".into(),
            ];
            let rres = run_command(&rcmd, &stage_repo, &env, true, &[], 20)?;
            let parsed = parse_probe_stream(&rres.stdout);

            let mut reported_panic_fn = BTreeSet::new();
            let mut reported_nan_fn = BTreeSet::new();
            for (inp, val) in parsed.completed.values() {
                let fname = inp.split('(').next().unwrap_or("<fn>").to_string();
                if (val == "PANIC" || val == "PANIC_FALLIBLE")
                    && pname == "cargo_debug"
                    && reported_panic_fn.insert(fname.clone())
                {
                    findings.push(ProbeFinding {
                        function: fname,
                        kind: "RUST_PANIC".into(),
                        input: inp.clone(),
                        detail: format!("panicked under {pname}"),
                    });
                } else if val.starts_with("NON_FINITE:")
                    && pname == "cargo_debug"
                    && reported_nan_fn.insert(fname.clone())
                {
                    findings.push(ProbeFinding {
                        function: fname,
                        kind: "NON_FINITE_OUTPUT".into(),
                        input: inp.clone(),
                        detail: format!("produced NaN/Inf on finite input: {val}"),
                    });
                }
            }

            runs.push(ProbeProfileRun {
                name: pname.into(),
                build_exit: 0,
                run_exit: rres.exit_code,
                timed_out: rres.timed_out,
                duration_ms: bres.duration_ms + rres.duration_ms,
                calls_completed: parsed.completed.len(),
                stderr_tail: trim_tail(&rres.stderr, 400),
                results: parsed.completed,
            });
        }

        if let (Some(dbg), Some(rel)) = (
            runs.iter().find(|r| r.name == "cargo_debug"),
            runs.iter().find(|r| r.name == "cargo_release"),
        ) {
            let mut seen_div = BTreeSet::new();
            for (&cid, (inp, vd)) in &dbg.results {
                if let Some((_, vr)) = rel.results.get(&cid) {
                    if vd != vr {
                        let fname = inp.split('(').next().unwrap_or("<fn>").to_string();
                        if seen_div.insert(fname.clone()) {
                            findings.push(ProbeFinding {
                                function: fname,
                                kind: "RUST_RELEASE_DIVERGENCE".into(),
                                input: inp.clone(),
                                detail: format!(
                                    "cargo_debug={vd} vs cargo_release={vr} (silent release overflow/assertion divergence)"
                                ),
                            });
                        }
                    }
                }
            }
        }

        let total_inputs = runs.iter().map(|r| r.calls_completed).max().unwrap_or(0);
        let passed = findings.is_empty();
        let mut func_names: Vec<String> = sigs.iter().map(|x| x.name.clone()).collect();
        for imp in &impls {
            for m in &imp.methods {
                func_names.push(format!("{}::{}", imp.type_name, m.name));
            }
        }
        let digest_input = format!("rust:{:?}:{}:{}", func_names, total_inputs, findings.len());
        Ok(ProbeReport {
            kind: "rust".into(),
            functions: func_names,
            total_inputs,
            coverage: None,
            profiles: runs,
            findings,
            repro_c: None,
            repro_verified: false,
            repro_calls: 0,
            repro_orig_trace: 0,
            passed,
            canary_ok: canary.enforced,
            report_sha256: hash_bytes(digest_input.as_bytes()),
        })
    })();

    let _ = fs::remove_dir_all(&stage);
    res
}

fn copy_rust_repo(src: &Path, dst: &Path) -> Result<(), String> {
    fs::create_dir_all(dst).map_err(|e| e.to_string())?;
    for entry in fs::read_dir(src).map_err(|e| e.to_string())? {
        let entry = entry.map_err(|e| e.to_string())?;
        let sp = entry.path();
        let name = entry.file_name();
        let ns = name.to_string_lossy();
        if matches!(
            ns.as_ref(),
            ".git" | "target" | ".verso-work" | ".verso-receipts"
        ) {
            continue;
        }
        let meta = fs::symlink_metadata(&sp).map_err(|e| e.to_string())?;
        if meta.file_type().is_symlink() {
            continue;
        }
        let dp = dst.join(&name);
        if meta.is_dir() {
            copy_rust_repo(&sp, &dp)?;
        } else if meta.is_file() {
            let bytes = fs::read(&sp).map_err(|e| e.to_string())?;
            fs::write(&dp, &bytes).map_err(|e| e.to_string())?;
        }
    }
    Ok(())
}

