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
        "char" => Some(RustType::Char),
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
        "&mut[u8]" => Some(RustType::ByteMutSlice),
        "&[i32]" => Some(RustType::I32Slice),
        "&[usize]" => Some(RustType::UsizeSlice),
        "&[f32]" => Some(RustType::F32Slice),
        "&mut[f32]" => Some(RustType::F32MutSlice),
        _ => None,
    }
}

/// Mask Rust comments (`//`, nested `/* ... */`), normal/raw strings, and char literals
/// with spaces (preserving `\n`) so brace-depth tracking is immune to `'{'`, `"{"`, and `// {`.
fn mask_rust_comments_and_literals(src: &str) -> String {
    let b = src.as_bytes();
    let mut out = Vec::with_capacity(b.len());
    let mut i = 0usize;
    let mut block_depth = 0usize;

    while i < b.len() {
        if block_depth > 0 {
            if i + 1 < b.len() && b[i] == b'/' && b[i + 1] == b'*' {
                block_depth += 1;
                out.extend_from_slice(b"  ");
                i += 2;
            } else if i + 1 < b.len() && b[i] == b'*' && b[i + 1] == b'/' {
                block_depth -= 1;
                out.extend_from_slice(b"  ");
                i += 2;
            } else {
                out.push(if b[i] == b'\n' { b'\n' } else { b' ' });
                i += 1;
            }
            continue;
        }
        // Line comment
        if i + 1 < b.len() && b[i] == b'/' && b[i + 1] == b'/' {
            while i < b.len() && b[i] != b'\n' {
                out.push(b' ');
                i += 1;
            }
            continue;
        }
        // Block comment (Rust supports nesting!)
        if i + 1 < b.len() && b[i] == b'/' && b[i + 1] == b'*' {
            block_depth = 1;
            out.extend_from_slice(b"  ");
            i += 2;
            continue;
        }
        // Raw string literal r"..." / r#"..."# / br#"..."#
        if b[i] == b'r' && (i == 0 || !(b[i - 1].is_ascii_alphanumeric() || b[i - 1] == b'_') || (b[i - 1] == b'b' && (i == 1 || !(b[i - 2].is_ascii_alphanumeric() || b[i - 2] == b'_')))) {
            let mut j = i + 1;
            let mut hashes = 0usize;
            while j < b.len() && b[j] == b'#' {
                hashes += 1;
                j += 1;
            }
            if j < b.len() && b[j] == b'"' {
                while i <= j {
                    out.push(b' ');
                    i += 1;
                }
                while i < b.len() {
                    if b[i] == b'"' {
                        let mut h = 0usize;
                        while h < hashes && i + 1 + h < b.len() && b[i + 1 + h] == b'#' {
                            h += 1;
                        }
                        if h == hashes {
                            out.extend(std::iter::repeat_n(b' ', hashes + 1));
                            i += hashes + 1;
                            break;
                        }
                    }
                    out.push(if b[i] == b'\n' { b'\n' } else { b' ' });
                    i += 1;
                }
                continue;
            }
        }
        // Normal string literal
        if b[i] == b'"' {
            out.push(b' ');
            i += 1;
            while i < b.len() {
                if b[i] == b'\\' && i + 1 < b.len() {
                    out.push(b' ');
                    out.push(if b[i + 1] == b'\n' { b'\n' } else { b' ' });
                    i += 2;
                    continue;
                }
                let done = b[i] == b'"';
                out.push(if b[i] == b'\n' { b'\n' } else { b' ' });
                i += 1;
                if done {
                    break;
                }
            }
            continue;
        }
        // Char literal (distinguished from Rust lifetime `'a` by closing `'`)
        if b[i] == b'\'' {
            if i + 2 < b.len() && b[i + 1] == b'\\' {
                // Escaped char literal like `'\''`, `'\n'`, `'\x7f'`, `'\u{7b}'`
                let mut j = i + 2;
                while j < b.len() && j < i + 12 && b[j] != b'\'' && b[j] != b'\n' {
                    j += 1;
                }
                if j < b.len() && b[j] == b'\'' {
                    while i <= j {
                        out.push(b' ');
                        i += 1;
                    }
                    continue;
                }
            } else if i + 1 < b.len() {
                // Single UTF-8 scalar followed immediately by `'`
                if let Ok(rest) = std::str::from_utf8(&b[i + 1..]) {
                    if let Some(ch) = rest.chars().next() {
                        let clen = ch.len_utf8();
                        if ch != '\n' && i + 1 + clen < b.len() && b[i + 1 + clen] == b'\'' {
                            let end = i + 1 + clen;
                            while i <= end {
                                out.push(b' ');
                                i += 1;
                            }
                            continue;
                        }
                    }
                }
            }
        }
        out.push(b[i]);
        i += 1;
    }
    String::from_utf8_lossy(&out).into_owned()
}

fn strip_pub_fn_prefix(s: &str) -> Option<&str> {
    s.strip_prefix("pub const fn ")
        .or_else(|| s.strip_prefix("pub fn "))
}

/// Extract probeable top-level `pub fn` / `pub const fn` signatures from a Rust source file.
pub fn parse_rust_functions(module_path: &str, src: &str) -> Vec<RustFuncSig> {
    let masked = mask_rust_comments_and_literals(src);
    let mut out = Vec::new();
    let mut brace_depth = 0usize;
    let lines: Vec<&str> = masked.lines().collect();
    let mut i = 0;

    while i < lines.len() {
        let trimmed = lines[i].trim();
        let before_paren = trimmed.split('(').next().unwrap_or("");
        if brace_depth == 0
            && strip_pub_fn_prefix(trimmed).is_some()
            && !before_paren.contains('<')
        {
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
    let rest = strip_pub_fn_prefix(raw.trim())?;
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
    let masked = mask_rust_comments_and_literals(src);
    let mut out = Vec::new();
    let lines: Vec<&str> = masked.lines().collect();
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
            if strip_pub_fn_prefix(trimmed).is_some() && !before_paren.contains('<') {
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
                if let Some(rest) = strip_pub_fn_prefix(sig_buf.trim()) {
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
                            // Supports 0-arg `pub fn new() -> Self` as well as 1..=4 scalar args!
                            if ok && cparams.len() <= 4 {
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
         #[allow(warnings)]\n\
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
        let mut cases: Vec<(String, Vec<u8>)> = vec![
            ("empty".into(), vec![]),
            ("len1_ff".into(), b1),
            ("len34_signed_q8".into(), b34),
            ("len35_trailing".into(), b35),
            ("len68_two_blocks".into(), b68),
        ];
        for (mi, ms) in _mined_strs.iter().enumerate() {{
            cases.push((format!("mined_{{mi}}"), ms.as_bytes().to_vec()));
        }}
        for (tag, bytes) in &cases {{
            println!("CALL {{}} {}({{}})", call_id, tag);
            let r = catch_unwind(AssertUnwindSafe(|| {full_fn}(bytes.as_slice())));
            match r {{
                Ok(v) => println!("RET {{}} {{:?}}", call_id, v),
                Err(_) => println!("RET {{}} PANIC", call_id),
            }}
            call_id += 1;
        }}
"#,
                sig.name
            ));
        } else if sig.params.len() == 1 && sig.params[0].ty == RustType::ByteMutSlice {
            s.push_str(&format!(
                r#"        let mut cases: Vec<(String, Vec<u8>)> = vec![
            ("empty".into(), vec![]),
            ("len1_zero".into(), vec![0]),
            ("len1_ff".into(), vec![0xFF]),
            ("ascii_hello".into(), b"hello".to_vec()),
            ("utf8_crab".into(), "a🦀b".as_bytes().to_vec()),
        ];
        for (mi, ms) in _mined_strs.iter().enumerate() {{
            cases.push((format!("mined_{{mi}}"), ms.as_bytes().to_vec()));
        }}
        for (tag, bytes) in &cases {{
            let mut buf = bytes.clone();
            println!("CALL {{}} {}({{}})", call_id, tag);
            let r = catch_unwind(AssertUnwindSafe(|| {full_fn}(&mut buf)));
            match r {{
                Ok(v) => println!("RET {{}} {{:?}}:{{:?}}", call_id, v, buf),
                Err(_) => println!("RET {{}} PANIC", call_id),
            }}
            call_id += 1;
        }}
"#,
                sig.name
            ));
        } else if sig.params.len() == 1 && sig.params[0].ty == RustType::I32Slice {
            s.push_str(&format!(
                r#"        let cases: &[(&str, &[i32])] = &[
            ("empty", &[]),
            ("single_min", &[i32::MIN]),
            ("single_max", &[i32::MAX]),
            ("mixed", &[-1, 0, 1, 42]),
            ("overflow_pair", &[i32::MAX, i32::MAX]),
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
        } else if sig.params.len() == 1 && sig.params[0].ty == RustType::UsizeSlice {
            s.push_str(&format!(
                r#"        let cases: &[(&str, &[usize])] = &[
            ("empty", &[]),
            ("single_zero", &[0]),
            ("normal", &[1, 2, 3, 4]),
            ("max_pair", &[usize::MAX, 1]),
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
                    | RustType::Char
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
            s.push_str("        for iter in 0usize..80 {\n");
            for (idx, p) in sig.params.iter().enumerate() {
                let d = 1 + idx * 5;
                let expr = match p.ty {
                    RustType::Bool => format!("            let a{idx}: bool = (iter + {idx}) % 2 == 0;\n"),
                    RustType::Char => format!("            let a{idx}: char = ['\\0', 'a', 'Z', '0', 'é', '🦀', '\\n'][(iter / {d} + iter) % 7];\n"),
                    RustType::I8 => format!("            let a{idx}: i8 = if iter >= 64 && !_mined_ints.is_empty() {{ _mined_ints[(iter + {idx}) % _mined_ints.len()] as i8 }} else {{ [i8::MIN, -1, 0, 1, 16, i8::MAX - 1, i8::MAX][(iter / {d} + iter) % 7] }};\n"),
                    RustType::I16 => format!("            let a{idx}: i16 = if iter >= 64 && !_mined_ints.is_empty() {{ _mined_ints[(iter + {idx}) % _mined_ints.len()] as i16 }} else {{ [i16::MIN, -1, 0, 1, 256, i16::MAX - 1, i16::MAX][(iter / {d} + iter) % 7] }};\n"),
                    RustType::I32 => format!("            let a{idx}: i32 = if iter >= 64 && !_mined_ints.is_empty() {{ _mined_ints[(iter + {idx}) % _mined_ints.len()] as i32 }} else {{ [i32::MIN, -1, 0, 1, 4, 4096, i32::MAX - 2, i32::MAX][(iter / {d} + iter) % 8] }};\n"),
                    RustType::I64 => format!("            let a{idx}: i64 = if iter >= 64 && !_mined_ints.is_empty() {{ _mined_ints[(iter + {idx}) % _mined_ints.len()] }} else {{ [i64::MIN, -1, 0, 1, 4096, i64::MAX - 1, i64::MAX][(iter / {d} + iter) % 7] }};\n"),
                    RustType::U8 => format!("            let a{idx}: u8 = if iter >= 64 && !_mined_ints.is_empty() {{ _mined_ints[(iter + {idx}) % _mined_ints.len()] as u8 }} else {{ [0, 1, 2, 127, 128, 254, 255][(iter / {d} + iter) % 7] }};\n"),
                    RustType::U16 => format!("            let a{idx}: u16 = if iter >= 64 && !_mined_ints.is_empty() {{ _mined_ints[(iter + {idx}) % _mined_ints.len()] as u16 }} else {{ [0, 1, 0x3800, 0x3C00, 0x7BFF, 0x7C00, 0x7E00, 0xFFFF][(iter / {d} + iter) % 8] }};\n"),
                    RustType::U32 => format!("            let a{idx}: u32 = if iter >= 64 && !_mined_ints.is_empty() {{ _mined_ints[(iter + {idx}) % _mined_ints.len()] as u32 }} else {{ [0, 1, 2, 16, 4096, u32::MAX - 2, u32::MAX][(iter / {d} + iter) % 7] }};\n"),
                    RustType::U64 => format!("            let a{idx}: u64 = if iter >= 64 && !_mined_ints.is_empty() {{ _mined_ints[(iter + {idx}) % _mined_ints.len()] as u64 }} else {{ [0, 1, 16, 4096, u64::MAX - 1, u64::MAX][(iter / {d} + iter) % 6] }};\n"),
                    RustType::Usize => format!("            let a{idx}: usize = if iter >= 64 && !_mined_ints.is_empty() {{ _mined_ints[(iter + {idx}) % _mined_ints.len()] as usize }} else {{ [0, 1, 2, 16, 4096, usize::MAX - 1, usize::MAX][(iter / {d} + iter) % 7] }};\n"),
                    RustType::Isize => format!("            let a{idx}: isize = if iter >= 64 && !_mined_ints.is_empty() {{ _mined_ints[(iter + {idx}) % _mined_ints.len()] as isize }} else {{ [isize::MIN, -1, 0, 1, isize::MAX][(iter / {d} + iter) % 5] }};\n"),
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
        if cn == 0 {
            s.push_str("        let ctor_grids: &[[usize; 4]] = &[[0, 0, 0, 0]];\n        for cg in ctor_grids {\n");
        } else {
            s.push_str(
                "        let ctor_grids: &[[usize; 4]] = &[\n\
                    [0, 0, 0, 0], [1, 1, 1, 1], [2, 4, 3, 2], [3, 2, 4, 1], [4, 3, 2, 3]\n\
                ];\n\
                for cg in ctor_grids {\n",
            );
        }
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
            // Test each method starting from a fresh instance first (catches empty-state panics
            // like calling `pop`/`first`/`get` before any `push`!), then run boundary sweeps on `obj`.
            s.push_str(&format!(
                "            let mut fresh_inst = catch_unwind(AssertUnwindSafe(|| {ctor_unwrap})).ok().flatten();\n\
                 \x20           for iter in 0usize..24 {{\n"
            ));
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
                    RustType::ByteMutSlice => {
                        s.push_str(&format!(
                            "                let mut mb{k} = vec![0u8; (iter + {k}) % 5];\n"
                        ));
                        margs.push(format!("&mut mb{k}"));
                        mdesc.push(format!("mb{k}.len()"));
                    }
                    RustType::I32Slice => {
                        s.push_str(&format!(
                            "                let i32s{k}_opts: &[&[i32]] = &[&[], &[0], &[-1, 1], &[i32::MAX, 1]];\n\
                                             let m{k}: &[i32] = i32s{k}_opts[(iter + {k}) % 4];\n"
                        ));
                        margs.push(format!("m{k}"));
                        mdesc.push(format!("m{k}.len()"));
                    }
                    RustType::UsizeSlice => {
                        s.push_str(&format!(
                            "                let us{k}_opts: &[&[usize]] = &[&[], &[0], &[1, 2], &[usize::MAX]];\n\
                                             let m{k}: &[usize] = us{k}_opts[(iter + {k}) % 4];\n"
                        ));
                        margs.push(format!("m{k}"));
                        mdesc.push(format!("m{k}.len()"));
                    }
                    RustType::Char => {
                        s.push_str(&format!(
                            "                let m{k}: char = ['\\0', 'a', 'é', '🦀'][(iter + {k}) % 4];\n"
                        ));
                        margs.push(format!("m{k}"));
                        mdesc.push(format!("m{k}"));
                    }
                    RustType::StrSlice => {
                        s.push_str(&format!(
                            "                let str{k}_opts: &[&str] = &[\"\", \"a\", \"hello\", \"0\", \"🦀\"];\n\
                                             let m{k}: &str = str{k}_opts[(iter + {k}) % 5];\n"
                        ));
                        margs.push(format!("m{k}"));
                        mdesc.push(format!("m{k}"));
                    }
                    RustType::I64 => {
                        s.push_str(&format!(
                            "                let m{k}: i64 = [i64::MIN, -1, 0, 1, 4, i64::MAX][(iter / {d} + iter) % 6];\n"
                        ));
                        margs.push(format!("m{k}"));
                        mdesc.push(format!("m{k}"));
                    }
                    RustType::U64 => {
                        s.push_str(&format!(
                            "                let m{k}: u64 = [0, 1, 2, 4, u64::MAX][(iter / {d} + iter) % 5];\n"
                        ));
                        margs.push(format!("m{k}"));
                        mdesc.push(format!("m{k}"));
                    }
                    RustType::U8 => {
                        s.push_str(&format!(
                            "                let m{k}: u8 = [0, 1, 127, 255][(iter + {k}) % 4];\n"
                        ));
                        margs.push(format!("m{k}"));
                        mdesc.push(format!("m{k}"));
                    }
                    RustType::F64 => {
                        s.push_str(&format!(
                            "                let m{k}: f64 = [-1.0, 0.0, 1.0, 1000.0][(iter + {k}) % 4];\n"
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
                                 let target_ref = if iter == 0 {{ fresh_inst.as_mut().unwrap_or(&mut obj) }} else {{ &mut obj }};\n\
                                 let r = catch_unwind(AssertUnwindSafe(|| target_ref.{}({margs_s})));\n\
                                 match r {{\n\
                                     Ok(v) => println!(\"RET {{}} {{:?}}\", call_id, v),\n\
                                     Err(_) => println!(\"RET {{}} {panic_tag}\", call_id),\n\
                                 }}\n\
                                 call_id += 1;\n\
                             }}\n",
                imp.type_name, meth.name, meth.name
            ));
        }

        // Interleaved multi-method state-machine schedule (catches cross-method state bugs!)
        if imp.methods.len() >= 2 {
            s.push_str("            for step in 0usize..16 {\n                let iter = step;\n");
            s.push_str("                match step % ");
            s.push_str(&imp.methods.len().to_string());
            s.push_str(" {\n");
            for (mi, meth) in imp.methods.iter().enumerate() {
                let mn = meth.params.len();
                let panic_tag = if meth.fallible { "PANIC_FALLIBLE" } else { "PANIC" };
                s.push_str(&format!("                    {mi} => {{\n"));
                let mut margs = Vec::new();
                let mut mdesc = Vec::new();
                for (k, mp) in meth.params.iter().enumerate() {
                    let d = 1 + k * 3;
                    match mp.ty {
                        RustType::Usize => {
                            s.push_str(&format!("                        let m{k}: usize = [0, 1, 2, 3, 4, usize::MAX][(iter / {d} + iter) % 6];\n"));
                            margs.push(format!("m{k}"));
                            mdesc.push(format!("m{k}"));
                        }
                        RustType::U32 => {
                            s.push_str(&format!("                        let m{k}: u32 = [0, 1, 2, 4, u32::MAX][(iter + {k}) % 5];\n"));
                            margs.push(format!("m{k}"));
                            mdesc.push(format!("m{k}"));
                        }
                        RustType::I32 => {
                            s.push_str(&format!("                        let m{k}: i32 = [i32::MIN, -1, 0, 1, 4, i32::MAX][(iter + {k}) % 6];\n"));
                            margs.push(format!("m{k}"));
                            mdesc.push(format!("m{k}"));
                        }
                        RustType::I64 => {
                            s.push_str(&format!("                        let m{k}: i64 = [i64::MIN, -1, 0, 1, i64::MAX][(iter + {k}) % 5];\n"));
                            margs.push(format!("m{k}"));
                            mdesc.push(format!("m{k}"));
                        }
                        RustType::U64 => {
                            s.push_str(&format!("                        let m{k}: u64 = [0, 1, 4, u64::MAX][(iter + {k}) % 4];\n"));
                            margs.push(format!("m{k}"));
                            mdesc.push(format!("m{k}"));
                        }
                        RustType::U8 => {
                            s.push_str(&format!("                        let m{k}: u8 = [0, 1, 127, 255][(iter + {k}) % 4];\n"));
                            margs.push(format!("m{k}"));
                            mdesc.push(format!("m{k}"));
                        }
                        RustType::Bool => {
                            s.push_str(&format!("                        let m{k}: bool = (iter + {k}) % 2 == 0;\n"));
                            margs.push(format!("m{k}"));
                            mdesc.push(format!("m{k}"));
                        }
                        RustType::Char => {
                            s.push_str(&format!("                        let m{k}: char = ['\\0', 'a', 'é', '🦀'][(iter + {k}) % 4];\n"));
                            margs.push(format!("m{k}"));
                            mdesc.push(format!("m{k}"));
                        }
                        RustType::F32 => {
                            s.push_str(&format!("                        let m{k}: f32 = [-1.0, 0.0, 1.0, 1000.0][(iter + {k}) % 4];\n"));
                            margs.push(format!("m{k}"));
                            mdesc.push(format!("m{k}"));
                        }
                        RustType::F64 => {
                            s.push_str(&format!("                        let m{k}: f64 = [-1.0, 0.0, 1.0, 1000.0][(iter + {k}) % 4];\n"));
                            margs.push(format!("m{k}"));
                            mdesc.push(format!("m{k}"));
                        }
                        RustType::F32Slice => {
                            s.push_str(&format!("                        let s{k}: &[&[f32]] = &[&[], &[1.0], &[1.0, 2.0], &[1.0, 2.0, 3.0]]; let m{k} = s{k}[(iter + {k}) % 4];\n"));
                            margs.push(format!("m{k}"));
                            mdesc.push(format!("m{k}.len()"));
                        }
                        RustType::F32MutSlice => {
                            s.push_str(&format!("                        let mut mv{k} = vec![0.0f32; (iter + {k}) % 4];\n"));
                            margs.push(format!("&mut mv{k}"));
                            mdesc.push(format!("mv{k}.len()"));
                        }
                        RustType::ByteSlice => {
                            s.push_str(&format!("                        let b{k}: &[&[u8]] = &[&[], &[0u8], &[1, 2, 3]]; let m{k} = b{k}[(iter + {k}) % 3];\n"));
                            margs.push(format!("m{k}"));
                            mdesc.push(format!("m{k}.len()"));
                        }
                        RustType::ByteMutSlice => {
                            s.push_str(&format!("                        let mut mb{k} = vec![0u8; (iter + {k}) % 4];\n"));
                            margs.push(format!("&mut mb{k}"));
                            mdesc.push(format!("mb{k}.len()"));
                        }
                        RustType::I32Slice => {
                            s.push_str(&format!("                        let is{k}: &[&[i32]] = &[&[], &[0], &[-1, 1]]; let m{k} = is{k}[(iter + {k}) % 3];\n"));
                            margs.push(format!("m{k}"));
                            mdesc.push(format!("m{k}.len()"));
                        }
                        RustType::UsizeSlice => {
                            s.push_str(&format!("                        let us{k}: &[&[usize]] = &[&[], &[0], &[1, 2]]; let m{k} = us{k}[(iter + {k}) % 3];\n"));
                            margs.push(format!("m{k}"));
                            mdesc.push(format!("m{k}.len()"));
                        }
                        RustType::StrSlice => {
                            s.push_str(&format!("                        let st{k}: &[&str] = &[\"\", \"a\", \"🦀\"]; let m{k} = st{k}[(iter + {k}) % 3];\n"));
                            margs.push(format!("m{k}"));
                            mdesc.push(format!("m{k}"));
                        }
                        _ => {
                            s.push_str(&format!("                        let m{k} = 0;\n"));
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
                s.push_str(&format!(
                    "                        println!(\"CALL {{}} {}::{}#seq({{:?}} | {slots})\", call_id, &cg[..{cn}]{mdesc_s});\n\
                     \x20                       let r = catch_unwind(AssertUnwindSafe(|| obj.{}({margs_s})));\n\
                     \x20                       match r {{\n\
                     \x20                           Ok(v) => println!(\"RET {{}} {{:?}}\", call_id, v),\n\
                     \x20                           Err(_) => println!(\"RET {{}} {panic_tag}\", call_id),\n\
                     \x20                       }}\n\
                     \x20                       call_id += 1;\n\
                     \x20                   }}\n",
                    imp.type_name, meth.name, meth.name
                ));
            }
            s.push_str("                    _ => {}\n                }\n            }\n");
        }

        s.push_str("        }\n    }\n");
    }

    s.push_str("}\n");
    s
}

/// Section-aware `Cargo.toml` crate identifier parser (prefers `[lib] name`, then `[package] name`).
fn crate_ident_from_cargo_toml(repo: &Path) -> Result<String, String> {
    let raw = fs::read_to_string(repo.join("Cargo.toml"))
        .map_err(|e| format!("failed to read Cargo.toml: {e}"))?;
    let mut section = String::new();
    let mut pkg_name: Option<String> = None;
    let mut lib_name: Option<String> = None;
    for line in raw.lines() {
        let t = line.trim();
        if t.is_empty() || t.starts_with('#') {
            continue;
        }
        if t.starts_with('[') {
            section = t.to_string();
            continue;
        }
        if let Some(rest) = t.strip_prefix("name") {
            let rtrim = rest.trim_start();
            if let Some(rhs) = rtrim.strip_prefix('=') {
                let name = rhs
                    .split('#')
                    .next()
                    .unwrap_or("")
                    .trim()
                    .trim_matches('"')
                    .trim_matches('\'');
                if !name.is_empty() {
                    if section == "[lib]" {
                        lib_name = Some(name.replace('-', "_"));
                    } else if section == "[package]" {
                        pkg_name = Some(name.replace('-', "_"));
                    }
                }
            }
        }
    }
    lib_name
        .or(pkg_name)
        .ok_or_else(|| "could not detect [package] or [lib] name in Cargo.toml".into())
}

fn is_non_finite_rust_ret(val: &str) -> bool {
    if val.starts_with("NON_FINITE:") {
        return true;
    }
    matches!(
        val,
        "NaN"
            | "inf"
            | "-inf"
            | "Some(NaN)"
            | "Some(inf)"
            | "Some(-inf)"
            | "Ok(NaN)"
            | "Ok(inf)"
            | "Ok(-inf)"
    )
}

/// Run zero-test Rust differential (`debug` vs `--release` vs `-C overflow-checks=on`) probe inside OS sandbox.
pub fn run_rust_probe(
    repo_root: &Path,
    target_rs_files: &[PathBuf],
    shared_target_dir: Option<&Path>,
) -> Result<ProbeReport, String> {
    run_rust_probe_filtered(repo_root, target_rs_files, shared_target_dir, None)
}

/// Run zero-test Rust probe with optional function-name filter (used by `verso bdiff`).
pub fn run_rust_probe_filtered(
    repo_root: &Path,
    target_rs_files: &[PathBuf],
    shared_target_dir: Option<&Path>,
    only_funcs: Option<&BTreeSet<String>>,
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
        let mod_path = if rel == "src/lib.rs" || rel == "src/main.rs" {
            String::new()
        } else {
            let trimmed = rel.trim_start_matches("src/").trim_end_matches(".rs");
            let trimmed = trimmed.strip_suffix("/mod").unwrap_or(trimmed);
            trimmed.replace('/', "::")
        };
        let src = fs::read_to_string(&abs)
            .map_err(|e| format!("failed to read {}: {e}", abs.display()))?;
        for s in parse_rust_functions(&mod_path, &src) {
            if only_funcs.is_none_or(|flt| flt.contains(&s.name)) {
                sigs.push(s);
            }
        }
        for mut imp in parse_rust_impls(&mod_path, &src) {
            if let Some(flt) = only_funcs {
                imp.methods
                    .retain(|m| flt.contains(&format!("{}::{}", imp.type_name, m.name)));
            }
            if !imp.methods.is_empty() {
                impls.push(imp);
            }
        }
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
        let mut reported_panic_fn = BTreeSet::new();
        let mut reported_nan_fn = BTreeSet::new();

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

            for (inp, val) in parsed.completed.values() {
                let fname = inp
                    .split('(')
                    .next()
                    .unwrap_or("<fn>")
                    .split('#')
                    .next()
                    .unwrap_or("<fn>")
                    .to_string();
                if (val == "PANIC" || val == "PANIC_FALLIBLE")
                    && reported_panic_fn.insert(fname.clone())
                {
                    findings.push(ProbeFinding {
                        function: fname,
                        kind: "RUST_PANIC".into(),
                        input: inp.clone(),
                        detail: format!("panicked under {pname}"),
                    });
                } else if is_non_finite_rust_ret(val) && reported_nan_fn.insert(fname.clone()) {
                    findings.push(ProbeFinding {
                        function: fname,
                        kind: "NON_FINITE_OUTPUT".into(),
                        input: inp.clone(),
                        detail: format!("produced NaN/Inf on finite input under {pname}: {val}"),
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

        // Differential checks: (1) cargo_debug vs cargo_release AND (2) cargo_release_overflow vs cargo_release!
        let mut seen_div = BTreeSet::new();
        for (ref_name, cmp_name) in [
            ("cargo_debug", "cargo_release"),
            ("cargo_release_overflow", "cargo_release"),
        ] {
            if let (Some(a), Some(b)) = (
                runs.iter().find(|r| r.name == ref_name),
                runs.iter().find(|r| r.name == cmp_name),
            ) {
                for (&cid, (inp, va)) in &a.results {
                    if let Some((_, vb)) = b.results.get(&cid) {
                        if va != vb {
                            let fname = inp
                                .split('(')
                                .next()
                                .unwrap_or("<fn>")
                                .split('#')
                                .next()
                                .unwrap_or("<fn>")
                                .to_string();
                            if seen_div.insert(fname.clone()) {
                                findings.push(ProbeFinding {
                                    function: fname,
                                    kind: "RUST_RELEASE_DIVERGENCE".into(),
                                    input: inp.clone(),
                                    detail: format!(
                                        "{ref_name}={va} vs {cmp_name}={vb} (silent release overflow/assertion divergence)"
                                    ),
                                });
                            }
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rust_parser_handles_braces_in_literals_const_fn_and_zero_arg_new() {
        let src = r####"
            /* nested /* comment with { */ */
            pub const fn add_one(x: i32) -> i32 {
                let _s = "unbalanced {";
                let _r = r#"raw { string"#;
                let _c = '{';
                x.saturating_add(1)
            }
            pub struct Counter { n: usize }
            impl Counter {
                pub fn new() -> Self { Self { n: 0 } }
                pub fn inc(&mut self, delta: usize) -> usize {
                    self.n = self.n.saturating_add(delta);
                    self.n
                }
                pub fn get(&self) -> usize { self.n }
            }
            pub fn after_impl(b: &mut [u8]) -> usize { b.len() }
        "####;
        let fns = parse_rust_functions("", src);
        let fn_names: Vec<&str> = fns.iter().map(|f| f.name.as_str()).collect();
        assert_eq!(fn_names, vec!["add_one", "after_impl"]);

        let imps = parse_rust_impls("", src);
        assert_eq!(imps.len(), 1);
        assert_eq!(imps[0].type_name, "Counter");
        assert!(imps[0].ctor_params.is_empty());
        assert_eq!(imps[0].methods.len(), 2);
    }
}

