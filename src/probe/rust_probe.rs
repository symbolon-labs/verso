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

fn strip_rust_ref_lifetime(raw: &str) -> String {
    let s = raw.trim();
    if let Some(after_amp) = s.strip_prefix('&') {
        let after_amp = after_amp.trim_start();
        if let Some(after_quote) = after_amp.strip_prefix('\'') {
            let lt_len = after_quote
                .bytes()
                .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
                .count();
            if &after_quote[..lt_len] == "static" {
                return s.to_string();
            }
            let rest = &after_quote[lt_len..];
            return format!("&{}", rest.trim_start());
        }
    }
    s.to_string()
}

fn split_top_level(s: &str, sep: char) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut start = 0usize;
    let mut angle = 0usize;
    let mut paren = 0usize;
    let mut bracket = 0usize;
    for (idx, ch) in s.char_indices() {
        match ch {
            '<' => angle += 1,
            '>' => angle = angle.saturating_sub(1),
            '(' => paren += 1,
            ')' => paren = paren.saturating_sub(1),
            '[' => bracket += 1,
            ']' => bracket = bracket.saturating_sub(1),
            c if c == sep && angle == 0 && paren == 0 && bracket == 0 => {
                parts.push(&s[start..idx]);
                start = idx + ch.len_utf8();
            }
            _ => {}
        }
    }
    if start <= s.len() {
        parts.push(&s[start..]);
    }
    parts
}

fn find_matching_paren(s: &str, open: usize) -> Option<usize> {
    let mut depth = 0usize;
    for (rel, ch) in s[open..].char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return Some(open + rel);
                }
            }
            _ => {}
        }
    }
    None
}

fn split_where_clause(s: &str) -> (&str, &str) {
    let b = s.as_bytes();
    let mut i = 0usize;
    while i + 5 <= b.len() {
        if &b[i..i + 5] == b"where" {
            let before_ok = i == 0 || !(b[i - 1].is_ascii_alphanumeric() || b[i - 1] == b'_');
            let after_ok = i + 5 == b.len()
                || !(b[i + 5].is_ascii_alphanumeric() || b[i + 5] == b'_');
            if before_ok && after_ok {
                return (s[..i].trim(), s[i + 5..].trim());
            }
        }
        i += 1;
    }
    (s.trim(), "")
}

fn is_rust_ident(s: &str) -> bool {
    !s.is_empty()
        && (s.as_bytes()[0].is_ascii_alphabetic() || s.as_bytes()[0] == b'_')
        && s.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

/// Parse `<...>` and optional `where ...` generic parameters into `(RustType, allows_ref_param)`.
/// Supports lifetime params and `AsRef<str>` / `Into<String>` / `AsRef<[u8]>` type bounds.
fn parse_rust_generic_bounds(
    raw_name: &str,
    where_clause: &str,
) -> Option<BTreeMap<String, (RustType, bool)>> {
    let mut raw_bounds: BTreeMap<String, Vec<String>> = BTreeMap::new();
    if let Some(lt) = raw_name.find('<') {
        let gt = raw_name.rfind('>')?;
        if gt <= lt {
            return None;
        }
        let inner = raw_name[lt + 1..gt].trim();
        for part in split_top_level(inner, ',') {
            let p = part.trim();
            if p.is_empty() {
                continue;
            }
            if p.starts_with('\'') {
                // Lifetime param `'a` or `'a: 'b`
                continue;
            }
            if p.starts_with("const ") {
                return None;
            }
            let (tname, bstr) = match p.split_once(':') {
                Some((n, b)) => (n.trim(), Some(b.trim())),
                None => (p, None),
            };
            if !is_rust_ident(tname) {
                return None;
            }
            let entry = raw_bounds.entry(tname.to_string()).or_default();
            if let Some(b) = bstr {
                for tok in split_top_level(b, '+') {
                    let tk = tok.trim();
                    if !tk.is_empty() {
                        entry.push(tk.to_string());
                    }
                }
            }
        }
    }

    if !where_clause.trim().is_empty() {
        for pred in split_top_level(where_clause, ',') {
            let p = pred.trim();
            if p.is_empty() {
                continue;
            }
            let (lhs, rhs) = p.split_once(':')?;
            let lhs = lhs.trim();
            if lhs.starts_with('\'') {
                continue;
            }
            let entry = raw_bounds.get_mut(lhs)?;
            for tok in split_top_level(rhs, '+') {
                let tk = tok.trim();
                if !tk.is_empty() {
                    entry.push(tk.to_string());
                }
            }
        }
    }

    let mut out = BTreeMap::new();
    for (tname, bounds) in raw_bounds {
        let mut resolved: Option<RustType> = None;
        let mut allows_unsized = false;
        let mut saw_into_string = false;
        for b in bounds {
            let norm = b.replace(' ', "");
            if norm.starts_with('\'') {
                continue;
            }
            match norm.as_str() {
                "?Sized" => allows_unsized = true,
                "Sized" | "Send" | "Sync" | "Debug" | "Clone" | "Copy" | "PartialEq" | "Eq"
                | "Hash" => {}
                "AsRef<str>"
                | "std::convert::AsRef<str>"
                | "core::convert::AsRef<str>" => {
                    if let Some(ref prev) = resolved {
                        if *prev != RustType::StrSlice {
                            return None;
                        }
                    }
                    resolved = Some(RustType::StrSlice);
                }
                "Into<String>"
                | "std::convert::Into<String>"
                | "core::convert::Into<String>" => {
                    if let Some(ref prev) = resolved {
                        if *prev != RustType::StrSlice {
                            return None;
                        }
                    }
                    resolved = Some(RustType::StrSlice);
                    saw_into_string = true;
                }
                "AsRef<[u8]>"
                | "std::convert::AsRef<[u8]>"
                | "core::convert::AsRef<[u8]>" => {
                    if let Some(ref prev) = resolved {
                        if *prev != RustType::ByteSlice {
                            return None;
                        }
                    }
                    resolved = Some(RustType::ByteSlice);
                }
                _ => return None,
            }
        }
        let rty = resolved?;
        out.insert(tname, (rty, allows_unsized && !saw_into_string));
    }
    Some(out)
}

fn is_lifetime_only_generics(before_paren: &str) -> bool {
    let Some(lt) = before_paren.find('<') else {
        return true;
    };
    let Some(gt) = before_paren.rfind('>') else {
        return false;
    };
    if gt <= lt {
        return false;
    }
    let inner = before_paren[lt + 1..gt].trim();
    if inner.is_empty() {
        return false;
    }
    inner.split(',').all(|part| {
        let p = part.trim();
        if p.is_empty() {
            return true;
        }
        p.split([':', '+']).all(|tok| {
            let tk = tok.trim();
            tk.starts_with('\'')
                && tk.len() > 1
                && tk[1..]
                    .chars()
                    .all(|c| c.is_ascii_alphanumeric() || c == '_')
        })
    })
}

fn has_skip_cfg_attr(lines: &[&str], idx: usize) -> bool {
    let mut k = idx;
    while k > 0 {
        k -= 1;
        let t = lines[k].trim();
        if t.is_empty() {
            continue;
        }
        if t.starts_with("#[") {
            if t.starts_with("#[cfg(") && !t.contains("not(test)") {
                return true;
            }
            continue;
        }
        break;
    }
    false
}

fn parse_self_receiver(pstr: &str) -> Option<(bool, &str)> {
    let s = pstr.strip_prefix('&')?.trim_start();
    let s = if let Some(after_q) = s.strip_prefix('\'') {
        after_q
            .trim_start_matches(|c: char| c.is_ascii_alphanumeric() || c == '_')
            .trim_start()
    } else {
        s
    };
    let (is_mut, rest) = if let Some(r) = s.strip_prefix("mut") {
        if r.starts_with(|c: char| c.is_whitespace()) {
            (true, r.trim_start())
        } else {
            return None;
        }
    } else {
        (false, s)
    };
    let rest = rest.strip_prefix("self")?;
    if !rest.is_empty()
        && !rest.starts_with(',')
        && !rest.starts_with(|c: char| c.is_whitespace())
    {
        return None;
    }
    Some((is_mut, rest.trim_start().trim_start_matches(',').trim()))
}

fn is_rust_scalar(ty: &RustType) -> bool {
    matches!(
        ty,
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
}

fn rust_sig_supported(params: &[RustParam]) -> bool {
    if params.is_empty() || params.len() > 6 {
        return false;
    }
    if params.iter().all(|p| is_rust_scalar(&p.ty)) {
        return true;
    }
    match params {
        [a] => matches!(
            a.ty,
            RustType::F32MutSlice
                | RustType::F32Slice
                | RustType::StrSlice
                | RustType::ByteSlice
                | RustType::ByteMutSlice
                | RustType::I32Slice
                | RustType::UsizeSlice
        ),
        [a, b] => matches!(
            (&a.ty, &b.ty),
            (RustType::F32Slice, RustType::F32Slice)
                | (RustType::F32MutSlice, RustType::F32Slice)
                | (RustType::StrSlice, RustType::StrSlice)
                | (RustType::ByteSlice, RustType::ByteSlice)
                | (RustType::ByteSlice, RustType::ByteMutSlice)
                | (RustType::ByteMutSlice, RustType::ByteSlice)
        ) || (matches!(a.ty, RustType::StrSlice | RustType::ByteSlice) && is_rust_scalar(&b.ty)),
        [a, b, c, d, e] => {
            a.ty == RustType::F32Slice
                && b.ty == RustType::F32Slice
                && c.ty == RustType::F32Slice
                && d.ty == RustType::F32
                && e.ty == RustType::F32MutSlice
        }
        _ => false,
    }
}

fn is_private_type_def_in_file(masked: &str, tname: &str) -> bool {
    let mut saw_pub = false;
    let mut saw_priv = false;
    for line in masked.lines() {
        let t = line.trim();
        for kw in ["struct ", "enum "] {
            let pub_pat = format!("pub {kw}{tname}");
            if let Some(rest) = t.strip_prefix(&pub_pat) {
                if rest.is_empty()
                    || rest.starts_with(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                {
                    saw_pub = true;
                }
            }
            let priv_pat = format!("{kw}{tname}");
            if let Some(rest) = t.strip_prefix(&priv_pat) {
                if rest.is_empty()
                    || rest.starts_with(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                {
                    saw_priv = true;
                }
            }
            if t.starts_with("pub(") && t.contains(&priv_pat) {
                saw_priv = true;
            }
        }
    }
    saw_priv && !saw_pub
}

fn parse_rust_type(raw: &str) -> Option<RustType> {
    let t = strip_rust_ref_lifetime(raw).replace(' ', "");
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
        "&str" | "implAsRef<str>" | "implInto<String>" => Some(RustType::StrSlice),
        "&[u8]" | "implAsRef<[u8]>" => Some(RustType::ByteSlice),
        "&mut[u8]" => Some(RustType::ByteMutSlice),
        "&[i32]" => Some(RustType::I32Slice),
        "&[usize]" => Some(RustType::UsizeSlice),
        "&[f32]" => Some(RustType::F32Slice),
        "&mut[f32]" => Some(RustType::F32MutSlice),
        _ => None,
    }
}

fn parse_rust_type_with_generics(
    raw: &str,
    generics: &BTreeMap<String, (RustType, bool)>,
    used: &mut BTreeSet<String>,
) -> Option<RustType> {
    if let Some(ty) = parse_rust_type(raw) {
        return Some(ty);
    }
    let stripped = strip_rust_ref_lifetime(raw);
    let s = stripped.trim();
    if let Some(after_amp) = s.strip_prefix('&') {
        let inner = after_amp.trim();
        if inner.starts_with("mut ") || inner == "mut" {
            return None;
        }
        let (ty, allows_ref) = generics.get(inner)?;
        if !allows_ref {
            return None;
        }
        used.insert(inner.to_string());
        return Some(ty.clone());
    }
    let (ty, _) = generics.get(s)?;
    used.insert(s.to_string());
    Some(ty.clone())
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
        if brace_depth == 0
            && strip_pub_fn_prefix(trimmed).is_some()
            && !has_skip_cfg_attr(&lines, i)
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
    let close = find_matching_paren(rest, open)?;
    let raw_name = rest[..open].trim();
    let name = raw_name.split('<').next().unwrap_or("").trim();
    if name.is_empty() || !name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
        return None;
    }
    let params_str = rest[open + 1..close].trim();
    if params_str.contains("self") {
        return None;
    }
    let after = rest[close + 1..].trim();
    let brace = after.find('{')?;
    let (ret_raw, where_clause) = split_where_clause(&after[..brace]);
    let generics = parse_rust_generic_bounds(raw_name, where_clause)?;

    let ret_part = ret_raw
        .trim()
        .strip_prefix("->")
        .map(str::trim)
        .unwrap_or("()");
    let fallible = ret_part.starts_with("Option<")
        || ret_part.starts_with("Result<")
        || ret_part.contains("Result<");

    let mut params = Vec::new();
    let mut used_generics = BTreeSet::new();
    if !params_str.is_empty() {
        for part in split_top_level(params_str, ',') {
            let part = part.trim();
            if part.is_empty() {
                continue;
            }
            let (_pname, pty) = part.split_once(':')?;
            let ty = parse_rust_type_with_generics(pty, &generics, &mut used_generics)?;
            params.push(RustParam { ty });
        }
    }
    if used_generics.len() != generics.len() {
        return None;
    }
    if !rust_sig_supported(&params) {
        return None;
    }
    Some(RustFuncSig {
        module_path: module_path.to_string(),
        name: name.to_string(),
        params,
        fallible,
    })
}

fn parse_inherent_impl_type_name(trimmed: &str) -> Option<String> {
    if !trimmed.starts_with("impl") || trimmed.contains(" for ") {
        return None;
    }
    let after_impl = trimmed.strip_prefix("impl")?.trim_start();
    let (rest, had_generics) = if after_impl.starts_with('<') {
        let mut depth = 0usize;
        let mut close_idx = None;
        for (idx, ch) in after_impl.char_indices() {
            match ch {
                '<' => depth += 1,
                '>' => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        close_idx = Some(idx);
                        break;
                    }
                }
                _ => {}
            }
        }
        let close = close_idx?;
        if !is_lifetime_only_generics(&after_impl[..=close]) {
            return None;
        }
        (after_impl[close + 1..].trim_start(), true)
    } else if trimmed.starts_with("impl ") {
        (after_impl, false)
    } else {
        return None;
    };
    let head = rest.split('{').next().unwrap_or("").trim();
    let (head, where_c) = split_where_clause(head);
    if !where_c.is_empty() {
        return None;
    }
    let (tname, targ) = match head.find('<') {
        Some(lt) => (head[..lt].trim(), Some(&head[lt..])),
        None => (head.trim(), None),
    };
    if let Some(ta) = targ {
        if !is_lifetime_only_generics(ta) {
            return None;
        }
    } else if had_generics {
        return None;
    }
    if !tname.is_empty()
        && tname.chars().next().is_some_and(|c| c.is_ascii_uppercase())
        && tname.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
    {
        Some(tname.to_string())
    } else {
        None
    }
}

/// Extract stateless associated `pub fn`s inside inherent `impl Type` / `impl<'a> Type<'a>` blocks
/// (e.g. `Document::parse(&str)`, `FileFormat::from_bytes(&[u8])`, `Cron::parse(&str)`).
/// Returns `(type_name, RustFuncSig)` with `sig.module_path` set to `[module_path::]TypeName`.
pub fn parse_rust_assoc_functions(module_path: &str, src: &str) -> Vec<(String, RustFuncSig)> {
    let masked = mask_rust_comments_and_literals(src);
    let mut out = Vec::new();
    let lines: Vec<&str> = masked.lines().collect();
    let mut brace_depth = 0usize;
    let mut active_impl: Option<String> = None;

    for (i, &line) in lines.iter().enumerate() {
        let trimmed = line.trim();
        if brace_depth == 0 {
            if let Some(tname) = parse_inherent_impl_type_name(trimmed) {
                if !has_skip_cfg_attr(&lines, i) && !is_private_type_def_in_file(&masked, &tname) {
                    active_impl = Some(tname);
                }
            }
        } else if brace_depth == 1 {
            if let Some(ref tname) = active_impl {
                if strip_pub_fn_prefix(trimmed).is_some() && !has_skip_cfg_attr(&lines, i) {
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
                    let assoc_mod = if module_path.is_empty() {
                        tname.clone()
                    } else {
                        format!("{module_path}::{tname}")
                    };
                    if let Some(sig) = try_parse_rust_fn(&assoc_mod, &sig_buf) {
                        out.push((tname.clone(), sig));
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
                        active_impl = None;
                    }
                }
                _ => {}
            }
        }
    }
    out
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
                && !has_skip_cfg_attr(&lines, i)
                && !is_private_type_def_in_file(&masked, tname)
            {
                active_impl = Some(tname.to_string());
                ctor = None;
                methods.clear();
            }
        } else if brace_depth == 1
            && active_impl.is_some()
            && strip_pub_fn_prefix(trimmed).is_some()
            && !has_skip_cfg_attr(&lines, i)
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
                if let Some(rest) = strip_pub_fn_prefix(sig_buf.trim()) {
                    if let Some(open) = rest.find('(') {
                        if let Some(close) = find_matching_paren(rest, open) {
                            let raw_mname = rest[..open].trim();
                            let mname = raw_mname.split('<').next().unwrap_or("").trim();
                            let pstr = rest[open + 1..close].trim();
                            let after = rest[close + 1..].trim();
                            let before_brace = after.split('{').next().unwrap_or("").trim();
                            let (ret_raw, where_c) = split_where_clause(before_brace);
                            let ret_part = ret_raw
                                .trim()
                                .strip_prefix("->")
                                .map(str::trim)
                                .unwrap_or("()");

                            if let Some(generics) = parse_rust_generic_bounds(raw_mname, where_c) {
                                let tname_ref = active_impl.as_deref().unwrap_or("");
                                if mname == "new" && !pstr.contains("self") && generics.is_empty() {
                                    let mut cparams = Vec::new();
                                    let mut ok = true;
                                    for part in split_top_level(pstr, ',') {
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
                                    let ret_kind = if ret_part == "Self" || ret_part == tname_ref {
                                        Some(CtorRetKind::Direct)
                                    } else if ret_part == "Option<Self>"
                                        || ret_part == format!("Option<{tname_ref}>")
                                    {
                                        Some(CtorRetKind::Option)
                                    } else if ret_part.starts_with("Result<Self")
                                        || ret_part.starts_with(&format!("Result<{tname_ref}"))
                                    {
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
                                } else if let Some((is_mut, rest_p)) = parse_self_receiver(pstr) {
                                    let mut mparams = Vec::new();
                                    let mut used_g = BTreeSet::new();
                                    let mut ok = true;
                                    if !rest_p.is_empty() {
                                        for part in split_top_level(rest_p, ',') {
                                            let part = part.trim();
                                            if part.is_empty() {
                                                continue;
                                            }
                                            if let Some((_, pty)) = part.split_once(':') {
                                                if let Some(ty) = parse_rust_type_with_generics(
                                                    pty,
                                                    &generics,
                                                    &mut used_g,
                                                ) {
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
                                    if ok && used_g.len() == generics.len() && mparams.len() <= 5 {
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
    as_main: bool,
) -> String {
    let mut s = String::new();
    let entry_hdr = if as_main {
        "#[allow(warnings)]\nfn main() {\n"
    } else {
        "#[test]\n#[allow(warnings)]\nfn verso_auto_probe_all() {\n"
    };
    s.push_str(&format!(
        "use std::panic::{{catch_unwind, AssertUnwindSafe}};\n\n\
         struct _VersoWrap<'a, T>(&'a T);\n\
         trait _VersoFmtDebug {{ fn _verso_fmt(&self) -> String; }}\n\
         impl<T: std::fmt::Debug> _VersoFmtDebug for &_VersoWrap<'_, T> {{\n\
             fn _verso_fmt(&self) -> String {{ format!(\"{{:?}}\", self.0) }}\n\
         }}\n\
         trait _VersoFmtFallback {{ fn _verso_fmt(&self) -> String; }}\n\
         impl<T> _VersoFmtFallback for _VersoWrap<'_, T> {{\n\
             fn _verso_fmt(&self) -> String {{ \"OK\".to_string() }}\n\
         }}\n\n\
         {entry_hdr}"
    ));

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
        let disp_name = if sig.module_path.is_empty() {
            sig.name.as_str().to_string()
        } else {
            format!("{}::{}", sig.module_path, sig.name)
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
                disp_name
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
            let r = catch_unwind(AssertUnwindSafe(|| {{ let _v = {full_fn}(vals); (&_VersoWrap(&_v))._verso_fmt() }}));
            match r {{
                Ok(v) => println!("RET {{}} {{}}", call_id, v),
                Err(_) => println!("RET {{}} PANIC", call_id),
            }}
            call_id += 1;
        }}
"#,
                disp_name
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
            let r = catch_unwind(AssertUnwindSafe(|| {{ let _v = {full_fn}(val.as_str()); (&_VersoWrap(&_v))._verso_fmt() }}));
            match r {{
                Ok(v) => println!("RET {{}} {{}}", call_id, v),
                Err(_) => println!("RET {{}} PANIC", call_id),
            }}
            call_id += 1;
        }}
"#,
                disp_name
            ));
        } else if sig.params.len() == 2
            && sig.params[0].ty == RustType::StrSlice
            && sig.params[1].ty == RustType::StrSlice
        {
            s.push_str(&format!(
                r#"        let base_cases: &[&str] = &[
            "", " ", "a", "*", "?", "/", "a/b", "é", "🦀", "a🦀b", "0", "-1",
        ];
        let mut all_s: Vec<String> = base_cases.iter().map(|x| x.to_string()).collect();
        for ms in _mined_strs.iter().take(6) {{
            all_s.push(ms.to_string());
        }}
        for a in &all_s {{
            for b in &all_s {{
                println!("CALL {{}} {}({{:?}}, {{:?}})", call_id, a, b);
                let r = catch_unwind(AssertUnwindSafe(|| {{ let _v = {full_fn}(a.as_str(), b.as_str()); (&_VersoWrap(&_v))._verso_fmt() }}));
                match r {{
                    Ok(v) => println!("RET {{}} {{}}", call_id, v),
                    Err(_) => println!("RET {{}} PANIC", call_id),
                }}
                call_id += 1;
            }}
        }}
"#,
                disp_name
            ));
        } else if sig.params.len() == 2
            && sig.params[0].ty == RustType::StrSlice
            && is_rust_scalar(&sig.params[1].ty)
        {
            let scalar_arr = rust_scalar_array_expr(&sig.params[1].ty);
            s.push_str(&format!(
                r#"        let base_cases: &[&str] = &[
            "", " ", "a", "hello", "é", "🦀", "a🦀b", "ééé", "0", "-1",
        ];
        let mut all_s: Vec<String> = base_cases.iter().map(|x| x.to_string()).collect();
        for ms in _mined_strs.iter().take(6) {{
            all_s.push(ms.to_string());
            all_s.push(format!("{{ms}}🦀"));
        }}
        let svals = {scalar_arr};
        for a in &all_s {{
            for &b in &svals {{
                println!("CALL {{}} {}({{:?}}, {{:?}})", call_id, a, b);
                let r = catch_unwind(AssertUnwindSafe(|| {{ let _v = {full_fn}(a.as_str(), b); (&_VersoWrap(&_v))._verso_fmt() }}));
                match r {{
                    Ok(v) => println!("RET {{}} {{}}", call_id, v),
                    Err(_) => println!("RET {{}} PANIC", call_id),
                }}
                call_id += 1;
            }}
        }}
"#,
                disp_name
            ));
        } else if sig.params.len() == 2
            && sig.params[0].ty == RustType::ByteSlice
            && sig.params[1].ty == RustType::ByteSlice
        {
            s.push_str(&format!(
                r#"        let mut cases: Vec<(String, Vec<u8>)> = vec![
            ("empty".into(), vec![]),
            ("zero".into(), vec![0]),
            ("a".into(), b"a".to_vec()),
            ("hello".into(), b"hello".to_vec()),
            ("utf8".into(), "a🦀b".as_bytes().to_vec()),
            ("hi_bytes".into(), vec![0xFF, 0x00, 0x7F, 0x80]),
        ];
        for (mi, ms) in _mined_strs.iter().take(6).enumerate() {{
            cases.push((format!("m{{mi}}"), ms.as_bytes().to_vec()));
        }}
        for (t0, b0) in &cases {{
            for (t1, b1) in &cases {{
                println!("CALL {{}} {}({{}}, {{}})", call_id, t0, t1);
                let r = catch_unwind(AssertUnwindSafe(|| {{ let _v = {full_fn}(b0.as_slice(), b1.as_slice()); (&_VersoWrap(&_v))._verso_fmt() }}));
                match r {{
                    Ok(v) => println!("RET {{}} {{}}", call_id, v),
                    Err(_) => println!("RET {{}} PANIC", call_id),
                }}
                call_id += 1;
            }}
        }}
"#,
                disp_name
            ));
        } else if sig.params.len() == 2
            && ((sig.params[0].ty == RustType::ByteSlice
                && sig.params[1].ty == RustType::ByteMutSlice)
                || (sig.params[0].ty == RustType::ByteMutSlice
                    && sig.params[1].ty == RustType::ByteSlice))
        {
            let src_first = sig.params[0].ty == RustType::ByteSlice;
            let dst_lens = if sig.fallible {
                "&[0usize, 1, 4, 16, 64, 256]"
            } else {
                "&[256usize]"
            };
            let call_line = if src_first {
                format!("{full_fn}(src.as_slice(), &mut dst)")
            } else {
                format!("{full_fn}(&mut dst, src.as_slice())")
            };
            s.push_str(&format!(
                r#"        let mut cases: Vec<(String, Vec<u8>)> = vec![
            ("empty".into(), vec![]),
            ("zero".into(), vec![0]),
            ("len1_ff".into(), vec![0xFF]),
            ("hello".into(), b"hello".to_vec()),
            ("utf8".into(), "a🦀b".as_bytes().to_vec()),
            ("hi_bytes".into(), vec![0xFF, 0x00, 0x7F, 0x80]),
        ];
        for (mi, ms) in _mined_strs.iter().take(8).enumerate() {{
            let mut b = ms.as_bytes().to_vec();
            b.truncate(48);
            cases.push((format!("m{{mi}}"), b));
        }}
        let dst_lens: &[usize] = {dst_lens};
        for (tag, src) in &cases {{
            for &dlen in dst_lens {{
                let mut dst = vec![0u8; dlen];
                println!("CALL {{}} {}({{}}, dst={{}})", call_id, tag, dlen);
                let r = catch_unwind(AssertUnwindSafe(|| {{ let _v = {call_line}; (&_VersoWrap(&_v))._verso_fmt() }}));
                match r {{
                    Ok(v) => println!("RET {{}} {{}}", call_id, v),
                    Err(_) => println!("RET {{}} PANIC", call_id),
                }}
                call_id += 1;
            }}
        }}
"#,
                disp_name
            ));
        } else if sig.params.len() == 2
            && sig.params[0].ty == RustType::ByteSlice
            && is_rust_scalar(&sig.params[1].ty)
        {
            let scalar_arr = rust_scalar_array_expr(&sig.params[1].ty);
            s.push_str(&format!(
                r#"        let mut cases: Vec<(String, Vec<u8>)> = vec![
            ("empty".into(), vec![]),
            ("zero".into(), vec![0]),
            ("len1_ff".into(), vec![0xFF]),
            ("hello".into(), b"hello".to_vec()),
            ("utf8".into(), "a🦀b".as_bytes().to_vec()),
        ];
        for (mi, ms) in _mined_strs.iter().take(6).enumerate() {{
            cases.push((format!("m{{mi}}"), ms.as_bytes().to_vec()));
        }}
        let svals = {scalar_arr};
        for (tag, src) in &cases {{
            for &b in &svals {{
                println!("CALL {{}} {}({{}}, {{:?}})", call_id, tag, b);
                let r = catch_unwind(AssertUnwindSafe(|| {{ let _v = {full_fn}(src.as_slice(), b); (&_VersoWrap(&_v))._verso_fmt() }}));
                match r {{
                    Ok(v) => println!("RET {{}} {{}}", call_id, v),
                    Err(_) => println!("RET {{}} PANIC", call_id),
                }}
                call_id += 1;
            }}
        }}
"#,
                disp_name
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
            let r = catch_unwind(AssertUnwindSafe(|| {{ let _v = {full_fn}(a, b); (&_VersoWrap(&_v))._verso_fmt() }}));
            match r {{
                Ok(v) => println!("RET {{}} {{}}", call_id, v),
                Err(_) => println!("RET {{}} PANIC", call_id),
            }}
            call_id += 1;
        }}
"#,
                disp_name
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
                disp_name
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
            let r = catch_unwind(AssertUnwindSafe(|| {{ let _v = {full_fn}(bytes.as_slice()); (&_VersoWrap(&_v))._verso_fmt() }}));
            match r {{
                Ok(v) => println!("RET {{}} {{}}", call_id, v),
                Err(_) => println!("RET {{}} PANIC", call_id),
            }}
            call_id += 1;
        }}
"#,
                disp_name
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
            let r = catch_unwind(AssertUnwindSafe(|| {{ let _v = {full_fn}(&mut buf); (&_VersoWrap(&_v))._verso_fmt() }}));
            match r {{
                Ok(v) => println!("RET {{}} {{}}:{{:?}}", call_id, v, buf),
                Err(_) => println!("RET {{}} PANIC", call_id),
            }}
            call_id += 1;
        }}
"#,
                disp_name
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
            let r = catch_unwind(AssertUnwindSafe(|| {{ let _v = {full_fn}(vals); (&_VersoWrap(&_v))._verso_fmt() }}));
            match r {{
                Ok(v) => println!("RET {{}} {{}}", call_id, v),
                Err(_) => println!("RET {{}} PANIC", call_id),
            }}
            call_id += 1;
        }}
"#,
                disp_name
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
            let r = catch_unwind(AssertUnwindSafe(|| {{ let _v = {full_fn}(vals); (&_VersoWrap(&_v))._verso_fmt() }}));
            match r {{
                Ok(v) => println!("RET {{}} {{}}", call_id, v),
                Err(_) => println!("RET {{}} PANIC", call_id),
            }}
            call_id += 1;
        }}
"#,
                disp_name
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
                disp_name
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
                             let r = catch_unwind(AssertUnwindSafe(|| {{ let _v = {full_fn}({args}); (&_VersoWrap(&_v))._verso_fmt() }}));\n\
                             match r {{\n\
                                 Ok(v) => println!(\"RET {{}} {{}}\", call_id, v),\n\
                                 Err(_) => println!(\"RET {{}} PANIC\", call_id),\n\
                             }}\n\
                             call_id += 1;\n\
                         }}\n",
                disp_name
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
                                 let r = catch_unwind(AssertUnwindSafe(|| {{ let _v = target_ref.{}({margs_s}); (&_VersoWrap(&_v))._verso_fmt() }}));\n\
                                 match r {{\n\
                                     Ok(v) => println!(\"RET {{}} {{}}\", call_id, v),\n\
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
                     \x20                       let r = catch_unwind(AssertUnwindSafe(|| {{ let _v = obj.{}({margs_s}); (&_VersoWrap(&_v))._verso_fmt() }}));\n\
                     \x20                       match r {{\n\
                     \x20                           Ok(v) => println!(\"RET {{}} {{}}\", call_id, v),\n\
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

/// Section-aware `Cargo.toml` package name parser (preserves hyphens for `cargo -p <name>`).
fn package_name_from_cargo_toml(repo: &Path) -> Result<String, String> {
    let raw = fs::read_to_string(repo.join("Cargo.toml"))
        .map_err(|e| format!("failed to read Cargo.toml: {e}"))?;
    let mut section = String::new();
    for line in raw.lines() {
        let t = line.trim();
        if t.is_empty() || t.starts_with('#') {
            continue;
        }
        if t.starts_with('[') {
            section = t.to_string();
            continue;
        }
        if section == "[package]" {
            if let Some(rest) = t.strip_prefix("name") {
                if let Some(rhs) = rest.trim_start().strip_prefix('=') {
                    let name = rhs
                        .split('#')
                        .next()
                        .unwrap_or("")
                        .trim()
                        .trim_matches('"')
                        .trim_matches('\'');
                    if !name.is_empty() {
                        return Ok(name.to_string());
                    }
                }
            }
        }
    }
    Err("could not detect [package] name in Cargo.toml".into())
}

/// Walk up parent directories (up to 3 levels) to detect an enclosing `[workspace]` root `Cargo.toml`.
fn find_enclosing_workspace_root(crate_dir: &Path) -> Option<PathBuf> {
    let mut cur = crate_dir.parent();
    for _ in 0..3 {
        let d = cur?;
        let manifest = d.join("Cargo.toml");
        if manifest.is_file() {
            if let Ok(raw) = fs::read_to_string(&manifest) {
                if raw.lines().any(|l| l.trim() == "[workspace]") {
                    return Some(d.to_path_buf());
                }
            }
        }
        cur = d.parent();
    }
    None
}

/// Sanitize an ephemeral staged copy of `Cargo.toml` so `cargo build --bin verso_auto_probe`
/// skips heavy `[dev-dependencies]` / benches / examples / tests, avoids `lto` / `panic = "abort"`,
/// and optionally isolates a single workspace member so unrelated sibling crates don't break offline builds.
fn sanitize_staged_cargo_toml(
    raw: &str,
    strip_dev_and_targets: bool,
    add_probe_bin: bool,
    only_workspace_member: Option<&str>,
) -> String {
    let mut out = String::with_capacity(raw.len() + 96);
    let mut section = String::new();
    let mut skip_section = false;
    let mut skip_array_depth = 0usize;

    for line in raw.lines() {
        let t = line.trim();
        if skip_array_depth > 0 {
            let code = t.split('#').next().unwrap_or("");
            for ch in code.chars() {
                match ch {
                    '[' => skip_array_depth += 1,
                    ']' => skip_array_depth = skip_array_depth.saturating_sub(1),
                    _ => {}
                }
            }
            continue;
        }
        if t.starts_with('[') && t.ends_with(']') {
            section = t.to_string();
            let low = section.to_ascii_lowercase();
            skip_section = strip_dev_and_targets
                && (low == "[dev-dependencies]"
                    || low.starts_with("[dev-dependencies.")
                    || low.ends_with(".dev-dependencies]")
                    || low.contains(".dev-dependencies.")
                    || low == "[[bench]]"
                    || low == "[[example]]"
                    || low == "[[test]]");
            if !skip_section {
                out.push_str(line);
                out.push('\n');
            }
            continue;
        }
        if skip_section {
            continue;
        }
        if section == "[workspace]" {
            if let Some(member) = only_workspace_member {
                if let Some((lhs, rhs)) = t.split_once('=') {
                    let key = lhs.trim();
                    if matches!(key, "members" | "default-members") {
                        let code = rhs.split('#').next().unwrap_or("");
                        let mut depth = 0usize;
                        for ch in code.chars() {
                            match ch {
                                '[' => depth += 1,
                                ']' => depth = depth.saturating_sub(1),
                                _ => {}
                            }
                        }
                        skip_array_depth = depth;
                        if key == "members" {
                            out.push_str(&format!("members = [{member:?}]\n"));
                        }
                        continue;
                    }
                }
            }
        }
        if section.starts_with("[profile.") {
            let key = t.split('=').next().unwrap_or("").trim();
            if matches!(key, "lto" | "panic") {
                continue;
            }
        }
        out.push_str(line);
        out.push('\n');
    }
    if add_probe_bin {
        out.push_str("\n[[bin]]\nname = \"verso_auto_probe\"\npath = \".verso_probe_bin.rs\"\n");
    }
    out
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

fn rust_scalar_array_expr(ty: &RustType) -> &'static str {
    match ty {
        RustType::Bool => "[false, true]",
        RustType::Char => "['\\0', 'a', '0', '/', '*', 'é', '🦀']",
        RustType::I8 => "[i8::MIN, -1, 0, 1, 2, 4, i8::MAX]",
        RustType::I16 => "[i16::MIN, -1, 0, 1, 2, 4, i16::MAX]",
        RustType::I32 => "[i32::MIN, -1, 0, 1, 2, 4, i32::MAX]",
        RustType::I64 => "[i64::MIN, -1, 0, 1, 2, 4, i64::MAX]",
        RustType::Isize => "[isize::MIN, -1, 0, 1, 2, 4, isize::MAX]",
        RustType::U8 => "[0u8, 1, 2, 4, 16, 127, 255]",
        RustType::U16 => "[0u16, 1, 2, 4, 16, 1024, u16::MAX]",
        RustType::U32 => "[0u32, 1, 2, 4, 16, 1024, u32::MAX]",
        RustType::U64 => "[0u64, 1, 2, 4, 16, 1024, u64::MAX]",
        RustType::Usize => "[0usize, 1, 2, 3, 4, 8, usize::MAX]",
        RustType::F32 => "[-1000.0f32, -1.0, 0.0, 1.0, 1000.0]",
        RustType::F64 => "[-1000.0f64, -1.0, 0.0, 1.0, 1000.0]",
        _ => "[0usize]",
    }
}

pub(crate) enum RustFileAccess {
    ModulePath(String),
    ReexportedAllAtRoot,
    ReexportedItemsAtRoot(BTreeSet<String>),
}

/// Inspect `src/lib.rs` (when present) to determine how items in `rel_path` are publicly reachable
/// from external integration tests (`pub mod`, `pub use mod::*`, or `pub use mod::{a, b}`).
pub(crate) fn resolve_rust_file_exports(crate_dir: &Path, rel_path: &str) -> Option<RustFileAccess> {
    let lib_rs = crate_dir.join("src/lib.rs");
    let raw_mod_path = if rel_path == "src/lib.rs" || rel_path == "src/main.rs" {
        String::new()
    } else {
        let trimmed = rel_path.trim_start_matches("src/").trim_end_matches(".rs");
        let trimmed = trimmed.strip_suffix("/mod").unwrap_or(trimmed);
        trimmed.replace('/', "::")
    };
    if !lib_rs.is_file() {
        return Some(RustFileAccess::ModulePath(raw_mod_path));
    }
    if rel_path == "src/lib.rs" {
        return Some(RustFileAccess::ModulePath(String::new()));
    }
    if rel_path == "src/main.rs" || rel_path.starts_with("src/bin/") {
        return None;
    }

    let lib_src = fs::read_to_string(&lib_rs).ok()?;
    let masked = mask_rust_comments_and_literals(&lib_src);

    let mut pub_mods = BTreeSet::new();
    let mut glob_reexports = BTreeSet::new();
    let mut item_reexports: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

    // Parse top-level `pub mod ...` and `pub use ...` statements in `src/lib.rs` (including multi-line brace imports)
    let mut depth = 0usize;
    let mut stmt = String::new();
    for line in masked.lines() {
        let t = line.trim();
        let continuing_use = stmt.starts_with("pub use ");
        if depth == 0 || continuing_use {
            if !stmt.is_empty() {
                stmt.push(' ');
                stmt.push_str(t);
            } else if t.starts_with("pub mod ") || t.starts_with("pub use ") {
                stmt.push_str(t);
            }
            if !stmt.is_empty() && (stmt.contains(';') || (stmt.starts_with("pub mod ") && stmt.contains('{'))) {
                if let Some(rest) = stmt.strip_prefix("pub mod ") {
                    let mname = rest
                        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                        .next()
                        .unwrap_or("");
                    if !mname.is_empty() {
                        pub_mods.insert(mname.to_string());
                    }
                    stmt.clear();
                } else if let Some(rest) = stmt.strip_prefix("pub use ") {
                    if let Some(semi) = rest.find(';') {
                        let body = rest[..semi]
                            .trim()
                            .trim_start_matches("self::")
                            .trim_start_matches("crate::");
                        if let Some((mp, tail)) = body.rsplit_once("::") {
                            let mp = mp.trim();
                            let tail = tail.trim();
                            if tail == "*" {
                                glob_reexports.insert(mp.to_string());
                            } else if tail.starts_with('{') && tail.ends_with('}') {
                                let inner = &tail[1..tail.len() - 1];
                                let entry = item_reexports.entry(mp.to_string()).or_default();
                                for tok in inner.split(',') {
                                    let ident = tok
                                        .trim()
                                        .split(" as ")
                                        .next()
                                        .unwrap_or("")
                                        .trim();
                                    if !ident.is_empty()
                                        && ident
                                            .chars()
                                            .all(|c| c.is_ascii_alphanumeric() || c == '_')
                                    {
                                        entry.insert(ident.to_string());
                                    }
                                }
                            } else {
                                let ident = tail.split(" as ").next().unwrap_or("").trim();
                                if !ident.is_empty()
                                    && ident
                                        .chars()
                                        .all(|c| c.is_ascii_alphanumeric() || c == '_')
                                {
                                    item_reexports
                                        .entry(mp.to_string())
                                        .or_default()
                                        .insert(ident.to_string());
                                }
                            }
                        }
                        stmt.clear();
                    }
                }
            }
        }
        for ch in t.chars() {
            match ch {
                '{' => depth += 1,
                '}' => depth = depth.saturating_sub(1),
                _ => {}
            }
        }
    }

    if !raw_mod_path.contains("::") {
        if pub_mods.contains(&raw_mod_path) {
            return Some(RustFileAccess::ModulePath(raw_mod_path));
        }
        if glob_reexports.contains(&raw_mod_path) {
            return Some(RustFileAccess::ReexportedAllAtRoot);
        }
        if let Some(items) = item_reexports.remove(&raw_mod_path) {
            return Some(RustFileAccess::ReexportedItemsAtRoot(items));
        }
        return None;
    }

    if glob_reexports.contains(&raw_mod_path) {
        return Some(RustFileAccess::ReexportedAllAtRoot);
    }
    if let Some(items) = item_reexports.remove(&raw_mod_path) {
        return Some(RustFileAccess::ReexportedItemsAtRoot(items));
    }
    let segs: Vec<&str> = raw_mod_path.split("::").collect();
    if segs.len() >= 2 && (pub_mods.contains(segs[0]) || glob_reexports.contains(segs[0])) {
        let mut all_glob = glob_reexports.contains(segs[0]);
        let mut all_pub = pub_mods.contains(segs[0]);
        for level in 0..(segs.len() - 1) {
            let prefix = segs[..=level].join("/");
            let next = segs[level + 1];
            let p_mod = crate_dir.join(format!("src/{prefix}/mod.rs"));
            let p_file = crate_dir.join(format!("src/{prefix}.rs"));
            let psrc = fs::read_to_string(&p_mod)
                .or_else(|_| fs::read_to_string(&p_file))
                .unwrap_or_default();
            let pm = mask_rust_comments_and_literals(&psrc);
            let has_pub_mod = pm.contains(&format!("pub mod {next};"))
                || pm.contains(&format!("pub mod {next} {{"));
            let has_glob = pm.contains(&format!("pub use {next}::*;"))
                || pm.contains(&format!("pub use self::{next}::*;"))
                || pm.contains(&format!("pub use crate::{}::{next}::*;", segs[..=level].join("::")));
            all_pub &= has_pub_mod;
            all_glob &= has_glob;
        }
        if all_pub {
            return Some(RustFileAccess::ModulePath(raw_mod_path));
        }
        if all_glob {
            return Some(RustFileAccess::ReexportedAllAtRoot);
        }
    }
    None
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
    let pkg_name = package_name_from_cargo_toml(&canon_repo).unwrap_or_else(|_| crate_ident.clone());
    let mut sigs = Vec::new();
    let mut impls = Vec::new();

    let mut abs_rs_files = Vec::new();
    let mut seen_sigs: BTreeSet<(String, String)> = BTreeSet::new();
    let mut seen_impls: BTreeSet<(String, String)> = BTreeSet::new();
    let single_explicit = target_rs_files.len() == 1;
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
        let fallback_mod_path = if rel == "src/lib.rs" || rel == "src/main.rs" {
            String::new()
        } else {
            let trimmed = rel.trim_start_matches("src/").trim_end_matches(".rs");
            let trimmed = trimmed.strip_suffix("/mod").unwrap_or(trimmed);
            trimmed.replace('/', "::")
        };
        let access = match resolve_rust_file_exports(&canon_repo, &rel) {
            Some(a) => a,
            None if single_explicit => RustFileAccess::ModulePath(fallback_mod_path),
            None => continue,
        };
        let (mod_path, allowed_items): (String, Option<BTreeSet<String>>) = match access {
            RustFileAccess::ModulePath(mp) => (mp, None),
            RustFileAccess::ReexportedAllAtRoot => (String::new(), None),
            RustFileAccess::ReexportedItemsAtRoot(items) => (String::new(), Some(items)),
        };
        let src = fs::read_to_string(&abs)
            .map_err(|e| format!("failed to read {}: {e}", abs.display()))?;
        for s in parse_rust_functions(&mod_path, &src) {
            if let Some(ref allow) = allowed_items {
                if !allow.contains(&s.name) {
                    continue;
                }
            }
            if only_funcs.is_none_or(|flt| flt.contains(&s.name))
                && seen_sigs.insert((s.module_path.clone(), s.name.clone()))
            {
                sigs.push(s);
            }
        }
        for mut imp in parse_rust_impls(&mod_path, &src) {
            if let Some(ref allow) = allowed_items {
                if !allow.contains(&imp.type_name) {
                    continue;
                }
            }
            if let Some(flt) = only_funcs {
                imp.methods
                    .retain(|m| flt.contains(&format!("{}::{}", imp.type_name, m.name)));
            }
            if !imp.methods.is_empty()
                && seen_impls.insert((imp.module_path.clone(), imp.type_name.clone()))
            {
                impls.push(imp);
            }
        }
        for (tname, s) in parse_rust_assoc_functions(&mod_path, &src) {
            if let Some(ref allow) = allowed_items {
                if !allow.contains(&tname) {
                    continue;
                }
            }
            if s.name == "new" && seen_impls.contains(&(mod_path.clone(), tname.clone())) {
                continue;
            }
            let qual = format!("{tname}::{}", s.name);
            if only_funcs.is_none_or(|flt| flt.contains(&s.name) || flt.contains(&qual))
                && seen_sigs.insert((s.module_path.clone(), s.name.clone()))
            {
                sigs.push(s);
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
        let ws_root = find_enclosing_workspace_root(&canon_repo);
        let copy_src = ws_root.as_deref().unwrap_or(&canon_repo);
        copy_rust_repo(copy_src, &stage_repo)?;
        let ws_rel = ws_root
            .as_ref()
            .and_then(|w| canon_repo.strip_prefix(w).ok())
            .map(|rel| rel.to_string_lossy().replace('\\', "/"));
        let staged_member = ws_rel
            .as_ref()
            .map(|rel| stage_repo.join(rel))
            .unwrap_or_else(|| stage_repo.clone());

        if let Some(ref rel) = ws_rel {
            let root_manifest = stage_repo.join("Cargo.toml");
            if let Ok(raw_ws) = fs::read_to_string(&root_manifest) {
                let clean_ws =
                    sanitize_staged_cargo_toml(&raw_ws, false, false, Some(rel.as_str()));
                fs::write(&root_manifest, clean_ws).map_err(|e| e.to_string())?;
            }
        }

        let member_manifest = staged_member.join("Cargo.toml");
        let member_manifest_raw = fs::read_to_string(&member_manifest)
            .map_err(|e| format!("failed to read staged Cargo.toml: {e}"))?;
        let is_lib_crate = staged_member.join("src/lib.rs").is_file()
            || member_manifest_raw.lines().any(|l| l.trim() == "[lib]");
        let root_prefix = if is_lib_crate {
            crate_ident.as_str()
        } else {
            "crate"
        };
        let test_src = synthesize_rust_probe_test(root_prefix, &sigs, &impls, &rs_dict, is_lib_crate);

        let target_dir = shared_target_dir
            .map(|p| p.to_path_buf())
            .unwrap_or_else(|| stage.join("cargo-target"));

        let specs: [(&str, Vec<String>, Option<&str>); 3] = if is_lib_crate {
            let clean_manifest = sanitize_staged_cargo_toml(&member_manifest_raw, true, true, None);
            fs::write(&member_manifest, clean_manifest).map_err(|e| e.to_string())?;
            fs::write(staged_member.join(".verso_probe_bin.rs"), &test_src)
                .map_err(|e| e.to_string())?;
            [
                (
                    "cargo_debug",
                    vec![
                        "cargo".into(),
                        "build".into(),
                        "--offline".into(),
                        "--message-format=json".into(),
                        "-p".into(),
                        pkg_name.clone(),
                        "--bin".into(),
                        "verso_auto_probe".into(),
                    ],
                    None,
                ),
                (
                    "cargo_release",
                    vec![
                        "cargo".into(),
                        "build".into(),
                        "--offline".into(),
                        "--release".into(),
                        "--message-format=json".into(),
                        "-p".into(),
                        pkg_name.clone(),
                        "--bin".into(),
                        "verso_auto_probe".into(),
                    ],
                    None,
                ),
                (
                    "cargo_release_overflow",
                    vec![
                        "cargo".into(),
                        "build".into(),
                        "--offline".into(),
                        "--release".into(),
                        "--message-format=json".into(),
                        "-p".into(),
                        pkg_name.clone(),
                        "--bin".into(),
                        "verso_auto_probe".into(),
                    ],
                    Some("-C overflow-checks=on"),
                ),
            ]
        } else {
            // Binary-only crate (no src/lib.rs): append an isolated #[cfg(test)] module inside
            // the ephemeral staged src/main.rs so `crate::<mod>::<fn>` resolves cleanly!
            let clean_manifest =
                sanitize_staged_cargo_toml(&member_manifest_raw, false, false, None);
            fs::write(&member_manifest, clean_manifest).map_err(|e| e.to_string())?;
            let main_rs = staged_member.join("src/main.rs");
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
                        "--offline".into(),
                        "--no-run".into(),
                        "--message-format=json".into(),
                        "-p".into(),
                        pkg_name.clone(),
                        "--bins".into(),
                    ],
                    None,
                ),
                (
                    "cargo_release",
                    vec![
                        "cargo".into(),
                        "test".into(),
                        "--offline".into(),
                        "--release".into(),
                        "--no-run".into(),
                        "--message-format=json".into(),
                        "-p".into(),
                        pkg_name.clone(),
                        "--bins".into(),
                    ],
                    None,
                ),
                (
                    "cargo_release_overflow",
                    vec![
                        "cargo".into(),
                        "test".into(),
                        "--offline".into(),
                        "--release".into(),
                        "--no-run".into(),
                        "--message-format=json".into(),
                        "-p".into(),
                        pkg_name.clone(),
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
                &[copy_src.to_path_buf()],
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
                            let is_probe_bin = v
                                .get("target")
                                .and_then(|t| t.get("name"))
                                .and_then(|n| n.as_str())
                                == Some("verso_auto_probe");
                            if is_probe_bin || exe_path.is_none() {
                                exe_path = Some(e.to_string());
                            }
                        }
                    }
                }
            }
            let Some(exe) = exe_path else {
                return Err(format!("cargo built no probe executable for {pname}"));
            };
            let rcmd = if is_lib_crate {
                vec![exe]
            } else {
                vec![
                    exe,
                    "verso_auto_probe_all".into(),
                    "--nocapture".into(),
                    "--test-threads=1".into(),
                ]
            };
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
        let mut func_names: Vec<String> = sigs
            .iter()
            .map(|x| {
                if x.module_path.is_empty() {
                    x.name.clone()
                } else {
                    format!("{}::{}", x.module_path, x.name)
                }
            })
            .collect();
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
            ".git"
                | "target"
                | ".verso-work"
                | ".verso-receipts"
                | "rust-toolchain"
                | "rust-toolchain.toml"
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

    #[test]
    fn rust_parser_supports_lifetime_generics_annotated_slices_and_typename_ctor() {
        let src = r#"
            pub fn trim_prefix<'a>(s: &'a str, p: &'a str) -> &'a str { s.trim_start_matches(p) }
            pub fn take_prefix<'a>(s: &'a str, n: usize) -> &'a str { &s[..n.min(s.len())] }
            pub fn decode_into<'a>(src: &'a [u8], dst: &'a mut [u8]) -> Option<usize> {
                if dst.len() < src.len() { return None; }
                dst[..src.len()].copy_from_slice(src);
                Some(src.len())
            }
            pub fn match_bytes(pat: impl AsRef<[u8]>, hay: impl AsRef<[u8]>) -> bool {
                pat.as_ref() == hay.as_ref()
            }
            #[cfg(feature = "extra")]
            pub fn gated_fn(x: i32) -> i32 { x }
            pub fn generic_skip<T>(x: T) -> T { x }

            pub struct Ring { cap: usize }
            impl Ring {
                pub fn new(cap: usize) -> Option<Ring> { Some(Ring { cap }) }
                pub fn cap<'a>(&'a self) -> usize { self.cap }
                pub fn set<'a>(&'a mut self, v: usize) { self.cap = v; }
            }
        "#;
        let fns = parse_rust_functions("", src);
        let names: Vec<&str> = fns.iter().map(|f| f.name.as_str()).collect();
        assert_eq!(
            names,
            vec!["trim_prefix", "take_prefix", "decode_into", "match_bytes"]
        );
        assert!(fns[2].fallible);

        let imps = parse_rust_impls("", src);
        assert_eq!(imps.len(), 1);
        assert_eq!(imps[0].type_name, "Ring");
        assert_eq!(imps[0].ctor_ret, CtorRetKind::Option);
        assert_eq!(imps[0].methods.len(), 2);
        assert!(!imps[0].methods[0].is_mut);
        assert!(imps[0].methods[1].is_mut);
    }

    #[test]
    fn rust_parser_supports_asref_generics_where_clauses_assoc_fns_and_manifest_sanitization() {
        let src = r#"
            pub fn slugify<S: AsRef<str>>(s: S) -> String { s.as_ref().to_string() }
            pub fn parse_size<T: AsRef<[u8]>>(src: T) -> Result<u64, ()> { Ok(src.as_ref().len() as u64) }
            pub fn encode_attr<S: ?Sized + AsRef<str>>(text: &S) -> String { text.as_ref().to_string() }
            pub fn bad_ref_sized<S: AsRef<str>>(text: &S) -> String { text.as_ref().to_string() }
            pub fn with_where<S>(s: S) -> usize where S: AsRef<str> + Send { s.as_ref().len() }
            pub fn static_only(s: &'static str) -> usize { s.len() }
            pub struct Document<'a>(&'a str);
            impl<'a> Document<'a> {
                pub fn parse(text: &'a str) -> Result<Self, ()> { Ok(Self(text)) }
            }
            pub struct Matcher;
            impl Matcher {
                pub fn from_bytes<B: AsRef<[u8]>>(b: B) -> Option<Self> { let _ = b.as_ref(); Some(Self) }
            }
        "#;
        let fns = parse_rust_functions("", src);
        let names: Vec<&str> = fns.iter().map(|f| f.name.as_str()).collect();
        assert_eq!(names, vec!["slugify", "parse_size", "encode_attr", "with_where"]);

        let assoc = parse_rust_assoc_functions("", src);
        let assoc_names: Vec<String> = assoc
            .iter()
            .map(|(t, s)| format!("{t}::{}", s.name))
            .collect();
        assert_eq!(assoc_names, vec!["Document::parse", "Matcher::from_bytes"]);

        let manifest = r#"
[package]
name = "demo-crate"
version = "0.1.0"

[dependencies]
foo = "1"

[dev-dependencies]
criterion = "0.8"

[target.'cfg(not(miri))'.dev-dependencies]
proptest = "1"

[[bench]]
name = "b"
harness = false

[profile.release]
lto = true
panic = "abort"
opt-level = 3
"#;
        let clean = sanitize_staged_cargo_toml(manifest, true, true, None);
        assert!(clean.contains("foo = \"1\""));
        assert!(!clean.contains("criterion"));
        assert!(!clean.contains("proptest"));
        assert!(!clean.contains("[[bench]]"));
        assert!(!clean.contains("lto = true"));
        assert!(!clean.contains("panic = \"abort\""));
        assert!(clean.contains("opt-level = 3"));
        assert!(clean.contains("name = \"verso_auto_probe\""));
    }
}

