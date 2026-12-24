//! C/C++ signature parsing, export-macro unwrapping, pattern classification, and call emission.

use super::{CFuncSig, CParam, CType};
use std::collections::BTreeSet;

/// Strip `/* ... */` and `// ...` comments while preserving string and char literals intact
/// (so strings like `"http://example.com"` or `"/*"` never corrupt parsing).
fn strip_c_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'"' || bytes[i] == b'\'' {
            let q = bytes[i];
            out.push(q as char);
            i += 1;
            while i < bytes.len() {
                out.push(bytes[i] as char);
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    i += 1;
                    out.push(bytes[i] as char);
                    i += 1;
                    continue;
                }
                if bytes[i] == q {
                    i += 1;
                    break;
                }
                i += 1;
            }
        } else if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                if bytes[i] == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
            i = (i + 2).min(bytes.len());
        } else if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
        } else {
            out.push(bytes[i] as char);
            i += 1;
        }
    }
    out
}

/// Unwrap common C export macros such as `CJSON_PUBLIC(cJSON *)` -> `cJSON *`.
fn unwrap_c_export_macro(raw: &str) -> String {
    let s = raw.trim();
    if let Some(open) = s.find('(') {
        if s.ends_with(')') {
            let prefix = s[..open].trim();
            if !prefix.is_empty()
                && prefix
                    .chars()
                    .all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_')
            {
                return s[open + 1..s.len() - 1].trim().to_string();
            }
        }
    }
    s.to_string()
}

fn is_c_api_decorator(tok: &str) -> bool {
    if matches!(
        tok,
        "extern"
            | "inline"
            | "__inline"
            | "__inline__"
            | "restrict"
            | "__restrict"
            | "__restrict__"
            | "register"
            | "EXPORT"
            | "API"
            | "PUBLIC"
    ) {
        return true;
    }
    tok.len() >= 3
        && tok
            .chars()
            .all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_')
        && (tok.ends_with("_API")
            || tok.ends_with("_EXPORT")
            || tok.ends_with("_PUBLIC")
            || tok.ends_with("_DEF")
            || tok.ends_with("_DECL")
            || tok.starts_with("EXPORT_")
            || tok.starts_with("API_"))
}

fn parse_c_type(raw: &str, is_return: bool) -> Option<CType> {
    let unwrapped = unwrap_c_export_macro(raw);
    let norm = unwrapped
        .split_whitespace()
        .filter(|w| !is_c_api_decorator(w))
        .collect::<Vec<_>>()
        .join(" ")
        .replace(" *", "*")
        .replace("* ", "*");
    match norm.as_str() {
        "void" if is_return => Some(CType::Void),
        "bool" | "_Bool" => Some(CType::Bool),
        "int8_t" | "signed char" => Some(CType::I8),
        "int16_t" | "short" | "short int" | "signed short" => Some(CType::I16),
        "int32_t" => Some(CType::I32),
        "int64_t" | "long" | "long int" | "long long" | "long long int" | "ssize_t"
        | "ptrdiff_t" | "intptr_t" => Some(CType::I64),
        "uint8_t" | "unsigned char" => Some(CType::U8),
        "uint16_t" | "unsigned short" | "unsigned short int" => Some(CType::U16),
        "uint32_t" => Some(CType::U32),
        "uint64_t" | "unsigned long" | "unsigned long int" | "unsigned long long"
        | "unsigned long long int" | "uintptr_t" => Some(CType::U64),
        "size_t" => Some(CType::SizeT),
        "int" | "signed" | "signed int" => Some(CType::Int),
        "unsigned" | "unsigned int" => Some(CType::UInt),
        "float" => Some(CType::Float),
        "double" => Some(CType::Double),
        "const uint8_t*"
        | "const unsigned char*"
        | "uint8_t const*"
        | "unsigned char const*"
        | "const uint8_t*const"
        | "const unsigned char*const"
        | "uint8_t const*const"
        | "unsigned char const*const" => Some(CType::ConstU8Ptr),
        "const void*" | "void const*" | "const void*const" | "void const*const" => {
            Some(CType::ConstVoidPtr)
        }
        "const char*" | "char const*" | "const char*const" | "char const*const" => {
            if is_return {
                Some(CType::OpaquePtr)
            } else {
                Some(CType::ConstCharPtr)
            }
        }
        "uint8_t*" | "unsigned char*" | "uint8_t*const" | "unsigned char*const" => {
            if is_return {
                Some(CType::OpaquePtr)
            } else {
                Some(CType::U8MutPtr)
            }
        }
        "char*" | "char*const" => {
            if is_return {
                Some(CType::OpaquePtr)
            } else {
                Some(CType::CharMutPtr)
            }
        }
        "void*" | "void*const" => {
            if is_return {
                Some(CType::OpaquePtr)
            } else {
                Some(CType::VoidMutPtr)
            }
        }
        "uint32_t*" => Some(CType::U32OutPtr),
        "int32_t*" => Some(CType::I32OutPtr),
        "int*" => Some(CType::IntOutPtr),
        "size_t*" => Some(CType::SizeOutPtr),
        other if is_return && other.ends_with('*') && !other.ends_with("**") => {
            Some(CType::OpaquePtr)
        }
        _ => None,
    }
}

fn split_c_param(p: &str) -> Option<CParam> {
    let trimmed = p.trim();
    if trimmed.is_empty() || trimmed == "void" {
        return None;
    }
    let last_star = trimmed.rfind('*');
    let last_ws = trimmed.rfind(char::is_whitespace);
    let split_at = match (last_star, last_ws) {
        (Some(s), Some(w)) => s.max(w) + if s > w { 1 } else { 0 },
        (Some(s), None) => s + 1,
        (None, Some(w)) => w,
        (None, None) => return None,
    };
    let ty_part = trimmed[..split_at].trim();
    let name_part = trimmed[split_at..].trim().trim_start_matches('*').trim();
    if name_part.is_empty() || !name_part.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
        return None;
    }
    let ty = parse_c_type(ty_part, false)?;
    Some(CParam {
        name: name_part.to_string(),
        ty,
    })
}

fn is_extern_c_block_header(raw_header: &str) -> bool {
    let joined: String = raw_header
        .lines()
        .filter(|l| !l.trim_start().starts_with('#'))
        .collect::<Vec<_>>()
        .join(" ");
    let norm = joined.split_whitespace().collect::<Vec<_>>().join(" ");
    norm == "extern \"C\""
}

/// Extract probeable non-static C/C++ function definitions from source text.
/// Ignores braces inside string/char literals and unwraps top-level `extern "C" { ... }` blocks.
pub fn parse_c_functions(src: &str) -> Vec<CFuncSig> {
    let clean = strip_c_comments(src);
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    let chars: Vec<char> = clean.chars().collect();
    let mut depth = 0usize;
    let mut extern_c_depths: Vec<usize> = Vec::new();
    let mut stmt_start = 0usize;
    let mut i = 0usize;
    let mut in_quote: Option<char> = None;

    while i < chars.len() {
        let ch = chars[i];
        if let Some(q) = in_quote {
            if ch == '\\' && i + 1 < chars.len() {
                i += 2;
                continue;
            }
            if ch == q {
                in_quote = None;
            }
            i += 1;
            continue;
        }
        if ch == '"' || ch == '\'' {
            in_quote = Some(ch);
            i += 1;
            continue;
        }
        let at_top = depth == extern_c_depths.len();
        match ch {
            '{' => {
                if at_top {
                    let header: String = chars[stmt_start..i].iter().collect();
                    if is_extern_c_block_header(&header) {
                        depth += 1;
                        extern_c_depths.push(depth);
                        stmt_start = i + 1;
                        i += 1;
                        continue;
                    }
                    if let Some(sig) = try_parse_c_header(&header, !extern_c_depths.is_empty()) {
                        if sig.name != "main" && seen.insert(sig.name.clone()) {
                            out.push(sig);
                        }
                    }
                }
                depth += 1;
            }
            '}' => {
                if extern_c_depths.last().copied() == Some(depth) {
                    extern_c_depths.pop();
                }
                depth = depth.saturating_sub(1);
                if depth == extern_c_depths.len() {
                    stmt_start = i + 1;
                }
            }
            ';' if at_top => {
                stmt_start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    out
}

fn try_parse_c_header(raw_header: &str, in_extern_c_block: bool) -> Option<CFuncSig> {
    let lines: Vec<&str> = raw_header
        .lines()
        .filter(|l| !l.trim_start().starts_with('#'))
        .collect();
    let joined = lines.join(" ");
    let mut s = joined.trim();
    let mut is_extern_c = in_extern_c_block;
    if let Some(rest) = s.strip_prefix("extern \"C\"") {
        s = rest.trim();
        is_extern_c = true;
    }
    if s.is_empty()
        || s.starts_with("static ")
        || s.contains(" static ")
        || s.starts_with("typedef ")
        || s.starts_with("struct ")
        || s.starts_with("enum ")
        || s.starts_with("union ")
    {
        return None;
    }
    // Find the parameter list `( ... )` at the end of the function header
    let close = s.rfind(')')?;
    // Walk backwards from `close` to match its opening `(` (handles `CJSON_PUBLIC(cJSON *) fn(...)`)
    let mut paren_depth = 0i32;
    let mut open = None;
    for (idx, ch) in s[..=close].char_indices().rev() {
        if ch == ')' {
            paren_depth += 1;
        } else if ch == '(' {
            paren_depth -= 1;
            if paren_depth == 0 {
                open = Some(idx);
                break;
            }
        }
    }
    let open = open?;
    if close <= open {
        return None;
    }
    let before = s[..open].trim();
    let params_str = s[open + 1..close].trim();

    // Handle both `char * fn(...)` AND pointer-attached `char *fn(...)` / `cJSON *parse(...)`
    let last_ws = before.rfind(char::is_whitespace);
    let last_star = before.rfind('*');
    let (ret_str, fname) = match (last_star, last_ws) {
        (Some(st), Some(ws)) if st > ws => (before[..=st].trim(), before[st + 1..].trim()),
        (Some(st), None) => (before[..=st].trim(), before[st + 1..].trim()),
        (_, Some(ws)) => (before[..ws].trim(), before[ws..].trim()),
        (None, None) => return None,
    };
    if fname.is_empty() || !fname.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
        return None;
    }
    let ret = parse_c_type(ret_str, true)?;

    let mut params = Vec::new();
    if !params_str.is_empty() && params_str != "void" {
        for part in params_str.split(',') {
            let p = split_c_param(part)?;
            params.push(p);
        }
    }
    if params.is_empty() || params.len() > 8 {
        return None;
    }
    let sig = CFuncSig {
        name: fname.to_string(),
        ret,
        params,
        is_extern_c,
    };
    classify_c_sig(&sig)?;
    Some(sig)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum CSigPattern {
    SingleCStr,      // (const char *s)
    MutCStr,         // (char *s) — in-place string normalizer/unescape/trim
    DualCStr,        // (const char *a, const char *b[, int *out])
    SingleBufLen,    // (const uint8_t*|const char*|const void*, len_t[, out_ptr])
    MutBufLen,       // (uint8_t*|char*|void*, len_t) — in-place buffer transform
    BufLenScalar,    // (const uint8_t*|const char*|const void*, len_t, scalar) — hash/seed/flags
    DualBufLen,      // (const uint8_t*|const char*|const void*, ..., len_t)
    DualBufTwoLens,  // (const buf a, len_t alen, const buf b, len_t blen)
    DstCapSrcLen,    // (mut_buf dst, len_t cap, const_buf src[, len_t slen])
    SrcLenDstCap,    // (const_buf src, len_t slen, mut_buf dst, len_t dcap)
    PureScalar,      // 1..=8 scalar args
}

fn is_c_len_ty(ty: &CType) -> bool {
    matches!(ty, CType::SizeT | CType::Int | CType::I64 | CType::U32 | CType::UInt)
}

fn is_c_const_buf(ty: &CType) -> bool {
    matches!(ty, CType::ConstU8Ptr | CType::ConstCharPtr | CType::ConstVoidPtr)
}

fn is_c_mut_buf(ty: &CType) -> bool {
    matches!(ty, CType::U8MutPtr | CType::CharMutPtr | CType::VoidMutPtr)
}

fn is_c_scalar(ty: &CType) -> bool {
    matches!(
        ty,
        CType::Bool
            | CType::I8
            | CType::I16
            | CType::I32
            | CType::I64
            | CType::U8
            | CType::U16
            | CType::U32
            | CType::U64
            | CType::SizeT
            | CType::Int
            | CType::UInt
            | CType::Float
            | CType::Double
    )
}

pub(super) fn classify_c_sig(sig: &CFuncSig) -> Option<CSigPattern> {
    let p = &sig.params;
    if p.len() == 1 && p[0].ty == CType::ConstCharPtr {
        return Some(CSigPattern::SingleCStr);
    }
    if p.len() == 1 && p[0].ty == CType::CharMutPtr {
        return Some(CSigPattern::MutCStr);
    }
    if (p.len() == 2 || p.len() == 3)
        && p[0].ty == CType::ConstCharPtr
        && p[1].ty == CType::ConstCharPtr
        && (p.len() == 2 || matches!(p[2].ty, CType::IntOutPtr | CType::I32OutPtr | CType::SizeOutPtr))
    {
        return Some(CSigPattern::DualCStr);
    }
    if p.len() == 4
        && is_c_const_buf(&p[0].ty)
        && is_c_len_ty(&p[1].ty)
        && is_c_const_buf(&p[2].ty)
        && is_c_len_ty(&p[3].ty)
    {
        return Some(CSigPattern::DualBufTwoLens);
    }
    if p.len() == 4
        && is_c_const_buf(&p[0].ty)
        && is_c_len_ty(&p[1].ty)
        && is_c_mut_buf(&p[2].ty)
        && is_c_len_ty(&p[3].ty)
    {
        return Some(CSigPattern::SrcLenDstCap);
    }
    if p.len() == 3
        && is_c_const_buf(&p[0].ty)
        && is_c_const_buf(&p[1].ty)
        && is_c_len_ty(&p[2].ty)
    {
        return Some(CSigPattern::DualBufLen);
    }
    if p.len() == 3
        && is_c_const_buf(&p[0].ty)
        && is_c_len_ty(&p[1].ty)
        && is_c_scalar(&p[2].ty)
        && !matches!(p[2].ty, CType::Float | CType::Double)
    {
        return Some(CSigPattern::BufLenScalar);
    }
    if (p.len() == 2 || p.len() == 3)
        && is_c_const_buf(&p[0].ty)
        && is_c_len_ty(&p[1].ty)
        && (p.len() == 2
            || matches!(
                p[2].ty,
                CType::U32OutPtr | CType::I32OutPtr | CType::IntOutPtr | CType::SizeOutPtr
            ))
    {
        return Some(CSigPattern::SingleBufLen);
    }
    if p.len() == 2 && is_c_mut_buf(&p[0].ty) && is_c_len_ty(&p[1].ty) {
        return Some(CSigPattern::MutBufLen);
    }
    if (p.len() == 3 || p.len() == 4)
        && is_c_mut_buf(&p[0].ty)
        && is_c_len_ty(&p[1].ty)
        && is_c_const_buf(&p[2].ty)
        && (p.len() == 3 || is_c_len_ty(&p[3].ty))
    {
        return Some(CSigPattern::DstCapSrcLen);
    }
    if p.iter().all(|x| is_c_scalar(&x.ty)) {
        return Some(CSigPattern::PureScalar);
    }
    None
}

pub(crate) fn c_type_str(t: &CType) -> &'static str {
    match t {
        CType::Void => "void",
        CType::Bool => "bool",
        CType::OpaquePtr => "void *",
        CType::I8 => "int8_t",
        CType::I16 => "int16_t",
        CType::I32 => "int32_t",
        CType::I64 => "int64_t",
        CType::U8 => "uint8_t",
        CType::U16 => "uint16_t",
        CType::U32 => "uint32_t",
        CType::U64 => "uint64_t",
        CType::SizeT => "size_t",
        CType::Int => "int",
        CType::UInt => "unsigned int",
        CType::Float => "float",
        CType::Double => "double",
        CType::ConstU8Ptr => "const uint8_t *",
        CType::ConstCharPtr => "const char *",
        CType::ConstVoidPtr => "const void *",
        CType::U8MutPtr => "uint8_t *",
        CType::CharMutPtr => "char *",
        CType::VoidMutPtr => "void *",
        CType::U32OutPtr => "uint32_t *",
        CType::I32OutPtr => "int32_t *",
        CType::IntOutPtr => "int *",
        CType::SizeOutPtr => "size_t *",
    }
}

pub(super) fn c_fmt_expr(t: &CType, var: &str) -> String {
    match t {
        CType::Void => "printf(\"void\");".into(),
        CType::Bool => format!("printf(\"%d\", (int)({var}));"),
        CType::OpaquePtr => format!("printf(\"%s\", ({var}) ? \"PTR\" : \"NULL\");"),
        CType::I8 => format!("printf(\"%\" PRId8, {var});"),
        CType::I16 => format!("printf(\"%\" PRId16, {var});"),
        CType::I32 => format!("printf(\"%\" PRId32, {var});"),
        CType::I64 => format!("printf(\"%\" PRId64, {var});"),
        CType::U8 => format!("printf(\"%\" PRIu8, {var});"),
        CType::U16 => format!("printf(\"%\" PRIu16, {var});"),
        CType::U32 => format!("printf(\"%\" PRIu32, {var});"),
        CType::U64 => format!("printf(\"%\" PRIu64, {var});"),
        CType::SizeT => format!("printf(\"%zu\", {var});"),
        CType::Int => format!("printf(\"%d\", {var});"),
        CType::UInt => format!("printf(\"%u\", {var});"),
        CType::Float | CType::Double => format!("verso_print_f64((double)({var}));"),
        _ => "printf(\"ptr\");".into(),
    }
}

pub(super) fn emit_c_call_and_ret(sig: &CFuncSig, call_args: &str, suffix: &str) -> String {
    if sig.ret == CType::Void {
        format!(
            "{}({});\nprintf(\"RET %zu void{suffix}\\n\", call_id);",
            sig.name, call_args
        )
    } else {
        format!(
            "{} r = {}({});\nprintf(\"RET %zu \", call_id); {} printf(\"{suffix}\\n\");",
            c_type_str(&sig.ret),
            sig.name,
            call_args,
            c_fmt_expr(&sig.ret, "r")
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_strings_braces_pointer_names_east_const_and_extern_c() {
        let src = r#"
            const char *url_hint(int x) {
                const char *u = "http://example.com/*not_a_comment*/{";
                char c = '{';
                return (x > 0 && c) ? u : NULL;
            }
            extern "C" {
                char *east_dup(char const *s) {
                    return (char *)s;
                }
            }
            int32_t after_literals(int32_t a, int32_t b) {
                return a - b;
            }
        "#;
        let sigs = parse_c_functions(src);
        let names: Vec<&str> = sigs.iter().map(|s| s.name.as_str()).collect();
        assert_eq!(names, vec!["url_hint", "east_dup", "after_literals"]);
        assert!(!sigs[0].is_extern_c);
        assert!(sigs[1].is_extern_c);
        assert!(!sigs[2].is_extern_c);
    }
}

