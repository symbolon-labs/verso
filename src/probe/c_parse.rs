//! C/C++ signature parsing, export-macro unwrapping, pattern classification, and call emission.

use super::{CFuncSig, CParam, CType};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::PathBuf;

/// Mined scalar, buffer-alias, & opaque-pointer typedef aliases from target C files and local `#include "..."` headers.
#[derive(Debug, Clone, Default)]
pub struct CTypedefMap {
    pub scalars: BTreeMap<String, CType>,
    pub buf_aliases: BTreeMap<String, CType>,
    pub ptr_handles: BTreeSet<String>,
    pub non_handles: BTreeSet<String>,
}

fn is_c_ident(s: &str) -> bool {
    !s.is_empty()
        && s.as_bytes()[0].is_ascii_alphabetic()
        && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

fn is_forbidden_handle_name(name: &str) -> bool {
    matches!(
        name,
        "FILE"
            | "DIR"
            | "va_list"
            | "jmp_buf"
            | "sigjmp_buf"
            | "tm"
            | "timespec"
            | "timeval"
            | "stat"
            | "sockaddr"
            | "pthread_t"
            | "pthread_mutex_t"
            | "pthread_cond_t"
            | "void"
            | "char"
            | "int"
            | "short"
            | "long"
            | "float"
            | "double"
            | "signed"
            | "unsigned"
            | "bool"
            | "_Bool"
            | "size_t"
            | "ssize_t"
            | "ptrdiff_t"
            | "int8_t"
            | "uint8_t"
            | "int16_t"
            | "uint16_t"
            | "int32_t"
            | "uint32_t"
            | "int64_t"
            | "uint64_t"
            | "intptr_t"
            | "uintptr_t"
    )
}

fn mine_typedefs_from_src(src: &str, map: &mut CTypedefMap) {
    let clean = strip_c_comments(src);
    // Split top-level statements on `;` outside `{ ... }` blocks (unwrapping `extern "C" { ... }` blocks!).
    let chars: Vec<char> = clean.chars().collect();
    let mut i = 0usize;
    let mut depth = 0usize;
    let mut extern_c_depths: Vec<usize> = Vec::new();
    let mut stmt_start = 0usize;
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
                    let hdr: String = chars[stmt_start..i].iter().collect();
                    if is_extern_c_block_header(&hdr) {
                        depth += 1;
                        extern_c_depths.push(depth);
                        stmt_start = i + 1;
                        i += 1;
                        continue;
                    }
                }
                depth += 1;
            }
            '}' => {
                let closed_extern = extern_c_depths.last().copied() == Some(depth);
                if closed_extern {
                    extern_c_depths.pop();
                }
                depth = depth.saturating_sub(1);
                if closed_extern {
                    stmt_start = i + 1;
                }
            }
            ';' if at_top => {
                let raw: String = chars[stmt_start..i].iter().collect();
                let stmt = raw
                    .lines()
                    .filter(|l| !l.trim_start().starts_with('#'))
                    .collect::<Vec<_>>()
                    .join(" ");
                let s = stmt.trim();
                if let Some(rest) = s.strip_prefix("typedef ") {
                    let r = rest.trim();
                    // 1. `typedef enum ... { ... } Alias` -> scalar Int
                    if r.starts_with("enum ") || r.starts_with("enum{") {
                        if let Some(close) = r.rfind('}') {
                            let alias = r[close + 1..].trim();
                            if is_c_ident(alias) {
                                map.scalars.insert(alias.to_string(), CType::Int);
                            }
                        } else if let Some(alias) = r.split_whitespace().last() {
                            if is_c_ident(alias) {
                                map.scalars.insert(alias.to_string(), CType::Int);
                            }
                        }
                    } else if !r.contains('{') && !r.contains('(') && !r.contains('[') {
                        // 2. Simple alias `typedef <base> <Alias>` or `typedef struct foo *<Alias>`
                        let norm = r.replace(" *", "*").replace("* ", "*");
                        if let Some(last_star) = norm.rfind('*') {
                            let before_star = norm[..last_star].trim();
                            let alias = norm[last_star + 1..].trim();
                            if !before_star.contains('*')
                                && is_c_ident(alias)
                                && !is_forbidden_handle_name(alias)
                            {
                                match before_star {
                                    "const char" | "char const" => {
                                        map.buf_aliases
                                            .insert(alias.to_string(), CType::ConstCharPtr);
                                        map.non_handles.insert(alias.to_string());
                                    }
                                    "const void" | "void const" => {
                                        map.buf_aliases
                                            .insert(alias.to_string(), CType::ConstVoidPtr);
                                        map.non_handles.insert(alias.to_string());
                                    }
                                    "const unsigned char"
                                    | "const uint8_t"
                                    | "unsigned char const"
                                    | "uint8_t const" => {
                                        map.buf_aliases
                                            .insert(alias.to_string(), CType::ConstU8Ptr);
                                        map.non_handles.insert(alias.to_string());
                                    }
                                    "char" | "void" | "unsigned char" | "uint8_t" => {
                                        // Mutable primitive-pointer typedefs (e.g. `typedef char *sds;`)
                                        // may carry hidden prefix headers or realloc ownership; never treat
                                        // as raw buffers or opaque struct handles.
                                        map.non_handles.insert(alias.to_string());
                                    }
                                    _ => {
                                        map.ptr_handles.insert(alias.to_string());
                                    }
                                }
                            }
                        } else if let Some(last_ws) = r.rfind(char::is_whitespace) {
                            let base = r[..last_ws].trim();
                            let alias = r[last_ws..].trim();
                            if is_c_ident(alias) {
                                if let Some(bt) = parse_c_type_inner(base, false, map) {
                                    if is_c_scalar(&bt) {
                                        map.scalars.insert(alias.to_string(), bt);
                                    }
                                }
                            }
                        }
                    }
                } else if let Some(rest) = s.strip_prefix("enum ") {
                    let ename = rest
                        .split(|c: char| c.is_whitespace() || c == '{')
                        .next()
                        .unwrap_or("");
                    if is_c_ident(ename) {
                        map.scalars.insert(format!("enum {ename}"), CType::Int);
                    }
                }
                stmt_start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
}

/// Mine scalar & pointer-handle typedefs from target C/C++ files and local `#include "..."` headers.
pub fn mine_c_typedefs(c_files: &[PathBuf], include_dirs: &[PathBuf]) -> CTypedefMap {
    let mut map = CTypedefMap::default();
    let mut visited = BTreeSet::new();
    let mut queue: Vec<PathBuf> = c_files.to_vec();

    let mut depth = 0usize;
    while !queue.is_empty() && depth < 3 {
        let batch = std::mem::take(&mut queue);
        for f in batch {
            let canon = fs::canonicalize(&f).unwrap_or(f);
            if !visited.insert(canon.clone()) {
                continue;
            }
            let Ok(src) = fs::read_to_string(&canon) else {
                continue;
            };
            mine_typedefs_from_src(&src, &mut map);
            for line in src.lines() {
                let t = line.trim();
                if let Some(rest) = t.strip_prefix("#include") {
                    let r = rest.trim();
                    if r.starts_with('"') && r.len() >= 3 {
                        if let Some(end) = r[1..].find('"') {
                            let hdr = &r[1..1 + end];
                            let mut cands = Vec::new();
                            if let Some(p) = canon.parent() {
                                cands.push(p.join(hdr));
                            }
                            for inc in include_dirs {
                                cands.push(inc.join(hdr));
                            }
                            for c in cands {
                                if c.is_file() {
                                    queue.push(c);
                                    break;
                                }
                            }
                        }
                    }
                }
            }
        }
        depth += 1;
    }
    map
}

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
            | "EXTERN"
            | "DLLEXPORT"
            | "DLLIMPORT"
            | "XMLCALL"
            | "LIBEXPORT"
            | "SHARED_EXPORT"
            | "C_API"
            | "VISIBLE"
            | "EXPORTED"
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
            || tok.ends_with("_EXTERN")
            || tok.ends_with("_DLLEXPORT")
            || tok.ends_with("_DLLIMPORT")
            || tok.ends_with("_CALL")
            || tok.ends_with("_FUNC")
            || tok.ends_with("_FN")
            || tok.ends_with("_VISIBILITY")
            || tok.ends_with("_DEF")
            || tok.ends_with("_DECL")
            || tok.starts_with("EXPORT_")
            || tok.starts_with("EXTERN_")
            || tok.starts_with("DLLEXPORT_")
            || tok.starts_with("API_"))
}

fn is_c_libc_or_fuzzer_symbol(name: &str) -> bool {
    matches!(
        name,
        "main"
            | "LLVMFuzzerTestOneInput"
            | "LLVMFuzzerInitialize"
            | "strdup"
            | "strndup"
            | "strnlen"
            | "memmem"
            | "memrchr"
            | "strlcpy"
            | "strlcat"
            | "strerror"
            | "open"
            | "close"
            | "read"
            | "write"
            | "socket"
            | "listen"
            | "shutdown"
            | "bind"
            | "connect"
            | "accept"
            | "opendir"
            | "closedir"
            | "readdir"
            | "gethostbyname"
            | "inet_addr"
            | "malloc"
            | "calloc"
            | "realloc"
            | "free"
            | "_exit"
            | "_kill"
            | "_isatty"
            | "_close"
            | "_lseek"
            | "_rename"
            | "_link"
            | "_unlink"
            | "explicit_bzero"
            | "timingsafe_bcmp"
            | "timingsafe_memcmp"
            | "arc4random_buf"
            | "arc4random_uniform"
            | "crypt_checkpass"
    )
}

fn parse_c_type_inner(raw: &str, is_return: bool, typedefs: &CTypedefMap) -> Option<CType> {
    let unwrapped = unwrap_c_export_macro(raw);
    let norm = unwrapped
        .split_whitespace()
        .filter(|w| !is_c_api_decorator(w))
        .collect::<Vec<_>>()
        .join(" ")
        .replace(" *", "*")
        .replace("* ", "*");
    // Strip top-level `const` qualifier on non-pointer scalar params (e.g. `const int`, `const size_t`)
    let scalar_norm = if !norm.contains('*') {
        norm.strip_prefix("const ")
            .or_else(|| norm.strip_suffix(" const"))
            .unwrap_or(&norm)
            .trim()
    } else {
        norm.as_str()
    };
    if let Some(st) = typedefs.scalars.get(scalar_norm) {
        return Some(st.clone());
    }
    if !norm.contains('*') {
        let is_c = norm.starts_with("const ") || norm.ends_with(" const");
        if let Some(bt) = typedefs.buf_aliases.get(scalar_norm) {
            return Some(if is_return {
                CType::OpaquePtr
            } else if is_c {
                match bt {
                    CType::CharMutPtr => CType::ConstCharPtr,
                    CType::U8MutPtr => CType::ConstU8Ptr,
                    CType::VoidMutPtr => CType::ConstVoidPtr,
                    other => other.clone(),
                }
            } else {
                bt.clone()
            });
        }
        if typedefs.ptr_handles.contains(scalar_norm) {
            return Some(if is_c && !is_return {
                CType::ConstHandlePtr {
                    name: scalar_norm.to_string(),
                    is_struct: false,
                    is_ptr_typedef: true,
                }
            } else {
                CType::HandlePtr {
                    name: scalar_norm.to_string(),
                    is_struct: false,
                    is_ptr_typedef: true,
                }
            });
        }
    }
    match scalar_norm {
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
        "uint32_t*" | "uint32_t*const" => Some(CType::U32OutPtr),
        "int32_t*" | "int32_t*const" => Some(CType::I32OutPtr),
        "int*" | "int*const" => Some(CType::IntOutPtr),
        "size_t*" | "size_t*const" => Some(CType::SizeOutPtr),
        other if other.contains('*') && !other.contains("**") => {
            // Parse named opaque handle pointer: `[const] [struct] Ident[*[const]]`
            let no_ptr_const = other.strip_suffix("*const").or_else(|| other.strip_suffix('*'))?;
            let t = no_ptr_const.trim();
            let (is_const, t) = if let Some(r) = t.strip_prefix("const ") {
                (true, r.trim())
            } else if let Some(r) = t.strip_suffix(" const") {
                (true, r.trim())
            } else {
                (false, t)
            };
            let (is_struct, t) = if let Some(r) = t.strip_prefix("struct ") {
                (true, r.trim())
            } else {
                (false, t)
            };
            if is_c_ident(t)
                && !is_forbidden_handle_name(t)
                && !typedefs.non_handles.contains(t)
                && !typedefs.scalars.contains_key(t)
            {
                if is_const && !is_return {
                    Some(CType::ConstHandlePtr {
                        name: t.to_string(),
                        is_struct,
                        is_ptr_typedef: false,
                    })
                } else {
                    Some(CType::HandlePtr {
                        name: t.to_string(),
                        is_struct,
                        is_ptr_typedef: false,
                    })
                }
            } else if is_return {
                Some(CType::OpaquePtr)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn split_c_param(p: &str, typedefs: &CTypedefMap) -> Option<CParam> {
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
    let ty = parse_c_type_inner(ty_part, false, typedefs)?;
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

/// Extract probeable non-static stateless C/C++ function definitions from source text.
pub fn parse_c_functions(src: &str) -> Vec<CFuncSig> {
    let empty = CTypedefMap::default();
    parse_c_all_functions_with_typedefs(src, &empty)
        .into_iter()
        .filter(|sig| !sig.params.is_empty() && classify_c_sig(sig).is_some())
        .collect()
}

/// Extract ALL non-static C/C++ function definitions (including 0-arg constructors and opaque
/// handle producers/consumers) using mined header/source typedefs.
pub fn parse_c_all_functions_with_typedefs(src: &str, typedefs: &CTypedefMap) -> Vec<CFuncSig> {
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
                    if let Some(sig) =
                        try_parse_c_header(&header, !extern_c_depths.is_empty(), typedefs)
                    {
                        if !is_c_libc_or_fuzzer_symbol(&sig.name) && seen.insert(sig.name.clone()) {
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

fn try_parse_c_header(
    raw_header: &str,
    in_extern_c_block: bool,
    typedefs: &CTypedefMap,
) -> Option<CFuncSig> {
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
        || s.starts_with("enum ")
        || s.starts_with("union ")
    {
        return None;
    }
    // Reject bare `struct Foo {` (no parens), while allowing `struct Foo *make_foo(int x)`!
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
    // Reject non-exported `static` / `inline` / `static_inline` / `*_INLINE` functions!
    if ret_str.split_whitespace().any(|tok| {
        let low = tok.to_ascii_lowercase();
        low == "static"
            || low == "inline"
            || low == "__inline"
            || low == "__inline__"
            || low.contains("static_")
            || low.contains("_static")
            || low.contains("inline")
    }) {
        return None;
    }
    let ret = parse_c_type_inner(ret_str, true, typedefs)?;

    let mut params = Vec::new();
    if !params_str.is_empty() && params_str != "void" {
        for part in params_str.split(',') {
            let p = split_c_param(part, typedefs)?;
            params.push(p);
        }
    }
    if params.len() > 8 {
        return None;
    }
    Some(CFuncSig {
        name: fname.to_string(),
        ret,
        params,
        is_extern_c,
    })
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum CSigPattern {
    SingleCStr,      // (const char *s)
    MutCStr,         // (char *s): in-place string normalizer/unescape/trim
    DualCStr,        // (const char *a, const char *b[, int *out])
    SingleBufLen,    // (const uint8_t*|const char*|const void*, len_t[, out_ptr])
    MutBufLen,       // (uint8_t*|char*|void*, len_t): in-place buffer transform
    BufLenScalar,    // (const uint8_t*|const char*|const void*, len_t, scalar): hash/seed/flags
    DualBufLen,      // (const uint8_t*|const char*|const void*, ..., len_t)
    DualBufTwoLens,  // (const buf a, len_t alen, const buf b, len_t blen)
    DstCapSrcLen,    // (mut_buf dst, len_t cap, const_buf src[, len_t slen])
    SrcLenDstCap,    // (const_buf src, len_t slen, mut_buf dst, len_t dcap)
    PureScalar,      // 1..=8 scalar args
}

pub(super) fn is_c_scalar(ty: &CType) -> bool {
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

pub(super) fn is_c_len_ty(ty: &CType) -> bool {
    matches!(ty, CType::SizeT | CType::Int | CType::I64 | CType::U32 | CType::UInt)
}

fn is_c_definitely_not_len_param(p: &CParam) -> bool {
    let low = p.name.to_ascii_lowercase();
    if low == "ix" || low.ends_with("_ix") {
        return true;
    }
    for not_len in [
        "flag", "opt", "mode", "type", "kind", "bool", "idx", "index", "pos", "offset", "seed",
        "hash", "line", "col", "val", "num", "base", "radix", "code", "err", "fmt", "format",
        "pretty", "recurse", "case", "sensit",
    ] {
        if low.contains(not_len) {
            return true;
        }
    }
    false
}

/// True when `p` looks like a buffer/string length parameter rather than an arbitrary scalar
/// (flag, boolean, index, type enum, numeric value).
pub(super) fn is_c_len_param(p: &CParam) -> bool {
    if !is_c_len_ty(&p.ty) || is_c_definitely_not_len_param(p) {
        return false;
    }
    if p.ty == CType::SizeT {
        return true;
    }
    let low = p.name.to_ascii_lowercase();
    if matches!(low.as_str(), "n" | "n1" | "n2" | "l" | "l1" | "l2" | "sz" | "cb") {
        return true;
    }
    [
        "len", "size", "bytes", "buflen", "count", "nbytes", "cap", "limit", "max", "width",
    ]
    .iter()
    .any(|k| low.contains(k))
}

fn is_unsafe_stateless_mut_name(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    [
        "free", "dealloc", "realloc", "delete", "destroy", "release", "munmap", "unmap",
    ]
    .iter()
    .any(|k| low.contains(k))
}

pub(super) fn is_c_const_buf(ty: &CType) -> bool {
    matches!(ty, CType::ConstU8Ptr | CType::ConstCharPtr | CType::ConstVoidPtr)
}

pub(super) fn is_c_mut_buf(ty: &CType) -> bool {
    matches!(ty, CType::U8MutPtr | CType::CharMutPtr | CType::VoidMutPtr)
}

pub(super) fn classify_c_sig(sig: &CFuncSig) -> Option<CSigPattern> {
    let p = &sig.params;
    let unsafe_mut = is_unsafe_stateless_mut_name(&sig.name);
    if (p.len() == 1
        || (p.len() == 2
            && matches!(p[1].ty, CType::IntOutPtr | CType::I32OutPtr | CType::SizeOutPtr)))
        && p[0].ty == CType::ConstCharPtr
    {
        return Some(CSigPattern::SingleCStr);
    }
    if p.len() == 1 && p[0].ty == CType::CharMutPtr && !unsafe_mut {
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
        && !is_c_definitely_not_len_param(&p[1])
        && is_c_scalar(&p[2].ty)
        && !matches!(p[2].ty, CType::Float | CType::Double)
    {
        return Some(CSigPattern::BufLenScalar);
    }
    if (p.len() == 2 || p.len() == 3)
        && is_c_const_buf(&p[0].ty)
        && is_c_len_ty(&p[1].ty)
        && !is_c_definitely_not_len_param(&p[1])
        && (p.len() == 2
            || matches!(
                p[2].ty,
                CType::U32OutPtr | CType::I32OutPtr | CType::IntOutPtr | CType::SizeOutPtr
            ))
    {
        return Some(CSigPattern::SingleBufLen);
    }
    if p.len() == 2
        && is_c_mut_buf(&p[0].ty)
        && is_c_len_param(&p[1])
        && !unsafe_mut
    {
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
        CType::HandlePtr { .. } => "void *",
        CType::ConstHandlePtr { .. } => "const void *",
    }
}

/// Idiomatic C/C++ type declaration preserving named handle types (`cJSON *`, `const struct foo *`, `re_t`).
pub(crate) fn c_type_decl(t: &CType) -> String {
    match t {
        CType::HandlePtr {
            name,
            is_struct,
            is_ptr_typedef,
        } => {
            if *is_ptr_typedef {
                name.clone()
            } else if *is_struct {
                format!("struct {name} *")
            } else {
                format!("{name} *")
            }
        }
        CType::ConstHandlePtr {
            name,
            is_struct,
            is_ptr_typedef,
        } => {
            if *is_ptr_typedef {
                format!("const {name}")
            } else if *is_struct {
                format!("const struct {name} *")
            } else {
                format!("const {name} *")
            }
        }
        other => c_type_str(other).to_string(),
    }
}

pub(super) fn c_fmt_expr(t: &CType, var: &str) -> String {
    match t {
        CType::Void => "printf(\"void\");".into(),
        CType::Bool => format!("printf(\"%d\", (int)({var}));"),
        CType::OpaquePtr | CType::HandlePtr { .. } | CType::ConstHandlePtr { .. } => {
            format!("printf(\"%s\", ({var}) ? \"PTR\" : \"NULL\");")
        }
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

    #[test]
    fn mines_typedefs_and_parses_handle_signatures_with_const_scalars() {
        let hdr = r#"
            typedef int cJSON_bool;
            typedef enum { OK = 0, ERR = 1 } Status;
            typedef struct regex_t *re_t;
            typedef struct cJSON cJSON;
        "#;
        let src = r#"
            #define CJSON_PUBLIC(type) type
            CJSON_PUBLIC(cJSON *) cJSON_CreateObject(void) { return 0; }
            CJSON_PUBLIC(cJSON_bool) cJSON_PrintPreallocated(cJSON *item, char *buffer, const int length, const cJSON_bool format) {
                (void)item; (void)buffer; (void)length; (void)format; return 1;
            }
            CJSON_PUBLIC(cJSON_bool) cJSON_Compare(const cJSON * const a, const cJSON * const b, const cJSON_bool case_sensitive) {
                (void)a; (void)b; (void)case_sensitive; return 1;
            }
            re_t re_compile(const char *pattern) { (void)pattern; return 0; }
            Status re_matchp(re_t pattern, const char *text, int *matchlength) {
                (void)pattern; (void)text; (void)matchlength; return OK;
            }
            void cJSON_Delete(cJSON *item) { (void)item; }
        "#;
        let mut tmap = CTypedefMap::default();
        mine_typedefs_from_src(hdr, &mut tmap);
        assert_eq!(tmap.scalars.get("cJSON_bool"), Some(&CType::Int));
        assert_eq!(tmap.scalars.get("Status"), Some(&CType::Int));
        assert!(tmap.ptr_handles.contains("re_t"));

        let sigs = parse_c_all_functions_with_typedefs(src, &tmap);
        let names: Vec<&str> = sigs.iter().map(|s| s.name.as_str()).collect();
        assert_eq!(
            names,
            vec![
                "cJSON_CreateObject",
                "cJSON_PrintPreallocated",
                "cJSON_Compare",
                "re_compile",
                "re_matchp",
                "cJSON_Delete",
            ]
        );
        assert!(matches!(
            sigs[0].ret,
            CType::HandlePtr { ref name, is_struct: false, is_ptr_typedef: false } if name == "cJSON"
        ));
        assert!(matches!(
            sigs[2].params[0].ty,
            CType::ConstHandlePtr { ref name, .. } if name == "cJSON"
        ));
        assert!(matches!(
            sigs[3].ret,
            CType::HandlePtr { ref name, is_ptr_typedef: true, .. } if name == "re_t"
        ));
    }

    #[test]
    fn handles_extern_c_header_typedefs_static_inline_and_mut_char_aliases() {
        let hdr = r#"
            #ifdef __cplusplus
            extern "C"{
            #endif
            typedef struct regex_t* re_t;
            typedef char *sds;
            typedef const char *toml_raw_t;
            #ifdef __cplusplus
            }
            #endif
        "#;
        let src = r#"
            static_inline void *internal_helper(void *p) { return p; }
            re_t re_compile(const char *pat) { (void)pat; return 0; }
            void sdsfree(sds s) { (void)s; }
            void sdsfreesplitres(sds *tokens, int count) { (void)tokens; (void)count; }
            void json_free_serialized_string(char *s) { (void)s; }
            int toml_rtob(toml_raw_t s, int *ret) { (void)s; (void)ret; return 0; }
        "#;
        let mut tmap = CTypedefMap::default();
        mine_typedefs_from_src(hdr, &mut tmap);
        assert!(tmap.ptr_handles.contains("re_t"));
        assert!(tmap.non_handles.contains("sds"));
        assert!(!tmap.buf_aliases.contains_key("sds"));
        assert_eq!(tmap.buf_aliases.get("toml_raw_t"), Some(&CType::ConstCharPtr));

        let sigs = parse_c_all_functions_with_typedefs(src, &tmap);
        let names: Vec<&str> = sigs.iter().map(|s| s.name.as_str()).collect();
        // `internal_helper` (static_inline), `sdsfree` (sds non-handle), `sdsfreesplitres` (sds*) all excluded!
        assert!(!names.contains(&"internal_helper"));
        assert!(!names.contains(&"sdsfree"));
        assert!(!names.contains(&"sdsfreesplitres"));
        assert!(names.contains(&"re_compile"));
        assert!(names.contains(&"toml_rtob"));
        // `json_free_serialized_string` must NOT be classified as stateless MutCStr
        let jfree = sigs.iter().find(|s| s.name == "json_free_serialized_string").unwrap();
        assert!(classify_c_sig(jfree).is_none());
    }

    #[test]
    fn strips_extern_dllexport_macros_skips_libc_and_rejects_enum_ix_as_len() {
        let hdr = "enum tg_index { TG_NONE = 0 };";
        let src = r#"
            JSON_EXTERN bool json_valid(const char *json_str) { return json_str != 0; }
            UTF8PROC_DLLEXPORT bool utf8proc_codepoint_valid(int32_t uc) { return uc >= 0; }
            char *strdup(const char *s) { return (char *)s; }
            int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) { (void)data; (void)size; return 0; }
            int tg_parse_geojson_ix(const char *geojson, enum tg_index ix) { (void)geojson; (void)ix; return 0; }
        "#;
        let mut tmap = CTypedefMap::default();
        mine_typedefs_from_src(hdr, &mut tmap);
        let sigs = parse_c_all_functions_with_typedefs(src, &tmap);
        let names: Vec<&str> = sigs.iter().map(|s| s.name.as_str()).collect();
        assert!(names.contains(&"json_valid"));
        assert!(names.contains(&"utf8proc_codepoint_valid"));
        assert!(!names.contains(&"strdup"));
        assert!(!names.contains(&"LLVMFuzzerTestOneInput"));
        let tg = sigs.iter().find(|s| s.name == "tg_parse_geojson_ix").unwrap();
        assert!(classify_c_sig(tg).is_none());
    }
}

