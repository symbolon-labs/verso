//! Zero-test coverage-guided evolutionary + differential probe synthesizer (`verso probe` v0.4.0).
//!
//! Combines three engines in a single zero-dependency Rust module inside the OS deny-default sandbox:
//! 1. Source-literal dictionary mining (`literals.rs`) from target files and local headers.
//! 2. In-process Clang `-fsanitize-coverage=trace-pc-guard` coverage-guided evolutionary fuzzing
//!    under `UBSan+ASan` with exact-size heap allocations (`malloc(len)` / `malloc(len+1)`).
//! 3. Multi-profile differential replay (`-O0`, `-O2`, `-O3`) of BOTH deterministic boundary grids
//!    AND every coverage-increasing input evolved during Stage A, plus stateful Rust `impl Struct`
//!    lifecycle synthesis across `debug`, `--release`, and `-C overflow-checks=on`.

use crate::json::Json;
use crate::literals::{c_hex_array, mine_c_files, mine_rust_files, LiteralDict};
use crate::repro::synthesize_and_minimize_reproducer;
use crate::sandbox::{run_command, verify_canary};
use crate::sha256::hash_bytes;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

static PROBE_SEQ: AtomicU64 = AtomicU64::new(1);

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CType {
    Void,
    Bool,
    OpaquePtr,
    I8,
    I16,
    I32,
    I64,
    U8,
    U16,
    U32,
    U64,
    SizeT,
    Int,
    UInt,
    Float,
    Double,
    ConstU8Ptr,
    ConstCharPtr,
    ConstVoidPtr,
    U8MutPtr,
    CharMutPtr,
    VoidMutPtr,
    U32OutPtr,
    I32OutPtr,
    IntOutPtr,
    SizeOutPtr,
}

#[derive(Debug, Clone)]
pub struct CParam {
    pub name: String,
    pub ty: CType,
}

#[derive(Debug, Clone)]
pub struct CFuncSig {
    pub name: String,
    pub ret: CType,
    pub params: Vec<CParam>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RustType {
    Bool,
    I8,
    I16,
    I32,
    I64,
    U8,
    U16,
    U32,
    U64,
    Usize,
    Isize,
    F32,
    F64,
    StrSlice,
    ByteSlice,
    F32Slice,
    F32MutSlice,
}

#[derive(Debug, Clone)]
pub struct RustParam {
    pub ty: RustType,
}

#[derive(Debug, Clone)]
pub struct RustFuncSig {
    pub module_path: String,
    pub name: String,
    pub params: Vec<RustParam>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CtorRetKind {
    Direct,
    Option,
    Result,
}

#[derive(Debug, Clone)]
pub struct RustMethodSig {
    pub name: String,
    pub is_mut: bool,
    pub params: Vec<RustParam>,
    pub fallible: bool,
}

#[derive(Debug, Clone)]
pub struct RustImplSig {
    pub module_path: String,
    pub type_name: String,
    pub ctor_params: Vec<RustParam>,
    pub ctor_ret: CtorRetKind,
    pub methods: Vec<RustMethodSig>,
}

#[derive(Debug, Clone)]
pub struct ProbeFinding {
    pub function: String,
    pub kind: String,
    pub input: String,
    pub detail: String,
}

#[derive(Debug, Clone)]
pub struct ProbeProfileRun {
    pub name: String,
    pub build_exit: i32,
    pub run_exit: i32,
    pub timed_out: bool,
    pub duration_ms: u64,
    pub calls_completed: usize,
    pub stderr_tail: String,
    pub results: BTreeMap<usize, (String, String)>, // call_id -> (input_desc, output_desc)
}

#[derive(Debug, Clone)]
pub struct CoverageStats {
    pub edges_hit: usize,
    pub edges_total: usize,
    pub evo_iters: usize,
    pub corpus_size: usize,
}

#[derive(Debug, Clone)]
pub struct ProbeReport {
    pub kind: String,
    pub functions: Vec<String>,
    pub total_inputs: usize,
    pub coverage: Option<CoverageStats>,
    pub profiles: Vec<ProbeProfileRun>,
    pub findings: Vec<ProbeFinding>,
    pub repro_c: Option<String>,
    pub repro_verified: bool,
    pub repro_calls: usize,
    pub repro_orig_trace: usize,
    pub passed: bool,
    pub canary_ok: bool,
    pub report_sha256: String,
}

#[derive(Debug, Clone)]
enum EvoInput {
    Buf(Vec<u8>),
    Str(Vec<u8>),
    Scalars(Vec<i64>),
}

fn strip_c_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    while i < bytes.len() {
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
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
        "const uint8_t*" | "const unsigned char*" => Some(CType::ConstU8Ptr),
        "const void*" => Some(CType::ConstVoidPtr),
        "const char*" => {
            if is_return {
                Some(CType::OpaquePtr)
            } else {
                Some(CType::ConstCharPtr)
            }
        }
        "uint8_t*" | "unsigned char*" => {
            if is_return {
                Some(CType::OpaquePtr)
            } else {
                Some(CType::U8MutPtr)
            }
        }
        "char*" => {
            if is_return {
                Some(CType::OpaquePtr)
            } else {
                Some(CType::CharMutPtr)
            }
        }
        "void*" => {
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

/// Extract probeable non-static C function definitions from a C source string.
pub fn parse_c_functions(src: &str) -> Vec<CFuncSig> {
    let clean = strip_c_comments(src);
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    let chars: Vec<char> = clean.chars().collect();
    let mut depth = 0usize;
    let mut stmt_start = 0usize;
    let mut i = 0usize;

    while i < chars.len() {
        match chars[i] {
            '{' => {
                if depth == 0 {
                    let header: String = chars[stmt_start..i].iter().collect();
                    if let Some(sig) = try_parse_c_header(&header) {
                        if sig.name != "main" && seen.insert(sig.name.clone()) {
                            out.push(sig);
                        }
                    }
                }
                depth += 1;
            }
            '}' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    stmt_start = i + 1;
                }
            }
            ';' if depth == 0 => {
                stmt_start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    out
}

fn try_parse_c_header(raw_header: &str) -> Option<CFuncSig> {
    let lines: Vec<&str> = raw_header
        .lines()
        .filter(|l| !l.trim_start().starts_with('#'))
        .collect();
    let joined = lines.join(" ");
    let s = joined.trim();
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

    let last_ws = before.rfind(char::is_whitespace)?;
    let ret_str = before[..last_ws].trim();
    let fname = before[last_ws..].trim();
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
    };
    classify_c_sig(&sig)?;
    Some(sig)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CSigPattern {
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

fn classify_c_sig(sig: &CFuncSig) -> Option<CSigPattern> {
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

fn c_fmt_expr(t: &CType, var: &str) -> String {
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
        CType::Float | CType::Double => format!("printf(\"%.6g\", (double){var});"),
        _ => "printf(\"ptr\");".into(),
    }
}

fn emit_c_call_and_ret(sig: &CFuncSig, call_args: &str, suffix: &str) -> String {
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

/// Generate a standalone C11 driver.
/// When `with_cov_evo == true`, includes LLVM SanitizerCoverage (`trace-pc-guard`) callbacks
/// and runs an in-process coverage-guided mutation loop seeded with mined source literals.
/// When `with_cov_evo == false`, replays the deterministic grid PLUS any `replay_evo` inputs
/// discovered during the coverage phase (for `-O0` vs `-O2` vs `-O3` differential verification).
fn synthesize_c_driver(
    sigs: &[CFuncSig],
    dict: &LiteralDict,
    with_cov_evo: bool,
    is_cpp: bool,
    replay_evo: &BTreeMap<usize, Vec<EvoInput>>,
) -> String {
    let mut s = String::new();
    s.push_str(
        "#define _POSIX_C_SOURCE 200809L\n\
         #include <inttypes.h>\n\
         #include <limits.h>\n\
         #include <math.h>\n\
         #include <signal.h>\n\
         #include <stdbool.h>\n\
         #include <stddef.h>\n\
         #include <stdint.h>\n\
         #include <stdio.h>\n\
         #include <stdlib.h>\n\
         #include <string.h>\n\
         #include <time.h>\n\
         #include <unistd.h>\n\n",
    );

    for sig in sigs {
        let plist = sig
            .params
            .iter()
            .map(|p| format!("{} {}", c_type_str(&p.ty), p.name))
            .collect::<Vec<_>>()
            .join(", ");
        s.push_str(&format!(
            "extern {} {}({});\n",
            c_type_str(&sig.ret),
            sig.name,
            plist
        ));
    }

    if with_cov_evo {
        let ext_c = if is_cpp { "extern \"C\" " } else { "" };
        s.push_str(&format!(
            r#"
/* === In-process LLVM SanitizerCoverage (trace-pc-guard) feedback === */
#define COV_MAX_GUARDS 65536u
static uint8_t g_seen_edge[COV_MAX_GUARDS];
static uint32_t g_total_edges = 0;
static uint32_t g_edges_hit = 0;
static uint32_t g_new_edges = 0;

{ext_c}void __sanitizer_cov_trace_pc_guard_init(uint32_t *start, uint32_t *stop) {{
    static uint32_t N = 0;
    if (start == stop || *start) return;
    for (uint32_t *x = start; x < stop; x++) {{
        if (N + 1 < COV_MAX_GUARDS) *x = ++N;
        else *x = 0;
    }}
    g_total_edges = N;
}}

{ext_c}void __sanitizer_cov_trace_pc_guard(uint32_t *guard) {{
    uint32_t id = *guard;
    if (id == 0 || id >= COV_MAX_GUARDS) return;
    if (!g_seen_edge[id]) {{
        g_seen_edge[id] = 1;
        g_edges_hit++;
        g_new_edges++;
    }}
}}

static uint64_t now_ms(void) {{
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000ULL + (uint64_t)ts.tv_nsec / 1000000ULL;
}}
"#
        ));
    }

    // Emit mined source-literal tables
    s.push_str("\nstatic const int64_t MINED_INTS[] = { 0");
    for &v in &dict.ints {
        s.push_str(&format!(", {v}LL"));
    }
    s.push_str(" };\nstatic const size_t N_MINED_INTS = ");
    s.push_str(&format!("{};\n", dict.ints.len() + 1));

    s.push_str("typedef struct { size_t len; uint8_t bytes[32]; } DictStr;\n");
    s.push_str("static const DictStr DICT_STRS[] = {\n");
    s.push_str("    {1, {0x00}},\n");
    for bs in &dict.strings {
        let clamped = &bs[..bs.len().min(32)];
        s.push_str(&format!(
            "    {{{}, {}}},\n",
            clamped.len(),
            c_hex_array(clamped)
        ));
    }
    s.push_str("};\nstatic const size_t N_DICT_STRS = sizeof(DICT_STRS)/sizeof(DICT_STRS[0]);\n");

    s.push_str(
        r#"
static uint64_t rng_state = 0x9e3779b97f4a7c15ULL;
static uint64_t next_u64(void) {
    uint64_t x = rng_state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    rng_state = x;
    return x * 0x2545F4914F6CDD1DULL;
}

static const int32_t B_I32[] = {
    INT32_MIN, INT32_MIN + 1, -100000, -1, 0, 1, 2, 4, 7, 16,
    999, 1000, 4096, 100000, 1073741823, 1073741824, INT32_MAX - 2, INT32_MAX - 1, INT32_MAX
};
static const int32_t B_I32_POS[] = {
    0, 1, 2, 16, 1000, 4096, 100000, 1073741823, 1073741824, INT32_MAX - 2, INT32_MAX - 1, INT32_MAX
};
static const int64_t B_I64[] = {
    INT64_MIN, -1000000LL, -1, 0, 1, 4, 4096, INT32_MAX, (int64_t)INT32_MAX + 1, INT64_MAX - 1, INT64_MAX
};
static const uint32_t B_U32[] = {
    0u, 1u, 2u, 4u, 15u, 16u, 256u, 1024u, 0x7FFFFFFFu, 0x80000000u,
    0xFFFFFFF0u, 0xFFFFFFFCu, 0xFFFFFFFEu, 0xFFFFFFFFu
};
static const uint64_t B_U64[] = {
    0ULL, 1ULL, 7ULL, 16ULL, 4096ULL, 0xFFFFFFFFULL, UINT64_MAX - 16ULL, UINT64_MAX - 1ULL, UINT64_MAX
};
static const size_t B_SZ[] = {
    0, 1, 2, 4, 6, 7, 8, 16, 32, 64, 4096, 8192, SIZE_MAX - 16, SIZE_MAX - 3, SIZE_MAX - 1, SIZE_MAX
};
static const double B_FLT[] = {
    -1000.0, -1.0, -0.0, 0.0, 1e-6, 1.0, 1000.0, 1e30
};

typedef struct { const char *tag; size_t len; uint8_t bytes[16]; int is_null; } BufCase;
static const BufCase B_BUFS[] = {
    {"empty", 0, {0}, 0},
    {"ascii_A", 1, {'A'}, 0},
    {"zero_1", 1, {0x00}, 0},
    {"high_1", 1, {0x7F}, 0},
    {"cont_1", 1, {0x80}, 0},
    {"ff_1", 1, {0xFF}, 0},
    {"varint_300", 2, {0xAC, 0x02}, 0},
    {"utf8_overlong_slash", 2, {0xC0, 0xAF}, 0},
    {"utf8_valid_2", 2, {0xC3, 0xA9}, 0},
    {"utf8_surrogate", 3, {0xED, 0xA0, 0x80}, 0},
    {"utf8_valid_4", 4, {0xF4, 0x8F, 0xBF, 0xBF}, 0},
    {"utf8_above_max", 4, {0xF4, 0x90, 0x80, 0x80}, 0},
    {"varint_max32", 5, {0xFF, 0xFF, 0xFF, 0xFF, 0x0F}, 0},
    {"varint_ov10", 5, {0x80, 0x80, 0x80, 0x80, 0x10}, 0},
    {"varint_ov20", 5, {0x80, 0x80, 0x80, 0x80, 0x20}, 0},
    {"varint_long10", 10, {0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0x01}, 0},
    {"twin_a", 4, {1, 2, 3, 4}, 0},
    {"twin_b", 4, {0, 3, 3, 4}, 0},
    {"null_len0", 0, {0}, 1},
    {"null_len4", 4, {0}, 1},
};

static const char *B_STRS[] = {
    "", "0", "-1", "null", "true", "false", "\"a\"", "{}", "[]",
    "{\"a\":1,\"b\":[true,null]}", "[[[[[[[[[[[[[[[[", "\"\\u0000\"",
    "1e999999", "-0.0e-999", "\"unterminated", "{,}", "%s%n", "\\\\x",
};

static uint8_t *alloc_exact_bytes(const uint8_t *src, size_t len) {
    uint8_t *p = (uint8_t *)malloc(len ? len : 1);
    if (p && len) memcpy(p, src, len);
    return p;
}

static char *alloc_exact_cstr(const uint8_t *src, size_t len) {
    char *p = (char *)malloc(len + 1);
    if (p) {
        if (len) memcpy(p, src, len);
        p[len] = '\0';
    }
    return p;
}

static uint8_t *alloc_exact(const BufCase *bc) {
    if (bc->is_null) return NULL;
    return alloc_exact_bytes(bc->bytes, bc->len);
}

static void print_hex(const uint8_t *b, size_t n) {
    for (size_t i = 0; i < n; i++) printf("%02x", b[i]);
}
"#,
    );

    if with_cov_evo {
        s.push_str(
            r#"
#define MAX_CORPUS 64
#define MAX_BUF_LEN 96
typedef struct { size_t len; uint8_t data[MAX_BUF_LEN]; } EvoBuf;

/* === Zero-syscall crash-ring-buffer (20,000+ muts/fn, exact trace on crash for ddmin) === */
#define RING_SLOTS 256u
typedef struct {
    size_t call_id;
    const char *fname;
    uint8_t mode; /* 1=str1, 2=str2, 3=buf1_len, 4=buf1_len_out, 5=buf2_lens, 6=scalars, 7=src_dst_cap, 8=buf_len_sc */
    uint8_t a[MAX_BUF_LEN];
    size_t alen;
    uint8_t b[MAX_BUF_LEN];
    size_t blen;
    int64_t sc[8];
    uint8_t nsc;
} RingSlot;
static RingSlot g_ring[RING_SLOTS];
static size_t g_ring_n = 0;
static volatile sig_atomic_t g_ring_dumped = 0;

static void ring_rec_str1(size_t cid, const char *fn, const uint8_t *p, size_t n) {
    RingSlot *r = &g_ring[g_ring_n & (RING_SLOTS - 1u)];
    r->call_id = cid; r->fname = fn; r->mode = 1;
    r->alen = n < MAX_BUF_LEN ? n : MAX_BUF_LEN;
    if (r->alen) memcpy(r->a, p, r->alen);
    g_ring_n++;
}
static void ring_rec_str2(size_t cid, const char *fn, const uint8_t *pa, size_t na, const uint8_t *pb, size_t nb) {
    RingSlot *r = &g_ring[g_ring_n & (RING_SLOTS - 1u)];
    r->call_id = cid; r->fname = fn; r->mode = 2;
    r->alen = na < MAX_BUF_LEN ? na : MAX_BUF_LEN;
    r->blen = nb < MAX_BUF_LEN ? nb : MAX_BUF_LEN;
    if (r->alen) memcpy(r->a, pa, r->alen);
    if (r->blen) memcpy(r->b, pb, r->blen);
    g_ring_n++;
}
static void ring_rec_buf1(size_t cid, const char *fn, const uint8_t *p, size_t n, int has_out) {
    RingSlot *r = &g_ring[g_ring_n & (RING_SLOTS - 1u)];
    r->call_id = cid; r->fname = fn; r->mode = has_out ? 4 : 3;
    r->alen = n < MAX_BUF_LEN ? n : MAX_BUF_LEN;
    if (r->alen) memcpy(r->a, p, r->alen);
    g_ring_n++;
}
static void ring_rec_buf2(size_t cid, const char *fn, const uint8_t *pa, size_t na, const uint8_t *pb, size_t nb) {
    RingSlot *r = &g_ring[g_ring_n & (RING_SLOTS - 1u)];
    r->call_id = cid; r->fname = fn; r->mode = 5;
    r->alen = na < MAX_BUF_LEN ? na : MAX_BUF_LEN;
    r->blen = nb < MAX_BUF_LEN ? nb : MAX_BUF_LEN;
    if (r->alen) memcpy(r->a, pa, r->alen);
    if (r->blen) memcpy(r->b, pb, r->blen);
    g_ring_n++;
}
static void ring_rec_scalars(size_t cid, const char *fn, const int64_t *vals, uint8_t n) {
    RingSlot *r = &g_ring[g_ring_n & (RING_SLOTS - 1u)];
    r->call_id = cid; r->fname = fn; r->mode = 6; r->nsc = n < 8 ? n : 8;
    for (uint8_t k = 0; k < r->nsc; k++) r->sc[k] = vals[k];
    g_ring_n++;
}
static void ring_rec_src_dst(size_t cid, const char *fn, const uint8_t *p, size_t n, size_t cap) {
    RingSlot *r = &g_ring[g_ring_n & (RING_SLOTS - 1u)];
    r->call_id = cid; r->fname = fn; r->mode = 7;
    r->alen = n < MAX_BUF_LEN ? n : MAX_BUF_LEN;
    r->blen = cap;
    if (r->alen) memcpy(r->a, p, r->alen);
    g_ring_n++;
}
static void ring_rec_buf_sc(size_t cid, const char *fn, const uint8_t *p, size_t n, int64_t sv) {
    RingSlot *r = &g_ring[g_ring_n & (RING_SLOTS - 1u)];
    r->call_id = cid; r->fname = fn; r->mode = 8;
    r->alen = n < MAX_BUF_LEN ? n : MAX_BUF_LEN;
    if (r->alen) memcpy(r->a, p, r->alen);
    r->sc[0] = sv; r->nsc = 1;
    g_ring_n++;
}

static void rw_str(const char *s) {
    size_t n = 0; while (s[n]) n++;
    if (n) { ssize_t _w = write(1, s, n); (void)_w; }
}
static void rw_u64(uint64_t v) {
    char tmp[32]; int i = 0;
    if (v == 0) { tmp[i++] = '0'; }
    else { while (v > 0 && i < 31) { tmp[i++] = (char)('0' + (v % 10u)); v /= 10u; } }
    char rev[32]; for (int j = 0; j < i; j++) rev[j] = tmp[i - 1 - j];
    ssize_t _w = write(1, rev, (size_t)i); (void)_w;
}
static void rw_i64(int64_t v) {
    if (v < 0) {
        rw_str("-");
        rw_u64((uint64_t)(-(v + 1)) + 1ULL);
    } else {
        rw_u64((uint64_t)v);
    }
}
static void rw_hex(const uint8_t *b, size_t n) {
    static const char H[] = "0123456789abcdef";
    char out[MAX_BUF_LEN * 2];
    if (n > MAX_BUF_LEN) n = MAX_BUF_LEN;
    for (size_t i = 0; i < n; i++) {
        out[i * 2] = H[(b[i] >> 4) & 0xFu];
        out[i * 2 + 1] = H[b[i] & 0xFu];
    }
    if (n) { ssize_t _w = write(1, out, n * 2); (void)_w; }
}
static void dump_crash_ring(void) {
    if (g_ring_dumped) return;
    g_ring_dumped = 1;
    size_t total = g_ring_n;
    if (total == 0) return;
    size_t start = total > RING_SLOTS ? total - RING_SLOTS : 0;
    for (size_t i = start; i < total; i++) {
        const RingSlot *r = &g_ring[i & (RING_SLOTS - 1u)];
        if (!r->fname) continue;
        rw_str("CALL "); rw_u64((uint64_t)r->call_id); rw_str(" ");
        rw_str(r->fname); rw_str("(");
        if (r->mode == 1) {
            rw_str("hex:"); rw_hex(r->a, r->alen);
        } else if (r->mode == 2) {
            rw_str("hex:"); rw_hex(r->a, r->alen);
            rw_str(", hex:"); rw_hex(r->b, r->blen);
        } else if (r->mode == 3) {
            rw_str("hex:"); rw_hex(r->a, r->alen);
            rw_str(", "); rw_u64((uint64_t)r->alen);
        } else if (r->mode == 4) {
            rw_str("hex:"); rw_hex(r->a, r->alen);
            rw_str(", "); rw_u64((uint64_t)r->alen);
            rw_str(", &out");
        } else if (r->mode == 5) {
            rw_str("hex:"); rw_hex(r->a, r->alen);
            rw_str(", "); rw_u64((uint64_t)r->alen);
            rw_str(", hex:"); rw_hex(r->b, r->blen);
            rw_str(", "); rw_u64((uint64_t)r->blen);
        } else if (r->mode == 6) {
            for (uint8_t k = 0; k < r->nsc; k++) {
                if (k > 0) rw_str(", ");
                rw_i64(r->sc[k]);
            }
        } else if (r->mode == 7) {
            rw_str("hex:"); rw_hex(r->a, r->alen);
            rw_str(", "); rw_u64((uint64_t)r->alen);
            rw_str(", dst, "); rw_u64((uint64_t)r->blen);
        } else if (r->mode == 8) {
            rw_str("hex:"); rw_hex(r->a, r->alen);
            rw_str(", "); rw_u64((uint64_t)r->alen);
            rw_str(", "); rw_i64(r->sc[0]);
        }
        rw_str(")\n");
    }
}
static void on_crash_signal(int sig) {
    dump_crash_ring();
    signal(sig, SIG_DFL);
    raise(sig);
}
static void install_crash_handlers(void) {
    signal(SIGABRT, on_crash_signal);
    signal(SIGTRAP, on_crash_signal);
    signal(SIGILL, on_crash_signal);
    signal(SIGFPE, on_crash_signal);
#if !defined(__SANITIZE_ADDRESS__) && !(defined(__has_feature) && __has_feature(address_sanitizer))
    signal(SIGSEGV, on_crash_signal);
    signal(SIGBUS, on_crash_signal);
#endif
}

static size_t mutate_buf(const EvoBuf *corpus, size_t ccount, uint8_t *out, int is_cstr) {
    const EvoBuf *base = &corpus[next_u64() % ccount];
    size_t len = base->len;
    if (len > MAX_BUF_LEN) len = MAX_BUF_LEN;
    if (len) memcpy(out, base->data, len);
    int steps = 1 + (int)(next_u64() % 3);
    static const uint8_t INTERESTING[8] = {0x00, 0x01, 0x20, 0x22, 0x5B, 0x7B, 0x7F, 0xFF};
    for (int st = 0; st < steps; st++) {
        uint64_t op = next_u64() % 8;
        if (op == 0 && len > 0) {
            /* bit flip */
            size_t pos = next_u64() % len;
            out[pos] ^= (uint8_t)(1u << (next_u64() % 8));
        } else if (op == 1 && len > 0) {
            /* byte arithmetic */
            size_t pos = next_u64() % len;
            int delta = (int)(next_u64() % 71) - 35;
            out[pos] = (uint8_t)((int)out[pos] + delta);
        } else if (op == 2 && len > 0) {
            /* interesting byte overwrite */
            out[next_u64() % len] = INTERESTING[next_u64() % 8];
        } else if (op == 3 && len < MAX_BUF_LEN - 1) {
            /* insert random byte */
            size_t pos = next_u64() % (len + 1);
            memmove(out + pos + 1, out + pos, len - pos);
            out[pos] = (uint8_t)(next_u64() & 0xFF);
            len++;
        } else if (op == 4 && len > 1) {
            /* delete slice */
            size_t pos = next_u64() % len;
            size_t del = 1 + (next_u64() % (len - pos > 8 ? 8 : len - pos));
            memmove(out + pos, out + pos + del, len - pos - del);
            len -= del;
        } else if (op == 5 && N_DICT_STRS > 1) {
            /* splice mined source-literal token */
            const DictStr *ds = &DICT_STRS[1 + (next_u64() % (N_DICT_STRS - 1))];
            size_t pos = (len > 0) ? (next_u64() % (len + 1)) : 0;
            size_t ins = ds->len;
            if (pos + ins > MAX_BUF_LEN) ins = MAX_BUF_LEN - pos;
            if (ins > 0) {
                memcpy(out + pos, ds->bytes, ins);
                if (pos + ins > len) len = pos + ins;
            }
        } else if (op == 6 && ccount > 1) {
            /* crossover splice with another corpus winner */
            const EvoBuf *other = &corpus[next_u64() % ccount];
            if (other->len > 0 && len > 0) {
                size_t cut = next_u64() % len;
                size_t take = other->len;
                if (cut + take > MAX_BUF_LEN) take = MAX_BUF_LEN - cut;
                memcpy(out + cut, other->data, take);
                len = cut + take;
            }
        } else if (len > 0 && len * 2 <= MAX_BUF_LEN) {
            /* duplicate prefix (triggers nesting / expansion traps) */
            memcpy(out + len, out, len);
            len *= 2;
        }
    }
    if (is_cstr) {
        for (size_t i = 0; i < len; i++) {
            if (out[i] == 0) out[i] = 'a';
        }
    }
    return len;
}
"#,
        );
    }

    s.push_str(
        "int main(int argc, char **argv) {\n\
             setvbuf(stdout, NULL, _IONBF, 0);\n",
    );
    if with_cov_evo {
        s.push_str("    install_crash_handlers();\n");
    }
    s.push_str("    int target = (argc > 1) ? atoi(argv[1]) : -1;\n");

    let prime_divs: [usize; 8] = [1, 3, 7, 11, 17, 23, 29, 31];
    let prime_muls: [usize; 8] = [1, 2, 5, 7, 11, 13, 17, 19];

    for (fn_idx, sig) in sigs.iter().enumerate() {
        let pat = classify_c_sig(sig).expect("filtered sig");
        s.push_str(&format!(
            "    /* === Probe [{fn_idx}]: {} === */\n\
             if (target < 0 || target == {fn_idx}) {{\n\
                 size_t call_id = (size_t){fn_idx} * 10000u;\n\
                 rng_state = 0x9e3779b97f4a7c15ULL ^ (uint64_t)({fn_idx} + 1);\n",
            sig.name
        ));

        match pat {
            CSigPattern::SingleCStr => {
                if with_cov_evo {
                    s.push_str("        EvoBuf corpus[MAX_CORPUS]; size_t ccount = 0;\n");
                }
                // Deterministic seeds (B_STRS + NULL + mined DICT_STRS)
                s.push_str(&format!(
                    "        const size_t n_str = sizeof(B_STRS) / sizeof(B_STRS[0]);\n\
                             for (size_t i = 0; i < n_str; i++) {{\n\
                                 size_t l = strlen(B_STRS[i]);\n\
                                 char *p = alloc_exact_cstr((const uint8_t *)B_STRS[i], l);\n\
                                 printf(\"CALL %zu {}(hex:\", call_id); print_hex((const uint8_t *)B_STRS[i], l); printf(\")\\n\");\n\
                                 {} {}\n\
                                 {} call_id++; free(p);\n\
                             }}\n\
                             printf(\"CALL %zu {}(NULL)\\n\", call_id);\n\
                             {}\n\
                             call_id++;\n",
                    sig.name,
                    if with_cov_evo { "g_new_edges = 0;" } else { "" },
                    emit_c_call_and_ret(sig, "p", ""),
                    if with_cov_evo {
                        "if (g_new_edges > 0 && ccount < MAX_CORPUS) {\n\
                                 size_t cl = l < MAX_BUF_LEN ? l : MAX_BUF_LEN;\n\
                                 corpus[ccount].len = cl; if (cl) memcpy(corpus[ccount].data, B_STRS[i], cl); ccount++;\n\
                             }"
                        .to_string()
                    } else {
                        String::new()
                    },
                    sig.name,
                    emit_c_call_and_ret(sig, "NULL", ""),
                ));

                // Mined dictionary strings
                s.push_str(&format!(
                    "        for (size_t i = 1; i < N_DICT_STRS; i++) {{\n\
                                 size_t l = DICT_STRS[i].len;\n\
                                 char *p = alloc_exact_cstr(DICT_STRS[i].bytes, l);\n\
                                 printf(\"CALL %zu {}(hex:\", call_id); print_hex(DICT_STRS[i].bytes, l); printf(\")\\n\");\n\
                                 {} {}\n\
                                 {} call_id++; free(p);\n\
                             }}\n",
                    sig.name,
                    if with_cov_evo { "g_new_edges = 0;" } else { "" },
                    emit_c_call_and_ret(sig, "p", ""),
                    if with_cov_evo {
                        "if (g_new_edges > 0 && ccount < MAX_CORPUS) { corpus[ccount].len = l; memcpy(corpus[ccount].data, DICT_STRS[i].bytes, l); ccount++; }"
                    } else {
                        ""
                    }
                ));

                if with_cov_evo {
                    s.push_str(&format!(
                        "        if (ccount == 0) {{ corpus[0].len = 2; corpus[0].data[0] = '{{'; corpus[0].data[1] = '}}'; ccount = 1; }}\n\
                                 size_t evo_id = (size_t){fn_idx} * 10000u + 5000u;\n\
                                 uint64_t t0 = now_ms(); size_t evo_n = 0;\n\
                                 uint8_t mut[MAX_BUF_LEN];\n\
                                 for (size_t it = 0; it < 20000; it++) {{\n\
                                     if ((it & 255u) == 255u && (now_ms() - t0) > 220ULL) break;\n\
                                     size_t ml = mutate_buf(corpus, ccount, mut, 1);\n\
                                     char *p = alloc_exact_cstr(mut, ml);\n\
                                     ring_rec_str1(evo_id, \"{}\", mut, ml);\n\
                                     g_new_edges = 0;\n\
                                     (void){}(p);\n\
                                     free(p);\n\
                                     if (g_new_edges > 0) {{\n\
                                         if (ccount < MAX_CORPUS) {{ corpus[ccount].len = ml; if (ml) memcpy(corpus[ccount].data, mut, ml); ccount++; }}\n\
                                         printf(\"EVO_STR {fn_idx} \"); print_hex(mut, ml); printf(\"\\n\");\n\
                                     }}\n\
                                     evo_id++; evo_n++;\n\
                                 }}\n\
                                 printf(\"COV {fn_idx} %u %u %zu %zu\\n\", g_edges_hit, g_total_edges, evo_n, ccount);\n",
                        sig.name, sig.name
                    ));
                } else if let Some(evos) = replay_evo.get(&fn_idx) {
                    s.push_str(&format!("        call_id = (size_t){fn_idx} * 10000u + 5000u;\n"));
                    for ev in evos {
                        if let EvoInput::Str(bs) = ev {
                            s.push_str(&format!(
                                "        {{ static const uint8_t eb[] = {}; size_t el = {}; char *p = alloc_exact_cstr(eb, el);\n\
                                           printf(\"CALL %zu {}(hex:\", call_id); print_hex(eb, el); printf(\")\\n\");\n\
                                           {}\n\
                                           call_id++; free(p); }}\n",
                                c_hex_array(bs),
                                bs.len(),
                                sig.name,
                                emit_c_call_and_ret(sig, "p", "")
                            ));
                        }
                    }
                }
            }
            CSigPattern::MutCStr => {
                if with_cov_evo {
                    s.push_str("        EvoBuf corpus[MAX_CORPUS]; size_t ccount = 0;\n");
                }
                s.push_str(&format!(
                    "        const size_t n_str = sizeof(B_STRS) / sizeof(B_STRS[0]);\n\
                             for (size_t i = 0; i < n_str; i++) {{\n\
                                 size_t l = strlen(B_STRS[i]);\n\
                                 char *p = alloc_exact_cstr((const uint8_t *)B_STRS[i], l);\n\
                                 printf(\"CALL %zu {}(hex:\", call_id); print_hex((const uint8_t *)B_STRS[i], l); printf(\")\\n\");\n\
                                 {} {}\n\
                                 {} call_id++; free(p);\n\
                             }}\n\
                             printf(\"CALL %zu {}(NULL)\\n\", call_id);\n\
                             {}\n\
                             call_id++;\n",
                    sig.name,
                    if with_cov_evo { "g_new_edges = 0;" } else { "" },
                    emit_c_call_and_ret(sig, "p", ""),
                    if with_cov_evo {
                        "if (g_new_edges > 0 && ccount < MAX_CORPUS) {\n\
                                 size_t cl = l < MAX_BUF_LEN ? l : MAX_BUF_LEN;\n\
                                 corpus[ccount].len = cl; if (cl) memcpy(corpus[ccount].data, B_STRS[i], cl); ccount++;\n\
                             }"
                        .to_string()
                    } else {
                        String::new()
                    },
                    sig.name,
                    emit_c_call_and_ret(sig, "NULL", ""),
                ));
                if with_cov_evo {
                    s.push_str(&format!(
                        "        if (ccount == 0) {{ corpus[0].len = 3; memcpy(corpus[0].data, \" a \", 3); ccount = 1; }}\n\
                                 size_t evo_id = (size_t){fn_idx} * 10000u + 5000u;\n\
                                 uint64_t t0 = now_ms(); size_t evo_n = 0;\n\
                                 uint8_t mut[MAX_BUF_LEN];\n\
                                 for (size_t it = 0; it < 20000; it++) {{\n\
                                     if ((it & 255u) == 255u && (now_ms() - t0) > 220ULL) break;\n\
                                     size_t ml = mutate_buf(corpus, ccount, mut, 1);\n\
                                     char *p = alloc_exact_cstr(mut, ml);\n\
                                     ring_rec_str1(evo_id, \"{}\", mut, ml);\n\
                                     g_new_edges = 0;\n\
                                     (void){}(p);\n\
                                     free(p);\n\
                                     if (g_new_edges > 0) {{\n\
                                         if (ccount < MAX_CORPUS) {{ corpus[ccount].len = ml; if (ml) memcpy(corpus[ccount].data, mut, ml); ccount++; }}\n\
                                         printf(\"EVO_STR {fn_idx} \"); print_hex(mut, ml); printf(\"\\n\");\n\
                                     }}\n\
                                     evo_id++; evo_n++;\n\
                                 }}\n\
                                 printf(\"COV {fn_idx} %u %u %zu %zu\\n\", g_edges_hit, g_total_edges, evo_n, ccount);\n",
                        sig.name, sig.name
                    ));
                } else if let Some(evos) = replay_evo.get(&fn_idx) {
                    s.push_str(&format!("        call_id = (size_t){fn_idx} * 10000u + 5000u;\n"));
                    for ev in evos {
                        if let EvoInput::Str(bs) = ev {
                            s.push_str(&format!(
                                "        {{ static const uint8_t eb[] = {}; size_t el = {}; char *p = alloc_exact_cstr(eb, el);\n\
                                           printf(\"CALL %zu {}(hex:\", call_id); print_hex(eb, el); printf(\")\\n\");\n\
                                           {}\n\
                                           call_id++; free(p); }}\n",
                                c_hex_array(bs),
                                bs.len(),
                                sig.name,
                                emit_c_call_and_ret(sig, "p", "")
                            ));
                        }
                    }
                }
            }
            CSigPattern::DualCStr => {
                let has_out = sig.params.len() == 3;
                if with_cov_evo {
                    s.push_str("        EvoBuf corpus[MAX_CORPUS]; size_t ccount = 0;\n");
                }
                s.push_str(
                    "        static const char *P_STRS[] = {\n\
                                 \"\", \"a\", \"*\", \"?\", \"[a-z]+\", \"[\", \"[a-\", \"\\\\\", \"a*b\", \"^a$\", \"(a|b)\", \"[\\x01-\\xff]\"\n\
                             };\n\
                             const size_t np = sizeof(P_STRS) / sizeof(P_STRS[0]);\n\
                             for (size_t i = 0; i < np; i++) {\n\
                                 for (size_t j = 0; j < np; j++) {\n\
                                     size_t la = strlen(P_STRS[i]), lb = strlen(P_STRS[j]);\n\
                                     char *pa = alloc_exact_cstr((const uint8_t *)P_STRS[i], la);\n\
                                     char *pb = alloc_exact_cstr((const uint8_t *)P_STRS[j], lb);\n",
                );
                if has_out {
                    s.push_str(&format!(
                        "                int outv = 0;\n\
                                         printf(\"CALL %zu {}(hex:\", call_id); print_hex((const uint8_t *)P_STRS[i], la); printf(\", hex:\"); print_hex((const uint8_t *)P_STRS[j], lb); printf(\", &out)\\n\");\n\
                                         {} {}\n",
                        sig.name,
                        if with_cov_evo { "g_new_edges = 0;" } else { "" },
                        emit_c_call_and_ret(sig, "pa, pb, &outv", "")
                    ));
                } else {
                    s.push_str(&format!(
                        "                printf(\"CALL %zu {}(hex:\", call_id); print_hex((const uint8_t *)P_STRS[i], la); printf(\", hex:\"); print_hex((const uint8_t *)P_STRS[j], lb); printf(\")\\n\");\n\
                                         {} {}\n",
                        sig.name,
                        if with_cov_evo { "g_new_edges = 0;" } else { "" },
                        emit_c_call_and_ret(sig, "pa, pb", "")
                    ));
                }
                if with_cov_evo {
                    s.push_str(
                        "                if (g_new_edges > 0 && ccount < MAX_CORPUS) {\n\
                                             size_t cl = la < MAX_BUF_LEN ? la : MAX_BUF_LEN;\n\
                                             corpus[ccount].len = cl; if (cl) memcpy(corpus[ccount].data, P_STRS[i], cl); ccount++;\n\
                                         }\n",
                    );
                }
                s.push_str("                call_id++; free(pa); free(pb);\n            }\n        }\n");
                if with_cov_evo {
                    let call_stmt = if has_out {
                        format!("int ov = 0; (void){}(pa, pb, &ov);", sig.name)
                    } else {
                        format!("(void){}(pa, pb);", sig.name)
                    };
                    s.push_str(&format!(
                        "        if (ccount == 0) {{ corpus[0].len = 1; corpus[0].data[0] = '['; ccount = 1; }}\n\
                                 size_t evo_id = (size_t){fn_idx} * 10000u + 5000u;\n\
                                 uint64_t t0 = now_ms(); size_t evo_n = 0;\n\
                                 uint8_t muta[MAX_BUF_LEN], mutb[MAX_BUF_LEN];\n\
                                 for (size_t it = 0; it < 20000; it++) {{\n\
                                     if ((it & 255u) == 255u && (now_ms() - t0) > 220ULL) break;\n\
                                     size_t mla = mutate_buf(corpus, ccount, muta, 1);\n\
                                     size_t mlb = mutate_buf(corpus, ccount, mutb, 1);\n\
                                     char *pa = alloc_exact_cstr(muta, mla);\n\
                                     char *pb = alloc_exact_cstr(mutb, mlb);\n\
                                     ring_rec_str2(evo_id, \"{}\", muta, mla, mutb, mlb);\n\
                                     g_new_edges = 0;\n\
                                     {call_stmt}\n\
                                     free(pa); free(pb);\n\
                                     if (g_new_edges > 0 && ccount < MAX_CORPUS) {{\n\
                                         corpus[ccount].len = mla; if (mla) memcpy(corpus[ccount].data, muta, mla); ccount++;\n\
                                     }}\n\
                                     evo_id++; evo_n++;\n\
                                 }}\n\
                                 printf(\"COV {fn_idx} %u %u %zu %zu\\n\", g_edges_hit, g_total_edges, evo_n, ccount);\n",
                        sig.name
                    ));
                }
            }
            CSigPattern::DualBufTwoLens => {
                let ca = if sig.params[0].ty == CType::ConstCharPtr { "(const char *)" } else { "" };
                let cb = if sig.params[2].ty == CType::ConstCharPtr { "(const char *)" } else { "" };
                let la_ty = c_type_str(&sig.params[1].ty);
                let lb_ty = c_type_str(&sig.params[3].ty);
                if with_cov_evo {
                    s.push_str("        EvoBuf corpus[MAX_CORPUS]; size_t ccount = 0;\n");
                }
                s.push_str(
                    "        static const char *G_STRS[] = {\n\
                                 \"\", \"a\", \"*\", \"?\", \"a*b\", \"*a*b*\", \"\\\\*\", \"hello\", \"hello_world\", \"***\"\n\
                             };\n\
                             const size_t ng = sizeof(G_STRS) / sizeof(G_STRS[0]);\n\
                             for (size_t i = 0; i < ng; i++) {\n\
                                 for (size_t j = 0; j < ng; j++) {\n\
                                     size_t la = strlen(G_STRS[i]), lb = strlen(G_STRS[j]);\n\
                                     uint8_t *pa = alloc_exact_bytes((const uint8_t *)G_STRS[i], la);\n\
                                     uint8_t *pb = alloc_exact_bytes((const uint8_t *)G_STRS[j], lb);\n",
                );
                s.push_str(&format!(
                    "                printf(\"CALL %zu {}(hex:\", call_id); print_hex((const uint8_t *)G_STRS[i], la); printf(\", %zu, hex:\", la); print_hex((const uint8_t *)G_STRS[j], lb); printf(\", %zu)\\n\", lb);\n\
                                     {} {}\n",
                    sig.name,
                    if with_cov_evo { "g_new_edges = 0;" } else { "" },
                    emit_c_call_and_ret(
                        sig,
                        &format!("{ca}pa, ({la_ty})la, {cb}pb, ({lb_ty})lb"),
                        ""
                    )
                ));
                if with_cov_evo {
                    s.push_str(
                        "                if (g_new_edges > 0 && ccount < MAX_CORPUS) {\n\
                                             size_t cl = la < MAX_BUF_LEN ? la : MAX_BUF_LEN;\n\
                                             corpus[ccount].len = cl; if (cl) memcpy(corpus[ccount].data, G_STRS[i], cl); ccount++;\n\
                                         }\n",
                    );
                }
                s.push_str("                call_id++; free(pa); free(pb);\n            }\n        }\n");
                if with_cov_evo {
                    s.push_str(&format!(
                        "        if (ccount == 0) {{ corpus[0].len = 1; corpus[0].data[0] = '*'; ccount = 1; }}\n\
                                 size_t evo_id = (size_t){fn_idx} * 10000u + 5000u;\n\
                                 uint64_t t0 = now_ms(); size_t evo_n = 0;\n\
                                 uint8_t muta[MAX_BUF_LEN], mutb[MAX_BUF_LEN];\n\
                                 for (size_t it = 0; it < 20000; it++) {{\n\
                                     if ((it & 255u) == 255u && (now_ms() - t0) > 220ULL) break;\n\
                                     size_t mla = mutate_buf(corpus, ccount, muta, 0);\n\
                                     size_t mlb = mutate_buf(corpus, ccount, mutb, 0);\n\
                                     uint8_t *pa = alloc_exact_bytes(muta, mla);\n\
                                     uint8_t *pb = alloc_exact_bytes(mutb, mlb);\n\
                                     ring_rec_buf2(evo_id, \"{}\", muta, mla, mutb, mlb);\n\
                                     g_new_edges = 0;\n\
                                     (void){}({ca}pa, ({la_ty})mla, {cb}pb, ({lb_ty})mlb);\n\
                                     free(pa); free(pb);\n\
                                     if (g_new_edges > 0 && ccount < MAX_CORPUS) {{\n\
                                         corpus[ccount].len = mla; if (mla) memcpy(corpus[ccount].data, muta, mla); ccount++;\n\
                                     }}\n\
                                     evo_id++; evo_n++;\n\
                                 }}\n\
                                 printf(\"COV {fn_idx} %u %u %zu %zu\\n\", g_edges_hit, g_total_edges, evo_n, ccount);\n",
                        sig.name, sig.name
                    ));
                }
            }
            CSigPattern::DualBufLen => {
                let pcast = if sig.params[0].ty == CType::ConstCharPtr {
                    "(const char *)"
                } else {
                    ""
                };
                let pcast2 = if sig.params[1].ty == CType::ConstCharPtr {
                    "(const char *)"
                } else {
                    ""
                };
                s.push_str(
                    "        const size_t n_buf = sizeof(B_BUFS) / sizeof(B_BUFS[0]);\n\
                             for (size_t i = 0; i < n_buf; i++) {\n\
                                 for (size_t j = 0; j < n_buf; j++) {\n\
                                     if (!B_BUFS[i].is_null && !B_BUFS[j].is_null && B_BUFS[i].len != B_BUFS[j].len) continue;\n\
                                     size_t l = B_BUFS[i].is_null ? B_BUFS[j].len : B_BUFS[i].len;\n\
                                     if (B_BUFS[i].is_null && B_BUFS[j].is_null) l = B_BUFS[i].len;\n\
                                     uint8_t *pa = alloc_exact(&B_BUFS[i]);\n\
                                     uint8_t *pb = alloc_exact(&B_BUFS[j]);\n",
                );
                s.push_str(&format!(
                    "                printf(\"CALL %zu {}(%s, %s, %zu)\\n\", call_id, B_BUFS[i].tag, B_BUFS[j].tag, l);\n\
                                     {}\n\
                                     call_id++;\n\
                                     free(pa); free(pb);\n\
                                 }}\n\
                             }}\n",
                    sig.name,
                    emit_c_call_and_ret(sig, &format!("{pcast}pa, {pcast2}pb, l"), "")
                ));
                if with_cov_evo {
                    s.push_str(&format!(
                        "        printf(\"COV {fn_idx} %u %u 0 0\\n\", g_edges_hit, g_total_edges);\n"
                    ));
                }
            }
            CSigPattern::SingleBufLen => {
                let is_char = sig.params[0].ty == CType::ConstCharPtr;
                let pcast = if is_char { "(const char *)" } else { "" };
                let has_out = sig.params.len() == 3;
                if with_cov_evo {
                    s.push_str("        EvoBuf corpus[MAX_CORPUS]; size_t ccount = 0;\n");
                }
                s.push_str(
                    "        const size_t n_buf = sizeof(B_BUFS) / sizeof(B_BUFS[0]);\n\
                             for (size_t i = 0; i < n_buf; i++) {\n\
                                 for (int null_out = 0; null_out < ",
                );
                s.push_str(if has_out { "2" } else { "1" });
                s.push_str(
                    "; null_out++) {\n\
                                     uint8_t *pb = alloc_exact(&B_BUFS[i]);\n\
                                     size_t l = B_BUFS[i].len;\n",
                );
                if has_out {
                    match sig.params[2].ty {
                        CType::U32OutPtr => s.push_str("                uint32_t outv = 0xDEADBEEFu;\n                uint32_t *op = null_out ? NULL : &outv;\n"),
                        CType::I32OutPtr => s.push_str("                int32_t outv = -999999;\n                int32_t *op = null_out ? NULL : &outv;\n"),
                        CType::IntOutPtr => s.push_str("                int outv = -999999;\n                int *op = null_out ? NULL : &outv;\n"),
                        CType::SizeOutPtr => s.push_str("                size_t outv = 0;\n                size_t *op = null_out ? NULL : &outv;\n"),
                        _ => {}
                    }
                    s.push_str(&format!(
                        "                printf(\"CALL %zu {}(%s, %zu, %s)\\n\", call_id, B_BUFS[i].tag, l, null_out ? \"NULL\" : \"&out\");\n\
                                         {} {} r = {}({pcast}pb, l, op);\n\
                                         printf(\"RET %zu \", call_id); {} printf(\":out=%\" PRIu64 \"\\n\", (uint64_t)outv);\n",
                        sig.name,
                        if with_cov_evo { "g_new_edges = 0;" } else { "" },
                        c_type_str(&sig.ret),
                        sig.name,
                        c_fmt_expr(&sig.ret, "r")
                    ));
                } else {
                    s.push_str(&format!(
                        "                printf(\"CALL %zu {}(%s, %zu)\\n\", call_id, B_BUFS[i].tag, l);\n\
                                         {} {}\n",
                        sig.name,
                        if with_cov_evo { "g_new_edges = 0;" } else { "" },
                        emit_c_call_and_ret(sig, &format!("{pcast}pb, l"), "")
                    ));
                }
                if with_cov_evo {
                    s.push_str(
                        "                if (g_new_edges > 0 && !B_BUFS[i].is_null && ccount < MAX_CORPUS) {\n\
                                             corpus[ccount].len = l;\n\
                                             if (l) memcpy(corpus[ccount].data, B_BUFS[i].bytes, l);\n\
                                             ccount++;\n\
                                         }\n",
                    );
                }
                s.push_str(
                    "                call_id++;\n\
                                     free(pb);\n\
                                 }\n\
                             }\n",
                );

                // Also seed mined source literals deterministically
                s.push_str("        for (size_t i = 1; i < N_DICT_STRS; i++) {\n");
                s.push_str(
                    "            size_t l = DICT_STRS[i].len;\n\
                                 uint8_t *pb = alloc_exact_bytes(DICT_STRS[i].bytes, l);\n",
                );
                if has_out {
                    match sig.params[2].ty {
                        CType::U32OutPtr => s.push_str("            uint32_t outv = 0xDEADBEEFu; uint32_t *op = &outv;\n"),
                        CType::I32OutPtr => s.push_str("            int32_t outv = -999999; int32_t *op = &outv;\n"),
                        CType::IntOutPtr => s.push_str("            int outv = -999999; int *op = &outv;\n"),
                        CType::SizeOutPtr => s.push_str("            size_t outv = 0; size_t *op = &outv;\n"),
                        _ => {}
                    }
                    s.push_str(&format!(
                        "            printf(\"CALL %zu {}(hex:\", call_id); print_hex(DICT_STRS[i].bytes, l); printf(\", %zu, &out)\\n\", l);\n\
                                     {} {} r = {}({pcast}pb, l, op);\n\
                                     printf(\"RET %zu \", call_id); {} printf(\":out=%\" PRIu64 \"\\n\", (uint64_t)outv);\n",
                        sig.name,
                        if with_cov_evo { "g_new_edges = 0;" } else { "" },
                        c_type_str(&sig.ret),
                        sig.name,
                        c_fmt_expr(&sig.ret, "r")
                    ));
                } else {
                    s.push_str(&format!(
                        "            printf(\"CALL %zu {}(hex:\", call_id); print_hex(DICT_STRS[i].bytes, l); printf(\", %zu)\\n\", l);\n\
                                     {} {}\n",
                        sig.name,
                        if with_cov_evo { "g_new_edges = 0;" } else { "" },
                        emit_c_call_and_ret(sig, &format!("{pcast}pb, l"), "")
                    ));
                }
                if with_cov_evo {
                    s.push_str(
                        "            if (g_new_edges > 0 && ccount < MAX_CORPUS) {\n\
                                         corpus[ccount].len = l;\n\
                                         if (l) memcpy(corpus[ccount].data, DICT_STRS[i].bytes, l);\n\
                                         ccount++;\n\
                                     }\n",
                    );
                }
                s.push_str("            call_id++; free(pb);\n        }\n");

                if with_cov_evo {
                    let call_stmt = if has_out {
                        match sig.params[2].ty {
                            CType::U32OutPtr => format!("uint32_t ov = 0; (void){}({pcast}pb, ml, &ov);", sig.name),
                            CType::I32OutPtr => format!("int32_t ov = 0; (void){}({pcast}pb, ml, &ov);", sig.name),
                            CType::IntOutPtr => format!("int ov = 0; (void){}({pcast}pb, ml, &ov);", sig.name),
                            CType::SizeOutPtr => format!("size_t ov = 0; (void){}({pcast}pb, ml, &ov);", sig.name),
                            _ => String::new(),
                        }
                    } else {
                        format!("(void){}({pcast}pb, ml);", sig.name)
                    };
                    let has_out_i = if has_out { 1 } else { 0 };
                    s.push_str(&format!(
                        "        if (ccount == 0) {{ corpus[0].len = 1; corpus[0].data[0] = 'A'; ccount = 1; }}\n\
                                 size_t evo_id = (size_t){fn_idx} * 10000u + 5000u;\n\
                                 uint64_t t0 = now_ms(); size_t evo_n = 0;\n\
                                 uint8_t mut[MAX_BUF_LEN];\n\
                                 for (size_t it = 0; it < 20000; it++) {{\n\
                                     if ((it & 255u) == 255u && (now_ms() - t0) > 220ULL) break;\n\
                                     size_t ml = mutate_buf(corpus, ccount, mut, 0);\n\
                                     uint8_t *pb = alloc_exact_bytes(mut, ml);\n\
                                     ring_rec_buf1(evo_id, \"{}\", mut, ml, {has_out_i});\n\
                                     g_new_edges = 0;\n\
                                     {call_stmt}\n\
                                     free(pb);\n\
                                     if (g_new_edges > 0) {{\n\
                                         if (ccount < MAX_CORPUS) {{ corpus[ccount].len = ml; if (ml) memcpy(corpus[ccount].data, mut, ml); ccount++; }}\n\
                                         printf(\"EVO_BUF {fn_idx} \"); print_hex(mut, ml); printf(\"\\n\");\n\
                                     }}\n\
                                     evo_id++; evo_n++;\n\
                                 }}\n\
                                 printf(\"COV {fn_idx} %u %u %zu %zu\\n\", g_edges_hit, g_total_edges, evo_n, ccount);\n",
                        sig.name
                    ));
                } else if let Some(evos) = replay_evo.get(&fn_idx) {
                    s.push_str(&format!("        call_id = (size_t){fn_idx} * 10000u + 5000u;\n"));
                    for ev in evos {
                        if let EvoInput::Buf(bs) = ev {
                            s.push_str(&format!(
                                "        {{ static const uint8_t eb[] = {}; size_t el = {}; uint8_t *pb = alloc_exact_bytes(eb, el);\n",
                                c_hex_array(bs),
                                bs.len()
                            ));
                            if has_out {
                                match sig.params[2].ty {
                                    CType::U32OutPtr => s.push_str("          uint32_t outv = 0xDEADBEEFu; uint32_t *op = &outv;\n"),
                                    CType::I32OutPtr => s.push_str("          int32_t outv = -999999; int32_t *op = &outv;\n"),
                                    CType::IntOutPtr => s.push_str("          int outv = -999999; int *op = &outv;\n"),
                                    CType::SizeOutPtr => s.push_str("          size_t outv = 0; size_t *op = &outv;\n"),
                                    _ => {}
                                }
                                s.push_str(&format!(
                                    "          printf(\"CALL %zu {}(hex:\", call_id); print_hex(eb, el); printf(\", %zu, &out)\\n\", el);\n\
                                               {} r = {}({pcast}pb, el, op);\n\
                                               printf(\"RET %zu \", call_id); {} printf(\":out=%\" PRIu64 \"\\n\", (uint64_t)outv);\n",
                                    sig.name,
                                    c_type_str(&sig.ret),
                                    sig.name,
                                    c_fmt_expr(&sig.ret, "r")
                                ));
                            } else {
                                s.push_str(&format!(
                                    "          printf(\"CALL %zu {}(hex:\", call_id); print_hex(eb, el); printf(\", %zu)\\n\", el);\n\
                                               {}\n",
                                    sig.name,
                                    emit_c_call_and_ret(sig, &format!("{pcast}pb, el"), "")
                                ));
                            }
                            s.push_str("          call_id++; free(pb); }\n");
                        }
                    }
                }
            }
            CSigPattern::MutBufLen => {
                let pcast = match sig.params[0].ty {
                    CType::CharMutPtr => "(char *)",
                    CType::VoidMutPtr => "(void *)",
                    _ => "",
                };
                let lty = c_type_str(&sig.params[1].ty);
                if with_cov_evo {
                    s.push_str("        EvoBuf corpus[MAX_CORPUS]; size_t ccount = 0;\n");
                }
                s.push_str(
                    "        const size_t n_buf = sizeof(B_BUFS) / sizeof(B_BUFS[0]);\n\
                             for (size_t i = 0; i < n_buf; i++) {\n\
                                 uint8_t *pb = alloc_exact(&B_BUFS[i]);\n\
                                 size_t l = B_BUFS[i].len;\n",
                );
                s.push_str(&format!(
                    "            printf(\"CALL %zu {}(%s, %zu)\\n\", call_id, B_BUFS[i].tag, l);\n\
                                 {} {}\n",
                    sig.name,
                    if with_cov_evo { "g_new_edges = 0;" } else { "" },
                    emit_c_call_and_ret(sig, &format!("{pcast}pb, ({lty})l"), "")
                ));
                if with_cov_evo {
                    s.push_str(
                        "            if (g_new_edges > 0 && !B_BUFS[i].is_null && ccount < MAX_CORPUS) {\n\
                                         corpus[ccount].len = l; if (l) memcpy(corpus[ccount].data, B_BUFS[i].bytes, l); ccount++;\n\
                                     }\n",
                    );
                }
                s.push_str("            call_id++; free(pb);\n        }\n");
                if with_cov_evo {
                    s.push_str(&format!(
                        "        if (ccount == 0) {{ corpus[0].len = 1; corpus[0].data[0] = 'A'; ccount = 1; }}\n\
                                 size_t evo_id = (size_t){fn_idx} * 10000u + 5000u;\n\
                                 uint64_t t0 = now_ms(); size_t evo_n = 0;\n\
                                 uint8_t mut[MAX_BUF_LEN];\n\
                                 for (size_t it = 0; it < 20000; it++) {{\n\
                                     if ((it & 255u) == 255u && (now_ms() - t0) > 220ULL) break;\n\
                                     size_t ml = mutate_buf(corpus, ccount, mut, 0);\n\
                                     uint8_t *pb = alloc_exact_bytes(mut, ml);\n\
                                     ring_rec_buf1(evo_id, \"{}\", mut, ml, 0);\n\
                                     g_new_edges = 0;\n\
                                     (void){}({pcast}pb, ({lty})ml);\n\
                                     free(pb);\n\
                                     if (g_new_edges > 0) {{\n\
                                         if (ccount < MAX_CORPUS) {{ corpus[ccount].len = ml; if (ml) memcpy(corpus[ccount].data, mut, ml); ccount++; }}\n\
                                         printf(\"EVO_BUF {fn_idx} \"); print_hex(mut, ml); printf(\"\\n\");\n\
                                     }}\n\
                                     evo_id++; evo_n++;\n\
                                 }}\n\
                                 printf(\"COV {fn_idx} %u %u %zu %zu\\n\", g_edges_hit, g_total_edges, evo_n, ccount);\n",
                        sig.name, sig.name
                    ));
                } else if let Some(evos) = replay_evo.get(&fn_idx) {
                    s.push_str(&format!("        call_id = (size_t){fn_idx} * 10000u + 5000u;\n"));
                    for ev in evos {
                        if let EvoInput::Buf(bs) = ev {
                            s.push_str(&format!(
                                "        {{ static const uint8_t eb[] = {}; size_t el = {}; uint8_t *pb = alloc_exact_bytes(eb, el);\n\
                                           printf(\"CALL %zu {}(hex:\", call_id); print_hex(eb, el); printf(\", %zu)\\n\", el);\n\
                                           {}\n\
                                           call_id++; free(pb); }}\n",
                                c_hex_array(bs),
                                bs.len(),
                                sig.name,
                                emit_c_call_and_ret(sig, &format!("{pcast}pb, ({lty})el"), "")
                            ));
                        }
                    }
                }
            }
            CSigPattern::BufLenScalar => {
                let pcast = match sig.params[0].ty {
                    CType::ConstCharPtr => "(const char *)",
                    CType::ConstVoidPtr => "(const void *)",
                    _ => "",
                };
                let lty = c_type_str(&sig.params[1].ty);
                let sty = c_type_str(&sig.params[2].ty);
                if with_cov_evo {
                    s.push_str("        EvoBuf corpus[MAX_CORPUS]; size_t ccount = 0;\n");
                }
                s.push_str(
                    "        static const int64_t FLGS[] = {0, 1, 2, -1, 16, 255, 0x7FFFFFFF};\n\
                             const size_t n_buf = sizeof(B_BUFS) / sizeof(B_BUFS[0]);\n\
                             for (size_t fi = 0; fi < 7; fi++) {\n\
                                 for (size_t i = 0; i < n_buf; i++) {\n\
                                     uint8_t *pb = alloc_exact(&B_BUFS[i]);\n\
                                     size_t l = B_BUFS[i].len;\n",
                );
                s.push_str(&format!(
                    "                {sty} sv = ({sty})FLGS[fi];\n\
                                     printf(\"CALL %zu {}(%s, %zu, %\" PRId64 \")\\n\", call_id, B_BUFS[i].tag, l, (int64_t)sv);\n\
                                     {} {}\n",
                    sig.name,
                    if with_cov_evo { "g_new_edges = 0;" } else { "" },
                    emit_c_call_and_ret(sig, &format!("{pcast}pb, ({lty})l, sv"), "")
                ));
                if with_cov_evo {
                    s.push_str(
                        "                if (g_new_edges > 0 && !B_BUFS[i].is_null && ccount < MAX_CORPUS) {\n\
                                             corpus[ccount].len = l; if (l) memcpy(corpus[ccount].data, B_BUFS[i].bytes, l); ccount++;\n\
                                         }\n",
                    );
                }
                s.push_str("                call_id++; free(pb);\n            }\n        }\n");
                if with_cov_evo {
                    s.push_str(&format!(
                        "        if (ccount == 0) {{ corpus[0].len = 1; corpus[0].data[0] = 'A'; ccount = 1; }}\n\
                                 size_t evo_id = (size_t){fn_idx} * 10000u + 5000u;\n\
                                 uint64_t t0 = now_ms(); size_t evo_n = 0;\n\
                                 uint8_t mut[MAX_BUF_LEN];\n\
                                 for (size_t it = 0; it < 20000; it++) {{\n\
                                     if ((it & 255u) == 255u && (now_ms() - t0) > 220ULL) break;\n\
                                     size_t ml = mutate_buf(corpus, ccount, mut, 0);\n\
                                     int64_t raw_sv = (N_MINED_INTS > 1 && (it & 3u) == 0) ? MINED_INTS[1 + (next_u64() % (N_MINED_INTS - 1))] : FLGS[next_u64() % 7];\n\
                                     {sty} sv = ({sty})raw_sv;\n\
                                     uint8_t *pb = alloc_exact_bytes(mut, ml);\n\
                                     ring_rec_buf_sc(evo_id, \"{}\", mut, ml, (int64_t)sv);\n\
                                     g_new_edges = 0;\n\
                                     (void){}({pcast}pb, ({lty})ml, sv);\n\
                                     free(pb);\n\
                                     if (g_new_edges > 0 && ccount < MAX_CORPUS) {{\n\
                                         corpus[ccount].len = ml; if (ml) memcpy(corpus[ccount].data, mut, ml); ccount++;\n\
                                     }}\n\
                                     evo_id++; evo_n++;\n\
                                 }}\n\
                                 printf(\"COV {fn_idx} %u %u %zu %zu\\n\", g_edges_hit, g_total_edges, evo_n, ccount);\n",
                        sig.name, sig.name
                    ));
                }
            }
            CSigPattern::SrcLenDstCap => {
                let src_cast = match sig.params[0].ty {
                    CType::ConstCharPtr => "(const char *)",
                    CType::ConstVoidPtr => "(const void *)",
                    _ => "",
                };
                let dst_cast = match sig.params[2].ty {
                    CType::CharMutPtr => "(char *)",
                    CType::VoidMutPtr => "(void *)",
                    _ => "",
                };
                let sl_ty = c_type_str(&sig.params[1].ty);
                let dc_ty = c_type_str(&sig.params[3].ty);
                if with_cov_evo {
                    s.push_str("        EvoBuf corpus[MAX_CORPUS]; size_t ccount = 0;\n");
                }
                s.push_str(
                    "        static const size_t CAPS[] = {0, 1, 2, 4, 16, 64, 256};\n\
                             const size_t n_buf = sizeof(B_BUFS) / sizeof(B_BUFS[0]);\n\
                             for (size_t ci = 0; ci < 7; ci++) {\n\
                                 size_t cap = CAPS[ci];\n\
                                 for (size_t i = 0; i < n_buf; i++) {\n\
                                     if (B_BUFS[i].is_null) continue;\n\
                                     size_t sl = B_BUFS[i].len;\n\
                                     uint8_t *src = alloc_exact_bytes(B_BUFS[i].bytes, sl);\n\
                                     uint8_t *dst = (uint8_t *)malloc(cap ? cap : 1);\n\
                                     if (dst && cap) memset(dst, 0xAA, cap);\n",
                );
                s.push_str(&format!(
                    "                printf(\"CALL %zu {}(%s, %zu, dst, %zu)\\n\", call_id, B_BUFS[i].tag, sl, cap);\n\
                                     {} {}\n",
                    sig.name,
                    if with_cov_evo { "g_new_edges = 0;" } else { "" },
                    emit_c_call_and_ret(
                        sig,
                        &format!("{src_cast}src, ({sl_ty})sl, {dst_cast}dst, ({dc_ty})cap"),
                        ""
                    )
                ));
                if with_cov_evo {
                    s.push_str(
                        "                if (g_new_edges > 0 && ccount < MAX_CORPUS) {\n\
                                             corpus[ccount].len = sl; if (sl) memcpy(corpus[ccount].data, B_BUFS[i].bytes, sl); ccount++;\n\
                                         }\n",
                    );
                }
                s.push_str("                call_id++; free(src); free(dst);\n            }\n        }\n");
                if with_cov_evo {
                    s.push_str(&format!(
                        "        if (ccount == 0) {{ corpus[0].len = 4; memcpy(corpus[0].data, \"AAAA\", 4); ccount = 1; }}\n\
                                 size_t evo_id = (size_t){fn_idx} * 10000u + 5000u;\n\
                                 uint64_t t0 = now_ms(); size_t evo_n = 0;\n\
                                 uint8_t mut[MAX_BUF_LEN];\n\
                                 for (size_t it = 0; it < 20000; it++) {{\n\
                                     if ((it & 255u) == 255u && (now_ms() - t0) > 220ULL) break;\n\
                                     size_t ml = mutate_buf(corpus, ccount, mut, 0);\n\
                                     size_t cap = CAPS[next_u64() % 7];\n\
                                     uint8_t *src = alloc_exact_bytes(mut, ml);\n\
                                     uint8_t *dst = (uint8_t *)malloc(cap ? cap : 1);\n\
                                     ring_rec_src_dst(evo_id, \"{}\", mut, ml, cap);\n\
                                     g_new_edges = 0;\n\
                                     (void){}({src_cast}src, ({sl_ty})ml, {dst_cast}dst, ({dc_ty})cap);\n\
                                     free(src); free(dst);\n\
                                     if (g_new_edges > 0 && ccount < MAX_CORPUS) {{\n\
                                         corpus[ccount].len = ml; if (ml) memcpy(corpus[ccount].data, mut, ml); ccount++;\n\
                                     }}\n\
                                     evo_id++; evo_n++;\n\
                                 }}\n\
                                 printf(\"COV {fn_idx} %u %u %zu %zu\\n\", g_edges_hit, g_total_edges, evo_n, ccount);\n",
                        sig.name, sig.name
                    ));
                }
            }
            CSigPattern::DstCapSrcLen => {
                let dst_cast = match sig.params[0].ty {
                    CType::CharMutPtr => "(char *)",
                    CType::VoidMutPtr => "(void *)",
                    _ => "",
                };
                let src_cast = match sig.params[2].ty {
                    CType::ConstCharPtr => "(const char *)",
                    CType::ConstVoidPtr => "(const void *)",
                    _ => "",
                };
                let has_srclen = sig.params.len() == 4;
                let call_args = if has_srclen {
                    format!("{dst_cast}dst, cap, {src_cast}src, sl")
                } else {
                    format!("{dst_cast}dst, cap, {src_cast}src")
                };
                s.push_str(
                    "        static const size_t CAPS[] = {0, 1, 2, 4, 8, 32};\n\
                             const size_t n_buf = sizeof(B_BUFS) / sizeof(B_BUFS[0]);\n\
                             for (size_t ci = 0; ci < 6; ci++) {\n\
                                 size_t cap = CAPS[ci];\n\
                                 for (size_t i = 0; i < n_buf; i++) {\n\
                                     if (B_BUFS[i].is_null) continue;\n\
                                     size_t sl = B_BUFS[i].len;\n\
                                     uint8_t *dst = (uint8_t *)malloc(cap ? cap : 1);\n\
                                     if (dst && cap) memset(dst, 0xAA, cap);\n\
                                     uint8_t *src = (uint8_t *)alloc_exact_cstr(B_BUFS[i].bytes, sl);\n",
                );
                s.push_str(&format!(
                    "                printf(\"CALL %zu {}(cap=%zu, %s, %zu)\\n\", call_id, cap, B_BUFS[i].tag, sl);\n\
                                     {}\n\
                                     call_id++; free(dst); free(src);\n\
                                 }}\n\
                             }}\n",
                    sig.name,
                    emit_c_call_and_ret(sig, &call_args, "")
                ));
                if with_cov_evo {
                    s.push_str(&format!(
                        "        printf(\"COV {fn_idx} %u %u 0 0\\n\", g_edges_hit, g_total_edges);\n"
                    ));
                }
            }
            CSigPattern::PureScalar => {
                let n_params = sig.params.len();
                let total_iters: usize = if n_params == 1 {
                    32
                } else if n_params == 2 {
                    256
                } else {
                    384
                };
                let has_float = sig
                    .params
                    .iter()
                    .any(|p| matches!(p.ty, CType::Float | CType::Double));
                let evo_scalar = with_cov_evo && !has_float;
                if evo_scalar {
                    s.push_str("        int64_t sc_corpus[MAX_CORPUS][8]; size_t sc_cnt = 0;\n");
                }
                s.push_str(&format!(
                    "        for (size_t iter = 0; iter < {total_iters}; iter++) {{\n"
                ));
                for (idx, p) in sig.params.iter().enumerate() {
                    let d = prime_divs[idx % prime_divs.len()];
                    let m = prime_muls[idx % prime_muls.len()];
                    let pick = match p.ty {
                        CType::Bool => format!("            bool a{idx} = ((iter + {idx}) & 1u) != 0;\n"),
                        CType::I8 => format!(
                            "            int8_t a{idx} = (iter < 16 && N_MINED_INTS > 1) ? (int8_t)MINED_INTS[(iter + {idx}) % N_MINED_INTS] : (int8_t)B_I32[(iter / {d} + iter * {m}) % (sizeof(B_I32)/sizeof(B_I32[0]))];\n"
                        ),
                        CType::I16 => format!(
                            "            int16_t a{idx} = (iter < 16 && N_MINED_INTS > 1) ? (int16_t)MINED_INTS[(iter + {idx}) % N_MINED_INTS] : (int16_t)B_I32[(iter / {d} + iter * {m}) % (sizeof(B_I32)/sizeof(B_I32[0]))];\n"
                        ),
                        CType::I32 | CType::Int => format!(
                            "            {} a{idx} = (iter < 140) ? B_I32[(iter / {d} + iter * {m}) % (sizeof(B_I32)/sizeof(B_I32[0]))] : (iter < 280) ? B_I32_POS[(iter / {d} + (iter - 140) * {m}) % (sizeof(B_I32_POS)/sizeof(B_I32_POS[0]))] : (iter < 330 && N_MINED_INTS > 1) ? (int32_t)MINED_INTS[(iter / {d} + iter * {m}) % N_MINED_INTS] : (int32_t)(next_u64() & 0xFFFFFFFFu);\n",
                            c_type_str(&p.ty)
                        ),
                        CType::I64 => format!(
                            "            int64_t a{idx} = (iter < 240) ? B_I64[(iter / {d} + iter * {m}) % (sizeof(B_I64)/sizeof(B_I64[0]))] : (iter < 310 && N_MINED_INTS > 1) ? MINED_INTS[(iter + {idx}) % N_MINED_INTS] : (int64_t)next_u64();\n"
                        ),
                        CType::U8 => format!(
                            "            uint8_t a{idx} = (uint8_t)B_U32[(iter / {d} + iter * {m}) % (sizeof(B_U32)/sizeof(B_U32[0]))];\n"
                        ),
                        CType::U16 => format!(
                            "            uint16_t a{idx} = (uint16_t)B_U32[(iter / {d} + iter * {m}) % (sizeof(B_U32)/sizeof(B_U32[0]))];\n"
                        ),
                        CType::U32 | CType::UInt => {
                            if p.name == "cap" {
                                format!(
                                    "            {} a{idx} = (uint32_t)(1u << (iter % 12));\n",
                                    c_type_str(&p.ty)
                                )
                            } else {
                                format!(
                                    "            {} a{idx} = (iter < 240) ? B_U32[(iter / {d} + iter * {m}) % (sizeof(B_U32)/sizeof(B_U32[0]))] : (iter < 310 && N_MINED_INTS > 1) ? (uint32_t)MINED_INTS[(iter + {idx}) % N_MINED_INTS] : (uint32_t)(next_u64() & 0xFFFFFFFFu);\n",
                                    c_type_str(&p.ty)
                                )
                            }
                        }
                        CType::U64 => format!(
                            "            uint64_t a{idx} = (iter < 260) ? B_U64[(iter / {d} + iter * {m}) % (sizeof(B_U64)/sizeof(B_U64[0]))] : next_u64();\n"
                        ),
                        CType::SizeT => format!(
                            "            size_t a{idx} = (iter < 260) ? B_SZ[(iter / {d} + iter * {m}) % (sizeof(B_SZ)/sizeof(B_SZ[0]))] : (size_t)next_u64();\n"
                        ),
                        CType::Float | CType::Double => format!(
                            "            {} a{idx} = ({})B_FLT[(iter + {}) % (sizeof(B_FLT)/sizeof(B_FLT[0]))];\n",
                            c_type_str(&p.ty),
                            c_type_str(&p.ty),
                            idx * 2
                        ),
                        _ => unreachable!(),
                    };
                    s.push_str(&pick);
                }
                if n_params == 2
                    && matches!(sig.params[0].ty, CType::I32 | CType::Int)
                    && matches!(sig.params[1].ty, CType::I32 | CType::Int)
                {
                    s.push_str(
                        "            if (iter < 225) { a0 = B_I32[(iter / 15) % 19]; a1 = B_I32[(iter % 15) + 4]; }\n",
                    );
                }
                s.push_str(&format!(
                    "            printf(\"CALL %zu {}(\", call_id);\n",
                    sig.name
                ));
                for (idx, p) in sig.params.iter().enumerate() {
                    if idx > 0 {
                        s.push_str("            printf(\", \");\n");
                    }
                    s.push_str(&format!(
                        "            {}\n",
                        c_fmt_expr(&p.ty, &format!("a{idx}"))
                    ));
                }
                let call_args = (0..n_params)
                    .map(|i| format!("a{i}"))
                    .collect::<Vec<_>>()
                    .join(", ");
                s.push_str(&format!(
                    "            printf(\")\\n\");\n\
                                 {} {}\n",
                    if with_cov_evo { "g_new_edges = 0;" } else { "" },
                    emit_c_call_and_ret(sig, &call_args, "")
                ));
                if evo_scalar {
                    s.push_str("            if (g_new_edges > 0 && sc_cnt < MAX_CORPUS) {\n");
                    for idx in 0..n_params {
                        s.push_str(&format!("                sc_corpus[sc_cnt][{idx}] = (int64_t)a{idx};\n"));
                    }
                    s.push_str("                sc_cnt++;\n            }\n");
                }
                s.push_str("            call_id++;\n        }\n");

                // Coverage-guided scalar evolutionary stage (cracks nested magic-value branches!)
                if evo_scalar {
                    s.push_str(&format!(
                        "        if (sc_cnt == 0) {{ for (int k = 0; k < 8; k++) sc_corpus[0][k] = 0; sc_cnt = 1; }}\n\
                                 size_t evo_id = (size_t){fn_idx} * 10000u + 5000u;\n\
                                 uint64_t t0 = now_ms(); size_t evo_n = 0;\n\
                                 for (size_t it = 0; it < 20000; it++) {{\n\
                                     if ((it & 255u) == 255u && (now_ms() - t0) > 220ULL) break;\n\
                                     int64_t cur[8];\n\
                                     size_t pick = next_u64() % sc_cnt;\n\
                                     for (int k = 0; k < {n_params}; k++) cur[k] = sc_corpus[pick][k];\n\
                                     int nmut = 1 + (int)(next_u64() % 2);\n\
                                     for (int m = 0; m < nmut; m++) {{\n\
                                         int k = (int)(next_u64() % {n_params});\n\
                                         uint64_t op = next_u64() % 6;\n\
                                         if (op == 0 && N_MINED_INTS > 1) cur[k] = MINED_INTS[1 + (next_u64() % (N_MINED_INTS - 1))];\n\
                                         else if (op == 1) cur[k] += (int64_t)(next_u64() % 71) - 35;\n\
                                         else if (op == 2) cur[k] ^= (1LL << (next_u64() % 31));\n\
                                         else if (op == 3) cur[k] = (int64_t)B_I32[next_u64() % (sizeof(B_I32)/sizeof(B_I32[0]))];\n\
                                         else if (op == 4 && sc_cnt > 1) cur[k] = sc_corpus[next_u64() % sc_cnt][k];\n\
                                         else cur[k] = (int64_t)(int32_t)(next_u64() & 0xFFFFFFFFu);\n\
                                     }}\n"
                    ));
                    for (idx, p) in sig.params.iter().enumerate() {
                        if p.name == "cap" && matches!(p.ty, CType::U32 | CType::UInt) {
                            s.push_str(&format!(
                                "            {} a{idx} = (uint32_t)(1u << ((uint64_t)cur[{idx}] & 11u));\n",
                                c_type_str(&p.ty)
                            ));
                        } else {
                            s.push_str(&format!(
                                "            {} a{idx} = ({})cur[{idx}];\n",
                                c_type_str(&p.ty),
                                c_type_str(&p.ty)
                            ));
                        }
                    }
                    s.push_str("            int64_t rec_v[8];\n");
                    for idx in 0..n_params {
                        s.push_str(&format!("            rec_v[{idx}] = (int64_t)a{idx};\n"));
                    }
                    s.push_str(&format!(
                        "            ring_rec_scalars(evo_id, \"{}\", rec_v, {n_params});\n\
                                     g_new_edges = 0;\n\
                                     (void){}({});\n\
                                     if (g_new_edges > 0) {{\n\
                                         if (sc_cnt < MAX_CORPUS) {{\n",
                        sig.name, sig.name, call_args
                    ));
                    for idx in 0..n_params {
                        s.push_str(&format!(
                            "                    sc_corpus[sc_cnt][{idx}] = (int64_t)a{idx};\n"
                        ));
                    }
                    s.push_str(&format!(
                        "                    sc_cnt++;\n\
                                         }}\n\
                                         printf(\"EVO_SCALAR {fn_idx}\");\n"
                    ));
                    for idx in 0..n_params {
                        s.push_str(&format!(
                            "                printf(\" %\" PRId64, (int64_t)a{idx});\n"
                        ));
                    }
                    s.push_str(&format!(
                        "                printf(\"\\n\");\n\
                                     }}\n\
                                     evo_id++; evo_n++;\n\
                                 }}\n\
                                 printf(\"COV {fn_idx} %u %u %zu %zu\\n\", g_edges_hit, g_total_edges, evo_n, sc_cnt);\n"
                    ));
                } else if with_cov_evo {
                    s.push_str(&format!(
                        "        printf(\"COV {fn_idx} %u %u 0 0\\n\", g_edges_hit, g_total_edges);\n"
                    ));
                } else if let Some(evos) = replay_evo.get(&fn_idx) {
                    s.push_str(&format!(
                        "        call_id = (size_t){fn_idx} * 10000u + 5000u;\n"
                    ));
                    for ev in evos {
                        if let EvoInput::Scalars(vals) = ev {
                            if vals.len() == n_params {
                                s.push_str("        {\n");
                                for (idx, p) in sig.params.iter().enumerate() {
                                    s.push_str(&format!(
                                        "            {} a{idx} = ({})({}LL);\n",
                                        c_type_str(&p.ty),
                                        c_type_str(&p.ty),
                                        vals[idx]
                                    ));
                                }
                                s.push_str(&format!(
                                    "            printf(\"CALL %zu {}(\", call_id);\n",
                                    sig.name
                                ));
                                for (idx, p) in sig.params.iter().enumerate() {
                                    if idx > 0 {
                                        s.push_str("            printf(\", \");\n");
                                    }
                                    s.push_str(&format!(
                                        "            {}\n",
                                        c_fmt_expr(&p.ty, &format!("a{idx}"))
                                    ));
                                }
                                s.push_str(&format!(
                                    "            printf(\")\\n\");\n\
                                                 {}\n\
                                                 call_id++;\n\
                                             }}\n",
                                    emit_c_call_and_ret(sig, &call_args, "")
                                ));
                            }
                        }
                    }
                }
            }
        }

        s.push_str("    }\n");
    }

    s.push_str("    return 0;\n}\n");
    s
}

fn decode_hex_str(h: &str) -> Option<Vec<u8>> {
    let trimmed = h.trim();
    if !trimmed.len().is_multiple_of(2) {
        return None;
    }
    let mut out = Vec::with_capacity(trimmed.len() / 2);
    let b = trimmed.as_bytes();
    let mut i = 0;
    while i < b.len() {
        let pair = std::str::from_utf8(&b[i..i + 2]).ok()?;
        out.push(u8::from_str_radix(pair, 16).ok()?);
        i += 2;
    }
    Some(out)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CcBackend {
    /// Prefer system `clang`/`clang++`; automatically fall back to `zig cc`/`zig c++` if absent.
    Auto,
    /// Force system `clang`/`clang++`.
    Clang,
    /// Force `zig cc`/`zig c++` (hermetic LLVM + static Zig `ubsan_rt`, zero Xcode/Clang needed).
    Zig,
    /// Multi-compiler differential mode: system `clang` (`-O0/-O2/-O3` + UBSan/ASan) PLUS `zig cc -O2`.
    Dual,
}

impl CcBackend {
    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.to_ascii_lowercase().as_str() {
            "auto" => Ok(Self::Auto),
            "clang" => Ok(Self::Clang),
            "zig" => Ok(Self::Zig),
            "dual" => Ok(Self::Dual),
            other => Err(format!(
                "unsupported --cc backend '{other}' (expected auto, clang, zig, or dual)"
            )),
        }
    }
}

fn tool_available(bin: &str, arg: &str) -> bool {
    std::process::Command::new(bin)
        .arg(arg)
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .status()
        .map(|s| s.success())
        .unwrap_or(false)
}

fn resolve_cc_backend(
    backend: CcBackend,
    is_cpp: bool,
) -> Result<(Vec<String>, &'static str, bool, bool), String> {
    let clang_bin = if is_cpp { "clang++" } else { "clang" };
    let zig_sub = if is_cpp { "c++" } else { "cc" };
    match backend {
        CcBackend::Clang => {
            if !tool_available(clang_bin, "--version") {
                return Err(format!("compiler '{clang_bin}' not found on PATH"));
            }
            Ok((vec![clang_bin.into()], "clang", false, false))
        }
        CcBackend::Zig => {
            if !tool_available("zig", "version") {
                return Err("compiler 'zig' not found on PATH (needed for --cc zig)".into());
            }
            Ok((vec!["zig".into(), zig_sub.into()], "zig", true, false))
        }
        CcBackend::Auto => {
            if tool_available(clang_bin, "--version") {
                Ok((vec![clang_bin.into()], "clang", false, false))
            } else if tool_available("zig", "version") {
                Ok((vec!["zig".into(), zig_sub.into()], "zig", true, false))
            } else {
                Err(format!(
                    "neither '{clang_bin}' nor 'zig' found on PATH for C/C++ probing"
                ))
            }
        }
        CcBackend::Dual => {
            if !tool_available(clang_bin, "--version") {
                return Err(format!("--cc dual requires '{clang_bin}' on PATH"));
            }
            if !tool_available("zig", "version") {
                return Err("--cc dual requires 'zig' on PATH".into());
            }
            Ok((vec![clang_bin.into()], "clang", false, true))
        }
    }
}

pub(crate) struct ParsedStream {
    pub(crate) completed: BTreeMap<usize, (String, String)>,
    pub(crate) call_trace: Vec<String>,
    pub(crate) last_call: Option<String>,
    evos: BTreeMap<usize, Vec<EvoInput>>,
    pub(crate) cov_hit: usize,
    pub(crate) cov_total: usize,
    pub(crate) evo_iters: usize,
    pub(crate) corpus_size: usize,
}

fn parse_last_call_to_evo(sig: &CFuncSig, last_call: &str) -> Option<EvoInput> {
    let open = last_call.find('(')?;
    let close = last_call.rfind(')')?;
    let inner = &last_call[open + 1..close];
    match classify_c_sig(sig)? {
        CSigPattern::SingleCStr | CSigPattern::MutCStr => {
            let hex = inner.trim().strip_prefix("hex:")?;
            Some(EvoInput::Str(decode_hex_str(hex)?))
        }
        CSigPattern::SingleBufLen | CSigPattern::MutBufLen => {
            let first = inner.split(',').next()?.trim();
            let hex = first.strip_prefix("hex:")?;
            Some(EvoInput::Buf(decode_hex_str(hex)?))
        }
        CSigPattern::PureScalar => {
            let vals: Vec<i64> = inner
                .split(',')
                .filter_map(|p| p.trim().parse::<i64>().ok())
                .collect();
            if vals.len() == sig.params.len() {
                Some(EvoInput::Scalars(vals))
            } else {
                None
            }
        }
        _ => None,
    }
}

pub(crate) fn parse_probe_stream(stdout: &[u8]) -> ParsedStream {
    let text = String::from_utf8_lossy(stdout);
    let mut pending: BTreeMap<usize, String> = BTreeMap::new();
    let mut completed: BTreeMap<usize, (String, String)> = BTreeMap::new();
    let mut call_trace: Vec<String> = Vec::new();
    let mut last_started: Option<String> = None;
    let mut evos: BTreeMap<usize, Vec<EvoInput>> = BTreeMap::new();
    let mut cov_hit = 0usize;
    let mut cov_total = 0usize;
    let mut evo_iters = 0usize;
    let mut corpus_size = 0usize;

    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("CALL ") {
            if let Some((id_s, desc)) = rest.split_once(' ') {
                if let Ok(id) = id_s.parse::<usize>() {
                    pending.insert(id, desc.to_string());
                    call_trace.push(desc.to_string());
                    last_started = Some(desc.to_string());
                }
            }
        } else if let Some(rest) = line.strip_prefix("RET ") {
            if let Some((id_s, val)) = rest.split_once(' ') {
                if let Ok(id) = id_s.parse::<usize>() {
                    if let Some(desc) = pending.remove(&id) {
                        completed.insert(id, (desc, val.to_string()));
                    }
                }
            }
        } else if let Some(rest) = line.strip_prefix("EVO_BUF ") {
            if let Some((idx_s, hex_s)) = rest.split_once(' ') {
                if let (Ok(idx), Some(bytes)) = (idx_s.parse::<usize>(), decode_hex_str(hex_s)) {
                    evos.entry(idx).or_default().push(EvoInput::Buf(bytes));
                }
            }
        } else if let Some(rest) = line.strip_prefix("EVO_STR ") {
            if let Some((idx_s, hex_s)) = rest.split_once(' ') {
                if let (Ok(idx), Some(bytes)) = (idx_s.parse::<usize>(), decode_hex_str(hex_s)) {
                    evos.entry(idx).or_default().push(EvoInput::Str(bytes));
                }
            }
        } else if let Some(rest) = line.strip_prefix("EVO_SCALAR ") {
            let mut parts = rest.split_whitespace();
            if let Some(idx_s) = parts.next() {
                if let Ok(idx) = idx_s.parse::<usize>() {
                    let vals: Vec<i64> = parts.filter_map(|p| p.parse::<i64>().ok()).collect();
                    if !vals.is_empty() {
                        evos.entry(idx).or_default().push(EvoInput::Scalars(vals));
                    }
                }
            }
        } else if let Some(rest) = line.strip_prefix("COV ") {
            let nums: Vec<usize> = rest
                .split_whitespace()
                .filter_map(|p| p.parse::<usize>().ok())
                .collect();
            if nums.len() >= 5 {
                cov_hit = cov_hit.max(nums[1]);
                cov_total = cov_total.max(nums[2]);
                evo_iters += nums[3];
                corpus_size += nums[4];
            }
        }
    }

    let crashed_on = if !pending.is_empty() {
        pending.values().last().cloned()
    } else {
        last_started
    };
    ParsedStream {
        completed,
        call_trace,
        last_call: crashed_on,
        evos,
        cov_hit,
        cov_total,
        evo_iters,
        corpus_size,
    }
}

pub(crate) fn extract_stderr_diagnostic(bytes: &[u8], max: usize) -> (String, bool) {
    let full = String::from_utf8_lossy(bytes);
    let is_san = full.contains("runtime error:")
        || full.contains("AddressSanitizer")
        || full.contains("UndefinedBehaviorSanitizer")
        || full.contains("panic:");
    let mut picked: Vec<&str> = Vec::new();
    for line in full.lines() {
        let t = line.trim();
        if t.contains("runtime error:")
            || t.contains("ERROR: AddressSanitizer")
            || t.contains("SUMMARY: AddressSanitizer")
            || t.contains("SUMMARY: UndefinedBehaviorSanitizer")
            || t.starts_with("panic:")
            || t.contains(" panic:")
        {
            picked.push(t);
            if picked.len() >= 2 {
                break;
            }
        }
    }
    let msg = if !picked.is_empty() {
        picked.join(" | ")
    } else {
        full.lines()
            .map(str::trim)
            .filter(|l| !l.is_empty())
            .take(3)
            .collect::<Vec<_>>()
            .join(" | ")
    };
    if msg.len() <= max {
        (msg, is_san)
    } else {
        let mut idx = max;
        while idx > 0 && !msg.is_char_boundary(idx) {
            idx -= 1;
        }
        (format!("{}...", &msg[..idx]), is_san)
    }
}

pub(crate) fn trim_tail(bytes: &[u8], max: usize) -> String {
    let s = String::from_utf8_lossy(bytes).trim().to_string();
    if s.len() <= max {
        s
    } else {
        let mut idx = s.len().saturating_sub(max);
        while !s.is_char_boundary(idx) && idx < s.len() {
            idx += 1;
        }
        format!("...{}", &s[idx..])
    }
}

/// Run zero-test coverage-guided + multi-profile C11/C++17 differential & UBSan/ASan synthesis
/// using the default auto-detected compiler backend (`clang` with automatic `zig cc` fallback).
pub fn run_c_probe(
    c_files: &[PathBuf],
    include_dirs: &[PathBuf],
    only_funcs: Option<&BTreeSet<String>>,
) -> Result<ProbeReport, String> {
    run_c_probe_with_backend(c_files, include_dirs, only_funcs, CcBackend::Auto)
}

/// Run zero-test coverage-guided + multi-profile C11/C++17 differential & UBSan/ASan synthesis
/// with an explicit compiler backend (`auto`, `clang`, `zig`, or `dual`).
pub fn run_c_probe_with_backend(
    c_files: &[PathBuf],
    include_dirs: &[PathBuf],
    only_funcs: Option<&BTreeSet<String>>,
    backend: CcBackend,
) -> Result<ProbeReport, String> {
    let abs_c_files: Vec<PathBuf> = c_files
        .iter()
        .map(|p| fs::canonicalize(p).unwrap_or_else(|_| p.clone()))
        .collect();
    let abs_include_dirs: Vec<PathBuf> = include_dirs
        .iter()
        .map(|p| fs::canonicalize(p).unwrap_or_else(|_| p.clone()))
        .collect();
    let c_files = abs_c_files.as_slice();
    let include_dirs = abs_include_dirs.as_slice();

    let mut sigs = Vec::new();
    let mut seen = BTreeSet::new();
    for cf in c_files {
        let src = fs::read_to_string(cf)
            .map_err(|e| format!("failed to read {}: {e}", cf.display()))?;
        for sig in parse_c_functions(&src) {
            if let Some(filter) = only_funcs {
                if !filter.contains(&sig.name) {
                    continue;
                }
            }
            if seen.insert(sig.name.clone()) {
                sigs.push(sig);
            }
        }
    }
    if sigs.is_empty() {
        return Err("no probeable non-static C functions found in target files".into());
    }

    let canary = verify_canary();
    if !canary.enforced {
        return Err(format!("OS sandbox canary failed: {}", canary.detail));
    }

    let dict = mine_c_files(c_files, include_dirs);

    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let seq = PROBE_SEQ.fetch_add(1, Ordering::Relaxed);
    let td = std::env::temp_dir().join(format!(
        "verso-probe-c-{}-{nonce}-{seq}",
        std::process::id()
    ));
    fs::create_dir_all(&td).map_err(|e| e.to_string())?;

    let mut run_env = BTreeMap::new();
    run_env.insert(
        "ASAN_OPTIONS".into(),
        "detect_leaks=0:abort_on_error=1:halt_on_error=1:allocator_may_return_null=1".into(),
    );

    let is_cpp = c_files.iter().any(|p| {
        matches!(
            p.extension().and_then(|e| e.to_str()),
            Some("cpp" | "cc" | "cxx" | "C")
        )
    });
    let (cc_prefix, cc_label, primary_is_zig, add_zig_dual) =
        resolve_cc_backend(backend, is_cpp)?;
    let std_flag = if is_cpp { "-std=c++17" } else { "-std=c11" };
    let drv_ext = if is_cpp { "cpp" } else { "c" };
    let ubsan_name = format!("{cc_label}_ubsan_asan");
    let o0_name = format!("{cc_label}_O0");

    let res = (|| -> Result<ProbeReport, String> {
        let mut runs = Vec::new();
        let mut findings = Vec::new();
        let mut discovered_evos: BTreeMap<usize, Vec<EvoInput>> = BTreeMap::new();
        let mut fn_traces: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let mut total_cov = CoverageStats {
            edges_hit: 0,
            edges_total: 0,
            evo_iters: 0,
            corpus_size: 0,
        };

        // === STAGE A: Coverage-Guided Evolutionary UBSan+ASan Discovery ===
        let cov_driver_path = td.join(format!("verso_cov_driver.{drv_ext}"));
        let cov_driver_code = synthesize_c_driver(&sigs, &dict, true, is_cpp, &BTreeMap::new());
        fs::write(&cov_driver_path, &cov_driver_code).map_err(|e| e.to_string())?;

        let mut cov_objs = Vec::new();
        let mut cov_build_ok = true;
        let mut cov_build_ms = 0u64;
        let mut cov_build_err = String::new();
        let mut cov_build_exit = 0i32;

        for (i, cf) in c_files.iter().enumerate() {
            let obj = td.join(format!("target_cov_{i}.o"));
            let mut bcmd = cc_prefix.clone();
            bcmd.extend([
                std_flag.into(),
                "-O1".into(),
                "-g".into(),
                "-fsanitize=undefined,address".into(),
                "-fno-sanitize-recover=all".into(),
                "-fsanitize-coverage=trace-pc-guard".into(),
                "-c".into(),
            ]);
            for inc in include_dirs {
                bcmd.push(format!("-I{}", inc.display()));
            }
            bcmd.push(cf.to_string_lossy().into_owned());
            bcmd.push("-o".into());
            bcmd.push(obj.to_string_lossy().into_owned());
            let bres = run_command(&bcmd, &td, &BTreeMap::new(), false, &[], 30)?;
            cov_build_ms += bres.duration_ms;
            if bres.exit_code != 0 {
                cov_build_ok = false;
                cov_build_exit = bres.exit_code;
                cov_build_err = trim_tail(&bres.stderr, 400);
                break;
            }
            cov_objs.push(obj);
        }

        let cov_bin = td.join(format!("probe_{ubsan_name}"));
        if cov_build_ok {
            let mut lcmd = cc_prefix.clone();
            lcmd.extend([
                std_flag.into(),
                "-O1".into(),
                "-g".into(),
                "-fsanitize=undefined,address".into(),
                "-fno-sanitize-recover=all".into(),
            ]);
            for obj in &cov_objs {
                lcmd.push(obj.to_string_lossy().into_owned());
            }
            lcmd.push(cov_driver_path.to_string_lossy().into_owned());
            lcmd.push("-lm".into());
            lcmd.push("-o".into());
            lcmd.push(cov_bin.to_string_lossy().into_owned());
            let lres = run_command(&lcmd, &td, &BTreeMap::new(), false, &[], 30)?;
            cov_build_ms += lres.duration_ms;
            if lres.exit_code != 0 {
                cov_build_ok = false;
                cov_build_exit = lres.exit_code;
                cov_build_err = trim_tail(&lres.stderr, 400);
            }
        }

        let ubsan_run = if !cov_build_ok {
            findings.push(ProbeFinding {
                function: "<build>".into(),
                kind: "BUILD_FAILED".into(),
                input: ubsan_name.clone(),
                detail: cov_build_err.clone(),
            });
            ProbeProfileRun {
                name: ubsan_name.clone(),
                build_exit: cov_build_exit,
                run_exit: -1,
                timed_out: false,
                duration_ms: cov_build_ms,
                calls_completed: 0,
                stderr_tail: cov_build_err,
                results: BTreeMap::new(),
            }
        } else {
            let mut merged_results = BTreeMap::new();
            let mut worst_exit = 0i32;
            let mut any_timeout = false;
            let mut total_ms = cov_build_ms;
            let mut last_err = String::new();

            for (fn_idx, sig) in sigs.iter().enumerate() {
                let rcmd = vec![
                    cov_bin.to_string_lossy().into_owned(),
                    fn_idx.to_string(),
                ];
                let rres = run_command(&rcmd, &td, &run_env, true, &[], 15)?;
                total_ms += rres.duration_ms;
                let parsed = parse_probe_stream(&rres.stdout);
                merged_results.extend(parsed.completed);
                for (k, vs) in parsed.evos {
                    discovered_evos.entry(k).or_default().extend(vs);
                }
                total_cov.edges_hit = total_cov.edges_hit.max(parsed.cov_hit);
                total_cov.edges_total = total_cov.edges_total.max(parsed.cov_total);
                total_cov.evo_iters += parsed.evo_iters;
                total_cov.corpus_size += parsed.corpus_size;

                if rres.exit_code != 0 || rres.timed_out {
                    if worst_exit == 0 {
                        worst_exit = rres.exit_code;
                    }
                    any_timeout |= rres.timed_out;
                    let (diag, is_san) = extract_stderr_diagnostic(&rres.stderr, 360);
                    if !diag.is_empty() {
                        last_err = diag.clone();
                    }
                    let inp = parsed
                        .last_call
                        .unwrap_or_else(|| format!("{}(<startup>)", sig.name));
                    fn_traces.insert(sig.name.clone(), parsed.call_trace);
                    if let Some(ev) = parse_last_call_to_evo(sig, &inp) {
                        discovered_evos.entry(fn_idx).or_default().push(ev);
                    }
                    let kind = if is_san {
                        "SANITIZER_TRAP"
                    } else if rres.timed_out {
                        "TIMEOUT"
                    } else {
                        "RUNTIME_CRASH"
                    };
                    findings.push(ProbeFinding {
                        function: sig.name.clone(),
                        kind: kind.into(),
                        input: inp,
                        detail: if diag.is_empty() {
                            format!("{ubsan_name} exited with code {}", rres.exit_code)
                        } else {
                            diag
                        },
                    });
                }
            }

            ProbeProfileRun {
                name: ubsan_name.clone(),
                build_exit: 0,
                run_exit: worst_exit,
                timed_out: any_timeout,
                duration_ms: total_ms,
                calls_completed: merged_results.len(),
                stderr_tail: last_err,
                results: merged_results,
            }
        };

        // === STAGE B: Multi-Profile Differential Replay (-O0, -O2, -O3 [, zig_O2]) with evolved corpus ===
        let diff_driver_path = td.join(format!("verso_diff_driver.{drv_ext}"));
        let diff_driver_code = synthesize_c_driver(&sigs, &dict, false, is_cpp, &discovered_evos);
        fs::write(&diff_driver_path, &diff_driver_code).map_err(|e| e.to_string())?;

        // Note: `zig cc` enables UBSan by default at -O0, so disable UBSan in Stage B
        // to isolate pure optimizer codegen differences (Stage A already ran UBSan+ASan).
        let mut opt_profiles: Vec<(String, Vec<String>, Vec<&str>)> = Vec::new();
        for opt in ["-O0", "-O2", "-O3"] {
            let mut flags = vec![std_flag, opt];
            if primary_is_zig {
                flags.push("-fno-sanitize=undefined");
            }
            opt_profiles.push((
                format!("{cc_label}_{}", &opt[1..]),
                cc_prefix.clone(),
                flags,
            ));
        }
        if add_zig_dual {
            let zig_sub = if is_cpp { "c++" } else { "cc" };
            opt_profiles.push((
                "zig_O2".into(),
                vec!["zig".into(), zig_sub.into()],
                vec![std_flag, "-O2", "-fno-sanitize=undefined"],
            ));
        }

        // Execute Stage B profiles (-O0, -O2, -O3 [, zig_O2]) in parallel via std::thread::scope
        let td_ref = &td;
        let diff_driver_ref = &diff_driver_path;
        let sigs_ref = &sigs;
        let stage_b_results: Vec<Result<(ProbeProfileRun, Vec<ProbeFinding>), String>> =
            std::thread::scope(|s| {
                let handles: Vec<_> = opt_profiles
                    .into_iter()
                    .map(|(pname, prof_cc, flags)| {
                        s.spawn(move || -> Result<(ProbeProfileRun, Vec<ProbeFinding>), String> {
                            let mut local_findings = Vec::new();
                            let bin_path = td_ref.join(format!("probe_{pname}"));
                            let mut bcmd = prof_cc;
                            for fl in flags {
                                bcmd.push(fl.to_string());
                            }
                            for inc in include_dirs {
                                bcmd.push(format!("-I{}", inc.display()));
                            }
                            for cf in c_files {
                                bcmd.push(cf.to_string_lossy().into_owned());
                            }
                            bcmd.push(diff_driver_ref.to_string_lossy().into_owned());
                            bcmd.push("-lm".into());
                            bcmd.push("-o".into());
                            bcmd.push(bin_path.to_string_lossy().into_owned());

                            let bres = run_command(&bcmd, td_ref, &BTreeMap::new(), false, &[], 30)?;
                            if bres.exit_code != 0 {
                                let err = trim_tail(&bres.stderr, 400);
                                local_findings.push(ProbeFinding {
                                    function: "<build>".into(),
                                    kind: "BUILD_FAILED".into(),
                                    input: pname.clone(),
                                    detail: trim_tail(&bres.stderr, 260),
                                });
                                return Ok((
                                    ProbeProfileRun {
                                        name: pname,
                                        build_exit: bres.exit_code,
                                        run_exit: -1,
                                        timed_out: bres.timed_out,
                                        duration_ms: bres.duration_ms,
                                        calls_completed: 0,
                                        stderr_tail: err,
                                        results: BTreeMap::new(),
                                    },
                                    local_findings,
                                ));
                            }

                            let mut merged_results = BTreeMap::new();
                            let mut worst_exit = 0i32;
                            let mut any_timeout = false;
                            let mut total_ms = bres.duration_ms;
                            let mut last_err = String::new();

                            for (fn_idx, sig) in sigs_ref.iter().enumerate() {
                                let rcmd = vec![
                                    bin_path.to_string_lossy().into_owned(),
                                    fn_idx.to_string(),
                                ];
                                let rres = run_command(&rcmd, td_ref, &BTreeMap::new(), true, &[], 15)?;
                                total_ms += rres.duration_ms;
                                let parsed = parse_probe_stream(&rres.stdout);
                                merged_results.extend(parsed.completed);

                                if rres.exit_code != 0 || rres.timed_out {
                                    if worst_exit == 0 {
                                        worst_exit = rres.exit_code;
                                    }
                                    any_timeout |= rres.timed_out;
                                    let (diag, _) = extract_stderr_diagnostic(&rres.stderr, 360);
                                    if !diag.is_empty() {
                                        last_err = diag.clone();
                                    }
                                    let inp = parsed
                                        .last_call
                                        .unwrap_or_else(|| format!("{}(<startup>)", sig.name));
                                    local_findings.push(ProbeFinding {
                                        function: sig.name.clone(),
                                        kind: if rres.timed_out {
                                            "TIMEOUT".into()
                                        } else {
                                            "RUNTIME_CRASH".into()
                                        },
                                        input: inp,
                                        detail: if diag.is_empty() {
                                            format!("{pname} exited with code {}", rres.exit_code)
                                        } else {
                                            diag
                                        },
                                    });
                                }
                            }

                            Ok((
                                ProbeProfileRun {
                                    name: pname,
                                    build_exit: 0,
                                    run_exit: worst_exit,
                                    timed_out: any_timeout,
                                    duration_ms: total_ms,
                                    calls_completed: merged_results.len(),
                                    stderr_tail: last_err,
                                    results: merged_results,
                                },
                                local_findings,
                            ))
                        })
                    })
                    .collect();
                handles
                    .into_iter()
                    .map(|h| {
                        h.join()
                            .unwrap_or_else(|_| Err("Stage B worker thread panicked".into()))
                    })
                    .collect()
            });

        for item in stage_b_results {
            let (prof_run, prof_findings) = item?;
            runs.push(prof_run);
            findings.extend(prof_findings);
        }
        runs.push(ubsan_run);

        // Differential comparison across -O0 vs -O2 / -O3 / zig_O2 (covering both grid & evolved paths!)
        let mut reported_div_funcs = BTreeSet::new();
        if let Some(o0) = runs.iter().find(|r| r.name == o0_name) {
            for other in runs
                .iter()
                .filter(|r| r.name != o0_name && r.name != ubsan_name)
            {
                for (&cid, (inp, v0)) in &o0.results {
                    if let Some((_, v1)) = other.results.get(&cid) {
                        if v0 != v1 {
                            let fname = inp.split('(').next().unwrap_or("<fn>").to_string();
                            let key = format!("{fname}:{}", other.name);
                            if reported_div_funcs.insert(key) {
                                findings.push(ProbeFinding {
                                    function: fname,
                                    kind: "COMPILER_DIVERGENCE".into(),
                                    input: inp.clone(),
                                    detail: format!(
                                        "{o0_name} returned {v0}, but {} returned {v1} on identical input",
                                        other.name
                                    ),
                                });
                            }
                        }
                    }
                }
            }
        }
        // In dual-compiler mode, also flag cross-compiler clang_O2 != zig_O2 divergence directly
        if add_zig_dual {
            if let (Some(c2), Some(z2)) = (
                runs.iter().find(|r| r.name == "clang_O2"),
                runs.iter().find(|r| r.name == "zig_O2"),
            ) {
                for (&cid, (inp, v0)) in &c2.results {
                    if let Some((_, v1)) = z2.results.get(&cid) {
                        if v0 != v1 {
                            let fname = inp.split('(').next().unwrap_or("<fn>").to_string();
                            let key = format!("{fname}:clang_O2_vs_zig_O2");
                            if reported_div_funcs.insert(key) {
                                findings.push(ProbeFinding {
                                    function: fname,
                                    kind: "COMPILER_DIVERGENCE".into(),
                                    input: inp.clone(),
                                    detail: format!(
                                        "clang_O2 returned {v0}, but zig_O2 returned {v1} on identical input"
                                    ),
                                });
                            }
                        }
                    }
                }
            }
        }

        // === STAGE C: Standalone Reproducer Synthesis + Stateful ddmin Minimization ===
        let repro_res = findings
            .iter()
            .find(|f| {
                f.kind == "SANITIZER_TRAP"
                    || f.kind == "COMPILER_DIVERGENCE"
                    || f.kind == "RUNTIME_CRASH"
            })
            .and_then(|f| {
                let trace = fn_traces
                    .get(&f.function)
                    .map(|v| v.as_slice())
                    .unwrap_or(&[]);
                synthesize_and_minimize_reproducer(
                    &sigs,
                    f,
                    trace,
                    c_files,
                    include_dirs,
                    is_cpp,
                    &cc_prefix,
                    &td,
                    &run_env,
                )
            });

        let (repro_c, repro_verified, repro_calls, repro_orig_trace) = match repro_res {
            Some(rr) => (Some(rr.code), rr.verified, rr.call_count, rr.original_trace_len),
            None => (None, false, 0, 0),
        };

        let total_inputs = runs.iter().map(|r| r.calls_completed).max().unwrap_or(0);
        let passed = findings.is_empty();
        let func_names: Vec<String> = sigs.iter().map(|x| x.name.clone()).collect();
        let kind_str = if is_cpp { "cpp" } else { "c" };
        let digest_input = format!(
            "{kind_str}:{:?}:{}:{}",
            func_names,
            total_inputs,
            findings.len()
        );
        Ok(ProbeReport {
            kind: kind_str.into(),
            functions: func_names,
            total_inputs,
            coverage: if total_cov.edges_total > 0 {
                Some(total_cov)
            } else {
                None
            },
            profiles: runs,
            findings,
            repro_c,
            repro_verified,
            repro_calls,
            repro_orig_trace,
            passed,
            canary_ok: canary.enforced,
            report_sha256: hash_bytes(digest_input.as_bytes()),
        })
    })();

    let _ = fs::remove_dir_all(&td);
    res
}

/* ================= RUST ZERO-TEST PROBE + STATEFUL IMPL SYNTHESIS ================= */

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
    let stage = std::env::temp_dir().join(format!("verso-probe-rs-{}-{nonce}", std::process::id()));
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
            let bres = run_command(&bcmd, &stage_repo, &env, false, &[], 60)?;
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

pub fn format_probe_report(r: &ProbeReport) -> String {
    let mut s = String::new();
    s.push_str(&format!(
        "VERSO ZERO-TEST PROBE ({}) · {} function(s) · {} synthesized calls\n",
        r.kind,
        r.functions.len(),
        r.total_inputs
    ));
    s.push_str(&format!("  functions : {}\n", r.functions.join(", ")));
    s.push_str(&format!(
        "  sandbox   : {} [{}]\n",
        crate::sandbox::backend_name(),
        if r.canary_ok { "CANARY 1 1 1" } else { "FAILED" }
    ));
    if let Some(ref cov) = r.coverage {
        let pct = if cov.edges_total > 0 {
            (cov.edges_hit as f64) * 100.0 / (cov.edges_total as f64)
        } else {
            0.0
        };
        s.push_str(&format!(
            "  coverage  : {} / {} edges ({pct:.1}%) · {} evo mutations · {} corpus seeds\n",
            cov.edges_hit, cov.edges_total, cov.evo_iters, cov.corpus_size
        ));
    }
    s.push_str("  ------------------------------------------------------------------------\n");
    s.push_str("  PROFILE                   BUILD   RUN     CALLS   TIME    STATUS\n");
    s.push_str("  ------------------------------------------------------------------------\n");
    for p in &r.profiles {
        let st = if p.build_exit == 0 && p.run_exit == 0 && !p.timed_out {
            "CLEAN"
        } else if p.timed_out {
            "TIMEOUT"
        } else {
            "TRAP"
        };
        s.push_str(&format!(
            "  {:<25} {:<7} {:<7} {:<7} {:>5}ms  {}\n",
            p.name, p.build_exit, p.run_exit, p.calls_completed, p.duration_ms, st
        ));
    }
    if r.findings.is_empty() {
        s.push_str("  findings  : none (zero divergences, zero sanitizer traps, zero crashes)\n");
    } else {
        s.push_str(&format!(
            "  findings  : {} issue(s) discovered with ZERO hand-written tests:\n",
            r.findings.len()
        ));
        for f in &r.findings {
            s.push_str(&format!("    - [{}] {} :: {}\n", f.kind, f.input, f.detail));
        }
    }
    if r.repro_c.is_some() {
        s.push_str(&format!(
            "  repro     : verified={} ({} call(s), minimized from {} trace calls)\n",
            r.repro_verified, r.repro_calls, r.repro_orig_trace
        ));
    }
    s.push_str(&format!(
        "PROBE VERDICT: {} | sha256={}\n",
        if r.passed { "CLEAN" } else { "FAULT_DETECTED" },
        &r.report_sha256[..16]
    ));
    s
}

pub fn probe_to_json(r: &ProbeReport) -> Json {
    let mut m = BTreeMap::new();
    m.insert("kind".into(), Json::Str(r.kind.clone()));
    m.insert(
        "functions".into(),
        Json::Arr(r.functions.iter().cloned().map(Json::Str).collect()),
    );
    m.insert("total_inputs".into(), Json::Int(r.total_inputs as i64));
    m.insert("passed".into(), Json::Bool(r.passed));
    m.insert("canary_ok".into(), Json::Bool(r.canary_ok));
    m.insert("report_sha256".into(), Json::Str(r.report_sha256.clone()));
    if let Some(ref cov) = r.coverage {
        let mut cm = BTreeMap::new();
        cm.insert("edges_hit".into(), Json::Int(cov.edges_hit as i64));
        cm.insert("edges_total".into(), Json::Int(cov.edges_total as i64));
        cm.insert("evo_iters".into(), Json::Int(cov.evo_iters as i64));
        cm.insert("corpus_size".into(), Json::Int(cov.corpus_size as i64));
        m.insert("coverage".into(), Json::Obj(cm));
    } else {
        m.insert("coverage".into(), Json::Null);
    }
    if let Some(ref rc) = r.repro_c {
        m.insert("repro_c".into(), Json::Str(rc.clone()));
    } else {
        m.insert("repro_c".into(), Json::Null);
    }
    m.insert("repro_verified".into(), Json::Bool(r.repro_verified));
    m.insert("repro_calls".into(), Json::Int(r.repro_calls as i64));
    m.insert("repro_orig_trace".into(), Json::Int(r.repro_orig_trace as i64));
    m.insert(
        "profiles".into(),
        Json::Arr(
            r.profiles
                .iter()
                .map(|p| {
                    let mut pm = BTreeMap::new();
                    pm.insert("name".into(), Json::Str(p.name.clone()));
                    pm.insert("build_exit".into(), Json::Int(p.build_exit as i64));
                    pm.insert("run_exit".into(), Json::Int(p.run_exit as i64));
                    pm.insert("timed_out".into(), Json::Bool(p.timed_out));
                    pm.insert("duration_ms".into(), Json::Int(p.duration_ms as i64));
                    pm.insert("calls_completed".into(), Json::Int(p.calls_completed as i64));
                    pm.insert("stderr_tail".into(), Json::Str(p.stderr_tail.clone()));
                    Json::Obj(pm)
                })
                .collect(),
        ),
    );
    m.insert(
        "findings".into(),
        Json::Arr(
            r.findings
                .iter()
                .map(|f| {
                    let mut fm = BTreeMap::new();
                    fm.insert("function".into(), Json::Str(f.function.clone()));
                    fm.insert("kind".into(), Json::Str(f.kind.clone()));
                    fm.insert("input".into(), Json::Str(f.input.clone()));
                    fm.insert("detail".into(), Json::Str(f.detail.clone()));
                    Json::Obj(fm)
                })
                .collect(),
        ),
    );
    Json::Obj(m)
}
