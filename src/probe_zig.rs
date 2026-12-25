//! Zero-test Zig differential & safety-checked probe engine (`probe_zig.rs`).
//!
//! Mines source literals from target `.zig` files, parses `pub fn` / `export fn` signatures,
//! synthesizes a version-resilient pure-Zig driver (`std.fmt.bufPrint` + POSIX `write`/`getenv`,
//! zero `@cImport` / `std.Io` churn across Zig 0.14-0.17+), compiles BOTH:
//!   1. `zig_ReleaseSafe` (`-OReleaseSafe`, full integer overflow / OOB / null / unreachable traps)
//!   2. `zig_ReleaseFast` (`-OReleaseFast`, safety checks stripped to expose silent UB divergence)
//!
//! Both binaries execute inside the OS deny-default sandbox (macOS Seatbelt / Linux bwrap).

use crate::literals::{mine_zig_files, LiteralDict};
use crate::probe::{
    extract_stderr_diagnostic, parse_probe_stream, trim_tail, CoverageStats, ProbeFinding,
    ProbeProfileRun, ProbeReport,
};
use crate::sandbox::{run_command, run_workspace_sandboxed, verify_canary};
use crate::sha256::hash_bytes;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

static ZIG_PROBE_SEQ: AtomicU64 = AtomicU64::new(1);

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ZigType {
    I8,
    I16,
    I32,
    I64,
    Isize,
    U8,
    U16,
    U32,
    U64,
    Usize,
    F32,
    F64,
    Bool,
    ByteSlice,    // []const u8
    ByteMutSlice, // []u8
    F32Slice,     // []const f32
    F32MutSlice,  // []f32
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ZigRetKind {
    Void,
    Scalar,
    Float,
    ByteSlice,
    Opaque,
    OptionalVoid,
    OptionalScalar,
    OptionalFloat,
    OptionalByteSlice,
    OptionalOpaque,
    ErrorUnionVoid,
    ErrorUnionScalar,
    ErrorUnionFloat,
    ErrorUnionByteSlice,
    ErrorUnionOpaque,
}

impl ZigRetKind {
    fn is_fallible(&self) -> bool {
        matches!(
            self,
            ZigRetKind::OptionalVoid
                | ZigRetKind::OptionalScalar
                | ZigRetKind::OptionalFloat
                | ZigRetKind::OptionalByteSlice
                | ZigRetKind::OptionalOpaque
                | ZigRetKind::ErrorUnionVoid
                | ZigRetKind::ErrorUnionScalar
                | ZigRetKind::ErrorUnionFloat
                | ZigRetKind::ErrorUnionByteSlice
                | ZigRetKind::ErrorUnionOpaque
        )
    }
}

#[derive(Debug, Clone)]
pub struct ZigParam {
    pub ty: ZigType,
}

#[derive(Debug, Clone)]
pub struct ZigFuncSig {
    pub mod_idx: usize,
    pub name: String,
    pub params: Vec<ZigParam>,
    pub ret: ZigRetKind,
}

/// Strip Zig `//` comments and mask string/char/multiline-string (`\\`) literals with spaces
/// so `{`/`}` inside literals never corrupt brace-depth tracking.
fn strip_zig_line_comments(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    for line in src.lines() {
        let trimmed = line.trim_start();
        if trimmed.starts_with("\\\\") {
            out.push('\n');
            continue;
        }
        let mut in_dq = false;
        let mut in_sq = false;
        let mut esc = false;
        let b = line.as_bytes();
        let mut i = 0;
        while i < b.len() {
            let ch = b[i] as char;
            if esc {
                out.push(' ');
                esc = false;
                i += 1;
                continue;
            }
            if ch == '\\' && (in_dq || in_sq) {
                out.push(' ');
                esc = true;
                i += 1;
                continue;
            }
            if ch == '"' && !in_sq {
                in_dq = !in_dq;
                out.push(' ');
                i += 1;
                continue;
            }
            if ch == '\'' && !in_dq {
                in_sq = !in_sq;
                out.push(' ');
                i += 1;
                continue;
            }
            if !in_dq && !in_sq && i + 1 < b.len() && b[i] == b'/' && b[i + 1] == b'/' {
                break;
            }
            out.push(if in_dq || in_sq { ' ' } else { ch });
            i += 1;
        }
        out.push('\n');
    }
    out
}

fn parse_zig_param_type(raw: &str) -> Option<ZigType> {
    let t = raw.split_whitespace().collect::<Vec<_>>().join(" ");
    match t.as_str() {
        "i8" => Some(ZigType::I8),
        "i16" => Some(ZigType::I16),
        "i32" => Some(ZigType::I32),
        "i64" => Some(ZigType::I64),
        "isize" => Some(ZigType::Isize),
        "u8" => Some(ZigType::U8),
        "u16" => Some(ZigType::U16),
        "u32" => Some(ZigType::U32),
        "u64" => Some(ZigType::U64),
        "usize" => Some(ZigType::Usize),
        "f32" => Some(ZigType::F32),
        "f64" => Some(ZigType::F64),
        "bool" => Some(ZigType::Bool),
        "[]const u8" => Some(ZigType::ByteSlice),
        "[]u8" => Some(ZigType::ByteMutSlice),
        "[]const f32" => Some(ZigType::F32Slice),
        "[]f32" => Some(ZigType::F32MutSlice),
        _ => None,
    }
}

fn classify_zig_base_ret(raw: &str) -> Option<ZigRetKind> {
    let t = raw.split_whitespace().collect::<Vec<_>>().join(" ");
    match t.as_str() {
        "" | "type" | "anytype" | "anyopaque" | "noreturn" => None,
        "void" => Some(ZigRetKind::Void),
        "f32" | "f64" => Some(ZigRetKind::Float),
        "i8" | "i16" | "i32" | "i64" | "isize" | "u8" | "u16" | "u32" | "u64" | "usize"
        | "bool" => Some(ZigRetKind::Scalar),
        "[]const u8" | "[]u8" => Some(ZigRetKind::ByteSlice),
        other => {
            if other.contains("comptime")
                || other.contains("anytype")
                || other.contains("fn (")
                || other.contains("fn(")
                || other.contains("struct")
                || other.contains("enum")
                || other.contains("union")
                || other.contains('{')
                || other.contains('}')
                || other.contains(';')
            {
                return None;
            }
            // Accept concrete structs, slices, arrays, pointers, optionals-inside-error-unions
            let ok_chars = other.chars().all(|c| {
                c.is_ascii_alphanumeric()
                    || matches!(c, '_' | '.' | '[' | ']' | '*' | '?' | ':' | ' ' | '0'..='9')
            });
            if ok_chars && other.chars().any(|c| c.is_ascii_alphabetic()) {
                Some(ZigRetKind::Opaque)
            } else {
                None
            }
        }
    }
}

fn parse_zig_ret_kind(raw: &str) -> Option<ZigRetKind> {
    let t = raw.trim();
    if let Some(after_bang) = t.rfind('!').map(|idx| t[idx + 1..].trim()) {
        return match classify_zig_base_ret(after_bang)? {
            ZigRetKind::Void => Some(ZigRetKind::ErrorUnionVoid),
            ZigRetKind::Scalar => Some(ZigRetKind::ErrorUnionScalar),
            ZigRetKind::Float => Some(ZigRetKind::ErrorUnionFloat),
            ZigRetKind::ByteSlice => Some(ZigRetKind::ErrorUnionByteSlice),
            ZigRetKind::Opaque => Some(ZigRetKind::ErrorUnionOpaque),
            _ => None,
        };
    }
    if let Some(inner) = t.strip_prefix('?') {
        return match classify_zig_base_ret(inner)? {
            ZigRetKind::Void => Some(ZigRetKind::OptionalVoid),
            ZigRetKind::Scalar => Some(ZigRetKind::OptionalScalar),
            ZigRetKind::Float => Some(ZigRetKind::OptionalFloat),
            ZigRetKind::ByteSlice => Some(ZigRetKind::OptionalByteSlice),
            ZigRetKind::Opaque => Some(ZigRetKind::OptionalOpaque),
            _ => None,
        };
    }
    classify_zig_base_ret(t)
}

fn is_zig_scalar(ty: &ZigType) -> bool {
    matches!(
        ty,
        ZigType::I8
            | ZigType::I16
            | ZigType::I32
            | ZigType::I64
            | ZigType::Isize
            | ZigType::U8
            | ZigType::U16
            | ZigType::U32
            | ZigType::U64
            | ZigType::Usize
            | ZigType::F32
            | ZigType::F64
            | ZigType::Bool
    )
}

fn zig_type_str(ty: &ZigType) -> &'static str {
    match ty {
        ZigType::I8 => "i8",
        ZigType::I16 => "i16",
        ZigType::I32 => "i32",
        ZigType::I64 => "i64",
        ZigType::Isize => "isize",
        ZigType::U8 => "u8",
        ZigType::U16 => "u16",
        ZigType::U32 => "u32",
        ZigType::U64 => "u64",
        ZigType::Usize => "usize",
        ZigType::F32 => "f32",
        ZigType::F64 => "f64",
        ZigType::Bool => "bool",
        ZigType::ByteSlice => "[]const u8",
        ZigType::ByteMutSlice => "[]u8",
        ZigType::F32Slice => "[]const f32",
        ZigType::F32MutSlice => "[]f32",
    }
}

/// Find the byte offset of the function body `{` in a Zig function header, skipping any
/// inline error set `error{Foo, Bar}!Ret` appearing in the return type.
fn find_zig_body_brace(header: &str) -> Option<usize> {
    let close_paren = header.rfind(')')?;
    let bytes = header.as_bytes();
    let mut i = close_paren + 1;
    let mut err_brace_depth = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'{' {
            let before = header[close_paren + 1..i].trim_end();
            if before.ends_with("error") {
                err_brace_depth += 1;
                i += 1;
                continue;
            }
            if err_brace_depth == 0 {
                return Some(i);
            }
            err_brace_depth += 1;
        } else if bytes[i] == b'}' && err_brace_depth > 0 {
            err_brace_depth -= 1;
        }
        i += 1;
    }
    None
}

/// Parse top-level `pub fn` / `export fn` signatures from Zig source text.
pub fn parse_zig_functions(src: &str, mod_idx: usize) -> Vec<ZigFuncSig> {
    let clean = strip_zig_line_comments(src);
    let mut sigs = Vec::new();
    let mut brace_depth: i32 = 0;

    let lines: Vec<&str> = clean.lines().collect();
    let mut i = 0;
    while i < lines.len() {
        let line = lines[i];
        let trimmed = line.trim();
        if brace_depth == 0
            && (trimmed.starts_with("pub fn ")
                || trimmed.starts_with("pub inline fn ")
                || trimmed.starts_with("export fn ")
                || trimmed.starts_with("pub export fn "))
        {
            let mut header = trimmed.to_string();
            let mut j = i;
            while find_zig_body_brace(&header).is_none()
                && !header.contains(';')
                && j + 1 < lines.len()
            {
                j += 1;
                header.push(' ');
                header.push_str(lines[j].trim());
            }
            if let Some(brace_pos) = find_zig_body_brace(&header) {
                let sig_part = header[..brace_pos].trim();
                if let Some(sig) = parse_zig_fn_header(sig_part, mod_idx) {
                    sigs.push(sig);
                }
            }
            for line_span in &lines[i..=j] {
                for ch in line_span.chars() {
                    if ch == '{' {
                        brace_depth += 1;
                    } else if ch == '}' {
                        brace_depth -= 1;
                    }
                }
            }
            i = j + 1;
            continue;
        }
        for ch in line.chars() {
            if ch == '{' {
                brace_depth += 1;
            } else if ch == '}' {
                brace_depth -= 1;
            }
        }
        i += 1;
    }
    sigs
}

fn parse_zig_fn_header(header: &str, mod_idx: usize) -> Option<ZigFuncSig> {
    let rest = header
        .strip_prefix("pub export fn ")
        .or_else(|| header.strip_prefix("pub inline fn "))
        .or_else(|| header.strip_prefix("pub fn "))
        .or_else(|| header.strip_prefix("export fn "))?
        .trim();
    let open = rest.find('(')?;
    let close = rest.rfind(')')?;
    if close <= open {
        return None;
    }
    let name = rest[..open].trim();
    if name.is_empty()
        || name == "main"
        || !name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
    {
        return None;
    }
    let params_str = rest[open + 1..close].trim();
    let ret_str = rest[close + 1..].trim();
    let ret = parse_zig_ret_kind(ret_str)?;

    let mut params = Vec::new();
    if !params_str.is_empty() {
        for raw_p in params_str.split(',') {
            let p = raw_p.trim();
            if p.is_empty() {
                continue;
            }
            if p.contains("comptime") || p.contains("anytype") {
                return None;
            }
            let (_, ty_raw) = p.split_once(':')?;
            let ty = parse_zig_param_type(ty_raw)?;
            params.push(ZigParam { ty });
        }
    }
    if params.is_empty() || params.len() > 6 {
        return None;
    }
    // Supported patterns: all scalars, single []const u8 / []u8, dual []const u8, single/dual f32 slices
    let all_scalar = params.iter().all(|p| is_zig_scalar(&p.ty));
    let slice_ok = match params.as_slice() {
        [a] if matches!(a.ty, ZigType::ByteSlice | ZigType::ByteMutSlice) => true,
        [a, b]
            if matches!(a.ty, ZigType::ByteSlice | ZigType::ByteMutSlice)
                && matches!(b.ty, ZigType::ByteSlice | ZigType::ByteMutSlice)
                && !(a.ty == ZigType::ByteMutSlice && b.ty == ZigType::ByteMutSlice) =>
        {
            true
        }
        [a] if a.ty == ZigType::F32Slice || a.ty == ZigType::F32MutSlice => true,
        [a, b]
            if matches!(a.ty, ZigType::F32Slice | ZigType::F32MutSlice)
                && matches!(b.ty, ZigType::F32Slice | ZigType::F32MutSlice) =>
        {
            true
        }
        [a, b]
            if matches!(a.ty, ZigType::ByteSlice | ZigType::ByteMutSlice)
                && is_zig_scalar(&b.ty) =>
        {
            true
        }
        [a, b]
            if is_zig_scalar(&a.ty)
                && matches!(b.ty, ZigType::ByteSlice | ZigType::ByteMutSlice) =>
        {
            true
        }
        _ => false,
    };
    if !all_scalar && !slice_ok {
        return None;
    }
    Some(ZigFuncSig {
        mod_idx,
        name: name.to_string(),
        params,
        ret,
    })
}

fn zig_literal_for_int(ty: &ZigType, v: i64) -> Option<String> {
    match ty {
        ZigType::I8 => i8::try_from(v).ok().map(|x| format!("@as(i8, {x})")),
        ZigType::I16 => i16::try_from(v).ok().map(|x| format!("@as(i16, {x})")),
        ZigType::I32 => i32::try_from(v).ok().map(|x| format!("@as(i32, {x})")),
        ZigType::I64 => Some(format!("@as(i64, {v})")),
        ZigType::Isize => Some(format!("@as(isize, {v})")),
        ZigType::U8 => u8::try_from(v).ok().map(|x| format!("@as(u8, {x})")),
        ZigType::U16 => u16::try_from(v).ok().map(|x| format!("@as(u16, {x})")),
        ZigType::U32 => u32::try_from(v).ok().map(|x| format!("@as(u32, {x})")),
        ZigType::U64 => u64::try_from(v).ok().map(|x| format!("@as(u64, {x})")),
        ZigType::Usize => usize::try_from(v).ok().map(|x| format!("@as(usize, {x})")),
        ZigType::Bool => Some(if v == 0 { "false" } else { "true" }.into()),
        ZigType::F32 => Some(format!("@as(f32, {v}.0)")),
        ZigType::F64 => Some(format!("@as(f64, {v}.0)")),
        _ => None,
    }
}

fn zig_boundary_values(ty: &ZigType, dict: &LiteralDict) -> Vec<String> {
    let mut vals: Vec<String> = match ty {
        ZigType::I8 => vec![
            "std.math.minInt(i8)".into(),
            "@as(i8, -127)".into(),
            "@as(i8, -1)".into(),
            "@as(i8, 0)".into(),
            "@as(i8, 1)".into(),
            "@as(i8, 4)".into(),
            "@as(i8, 126)".into(),
            "std.math.maxInt(i8)".into(),
        ],
        ZigType::I16 => vec![
            "std.math.minInt(i16)".into(),
            "@as(i16, -1)".into(),
            "@as(i16, 0)".into(),
            "@as(i16, 1)".into(),
            "@as(i16, 4)".into(),
            "@as(i16, 32766)".into(),
            "std.math.maxInt(i16)".into(),
        ],
        ZigType::I32 => vec![
            "std.math.minInt(i32)".into(),
            "@as(i32, -1000000)".into(),
            "@as(i32, -1)".into(),
            "@as(i32, 0)".into(),
            "@as(i32, 1)".into(),
            "@as(i32, 4)".into(),
            "@as(i32, 1000000)".into(),
            "@as(i32, 2147483645)".into(),
            "std.math.maxInt(i32)".into(),
        ],
        ZigType::I64 | ZigType::Isize => {
            let tn = zig_type_str(ty);
            vec![
                format!("std.math.minInt({tn})"),
                format!("@as({tn}, -1)"),
                format!("@as({tn}, 0)"),
                format!("@as({tn}, 1)"),
                format!("@as({tn}, 4)"),
                format!("@as({tn}, 2147483645)"),
                format!("std.math.maxInt({tn}) - 2"),
                format!("std.math.maxInt({tn})"),
            ]
        }
        ZigType::U8 => vec![
            "@as(u8, 0)".into(),
            "@as(u8, 1)".into(),
            "@as(u8, 4)".into(),
            "@as(u8, 127)".into(),
            "@as(u8, 128)".into(),
            "@as(u8, 254)".into(),
            "std.math.maxInt(u8)".into(),
        ],
        ZigType::U16 => vec![
            "@as(u16, 0)".into(),
            "@as(u16, 1)".into(),
            "@as(u16, 4)".into(),
            "@as(u16, 32768)".into(),
            "@as(u16, 65534)".into(),
            "std.math.maxInt(u16)".into(),
        ],
        ZigType::U32 => vec![
            "@as(u32, 0)".into(),
            "@as(u32, 1)".into(),
            "@as(u32, 4)".into(),
            "@as(u32, 65536)".into(),
            "@as(u32, 2147483648)".into(),
            "@as(u32, 4294967294)".into(),
            "std.math.maxInt(u32)".into(),
        ],
        ZigType::U64 | ZigType::Usize => {
            let tn = zig_type_str(ty);
            vec![
                format!("@as({tn}, 0)"),
                format!("@as({tn}, 1)"),
                format!("@as({tn}, 4)"),
                format!("@as({tn}, 64)"),
                format!("@as({tn}, 1024)"),
                format!("std.math.maxInt({tn}) - 2"),
                format!("std.math.maxInt({tn})"),
            ]
        }
        ZigType::Bool => vec!["false".into(), "true".into()],
        ZigType::F32 => vec![
            "@as(f32, 0.0)".into(),
            "@as(f32, -0.0)".into(),
            "@as(f32, 1.0)".into(),
            "@as(f32, -1.0)".into(),
            "@as(f32, 1e20)".into(),
            "@as(f32, -1e20)".into(),
            "@as(f32, 1e-20)".into(),
        ],
        ZigType::F64 => vec![
            "@as(f64, 0.0)".into(),
            "@as(f64, -0.0)".into(),
            "@as(f64, 1.0)".into(),
            "@as(f64, -1.0)".into(),
            "@as(f64, 1e100)".into(),
            "@as(f64, -1e100)".into(),
            "@as(f64, 1e-100)".into(),
        ],
        _ => Vec::new(),
    };

    if !matches!(ty, ZigType::Bool | ZigType::F32 | ZigType::F64) {
        for &lit in dict.ints.iter().take(12) {
            if let Some(expr) = zig_literal_for_int(ty, lit) {
                if !vals.contains(&expr) {
                    vals.push(expr);
                }
            }
        }
    }
    vals
}

fn zig_byte_slice_expr(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "&[_]u8{}".into();
    }
    let inner = bytes
        .iter()
        .map(|b| format!("0x{b:02x}"))
        .collect::<Vec<_>>()
        .join(", ");
    format!("&[_]u8{{ {inner} }}")
}

fn emit_zig_ret_print(ret: &ZigRetKind, call_expr: &str) -> String {
    match ret {
        ZigRetKind::Void => format!(
            "        {call_expr};\n\
             \x20       emitRet(cid, \"void\");\n"
        ),
        ZigRetKind::Scalar => format!(
            "        const r = {call_expr};\n\
             \x20       var rb: [96]u8 = undefined;\n\
             \x20       const rs = std.fmt.bufPrint(&rb, \"{{}}\", .{{r}}) catch \"?\";\n\
             \x20       emitRet(cid, rs);\n"
        ),
        ZigRetKind::Float => format!(
            "        const r = {call_expr};\n\
             \x20       var rb: [96]u8 = undefined;\n\
             \x20       const rs = if (std.math.isNan(r)) \"NAN\" else if (std.math.isInf(r)) \"INF\" else (std.fmt.bufPrint(&rb, \"{{d:.6}}\", .{{r}}) catch \"?\");\n\
             \x20       emitRet(cid, rs);\n"
        ),
        ZigRetKind::ByteSlice => format!(
            "        const r = {call_expr};\n\
             \x20       var h: u64 = 14695981039346656037;\n\
             \x20       for (r) |bb| {{ h ^= bb; h *%= 1099511628211; }}\n\
             \x20       var rb: [96]u8 = undefined;\n\
             \x20       const rs = std.fmt.bufPrint(&rb, \"bytes({{}},{{x}})\", .{{ r.len, h }}) catch \"bytes\";\n\
             \x20       emitRet(cid, rs);\n"
        ),
        ZigRetKind::Opaque => format!(
            "        _ = {call_expr};\n\
             \x20       emitRet(cid, \"ok\");\n"
        ),
        ZigRetKind::OptionalVoid | ZigRetKind::OptionalOpaque => format!(
            "        const r = {call_expr};\n\
             \x20       emitRet(cid, if (r == null) \"null\" else \"some\");\n"
        ),
        ZigRetKind::OptionalByteSlice => format!(
            "        const r = {call_expr};\n\
             \x20       if (r) |sl| {{\n\
             \x20           var h: u64 = 14695981039346656037;\n\
             \x20           for (sl) |bb| {{ h ^= bb; h *%= 1099511628211; }}\n\
             \x20           var rb: [96]u8 = undefined;\n\
             \x20           const rs = std.fmt.bufPrint(&rb, \"bytes({{}},{{x}})\", .{{ sl.len, h }}) catch \"bytes\";\n\
             \x20           emitRet(cid, rs);\n\
             \x20       }} else {{\n\
             \x20           emitRet(cid, \"null\");\n\
             \x20       }}\n"
        ),
        ZigRetKind::OptionalScalar => format!(
            "        const r = {call_expr};\n\
             \x20       var rb: [96]u8 = undefined;\n\
             \x20       const rs = if (r) |v| (std.fmt.bufPrint(&rb, \"{{}}\", .{{v}}) catch \"?\") else \"null\";\n\
             \x20       emitRet(cid, rs);\n"
        ),
        ZigRetKind::OptionalFloat => format!(
            "        const r = {call_expr};\n\
             \x20       var rb: [96]u8 = undefined;\n\
             \x20       const rs = if (r) |v| (if (std.math.isNan(v)) \"NAN\" else if (std.math.isInf(v)) \"INF\" else (std.fmt.bufPrint(&rb, \"{{d:.6}}\", .{{v}}) catch \"?\")) else \"null\";\n\
             \x20       emitRet(cid, rs);\n"
        ),
        ZigRetKind::ErrorUnionVoid | ZigRetKind::ErrorUnionOpaque => format!(
            "        if ({call_expr}) |_| {{\n\
             \x20           emitRet(cid, \"ok\");\n\
             \x20       }} else |err| {{\n\
             \x20           var rb: [96]u8 = undefined;\n\
             \x20           const rs = std.fmt.bufPrint(&rb, \"ERR({{s}})\", .{{@errorName(err)}}) catch \"ERR\";\n\
             \x20           emitRet(cid, rs);\n\
             \x20       }}\n"
        ),
        ZigRetKind::ErrorUnionByteSlice => format!(
            "        if ({call_expr}) |sl| {{\n\
             \x20           var h: u64 = 14695981039346656037;\n\
             \x20           for (sl) |bb| {{ h ^= bb; h *%= 1099511628211; }}\n\
             \x20           var rb: [96]u8 = undefined;\n\
             \x20           const rs = std.fmt.bufPrint(&rb, \"bytes({{}},{{x}})\", .{{ sl.len, h }}) catch \"bytes\";\n\
             \x20           emitRet(cid, rs);\n\
             \x20       }} else |err| {{\n\
             \x20           var rb: [96]u8 = undefined;\n\
             \x20           const rs = std.fmt.bufPrint(&rb, \"ERR({{s}})\", .{{@errorName(err)}}) catch \"ERR\";\n\
             \x20           emitRet(cid, rs);\n\
             \x20       }}\n"
        ),
        ZigRetKind::ErrorUnionScalar => format!(
            "        if ({call_expr}) |v| {{\n\
             \x20           var rb: [96]u8 = undefined;\n\
             \x20           const rs = std.fmt.bufPrint(&rb, \"{{}}\", .{{v}}) catch \"?\";\n\
             \x20           emitRet(cid, rs);\n\
             \x20       }} else |err| {{\n\
             \x20           var rb: [96]u8 = undefined;\n\
             \x20           const rs = std.fmt.bufPrint(&rb, \"ERR({{s}})\", .{{@errorName(err)}}) catch \"ERR\";\n\
             \x20           emitRet(cid, rs);\n\
             \x20       }}\n"
        ),
        ZigRetKind::ErrorUnionFloat => format!(
            "        if ({call_expr}) |v| {{\n\
             \x20           var rb: [96]u8 = undefined;\n\
             \x20           const rs = if (std.math.isNan(v)) \"NAN\" else if (std.math.isInf(v)) \"INF\" else (std.fmt.bufPrint(&rb, \"{{d:.6}}\", .{{v}}) catch \"?\");\n\
             \x20           emitRet(cid, rs);\n\
             \x20       }} else |err| {{\n\
             \x20           var rb: [96]u8 = undefined;\n\
             \x20           const rs = std.fmt.bufPrint(&rb, \"ERR({{s}})\", .{{@errorName(err)}}) catch \"ERR\";\n\
             \x20           emitRet(cid, rs);\n\
             \x20       }}\n"
        ),
    }
}

fn synthesize_zig_driver(
    mod_files: &[String],
    sigs: &[ZigFuncSig],
    dict: &LiteralDict,
) -> String {
    let mut code = String::new();
    code.push_str(&format!(
        "// Auto-synthesized by verso v{} (zero-test Zig differential probe)\n\
         const std = @import(\"std\");\n\
         extern \"c\" fn write(fd: c_int, buf: [*]const u8, count: usize) isize;\n\
         extern \"c\" fn getenv(name: [*:0]const u8) ?[*:0]const u8;\n\n",
        env!("CARGO_PKG_VERSION")
    ));
    for (idx, mf) in mod_files.iter().enumerate() {
        code.push_str(&format!("const mod_{idx} = @import(\"{mf}\");\n"));
    }
    code.push_str(
        "\nfn emitBytes(s: []const u8) void {\n\
         \x20   if (s.len > 0) _ = write(1, s.ptr, s.len);\n\
         }\n\
         fn emitCall(cid: usize, desc: []const u8) void {\n\
         \x20   var buf: [512]u8 = undefined;\n\
         \x20   const line = std.fmt.bufPrint(&buf, \"CALL {} {s}\\n\", .{ cid, desc }) catch return;\n\
         \x20   emitBytes(line);\n\
         }\n\
         fn emitRet(cid: usize, val: []const u8) void {\n\
         \x20   var buf: [512]u8 = undefined;\n\
         \x20   const line = std.fmt.bufPrint(&buf, \"RET {} {s}\\n\", .{ cid, val }) catch return;\n\
         \x20   emitBytes(line);\n\
         }\n\
         fn xorshift64(st: *u64) u64 {\n\
         \x20   var x = st.*;\n\
         \x20   x ^= x << 13;\n\
         \x20   x ^= x >> 7;\n\
         \x20   x ^= x << 17;\n\
         \x20   st.* = x;\n\
         \x20   return x;\n\
         }\n\n",
    );

    // Byte slice corpus (edge inputs + mined string literals)
    let mut byte_corpus: Vec<Vec<u8>> = vec![
        vec![],
        vec![0],
        vec![b'a'],
        b"0".to_vec(),
        b"-1".to_vec(),
        b"hello".to_vec(),
        b"   ".to_vec(),
        vec![0xff, 0x00, 0x7f, 0x80],
        vec![b'A'; 64],
    ];
    for s in dict.strings.iter().take(16) {
        if !byte_corpus.contains(s) {
            byte_corpus.push(s.clone());
        }
    }
    code.push_str("const BYTE_CORPUS = [_][]const u8{\n");
    for bs in &byte_corpus {
        code.push_str(&format!("    {},\n", zig_byte_slice_expr(bs)));
    }
    code.push_str("};\n\n");

    for (fn_idx, sig) in sigs.iter().enumerate() {
        let base_cid = fn_idx * 10000;
        let target_fn = format!("mod_{}.{}", sig.mod_idx, sig.name);
        code.push_str(&format!("fn run_fn_{fn_idx}() void {{\n"));
        code.push_str(&format!("    var cid: usize = {base_cid};\n"));

        let all_scalar = sig.params.iter().all(|p| is_zig_scalar(&p.ty));
        if all_scalar {
            let n = sig.params.len();
            let mut grids: Vec<Vec<String>> = sig
                .params
                .iter()
                .map(|p| zig_boundary_values(&p.ty, dict))
                .collect();
            // Keep Cartesian product bounded (~160 calls max per function)
            let cap_per = match n {
                1 => 32,
                2 => 12,
                3 => 5,
                _ => 3,
            };
            for g in &mut grids {
                g.truncate(cap_per);
            }
            for (pi, g) in grids.iter().enumerate() {
                let tn = zig_type_str(&sig.params[pi].ty);
                code.push_str(&format!("    const g_{pi} = [_]{tn}{{ {} }};\n", g.join(", ")));
            }
            // Emit nested loops for deterministic grid
            for pi in 0..n {
                let ind = "    ".repeat(pi + 1);
                code.push_str(&format!("{ind}for (g_{pi}) |a_{pi}| {{\n"));
            }
            let inner = "    ".repeat(n + 1);
            let fmt_slots = (0..n).map(|_| "{}").collect::<Vec<_>>().join(",");
            let arg_list = (0..n).map(|k| format!("a_{k}")).collect::<Vec<_>>().join(", ");
            code.push_str(&format!("{inner}cid += 1;\n"));
            code.push_str(&format!("{inner}var db: [256]u8 = undefined;\n"));
            code.push_str(&format!(
                "{inner}const ds = std.fmt.bufPrint(&db, \"{name}({fmt_slots})\", .{{ {arg_list} }}) catch \"{name}(?)\";\n",
                name = sig.name
            ));
            code.push_str(&format!("{inner}emitCall(cid, ds);\n"));
            let ret_blk = emit_zig_ret_print(&sig.ret, &format!("{target_fn}({arg_list})"));
            for line in ret_blk.lines() {
                code.push_str(&format!("{inner}{}\n", line.trim_start()));
            }
            for pi in (0..n).rev() {
                let ind = "    ".repeat(pi + 1);
                code.push_str(&format!("{ind}}}\n"));
            }

            // Deterministic PRNG mutation pass (128 extra combinations)
            if sig
                .params
                .iter()
                .all(|p| !matches!(p.ty, ZigType::F32 | ZigType::F64))
            {
                code.push_str(&format!(
                    "    var rng: u64 = 0x9e3779b97f4a7c15 ^ @as(u64, {fn_idx} + 1);\n\
                     \x20   var iter: usize = 0;\n\
                     \x20   while (iter < 128) : (iter += 1) {{\n\
                     \x20       cid = {base_cid} + 5000 + iter;\n"
                ));
                for (pi, p) in sig.params.iter().enumerate() {
                    let tn = zig_type_str(&p.ty);
                    let expr = match p.ty {
                        ZigType::Bool => "(xorshift64(&rng) & 1) != 0".to_string(),
                        ZigType::I8
                        | ZigType::I16
                        | ZigType::I32
                        | ZigType::I64
                        | ZigType::Isize => {
                            format!("@as({tn}, @bitCast(@as(u{}, @truncate(xorshift64(&rng)))))", match p.ty {
                                ZigType::I8 => "8",
                                ZigType::I16 => "16",
                                ZigType::I32 => "32",
                                ZigType::I64 => "64",
                                _ => "64",
                            })
                        }
                        ZigType::U8
                        | ZigType::U16
                        | ZigType::U32
                        | ZigType::U64
                        | ZigType::Usize => {
                            format!("@as({tn}, @truncate(xorshift64(&rng)))")
                        }
                        _ => unreachable!(),
                    };
                    if p.ty == ZigType::Isize {
                        code.push_str(&format!(
                            "        const m_{pi}: isize = @bitCast(@as(usize, @truncate(xorshift64(&rng))));\n"
                        ));
                    } else {
                        code.push_str(&format!("        const m_{pi}: {tn} = {expr};\n"));
                    }
                }
                let marg_list = (0..n).map(|k| format!("m_{k}")).collect::<Vec<_>>().join(", ");
                code.push_str(&format!(
                    "        var db: [256]u8 = undefined;\n\
                     \x20       const ds = std.fmt.bufPrint(&db, \"{name}({fmt_slots})\", .{{ {marg_list} }}) catch \"{name}(?)\";\n\
                     \x20       emitCall(cid, ds);\n",
                    name = sig.name
                ));
                let ret_blk = emit_zig_ret_print(&sig.ret, &format!("{target_fn}({marg_list})"));
                code.push_str(&ret_blk);
                code.push_str("    }\n");
            }
        } else {
            match sig.params.as_slice() {
                [a] if matches!(a.ty, ZigType::ByteSlice | ZigType::ByteMutSlice) => {
                    let is_mut = a.ty == ZigType::ByteMutSlice;
                    if is_mut {
                        code.push_str(&format!(
                            "    for (BYTE_CORPUS, 0..) |bs, bi| {{\n\
                             \x20       cid += 1;\n\
                             \x20       var mbuf: [64]u8 = undefined;\n\
                             \x20       const n = @min(bs.len, mbuf.len);\n\
                             \x20       @memcpy(mbuf[0..n], bs[0..n]);\n\
                             \x20       const arg_sl = mbuf[0..n];\n\
                             \x20       var db: [256]u8 = undefined;\n\
                             \x20       const ds = std.fmt.bufPrint(&db, \"{name}(slice#{{}},len={{}})\", .{{ bi, n }}) catch \"{name}(?)\";\n\
                             \x20       emitCall(cid, ds);\n",
                            name = sig.name
                        ));
                        code.push_str(&emit_zig_ret_print(&sig.ret, &format!("{target_fn}(arg_sl)")));
                    } else {
                        code.push_str(&format!(
                            "    for (BYTE_CORPUS, 0..) |bs, bi| {{\n\
                             \x20       cid += 1;\n\
                             \x20       var db: [256]u8 = undefined;\n\
                             \x20       const ds = std.fmt.bufPrint(&db, \"{name}(slice#{{}},len={{}})\", .{{ bi, bs.len }}) catch \"{name}(?)\";\n\
                             \x20       emitCall(cid, ds);\n",
                            name = sig.name
                        ));
                        code.push_str(&emit_zig_ret_print(&sig.ret, &format!("{target_fn}(bs)")));
                    }
                    code.push_str("    }\n");
                    // Deterministic PRNG byte-slice mutation pass (128 extra inputs)
                    code.push_str(&format!(
                        "    var rng: u64 = 0x9e3779b97f4a7c15 ^ @as(u64, {fn_idx} + 1);\n\
                         \x20   var iter: usize = 0;\n\
                         \x20   while (iter < 128) : (iter += 1) {{\n\
                         \x20       cid = {base_cid} + 5000 + iter;\n\
                         \x20       const base = BYTE_CORPUS[@as(usize, @truncate(xorshift64(&rng))) % BYTE_CORPUS.len];\n\
                         \x20       var mut_b: [64]u8 = undefined;\n\
                         \x20       var ml: usize = @min(base.len, 64);\n\
                         \x20       if (ml > 0) @memcpy(mut_b[0..ml], base[0..ml]);\n\
                         \x20       const op = xorshift64(&rng) % 4;\n\
                         \x20       if (op == 0 and ml > 0) {{\n\
                         \x20           mut_b[@as(usize, @truncate(xorshift64(&rng))) % ml] ^= @as(u8, 1) << @as(u3, @truncate(xorshift64(&rng)));\n\
                         \x20       }} else if (op == 1 and ml < 64) {{\n\
                         \x20           mut_b[ml] = @as(u8, @truncate(xorshift64(&rng)));\n\
                         \x20           ml += 1;\n\
                         \x20       }} else if (op == 2 and ml > 0) {{\n\
                         \x20           ml -= 1;\n\
                         \x20       }} else if (ml > 0) {{\n\
                         \x20           mut_b[@as(usize, @truncate(xorshift64(&rng))) % ml] = @as(u8, @truncate(xorshift64(&rng)));\n\
                         \x20       }}\n\
                         \x20       const msl = mut_b[0..ml];\n\
                         \x20       var db: [256]u8 = undefined;\n\
                         \x20       const ds = std.fmt.bufPrint(&db, \"{name}(mut#{{}},len={{}})\", .{{ iter, ml }}) catch \"{name}(?)\";\n\
                         \x20       emitCall(cid, ds);\n",
                        name = sig.name
                    ));
                    code.push_str(&emit_zig_ret_print(&sig.ret, &format!("{target_fn}(msl)")));
                    code.push_str("    }\n");
                }
                [a, b] if a.ty == ZigType::ByteSlice && b.ty == ZigType::ByteSlice => {
                    code.push_str(&format!(
                        "    for (BYTE_CORPUS, 0..) |b0, idx0| {{\n\
                         \x20       for (BYTE_CORPUS, 0..) |b1, idx1| {{\n\
                         \x20           cid += 1;\n\
                         \x20           var db: [256]u8 = undefined;\n\
                         \x20           const ds = std.fmt.bufPrint(&db, \"{name}(s#{{}},s#{{}})\", .{{ idx0, idx1 }}) catch \"{name}(?)\";\n\
                         \x20           emitCall(cid, ds);\n",
                        name = sig.name
                    ));
                    for line in emit_zig_ret_print(&sig.ret, &format!("{target_fn}(b0, b1)")).lines()
                    {
                        code.push_str(&format!("            {}\n", line.trim_start()));
                    }
                    code.push_str("        }\n    }\n");
                }
                [a, b]
                    if (a.ty == ZigType::ByteSlice && b.ty == ZigType::ByteMutSlice)
                        || (a.ty == ZigType::ByteMutSlice && b.ty == ZigType::ByteSlice) =>
                {
                    let src_first = a.ty == ZigType::ByteSlice;
                    let dlen_arr = if sig.ret.is_fallible() {
                        "&[_]usize{ 0, 1, 4, 16, 64, 256 }"
                    } else {
                        "&[_]usize{ 512 }"
                    };
                    let call_expr = if src_first {
                        format!("{target_fn}(bs, dst_sl)")
                    } else {
                        format!("{target_fn}(dst_sl, bs)")
                    };
                    code.push_str(&format!(
                        "    const dlen_grid = {dlen_arr};\n\
                         \x20   for (BYTE_CORPUS, 0..) |bs, bi| {{\n\
                         \x20       for (dlen_grid) |dlen| {{\n\
                         \x20           cid += 1;\n\
                         \x20           var dst_buf: [512]u8 = @splat(0);\n\
                         \x20           const dst_sl = dst_buf[0..dlen];\n\
                         \x20           var db: [256]u8 = undefined;\n\
                         \x20           const ds = std.fmt.bufPrint(&db, \"{name}(s#{{}},dst={{}})\", .{{ bi, dlen }}) catch \"{name}(?)\";\n\
                         \x20           emitCall(cid, ds);\n",
                        name = sig.name
                    ));
                    for line in emit_zig_ret_print(&sig.ret, &call_expr).lines() {
                        code.push_str(&format!("            {}\n", line.trim_start()));
                    }
                    code.push_str("        }\n    }\n");
                }
                [a, b]
                    if is_zig_scalar(&a.ty)
                        && matches!(b.ty, ZigType::ByteSlice | ZigType::ByteMutSlice) =>
                {
                    let is_mut = b.ty == ZigType::ByteMutSlice;
                    let mut sg = zig_boundary_values(&a.ty, dict);
                    sg.truncate(8);
                    let tn = zig_type_str(&a.ty);
                    code.push_str(&format!("    const sg = [_]{tn}{{ {} }};\n", sg.join(", ")));
                    if is_mut {
                        code.push_str(&format!(
                            "    for (sg) |sv| {{\n\
                             \x20       for (BYTE_CORPUS, 0..) |bs, bi| {{\n\
                             \x20           cid += 1;\n\
                             \x20           var mbuf: [64]u8 = undefined;\n\
                             \x20           const n = @min(bs.len, mbuf.len);\n\
                             \x20           @memcpy(mbuf[0..n], bs[0..n]);\n\
                             \x20           const arg_sl = mbuf[0..n];\n\
                             \x20           var db: [256]u8 = undefined;\n\
                             \x20           const ds = std.fmt.bufPrint(&db, \"{name}({{}},s#{{}})\", .{{ sv, bi }}) catch \"{name}(?)\";\n\
                             \x20           emitCall(cid, ds);\n",
                            name = sig.name
                        ));
                        for line in
                            emit_zig_ret_print(&sig.ret, &format!("{target_fn}(sv, arg_sl)")).lines()
                        {
                            code.push_str(&format!("            {}\n", line.trim_start()));
                        }
                    } else {
                        code.push_str(&format!(
                            "    for (sg) |sv| {{\n\
                             \x20       for (BYTE_CORPUS, 0..) |bs, bi| {{\n\
                             \x20           cid += 1;\n\
                             \x20           var db: [256]u8 = undefined;\n\
                             \x20           const ds = std.fmt.bufPrint(&db, \"{name}({{}},s#{{}})\", .{{ sv, bi }}) catch \"{name}(?)\";\n\
                             \x20           emitCall(cid, ds);\n",
                            name = sig.name
                        ));
                        for line in
                            emit_zig_ret_print(&sig.ret, &format!("{target_fn}(sv, bs)")).lines()
                        {
                            code.push_str(&format!("            {}\n", line.trim_start()));
                        }
                    }
                    code.push_str("        }\n    }\n");
                }
                [a, b]
                    if matches!(a.ty, ZigType::ByteSlice | ZigType::ByteMutSlice)
                        && is_zig_scalar(&b.ty) =>
                {
                    let is_mut = a.ty == ZigType::ByteMutSlice;
                    let mut sg = zig_boundary_values(&b.ty, dict);
                    sg.truncate(8);
                    let tn = zig_type_str(&b.ty);
                    code.push_str(&format!("    const sg = [_]{tn}{{ {} }};\n", sg.join(", ")));
                    if is_mut {
                        code.push_str(&format!(
                            "    for (BYTE_CORPUS, 0..) |bs, bi| {{\n\
                             \x20       for (sg) |sv| {{\n\
                             \x20           cid += 1;\n\
                             \x20           var mbuf: [64]u8 = undefined;\n\
                             \x20           const n = @min(bs.len, mbuf.len);\n\
                             \x20           @memcpy(mbuf[0..n], bs[0..n]);\n\
                             \x20           const arg_sl = mbuf[0..n];\n\
                             \x20           var db: [256]u8 = undefined;\n\
                             \x20           const ds = std.fmt.bufPrint(&db, \"{name}(s#{{}},{{}})\", .{{ bi, sv }}) catch \"{name}(?)\";\n\
                             \x20           emitCall(cid, ds);\n",
                            name = sig.name
                        ));
                        for line in
                            emit_zig_ret_print(&sig.ret, &format!("{target_fn}(arg_sl, sv)")).lines()
                        {
                            code.push_str(&format!("            {}\n", line.trim_start()));
                        }
                    } else {
                        code.push_str(&format!(
                            "    for (BYTE_CORPUS, 0..) |bs, bi| {{\n\
                             \x20       for (sg) |sv| {{\n\
                             \x20           cid += 1;\n\
                             \x20           var db: [256]u8 = undefined;\n\
                             \x20           const ds = std.fmt.bufPrint(&db, \"{name}(s#{{}},{{}})\", .{{ bi, sv }}) catch \"{name}(?)\";\n\
                             \x20           emitCall(cid, ds);\n",
                            name = sig.name
                        ));
                        for line in
                            emit_zig_ret_print(&sig.ret, &format!("{target_fn}(bs, sv)")).lines()
                        {
                            code.push_str(&format!("            {}\n", line.trim_start()));
                        }
                    }
                    code.push_str("        }\n    }\n");
                }
                [a] if a.ty == ZigType::F32Slice || a.ty == ZigType::F32MutSlice => {
                    code.push_str(
                        "    const f_cases = [_][]const f32{\n\
                         \x20       &[_]f32{},\n\
                         \x20       &[_]f32{ 0.0 },\n\
                         \x20       &[_]f32{ 1.0, -1.0, 2.0, -2.0 },\n\
                         \x20       &[_]f32{ 1e20, -1e20, 1e20, 1e-20 },\n\
                         \x20   };\n\
                         \x20   for (f_cases, 0..) |fc, fi| {\n\
                         \x20       cid += 1;\n\
                         \x20       var mut_buf: [16]f32 = undefined;\n\
                         \x20       for (fc, 0..) |x, k| mut_buf[k] = x;\n\
                         \x20       const sl = mut_buf[0..fc.len];\n",
                    );
                    code.push_str(&format!(
                        "        var db: [256]u8 = undefined;\n\
                         \x20       const ds = std.fmt.bufPrint(&db, \"{name}(f32#{{}},len={{}})\", .{{ fi, fc.len }}) catch \"{name}(?)\";\n\
                         \x20       emitCall(cid, ds);\n",
                        name = sig.name
                    ));
                    let arg = if a.ty == ZigType::F32MutSlice { "sl" } else { "fc" };
                    code.push_str(&emit_zig_ret_print(&sig.ret, &format!("{target_fn}({arg})")));
                    code.push_str("    }\n");
                }
                [a, b]
                    if matches!(a.ty, ZigType::F32Slice | ZigType::F32MutSlice)
                        && matches!(b.ty, ZigType::F32Slice | ZigType::F32MutSlice) =>
                {
                    code.push_str(
                        "    const f_cases = [_][]const f32{\n\
                         \x20       &[_]f32{},\n\
                         \x20       &[_]f32{ 0.0 },\n\
                         \x20       &[_]f32{ 1.0, -1.0, 2.0, -2.0 },\n\
                         \x20       &[_]f32{ 1e20, -1e20, 1e20, 1e-20 },\n\
                         \x20   };\n\
                         \x20   for (f_cases, 0..) |f0, idx0| {\n\
                         \x20       for (f_cases, 0..) |f1, idx1| {\n\
                         \x20           cid += 1;\n\
                         \x20           var m0: [16]f32 = undefined;\n\
                         \x20           var m1: [16]f32 = undefined;\n\
                         \x20           for (f0, 0..) |x, k| m0[k] = x;\n\
                         \x20           for (f1, 0..) |x, k| m1[k] = x;\n\
                         \x20           const s0 = m0[0..f0.len];\n\
                         \x20           const s1 = m1[0..f1.len];\n",
                    );
                    code.push_str(&format!(
                        "            var db: [256]u8 = undefined;\n\
                         \x20           const ds = std.fmt.bufPrint(&db, \"{name}(f32#{{}},f32#{{}})\", .{{ idx0, idx1 }}) catch \"{name}(?)\";\n\
                         \x20           emitCall(cid, ds);\n",
                        name = sig.name
                    ));
                    let a0 = if a.ty == ZigType::F32MutSlice { "s0" } else { "f0" };
                    let a1 = if b.ty == ZigType::F32MutSlice { "s1" } else { "f1" };
                    for line in
                        emit_zig_ret_print(&sig.ret, &format!("{target_fn}({a0}, {a1})")).lines()
                    {
                        code.push_str(&format!("            {}\n", line.trim_start()));
                    }
                    code.push_str("        }\n    }\n");
                }
                _ => {}
            }
        }
        code.push_str("}\n\n");
    }

    code.push_str(
        "pub fn main() void {\n\
         \x20   var fn_idx: usize = 999999;\n\
         \x20   if (getenv(\"VERSO_FN_IDX\")) |p| {\n\
         \x20       fn_idx = std.fmt.parseInt(usize, std.mem.span(p), 10) catch 999999;\n\
         \x20   }\n\
         \x20   switch (fn_idx) {\n",
    );
    for fn_idx in 0..sigs.len() {
        code.push_str(&format!("        {fn_idx} => run_fn_{fn_idx}(),\n"));
    }
    code.push_str(
        "        else => {},\n\
         \x20   }\n\
         }\n",
    );
    code
}

fn find_zig_package_root(zig_files: &[PathBuf]) -> Option<(PathBuf, bool)> {
    let first = zig_files.first()?;
    let canon = fs::canonicalize(first).unwrap_or_else(|_| first.clone());
    let mut walk = canon.parent();
    for _ in 0..5 {
        if let Some(d) = walk {
            if d.join("build.zig").is_file() {
                return Some((d.to_path_buf(), true));
            }
            walk = d.parent();
        }
    }
    let parent = canon.parent()?;
    Some((parent.to_path_buf(), false))
}

/// Run zero-test Zig differential (`ReleaseSafe` vs `ReleaseFast`) probe inside the OS deny-default sandbox.
pub fn run_zig_probe(
    zig_files: &[PathBuf],
    only_funcs: Option<&BTreeSet<String>>,
) -> Result<ProbeReport, String> {
    let mut sigs = Vec::new();
    let mut seen = BTreeSet::new();
    for (mod_idx, zf) in zig_files.iter().enumerate() {
        let src = fs::read_to_string(zf)
            .map_err(|e| format!("failed to read {}: {e}", zf.display()))?;
        for sig in parse_zig_functions(&src, mod_idx) {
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
        return Err("no probeable `pub fn` functions found in target Zig files".into());
    }

    let canary = verify_canary();
    if !canary.enforced {
        return Err(format!("OS sandbox canary failed: {}", canary.detail));
    }

    let dict = mine_zig_files(zig_files);
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let seq = ZIG_PROBE_SEQ.fetch_add(1, Ordering::Relaxed);
    let td = std::env::temp_dir().join(format!(
        "verso-probe-zig-{}-{nonce}-{seq}",
        std::process::id()
    ));
    fs::create_dir_all(&td).map_err(|e| e.to_string())?;

    let res = (|| -> Result<ProbeReport, String> {
        // Stage target .zig files preserving package-relative layout so relative `@import("../foo.zig")`
        // resolves cleanly inside the module root.
        fn copy_zig_tree(src: &std::path::Path, dst: &std::path::Path, depth: usize, max_depth: usize) {
            if depth > max_depth {
                return;
            }
            let Ok(rd) = fs::read_dir(src) else { return };
            for ent in rd.flatten() {
                let p = ent.path();
                let Some(fname) = p.file_name().and_then(|n| n.to_str()) else {
                    continue;
                };
                if fname.starts_with('.')
                    || matches!(fname, "zig-out" | "zig-cache" | "target" | "node_modules")
                {
                    continue;
                }
                if p.is_dir() && depth < max_depth {
                    let sub_dst = dst.join(fname);
                    let _ = fs::create_dir_all(&sub_dst);
                    copy_zig_tree(&p, &sub_dst, depth + 1, max_depth);
                } else if p.is_file() && p.extension().and_then(|e| e.to_str()) == Some("zig") {
                    let target = dst.join(fname);
                    if !target.exists() {
                        let _ = fs::copy(&p, &target);
                    }
                }
            }
        }
        let mut mod_names = Vec::new();
        let pkg_info = find_zig_package_root(zig_files);
        let pkg_dst = td.join("pkg");
        if let Some((ref root, has_build_zig)) = pkg_info {
            let _ = fs::create_dir_all(&pkg_dst);
            copy_zig_tree(root, &pkg_dst, 0, if has_build_zig { 5 } else { 0 });
        }
        for (idx, zf) in zig_files.iter().enumerate() {
            let canon_zf = fs::canonicalize(zf).unwrap_or_else(|_| zf.clone());
            if let Some((ref root, _)) = pkg_info {
                if let Ok(rel) = canon_zf.strip_prefix(root) {
                    let staged_rel = PathBuf::from("pkg").join(rel);
                    let staged_abs = td.join(&staged_rel);
                    if !staged_abs.exists() {
                        if let Some(p) = staged_abs.parent() {
                            let _ = fs::create_dir_all(p);
                        }
                        fs::copy(&canon_zf, &staged_abs)
                            .map_err(|e| format!("failed to stage {}: {e}", zf.display()))?;
                    }
                    mod_names.push(staged_rel.to_string_lossy().replace('\\', "/"));
                    continue;
                }
            }
            let staged_name = format!("verso_target_{idx}.zig");
            fs::copy(&canon_zf, td.join(&staged_name))
                .map_err(|e| format!("failed to stage {}: {e}", zf.display()))?;
            mod_names.push(staged_name);
        }

        let drv_path = td.join("verso_zig_driver.zig");
        let drv_code = synthesize_zig_driver(&mod_names, &sigs, &dict);
        fs::write(&drv_path, &drv_code).map_err(|e| e.to_string())?;

        let profiles = [
            ("zig_ReleaseSafe", "-OReleaseSafe"),
            ("zig_ReleaseFast", "-OReleaseFast"),
        ];

        // Compile & execute ReleaseSafe and ReleaseFast in parallel inside the OS workspace sandbox
        // with isolated per-profile cache dirs (blocks comptime `@embedFile` host reads and eliminates
        // shared `/tmp` cache races).
        let td_ref = &td;
        let drv_ref = &drv_path;
        let sigs_ref = &sigs;

        type ZigProfOut = (
            ProbeProfileRun,
            Vec<ProbeFinding>,
            BTreeMap<String, (String, String)>,
        );
        let par_out: Vec<Result<ZigProfOut, String>> = std::thread::scope(|s| {
            let handles: Vec<_> = profiles
                .into_iter()
                .map(|(pname, opt_flag)| {
                    s.spawn(move || -> Result<ZigProfOut, String> {
                        let mut local_findings = Vec::new();
                        let mut local_traps: BTreeMap<String, (String, String)> = BTreeMap::new();
                        let bin_path = td_ref.join(format!("probe_{pname}"));
                        let prof_cache = td_ref.join(format!("cache_{pname}"));
                        let prof_tmp = td_ref.join(format!("tmp_{pname}"));
                        let _ = fs::create_dir_all(&prof_cache);
                        let _ = fs::create_dir_all(&prof_tmp);
                        let bcmd = vec![
                            "zig".into(),
                            "build-exe".into(),
                            opt_flag.into(),
                            "-fsingle-threaded".into(),
                            "-fstrip".into(),
                            "-lc".into(),
                            "--cache-dir".into(),
                            prof_cache.to_string_lossy().into_owned(),
                            drv_ref.to_string_lossy().into_owned(),
                            format!("-femit-bin={}", bin_path.display()),
                        ];
                        let mut build_env = BTreeMap::new();
                        build_env.insert(
                            "ZIG_GLOBAL_CACHE_DIR".into(),
                            prof_cache.to_string_lossy().into_owned(),
                        );
                        build_env.insert(
                            "ZIG_LOCAL_CACHE_DIR".into(),
                            prof_cache.to_string_lossy().into_owned(),
                        );
                        let bres = run_workspace_sandboxed(
                            &bcmd,
                            td_ref,
                            &[td_ref.to_path_buf(), prof_cache, prof_tmp],
                            &[],
                            &[],
                            &build_env,
                            false,
                            45,
                        )?;
                        if bres.exit_code != 0 {
                            let err = trim_tail(&bres.stderr, 400);
                            local_findings.push(ProbeFinding {
                                function: "<build>".into(),
                                kind: "BUILD_FAILED".into(),
                                input: pname.into(),
                                detail: err.clone(),
                            });
                            return Ok((
                                ProbeProfileRun {
                                    name: pname.into(),
                                    build_exit: bres.exit_code,
                                    run_exit: -1,
                                    timed_out: bres.timed_out,
                                    duration_ms: bres.duration_ms,
                                    calls_completed: 0,
                                    stderr_tail: err,
                                    results: BTreeMap::new(),
                                },
                                local_findings,
                                local_traps,
                            ));
                        }

                        let mut merged_results = BTreeMap::new();
                        let mut worst_exit = 0i32;
                        let mut any_timeout = false;
                        let mut total_ms = bres.duration_ms;
                        let mut last_err = String::new();

                        for (fn_idx, sig) in sigs_ref.iter().enumerate() {
                            let mut env = BTreeMap::new();
                            env.insert("VERSO_FN_IDX".into(), fn_idx.to_string());
                            let rcmd = vec![bin_path.to_string_lossy().into_owned()];
                            let rres = run_command(&rcmd, td_ref, &env, true, &[], 15)?;
                            total_ms += rres.duration_ms;
                            let parsed = parse_probe_stream(&rres.stdout);

                            for (inp, val) in parsed.completed.values() {
                                if (val == "NAN" || val == "INF")
                                    && !inp.contains("nan")
                                    && !inp.contains("inf")
                                {
                                    let already = local_findings.iter().any(|f| {
                                        f.function == sig.name && f.kind == "NON_FINITE_FLOAT"
                                    });
                                    if !already {
                                        local_findings.push(ProbeFinding {
                                            function: sig.name.clone(),
                                            kind: "NON_FINITE_FLOAT".into(),
                                            input: inp.clone(),
                                            detail: format!(
                                                "{pname} produced {val} on finite input"
                                            ),
                                        });
                                    }
                                }
                            }
                            merged_results.extend(parsed.completed);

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
                                let detail = if diag.is_empty() {
                                    format!("{pname} exited with code {}", rres.exit_code)
                                } else {
                                    diag
                                };
                                if pname == "zig_ReleaseSafe" {
                                    local_traps.insert(
                                        sig.name.clone(),
                                        (inp.clone(), detail.clone()),
                                    );
                                }
                                let kind = if rres.timed_out {
                                    "TIMEOUT"
                                } else if is_san || pname == "zig_ReleaseSafe" {
                                    "SANITIZER_TRAP"
                                } else {
                                    "RUNTIME_CRASH"
                                };
                                local_findings.push(ProbeFinding {
                                    function: sig.name.clone(),
                                    kind: kind.into(),
                                    input: inp,
                                    detail,
                                });
                            }
                        }

                        Ok((
                            ProbeProfileRun {
                                name: pname.into(),
                                build_exit: 0,
                                run_exit: worst_exit,
                                timed_out: any_timeout,
                                duration_ms: total_ms,
                                calls_completed: merged_results.len(),
                                stderr_tail: last_err,
                                results: merged_results,
                            },
                            local_findings,
                            local_traps,
                        ))
                    })
                })
                .collect();
            handles
                .into_iter()
                .map(|h| {
                    h.join()
                        .unwrap_or_else(|_| Err("Zig probe worker thread panicked".into()))
                })
                .collect()
        });

        let mut runs = Vec::new();
        let mut findings = Vec::new();
        let mut safe_traps: BTreeMap<String, (String, String)> = BTreeMap::new();
        for item in par_out {
            let (prof_run, prof_findings, prof_traps) = item?;
            runs.push(prof_run);
            findings.extend(prof_findings);
            safe_traps.extend(prof_traps);
        }

        // Differential comparison: zig_ReleaseSafe vs zig_ReleaseFast!
        if let (Some(safe), Some(fast)) = (
            runs.iter().find(|r| r.name == "zig_ReleaseSafe"),
            runs.iter().find(|r| r.name == "zig_ReleaseFast"),
        ) {
            let mut reported_div = BTreeSet::new();
            for (&cid, (inp, v_safe)) in &safe.results {
                if let Some((_, v_fast)) = fast.results.get(&cid) {
                    if v_safe != v_fast {
                        let fname = inp.split('(').next().unwrap_or("<fn>").to_string();
                        if reported_div.insert(fname.clone()) {
                            findings.push(ProbeFinding {
                                function: fname,
                                kind: "COMPILER_DIVERGENCE".into(),
                                input: inp.clone(),
                                detail: format!(
                                    "zig_ReleaseSafe returned {v_safe}, but zig_ReleaseFast returned {v_fast} on identical input"
                                ),
                            });
                        }
                    }
                }
            }
            // Classic Zig safety-elided UB: ReleaseSafe trapped on input X, but ReleaseFast silently returned a value!
            for (fname, (trap_inp, trap_detail)) in &safe_traps {
                if let Some((_, v_fast)) = fast
                    .results
                    .values()
                    .find(|(fi, _)| fi == trap_inp)
                {
                    if reported_div.insert(fname.clone()) {
                        findings.push(ProbeFinding {
                            function: fname.clone(),
                            kind: "COMPILER_DIVERGENCE".into(),
                            input: trap_inp.clone(),
                            detail: format!(
                                "zig_ReleaseSafe trapped ({trap_detail}), but zig_ReleaseFast silently returned {v_fast}"
                            ),
                        });
                    }
                }
            }
        }

        let total_inputs = runs.iter().map(|r| r.calls_completed).max().unwrap_or(0);
        let passed = findings.is_empty();
        let func_names: Vec<String> = sigs.iter().map(|s| s.name.clone()).collect();
        let digest_in = format!("zig:{:?}:{}:{}", func_names, total_inputs, findings.len());
        Ok(ProbeReport {
            kind: "zig".into(),
            canary_ok: canary.enforced,
            functions: func_names,
            total_inputs,
            passed,
            findings,
            profiles: runs,
            coverage: Some(CoverageStats {
                edges_hit: 0,
                edges_total: 0,
                evo_iters: sigs.len() * 128,
                corpus_size: dict.ints.len() + dict.strings.len(),
            }),
            repro_c: None,
            repro_verified: false,
            repro_calls: 0,
            repro_orig_trace: 0,
            report_sha256: hash_bytes(digest_in.as_bytes()),
        })
    })();

    let _ = fs::remove_dir_all(&td);
    res
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn zig_parser_handles_string_braces_and_mut_byte_slices() {
        let src = r#"
pub fn has_brace(s: []const u8) bool {
    const lit = "{";
    const ch = '{';
    const multi =
        \\ { unbalanced multiline
    ;
    _ = lit; _ = ch; _ = multi;
    return s.len > 0;
}

pub fn zero_in_place(buf: []u8) usize {
    for (buf) |*b| b.* = 0;
    return buf.len;
}
"#;
        let sigs = parse_zig_functions(src, 0);
        let names: Vec<&str> = sigs.iter().map(|s| s.name.as_str()).collect();
        assert_eq!(names, vec!["has_brace", "zero_in_place"]);
        assert_eq!(sigs[1].params[0].ty, ZigType::ByteMutSlice);
    }

    #[test]
    fn zig_parser_handles_inline_opaque_slice_returns_and_src_dst_pairs() {
        let src = r#"
pub const Tok = struct { len: usize };
pub inline fn trim_bytes(s: []const u8) []const u8 {
    return s;
}
pub fn parse_tok(s: []const u8) ?Tok {
    if (s.len == 0) return null;
    return .{ .len = s.len };
}
pub fn copy_into(src: []const u8, dst: []u8) ![]const u8 {
    if (dst.len < src.len) return error.NoSpaceLeft;
    @memcpy(dst[0..src.len], src);
    return dst[0..src.len];
}
pub fn rune_len(s: []const u8) error{InvalidUtf8}!usize {
    return s.len;
}
"#;
        let sigs = parse_zig_functions(src, 0);
        let names: Vec<&str> = sigs.iter().map(|s| s.name.as_str()).collect();
        assert_eq!(names, vec!["trim_bytes", "parse_tok", "copy_into", "rune_len"]);
        assert_eq!(sigs[0].ret, ZigRetKind::ByteSlice);
        assert_eq!(sigs[1].ret, ZigRetKind::OptionalOpaque);
        assert_eq!(sigs[2].ret, ZigRetKind::ErrorUnionByteSlice);
        assert_eq!(sigs[2].params[0].ty, ZigType::ByteSlice);
        assert_eq!(sigs[2].params[1].ty, ZigType::ByteMutSlice);
        assert_eq!(sigs[3].ret, ZigRetKind::ErrorUnionScalar);
    }
}
