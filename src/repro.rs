//! Standalone minimal C/C++ reproducer synthesizer & stateful `ddmin` sequence minimizer (`repro.rs`).
//!
//! Converts any `verso probe` finding into a self-contained compiling C/C++ regression test.
//! If the single crashing call does not reproduce on its own (stateful global/static bug!),
//! runs automated delta-minimization (`ddmin`) over the Stage A `CALL` trace inside the OS
//! deny-default sandbox to shrink hundreds of calls down to the minimal triggering sequence.

use crate::probe::{
    c_type_str, collect_c_read_dirs, compile_c_sandboxed, emit_handle_graph_repro, CFuncSig,
    CType, HandleGraph, HgStep, ProbeFinding,
};
use crate::sandbox::run_command;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

#[derive(Debug, Clone)]
pub struct ReproResult {
    pub code: String,
    pub verified: bool,
    pub call_count: usize,
    pub original_trace_len: usize,
}

fn decode_hex_bytes(hex: &str) -> Option<Vec<u8>> {
    let h = hex.strip_prefix("hex:").unwrap_or(hex);
    if !h.len().is_multiple_of(2) {
        return None;
    }
    let mut out = Vec::with_capacity(h.len() / 2);
    let b = h.as_bytes();
    let mut i = 0;
    while i < b.len() {
        let s = std::str::from_utf8(&b[i..i + 2]).ok()?;
        out.push(u8::from_str_radix(s, 16).ok()?);
        i += 2;
    }
    Some(out)
}

fn named_buf_bytes(tag: &str) -> Option<(Vec<u8>, bool)> {
    match tag {
        "empty" => Some((vec![], false)),
        "ascii_A" => Some((vec![b'A'], false)),
        "zero_1" => Some((vec![0x00], false)),
        "high_1" => Some((vec![0x7F], false)),
        "cont_1" => Some((vec![0x80], false)),
        "ff_1" => Some((vec![0xFF], false)),
        "varint_300" => Some((vec![0xAC, 0x02], false)),
        "utf8_overlong_slash" => Some((vec![0xC0, 0xAF], false)),
        "utf8_valid_2" => Some((vec![0xC3, 0xA9], false)),
        "utf8_surrogate" => Some((vec![0xED, 0xA0, 0x80], false)),
        "utf8_valid_4" => Some((vec![0xF4, 0x8F, 0xBF, 0xBF], false)),
        "utf8_above_max" => Some((vec![0xF4, 0x90, 0x80, 0x80], false)),
        "varint_max32" => Some((vec![0xFF, 0xFF, 0xFF, 0xFF, 0x0F], false)),
        "varint_ov10" => Some((vec![0x80, 0x80, 0x80, 0x80, 0x10], false)),
        "varint_ov20" => Some((vec![0x80, 0x80, 0x80, 0x80, 0x20], false)),
        "varint_long10" => Some((
            vec![0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x01],
            false,
        )),
        "twin_a" => Some((vec![1, 2, 3, 4], false)),
        "twin_b" => Some((vec![0, 3, 3, 4], false)),
        "null_len0" | "null_len4" | "NULL" => Some((vec![], true)),
        other => decode_hex_bytes(other).map(|v| (v, false)),
    }
}

fn c_byte_init(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        "0x00".to_string()
    } else {
        bytes
            .iter()
            .map(|x| format!("0x{x:02x}"))
            .collect::<Vec<_>>()
            .join(", ")
    }
}

/// Emit a self-contained `{ ... }` C statement block reproducing a single recorded `CALL` entry.
fn emit_single_call_block(sig: &CFuncSig, call_str: &str) -> Option<String> {
    let open = call_str.find('(')?;
    let close = call_str.rfind(')')?;
    let raw_args = &call_str[open + 1..close];

    let is_cstr_1 = (sig.params.len() == 1
        || (sig.params.len() == 2
            && matches!(
                sig.params[1].ty,
                CType::IntOutPtr | CType::I32OutPtr | CType::SizeOutPtr
            )))
        && matches!(sig.params[0].ty, CType::ConstCharPtr | CType::CharMutPtr);
    let is_dual_cstr = (sig.params.len() == 2 || sig.params.len() == 3)
        && sig.params[0].ty == CType::ConstCharPtr
        && sig.params[1].ty == CType::ConstCharPtr;
    let is_dual_buf_two_lens = sig.params.len() == 4
        && matches!(
            sig.params[0].ty,
            CType::ConstU8Ptr | CType::ConstCharPtr | CType::ConstVoidPtr
        )
        && matches!(
            sig.params[1].ty,
            CType::SizeT | CType::Int | CType::I64 | CType::U32 | CType::UInt
        )
        && matches!(
            sig.params[2].ty,
            CType::ConstU8Ptr | CType::ConstCharPtr | CType::ConstVoidPtr
        )
        && matches!(
            sig.params[3].ty,
            CType::SizeT | CType::Int | CType::I64 | CType::U32 | CType::UInt
        );
    let is_dst_cap_src_len = (sig.params.len() == 3 || sig.params.len() == 4)
        && matches!(
            sig.params[0].ty,
            CType::U8MutPtr | CType::CharMutPtr | CType::VoidMutPtr
        )
        && matches!(
            sig.params[1].ty,
            CType::SizeT | CType::Int | CType::I64 | CType::U32 | CType::UInt
        )
        && matches!(
            sig.params[2].ty,
            CType::ConstU8Ptr | CType::ConstCharPtr | CType::ConstVoidPtr
        );
    let is_src_dst_cap = sig.params.len() == 4
        && matches!(
            sig.params[0].ty,
            CType::ConstU8Ptr | CType::ConstCharPtr | CType::ConstVoidPtr
        )
        && matches!(
            sig.params[2].ty,
            CType::U8MutPtr | CType::CharMutPtr | CType::VoidMutPtr
        );
    let is_buf_len_sc = sig.params.len() == 3
        && matches!(
            sig.params[0].ty,
            CType::ConstU8Ptr | CType::ConstCharPtr | CType::ConstVoidPtr
        )
        && matches!(
            sig.params[1].ty,
            CType::SizeT | CType::Int | CType::I64 | CType::U32 | CType::UInt
        )
        && !matches!(
            sig.params[2].ty,
            CType::U32OutPtr
                | CType::I32OutPtr
                | CType::IntOutPtr
                | CType::SizeOutPtr
                | CType::ConstU8Ptr
                | CType::ConstCharPtr
                | CType::ConstVoidPtr
                | CType::U8MutPtr
                | CType::CharMutPtr
                | CType::VoidMutPtr
                | CType::HandlePtr { .. }
                | CType::ConstHandlePtr { .. }
        );
    let is_dual_buf = sig.params.len() == 3
        && matches!(
            sig.params[0].ty,
            CType::ConstU8Ptr | CType::ConstCharPtr | CType::ConstVoidPtr
        )
        && matches!(
            sig.params[1].ty,
            CType::ConstU8Ptr | CType::ConstCharPtr | CType::ConstVoidPtr
        );
    let is_buf_len = (sig.params.len() == 2 || sig.params.len() == 3)
        && matches!(
            sig.params[0].ty,
            CType::ConstU8Ptr
                | CType::ConstCharPtr
                | CType::ConstVoidPtr
                | CType::U8MutPtr
                | CType::CharMutPtr
                | CType::VoidMutPtr
        )
        && matches!(
            sig.params[1].ty,
            CType::SizeT | CType::Int | CType::I64 | CType::U32 | CType::UInt
        );
    let is_pure_scalar = sig.params.iter().all(|p| {
        !matches!(
            p.ty,
            CType::ConstU8Ptr
                | CType::ConstCharPtr
                | CType::ConstVoidPtr
                | CType::U8MutPtr
                | CType::CharMutPtr
                | CType::VoidMutPtr
                | CType::U32OutPtr
                | CType::I32OutPtr
                | CType::IntOutPtr
                | CType::SizeOutPtr
                | CType::Void
                | CType::OpaquePtr
                | CType::HandlePtr { .. }
                | CType::ConstHandlePtr { .. }
        )
    });

    let mut out = String::from("    {\n");
    if is_cstr_1 {
        let first_arg = raw_args.split(',').next().unwrap_or(raw_args).trim();
        let out_setup = if sig.params.len() == 2 {
            match sig.params[1].ty {
                CType::I32OutPtr => "int32_t outv = 0;\n        ",
                CType::SizeOutPtr => "size_t outv = 0;\n        ",
                _ => "int outv = 0;\n        ",
            }
        } else {
            ""
        };
        let out_arg = if sig.params.len() == 2 { ", &outv" } else { "" };
        if first_arg == "NULL" {
            out.push_str(&format!(
                "        {out_setup}(void){}(NULL{out_arg});\n",
                sig.name
            ));
        } else {
            let (bytes, is_null) = named_buf_bytes(first_arg)?;
            if is_null {
                out.push_str(&format!(
                    "        {out_setup}(void){}(NULL{out_arg});\n",
                    sig.name
                ));
            } else {
                out.push_str(&format!(
                    "        static const uint8_t raw[] = {{{}}};\n\
                             \x20       size_t n = {};\n\
                             \x20       char *s = (char *)malloc(n + 1);\n\
                             \x20       if (n) memcpy(s, raw, n);\n\
                             \x20       s[n] = '\\0';\n\
                             \x20       {out_setup}(void){}(s{out_arg});\n\
                             \x20       free(s);\n",
                    c_byte_init(&bytes),
                    bytes.len(),
                    sig.name
                ));
            }
        }
    } else if is_dual_cstr {
        let parts: Vec<&str> = raw_args.split(',').map(str::trim).collect();
        let (ba, a_null) = named_buf_bytes(parts.first()?)?;
        let (bb, b_null) = named_buf_bytes(parts.get(1)?)?;
        if a_null {
            out.push_str("        char *a = NULL;\n");
        } else {
            out.push_str(&format!(
                "        static const uint8_t ra[] = {{{}}};\n\
                 \x20       size_t na = {};\n\
                 \x20       char *a = (char *)malloc(na + 1);\n\
                 \x20       if (na) memcpy(a, ra, na); a[na] = '\\0';\n",
                c_byte_init(&ba),
                ba.len()
            ));
        }
        if b_null {
            out.push_str("        char *b = NULL;\n");
        } else {
            out.push_str(&format!(
                "        static const uint8_t rb[] = {{{}}};\n\
                 \x20       size_t nb = {};\n\
                 \x20       char *b = (char *)malloc(nb + 1);\n\
                 \x20       if (nb) memcpy(b, rb, nb); b[nb] = '\\0';\n",
                c_byte_init(&bb),
                bb.len()
            ));
        }
        if sig.params.len() == 3 {
            out.push_str(&format!(
                "        int outv = 0;\n        (void){}(a, b, &outv);\n",
                sig.name
            ));
        } else {
            out.push_str(&format!("        (void){}(a, b);\n", sig.name));
        }
        out.push_str("        free(a); free(b);\n");
    } else if is_dual_buf_two_lens {
        let parts: Vec<&str> = raw_args.split(',').map(str::trim).collect();
        let (ba, a_null) = named_buf_bytes(parts.first()?)?;
        let la: usize = parts.get(1).and_then(|x| x.parse().ok()).unwrap_or(ba.len());
        let (bb, b_null) = named_buf_bytes(parts.get(2)?)?;
        let lb: usize = parts.get(3).and_then(|x| x.parse().ok()).unwrap_or(bb.len());
        let ca = if sig.params[0].ty == CType::ConstCharPtr { "(const char *)" } else { "" };
        let cb = if sig.params[2].ty == CType::ConstCharPtr { "(const char *)" } else { "" };
        let la_ty = c_type_str(&sig.params[1].ty);
        let lb_ty = c_type_str(&sig.params[3].ty);
        if a_null {
            out.push_str("        uint8_t *pa = NULL;\n");
        } else {
            out.push_str(&format!(
                "        static const uint8_t ra[] = {{{}}};\n\
                 \x20       uint8_t *pa = (uint8_t *)malloc({n});\n\
                 \x20       if ({k}) memcpy(pa, ra, {k});\n",
                c_byte_init(&ba),
                n = ba.len().max(1),
                k = ba.len()
            ));
        }
        if b_null {
            out.push_str("        uint8_t *pb = NULL;\n");
        } else {
            out.push_str(&format!(
                "        static const uint8_t rb[] = {{{}}};\n\
                 \x20       uint8_t *pb = (uint8_t *)malloc({n});\n\
                 \x20       if ({k}) memcpy(pb, rb, {k});\n",
                c_byte_init(&bb),
                n = bb.len().max(1),
                k = bb.len()
            ));
        }
        out.push_str(&format!(
            "        (void){}({ca}pa, ({la_ty}){la}, {cb}pb, ({lb_ty}){lb});\n\
             \x20       free(pa); free(pb);\n",
            sig.name
        ));
    } else if is_dst_cap_src_len {
        let parts: Vec<&str> = raw_args.split(',').map(str::trim).collect();
        let cap: usize = parts
            .first()?
            .strip_prefix("cap=")
            .unwrap_or(parts.first()?)
            .parse()
            .unwrap_or(0);
        let (bs, s_null) = named_buf_bytes(parts.get(1)?)?;
        let slen: usize = parts.get(2).and_then(|x| x.parse().ok()).unwrap_or(bs.len());
        let dcast = match sig.params[0].ty {
            CType::CharMutPtr => "(char *)",
            CType::VoidMutPtr => "(void *)",
            _ => "",
        };
        let scast = match sig.params[2].ty {
            CType::ConstCharPtr => "(const char *)",
            CType::ConstVoidPtr => "(const void *)",
            _ => "",
        };
        let cap_ty = c_type_str(&sig.params[1].ty);
        out.push_str(&format!(
            "        uint8_t *dst = (uint8_t *)malloc({c});\n\
             \x20       if ({cap}) memset(dst, 0xAA, {cap});\n",
            c = cap.max(1)
        ));
        if s_null {
            out.push_str("        uint8_t *src = NULL;\n");
        } else {
            out.push_str(&format!(
                "        static const uint8_t raw[] = {{{}}};\n\
                 \x20       uint8_t *src = (uint8_t *)malloc({n});\n\
                 \x20       if ({k}) memcpy(src, raw, {k});\n\
                 \x20       src[{k}] = 0;\n",
                c_byte_init(&bs),
                n = bs.len() + 1,
                k = bs.len()
            ));
        }
        if sig.params.len() == 4 {
            let sl_ty = c_type_str(&sig.params[3].ty);
            out.push_str(&format!(
                "        (void){}({dcast}dst, ({cap_ty}){cap}, {scast}src, ({sl_ty}){slen});\n",
                sig.name
            ));
        } else {
            out.push_str(&format!(
                "        (void){}({dcast}dst, ({cap_ty}){cap}, {scast}src);\n",
                sig.name
            ));
        }
        out.push_str("        free(dst); free(src);\n");
    } else if is_src_dst_cap {
        let parts: Vec<&str> = raw_args.split(',').map(str::trim).collect();
        let (bs, _) = named_buf_bytes(parts.first()?)?;
        let slen: usize = parts.get(1).and_then(|x| x.parse().ok()).unwrap_or(bs.len());
        let cap: usize = parts.get(3).and_then(|x| x.parse().ok()).unwrap_or(0);
        let scast = if sig.params[0].ty == CType::ConstCharPtr { "(const char *)" } else { "" };
        let dcast = if sig.params[2].ty == CType::CharMutPtr { "(char *)" } else { "" };
        out.push_str(&format!(
            "        static const uint8_t raw[] = {{{}}};\n\
                     \x20       uint8_t *src = (uint8_t *)malloc({n});\n\
                     \x20       if ({k}) memcpy(src, raw, {k});\n\
                     \x20       uint8_t *dst = (uint8_t *)malloc({c});\n\
                     \x20       (void){}({scast}src, {slen}, {dcast}dst, {cap});\n\
                     \x20       free(src); free(dst);\n",
            c_byte_init(&bs),
            sig.name,
            n = bs.len().max(1),
            k = bs.len(),
            c = cap.max(1)
        ));
    } else if is_buf_len_sc {
        let parts: Vec<&str> = raw_args.split(',').map(str::trim).collect();
        let (bytes, is_null) = named_buf_bytes(parts.first()?)?;
        let len: usize = parts.get(1).and_then(|x| x.parse().ok()).unwrap_or(bytes.len());
        let sv = parts.get(2).copied().unwrap_or("0");
        let ptr_ty = if sig.params[0].ty == CType::ConstCharPtr { "char" } else { "uint8_t" };
        if is_null {
            out.push_str(&format!("        {ptr_ty} *buf = NULL;\n"));
        } else {
            out.push_str(&format!(
                "        static const uint8_t raw[] = {{{}}};\n\
                         \x20       size_t n = {};\n\
                         \x20       {ptr_ty} *buf = ({ptr_ty} *)malloc(n ? n : 1);\n\
                         \x20       if (n) memcpy(buf, raw, n);\n",
                c_byte_init(&bytes),
                bytes.len()
            ));
        }
        out.push_str(&format!(
            "        (void){}(buf, {len}, ({}){sv});\n\
                     \x20       free(buf);\n",
            sig.name,
            c_type_str(&sig.params[2].ty)
        ));
    } else if is_dual_buf {
        let parts: Vec<&str> = raw_args.split(',').map(str::trim).collect();
        let (ba, na_null) = named_buf_bytes(parts.first()?)?;
        let (bb, nb_null) = named_buf_bytes(parts.get(1)?)?;
        let len: usize = parts.get(2).and_then(|x| x.parse().ok()).unwrap_or(1);
        let cast_a = if sig.params[0].ty == CType::ConstCharPtr {
            "(const char *)"
        } else {
            ""
        };
        let cast_b = if sig.params[1].ty == CType::ConstCharPtr {
            "(const char *)"
        } else {
            ""
        };
        if na_null {
            out.push_str("        uint8_t *pa = NULL;\n");
        } else {
            out.push_str(&format!(
                "        static const uint8_t ra[] = {{{}}};\n\
                         uint8_t *pa = (uint8_t *)malloc({n});\n\
                         memcpy(pa, ra, {k});\n",
                c_byte_init(&ba),
                n = ba.len().max(1),
                k = ba.len()
            ));
        }
        if nb_null {
            out.push_str("        uint8_t *pb = NULL;\n");
        } else {
            out.push_str(&format!(
                "        static const uint8_t rb[] = {{{}}};\n\
                         uint8_t *pb = (uint8_t *)malloc({n});\n\
                         memcpy(pb, rb, {k});\n",
                c_byte_init(&bb),
                n = bb.len().max(1),
                k = bb.len()
            ));
        }
        out.push_str(&format!(
            "        (void){}({cast_a}pa, {cast_b}pb, {len});\n\
                     free(pa); free(pb);\n",
            sig.name
        ));
    } else if is_buf_len {
        let parts: Vec<&str> = raw_args.split(',').map(str::trim).collect();
        let (bytes, is_null) = named_buf_bytes(parts.first()?)?;
        let len: usize = parts.get(1).and_then(|x| x.parse().ok()).unwrap_or(bytes.len());
        let ptr_ty = if matches!(sig.params[0].ty, CType::ConstCharPtr | CType::CharMutPtr) {
            "char"
        } else {
            "uint8_t"
        };
        if is_null {
            out.push_str(&format!("        {ptr_ty} *buf = NULL;\n"));
        } else {
            out.push_str(&format!(
                "        static const uint8_t raw[] = {{{}}};\n\
                         size_t n = {};\n\
                         {ptr_ty} *buf = ({ptr_ty} *)malloc(n ? n : 1);\n\
                         if (n) memcpy(buf, raw, n);\n",
                c_byte_init(&bytes),
                bytes.len()
            ));
        }
        if sig.params.len() == 3 {
            let use_null = parts.get(2).copied() == Some("NULL");
            match sig.params[2].ty {
                CType::U32OutPtr => out.push_str(&format!(
                    "        uint32_t outv = 0;\n        (void){}(buf, {len}, {});\n",
                    sig.name,
                    if use_null { "NULL" } else { "&outv" }
                )),
                CType::I32OutPtr => out.push_str(&format!(
                    "        int32_t outv = 0;\n        (void){}(buf, {len}, {});\n",
                    sig.name,
                    if use_null { "NULL" } else { "&outv" }
                )),
                CType::IntOutPtr => out.push_str(&format!(
                    "        int outv = 0;\n        (void){}(buf, {len}, {});\n",
                    sig.name,
                    if use_null { "NULL" } else { "&outv" }
                )),
                CType::SizeOutPtr => out.push_str(&format!(
                    "        size_t outv = 0;\n        (void){}(buf, {len}, {});\n",
                    sig.name,
                    if use_null { "NULL" } else { "&outv" }
                )),
                _ => return None,
            }
        } else {
            out.push_str(&format!("        (void){}(buf, {len});\n", sig.name));
        }
        out.push_str("        free(buf);\n");
    } else if is_pure_scalar {
        match sig.ret {
            CType::Void => {
                out.push_str(&format!("        {}({});\n", sig.name, raw_args));
            }
            CType::OpaquePtr => {
                out.push_str(&format!(
                    "        void *r = {}({});\n        printf(\"result=%s\\n\", r ? \"PTR\" : \"NULL\");\n",
                    sig.name, raw_args
                ));
            }
            CType::Float | CType::Double => {
                out.push_str(&format!(
                    "        {} r = {}({});\n        printf(\"result=%.9g\\n\", (double)r);\n",
                    c_type_str(&sig.ret),
                    sig.name,
                    raw_args
                ));
            }
            _ => {
                out.push_str(&format!(
                    "        {} r = {}({});\n        printf(\"result=%lld\\n\", (long long)r);\n",
                    c_type_str(&sig.ret),
                    sig.name,
                    raw_args
                ));
            }
        }
    } else {
        return None;
    }
    out.push_str("    }\n");
    Some(out)
}

/// Generate a standalone C/C++ reproducer for a sequence of 1 or more recorded calls.
pub fn synthesize_c_sequence_reproducer(
    sig: &CFuncSig,
    seq_calls: &[String],
    finding: &ProbeFinding,
    target_hint: &str,
    is_cpp: bool,
    cc_prefix: &[String],
    orig_trace_len: usize,
) -> Option<String> {
    if seq_calls.is_empty() {
        return None;
    }
    let plist = sig
        .params
        .iter()
        .map(|p| format!("{} {}", c_type_str(&p.ty), p.name))
        .collect::<Vec<_>>()
        .join(", ");
    let std_flag = if is_cpp { "-std=c++17" } else { "-std=c11" };
    let cc_disp = if cc_prefix.is_empty() {
        if is_cpp { "clang++" } else { "clang" }.to_string()
    } else {
        cc_prefix.join(" ")
    };
    let compiler = format!("{cc_disp} {std_flag}");
    let ext = if is_cpp { "cpp" } else { "c" };
    let seq_note = if seq_calls.len() > 1 {
        format!(
            "stateful {}-call sequence (delta-minimized from {orig_trace_len} calls)",
            seq_calls.len()
        )
    } else {
        "1-call standalone trigger".into()
    };

    let mut out = String::new();
    let linkage = if is_cpp && sig.is_extern_c {
        "extern \"C\""
    } else {
        "extern"
    };
    out.push_str(&format!(
        "/* Auto-synthesized by verso v{} (zero hand-written tests)\n\
         * Finding : [{}] {}\n\
         * Mode    : {seq_note}\n\
         * Detail  : {}\n\
         * Repro   : {compiler} -O1 -g -fsanitize=undefined,address -fno-sanitize-recover=all repro.{ext} {target_hint} -lm -o repro && ./repro\n\
         */\n\
         #include <stdbool.h>\n\
         #include <stddef.h>\n\
         #include <stdint.h>\n\
         #include <stdio.h>\n\
         #include <stdlib.h>\n\
         #include <string.h>\n\n\
         {linkage} {} {}({});\n\n\
         int main(void) {{\n",
        env!("CARGO_PKG_VERSION"),
        finding.kind,
        finding.input,
        finding.detail.replace("*/", "* /"),
        c_type_str(&sig.ret),
        sig.name,
        plist
    ));

    for c in seq_calls {
        let blk = emit_single_call_block(sig, c)?;
        out.push_str(&blk);
    }
    out.push_str("    return 0;\n}\n");
    Some(out)
}

/// Compile and test a candidate reproducer against pre-compiled UBSan+ASan target object files
/// inside the OS deny-default sandbox; returns true iff execution traps/crashes (`exit != 0`).
#[allow(clippy::too_many_arguments)]
fn test_repro_triggers(
    code: &str,
    target_objs: &[PathBuf],
    td: &Path,
    is_cpp: bool,
    cc_prefix: &[String],
    run_env: &BTreeMap<String, String>,
    step_id: usize,
) -> bool {
    let ext = if is_cpp { "cpp" } else { "c" };
    let src_p = td.join(format!("ddmin_repro_{step_id}.{ext}"));
    let bin_p = td.join(format!("ddmin_bin_{step_id}"));
    if fs::write(&src_p, code).is_err() {
        return false;
    }
    let mut cmd: Vec<String> = if cc_prefix.is_empty() {
        vec![if is_cpp { "clang++" } else { "clang" }.to_string()]
    } else {
        cc_prefix.to_vec()
    };
    cmd.extend([
        if is_cpp { "-std=c++17" } else { "-std=c11" }.to_string(),
        "-O1".into(),
        "-g".into(),
        "-fsanitize=undefined,address".into(),
        "-fno-sanitize-recover=all".into(),
    ]);
    for obj in target_objs {
        cmd.push(obj.to_string_lossy().into_owned());
    }
    cmd.push(src_p.to_string_lossy().into_owned());
    cmd.push("-lm".into());
    cmd.push("-o".into());
    cmd.push(bin_p.to_string_lossy().into_owned());

    let Ok(bres) = compile_c_sandboxed(&cmd, td, &format!("repro_link_{step_id}"), &[], 15) else {
        return false;
    };
    if bres.exit_code != 0 {
        return false;
    }
    let rcmd = vec![bin_p.to_string_lossy().into_owned()];
    let Ok(rres) = run_command(&rcmd, td, run_env, true, &[], 5) else {
        return false;
    };
    rres.exit_code != 0 && !rres.timed_out
}

/// Automatically synthesize, verify, and (if stateful!) `ddmin`-minimize a standalone C/C++ reproducer
/// inside the OS deny-default sandbox.
#[allow(clippy::too_many_arguments)]
pub fn synthesize_and_minimize_reproducer(
    sigs: &[CFuncSig],
    finding: &ProbeFinding,
    call_trace: &[String],
    c_files: &[PathBuf],
    include_dirs: &[PathBuf],
    is_cpp: bool,
    cc_prefix: &[String],
    td: &Path,
    run_env: &BTreeMap<String, String>,
) -> Option<ReproResult> {
    let sig = sigs.iter().find(|s| s.name == finding.function)?;
    let target_hint = c_files
        .first()
        .and_then(|p| p.file_name())
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_else(|| if is_cpp { "target.cpp".into() } else { "target.c".into() });

    let orig_len = call_trace.len().max(1);
    let single_seq = vec![finding.input.clone()];
    let single_code = synthesize_c_sequence_reproducer(
        sig,
        &single_seq,
        finding,
        &target_hint,
        is_cpp,
        cc_prefix,
        orig_len,
    )?;

    // For COMPILER_DIVERGENCE or TIMEOUT without crash, return the clean 1-call reproducer directly
    if finding.kind == "COMPILER_DIVERGENCE" || finding.kind == "TIMEOUT" {
        return Some(ReproResult {
            code: single_code,
            verified: true,
            call_count: 1,
            original_trace_len: orig_len,
        });
    }

    // Compile uninstrumented UBSan+ASan target object files once inside OS sandbox for fast ddmin relinking (~60ms/step)
    let cc_read_dirs = collect_c_read_dirs(c_files, include_dirs);
    let mut target_objs = Vec::new();
    for (i, cf) in c_files.iter().enumerate() {
        let obj = td.join(format!("ddmin_target_{i}.o"));
        let mut bcmd: Vec<String> = if cc_prefix.is_empty() {
            vec![if is_cpp { "clang++" } else { "clang" }.to_string()]
        } else {
            cc_prefix.to_vec()
        };
        bcmd.extend([
            if is_cpp { "-std=c++17" } else { "-std=c11" }.to_string(),
            "-O1".into(),
            "-g".into(),
            "-fsanitize=undefined,address".into(),
            "-fno-sanitize-recover=all".into(),
            "-c".into(),
        ]);
        for inc in include_dirs {
            bcmd.push(format!("-I{}", inc.display()));
        }
        bcmd.push(cf.to_string_lossy().into_owned());
        bcmd.push("-o".into());
        bcmd.push(obj.to_string_lossy().into_owned());
        let Ok(bres) = compile_c_sandboxed(&bcmd, td, &format!("repro_obj_{i}"), &cc_read_dirs, 20)
        else {
            return Some(ReproResult {
                code: single_code,
                verified: false,
                call_count: 1,
                original_trace_len: orig_len,
            });
        };
        if bres.exit_code != 0 {
            return Some(ReproResult {
                code: single_code,
                verified: false,
                call_count: 1,
                original_trace_len: orig_len,
            });
        }
        target_objs.push(obj);
    }

    let mut step = 0usize;
    // 1. Check 1-call stateless reproduction first
    if test_repro_triggers(&single_code, &target_objs, td, is_cpp, cc_prefix, run_env, step) {
        return Some(ReproResult {
            code: single_code,
            verified: true,
            call_count: 1,
            original_trace_len: orig_len,
        });
    }
    step += 1;

    // 2. Stateful crash! Run delta-minimization (`ddmin`) over the preceding CALL trace!
    if call_trace.len() < 2 {
        return Some(ReproResult {
            code: single_code,
            verified: false,
            call_count: 1,
            original_trace_len: orig_len,
        });
    }
    // Keep at most the last 240 calls ending at the crashing call
    let start_idx = call_trace.len().saturating_sub(240);
    let tail = &call_trace[start_idx..];
    let crash_call = tail.last().cloned()?;
    let mut prefix: Vec<String> = tail[..tail.len() - 1].to_vec();

    // Confirm the full tail reproduces before minimizing
    let mut full_seq = prefix.clone();
    full_seq.push(crash_call.clone());
    let Some(full_code) = synthesize_c_sequence_reproducer(
        sig,
        &full_seq,
        finding,
        &target_hint,
        is_cpp,
        cc_prefix,
        orig_len,
    ) else {
        return Some(ReproResult {
            code: single_code,
            verified: false,
            call_count: 1,
            original_trace_len: orig_len,
        });
    };
    if !test_repro_triggers(&full_code, &target_objs, td, is_cpp, cc_prefix, run_env, step) {
        return Some(ReproResult {
            code: single_code,
            verified: false,
            call_count: 1,
            original_trace_len: orig_len,
        });
    }
    step += 1;

    // Standard ddmin over `prefix` (always keeping `crash_call` last), capped at 18 Seatbelt checks
    let mut n = 2usize;
    let max_steps = 20usize;
    while !prefix.is_empty() && step < max_steps {
        let len = prefix.len();
        let chunk_size = len.div_ceil(n);
        let mut reduced = false;

        let chunks = n;
        // First try reducing to a single chunk (fast binary jump to the 1 culprit!)
        for i in 0..chunks {
            if step >= max_steps {
                break;
            }
            let s = i * chunk_size;
            if s >= len {
                break;
            }
            let e = (s + chunk_size).min(len);
            let mut cand = prefix[s..e].to_vec();
            cand.push(crash_call.clone());
            if let Some(code) = synthesize_c_sequence_reproducer(
                sig,
                &cand,
                finding,
                &target_hint,
                is_cpp,
                cc_prefix,
                orig_len,
            ) {
                let ok = test_repro_triggers(&code, &target_objs, td, is_cpp, cc_prefix, run_env, step);
                step += 1;
                if ok {
                    prefix = prefix[s..e].to_vec();
                    n = 2;
                    reduced = true;
                    break;
                }
            }
        }
        if reduced {
            if prefix.len() == 1 {
                break;
            }
            continue;
        }

        // Next try dropping one chunk (handles 2+ setup-call stateful interactions)
        if chunks > 2 {
            for i in 0..chunks {
                if step >= max_steps {
                    break;
                }
                let s = i * chunk_size;
                if s >= len {
                    break;
                }
                let e = (s + chunk_size).min(len);
                let mut cand = Vec::with_capacity(len - (e - s) + 1);
                cand.extend_from_slice(&prefix[..s]);
                cand.extend_from_slice(&prefix[e..]);
                cand.push(crash_call.clone());
                if let Some(code) = synthesize_c_sequence_reproducer(
                    sig,
                    &cand,
                    finding,
                    &target_hint,
                    is_cpp,
                    cc_prefix,
                    orig_len,
                ) {
                    let ok = test_repro_triggers(&code, &target_objs, td, is_cpp, cc_prefix, run_env, step);
                    step += 1;
                    if ok {
                        let mut next_p = Vec::with_capacity(len - (e - s));
                        next_p.extend_from_slice(&prefix[..s]);
                        next_p.extend_from_slice(&prefix[e..]);
                        prefix = next_p;
                        n = (n - 1).max(2);
                        reduced = true;
                        break;
                    }
                }
            }
        }
        if reduced {
            continue;
        }
        if n >= len {
            break;
        }
        n = (n * 2).min(len);
    }

    let mut final_seq = prefix;
    final_seq.push(crash_call);
    let final_code = synthesize_c_sequence_reproducer(
        sig,
        &final_seq,
        finding,
        &target_hint,
        is_cpp,
        cc_prefix,
        orig_len,
    )?;
    Some(ReproResult {
        code: final_code,
        verified: true,
        call_count: final_seq.len(),
        original_trace_len: orig_len,
    })
}

/// Automatically synthesize, verify, and `ddmin`-minimize a standalone multi-call C/C++
/// Handle-Graph lifecycle reproducer inside the OS deny-default sandbox.
#[allow(clippy::too_many_arguments)]
pub(crate) fn synthesize_and_minimize_handle_reproducer(
    graph: &HandleGraph,
    steps: &[HgStep],
    crashed_in_cleanup: bool,
    finding: &ProbeFinding,
    c_files: &[PathBuf],
    include_dirs: &[PathBuf],
    is_cpp: bool,
    cc_prefix: &[String],
    td: &Path,
    run_env: &BTreeMap<String, String>,
) -> Option<ReproResult> {
    if steps.is_empty() {
        return None;
    }
    let target_hint = c_files
        .first()
        .and_then(|p| p.file_name())
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_else(|| if is_cpp { "target.cpp".into() } else { "target.c".into() });
    let orig_len = steps.len();

    let full_code = emit_handle_graph_repro(
        graph,
        steps,
        finding,
        &target_hint,
        is_cpp,
        cc_prefix,
        orig_len,
    )?;

    if finding.kind == "COMPILER_DIVERGENCE" || finding.kind == "TIMEOUT" {
        return Some(ReproResult {
            code: full_code,
            verified: true,
            call_count: steps.len(),
            original_trace_len: orig_len,
        });
    }

    // Compile uninstrumented UBSan+ASan target objects once for fast sandboxed ddmin relinking
    let cc_read_dirs = collect_c_read_dirs(c_files, include_dirs);
    let mut target_objs = Vec::new();
    for (i, cf) in c_files.iter().enumerate() {
        let obj = td.join(format!("ddmin_hg_target_{i}.o"));
        let mut bcmd: Vec<String> = if cc_prefix.is_empty() {
            vec![if is_cpp { "clang++" } else { "clang" }.to_string()]
        } else {
            cc_prefix.to_vec()
        };
        bcmd.extend([
            if is_cpp { "-std=c++17" } else { "-std=c11" }.to_string(),
            "-O1".into(),
            "-g".into(),
            "-fsanitize=undefined,address".into(),
            "-fno-sanitize-recover=all".into(),
            "-c".into(),
        ]);
        for inc in include_dirs {
            bcmd.push(format!("-I{}", inc.display()));
        }
        bcmd.push(cf.to_string_lossy().into_owned());
        bcmd.push("-o".into());
        bcmd.push(obj.to_string_lossy().into_owned());
        let Ok(bres) = compile_c_sandboxed(&bcmd, td, &format!("hg_repro_obj_{i}"), &cc_read_dirs, 20)
        else {
            return Some(ReproResult {
                code: full_code,
                verified: false,
                call_count: steps.len(),
                original_trace_len: orig_len,
            });
        };
        if bres.exit_code != 0 {
            return Some(ReproResult {
                code: full_code,
                verified: false,
                call_count: steps.len(),
                original_trace_len: orig_len,
            });
        }
        target_objs.push(obj);
    }

    let mut step_id = 100usize;
    let check = |cand: &[HgStep], sid: &mut usize| -> Option<String> {
        let code = emit_handle_graph_repro(
            graph,
            cand,
            finding,
            &target_hint,
            is_cpp,
            cc_prefix,
            orig_len,
        )?;
        let ok = test_repro_triggers(&code, &target_objs, td, is_cpp, cc_prefix, run_env, *sid);
        *sid += 1;
        if ok { Some(code) } else { None }
    };

    // Confirm full episode reproduces before minimizing
    let Some(mut best_code) = check(steps, &mut step_id) else {
        return Some(ReproResult {
            code: full_code,
            verified: false,
            call_count: steps.len(),
            original_trace_len: orig_len,
        });
    };

    if steps.len() == 1 {
        return Some(ReproResult {
            code: best_code,
            verified: true,
            call_count: 1,
            original_trace_len: orig_len,
        });
    }

    // If not crashing inside cleanup destructor, test if the final step alone reproduces
    let (mut prefix, tail_opt): (Vec<HgStep>, Option<HgStep>) = if crashed_in_cleanup {
        (steps.to_vec(), None)
    } else {
        let last = steps.last().cloned().unwrap();
        if let Some(c1) = check(std::slice::from_ref(&last), &mut step_id) {
            return Some(ReproResult {
                code: c1,
                verified: true,
                call_count: 1,
                original_trace_len: orig_len,
            });
        }
        (steps[..steps.len() - 1].to_vec(), Some(last))
    };

    let mut best_steps: Vec<HgStep> = steps.to_vec();
    let max_step_id = step_id + 18;
    let mut n = 2usize;

    while !prefix.is_empty() && step_id < max_step_id {
        let len = prefix.len();
        let chunk_size = len.div_ceil(n);
        let chunks = n;
        let mut reduced = false;

        // Try reducing to a single chunk
        for i in 0..chunks {
            if step_id >= max_step_id {
                break;
            }
            let s = i * chunk_size;
            if s >= len {
                break;
            }
            let e = (s + chunk_size).min(len);
            let mut cand = prefix[s..e].to_vec();
            if let Some(t) = &tail_opt {
                cand.push(t.clone());
            }
            if cand.is_empty() {
                continue;
            }
            if let Some(code) = check(&cand, &mut step_id) {
                prefix = prefix[s..e].to_vec();
                best_steps = cand;
                best_code = code;
                n = 2;
                reduced = true;
                break;
            }
        }
        if reduced {
            if prefix.len() <= 1 {
                break;
            }
            continue;
        }

        // Try dropping one chunk
        if chunks > 2 || len == 2 {
            for i in 0..chunks {
                if step_id >= max_step_id {
                    break;
                }
                let s = i * chunk_size;
                if s >= len {
                    break;
                }
                let e = (s + chunk_size).min(len);
                let mut cand = Vec::with_capacity(len - (e - s) + 1);
                cand.extend_from_slice(&prefix[..s]);
                cand.extend_from_slice(&prefix[e..]);
                if let Some(t) = &tail_opt {
                    cand.push(t.clone());
                }
                if cand.is_empty() {
                    continue;
                }
                if let Some(code) = check(&cand, &mut step_id) {
                    let mut next_p = Vec::with_capacity(len - (e - s));
                    next_p.extend_from_slice(&prefix[..s]);
                    next_p.extend_from_slice(&prefix[e..]);
                    prefix = next_p;
                    best_steps = cand;
                    best_code = code;
                    n = (n - 1).max(2);
                    reduced = true;
                    break;
                }
            }
        }
        if reduced {
            continue;
        }
        if n >= len {
            break;
        }
        n = (n * 2).min(len);
    }

    Some(ReproResult {
        code: best_code,
        verified: true,
        call_count: best_steps.len(),
        original_trace_len: orig_len,
    })
}
