//! Zero-dependency source-literal dictionary miner (`literals.rs`).
//!
//! Scans target C/H (and Rust) source files to extract integer constants (hex & decimal)
//! and quoted string/char literals, automatically seeding coverage-guided mutation and
//! boundary probes with magic bytes, protocol prefixes, and threshold values (±1).

use std::collections::BTreeSet;
use std::fs;

#[derive(Debug, Clone, Default)]
pub struct LiteralDict {
    pub ints: Vec<i64>,
    pub strings: Vec<Vec<u8>>,
}

/// Strip C/Rust `/* ... */` and `// ...` comments while preserving string literals intact.
fn strip_comments_preserving_strings(src: &str) -> String {
    let b = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'"' {
            out.push('"');
            i += 1;
            while i < b.len() {
                out.push(b[i] as char);
                if b[i] == b'\\' && i + 1 < b.len() {
                    i += 1;
                    out.push(b[i] as char);
                    i += 1;
                    continue;
                }
                if b[i] == b'"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
        } else if b[i] == b'\'' {
            out.push('\'');
            i += 1;
            while i < b.len() {
                out.push(b[i] as char);
                if b[i] == b'\\' && i + 1 < b.len() {
                    i += 1;
                    out.push(b[i] as char);
                    i += 1;
                    continue;
                }
                if b[i] == b'\'' {
                    i += 1;
                    break;
                }
                i += 1;
            }
        } else if i + 1 < b.len() && b[i] == b'/' && b[i + 1] == b'*' {
            i += 2;
            while i + 1 < b.len() && !(b[i] == b'*' && b[i + 1] == b'/') {
                if b[i] == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
            i = (i + 2).min(b.len());
        } else if i + 1 < b.len() && b[i] == b'/' && b[i + 1] == b'/' {
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
        } else {
            out.push(b[i] as char);
            i += 1;
        }
    }
    out
}

fn unescape_c_bytes(raw: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(raw.len());
    let mut i = 0;
    while i < raw.len() {
        if raw[i] == b'\\' && i + 1 < raw.len() {
            i += 1;
            match raw[i] {
                b'n' => out.push(b'\n'),
                b'r' => out.push(b'\r'),
                b't' => out.push(b'\t'),
                b'0' => out.push(0),
                b'\\' => out.push(b'\\'),
                b'"' => out.push(b'"'),
                b'\'' => out.push(b'\''),
                b'x' if i + 2 < raw.len() => {
                    let h = std::str::from_utf8(&raw[i + 1..i + 3]).unwrap_or("00");
                    if let Ok(v) = u8::from_str_radix(h, 16) {
                        out.push(v);
                        i += 2;
                    }
                }
                other => out.push(other),
            }
            i += 1;
        } else {
            out.push(raw[i]);
            i += 1;
        }
    }
    out
}

fn mine_source_into(src: &str, ints: &mut BTreeSet<i64>, strs: &mut BTreeSet<Vec<u8>>) {
    let clean = strip_comments_preserving_strings(src);
    let b = clean.as_bytes();
    let mut i = 0;

    while i < b.len() {
        // Skip #include "..." filenames (not useful protocol strings)
        if b[i] == b'#' {
            let line_end = b[i..]
                .iter()
                .position(|&c| c == b'\n')
                .map(|o| i + o)
                .unwrap_or(b.len());
            let line = std::str::from_utf8(&b[i..line_end]).unwrap_or("");
            if line.trim_start().starts_with("#include") {
                i = line_end;
                continue;
            }
        }

        // Quoted string literal
        if b[i] == b'"' {
            i += 1;
            let start = i;
            while i < b.len() {
                if b[i] == b'\\' && i + 1 < b.len() {
                    i += 2;
                    continue;
                }
                if b[i] == b'"' {
                    break;
                }
                i += 1;
            }
            let raw = &b[start..i.min(b.len())];
            let unesc = unescape_c_bytes(raw);
            if !unesc.is_empty() && unesc.len() <= 32 {
                strs.insert(unesc);
            }
            if i < b.len() {
                i += 1;
            }
            continue;
        }

        // Single-quoted char literal ('A', '\n', etc.) -> add as both int and 1-byte string
        if b[i] == b'\'' {
            i += 1;
            let start = i;
            while i < b.len() {
                if b[i] == b'\\' && i + 1 < b.len() {
                    i += 2;
                    continue;
                }
                if b[i] == b'\'' {
                    break;
                }
                i += 1;
            }
            let unesc = unescape_c_bytes(&b[start..i.min(b.len())]);
            if unesc.len() == 1 {
                ints.insert(unesc[0] as i64);
                strs.insert(unesc);
            }
            if i < b.len() {
                i += 1;
            }
            continue;
        }

        // Integer literal (hex 0x... or decimal) not preceded by an identifier character
        let prev_is_ident = i > 0 && (b[i - 1].is_ascii_alphanumeric() || b[i - 1] == b'_');
        if !prev_is_ident && b[i].is_ascii_digit() {
            let neg = i > 0 && b[i - 1] == b'-';
            let start = i;
            if b[i] == b'0' && i + 1 < b.len() && (b[i + 1] == b'x' || b[i + 1] == b'X') {
                i += 2;
                let hex_start = i;
                while i < b.len() && (b[i].is_ascii_hexdigit() || b[i] == b'_') {
                    i += 1;
                }
                let hs: String = std::str::from_utf8(&b[hex_start..i])
                    .unwrap_or("")
                    .replace('_', "");
                if let Ok(uv) = u64::from_str_radix(&hs, 16) {
                    let v = uv as i64;
                    ints.insert(v);
                    if let Some(m1) = v.checked_sub(1) {
                        ints.insert(m1);
                    }
                    if let Some(p1) = v.checked_add(1) {
                        ints.insert(p1);
                    }
                    // Also add 1-byte/2-byte/4-byte magic prefixes to string dictionary
                    if uv > 0 && uv <= 0xFF {
                        strs.insert(vec![uv as u8]);
                    } else if uv > 0xFF && uv <= 0xFFFF {
                        strs.insert((uv as u16).to_le_bytes().to_vec());
                        strs.insert((uv as u16).to_be_bytes().to_vec());
                    } else if uv > 0xFFFF && uv <= 0xFFFF_FFFF {
                        strs.insert((uv as u32).to_le_bytes().to_vec());
                        strs.insert((uv as u32).to_be_bytes().to_vec());
                    }
                }
            } else {
                while i < b.len() && (b[i].is_ascii_digit() || b[i] == b'_') {
                    i += 1;
                }
                // Skip floating-point literals
                if i < b.len() && b[i] == b'.' {
                    i += 1;
                    continue;
                }
                let ds: String = std::str::from_utf8(&b[start..i])
                    .unwrap_or("")
                    .replace('_', "");
                if let Ok(uv) = ds.parse::<u64>() {
                    let v = if neg {
                        -(uv as i64)
                    } else {
                        uv as i64
                    };
                    if v != 0 && v != 1 && v != -1 {
                        ints.insert(v);
                        if let Some(m1) = v.checked_sub(1) {
                            ints.insert(m1);
                        }
                        if let Some(p1) = v.checked_add(1) {
                            ints.insert(p1);
                        }
                    }
                }
            }
            continue;
        }
        i += 1;
    }
}

/// Mine constants and string literals from target C files and their local `#include "..."` headers.
pub fn mine_c_files(c_files: &[std::path::PathBuf], include_dirs: &[std::path::PathBuf]) -> LiteralDict {
    let mut ints = BTreeSet::new();
    let mut strs = BTreeSet::new();
    let mut visited_headers = BTreeSet::new();

    for cf in c_files {
        let Ok(src) = fs::read_to_string(cf) else {
            continue;
        };
        mine_source_into(&src, &mut ints, &mut strs);

        // Follow local `#include "foo.h"` headers one level deep
        for line in src.lines() {
            let t = line.trim();
            if let Some(rest) = t.strip_prefix("#include") {
                let r = rest.trim();
                if r.starts_with('"') && r.len() >= 3 {
                    if let Some(end) = r[1..].find('"') {
                        let hdr = &r[1..1 + end];
                        let mut candidates = Vec::new();
                        if let Some(p) = cf.parent() {
                            candidates.push(p.join(hdr));
                        }
                        for inc in include_dirs {
                            candidates.push(inc.join(hdr));
                        }
                        for cand in candidates {
                            if cand.is_file() && visited_headers.insert(cand.clone()) {
                                if let Ok(hsrc) = fs::read_to_string(&cand) {
                                    mine_source_into(&hsrc, &mut ints, &mut strs);
                                }
                                break;
                            }
                        }
                    }
                }
            }
        }
    }

    LiteralDict {
        ints: ints.into_iter().take(64).collect(),
        strings: strs.into_iter().take(64).collect(),
    }
}

/// Mine integer and string literals from Rust source files (`.rs`).
pub fn mine_rust_files(rs_files: &[std::path::PathBuf]) -> LiteralDict {
    let mut ints = BTreeSet::new();
    let mut strs = BTreeSet::new();
    for rf in rs_files {
        if let Ok(src) = fs::read_to_string(rf) {
            mine_source_into(&src, &mut ints, &mut strs);
        }
    }
    LiteralDict {
        ints: ints.into_iter().take(48).collect(),
        strings: strs.into_iter().take(48).collect(),
    }
}

/// Mine integer and string literals from Zig source files (`.zig`).
pub fn mine_zig_files(zig_files: &[std::path::PathBuf]) -> LiteralDict {
    let mut ints = BTreeSet::new();
    let mut strs = BTreeSet::new();
    for zf in zig_files {
        if let Ok(src) = fs::read_to_string(zf) {
            mine_source_into(&src, &mut ints, &mut strs);
        }
    }
    LiteralDict {
        ints: ints.into_iter().take(48).collect(),
        strings: strs.into_iter().take(48).collect(),
    }
}

/// Mine integer and string literals from Python source files (`.py`).
pub fn mine_py_files(py_files: &[std::path::PathBuf]) -> LiteralDict {
    let mut ints = BTreeSet::new();
    let mut strs = BTreeSet::new();
    for pf in py_files {
        if let Ok(src) = fs::read_to_string(pf) {
            // Strip Python `#` comments outside quotes before mining
            let mut clean = String::with_capacity(src.len());
            for line in src.lines() {
                let mut in_sq = false;
                let mut in_dq = false;
                let mut esc = false;
                for ch in line.chars() {
                    if esc {
                        clean.push(ch);
                        esc = false;
                        continue;
                    }
                    if ch == '\\' && (in_sq || in_dq) {
                        clean.push(ch);
                        esc = true;
                        continue;
                    }
                    if ch == '\'' && !in_dq {
                        in_sq = !in_sq;
                    } else if ch == '"' && !in_sq {
                        in_dq = !in_dq;
                    } else if ch == '#' && !in_sq && !in_dq {
                        break;
                    }
                    clean.push(ch);
                }
                clean.push('\n');
            }
            mine_source_into(&clean, &mut ints, &mut strs);
        }
    }
    LiteralDict {
        ints: ints.into_iter().take(48).collect(),
        strings: strs.into_iter().take(48).collect(),
    }
}

/// Escape raw bytes as a C string literal body (safe for any binary byte including `\0` and `"`).
pub fn c_hex_array(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "{0}".into();
    }
    let inner = bytes
        .iter()
        .map(|b| format!("0x{b:02x}"))
        .collect::<Vec<_>>()
        .join(",");
    format!("{{{inner}}}")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mines_hex_dec_and_strings() {
        let src = r#"
            /* comment 0xDEAD "ignored" */
            #include "myheader.h"
            int f(const char *s, int x) {
                if (x == 0x1337) return 1;
                if (s && s[0] == 'H' && memcmp(s, "HTTP/1.1\r\n", 10) == 0) return 2;
                return 0;
            }
        "#;
        let mut ints = BTreeSet::new();
        let mut strs = BTreeSet::new();
        mine_source_into(src, &mut ints, &mut strs);
        assert!(ints.contains(&0x1337));
        assert!(ints.contains(&(0x1337 - 1)));
        assert!(ints.contains(&(0x1337 + 1)));
        assert!(!ints.contains(&0xDEAD));
        assert!(strs.contains(b"HTTP/1.1\r\n".as_slice()));
        assert!(!strs.contains(b"myheader.h".as_slice()));
        assert!(!strs.contains(b"ignored".as_slice()));
    }
}
