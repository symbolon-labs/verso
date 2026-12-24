//! Minimal deterministic JSON parser and canonical serializer (zero dependencies).

use std::collections::BTreeMap;
use std::fmt;

#[derive(Debug, Clone, PartialEq)]
pub enum Json {
    Null,
    Bool(bool),
    Int(i64),
    Float(f64),
    Str(String),
    Arr(Vec<Json>),
    Obj(BTreeMap<String, Json>),
}

impl Json {
    pub fn as_str(&self) -> Option<&str> {
        match self {
            Json::Str(s) => Some(s),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Json::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub fn as_i64(&self) -> Option<i64> {
        match self {
            Json::Int(n) => Some(*n),
            _ => None,
        }
    }

    pub fn as_arr(&self) -> Option<&[Json]> {
        match self {
            Json::Arr(a) => Some(a),
            _ => None,
        }
    }

    pub fn as_obj(&self) -> Option<&BTreeMap<String, Json>> {
        match self {
            Json::Obj(m) => Some(m),
            _ => None,
        }
    }

    pub fn get(&self, key: &str) -> Option<&Json> {
        self.as_obj()?.get(key)
    }

    pub fn to_canonical(&self) -> String {
        let mut out = String::new();
        self.write_compact(&mut out);
        out
    }

    pub fn to_pretty(&self) -> String {
        let mut out = String::new();
        self.write_pretty(&mut out, 0);
        out.push('\n');
        out
    }

    fn write_compact(&self, out: &mut String) {
        match self {
            Json::Null => out.push_str("null"),
            Json::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            Json::Int(n) => out.push_str(&n.to_string()),
            Json::Float(f) => {
                if f.is_finite() {
                    out.push_str(&format!("{f}"));
                } else {
                    out.push_str("null");
                }
            }
            Json::Str(s) => write_escaped(s, out),
            Json::Arr(a) => {
                out.push('[');
                for (i, v) in a.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    v.write_compact(out);
                }
                out.push(']');
            }
            Json::Obj(m) => {
                out.push('{');
                for (i, (k, v)) in m.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    write_escaped(k, out);
                    out.push(':');
                    v.write_compact(out);
                }
                out.push('}');
            }
        }
    }

    fn write_pretty(&self, out: &mut String, indent: usize) {
        match self {
            Json::Arr(a) => {
                if a.is_empty() {
                    out.push_str("[]");
                    return;
                }
                out.push_str("[\n");
                for (i, v) in a.iter().enumerate() {
                    push_indent(out, indent + 2);
                    v.write_pretty(out, indent + 2);
                    if i + 1 < a.len() {
                        out.push(',');
                    }
                    out.push('\n');
                }
                push_indent(out, indent);
                out.push(']');
            }
            Json::Obj(m) => {
                if m.is_empty() {
                    out.push_str("{}");
                    return;
                }
                out.push_str("{\n");
                let len = m.len();
                for (i, (k, v)) in m.iter().enumerate() {
                    push_indent(out, indent + 2);
                    write_escaped(k, out);
                    out.push_str(": ");
                    v.write_pretty(out, indent + 2);
                    if i + 1 < len {
                        out.push(',');
                    }
                    out.push('\n');
                }
                push_indent(out, indent);
                out.push('}');
            }
            _ => self.write_compact(out),
        }
    }
}

fn push_indent(out: &mut String, n: usize) {
    for _ in 0..n {
        out.push(' ');
    }
}

fn write_escaped(s: &str, out: &mut String) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
}

#[derive(Debug)]
pub struct ParseError(pub String);

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "JSON parse error: {}", self.0)
    }
}

impl std::error::Error for ParseError {}

const MAX_DEPTH: usize = 128;

struct Parser<'a> {
    bytes: &'a [u8],
    pos: usize,
    depth: usize,
}

impl<'a> Parser<'a> {
    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b' ' | b'\t' | b'\r' | b'\n' => self.pos += 1,
                _ => break,
            }
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn next(&mut self) -> Option<u8> {
        let b = self.peek()?;
        self.pos += 1;
        Some(b)
    }

    fn parse_value(&mut self) -> Result<Json, ParseError> {
        self.skip_ws();
        match self.peek() {
            Some(b'n') => self.parse_lit(b"null", Json::Null),
            Some(b't') => self.parse_lit(b"true", Json::Bool(true)),
            Some(b'f') => self.parse_lit(b"false", Json::Bool(false)),
            Some(b'"') => self.parse_string().map(Json::Str),
            Some(b'[') => self.parse_array(),
            Some(b'{') => self.parse_object(),
            Some(b'-' | b'0'..=b'9') => self.parse_number(),
            Some(b) => Err(ParseError(format!(
                "unexpected byte '{}' at {}",
                b as char, self.pos
            ))),
            None => Err(ParseError("unexpected EOF".into())),
        }
    }

    fn parse_lit(&mut self, lit: &[u8], val: Json) -> Result<Json, ParseError> {
        if self.bytes[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(val)
        } else {
            Err(ParseError(format!("invalid literal at {}", self.pos)))
        }
    }

    fn parse_string(&mut self) -> Result<String, ParseError> {
        if self.next() != Some(b'"') {
            return Err(ParseError("expected '\"'".into()));
        }
        let mut out = String::new();
        while let Some(b) = self.next() {
            match b {
                b'"' => return Ok(out),
                b'\\' => match self.next() {
                    Some(b'"') => out.push('"'),
                    Some(b'\\') => out.push('\\'),
                    Some(b'/') => out.push('/'),
                    Some(b'b') => out.push('\x08'),
                    Some(b'f') => out.push('\x0c'),
                    Some(b'n') => out.push('\n'),
                    Some(b'r') => out.push('\r'),
                    Some(b't') => out.push('\t'),
                    Some(b'u') => {
                        let code = self.parse_hex4()?;
                        if (0xD800..=0xDBFF).contains(&code) {
                            // UTF-16 high surrogate: must be followed by \uXXXX low surrogate
                            if self.next() != Some(b'\\') || self.next() != Some(b'u') {
                                return Err(ParseError("unpaired high UTF-16 surrogate".into()));
                            }
                            let low = self.parse_hex4()?;
                            if !(0xDC00..=0xDFFF).contains(&low) {
                                return Err(ParseError("invalid low UTF-16 surrogate".into()));
                            }
                            let cp = 0x10000 + ((code - 0xD800) << 10) + (low - 0xDC00);
                            let ch = char::from_u32(cp)
                                .ok_or_else(|| ParseError("invalid surrogate codepoint".into()))?;
                            out.push(ch);
                        } else if (0xDC00..=0xDFFF).contains(&code) {
                            return Err(ParseError("unpaired low UTF-16 surrogate".into()));
                        } else {
                            let ch = char::from_u32(code)
                                .ok_or_else(|| ParseError("invalid unicode escape".into()))?;
                            out.push(ch);
                        }
                    }
                    _ => return Err(ParseError(format!("bad escape at {}", self.pos))),
                },
                b if b < 0x20 => {
                    return Err(ParseError(format!("control char in string at {}", self.pos)))
                }
                _ => {
                    // Decode UTF-8 slice up to next escape or quote.
                    let start = self.pos - 1;
                    while let Some(c) = self.peek() {
                        if c == b'"' || c == b'\\' || c < 0x20 {
                            break;
                        }
                        self.pos += 1;
                    }
                    let slice = std::str::from_utf8(&self.bytes[start..self.pos])
                        .map_err(|_| ParseError("invalid UTF-8".into()))?;
                    out.push_str(slice);
                }
            }
        }
        Err(ParseError("unterminated string".into()))
    }

    fn parse_hex4(&mut self) -> Result<u32, ParseError> {
        if self.pos + 4 > self.bytes.len() {
            return Err(ParseError("short \\u escape".into()));
        }
        let s = std::str::from_utf8(&self.bytes[self.pos..self.pos + 4])
            .map_err(|_| ParseError("bad \\u escape".into()))?;
        self.pos += 4;
        u32::from_str_radix(s, 16).map_err(|_| ParseError("bad hex in \\u".into()))
    }

    fn parse_number(&mut self) -> Result<Json, ParseError> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        // RFC 8259 integer part: either '0' or [1-9][0-9]*
        match self.peek() {
            Some(b'0') => {
                self.pos += 1;
                if matches!(self.peek(), Some(b'0'..=b'9')) {
                    return Err(ParseError(format!("leading zero in number at {}", self.pos)));
                }
            }
            Some(b'1'..=b'9') => {
                self.pos += 1;
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            _ => return Err(ParseError(format!("invalid number at {}", self.pos))),
        }
        let mut is_float = false;
        if self.peek() == Some(b'.') {
            is_float = true;
            self.pos += 1;
            let frac_start = self.pos;
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
            if self.pos == frac_start {
                return Err(ParseError(format!("missing fractional digits at {}", self.pos)));
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            is_float = true;
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            let exp_start = self.pos;
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
            if self.pos == exp_start {
                return Err(ParseError(format!("missing exponent digits at {}", self.pos)));
            }
        }
        let raw = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|_| ParseError("bad number".into()))?;
        if is_float {
            let v: f64 = raw
                .parse()
                .map_err(|_| ParseError(format!("bad float {raw}")))?;
            if !v.is_finite() {
                return Err(ParseError(format!("non-finite float {raw}")));
            }
            Ok(Json::Float(v))
        } else {
            let v: i64 = raw
                .parse()
                .map_err(|_| ParseError(format!("bad int {raw}")))?;
            Ok(Json::Int(v))
        }
    }

    fn parse_array(&mut self) -> Result<Json, ParseError> {
        if self.depth >= MAX_DEPTH {
            return Err(ParseError("JSON nesting depth limit exceeded".into()));
        }
        self.depth += 1;
        self.next(); // '['
        let mut items = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.next();
            self.depth -= 1;
            return Ok(Json::Arr(items));
        }
        loop {
            items.push(self.parse_value()?);
            self.skip_ws();
            match self.next() {
                Some(b',') => continue,
                Some(b']') => {
                    self.depth -= 1;
                    return Ok(Json::Arr(items));
                }
                _ => return Err(ParseError(format!("expected ',' or ']' at {}", self.pos))),
            }
        }
    }

    fn parse_object(&mut self) -> Result<Json, ParseError> {
        if self.depth >= MAX_DEPTH {
            return Err(ParseError("JSON nesting depth limit exceeded".into()));
        }
        self.depth += 1;
        self.next(); // '{'
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.next();
            self.depth -= 1;
            return Ok(Json::Obj(map));
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            self.skip_ws();
            if self.next() != Some(b':') {
                return Err(ParseError(format!("expected ':' at {}", self.pos)));
            }
            let val = self.parse_value()?;
            map.insert(key, val);
            self.skip_ws();
            match self.next() {
                Some(b',') => continue,
                Some(b'}') => {
                    self.depth -= 1;
                    return Ok(Json::Obj(map));
                }
                _ => return Err(ParseError(format!("expected ',' or '}}' at {}", self.pos))),
            }
        }
    }
}

pub fn parse(input: &str) -> Result<Json, ParseError> {
    let mut p = Parser {
        bytes: input.as_bytes(),
        pos: 0,
        depth: 0,
    };
    let val = p.parse_value()?;
    p.skip_ws();
    if p.pos != p.bytes.len() {
        return Err(ParseError(format!("trailing bytes at {}", p.pos)));
    }
    Ok(val)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn roundtrip_canonical() {
        let src = r#"{"b": [1, true, null, "hi\n\"there\""], "a": {"z": -42}}"#;
        let v = parse(src).unwrap();
        let canon = v.to_canonical();
        assert_eq!(canon, r#"{"a":{"z":-42},"b":[1,true,null,"hi\n\"there\""]}"#);
        assert_eq!(parse(&canon).unwrap(), v);
    }

    #[test]
    fn adversarial_malformed_and_deep_nesting_never_panic() {
        // Deeply nested arrays/objects must fail cleanly without stack overflow
        let deep_arr = format!("{}{}", "[".repeat(10_000), "]".repeat(10_000));
        let err = parse(&deep_arr).unwrap_err();
        assert!(err.0.contains("depth"), "unexpected error: {}", err.0);

        let deep_obj = format!("{}{}", "{\"a\":".repeat(500), "1".to_string() + &"}".repeat(500));
        assert!(parse(&deep_obj).is_err());

        for bad in [
            "",
            "   ",
            "\"unterminated",
            "\"bad\\xescape\"",
            "\"\\uD800\"",
            "\"\\uDC00\"",
            "\"\\uD83D\"",
            "\"\\uD83D\\u0041\"",
            "\"\\u12\"",
            "\"raw\nnewline\"",
            "{\"k\": 1,}",
            "[1, 2,]",
            "-",
            "01",
            "-01",
            "1.",
            "1e",
            "1e+",
            "999999999999999999999999999999999999",
            "{} trailing",
            "tru",
            "fals",
            "nul",
        ] {
            assert!(parse(bad).is_err(), "expected error for input: {bad:?}");
        }

        // Valid UTF-16 surrogate pair decodes cleanly (e.g. emoji in MCP payloads)
        let emoji = parse(r#""hi \uD83D\uDE00!""#).unwrap();
        assert_eq!(emoji.as_str(), Some("hi 😀!"));
    }
}
