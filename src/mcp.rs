//! Zero-dependency MCP (Model Context Protocol) JSON-RPC 2.0 stdio agent-gate server.
//!
//! Gives coding agents (Claude Code, Codex, Cursor, etc.) a strict host-owned boundary:
//! agents can inspect policy/files, run zero-test differential probes and behavioral diffs,
//! and propose patches, while ONLY `verso` can verify and atomically commit changes after
//! passing scope, sanitizer, and OS sandbox checks.

use crate::bdiff::{format_bdiff_report, run_bdiff_repo};
use crate::cage::{find_c_units_for_headers, is_c_header_rel, is_c_source_rel};
use crate::json::Json;
use crate::manifest::VersoManifest;
use crate::probe::{format_probe_report, run_c_probe, run_rust_probe};
use crate::probe_py::run_python_probe;
use crate::probe_zig::run_zig_probe;
use crate::runner::{format_terminal_report, run_check_with_key, CandidateSource};
use crate::sandbox::verify_canary;
use crate::scope::{normalize_rel, snapshot_tree};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

/// Maximum accepted MCP message payload (16 MiB) to prevent Content-Length OOM DoS.
const MAX_MCP_MESSAGE_BYTES: usize = 16 * 1024 * 1024;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Framing {
    Newline,
    ContentLength,
}

fn read_message<R: BufRead>(reader: &mut R) -> io::Result<Option<(String, Framing)>> {
    let mut line = String::new();
    loop {
        line.clear();
        let n = reader.read_line(&mut line)?;
        if n == 0 {
            return Ok(None);
        }
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if trimmed.starts_with('{') {
            return Ok(Some((trimmed.to_string(), Framing::Newline)));
        }
        if let Some(rest) = trimmed
            .strip_prefix("Content-Length:")
            .or_else(|| trimmed.strip_prefix("content-length:"))
        {
            let len: usize = rest
                .trim()
                .parse()
                .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "bad Content-Length"))?;
            if len > MAX_MCP_MESSAGE_BYTES {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("Content-Length {len} exceeds maximum {MAX_MCP_MESSAGE_BYTES} bytes"),
                ));
            }
            loop {
                line.clear();
                let h = reader.read_line(&mut line)?;
                if h == 0 || line.trim().is_empty() {
                    break;
                }
            }
            let mut buf = vec![0u8; len];
            reader.read_exact(&mut buf)?;
            let body = String::from_utf8(buf)
                .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "non-utf8 MCP body"))?;
            return Ok(Some((body, Framing::ContentLength)));
        }
    }
}

fn write_message<W: Write>(writer: &mut W, msg: &Json, framing: Framing) -> io::Result<()> {
    let body = msg.to_canonical();
    match framing {
        Framing::Newline => {
            writer.write_all(body.as_bytes())?;
            writer.write_all(b"\n")?;
        }
        Framing::ContentLength => {
            write!(writer, "Content-Length: {}\r\n\r\n", body.len())?;
            writer.write_all(body.as_bytes())?;
        }
    }
    writer.flush()
}

fn json_ok(id: Json, result: Json) -> Json {
    let mut m = BTreeMap::new();
    m.insert("jsonrpc".into(), Json::Str("2.0".into()));
    m.insert("id".into(), id);
    m.insert("result".into(), result);
    Json::Obj(m)
}

fn json_err(id: Json, code: i64, message: &str) -> Json {
    let mut e = BTreeMap::new();
    e.insert("code".into(), Json::Int(code));
    e.insert("message".into(), Json::Str(message.into()));
    let mut m = BTreeMap::new();
    m.insert("jsonrpc".into(), Json::Str("2.0".into()));
    m.insert("id".into(), id);
    m.insert("error".into(), Json::Obj(e));
    Json::Obj(m)
}

fn tool_result(text: String, is_error: bool) -> Json {
    let mut item = BTreeMap::new();
    item.insert("type".into(), Json::Str("text".into()));
    item.insert("text".into(), Json::Str(text));
    let mut res = BTreeMap::new();
    res.insert("content".into(), Json::Arr(vec![Json::Obj(item)]));
    res.insert("isError".into(), Json::Bool(is_error));
    Json::Obj(res)
}

fn tools_schema() -> Json {
    let raw = r#"{
  "tools": [
    {
      "name": "verso_policy",
      "description": "Inspect the active host-owned verso.json scope policy, verification profiles, and live OS sandbox canary status.",
      "inputSchema": { "type": "object", "properties": {}, "additionalProperties": false }
    },
    {
      "name": "verso_read",
      "description": "Read a text file inside the managed repository (read-only, path traversal and symlinks blocked).",
      "inputSchema": {
        "type": "object",
        "properties": { "path": { "type": "string", "description": "Repository-relative file path" } },
        "required": ["path"],
        "additionalProperties": false
      }
    },
    {
      "name": "verso_probe",
      "description": "Run zero-test automatic differential and sanitizer probe synthesis across C/C++, Rust, Python, and Zig inside the OS sandbox on target source files.",
      "inputSchema": {
        "type": "object",
        "properties": {
          "paths": { "type": "array", "items": { "type": "string" }, "description": "Repository-relative .c, .cpp, .cc, .cxx, .h, .hpp, .rs, .py, or .zig source file paths to probe" }
        },
        "required": ["paths"],
        "additionalProperties": false
      }
    },
    {
      "name": "verso_bdiff",
      "description": "Compute an old-vs-new semantic behavioral regression diff between the repository and candidate file edits or unified diff inside the OS sandbox, listing concrete input -> old -> new transitions and newly introduced or fixed UB/crashes.",
      "inputSchema": {
        "type": "object",
        "properties": {
          "files": { "type": "object", "description": "Map of repo-relative paths to complete file contents" },
          "patch": { "type": "string", "description": "Unified diff patch string (alternative to files)" }
        },
        "additionalProperties": false
      }
    },
    {
      "name": "verso_verify_patch",
      "description": "Verify candidate file edits or a unified diff in an isolated staging copy against scope lock, multi-profile builds, sanitizers, and OS sandboxing without mutating the repository.",
      "inputSchema": {
        "type": "object",
        "properties": {
          "files": { "type": "object", "description": "Map of repo-relative paths to complete file contents" },
          "patch": { "type": "string", "description": "Unified diff patch string (alternative to files)" }
        },
        "additionalProperties": false
      }
    },
    {
      "name": "verso_apply_patch",
      "description": "Verify candidate edits through the full verso gate and atomically apply them ONLY if every scope, build, sanitizer, differential, and sandbox check passes (requires --allow-apply on server).",
      "inputSchema": {
        "type": "object",
        "properties": {
          "files": { "type": "object", "description": "Map of repo-relative paths to complete file contents" },
          "patch": { "type": "string", "description": "Unified diff patch string (alternative to files)" }
        },
        "additionalProperties": false
      }
    }
  ]
}"#;
    crate::json::parse(raw).expect("valid static MCP tools schema")
}

fn handle_read(repo: &Path, args: &Json) -> Json {
    let Some(rel_raw) = args.get("path").and_then(|v| v.as_str()) else {
        return tool_result("error: missing required string field 'path'".into(), true);
    };
    let norm = match normalize_rel(Path::new(rel_raw)) {
        Ok(p) => p,
        Err(e) => return tool_result(format!("REJECT: invalid path: {e}"), true),
    };
    let full = repo.join(&norm);
    match fs::symlink_metadata(&full) {
        Ok(meta) if meta.file_type().is_symlink() => {
            return tool_result(format!("REJECT: symlink blocked: {norm}"), true);
        }
        Ok(meta) if !meta.is_file() => {
            return tool_result(format!("REJECT: not a regular file: {norm}"), true);
        }
        Ok(meta) if meta.len() > 262_144 => {
            return tool_result(format!("REJECT: file exceeds 256 KiB read limit: {norm}"), true);
        }
        Err(e) => return tool_result(format!("REJECT: cannot read {norm}: {e}"), true),
        Ok(_) => {}
    }
    match fs::read_to_string(&full) {
        Ok(content) => tool_result(content, false),
        Err(e) => tool_result(format!("REJECT: non-UTF8 or read error on {norm}: {e}"), true),
    }
}

fn handle_probe(repo: &Path, args: &Json, target_dir: Option<&Path>) -> Json {
    let Some(arr) = args.get("paths").and_then(|v| v.as_arr()) else {
        return tool_result("error: missing required array field 'paths'".into(), true);
    };
    let mut c_files: Vec<PathBuf> = Vec::new();
    let mut c_set: BTreeSet<String> = BTreeSet::new();
    let mut c_headers: Vec<String> = Vec::new();
    let mut rs_files: Vec<PathBuf> = Vec::new();
    let mut py_files: Vec<PathBuf> = Vec::new();
    let mut zig_files: Vec<PathBuf> = Vec::new();
    for item in arr {
        let Some(p_raw) = item.as_str() else {
            return tool_result("error: 'paths' entries must be strings".into(), true);
        };
        let norm = match normalize_rel(Path::new(p_raw)) {
            Ok(p) => p,
            Err(e) => return tool_result(format!("REJECT: invalid path: {e}"), true),
        };
        let full = repo.join(&norm);
        match fs::symlink_metadata(&full) {
            Ok(meta) if meta.file_type().is_symlink() => {
                return tool_result(format!("REJECT: symlink blocked: {norm}"), true);
            }
            Ok(meta) if !meta.is_file() => {
                return tool_result(format!("REJECT: not a regular file: {norm}"), true);
            }
            Err(e) => return tool_result(format!("REJECT: cannot access {norm}: {e}"), true),
            Ok(_) => {}
        }
        if is_c_source_rel(&norm) {
            if c_set.insert(norm.clone()) {
                c_files.push(full);
            }
        } else if is_c_header_rel(&norm) {
            c_headers.push(norm);
        } else if norm.ends_with(".rs") {
            rs_files.push(PathBuf::from(&norm));
        } else if norm.ends_with(".py") {
            py_files.push(full);
        } else if norm.ends_with(".zig") {
            zig_files.push(full);
        }
    }
    if !c_headers.is_empty() {
        let ignore = vec![
            ".git".into(),
            "target".into(),
            "node_modules".into(),
            "__pycache__".into(),
            ".verso-work".into(),
            ".verso-receipts".into(),
        ];
        if let Ok(snap) = snapshot_tree(repo, &ignore) {
            for unit in find_c_units_for_headers(repo, &snap, &c_headers) {
                if c_set.insert(unit.clone()) {
                    c_files.push(repo.join(unit));
                }
            }
        }
    }

    let mut sections: Vec<String> = Vec::new();
    let mut any_error = false;

    if !c_files.is_empty() {
        let mut incs = Vec::new();
        for sub in ["src", "include", "."] {
            let p = repo.join(sub);
            if p.is_dir() {
                incs.push(p);
            }
        }
        match run_c_probe(&c_files, &incs, None) {
            Ok(rep) => {
                if !rep.passed {
                    any_error = true;
                }
                sections.push(format_probe_report(&rep));
            }
            Err(e) => {
                any_error = true;
                sections.push(format!("ERROR (c): {e}"));
            }
        }
    }
    if !rs_files.is_empty() {
        match run_rust_probe(repo, &rs_files, target_dir) {
            Ok(rep) => {
                if !rep.passed {
                    any_error = true;
                }
                sections.push(format_probe_report(&rep));
            }
            Err(e) => {
                any_error = true;
                sections.push(format!("ERROR (rust): {e}"));
            }
        }
    }
    if !py_files.is_empty() {
        match run_python_probe(&py_files, None) {
            Ok(rep) => {
                if !rep.passed {
                    any_error = true;
                }
                sections.push(format_probe_report(&rep));
            }
            Err(e) => {
                any_error = true;
                sections.push(format!("ERROR (python): {e}"));
            }
        }
    }
    if !zig_files.is_empty() {
        match run_zig_probe(&zig_files, None) {
            Ok(rep) => {
                if !rep.passed {
                    any_error = true;
                }
                sections.push(format_probe_report(&rep));
            }
            Err(e) => {
                any_error = true;
                sections.push(format!("ERROR (zig): {e}"));
            }
        }
    }
    if sections.is_empty() {
        return tool_result(
            "ERROR: provide at least one .c, .cpp, .cc, .cxx, .h, .hpp, .rs, .py, or .zig file in 'paths'"
                .into(),
            true,
        );
    }
    tool_result(sections.join("\n"), any_error)
}

fn stage_candidate_from_args(tmp: &Path, args: &Json) -> Result<CandidateSource, String> {
    if let Some(files_obj) = args.get("files").and_then(|v| v.as_obj()) {
        let ov = tmp.join("overlay");
        fs::create_dir_all(&ov).map_err(|e| e.to_string())?;
        for (rel_raw, content_v) in files_obj {
            let norm = normalize_rel(Path::new(rel_raw))?;
            let text = content_v
                .as_str()
                .ok_or_else(|| format!("files['{rel_raw}'] must be a string"))?;
            let dst = ov.join(&norm);
            if let Some(parent) = dst.parent() {
                fs::create_dir_all(parent).map_err(|e| e.to_string())?;
            }
            fs::write(&dst, text.as_bytes()).map_err(|e| e.to_string())?;
        }
        Ok(CandidateSource::Overlay(ov))
    } else if let Some(patch_str) = args.get("patch").and_then(|v| v.as_str()) {
        let pfile = tmp.join("candidate.diff");
        fs::write(&pfile, patch_str.as_bytes()).map_err(|e| e.to_string())?;
        Ok(CandidateSource::UnifiedDiff(pfile))
    } else {
        Err("provide either 'files' (map of path -> content) or 'patch' (unified diff)".into())
    }
}

fn handle_bdiff(repo: &Path, args: &Json, target_dir: Option<&Path>) -> Json {
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let tmp = std::env::temp_dir().join(format!("verso-mcp-bdiff-{}-{nonce}", std::process::id()));
    if let Err(e) = fs::create_dir_all(&tmp) {
        return tool_result(format!("ERROR: temp dir failed: {e}"), true);
    }
    let res = (|| -> Result<Json, String> {
        let source = stage_candidate_from_args(&tmp, args)?;
        let rep = run_bdiff_repo(repo, &source, &[], target_dir)?;
        Ok(tool_result(format_bdiff_report(&rep), !rep.candidate_passed))
    })();
    let _ = fs::remove_dir_all(&tmp);
    match res {
        Ok(v) => v,
        Err(e) => tool_result(format!("ERROR: {e}"), true),
    }
}

#[allow(clippy::too_many_arguments)]
fn handle_patch(
    repo: &Path,
    manifest: &Path,
    args: &Json,
    apply: bool,
    allow_apply: bool,
    receipt_dir: Option<&Path>,
    target_dir: Option<&Path>,
    sign_key: Option<&[u8]>,
) -> Json {
    if apply && !allow_apply {
        return tool_result(
            "REJECT: server started in read-only mode (restart verso mcp with --allow-apply to permit verified commits)".into(),
            true,
        );
    }
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let tmp = std::env::temp_dir().join(format!("verso-mcp-{}-{nonce}", std::process::id()));
    if let Err(e) = fs::create_dir_all(&tmp) {
        return tool_result(format!("ERROR: temp dir failed: {e}"), true);
    }

    let res = (|| -> Result<Json, String> {
        let source = stage_candidate_from_args(&tmp, args)?;
        let out = run_check_with_key(repo, manifest, &source, apply, target_dir, sign_key)?;
        if let Some(rdir) = receipt_dir {
            let _ = fs::create_dir_all(rdir);
            let rpath = rdir.join(format!("{}.json", out.receipt_sha256));
            let _ = fs::write(&rpath, out.receipt_json.to_pretty());
        }
        let report = format!(
            "{}\n--- RECEIPT JSON ---\n{}",
            format_terminal_report(&out),
            out.receipt_json.to_pretty()
        );
        Ok(tool_result(report, !out.accepted))
    })();

    let _ = fs::remove_dir_all(&tmp);
    match res {
        Ok(v) => v,
        Err(e) => tool_result(format!("ERROR: {e}"), true),
    }
}

pub fn serve_stdio(
    repo: &Path,
    manifest: &Path,
    allow_apply: bool,
    receipt_dir: Option<&Path>,
    target_dir: Option<&Path>,
    sign_key: Option<&[u8]>,
) -> Result<(), String> {
    let canon_repo = fs::canonicalize(repo)
        .map_err(|e| format!("invalid repo {}: {e}", repo.display()))?;
    let canon_manifest = fs::canonicalize(manifest)
        .map_err(|e| format!("invalid manifest {}: {e}", manifest.display()))?;
    let _ = VersoManifest::load(&canon_manifest)?;

    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut reader = BufReader::new(stdin.lock());
    let mut writer = stdout.lock();

    while let Some((raw, framing)) =
        read_message(&mut reader).map_err(|e| format!("MCP read error: {e}"))?
    {
        let msg = match crate::json::parse(&raw) {
            Ok(v) => v,
            Err(e) => {
                let _ = write_message(
                    &mut writer,
                    &json_err(Json::Null, -32700, &e.to_string()),
                    framing,
                );
                continue;
            }
        };
        let id = msg.get("id").cloned();
        let method = msg.get("method").and_then(|v| v.as_str()).unwrap_or("");

        let Some(req_id) = id else {
            continue;
        };

        let response = match method {
            "initialize" => {
                let mut caps = BTreeMap::new();
                caps.insert("tools".into(), Json::Obj(BTreeMap::new()));
                let mut info = BTreeMap::new();
                info.insert("name".into(), Json::Str("verso".into()));
                info.insert("version".into(), Json::Str(env!("CARGO_PKG_VERSION").into()));
                let mut res = BTreeMap::new();
                res.insert("protocolVersion".into(), Json::Str("2024-11-05".into()));
                res.insert("capabilities".into(), Json::Obj(caps));
                res.insert("serverInfo".into(), Json::Obj(info));
                json_ok(req_id, Json::Obj(res))
            }
            "ping" => json_ok(req_id, Json::Obj(BTreeMap::new())),
            "tools/list" => json_ok(req_id, tools_schema()),
            "tools/call" => {
                let params = msg.get("params").cloned().unwrap_or(Json::Null);
                let name = params.get("name").and_then(|v| v.as_str()).unwrap_or("");
                let args = params
                    .get("arguments")
                    .cloned()
                    .unwrap_or_else(|| Json::Obj(BTreeMap::new()));

                let result = match name {
                    "verso_policy" => match VersoManifest::load(&canon_manifest) {
                        Ok((m, _)) => {
                            let c = verify_canary();
                            let mut payload = BTreeMap::new();
                            payload.insert("allow_apply".into(), Json::Bool(allow_apply));
                            payload.insert("policy".into(), m.to_policy_json());
                            let mut cm = BTreeMap::new();
                            cm.insert("backend".into(), Json::Str(c.backend));
                            cm.insert("enforced".into(), Json::Bool(c.enforced));
                            cm.insert("detail".into(), Json::Str(c.detail));
                            payload.insert("sandbox_canary".into(), Json::Obj(cm));
                            tool_result(Json::Obj(payload).to_pretty(), false)
                        }
                        Err(e) => tool_result(format!("ERROR: {e}"), true),
                    },
                    "verso_read" => handle_read(&canon_repo, &args),
                    "verso_probe" => handle_probe(&canon_repo, &args, target_dir),
                    "verso_bdiff" => handle_bdiff(&canon_repo, &args, target_dir),
                    "verso_verify_patch" => handle_patch(
                        &canon_repo,
                        &canon_manifest,
                        &args,
                        false,
                        allow_apply,
                        receipt_dir,
                        target_dir,
                        sign_key,
                    ),
                    "verso_apply_patch" => handle_patch(
                        &canon_repo,
                        &canon_manifest,
                        &args,
                        true,
                        allow_apply,
                        receipt_dir,
                        target_dir,
                        sign_key,
                    ),
                    other => tool_result(format!("unknown tool '{other}'"), true),
                };
                json_ok(req_id, result)
            }
            other => json_err(req_id, -32601, &format!("method not found: {other}")),
        };

        write_message(&mut writer, &response, framing)
            .map_err(|e| format!("MCP write error: {e}"))?;
    }
    Ok(())
}
