//! Manifest schema (`verso.json`) and smart repository auto-detection (`verso init`).

use crate::json::Json;
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

#[derive(Debug, Clone)]
pub struct BuildProfile {
    pub name: String,
    pub build_cmd: Vec<String>,
    pub run_cmd: Vec<String>,
    pub env: BTreeMap<String, String>,
    pub sandbox: bool,
    pub sandbox_read_dirs: Vec<String>,
    pub differential_group: Option<String>,
    pub timeout_secs: u64,
}

#[derive(Debug, Clone)]
pub struct VersoManifest {
    pub schema_version: i64,
    pub project: String,
    pub kind: String,
    pub writable_paths: Vec<String>,
    pub read_only_paths: Vec<String>,
    pub atomic_pairs: Vec<[String; 2]>,
    pub forbidden_patterns: Vec<String>,
    pub max_files_changed: Option<usize>,
    pub max_diff_lines: Option<usize>,
    pub ignore_dirs: Vec<String>,
    pub profiles: Vec<BuildProfile>,
}

impl VersoManifest {
    pub fn load(path: &Path) -> Result<(Self, String), String> {
        let raw = fs::read_to_string(path)
            .map_err(|e| format!("failed to read manifest {}: {e}", path.display()))?;
        let val = crate::json::parse(&raw).map_err(|e| e.to_string())?;
        let manifest = Self::from_json(&val)?;
        Ok((manifest, raw))
    }

    pub fn from_json(v: &Json) -> Result<Self, String> {
        let schema_version = v
            .get("schema_version")
            .and_then(|x| x.as_i64())
            .unwrap_or(1);
        if schema_version != 1 {
            return Err(format!("unsupported schema_version: {schema_version}"));
        }
        let project = req_str(v, "project")?;
        let kind = req_str(v, "kind")?;
        if kind != "c" && kind != "rust" && kind != "generic" {
            return Err(format!(
                "unsupported project kind '{kind}' (expected c, rust, or generic)"
            ));
        }
        let writable_paths = opt_str_list(v, "writable_paths")?;
        let read_only_paths = opt_str_list(v, "read_only_paths")?;
        let forbidden_patterns = opt_str_list(v, "forbidden_patterns")?;
        let mut ignore_dirs = opt_str_list(v, "ignore_dirs")?;
        if ignore_dirs.is_empty() {
            ignore_dirs = vec![
                ".git".into(),
                "target".into(),
                "node_modules".into(),
                "__pycache__".into(),
                ".verso-work".into(),
                ".verso-receipts".into(),
            ];
        }

        let mut atomic_pairs = Vec::new();
        if let Some(arr) = v.get("atomic_pairs") {
            let items = arr
                .as_arr()
                .ok_or_else(|| "atomic_pairs must be an array".to_string())?;
            for pair in items {
                let p = pair
                    .as_arr()
                    .ok_or_else(|| "atomic_pairs entries must be 2-element arrays".to_string())?;
                if p.len() != 2 {
                    return Err("atomic_pairs entry must have exactly 2 paths".into());
                }
                let a = p[0]
                    .as_str()
                    .ok_or_else(|| "atomic_pairs path must be string".to_string())?
                    .to_string();
                let b = p[1]
                    .as_str()
                    .ok_or_else(|| "atomic_pairs path must be string".to_string())?
                    .to_string();
                atomic_pairs.push([a, b]);
            }
        }

        let max_files_changed = v
            .get("max_files_changed")
            .and_then(|x| x.as_i64())
            .map(|n| n.max(0) as usize);
        let max_diff_lines = v
            .get("max_diff_lines")
            .and_then(|x| x.as_i64())
            .map(|n| n.max(0) as usize);

        let profiles_json = v
            .get("profiles")
            .and_then(|x| x.as_arr())
            .ok_or_else(|| "manifest requires non-empty 'profiles' array".to_string())?;
        if profiles_json.is_empty() {
            return Err("manifest 'profiles' array cannot be empty".into());
        }

        let mut profiles = Vec::new();
        for p in profiles_json {
            let name = req_str(p, "name")?;
            let build_cmd = opt_str_list(p, "build_cmd")?;
            let run_cmd = opt_str_list(p, "run_cmd")?;
            if build_cmd.is_empty() && run_cmd.is_empty() {
                return Err(format!("profile '{name}' must specify build_cmd or run_cmd"));
            }
            let sandbox = p
                .get("sandbox")
                .and_then(|x| x.as_bool())
                .unwrap_or(!run_cmd.is_empty() || kind == "rust");
            let sandbox_read_dirs = opt_str_list(p, "sandbox_read_dirs")?;
            let differential_group = p
                .get("differential_group")
                .and_then(|x| x.as_str())
                .map(|s| s.to_string());
            let timeout_secs = p
                .get("timeout_secs")
                .and_then(|x| x.as_i64())
                .unwrap_or(30)
                .max(1) as u64;
            let mut env = BTreeMap::new();
            if let Some(eobj) = p.get("env") {
                let map = eobj
                    .as_obj()
                    .ok_or_else(|| format!("profile '{name}' env must be an object"))?;
                for (ek, ev) in map {
                    let s = ev
                        .as_str()
                        .ok_or_else(|| format!("profile '{name}' env.{ek} must be string"))?;
                    env.insert(ek.clone(), s.to_string());
                }
            }
            profiles.push(BuildProfile {
                name,
                build_cmd,
                run_cmd,
                env,
                sandbox,
                sandbox_read_dirs,
                differential_group,
                timeout_secs,
            });
        }

        Ok(Self {
            schema_version,
            project,
            kind,
            writable_paths,
            read_only_paths,
            atomic_pairs,
            forbidden_patterns,
            max_files_changed,
            max_diff_lines,
            ignore_dirs,
            profiles,
        })
    }

    pub fn to_policy_json(&self) -> Json {
        let mut m = BTreeMap::new();
        m.insert("schema_version".into(), Json::Int(self.schema_version));
        m.insert("project".into(), Json::Str(self.project.clone()));
        m.insert("kind".into(), Json::Str(self.kind.clone()));
        m.insert(
            "writable_paths".into(),
            Json::Arr(self.writable_paths.iter().cloned().map(Json::Str).collect()),
        );
        m.insert(
            "read_only_paths".into(),
            Json::Arr(self.read_only_paths.iter().cloned().map(Json::Str).collect()),
        );
        m.insert(
            "atomic_pairs".into(),
            Json::Arr(
                self.atomic_pairs
                    .iter()
                    .map(|[a, b]| Json::Arr(vec![Json::Str(a.clone()), Json::Str(b.clone())]))
                    .collect(),
            ),
        );
        m.insert(
            "forbidden_patterns".into(),
            Json::Arr(
                self.forbidden_patterns
                    .iter()
                    .cloned()
                    .map(Json::Str)
                    .collect(),
            ),
        );
        m.insert(
            "max_files_changed".into(),
            self.max_files_changed
                .map(|n| Json::Int(n as i64))
                .unwrap_or(Json::Null),
        );
        m.insert(
            "max_diff_lines".into(),
            self.max_diff_lines
                .map(|n| Json::Int(n as i64))
                .unwrap_or(Json::Null),
        );
        m.insert(
            "profiles".into(),
            Json::Arr(
                self.profiles
                    .iter()
                    .map(|p| {
                        let mut pm = BTreeMap::new();
                        pm.insert("name".into(), Json::Str(p.name.clone()));
                        pm.insert("sandbox".into(), Json::Bool(p.sandbox));
                        pm.insert(
                            "differential_group".into(),
                            p.differential_group
                                .clone()
                                .map(Json::Str)
                                .unwrap_or(Json::Null),
                        );
                        Json::Obj(pm)
                    })
                    .collect(),
            ),
        );
        Json::Obj(m)
    }

    /// Auto-detect repository kind (`rust` vs `c`) and generate a ready-to-run `verso.json`.
    pub fn auto_init(
        repo: &Path,
        project_override: Option<&str>,
        kind_override: Option<&str>,
    ) -> Result<(String, String), String> {
        let canon = fs::canonicalize(repo)
            .map_err(|e| format!("invalid repo directory {}: {e}", repo.display()))?;
        let project = project_override
            .map(|s| s.to_string())
            .or_else(|| {
                canon
                    .file_name()
                    .map(|n| n.to_string_lossy().into_owned())
            })
            .unwrap_or_else(|| "project".into());

        let detected_kind = if let Some(k) = kind_override {
            k.to_string()
        } else if canon.join("Cargo.toml").is_file() {
            "rust".into()
        } else {
            "c".into()
        };

        if detected_kind == "rust" {
            return Ok(("rust".into(), Self::template_rust(&project)));
        }
        if detected_kind != "c" {
            return Err(format!("unsupported kind '{detected_kind}' (use c or rust)"));
        }

        // Discover C source files under src/ and test files under tests/
        let mut src_c = collect_ext(&canon, "src", "c");
        let mut test_c = collect_ext(&canon, "tests", "c");
        if src_c.is_empty() {
            src_c.push("src/lib.c".into());
        }
        if test_c.is_empty() {
            test_c.push("tests/test_main.c".into());
        }
        let mut all_c = src_c;
        all_c.extend(test_c);
        let c_args = all_c
            .iter()
            .map(|s| format!("\"{s}\""))
            .collect::<Vec<_>>()
            .join(", ");

        let out = format!(
            r#"{{
  "schema_version": 1,
  "project": "{project}",
  "kind": "c",
  "writable_paths": ["src/"],
  "read_only_paths": ["tests/", "verso.json"],
  "atomic_pairs": [],
  "forbidden_patterns": ["system(", "popen(", "execv", "socket("],
  "max_files_changed": 4,
  "max_diff_lines": 250,
  "profiles": [
    {{
      "name": "clang_O0",
      "build_cmd": ["clang", "-std=c11", "-O0", "-Wall", "-Wextra", "-Werror", {c_args}, "-o", ".verso-work/test_O0"],
      "run_cmd": [".verso-work/test_O0"],
      "sandbox": true,
      "differential_group": "oracle",
      "timeout_secs": 15
    }},
    {{
      "name": "clang_O2",
      "build_cmd": ["clang", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", {c_args}, "-o", ".verso-work/test_O2"],
      "run_cmd": [".verso-work/test_O2"],
      "sandbox": true,
      "differential_group": "oracle",
      "timeout_secs": 15
    }},
    {{
      "name": "clang_ubsan_asan",
      "build_cmd": ["clang", "-std=c11", "-O1", "-g", "-fsanitize=undefined,address", "-fno-sanitize-recover=all", "-Wall", "-Wextra", "-Werror", {c_args}, "-o", ".verso-work/test_ubsan"],
      "run_cmd": [".verso-work/test_ubsan"],
      "sandbox": true,
      "differential_group": "oracle",
      "timeout_secs": 20
    }}
  ]
}}
"#
        );
        Ok(("c".into(), out))
    }

    pub fn template_c(project: &str) -> String {
        format!(
            r#"{{
  "schema_version": 1,
  "project": "{project}",
  "kind": "c",
  "writable_paths": ["src/"],
  "read_only_paths": ["tests/", "verso.json"],
  "atomic_pairs": [],
  "forbidden_patterns": ["system(", "popen(", "execv", "socket("],
  "max_files_changed": 4,
  "max_diff_lines": 250,
  "profiles": [
    {{
      "name": "clang_O0",
      "build_cmd": ["clang", "-std=c11", "-O0", "-Wall", "-Wextra", "-Werror", "src/lib.c", "tests/test_main.c", "-o", ".verso-work/test_O0"],
      "run_cmd": [".verso-work/test_O0"],
      "sandbox": true,
      "differential_group": "oracle",
      "timeout_secs": 15
    }},
    {{
      "name": "clang_O2",
      "build_cmd": ["clang", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "src/lib.c", "tests/test_main.c", "-o", ".verso-work/test_O2"],
      "run_cmd": [".verso-work/test_O2"],
      "sandbox": true,
      "differential_group": "oracle",
      "timeout_secs": 15
    }},
    {{
      "name": "clang_ubsan_asan",
      "build_cmd": ["clang", "-std=c11", "-O1", "-g", "-fsanitize=undefined,address", "-fno-sanitize-recover=all", "-Wall", "-Wextra", "-Werror", "src/lib.c", "tests/test_main.c", "-o", ".verso-work/test_ubsan"],
      "run_cmd": [".verso-work/test_ubsan"],
      "sandbox": true,
      "differential_group": "oracle",
      "timeout_secs": 20
    }}
  ]
}}
"#
        )
    }

    pub fn template_rust(project: &str) -> String {
        format!(
            r#"{{
  "schema_version": 1,
  "project": "{project}",
  "kind": "rust",
  "writable_paths": ["src/"],
  "read_only_paths": ["Cargo.toml", "Cargo.lock", "tests/", "verso.json"],
  "atomic_pairs": [],
  "forbidden_patterns": ["unsafe ", "std::process::Command", "std::net::"],
  "max_files_changed": 6,
  "max_diff_lines": 300,
  "profiles": [
    {{
      "name": "cargo_debug_sandboxed",
      "build_cmd": ["cargo", "test", "--no-fail-fast"],
      "run_cmd": [],
      "sandbox": true,
      "timeout_secs": 60
    }},
    {{
      "name": "cargo_release_sandboxed",
      "build_cmd": ["cargo", "test", "--release", "--no-fail-fast"],
      "run_cmd": [],
      "sandbox": true,
      "timeout_secs": 60
    }},
    {{
      "name": "cargo_release_overflow",
      "build_cmd": ["cargo", "test", "--release", "--no-fail-fast"],
      "run_cmd": [],
      "env": {{ "RUSTFLAGS": "-C overflow-checks=on" }},
      "sandbox": true,
      "timeout_secs": 60
    }}
  ]
}}
"#
        )
    }
}

fn collect_ext(root: &Path, sub: &str, ext: &str) -> Vec<String> {
    let dir = root.join(sub);
    let mut out = Vec::new();
    if let Ok(rd) = fs::read_dir(&dir) {
        for e in rd.flatten() {
            let p = e.path();
            if p.is_file() && p.extension().and_then(|s| s.to_str()) == Some(ext) {
                if let Ok(rel) = p.strip_prefix(root) {
                    out.push(rel.to_string_lossy().into_owned());
                }
            }
        }
    }
    out.sort();
    out
}

fn req_str(v: &Json, key: &str) -> Result<String, String> {
    v.get(key)
        .and_then(|x| x.as_str())
        .map(|s| s.to_string())
        .ok_or_else(|| format!("manifest missing string field '{key}'"))
}

fn opt_str_list(v: &Json, key: &str) -> Result<Vec<String>, String> {
    match v.get(key) {
        None => Ok(Vec::new()),
        Some(x) => {
            let arr = x
                .as_arr()
                .ok_or_else(|| format!("manifest field '{key}' must be an array"))?;
            let mut out = Vec::with_capacity(arr.len());
            for item in arr {
                let s = item
                    .as_str()
                    .ok_or_else(|| format!("manifest field '{key}' entries must be strings"))?;
                out.push(s.to_string());
            }
            Ok(out)
        }
    }
}
