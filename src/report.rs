//! Standard SARIF 2.1.0 & standalone offline HTML audit report emitters (`report.rs`).
//!
//! Zero external dependencies: exports `verso probe`, `verso bdiff`, and `verso check`
//! outputs directly to GitHub Code Scanning / VS Code SARIF 2.1.0 JSON (`--sarif`) and
//! self-contained offline HTML dashboards (`--html`).

use crate::bdiff::BDiffReport;
use crate::json::Json;
use crate::probe::{ProbeFinding, ProbeReport};
use crate::runner::CheckOutcome;
use std::collections::{BTreeMap, BTreeSet};

fn normalize_sarif_uri(raw: &str) -> String {
    let norm = raw.replace('\\', "/");
    let clean = norm.trim_start_matches("./");
    // Strip temp staging prefixes while preserving repo-relative directory structure
    for marker in ["/workspace/", "/repo/", "/src/", "/include/", "/lib/", "/tests/"] {
        if let Some(idx) = clean.rfind(marker) {
            let tail = match marker {
                "/workspace/" | "/repo/" => &clean[idx + marker.len()..],
                _ => &clean[idx + 1..],
            };
            if !tail.is_empty() {
                return tail.to_string();
            }
        }
    }
    if clean.starts_with('/') {
        std::path::Path::new(clean)
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_else(|| clean.to_string())
    } else {
        clean.to_string()
    }
}

/// Parse optional `file:line:col` location prefix from UBSan/ASan/Python/Zig diagnostics.
fn parse_location_from_detail(detail: &str) -> Option<(String, i64, Option<i64>)> {
    for tok in detail.split_whitespace() {
        let clean = tok.trim_end_matches(':');
        let parts: Vec<&str> = clean.split(':').collect();
        if parts.len() >= 2 {
            let file = parts[0];
            if file.ends_with(".c")
                || file.ends_with(".cpp")
                || file.ends_with(".cc")
                || file.ends_with(".cxx")
                || file.ends_with(".h")
                || file.ends_with(".hpp")
                || file.ends_with(".hh")
                || file.ends_with(".hxx")
                || file.ends_with(".rs")
                || file.ends_with(".py")
                || file.ends_with(".zig")
            {
                if let Ok(line) = parts[1].parse::<i64>() {
                    let col = parts.get(2).and_then(|c| c.parse::<i64>().ok());
                    let uri = normalize_sarif_uri(file);
                    return Some((uri, line.max(1), col.map(|c| c.max(1))));
                }
            }
        }
    }
    None
}

fn rule_short_desc(rule_id: &str) -> &'static str {
    match rule_id {
        "VERSO/SANITIZER_TRAP" => "Sanitizer or runtime safety check trap (UBSan/ASan/ReleaseSafe)",
        "VERSO/RUNTIME_CRASH" => "Unhandled native runtime crash or signal",
        "VERSO/COMPILER_DIVERGENCE" => "Differential divergence across optimization levels or compilers",
        "VERSO/RUST_RELEASE_DIVERGENCE" => "Rust debug vs release optimization or overflow divergence",
        "VERSO/RUST_PANIC" => "Unhandled Rust panic on synthesized input",
        "VERSO/PYTHON_CRASH" => "Unhandled Python runtime exception on synthesized input",
        "VERSO/NON_FINITE_OUTPUT" | "VERSO/NON_FINITE_FLOAT" => "Finite input produced NaN or Inf output",
        "VERSO/BUILD_FAILED" => "Build failed during verification",
        "VERSO/TIMEOUT" => "Execution exceeded configured timeout",
        "VERSO/SCOPE_READ_ONLY" => "Patch modified a host-locked read-only path",
        "VERSO/SCOPE_OUT_OF_BOUNDS" => "Patch modified a path outside manifest writable_paths",
        "VERSO/FORBIDDEN_PATTERN" => "Patch introduced a forbidden code pattern",
        "VERSO/ATOMIC_PAIR_INCOMPLETE" => "Patch modified only one file of an atomic pair",
        _ => "Verso verification gate or zero-test probe finding",
    }
}

fn sarif_result_from_finding(f: &ProbeFinding, fallback_uri: &str) -> Json {
    let mut r = BTreeMap::new();
    r.insert("ruleId".into(), Json::Str(format!("VERSO/{}", f.kind)));
    let level = match f.kind.as_str() {
        "SANITIZER_TRAP"
        | "RUNTIME_CRASH"
        | "COMPILER_DIVERGENCE"
        | "RUST_RELEASE_DIVERGENCE"
        | "RUST_PANIC"
        | "PYTHON_CRASH"
        | "NON_FINITE_OUTPUT"
        | "NON_FINITE_FLOAT" => "error",
        _ => "warning",
    };
    r.insert("level".into(), Json::Str(level.into()));

    let mut msg = BTreeMap::new();
    msg.insert(
        "text".into(),
        Json::Str(format!("[{}] {} :: {}", f.kind, f.input, f.detail)),
    );
    r.insert("message".into(), Json::Obj(msg));

    let (uri, line, col) = parse_location_from_detail(&f.detail)
        .unwrap_or_else(|| (normalize_sarif_uri(fallback_uri), 1, None));
    let mut art = BTreeMap::new();
    art.insert("uri".into(), Json::Str(uri));
    let mut region = BTreeMap::new();
    region.insert("startLine".into(), Json::Int(line));
    if let Some(c) = col {
        region.insert("startColumn".into(), Json::Int(c));
    }
    let mut phys = BTreeMap::new();
    phys.insert("artifactLocation".into(), Json::Obj(art));
    phys.insert("region".into(), Json::Obj(region));
    let mut loc = BTreeMap::new();
    loc.insert("physicalLocation".into(), Json::Obj(phys));
    r.insert("locations".into(), Json::Arr(vec![Json::Obj(loc)]));

    Json::Obj(r)
}

fn wrap_sarif_runs(results: Vec<Json>) -> Json {
    let mut seen_rules = BTreeSet::new();
    let mut rules = Vec::new();
    for res in &results {
        if let Some(rid) = res.get("ruleId").and_then(|v| v.as_str()) {
            if seen_rules.insert(rid.to_string()) {
                let mut desc = BTreeMap::new();
                desc.insert("text".into(), Json::Str(rule_short_desc(rid).into()));
                let mut rule = BTreeMap::new();
                rule.insert("id".into(), Json::Str(rid.to_string()));
                rule.insert("shortDescription".into(), Json::Obj(desc));
                rules.push(Json::Obj(rule));
            }
        }
    }

    let mut driver = BTreeMap::new();
    driver.insert("name".into(), Json::Str("verso".into()));
    driver.insert("version".into(), Json::Str(env!("CARGO_PKG_VERSION").into()));
    driver.insert(
        "informationUri".into(),
        Json::Str("https://symbolonlabs.com/verso".into()),
    );
    driver.insert("rules".into(), Json::Arr(rules));
    let mut tool = BTreeMap::new();
    tool.insert("driver".into(), Json::Obj(driver));

    let mut run = BTreeMap::new();
    run.insert("tool".into(), Json::Obj(tool));
    run.insert("results".into(), Json::Arr(results));

    let mut root = BTreeMap::new();
    root.insert(
        "$schema".into(),
        Json::Str("https://json.schemastore.org/sarif-2.1.0.json".into()),
    );
    root.insert("version".into(), Json::Str("2.1.0".into()));
    root.insert("runs".into(), Json::Arr(vec![Json::Obj(run)]));
    Json::Obj(root)
}

pub fn probe_to_sarif(r: &ProbeReport, fallback_uri: &str) -> Json {
    let results: Vec<Json> = r
        .findings
        .iter()
        .map(|f| sarif_result_from_finding(f, fallback_uri))
        .collect();
    wrap_sarif_runs(results)
}

pub fn check_to_sarif(out: &CheckOutcome, probes: &[&ProbeReport]) -> Json {
    let mut results = Vec::new();
    for reason in &out.reasons {
        let mut r = BTreeMap::new();
        let rule = reason.split(':').next().unwrap_or("GATE_REJECT");
        r.insert("ruleId".into(), Json::Str(format!("VERSO/{rule}")));
        r.insert("level".into(), Json::Str("error".into()));
        let mut msg = BTreeMap::new();
        msg.insert("text".into(), Json::Str(reason.clone()));
        r.insert("message".into(), Json::Obj(msg));
        let uri = match rule {
            "SCOPE_READ_ONLY" | "SCOPE_OUT_OF_BOUNDS" | "FORBIDDEN_PATTERN" => {
                reason.split(':').nth(1).unwrap_or("verso.json")
            }
            _ => "verso.json",
        };
        let mut art = BTreeMap::new();
        art.insert("uri".into(), Json::Str(normalize_sarif_uri(uri)));
        let mut phys = BTreeMap::new();
        phys.insert("artifactLocation".into(), Json::Obj(art));
        let mut loc = BTreeMap::new();
        loc.insert("physicalLocation".into(), Json::Obj(phys));
        r.insert("locations".into(), Json::Arr(vec![Json::Obj(loc)]));
        results.push(Json::Obj(r));
    }
    for pr in probes {
        for f in &pr.findings {
            results.push(sarif_result_from_finding(f, "target"));
        }
    }
    wrap_sarif_runs(results)
}

fn html_esc(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
        .replace('\'', "&#39;")
}

fn html_shell(title: &str, badge_ok: bool, badge_text: &str, body_html: &str) -> String {
    let badge_cls = if badge_ok { "ok" } else { "bad" };
    format!(
        r#"<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>{title}</title>
<style>
:root {{ --bg:#0d0e12; --card:#15171e; --line:#282c38; --fg:#e8ebf2; --muted:#939bb0; --ok:#3be8b0; --bad:#ff5c7c; --acc:#7c8cff; }}
@media (prefers-color-scheme:light) {{ :root {{ --bg:#f7f8fb; --card:#ffffff; --line:#dde1ea; --fg:#151821; --muted:#565f75; --ok:#0b8f64; --bad:#c6284a; --acc:#3b49df; }} }}
* {{ box-sizing:border-box; }}
body {{ margin:0; padding:32px 20px; background:var(--bg); color:var(--fg); font:14px/1.6 -apple-system,BlinkMacSystemFont,"Segoe UI",sans-serif; }}
.wrap {{ max-width:980px; margin:0 auto; }}
header {{ display:flex; justify-content:space-between; align-items:center; gap:16px; border-bottom:1px solid var(--line); padding-bottom:16px; margin-bottom:24px; flex-wrap:wrap; }}
h1 {{ margin:0; font-size:20px; letter-spacing:-0.02em; }}
.meta {{ font:12px/1.4 ui-monospace,SFMono-Regular,Menlo,monospace; color:var(--muted); }}
.badge {{ padding:6px 12px; border-radius:4px; font:600 12px/1 ui-monospace,monospace; letter-spacing:0.06em; }}
.badge.ok {{ background:color-mix(in srgb,var(--ok) 15%,transparent); color:var(--ok); border:1px solid var(--ok); }}
.badge.bad {{ background:color-mix(in srgb,var(--bad) 15%,transparent); color:var(--bad); border:1px solid var(--bad); }}
section {{ background:var(--card); border:1px solid var(--line); border-radius:6px; padding:18px 20px; margin-bottom:18px; }}
h2 {{ margin:0 0 12px; font:600 12px/1.2 ui-monospace,monospace; text-transform:uppercase; letter-spacing:0.08em; color:var(--muted); }}
table {{ width:100%; border-collapse:collapse; font-size:13px; }}
th,td {{ text-align:left; padding:8px 10px; border-bottom:1px solid var(--line); vertical-align:top; }}
th {{ font:600 11px/1.2 ui-monospace,monospace; text-transform:uppercase; color:var(--muted); }}
.mono {{ font-family:ui-monospace,SFMono-Regular,Menlo,monospace; font-size:12px; }}
.pass {{ color:var(--ok); font-weight:600; }}
.fail {{ color:var(--bad); font-weight:600; }}
pre {{ margin:0; padding:14px; background:var(--bg); border:1px solid var(--line); border-radius:4px; overflow-x:auto; font:12px/1.55 ui-monospace,monospace; }}
.bar {{ height:8px; background:var(--line); border-radius:4px; overflow:hidden; margin-top:8px; }}
.bar > span {{ display:block; height:100%; background:var(--ok); }}
</style>
</head>
<body>
<div class="wrap">
<header>
  <div>
    <h1>{title}</h1>
    <div class="meta">VERSO v{version} · Symbolon Labs · Offline Verification Audit Report</div>
  </div>
  <div class="badge {badge_cls}">{badge_text}</div>
</header>
{body_html}
</div>
</body>
</html>
"#,
        title = html_esc(title),
        version = env!("CARGO_PKG_VERSION"),
        badge_cls = badge_cls,
        badge_text = html_esc(badge_text),
        body_html = body_html
    )
}

pub fn probe_to_html(r: &ProbeReport) -> String {
    let mut b = String::new();
    let cov_html = if let Some(ref c) = r.coverage {
        let pct = if c.edges_total > 0 {
            (c.edges_hit as f64) * 100.0 / (c.edges_total as f64)
        } else {
            0.0
        };
        format!(
            "<p class=\"mono\">Coverage: {} / {} ({pct:.1}%) · {} evo mutations · {} corpus seeds</p>",
            c.edges_hit, c.edges_total, c.evo_iters, c.corpus_size
        )
    } else {
        String::new()
    };
    b.push_str(&format!(
        "<section><h2>Summary</h2>\
         <p class=\"mono\">Kind: {} | Functions ({}): {} | Synthesized calls: {} | Sandbox canary: {} | SHA-256: {}</p>\
         {cov_html}</section>",
        html_esc(&r.kind),
        r.functions.len(),
        html_esc(&r.functions.join(", ")),
        r.total_inputs,
        if r.canary_ok { "CANARY 1 1 1" } else { "FAILED" },
        html_esc(&r.report_sha256[..16])
    ));

    b.push_str("<section><h2>Profiles</h2><table><thead><tr><th>Profile</th><th>Build</th><th>Run</th><th>Calls</th><th>Time</th><th>Status</th></tr></thead><tbody>");
    for p in &r.profiles {
        let ok = p.build_exit == 0 && p.run_exit == 0 && !p.timed_out;
        b.push_str(&format!(
            "<tr><td class=\"mono\">{}</td><td class=\"mono\">{}</td><td class=\"mono\">{}</td><td class=\"mono\">{}</td><td class=\"mono\">{}ms</td><td class=\"mono {}\">{}</td></tr>",
            html_esc(&p.name),
            p.build_exit,
            p.run_exit,
            p.calls_completed,
            p.duration_ms,
            if ok { "pass" } else { "fail" },
            if ok { "CLEAN" } else { "TRAP" }
        ));
    }
    b.push_str("</tbody></table></section>");

    b.push_str("<section><h2>Findings (Zero Hand-Written Tests)</h2>");
    if r.findings.is_empty() {
        b.push_str("<p class=\"pass\">No faults detected across all profiles.</p>");
    } else {
        b.push_str("<table><thead><tr><th>Kind</th><th>Function</th><th>Input</th><th>Diagnostic</th></tr></thead><tbody>");
        for f in &r.findings {
            b.push_str(&format!(
                "<tr><td class=\"mono fail\">{}</td><td class=\"mono\">{}</td><td class=\"mono\">{}</td><td class=\"mono\">{}</td></tr>",
                html_esc(&f.kind),
                html_esc(&f.function),
                html_esc(&f.input),
                html_esc(&f.detail)
            ));
        }
        b.push_str("</tbody></table>");
    }
    b.push_str("</section>");

    if let Some(ref rc) = r.repro_c {
        b.push_str(&format!(
            "<section><h2>Auto-Synthesized Standalone Reproducer (verified={}, calls={}/{})</h2><pre>{}</pre></section>",
            r.repro_verified,
            r.repro_calls,
            r.repro_orig_trace,
            html_esc(rc)
        ));
    }

    html_shell(
        &format!("VERSO Zero-Test Probe ({})", r.kind),
        r.passed,
        if r.passed { "CLEAN" } else { "FAULT DETECTED" },
        &b,
    )
}

pub fn bdiff_to_html(r: &BDiffReport) -> String {
    let mut b = String::new();
    b.push_str(&format!(
        "<section><h2>Behavioral Regression Diff ({})</h2>\
         <p class=\"mono\">Functions: {} | Common inputs: {} | Changed: {} | Unchanged: {} | Fault delta: +{} new / -{} fixed / {} persisting | SHA-256: {}</p></section>",
        html_esc(&r.kind),
        html_esc(&r.functions.join(", ")),
        r.common_inputs,
        r.changed_count,
        r.unchanged_count,
        r.new_faults.len(),
        r.fixed_faults.len(),
        r.persisting_faults.len(),
        html_esc(&r.report_sha256[..16])
    ));

    if !r.new_faults.is_empty() || !r.fixed_faults.is_empty() {
        b.push_str("<section><h2>Fault Delta</h2><table><thead><tr><th>Delta</th><th>Kind</th><th>Input</th><th>Detail</th></tr></thead><tbody>");
        for f in &r.new_faults {
            b.push_str(&format!(
                "<tr><td class=\"mono fail\">NEW</td><td class=\"mono\">{}</td><td class=\"mono\">{}</td><td class=\"mono\">{}</td></tr>",
                html_esc(&f.kind),
                html_esc(&f.input),
                html_esc(&f.detail)
            ));
        }
        for f in &r.fixed_faults {
            b.push_str(&format!(
                "<tr><td class=\"mono pass\">FIXED</td><td class=\"mono\">{}</td><td class=\"mono\">{}</td><td class=\"mono\">{}</td></tr>",
                html_esc(&f.kind),
                html_esc(&f.input),
                html_esc(&f.detail)
            ));
        }
        b.push_str("</tbody></table></section>");
    }

    b.push_str("<section><h2>Behavioral Transitions (Base -&gt; Candidate)</h2>");
    if r.changes.is_empty() {
        b.push_str("<p class=\"mono\">All common inputs produced identical outputs.</p>");
    } else {
        b.push_str("<table><thead><tr><th>Input</th><th>Base</th><th>Candidate</th></tr></thead><tbody>");
        for ch in r.changes.iter().take(64) {
            b.push_str(&format!(
                "<tr><td class=\"mono\">{}</td><td class=\"mono\">{}</td><td class=\"mono\">{}</td></tr>",
                html_esc(&ch.input),
                html_esc(&ch.base_output),
                html_esc(&ch.candidate_output)
            ));
        }
        b.push_str("</tbody></table>");
    }
    b.push_str("</section>");

    html_shell(
        &format!("VERSO Behavioral Diff ({})", r.kind),
        r.candidate_passed,
        if r.candidate_passed {
            "CLEAN DELTA"
        } else {
            "REGRESSION"
        },
        &b,
    )
}

pub fn check_to_html(out: &CheckOutcome, probes: &[&ProbeReport]) -> String {
    let mut b = String::new();
    let canary_str = out
        .canary
        .as_ref()
        .map(|c| format!("{} [{}]", c.backend, c.detail))
        .unwrap_or_else(|| "none".into());
    b.push_str(&format!(
        "<section><h2>Gate Summary · {}</h2>\
         <p class=\"mono\">Applied: {} | Sandbox: {} | Receipt SHA-256: {}</p>\
         <p class=\"mono\">Changes: {}</p></section>",
        html_esc(&out.project),
        out.applied,
        html_esc(&canary_str),
        html_esc(&out.receipt_sha256),
        html_esc(&out.changed_files.join(", "))
    ));

    if !out.profiles.is_empty() {
        b.push_str("<section><h2>Manifest Profiles</h2><table><thead><tr><th>Profile</th><th>Sandbox</th><th>Build</th><th>Run</th><th>Time</th><th>Status</th></tr></thead><tbody>");
        for p in &out.profiles {
            b.push_str(&format!(
                "<tr><td class=\"mono\">{}</td><td class=\"mono\">{}</td><td class=\"mono\">{}</td><td class=\"mono\">{}</td><td class=\"mono\">{}ms</td><td class=\"mono {}\">{}</td></tr>",
                html_esc(&p.name),
                if p.sandbox { format!("yes ({})", p.sandboxed_binaries) } else { "no".into() },
                p.build_exit.map(|x| x.to_string()).unwrap_or_else(|| "-".into()),
                p.run_exit.map(|x| x.to_string()).unwrap_or_else(|| "-".into()),
                p.duration_ms,
                if p.passed { "pass" } else { "fail" },
                if p.passed { "PASS" } else { "FAIL" }
            ));
        }
        b.push_str("</tbody></table></section>");
    }

    if !out.reasons.is_empty() {
        b.push_str("<section><h2>Rejection Reasons</h2><pre>");
        b.push_str(&html_esc(&out.reasons.join("\n")));
        b.push_str("</pre></section>");
    }

    for pr in probes {
        b.push_str(&format!(
            "<section><h2>Zero-Test Probe ({})</h2><p class=\"mono\">Verdict: {} | Findings: {}</p>",
            html_esc(&pr.kind),
            if pr.passed { "CLEAN" } else { "FAULT_DETECTED" },
            pr.findings.len()
        ));
        if !pr.findings.is_empty() {
            b.push_str("<table><thead><tr><th>Kind</th><th>Function</th><th>Input</th><th>Diagnostic</th></tr></thead><tbody>");
            for f in &pr.findings {
                b.push_str(&format!(
                    "<tr><td class=\"mono fail\">{}</td><td class=\"mono\">{}</td><td class=\"mono\">{}</td><td class=\"mono\">{}</td></tr>",
                    html_esc(&f.kind),
                    html_esc(&f.function),
                    html_esc(&f.input),
                    html_esc(&f.detail)
                ));
            }
            b.push_str("</tbody></table>");
        }
        b.push_str("</section>");
    }

    let ok = out.accepted && probes.iter().all(|p| p.passed);
    html_shell(
        &format!("VERSO Gate · {}", out.project),
        ok,
        if ok { "ACCEPT" } else { "REJECT" },
        &b,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sarif_preserves_repo_relative_paths_zig_ext_and_populates_rules() {
        let rep = ProbeReport {
            kind: "zig".into(),
            functions: vec!["calc".into()],
            total_inputs: 10,
            coverage: None,
            profiles: vec![],
            findings: vec![
                ProbeFinding {
                    function: "calc".into(),
                    kind: "SANITIZER_TRAP".into(),
                    input: "calc(1)".into(),
                    detail: "/tmp/verso-cage-123/workspace/src/math/calc.zig:42:9: runtime error: overflow".into(),
                },
                ProbeFinding {
                    function: "calc".into(),
                    kind: "NON_FINITE_FLOAT".into(),
                    input: "calc(0)".into(),
                    detail: "produced NAN".into(),
                },
            ],
            repro_c: None,
            repro_verified: false,
            repro_calls: 0,
            repro_orig_trace: 0,
            passed: false,
            canary_ok: true,
            report_sha256: "a".repeat(64),
        };
        let sarif = probe_to_sarif(&rep, "src/math/calc.zig");
        let pretty = sarif.to_pretty();
        assert!(pretty.contains("\"uri\": \"src/math/calc.zig\""), "{pretty}");
        assert!(pretty.contains("\"startLine\": 42"), "{pretty}");
        assert!(pretty.contains("\"rules\": ["), "{pretty}");
        assert!(pretty.contains("\"id\": \"VERSO/SANITIZER_TRAP\""), "{pretty}");
        assert!(pretty.contains("\"id\": \"VERSO/NON_FINITE_FLOAT\""), "{pretty}");
    }
}
