//! Terminal and JSON formatters for zero-test probe reports.

use super::ProbeReport;
use crate::json::Json;
use std::collections::BTreeMap;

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
