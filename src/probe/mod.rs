//! Zero-test coverage-guided evolutionary + differential probe synthesizer (`verso probe`).
//!
//! Modularized architecture:
//! - `c_parse`: C/C++ signature parsing, API macro unwrapping, pattern classification, call emission
//! - `c_driver`: coverage-guided evolutionary harness, 10x crash-ring, deterministic boundary grid
//! - `c_run`: Clang / `zig cc` / dual-compiler orchestration, trace parsing, finding classification
//! - `rust_probe`: Rust `pub fn` & stateful `impl` synthesis with OS-sandboxed `cargo test --no-run`
//! - `format`: terminal and JSON report formatting

mod c_driver;
mod c_graph;
mod c_parse;
mod c_run;
mod format;
mod rust_probe;

pub(crate) use c_graph::{
    build_handle_graphs, emit_handle_graph_repro, HandleGraph, HgStep,
};
pub(crate) use c_parse::{
    c_type_str, mine_c_typedefs, parse_c_all_functions_with_typedefs,
};
pub use c_parse::parse_c_functions;
pub(crate) use c_run::{
    collect_c_read_dirs, compile_c_sandboxed, extract_stderr_diagnostic, parse_probe_stream,
    trim_tail,
};
pub use c_run::{run_c_probe, run_c_probe_with_backend, CcBackend};
pub use format::{format_probe_report, probe_to_json};
pub use rust_probe::{
    parse_rust_assoc_functions, parse_rust_functions, parse_rust_impls, run_rust_probe,
    run_rust_probe_filtered,
};
pub(crate) use rust_probe::resolve_rust_file_exports;

use std::collections::BTreeMap;
use std::sync::atomic::AtomicU64;


pub(super) static PROBE_SEQ: AtomicU64 = AtomicU64::new(1);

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
    /// Named mutable opaque C handle (`Foo *`, `struct foo *`, or pointer-typedef like `re_t`).
    HandlePtr {
        name: String,
        is_struct: bool,
        is_ptr_typedef: bool,
    },
    /// Named const opaque C handle (`const Foo *`, `const struct foo *`).
    ConstHandlePtr {
        name: String,
        is_struct: bool,
        is_ptr_typedef: bool,
    },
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
    pub is_extern_c: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RustType {
    Bool,
    Char,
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
    ByteMutSlice,
    I32Slice,
    UsizeSlice,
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
    pub fallible: bool,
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
pub(super) enum EvoInput {
    Buf(Vec<u8>),
    Str(Vec<u8>),
    DualStr(Vec<u8>, Vec<u8>),
    DualBuf(Vec<u8>, Vec<u8>),
    BufScalar(Vec<u8>, i64),
    SrcDstCap(Vec<u8>, usize),
    Scalars(Vec<i64>),
}

