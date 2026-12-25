//! C/C++ Handle-Graph Producer-Consumer Lifecycle Synthesizer (`c_graph.rs`).
//!
//! Discovers opaque handle lifecycles (`T *`, `const T *`, `struct T *`, pointer typedefs like `re_t`),
//! infers safe ownership transfer & borrowing semantics, synthesizes a coverage-guided episode-evolving
//! C11/C++17 driver (`trace-pc-guard` + async-signal-safe crash-episode capture), replays coverage-winning
//! episodes across `-O0`/`-O2`/`-O3`/`zig_O2` for compiler-divergence detection, and emits idiomatic
//! compiling multi-call `repro.c` regression tests.

use super::c_parse::{
    c_fmt_expr, c_type_decl, c_type_str, is_c_const_buf, is_c_len_param, is_c_len_ty, is_c_mut_buf,
    is_c_scalar,
};
use super::{CFuncSig, CType, ProbeFinding};
use crate::literals::{c_hex_array, LiteralDict};
use std::collections::{BTreeMap, BTreeSet};

const MAX_OPS_PER_GRAPH: usize = 64;
const HG_MAX_STEPS: usize = 12;

#[derive(Debug, Clone)]
pub(crate) struct HandleTypeMeta {
    pub(crate) name: String,
    pub(crate) used_as_struct: bool,
    pub(crate) used_as_typedef: bool,
    pub(crate) is_ptr_typedef: bool,
}

impl HandleTypeMeta {
    pub(crate) fn c_decl_ptr(&self) -> String {
        if self.is_ptr_typedef {
            self.name.clone()
        } else if self.used_as_typedef {
            format!("{} *", self.name)
        } else {
            format!("struct {} *", self.name)
        }
    }

    pub(crate) fn forward_decl(&self) -> String {
        if self.is_ptr_typedef {
            format!("typedef struct verso_ptr_{0} *{0};", self.name)
        } else if self.used_as_typedef {
            format!("typedef struct {0} {0};", self.name)
        } else {
            format!("struct {0};", self.name)
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum HandleOpKind {
    /// Produces a root handle of type `ret_type` from non-handle args.
    RootProducer { ret_type: usize, is_owned: bool },
    /// 1-arg type projection (`owned T -> view U` where `U != T` and `U` has no root producer).
    DerivedView { in_type: usize, ret_type: usize },
    /// Produces a borrowed handle (cleared immediately after any mutation).
    DerivedChild {
        in_type: usize,
        ret_type: usize,
        is_mutating: bool,
    },
    /// Clones or detaches an independently owned handle of type `ret_type`.
    OwnedClone { in_type: usize, ret_type: usize },
    /// Read-only consumer on `in_type` (optionally comparing with `second_type`).
    ConsumerRead {
        in_type: usize,
        second_type: Option<usize>,
    },
    /// Mutating consumer on `in_type` (invalidates all borrowed handles).
    ConsumerMutate { in_type: usize },
    /// Mutating consumer that takes ownership of a freshly allocated `child_type` handle.
    ConsumerTakeChild {
        in_type: usize,
        child_type: usize,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum HandleArgPattern {
    // RootProducer patterns
    ProdVoid,
    ProdScalar,
    ProdTwoScalars,
    ProdCStr,
    ProdCStrScalar,
    ProdCStrCStr,
    ProdBufLen,
    ProdBufLenScalar,
    ProdCStrOutInt,
    ProdBufLenOutInt,
    /// `(const char*|char*, mut_buf errbuf, len_t errbufsz)` — e.g. `toml_parse(conf, errbuf, errbufsz)`
    ProdCStrMutBufLen,
    // Consumer / Derived patterns (param 0 is the target handle)
    HandleOnly,
    HandleScalar,
    HandleTwoScalars,
    HandleCStr,
    HandleCStrScalar,
    HandleCStrCStr,
    HandleScalarCStr,
    HandleCStrOutInt,
    HandleBufLen,
    HandleBufLenScalar,
    HandleMutBufLen,
    HandleMutBufLenScalar,
    /// `(H, H2)` or `(H, H2, scalar)` — read-only comparison OR 2-arg TakeChild
    HandleTwoHandles { has_scalar: bool },
    /// `(H, const char *, ChildH)` — TakeChild with key (e.g. `AddItemToObject`, `json_object_set_value`)
    HandleCStrChild,
    /// `(H, scalar, ChildH)` — TakeChild with index (e.g. `InsertItemInArray`, `ReplaceItemInArray`)
    HandleScalarChild,
}

#[derive(Debug, Clone)]
pub(crate) struct HandleOp {
    pub(crate) sig: CFuncSig,
    pub(crate) kind: HandleOpKind,
    pub(crate) args: HandleArgPattern,
    pub(crate) clamp_sc0: bool,
    pub(crate) clamp_sc1: bool,
}

#[derive(Debug, Clone)]
pub(crate) struct HandleGraph {
    pub(crate) types: Vec<HandleTypeMeta>,
    pub(crate) ops: Vec<HandleOp>,
    pub(crate) destructors: Vec<Option<CFuncSig>>,
    /// For each type `t`, indices into `ops` that are `RootProducer { ret_type: t, .. }`.
    pub(crate) root_prods_by_type: Vec<Vec<usize>>,
}

impl HandleGraph {
    pub(crate) fn primary_type_name(&self) -> &str {
        self.types
            .iter()
            .enumerate()
            .find(|(i, _)| !self.root_prods_by_type[*i].is_empty())
            .or_else(|| self.types.first().map(|t| (0, t)))
            .map(|(_, t)| t.name.as_str())
            .unwrap_or("handle")
    }

    pub(crate) fn all_function_names(&self) -> Vec<String> {
        let mut names = Vec::new();
        let mut seen = BTreeSet::new();
        for op in &self.ops {
            if seen.insert(op.sig.name.clone()) {
                names.push(op.sig.name.clone());
            }
        }
        for d in self.destructors.iter().flatten() {
            if seen.insert(d.name.clone()) {
                names.push(d.name.clone());
            }
        }
        names
    }
}

/// Concrete decoded step in a Handle-Graph lifecycle episode (for Stage B replay & `ddmin` repro).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct HgStep {
    pub(crate) op_idx: usize,
    pub(crate) slot: u8,
    pub(crate) slot2: u8,
    pub(crate) a: Vec<u8>,
    pub(crate) b: Vec<u8>,
    pub(crate) sc0: i64,
    pub(crate) sc1: i64,
    pub(crate) cap: u16,
}

#[derive(Debug, Clone, Default)]
pub(crate) struct HgParsedStream {
    pub(crate) completed: BTreeMap<usize, (String, String)>,
    pub(crate) evolved_episodes: BTreeMap<usize, Vec<Vec<HgStep>>>,
    pub(crate) crash_graph: Option<usize>,
    pub(crate) crash_step_idx: Option<usize>, // Some(999) means crash inside cleanup destructor
    pub(crate) crash_steps: Vec<HgStep>,
    pub(crate) last_call: Option<String>,
    pub(crate) cov_hit: usize,
    pub(crate) cov_total: usize,
    pub(crate) evo_iters: usize,
    pub(crate) corpus_size: usize,
}

fn handle_info(ty: &CType) -> Option<(&str, bool, bool, bool)> {
    match ty {
        CType::HandlePtr {
            name,
            is_struct,
            is_ptr_typedef,
        } => Some((name.as_str(), false, *is_struct, *is_ptr_typedef)),
        CType::ConstHandlePtr {
            name,
            is_struct,
            is_ptr_typedef,
        } => Some((name.as_str(), true, *is_struct, *is_ptr_typedef)),
        _ => None,
    }
}

fn is_out_int(ty: &CType) -> bool {
    matches!(
        ty,
        CType::U32OutPtr | CType::I32OutPtr | CType::IntOutPtr | CType::SizeOutPtr
    )
}

fn is_unsafe_io_or_hook_name(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    for pat in [
        "_file",
        "to_file",
        "from_file",
        "parse_file",
        "read_file",
        "write_file",
        "save_file",
        "load_file",
        "open_file",
        "tofile",
        "fromfile",
        "parsefile",
        "readfile",
        "writefile",
        "savefile",
        "loadfile",
        "openfile",
        "_fd",
        "socket",
        "connect",
        "listen",
        "popen",
        "system",
        "exec",
        "init_hooks",
        "inithooks",
        "allocation_function",
        "set_alloc",
        "malloc_fn",
        "free_fn",
        "viapointer",
        "via_pointer",
    ] {
        if low.contains(pat) {
            return true;
        }
    }
    false
}

/// Priority score for a 1-arg `(HandlePtr(T))` destructor candidate; `None` if not destructor-like.
fn destructor_priority(sig: &CFuncSig) -> Option<u8> {
    if sig.params.len() != 1 {
        return None;
    }
    let (_, is_const, _, _) = handle_info(&sig.params[0].ty)?;
    if is_const {
        return None;
    }
    // Destructor returns void or a scalar status code (not a handle!)
    if handle_info(&sig.ret).is_some() {
        return None;
    }
    let low = sig.name.to_ascii_lowercase();
    // Exclude item/element/field/buffer deleters or global resets
    for excl in ["item", "elem", "entry", "member", "field", "key", "child", "node", "all"] {
        if low.contains(excl) {
            return None;
        }
    }
    if low.ends_with("_free")
        || low.starts_with("free_")
        || low.ends_with("_delete")
        || low.starts_with("delete_")
        || low.ends_with("_destroy")
        || low.starts_with("destroy_")
        || low.ends_with("free")
        || low.ends_with("delete")
        || low.ends_with("destroy")
    {
        return Some(1);
    }
    if low.contains("free") || low.contains("destroy") || low.contains("delete") {
        return Some(2);
    }
    for kw in [
        "close", "release", "deinit", "fini", "cleanup", "dispose", "unref", "drop",
    ] {
        if low.contains(kw) {
            return Some(3);
        }
    }
    None
}

fn is_non_owned_singleton_name(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    let looks_like_ctor = [
        "create", "new", "init", "make", "alloc", "parse", "load", "decode", "compile", "open",
        "build", "from", "dup", "clone", "copy", "begin", "start",
    ]
    .iter()
    .any(|k| low.contains(k));
    if looks_like_ctor {
        return false;
    }
    ["get_", "current_", "default_", "global_", "instance", "singleton"]
        .iter()
        .any(|k| low.contains(k))
}

fn is_clone_or_detach_name(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    // Exclude reference wrappers and mutator adders
    for excl in [
        "ref", "add", "insert", "append", "push", "set", "put", "replace", "attach",
    ] {
        if low.contains(excl) {
            return false;
        }
    }
    ["dup", "clone", "copy", "detach"]
        .iter()
        .any(|k| low.contains(k))
}

fn is_compare_or_read_two_handle_name(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    ["compare", "equal", "cmp", "diff", "match", "validate", "check", "contains", "same"]
        .iter()
        .any(|k| low.contains(k))
}

fn is_take_child_name(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    for excl in [
        "compare", "equal", "cmp", "diff", "validate", "detach", "remove", "unlink", "delete",
        "erase", "free", "destroy", "find", "get", "has", "is_",
    ] {
        if low.contains(excl) {
            return false;
        }
    }
    [
        "add", "insert", "append", "push", "prepend", "put", "set", "replace", "attach", "adopt",
        "enqueue",
    ]
    .iter()
    .any(|k| low.contains(k))
}

fn is_mutating_op_name(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    [
        "add", "set", "put", "insert", "append", "push", "pop", "prepend", "replace", "remove",
        "delete", "detach", "clear", "reset", "erase", "unlink", "update", "write", "feed",
        "parse", "grow", "shrink", "resize", "reserve", "sort", "reverse", "merge", "minify",
        "inc", "dec", "mut", "modify", "edit", "assign", "swap", "move", "transfer", "apply",
        "consume", "drain", "flush", "finish", "finalize", "compact", "normalize", "trim",
    ]
    .iter()
    .any(|k| low.contains(k))
}

fn is_alloc_hint_param(fn_name: &str, name: &str, ty: &CType) -> bool {
    if matches!(ty, CType::Float | CType::Double | CType::Bool) {
        return false;
    }
    let fn_low = fn_name.to_ascii_lowercase();
    if [
        "resize", "alloc", "reserve", "grow", "shrink", "with_size", "prebuf", "capacity",
    ]
    .iter()
    .any(|k| fn_low.contains(k))
    {
        return true;
    }
    let low = name.to_ascii_lowercase();
    [
        "size", "cap", "buf", "alloc", "reserve", "prebuf", "limit", "depth", "width", "height",
        "maxlen", "max_len", "chunk", "grow", "repeat", "count", "len", "bytes",
    ]
    .iter()
    .any(|k| low.contains(k))
}

fn classify_root_producer_args(sig: &CFuncSig) -> Option<(HandleArgPattern, bool, bool)> {
    let p = &sig.params;
    // Root producers take NO handle params.
    if p.iter().any(|x| handle_info(&x.ty).is_some()) {
        return None;
    }
    match p.len() {
        0 => Some((HandleArgPattern::ProdVoid, false, false)),
        1 if is_c_scalar(&p[0].ty) => {
            let clamp = !matches!(p[0].ty, CType::Float | CType::Double);
            Some((HandleArgPattern::ProdScalar, clamp, false))
        }
        1 if p[0].ty == CType::ConstCharPtr => Some((HandleArgPattern::ProdCStr, false, false)),
        2 if is_c_scalar(&p[0].ty) && is_c_scalar(&p[1].ty) => {
            let c0 = !matches!(p[0].ty, CType::Float | CType::Double);
            let c1 = !matches!(p[1].ty, CType::Float | CType::Double);
            Some((HandleArgPattern::ProdTwoScalars, c0, c1))
        }
        // Check ProdBufLen BEFORE ProdCStrScalar so `(const char *buf, size_t len)` passes `alen`, never a random scalar!
        2 if is_c_const_buf(&p[0].ty)
            && is_c_len_ty(&p[1].ty)
            && (p[0].ty != CType::ConstCharPtr || is_c_len_param(&p[1])) =>
        {
            Some((HandleArgPattern::ProdBufLen, false, false))
        }
        2 if p[0].ty == CType::ConstCharPtr && is_c_scalar(&p[1].ty) => {
            let c0 = !matches!(p[1].ty, CType::Float | CType::Double);
            Some((HandleArgPattern::ProdCStrScalar, c0, false))
        }
        2 if p[0].ty == CType::ConstCharPtr && p[1].ty == CType::ConstCharPtr => {
            Some((HandleArgPattern::ProdCStrCStr, false, false))
        }
        2 if p[0].ty == CType::ConstCharPtr && is_out_int(&p[1].ty) => {
            Some((HandleArgPattern::ProdCStrOutInt, false, false))
        }
        3 if matches!(p[0].ty, CType::ConstCharPtr | CType::CharMutPtr)
            && is_c_mut_buf(&p[1].ty)
            && is_c_len_ty(&p[2].ty) =>
        {
            Some((HandleArgPattern::ProdCStrMutBufLen, false, false))
        }
        3 if is_c_const_buf(&p[0].ty)
            && is_c_len_ty(&p[1].ty)
            && is_c_scalar(&p[2].ty)
            && (p[0].ty != CType::ConstCharPtr || is_c_len_param(&p[1])) =>
        {
            let c0 = !matches!(p[2].ty, CType::Float | CType::Double);
            Some((HandleArgPattern::ProdBufLenScalar, c0, false))
        }
        3 if is_c_const_buf(&p[0].ty)
            && is_c_len_ty(&p[1].ty)
            && is_out_int(&p[2].ty)
            && (p[0].ty != CType::ConstCharPtr || is_c_len_param(&p[1])) =>
        {
            Some((HandleArgPattern::ProdBufLenOutInt, false, false))
        }
        _ => None,
    }
}

/// Intermediate classified op before splitting into connected component graphs.
#[derive(Debug, Clone)]
struct RawOp {
    sig: CFuncSig,
    in_type: Option<String>,
    second_type: Option<String>,
    ret_type: Option<String>,
    in_is_const: bool,
    second_is_const: bool,
    args: HandleArgPattern,
    clamp_sc0: bool,
    clamp_sc1: bool,
}

fn classify_handle_sig(sig: &CFuncSig) -> Option<RawOp> {
    if is_unsafe_io_or_hook_name(&sig.name) {
        return None;
    }
    let ret_h = handle_info(&sig.ret).map(|(n, _, _, _)| n.to_string());
    let param_handles: Vec<(usize, String, bool)> = sig
        .params
        .iter()
        .enumerate()
        .filter_map(|(i, p)| handle_info(&p.ty).map(|(n, c, _, _)| (i, n.to_string(), c)))
        .collect();

    // Case 1: Root Producer (returns handle, no handle params)
    if let Some(rt) = ret_h.clone() {
        if param_handles.is_empty() {
            let (args, clamp_sc0, clamp_sc1) = classify_root_producer_args(sig)?;
            return Some(RawOp {
                sig: sig.clone(),
                in_type: None,
                second_type: None,
                ret_type: Some(rt),
                in_is_const: false,
                second_is_const: false,
                args,
                clamp_sc0,
                clamp_sc1,
            });
        }
    }

    // Case 2: Consumer / Derived op (param 0 must be a handle)
    let &(0, ref in_ty, in_const) = param_handles.first()? else {
        return None;
    };
    let p = &sig.params;

    // Only allow 1 handle (param 0) or 2 handles (param 0 + param 1 or param 2)
    if param_handles.len() > 2 {
        return None;
    }

    if param_handles.len() == 2 {
        let (h2_idx, ref h2_ty, h2_const) = param_handles[1];
        if h2_idx == 1 && (p.len() == 2 || (p.len() == 3 && is_c_scalar(&p[2].ty))) {
            let clamp_sc0 = p
                .get(2)
                .map(|x| is_alloc_hint_param(&sig.name, &x.name, &x.ty))
                .unwrap_or(false);
            return Some(RawOp {
                sig: sig.clone(),
                in_type: Some(in_ty.clone()),
                second_type: Some(h2_ty.clone()),
                ret_type: ret_h,
                in_is_const: in_const,
                second_is_const: h2_const,
                args: HandleArgPattern::HandleTwoHandles {
                    has_scalar: p.len() == 3,
                },
                clamp_sc0,
                clamp_sc1: false,
            });
        }
        if h2_idx == 2 && p.len() == 3 && p[1].ty == CType::ConstCharPtr {
            return Some(RawOp {
                sig: sig.clone(),
                in_type: Some(in_ty.clone()),
                second_type: Some(h2_ty.clone()),
                ret_type: ret_h,
                in_is_const: in_const,
                second_is_const: h2_const,
                args: HandleArgPattern::HandleCStrChild,
                clamp_sc0: false,
                clamp_sc1: false,
            });
        }
        if h2_idx == 2 && p.len() == 3 && is_c_scalar(&p[1].ty) {
            return Some(RawOp {
                sig: sig.clone(),
                in_type: Some(in_ty.clone()),
                second_type: Some(h2_ty.clone()),
                ret_type: ret_h,
                in_is_const: in_const,
                second_is_const: h2_const,
                args: HandleArgPattern::HandleScalarChild,
                clamp_sc0: is_alloc_hint_param(&sig.name, &p[1].name, &p[1].ty),
                clamp_sc1: false,
            });
        }
        return None;
    }

    // Exactly 1 handle at param 0
    let (args, clamp_sc0, clamp_sc1) = match p.len() {
        1 => (HandleArgPattern::HandleOnly, false, false),
        2 if is_c_scalar(&p[1].ty) => (
            HandleArgPattern::HandleScalar,
            is_alloc_hint_param(&sig.name, &p[1].name, &p[1].ty),
            false,
        ),
        2 if p[1].ty == CType::ConstCharPtr => (HandleArgPattern::HandleCStr, false, false),
        3 if is_c_scalar(&p[1].ty) && is_c_scalar(&p[2].ty) => (
            HandleArgPattern::HandleTwoScalars,
            is_alloc_hint_param(&sig.name, &p[1].name, &p[1].ty),
            is_alloc_hint_param(&sig.name, &p[2].name, &p[2].ty),
        ),
        // Check HandleBufLen BEFORE HandleCStrScalar so `(H, const char *buf, int bufSize)` passes `alen`!
        3 if is_c_const_buf(&p[1].ty)
            && is_c_len_ty(&p[2].ty)
            && (p[1].ty != CType::ConstCharPtr || is_c_len_param(&p[2])) =>
        {
            (HandleArgPattern::HandleBufLen, false, false)
        }
        3 if p[1].ty == CType::ConstCharPtr && is_c_scalar(&p[2].ty) => (
            HandleArgPattern::HandleCStrScalar,
            is_alloc_hint_param(&sig.name, &p[2].name, &p[2].ty),
            false,
        ),
        3 if p[1].ty == CType::ConstCharPtr && p[2].ty == CType::ConstCharPtr => {
            (HandleArgPattern::HandleCStrCStr, false, false)
        }
        3 if is_c_scalar(&p[1].ty) && p[2].ty == CType::ConstCharPtr => (
            HandleArgPattern::HandleScalarCStr,
            is_alloc_hint_param(&sig.name, &p[1].name, &p[1].ty),
            false,
        ),
        3 if p[1].ty == CType::ConstCharPtr && is_out_int(&p[2].ty) => {
            (HandleArgPattern::HandleCStrOutInt, false, false)
        }
        3 if is_c_mut_buf(&p[1].ty) && is_c_len_ty(&p[2].ty) => {
            (HandleArgPattern::HandleMutBufLen, false, false)
        }
        4 if is_c_const_buf(&p[1].ty)
            && is_c_len_ty(&p[2].ty)
            && is_c_scalar(&p[3].ty)
            && (p[1].ty != CType::ConstCharPtr || is_c_len_param(&p[2])) =>
        {
            (
                HandleArgPattern::HandleBufLenScalar,
                is_alloc_hint_param(&sig.name, &p[3].name, &p[3].ty),
                false,
            )
        }
        4 if is_c_mut_buf(&p[1].ty) && is_c_len_ty(&p[2].ty) && is_c_scalar(&p[3].ty) => (
            HandleArgPattern::HandleMutBufLenScalar,
            is_alloc_hint_param(&sig.name, &p[3].name, &p[3].ty),
            false,
        ),
        _ => return None,
    };

    Some(RawOp {
        sig: sig.clone(),
        in_type: Some(in_ty.clone()),
        second_type: None,
        ret_type: ret_h,
        in_is_const: in_const,
        second_is_const: false,
        args,
        clamp_sc0,
        clamp_sc1,
    })
}

/// Build connected opaque-handle lifecycle graphs from all parsed non-static C/C++ signatures.
pub(crate) fn build_handle_graphs(all_sigs: &[CFuncSig]) -> Vec<HandleGraph> {
    // 1. Collect metadata for every handle type appearing anywhere in `all_sigs`.
    let mut type_meta: BTreeMap<String, HandleTypeMeta> = BTreeMap::new();
    let mut record_ty = |ty: &CType| {
        if let Some((name, _, is_struct, is_ptr_typedef)) = handle_info(ty) {
            let entry = type_meta
                .entry(name.to_string())
                .or_insert_with(|| HandleTypeMeta {
                    name: name.to_string(),
                    used_as_struct: false,
                    used_as_typedef: false,
                    is_ptr_typedef: false,
                });
            if is_ptr_typedef {
                entry.is_ptr_typedef = true;
            } else if is_struct {
                entry.used_as_struct = true;
            } else {
                entry.used_as_typedef = true;
            }
        }
    };
    for sig in all_sigs {
        record_ty(&sig.ret);
        for p in &sig.params {
            record_ty(&p.ty);
        }
    }
    if type_meta.is_empty() {
        return Vec::new();
    }

    // 2. Identify canonical destructors per handle type & exclude ALL destructor-like 1-arg ops
    //    from regular consumer ops (preventing mid-episode double-free!).
    let mut best_dtor: BTreeMap<String, (u8, usize, CFuncSig)> = BTreeMap::new();
    let mut dtor_like_names: BTreeSet<String> = BTreeSet::new();
    for sig in all_sigs {
        if let Some(prio) = destructor_priority(sig) {
            dtor_like_names.insert(sig.name.clone());
            if let Some((tname, _, _, _)) = handle_info(&sig.params[0].ty) {
                let key = (prio, sig.name.len());
                let replace = match best_dtor.get(tname) {
                    None => true,
                    Some((ep, el, _)) => key < (*ep, *el),
                };
                if replace {
                    best_dtor.insert(tname.to_string(), (prio, sig.name.len(), sig.clone()));
                }
            }
        }
    }

    // 3. Classify all non-destructor handle signatures into RawOps.
    let mut raw_ops: Vec<RawOp> = Vec::new();
    for sig in all_sigs {
        if dtor_like_names.contains(&sig.name) {
            continue;
        }
        if let Some(rop) = classify_handle_sig(sig) {
            raw_ops.push(rop);
        }
    }

    // 4. Discover which handle types are root-producible and which are reachable via Derived ops.
    let mut root_types: BTreeSet<String> = BTreeSet::new();
    for rop in &raw_ops {
        if rop.in_type.is_none() {
            if let Some(rt) = &rop.ret_type {
                root_types.insert(rt.clone());
            }
        }
    }
    if root_types.is_empty() {
        return Vec::new();
    }

    let mut reachable: BTreeSet<String> = root_types.clone();
    loop {
        let mut added = false;
        for rop in &raw_ops {
            if let (Some(it), Some(rt)) = (&rop.in_type, &rop.ret_type) {
                if reachable.contains(it) && !reachable.contains(rt) {
                    // Only traverse safe 1-handle or root-child ops
                    if rop
                        .second_type
                        .as_ref()
                        .map(|s| reachable.contains(s))
                        .unwrap_or(true)
                    {
                        reachable.insert(rt.clone());
                        added = true;
                    }
                }
            }
        }
        if !added {
            break;
        }
    }

    // Filter out any RawOp referencing unreachable handle types or unsafe 2-handle ops.
    let valid_raw_ops: Vec<RawOp> = raw_ops
        .into_iter()
        .filter(|rop| {
            let in_ok = rop
                .in_type
                .as_ref()
                .map(|t| reachable.contains(t))
                .unwrap_or(true);
            let s2_ok = rop
                .second_type
                .as_ref()
                .map(|t| reachable.contains(t))
                .unwrap_or(true);
            let ret_ok = rop
                .ret_type
                .as_ref()
                .map(|t| reachable.contains(t))
                .unwrap_or(true);
            if !(in_ok && s2_ok && ret_ok) {
                return false;
            }
            // Validate 2-handle ops strictly so we never emit ambiguous ownership/cycle bugs!
            if let Some(s2) = &rop.second_type {
                match rop.args {
                    HandleArgPattern::HandleTwoHandles { .. } => {
                        let is_read = (rop.in_is_const && rop.second_is_const)
                            || is_compare_or_read_two_handle_name(&rop.sig.name);
                        let is_take = !rop.in_is_const
                            && !rop.second_is_const
                            && root_types.contains(s2)
                            && is_take_child_name(&rop.sig.name);
                        is_read || is_take
                    }
                    HandleArgPattern::HandleCStrChild | HandleArgPattern::HandleScalarChild => {
                        !rop.in_is_const
                            && !rop.second_is_const
                            && root_types.contains(s2)
                            && is_take_child_name(&rop.sig.name)
                    }
                    _ => false,
                }
            } else {
                true
            }
        })
        .collect();

    // 5. Partition reachable types into connected components (undirected edges between co-occurring types).
    let mut adj: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for t in &reachable {
        adj.entry(t.clone()).or_default();
    }
    for rop in &valid_raw_ops {
        let mut ts: Vec<&str> = Vec::new();
        if let Some(a) = &rop.in_type {
            ts.push(a);
        }
        if let Some(b) = &rop.second_type {
            ts.push(b);
        }
        if let Some(c) = &rop.ret_type {
            ts.push(c);
        }
        for &a in &ts {
            for &b in &ts {
                if a != b {
                    adj.entry(a.to_string()).or_default().insert(b.to_string());
                }
            }
        }
    }

    let mut visited: BTreeSet<String> = BTreeSet::new();
    let mut graphs: Vec<HandleGraph> = Vec::new();
    for start in &reachable {
        if !visited.insert(start.clone()) {
            continue;
        }
        let mut comp: Vec<String> = Vec::new();
        let mut stack = vec![start.clone()];
        while let Some(u) = stack.pop() {
            comp.push(u.clone());
            if let Some(nbs) = adj.get(&u) {
                for v in nbs {
                    if visited.insert(v.clone()) {
                        stack.push(v.clone());
                    }
                }
            }
        }
        comp.sort();
        // Put root-producible types first for cleaner output
        comp.sort_by_key(|t| (!root_types.contains(t), t.clone()));

        let comp_set: BTreeSet<String> = comp.iter().cloned().collect();
        let tid_map: BTreeMap<String, usize> = comp
            .iter()
            .enumerate()
            .map(|(i, n)| (n.clone(), i))
            .collect();

        let types: Vec<HandleTypeMeta> = comp
            .iter()
            .filter_map(|n| type_meta.get(n).cloned())
            .collect();
        let destructors: Vec<Option<CFuncSig>> = comp
            .iter()
            .map(|n| {
                // Only attach destructor to root-producible types (never destroy borrowed view types!)
                if root_types.contains(n) {
                    best_dtor.get(n).map(|(_, _, s)| s.clone())
                } else {
                    None
                }
            })
            .collect();

        let mut ops: Vec<HandleOp> = Vec::new();
        for rop in &valid_raw_ops {
            let belongs = rop
                .in_type
                .as_ref()
                .or(rop.ret_type.as_ref())
                .map(|t| comp_set.contains(t))
                .unwrap_or(false);
            if !belongs {
                continue;
            }
            let kind = if let Some(in_name) = &rop.in_type {
                let it = tid_map[in_name];
                if let Some(s2_name) = &rop.second_type {
                    let s2 = tid_map[s2_name];
                    let is_read = matches!(rop.args, HandleArgPattern::HandleTwoHandles { .. })
                        && ((rop.in_is_const && rop.second_is_const)
                            || is_compare_or_read_two_handle_name(&rop.sig.name));
                    if is_read {
                        HandleOpKind::ConsumerRead {
                            in_type: it,
                            second_type: Some(s2),
                        }
                    } else {
                        HandleOpKind::ConsumerTakeChild {
                            in_type: it,
                            child_type: s2,
                        }
                    }
                } else if let Some(rt_name) = &rop.ret_type {
                    let rt = tid_map[rt_name];
                    if matches!(rop.args, HandleArgPattern::HandleOnly)
                        && it != rt
                        && root_types.contains(in_name)
                        && !root_types.contains(rt_name)
                    {
                        HandleOpKind::DerivedView {
                            in_type: it,
                            ret_type: rt,
                        }
                    } else if root_types.contains(rt_name) && is_clone_or_detach_name(&rop.sig.name)
                    {
                        HandleOpKind::OwnedClone {
                            in_type: it,
                            ret_type: rt,
                        }
                    } else {
                        let is_mut = !rop.in_is_const && is_mutating_op_name(&rop.sig.name);
                        HandleOpKind::DerivedChild {
                            in_type: it,
                            ret_type: rt,
                            is_mutating: is_mut,
                        }
                    }
                } else {
                    let is_mut = !rop.in_is_const && is_mutating_op_name(&rop.sig.name);
                    if is_mut {
                        HandleOpKind::ConsumerMutate { in_type: it }
                    } else {
                        HandleOpKind::ConsumerRead {
                            in_type: it,
                            second_type: None,
                        }
                    }
                }
            } else {
                let rt = tid_map[rop.ret_type.as_ref().unwrap()];
                let is_owned = !is_non_owned_singleton_name(&rop.sig.name);
                HandleOpKind::RootProducer {
                    ret_type: rt,
                    is_owned,
                }
            };
            ops.push(HandleOp {
                sig: rop.sig.clone(),
                kind,
                args: rop.args.clone(),
                clamp_sc0: rop.clamp_sc0,
                clamp_sc1: rop.clamp_sc1,
            });
        }

        // Prioritize & cap at MAX_OPS_PER_GRAPH so generated drivers stay nimble (<0.5s compile)
        if ops.len() > MAX_OPS_PER_GRAPH {
            ops = prioritize_ops(ops, MAX_OPS_PER_GRAPH);
        }

        let mut root_prods_by_type: Vec<Vec<usize>> = vec![Vec::new(); types.len()];
        for (i, op) in ops.iter().enumerate() {
            if let HandleOpKind::RootProducer { ret_type, .. } = op.kind {
                root_prods_by_type[ret_type].push(i);
            }
        }

        let has_prod = root_prods_by_type.iter().any(|v| !v.is_empty());
        let has_consumer_or_dtor = ops
            .iter()
            .any(|o| !matches!(o.kind, HandleOpKind::RootProducer { .. }))
            || destructors.iter().any(|d| d.is_some());
        if has_prod && has_consumer_or_dtor {
            graphs.push(HandleGraph {
                types,
                ops,
                destructors,
                root_prods_by_type,
            });
        }
    }

    graphs
}

fn prioritize_ops(ops: Vec<HandleOp>, cap: usize) -> Vec<HandleOp> {
    let mut prods = Vec::new();
    let mut views = Vec::new();
    let mut take_child = Vec::new();
    let mut mutators = Vec::new();
    let mut clones = Vec::new();
    let mut derived = Vec::new();
    let mut reads = Vec::new();

    for op in ops {
        match op.kind {
            HandleOpKind::RootProducer { .. } => prods.push(op),
            HandleOpKind::DerivedView { .. } => views.push(op),
            HandleOpKind::ConsumerTakeChild { .. } => take_child.push(op),
            HandleOpKind::ConsumerMutate { .. } => mutators.push(op),
            HandleOpKind::OwnedClone { .. } => clones.push(op),
            HandleOpKind::DerivedChild { .. } => derived.push(op),
            HandleOpKind::ConsumerRead { .. } => reads.push(op),
        }
    }
    let mut out = Vec::with_capacity(cap);
    // Keep up to 16 producers and all DerivedViews first
    for op in prods.into_iter().take(16) {
        if out.len() < cap {
            out.push(op);
        }
    }
    for op in views {
        if out.len() < cap {
            out.push(op);
        }
    }
    // Interleave remaining categories round-robin for balanced API coverage
    let mut buckets = [
        take_child.into_iter(),
        mutators.into_iter(),
        clones.into_iter(),
        derived.into_iter(),
        reads.into_iter(),
    ];
    while out.len() < cap {
        let mut any = false;
        for b in &mut buckets {
            if out.len() >= cap {
                break;
            }
            if let Some(op) = b.next() {
                out.push(op);
                any = true;
            }
        }
        if !any {
            break;
        }
    }
    out
}

fn c_scalar_cast_expr(ty: &CType, expr: &str) -> String {
    match ty {
        CType::Bool => format!("(({expr}) != 0)"),
        CType::Float => format!("(float)hg_f64({expr})"),
        CType::Double => format!("hg_f64({expr})"),
        other => format!("({})({expr})", c_type_str(other)),
    }
}

fn c_buf_cast(ty: &CType) -> &'static str {
    match ty {
        CType::ConstCharPtr => "(const char *)",
        CType::ConstU8Ptr => "(const uint8_t *)",
        CType::ConstVoidPtr => "(const void *)",
        CType::CharMutPtr => "(char *)",
        CType::U8MutPtr => "(uint8_t *)",
        CType::VoidMutPtr => "(void *)",
        _ => "",
    }
}

fn c_out_int_decl(ty: &CType, var: &str) -> String {
    match ty {
        CType::U32OutPtr => format!("uint32_t {var} = 0;"),
        CType::I32OutPtr => format!("int32_t {var} = 0;"),
        CType::IntOutPtr => format!("int {var} = 0;"),
        CType::SizeOutPtr => format!("size_t {var} = 0;"),
        _ => format!("int {var} = 0;"),
    }
}

fn c_proto_line(sig: &CFuncSig, is_cpp: bool) -> String {
    let linkage = if is_cpp && sig.is_extern_c {
        "extern \"C\""
    } else {
        "extern"
    };
    let plist = if sig.params.is_empty() {
        "void".to_string()
    } else {
        sig.params
            .iter()
            .map(|p| c_type_decl(&p.ty))
            .collect::<Vec<_>>()
            .join(", ")
    };
    format!("{linkage} {} {}({plist});", c_type_decl(&sig.ret), sig.name)
}

/// Emit C code for calling a `RootProducer` op inside `make_fresh_child` or a step handler.
fn emit_prod_call_expr(op: &HandleOp, a_var: &str, b_var: &str, sc0: &str, sc1: &str) -> (String, String) {
    let p = &op.sig.params;
    let mut setup = String::new();
    let args = match op.args {
        HandleArgPattern::ProdVoid => String::new(),
        HandleArgPattern::ProdScalar => c_scalar_cast_expr(&p[0].ty, sc0),
        HandleArgPattern::ProdTwoScalars => format!(
            "{}, {}",
            c_scalar_cast_expr(&p[0].ty, sc0),
            c_scalar_cast_expr(&p[1].ty, sc1)
        ),
        HandleArgPattern::ProdCStr => {
            setup.push_str(&format!(
                "const char *sa = ep_alloc_cstr({a_var}, alen, ep_strs, &n_ep_strs);"
            ));
            "sa".into()
        }
        HandleArgPattern::ProdCStrScalar => {
            setup.push_str(&format!(
                "const char *sa = ep_alloc_cstr({a_var}, alen, ep_strs, &n_ep_strs);"
            ));
            format!("sa, {}", c_scalar_cast_expr(&p[1].ty, sc0))
        }
        HandleArgPattern::ProdCStrCStr => {
            setup.push_str(&format!(
                "const char *sa = ep_alloc_cstr({a_var}, alen, ep_strs, &n_ep_strs); \
                 const char *sb = ep_alloc_cstr({b_var}, blen, ep_strs, &n_ep_strs);"
            ));
            "sa, sb".into()
        }
        HandleArgPattern::ProdBufLen => {
            if p[0].ty == CType::ConstCharPtr {
                setup.push_str(&format!(
                    "const char *ba = ep_alloc_cstr({a_var}, alen, ep_strs, &n_ep_strs);"
                ));
                format!("ba, ({})alen", c_type_str(&p[1].ty))
            } else {
                setup.push_str(&format!(
                    "uint8_t *ba = ep_alloc_bytes({a_var}, alen, ep_strs, &n_ep_strs);"
                ));
                format!(
                    "{}ba, ({})alen",
                    c_buf_cast(&p[0].ty),
                    c_type_str(&p[1].ty)
                )
            }
        }
        HandleArgPattern::ProdBufLenScalar => {
            if p[0].ty == CType::ConstCharPtr {
                setup.push_str(&format!(
                    "const char *ba = ep_alloc_cstr({a_var}, alen, ep_strs, &n_ep_strs);"
                ));
                format!(
                    "ba, ({})alen, {}",
                    c_type_str(&p[1].ty),
                    c_scalar_cast_expr(&p[2].ty, sc0)
                )
            } else {
                setup.push_str(&format!(
                    "uint8_t *ba = ep_alloc_bytes({a_var}, alen, ep_strs, &n_ep_strs);"
                ));
                format!(
                    "{}ba, ({})alen, {}",
                    c_buf_cast(&p[0].ty),
                    c_type_str(&p[1].ty),
                    c_scalar_cast_expr(&p[2].ty, sc0)
                )
            }
        }
        HandleArgPattern::ProdCStrOutInt => {
            setup.push_str(&format!(
                "const char *sa = ep_alloc_cstr({a_var}, alen, ep_strs, &n_ep_strs); {}",
                c_out_int_decl(&p[1].ty, "ov")
            ));
            "sa, &ov".into()
        }
        HandleArgPattern::ProdBufLenOutInt => {
            if p[0].ty == CType::ConstCharPtr {
                setup.push_str(&format!(
                    "const char *ba = ep_alloc_cstr({a_var}, alen, ep_strs, &n_ep_strs); {}",
                    c_out_int_decl(&p[2].ty, "ov")
                ));
                format!("ba, ({})alen, &ov", c_type_str(&p[1].ty))
            } else {
                setup.push_str(&format!(
                    "uint8_t *ba = ep_alloc_bytes({a_var}, alen, ep_strs, &n_ep_strs); {}",
                    c_out_int_decl(&p[2].ty, "ov")
                ));
                format!(
                    "{}ba, ({})alen, &ov",
                    c_buf_cast(&p[0].ty),
                    c_type_str(&p[1].ty)
                )
            }
        }
        HandleArgPattern::ProdCStrMutBufLen => {
            setup.push_str(&format!(
                "char *sa = ep_alloc_cstr({a_var}, alen, ep_strs, &n_ep_strs); \
                 uint8_t *eb = ep_alloc_mut(256, ep_strs, &n_ep_strs);"
            ));
            format!(
                "{}sa, {}eb, ({})256",
                if p[0].ty == CType::ConstCharPtr {
                    "(const char *)"
                } else {
                    ""
                },
                c_buf_cast(&p[1].ty),
                c_type_str(&p[2].ty)
            )
        }
        _ => String::new(),
    };
    (setup, format!("{}({args})", op.sig.name))
}

/// Generate a standalone C11/C++17 Handle-Graph driver.
/// - `with_cov_evo == true`: Stage A coverage-guided episode evolution with `trace-pc-guard`
///   and async-signal-safe crash-episode dumping (`HCRASH` / `HSTEP`).
/// - `with_cov_evo == false`: Stage B deterministic seed + coverage-winning episode replay
///   emitting `CALL`/`RET` traces for `-O0` vs `-O2` vs `-O3` vs `zig_O2` differential checking.
pub(crate) fn synthesize_handle_graph_driver(
    graphs: &[HandleGraph],
    dict: &LiteralDict,
    with_cov_evo: bool,
    is_cpp: bool,
    replay_episodes: &BTreeMap<usize, Vec<Vec<HgStep>>>,
) -> String {
    let mut s = String::new();
    s.push_str(
        "#define _POSIX_C_SOURCE 200809L\n\
         #include <inttypes.h>\n\
         #include <limits.h>\n\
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

    // 1. Forward declare all handle types (deduplicated across graphs).
    let mut emitted_types = BTreeSet::new();
    for g in graphs {
        for tm in &g.types {
            if emitted_types.insert(tm.name.clone()) {
                s.push_str(&tm.forward_decl());
                s.push('\n');
            }
        }
    }
    s.push('\n');

    // 2. Emit extern prototypes (deduplicated across graphs).
    let mut emitted_protos = BTreeSet::new();
    for g in graphs {
        for op in &g.ops {
            if emitted_protos.insert(op.sig.name.clone()) {
                s.push_str(&c_proto_line(&op.sig, is_cpp));
                s.push('\n');
            }
        }
        for d in g.destructors.iter().flatten() {
            if emitted_protos.insert(d.name.clone()) {
                s.push_str(&c_proto_line(d, is_cpp));
                s.push('\n');
            }
        }
    }

    // 3. Common runtime helpers (header-free NaN/Inf printer, RNG, mined dict, FNV hash, episode struct).
    s.push_str(&format!(
        r#"
static void verso_print_f64(double v) {{
    if (v != v) printf("NAN");
    else if ((v - v) != 0.0) printf("%s", v < 0.0 ? "-INF" : "INF");
    else printf("%.9g", v);
}}

static double hg_f64(int64_t v) {{
    if (v == -999999901LL) return -0.0;
    if (v == -999999902LL) return 1e-6;
    if (v == -999999903LL) return 1e30;
    return (double)v;
}}

static uint64_t fnv1a_bytes(const uint8_t *p, size_t n) {{
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < n; i++) {{ h ^= (uint64_t)p[i]; h *= 1099511628211ULL; }}
    return h;
}}

#define HG_MAX_STEPS {HG_MAX_STEPS}
#define HG_STR_MAX 80
#define HG_MAX_EP_STRS 64

typedef struct {{
    uint16_t op_idx;
    uint8_t  slot;
    uint8_t  slot2;
    uint8_t  alen;
    uint8_t  a[HG_STR_MAX];
    uint8_t  blen;
    uint8_t  b[HG_STR_MAX];
    int64_t  sc0;
    int64_t  sc1;
    uint16_t cap;
}} HgStep;

typedef struct {{
    uint8_t nsteps;
    HgStep  steps[HG_MAX_STEPS];
}} HgEpisode;

static char *ep_alloc_cstr(const uint8_t *src, size_t len, void **arena, size_t *n_arena) {{
    char *p = (char *)malloc(len + 1);
    if (p) {{
        if (len) memcpy(p, src, len);
        p[len] = '\0';
        if (*n_arena < HG_MAX_EP_STRS) arena[(*n_arena)++] = p;
    }}
    return p;
}}

static uint8_t *ep_alloc_bytes(const uint8_t *src, size_t len, void **arena, size_t *n_arena) {{
    uint8_t *p = (uint8_t *)malloc(len ? len : 1);
    if (p) {{
        if (len) memcpy(p, src, len);
        else p[0] = 0;
        if (*n_arena < HG_MAX_EP_STRS) arena[(*n_arena)++] = p;
    }}
    return p;
}}

static uint8_t *ep_alloc_mut(size_t cap, void **arena, size_t *n_arena) {{
    size_t alloc_n = cap ? cap : 1;
    uint8_t *p = (uint8_t *)malloc(alloc_n);
    if (p) {{
        memset(p, 0xA5, alloc_n);
        if (*n_arena < HG_MAX_EP_STRS) arena[(*n_arena)++] = p;
    }}
    return p;
}}

static void print_hex(const uint8_t *b, size_t n) {{
    for (size_t i = 0; i < n; i++) printf("%02x", b[i]);
}}
"#
    ));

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

/* === Async-signal-safe Handle-Graph Crash Episode Ring === */
static HgEpisode g_cur_ep;
static volatile sig_atomic_t g_cur_graph = 0;
static volatile sig_atomic_t g_cur_step = 0;
static volatile sig_atomic_t g_in_cleanup = 0;
static volatile sig_atomic_t g_ep_dumped = 0;

static void rw_str(const char *s) {{
    size_t n = 0; while (s[n]) n++;
    if (n) {{ ssize_t _w = write(1, s, n); (void)_w; }}
}}
static void rw_u64(uint64_t v) {{
    char tmp[32]; int i = 0;
    if (v == 0) {{ tmp[i++] = '0'; }}
    else {{ while (v > 0 && i < 31) {{ tmp[i++] = (char)('0' + (v % 10u)); v /= 10u; }} }}
    char rev[32]; for (int j = 0; j < i; j++) rev[j] = tmp[i - 1 - j];
    ssize_t _w = write(1, rev, (size_t)i); (void)_w;
}}
static void rw_i64(int64_t v) {{
    if (v < 0) {{ rw_str("-"); rw_u64((uint64_t)(-(v + 1)) + 1ULL); }}
    else {{ rw_u64((uint64_t)v); }}
}}
static void rw_hex(const uint8_t *b, size_t n) {{
    static const char H[] = "0123456789abcdef";
    char out[HG_STR_MAX * 2];
    if (n > HG_STR_MAX) n = HG_STR_MAX;
    for (size_t i = 0; i < n; i++) {{
        out[i * 2] = H[(b[i] >> 4) & 0xFu];
        out[i * 2 + 1] = H[b[i] & 0xFu];
    }}
    if (n) {{ ssize_t _w = write(1, out, n * 2); (void)_w; }}
    else {{ rw_str("-"); }}
}}

static void dump_hg_crash_episode(void) {{
    if (g_ep_dumped) return;
    g_ep_dumped = 1;
    uint8_t lim = g_in_cleanup ? g_cur_ep.nsteps : (uint8_t)(g_cur_step + 1);
    if (lim > g_cur_ep.nsteps) lim = g_cur_ep.nsteps;
    if (lim > HG_MAX_STEPS) lim = HG_MAX_STEPS;
    rw_str("HCRASH "); rw_u64((uint64_t)g_cur_graph); rw_str(" ");
    rw_u64(g_in_cleanup ? 999ULL : (uint64_t)g_cur_step); rw_str("\n");
    for (uint8_t i = 0; i < lim; i++) {{
        const HgStep *st = &g_cur_ep.steps[i];
        rw_str("HSTEP "); rw_u64(i); rw_str(" ");
        rw_u64(st->op_idx); rw_str(" ");
        rw_u64(st->slot); rw_str(" ");
        rw_u64(st->slot2); rw_str(" ");
        rw_hex(st->a, st->alen); rw_str(" ");
        rw_hex(st->b, st->blen); rw_str(" ");
        rw_i64(st->sc0); rw_str(" ");
        rw_i64(st->sc1); rw_str(" ");
        rw_u64(st->cap); rw_str("\n");
    }}
}}

static void on_hg_signal(int sig) {{
    dump_hg_crash_episode();
    signal(sig, SIG_DFL);
    raise(sig);
}}

static void install_hg_crash_handlers(void) {{
    signal(SIGABRT, on_hg_signal);
    signal(SIGTRAP, on_hg_signal);
    signal(SIGILL, on_hg_signal);
    signal(SIGFPE, on_hg_signal);
#if !defined(__SANITIZE_ADDRESS__) && !(defined(__has_feature) && __has_feature(address_sanitizer))
    signal(SIGSEGV, on_hg_signal);
    signal(SIGBUS, on_hg_signal);
#endif
}}

static void emit_evo_hep(int gidx, const HgEpisode *ep) {{
    printf("EVO_HEP %d %u", gidx, (unsigned)ep->nsteps);
    for (uint8_t i = 0; i < ep->nsteps && i < HG_MAX_STEPS; i++) {{
        const HgStep *st = &ep->steps[i];
        printf(" | %u,%u,%u,", (unsigned)st->op_idx, (unsigned)st->slot, (unsigned)st->slot2);
        if (st->alen) print_hex(st->a, st->alen); else printf("-");
        printf(",");
        if (st->blen) print_hex(st->b, st->blen); else printf("-");
        printf(",%" PRId64 ",%" PRId64 ",%u", st->sc0, st->sc1, (unsigned)st->cap);
    }}
    printf("\n");
}}
"#
        ));
    }

    // Mined literals + rich structured seeds (JSON, dot-paths, regex, INI/TOML, keys)
    s.push_str("\nstatic const int64_t MINED_INTS[] = { 0");
    for &v in &dict.ints {
        s.push_str(&format!(", {v}LL"));
    }
    s.push_str(&format!(
        " }};\nstatic const size_t N_MINED_INTS = {};\n",
        dict.ints.len() + 1
    ));

    s.push_str("typedef struct { size_t len; uint8_t bytes[32]; } DictStr;\n");
    s.push_str("static const DictStr DICT_STRS[] = {\n    {1, {0x00}},\n");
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
    x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
    rng_state = x;
    return x * 0x2545F4914F6CDD1DULL;
}

static const char *HG_SEED_STRS[] = {
    "", "a", "b", "k", "a.b", "a.b.c", "0", "-1", "true", "false", "null",
    "{}", "[]", "{\"a\":1,\"b\":[true,null,\"x\"]}", "[1,2,3]",
    "{\"a\":{\"b\":{\"c\":42}}}", "/*c*/{\"k\":\"v\"}", "\"\\u0000\"",
    "[[[[[[[[", "\"unterminated", "1e99999", "[a-z]+", "[a-", "a*b?c",
    "key=val\n[sec]\nx=1\n", "a..b", ".a.", "a."
};
static const size_t N_HG_SEED_STRS = sizeof(HG_SEED_STRS) / sizeof(HG_SEED_STRS[0]);

static const int64_t HG_CLAMP_SCALARS[] = { -1, 0, 1, 2, 4, 8, 16, 32, 64, 128, 256 };
static const int64_t HG_GEN_SCALARS[] = {
    -1, 0, 1, 2, 4, 7, 16, 64, 1000, -1000,
    INT32_MIN, INT32_MIN + 1, INT32_MAX - 1, INT32_MAX,
    -999999901LL, -999999902LL, -999999903LL
};
static const uint16_t HG_CAPS[] = { 0, 1, 2, 4, 8, 16, 32, 64, 128, 256, 512 };

#define MAX_STR_CORPUS 64
typedef struct { uint8_t len; uint8_t data[HG_STR_MAX]; } StrBuf;

static int64_t rand_scalar(int clamped) {
    if (clamped) {
        if ((next_u64() & 3u) == 0 && N_MINED_INTS > 1) {
            int64_t v = MINED_INTS[1 + (next_u64() % (N_MINED_INTS - 1))];
            if (v >= -256 && v <= 256) return v;
        }
        return HG_CLAMP_SCALARS[next_u64() % (sizeof(HG_CLAMP_SCALARS)/sizeof(HG_CLAMP_SCALARS[0]))];
    }
    uint64_t r = next_u64() % 10;
    if (r < 6) {
        return HG_GEN_SCALARS[next_u64() % (sizeof(HG_GEN_SCALARS)/sizeof(HG_GEN_SCALARS[0]))];
    } else if (r < 8 && N_MINED_INTS > 1) {
        return MINED_INTS[1 + (next_u64() % (N_MINED_INTS - 1))];
    } else {
        return (int64_t)(int32_t)(next_u64() & 0xFFFFFFFFu);
    }
}

static uint8_t mutate_str_buf(const StrBuf *sc, size_t nsc, uint8_t *out) {
    const StrBuf *base = &sc[next_u64() % nsc];
    uint8_t len = base->len;
    if (len > HG_STR_MAX) len = HG_STR_MAX;
    if (len) memcpy(out, base->data, len);
    int steps = 1 + (int)(next_u64() % 3);
    static const uint8_t INT_BYTES[10] = {'.', '"', '\\', '{', '}', '[', ']', ':', ',', 0x7F};
    for (int k = 0; k < steps; k++) {
        uint64_t op = next_u64() % 7;
        if (op == 0 && len > 0) {
            out[next_u64() % len] ^= (uint8_t)(1u << (next_u64() % 8));
        } else if (op == 1 && len > 0) {
            out[next_u64() % len] = INT_BYTES[next_u64() % 10];
        } else if (op == 2 && len < HG_STR_MAX - 1) {
            size_t pos = next_u64() % (len + 1);
            memmove(out + pos + 1, out + pos, len - pos);
            out[pos] = (uint8_t)(32 + (next_u64() % 95));
            len++;
        } else if (op == 3 && len > 1) {
            size_t pos = next_u64() % len;
            memmove(out + pos, out + pos + 1, len - pos - 1);
            len--;
        } else if (op == 4 && N_DICT_STRS > 1) {
            const DictStr *ds = &DICT_STRS[1 + (next_u64() % (N_DICT_STRS - 1))];
            size_t pos = len ? (next_u64() % (len + 1)) : 0;
            size_t ins = ds->len;
            if (pos + ins > HG_STR_MAX) ins = HG_STR_MAX - pos;
            if (ins) {
                memcpy(out + pos, ds->bytes, ins);
                if (pos + ins > len) len = (uint8_t)(pos + ins);
            }
        } else if (op == 5 && nsc > 1) {
            const StrBuf *other = &sc[next_u64() % nsc];
            if (other->len > 0 && len > 0) {
                size_t cut = next_u64() % len;
                size_t take = other->len;
                if (cut + take > HG_STR_MAX) take = HG_STR_MAX - cut;
                memcpy(out + cut, other->data, take);
                len = (uint8_t)(cut + take);
            }
        } else if (len > 0 && len * 2 <= HG_STR_MAX) {
            memcpy(out + len, out, len);
            len = (uint8_t)(len * 2);
        }
    }
    for (uint8_t i = 0; i < len; i++) {
        if (out[i] == 0) out[i] = 'a';
    }
    return len;
}
"#,
    );

    // 4. Emit per-graph fresh child constructors, episode runner, and fuzzer/replayer!
    for (gidx, g) in graphs.iter().enumerate() {
        // Fresh child helper per root-producible type
        for (tid, prods) in g.root_prods_by_type.iter().enumerate() {
            if prods.is_empty() {
                continue;
            }
            let c_ptr = g.types[tid].c_decl_ptr();
            s.push_str(&format!(
                "\nstatic {c_ptr} hg_g{gidx}_fresh_t{tid}(uint8_t choice, const HgStep *st, void **ep_strs, size_t *n_ep_strs) {{\n\
                 \x20   (void)st; (void)ep_strs; (void)n_ep_strs;\n\
                 \x20   size_t alen = st->blen; size_t blen = st->alen;\n\
                 \x20   (void)alen; (void)blen;\n\
                 \x20   switch (choice % {}u) {{\n",
                prods.len()
            ));
            for (ci, &op_idx) in prods.iter().enumerate() {
                let op = &g.ops[op_idx];
                let (setup, call) = emit_prod_call_expr(op, "st->b", "st->a", "st->sc0", "st->sc1");
                s.push_str(&format!(
                    "        case {ci}u: {{ {setup} return {call}; }}\n"
                ));
            }
            s.push_str("        default: return NULL;\n    }\n}\n");
        }

        // Episode runner function: `hg_run_g{gidx}(const HgEpisode *ep, int emit_diff, size_t base_cid)`
        s.push_str(&format!(
            "\nstatic void hg_run_g{gidx}(const HgEpisode *ep, int emit_diff, size_t base_cid) {{\n\
             \x20   (void)emit_diff; (void)base_cid;\n\
             \x20   void *ep_strs[HG_MAX_EP_STRS];\n\
             \x20   size_t n_ep_strs = 0;\n"
        ));
        for (tid, tm) in g.types.iter().enumerate() {
            let c_ptr = tm.c_decl_ptr();
            s.push_str(&format!(
                "    {c_ptr} owned_{tid}[4] = {{NULL, NULL, NULL, NULL}};\n\
                 \x20   size_t n_owned_{tid} = 0;\n\
                 \x20   {c_ptr} view_{tid} = NULL;\n\
                 \x20   {c_ptr} borrowed_{tid} = NULL;\n\
                 \x20   (void)owned_{tid}; (void)n_owned_{tid}; (void)view_{tid}; (void)borrowed_{tid};\n"
            ));
        }

        if with_cov_evo {
            s.push_str(&format!(
                "    g_cur_graph = {gidx};\n\
                 \x20   g_in_cleanup = 0;\n\
                 \x20   g_cur_ep = *ep;\n"
            ));
        }

        s.push_str(
            "    for (uint8_t si = 0; si < ep->nsteps && si < HG_MAX_STEPS; si++) {\n\
             \x20       const HgStep *st = &ep->steps[si];\n\
             \x20       size_t cid = base_cid + (size_t)si;\n\
             \x20       (void)cid;\n",
        );
        if with_cov_evo {
            s.push_str("        g_cur_step = (sig_atomic_t)si;\n");
        }
        s.push_str("        switch (st->op_idx) {\n");

        // Helper closure to clear all borrowed slots (and view slots if mutating a root type)
        let clear_borrowed_stmt = |also_clear_views: bool| -> String {
            let mut cs = String::new();
            for tid in 0..g.types.len() {
                cs.push_str(&format!("borrowed_{tid} = NULL; "));
                if also_clear_views {
                    cs.push_str(&format!("view_{tid} = NULL; "));
                }
            }
            cs
        };

        for (op_idx, op) in g.ops.iter().enumerate() {
            s.push_str(&format!("            case {op_idx}: {{\n"));
            emit_op_case_body(&mut s, gidx, g, op, &clear_borrowed_stmt);
            s.push_str("                break;\n            }\n");
        }
        s.push_str("            default: break;\n        }\n    }\n");

        // Cleanup: destroy owned handles in LIFO order, THEN free ep_strs!
        if with_cov_evo {
            s.push_str("    g_in_cleanup = 1;\n");
        }
        for (tid, dtor) in g.destructors.iter().enumerate() {
            if let Some(ds) = dtor {
                s.push_str(&format!(
                    "    for (int di = (int)n_owned_{tid} - 1; di >= 0; di--) {{\n\
                     \x20       if (owned_{tid}[di]) {{ (void){}(owned_{tid}[di]); owned_{tid}[di] = NULL; }}\n\
                     \x20   }}\n",
                    ds.name
                ));
            }
        }
        if with_cov_evo {
            s.push_str("    g_in_cleanup = 0;\n");
        }
        s.push_str(
            "    for (size_t fi = 0; fi < n_ep_strs; fi++) free(ep_strs[fi]);\n}\n",
        );

        // Emit per-graph op metadata tables for Stage A episode mutation/generation
        if with_cov_evo {
            emit_graph_evo_tables(&mut s, gidx, g);
        }
    }

    // 5. Emit main()
    s.push_str(
        "\nint main(int argc, char **argv) {\n\
         \x20   setvbuf(stdout, NULL, _IONBF, 0);\n",
    );
    if with_cov_evo {
        s.push_str("    install_hg_crash_handlers();\n");
    }
    s.push_str("    int target = (argc > 1) ? atoi(argv[1]) : -1;\n");

    for (gidx, g) in graphs.iter().enumerate() {
        s.push_str(&format!(
            "    if (target < 0 || target == {gidx}) {{\n\
             \x20       rng_state = 0x9e3779b97f4a7c15ULL ^ (uint64_t)({gidx} + 101);\n"
        ));

        // Deterministic seed episodes (executed in BOTH Stage A and Stage B!)
        let seed_eps = build_seed_episodes(g);
        let base_grid_cid = 50_000_000usize + gidx * 10000;
        if with_cov_evo {
            s.push_str(
                "        StrBuf sc[MAX_STR_CORPUS]; size_t nsc = 0;\n\
                 \x20       for (size_t i = 0; i < N_HG_SEED_STRS && nsc < MAX_STR_CORPUS; i++) {\n\
                 \x20           size_t l = strlen(HG_SEED_STRS[i]); if (l > HG_STR_MAX) l = HG_STR_MAX;\n\
                 \x20           sc[nsc].len = (uint8_t)l; if (l) memcpy(sc[nsc].data, HG_SEED_STRS[i], l); nsc++;\n\
                 \x20       }\n\
                 \x20       for (size_t i = 1; i < N_DICT_STRS && nsc < MAX_STR_CORPUS; i++) {\n\
                 \x20           size_t l = DICT_STRS[i].len; if (l > HG_STR_MAX) l = HG_STR_MAX;\n\
                 \x20           sc[nsc].len = (uint8_t)l; if (l) memcpy(sc[nsc].data, DICT_STRS[i].bytes, l); nsc++;\n\
                 \x20       }\n\
                 \x20       HgEpisode ep_corpus[64]; size_t ep_ccount = 0;\n",
            );
        }

        for (ei, ep) in seed_eps.iter().enumerate() {
            let cid = base_grid_cid + ei * 16;
            s.push_str("        {\n");
            emit_ep_initializer(&mut s, "ep", ep);
            if with_cov_evo {
                s.push_str(&format!(
                    "            g_new_edges = 0;\n\
                     \x20           hg_run_g{gidx}(&ep, 0, {cid}u);\n\
                     \x20           if (g_new_edges > 0 && ep_ccount < 64) ep_corpus[ep_ccount++] = ep;\n"
                ));
            } else {
                s.push_str(&format!("            hg_run_g{gidx}(&ep, 1, {cid}u);\n"));
            }
            s.push_str("        }\n");
        }

        if with_cov_evo {
            s.push_str(&format!(
                "        if (ep_ccount == 0) {{\n\
                 \x20           hg_g{gidx}_random_ep(&ep_corpus[0], sc, nsc);\n\
                 \x20           ep_ccount = 1;\n\
                 \x20       }}\n\
                 \x20       uint64_t t0 = now_ms(); size_t evo_n = 0;\n\
                 \x20       for (size_t it = 0; it < 4000; it++) {{\n\
                 \x20           if ((it & 63u) == 63u && (now_ms() - t0) > 420ULL) break;\n\
                 \x20           HgEpisode cand;\n\
                 \x20           if ((next_u64() % 5u) == 0u) {{\n\
                 \x20               hg_g{gidx}_random_ep(&cand, sc, nsc);\n\
                 \x20           }} else {{\n\
                 \x20               cand = ep_corpus[next_u64() % ep_ccount];\n\
                 \x20               hg_g{gidx}_mutate_ep(&cand, sc, nsc);\n\
                 \x20           }}\n\
                 \x20           g_new_edges = 0;\n\
                 \x20           hg_run_g{gidx}(&cand, 0, 0);\n\
                 \x20           if (g_new_edges > 0) {{\n\
                 \x20               if (ep_ccount < 64) ep_corpus[ep_ccount++] = cand;\n\
                 \x20               for (uint8_t si = 0; si < cand.nsteps && nsc < MAX_STR_CORPUS; si++) {{\n\
                 \x20                   if (cand.steps[si].alen > 0) {{\n\
                 \x20                       sc[nsc].len = cand.steps[si].alen;\n\
                 \x20                       memcpy(sc[nsc].data, cand.steps[si].a, cand.steps[si].alen);\n\
                 \x20                       nsc++;\n\
                 \x20                   }}\n\
                 \x20               }}\n\
                 \x20               emit_evo_hep({gidx}, &cand);\n\
                 \x20           }}\n\
                 \x20           evo_n++;\n\
                 \x20       }}\n\
                 \x20       printf(\"COV {gidx} %u %u %zu %zu\\n\", g_edges_hit, g_total_edges, evo_n, ep_ccount);\n"
            ));
        } else if let Some(evos) = replay_episodes.get(&gidx) {
            for (ei, ep) in evos.iter().take(128).enumerate() {
                let cid = base_grid_cid + 5000 + ei * 16;
                s.push_str("        {\n");
                emit_ep_initializer(&mut s, "ep", ep);
                s.push_str(&format!("            hg_run_g{gidx}(&ep, 1, {cid}u);\n"));
                s.push_str("        }\n");
            }
        }

        s.push_str("    }\n");
    }

    s.push_str("    return 0;\n}\n");
    s
}

fn emit_ep_initializer(s: &mut String, var: &str, steps: &[HgStep]) {
    let n = steps.len().min(HG_MAX_STEPS);
    s.push_str(&format!("            HgEpisode {var};\n"));
    s.push_str(&format!("            memset(&{var}, 0, sizeof({var}));\n"));
    s.push_str(&format!("            {var}.nsteps = {n};\n"));
    for (i, st) in steps.iter().take(n).enumerate() {
        let a_clamped = &st.a[..st.a.len().min(80)];
        let b_clamped = &st.b[..st.b.len().min(80)];
        s.push_str(&format!(
            "            {var}.steps[{i}].op_idx = {}; {var}.steps[{i}].slot = {}; {var}.steps[{i}].slot2 = {}; \
             {var}.steps[{i}].sc0 = {}LL; {var}.steps[{i}].sc1 = {}LL; {var}.steps[{i}].cap = {};\n",
            st.op_idx, st.slot, st.slot2, st.sc0, st.sc1, st.cap
        ));
        if !a_clamped.is_empty() {
            s.push_str(&format!(
                "            {{ static const uint8_t ba[] = {}; {var}.steps[{i}].alen = {}; memcpy({var}.steps[{i}].a, ba, {}); }}\n",
                c_hex_array(a_clamped),
                a_clamped.len(),
                a_clamped.len()
            ));
        }
        if !b_clamped.is_empty() {
            s.push_str(&format!(
                "            {{ static const uint8_t bb[] = {}; {var}.steps[{i}].blen = {}; memcpy({var}.steps[{i}].b, bb, {}); }}\n",
                c_hex_array(b_clamped),
                b_clamped.len(),
                b_clamped.len()
            ));
        }
    }
}

/// Build deterministic seed episodes exercising every reachable producer, view, mutator, and read op.
pub(crate) fn build_seed_episodes(g: &HandleGraph) -> Vec<Vec<HgStep>> {
    let mut eps: Vec<Vec<HgStep>> = Vec::new();
    let seed_json: &[&[u8]] = &[
        b"{\"a\":1,\"b\":[true,null,\"x\"]}",
        b"[1,2,3]",
        b"a.b",
        b"[a-z]+",
        b"",
    ];

    let prod_rank = |op: &HandleOp, hint: Option<&str>| -> u8 {
        let low = op.sig.name.to_ascii_lowercase();
        if let Some(h) = hint {
            if low.contains(h) {
                return 0;
            }
        }
        if low.contains("object") || low.contains("dict") || low.contains("map") {
            1
        } else if low.contains("array") || low.contains("list") || low.contains("vec") {
            2
        } else if low.contains("parse") || low.contains("compile") {
            3
        } else if low.contains("null") || low.contains("false") || low.contains("true") {
            8
        } else if matches!(op.args, HandleArgPattern::ProdVoid) {
            4
        } else if matches!(op.args, HandleArgPattern::ProdCStr) {
            5
        } else {
            6
        }
    };

    // Pick container/parser constructors first (never `CreateNull` when `CreateObject`/`Parse` exist!)
    let pick_prod = |tid: usize, hint: Option<&str>| -> Option<usize> {
        let prods = g.root_prods_by_type.get(tid)?;
        prods
            .iter()
            .copied()
            .min_by_key(|&i| (prod_rank(&g.ops[i], hint), i))
    };

    // Find a DerivedView for any non-root view type `U`
    let mut view_for_type: BTreeMap<usize, (usize, usize)> = BTreeMap::new(); // U -> (in_type T, view_op_idx)
    for (i, op) in g.ops.iter().enumerate() {
        if let HandleOpKind::DerivedView { in_type, ret_type } = op.kind {
            view_for_type.entry(ret_type).or_insert((in_type, i));
        }
    }

    // Helper: create prefix steps producing a valid handle of type `t` (tailored to op name hint!)
    let make_prefix_for = |target_tid: usize, op_name: &str| -> Vec<HgStep> {
        let low_op = op_name.to_ascii_lowercase();
        let hint = if low_op.contains("array") || low_op.contains("list") {
            Some("array")
        } else if low_op.contains("object") || low_op.contains("dict") || low_op.contains("key") {
            Some("object")
        } else if low_op.contains("string") || low_op.contains("str") {
            Some("string")
        } else if low_op.contains("number") || low_op.contains("num") {
            Some("number")
        } else {
            None
        };
        if let Some(pid) = pick_prod(target_tid, hint) {
            let mut prefix = vec![HgStep {
                op_idx: pid,
                slot: 0,
                slot2: 0,
                a: seed_json[0].to_vec(),
                b: b"v".to_vec(),
                sc0: 1,
                sc1: 2,
                cap: 64,
            }];
            // Also seed a parsed JSON/structured root in slot 1 if available (great for deep queries/Compare!)
            if let Some(&parse_pid) = g.root_prods_by_type[target_tid]
                .iter()
                .find(|&&i| i != pid && g.ops[i].sig.name.to_ascii_lowercase().contains("parse"))
            {
                prefix.push(HgStep {
                    op_idx: parse_pid,
                    slot: 1,
                    slot2: 0,
                    a: seed_json[0].to_vec(),
                    b: b"v".to_vec(),
                    sc0: 0,
                    sc1: 0,
                    cap: 64,
                });
            }
            prefix
        } else if let Some(&(in_t, vop)) = view_for_type.get(&target_tid) {
            let view_low = g.ops[vop].sig.name.to_ascii_lowercase();
            let vhint = if view_low.contains("array") {
                Some("array")
            } else if view_low.contains("object") {
                Some("object")
            } else {
                hint
            };
            if let Some(pid) = pick_prod(in_t, vhint) {
                vec![
                    HgStep {
                        op_idx: pid,
                        slot: 0,
                        slot2: 0,
                        a: if vhint == Some("array") {
                            seed_json[1].to_vec()
                        } else {
                            seed_json[0].to_vec()
                        },
                        b: b"v".to_vec(),
                        sc0: 1,
                        sc1: 0,
                        cap: 64,
                    },
                    HgStep {
                        op_idx: vop,
                        slot: 0,
                        slot2: 0,
                        a: Vec::new(),
                        b: Vec::new(),
                        sc0: 0,
                        sc1: 0,
                        cap: 64,
                    },
                ]
            } else {
                Vec::new()
            }
        } else {
            Vec::new()
        }
    };

    // 1. Seed each RootProducer with a couple inputs
    for (op_idx, op) in g.ops.iter().enumerate() {
        if let HandleOpKind::RootProducer { .. } = op.kind {
            for &sbytes in seed_json.iter().take(2) {
                eps.push(vec![HgStep {
                    op_idx,
                    slot: 0,
                    slot2: 0,
                    a: sbytes.to_vec(),
                    b: b"val".to_vec(),
                    sc0: 42,
                    sc1: 1,
                    cap: 64,
                }]);
            }
        }
    }

    // 2. Seed every non-producer op with a clean producer -> [view] -> op episode
    for (op_idx, op) in g.ops.iter().enumerate() {
        let in_t = match op.kind {
            HandleOpKind::RootProducer { .. } => continue,
            HandleOpKind::DerivedView { in_type, .. }
            | HandleOpKind::DerivedChild { in_type, .. }
            | HandleOpKind::OwnedClone { in_type, .. }
            | HandleOpKind::ConsumerRead { in_type, .. }
            | HandleOpKind::ConsumerMutate { in_type }
            | HandleOpKind::ConsumerTakeChild { in_type, .. } => in_type,
        };
        let mut ep = make_prefix_for(in_t, &op.sig.name);
        if ep.is_empty() {
            continue;
        }
        // If 2-handle Compare, ensure a second distinct handle exists in slot 1!
        if let HandleOpKind::ConsumerRead {
            second_type: Some(s2),
            ..
        } = op.kind
        {
            if let Some(pid2) = pick_prod(s2, Some("array")) {
                ep.push(HgStep {
                    op_idx: pid2,
                    slot: 1,
                    slot2: 0,
                    a: seed_json[1].to_vec(),
                    b: b"b".to_vec(),
                    sc0: 7,
                    sc1: 0,
                    cap: 64,
                });
            }
        }
        ep.push(HgStep {
            op_idx,
            slot: 0,
            slot2: 1,
            a: b"a".to_vec(),
            b: b"hello".to_vec(),
            sc0: 1,
            sc1: 1,
            cap: 64,
        });
        // Add a second serialization/read op if available to observe state changes in Stage B
        if let Some((read_idx, _)) = g.ops.iter().enumerate().find(|(_, o)| {
            matches!(
                o.kind,
                HandleOpKind::ConsumerRead {
                    in_type,
                    second_type: None
                } if in_type == in_t
            )
        }) {
            if read_idx != op_idx && ep.len() < HG_MAX_STEPS {
                ep.push(HgStep {
                    op_idx: read_idx,
                    slot: 0,
                    slot2: 0,
                    a: b"a".to_vec(),
                    b: Vec::new(),
                    sc0: 0,
                    sc1: 1,
                    cap: 64,
                });
            }
        }
        eps.push(ep);
    }

    // Cap deterministic seeds at 80 so Stage B stays fast (<1s)
    eps.truncate(80);
    eps
}

fn emit_pick_handle(tid: usize, var: &str, slot_expr: &str, only_owned: bool) -> String {
    if only_owned {
        format!(
            "if (n_owned_{tid} > 0) {var} = owned_{tid}[({slot_expr}) % n_owned_{tid}];"
        )
    } else {
        format!(
            "if (({slot_expr}) == 4 && borrowed_{tid}) {var} = borrowed_{tid};\n\
             \x20               else if (({slot_expr}) == 5 && view_{tid}) {var} = view_{tid};\n\
             \x20               else if (n_owned_{tid} > 0) {var} = owned_{tid}[({slot_expr}) % n_owned_{tid}];\n\
             \x20               else if (view_{tid}) {var} = view_{tid};\n\
             \x20               else if (borrowed_{tid}) {var} = borrowed_{tid};"
        )
    }
}

fn emit_op_case_body<F: Fn(bool) -> String>(
    s: &mut String,
    gidx: usize,
    g: &HandleGraph,
    op: &HandleOp,
    clear_borrowed_stmt: &F,
) {
    let fname = &op.sig.name;
    let p = &op.sig.params;

    match op.kind {
        HandleOpKind::RootProducer { ret_type, is_owned } => {
            let (setup, call) = emit_prod_call_expr(op, "st->a", "st->b", "st->sc0", "st->sc1");
            let c_ptr = g.types[ret_type].c_decl_ptr();
            s.push_str(&format!(
                "                size_t alen = st->alen; size_t blen = st->blen; (void)alen; (void)blen;\n\
                 \x20               {setup}\n\
                 \x20               if (emit_diff) {{ printf(\"CALL %zu {fname}(a=hex:\", cid); print_hex(st->a, st->alen); printf(\", sc0=%\" PRId64 \")\\n\", st->sc0); }}\n\
                 \x20               {c_ptr} r = {call};\n\
                 \x20               if (emit_diff) {{ printf(\"RET %zu %s\\n\", cid, r ? \"PTR\" : \"NULL\"); }}\n\
                 \x20               if (r) {{\n"
            ));
            if is_owned {
                if let Some(dtor) = &g.destructors[ret_type] {
                    s.push_str(&format!(
                        "                    if (n_owned_{ret_type} < 4) owned_{ret_type}[n_owned_{ret_type}++] = r;\n\
                         \x20                   else (void){}(r);\n",
                        dtor.name
                    ));
                } else {
                    s.push_str(&format!(
                        "                    if (n_owned_{ret_type} < 4) owned_{ret_type}[n_owned_{ret_type}++] = r;\n"
                    ));
                }
            } else {
                s.push_str(&format!("                    borrowed_{ret_type} = r;\n"));
            }
            s.push_str("                }\n");
        }
        HandleOpKind::DerivedView { in_type, ret_type } => {
            let in_ptr = g.types[in_type].c_decl_ptr();
            let ret_ptr = g.types[ret_type].c_decl_ptr();
            s.push_str(&format!(
                "                {in_ptr} h = NULL;\n\
                 \x20               {}\n\
                 \x20               if (h) {{\n\
                 \x20                   if (emit_diff) printf(\"CALL %zu {fname}(h)\\n\", cid);\n\
                 \x20                   {ret_ptr} r = {fname}(h);\n\
                 \x20                   if (emit_diff) printf(\"RET %zu %s\\n\", cid, r ? \"PTR\" : \"NULL\");\n\
                 \x20                   if (r) view_{ret_type} = r;\n\
                 \x20               }}\n",
                emit_pick_handle(in_type, "h", "st->slot", true)
            ));
        }
        HandleOpKind::DerivedChild {
            in_type,
            ret_type,
            ..
        }
        | HandleOpKind::OwnedClone { in_type, ret_type } => {
            let is_clone = matches!(op.kind, HandleOpKind::OwnedClone { .. });
            let is_mut = matches!(
                op.kind,
                HandleOpKind::DerivedChild {
                    is_mutating: true,
                    ..
                }
            ) || (is_clone && op.sig.name.to_ascii_lowercase().contains("detach"));
            let in_ptr = g.types[in_type].c_decl_ptr();
            let ret_ptr = g.types[ret_type].c_decl_ptr();
            let (setup, call_args) = emit_consumer_args(op, "h", None);
            s.push_str(&format!(
                "                {in_ptr} h = NULL;\n\
                 \x20               {}\n\
                 \x20               if (h) {{\n\
                 \x20                   size_t alen = st->alen; size_t blen = st->blen; (void)alen; (void)blen;\n\
                 \x20                   {setup}\n\
                 \x20                   if (emit_diff) {{ printf(\"CALL %zu {fname}(h, a=hex:\", cid); print_hex(st->a, st->alen); printf(\", sc0=%\" PRId64 \")\\n\", st->sc0); }}\n\
                 \x20                   {ret_ptr} r = {fname}({call_args});\n\
                 \x20                   if (emit_diff) printf(\"RET %zu %s\\n\", cid, r ? \"PTR\" : \"NULL\");\n",
                emit_pick_handle(in_type, "h", "st->slot", false)
            ));
            if is_mut {
                let clear_views = !g.root_prods_by_type[in_type].is_empty();
                s.push_str(&format!(
                    "                    {}\n",
                    clear_borrowed_stmt(clear_views)
                ));
            }
            if is_clone {
                if let Some(dtor) = &g.destructors[ret_type] {
                    s.push_str(&format!(
                        "                    if (r) {{\n\
                         \x20                       if (n_owned_{ret_type} < 4) owned_{ret_type}[n_owned_{ret_type}++] = r;\n\
                         \x20                       else (void){}(r);\n\
                         \x20                   }}\n",
                        dtor.name
                    ));
                } else {
                    s.push_str(&format!(
                        "                    if (r && n_owned_{ret_type} < 4) owned_{ret_type}[n_owned_{ret_type}++] = r;\n"
                    ));
                }
            } else {
                s.push_str(&format!(
                    "                    if (r) borrowed_{ret_type} = r;\n"
                ));
            }
            s.push_str("                }\n");
        }
        HandleOpKind::ConsumerTakeChild {
            in_type,
            child_type,
        } => {
            let in_ptr = g.types[in_type].c_decl_ptr();
            let ch_ptr = g.types[child_type].c_decl_ptr();
            let clear_views = !g.root_prods_by_type[in_type].is_empty();
            s.push_str(&format!(
                "                {in_ptr} h = NULL;\n\
                 \x20               {}\n\
                 \x20               if (h) {{\n\
                 \x20                   {ch_ptr} child = hg_g{gidx}_fresh_t{child_type}(st->slot2, st, ep_strs, &n_ep_strs);\n\
                 \x20                   if (child) {{\n",
                emit_pick_handle(in_type, "h", "st->slot", false)
            ));
            let call_args = match op.args {
                HandleArgPattern::HandleTwoHandles { has_scalar: false } => "h, child".into(),
                HandleArgPattern::HandleTwoHandles { has_scalar: true } => {
                    format!("h, child, {}", c_scalar_cast_expr(&p[2].ty, "st->sc0"))
                }
                HandleArgPattern::HandleCStrChild => {
                    s.push_str("                        const char *sk = ep_alloc_cstr(st->a, st->alen, ep_strs, &n_ep_strs);\n");
                    "h, sk, child".into()
                }
                HandleArgPattern::HandleScalarChild => {
                    format!("h, {}, child", c_scalar_cast_expr(&p[1].ty, "st->sc0"))
                }
                _ => "h, child".into(),
            };
            s.push_str(&format!(
                "                        if (emit_diff) {{ printf(\"CALL %zu {fname}(h, child, a=hex:\", cid); print_hex(st->a, st->alen); printf(\", sc0=%\" PRId64 \")\\n\", st->sc0); }}\n"
            ));
            if op.sig.ret == CType::Void {
                s.push_str(&format!(
                    "                        {fname}({call_args});\n\
                     \x20                       if (emit_diff) printf(\"RET %zu void\\n\", cid);\n"
                ));
            } else {
                s.push_str(&format!(
                    "                        {} r = {fname}({call_args});\n\
                     \x20                       if (emit_diff) {{ printf(\"RET %zu \", cid); {} printf(\"\\n\"); }}\n\
                     \x20                       (void)r;\n",
                    c_type_decl(&op.sig.ret),
                    c_fmt_expr(&op.sig.ret, "r")
                ));
            }
            s.push_str(&format!(
                "                        {}\n\
                 \x20                   }}\n\
                 \x20               }}\n",
                clear_borrowed_stmt(clear_views)
            ));
        }
        HandleOpKind::ConsumerRead { in_type, .. } | HandleOpKind::ConsumerMutate { in_type } => {
            let is_mut = matches!(op.kind, HandleOpKind::ConsumerMutate { .. });
            let in_ptr = g.types[in_type].c_decl_ptr();
            s.push_str(&format!(
                "                {in_ptr} h = NULL;\n\
                 \x20               {}\n",
                emit_pick_handle(in_type, "h", "st->slot", false)
            ));
            let s2_opt = if let HandleOpKind::ConsumerRead {
                second_type: Some(s2),
                ..
            } = op.kind
            {
                let s2_ptr = g.types[s2].c_decl_ptr();
                s.push_str(&format!(
                    "                {s2_ptr} h2 = NULL;\n\
                     \x20               {}\n",
                    emit_pick_handle(s2, "h2", "st->slot2", false)
                ));
                Some("h2")
            } else {
                None
            };
            let cond = if s2_opt.is_some() { "h && h2" } else { "h" };
            let (setup, call_args) = emit_consumer_args(op, "h", s2_opt);
            let is_mut_buf = matches!(
                op.args,
                HandleArgPattern::HandleMutBufLen | HandleArgPattern::HandleMutBufLenScalar
            ) && matches!(p[1].ty, CType::CharMutPtr | CType::U8MutPtr);
            s.push_str(&format!(
                "                if ({cond}) {{\n\
                 \x20                   size_t alen = st->alen; size_t blen = st->blen; (void)alen; (void)blen;\n\
                 \x20                   {setup}\n\
                 \x20                   if (emit_diff) {{ printf(\"CALL %zu {fname}(h, a=hex:\", cid); print_hex(st->a, st->alen); printf(\", sc0=%\" PRId64 \", cap=%u)\\n\", st->sc0, (unsigned)st->cap); }}\n"
            ));
            if op.sig.ret == CType::Void {
                s.push_str(&format!("                    {fname}({call_args});\n"));
                if is_mut_buf {
                    s.push_str(
                        "                    if (emit_diff) printf(\"RET %zu void:%\" PRIx64 \"\\n\", cid, fnv1a_bytes(mbuf, mcap));\n",
                    );
                } else {
                    s.push_str(
                        "                    if (emit_diff) printf(\"RET %zu void\\n\", cid);\n",
                    );
                }
            } else {
                s.push_str(&format!(
                    "                    {} r = {fname}({call_args});\n",
                    c_type_decl(&op.sig.ret)
                ));
                if is_mut_buf {
                    s.push_str(&format!(
                        "                    if (emit_diff) {{ printf(\"RET %zu \", cid); {} printf(\":%\" PRIx64 \"\\n\", fnv1a_bytes(mbuf, mcap)); }}\n",
                        c_fmt_expr(&op.sig.ret, "r")
                    ));
                } else {
                    s.push_str(&format!(
                        "                    if (emit_diff) {{ printf(\"RET %zu \", cid); {} printf(\"\\n\"); }}\n",
                        c_fmt_expr(&op.sig.ret, "r")
                    ));
                }
                s.push_str("                    (void)r;\n");
            }
            if is_mut {
                let clear_views = !g.root_prods_by_type[in_type].is_empty();
                s.push_str(&format!(
                    "                    {}\n",
                    clear_borrowed_stmt(clear_views)
                ));
            }
            s.push_str("                }\n");
        }
    }
}

fn emit_consumer_args(op: &HandleOp, h_var: &str, h2_var: Option<&str>) -> (String, String) {
    let p = &op.sig.params;
    let mut setup = String::new();
    let args = match op.args {
        HandleArgPattern::HandleOnly => h_var.to_string(),
        HandleArgPattern::HandleScalar => {
            format!("{h_var}, {}", c_scalar_cast_expr(&p[1].ty, "st->sc0"))
        }
        HandleArgPattern::HandleTwoScalars => format!(
            "{h_var}, {}, {}",
            c_scalar_cast_expr(&p[1].ty, "st->sc0"),
            c_scalar_cast_expr(&p[2].ty, "st->sc1")
        ),
        HandleArgPattern::HandleCStr => {
            setup.push_str("const char *sa = ep_alloc_cstr(st->a, alen, ep_strs, &n_ep_strs);");
            format!("{h_var}, sa")
        }
        HandleArgPattern::HandleCStrScalar => {
            setup.push_str("const char *sa = ep_alloc_cstr(st->a, alen, ep_strs, &n_ep_strs);");
            format!("{h_var}, sa, {}", c_scalar_cast_expr(&p[2].ty, "st->sc0"))
        }
        HandleArgPattern::HandleCStrCStr => {
            setup.push_str(
                "const char *sa = ep_alloc_cstr(st->a, alen, ep_strs, &n_ep_strs); \
                 const char *sb = ep_alloc_cstr(st->b, blen, ep_strs, &n_ep_strs);",
            );
            format!("{h_var}, sa, sb")
        }
        HandleArgPattern::HandleScalarCStr => {
            setup.push_str("const char *sa = ep_alloc_cstr(st->a, alen, ep_strs, &n_ep_strs);");
            format!("{h_var}, {}, sa", c_scalar_cast_expr(&p[1].ty, "st->sc0"))
        }
        HandleArgPattern::HandleCStrOutInt => {
            setup.push_str(&format!(
                "const char *sa = ep_alloc_cstr(st->a, alen, ep_strs, &n_ep_strs); {}",
                c_out_int_decl(&p[2].ty, "ov")
            ));
            format!("{h_var}, sa, &ov")
        }
        HandleArgPattern::HandleBufLen => {
            if p[1].ty == CType::ConstCharPtr {
                setup.push_str("const char *ba = ep_alloc_cstr(st->a, alen, ep_strs, &n_ep_strs);");
                format!("{h_var}, ba, ({})alen", c_type_str(&p[2].ty))
            } else {
                setup.push_str("uint8_t *ba = ep_alloc_bytes(st->a, alen, ep_strs, &n_ep_strs);");
                format!(
                    "{h_var}, {}ba, ({})alen",
                    c_buf_cast(&p[1].ty),
                    c_type_str(&p[2].ty)
                )
            }
        }
        HandleArgPattern::HandleBufLenScalar => {
            if p[1].ty == CType::ConstCharPtr {
                setup.push_str("const char *ba = ep_alloc_cstr(st->a, alen, ep_strs, &n_ep_strs);");
                format!(
                    "{h_var}, ba, ({})alen, {}",
                    c_type_str(&p[2].ty),
                    c_scalar_cast_expr(&p[3].ty, "st->sc0")
                )
            } else {
                setup.push_str("uint8_t *ba = ep_alloc_bytes(st->a, alen, ep_strs, &n_ep_strs);");
                format!(
                    "{h_var}, {}ba, ({})alen, {}",
                    c_buf_cast(&p[1].ty),
                    c_type_str(&p[2].ty),
                    c_scalar_cast_expr(&p[3].ty, "st->sc0")
                )
            }
        }
        HandleArgPattern::HandleMutBufLen => {
            setup.push_str(
                "size_t mcap = st->cap; uint8_t *mbuf = ep_alloc_mut(mcap, ep_strs, &n_ep_strs);",
            );
            format!(
                "{h_var}, {}mbuf, ({})mcap",
                c_buf_cast(&p[1].ty),
                c_type_str(&p[2].ty)
            )
        }
        HandleArgPattern::HandleMutBufLenScalar => {
            setup.push_str(
                "size_t mcap = st->cap; uint8_t *mbuf = ep_alloc_mut(mcap, ep_strs, &n_ep_strs);",
            );
            format!(
                "{h_var}, {}mbuf, ({})mcap, {}",
                c_buf_cast(&p[1].ty),
                c_type_str(&p[2].ty),
                c_scalar_cast_expr(&p[3].ty, "st->sc0")
            )
        }
        HandleArgPattern::HandleTwoHandles { has_scalar } => {
            let h2 = h2_var.unwrap_or(h_var);
            if has_scalar {
                format!(
                    "{h_var}, {h2}, {}",
                    c_scalar_cast_expr(&p[2].ty, "st->sc0")
                )
            } else {
                format!("{h_var}, {h2}")
            }
        }
        _ => h_var.to_string(),
    };
    (setup, args)
}

fn emit_graph_evo_tables(s: &mut String, gidx: usize, g: &HandleGraph) {
    let n_ops = g.ops.len();
    let root_ops: Vec<usize> = g
        .ops
        .iter()
        .enumerate()
        .filter(|(_, o)| matches!(o.kind, HandleOpKind::RootProducer { .. }))
        .map(|(i, _)| i)
        .collect();
    let view_ops: Vec<usize> = g
        .ops
        .iter()
        .enumerate()
        .filter(|(_, o)| matches!(o.kind, HandleOpKind::DerivedView { .. }))
        .map(|(i, _)| i)
        .collect();

    s.push_str(&format!("\nstatic const uint8_t HG_G{gidx}_CLAMP0[{n_ops}] = {{"));
    for (i, op) in g.ops.iter().enumerate() {
        if i > 0 {
            s.push(',');
        }
        s.push_str(if op.clamp_sc0 { "1" } else { "0" });
    }
    s.push_str("};\n");
    s.push_str(&format!("static const uint8_t HG_G{gidx}_CLAMP1[{n_ops}] = {{"));
    for (i, op) in g.ops.iter().enumerate() {
        if i > 0 {
            s.push(',');
        }
        s.push_str(if op.clamp_sc1 { "1" } else { "0" });
    }
    s.push_str("};\n");

    s.push_str(&format!(
        "static const uint16_t HG_G{gidx}_PRODS[{}] = {{",
        root_ops.len().max(1)
    ));
    for (i, &idx) in root_ops.iter().enumerate() {
        if i > 0 {
            s.push(',');
        }
        s.push_str(&idx.to_string());
    }
    if root_ops.is_empty() {
        s.push('0');
    }
    s.push_str(&format!(
        "}};\nstatic const size_t HG_G{gidx}_NPRODS = {};\n",
        root_ops.len()
    ));

    if !view_ops.is_empty() {
        s.push_str(&format!(
            "static const uint16_t HG_G{gidx}_VIEWS[{}] = {{",
            view_ops.len()
        ));
        for (i, &idx) in view_ops.iter().enumerate() {
            if i > 0 {
                s.push(',');
            }
            s.push_str(&idx.to_string());
        }
        s.push_str(&format!(
            "}};\nstatic const size_t HG_G{gidx}_NVIEWS = {};\n",
            view_ops.len()
        ));
    }

    let view_init_block = if !view_ops.is_empty() {
        format!(
            "    if (ep->nsteps < HG_MAX_STEPS) {{\n\
             \x20       hg_g{gidx}_fill_step(&ep->steps[ep->nsteps++], HG_G{gidx}_VIEWS[next_u64() % HG_G{gidx}_NVIEWS], sc, nsc);\n\
             \x20   }}\n"
        )
    } else {
        String::new()
    };

    s.push_str(&format!(
        r#"
static void hg_g{gidx}_fill_step(HgStep *st, uint16_t op_idx, const StrBuf *sc, size_t nsc) {{
    memset(st, 0, sizeof(*st));
    st->op_idx = op_idx;
    st->slot = (uint8_t)(next_u64() % 6u);
    st->slot2 = (uint8_t)(next_u64() % 16u);
    st->alen = mutate_str_buf(sc, nsc, st->a);
    st->blen = mutate_str_buf(sc, nsc, st->b);
    st->sc0 = rand_scalar(HG_G{gidx}_CLAMP0[op_idx]);
    st->sc1 = rand_scalar(HG_G{gidx}_CLAMP1[op_idx]);
    st->cap = HG_CAPS[next_u64() % (sizeof(HG_CAPS)/sizeof(HG_CAPS[0]))];
}}

static void hg_g{gidx}_random_ep(HgEpisode *ep, const StrBuf *sc, size_t nsc) {{
    memset(ep, 0, sizeof(*ep));
    uint8_t n_init = (uint8_t)(1u + (next_u64() % 2u));
    for (uint8_t i = 0; i < n_init && ep->nsteps < HG_MAX_STEPS; i++) {{
        hg_g{gidx}_fill_step(&ep->steps[ep->nsteps++], HG_G{gidx}_PRODS[next_u64() % HG_G{gidx}_NPRODS], sc, nsc);
    }}
{view_init_block}    uint8_t extra = (uint8_t)(2u + (next_u64() % 7u));
    for (uint8_t i = 0; i < extra && ep->nsteps < HG_MAX_STEPS; i++) {{
        hg_g{gidx}_fill_step(&ep->steps[ep->nsteps++], (uint16_t)(next_u64() % {n_ops}u), sc, nsc);
    }}
}}

static void hg_g{gidx}_mutate_ep(HgEpisode *ep, const StrBuf *sc, size_t nsc) {{
    if (ep->nsteps == 0) {{ hg_g{gidx}_random_ep(ep, sc, nsc); return; }}
    int muts = 1 + (int)(next_u64() % 3u);
    for (int m = 0; m < muts; m++) {{
        uint64_t kind = next_u64() % 8u;
        if (kind == 0 && ep->nsteps < HG_MAX_STEPS) {{
            /* append step */
            hg_g{gidx}_fill_step(&ep->steps[ep->nsteps++], (uint16_t)(next_u64() % {n_ops}u), sc, nsc);
        }} else if (kind == 1 && ep->nsteps < HG_MAX_STEPS) {{
            /* insert step */
            uint8_t pos = (uint8_t)(next_u64() % (ep->nsteps + 1u));
            for (uint8_t j = ep->nsteps; j > pos; j--) ep->steps[j] = ep->steps[j - 1];
            uint16_t op = (pos == 0) ? HG_G{gidx}_PRODS[next_u64() % HG_G{gidx}_NPRODS] : (uint16_t)(next_u64() % {n_ops}u);
            hg_g{gidx}_fill_step(&ep->steps[pos], op, sc, nsc);
            ep->nsteps++;
        }} else if (kind == 2 && ep->nsteps > 2) {{
            /* delete step (keep step 0 producer) */
            uint8_t pos = (uint8_t)(1u + (next_u64() % (ep->nsteps - 1u)));
            for (uint8_t j = pos; j + 1 < ep->nsteps; j++) ep->steps[j] = ep->steps[j + 1];
            ep->nsteps--;
        }} else if (kind == 3 && ep->nsteps > 2) {{
            /* swap two steps */
            uint8_t i = (uint8_t)(1u + (next_u64() % (ep->nsteps - 1u)));
            uint8_t j = (uint8_t)(1u + (next_u64() % (ep->nsteps - 1u)));
            HgStep tmp = ep->steps[i]; ep->steps[i] = ep->steps[j]; ep->steps[j] = tmp;
        }} else if (kind == 4) {{
            /* mutate step string a or b */
            uint8_t idx = (uint8_t)(next_u64() % ep->nsteps);
            if (next_u64() & 1u) ep->steps[idx].alen = mutate_str_buf(sc, nsc, ep->steps[idx].a);
            else ep->steps[idx].blen = mutate_str_buf(sc, nsc, ep->steps[idx].b);
        }} else if (kind == 5) {{
            /* mutate step scalars / slots / cap */
            uint8_t idx = (uint8_t)(next_u64() % ep->nsteps);
            uint16_t op = ep->steps[idx].op_idx;
            ep->steps[idx].sc0 = rand_scalar(HG_G{gidx}_CLAMP0[op]);
            ep->steps[idx].sc1 = rand_scalar(HG_G{gidx}_CLAMP1[op]);
            ep->steps[idx].slot = (uint8_t)(next_u64() % 6u);
            ep->steps[idx].slot2 = (uint8_t)(next_u64() % 16u);
            ep->steps[idx].cap = HG_CAPS[next_u64() % (sizeof(HG_CAPS)/sizeof(HG_CAPS[0]))];
        }} else {{
            /* replace op */
            uint8_t idx = (uint8_t)(next_u64() % ep->nsteps);
            uint16_t op = (idx == 0) ? HG_G{gidx}_PRODS[next_u64() % HG_G{gidx}_NPRODS] : (uint16_t)(next_u64() % {n_ops}u);
            hg_g{gidx}_fill_step(&ep->steps[idx], op, sc, nsc);
        }}
    }}
}}
"#
    ));
}

fn decode_hg_hex(s: &str) -> Option<Vec<u8>> {
    let t = s.trim();
    if t == "-" || t.is_empty() {
        return Some(Vec::new());
    }
    if !t.len().is_multiple_of(2) {
        return None;
    }
    let mut out = Vec::with_capacity(t.len() / 2);
    let b = t.as_bytes();
    let mut i = 0;
    while i < b.len() {
        let pair = std::str::from_utf8(&b[i..i + 2]).ok()?;
        out.push(u8::from_str_radix(pair, 16).ok()?);
        i += 2;
    }
    Some(out)
}

/// Parse stdout from a Handle-Graph Stage A or Stage B driver run.
pub(crate) fn parse_handle_episode_stream(stdout: &[u8]) -> HgParsedStream {
    let text = String::from_utf8_lossy(stdout);
    let mut out = HgParsedStream::default();
    let mut pending: BTreeMap<usize, String> = BTreeMap::new();

    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("CALL ") {
            if let Some((id_s, desc)) = rest.split_once(' ') {
                if let Ok(id) = id_s.parse::<usize>() {
                    pending.insert(id, desc.to_string());
                    out.last_call = Some(desc.to_string());
                }
            }
        } else if let Some(rest) = line.strip_prefix("RET ") {
            if let Some((id_s, val)) = rest.split_once(' ') {
                if let Ok(id) = id_s.parse::<usize>() {
                    if let Some(desc) = pending.remove(&id) {
                        out.completed.insert(id, (desc, val.to_string()));
                    }
                }
            }
        } else if let Some(rest) = line.strip_prefix("HCRASH ") {
            let mut ps = rest.split_whitespace();
            if let (Some(gs), Some(ss)) = (ps.next(), ps.next()) {
                if let (Ok(gi), Ok(si)) = (gs.parse::<usize>(), ss.parse::<usize>()) {
                    out.crash_graph = Some(gi);
                    out.crash_step_idx = Some(si);
                }
            }
        } else if let Some(rest) = line.strip_prefix("HSTEP ") {
            let ps: Vec<&str> = rest.split_whitespace().collect();
            // HSTEP <idx> <op_idx> <slot> <slot2> <hex_a> <hex_b> <sc0> <sc1> <cap>
            if ps.len() >= 9 {
                if let (Ok(op_idx), Ok(slot), Ok(slot2), Some(a), Some(b), Ok(sc0), Ok(sc1), Ok(cap)) = (
                    ps[1].parse::<usize>(),
                    ps[2].parse::<u8>(),
                    ps[3].parse::<u8>(),
                    decode_hg_hex(ps[4]),
                    decode_hg_hex(ps[5]),
                    ps[6].parse::<i64>(),
                    ps[7].parse::<i64>(),
                    ps[8].parse::<u16>(),
                ) {
                    out.crash_steps.push(HgStep {
                        op_idx,
                        slot,
                        slot2,
                        a,
                        b,
                        sc0,
                        sc1,
                        cap,
                    });
                }
            }
        } else if let Some(rest) = line.strip_prefix("EVO_HEP ") {
            let mut segs = rest.split(" | ");
            if let Some(hdr) = segs.next() {
                let mut hps = hdr.split_whitespace();
                if let Some(Ok(gidx)) = hps.next().map(|x| x.parse::<usize>()) {
                    let mut ep = Vec::new();
                    for seg in segs {
                        let fs: Vec<&str> = seg.split(',').collect();
                        if fs.len() >= 8 {
                            if let (
                                Ok(op_idx),
                                Ok(slot),
                                Ok(slot2),
                                Some(a),
                                Some(b),
                                Ok(sc0),
                                Ok(sc1),
                                Ok(cap),
                            ) = (
                                fs[0].parse::<usize>(),
                                fs[1].parse::<u8>(),
                                fs[2].parse::<u8>(),
                                decode_hg_hex(fs[3]),
                                decode_hg_hex(fs[4]),
                                fs[5].parse::<i64>(),
                                fs[6].parse::<i64>(),
                                fs[7].parse::<u16>(),
                            ) {
                                ep.push(HgStep {
                                    op_idx,
                                    slot,
                                    slot2,
                                    a,
                                    b,
                                    sc0,
                                    sc1,
                                    cap,
                                });
                            }
                        }
                    }
                    if !ep.is_empty() {
                        out.evolved_episodes.entry(gidx).or_default().push(ep);
                    }
                }
            }
        } else if let Some(rest) = line.strip_prefix("COV ") {
            let nums: Vec<usize> = rest
                .split_whitespace()
                .filter_map(|p| p.parse::<usize>().ok())
                .collect();
            if nums.len() >= 5 {
                out.cov_hit = out.cov_hit.max(nums[1]);
                out.cov_total = out.cov_total.max(nums[2]);
                out.evo_iters += nums[3];
                out.corpus_size += nums[4];
            }
        }
    }

    if !pending.is_empty() {
        out.last_call = pending.values().last().cloned();
    }
    out
}

/// Emit a standalone, self-contained, idiomatic C11/C++17 reproducer for a handle-graph episode.
pub(crate) fn emit_handle_graph_repro(
    g: &HandleGraph,
    steps: &[HgStep],
    finding: &ProbeFinding,
    target_hint: &str,
    is_cpp: bool,
    cc_prefix: &[String],
    orig_len: usize,
) -> Option<String> {
    if steps.is_empty() {
        return None;
    }
    let std_flag = if is_cpp { "-std=c++17" } else { "-std=c11" };
    let cc_disp = if cc_prefix.is_empty() {
        if is_cpp { "clang++" } else { "clang" }.to_string()
    } else {
        cc_prefix.join(" ")
    };
    let ext = if is_cpp { "cpp" } else { "c" };

    // Collect only the prototypes actually referenced by `steps` + destructors + fresh child prods
    let mut used_ops: BTreeSet<usize> = BTreeSet::new();
    for st in steps {
        if let Some(op) = g.ops.get(st.op_idx) {
            used_ops.insert(st.op_idx);
            if let HandleOpKind::ConsumerTakeChild { child_type, .. } = op.kind {
                if let Some(prods) = g.root_prods_by_type.get(child_type) {
                    if !prods.is_empty() {
                        used_ops.insert(prods[st.slot2 as usize % prods.len()]);
                    }
                }
            }
        }
    }

    let mut s = String::new();
    let mode_note = if steps.len() < orig_len {
        format!(
            "handle-graph {}-step lifecycle (delta-minimized from {orig_len} steps)",
            steps.len()
        )
    } else {
        format!("handle-graph {}-step lifecycle", steps.len())
    };
    s.push_str(&format!(
        "/* Auto-synthesized by verso v{} (zero hand-written tests)\n\
         * Finding : [{}] {}\n\
         * Mode    : {mode_note}\n\
         * Detail  : {}\n\
         * Repro   : {cc_disp} {std_flag} -O1 -g -fsanitize=undefined,address -fno-sanitize-recover=all repro.{ext} {target_hint} -lm -o repro && ./repro\n\
         */\n\
         #include <inttypes.h>\n\
         #include <stdbool.h>\n\
         #include <stddef.h>\n\
         #include <stdint.h>\n\
         #include <stdio.h>\n\
         #include <stdlib.h>\n\
         #include <string.h>\n\n",
        env!("CARGO_PKG_VERSION"),
        finding.kind,
        finding.input,
        finding.detail.replace("*/", "* /"),
    ));

    for tm in &g.types {
        s.push_str(&tm.forward_decl());
        s.push('\n');
    }
    s.push('\n');

    let mut emitted_protos = BTreeSet::new();
    for &op_idx in &used_ops {
        let op = &g.ops[op_idx];
        if emitted_protos.insert(op.sig.name.clone()) {
            s.push_str(&c_proto_line(&op.sig, is_cpp));
            s.push('\n');
        }
    }
    for d in g.destructors.iter().flatten() {
        if emitted_protos.insert(d.name.clone()) {
            s.push_str(&c_proto_line(d, is_cpp));
            s.push('\n');
        }
    }

    s.push_str(
        r#"
static void verso_print_f64(double v) {
    if (v != v) printf("NAN");
    else if ((v - v) != 0.0) printf("%s", v < 0.0 ? "-INF" : "INF");
    else printf("%.9g", v);
}

static double hg_f64(int64_t v) {
    if (v == -999999901LL) return -0.0;
    if (v == -999999902LL) return 1e-6;
    if (v == -999999903LL) return 1e30;
    return (double)v;
}

static char *ep_alloc_cstr(const uint8_t *src, size_t len, void **arena, size_t *n_arena) {
    char *p = (char *)malloc(len + 1);
    if (p) { if (len) memcpy(p, src, len); p[len] = '\0'; if (*n_arena < 64) arena[(*n_arena)++] = p; }
    return p;
}
static uint8_t *ep_alloc_bytes(const uint8_t *src, size_t len, void **arena, size_t *n_arena) {
    uint8_t *p = (uint8_t *)malloc(len ? len : 1);
    if (p) { if (len) memcpy(p, src, len); else p[0] = 0; if (*n_arena < 64) arena[(*n_arena)++] = p; }
    return p;
}
static uint8_t *ep_alloc_mut(size_t cap, void **arena, size_t *n_arena) {
    size_t n = cap ? cap : 1;
    uint8_t *p = (uint8_t *)malloc(n);
    if (p) { memset(p, 0xA5, n); if (*n_arena < 64) arena[(*n_arena)++] = p; }
    return p;
}

int main(void) {
    void *ep_strs[64];
    size_t n_ep_strs = 0;
"#,
    );

    for (tid, tm) in g.types.iter().enumerate() {
        let c_ptr = tm.c_decl_ptr();
        s.push_str(&format!(
            "    {c_ptr} owned_{tid}[4] = {{NULL, NULL, NULL, NULL}};\n\
             \x20   size_t n_owned_{tid} = 0;\n\
             \x20   {c_ptr} view_{tid} = NULL;\n\
             \x20   {c_ptr} borrowed_{tid} = NULL;\n\
             \x20   (void)owned_{tid}; (void)n_owned_{tid}; (void)view_{tid}; (void)borrowed_{tid};\n"
        ));
    }

    let clear_borrowed = |also_clear_views: bool| -> String {
        let mut cs = String::new();
        for tid in 0..g.types.len() {
            cs.push_str(&format!("borrowed_{tid} = NULL; "));
            if also_clear_views {
                cs.push_str(&format!("view_{tid} = NULL; "));
            }
        }
        cs
    };

    for (si, st) in steps.iter().enumerate() {
        let Some(op) = g.ops.get(st.op_idx) else {
            continue;
        };
        let fname = &op.sig.name;
        s.push_str(&format!("\n    /* Step {}: {} */\n    {{\n", si + 1, fname));
        s.push_str(&format!(
            "        static const uint8_t raw_a[] = {};\n\
             \x20       size_t alen = {};\n\
             \x20       static const uint8_t raw_b[] = {};\n\
             \x20       size_t blen = {};\n\
             \x20       int64_t sc0 = {}LL, sc1 = {}LL;\n\
             \x20       uint16_t cap = {};\n\
             \x20       (void)raw_a; (void)alen; (void)raw_b; (void)blen; (void)sc0; (void)sc1; (void)cap;\n",
            c_hex_array(&st.a),
            st.a.len(),
            c_hex_array(&st.b),
            st.b.len(),
            st.sc0,
            st.sc1,
            st.cap
        ));

        let slot_s = st.slot.to_string();
        let slot2_s = st.slot2.to_string();
        match op.kind {
            HandleOpKind::RootProducer { ret_type, is_owned } => {
                let (setup, call) = emit_prod_call_expr(op, "raw_a", "raw_b", "sc0", "sc1");
                let c_ptr = g.types[ret_type].c_decl_ptr();
                s.push_str(&format!(
                    "        {setup}\n\
                     \x20       {c_ptr} r = {call};\n\
                     \x20       if (r) {{\n"
                ));
                if is_owned {
                    if let Some(dtor) = &g.destructors[ret_type] {
                        s.push_str(&format!(
                            "            if (n_owned_{ret_type} < 4) owned_{ret_type}[n_owned_{ret_type}++] = r;\n\
                             \x20           else (void){}(r);\n",
                            dtor.name
                        ));
                    } else {
                        s.push_str(&format!(
                            "            if (n_owned_{ret_type} < 4) owned_{ret_type}[n_owned_{ret_type}++] = r;\n"
                        ));
                    }
                } else {
                    s.push_str(&format!("            borrowed_{ret_type} = r;\n"));
                }
                s.push_str("        }\n");
            }
            HandleOpKind::DerivedView { in_type, ret_type } => {
                let in_ptr = g.types[in_type].c_decl_ptr();
                let ret_ptr = g.types[ret_type].c_decl_ptr();
                s.push_str(&format!(
                    "        {in_ptr} h = NULL;\n\
                     \x20       {}\n\
                     \x20       if (h) {{\n\
                     \x20           {ret_ptr} r = {fname}(h);\n\
                     \x20           if (r) view_{ret_type} = r;\n\
                     \x20       }}\n",
                    emit_pick_handle(in_type, "h", &slot_s, true)
                ));
            }
            HandleOpKind::DerivedChild {
                in_type,
                ret_type,
                ..
            }
            | HandleOpKind::OwnedClone { in_type, ret_type } => {
                let is_clone = matches!(op.kind, HandleOpKind::OwnedClone { .. });
                let is_mut = matches!(
                    op.kind,
                    HandleOpKind::DerivedChild {
                        is_mutating: true,
                        ..
                    }
                ) || (is_clone && fname.to_ascii_lowercase().contains("detach"));
                let in_ptr = g.types[in_type].c_decl_ptr();
                let ret_ptr = g.types[ret_type].c_decl_ptr();
                let (setup, call_args) = emit_repro_consumer_args(op, "h", None);
                s.push_str(&format!(
                    "        {in_ptr} h = NULL;\n\
                     \x20       {}\n\
                     \x20       if (h) {{\n\
                     \x20           {setup}\n\
                     \x20           {ret_ptr} r = {fname}({call_args});\n",
                    emit_pick_handle(in_type, "h", &slot_s, false)
                ));
                if is_mut {
                    let clear_views = !g.root_prods_by_type[in_type].is_empty();
                    s.push_str(&format!("            {}\n", clear_borrowed(clear_views)));
                }
                if is_clone {
                    if let Some(dtor) = &g.destructors[ret_type] {
                        s.push_str(&format!(
                            "            if (r) {{\n\
                             \x20               if (n_owned_{ret_type} < 4) owned_{ret_type}[n_owned_{ret_type}++] = r;\n\
                             \x20               else (void){}(r);\n\
                             \x20           }}\n",
                            dtor.name
                        ));
                    } else {
                        s.push_str(&format!(
                            "            if (r && n_owned_{ret_type} < 4) owned_{ret_type}[n_owned_{ret_type}++] = r;\n"
                        ));
                    }
                } else {
                    s.push_str(&format!("            if (r) borrowed_{ret_type} = r;\n"));
                }
                s.push_str("        }\n");
            }
            HandleOpKind::ConsumerTakeChild {
                in_type,
                child_type,
            } => {
                let in_ptr = g.types[in_type].c_decl_ptr();
                let ch_ptr = g.types[child_type].c_decl_ptr();
                let prods = &g.root_prods_by_type[child_type];
                if let Some(&c_op_idx) = prods.get(st.slot2 as usize % prods.len().max(1)) {
                    let cop = &g.ops[c_op_idx];
                    let (c_setup, c_call) = emit_prod_call_expr(cop, "raw_b", "raw_a", "sc0", "sc1");
                    let clear_views = !g.root_prods_by_type[in_type].is_empty();
                    let p = &op.sig.params;
                    s.push_str(&format!(
                        "        {in_ptr} h = NULL;\n\
                         \x20       {}\n\
                         \x20       if (h) {{\n\
                         \x20           {ch_ptr} child = NULL;\n\
                         \x20           {{ size_t alen_sav = alen; size_t blen_sav = blen; alen = blen_sav; blen = alen_sav; {c_setup} child = {c_call}; alen = alen_sav; blen = blen_sav; }}\n\
                         \x20           if (child) {{\n",
                        emit_pick_handle(in_type, "h", &slot_s, false)
                    ));
                    let call_args = match op.args {
                        HandleArgPattern::HandleTwoHandles { has_scalar: false } => {
                            "h, child".into()
                        }
                        HandleArgPattern::HandleTwoHandles { has_scalar: true } => {
                            format!("h, child, {}", c_scalar_cast_expr(&p[2].ty, "sc0"))
                        }
                        HandleArgPattern::HandleCStrChild => {
                            s.push_str("                const char *sk = ep_alloc_cstr(raw_a, alen, ep_strs, &n_ep_strs);\n");
                            "h, sk, child".into()
                        }
                        HandleArgPattern::HandleScalarChild => {
                            format!("h, {}, child", c_scalar_cast_expr(&p[1].ty, "sc0"))
                        }
                        _ => "h, child".into(),
                    };
                    if op.sig.ret == CType::Void {
                        s.push_str(&format!("                {fname}({call_args});\n"));
                    } else {
                        s.push_str(&format!("                (void){fname}({call_args});\n"));
                    }
                    s.push_str(&format!(
                        "                {}\n\
                         \x20           }}\n\
                         \x20       }}\n",
                        clear_borrowed(clear_views)
                    ));
                }
            }
            HandleOpKind::ConsumerRead { in_type, .. }
            | HandleOpKind::ConsumerMutate { in_type } => {
                let is_mut = matches!(op.kind, HandleOpKind::ConsumerMutate { .. });
                let in_ptr = g.types[in_type].c_decl_ptr();
                s.push_str(&format!(
                    "        {in_ptr} h = NULL;\n\
                     \x20       {}\n",
                    emit_pick_handle(in_type, "h", &slot_s, false)
                ));
                let h2_opt = if let HandleOpKind::ConsumerRead {
                    second_type: Some(s2),
                    ..
                } = op.kind
                {
                    let s2_ptr = g.types[s2].c_decl_ptr();
                    s.push_str(&format!(
                        "        {s2_ptr} h2 = NULL;\n\
                         \x20       {}\n",
                        emit_pick_handle(s2, "h2", &slot2_s, false)
                    ));
                    Some("h2")
                } else {
                    None
                };
                let cond = if h2_opt.is_some() { "h && h2" } else { "h" };
                let (setup, call_args) = emit_repro_consumer_args(op, "h", h2_opt);
                s.push_str(&format!(
                    "        if ({cond}) {{\n\
                     \x20           {setup}\n"
                ));
                if op.sig.ret == CType::Void {
                    s.push_str(&format!("            {fname}({call_args});\n"));
                } else if finding.kind == "COMPILER_DIVERGENCE" && si + 1 == steps.len() {
                    s.push_str(&format!(
                        "            {} r = {fname}({call_args});\n\
                         \x20           printf(\"result=\"); {} printf(\"\\n\");\n",
                        c_type_decl(&op.sig.ret),
                        c_fmt_expr(&op.sig.ret, "r")
                    ));
                } else {
                    s.push_str(&format!("            (void){fname}({call_args});\n"));
                }
                if is_mut {
                    let clear_views = !g.root_prods_by_type[in_type].is_empty();
                    s.push_str(&format!("            {}\n", clear_borrowed(clear_views)));
                }
                s.push_str("        }\n");
            }
        }
        s.push_str("    }\n");
    }

    s.push_str("\n    /* Cleanup (LIFO handle destruction, then episode string arena) */\n");
    for (tid, dtor) in g.destructors.iter().enumerate() {
        if let Some(ds) = dtor {
            s.push_str(&format!(
                "    for (int di = (int)n_owned_{tid} - 1; di >= 0; di--) {{\n\
                 \x20       if (owned_{tid}[di]) {{ (void){}(owned_{tid}[di]); owned_{tid}[di] = NULL; }}\n\
                 \x20   }}\n",
                ds.name
            ));
        }
    }
    s.push_str("    for (size_t fi = 0; fi < n_ep_strs; fi++) free(ep_strs[fi]);\n    return 0;\n}\n");
    Some(s)
}

fn emit_repro_consumer_args(op: &HandleOp, h_var: &str, h2_var: Option<&str>) -> (String, String) {
    let p = &op.sig.params;
    let mut setup = String::new();
    let args = match op.args {
        HandleArgPattern::HandleOnly => h_var.to_string(),
        HandleArgPattern::HandleScalar => format!("{h_var}, {}", c_scalar_cast_expr(&p[1].ty, "sc0")),
        HandleArgPattern::HandleTwoScalars => format!(
            "{h_var}, {}, {}",
            c_scalar_cast_expr(&p[1].ty, "sc0"),
            c_scalar_cast_expr(&p[2].ty, "sc1")
        ),
        HandleArgPattern::HandleCStr => {
            setup.push_str("const char *sa = ep_alloc_cstr(raw_a, alen, ep_strs, &n_ep_strs);");
            format!("{h_var}, sa")
        }
        HandleArgPattern::HandleCStrScalar => {
            setup.push_str("const char *sa = ep_alloc_cstr(raw_a, alen, ep_strs, &n_ep_strs);");
            format!("{h_var}, sa, {}", c_scalar_cast_expr(&p[2].ty, "sc0"))
        }
        HandleArgPattern::HandleCStrCStr => {
            setup.push_str(
                "const char *sa = ep_alloc_cstr(raw_a, alen, ep_strs, &n_ep_strs); \
                 const char *sb = ep_alloc_cstr(raw_b, blen, ep_strs, &n_ep_strs);",
            );
            format!("{h_var}, sa, sb")
        }
        HandleArgPattern::HandleScalarCStr => {
            setup.push_str("const char *sa = ep_alloc_cstr(raw_a, alen, ep_strs, &n_ep_strs);");
            format!("{h_var}, {}, sa", c_scalar_cast_expr(&p[1].ty, "sc0"))
        }
        HandleArgPattern::HandleCStrOutInt => {
            setup.push_str(&format!(
                "const char *sa = ep_alloc_cstr(raw_a, alen, ep_strs, &n_ep_strs); {}",
                c_out_int_decl(&p[2].ty, "ov")
            ));
            format!("{h_var}, sa, &ov")
        }
        HandleArgPattern::HandleBufLen => {
            if p[1].ty == CType::ConstCharPtr {
                setup.push_str("const char *ba = ep_alloc_cstr(raw_a, alen, ep_strs, &n_ep_strs);");
                format!("{h_var}, ba, ({})alen", c_type_str(&p[2].ty))
            } else {
                setup.push_str("uint8_t *ba = ep_alloc_bytes(raw_a, alen, ep_strs, &n_ep_strs);");
                format!(
                    "{h_var}, {}ba, ({})alen",
                    c_buf_cast(&p[1].ty),
                    c_type_str(&p[2].ty)
                )
            }
        }
        HandleArgPattern::HandleBufLenScalar => {
            if p[1].ty == CType::ConstCharPtr {
                setup.push_str("const char *ba = ep_alloc_cstr(raw_a, alen, ep_strs, &n_ep_strs);");
                format!(
                    "{h_var}, ba, ({})alen, {}",
                    c_type_str(&p[2].ty),
                    c_scalar_cast_expr(&p[3].ty, "sc0")
                )
            } else {
                setup.push_str("uint8_t *ba = ep_alloc_bytes(raw_a, alen, ep_strs, &n_ep_strs);");
                format!(
                    "{h_var}, {}ba, ({})alen, {}",
                    c_buf_cast(&p[1].ty),
                    c_type_str(&p[2].ty),
                    c_scalar_cast_expr(&p[3].ty, "sc0")
                )
            }
        }
        HandleArgPattern::HandleMutBufLen => {
            setup.push_str(
                "size_t mcap = cap; uint8_t *mbuf = ep_alloc_mut(mcap, ep_strs, &n_ep_strs);",
            );
            format!(
                "{h_var}, {}mbuf, ({})mcap",
                c_buf_cast(&p[1].ty),
                c_type_str(&p[2].ty)
            )
        }
        HandleArgPattern::HandleMutBufLenScalar => {
            setup.push_str(
                "size_t mcap = cap; uint8_t *mbuf = ep_alloc_mut(mcap, ep_strs, &n_ep_strs);",
            );
            format!(
                "{h_var}, {}mbuf, ({})mcap, {}",
                c_buf_cast(&p[1].ty),
                c_type_str(&p[2].ty),
                c_scalar_cast_expr(&p[3].ty, "sc0")
            )
        }
        HandleArgPattern::HandleTwoHandles { has_scalar } => {
            let h2 = h2_var.unwrap_or(h_var);
            if has_scalar {
                format!("{h_var}, {h2}, {}", c_scalar_cast_expr(&p[2].ty, "sc0"))
            } else {
                format!("{h_var}, {h2}")
            }
        }
        _ => h_var.to_string(),
    };
    (setup, args)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::probe::c_parse::{parse_c_all_functions_with_typedefs, CTypedefMap};

    #[test]
    fn builds_multi_type_handle_graph_with_ownership_classification() {
        let src = r#"
            typedef int Status;
            typedef int Bool;
            JSON_Value * json_value_init_object(void) { return 0; }
            JSON_Value * json_value_init_number(double n) { (void)n; return 0; }
            JSON_Object * json_value_get_object(const JSON_Value *v) { (void)v; return 0; }
            Status json_object_set_string(JSON_Object *o, const char *k, const char *v) { (void)o; (void)k; (void)v; return 0; }
            Status json_object_set_value(JSON_Object *o, const char *k, JSON_Value *v) { (void)o; (void)k; (void)v; return 0; }
            JSON_Value * json_object_get_value(const JSON_Object *o, const char *k) { (void)o; (void)k; return 0; }
            JSON_Value * json_value_deep_copy(const JSON_Value *v) { (void)v; return 0; }
            Bool json_value_equals(const JSON_Value *a, const JSON_Value *b) { (void)a; (void)b; return 1; }
            void json_value_free(JSON_Value *v) { (void)v; }
            JSON_Value * json_parse_file(const char *path) { (void)path; return 0; }
        "#;
        let mut tmap = CTypedefMap::default();
        tmap.scalars.insert("Status".into(), CType::Int);
        tmap.scalars.insert("Bool".into(), CType::Int);
        let all = parse_c_all_functions_with_typedefs(src, &tmap);
        let graphs = build_handle_graphs(&all);
        assert_eq!(graphs.len(), 1);
        let g = &graphs[0];
        assert_eq!(g.types.len(), 2);
        assert_eq!(g.types[0].name, "JSON_Value");
        assert_eq!(g.types[1].name, "JSON_Object");
        // json_value_free is destructor for JSON_Value, None for borrowed view JSON_Object
        assert_eq!(
            g.destructors[0].as_ref().map(|d| d.name.as_str()),
            Some("json_value_free")
        );
        assert!(g.destructors[1].is_none());
        // json_parse_file excluded for safety
        assert!(!g.ops.iter().any(|o| o.sig.name == "json_parse_file"));
        // Verify kinds
        let kind_of = |name: &str| {
            g.ops
                .iter()
                .find(|o| o.sig.name == name)
                .map(|o| o.kind.clone())
        };
        assert!(matches!(
            kind_of("json_value_init_object"),
            Some(HandleOpKind::RootProducer {
                ret_type: 0,
                is_owned: true
            })
        ));
        assert!(matches!(
            kind_of("json_value_get_object"),
            Some(HandleOpKind::DerivedView {
                in_type: 0,
                ret_type: 1
            })
        ));
        assert!(matches!(
            kind_of("json_object_set_string"),
            Some(HandleOpKind::ConsumerMutate { in_type: 1 })
        ));
        assert!(matches!(
            kind_of("json_object_set_value"),
            Some(HandleOpKind::ConsumerTakeChild {
                in_type: 1,
                child_type: 0
            })
        ));
        assert!(matches!(
            kind_of("json_object_get_value"),
            Some(HandleOpKind::DerivedChild {
                in_type: 1,
                ret_type: 0,
                is_mutating: false
            })
        ));
        assert!(matches!(
            kind_of("json_value_deep_copy"),
            Some(HandleOpKind::OwnedClone {
                in_type: 0,
                ret_type: 0
            })
        ));
        assert!(matches!(
            kind_of("json_value_equals"),
            Some(HandleOpKind::ConsumerRead {
                in_type: 0,
                second_type: Some(0)
            })
        ));
    }

    #[test]
    fn parses_hcrash_and_evo_hep_stream() {
        let sample = b"EVO_HEP 0 2 | 0,0,0,7b7d,-,1,0,64 | 3,0,1,6b,76,42,0,32\n\
                       HCRASH 0 1\n\
                       HSTEP 0 0 0 0 7b7d - 1 0 64\n\
                       HSTEP 1 3 0 1 6b 76 42 0 32\n\
                       COV 0 120 300 4000 18\n";
        let parsed = parse_handle_episode_stream(sample);
        assert_eq!(parsed.crash_graph, Some(0));
        assert_eq!(parsed.crash_step_idx, Some(1));
        assert_eq!(parsed.crash_steps.len(), 2);
        assert_eq!(parsed.crash_steps[0].a, b"{}");
        assert_eq!(parsed.crash_steps[1].a, b"k");
        assert_eq!(parsed.crash_steps[1].b, b"v");
        assert_eq!(parsed.crash_steps[1].sc0, 42);
        assert_eq!(parsed.evolved_episodes[&0].len(), 1);
        assert_eq!(parsed.cov_hit, 120);
        assert_eq!(parsed.cov_total, 300);
    }
}
