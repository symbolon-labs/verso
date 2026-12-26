//! C/C++ standalone driver synthesis: coverage-guided evolution, 10x crash-ring, boundary grid.

use super::c_parse::{c_fmt_expr, c_type_str, classify_c_sig, emit_c_call_and_ret, CSigPattern};
use super::{CFuncSig, CType, EvoInput};
use crate::literals::{c_hex_array, LiteralDict};
use std::collections::BTreeMap;

/// Generate a standalone C11 driver.
/// When `with_cov_evo == true`, includes LLVM SanitizerCoverage (`trace-pc-guard`) callbacks
/// and runs an in-process coverage-guided mutation loop seeded with mined source literals.
/// When `with_cov_evo == false`, replays the deterministic grid PLUS any `replay_evo` inputs
/// discovered during the coverage phase (for `-O0` vs `-O2` vs `-O3` differential verification).
pub(super) fn synthesize_c_driver(
    sigs: &[CFuncSig],
    dict: &LiteralDict,
    with_cov_evo: bool,
    is_cpp: bool,
    replay_evo: &BTreeMap<usize, Vec<EvoInput>>,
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

    for sig in sigs {
        let plist = sig
            .params
            .iter()
            .map(|p| format!("{} {}", c_type_str(&p.ty), p.name))
            .collect::<Vec<_>>()
            .join(", ");
        let linkage = if is_cpp && sig.is_extern_c {
            "extern \"C\""
        } else {
            "extern"
        };
        s.push_str(&format!(
            "{linkage} {} {}({});\n",
            c_type_str(&sig.ret),
            sig.name,
            plist
        ));
    }
    // Header-free IEEE-754 NaN/Inf printer (immune to target repos having their own `src/math.h`!)
    s.push_str(
        "\nstatic void verso_print_f64(double v) {\n\
         \x20   if (v != v) printf(\"NAN\");\n\
         \x20   else if ((v - v) != 0.0) printf(\"%s\", v < 0.0 ? \"-INF\" : \"INF\");\n\
         \x20   else printf(\"%.9g\", v);\n\
         }\n",
    );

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
"#
        ));
    }

    // Emit mined source-literal tables
    s.push_str("\nstatic const int64_t MINED_INTS[] = { 0");
    for &v in &dict.ints {
        s.push_str(&format!(", {v}LL"));
    }
    s.push_str(" };\nstatic const size_t N_MINED_INTS = ");
    s.push_str(&format!("{};\n", dict.ints.len() + 1));

    s.push_str("typedef struct { size_t len; uint8_t bytes[32]; } DictStr;\n");
    s.push_str("static const DictStr DICT_STRS[] = {\n");
    s.push_str("    {1, {0x00}},\n");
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
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    rng_state = x;
    return x * 0x2545F4914F6CDD1DULL;
}

static const int32_t B_I32[] = {
    INT32_MIN, INT32_MIN + 1, -100000, -1, 0, 1, 2, 4, 7, 16,
    999, 1000, 4096, 100000, 1073741823, 1073741824, INT32_MAX - 2, INT32_MAX - 1, INT32_MAX
};
static const int32_t B_I32_POS[] = {
    0, 1, 2, 16, 1000, 4096, 100000, 1073741823, 1073741824, INT32_MAX - 2, INT32_MAX - 1, INT32_MAX
};
static const int64_t B_I64[] = {
    INT64_MIN, -1000000LL, -1, 0, 1, 4, 4096, INT32_MAX, (int64_t)INT32_MAX + 1, INT64_MAX - 1, INT64_MAX
};
static const uint32_t B_U32[] = {
    0u, 1u, 2u, 4u, 15u, 16u, 256u, 1024u, 0x7FFFFFFFu, 0x80000000u,
    0xFFFFFFF0u, 0xFFFFFFFCu, 0xFFFFFFFEu, 0xFFFFFFFFu
};
static const uint64_t B_U64[] = {
    0ULL, 1ULL, 7ULL, 16ULL, 4096ULL, 0xFFFFFFFFULL, UINT64_MAX - 16ULL, UINT64_MAX - 1ULL, UINT64_MAX
};
static const size_t B_SZ[] = {
    0, 1, 2, 4, 6, 7, 8, 16, 32, 64, 4096, 8192, SIZE_MAX - 16, SIZE_MAX - 3, SIZE_MAX - 1, SIZE_MAX
};
static const double B_FLT[] = {
    -1000.0, -1.0, -0.0, 0.0, 1e-6, 1.0, 1000.0, 1e30
};

typedef struct { const char *tag; size_t len; uint8_t bytes[16]; int is_null; } BufCase;
static const BufCase B_BUFS[] = {
    {"empty", 0, {0}, 0},
    {"ascii_A", 1, {'A'}, 0},
    {"zero_1", 1, {0x00}, 0},
    {"high_1", 1, {0x7F}, 0},
    {"cont_1", 1, {0x80}, 0},
    {"ff_1", 1, {0xFF}, 0},
    {"varint_300", 2, {0xAC, 0x02}, 0},
    {"utf8_overlong_slash", 2, {0xC0, 0xAF}, 0},
    {"utf8_valid_2", 2, {0xC3, 0xA9}, 0},
    {"utf8_surrogate", 3, {0xED, 0xA0, 0x80}, 0},
    {"utf8_valid_4", 4, {0xF4, 0x8F, 0xBF, 0xBF}, 0},
    {"utf8_above_max", 4, {0xF4, 0x90, 0x80, 0x80}, 0},
    {"varint_max32", 5, {0xFF, 0xFF, 0xFF, 0xFF, 0x0F}, 0},
    {"varint_ov10", 5, {0x80, 0x80, 0x80, 0x80, 0x10}, 0},
    {"varint_ov20", 5, {0x80, 0x80, 0x80, 0x80, 0x20}, 0},
    {"varint_long10", 10, {0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0x01}, 0},
    {"twin_a", 4, {1, 2, 3, 4}, 0},
    {"twin_b", 4, {0, 3, 3, 4}, 0},
    {"null_len0", 0, {0}, 1},
    {"null_len4", 4, {0}, 1},
};

static const char *B_STRS[] = {
    "", "0", "-1", "null", "true", "false", "\"a\"", "{}", "[]",
    "{\"a\":1,\"b\":[true,null]}", "[[[[[[[[[[[[[[[[", "\"\\u0000\"",
    "1e999999", "-0.0e-999", "\"unterminated", "{,}", "%s%n", "\\\\x",
};

static uint8_t *alloc_exact_bytes(const uint8_t *src, size_t len) {
    uint8_t *p = (uint8_t *)malloc(len ? len : 1);
    if (p && len) memcpy(p, src, len);
    return p;
}

static char *alloc_exact_cstr(const uint8_t *src, size_t len) {
    char *p = (char *)malloc(len + 1);
    if (p) {
        if (len) memcpy(p, src, len);
        p[len] = '\0';
    }
    return p;
}

static uint8_t *alloc_exact(const BufCase *bc) {
    if (bc->is_null) return NULL;
    return alloc_exact_bytes(bc->bytes, bc->len);
}

static void print_hex(const uint8_t *b, size_t n) {
    for (size_t i = 0; i < n; i++) printf("%02x", b[i]);
}
"#,
    );

    if with_cov_evo {
        s.push_str(
            r#"
#define MAX_CORPUS 64
#define MAX_BUF_LEN 96
typedef struct { size_t len; uint8_t data[MAX_BUF_LEN]; } EvoBuf;

/* === Zero-syscall crash-ring-buffer (20,000+ muts/fn, exact trace on crash for ddmin) === */
#define RING_SLOTS 256u
typedef struct {
    size_t call_id;
    const char *fname;
    uint8_t mode; /* 1=str1, 2=str2, 3=buf1_len, 4=buf1_len_out, 5=buf2_lens, 6=scalars, 7=src_dst_cap, 8=buf_len_sc */
    uint8_t a[MAX_BUF_LEN];
    size_t alen;
    uint8_t b[MAX_BUF_LEN];
    size_t blen;
    int64_t sc[8];
    uint8_t nsc;
} RingSlot;
static RingSlot g_ring[RING_SLOTS];
static size_t g_ring_n = 0;
static volatile sig_atomic_t g_ring_dumped = 0;

static void ring_rec_str1(size_t cid, const char *fn, const uint8_t *p, size_t n) {
    RingSlot *r = &g_ring[g_ring_n & (RING_SLOTS - 1u)];
    r->call_id = cid; r->fname = fn; r->mode = 1;
    r->alen = n < MAX_BUF_LEN ? n : MAX_BUF_LEN;
    if (r->alen) memcpy(r->a, p, r->alen);
    g_ring_n++;
}
static void ring_rec_str2(size_t cid, const char *fn, const uint8_t *pa, size_t na, const uint8_t *pb, size_t nb, int has_out) {
    RingSlot *r = &g_ring[g_ring_n & (RING_SLOTS - 1u)];
    r->call_id = cid; r->fname = fn; r->mode = has_out ? 9 : 2;
    r->alen = na < MAX_BUF_LEN ? na : MAX_BUF_LEN;
    r->blen = nb < MAX_BUF_LEN ? nb : MAX_BUF_LEN;
    if (r->alen) memcpy(r->a, pa, r->alen);
    if (r->blen) memcpy(r->b, pb, r->blen);
    g_ring_n++;
}
static void ring_rec_buf1(size_t cid, const char *fn, const uint8_t *p, size_t n, int has_out) {
    RingSlot *r = &g_ring[g_ring_n & (RING_SLOTS - 1u)];
    r->call_id = cid; r->fname = fn; r->mode = has_out ? 4 : 3;
    r->alen = n < MAX_BUF_LEN ? n : MAX_BUF_LEN;
    if (r->alen) memcpy(r->a, p, r->alen);
    g_ring_n++;
}
static void ring_rec_buf2(size_t cid, const char *fn, const uint8_t *pa, size_t na, const uint8_t *pb, size_t nb) {
    RingSlot *r = &g_ring[g_ring_n & (RING_SLOTS - 1u)];
    r->call_id = cid; r->fname = fn; r->mode = 5;
    r->alen = na < MAX_BUF_LEN ? na : MAX_BUF_LEN;
    r->blen = nb < MAX_BUF_LEN ? nb : MAX_BUF_LEN;
    if (r->alen) memcpy(r->a, pa, r->alen);
    if (r->blen) memcpy(r->b, pb, r->blen);
    g_ring_n++;
}
static void ring_rec_scalars(size_t cid, const char *fn, const int64_t *vals, uint8_t n) {
    RingSlot *r = &g_ring[g_ring_n & (RING_SLOTS - 1u)];
    r->call_id = cid; r->fname = fn; r->mode = 6; r->nsc = n < 8 ? n : 8;
    for (uint8_t k = 0; k < r->nsc; k++) r->sc[k] = vals[k];
    g_ring_n++;
}
static void ring_rec_src_dst(size_t cid, const char *fn, const uint8_t *p, size_t n, size_t cap) {
    RingSlot *r = &g_ring[g_ring_n & (RING_SLOTS - 1u)];
    r->call_id = cid; r->fname = fn; r->mode = 7;
    r->alen = n < MAX_BUF_LEN ? n : MAX_BUF_LEN;
    r->blen = cap;
    if (r->alen) memcpy(r->a, p, r->alen);
    g_ring_n++;
}
static void ring_rec_buf_sc(size_t cid, const char *fn, const uint8_t *p, size_t n, int64_t sv) {
    RingSlot *r = &g_ring[g_ring_n & (RING_SLOTS - 1u)];
    r->call_id = cid; r->fname = fn; r->mode = 8;
    r->alen = n < MAX_BUF_LEN ? n : MAX_BUF_LEN;
    if (r->alen) memcpy(r->a, p, r->alen);
    r->sc[0] = sv; r->nsc = 1;
    g_ring_n++;
}

static void rw_str(const char *s) {
    size_t n = 0; while (s[n]) n++;
    if (n) { ssize_t _w = write(1, s, n); (void)_w; }
}
static void rw_u64(uint64_t v) {
    char tmp[32]; int i = 0;
    if (v == 0) { tmp[i++] = '0'; }
    else { while (v > 0 && i < 31) { tmp[i++] = (char)('0' + (v % 10u)); v /= 10u; } }
    char rev[32]; for (int j = 0; j < i; j++) rev[j] = tmp[i - 1 - j];
    ssize_t _w = write(1, rev, (size_t)i); (void)_w;
}
static void rw_i64(int64_t v) {
    if (v < 0) {
        rw_str("-");
        rw_u64((uint64_t)(-(v + 1)) + 1ULL);
    } else {
        rw_u64((uint64_t)v);
    }
}
static void rw_hex(const uint8_t *b, size_t n) {
    static const char H[] = "0123456789abcdef";
    char out[MAX_BUF_LEN * 2];
    if (n > MAX_BUF_LEN) n = MAX_BUF_LEN;
    for (size_t i = 0; i < n; i++) {
        out[i * 2] = H[(b[i] >> 4) & 0xFu];
        out[i * 2 + 1] = H[b[i] & 0xFu];
    }
    if (n) { ssize_t _w = write(1, out, n * 2); (void)_w; }
}
static void dump_crash_ring(void) {
    if (g_ring_dumped) return;
    g_ring_dumped = 1;
    size_t total = g_ring_n;
    if (total == 0) return;
    size_t start = total > RING_SLOTS ? total - RING_SLOTS : 0;
    for (size_t i = start; i < total; i++) {
        const RingSlot *r = &g_ring[i & (RING_SLOTS - 1u)];
        if (!r->fname) continue;
        rw_str("CALL "); rw_u64((uint64_t)r->call_id); rw_str(" ");
        rw_str(r->fname); rw_str("(");
        if (r->mode == 1) {
            rw_str("hex:"); rw_hex(r->a, r->alen);
        } else if (r->mode == 2 || r->mode == 9) {
            rw_str("hex:"); rw_hex(r->a, r->alen);
            rw_str(", hex:"); rw_hex(r->b, r->blen);
            if (r->mode == 9) rw_str(", &out");
        } else if (r->mode == 3) {
            rw_str("hex:"); rw_hex(r->a, r->alen);
            rw_str(", "); rw_u64((uint64_t)r->alen);
        } else if (r->mode == 4) {
            rw_str("hex:"); rw_hex(r->a, r->alen);
            rw_str(", "); rw_u64((uint64_t)r->alen);
            rw_str(", &out");
        } else if (r->mode == 5) {
            rw_str("hex:"); rw_hex(r->a, r->alen);
            rw_str(", "); rw_u64((uint64_t)r->alen);
            rw_str(", hex:"); rw_hex(r->b, r->blen);
            rw_str(", "); rw_u64((uint64_t)r->blen);
        } else if (r->mode == 6) {
            for (uint8_t k = 0; k < r->nsc; k++) {
                if (k > 0) rw_str(", ");
                rw_i64(r->sc[k]);
            }
        } else if (r->mode == 7) {
            rw_str("hex:"); rw_hex(r->a, r->alen);
            rw_str(", "); rw_u64((uint64_t)r->alen);
            rw_str(", dst, "); rw_u64((uint64_t)r->blen);
        } else if (r->mode == 8) {
            rw_str("hex:"); rw_hex(r->a, r->alen);
            rw_str(", "); rw_u64((uint64_t)r->alen);
            rw_str(", "); rw_i64(r->sc[0]);
        }
        rw_str(")\n");
    }
}
static void on_crash_signal(int sig) {
    dump_crash_ring();
    signal(sig, SIG_DFL);
    raise(sig);
}
static void install_crash_handlers(void) {
    signal(SIGABRT, on_crash_signal);
    signal(SIGTRAP, on_crash_signal);
    signal(SIGILL, on_crash_signal);
    signal(SIGFPE, on_crash_signal);
#if !defined(__SANITIZE_ADDRESS__) && !(defined(__has_feature) && __has_feature(address_sanitizer))
    signal(SIGSEGV, on_crash_signal);
    signal(SIGBUS, on_crash_signal);
#endif
}

static size_t mutate_buf(const EvoBuf *corpus, size_t ccount, uint8_t *out, int is_cstr) {
    const EvoBuf *base = &corpus[next_u64() % ccount];
    size_t len = base->len;
    if (len > MAX_BUF_LEN) len = MAX_BUF_LEN;
    if (len) memcpy(out, base->data, len);
    int steps = 1 + (int)(next_u64() % 3);
    static const uint8_t INTERESTING[8] = {0x00, 0x01, 0x20, 0x22, 0x5B, 0x7B, 0x7F, 0xFF};
    for (int st = 0; st < steps; st++) {
        uint64_t op = next_u64() % 8;
        if (op == 0 && len > 0) {
            /* bit flip */
            size_t pos = next_u64() % len;
            out[pos] ^= (uint8_t)(1u << (next_u64() % 8));
        } else if (op == 1 && len > 0) {
            /* byte arithmetic */
            size_t pos = next_u64() % len;
            int delta = (int)(next_u64() % 71) - 35;
            out[pos] = (uint8_t)((int)out[pos] + delta);
        } else if (op == 2 && len > 0) {
            /* interesting byte overwrite */
            out[next_u64() % len] = INTERESTING[next_u64() % 8];
        } else if (op == 3 && len < MAX_BUF_LEN - 1) {
            /* insert random byte */
            size_t pos = next_u64() % (len + 1);
            memmove(out + pos + 1, out + pos, len - pos);
            out[pos] = (uint8_t)(next_u64() & 0xFF);
            len++;
        } else if (op == 4 && len > 1) {
            /* delete slice */
            size_t pos = next_u64() % len;
            size_t del = 1 + (next_u64() % (len - pos > 8 ? 8 : len - pos));
            memmove(out + pos, out + pos + del, len - pos - del);
            len -= del;
        } else if (op == 5 && N_DICT_STRS > 1) {
            /* splice mined source-literal token */
            const DictStr *ds = &DICT_STRS[1 + (next_u64() % (N_DICT_STRS - 1))];
            size_t pos = (len > 0) ? (next_u64() % (len + 1)) : 0;
            size_t ins = ds->len;
            if (pos + ins > MAX_BUF_LEN) ins = MAX_BUF_LEN - pos;
            if (ins > 0) {
                memcpy(out + pos, ds->bytes, ins);
                if (pos + ins > len) len = pos + ins;
            }
        } else if (op == 6 && ccount > 1) {
            /* crossover splice with another corpus winner */
            const EvoBuf *other = &corpus[next_u64() % ccount];
            if (other->len > 0 && len > 0) {
                size_t cut = next_u64() % len;
                size_t take = other->len;
                if (cut + take > MAX_BUF_LEN) take = MAX_BUF_LEN - cut;
                memcpy(out + cut, other->data, take);
                len = cut + take;
            }
        } else if (len > 0 && len * 2 <= MAX_BUF_LEN) {
            /* duplicate prefix (triggers nesting / expansion traps) */
            memcpy(out + len, out, len);
            len *= 2;
        }
    }
    if (is_cstr) {
        for (size_t i = 0; i < len; i++) {
            if (out[i] == 0) out[i] = 'a';
        }
    }
    return len;
}
"#,
        );
    }

    s.push_str(
        "int main(int argc, char **argv) {\n\
             setvbuf(stdout, NULL, _IONBF, 0);\n",
    );
    if with_cov_evo {
        s.push_str("    install_crash_handlers();\n");
    }
    s.push_str("    int target = (argc > 1) ? atoi(argv[1]) : -1;\n");

    let prime_divs: [usize; 8] = [1, 3, 7, 11, 17, 23, 29, 31];
    let prime_muls: [usize; 8] = [1, 2, 5, 7, 11, 13, 17, 19];

    for (fn_idx, sig) in sigs.iter().enumerate() {
        let pat = classify_c_sig(sig).expect("filtered sig");
        s.push_str(&format!(
            "    /* === Probe [{fn_idx}]: {} === */\n\
             if (target < 0 || target == {fn_idx}) {{\n\
                 size_t call_id = (size_t){fn_idx} * 10000u;\n\
                 rng_state = 0x9e3779b97f4a7c15ULL ^ (uint64_t)({fn_idx} + 1);\n",
            sig.name
        ));

        match pat {
            CSigPattern::SingleCStr => {
                let has_out = sig.params.len() == 2;
                let (out_decl, arg_p, arg_null, suffix_desc) = if has_out {
                    let decl = match sig.params[1].ty {
                        CType::I32OutPtr => "int32_t outv = 0; ",
                        CType::SizeOutPtr => "size_t outv = 0; ",
                        _ => "int outv = 0; ",
                    };
                    (decl, "p, &outv", "NULL, &outv", ", &out")
                } else {
                    ("", "p", "NULL", "")
                };
                if with_cov_evo {
                    s.push_str("        EvoBuf corpus[MAX_CORPUS]; size_t ccount = 0;\n");
                }
                // Deterministic seeds (B_STRS + NULL + mined DICT_STRS)
                s.push_str(&format!(
                    "        const size_t n_str = sizeof(B_STRS) / sizeof(B_STRS[0]);\n\
                             for (size_t i = 0; i < n_str; i++) {{\n\
                                 size_t l = strlen(B_STRS[i]);\n\
                                 char *p = alloc_exact_cstr((const uint8_t *)B_STRS[i], l);\n\
                                 {out_decl}\n\
                                 printf(\"CALL %zu {}(hex:\", call_id); print_hex((const uint8_t *)B_STRS[i], l); printf(\"{suffix_desc})\\n\");\n\
                                 {} {}\n\
                                 {} call_id++; free(p);\n\
                             }}\n\
                             {{ {out_decl} printf(\"CALL %zu {}(NULL{suffix_desc})\\n\", call_id);\n\
                             {}\n\
                             call_id++; }}\n",
                    sig.name,
                    if with_cov_evo { "g_new_edges = 0;" } else { "" },
                    emit_c_call_and_ret(sig, arg_p, ""),
                    if with_cov_evo {
                        "if (g_new_edges > 0 && ccount < MAX_CORPUS) {\n\
                                 size_t cl = l < MAX_BUF_LEN ? l : MAX_BUF_LEN;\n\
                                 corpus[ccount].len = cl; if (cl) memcpy(corpus[ccount].data, B_STRS[i], cl); ccount++;\n\
                             }"
                        .to_string()
                    } else {
                        String::new()
                    },
                    sig.name,
                    emit_c_call_and_ret(sig, arg_null, ""),
                ));

                // Mined dictionary strings
                s.push_str(&format!(
                    "        for (size_t i = 1; i < N_DICT_STRS; i++) {{\n\
                                 size_t l = DICT_STRS[i].len;\n\
                                 char *p = alloc_exact_cstr(DICT_STRS[i].bytes, l);\n\
                                 {out_decl}\n\
                                 printf(\"CALL %zu {}(hex:\", call_id); print_hex(DICT_STRS[i].bytes, l); printf(\"{suffix_desc})\\n\");\n\
                                 {} {}\n\
                                 {} call_id++; free(p);\n\
                             }}\n",
                    sig.name,
                    if with_cov_evo { "g_new_edges = 0;" } else { "" },
                    emit_c_call_and_ret(sig, arg_p, ""),
                    if with_cov_evo {
                        "if (g_new_edges > 0 && ccount < MAX_CORPUS) { corpus[ccount].len = l; memcpy(corpus[ccount].data, DICT_STRS[i].bytes, l); ccount++; }"
                    } else {
                        ""
                    }
                ));

                if with_cov_evo {
                    s.push_str(&format!(
                        "        if (ccount == 0) {{ corpus[0].len = 2; corpus[0].data[0] = '{{'; corpus[0].data[1] = '}}'; ccount = 1; }}\n\
                                 size_t evo_id = (size_t){fn_idx} * 10000u + 5000u;\n\
                                 uint64_t t0 = now_ms(); size_t evo_n = 0;\n\
                                 uint8_t mut[MAX_BUF_LEN];\n\
                                 for (size_t it = 0; it < 20000; it++) {{\n\
                                     if ((it & 255u) == 255u && (now_ms() - t0) > 220ULL) break;\n\
                                     size_t ml = mutate_buf(corpus, ccount, mut, 1);\n\
                                     char *p = alloc_exact_cstr(mut, ml);\n\
                                     {out_decl}\n\
                                     ring_rec_str1(evo_id, \"{}\", mut, ml);\n\
                                     g_new_edges = 0;\n\
                                     (void){}({arg_p});\n\
                                     free(p);\n\
                                     if (g_new_edges > 0) {{\n\
                                         if (ccount < MAX_CORPUS) {{ corpus[ccount].len = ml; if (ml) memcpy(corpus[ccount].data, mut, ml); ccount++; }}\n\
                                         printf(\"EVO_STR {fn_idx} \"); print_hex(mut, ml); printf(\"\\n\");\n\
                                     }}\n\
                                     evo_id++; evo_n++;\n\
                                 }}\n\
                                 printf(\"COV {fn_idx} %u %u %zu %zu\\n\", g_edges_hit, g_total_edges, evo_n, ccount);\n",
                        sig.name, sig.name
                    ));
                } else if let Some(evos) = replay_evo.get(&fn_idx) {
                    s.push_str(&format!("        call_id = (size_t){fn_idx} * 10000u + 5000u;\n"));
                    for ev in evos {
                        if let EvoInput::Str(bs) = ev {
                            s.push_str(&format!(
                                "        {{ static const uint8_t eb[] = {}; size_t el = {}; char *p = alloc_exact_cstr(eb, el);\n\
                                           {out_decl}\n\
                                           printf(\"CALL %zu {}(hex:\", call_id); print_hex(eb, el); printf(\"{suffix_desc})\\n\");\n\
                                           {}\n\
                                           call_id++; free(p); }}\n",
                                c_hex_array(bs),
                                bs.len(),
                                sig.name,
                                emit_c_call_and_ret(sig, arg_p, "")
                            ));
                        }
                    }
                }
            }
            CSigPattern::MutCStr => {
                if with_cov_evo {
                    s.push_str("        EvoBuf corpus[MAX_CORPUS]; size_t ccount = 0;\n");
                }
                s.push_str(&format!(
                    "        const size_t n_str = sizeof(B_STRS) / sizeof(B_STRS[0]);\n\
                             for (size_t i = 0; i < n_str; i++) {{\n\
                                 size_t l = strlen(B_STRS[i]);\n\
                                 char *p = alloc_exact_cstr((const uint8_t *)B_STRS[i], l);\n\
                                 printf(\"CALL %zu {}(hex:\", call_id); print_hex((const uint8_t *)B_STRS[i], l); printf(\")\\n\");\n\
                                 {} {}\n\
                                 {} call_id++; free(p);\n\
                             }}\n\
                             printf(\"CALL %zu {}(NULL)\\n\", call_id);\n\
                             {}\n\
                             call_id++;\n",
                    sig.name,
                    if with_cov_evo { "g_new_edges = 0;" } else { "" },
                    emit_c_call_and_ret(sig, "p", ""),
                    if with_cov_evo {
                        "if (g_new_edges > 0 && ccount < MAX_CORPUS) {\n\
                                 size_t cl = l < MAX_BUF_LEN ? l : MAX_BUF_LEN;\n\
                                 corpus[ccount].len = cl; if (cl) memcpy(corpus[ccount].data, B_STRS[i], cl); ccount++;\n\
                             }"
                        .to_string()
                    } else {
                        String::new()
                    },
                    sig.name,
                    emit_c_call_and_ret(sig, "NULL", ""),
                ));
                if with_cov_evo {
                    s.push_str(&format!(
                        "        if (ccount == 0) {{ corpus[0].len = 3; memcpy(corpus[0].data, \" a \", 3); ccount = 1; }}\n\
                                 size_t evo_id = (size_t){fn_idx} * 10000u + 5000u;\n\
                                 uint64_t t0 = now_ms(); size_t evo_n = 0;\n\
                                 uint8_t mut[MAX_BUF_LEN];\n\
                                 for (size_t it = 0; it < 20000; it++) {{\n\
                                     if ((it & 255u) == 255u && (now_ms() - t0) > 220ULL) break;\n\
                                     size_t ml = mutate_buf(corpus, ccount, mut, 1);\n\
                                     char *p = alloc_exact_cstr(mut, ml);\n\
                                     ring_rec_str1(evo_id, \"{}\", mut, ml);\n\
                                     g_new_edges = 0;\n\
                                     (void){}(p);\n\
                                     free(p);\n\
                                     if (g_new_edges > 0) {{\n\
                                         if (ccount < MAX_CORPUS) {{ corpus[ccount].len = ml; if (ml) memcpy(corpus[ccount].data, mut, ml); ccount++; }}\n\
                                         printf(\"EVO_STR {fn_idx} \"); print_hex(mut, ml); printf(\"\\n\");\n\
                                     }}\n\
                                     evo_id++; evo_n++;\n\
                                 }}\n\
                                 printf(\"COV {fn_idx} %u %u %zu %zu\\n\", g_edges_hit, g_total_edges, evo_n, ccount);\n",
                        sig.name, sig.name
                    ));
                } else if let Some(evos) = replay_evo.get(&fn_idx) {
                    s.push_str(&format!("        call_id = (size_t){fn_idx} * 10000u + 5000u;\n"));
                    for ev in evos {
                        if let EvoInput::Str(bs) = ev {
                            s.push_str(&format!(
                                "        {{ static const uint8_t eb[] = {}; size_t el = {}; char *p = alloc_exact_cstr(eb, el);\n\
                                           printf(\"CALL %zu {}(hex:\", call_id); print_hex(eb, el); printf(\")\\n\");\n\
                                           {}\n\
                                           call_id++; free(p); }}\n",
                                c_hex_array(bs),
                                bs.len(),
                                sig.name,
                                emit_c_call_and_ret(sig, "p", "")
                            ));
                        }
                    }
                }
            }
            CSigPattern::DualCStr => {
                let has_out = sig.params.len() == 3;
                if with_cov_evo {
                    s.push_str("        EvoBuf corpus[MAX_CORPUS]; size_t ccount = 0;\n");
                }
                s.push_str(
                    "        static const char *P_STRS[] = {\n\
                                 \"\", \"a\", \"*\", \"?\", \"[a-z]+\", \"[\", \"[a-\", \"\\\\\", \"a*b\", \"^a$\", \"(a|b)\", \"[\\x01-\\xff]\"\n\
                             };\n\
                             const size_t np = sizeof(P_STRS) / sizeof(P_STRS[0]);\n\
                             for (size_t i = 0; i < np; i++) {\n\
                                 for (size_t j = 0; j < np; j++) {\n\
                                     size_t la = strlen(P_STRS[i]), lb = strlen(P_STRS[j]);\n\
                                     char *pa = alloc_exact_cstr((const uint8_t *)P_STRS[i], la);\n\
                                     char *pb = alloc_exact_cstr((const uint8_t *)P_STRS[j], lb);\n",
                );
                if has_out {
                    s.push_str(&format!(
                        "                int outv = 0;\n\
                                         printf(\"CALL %zu {}(hex:\", call_id); print_hex((const uint8_t *)P_STRS[i], la); printf(\", hex:\"); print_hex((const uint8_t *)P_STRS[j], lb); printf(\", &out)\\n\");\n\
                                         {} {}\n",
                        sig.name,
                        if with_cov_evo { "g_new_edges = 0;" } else { "" },
                        emit_c_call_and_ret(sig, "pa, pb, &outv", "")
                    ));
                } else {
                    s.push_str(&format!(
                        "                printf(\"CALL %zu {}(hex:\", call_id); print_hex((const uint8_t *)P_STRS[i], la); printf(\", hex:\"); print_hex((const uint8_t *)P_STRS[j], lb); printf(\")\\n\");\n\
                                         {} {}\n",
                        sig.name,
                        if with_cov_evo { "g_new_edges = 0;" } else { "" },
                        emit_c_call_and_ret(sig, "pa, pb", "")
                    ));
                }
                if with_cov_evo {
                    s.push_str(
                        "                if (g_new_edges > 0 && ccount < MAX_CORPUS) {\n\
                                             size_t cl = la < MAX_BUF_LEN ? la : MAX_BUF_LEN;\n\
                                             corpus[ccount].len = cl; if (cl) memcpy(corpus[ccount].data, P_STRS[i], cl); ccount++;\n\
                                         }\n",
                    );
                }
                s.push_str("                call_id++; free(pa); free(pb);\n            }\n        }\n");
                if with_cov_evo {
                    let call_stmt = if has_out {
                        format!("int ov = 0; (void){}(pa, pb, &ov);", sig.name)
                    } else {
                        format!("(void){}(pa, pb);", sig.name)
                    };
                    let has_out_i = if has_out { 1 } else { 0 };
                    s.push_str(&format!(
                        "        if (ccount == 0) {{ corpus[0].len = 1; corpus[0].data[0] = '['; ccount = 1; }}\n\
                                 size_t evo_id = (size_t){fn_idx} * 10000u + 5000u;\n\
                                 uint64_t t0 = now_ms(); size_t evo_n = 0;\n\
                                 uint8_t muta[MAX_BUF_LEN], mutb[MAX_BUF_LEN];\n\
                                 for (size_t it = 0; it < 20000; it++) {{\n\
                                     if ((it & 255u) == 255u && (now_ms() - t0) > 220ULL) break;\n\
                                     size_t mla = mutate_buf(corpus, ccount, muta, 1);\n\
                                     size_t mlb = mutate_buf(corpus, ccount, mutb, 1);\n\
                                     char *pa = alloc_exact_cstr(muta, mla);\n\
                                     char *pb = alloc_exact_cstr(mutb, mlb);\n\
                                     ring_rec_str2(evo_id, \"{}\", muta, mla, mutb, mlb, {has_out_i});\n\
                                     g_new_edges = 0;\n\
                                     {call_stmt}\n\
                                     free(pa); free(pb);\n\
                                     if (g_new_edges > 0) {{\n\
                                         if (ccount < MAX_CORPUS) {{ corpus[ccount].len = mla; if (mla) memcpy(corpus[ccount].data, muta, mla); ccount++; }}\n\
                                         printf(\"EVO_STR2 {fn_idx} \"); print_hex(muta, mla); printf(\" \"); print_hex(mutb, mlb); printf(\"\\n\");\n\
                                     }}\n\
                                     evo_id++; evo_n++;\n\
                                 }}\n\
                                 printf(\"COV {fn_idx} %u %u %zu %zu\\n\", g_edges_hit, g_total_edges, evo_n, ccount);\n",
                        sig.name
                    ));
                } else if let Some(evos) = replay_evo.get(&fn_idx) {
                    s.push_str(&format!("        call_id = (size_t){fn_idx} * 10000u + 5000u;\n"));
                    for ev in evos {
                        if let EvoInput::DualStr(ba, bb) = ev {
                            s.push_str(&format!(
                                "        {{ static const uint8_t ea[] = {}; static const uint8_t eb[] = {};\n\
                                           size_t la = {}, lb = {};\n\
                                           char *pa = alloc_exact_cstr(ea, la); char *pb = alloc_exact_cstr(eb, lb);\n",
                                c_hex_array(ba),
                                c_hex_array(bb),
                                ba.len(),
                                bb.len()
                            ));
                            if has_out {
                                s.push_str(&format!(
                                    "          int outv = 0;\n\
                                               printf(\"CALL %zu {}(hex:\", call_id); print_hex(ea, la); printf(\", hex:\"); print_hex(eb, lb); printf(\", &out)\\n\");\n\
                                               {}\n",
                                    sig.name,
                                    emit_c_call_and_ret(sig, "pa, pb, &outv", "")
                                ));
                            } else {
                                s.push_str(&format!(
                                    "          printf(\"CALL %zu {}(hex:\", call_id); print_hex(ea, la); printf(\", hex:\"); print_hex(eb, lb); printf(\")\\n\");\n\
                                               {}\n",
                                    sig.name,
                                    emit_c_call_and_ret(sig, "pa, pb", "")
                                ));
                            }
                            s.push_str("          call_id++; free(pa); free(pb); }\n");
                        }
                    }
                }
            }
            CSigPattern::DualBufTwoLens => {
                let ca = if sig.params[0].ty == CType::ConstCharPtr { "(const char *)" } else { "" };
                let cb = if sig.params[2].ty == CType::ConstCharPtr { "(const char *)" } else { "" };
                let la_ty = c_type_str(&sig.params[1].ty);
                let lb_ty = c_type_str(&sig.params[3].ty);
                if with_cov_evo {
                    s.push_str("        EvoBuf corpus[MAX_CORPUS]; size_t ccount = 0;\n");
                }
                s.push_str(
                    "        static const char *G_STRS[] = {\n\
                                 \"\", \"a\", \"*\", \"?\", \"a*b\", \"*a*b*\", \"\\\\*\", \"hello\", \"hello_world\", \"***\"\n\
                             };\n\
                             const size_t ng = sizeof(G_STRS) / sizeof(G_STRS[0]);\n\
                             for (size_t i = 0; i < ng; i++) {\n\
                                 for (size_t j = 0; j < ng; j++) {\n\
                                     size_t la = strlen(G_STRS[i]), lb = strlen(G_STRS[j]);\n\
                                     uint8_t *pa = alloc_exact_bytes((const uint8_t *)G_STRS[i], la);\n\
                                     uint8_t *pb = alloc_exact_bytes((const uint8_t *)G_STRS[j], lb);\n",
                );
                s.push_str(&format!(
                    "                printf(\"CALL %zu {}(hex:\", call_id); print_hex((const uint8_t *)G_STRS[i], la); printf(\", %zu, hex:\", la); print_hex((const uint8_t *)G_STRS[j], lb); printf(\", %zu)\\n\", lb);\n\
                                     {} {}\n",
                    sig.name,
                    if with_cov_evo { "g_new_edges = 0;" } else { "" },
                    emit_c_call_and_ret(
                        sig,
                        &format!("{ca}pa, ({la_ty})la, {cb}pb, ({lb_ty})lb"),
                        ""
                    )
                ));
                if with_cov_evo {
                    s.push_str(
                        "                if (g_new_edges > 0 && ccount < MAX_CORPUS) {\n\
                                             size_t cl = la < MAX_BUF_LEN ? la : MAX_BUF_LEN;\n\
                                             corpus[ccount].len = cl; if (cl) memcpy(corpus[ccount].data, G_STRS[i], cl); ccount++;\n\
                                         }\n",
                    );
                }
                s.push_str("                call_id++; free(pa); free(pb);\n            }\n        }\n");
                if with_cov_evo {
                    s.push_str(&format!(
                        "        if (ccount == 0) {{ corpus[0].len = 1; corpus[0].data[0] = '*'; ccount = 1; }}\n\
                                 size_t evo_id = (size_t){fn_idx} * 10000u + 5000u;\n\
                                 uint64_t t0 = now_ms(); size_t evo_n = 0;\n\
                                 uint8_t muta[MAX_BUF_LEN], mutb[MAX_BUF_LEN];\n\
                                 for (size_t it = 0; it < 20000; it++) {{\n\
                                     if ((it & 255u) == 255u && (now_ms() - t0) > 220ULL) break;\n\
                                     size_t mla = mutate_buf(corpus, ccount, muta, 0);\n\
                                     size_t mlb = mutate_buf(corpus, ccount, mutb, 0);\n\
                                     uint8_t *pa = alloc_exact_bytes(muta, mla);\n\
                                     uint8_t *pb = alloc_exact_bytes(mutb, mlb);\n\
                                     ring_rec_buf2(evo_id, \"{}\", muta, mla, mutb, mlb);\n\
                                     g_new_edges = 0;\n\
                                     (void){}({ca}pa, ({la_ty})mla, {cb}pb, ({lb_ty})mlb);\n\
                                     free(pa); free(pb);\n\
                                     if (g_new_edges > 0) {{\n\
                                         if (ccount < MAX_CORPUS) {{ corpus[ccount].len = mla; if (mla) memcpy(corpus[ccount].data, muta, mla); ccount++; }}\n\
                                         printf(\"EVO_BUF2 {fn_idx} \"); print_hex(muta, mla); printf(\" \"); print_hex(mutb, mlb); printf(\"\\n\");\n\
                                     }}\n\
                                     evo_id++; evo_n++;\n\
                                 }}\n\
                                 printf(\"COV {fn_idx} %u %u %zu %zu\\n\", g_edges_hit, g_total_edges, evo_n, ccount);\n",
                        sig.name, sig.name
                    ));
                } else if let Some(evos) = replay_evo.get(&fn_idx) {
                    s.push_str(&format!("        call_id = (size_t){fn_idx} * 10000u + 5000u;\n"));
                    for ev in evos {
                        if let EvoInput::DualBuf(ba, bb) = ev {
                            s.push_str(&format!(
                                "        {{ static const uint8_t ea[] = {}; static const uint8_t eb[] = {};\n\
                                           size_t la = {}, lb = {};\n\
                                           uint8_t *pa = alloc_exact_bytes(ea, la); uint8_t *pb = alloc_exact_bytes(eb, lb);\n\
                                           printf(\"CALL %zu {}(hex:\", call_id); print_hex(ea, la); printf(\", %zu, hex:\", la); print_hex(eb, lb); printf(\", %zu)\\n\", lb);\n\
                                           {}\n\
                                           call_id++; free(pa); free(pb); }}\n",
                                c_hex_array(ba),
                                c_hex_array(bb),
                                ba.len(),
                                bb.len(),
                                sig.name,
                                emit_c_call_and_ret(
                                    sig,
                                    &format!("{ca}pa, ({la_ty})la, {cb}pb, ({lb_ty})lb"),
                                    ""
                                )
                            ));
                        }
                    }
                }
            }
            CSigPattern::DualBufLen => {
                let pcast = if sig.params[0].ty == CType::ConstCharPtr {
                    "(const char *)"
                } else {
                    ""
                };
                let pcast2 = if sig.params[1].ty == CType::ConstCharPtr {
                    "(const char *)"
                } else {
                    ""
                };
                s.push_str(
                    "        const size_t n_buf = sizeof(B_BUFS) / sizeof(B_BUFS[0]);\n\
                             for (size_t i = 0; i < n_buf; i++) {\n\
                                 for (size_t j = 0; j < n_buf; j++) {\n\
                                     if (!B_BUFS[i].is_null && !B_BUFS[j].is_null && B_BUFS[i].len != B_BUFS[j].len) continue;\n\
                                     size_t l = B_BUFS[i].is_null ? B_BUFS[j].len : B_BUFS[i].len;\n\
                                     if (B_BUFS[i].is_null && B_BUFS[j].is_null) l = B_BUFS[i].len;\n\
                                     uint8_t *pa = alloc_exact(&B_BUFS[i]);\n\
                                     uint8_t *pb = alloc_exact(&B_BUFS[j]);\n",
                );
                s.push_str(&format!(
                    "                printf(\"CALL %zu {}(%s, %s, %zu)\\n\", call_id, B_BUFS[i].tag, B_BUFS[j].tag, l);\n\
                                     {}\n\
                                     call_id++;\n\
                                     free(pa); free(pb);\n\
                                 }}\n\
                             }}\n",
                    sig.name,
                    emit_c_call_and_ret(sig, &format!("{pcast}pa, {pcast2}pb, l"), "")
                ));
                if with_cov_evo {
                    s.push_str(&format!(
                        "        printf(\"COV {fn_idx} %u %u 0 0\\n\", g_edges_hit, g_total_edges);\n"
                    ));
                }
            }
            CSigPattern::SingleBufLen => {
                let is_char = sig.params[0].ty == CType::ConstCharPtr;
                let pcast = if is_char { "(const char *)" } else { "" };
                let has_out = sig.params.len() == 3;
                if with_cov_evo {
                    s.push_str("        EvoBuf corpus[MAX_CORPUS]; size_t ccount = 0;\n");
                }
                s.push_str(
                    "        const size_t n_buf = sizeof(B_BUFS) / sizeof(B_BUFS[0]);\n\
                             for (size_t i = 0; i < n_buf; i++) {\n\
                                 for (int null_out = 0; null_out < ",
                );
                s.push_str(if has_out { "2" } else { "1" });
                s.push_str(
                    "; null_out++) {\n\
                                     uint8_t *pb = alloc_exact(&B_BUFS[i]);\n\
                                     size_t l = B_BUFS[i].len;\n",
                );
                if has_out {
                    match sig.params[2].ty {
                        CType::U32OutPtr => s.push_str("                uint32_t outv = 0xDEADBEEFu;\n                uint32_t *op = null_out ? NULL : &outv;\n"),
                        CType::I32OutPtr => s.push_str("                int32_t outv = -999999;\n                int32_t *op = null_out ? NULL : &outv;\n"),
                        CType::IntOutPtr => s.push_str("                int outv = -999999;\n                int *op = null_out ? NULL : &outv;\n"),
                        CType::SizeOutPtr => s.push_str("                size_t outv = 0;\n                size_t *op = null_out ? NULL : &outv;\n"),
                        _ => {}
                    }
                    s.push_str(&format!(
                        "                printf(\"CALL %zu {}(%s, %zu, %s)\\n\", call_id, B_BUFS[i].tag, l, null_out ? \"NULL\" : \"&out\");\n\
                                         {} {} r = {}({pcast}pb, l, op);\n\
                                         printf(\"RET %zu \", call_id); {} printf(\":out=%\" PRIu64 \"\\n\", (uint64_t)outv);\n",
                        sig.name,
                        if with_cov_evo { "g_new_edges = 0;" } else { "" },
                        c_type_str(&sig.ret),
                        sig.name,
                        c_fmt_expr(&sig.ret, "r")
                    ));
                } else {
                    s.push_str(&format!(
                        "                printf(\"CALL %zu {}(%s, %zu)\\n\", call_id, B_BUFS[i].tag, l);\n\
                                         {} {}\n",
                        sig.name,
                        if with_cov_evo { "g_new_edges = 0;" } else { "" },
                        emit_c_call_and_ret(sig, &format!("{pcast}pb, l"), "")
                    ));
                }
                if with_cov_evo {
                    s.push_str(
                        "                if (g_new_edges > 0 && !B_BUFS[i].is_null && ccount < MAX_CORPUS) {\n\
                                             corpus[ccount].len = l;\n\
                                             if (l) memcpy(corpus[ccount].data, B_BUFS[i].bytes, l);\n\
                                             ccount++;\n\
                                         }\n",
                    );
                }
                s.push_str(
                    "                call_id++;\n\
                                     free(pb);\n\
                                 }\n\
                             }\n",
                );

                // Also seed mined source literals deterministically
                s.push_str("        for (size_t i = 1; i < N_DICT_STRS; i++) {\n");
                s.push_str(
                    "            size_t l = DICT_STRS[i].len;\n\
                                 uint8_t *pb = alloc_exact_bytes(DICT_STRS[i].bytes, l);\n",
                );
                if has_out {
                    match sig.params[2].ty {
                        CType::U32OutPtr => s.push_str("            uint32_t outv = 0xDEADBEEFu; uint32_t *op = &outv;\n"),
                        CType::I32OutPtr => s.push_str("            int32_t outv = -999999; int32_t *op = &outv;\n"),
                        CType::IntOutPtr => s.push_str("            int outv = -999999; int *op = &outv;\n"),
                        CType::SizeOutPtr => s.push_str("            size_t outv = 0; size_t *op = &outv;\n"),
                        _ => {}
                    }
                    s.push_str(&format!(
                        "            printf(\"CALL %zu {}(hex:\", call_id); print_hex(DICT_STRS[i].bytes, l); printf(\", %zu, &out)\\n\", l);\n\
                                     {} {} r = {}({pcast}pb, l, op);\n\
                                     printf(\"RET %zu \", call_id); {} printf(\":out=%\" PRIu64 \"\\n\", (uint64_t)outv);\n",
                        sig.name,
                        if with_cov_evo { "g_new_edges = 0;" } else { "" },
                        c_type_str(&sig.ret),
                        sig.name,
                        c_fmt_expr(&sig.ret, "r")
                    ));
                } else {
                    s.push_str(&format!(
                        "            printf(\"CALL %zu {}(hex:\", call_id); print_hex(DICT_STRS[i].bytes, l); printf(\", %zu)\\n\", l);\n\
                                     {} {}\n",
                        sig.name,
                        if with_cov_evo { "g_new_edges = 0;" } else { "" },
                        emit_c_call_and_ret(sig, &format!("{pcast}pb, l"), "")
                    ));
                }
                if with_cov_evo {
                    s.push_str(
                        "            if (g_new_edges > 0 && ccount < MAX_CORPUS) {\n\
                                         corpus[ccount].len = l;\n\
                                         if (l) memcpy(corpus[ccount].data, DICT_STRS[i].bytes, l);\n\
                                         ccount++;\n\
                                     }\n",
                    );
                }
                s.push_str("            call_id++; free(pb);\n        }\n");

                if with_cov_evo {
                    let call_stmt = if has_out {
                        match sig.params[2].ty {
                            CType::U32OutPtr => format!("uint32_t ov = 0; (void){}({pcast}pb, ml, &ov);", sig.name),
                            CType::I32OutPtr => format!("int32_t ov = 0; (void){}({pcast}pb, ml, &ov);", sig.name),
                            CType::IntOutPtr => format!("int ov = 0; (void){}({pcast}pb, ml, &ov);", sig.name),
                            CType::SizeOutPtr => format!("size_t ov = 0; (void){}({pcast}pb, ml, &ov);", sig.name),
                            _ => String::new(),
                        }
                    } else {
                        format!("(void){}({pcast}pb, ml);", sig.name)
                    };
                    let has_out_i = if has_out { 1 } else { 0 };
                    s.push_str(&format!(
                        "        if (ccount == 0) {{ corpus[0].len = 1; corpus[0].data[0] = 'A'; ccount = 1; }}\n\
                                 size_t evo_id = (size_t){fn_idx} * 10000u + 5000u;\n\
                                 uint64_t t0 = now_ms(); size_t evo_n = 0;\n\
                                 uint8_t mut[MAX_BUF_LEN];\n\
                                 for (size_t it = 0; it < 20000; it++) {{\n\
                                     if ((it & 255u) == 255u && (now_ms() - t0) > 220ULL) break;\n\
                                     size_t ml = mutate_buf(corpus, ccount, mut, 0);\n\
                                     uint8_t *pb = alloc_exact_bytes(mut, ml);\n\
                                     ring_rec_buf1(evo_id, \"{}\", mut, ml, {has_out_i});\n\
                                     g_new_edges = 0;\n\
                                     {call_stmt}\n\
                                     free(pb);\n\
                                     if (g_new_edges > 0) {{\n\
                                         if (ccount < MAX_CORPUS) {{ corpus[ccount].len = ml; if (ml) memcpy(corpus[ccount].data, mut, ml); ccount++; }}\n\
                                         printf(\"EVO_BUF {fn_idx} \"); print_hex(mut, ml); printf(\"\\n\");\n\
                                     }}\n\
                                     evo_id++; evo_n++;\n\
                                 }}\n\
                                 printf(\"COV {fn_idx} %u %u %zu %zu\\n\", g_edges_hit, g_total_edges, evo_n, ccount);\n",
                        sig.name
                    ));
                } else if let Some(evos) = replay_evo.get(&fn_idx) {
                    s.push_str(&format!("        call_id = (size_t){fn_idx} * 10000u + 5000u;\n"));
                    for ev in evos {
                        if let EvoInput::Buf(bs) = ev {
                            s.push_str(&format!(
                                "        {{ static const uint8_t eb[] = {}; size_t el = {}; uint8_t *pb = alloc_exact_bytes(eb, el);\n",
                                c_hex_array(bs),
                                bs.len()
                            ));
                            if has_out {
                                match sig.params[2].ty {
                                    CType::U32OutPtr => s.push_str("          uint32_t outv = 0xDEADBEEFu; uint32_t *op = &outv;\n"),
                                    CType::I32OutPtr => s.push_str("          int32_t outv = -999999; int32_t *op = &outv;\n"),
                                    CType::IntOutPtr => s.push_str("          int outv = -999999; int *op = &outv;\n"),
                                    CType::SizeOutPtr => s.push_str("          size_t outv = 0; size_t *op = &outv;\n"),
                                    _ => {}
                                }
                                s.push_str(&format!(
                                    "          printf(\"CALL %zu {}(hex:\", call_id); print_hex(eb, el); printf(\", %zu, &out)\\n\", el);\n\
                                               {} r = {}({pcast}pb, el, op);\n\
                                               printf(\"RET %zu \", call_id); {} printf(\":out=%\" PRIu64 \"\\n\", (uint64_t)outv);\n",
                                    sig.name,
                                    c_type_str(&sig.ret),
                                    sig.name,
                                    c_fmt_expr(&sig.ret, "r")
                                ));
                            } else {
                                s.push_str(&format!(
                                    "          printf(\"CALL %zu {}(hex:\", call_id); print_hex(eb, el); printf(\", %zu)\\n\", el);\n\
                                               {}\n",
                                    sig.name,
                                    emit_c_call_and_ret(sig, &format!("{pcast}pb, el"), "")
                                ));
                            }
                            s.push_str("          call_id++; free(pb); }\n");
                        }
                    }
                }
            }
            CSigPattern::MutBufLen => {
                let pcast = match sig.params[0].ty {
                    CType::CharMutPtr => "(char *)",
                    CType::VoidMutPtr => "(void *)",
                    _ => "",
                };
                let lty = c_type_str(&sig.params[1].ty);
                if with_cov_evo {
                    s.push_str("        EvoBuf corpus[MAX_CORPUS]; size_t ccount = 0;\n");
                }
                s.push_str(
                    "        const size_t n_buf = sizeof(B_BUFS) / sizeof(B_BUFS[0]);\n\
                             for (size_t i = 0; i < n_buf; i++) {\n\
                                 uint8_t *pb = alloc_exact(&B_BUFS[i]);\n\
                                 size_t l = B_BUFS[i].len;\n",
                );
                s.push_str(&format!(
                    "            printf(\"CALL %zu {}(%s, %zu)\\n\", call_id, B_BUFS[i].tag, l);\n\
                                 {} {}\n",
                    sig.name,
                    if with_cov_evo { "g_new_edges = 0;" } else { "" },
                    emit_c_call_and_ret(sig, &format!("{pcast}pb, ({lty})l"), "")
                ));
                if with_cov_evo {
                    s.push_str(
                        "            if (g_new_edges > 0 && !B_BUFS[i].is_null && ccount < MAX_CORPUS) {\n\
                                         corpus[ccount].len = l; if (l) memcpy(corpus[ccount].data, B_BUFS[i].bytes, l); ccount++;\n\
                                     }\n",
                    );
                }
                s.push_str("            call_id++; free(pb);\n        }\n");
                if with_cov_evo {
                    s.push_str(&format!(
                        "        if (ccount == 0) {{ corpus[0].len = 1; corpus[0].data[0] = 'A'; ccount = 1; }}\n\
                                 size_t evo_id = (size_t){fn_idx} * 10000u + 5000u;\n\
                                 uint64_t t0 = now_ms(); size_t evo_n = 0;\n\
                                 uint8_t mut[MAX_BUF_LEN];\n\
                                 for (size_t it = 0; it < 20000; it++) {{\n\
                                     if ((it & 255u) == 255u && (now_ms() - t0) > 220ULL) break;\n\
                                     size_t ml = mutate_buf(corpus, ccount, mut, 0);\n\
                                     uint8_t *pb = alloc_exact_bytes(mut, ml);\n\
                                     ring_rec_buf1(evo_id, \"{}\", mut, ml, 0);\n\
                                     g_new_edges = 0;\n\
                                     (void){}({pcast}pb, ({lty})ml);\n\
                                     free(pb);\n\
                                     if (g_new_edges > 0) {{\n\
                                         if (ccount < MAX_CORPUS) {{ corpus[ccount].len = ml; if (ml) memcpy(corpus[ccount].data, mut, ml); ccount++; }}\n\
                                         printf(\"EVO_BUF {fn_idx} \"); print_hex(mut, ml); printf(\"\\n\");\n\
                                     }}\n\
                                     evo_id++; evo_n++;\n\
                                 }}\n\
                                 printf(\"COV {fn_idx} %u %u %zu %zu\\n\", g_edges_hit, g_total_edges, evo_n, ccount);\n",
                        sig.name, sig.name
                    ));
                } else if let Some(evos) = replay_evo.get(&fn_idx) {
                    s.push_str(&format!("        call_id = (size_t){fn_idx} * 10000u + 5000u;\n"));
                    for ev in evos {
                        if let EvoInput::Buf(bs) = ev {
                            s.push_str(&format!(
                                "        {{ static const uint8_t eb[] = {}; size_t el = {}; uint8_t *pb = alloc_exact_bytes(eb, el);\n\
                                           printf(\"CALL %zu {}(hex:\", call_id); print_hex(eb, el); printf(\", %zu)\\n\", el);\n\
                                           {}\n\
                                           call_id++; free(pb); }}\n",
                                c_hex_array(bs),
                                bs.len(),
                                sig.name,
                                emit_c_call_and_ret(sig, &format!("{pcast}pb, ({lty})el"), "")
                            ));
                        }
                    }
                }
            }
            CSigPattern::BufLenScalar => {
                let pcast = match sig.params[0].ty {
                    CType::ConstCharPtr => "(const char *)",
                    CType::ConstVoidPtr => "(const void *)",
                    _ => "",
                };
                let lty = c_type_str(&sig.params[1].ty);
                let sty = c_type_str(&sig.params[2].ty);
                if with_cov_evo {
                    s.push_str("        EvoBuf corpus[MAX_CORPUS]; size_t ccount = 0;\n");
                }
                s.push_str(
                    "        static const int64_t FLGS[] = {0, 1, 2, -1, 16, 255, 0x7FFFFFFF};\n\
                             const size_t n_buf = sizeof(B_BUFS) / sizeof(B_BUFS[0]);\n\
                             for (size_t fi = 0; fi < 7; fi++) {\n\
                                 for (size_t i = 0; i < n_buf; i++) {\n\
                                     uint8_t *pb = alloc_exact(&B_BUFS[i]);\n\
                                     size_t l = B_BUFS[i].len;\n",
                );
                s.push_str(&format!(
                    "                {sty} sv = ({sty})FLGS[fi];\n\
                                     printf(\"CALL %zu {}(%s, %zu, %\" PRId64 \")\\n\", call_id, B_BUFS[i].tag, l, (int64_t)sv);\n\
                                     {} {}\n",
                    sig.name,
                    if with_cov_evo { "g_new_edges = 0;" } else { "" },
                    emit_c_call_and_ret(sig, &format!("{pcast}pb, ({lty})l, sv"), "")
                ));
                if with_cov_evo {
                    s.push_str(
                        "                if (g_new_edges > 0 && !B_BUFS[i].is_null && ccount < MAX_CORPUS) {\n\
                                             corpus[ccount].len = l; if (l) memcpy(corpus[ccount].data, B_BUFS[i].bytes, l); ccount++;\n\
                                         }\n",
                    );
                }
                s.push_str("                call_id++; free(pb);\n            }\n        }\n");
                if with_cov_evo {
                    s.push_str(&format!(
                        "        if (ccount == 0) {{ corpus[0].len = 1; corpus[0].data[0] = 'A'; ccount = 1; }}\n\
                                 size_t evo_id = (size_t){fn_idx} * 10000u + 5000u;\n\
                                 uint64_t t0 = now_ms(); size_t evo_n = 0;\n\
                                 uint8_t mut[MAX_BUF_LEN];\n\
                                 for (size_t it = 0; it < 20000; it++) {{\n\
                                     if ((it & 255u) == 255u && (now_ms() - t0) > 220ULL) break;\n\
                                     size_t ml = mutate_buf(corpus, ccount, mut, 0);\n\
                                     int64_t raw_sv = (N_MINED_INTS > 1 && (it & 3u) == 0) ? MINED_INTS[1 + (next_u64() % (N_MINED_INTS - 1))] : FLGS[next_u64() % 7];\n\
                                     {sty} sv = ({sty})raw_sv;\n\
                                     uint8_t *pb = alloc_exact_bytes(mut, ml);\n\
                                     ring_rec_buf_sc(evo_id, \"{}\", mut, ml, (int64_t)sv);\n\
                                     g_new_edges = 0;\n\
                                     (void){}({pcast}pb, ({lty})ml, sv);\n\
                                     free(pb);\n\
                                     if (g_new_edges > 0) {{\n\
                                         if (ccount < MAX_CORPUS) {{ corpus[ccount].len = ml; if (ml) memcpy(corpus[ccount].data, mut, ml); ccount++; }}\n\
                                         printf(\"EVO_BUF_SC {fn_idx} \"); print_hex(mut, ml); printf(\" %\" PRId64 \"\\n\", (int64_t)sv);\n\
                                     }}\n\
                                     evo_id++; evo_n++;\n\
                                 }}\n\
                                 printf(\"COV {fn_idx} %u %u %zu %zu\\n\", g_edges_hit, g_total_edges, evo_n, ccount);\n",
                        sig.name, sig.name
                    ));
                } else if let Some(evos) = replay_evo.get(&fn_idx) {
                    s.push_str(&format!("        call_id = (size_t){fn_idx} * 10000u + 5000u;\n"));
                    for ev in evos {
                        if let EvoInput::BufScalar(bs, sv) = ev {
                            s.push_str(&format!(
                                "        {{ static const uint8_t eb[] = {}; size_t el = {};\n\
                                           uint8_t *pb = alloc_exact_bytes(eb, el); {sty} sv = ({sty})({sv}LL);\n\
                                           printf(\"CALL %zu {}(hex:\", call_id); print_hex(eb, el); printf(\", %zu, %\" PRId64 \")\\n\", el, (int64_t)sv);\n\
                                           {}\n\
                                           call_id++; free(pb); }}\n",
                                c_hex_array(bs),
                                bs.len(),
                                sig.name,
                                emit_c_call_and_ret(sig, &format!("{pcast}pb, ({lty})el, sv"), "")
                            ));
                        }
                    }
                }
            }
            CSigPattern::SrcLenDstCap => {
                let src_cast = match sig.params[0].ty {
                    CType::ConstCharPtr => "(const char *)",
                    CType::ConstVoidPtr => "(const void *)",
                    _ => "",
                };
                let dst_cast = match sig.params[2].ty {
                    CType::CharMutPtr => "(char *)",
                    CType::VoidMutPtr => "(void *)",
                    _ => "",
                };
                let sl_ty = c_type_str(&sig.params[1].ty);
                let dc_ty = c_type_str(&sig.params[3].ty);
                if with_cov_evo {
                    s.push_str("        EvoBuf corpus[MAX_CORPUS]; size_t ccount = 0;\n");
                }
                s.push_str(
                    "        static const size_t CAPS[] = {0, 1, 2, 4, 16, 64, 256};\n\
                             const size_t n_buf = sizeof(B_BUFS) / sizeof(B_BUFS[0]);\n\
                             for (size_t ci = 0; ci < 7; ci++) {\n\
                                 size_t cap = CAPS[ci];\n\
                                 for (size_t i = 0; i < n_buf; i++) {\n\
                                     if (B_BUFS[i].is_null) continue;\n\
                                     size_t sl = B_BUFS[i].len;\n\
                                     uint8_t *src = alloc_exact_bytes(B_BUFS[i].bytes, sl);\n\
                                     uint8_t *dst = (uint8_t *)malloc(cap ? cap : 1);\n\
                                     if (dst && cap) memset(dst, 0xAA, cap);\n",
                );
                s.push_str(&format!(
                    "                printf(\"CALL %zu {}(%s, %zu, dst, %zu)\\n\", call_id, B_BUFS[i].tag, sl, cap);\n\
                                     {} {}\n",
                    sig.name,
                    if with_cov_evo { "g_new_edges = 0;" } else { "" },
                    emit_c_call_and_ret(
                        sig,
                        &format!("{src_cast}src, ({sl_ty})sl, {dst_cast}dst, ({dc_ty})cap"),
                        ""
                    )
                ));
                if with_cov_evo {
                    s.push_str(
                        "                if (g_new_edges > 0 && ccount < MAX_CORPUS) {\n\
                                             corpus[ccount].len = sl; if (sl) memcpy(corpus[ccount].data, B_BUFS[i].bytes, sl); ccount++;\n\
                                         }\n",
                    );
                }
                s.push_str("                call_id++; free(src); free(dst);\n            }\n        }\n");
                if with_cov_evo {
                    s.push_str(&format!(
                        "        if (ccount == 0) {{ corpus[0].len = 4; memcpy(corpus[0].data, \"AAAA\", 4); ccount = 1; }}\n\
                                 size_t evo_id = (size_t){fn_idx} * 10000u + 5000u;\n\
                                 uint64_t t0 = now_ms(); size_t evo_n = 0;\n\
                                 uint8_t mut[MAX_BUF_LEN];\n\
                                 for (size_t it = 0; it < 20000; it++) {{\n\
                                     if ((it & 255u) == 255u && (now_ms() - t0) > 220ULL) break;\n\
                                     size_t ml = mutate_buf(corpus, ccount, mut, 0);\n\
                                     size_t cap = CAPS[next_u64() % 7];\n\
                                     uint8_t *src = alloc_exact_bytes(mut, ml);\n\
                                     uint8_t *dst = (uint8_t *)malloc(cap ? cap : 1);\n\
                                     ring_rec_src_dst(evo_id, \"{}\", mut, ml, cap);\n\
                                     g_new_edges = 0;\n\
                                     (void){}({src_cast}src, ({sl_ty})ml, {dst_cast}dst, ({dc_ty})cap);\n\
                                     free(src); free(dst);\n\
                                     if (g_new_edges > 0) {{\n\
                                         if (ccount < MAX_CORPUS) {{ corpus[ccount].len = ml; if (ml) memcpy(corpus[ccount].data, mut, ml); ccount++; }}\n\
                                         printf(\"EVO_SRC_DST {fn_idx} \"); print_hex(mut, ml); printf(\" %zu\\n\", cap);\n\
                                     }}\n\
                                     evo_id++; evo_n++;\n\
                                 }}\n\
                                 printf(\"COV {fn_idx} %u %u %zu %zu\\n\", g_edges_hit, g_total_edges, evo_n, ccount);\n",
                        sig.name, sig.name
                    ));
                } else if let Some(evos) = replay_evo.get(&fn_idx) {
                    s.push_str(&format!("        call_id = (size_t){fn_idx} * 10000u + 5000u;\n"));
                    for ev in evos {
                        if let EvoInput::SrcDstCap(bs, cap) = ev {
                            s.push_str(&format!(
                                "        {{ static const uint8_t eb[] = {}; size_t el = {}; size_t cap = {};\n\
                                           uint8_t *src = alloc_exact_bytes(eb, el);\n\
                                           uint8_t *dst = (uint8_t *)malloc(cap ? cap : 1);\n\
                                           if (dst && cap) memset(dst, 0xAA, cap);\n\
                                           printf(\"CALL %zu {}(hex:\", call_id); print_hex(eb, el); printf(\", %zu, dst, %zu)\\n\", el, cap);\n\
                                           {}\n\
                                           call_id++; free(src); free(dst); }}\n",
                                c_hex_array(bs),
                                bs.len(),
                                cap,
                                sig.name,
                                emit_c_call_and_ret(
                                    sig,
                                    &format!("{src_cast}src, ({sl_ty})el, {dst_cast}dst, ({dc_ty})cap"),
                                    ""
                                )
                            ));
                        }
                    }
                }
            }
            CSigPattern::DstCapSrcLen => {
                let dst_cast = match sig.params[0].ty {
                    CType::CharMutPtr => "(char *)",
                    CType::VoidMutPtr => "(void *)",
                    _ => "",
                };
                let src_cast = match sig.params[2].ty {
                    CType::ConstCharPtr => "(const char *)",
                    CType::ConstVoidPtr => "(const void *)",
                    _ => "",
                };
                let has_srclen = sig.params.len() == 4;
                let call_args = if has_srclen {
                    format!("{dst_cast}dst, cap, {src_cast}src, sl")
                } else {
                    format!("{dst_cast}dst, cap, {src_cast}src")
                };
                s.push_str(
                    "        static const size_t CAPS[] = {0, 1, 2, 4, 8, 32};\n\
                             const size_t n_buf = sizeof(B_BUFS) / sizeof(B_BUFS[0]);\n\
                             for (size_t ci = 0; ci < 6; ci++) {\n\
                                 size_t cap = CAPS[ci];\n\
                                 for (size_t i = 0; i < n_buf; i++) {\n\
                                     if (B_BUFS[i].is_null) continue;\n\
                                     size_t sl = B_BUFS[i].len;\n\
                                     uint8_t *dst = (uint8_t *)malloc(cap ? cap : 1);\n\
                                     if (dst && cap) memset(dst, 0xAA, cap);\n\
                                     uint8_t *src = (uint8_t *)alloc_exact_cstr(B_BUFS[i].bytes, sl);\n",
                );
                s.push_str(&format!(
                    "                printf(\"CALL %zu {}(cap=%zu, %s, %zu)\\n\", call_id, cap, B_BUFS[i].tag, sl);\n\
                                     {}\n\
                                     call_id++; free(dst); free(src);\n\
                                 }}\n\
                             }}\n",
                    sig.name,
                    emit_c_call_and_ret(sig, &call_args, "")
                ));
                if with_cov_evo {
                    s.push_str(&format!(
                        "        printf(\"COV {fn_idx} %u %u 0 0\\n\", g_edges_hit, g_total_edges);\n"
                    ));
                }
            }
            CSigPattern::PureScalar => {
                let n_params = sig.params.len();
                let total_iters: usize = if n_params == 1 {
                    32
                } else if n_params == 2 {
                    256
                } else {
                    384
                };
                let has_float = sig
                    .params
                    .iter()
                    .any(|p| matches!(p.ty, CType::Float | CType::Double));
                let evo_scalar = with_cov_evo && !has_float;
                if evo_scalar {
                    s.push_str("        int64_t sc_corpus[MAX_CORPUS][8]; size_t sc_cnt = 0;\n");
                }
                s.push_str(&format!(
                    "        for (size_t iter = 0; iter < {total_iters}; iter++) {{\n"
                ));
                for (idx, p) in sig.params.iter().enumerate() {
                    let d = prime_divs[idx % prime_divs.len()];
                    let m = prime_muls[idx % prime_muls.len()];
                    let pick = match p.ty {
                        CType::Bool => format!("            bool a{idx} = ((iter + {idx}) & 1u) != 0;\n"),
                        CType::I8 => format!(
                            "            int8_t a{idx} = (iter < 16 && N_MINED_INTS > 1) ? (int8_t)MINED_INTS[(iter + {idx}) % N_MINED_INTS] : (int8_t)B_I32[(iter / {d} + iter * {m}) % (sizeof(B_I32)/sizeof(B_I32[0]))];\n"
                        ),
                        CType::I16 => format!(
                            "            int16_t a{idx} = (iter < 16 && N_MINED_INTS > 1) ? (int16_t)MINED_INTS[(iter + {idx}) % N_MINED_INTS] : (int16_t)B_I32[(iter / {d} + iter * {m}) % (sizeof(B_I32)/sizeof(B_I32[0]))];\n"
                        ),
                        CType::I32 | CType::Int => format!(
                            "            {} a{idx} = (iter < 140) ? B_I32[(iter / {d} + iter * {m}) % (sizeof(B_I32)/sizeof(B_I32[0]))] : (iter < 280) ? B_I32_POS[(iter / {d} + (iter - 140) * {m}) % (sizeof(B_I32_POS)/sizeof(B_I32_POS[0]))] : (iter < 330 && N_MINED_INTS > 1) ? (int32_t)MINED_INTS[(iter / {d} + iter * {m}) % N_MINED_INTS] : (int32_t)(next_u64() & 0xFFFFFFFFu);\n",
                            c_type_str(&p.ty)
                        ),
                        CType::I64 => format!(
                            "            int64_t a{idx} = (iter < 240) ? B_I64[(iter / {d} + iter * {m}) % (sizeof(B_I64)/sizeof(B_I64[0]))] : (iter < 310 && N_MINED_INTS > 1) ? MINED_INTS[(iter + {idx}) % N_MINED_INTS] : (int64_t)next_u64();\n"
                        ),
                        CType::U8 => format!(
                            "            uint8_t a{idx} = (uint8_t)B_U32[(iter / {d} + iter * {m}) % (sizeof(B_U32)/sizeof(B_U32[0]))];\n"
                        ),
                        CType::U16 => format!(
                            "            uint16_t a{idx} = (uint16_t)B_U32[(iter / {d} + iter * {m}) % (sizeof(B_U32)/sizeof(B_U32[0]))];\n"
                        ),
                        CType::U32 | CType::UInt => {
                            if p.name == "cap" {
                                format!(
                                    "            {} a{idx} = (uint32_t)(1u << (iter % 12));\n",
                                    c_type_str(&p.ty)
                                )
                            } else {
                                format!(
                                    "            {} a{idx} = (iter < 240) ? B_U32[(iter / {d} + iter * {m}) % (sizeof(B_U32)/sizeof(B_U32[0]))] : (iter < 310 && N_MINED_INTS > 1) ? (uint32_t)MINED_INTS[(iter + {idx}) % N_MINED_INTS] : (uint32_t)(next_u64() & 0xFFFFFFFFu);\n",
                                    c_type_str(&p.ty)
                                )
                            }
                        }
                        CType::U64 => format!(
                            "            uint64_t a{idx} = (iter < 260) ? B_U64[(iter / {d} + iter * {m}) % (sizeof(B_U64)/sizeof(B_U64[0]))] : next_u64();\n"
                        ),
                        CType::SizeT => format!(
                            "            size_t a{idx} = (iter < 260) ? B_SZ[(iter / {d} + iter * {m}) % (sizeof(B_SZ)/sizeof(B_SZ[0]))] : (size_t)next_u64();\n"
                        ),
                        CType::Float | CType::Double => format!(
                            "            {} a{idx} = ({})B_FLT[(iter + {}) % (sizeof(B_FLT)/sizeof(B_FLT[0]))];\n",
                            c_type_str(&p.ty),
                            c_type_str(&p.ty),
                            idx * 2
                        ),
                        _ => unreachable!(),
                    };
                    s.push_str(&pick);
                }
                if n_params == 2
                    && matches!(sig.params[0].ty, CType::I32 | CType::Int)
                    && matches!(sig.params[1].ty, CType::I32 | CType::Int)
                {
                    s.push_str(
                        "            if (iter < 225) { a0 = B_I32[(iter / 15) % 19]; a1 = B_I32[(iter % 15) + 4]; }\n",
                    );
                }
                s.push_str(&format!(
                    "            printf(\"CALL %zu {}(\", call_id);\n",
                    sig.name
                ));
                for (idx, p) in sig.params.iter().enumerate() {
                    if idx > 0 {
                        s.push_str("            printf(\", \");\n");
                    }
                    s.push_str(&format!(
                        "            {}\n",
                        c_fmt_expr(&p.ty, &format!("a{idx}"))
                    ));
                }
                let call_args = (0..n_params)
                    .map(|i| format!("a{i}"))
                    .collect::<Vec<_>>()
                    .join(", ");
                s.push_str(&format!(
                    "            printf(\")\\n\");\n\
                                 {} {}\n",
                    if with_cov_evo { "g_new_edges = 0;" } else { "" },
                    emit_c_call_and_ret(sig, &call_args, "")
                ));
                if evo_scalar {
                    s.push_str("            if (g_new_edges > 0 && sc_cnt < MAX_CORPUS) {\n");
                    for idx in 0..n_params {
                        s.push_str(&format!("                sc_corpus[sc_cnt][{idx}] = (int64_t)a{idx};\n"));
                    }
                    s.push_str("                sc_cnt++;\n            }\n");
                }
                s.push_str("            call_id++;\n        }\n");

                // Coverage-guided scalar evolutionary stage (cracks nested magic-value branches!)
                if evo_scalar {
                    s.push_str(&format!(
                        "        if (sc_cnt == 0) {{ for (int k = 0; k < 8; k++) sc_corpus[0][k] = 0; sc_cnt = 1; }}\n\
                                 size_t evo_id = (size_t){fn_idx} * 10000u + 5000u;\n\
                                 uint64_t t0 = now_ms(); size_t evo_n = 0;\n\
                                 for (size_t it = 0; it < 20000; it++) {{\n\
                                     if ((it & 255u) == 255u && (now_ms() - t0) > 220ULL) break;\n\
                                     int64_t cur[8];\n\
                                     size_t pick = next_u64() % sc_cnt;\n\
                                     for (int k = 0; k < {n_params}; k++) cur[k] = sc_corpus[pick][k];\n\
                                     int nmut = 1 + (int)(next_u64() % 2);\n\
                                     for (int m = 0; m < nmut; m++) {{\n\
                                         int k = (int)(next_u64() % {n_params});\n\
                                         uint64_t op = next_u64() % 6;\n\
                                         if (op == 0 && N_MINED_INTS > 1) cur[k] = MINED_INTS[1 + (next_u64() % (N_MINED_INTS - 1))];\n\
                                         else if (op == 1) cur[k] = (int64_t)((uint64_t)cur[k] + (uint64_t)((int64_t)(next_u64() % 71) - 35));\n\
                                         else if (op == 2) cur[k] = (int64_t)((uint64_t)cur[k] ^ (1ULL << (next_u64() % 31)));\n\
                                         else if (op == 3) cur[k] = (int64_t)B_I32[next_u64() % (sizeof(B_I32)/sizeof(B_I32[0]))];\n\
                                         else if (op == 4 && sc_cnt > 1) cur[k] = sc_corpus[next_u64() % sc_cnt][k];\n\
                                         else cur[k] = (int64_t)(int32_t)(next_u64() & 0xFFFFFFFFu);\n\
                                     }}\n"
                    ));
                    for (idx, p) in sig.params.iter().enumerate() {
                        if p.name == "cap" && matches!(p.ty, CType::U32 | CType::UInt) {
                            s.push_str(&format!(
                                "            {} a{idx} = (uint32_t)(1u << ((uint64_t)cur[{idx}] & 11u));\n",
                                c_type_str(&p.ty)
                            ));
                        } else {
                            s.push_str(&format!(
                                "            {} a{idx} = ({})cur[{idx}];\n",
                                c_type_str(&p.ty),
                                c_type_str(&p.ty)
                            ));
                        }
                    }
                    s.push_str("            int64_t rec_v[8];\n");
                    for idx in 0..n_params {
                        s.push_str(&format!("            rec_v[{idx}] = (int64_t)a{idx};\n"));
                    }
                    s.push_str(&format!(
                        "            ring_rec_scalars(evo_id, \"{}\", rec_v, {n_params});\n\
                                     g_new_edges = 0;\n\
                                     (void){}({});\n\
                                     if (g_new_edges > 0) {{\n\
                                         if (sc_cnt < MAX_CORPUS) {{\n",
                        sig.name, sig.name, call_args
                    ));
                    for idx in 0..n_params {
                        s.push_str(&format!(
                            "                    sc_corpus[sc_cnt][{idx}] = (int64_t)a{idx};\n"
                        ));
                    }
                    s.push_str(&format!(
                        "                    sc_cnt++;\n\
                                         }}\n\
                                         printf(\"EVO_SCALAR {fn_idx}\");\n"
                    ));
                    for idx in 0..n_params {
                        s.push_str(&format!(
                            "                printf(\" %\" PRId64, (int64_t)a{idx});\n"
                        ));
                    }
                    s.push_str(&format!(
                        "                printf(\"\\n\");\n\
                                     }}\n\
                                     evo_id++; evo_n++;\n\
                                 }}\n\
                                 printf(\"COV {fn_idx} %u %u %zu %zu\\n\", g_edges_hit, g_total_edges, evo_n, sc_cnt);\n"
                    ));
                } else if with_cov_evo {
                    s.push_str(&format!(
                        "        printf(\"COV {fn_idx} %u %u 0 0\\n\", g_edges_hit, g_total_edges);\n"
                    ));
                } else if let Some(evos) = replay_evo.get(&fn_idx) {
                    s.push_str(&format!(
                        "        call_id = (size_t){fn_idx} * 10000u + 5000u;\n"
                    ));
                    for ev in evos {
                        if let EvoInput::Scalars(vals) = ev {
                            if vals.len() == n_params {
                                s.push_str("        {\n");
                                for (idx, p) in sig.params.iter().enumerate() {
                                    s.push_str(&format!(
                                        "            {} a{idx} = ({})({}LL);\n",
                                        c_type_str(&p.ty),
                                        c_type_str(&p.ty),
                                        vals[idx]
                                    ));
                                }
                                s.push_str(&format!(
                                    "            printf(\"CALL %zu {}(\", call_id);\n",
                                    sig.name
                                ));
                                for (idx, p) in sig.params.iter().enumerate() {
                                    if idx > 0 {
                                        s.push_str("            printf(\", \");\n");
                                    }
                                    s.push_str(&format!(
                                        "            {}\n",
                                        c_fmt_expr(&p.ty, &format!("a{idx}"))
                                    ));
                                }
                                s.push_str(&format!(
                                    "            printf(\")\\n\");\n\
                                                 {}\n\
                                                 call_id++;\n\
                                             }}\n",
                                    emit_c_call_and_ret(sig, &call_args, "")
                                ));
                            }
                        }
                    }
                }
            }
        }

        s.push_str("    }\n");
    }

    s.push_str("    return 0;\n}\n");
    s
}

