/*
 * test_jev_mor.c — Verification & Honest Microbenchmarks for ZC Wave 4 Flagship 1
 *                  (`csrc/zc_jev_mor.h`: Jev-Style Calibrated System-1 Decisions
 *                   + Zero-Malloc Mixture-of-Recursions Engine)
 *
 * Strictly ISO C11:
 *   - ZERO malloc/calloc/realloc/free (verified via -Wl,--wrap=malloc,calloc,realloc,free)
 *   - Compiles cleanly with:
 *       -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -Wvla -Wshadow -Wstrict-prototypes -UNDEBUG
 *   - Portable across Linux GCC/Clang, macOS ARM64 Clang, Windows MSVC (/W4), Windows MinGW
 */

#if !defined(_WIN32) && !defined(_POSIX_C_SOURCE)
#  define _POSIX_C_SOURCE 200809L
#endif

#if defined(_WIN32)
#  ifndef WIN32_LEAN_AND_MEAN
#    define WIN32_LEAN_AND_MEAN
#  endif
#  include <windows.h>
#endif

#include "zc_jev_mor.h"

#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <time.h>

/* ============================================================================
 * Portable High-Resolution Monotonic Timer (Linux / macOS / Windows MSVC+MinGW)
 * ============================================================================ */

static uint64_t zc_test_now_ns(void) {
#if defined(_WIN32)
    LARGE_INTEGER freq;
    LARGE_INTEGER cnt;
    QueryPerformanceFrequency(&freq);
    QueryPerformanceCounter(&cnt);
    return (uint64_t)(((double)cnt.QuadPart * 1e9) / (double)freq.QuadPart);
#elif defined(CLOCK_MONOTONIC)
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) {
        return 0u;
    }
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
#else
    return (uint64_t)(((double)clock() / (double)CLOCKS_PER_SEC) * 1e9);
#endif
}

/* ============================================================================
 * Deterministic PRNG (SplitMix64 — zero libc rand(), 100% cross-OS identical)
 * ============================================================================ */

static uint64_t zc_splitmix64(uint64_t *state) {
    uint64_t z = (*state += UINT64_C(0x9E3779B97F4A7C15));
    z = (z ^ (z >> 30u)) * UINT64_C(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27u)) * UINT64_C(0x94D049BB133111EB);
    return z ^ (z >> 31u);
}

/* ============================================================================
 * Static Zero-Malloc Arenas (BSS — keeps stack tiny for Windows 1 MB default stack)
 * ============================================================================ */

#define BENCH_SEQ         128u
#define BENCH_DIM         64u
#define BENCH_HIDDEN      128u
#define BENCH_DEPTH       4u
#define BENCH_CLASSES     4u

#define MAX_MAT_ELEMS     (BENCH_HIDDEN * BENCH_DIM)
#define MAX_PRES_BYTES    (BENCH_HIDDEN * ((BENCH_HIDDEN + 7u) / 8u))
#define MAX_SIGN_BYTES    (BENCH_HIDDEN * ((BENCH_HIDDEN + 7u) / 8u))
#define MAX_U4_GROUPS     (BENCH_HIDDEN * ((BENCH_HIDDEN + 31u) / 32u))
#define MAX_U4_NIBBLES    (MAX_U4_GROUPS * ZC_MOR_U4_NIBBLE_BYTES)

typedef struct BitcosMatArena {
    int8_t   trits[MAX_MAT_ELEMS];
    uint8_t  presence[MAX_PRES_BYTES];
    uint8_t  signs[MAX_SIGN_BYTES];
    uint32_t row_sign_off[BENCH_HIDDEN];
    uint32_t row_nnz[BENCH_HIDDEN];
    int32_t  row_scale_q16[BENCH_HIDDEN];
    int32_t  row_scale_in[BENCH_HIDDEN];
} BitcosMatArena;

typedef struct U4MatArena {
    int8_t  w_i8[MAX_MAT_ELEMS];
    uint8_t nibbles[MAX_U4_NIBBLES];
    int32_t scales_q16[MAX_U4_GROUPS];
    int32_t scales_in[MAX_U4_GROUPS];
    int8_t  zeros_q4[MAX_U4_GROUPS];
} U4MatArena;

static BitcosMatArena g_bc_q, g_bc_k, g_bc_v, g_bc_o, g_bc_up, g_bc_down;
static U4MatArena     g_u4_q, g_u4_k, g_u4_v, g_u4_o, g_u4_up, g_u4_down;

static int32_t  g_depth_emb[BENCH_DEPTH * BENCH_DIM];
static int32_t  g_router_noul_w[BENCH_DIM];
static int32_t  g_router_noul_b[1];
static int32_t  g_router_choice_w[BENCH_CLASSES * BENCH_DIM];
static int32_t  g_router_choice_b[BENCH_CLASSES];

static int32_t  g_init_hidden[BENCH_SEQ * BENCH_DIM];

static int32_t  g_ws_hidden_a[BENCH_SEQ * BENCH_DIM];
static int32_t  g_ws_kv_k_a[BENCH_DEPTH * BENCH_SEQ * BENCH_DIM];
static int32_t  g_ws_kv_v_a[BENCH_DEPTH * BENCH_SEQ * BENCH_DIM];
static uint8_t  g_ws_kv_last_a[BENCH_SEQ];
static uint32_t g_ws_exit_depth_a[BENCH_SEQ];
static uint32_t g_ws_exit_conf_a[BENCH_SEQ];
static uint32_t g_ws_exit_dec_a[BENCH_SEQ];
static int32_t  g_ws_sq_a[BENCH_DIM];
static int32_t  g_ws_sa_a[BENCH_DIM];
static int32_t  g_ws_sf_a[BENCH_HIDDEN];
static int32_t  g_ws_so_a[BENCH_DIM];
static int32_t  g_ws_sc_a[BENCH_SEQ];
static uint32_t g_ws_sp_a[BENCH_SEQ];

static int32_t  g_ws_hidden_b[BENCH_SEQ * BENCH_DIM];
static int32_t  g_ws_kv_k_b[BENCH_DEPTH * BENCH_SEQ * BENCH_DIM];
static int32_t  g_ws_kv_v_b[BENCH_DEPTH * BENCH_SEQ * BENCH_DIM];
static uint8_t  g_ws_kv_last_b[BENCH_SEQ];
static uint32_t g_ws_exit_depth_b[BENCH_SEQ];
static uint32_t g_ws_exit_conf_b[BENCH_SEQ];
static uint32_t g_ws_exit_dec_b[BENCH_SEQ];
static int32_t  g_ws_sq_b[BENCH_DIM];
static int32_t  g_ws_sa_b[BENCH_DIM];
static int32_t  g_ws_sf_b[BENCH_HIDDEN];
static int32_t  g_ws_so_b[BENCH_DIM];
static int32_t  g_ws_sc_b[BENCH_SEQ];
static uint32_t g_ws_sp_b[BENCH_SEQ];

static ZcMorWorkspace make_ws_a(uint32_t kv_depths_cap) {
    ZcMorWorkspace ws;
    ws.hidden_q16     = g_ws_hidden_a;
    ws.kv_k_q16       = g_ws_kv_k_a;
    ws.kv_v_q16       = g_ws_kv_v_a;
    ws.kv_depths_cap  = kv_depths_cap;
    ws.kv_last_depth  = g_ws_kv_last_a;
    ws.exit_depth     = g_ws_exit_depth_a;
    ws.exit_conf_q16  = g_ws_exit_conf_a;
    ws.exit_decision  = g_ws_exit_dec_a;
    ws.scratch_q      = g_ws_sq_a;
    ws.scratch_attn   = g_ws_sa_a;
    ws.scratch_ffn    = g_ws_sf_a;
    ws.scratch_out    = g_ws_so_a;
    ws.scratch_scores = g_ws_sc_a;
    ws.scratch_probs  = g_ws_sp_a;
    return ws;
}

static ZcMorWorkspace make_ws_b(uint32_t kv_depths_cap) {
    ZcMorWorkspace ws;
    ws.hidden_q16     = g_ws_hidden_b;
    ws.kv_k_q16       = g_ws_kv_k_b;
    ws.kv_v_q16       = g_ws_kv_v_b;
    ws.kv_depths_cap  = kv_depths_cap;
    ws.kv_last_depth  = g_ws_kv_last_b;
    ws.exit_depth     = g_ws_exit_depth_b;
    ws.exit_conf_q16  = g_ws_exit_conf_b;
    ws.exit_decision  = g_ws_exit_dec_b;
    ws.scratch_q      = g_ws_sq_b;
    ws.scratch_attn   = g_ws_sa_b;
    ws.scratch_ffn    = g_ws_sf_b;
    ws.scratch_out    = g_ws_so_b;
    ws.scratch_scores = g_ws_sc_b;
    ws.scratch_probs  = g_ws_sp_b;
    return ws;
}

/* ============================================================================
 * Test 1: ZcJevChoice — Exact Q16 Bounds, Extrema, Monotonicity & Logit Calib
 * ============================================================================ */

static void test_jev_choice(void) {
    ZcJevChoice ch;
    uint32_t probs[16];
    int32_t  logits[8];
    uint32_t scratch[8];
    uint32_t n_cases[4] = {2u, 4u, 8u, 16u};
    uint32_t ci;

    /* 1. Uniform distribution -> conf_q16 == 0 */
    for (ci = 0u; ci < 4u; ++ci) {
        uint32_t n = n_cases[ci];
        uint32_t i;
        for (i = 0u; i < n; ++i) {
            probs[i] = ZC_JEV_Q16 / n;
        }
        assert(zc_jev_choice_from_probs(probs, n, &ch) == ZC_JEV_OK);
        assert(ch.selected == 0u);
        assert(ch.num_classes == n);
        assert(ch.p_max_q16 == ZC_JEV_Q16 / n);
        assert(ch.margin_q16 == 0u);
        assert(ch.conf_q16 == 0u);
    }

    /* 2. One-hot distribution -> conf_q16 == 65536 */
    for (ci = 0u; ci < 4u; ++ci) {
        uint32_t n = n_cases[ci];
        uint32_t target = n - 1u;
        memset(probs, 0, sizeof(probs));
        probs[target] = ZC_JEV_Q16;
        assert(zc_jev_choice_from_probs(probs, n, &ch) == ZC_JEV_OK);
        assert(ch.selected == target);
        assert(ch.p_max_q16 == ZC_JEV_Q16);
        assert(ch.p_second_q16 == 0u);
        assert(ch.margin_q16 == ZC_JEV_Q16);
        assert(ch.conf_q16 == ZC_JEV_Q16);
    }

    /* 3. Monotonicity sweep for n = 4 across p_max in [16384 .. 65536] */
    {
        uint32_t prev_conf = 0u;
        uint32_t p_max;
        for (p_max = 16384u; p_max <= ZC_JEV_Q16; p_max += 256u) {
            uint32_t rem = ZC_JEV_Q16 - p_max;
            probs[0] = p_max;
            probs[1] = rem / 3u;
            probs[2] = rem / 3u;
            probs[3] = rem - probs[1] - probs[2];
            assert(zc_jev_choice_from_probs(probs, 4u, &ch) == ZC_JEV_OK);
            assert(ch.conf_q16 >= prev_conf);
            assert(ch.conf_q16 <= ZC_JEV_Q16);
            prev_conf = ch.conf_q16;
        }
        assert(prev_conf == ZC_JEV_Q16);
    }

    /* 4. Error rejection: n < 2, invalid sum, out-of-range */
    probs[0] = ZC_JEV_Q16;
    assert(zc_jev_choice_from_probs(probs, 1u, &ch) == ZC_JEV_ERR_ARG);
    probs[0] = 30000u;
    probs[1] = 30000u;
    assert(zc_jev_choice_from_probs(probs, 2u, &ch) == ZC_JEV_ERR_SUM);
    probs[0] = ZC_JEV_Q16 + 1u;
    probs[1] = 0u;
    assert(zc_jev_choice_from_probs(probs, 2u, &ch) == ZC_JEV_ERR_RANGE);

    /* 5. Single-pass logit-to-choice + temperature scaling effect */
    logits[0] = 196608;  /* +3.0 in Q16 */
    logits[1] = 65536;   /* +1.0 */
    logits[2] = 0;
    logits[3] = -65536;
    {
        ZcJevChoice ch_sharp, ch_warm;
        assert(zc_jev_choice_from_logits(logits, 4u, ZC_JEV_Q16, scratch, &ch_sharp) == ZC_JEV_OK);
        assert(zc_jev_choice_from_logits(logits, 4u, 2u * ZC_JEV_Q16, scratch, &ch_warm) == ZC_JEV_OK);
        assert(ch_sharp.selected == 0u);
        assert(ch_warm.selected == 0u);
        /* Higher temperature softens probabilities -> strictly lower confidence */
        assert(ch_warm.conf_q16 < ch_sharp.conf_q16);
    }

    printf("[PASS] Test 1 — ZcJevChoice exact Q16 bounds, extrema, monotonicity & temperature calib\n");
}

/* ============================================================================
 * Test 2: ZcJevNoul — Exhaustive 65537-Point Symmetry & Logit Sigmoid Parity
 * ============================================================================ */

static void test_jev_noul(void) {
    uint32_t p;
    ZcJevNoul n1, n2;

    /* Exhaustive sweep over all p in [0 .. 65536] */
    for (p = 0u; p <= ZC_JEV_Q16; ++p) {
        assert(zc_jev_noul_from_prob(p, &n1) == ZC_JEV_OK);
        assert(zc_jev_noul_from_prob(ZC_JEV_Q16 - p, &n2) == ZC_JEV_OK);
        assert(n1.conf_q16 <= ZC_JEV_Q16);
        assert(n1.conf_q16 == n2.conf_q16);
        assert(n1.value == ((p >= ZC_JEV_Q16_HALF) ? 1u : 0u));
    }

    assert(zc_jev_noul_from_prob(ZC_JEV_Q16_HALF, &n1) == ZC_JEV_OK);
    assert(n1.conf_q16 == 0u);
    assert(zc_jev_noul_from_prob(0u, &n1) == ZC_JEV_OK);
    assert(n1.conf_q16 == ZC_JEV_Q16 && n1.value == 0u);
    assert(zc_jev_noul_from_prob(ZC_JEV_Q16, &n1) == ZC_JEV_OK);
    assert(n1.conf_q16 == ZC_JEV_Q16 && n1.value == 1u);
    assert(zc_jev_noul_from_prob(ZC_JEV_Q16 + 1u, &n1) == ZC_JEV_ERR_RANGE);

    /* Exact logit sigmoid symmetry: sigmoid(x) + sigmoid(-x) == 65536 */
    {
        int32_t x;
        uint32_t prev_p = 0u;
        for (x = -6 * (int32_t)ZC_JEV_Q16; x <= 6 * (int32_t)ZC_JEV_Q16; x += 4096) {
            assert(zc_jev_noul_from_logit(x, ZC_JEV_Q16, &n1) == ZC_JEV_OK);
            assert(zc_jev_noul_from_logit(-x, ZC_JEV_Q16, &n2) == ZC_JEV_OK);
            assert(n1.p_true_q16 + n2.p_true_q16 == ZC_JEV_Q16);
            assert(n1.conf_q16 == n2.conf_q16);
            assert(n1.p_true_q16 >= prev_p);
            prev_p = n1.p_true_q16;
        }
    }

    printf("[PASS] Test 2 — ZcJevNoul exhaustive 65537-point symmetry & exact logit sigmoid\n");
}

/* ============================================================================
 * Test 3: ZcJevScore — Ordinal Rubric Dispersion (Adjacent << Extreme Split)
 * ============================================================================ */

static void test_jev_score(void) {
    ZcJevScore s_point, s_adj, s_mid, s_ext;
    uint32_t probs[5];
    uint32_t k;

    /* Point mass at every level k in 0..4 -> dispersion == 0, conf == 65536 */
    for (k = 0u; k < 5u; ++k) {
        memset(probs, 0, sizeof(probs));
        probs[k] = ZC_JEV_Q16;
        assert(zc_jev_score_from_probs(probs, 5u, &s_point) == ZC_JEV_OK);
        assert(s_point.level == k);
        assert(s_point.argmax_level == k);
        assert(s_point.expected_q16 == k * ZC_JEV_Q16);
        assert(s_point.dispersion_q16 == 0u);
        assert(s_point.conf_q16 == ZC_JEV_Q16);
    }

    /* Adjacent 50/50 split {2, 3} on K=5: dispersion = 65536 / 16 = 4096 */
    memset(probs, 0, sizeof(probs));
    probs[2] = ZC_JEV_Q16_HALF;
    probs[3] = ZC_JEV_Q16_HALF;
    assert(zc_jev_score_from_probs(probs, 5u, &s_adj) == ZC_JEV_OK);
    assert(s_adj.dispersion_q16 == 4096u);
    assert(s_adj.conf_q16 == ZC_JEV_Q16 - 4096u);

    /* Distance-2 split {1, 3} on K=5: dispersion = 4 * 4096 = 16384 */
    memset(probs, 0, sizeof(probs));
    probs[1] = ZC_JEV_Q16_HALF;
    probs[3] = ZC_JEV_Q16_HALF;
    assert(zc_jev_score_from_probs(probs, 5u, &s_mid) == ZC_JEV_OK);
    assert(s_mid.dispersion_q16 == 16384u);

    /* Extreme 50/50 split {0, 4} on K=5: dispersion = 65536, conf = 0 */
    memset(probs, 0, sizeof(probs));
    probs[0] = ZC_JEV_Q16_HALF;
    probs[4] = ZC_JEV_Q16_HALF;
    assert(zc_jev_score_from_probs(probs, 5u, &s_ext) == ZC_JEV_OK);
    assert(s_ext.dispersion_q16 == ZC_JEV_Q16);
    assert(s_ext.conf_q16 == 0u);

    /* Strictly ordered ordinal uncertainty penalty: adjacent < mid < extreme */
    assert(s_adj.dispersion_q16 < s_mid.dispersion_q16);
    assert(s_mid.dispersion_q16 < s_ext.dispersion_q16);
    assert(s_adj.conf_q16 > s_mid.conf_q16);
    assert(s_mid.conf_q16 > s_ext.conf_q16);

    printf("[PASS] Test 3 — ZcJevScore exact Popoviciu ordinal dispersion (adj=%u < mid=%u < ext=%u)\n",
           s_adj.dispersion_q16, s_mid.dispersion_q16, s_ext.dispersion_q16);
}

/* ============================================================================
 * Test 4: ZcJevBox — Valid Bounds Invariant, Marginal Construction & Exact IoU
 * ============================================================================ */

static void test_jev_box(void) {
    ZcJevBox b1, b2, b3, b_edge;
    ZcJevScore sx0, sy0, sx1, sy1;
    uint32_t p_x0[5] = {0u, ZC_JEV_Q16, 0u, 0u, 0u};
    uint32_t p_y0[5] = {0u, ZC_JEV_Q16, 0u, 0u, 0u};
    uint32_t p_x1[5] = {0u, 0u, 0u, ZC_JEV_Q16, 0u};
    uint32_t p_y1[5] = {0u, 0u, 0u, ZC_JEV_Q16_HALF, ZC_JEV_Q16_HALF};

    /* Valid construction */
    assert(zc_jev_box_init(0u, 0u, 32768u, 32768u, 60000u, &b1) == ZC_JEV_OK);
    assert(zc_jev_box_is_valid(&b1));
    assert(zc_jev_box_init(16384u, 0u, 49152u, 32768u, 55000u, &b2) == ZC_JEV_OK);
    assert(zc_jev_box_init(40000u, 40000u, 65536u, 65536u, 50000u, &b3) == ZC_JEV_OK);

    /* Invalid bounds rejection */
    assert(zc_jev_box_init(40000u, 0u, 10000u, 32768u, 50000u, &b_edge) == ZC_JEV_ERR_BOUNDS);
    assert(zc_jev_box_init(0u, 40000u, 32768u, 10000u, 50000u, &b_edge) == ZC_JEV_ERR_BOUNDS);
    assert(zc_jev_box_init(0u, 0u, 65537u, 32768u, 50000u, &b_edge) == ZC_JEV_ERR_BOUNDS);
    assert(zc_jev_box_init(0u, 0u, 32768u, 32768u, 65537u, &b_edge) == ZC_JEV_ERR_BOUNDS);

    /* Exact IoU: self == 65536, disjoint == 0, half-overlapping squares == floor(65536 / 3) == 21845 */
    assert(zc_jev_box_iou_q16(&b1, &b1) == ZC_JEV_Q16);
    assert(zc_jev_box_iou_q16(&b1, &b3) == 0u);
    assert(zc_jev_box_iou_q16(&b1, &b2) == 21845u);

    /* Build from 4 marginal ordinal edge scores */
    assert(zc_jev_score_from_probs(p_x0, 5u, &sx0) == ZC_JEV_OK);
    assert(zc_jev_score_from_probs(p_y0, 5u, &sy0) == ZC_JEV_OK);
    assert(zc_jev_score_from_probs(p_x1, 5u, &sx1) == ZC_JEV_OK);
    assert(zc_jev_score_from_probs(p_y1, 5u, &sy1) == ZC_JEV_OK);
    assert(zc_jev_box_from_edge_scores(&sx0, &sy0, &sx1, &sy1, &b_edge) == ZC_JEV_OK);
    assert(zc_jev_box_is_valid(&b_edge));
    assert(b_edge.x0_q16 == 16384u);
    assert(b_edge.x1_q16 == 49152u);
    assert(b_edge.conf_q16 == sy1.conf_q16); /* min across 4 edges */

    printf("[PASS] Test 4 — ZcJevBox bounds invariant, marginal construction & exact integer IoU\n");
}

/* ============================================================================
 * Test 5: Strictly Proper Brier Score, Exact ECE & System-1/System-2 Gate
 * ============================================================================ */

static void test_brier_ece_gate(void) {
    uint32_t p, q;
    ZcJevEceEval ev_perf, ev_over;
    ZcJevGateStats gst;
    uint32_t i;

    /* 1. Strictly Proper Brier Score exact integer Bregman identity on grid */
    for (p = 0u; p <= ZC_JEV_Q16; p += 2048u) {
        uint64_t opt = zc_jev_brier_expected_num(p, p);
        for (q = 0u; q <= ZC_JEV_Q16; q += 2048u) {
            uint64_t cur = zc_jev_brier_expected_num(p, q);
            uint64_t diff = (q >= p) ? (uint64_t)(q - p) : (uint64_t)(p - q);
            assert(cur >= opt);
            assert(cur - opt == (uint64_t)ZC_JEV_Q16 * diff * diff);
            if (q != p) {
                assert(cur > opt);
            }
        }
    }

    /* 2. Multi-class Brier checks */
    {
        uint32_t onehot[4] = {ZC_JEV_Q16, 0u, 0u, 0u};
        uint32_t b_good = 999u, b_wrong = 0u;
        assert(zc_jev_brier_multiclass_q16(onehot, 4u, 0u, &b_good) == ZC_JEV_OK);
        assert(zc_jev_brier_multiclass_q16(onehot, 4u, 1u, &b_wrong) == ZC_JEV_OK);
        assert(b_good == 0u);
        assert(b_wrong == 2u * ZC_JEV_Q16);
    }

    /* 3. Exact ECE: perfectly calibrated -> 0; systematically overconfident -> exact 25% gap */
    assert(zc_jev_ece_init(&ev_perf, 10u) == ZC_JEV_OK);
    /* Bin 80% (52429 ~ 4/5): 4 correct out of 5 -> 5*52429 vs 4*65536; use exact 3/4 = 49152 and 1/4 = 16384! */
    for (i = 0u; i < 40u; ++i) {
        assert(zc_jev_ece_add(&ev_perf, 49152u, (i < 30u) ? 1u : 0u) == ZC_JEV_OK);
        assert(zc_jev_ece_add(&ev_perf, 16384u, (i < 10u) ? 1u : 0u) == ZC_JEV_OK);
    }
    assert(zc_jev_ece_compute_q16(&ev_perf) == 0u);

    assert(zc_jev_ece_init(&ev_over, 10u) == ZC_JEV_OK);
    /* Predict 65536 (100% confident) when true accuracy is 75% -> exact ECE = 16384 (25%) */
    for (i = 0u; i < 40u; ++i) {
        assert(zc_jev_ece_add(&ev_over, ZC_JEV_Q16, (i < 30u) ? 1u : 0u) == ZC_JEV_OK);
    }
    assert(zc_jev_ece_compute_q16(&ev_over) == 16384u);
    assert(zc_jev_ece_mean_brier_q16(&ev_over) == 16384u);

    /* 4. System-1 / System-2 Escalation Gate monotonicity & selective accuracy gain */
    zc_jev_gate_stats_init(&gst);
    /* 30 high-confidence samples (conf=60000, 29 correct -> 96.7%), 10 low-confidence (conf=12000, 5 correct -> 50%) */
    for (i = 0u; i < 30u; ++i) {
        ZcJevGateAction act = zc_jev_gate_stats_record(&gst, 60000u, 45000u, (i < 29u) ? 1u : 0u);
        assert(act == ZC_JEV_FAST_ACCEPT);
    }
    for (i = 0u; i < 10u; ++i) {
        ZcJevGateAction act = zc_jev_gate_stats_record(&gst, 12000u, 45000u, (i < 5u) ? 1u : 0u);
        assert(act == ZC_JEV_ESCALATE_SYS2);
    }
    assert(gst.fast_accept == 30u && gst.escalate_sys2 == 10u);
    /* Selective fast-accept accuracy (29/30 = 63351/65536) > overall accuracy (34/40 = 55705/65536) */
    assert(zc_jev_gate_selective_acc_q16(&gst) > 55705u);

    printf("[PASS] Test 5 — Strictly Proper Brier Score, exact ECE (perf=0, over=%u) & Sys1/Sys2 gate\n",
           zc_jev_ece_compute_q16(&ev_over));
}

/* ============================================================================
 * Quantized Shared Block Builders (BITCOS & U4) + Mixed-Difficulty Token Stream
 * ============================================================================ */

static void build_bitcos_linear(
    uint64_t       *rng,
    uint32_t        rows,
    uint32_t        cols,
    int32_t         scale_q16,
    BitcosMatArena *arena,
    ZcMorLinear    *out_lin
) {
    uint32_t r, c;
    for (r = 0u; r < rows; ++r) {
        arena->row_scale_in[r] = scale_q16;
        for (c = 0u; c < cols; ++c) {
            uint64_t v = zc_splitmix64(rng) % 100u;
            /* ~50% sparse zeros, ~25% +1, ~25% -1 (realistic BITCOS sparsity) */
            if (v < 50u) {
                arena->trits[(size_t)r * (size_t)cols + (size_t)c] = 0;
            } else if (v < 75u) {
                arena->trits[(size_t)r * (size_t)cols + (size_t)c] = 1;
            } else {
                arena->trits[(size_t)r * (size_t)cols + (size_t)c] = -1;
            }
        }
    }
    out_lin->mode = ZC_MOR_WEIGHT_BITCOS;
    assert(zc_mor_bitcos_pack(
        arena->trits, arena->row_scale_in, rows, cols,
        arena->presence, sizeof(arena->presence),
        arena->signs, sizeof(arena->signs),
        arena->row_sign_off, arena->row_nnz, arena->row_scale_q16,
        &out_lin->bitcos
    ) == ZC_JEV_OK);
}

static void build_u4_linear(
    uint64_t    *rng,
    uint32_t     rows,
    uint32_t     cols,
    int32_t      scale_q16,
    U4MatArena  *arena,
    ZcMorLinear *out_lin
) {
    uint32_t r, c, g;
    uint32_t gpr = zc_mor_u4_groups(cols);
    for (r = 0u; r < rows; ++r) {
        for (g = 0u; g < gpr; ++g) {
            arena->scales_in[(size_t)r * (size_t)gpr + (size_t)g] = scale_q16;
        }
        for (c = 0u; c < cols; ++c) {
            int32_t qv = (int32_t)(zc_splitmix64(rng) % 15u) - 7; /* [-7..+7] */
            arena->w_i8[(size_t)r * (size_t)cols + (size_t)c] = (int8_t)qv;
        }
    }
    out_lin->mode = ZC_MOR_WEIGHT_U4;
    assert(zc_mor_u4_pack_sym(
        arena->w_i8, arena->scales_in, rows, cols,
        arena->nibbles, sizeof(arena->nibbles),
        arena->scales_q16, MAX_U4_GROUPS,
        arena->zeros_q4, MAX_U4_GROUPS,
        &out_lin->u4
    ) == ZC_JEV_OK);
}

static void build_shared_mor_block(
    ZcMorWeightMode   wmode,
    ZcMorRouterMode   rmode,
    uint32_t          exit_thresh_q16,
    ZcMorSharedBlock *blk
) {
    uint64_t rng = UINT64_C(0x20260409CAFEBABE);
    uint32_t r, d, c;

    memset(blk, 0, sizeof(*blk));
    blk->dim                = BENCH_DIM;
    blk->hidden_dim         = BENCH_HIDDEN;
    blk->max_depth          = BENCH_DEPTH;
    blk->weight_mode        = wmode;
    blk->router_mode        = rmode;
    blk->router_num_classes = BENCH_CLASSES;
    blk->router_temp_q16    = ZC_JEV_Q16;
    blk->exit_thresh_q16    = exit_thresh_q16;

    if (wmode == ZC_MOR_WEIGHT_BITCOS) {
        /* Small residual scales keep hidden states bounded and well-conditioned across 4 depths */
        build_bitcos_linear(&rng, BENCH_DIM, BENCH_DIM, 2048, &g_bc_q, &blk->w_q);
        build_bitcos_linear(&rng, BENCH_DIM, BENCH_DIM, 2048, &g_bc_k, &blk->w_k);
        build_bitcos_linear(&rng, BENCH_DIM, BENCH_DIM, 2048, &g_bc_v, &blk->w_v);
        build_bitcos_linear(&rng, BENCH_DIM, BENCH_DIM, 1024, &g_bc_o, &blk->w_o);
        build_bitcos_linear(&rng, BENCH_HIDDEN, BENCH_DIM, 2048, &g_bc_up, &blk->w_ffn_up);
        build_bitcos_linear(&rng, BENCH_DIM, BENCH_HIDDEN, 1024, &g_bc_down, &blk->w_ffn_down);
    } else {
        build_u4_linear(&rng, BENCH_DIM, BENCH_DIM, 512, &g_u4_q, &blk->w_q);
        build_u4_linear(&rng, BENCH_DIM, BENCH_DIM, 512, &g_u4_k, &blk->w_k);
        build_u4_linear(&rng, BENCH_DIM, BENCH_DIM, 512, &g_u4_v, &blk->w_v);
        build_u4_linear(&rng, BENCH_DIM, BENCH_DIM, 256, &g_u4_o, &blk->w_o);
        build_u4_linear(&rng, BENCH_HIDDEN, BENCH_DIM, 512, &g_u4_up, &blk->w_ffn_up);
        build_u4_linear(&rng, BENCH_DIM, BENCH_HIDDEN, 256, &g_u4_down, &blk->w_ffn_down);
    }

    /* Per-depth embedding: progressively refines clarity channels at each recursion depth
     * so medium-difficulty tokens genuinely cross the Jev confidence threshold at depths 2 & 3. */
    for (r = 0u; r < BENCH_DEPTH; ++r) {
        for (d = 0u; d < BENCH_DIM; ++d) {
            if (d < 4u) {
                g_depth_emb[r * BENCH_DIM + d] = (int32_t)(r * 65536u);
            } else {
                g_depth_emb[r * BENCH_DIM + d] = (int32_t)((zc_splitmix64(&rng) % 2048u)) - 1024;
            }
        }
    }
    blk->depth_emb_q16 = g_depth_emb;

    /* Router weights: read calibrated clarity channels (d in 0..3) + light mixing of remaining channels */
    for (d = 0u; d < BENCH_DIM; ++d) {
        g_router_noul_w[d] = (d < 4u) ? 49152 : 512;
    }
    g_router_noul_b[0] = 0;

    for (c = 0u; c < BENCH_CLASSES; ++c) {
        g_router_choice_b[c] = 0;
        for (d = 0u; d < BENCH_DIM; ++d) {
            if (d < 4u) {
                g_router_choice_w[c * BENCH_DIM + d] = (c == 0u) ? 49152 : -16384;
            } else {
                g_router_choice_w[c * BENCH_DIM + d] = (int32_t)((zc_splitmix64(&rng) % 1024u)) - 512;
            }
        }
    }

    if (rmode == ZC_MOR_ROUTER_NOUL) {
        blk->router_w_q16 = g_router_noul_w;
        blk->router_b_q16 = g_router_noul_b;
    } else {
        blk->router_w_q16 = g_router_choice_w;
        blk->router_b_q16 = g_router_choice_b;
    }
}

/* Build a realistic mixed-difficulty 128-token sequence:
 *   - ~70% easy tokens (strong clarity -> exit at depth r=1)
 *   - ~10% medium-easy tokens (exit at depth r=2 after 1 refinement step)
 *   - ~10% medium-hard tokens (exit at depth r=3 after 2 refinement steps)
 *   - ~10% hard ambiguous tokens (negative clarity -> recurse to r=4) */
static void build_mixed_token_inputs(int32_t out_hidden[BENCH_SEQ * BENCH_DIM]) {
    uint64_t rng = UINT64_C(0xA1B2C3D4E5F60718);
    uint32_t tok, d;
    for (tok = 0u; tok < BENCH_SEQ; ++tok) {
        uint32_t bucket = tok % 20u;
        int32_t  clarity;
        if (bucket < 14u) {
            clarity = 120000;       /* 70% easy: exit at depth 1 */
        } else if (bucket < 16u) {
            clarity = -4000;        /* 10% medium-easy: exit at depth 2 */
        } else if (bucket < 18u) {
            clarity = -24000;       /* 10% medium-hard: exit at depth 3 */
        } else {
            clarity = -180000;      /* 10% hard: recurse to depth 4 */
        }
        for (d = 0u; d < BENCH_DIM; ++d) {
            int32_t noise = (int32_t)(zc_splitmix64(&rng) % 16384u) - 8192;
            out_hidden[tok * BENCH_DIM + d] = (d < 4u) ? (clarity + noise / 4) : noise;
        }
    }
}

/* ============================================================================
 * Test 6: Zero-Malloc MoR Correctness, Bitmask Compaction, Exact Parity & KV Sharing
 * ============================================================================ */

static void test_mor_correctness(void) {
    /* 6A. Portable popcount & CTZ SWAR exact parity across edge bit patterns */
    {
        static const uint64_t k_pats[8] = {
            UINT64_C(0),
            UINT64_C(1),
            UINT64_C(0x8000000000000000),
            UINT64_C(0xFFFFFFFFFFFFFFFF),
            UINT64_C(0x5555555555555555),
            UINT64_C(0xF0F0F0F00F0F0F0F),
            UINT64_C(0x0001000200040008),
            UINT64_C(0x123456789ABCDEF0)
        };
        uint32_t i;
        for (i = 0u; i < 8u; ++i) {
            assert(zc_jev_popcnt64(k_pats[i]) == zc_jev_popcnt64_swar(k_pats[i]));
            assert(zc_jev_ctz64(k_pats[i]) == zc_jev_ctz64_swar(k_pats[i]));
        }
    }

    /* 6B. Bitmask compaction ascending-order & exact count check */
    {
        uint64_t mask[ZC_MOR_MASK_WORDS];
        uint32_t idx[ZC_MOR_MAX_TOKENS];
        uint32_t i, cnt;
        zc_mor_mask_init_all(mask, 130u);
        assert(zc_mor_mask_popcnt(mask) == 130u);
        for (i = 0u; i < 130u; i += 2u) {
            zc_mor_mask_clear_bit(mask, i);
        }
        assert(zc_mor_mask_popcnt(mask) == 65u);
        cnt = zc_mor_compact_active_indices(mask, 130u, idx);
        assert(cnt == 65u);
        for (i = 0u; i < cnt; ++i) {
            assert(idx[i] == 2u * i + 1u);
            assert(zc_mor_mask_test_bit(mask, idx[i]));
        }
    }

    /* 6C. Exact equivalence: MoR dynamic with exit_thresh > Q16 (disabled exit) == Fixed Dense R=4 */
    build_mixed_token_inputs(g_init_hidden);
    {
        ZcMorSharedBlock blk_bc, blk_u4;
        ZcMorWorkspace ws_a = make_ws_a(BENCH_DEPTH);
        ZcMorWorkspace ws_b = make_ws_b(BENCH_DEPTH);
        ZcMorRunStats st_dense, st_mor;

        build_shared_mor_block(ZC_MOR_WEIGHT_BITCOS, ZC_MOR_ROUTER_NOUL, ZC_JEV_Q16 + 1u, &blk_bc);
        memcpy(g_ws_hidden_a, g_init_hidden, sizeof(g_init_hidden));
        memcpy(g_ws_hidden_b, g_init_hidden, sizeof(g_init_hidden));
        assert(zc_mor_run_dense_fixed(&blk_bc, BENCH_SEQ, &ws_a, &st_dense) == ZC_JEV_OK);
        assert(zc_mor_run_dynamic(&blk_bc, BENCH_SEQ, ZC_MOR_KV_PER_DEPTH, &ws_b, &st_mor) == ZC_JEV_OK);
        assert(memcmp(g_ws_hidden_a, g_ws_hidden_b, sizeof(g_init_hidden)) == 0);
        assert(st_dense.output_checksum == st_mor.output_checksum);
        assert(st_dense.macs_executed == st_mor.macs_executed);
        assert(st_dense.kv_bytes_written == st_mor.kv_bytes_written);
        assert(st_mor.unshared_weight_bytes == BENCH_DEPTH * st_mor.shared_weight_bytes);

        /* Same exact bit-identity check for U4 + CHOICE router */
        build_shared_mor_block(ZC_MOR_WEIGHT_U4, ZC_MOR_ROUTER_CHOICE, ZC_JEV_Q16 + 1u, &blk_u4);
        memcpy(g_ws_hidden_a, g_init_hidden, sizeof(g_init_hidden));
        memcpy(g_ws_hidden_b, g_init_hidden, sizeof(g_init_hidden));
        assert(zc_mor_run_dense_fixed(&blk_u4, BENCH_SEQ, &ws_a, &st_dense) == ZC_JEV_OK);
        assert(zc_mor_run_dynamic(&blk_u4, BENCH_SEQ, ZC_MOR_KV_PER_DEPTH, &ws_b, &st_mor) == ZC_JEV_OK);
        assert(memcmp(g_ws_hidden_a, g_ws_hidden_b, sizeof(g_init_hidden)) == 0);
        assert(st_dense.output_checksum == st_mor.output_checksum);
        assert(st_mor.unshared_weight_bytes == BENCH_DEPTH * st_mor.shared_weight_bytes);
    }

    /* 6D. Dynamic early-exit monotonicity, KV sharing exact 4x compression & determinism */
    {
        ZcMorSharedBlock blk_noul, blk_choice;
        ZcMorWorkspace ws_a = make_ws_a(BENCH_DEPTH);
        ZcMorWorkspace ws_b = make_ws_b(1u); /* ONLY 1 KV depth allocated for SHARED_DEPTH1! */
        ZcMorRunStats st1, st2, st_shared, st_ch;
        uint32_t r;

        build_shared_mor_block(ZC_MOR_WEIGHT_BITCOS, ZC_MOR_ROUTER_NOUL, 49152u, &blk_noul);
        memcpy(g_ws_hidden_a, g_init_hidden, sizeof(g_init_hidden));
        assert(zc_mor_run_dynamic(&blk_noul, BENCH_SEQ, ZC_MOR_KV_PER_DEPTH, &ws_a, &st1) == ZC_JEV_OK);

        /* Repeat run -> bit-exact determinism */
        memcpy(g_ws_hidden_a, g_init_hidden, sizeof(g_init_hidden));
        assert(zc_mor_run_dynamic(&blk_noul, BENCH_SEQ, ZC_MOR_KV_PER_DEPTH, &ws_a, &st2) == ZC_JEV_OK);
        assert(st1.output_checksum == st2.output_checksum);
        assert(st1.macs_executed == st2.macs_executed);

        /* Strict active-token monotonicity and meaningful early exits */
        assert(st1.active_per_depth[0] == BENCH_SEQ);
        for (r = 0u; r + 1u < BENCH_DEPTH; ++r) {
            assert(st1.active_per_depth[r + 1u] <= st1.active_per_depth[r]);
        }
        assert(st1.active_per_depth[1] < BENCH_SEQ);
        assert(st1.macs_executed < st1.dense_macs);
        assert(st1.kv_bytes_written < st1.dense_kv_bytes);

        /* Depth-1 KV sharing uses 1/4th KV buffer and writes exact 1/4th dense KV bytes */
        memcpy(g_ws_hidden_b, g_init_hidden, sizeof(g_init_hidden));
        assert(zc_mor_run_dynamic(&blk_noul, BENCH_SEQ, ZC_MOR_KV_SHARED_DEPTH1, &ws_b, &st_shared) == ZC_JEV_OK);
        assert(st_shared.kv_bytes_written * BENCH_DEPTH == st_shared.dense_kv_bytes);
        assert(st_shared.active_per_depth[1] < BENCH_SEQ);

        /* CHOICE router mode also triggers early exits cleanly */
        build_shared_mor_block(ZC_MOR_WEIGHT_U4, ZC_MOR_ROUTER_CHOICE, 45000u, &blk_choice);
        memcpy(g_ws_hidden_a, g_init_hidden, sizeof(g_init_hidden));
        assert(zc_mor_run_dynamic(&blk_choice, BENCH_SEQ, ZC_MOR_KV_PER_DEPTH, &ws_a, &st_ch) == ZC_JEV_OK);
        assert(st_ch.active_per_depth[1] < BENCH_SEQ);
        assert(st_ch.macs_executed < st_ch.dense_macs);
    }

    printf("[PASS] Test 6 — Zero-Malloc MoR correctness, bitmask compaction, exact dense parity & KV sharing\n");
}

/* ============================================================================
 * Test 7: Honest Microbenchmark — Fixed-Depth R=4 Dense vs MoR Dynamic + Compaction
 * ============================================================================ */

#if !defined(ZC_JEV_FAST_SAN)
#  if defined(__SANITIZE_ADDRESS__) || defined(__SANITIZE_UNDEFINED__) || defined(__NO_INLINE__)
#    define ZC_JEV_FAST_SAN 1
#  elif defined(__has_feature)
#    if __has_feature(address_sanitizer) || __has_feature(undefined_behavior_sanitizer)
#      define ZC_JEV_FAST_SAN 1
#    endif
#  endif
#endif

static void bench_one_weight_mode(const char *mode_name, ZcMorWeightMode wmode) {
#ifdef ZC_JEV_FAST_SAN
    const uint32_t warmup = 1u;
    const uint32_t iters  = 4u;
#else
    const uint32_t warmup = 4u;
    const uint32_t iters  = 16u;
#endif
    ZcMorSharedBlock blk;
    ZcMorWorkspace ws_dense  = make_ws_a(BENCH_DEPTH);
    ZcMorWorkspace ws_mor    = make_ws_b(BENCH_DEPTH);
    ZcMorRunStats  st_dense, st_mor_pd, st_mor_sh;
    uint32_t it;
    uint64_t t0, t1;
    uint64_t dense_ns, mor_pd_ns, mor_sh_ns;
    double   dense_us, mor_pd_us, mor_sh_us;
    double   speedup_pd, speedup_sh;
    double   mac_save_pd_pct, mac_save_sh_pct;
    double   kv_save_pd_pct, kv_save_sh_pct;
    uint64_t checksum_ref_pd = 0u, checksum_ref_sh = 0u;

    build_shared_mor_block(wmode, ZC_MOR_ROUTER_NOUL, 49152u, &blk);
    build_mixed_token_inputs(g_init_hidden);

    /* Warmup */
    for (it = 0u; it < warmup; ++it) {
        memcpy(g_ws_hidden_a, g_init_hidden, sizeof(g_init_hidden));
        assert(zc_mor_run_dense_fixed(&blk, BENCH_SEQ, &ws_dense, &st_dense) == ZC_JEV_OK);
        memcpy(g_ws_hidden_b, g_init_hidden, sizeof(g_init_hidden));
        assert(zc_mor_run_dynamic(&blk, BENCH_SEQ, ZC_MOR_KV_PER_DEPTH, &ws_mor, &st_mor_pd) == ZC_JEV_OK);
        memcpy(g_ws_hidden_b, g_init_hidden, sizeof(g_init_hidden));
        assert(zc_mor_run_dynamic(&blk, BENCH_SEQ, ZC_MOR_KV_SHARED_DEPTH1, &ws_mor, &st_mor_sh) == ZC_JEV_OK);
    }
    checksum_ref_pd = st_mor_pd.output_checksum;
    checksum_ref_sh = st_mor_sh.output_checksum;

    /* Benchmark Fixed-Depth R=4 Dense */
    t0 = zc_test_now_ns();
    for (it = 0u; it < iters; ++it) {
        memcpy(g_ws_hidden_a, g_init_hidden, sizeof(g_init_hidden));
        assert(zc_mor_run_dense_fixed(&blk, BENCH_SEQ, &ws_dense, &st_dense) == ZC_JEV_OK);
    }
    t1 = zc_test_now_ns();
    dense_ns = (t1 > t0) ? (t1 - t0) : 1u;

    /* Benchmark MoR Dynamic + Active-Token Compaction (Per-Depth KV) */
    t0 = zc_test_now_ns();
    for (it = 0u; it < iters; ++it) {
        memcpy(g_ws_hidden_b, g_init_hidden, sizeof(g_init_hidden));
        assert(zc_mor_run_dynamic(&blk, BENCH_SEQ, ZC_MOR_KV_PER_DEPTH, &ws_mor, &st_mor_pd) == ZC_JEV_OK);
        assert(st_mor_pd.output_checksum == checksum_ref_pd);
    }
    t1 = zc_test_now_ns();
    mor_pd_ns = (t1 > t0) ? (t1 - t0) : 1u;

    /* Benchmark MoR Dynamic + Active-Token Compaction + Depth-1 KV Sharing */
    t0 = zc_test_now_ns();
    for (it = 0u; it < iters; ++it) {
        memcpy(g_ws_hidden_b, g_init_hidden, sizeof(g_init_hidden));
        assert(zc_mor_run_dynamic(&blk, BENCH_SEQ, ZC_MOR_KV_SHARED_DEPTH1, &ws_mor, &st_mor_sh) == ZC_JEV_OK);
        assert(st_mor_sh.output_checksum == checksum_ref_sh);
    }
    t1 = zc_test_now_ns();
    mor_sh_ns = (t1 > t0) ? (t1 - t0) : 1u;

    dense_us  = (double)dense_ns  / ((double)iters * 1000.0);
    mor_pd_us = (double)mor_pd_ns / ((double)iters * 1000.0);
    mor_sh_us = (double)mor_sh_ns / ((double)iters * 1000.0);
    speedup_pd = dense_us / mor_pd_us;
    speedup_sh = dense_us / mor_sh_us;

    mac_save_pd_pct = 100.0 * (double)(st_dense.macs_executed - st_mor_pd.macs_executed) /
                      (double)st_dense.macs_executed;
    mac_save_sh_pct = 100.0 * (double)(st_dense.macs_executed - st_mor_sh.macs_executed) /
                      (double)st_dense.macs_executed;
    kv_save_pd_pct  = 100.0 * (double)(st_dense.kv_bytes_written - st_mor_pd.kv_bytes_written) /
                      (double)st_dense.kv_bytes_written;
    kv_save_sh_pct  = 100.0 * (double)(st_dense.kv_bytes_written - st_mor_sh.kv_bytes_written) /
                      (double)st_dense.kv_bytes_written;

    /* Sanity invariants */
    assert(st_mor_pd.macs_executed < st_dense.macs_executed);
    assert(st_mor_sh.macs_executed < st_dense.macs_executed);
    assert(st_mor_pd.kv_bytes_written < st_dense.kv_bytes_written);
    assert(st_mor_sh.kv_bytes_written * BENCH_DEPTH == st_dense.kv_bytes_written);
    assert(st_mor_pd.unshared_weight_bytes == BENCH_DEPTH * st_mor_pd.shared_weight_bytes);

    printf(
        "BENCH_W4_JEV_MOR|mode=%s|seq=%u|dim=%u|hdim=%u|R=%u|"
        "active_pd=%u,%u,%u,%u|active_sh=%u,%u,%u,%u|"
        "dense_macs=%" PRIu64 "|mor_pd_macs=%" PRIu64 "|mor_sh_macs=%" PRIu64 "|"
        "mac_save_pd_pct=%.1f|mac_save_sh_pct=%.1f|"
        "dense_kv_bytes=%" PRIu64 "|mor_pd_kv_bytes=%" PRIu64 "|mor_sh_kv_bytes=%" PRIu64 "|"
        "kv_save_pd_pct=%.1f|kv_save_sh_pct=%.1f|"
        "shared_w_bytes=%zu|unshared_w_bytes=%zu|weight_red_x=%u|"
        "dense_us=%.1f|mor_pd_us=%.1f|mor_sh_us=%.1f|"
        "speedup_pd=%.2fx|speedup_sh=%.2fx|"
        "chk_pd=%016" PRIx64 "|chk_sh=%016" PRIx64 "\n",
        mode_name, BENCH_SEQ, BENCH_DIM, BENCH_HIDDEN, BENCH_DEPTH,
        st_mor_pd.active_per_depth[0], st_mor_pd.active_per_depth[1],
        st_mor_pd.active_per_depth[2], st_mor_pd.active_per_depth[3],
        st_mor_sh.active_per_depth[0], st_mor_sh.active_per_depth[1],
        st_mor_sh.active_per_depth[2], st_mor_sh.active_per_depth[3],
        st_dense.macs_executed, st_mor_pd.macs_executed, st_mor_sh.macs_executed,
        mac_save_pd_pct, mac_save_sh_pct,
        st_dense.kv_bytes_written, st_mor_pd.kv_bytes_written, st_mor_sh.kv_bytes_written,
        kv_save_pd_pct, kv_save_sh_pct,
        st_mor_pd.shared_weight_bytes, st_mor_pd.unshared_weight_bytes, BENCH_DEPTH,
        dense_us, mor_pd_us, mor_sh_us,
        speedup_pd, speedup_sh,
        st_mor_pd.output_checksum, st_mor_sh.output_checksum
    );
}

int main(void) {
    test_jev_choice();
    test_jev_noul();
    test_jev_score();
    test_jev_box();
    test_brier_ece_gate();
    test_mor_correctness();
    bench_one_weight_mode("BITCOS", ZC_MOR_WEIGHT_BITCOS);
    bench_one_weight_mode("U4", ZC_MOR_WEIGHT_U4);
    printf("[ALL PASS] test_jev_mor.c verified 100%%.\n");
    return 0;
}
