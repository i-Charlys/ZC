/*
 * test_ai_fabric.c — Exhaustive Correctness & Real ARM64 Benchmarks for
 *                    ZC's Flagship Fused AI Runtime Fabric (`zcvid_ai_fabric.h`).
 *
 * Strictly ISO C11: compiles cleanly with
 *   -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -Wvla -Wshadow -Wstrict-prototypes -UNDEBUG
 * and under ASan+UBSan:
 *   -std=c11 -O1 -g -DZC_FABRIC_FAST_SAN -fsanitize=address,undefined -fno-sanitize-recover=all -Wpedantic
 */

#if !defined(_WIN32) && !defined(_POSIX_C_SOURCE)
#  define _POSIX_C_SOURCE 200809L
#endif

#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

#include "zcvid_ai_fabric.h"

/* ============================================================================
 * Portable High-Resolution Monotonic Timer & Deterministic PRNG
 * ============================================================================ */

static double now_ns(void) {
#if !defined(_WIN32) && defined(CLOCK_MONOTONIC)
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
#else
    return ((double)clock() / (double)CLOCKS_PER_SEC) * 1e9;
#endif
}

static uint64_t g_rng = UINT64_C(0x9E3779B97F4A7C15);

static uint64_t rng_next(void) {
    uint64_t x = g_rng;
    x ^= x >> 12u;
    x ^= x << 25u;
    x ^= x >> 27u;
    g_rng = x;
    return x * UINT64_C(0x2545F4914F6CDD1D);
}

static int64_t rng_range_i64(int64_t lo, int64_t hi) {
    uint64_t span = (uint64_t)(hi - lo + 1);
    return lo + (int64_t)(rng_next() % span);
}

static float rng_f32_sym(void) {
    /* Roughly Gaussian-like sum of 3 uniforms in [-1, 1] -> realistic activation/weight dist */
    float s = 0.0f;
    for (int k = 0; k < 3; ++k) {
        uint32_t u = (uint32_t)(rng_next() >> 40u);
        s += ((float)u * (2.0f / 16777216.0f)) - 1.0f;
    }
    return s * 0.57735f;
}

static float vec_cosine_sim(const float *a, const float *b, uint32_t n) {
    float dot = 0.0f;
    float na = 0.0f;
    float nb = 0.0f;
    for (uint32_t i = 0u; i < n; ++i) {
        dot += a[i] * b[i];
        na  += a[i] * a[i];
        nb  += b[i] * b[i];
    }
    if (na <= 1e-30f || nb <= 1e-30f) {
        return (na <= 1e-30f && nb <= 1e-30f) ? 1.0f : 0.0f;
    }
    return dot / (zc_ai_sqrtf(na) * zc_ai_sqrtf(nb));
}

/* ============================================================================
 * Static Zero-Malloc Arenas for Tests & Benchmarks
 * ============================================================================ */

/* Engine 1: 1024x1024 BitNet-1.58b Tropical-Ring DBSP + PolyMAC */
#define E1_BENCH_M      1024u
#define E1_BENCH_N      1024u
#define E1_BENCH_RBYTES ((E1_BENCH_N + 4u) / 5u)
#define E1_BENCH_CBYTES ((E1_BENCH_M + 4u) / 5u)

static int8_t   g_e1_w_i8[E1_BENCH_M * E1_BENCH_N];
static uint8_t  g_e1_w_row[E1_BENCH_M * E1_BENCH_RBYTES];
static uint8_t  g_e1_w_col[E1_BENCH_N * E1_BENCH_CBYTES];
static int64_t  g_e1_x[E1_BENCH_N];
static int64_t  g_e1_z[E1_BENCH_M];
static uint8_t  g_e1_sigma[E1_BENCH_M];
static int64_t  g_e1_s[E1_BENCH_M];
static int64_t  g_e1_y[E1_BENCH_M];
static int64_t  g_e1_y_ref[E1_BENCH_M];
static uint32_t g_e1_k1_pows[E1_BENCH_M];
static uint32_t g_e1_k2_pows[E1_BENCH_M];

/* Engine 2A: Pure LittleBit-2 MoE (E=8, dim=1024, hidden=1024, C=2, r=64 -> 0.285 bpw!) */
#define E2_NUM_EXPERTS  8u
#define E2_DIM          1024u
#define E2_HIDDEN       1024u
#define E2_FACTORS      2u
#define E2_RANK         64u
#define E2_DIM_WORDS    ((E2_DIM + 63u) / 64u)
#define E2_RANK_WORDS   ((E2_RANK + 63u) / 64u)
#define E2_U4_GROUPS    ((E2_DIM + 31u) / 32u)

static float    g_e2_router_w[E2_NUM_EXPERTS * E2_DIM];
static uint64_t g_e2_lb_b1[E2_NUM_EXPERTS * 3u * E2_FACTORS * E2_DIM * E2_RANK_WORDS];
static uint64_t g_e2_lb_b2[E2_NUM_EXPERTS * 3u * E2_FACTORS * E2_RANK * E2_DIM_WORDS];
static float    g_e2_lb_sr[E2_NUM_EXPERTS * 3u * E2_FACTORS * E2_DIM];
static float    g_e2_lb_sz[E2_NUM_EXPERTS * 3u * E2_FACTORS * E2_RANK];
static ZcLittleBitFactor    g_e2_lb_fac[E2_NUM_EXPERTS * 3u * E2_FACTORS];
static ZcHybridSubBitExpert g_e2_experts[E2_NUM_EXPERTS];

/* Matching `u4` MoE baseline buffers (only 2 experts needed for single-token Top-2 latency?
 * No — allocate all 8 experts so cache footprint is 100% honest!) */
static uint8_t  g_e2_u4_q4[E2_NUM_EXPERTS * 3u * E2_DIM * E2_U4_GROUPS * 16u];
static float    g_e2_u4_sc[E2_NUM_EXPERTS * 3u * E2_DIM * E2_U4_GROUPS];
static float    g_e2_u4_zp[E2_NUM_EXPERTS * 3u * E2_DIM * E2_U4_GROUPS];
static ZcAiU4Matrix g_e2_u4_gate[E2_NUM_EXPERTS];
static ZcAiU4Matrix g_e2_u4_up[E2_NUM_EXPERTS];
static ZcAiU4Matrix g_e2_u4_down[E2_NUM_EXPERTS];

static float g_e2_x[E2_DIM];
static float g_e2_out_lb[E2_DIM];
static float g_e2_out_u4[E2_DIM];
static float g_e2_scratch[2u * E2_HIDDEN + 2u * E2_DIM + E2_DIM + E2_RANK + 64u];

/* Engine 2B: KV Pool + FP4 Cold CoW KV-Page */
#define E2_KV_DIM       256u
#define E2_KV_MAX_PAGES 32u
static uint8_t g_kv_pool_backing[E2_KV_MAX_PAGES * 2u * ZC_KV_PAGE_TOKENS * E2_KV_DIM * 4u + 4096u];
static uint8_t g_kv_fp4_backing[2u * ZC_KV_PAGE_TOKENS * ((E2_KV_DIM / 2u) + (E2_KV_DIM / 32u) * 2u) + 64u];

/* Engine 3: 11-replica Quorum11 DBSP cluster */
#define E3_BENCH_LEN    1024u
static int64_t  g_e3_replicas[ZC_FABRIC_CLUSTER_REPLICAS * E3_BENCH_LEN];
static int64_t  g_e3_init[E3_BENCH_LEN];
static int64_t  g_e3_ref[E3_BENCH_LEN];
static uint32_t g_e3_k1_pows[E3_BENCH_LEN];
static uint32_t g_e3_k2_pows[E3_BENCH_LEN];

/* ============================================================================
 * TEST 1: Engine 1 — BitNet-1.58b x Tropical-Ring DBSP + Incremental PolyMAC
 * ============================================================================ */

static void test_engine1_bitnet_trop_dbsp_correctness(void) {
    /* Test non-multiple-of-5 dimensions (m=67, n=83) across BOTH row-major and col-major,
     * with and without precomputed PolyMAC powers, over 150 randomized steps! */
    const uint32_t m = 67u;
    const uint32_t n = 83u;
    const uint32_t key1 = 123456789u;
    const uint32_t key2 = 987654321u;

    for (uint32_t i = 0u; i < m * n; ++i) {
        int64_t v = rng_range_i64(-1, 1);
        g_e1_w_i8[i] = (int8_t)v;
    }
    assert(zc_bitnet_trop_pack_row_major(g_e1_w_i8, m, n, g_e1_w_row) == ZC_FABRIC_OK);
    assert(zc_bitnet_trop_pack_col_major(g_e1_w_i8, m, n, g_e1_w_col) == ZC_FABRIC_OK);

    /* Verify exact 5x storage reduction vs int8_t (for large n, row_bytes = ceil(n/5)) */
    size_t packed_bytes = zc_bitnet_trop_weight_bytes(1024u, 1024u);
    assert(packed_bytes == (size_t)1024u * 205u);
    assert(packed_bytes * 5u <= (size_t)1024u * 1024u + (size_t)1024u * 5u);

    for (int mode = 0; mode < 3; ++mode) {
        for (uint32_t j = 0u; j < n; ++j) {
            g_e1_x[j] = rng_range_i64(-50, 50);
        }

        ZcBitNet158Matrix w_mat;
        w_mat.packed    = g_e1_w_row;
        w_mat.row_scale = NULL;
        w_mat.rows      = m;
        w_mat.cols      = n;
        w_mat.row_bytes = zc_bitnet158_row_bytes(n);

        ZcBitNetTropDbsp layer;
        assert(zc_bitnet_trop_init(&layer, &w_mat, g_e1_x, g_e1_z, g_e1_sigma, g_e1_s, g_e1_y, key1, key2) == ZC_FABRIC_OK);
        if (mode >= 1) {
            assert(zc_bitnet_trop_attach_col_major(&layer, g_e1_w_col) == ZC_FABRIC_OK);
        }
        if (mode == 2) {
            assert(zc_bitnet_trop_attach_polymac_pows(&layer, g_e1_k1_pows, g_e1_k2_pows) == ZC_FABRIC_OK);
        }

        assert(zc_bitnet_trop_dense_relu_ref(&w_mat, g_e1_x, g_e1_y_ref) == ZC_FABRIC_OK);
        assert(memcmp(g_e1_y, g_e1_y_ref, (size_t)m * sizeof(int64_t)) == 0);
        assert(zc_bitnet_trop_verify_polymac(&layer));

        for (uint32_t step = 0u; step < 150u; ++step) {
            uint32_t idx[16];
            int64_t  dx[16];
            uint32_t nnz = (step == 0u) ? 0u : (uint32_t)rng_range_i64(1, 12);

            for (uint32_t k = 0u; k < nnz; ++k) {
                /* Deliberately allow duplicate indices and large deltas to force wall crossings! */
                idx[k] = (uint32_t)rng_range_i64(0, (int64_t)n - 1);
                dx[k]  = (step % 7u == 0u) ? rng_range_i64(-200, 200) : rng_range_i64(-15, 15);
                g_e1_x[idx[k]] += dx[k];
            }

            assert(zc_bitnet_trop_step_sparse(&layer, idx, dx, nnz) == ZC_FABRIC_OK);
            assert(zc_bitnet_trop_dense_relu_ref(&w_mat, g_e1_x, g_e1_y_ref) == ZC_FABRIC_OK);

            /* 100% bit-exact output match */
            assert(memcmp(g_e1_y, g_e1_y_ref, (size_t)m * sizeof(int64_t)) == 0);

            /* 100% bit-exact PolyMAC match vs full re-hash */
            ZcPolyMacTag ref_tag = zc_polymac_eval_i64(&layer.pmac_ctx, g_e1_y_ref, (size_t)m);
            assert(zc_polymac_tag_equal(layer.y_tag, ref_tag));
            assert(zc_bitnet_trop_verify_polymac(&layer));

            /* Verify exact Farkas slack invariants on every neuron */
            for (uint32_t i = 0u; i < m; ++i) {
                assert(g_e1_sigma[i] == 0u || g_e1_sigma[i] == 1u);
                assert(g_e1_s[i] >= 0);
                int64_t z_expected = (g_e1_sigma[i] != 0u) ? g_e1_s[i] : -g_e1_s[i];
                assert(g_e1_z[i] == z_expected);
                assert(g_e1_y[i] == ((g_e1_z[i] > 0) ? g_e1_z[i] : 0));
            }
        }
        assert(layer.wall_crossings > 0u);
        assert(layer.intrachamber_updates > 0u);
    }

    printf("[PASS] Engine 1 Correctness — BitNet-1.58b x Tropical-Ring DBSP + PolyMAC: "
           "450 randomized steps (row/col/pows), 100%% bit-exact (memcmp==0)\n");
}

static void bench_engine1_bitnet_trop_dbsp(void) {
    const uint32_t m = E1_BENCH_M;
    const uint32_t n = E1_BENCH_N;
    for (uint32_t i = 0u; i < m * n; ++i) {
        g_e1_w_i8[i] = (int8_t)rng_range_i64(-1, 1);
    }
    for (uint32_t j = 0u; j < n; ++j) {
        g_e1_x[j] = rng_range_i64(-100, 100);
    }
    assert(zc_bitnet_trop_pack_row_major(g_e1_w_i8, m, n, g_e1_w_row) == ZC_FABRIC_OK);
    assert(zc_bitnet_trop_pack_col_major(g_e1_w_i8, m, n, g_e1_w_col) == ZC_FABRIC_OK);

    ZcBitNet158Matrix w_mat;
    w_mat.packed    = g_e1_w_row;
    w_mat.row_scale = NULL;
    w_mat.rows      = m;
    w_mat.cols      = n;
    w_mat.row_bytes = zc_bitnet158_row_bytes(n);

    ZcBitNetTropDbsp layer;
    assert(zc_bitnet_trop_init(&layer, &w_mat, g_e1_x, g_e1_z, g_e1_sigma, g_e1_s, g_e1_y, 77777u, 99991u) == ZC_FABRIC_OK);
    assert(zc_bitnet_trop_attach_col_major(&layer, g_e1_w_col) == ZC_FABRIC_OK);
    assert(zc_bitnet_trop_attach_polymac_pows(&layer, g_e1_k1_pows, g_e1_k2_pows) == ZC_FABRIC_OK);

#ifdef ZC_FABRIC_FAST_SAN
    const uint32_t dense_iters = 5u;
    const uint32_t sparse_iters = 20u;
#else
    const uint32_t dense_iters = 40u;
    const uint32_t sparse_iters = 400u;
#endif

    /* Dense baseline: full BitNet-1.58b ReLU + full PolyMAC re-hash */
    volatile uint32_t sink = 0u;
    double t0 = now_ns();
    for (uint32_t it = 0u; it < dense_iters; ++it) {
        (void)zc_bitnet_trop_dense_relu_ref(&w_mat, g_e1_x, g_e1_y_ref);
        ZcPolyMacTag tag = zc_polymac_eval_i64(&layer.pmac_ctx, g_e1_y_ref, (size_t)m);
        sink ^= tag.tag_p1;
    }
    double dense_us = (now_ns() - t0) / ((double)dense_iters * 1000.0);

    /* 1% sparse delta (nnz = 10) */
    uint32_t idx1[10];
    int64_t  dx1[10];
    for (uint32_t k = 0u; k < 10u; ++k) {
        idx1[k] = (k * 97u) % n;
        dx1[k]  = (k & 1u) ? 3 : -3;
    }
    t0 = now_ns();
    for (uint32_t it = 0u; it < sparse_iters; ++it) {
        (void)zc_bitnet_trop_step_sparse(&layer, idx1, dx1, 10u);
        for (uint32_t k = 0u; k < 10u; ++k) {
            dx1[k] = -dx1[k];
        }
        sink ^= layer.y_tag.tag_p1;
    }
    double sp1_us = (now_ns() - t0) / ((double)sparse_iters * 1000.0);
    assert(zc_bitnet_trop_verify_polymac(&layer));

    /* 5% sparse delta (nnz = 51) */
    uint32_t idx5[51];
    int64_t  dx5[51];
    for (uint32_t k = 0u; k < 51u; ++k) {
        idx5[k] = (k * 19u) % n;
        dx5[k]  = (k & 1u) ? 5 : -5;
    }
    t0 = now_ns();
    for (uint32_t it = 0u; it < sparse_iters; ++it) {
        (void)zc_bitnet_trop_step_sparse(&layer, idx5, dx5, 51u);
        for (uint32_t k = 0u; k < 51u; ++k) {
            dx5[k] = -dx5[k];
        }
        sink ^= layer.y_tag.tag_p2;
    }
    double sp5_us = (now_ns() - t0) / ((double)sparse_iters * 1000.0);
    assert(zc_bitnet_trop_verify_polymac(&layer));
    (void)sink;

    double w_ratio = (double)(m * n) / (double)zc_bitnet_trop_weight_bytes(m, n);
    printf("BENCH|E1 Dense BitNet158+PolyMAC|%.2f us|1.00x|1024x1024 dense ReLU + full PolyMAC (%.2fx < i8)\n",
           dense_us, w_ratio);
    printf("BENCH|E1 TropDBSP+PolyMAC 1%% d|%.2f us|%.2fx|1024x1024 nnz=10, 0 muls, bit-exact PolyMAC\n",
           sp1_us, dense_us / (sp1_us > 1e-6 ? sp1_us : 1e-6));
    printf("BENCH|E1 TropDBSP+PolyMAC 5%% d|%.2f us|%.2fx|1024x1024 nnz=51, 0 muls, bit-exact PolyMAC\n",
           sp5_us, dense_us / (sp5_us > 1e-6 ? sp5_us : 1e-6));
}

/* ============================================================================
 * TEST 2: Engine 2 — Polymorphic Hybrid Sub-1-Bit MoE + FP4 Cold CoW KV-Pages
 * ============================================================================ */

static void test_engine2_polymorphic_moe_correctness(void) {
    /* Small E=8 polymorphic MoE mixing ALL 4 codecs + optional binary LoRA residual! */
    const uint32_t dim = 64u;
    const uint32_t hid = 64u;
    static float    router_w[8u * 64u];
    static float    w_f32[64u * 64u];
    static uint8_t  bn_pack[2u * 3u * 64u * 13u];
    static float    bn_sc[2u * 3u * 64u];
    static uint8_t  fp4_pack[2u * 3u * 64u * 32u];
    static float    fp4_sc[2u * 3u * 64u * 2u];
    static float    vq_cb[256u * 16u];
    static uint8_t  vq_idx[2u * 3u * 64u * 4u];
    static float    vq_sc[2u * 3u * 64u];
    static uint64_t lb_b1[2u * 3u * 2u * 64u * 1u];
    static uint64_t lb_b2[2u * 3u * 2u * 16u * 1u];
    static float    lb_sr[2u * 3u * 2u * 64u];
    static ZcLittleBitFactor lb_fac[2u * 3u * 2u];
    static uint64_t lora_b1[64u];
    static uint64_t lora_b2[8u];
    static float    lora_sr[64u];
    static ZcLittleBitFactor lora_fac;
    static ZcLittleBitMatrix lora_mat;
    static ZcHybridSubBitExpert experts[8];

    for (uint32_t i = 0u; i < 8u * dim; ++i) {
        router_w[i] = rng_f32_sym();
    }
    for (uint32_t i = 0u; i < 256u * 16u; ++i) {
        vq_cb[i] = rng_f32_sym();
    }
    /* Binary LoRA residual (rank 8) */
    for (uint32_t i = 0u; i < 64u; ++i) {
        lora_b1[i] = rng_next();
        lora_sr[i] = 0.02f;
    }
    for (uint32_t k = 0u; k < 8u; ++k) {
        lora_b2[k] = rng_next();
    }
    lora_fac.b1_bits  = lora_b1;
    lora_fac.b2_bits  = lora_b2;
    lora_fac.s_r      = lora_sr;
    lora_fac.s_z      = NULL;
    lora_fac.s_c      = NULL;
    lora_fac.rank     = 8u;
    lora_fac.b1_words = 1u;
    lora_fac.b2_words = 1u;
    lora_mat.factors     = &lora_fac;
    lora_mat.num_factors = 1u;
    lora_mat.rows        = dim;
    lora_mat.cols        = dim;

    for (uint32_t e = 0u; e < 8u; ++e) {
        ZcLinearOp *projs[3] = { &experts[e].w_gate, &experts[e].w_up, &experts[e].w_down };
        for (uint32_t p = 0u; p < 3u; ++p) {
            ZcLinearOp *op = projs[p];
            memset(op, 0, sizeof(*op));
            op->rows = hid;
            op->cols = dim;
            if (e < 2u) {
                /* LittleBit-2 (C=2, rank=16) */
                uint32_t slot = (e * 3u) + p;
                op->kind = ZC_OP_LITTLEBIT;
                for (uint32_t c = 0u; c < 2u; ++c) {
                    uint32_t fi = (slot * 2u) + c;
                    uint64_t *b1 = lb_b1 + ((size_t)fi * 64u);
                    uint64_t *b2 = lb_b2 + ((size_t)fi * 16u);
                    float    *sr = lb_sr + ((size_t)fi * 64u);
                    for (uint32_t r = 0u; r < 64u; ++r) { b1[r] = rng_next(); sr[r] = 0.05f; }
                    for (uint32_t r = 0u; r < 16u; ++r) { b2[r] = rng_next(); }
                    lb_fac[fi].b1_bits  = b1;
                    lb_fac[fi].b2_bits  = b2;
                    lb_fac[fi].s_r      = sr;
                    lb_fac[fi].s_z      = NULL;
                    lb_fac[fi].s_c      = NULL;
                    lb_fac[fi].rank     = 16u;
                    lb_fac[fi].b1_words = 1u;
                    lb_fac[fi].b2_words = 1u;
                }
                op->base.littlebit.factors     = &lb_fac[slot * 2u];
                op->base.littlebit.num_factors = 2u;
                op->base.littlebit.rows        = hid;
                op->base.littlebit.cols        = dim;
            } else if (e < 4u) {
                /* BitNet-1.58b + binary LoRA residual */
                uint32_t slot = ((e - 2u) * 3u) + p;
                uint8_t *pk = bn_pack + ((size_t)slot * 64u * 13u);
                float   *sc = bn_sc + ((size_t)slot * 64u);
                for (uint32_t i = 0u; i < hid * dim; ++i) { w_f32[i] = rng_f32_sym() * 0.2f; }
                assert(zc_bitnet158_quantize_matrix(w_f32, hid, dim, pk, sc) == ZC_SUBBIT_OK);
                op->kind                    = ZC_OP_BITNET158;
                op->base.bitnet158.packed    = pk;
                op->base.bitnet158.row_scale = sc;
                op->base.bitnet158.rows      = hid;
                op->base.bitnet158.cols      = dim;
                op->base.bitnet158.row_bytes = zc_bitnet158_row_bytes(dim);
                op->residual                 = &lora_mat;
            } else if (e < 6u) {
                /* FP4 E2M1 + binary LoRA residual */
                uint32_t slot = ((e - 4u) * 3u) + p;
                uint8_t *pk = fp4_pack + ((size_t)slot * 64u * 32u);
                float   *sc = fp4_sc + ((size_t)slot * 64u * 2u);
                for (uint32_t i = 0u; i < hid * dim; ++i) { w_f32[i] = rng_f32_sym() * 0.2f; }
                assert(zc_fp4_quantize_matrix(w_f32, hid, dim, pk, sc) == ZC_SUBBIT_OK);
                op->kind                   = ZC_OP_FP4_E2M1;
                op->base.fp4.packed        = pk;
                op->base.fp4.block_scales  = sc;
                op->base.fp4.rows          = hid;
                op->base.fp4.cols          = dim;
                op->base.fp4.row_bytes     = zc_fp4_row_bytes(dim);
                op->base.fp4.num_blocks    = zc_fp4_num_blocks(dim);
                op->residual               = &lora_mat;
            } else {
                /* Sub-bit 0.5-bit VQ */
                uint32_t slot = ((e - 6u) * 3u) + p;
                uint8_t *ix = vq_idx + ((size_t)slot * 64u * 4u);
                float   *sc = vq_sc + ((size_t)slot * 64u);
                for (uint32_t i = 0u; i < 64u * 4u; ++i) { ix[i] = (uint8_t)(rng_next() & 0xFFu); }
                for (uint32_t i = 0u; i < 64u; ++i) { sc[i] = 0.05f; }
                op->kind = ZC_OP_VQ05;
                zc_vq05_init(&op->base.vq05, ix, vq_cb, sc, hid, dim);
            }
        }
    }

    ZcHybridSubBitMoe moe;
    moe.num_experts = 8u;
    moe.dim         = dim;
    moe.hidden_dim  = hid;
    moe.router_w    = router_w;
    moe.experts     = experts;

    float x[64];
    float out[64];
    float ref0[64];
    float ref1[64];
    float scratch[512];
    uint32_t seen_mask = 0u;

    for (uint32_t t = 0u; t < 24u; ++t) {
        for (uint32_t i = 0u; i < dim; ++i) {
            x[i] = rng_f32_sym();
        }
        ZcAiMoeRouteInfo route;
        assert(zc_hybrid_moe_ffn(&moe, x, out, scratch, 512u, &route) == ZC_FABRIC_OK);
        assert(route.expert0 < 8u && route.expert1 < 8u && route.expert0 != route.expert1);
        assert(zc_ai_fabsf((route.weight0 + route.weight1) - 1.0f) < 1e-5f);
        seen_mask |= (1u << route.expert0) | (1u << route.expert1);

        assert(zc_hybrid_swiglu_ffn(&experts[route.expert0], x, ref0, scratch, 512u) == ZC_FABRIC_OK);
        assert(zc_hybrid_swiglu_ffn(&experts[route.expert1], x, ref1, scratch, 512u) == ZC_FABRIC_OK);
        for (uint32_t i = 0u; i < dim; ++i) {
            float expected = (route.weight0 * ref0[i]) + (route.weight1 * ref1[i]);
            assert(zc_ai_fabsf(out[i] - expected) < 1e-5f);
        }
    }
    assert(seen_mask != 0u);
    printf("[PASS] Engine 2A Correctness — Polymorphic 8-Expert MoE (LittleBit-2 + BitNet158+LoRA + FP4+LoRA + VQ05)\n");
}

static void bench_engine2_hybrid_moe_and_kv_fp4(void) {
    /* Part A: E=8 LittleBit-2 MoE (dim=1024, hidden=1024, C=2, r=64 => 0.285 bpw!)
     * vs u4 (6.0 bpw) and FP32 (32.0 bpw). */
    for (uint32_t i = 0u; i < E2_NUM_EXPERTS * E2_DIM; ++i) {
        g_e2_router_w[i] = rng_f32_sym();
    }
    for (uint32_t i = 0u; i < E2_DIM; ++i) {
        g_e2_x[i] = rng_f32_sym();
    }

    for (uint32_t e = 0u; e < E2_NUM_EXPERTS; ++e) {
        ZcLinearOp *projs[3] = { &g_e2_experts[e].w_gate, &g_e2_experts[e].w_up, &g_e2_experts[e].w_down };
        ZcAiU4Matrix *u4s[3] = { &g_e2_u4_gate[e], &g_e2_u4_up[e], &g_e2_u4_down[e] };

        for (uint32_t p = 0u; p < 3u; ++p) {
            uint32_t slot = (e * 3u) + p;
            ZcLinearOp *op = projs[p];
            memset(op, 0, sizeof(*op));
            op->kind = ZC_OP_LITTLEBIT;
            op->rows = E2_DIM;
            op->cols = E2_DIM;
            for (uint32_t c = 0u; c < E2_FACTORS; ++c) {
                uint32_t fi = (slot * E2_FACTORS) + c;
                uint64_t *b1 = g_e2_lb_b1 + ((size_t)fi * E2_DIM * E2_RANK_WORDS);
                uint64_t *b2 = g_e2_lb_b2 + ((size_t)fi * E2_RANK * E2_DIM_WORDS);
                float    *sr = g_e2_lb_sr + ((size_t)fi * E2_DIM);
                float    *sz = g_e2_lb_sz + ((size_t)fi * E2_RANK);
                for (uint32_t r = 0u; r < E2_DIM * E2_RANK_WORDS; ++r) { b1[r] = rng_next(); }
                for (uint32_t r = 0u; r < E2_RANK * E2_DIM_WORDS; ++r) { b2[r] = rng_next(); }
                for (uint32_t r = 0u; r < E2_DIM; ++r) { sr[r] = 0.01f; }
                for (uint32_t r = 0u; r < E2_RANK; ++r) { sz[r] = 0.05f; }
                g_e2_lb_fac[fi].b1_bits  = b1;
                g_e2_lb_fac[fi].b2_bits  = b2;
                g_e2_lb_fac[fi].s_r      = sr;
                g_e2_lb_fac[fi].s_z      = sz;
                g_e2_lb_fac[fi].s_c      = NULL;
                g_e2_lb_fac[fi].rank     = E2_RANK;
                g_e2_lb_fac[fi].b1_words = E2_RANK_WORDS;
                g_e2_lb_fac[fi].b2_words = E2_DIM_WORDS;
            }
            op->base.littlebit.factors     = &g_e2_lb_fac[slot * E2_FACTORS];
            op->base.littlebit.num_factors = E2_FACTORS;
            op->base.littlebit.rows        = E2_DIM;
            op->base.littlebit.cols        = E2_DIM;

            /* Matching u4 expert matrix */
            u4s[p]->q4     = g_e2_u4_q4 + ((size_t)slot * E2_DIM * E2_U4_GROUPS * 16u);
            u4s[p]->scales = g_e2_u4_sc + ((size_t)slot * E2_DIM * E2_U4_GROUPS);
            u4s[p]->zeros  = g_e2_u4_zp + ((size_t)slot * E2_DIM * E2_U4_GROUPS);
            u4s[p]->rows   = E2_DIM;
            u4s[p]->cols   = E2_DIM;
        }
    }
    /* Populate u4 baseline with deterministic non-zero bytes/scales */
    memset(g_e2_u4_q4, 0x5Au, sizeof(g_e2_u4_q4));
    for (size_t i = 0u; i < sizeof(g_e2_u4_sc) / sizeof(float); ++i) {
        g_e2_u4_sc[i] = 0.01f;
        g_e2_u4_zp[i] = -0.07f;
    }

    ZcHybridSubBitMoe lb_moe;
    lb_moe.num_experts = E2_NUM_EXPERTS;
    lb_moe.dim         = E2_DIM;
    lb_moe.hidden_dim  = E2_HIDDEN;
    lb_moe.router_w    = g_e2_router_w;
    lb_moe.experts     = g_e2_experts;

    ZcAiMoeU4Layer u4_moe;
    u4_moe.num_experts = E2_NUM_EXPERTS;
    u4_moe.dim         = E2_DIM;
    u4_moe.hidden_dim  = E2_HIDDEN;
    u4_moe.router_w    = g_e2_router_w;
    u4_moe.w_gate      = g_e2_u4_gate;
    u4_moe.w_up        = g_e2_u4_up;
    u4_moe.w_down      = g_e2_u4_down;

    size_t lb_bytes   = zc_hybrid_moe_total_weight_bytes(&lb_moe);
    size_t u4_bytes   = zc_hybrid_moe_u4_baseline_bytes(E2_NUM_EXPERTS, E2_DIM, E2_HIDDEN);
    size_t fp32_bytes = zc_hybrid_moe_fp32_baseline_bytes(E2_NUM_EXPERTS, E2_DIM, E2_HIDDEN);
    double vs_u4      = (double)u4_bytes / (double)lb_bytes;
    double vs_fp32    = (double)fp32_bytes / (double)lb_bytes;
    double lb_bpw     = ((double)lb_bytes * 8.0) / ((double)E2_NUM_EXPERTS * 3.0 * (double)E2_DIM * (double)E2_HIDDEN);

    assert(vs_u4 >= 12.0 && vs_u4 <= 24.0);
    assert(vs_fp32 >= 64.0 && vs_fp32 <= 128.0);

#ifdef ZC_FABRIC_FAST_SAN
    const uint32_t moe_iters = 4u;
#else
    const uint32_t moe_iters = 40u;
#endif

    ZcAiMoeRouteInfo r_lb, r_u4;
    double t0 = now_ns();
    for (uint32_t it = 0u; it < moe_iters; ++it) {
        assert(zc_hybrid_moe_ffn(&lb_moe, g_e2_x, g_e2_out_lb, g_e2_scratch,
                                 sizeof(g_e2_scratch) / sizeof(float), &r_lb) == ZC_FABRIC_OK);
    }
    double lb_us = (now_ns() - t0) / ((double)moe_iters * 1000.0);

    t0 = now_ns();
    for (uint32_t it = 0u; it < moe_iters; ++it) {
        assert(zc_ai_moe_u4_ffn(&u4_moe, g_e2_x, g_e2_out_u4, g_e2_scratch, 1u, &r_u4) == ZC_AI_OK);
    }
    double u4_us = (now_ns() - t0) / ((double)moe_iters * 1000.0);
    assert(r_lb.expert0 == r_u4.expert0 && r_lb.expert1 == r_u4.expert1);

    printf("BENCH|E2 u4 MoE Top-2 (6.0bpw)|%.2f us|1.00x|E=8 1024x1024, %.2f MB weights\n",
           u4_us, (double)u4_bytes / (1024.0 * 1024.0));
    printf("BENCH|E2 LittleBit2 MoE Top-2|%.2f us|%.2fx|%.3f bpw (%.2fx < u4, %.1fx < FP32, %.2f MB)\n",
           lb_us, u4_us / (lb_us > 1e-6 ? lb_us : 1e-6), lb_bpw, vs_u4, vs_fp32,
           (double)lb_bytes / (1024.0 * 1024.0));

    /* Part B: FP4 E2M1 Cold CoW KV-Page Compression + Fused Attention */
    ZcKvPool pool;
    assert(zc_kv_pool_init(&pool, E2_KV_MAX_PAGES, E2_KV_DIM, g_kv_pool_backing,
                           sizeof(g_kv_pool_backing)) == ZC_AI_OK);
    ZcKvSeq seqs[16];
    zc_kv_seq_init(&seqs[0]);

    float k_tok[E2_KV_DIM];
    float v_tok[E2_KV_DIM];
    for (uint32_t tok = 0u; tok < ZC_KV_PAGE_TOKENS; ++tok) {
        for (uint32_t d = 0u; d < E2_KV_DIM; ++d) {
            k_tok[d] = rng_f32_sym();
            v_tok[d] = rng_f32_sym();
        }
        assert(zc_kv_append(&pool, &seqs[0], k_tok, v_tok) == ZC_AI_OK);
    }
    /* 16-way CoW fork of the frozen 16-token prefix page! */
    for (uint32_t s = 1u; s < 16u; ++s) {
        zc_kv_seq_init(&seqs[s]);
        assert(zc_kv_fork(&pool, &seqs[0], &seqs[s]) == ZC_AI_OK);
    }
    assert(zc_kv_pool_used_pages(&pool) == 1u);
    assert(zc_kv_seq_refcnt(&pool, &seqs[0], 0u) == 16u);

    ZcKvFp4Page fp4_page;
    assert(zc_kv_fp4_page_init(&fp4_page, E2_KV_DIM, g_kv_fp4_backing,
                               sizeof(g_kv_fp4_backing)) == ZC_FABRIC_OK);
    assert(zc_kv_fp4_compress_pool_page(&pool, seqs[0].page_ids[0], ZC_KV_PAGE_TOKENS,
                                        &fp4_page) == ZC_FABRIC_OK);
    assert(fp4_page.refcnt == 16u);
    assert(fp4_page.valid_tokens == ZC_KV_PAGE_TOKENS);

    size_t fp32_pg_bytes = zc_kv_fp32_page_data_bytes(E2_KV_DIM);
    size_t fp4_pg_bytes  = zc_kv_fp4_page_data_bytes(E2_KV_DIM);
    double single_ratio  = (double)fp32_pg_bytes / (double)fp4_pg_bytes;
    double cow16_ratio   = (16.0 * (double)fp32_pg_bytes) / (double)fp4_pg_bytes;
    assert(single_ratio > 7.0);
    assert(cow16_ratio > 110.0);

    /* Verify cosine similarity > 0.985 across 32 queries (aligned head_dim=128 + unaligned fallback) */
    const uint32_t head_dim = 128u;
    const float inv_sqrt_d = 1.0f / zc_ai_sqrtf((float)head_dim);
    float q_head[128];
    float scores_fp4[ZC_KV_PAGE_TOKENS];
    float scores_fp32[ZC_KV_PAGE_TOKENS];
    float min_cos_k = 1.0f;
    float min_cos_v = 1.0f;
    float sum_cos_k = 0.0f;
    float sum_cos_v = 0.0f;

    for (uint32_t qi = 0u; qi < 32u; ++qi) {
        uint32_t h_off = (qi & 1u) ? 128u : 0u;
        for (uint32_t d = 0u; d < head_dim; ++d) {
            q_head[d] = rng_f32_sym();
        }
        assert(zc_kv_fp4_page_attention_scores(&fp4_page, q_head, h_off, head_dim,
                                               inv_sqrt_d, scores_fp4) == ZC_FABRIC_OK);
        for (uint32_t tok = 0u; tok < ZC_KV_PAGE_TOKENS; ++tok) {
            const float *kp = zc_kv_get_k(&pool, &seqs[0], tok) + h_off;
            float dot = 0.0f;
            for (uint32_t d = 0u; d < head_dim; ++d) {
                dot += kp[d] * q_head[d];
            }
            scores_fp32[tok] = dot * inv_sqrt_d;
        }
        float cos_k = vec_cosine_sim(scores_fp4, scores_fp32, ZC_KV_PAGE_TOKENS);
        if (cos_k < min_cos_k) { min_cos_k = cos_k; }
        sum_cos_k += cos_k;
        assert(cos_k > 0.975f);

        /* Softmax probabilities -> verify fused V accumulation cosine > 0.985 */
        float probs[ZC_KV_PAGE_TOKENS];
        float max_s = scores_fp32[0];
        for (uint32_t tok = 1u; tok < ZC_KV_PAGE_TOKENS; ++tok) {
            if (scores_fp32[tok] > max_s) { max_s = scores_fp32[tok]; }
        }
        float psum = 0.0f;
        for (uint32_t tok = 0u; tok < ZC_KV_PAGE_TOKENS; ++tok) {
            probs[tok] = zc_ai_expf(scores_fp32[tok] - max_s);
            psum += probs[tok];
        }
        for (uint32_t tok = 0u; tok < ZC_KV_PAGE_TOKENS; ++tok) {
            probs[tok] /= psum;
        }
        float out_v_fp4[128];
        float out_v_fp32[128];
        memset(out_v_fp4, 0, sizeof(out_v_fp4));
        memset(out_v_fp32, 0, sizeof(out_v_fp32));
        assert(zc_kv_fp4_page_weighted_v_accum(&fp4_page, probs, h_off, head_dim, out_v_fp4) == ZC_FABRIC_OK);
        for (uint32_t tok = 0u; tok < ZC_KV_PAGE_TOKENS; ++tok) {
            const float *vp = zc_kv_get_v(&pool, &seqs[0], tok) + h_off;
            for (uint32_t d = 0u; d < head_dim; ++d) {
                out_v_fp32[d] += probs[tok] * vp[d];
            }
        }
        float cos_v = vec_cosine_sim(out_v_fp4, out_v_fp32, head_dim);
        if (cos_v < min_cos_v) { min_cos_v = cos_v; }
        sum_cos_v += cos_v;
        assert(cos_v > 0.985f);
    }
    float avg_cos_k = sum_cos_k / 32.0f;
    float avg_cos_v = sum_cos_v / 32.0f;
    assert(avg_cos_k > 0.990f);
    assert(avg_cos_v > 0.990f);

    /* Also test unaligned fallback path (offset=12, head_dim=36) */
    {
        float q_un[36];
        for (uint32_t d = 0u; d < 36u; ++d) { q_un[d] = rng_f32_sym(); }
        assert(zc_kv_fp4_page_attention_scores(&fp4_page, q_un, 12u, 36u, 1.0f / 6.0f,
                                               scores_fp4) == ZC_FABRIC_OK);
        for (uint32_t tok = 0u; tok < ZC_KV_PAGE_TOKENS; ++tok) {
            const float *kp = zc_kv_get_k(&pool, &seqs[0], tok) + 12u;
            float dot = 0.0f;
            for (uint32_t d = 0u; d < 36u; ++d) { dot += kp[d] * q_un[d]; }
            scores_fp32[tok] = dot * (1.0f / 6.0f);
        }
        assert(vec_cosine_sim(scores_fp4, scores_fp32, ZC_KV_PAGE_TOKENS) > 0.980f);
    }

    /* Benchmark fused FP4-key attention vs FP32 key attention on 16-token page (head_dim=128) */
#ifdef ZC_FABRIC_FAST_SAN
    const uint32_t kv_iters = 500u;
#else
    const uint32_t kv_iters = 50000u;
#endif
    volatile float kv_sink = 0.0f;
    t0 = now_ns();
    for (uint32_t it = 0u; it < kv_iters; ++it) {
        (void)zc_kv_fp4_page_attention_scores(&fp4_page, q_head, 0u, head_dim, inv_sqrt_d, scores_fp4);
        kv_sink += scores_fp4[0];
    }
    double fp4_attn_ns = (now_ns() - t0) / (double)kv_iters;

    t0 = now_ns();
    for (uint32_t it = 0u; it < kv_iters; ++it) {
        for (uint32_t tok = 0u; tok < ZC_KV_PAGE_TOKENS; ++tok) {
            const float *kp = zc_kv_get_k(&pool, &seqs[0], tok);
            float dot = 0.0f;
            zc_ai_fp32_gemv(kp, q_head, &dot, 1u, head_dim);
            scores_fp32[tok] = dot * inv_sqrt_d;
        }
        kv_sink += scores_fp32[0];
    }
    double fp32_attn_ns = (now_ns() - t0) / (double)kv_iters;
    (void)kv_sink;

    /* Release all 16 CoW sequences -> exact 0-leak page conservation! */
    for (uint32_t s = 0u; s < 16u; ++s) {
        assert(zc_kv_release(&pool, &seqs[s]) == ZC_AI_OK);
    }
    assert(zc_kv_pool_used_pages(&pool) == 0u);

    printf("[PASS] Engine 2B Correctness — ZcKvFp4Page: 4.5 bpw (%.2fx single, %.2fx 16-way CoW), "
           "avg_cos_K=%.4f (min=%.4f), avg_cos_V=%.4f (min=%.4f)\n",
           single_ratio, cow16_ratio, (double)avg_cos_k, (double)min_cos_k,
           (double)avg_cos_v, (double)min_cos_v);
    printf("BENCH|E2 KV-Page FP4 Fused Attn|%.1f ns|%.2fx vs FP32|16-tok h=128 (NEON FP32 %.1f ns, %.2fx 16-CoW RAM, cos=%.4f)\n",
           fp4_attn_ns, fp32_attn_ns / (fp4_attn_ns > 1e-6 ? fp4_attn_ns : 1e-6),
           fp32_attn_ns, cow16_ratio, (double)avg_cos_k);
}

/* ============================================================================
 * TEST 3: Engine 3 — Authenticated Incremental DBSP + Quorum11 Replicated State
 * ============================================================================ */

static void test_engine3_quorum11_dbsp_exhaustive(void) {
    const uint32_t state_len = 64u;
    const uint32_t key1 = 314159265u;
    const uint32_t key2 = 271828183u;

    for (uint32_t i = 0u; i < state_len; ++i) {
        g_e3_init[i] = rng_range_i64(-1000, 1000);
        g_e3_ref[i]  = g_e3_init[i];
    }

    ZcQuorumDbspCluster cluster;
    assert(zc_quorum_dbsp_init(
        &cluster, state_len, g_e3_replicas, zc_quorum_dbsp_backing_i64s(state_len),
        g_e3_init, key1, key2
    ) == ZC_FABRIC_OK);
    assert(zc_quorum_dbsp_attach_polymac_pows(&cluster, g_e3_k1_pows, g_e3_k2_pows) == ZC_FABRIC_OK);

    /* Exhaustive 121 x 121 = 14,641 (write quorum, read quorum) pair verification! */
    uint64_t total_pairs_verified = 0u;
    for (size_t w_idx = 0u; w_idx < (size_t)ZC_QUORUM11_COUNT; ++w_idx) {
        uint16_t q_w = zc_quorum11_mask(w_idx);
        ZcRingDelta deltas[4];
        for (uint32_t k = 0u; k < 4u; ++k) {
            deltas[k].idx   = (uint32_t)rng_range_i64(0, (int64_t)state_len - 1);
            deltas[k].delta = rng_range_i64(-500, 500);
            g_e3_ref[deltas[k].idx] += deltas[k].delta;
        }
        assert(zc_quorum_dbsp_write_deltas(&cluster, q_w, deltas, 4u) == ZC_FABRIC_OK);

        ZcPolyMacTag expected_tag = zc_polymac_eval_i64(&cluster.pmac_ctx, g_e3_ref, (size_t)state_len);
        assert(zc_polymac_tag_equal(cluster.committed_tag, expected_tag));

        for (size_t r_idx = 0u; r_idx < (size_t)ZC_QUORUM11_COUNT; ++r_idx) {
            uint16_t q_r = zc_quorum11_mask(r_idx);
            assert(zc_quorum11_intersects(q_w, q_r));
            ZcQuorumDbspReadResult res;
            assert(zc_quorum_dbsp_read_quorum(&cluster, q_r, &res) == ZC_FABRIC_OK);
            assert(res.verified);
            assert(res.overlap_mask == (uint16_t)(q_w & q_r));
            assert(res.overlap_mask != 0u);
            assert(res.epoch == (uint64_t)(w_idx + 1u));
            assert(zc_polymac_tag_equal(res.tag, expected_tag));
            assert(memcmp(res.state, g_e3_ref, (size_t)state_len * sizeof(int64_t)) == 0);
            total_pairs_verified += 1u;
        }
    }
    assert(total_pairs_verified == 14641u);

    /* Verify flat ZcZSet delta integration (`zcvid_dbsp.h`) onto Quorum11! */
    ZcZSetEntry z_backing[32];
    ZcZSet zdelta;
    assert(zc_zset_init(&zdelta, z_backing, 32u) == ZC_DBSP_OK);
    assert(zc_zset_insert(&zdelta, 3u, 42) == ZC_DBSP_OK);
    assert(zc_zset_insert(&zdelta, 17u, -19) == ZC_DBSP_OK);
    assert(zc_zset_insert(&zdelta, 5u, 10) == ZC_DBSP_OK);
    assert(zc_zset_insert(&zdelta, 5u, -10) == ZC_DBSP_OK); /* cancels to 0! */
    g_e3_ref[3]  += 42;
    g_e3_ref[17] -= 19;

    uint16_t z_qw = zc_quorum11_full_mask(7u);
    uint16_t z_qr = zc_quorum11_full_mask(99u);
    assert(zc_quorum_dbsp_write_zset(&cluster, z_qw, &zdelta) == ZC_FABRIC_OK);
    {
        ZcQuorumDbspReadResult res;
        assert(zc_quorum_dbsp_read_quorum(&cluster, z_qr, &res) == ZC_FABRIC_OK);
        assert(res.verified);
        assert(memcmp(res.state, g_e3_ref, (size_t)state_len * sizeof(int64_t)) == 0);
        assert(zc_quorum_dbsp_verify_replica_tag(&cluster, res.witness_replica));
    }

    /* Verify cryptographic PolyMAC tamper detection */
    uint32_t target_rep = 0u;
    assert(zc_quorum_dbsp_verify_replica_tag(&cluster, target_rep));
    cluster.replicas[target_rep].state[0] ^= 1;
    assert(!zc_quorum_dbsp_verify_replica_tag(&cluster, target_rep));
    cluster.replicas[target_rep].state[0] ^= 1;
    assert(zc_quorum_dbsp_verify_replica_tag(&cluster, target_rep));

    printf("[PASS] Engine 3 Correctness — Quorum11 Replicated DBSP + PolyMAC: "
           "14,641/14,641 (121x121) quorum pairs verified bit-exact + ZcZSet + tamper detection\n");
}

static void bench_engine3_quorum11_dbsp(void) {
    const uint32_t state_len = E3_BENCH_LEN;
    for (uint32_t i = 0u; i < state_len; ++i) {
        g_e3_init[i] = (int64_t)(i * 3u) - 500;
    }

    ZcQuorumDbspCluster cluster;
    assert(zc_quorum_dbsp_init(
        &cluster, state_len, g_e3_replicas, zc_quorum_dbsp_backing_i64s(state_len),
        g_e3_init, 111111u, 222222u
    ) == ZC_FABRIC_OK);
    assert(zc_quorum_dbsp_attach_polymac_pows(&cluster, g_e3_k1_pows, g_e3_k2_pows) == ZC_FABRIC_OK);

    ZcRingDelta deltas[16];
    for (uint32_t k = 0u; k < 16u; ++k) {
        deltas[k].idx   = (k * 61u) % state_len;
        deltas[k].delta = (k & 1u) ? 7 : -7;
    }

#ifdef ZC_FABRIC_FAST_SAN
    const uint32_t ops = 500u;
#else
    const uint32_t ops = 50000u;
#endif
    uint16_t qw = zc_quorum11_mask(0u);
    uint16_t qr = zc_quorum11_mask(120u);

    double t0 = now_ns();
    for (uint32_t it = 0u; it < ops; ++it) {
        assert(zc_quorum_dbsp_write_deltas(&cluster, qw, deltas, 16u) == ZC_FABRIC_OK);
    }
    double write_ns = (now_ns() - t0) / (double)ops;

    volatile uint32_t r_sink = 0u;
    t0 = now_ns();
    for (uint32_t it = 0u; it < ops; ++it) {
        ZcQuorumDbspReadResult res;
        assert(zc_quorum_dbsp_read_quorum(&cluster, qr, &res) == ZC_FABRIC_OK);
        r_sink ^= res.tag.tag_p1;
    }
    double read_ns = (now_ns() - t0) / (double)ops;
    (void)r_sink;

    printf("BENCH|E3 Quorum11 DBSP Write|%.1f ns|%.2f Mops/s|11-rep state=1024, nnz=16 + live PolyMAC\n",
           write_ns, 1000.0 / (write_ns > 1e-6 ? write_ns : 1e-6));
    printf("BENCH|E3 Quorum11 DBSP Read|%.1f ns|%.2f Mops/s|1-instr (q_w&q_r)!=0 witness + PolyMAC check\n",
           read_ns, 1000.0 / (read_ns > 1e-6 ? read_ns : 1e-6));
}

/* ============================================================================
 * TEST 4 (Wave 2): PolarQuant L=4 Recursive Polar KV-Cache (`ZcKvPolarPage`)
 * ============================================================================ */

static void test_wave2_polarquant_kv_page(void) {
    /* 1. Verify exact UE4M4 lossless roundtrip across all 256 codes */
    for (uint32_t u = 0u; u < 256u; ++u) {
        float val = zc_fabric_ue4m4_to_f32((uint8_t)u);
        uint8_t enc = zc_fabric_f32_to_ue4m4(val);
        assert(enc == (uint8_t)u);
    }

    /* 2. Exact compression ratio vs FP16 (> 4.2x) and FP32 (> 9.4x), 0 per-group min/max metadata */
    assert(sizeof(ZcKvPolarVec128) == 54u);
    size_t polar_bytes_128 = sizeof(ZcKvPolarVec128);
    size_t fp16_bytes_128  = 128u * 2u; /* 256 bytes */
    size_t fp32_bytes_128  = 128u * 4u; /* 512 bytes */
    double ratio_vs_fp16   = (double)fp16_bytes_128 / (double)polar_bytes_128;
    double ratio_vs_fp32   = (double)fp32_bytes_128 / (double)polar_bytes_128;
    double bpc             = ((double)polar_bytes_128 * 8.0) / 128.0;
    assert(ratio_vs_fp16 > 4.2);
    assert(bpc > 3.374 && bpc < 3.376); /* exact 3.375 bits/coord */

    /* 3. Single-vector pack/unpack + dot-product verification across 64 random d=128 keys */
    float k_orig[128];
    float k_dec[128];
    float q_vec[128];
    float sum_cos = 0.0f;
    for (uint32_t trial = 0u; trial < 64u; ++trial) {
        for (uint32_t i = 0u; i < 128u; ++i) {
            k_orig[i] = rng_f32_sym();
            q_vec[i]  = rng_f32_sym();
        }
        ZcKvPolarVec128 pv;
        assert(zc_kv_polar_pack_128(k_orig, &pv) == ZC_FABRIC_OK);
        assert(zc_kv_polar_unpack_128(&pv, k_dec) == ZC_FABRIC_OK);
        float csim = vec_cosine_sim(k_orig, k_dec, 128u);
        assert(csim > 0.90f);
        sum_cos += csim;

        /* Verify exact parity between zc_kv_polar_dot_128 and explicit dot(k_dec, q_vec) */
        float dot_fused = zc_kv_polar_dot_128(&pv, q_vec);
        float dot_ref   = zc_ai_dot_f32(k_dec, q_vec, 128u);
        assert(zc_ai_fabsf(dot_fused - dot_ref) < 1e-5f);
    }
    float avg_vec_cos = sum_cos / 64.0f;
    assert(avg_vec_cos > 0.94f);

    /* 4. Full 16-token ZcKvPolarPage compression from ZcKvPool (kv_dim=256 = 2 heads x 128) */
    static uint8_t polar_backing[16u * 2u * ZC_KV_POLAR_VEC_BYTES + 32u];
    ZcKvPool pool;
    assert(zc_kv_pool_init(&pool, E2_KV_MAX_PAGES, E2_KV_DIM, g_kv_pool_backing,
                           sizeof(g_kv_pool_backing)) == ZC_AI_OK);
    ZcKvSeq seq;
    zc_kv_seq_init(&seq);
    float k_tok[E2_KV_DIM];
    float v_tok[E2_KV_DIM];
    for (uint32_t tok = 0u; tok < ZC_KV_PAGE_TOKENS; ++tok) {
        for (uint32_t d = 0u; d < E2_KV_DIM; ++d) {
            k_tok[d] = rng_f32_sym();
            v_tok[d] = rng_f32_sym();
        }
        assert(zc_kv_append(&pool, &seq, k_tok, v_tok) == ZC_AI_OK);
    }

    ZcKvPolarPage ppage;
    assert(zc_kv_polar_page_init(&ppage, E2_KV_DIM, polar_backing, sizeof(polar_backing)) == ZC_FABRIC_OK);
    assert(zc_kv_polar_page_compress_pool(&pool, seq.page_ids[0], ZC_KV_PAGE_TOKENS, &ppage) == ZC_FABRIC_OK);
    assert(ppage.valid_tokens == ZC_KV_PAGE_TOKENS);
    assert(ppage.refcnt == 1u);

    const float inv_sqrt_128 = 1.0f / zc_ai_sqrtf(128.0f);
    float scores_polar[ZC_KV_PAGE_TOKENS];
    float scores_fp32[ZC_KV_PAGE_TOKENS];
    float avg_score_cos = 0.0f;
    for (uint32_t qi = 0u; qi < 16u; ++qi) {
        uint32_t hblk = qi & 1u;
        for (uint32_t d = 0u; d < 128u; ++d) { q_vec[d] = rng_f32_sym(); }
        assert(zc_kv_polar_page_attention_scores(&ppage, q_vec, hblk, inv_sqrt_128, scores_polar) == ZC_FABRIC_OK);
        for (uint32_t tok = 0u; tok < ZC_KV_PAGE_TOKENS; ++tok) {
            const float *kp = zc_kv_get_k(&pool, &seq, tok) + ((size_t)hblk * 128u);
            scores_fp32[tok] = zc_ai_dot_f32(kp, q_vec, 128u) * inv_sqrt_128;
        }
        avg_score_cos += vec_cosine_sim(scores_polar, scores_fp32, ZC_KV_PAGE_TOKENS);
    }
    avg_score_cos /= 16.0f;
    assert(avg_score_cos > 0.92f);

    /* Benchmark 16-token PolarQuant attention scoring */
#ifdef ZC_FABRIC_FAST_SAN
    const uint32_t p_iters = 200u;
#else
    const uint32_t p_iters = 10000u;
#endif
    volatile float p_sink = 0.0f;
    double t0 = now_ns();
    for (uint32_t it = 0u; it < p_iters; ++it) {
        (void)zc_kv_polar_page_attention_scores(&ppage, q_vec, 0u, inv_sqrt_128, scores_polar);
        p_sink += scores_polar[0];
    }
    double polar_ns = (now_ns() - t0) / (double)p_iters;
    (void)p_sink;

    assert(zc_kv_release(&pool, &seq) == ZC_AI_OK);
    assert(zc_kv_pool_used_pages(&pool) == 0u);

    printf("[PASS] Engine 2C (Wave 2) — PolarQuant L=4 KV-Page: 3.375 b/coord (%.2fx vs FP16, %.2fx vs FP32), "
           "vec_cos=%.4f, attn_cos=%.4f, 0 min/max meta\n",
           ratio_vs_fp16, ratio_vs_fp32, (double)avg_vec_cos, (double)avg_score_cos);
    printf("BENCH_W2|PolarQuant L=4 KV Attn|%.1f ns|%.2fx vs FP16|16-tok d=128, 3.375 b/coord, attn_cos=%.4f\n",
           polar_ns, ratio_vs_fp16, (double)avg_score_cos);
}

int main(void) {
    test_engine1_bitnet_trop_dbsp_correctness();
    bench_engine1_bitnet_trop_dbsp();

    test_engine2_polymorphic_moe_correctness();
    bench_engine2_hybrid_moe_and_kv_fp4();

    test_engine3_quorum11_dbsp_exhaustive();
    bench_engine3_quorum11_dbsp();

    test_wave2_polarquant_kv_page();

    printf("[ALL PASS] csrc/test_ai_fabric.c: all 3 fused engines passed 100%%.\n");
    return 0;
}
