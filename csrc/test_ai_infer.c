/*
 * ZC AI Revolution #2 — Strict ISO C11 Test Suite & Real Hardware Benchmarks
 * Tests `csrc/zc_ai_infer.h`:
 *   - 0 malloc/calloc/realloc/free, 0 <stdlib.h>, 0 POSIX-only headers
 *   - Exhaustive u4 nibble bijection, quantization accuracy (MAE/cosine)
 *   - NEON/AVX2/Scalar u4 GEMV + deterministic multi-thread bit-exactness
 *   - MoE Top-2 router distinctness/bounds/softmax + sparse FFN equivalence
 *   - CoW Forkable Paged KV-Cache refcount conservation, OOM safety, tail-page CoW isolation
 *   - End-to-End 16-way forked Transformer Block bit-exact equivalence vs 16x deep copy
 *   - Real honest benchmarks (--bench): 2048x2048 u4 vs FP32 GEMV, MoE Top-2 vs Dense 8,
 *     16-way 512-token CoW fork vs 16x deep copy, full Transformer block tok/s
 */

#include <assert.h>
#include <float.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

#include "zc_ai_infer.h"

/* ============================================================================
 * Deterministic PRNG & Portable ISO C11 Timer (0 <stdlib.h>, 0 POSIX)
 * ============================================================================ */

static uint64_t zc_test_rng_next(uint64_t *state) {
    uint64_t x = *state;
    x ^= x >> 12u;
    x ^= x << 25u;
    x ^= x >> 27u;
    *state = x;
    return x * 0x2545F4914F6CDD1DULL;
}

/* Generates deterministic pseudo-Gaussian value in roughly [-1.5, 1.5] */
static float zc_test_rand_gauss(uint64_t *state, float scale) {
    uint64_t r0 = zc_test_rng_next(state);
    uint64_t r1 = zc_test_rng_next(state);
    float u0 = (float)((r0 & 0xFFFFFFu)) * (1.0f / 16777216.0f) - 0.5f;
    float u1 = (float)(((r0 >> 24u) & 0xFFFFFFu)) * (1.0f / 16777216.0f) - 0.5f;
    float u2 = (float)((r1 & 0xFFFFFFu)) * (1.0f / 16777216.0f) - 0.5f;
    float u3 = (float)(((r1 >> 24u) & 0xFFFFFFu)) * (1.0f / 16777216.0f) - 0.5f;
    return (u0 + u1 + u2 + u3) * scale;
}

static uint64_t zc_test_now_ns(void) {
    struct timespec ts;
    (void)timespec_get(&ts, TIME_UTC);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

/* ============================================================================
 * Static BSS Buffers (ZERO heap allocation)
 * ============================================================================ */

#define GEMV_ROWS 2048u
#define GEMV_COLS 2048u
#define GEMV_NG   (GEMV_COLS / ZC_AI_U4_GROUP_SIZE)

static _Alignas(64) float   g_gemv_fp32[GEMV_ROWS * GEMV_COLS];
static _Alignas(64) uint8_t g_gemv_q4[GEMV_ROWS * GEMV_NG * ZC_AI_U4_BYTES_PER_GROUP];
static _Alignas(64) float   g_gemv_scales[GEMV_ROWS * GEMV_NG];
static _Alignas(64) float   g_gemv_zeros[GEMV_ROWS * GEMV_NG];
static _Alignas(64) float   g_gemv_x[GEMV_COLS];
static _Alignas(64) float   g_gemv_y_u4[GEMV_ROWS];
static _Alignas(64) float   g_gemv_y_u4_par[GEMV_ROWS];
static _Alignas(64) float   g_gemv_y_fp32[GEMV_ROWS];

/* Transformer + MoE benchmark/test dimensions */
#define TF_DIM       512u
#define TF_HIDDEN    1024u
#define TF_Q_HEADS   8u
#define TF_KV_HEADS  4u
#define TF_HEAD_DIM  64u
#define TF_KV_DIM    (TF_KV_HEADS * TF_HEAD_DIM)
#define TF_EXPERTS   8u

#define TF_DIM_NG    (TF_DIM / ZC_AI_U4_GROUP_SIZE)
#define TF_HID_NG    (TF_HIDDEN / ZC_AI_U4_GROUP_SIZE)

/* Attention u4 weights */
static _Alignas(64) uint8_t g_wq_q4[TF_DIM * TF_DIM_NG * 16u];
static _Alignas(64) float   g_wq_sc[TF_DIM * TF_DIM_NG];
static _Alignas(64) float   g_wq_zp[TF_DIM * TF_DIM_NG];

static _Alignas(64) uint8_t g_wk_q4[TF_KV_DIM * TF_DIM_NG * 16u];
static _Alignas(64) float   g_wk_sc[TF_KV_DIM * TF_DIM_NG];
static _Alignas(64) float   g_wk_zp[TF_KV_DIM * TF_DIM_NG];

static _Alignas(64) uint8_t g_wv_q4[TF_KV_DIM * TF_DIM_NG * 16u];
static _Alignas(64) float   g_wv_sc[TF_KV_DIM * TF_DIM_NG];
static _Alignas(64) float   g_wv_zp[TF_KV_DIM * TF_DIM_NG];

static _Alignas(64) uint8_t g_wo_q4[TF_DIM * TF_DIM_NG * 16u];
static _Alignas(64) float   g_wo_sc[TF_DIM * TF_DIM_NG];
static _Alignas(64) float   g_wo_zp[TF_DIM * TF_DIM_NG];

static _Alignas(64) float   g_attn_norm[TF_DIM];
static _Alignas(64) float   g_ffn_norm[TF_DIM];

/* 8-Expert MoE u4 weights */
static _Alignas(64) float   g_moe_router_w[TF_EXPERTS * TF_DIM];

static _Alignas(64) uint8_t g_moe_gate_q4[TF_EXPERTS][TF_HIDDEN * TF_DIM_NG * 16u];
static _Alignas(64) float   g_moe_gate_sc[TF_EXPERTS][TF_HIDDEN * TF_DIM_NG];
static _Alignas(64) float   g_moe_gate_zp[TF_EXPERTS][TF_HIDDEN * TF_DIM_NG];

static _Alignas(64) uint8_t g_moe_up_q4[TF_EXPERTS][TF_HIDDEN * TF_DIM_NG * 16u];
static _Alignas(64) float   g_moe_up_sc[TF_EXPERTS][TF_HIDDEN * TF_DIM_NG];
static _Alignas(64) float   g_moe_up_zp[TF_EXPERTS][TF_HIDDEN * TF_DIM_NG];

static _Alignas(64) uint8_t g_moe_down_q4[TF_EXPERTS][TF_DIM * TF_HID_NG * 16u];
static _Alignas(64) float   g_moe_down_sc[TF_EXPERTS][TF_DIM * TF_HID_NG];
static _Alignas(64) float   g_moe_down_zp[TF_EXPERTS][TF_DIM * TF_HID_NG];

static ZcAiU4Matrix g_moe_gate_mats[TF_EXPERTS];
static ZcAiU4Matrix g_moe_up_mats[TF_EXPERTS];
static ZcAiU4Matrix g_moe_down_mats[TF_EXPERTS];

/* Shared FP32 staging buffer for quantizing matrices cleanly */
static _Alignas(64) float g_stage_fp32[TF_HIDDEN * TF_DIM];

/* KV-Cache pools:
 *   - CoW pool: 96 pages of dim=512 (96 * 16 * 512 * 4 * 2 = 6 MiB + metadata)
 *   - Deep-copy pool: 544 pages of dim=512 (~34 MiB + metadata) for 16x 512-token benchmark */
#define KV_BENCH_DIM       512u
#define KV_BENCH_TOKENS    512u
#define KV_BENCH_BRANCHES  16u
#define KV_COW_MAX_PAGES   96u
#define KV_DEEP_MAX_PAGES  544u

static _Alignas(64) uint8_t g_kv_cow_backing[7u * 1024u * 1024u];
static _Alignas(64) uint8_t g_kv_deep_backing[36u * 1024u * 1024u];

static _Alignas(64) float g_tf_scratch[16384u];

/* ============================================================================
 * Helper: Initialize Transformer & 8-Expert MoE Weights Deterministically
 * ============================================================================ */

static void fill_and_quantize(
    uint64_t *rng,
    uint32_t rows,
    uint32_t cols,
    float scale,
    uint8_t *dst_q4,
    float *dst_sc,
    float *dst_zp,
    ZcAiU4Matrix *out_mat
) {
    size_t n = (size_t)rows * cols;
    for (size_t i = 0u; i < n; ++i) {
        g_stage_fp32[i] = zc_test_rand_gauss(rng, scale);
    }
    zc_ai_u4_quantize_matrix(g_stage_fp32, rows, cols, dst_q4, dst_sc, dst_zp);
    out_mat->q4 = dst_q4;
    out_mat->scales = dst_sc;
    out_mat->zeros = dst_zp;
    out_mat->rows = rows;
    out_mat->cols = cols;
}

static void init_transformer_block(ZcAiTransformerBlock *blk, uint32_t use_moe) {
    uint64_t rng = 0x5A43414932303236ULL;
    float w_scale = 0.08f;

    memset(blk, 0, sizeof(*blk));
    blk->dim = TF_DIM;
    blk->hidden_dim = TF_HIDDEN;
    blk->num_q_heads = TF_Q_HEADS;
    blk->num_kv_heads = TF_KV_HEADS;
    blk->head_dim = TF_HEAD_DIM;
    blk->rms_eps = 1e-5f;
    blk->rope_theta = 10000.0f;

    for (uint32_t i = 0u; i < TF_DIM; ++i) {
        g_attn_norm[i] = 0.9f + 0.2f * ((float)(i & 15u) / 15.0f);
        g_ffn_norm[i]  = 0.85f + 0.3f * ((float)((i * 3u) & 15u) / 15.0f);
    }
    blk->attn_norm_w = g_attn_norm;
    blk->ffn_norm_w  = g_ffn_norm;

    fill_and_quantize(&rng, TF_DIM, TF_DIM, w_scale, g_wq_q4, g_wq_sc, g_wq_zp, &blk->w_q);
    fill_and_quantize(&rng, TF_KV_DIM, TF_DIM, w_scale, g_wk_q4, g_wk_sc, g_wk_zp, &blk->w_k);
    fill_and_quantize(&rng, TF_KV_DIM, TF_DIM, w_scale, g_wv_q4, g_wv_sc, g_wv_zp, &blk->w_v);
    fill_and_quantize(&rng, TF_DIM, TF_DIM, w_scale, g_wo_q4, g_wo_sc, g_wo_zp, &blk->w_o);

    for (uint32_t e = 0u; e < TF_EXPERTS; ++e) {
        for (uint32_t c = 0u; c < TF_DIM; ++c) {
            g_moe_router_w[(size_t)e * TF_DIM + c] = zc_test_rand_gauss(&rng, 0.15f);
        }
        fill_and_quantize(&rng, TF_HIDDEN, TF_DIM, w_scale,
                          g_moe_gate_q4[e], g_moe_gate_sc[e], g_moe_gate_zp[e], &g_moe_gate_mats[e]);
        fill_and_quantize(&rng, TF_HIDDEN, TF_DIM, w_scale,
                          g_moe_up_q4[e], g_moe_up_sc[e], g_moe_up_zp[e], &g_moe_up_mats[e]);
        fill_and_quantize(&rng, TF_DIM, TF_HIDDEN, w_scale,
                          g_moe_down_q4[e], g_moe_down_sc[e], g_moe_down_zp[e], &g_moe_down_mats[e]);
    }

    blk->use_moe = use_moe;
    blk->w_gate = g_moe_gate_mats[0];
    blk->w_up   = g_moe_up_mats[0];
    blk->w_down = g_moe_down_mats[0];

    blk->moe.num_experts = TF_EXPERTS;
    blk->moe.dim = TF_DIM;
    blk->moe.hidden_dim = TF_HIDDEN;
    blk->moe.router_w = g_moe_router_w;
    blk->moe.w_gate = g_moe_gate_mats;
    blk->moe.w_up   = g_moe_up_mats;
    blk->moe.w_down = g_moe_down_mats;
}

/* ============================================================================
 * Test 1: Exhaustive `u4` Nibble Packing Bijection & Quantization Accuracy
 * ============================================================================ */

static void test_u4_packing_and_quantize(void) {
    /* Exhaustive check over all 16x16 nibble pairs (matches Lean Theorem 1) */
    for (uint32_t lo = 0u; lo < 16u; ++lo) {
        for (uint32_t hi = 0u; hi < 16u; ++hi) {
            uint8_t b = zc_ai_u4_pack_pair((uint8_t)lo, (uint8_t)hi);
            assert((uint32_t)zc_ai_u4_unpack_lo(b) == lo);
            assert((uint32_t)zc_ai_u4_unpack_hi(b) == hi);
        }
    }
    /* Exhaustive check over all 256 bytes (matches Lean Theorem 1 & 2) */
    for (uint32_t b = 0u; b < 256u; ++b) {
        uint8_t lo = zc_ai_u4_unpack_lo((uint8_t)b);
        uint8_t hi = zc_ai_u4_unpack_hi((uint8_t)b);
        assert(lo < 16u && hi < 16u);
        assert((uint32_t)zc_ai_u4_pack_pair(lo, hi) == b);
    }

    /* ZcU4Group roundtrip */
    float src32[32];
    float deq32[32];
    for (uint32_t i = 0u; i < 32u; ++i) {
        src32[i] = -1.5f + 0.1f * (float)i;
    }
    ZcU4Group grp;
    zc_ai_u4_group_quantize(src32, &grp);
    zc_ai_u4_group_dequantize(&grp, deq32);
    float max_step = (src32[31] - src32[0]) / 15.0f;
    for (uint32_t i = 0u; i < 32u; ++i) {
        assert(zc_ai_fabsf(src32[i] - deq32[i]) <= max_step * 0.501f);
    }

    /* Non-multiple-of-32 row quantize + dequantize + GEMV accuracy */
    const uint32_t cols = 77u;
    const uint32_t rows = 11u;
    uint64_t rng = 0x123456789ABCDEF0ULL;
    float mat[11u * 77u];
    float x[77u];
    float deq_mat[11u * 77u];
    uint8_t q4[11u * 3u * 16u];
    float sc[11u * 3u];
    float zp[11u * 3u];
    float y_u4[11u];
    float y_deq[11u];

    for (uint32_t i = 0u; i < rows * cols; ++i) {
        mat[i] = zc_test_rand_gauss(&rng, 0.5f);
    }
    for (uint32_t c = 0u; c < cols; ++c) {
        x[c] = zc_test_rand_gauss(&rng, 0.7f);
    }
    zc_ai_u4_quantize_matrix(mat, rows, cols, q4, sc, zp);
    for (uint32_t r = 0u; r < rows; ++r) {
        zc_ai_u4_dequantize_row(q4 + (size_t)r * 48u, sc + (size_t)r * 3u, zp + (size_t)r * 3u, cols, deq_mat + (size_t)r * cols);
    }
    zc_ai_u4_gemv(q4, sc, zp, x, y_u4, rows, cols);
    zc_ai_fp32_gemv(deq_mat, x, y_deq, rows, cols);

    for (uint32_t r = 0u; r < rows; ++r) {
#if ZC_AI_HAS_NEON && defined(__ARM_FEATURE_DOTPROD)
        assert(zc_ai_fabsf(y_u4[r] - y_deq[r]) < 0.05f);
#else
        assert(zc_ai_fabsf(y_u4[r] - y_deq[r]) < 1e-4f);
#endif
    }

    /* Edge-case parity for zc_ai_u4_quantize_group_n across count = 0..40 + zero-span */
    float edge_src[40];
    for (uint32_t i = 0u; i < 40u; ++i) {
        edge_src[i] = -2.25f + 0.17f * (float)i + (((i & 1u) != 0u) ? -0.35f : 0.25f);
    }
    for (uint32_t count = 0u; count <= 40u; ++count) {
        uint8_t packed[ZC_AI_U4_BYTES_PER_GROUP];
        memset(packed, 0xA5, sizeof(packed));
        float g_scale = -1.0f;
        float g_zero = -1.0f;
        zc_ai_u4_quantize_group_n(edge_src, count, packed, &g_scale, &g_zero);

        uint32_t eff_n = (count > ZC_AI_U4_GROUP_SIZE) ? ZC_AI_U4_GROUP_SIZE : count;
        if (eff_n == 0u) {
            assert(g_scale == 0.0f && g_zero == 0.0f);
            for (uint32_t j = 0u; j < ZC_AI_U4_BYTES_PER_GROUP; ++j) {
                assert(packed[j] == 0u);
            }
            continue;
        }
        float min_v = edge_src[0];
        float max_v = edge_src[0];
        for (uint32_t i = 1u; i < eff_n; ++i) {
            if (edge_src[i] < min_v) min_v = edge_src[i];
            if (edge_src[i] > max_v) max_v = edge_src[i];
        }
        float span = max_v - min_v;
        float exp_scale = (span > 1e-30f) ? (span / 15.0f) : 0.0f;
        float exp_inv = (span > 1e-30f) ? (15.0f / span) : 0.0f;
        assert(g_scale == exp_scale);
        assert(g_zero == min_v);
        for (uint32_t j = 0u; j < ZC_AI_U4_BYTES_PER_GROUP; ++j) {
            uint8_t got_lo = zc_ai_u4_unpack_lo(packed[j]);
            uint8_t got_hi = zc_ai_u4_unpack_hi(packed[j]);
            uint32_t idx_lo = j;
            uint32_t idx_hi = j + ZC_AI_U4_BYTES_PER_GROUP;
            uint8_t exp_lo = 0u;
            uint8_t exp_hi = 0u;
            if (idx_lo < eff_n) {
                int32_t qi = (int32_t)((edge_src[idx_lo] - min_v) * exp_inv + 0.5f);
                if (qi < 0) qi = 0;
                else if (qi > 15) qi = 15;
                exp_lo = (uint8_t)qi;
                float deq = g_zero + g_scale * (float)got_lo;
                assert(zc_ai_fabsf(deq - edge_src[idx_lo]) <= span / 30.0f + 1e-5f);
            }
            if (idx_hi < eff_n) {
                int32_t qi = (int32_t)((edge_src[idx_hi] - min_v) * exp_inv + 0.5f);
                if (qi < 0) qi = 0;
                else if (qi > 15) qi = 15;
                exp_hi = (uint8_t)qi;
                float deq = g_zero + g_scale * (float)got_hi;
                assert(zc_ai_fabsf(deq - edge_src[idx_hi]) <= span / 30.0f + 1e-5f);
            }
            assert(got_lo == exp_lo);
            assert(got_hi == exp_hi);
        }
    }

    /* Zero-span constant vector */
    float flat32[32];
    for (uint32_t i = 0u; i < 32u; ++i) {
        flat32[i] = 3.25f;
    }
    uint8_t flat_q4[ZC_AI_U4_BYTES_PER_GROUP];
    memset(flat_q4, 0xFF, sizeof(flat_q4));
    float flat_scale = -1.0f;
    float flat_zero = -1.0f;
    zc_ai_u4_quantize_group_n(flat32, 32u, flat_q4, &flat_scale, &flat_zero);
    assert(flat_scale == 0.0f && flat_zero == 3.25f);
    for (uint32_t j = 0u; j < ZC_AI_U4_BYTES_PER_GROUP; ++j) {
        assert(flat_q4[j] == 0u);
    }

    printf("[PASS] Test 1: u4 nibble bijection (256/256), ZcU4Group, count 0..40 + zero-span parity, and non-multiple-of-32 GEMV exactness\n");
}

/* ============================================================================
 * Test 2: Deterministic Multi-Core `u4` GEMV (1T vs 2T/4T/8T Bit-Exact!)
 * ============================================================================ */

static void test_u4_gemv_parallel_determinism(void) {
    uint64_t rng = 0xCAFEBABE13370001ULL;
    const uint32_t rows = 517u;
    const uint32_t cols = 512u;
    const uint32_t ng = cols / ZC_AI_U4_GROUP_SIZE;

    for (uint32_t i = 0u; i < rows * cols; ++i) {
        g_gemv_fp32[i] = zc_test_rand_gauss(&rng, 0.25f);
    }
    for (uint32_t c = 0u; c < cols; ++c) {
        g_gemv_x[c] = zc_test_rand_gauss(&rng, 1.0f);
    }
    zc_ai_u4_quantize_matrix(g_gemv_fp32, rows, cols, g_gemv_q4, g_gemv_scales, g_gemv_zeros);
    zc_ai_u4_gemv(g_gemv_q4, g_gemv_scales, g_gemv_zeros, g_gemv_x, g_gemv_y_u4, rows, cols);
    zc_ai_fp32_gemv(g_gemv_fp32, g_gemv_x, g_gemv_y_fp32, rows, cols);

    /* Check cosine similarity against FP32 ground truth */
    double dot = 0.0, na = 0.0, nb = 0.0, mae = 0.0;
    for (uint32_t r = 0u; r < rows; ++r) {
        double a = (double)g_gemv_y_u4[r];
        double b = (double)g_gemv_y_fp32[r];
        dot += a * b;
        na += a * a;
        nb += b * b;
        double diff = a - b;
        mae += (diff < 0.0) ? -diff : diff;
    }
    double cos_sim = dot / (double)zc_ai_sqrtf((float)(na * nb));
    assert(cos_sim > 0.99);
    assert(mae / (double)rows < 0.5);

    /* Bit-exact equality across 1, 2, 4, 8 threads */
    const uint32_t tcounts[4] = {1u, 2u, 4u, 8u};
    for (uint32_t ti = 0u; ti < 4u; ++ti) {
        memset(g_gemv_y_u4_par, 0, rows * sizeof(float));
        zc_ai_u4_gemv_par(g_gemv_q4, g_gemv_scales, g_gemv_zeros, g_gemv_x, g_gemv_y_u4_par, rows, cols, tcounts[ti]);
        assert(memcmp(g_gemv_y_u4, g_gemv_y_u4_par, rows * sizeof(float)) == 0);
    }

    (void)ng;
    printf("[PASS] Test 2: u4 GEMV parallel determinism (1T==2T==4T==8T bit-exact, cos_sim=%.5f)\n", cos_sim);
}

/* ============================================================================
 * Test 3: MoE Top-2 Router Distinctness, Softmax & Sparse FFN Equivalence
 * ============================================================================ */

static void test_moe_routing_and_ffn(void) {
    /* Invalid arg checks */
    uint32_t e0 = 99u, e1 = 99u;
    float w0 = 0.0f, w1 = 0.0f;
    float one_logit[1] = {1.0f};
    assert(zc_ai_moe_top2_route(one_logit, 1u, &e0, &e1, &w0, &w1) == ZC_AI_ERR_ARG);

    /* All-equal tie-breaking -> deterministic (0, 1) with weights (0.5, 0.5) */
    float ties[8] = {2.5f, 2.5f, 2.5f, 2.5f, 2.5f, 2.5f, 2.5f, 2.5f};
    assert(zc_ai_moe_top2_route(ties, 8u, &e0, &e1, &w0, &w1) == ZC_AI_OK);
    assert(e0 == 0u && e1 == 1u);
    assert(zc_ai_fabsf(w0 - 0.5f) < 1e-6f && zc_ai_fabsf(w1 - 0.5f) < 1e-6f);

    /* Arbitrary scores across 8 experts */
    float scores[8] = {-3.0f, 1.2f, 4.5f, -0.5f, 2.8f, 4.5f, 0.0f, -10.0f};
    assert(zc_ai_moe_top2_route(scores, 8u, &e0, &e1, &w0, &w1) == ZC_AI_OK);
    assert(e0 != e1 && e0 < 8u && e1 < 8u);
    assert(e0 == 2u && e1 == 5u);
    assert(zc_ai_fabsf((w0 + w1) - 1.0f) < 1e-6f);

    /* Large dynamic range stability (no exp overflow) */
    float huge[4] = {-500.0f, 1000.0f, 999.0f, 0.0f};
    assert(zc_ai_moe_top2_route(huge, 4u, &e0, &e1, &w0, &w1) == ZC_AI_OK);
    assert(e0 == 1u && e1 == 2u);
    assert(w0 > 0.73f && w0 < 0.74f);
    assert(zc_ai_fabsf((w0 + w1) - 1.0f) < 1e-6f);

    /* Sparse MoE FFN matches explicit weighted sum of the 2 routed experts bit-for-bit */
    ZcAiTransformerBlock blk;
    init_transformer_block(&blk, 1u);

    float x[TF_DIM];
    float out_moe[TF_DIM];
    float out_e0[TF_DIM];
    float out_e1[TF_DIM];
    uint64_t rng = 0x9988776655443322ULL;
    for (uint32_t i = 0u; i < TF_DIM; ++i) {
        x[i] = zc_test_rand_gauss(&rng, 0.8f);
    }

    ZcAiMoeRouteInfo info;
    assert(zc_ai_moe_u4_ffn(&blk.moe, x, out_moe, g_tf_scratch, 1u, &info) == ZC_AI_OK);
    assert(info.expert0 != info.expert1 && info.expert0 < TF_EXPERTS && info.expert1 < TF_EXPERTS);
    assert(zc_ai_fabsf((info.weight0 + info.weight1) - 1.0f) < 1e-6f);

    assert(zc_ai_swiglu_u4_ffn(&blk.moe.w_gate[info.expert0], &blk.moe.w_up[info.expert0],
                               &blk.moe.w_down[info.expert0], x, out_e0, g_tf_scratch, 1u) == ZC_AI_OK);
    assert(zc_ai_swiglu_u4_ffn(&blk.moe.w_gate[info.expert1], &blk.moe.w_up[info.expert1],
                               &blk.moe.w_down[info.expert1], x, out_e1, g_tf_scratch, 1u) == ZC_AI_OK);

    for (uint32_t i = 0u; i < TF_DIM; ++i) {
        float ref = info.weight0 * out_e0[i] + info.weight1 * out_e1[i];
        assert(zc_ai_f32_to_bits(out_moe[i]) == zc_ai_f32_to_bits(ref));
    }

    printf("[PASS] Test 3: MoE Top-2 routing (e0=%u w0=%.3f, e1=%u w1=%.3f) & bit-exact sparse FFN\n",
           info.expert0, (double)info.weight0, info.expert1, (double)info.weight1);
}

/* ============================================================================
 * Test 4: CoW Forkable Paged KV-Cache Isolation, Conservation & OOM Safety
 * ============================================================================ */

static void test_kv_cow_fork_isolation_and_conservation(void) {
    const uint32_t kv_dim = 16u;
    const uint32_t max_pages = 8u;
    static _Alignas(64) uint8_t small_backing[65536u];
    assert(zc_kv_pool_required_bytes(max_pages, kv_dim) <= sizeof(small_backing));

    ZcKvPool pool;
    assert(zc_kv_pool_init(&pool, max_pages, kv_dim, small_backing, sizeof(small_backing)) == ZC_AI_OK);
    assert(zc_kv_pool_used_pages(&pool) == 0u);

    ZcKvSeq seq_a, seq_b, seq_c;
    zc_kv_seq_init(&seq_a);
    zc_kv_seq_init(&seq_b);
    zc_kv_seq_init(&seq_c);

    /* Append 19 tokens (1 full page [0..15] + 1 partial tail page [16..18]) */
    float k[16], v[16];
    for (uint32_t t = 0u; t < 19u; ++t) {
        for (uint32_t d = 0u; d < kv_dim; ++d) {
            k[d] = (float)(t * 100u + d);
            v[d] = -(float)(t * 100u + d) - 0.5f;
        }
        assert(zc_kv_append(&pool, &seq_a, k, v) == ZC_AI_OK);
    }
    assert(seq_a.token_len == 19u && seq_a.num_pages == 2u);
    assert(zc_kv_pool_used_pages(&pool) == 2u);
    assert(zc_kv_seq_refcnt(&pool, &seq_a, 0u) == 1u);
    assert(zc_kv_seq_refcnt(&pool, &seq_a, 1u) == 1u);

    /* Fork A -> B and A -> C: 0 KV bytes copied, refcnt becomes 3 on both pages! */
    assert(zc_kv_fork(&pool, &seq_a, &seq_b) == ZC_AI_OK);
    assert(zc_kv_fork(&pool, &seq_a, &seq_c) == ZC_AI_OK);
    assert(pool.total_cow_copies == 0u);
    assert(pool.total_forks == 2u);
    assert(zc_kv_pool_used_pages(&pool) == 2u);
    assert(zc_kv_seq_refcnt(&pool, &seq_a, 0u) == 3u);
    assert(zc_kv_seq_refcnt(&pool, &seq_a, 1u) == 3u);

    /* Append divergent token 19 to B -> triggers CoW ONLY on tail page 1! */
    for (uint32_t d = 0u; d < kv_dim; ++d) {
        k[d] = 9000.0f + (float)d;
        v[d] = -9000.0f - (float)d;
    }
    assert(zc_kv_append(&pool, &seq_b, k, v) == ZC_AI_OK);
    assert(pool.total_cow_copies == 1u);
    assert(zc_kv_pool_used_pages(&pool) == 3u);
    assert(seq_b.page_ids[0] == seq_a.page_ids[0]);   /* Prefix page 0 still shared! */
    assert(seq_b.page_ids[1] != seq_a.page_ids[1]);   /* Tail page 1 CoW-split! */
    assert(zc_kv_seq_refcnt(&pool, &seq_a, 0u) == 3u);
    assert(zc_kv_seq_refcnt(&pool, &seq_a, 1u) == 2u);
    assert(zc_kv_seq_refcnt(&pool, &seq_b, 1u) == 1u);

    /* Next append to B (token 20) writes IN-PLACE on its now-exclusive tail page (0 extra CoW!) */
    for (uint32_t d = 0u; d < kv_dim; ++d) {
        k[d] = 9100.0f + (float)d;
        v[d] = -9100.0f - (float)d;
    }
    assert(zc_kv_append(&pool, &seq_b, k, v) == ZC_AI_OK);
    assert(pool.total_cow_copies == 1u);
    assert(zc_kv_pool_used_pages(&pool) == 3u);

    /* Verify A and C are bit-for-bit untouched across all 19 original tokens, and B kept 0..18 + new 19..20 */
    for (uint32_t t = 0u; t < 19u; ++t) {
        const float *ka = zc_kv_get_k(&pool, &seq_a, t);
        const float *kb = zc_kv_get_k(&pool, &seq_b, t);
        const float *kc = zc_kv_get_k(&pool, &seq_c, t);
        const float *va = zc_kv_get_v(&pool, &seq_a, t);
        const float *vb = zc_kv_get_v(&pool, &seq_b, t);
        assert(ka != NULL && kb != NULL && kc != NULL && va != NULL && vb != NULL);
        for (uint32_t d = 0u; d < kv_dim; ++d) {
            float exp_k = (float)(t * 100u + d);
            float exp_v = -(float)(t * 100u + d) - 0.5f;
            assert(ka[d] == exp_k && kb[d] == exp_k && kc[d] == exp_k);
            assert(va[d] == exp_v && vb[d] == exp_v);
        }
    }
    assert(zc_kv_get_k(&pool, &seq_b, 19u)[0] == 9000.0f);
    assert(zc_kv_get_k(&pool, &seq_b, 20u)[0] == 9100.0f);

    /* Test OOM safety: fill remaining 5 pages and verify clean ZC_AI_ERR_OOM without corrupting seq_c */
    for (uint32_t step = 0u; step < 5u * 16u + 13u; ++step) {
        int32_t rc = zc_kv_append(&pool, &seq_c, k, v);
        if (rc == ZC_AI_ERR_OOM) {
            break;
        }
        assert(rc == ZC_AI_OK);
    }
    assert(zc_kv_pool_used_pages(&pool) == max_pages);
    uint32_t len_before_oom = seq_c.token_len;
    assert(zc_kv_append(&pool, &seq_c, k, v) == ZC_AI_ERR_OOM);
    assert(seq_c.token_len == len_before_oom);

    /* Release in arbitrary order -> exact refcount conservation (0 pages leaked!) */
    assert(zc_kv_release(&pool, &seq_a) == ZC_AI_OK);
    assert(zc_kv_pool_used_pages(&pool) > 0u);
    assert(zc_kv_release(&pool, &seq_b) == ZC_AI_OK);
    assert(zc_kv_release(&pool, &seq_c) == ZC_AI_OK);
    assert(zc_kv_pool_used_pages(&pool) == 0u);
    assert(pool.free_top == max_pages);
    for (uint32_t p = 0u; p < max_pages; ++p) {
        assert(pool.refcnt[p] == 0u);
    }

    printf("[PASS] Test 4: CoW Paged KV-Cache isolation, 1-page tail CoW, OOM guard & 0-leak conservation\n");
}

/* ============================================================================
 * Test 5: End-to-End 16-Way Parallel Agent Fork Equivalence (Bit-Exact!)
 * Proves 16 forked CoW branches produce 100% bit-exact identical activations
 * and greedy argmax tokens to 16 independent deep-copied KV-caches across
 * BOTH Dense SwiGLU and Sparse Top-2 MoE Transformer blocks!
 * ============================================================================ */

static void run_16way_fork_equivalence(uint32_t use_moe, uint32_t prompt_len) {
    ZcAiTransformerBlock blk;
    init_transformer_block(&blk, use_moe);

    ZcKvPool cow_pool, deep_pool;
    assert(zc_kv_pool_init(&cow_pool, KV_COW_MAX_PAGES, TF_KV_DIM,
                           g_kv_cow_backing, sizeof(g_kv_cow_backing)) == ZC_AI_OK);
    assert(zc_kv_pool_init(&deep_pool, KV_DEEP_MAX_PAGES, TF_KV_DIM,
                           g_kv_deep_backing, sizeof(g_kv_deep_backing)) == ZC_AI_OK);

    ZcKvSeq base_seq;
    zc_kv_seq_init(&base_seq);

    uint64_t rng = 0xA1B2C3D4E5F60718ULL ^ (uint64_t)use_moe;
    float x_in[TF_DIM];
    float x_out[TF_DIM];

    /* 1. Prefill shared prompt into `base_seq` */
    for (uint32_t t = 0u; t < prompt_len; ++t) {
        for (uint32_t d = 0u; d < TF_DIM; ++d) {
            x_in[d] = zc_test_rand_gauss(&rng, 0.5f);
        }
        assert(zc_ai_transformer_block_step(
            &blk, &cow_pool, &base_seq, x_in, x_out,
            g_tf_scratch, sizeof(g_tf_scratch) / sizeof(float), 1u, NULL
        ) == ZC_AI_OK);
    }
    assert(base_seq.token_len == prompt_len);

    /* 2. Fork 16 CoW branches (0 KV bytes copied!) AND create 16 independent deep copies */
    ZcKvSeq cow_branches[16];
    ZcKvSeq deep_branches[16];
    uint64_t cow_before = cow_pool.total_cow_copies;

    for (uint32_t b = 0u; b < 16u; ++b) {
        zc_kv_seq_init(&cow_branches[b]);
        assert(zc_kv_fork(&cow_pool, &base_seq, &cow_branches[b]) == ZC_AI_OK);

        zc_kv_seq_init(&deep_branches[b]);
        for (uint32_t t = 0u; t < prompt_len; ++t) {
            const float *kt = zc_kv_get_k(&cow_pool, &base_seq, t);
            const float *vt = zc_kv_get_v(&cow_pool, &base_seq, t);
            assert(zc_kv_append(&deep_pool, &deep_branches[b], kt, vt) == ZC_AI_OK);
        }
    }
    assert(cow_pool.total_cow_copies == cow_before);

    /* 3. Divergent 4-step autoregressive decode across all 16 parallel agent branches */
    float out_cow[TF_DIM];
    float out_deep[TF_DIM];
    for (uint32_t step = 0u; step < 4u; ++step) {
        for (uint32_t b = 0u; b < 16u; ++b) {
            for (uint32_t d = 0u; d < TF_DIM; ++d) {
                x_in[d] = zc_test_rand_gauss(&rng, 0.6f) + 0.01f * (float)b;
            }
            ZcAiMoeRouteInfo r_cow, r_deep;
            assert(zc_ai_transformer_block_step(
                &blk, &cow_pool, &cow_branches[b], x_in, out_cow,
                g_tf_scratch, sizeof(g_tf_scratch) / sizeof(float), 1u, &r_cow
            ) == ZC_AI_OK);
            assert(zc_ai_transformer_block_step(
                &blk, &deep_pool, &deep_branches[b], x_in, out_deep,
                g_tf_scratch, sizeof(g_tf_scratch) / sizeof(float), 1u, &r_deep
            ) == ZC_AI_OK);

            /* 100% BIT-EXACT identical activations & greedy argmax token IDs! */
            assert(memcmp(out_cow, out_deep, sizeof(out_cow)) == 0);
            assert(zc_ai_argmax(out_cow, TF_DIM) == zc_ai_argmax(out_deep, TF_DIM));
            if (use_moe != 0u) {
                assert(r_cow.expert0 == r_deep.expert0 && r_cow.expert1 == r_deep.expert1);
            }
        }
    }

    uint32_t cow_pages_used = zc_kv_pool_used_pages(&cow_pool);
    uint32_t deep_pages_used = zc_kv_pool_used_pages(&deep_pool);
    assert(cow_pages_used < deep_pages_used);

    /* 4. Release all sequences -> exact 0-page conservation in both pools */
    for (uint32_t b = 0u; b < 16u; ++b) {
        assert(zc_kv_release(&cow_pool, &cow_branches[b]) == ZC_AI_OK);
        assert(zc_kv_release(&deep_pool, &deep_branches[b]) == ZC_AI_OK);
    }
    assert(zc_kv_release(&cow_pool, &base_seq) == ZC_AI_OK);
    assert(zc_kv_pool_used_pages(&cow_pool) == 0u);
    assert(zc_kv_pool_used_pages(&deep_pool) == 0u);

    printf("[PASS] Test 5 (%s, prompt=%u): 16-way CoW fork == 16x deep copy 100%% BIT-EXACT "
           "(pages: CoW=%u vs Deep=%u, cow_copies=%llu)\n",
           use_moe ? "MoE-Top2" : "Dense-SwiGLU",
           prompt_len,
           cow_pages_used,
           deep_pages_used,
           (unsigned long long)cow_pool.total_cow_copies);
}

/* ============================================================================
 * Test 6: Wave 2 — Dge Delayed Page-Aligned KV Eviction, Pre-lm_head Sparse
 *         Grammar-Masked Projection & Roofline M_cross Speculative Guard
 * ============================================================================ */

static void test_wave2_dge_delayed_eviction(void) {
    const uint32_t kv_dim = 16u;
    const uint32_t max_pages = 24u;
    static _Alignas(64) uint8_t dge_backing[65536u];
    assert(zc_kv_pool_required_bytes(max_pages, kv_dim) <= sizeof(dge_backing));

    ZcKvPool pool;
    assert(zc_kv_pool_init(&pool, max_pages, kv_dim, dge_backing, sizeof(dge_backing)) == ZC_AI_OK);

    ZcKvSeq main_seq, sib_seq;
    zc_kv_seq_init(&main_seq);
    zc_kv_seq_init(&sib_seq);

    /* Append 96 tokens (6 full pages: 0..5), fork sibling so pages 0..5 have refcnt == 2 */
    float k[16], v[16];
    for (uint32_t t = 0u; t < 96u; ++t) {
        for (uint32_t d = 0u; d < kv_dim; ++d) {
            k[d] = (float)(t * 10u + d);
            v[d] = -(float)(t * 10u + d);
        }
        assert(zc_kv_append(&pool, &main_seq, k, v) == ZC_AI_OK);
    }
    assert(zc_kv_fork(&pool, &main_seq, &sib_seq) == ZC_AI_OK);

    /* Append 69 more private tokens to main_seq -> 165 tokens total (10 full pages + 5 tail tokens = 11 pages) */
    for (uint32_t t = 96u; t < 165u; ++t) {
        for (uint32_t d = 0u; d < kv_dim; ++d) {
            k[d] = (float)(t * 10u + d);
            v[d] = -(float)(t * 10u + d);
        }
        assert(zc_kv_append(&pool, &main_seq, k, v) == ZC_AI_OK);
    }
    assert(main_seq.token_len == 165u && main_seq.num_pages == 11u);
    assert(zc_kv_pool_used_pages(&pool) == 11u);

    /* Assign page importances: pages 1,2,3,6,7,8 have lowest importance (3 shared + 3 private) */
    float imp[11] = {
        10.0f, /* page 0: sink (protected) */
        0.10f, /* page 1: shared, evict */
        0.20f, /* page 2: shared, evict */
        0.30f, /* page 3: shared, evict */
        5.00f, /* page 4: shared, keep */
        6.00f, /* page 5: shared, keep */
        0.15f, /* page 6: private, evict -> physical page reclaimed! */
        0.25f, /* page 7: private, evict -> physical page reclaimed! */
        0.35f, /* page 8: private, evict -> physical page reclaimed! */
        9.00f, /* page 9: recent (protected) */
        9.50f  /* page 10: partial tail page (protected) */
    };

    uint32_t evicted = 99u, reclaimed = 99u;
    /* Rule 1: decode_step < 2 MUST defer eviction completely! */
    assert(zc_kv_dge_evict_pages(&pool, &main_seq, 0u, imp, 1u, 2u, 5u, &evicted, &reclaimed) == ZC_AI_OK);
    assert(evicted == 0u && reclaimed == 0u && main_seq.num_pages == 11u && main_seq.token_len == 165u);
    assert(zc_kv_dge_evict_pages(&pool, &main_seq, 1u, imp, 1u, 2u, 5u, &evicted, &reclaimed) == ZC_AI_OK);
    assert(evicted == 0u && reclaimed == 0u && main_seq.num_pages == 11u && main_seq.token_len == 165u);

    /* Rule 2: decode_step == 2 evicts 6 whole pages (pages 1,2,3,6,7,8), reclaiming 3 private physical pages! */
    assert(zc_kv_dge_evict_pages(&pool, &main_seq, 2u, imp, 1u, 2u, 5u, &evicted, &reclaimed) == ZC_AI_OK);
    assert(evicted == 6u);
    assert(reclaimed == 3u);
    assert(main_seq.num_pages == 5u);
    assert(main_seq.token_len == 165u - (6u * ZC_KV_PAGE_TOKENS)); /* 69 tokens, 0 fragmentation! */
    assert((main_seq.token_len % ZC_KV_PAGE_TOKENS) == 5u);
    assert(zc_kv_pool_used_pages(&pool) == 8u); /* 11 - 3 reclaimed private pages */

    /* Surviving pages in main_seq are original pages {0, 4, 5, 9, 10} -> verify exact content! */
    assert(zc_kv_get_k(&pool, &main_seq, 0u)[0]  == 0.0f);     /* orig tok 0 (page 0) */
    assert(zc_kv_get_k(&pool, &main_seq, 16u)[0] == 640.0f);   /* orig tok 64 (page 4) */
    assert(zc_kv_get_k(&pool, &main_seq, 32u)[0] == 800.0f);   /* orig tok 80 (page 5) */
    assert(zc_kv_get_k(&pool, &main_seq, 48u)[0] == 1440.0f);  /* orig tok 144 (page 9) */
    assert(zc_kv_get_k(&pool, &main_seq, 68u)[0] == 1640.0f);  /* orig tok 164 (tail page 10) */

    /* Sibling sequence's shared pages 0..5 MUST remain 100% untouched! */
    for (uint32_t t = 0u; t < 96u; ++t) {
        assert(zc_kv_get_k(&pool, &sib_seq, t)[0] == (float)(t * 10u));
    }

    /* Release both -> exact 0-leak physical page conservation! */
    assert(zc_kv_release(&pool, &main_seq) == ZC_AI_OK);
    assert(zc_kv_release(&pool, &sib_seq) == ZC_AI_OK);
    assert(zc_kv_pool_used_pages(&pool) == 0u);

    printf("[PASS] Test 6a: Dge delayed page-aligned KV eviction (k<2 deferred, k>=2 evicted=6 whole pages, reclaimed=3 phys, 0 leaks)\n");
}

static void test_wave2_pre_lm_head_and_roofline(void) {
    /* Part 1: Pre-lm_head sparse grammar-masked projection (V=8192, dim=512, 500 legal tokens) */
    const uint32_t vocab_size = 8192u;
    const uint32_t dim        = 512u;
    static float    hidden[512u];
    static float    logits_sparse[8192u];
    static float    logits_dense[8192u];
    static uint64_t legal_mask[8192u / 64u];
    uint64_t rng = 0x50A25E1234567890ULL;

    /* Reuse g_gemv_fp32 (2048*2048 == 8192*512 floats) -> 0 extra static RAM! */
    for (size_t i = 0u; i < (size_t)vocab_size * dim; ++i) {
        g_gemv_fp32[i] = zc_test_rand_gauss(&rng, 0.25f);
    }
    for (uint32_t d = 0u; d < dim; ++d) {
        hidden[d] = zc_test_rand_gauss(&rng, 0.8f);
    }
    memset(legal_mask, 0, sizeof(legal_mask));
    /* Mark exactly 500 deterministic legal tokens scattered across [0, 8192) */
    uint32_t set_cnt = 0u;
    for (uint32_t k = 0u; set_cnt < 500u; ++k) {
        uint32_t tok = (k * 163u + 17u) % vocab_size;
        if (((legal_mask[tok >> 6u] >> (tok & 63u)) & 1ULL) == 0ULL) {
            legal_mask[tok >> 6u] |= (1ULL << (tok & 63u));
            set_cnt += 1u;
        }
    }

    ZcAiSparseLmHeadStats stats;
    assert(zc_ai_lm_head_sparse_masked(g_gemv_fp32, hidden, legal_mask, vocab_size, dim, logits_sparse, &stats) == ZC_AI_OK);
    assert(stats.vocab_size == vocab_size);
    assert(stats.legal_tokens == 500u);
    assert(stats.dense_dram_bytes == (size_t)vocab_size * dim * sizeof(float));
    assert(stats.sparse_dram_bytes == (size_t)500u * dim * sizeof(float));
    assert(stats.bytes_saved == (size_t)(vocab_size - 500u) * dim * sizeof(float));

    /* Dense baseline + post-masking to -inf */
    const float neg_inf = zc_ai_bits_to_f32(0xFF800000u);
    for (uint32_t v = 0u; v < vocab_size; ++v) {
        logits_dense[v] = zc_ai_dot_f32(g_gemv_fp32 + ((size_t)v * dim), hidden, dim);
        if (((legal_mask[v >> 6u] >> (v & 63u)) & 1ULL) == 0ULL) {
            logits_dense[v] = neg_inf;
        }
    }

    /* 100% BIT-EXACT match on ALL 8,192 logits AND identical argmax! */
    assert(memcmp(logits_sparse, logits_dense, sizeof(logits_sparse)) == 0);
    uint32_t tok_sparse = zc_ai_argmax(logits_sparse, vocab_size);
    uint32_t tok_dense  = zc_ai_argmax(logits_dense, vocab_size);
    assert(tok_sparse == tok_dense);
    assert(((legal_mask[tok_sparse >> 6u] >> (tok_sparse & 63u)) & 1ULL) == 1ULL);

    /* Non-multiple-of-64 vocab clipping check (V=131, bits >= 131 set in mask must be ignored!) */
    {
        uint64_t odd_mask[3] = { 0x0000000000000005ULL, 0ULL, ~0ULL };
        float odd_logits[131];
        ZcAiSparseLmHeadStats odd_stats;
        assert(zc_ai_lm_head_sparse_masked(g_gemv_fp32, hidden, odd_mask, 131u, dim, odd_logits, &odd_stats) == ZC_AI_OK);
        /* Word 0 has 2 bits (0, 2); word 2 has only 3 valid bits (128, 129, 130) -> 5 legal tokens total */
        assert(odd_stats.legal_tokens == 5u);
    }

    /* Measure sparse vs dense pre-lm_head latency */
    const uint32_t iters = 20u;
    volatile float lm_sink = 0.0f;
    uint64_t t0 = zc_test_now_ns();
    for (uint32_t it = 0u; it < iters; ++it) {
        (void)zc_ai_lm_head_sparse_masked(g_gemv_fp32, hidden, legal_mask, vocab_size, dim, logits_sparse, NULL);
        lm_sink += logits_sparse[tok_sparse];
    }
    uint64_t dt_sparse = zc_test_now_ns() - t0;

    t0 = zc_test_now_ns();
    for (uint32_t it = 0u; it < iters; ++it) {
        zc_ai_fp32_gemv(g_gemv_fp32, hidden, logits_dense, vocab_size, dim);
        for (uint32_t v = 0u; v < vocab_size; ++v) {
            if (((legal_mask[v >> 6u] >> (v & 63u)) & 1ULL) == 0ULL) {
                logits_dense[v] = neg_inf;
            }
        }
        lm_sink += logits_dense[tok_dense];
    }
    uint64_t dt_dense = zc_test_now_ns() - t0;
    (void)lm_sink;

    double us_sparse = (double)dt_sparse / (double)iters / 1000.0;
    double us_dense  = (double)dt_dense  / (double)iters / 1000.0;
    double dram_ratio = (double)stats.dense_dram_bytes / (double)stats.sparse_dram_bytes;
    double speedup = us_dense / (us_sparse > 1e-6 ? us_sparse : 1e-6);

    printf("[PASS] Test 6b: Pre-lm_head sparse grammar mask (500/8192 legal, bit-exact argmax=%u, %.1fx less DRAM)\n",
           tok_sparse, dram_ratio);
    printf("BENCH_W2|Pre-lm_head Sparse Mask|%.1f us vs %.1f us dense|%.2fx speedup|%.1fx less DRAM (%zu KB saved)\n",
           us_sparse, us_dense, speedup, dram_ratio, stats.bytes_saved / 1024u);

    /* Part 2: Roofline M_cross = floor(I_ridge * bpw / 16) exact integer speculative guard */
    assert(zc_ai_roofline_m_cross_int(295u, 16u) == 295u);
    assert(zc_ai_roofline_m_cross_int(8u, 4u) == 2u);
    assert(zc_ai_roofline_m_cross_int(8u, 2u) == 1u);
    /* Monotonicity */
    assert(zc_ai_roofline_m_cross_int(16u, 4u) <= zc_ai_roofline_m_cross_int(32u, 4u));
    assert(zc_ai_roofline_m_cross_int(32u, 2u) <= zc_ai_roofline_m_cross_int(32u, 4u));
    /* Low-ridge CPU/UMA disables wide speculative trees */
    assert(zc_ai_roofline_max_draft_tokens(8u, 1600u, 1u, 1u, 16u) == 0u);  /* BitNet on CPU/UMA -> disabled */
    assert(zc_ai_roofline_max_draft_tokens(8u, 4000u, 1u, 1u, 16u) == 1u);  /* u4 on CPU/UMA -> max 1 draft */
    /* MoE bandwidth dilution tightens/disables draft tree */
    assert(zc_ai_roofline_max_draft_tokens(48u, 4000u, 1u, 1u, 16u) == 11u); /* Dense -> 11 drafts */
    assert(zc_ai_roofline_max_draft_tokens(48u, 4000u, 8u, 2u, 16u) == 2u);  /* MoE 2/8 -> 2 drafts */
    assert(zc_ai_roofline_max_draft_tokens(48u, 4000u, 64u, 2u, 16u) == 0u); /* MoE 2/64 -> disabled */
    /* High-ridge H100 GPU allows wide speculative trees up to cap */
    assert(zc_ai_roofline_max_draft_tokens(295u, 16000u, 1u, 1u, 32u) == 32u);

    printf("[PASS] Test 6c: Roofline M_cross exact integer speculative guard (CPU/UMA/MoE/GPU policies verified)\n");
}

/* ============================================================================
 * Real Honest ARM64 / Native Benchmarks (`--bench`)
 * ============================================================================ */

static void run_benchmarks(void) {
    printf("\n=== ZC AI Revolution #2 Real Hardware Benchmarks (SIMD=%s) ===\n",
#if ZC_AI_HAS_NEON
           "ARM64-NEON"
#elif ZC_AI_HAS_AVX2
           "x86-AVX2-FMA"
#else
           "SCALAR"
#endif
    );

    /* ----------------------------------------------------------------------
     * BENCH 1: u4 Quantized GEMV (2048 x 2048) vs FP32 GEMV (1T & 8T)
     * ---------------------------------------------------------------------- */
    {
        uint64_t rng = 0xB34C400100000001ULL;
        for (size_t i = 0u; i < (size_t)GEMV_ROWS * GEMV_COLS; ++i) {
            g_gemv_fp32[i] = zc_test_rand_gauss(&rng, 0.25f);
        }
        for (uint32_t c = 0u; c < GEMV_COLS; ++c) {
            g_gemv_x[c] = zc_test_rand_gauss(&rng, 1.0f);
        }
        zc_ai_u4_quantize_matrix(g_gemv_fp32, GEMV_ROWS, GEMV_COLS, g_gemv_q4, g_gemv_scales, g_gemv_zeros);

        /* Warmup + accuracy measurement */
        zc_ai_fp32_gemv(g_gemv_fp32, g_gemv_x, g_gemv_y_fp32, GEMV_ROWS, GEMV_COLS);
        zc_ai_u4_gemv(g_gemv_q4, g_gemv_scales, g_gemv_zeros, g_gemv_x, g_gemv_y_u4, GEMV_ROWS, GEMV_COLS);
        zc_ai_u4_gemv_par(g_gemv_q4, g_gemv_scales, g_gemv_zeros, g_gemv_x, g_gemv_y_u4_par, GEMV_ROWS, GEMV_COLS, 8u);
        assert(memcmp(g_gemv_y_u4, g_gemv_y_u4_par, sizeof(g_gemv_y_u4)) == 0);

        double dot = 0.0, na = 0.0, nb = 0.0, mae = 0.0;
        for (uint32_t r = 0u; r < GEMV_ROWS; ++r) {
            double a = (double)g_gemv_y_u4[r];
            double b = (double)g_gemv_y_fp32[r];
            dot += a * b;
            na += a * a;
            nb += b * b;
            double d = a - b;
            mae += (d < 0.0) ? -d : d;
        }
        double cos_sim = dot / (double)zc_ai_sqrtf((float)(na * nb));
        mae /= (double)GEMV_ROWS;

        const uint32_t iters = 120u;
        volatile float sink = 0.0f;

        uint64_t t0 = zc_test_now_ns();
        for (uint32_t it = 0u; it < iters; ++it) {
            zc_ai_fp32_gemv(g_gemv_fp32, g_gemv_x, g_gemv_y_fp32, GEMV_ROWS, GEMV_COLS);
            sink += g_gemv_y_fp32[it & 255u];
        }
        uint64_t dt_fp32_1t = zc_test_now_ns() - t0;

        t0 = zc_test_now_ns();
        for (uint32_t it = 0u; it < iters; ++it) {
            zc_ai_u4_gemv(g_gemv_q4, g_gemv_scales, g_gemv_zeros, g_gemv_x, g_gemv_y_u4, GEMV_ROWS, GEMV_COLS);
            sink += g_gemv_y_u4[it & 255u];
        }
        uint64_t dt_u4_1t = zc_test_now_ns() - t0;

        t0 = zc_test_now_ns();
        for (uint32_t it = 0u; it < iters; ++it) {
            zc_ai_fp32_gemv_par(g_gemv_fp32, g_gemv_x, g_gemv_y_fp32, GEMV_ROWS, GEMV_COLS, 8u);
            sink += g_gemv_y_fp32[it & 255u];
        }
        uint64_t dt_fp32_8t = zc_test_now_ns() - t0;

        t0 = zc_test_now_ns();
        for (uint32_t it = 0u; it < iters; ++it) {
            zc_ai_u4_gemv_par(g_gemv_q4, g_gemv_scales, g_gemv_zeros, g_gemv_x, g_gemv_y_u4_par, GEMV_ROWS, GEMV_COLS, 8u);
            sink += g_gemv_y_u4_par[it & 255u];
        }
        uint64_t dt_u4_8t = zc_test_now_ns() - t0;
        (void)sink;

        double us_fp32_1t = (double)dt_fp32_1t / (double)iters / 1000.0;
        double us_u4_1t   = (double)dt_u4_1t   / (double)iters / 1000.0;
        double us_fp32_8t = (double)dt_fp32_8t / (double)iters / 1000.0;
        double us_u4_8t   = (double)dt_u4_8t   / (double)iters / 1000.0;

        double bytes_fp32 = (double)sizeof(g_gemv_fp32);
        double bytes_u4_total = (double)(sizeof(g_gemv_q4) + sizeof(g_gemv_scales) + sizeof(g_gemv_zeros));
        double bytes_u4_payload = (double)sizeof(g_gemv_q4);

        double gbs_fp32_1t = (bytes_fp32 / 1e9) / (us_fp32_1t / 1e6);
        double gbs_u4_1t   = (bytes_u4_total / 1e9) / (us_u4_1t / 1e6);
        double eff_fp32_gbs_u4_8t = (bytes_fp32 / 1e9) / (us_u4_8t / 1e6);
        double real_gbs_u4_8t = (bytes_u4_total / 1e9) / (us_u4_8t / 1e6);

        printf("[BENCH 1] GEMV 2048x2048: FP32 1T=%.1f us (%.1f GB/s) 8T=%.1f us | "
               "u4 1T=%.1f us (%.1f GB/s, %.2fx vs FP32-1T) 8T=%.1f us (%.1f real GB/s, %.1f eff-FP32 GB/s, %.2fx vs FP32-8T) | "
               "size=%.2fx total (%.2fx payload) | MAE=%.4f cos_sim=%.5f\n",
               us_fp32_1t, gbs_fp32_1t, us_fp32_8t,
               us_u4_1t, gbs_u4_1t, us_fp32_1t / us_u4_1t,
               us_u4_8t, real_gbs_u4_8t, eff_fp32_gbs_u4_8t, us_fp32_8t / us_u4_8t,
               bytes_fp32 / bytes_u4_total, bytes_fp32 / bytes_u4_payload,
               mae, cos_sim);
    }

    /* ----------------------------------------------------------------------
     * BENCH 2: MoE Top-2 of 8 Experts (u4) vs Dense 8-Expert (u4) Speedup
     * ---------------------------------------------------------------------- */
    {
        ZcAiTransformerBlock blk;
        init_transformer_block(&blk, 1u);
        float x[TF_DIM], y[TF_DIM], y_acc[TF_DIM];
        uint64_t rng = 0xB34C400200000002ULL;
        for (uint32_t i = 0u; i < TF_DIM; ++i) {
            x[i] = zc_test_rand_gauss(&rng, 0.8f);
        }

        const uint32_t iters = 150u;
        volatile float sink = 0.0f;

        /* Warmup */
        assert(zc_ai_moe_u4_ffn(&blk.moe, x, y, g_tf_scratch, 1u, NULL) == ZC_AI_OK);

        uint64_t t0 = zc_test_now_ns();
        for (uint32_t it = 0u; it < iters; ++it) {
            assert(zc_ai_moe_u4_ffn(&blk.moe, x, y, g_tf_scratch, 1u, NULL) == ZC_AI_OK);
            sink += y[it & 63u];
        }
        uint64_t dt_moe = zc_test_now_ns() - t0;

        /* Dense 8-expert baseline: executes all 8 experts and sums */
        t0 = zc_test_now_ns();
        for (uint32_t it = 0u; it < iters; ++it) {
            memset(y_acc, 0, sizeof(y_acc));
            for (uint32_t e = 0u; e < TF_EXPERTS; ++e) {
                assert(zc_ai_swiglu_u4_ffn(&blk.moe.w_gate[e], &blk.moe.w_up[e], &blk.moe.w_down[e],
                                           x, y, g_tf_scratch, 1u) == ZC_AI_OK);
                for (uint32_t i = 0u; i < TF_DIM; ++i) {
                    y_acc[i] += 0.125f * y[i];
                }
            }
            sink += y_acc[it & 63u];
        }
        uint64_t dt_dense8 = zc_test_now_ns() - t0;
        (void)sink;

        double us_moe = (double)dt_moe / (double)iters / 1000.0;
        double us_dense8 = (double)dt_dense8 / (double)iters / 1000.0;
        printf("[BENCH 2] MoE Top-2 of 8 Experts (u4, dim=512, hidden=1024): "
               "Sparse-Top2=%.1f us vs Dense-8=%.1f us (%.2fx speedup, 75.0%% weights skipped)\n",
               us_moe, us_dense8, us_dense8 / us_moe);
    }

    /* ----------------------------------------------------------------------
     * BENCH 3: 16-Way Parallel Agent ZcKvCache fork() (512 tokens, dim=512)
     * ---------------------------------------------------------------------- */
    {
        ZcKvPool cow_pool, deep_pool;
        assert(zc_kv_pool_init(&cow_pool, KV_COW_MAX_PAGES, KV_BENCH_DIM,
                               g_kv_cow_backing, sizeof(g_kv_cow_backing)) == ZC_AI_OK);
        assert(zc_kv_pool_init(&deep_pool, KV_DEEP_MAX_PAGES, KV_BENCH_DIM,
                               g_kv_deep_backing, sizeof(g_kv_deep_backing)) == ZC_AI_OK);

        ZcKvSeq base_seq;
        zc_kv_seq_init(&base_seq);
        float k[KV_BENCH_DIM], v[KV_BENCH_DIM];
        for (uint32_t d = 0u; d < KV_BENCH_DIM; ++d) {
            k[d] = 0.01f * (float)d;
            v[d] = -0.01f * (float)d;
        }
        for (uint32_t t = 0u; t < KV_BENCH_TOKENS; ++t) {
            assert(zc_kv_append(&cow_pool, &base_seq, k, v) == ZC_AI_OK);
        }

        ZcKvSeq cow_branches[KV_BENCH_BRANCHES];
        ZcKvSeq deep_branches[KV_BENCH_BRANCHES];

        const uint32_t cow_iters = 2000u;
        uint64_t t0 = zc_test_now_ns();
        for (uint32_t it = 0u; it < cow_iters; ++it) {
            for (uint32_t b = 0u; b < KV_BENCH_BRANCHES; ++b) {
                zc_kv_seq_init(&cow_branches[b]);
                assert(zc_kv_fork(&cow_pool, &base_seq, &cow_branches[b]) == ZC_AI_OK);
            }
            for (uint32_t b = 0u; b < KV_BENCH_BRANCHES; ++b) {
                assert(zc_kv_release(&cow_pool, &cow_branches[b]) == ZC_AI_OK);
            }
        }
        uint64_t dt_cow_ns = zc_test_now_ns() - t0;

        /* Measure 16-way fork + 1 divergent append per branch memory footprint */
        for (uint32_t b = 0u; b < KV_BENCH_BRANCHES; ++b) {
            zc_kv_seq_init(&cow_branches[b]);
            assert(zc_kv_fork(&cow_pool, &base_seq, &cow_branches[b]) == ZC_AI_OK);
        }
        uint32_t cow_pages_after_fork = zc_kv_pool_used_pages(&cow_pool);
        for (uint32_t b = 0u; b < KV_BENCH_BRANCHES; ++b) {
            assert(zc_kv_append(&cow_pool, &cow_branches[b], k, v) == ZC_AI_OK);
        }
        uint32_t cow_pages_after_append = zc_kv_pool_used_pages(&cow_pool);

        /* Measure 16x deep-copy baseline (512 tokens * 16 branches) */
        const uint32_t deep_iters = 20u;
        t0 = zc_test_now_ns();
        for (uint32_t it = 0u; it < deep_iters; ++it) {
            for (uint32_t b = 0u; b < KV_BENCH_BRANCHES; ++b) {
                zc_kv_seq_init(&deep_branches[b]);
                for (uint32_t t = 0u; t < KV_BENCH_TOKENS; ++t) {
                    const float *kt = zc_kv_get_k(&cow_pool, &base_seq, t);
                    const float *vt = zc_kv_get_v(&cow_pool, &base_seq, t);
                    assert(zc_kv_append(&deep_pool, &deep_branches[b], kt, vt) == ZC_AI_OK);
                }
            }
            if (it + 1u < deep_iters) {
                for (uint32_t b = 0u; b < KV_BENCH_BRANCHES; ++b) {
                    assert(zc_kv_release(&deep_pool, &deep_branches[b]) == ZC_AI_OK);
                }
            }
        }
        uint64_t dt_deep_ns = zc_test_now_ns() - t0;
        uint32_t deep_pages_after_copy = zc_kv_pool_used_pages(&deep_pool);

        double ns_cow_16  = (double)dt_cow_ns / (double)cow_iters;
        double us_deep_16 = (double)dt_deep_ns / (double)deep_iters / 1000.0;
        size_t page_bytes = (size_t)ZC_KV_PAGE_TOKENS * KV_BENCH_DIM * sizeof(float) * 2u;
        double cow_mb_fork = (double)(cow_pages_after_fork * page_bytes) / (1024.0 * 1024.0);
        double cow_mb_step = (double)(cow_pages_after_append * page_bytes) / (1024.0 * 1024.0);
        double deep_mb     = (double)(deep_pages_after_copy * page_bytes) / (1024.0 * 1024.0);

        printf("[BENCH 3] 16-Way Agent ZcKvCache Fork (512-tok prompt, dim=512): "
               "CoW-fork+rel=%.2f us (%.0f ns) vs 16x-DeepCopy=%.1f us (%.1fx faster) | "
               "KV mem: CoW-fork=%.2f MiB (after +1 tok/branch=%.2f MiB) vs 16x-Deep=%.2f MiB (%.1fx less RAM)\n",
               ns_cow_16 / 1000.0, ns_cow_16, us_deep_16,
               (us_deep_16 * 1000.0) / ns_cow_16,
               cow_mb_fork, cow_mb_step, deep_mb, deep_mb / cow_mb_fork);

        for (uint32_t b = 0u; b < KV_BENCH_BRANCHES; ++b) {
            assert(zc_kv_release(&cow_pool, &cow_branches[b]) == ZC_AI_OK);
            assert(zc_kv_release(&deep_pool, &deep_branches[b]) == ZC_AI_OK);
        }
        assert(zc_kv_release(&cow_pool, &base_seq) == ZC_AI_OK);
    }

    /* ----------------------------------------------------------------------
     * BENCH 4: Full u4 Transformer Block Decode Throughput (512-tok KV-Cache)
     * ---------------------------------------------------------------------- */
    {
        for (uint32_t mode = 0u; mode < 2u; ++mode) {
            ZcAiTransformerBlock blk;
            init_transformer_block(&blk, mode);

            ZcKvPool pool;
            assert(zc_kv_pool_init(&pool, KV_COW_MAX_PAGES, TF_KV_DIM,
                                   g_kv_cow_backing, sizeof(g_kv_cow_backing)) == ZC_AI_OK);
            ZcKvSeq seq;
            zc_kv_seq_init(&seq);

            float x[TF_DIM], out[TF_DIM];
            uint64_t rng = 0xB34C400400000004ULL + mode;
            for (uint32_t i = 0u; i < TF_DIM; ++i) {
                x[i] = zc_test_rand_gauss(&rng, 0.5f);
            }

            /* Prefill 512 tokens into KV-cache */
            float k0[TF_KV_DIM], v0[TF_KV_DIM];
            for (uint32_t i = 0u; i < TF_KV_DIM; ++i) {
                k0[i] = zc_test_rand_gauss(&rng, 0.25f);
                v0[i] = zc_test_rand_gauss(&rng, 0.25f);
            }
            for (uint32_t t = 0u; t < 512u; ++t) {
                assert(zc_kv_append(&pool, &seq, k0, v0) == ZC_AI_OK);
            }

            /* Measure 64 decode steps (1T and 8T) */
            const uint32_t decode_steps = 64u;
            uint32_t last_tok = 0u;

            ZcKvSeq seq_1t;
            zc_kv_seq_init(&seq_1t);
            assert(zc_kv_fork(&pool, &seq, &seq_1t) == ZC_AI_OK);

            uint64_t t0 = zc_test_now_ns();
            for (uint32_t s = 0u; s < decode_steps; ++s) {
                assert(zc_ai_transformer_block_step(
                    &blk, &pool, &seq_1t, x, out,
                    g_tf_scratch, sizeof(g_tf_scratch) / sizeof(float), 1u, NULL
                ) == ZC_AI_OK);
                last_tok ^= zc_ai_argmax(out, TF_DIM);
                memcpy(x, out, sizeof(x));
            }
            uint64_t dt_1t = zc_test_now_ns() - t0;

            ZcKvSeq seq_8t;
            zc_kv_seq_init(&seq_8t);
            assert(zc_kv_fork(&pool, &seq, &seq_8t) == ZC_AI_OK);

            t0 = zc_test_now_ns();
            for (uint32_t s = 0u; s < decode_steps; ++s) {
                assert(zc_ai_transformer_block_step(
                    &blk, &pool, &seq_8t, x, out,
                    g_tf_scratch, sizeof(g_tf_scratch) / sizeof(float), 8u, NULL
                ) == ZC_AI_OK);
                last_tok ^= zc_ai_argmax(out, TF_DIM);
                memcpy(x, out, sizeof(x));
            }
            uint64_t dt_8t = zc_test_now_ns() - t0;
            (void)last_tok;

            double ms_1t = (double)dt_1t / (double)decode_steps / 1e6;
            double ms_8t = (double)dt_8t / (double)decode_steps / 1e6;
            double toks_1t = 1000.0 / ms_1t;
            double toks_8t = 1000.0 / ms_8t;

            printf("[BENCH 4%c] Full u4 Transformer Block (%s, dim=512, hidden=1024, KV=512+64): "
                   "1T=%.3f ms/tok (%.0f tok/s) | 8T=%.3f ms/tok (%.0f tok/s)\n",
                   mode == 0u ? 'a' : 'b',
                   mode == 0u ? "Dense-SwiGLU" : "MoE-Top2-of-8",
                   ms_1t, toks_1t, ms_8t, toks_8t);

            assert(zc_kv_release(&pool, &seq_1t) == ZC_AI_OK);
            assert(zc_kv_release(&pool, &seq_8t) == ZC_AI_OK);
            assert(zc_kv_release(&pool, &seq) == ZC_AI_OK);
        }
    }
}

int main(int argc, char **argv) {
    bool do_bench = false;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--bench") == 0) {
            do_bench = true;
        }
    }

    test_u4_packing_and_quantize();
    test_u4_gemv_parallel_determinism();
    test_moe_routing_and_ffn();
    test_kv_cow_fork_isolation_and_conservation();
    run_16way_fork_equivalence(0u, 64u);   /* Exact page-boundary prompt, Dense SwiGLU */
    run_16way_fork_equivalence(1u, 53u);   /* Partial tail-page prompt (triggers CoW!), MoE Top-2 */
    test_wave2_dge_delayed_eviction();
    test_wave2_pre_lm_head_and_roofline();

    if (do_bench) {
        run_benchmarks();
    }

    printf("ALL ZC AI Revolution #2 u4 Transformer, MoE & CoW KV-Cache C11 tests PASSED.\n");
    return 0;
}
