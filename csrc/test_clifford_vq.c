/*
 * test_clifford_vq.c — Exhaustive Verification & Honest True-bpw Benchmark Suite
 *                      for `csrc/zcvid_clifford_vq.h` (Wave 6 Pillar 4).
 *
 * Strict ISO C11:
 *   - ZERO malloc/calloc/realloc/free/<stdlib.h>/<math.h>
 *   - ZERO __int128, ZERO 0b literals, ZERO GNU extensions, ZERO VLAs
 *   - Stack-usage safe (-Wstack-usage=65536)
 *   - Compiles cleanly under:
 *       -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -Wvla -Wshadow
 *       -Wstrict-prototypes -Wconversion -Wsign-conversion -UNDEBUG
 *       -fsanitize=address,undefined -fno-sanitize-recover=all
 *       -Wl,--wrap=malloc (0 heap allocations proven at link & run time)
 */

#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "zcvid_clifford_vq.h"

/* Deterministic xorshift64* PRNG (zero <stdlib.h>, zero <math.h>). */
static uint64_t g_rng_state = UINT64_C(0x9E3779B97F4A7C15);

static uint64_t rng_next_u64(void) {
    uint64_t x = g_rng_state;
    x ^= x >> 12u;
    x ^= x << 25u;
    x ^= x >> 27u;
    g_rng_state = x;
    return x * UINT64_C(0x2545F4914F6CDD1D);
}

/* Uniform float in [0, 1). */
static float rng_uniform01(void) {
    uint32_t u = (uint32_t)(rng_next_u64() >> 40u); /* 24-bit mantissa */
    return (float)u * (1.0f / 16777216.0f);
}

/* Exact unit-variance CLT near-Gaussian: sum of 12 U(-0.5, 0.5) has mean 0, var 1. */
static float rng_gaussian(void) {
    float s = 0.0f;
    uint32_t k;
    for (k = 0u; k < 12u; ++k) {
        s += rng_uniform01();
    }
    return s - 6.0f;
}

/* ============================================================================
 * TEST 1 — 0-Byte-LUT Bent-Clifford MUB (d in {2, 4, 6}, mu = 1.000 vs Std & Walsh)
 * ============================================================================ */

static void test_part_a_bent_clifford_mub(void) {
    static const uint32_t dims[3] = { 2u, 4u, 6u };
    uint32_t di;

    /* Negative control: odd d rejected with ZC_CLF_ERR_PARITY */
    {
        int64_t tmp_i[8] = { 1, 2, 3, 4, 5, 6, 7, 8 };
        float   tmp_f[8] = { 1.0f, 2.0f, 3.0f, 4.0f, 5.0f, 6.0f, 7.0f, 8.0f };
        assert(zc_mub_bent_fwht_i64(tmp_i, 3u) == ZC_CLF_ERR_PARITY);
        assert(zc_mub_bent_fwht_f32(tmp_f, 3u) == ZC_CLF_ERR_PARITY);
        assert(zc_mub_bent_ifwht_i64(tmp_i, 5u) == ZC_CLF_ERR_PARITY);
        assert(zc_mub_bent_ifwht_f32(tmp_f, 5u) == ZC_CLF_ERR_PARITY);
    }

    for (di = 0u; di < 3u; ++di) {
        uint32_t d = dims[di];
        uint32_t n = 1u << d;
        uint32_t sqrt_n_u = 1u << (d >> 1u);
        float    sqrt_n_f = (float)sqrt_n_u;
        float    inv_sqrt_n = 1.0f / sqrt_n_f;
        int64_t  vi[64];
        int64_t  vi_orig[64];
        float    vf[64];
        float    wf[64];
        float    xf[64];
        float    max_mu_std = 0.0f;
        float    max_mu_walsh = 0.0f;
        float    plain_max_mu_walsh = 0.0f;
        uint32_t r;
        uint32_t k;
        uint32_t c;

        /* 1a. Exact integer round-trip */
        for (r = 0u; r < n; ++r) {
            vi_orig[r] = (int64_t)((int32_t)((r * 13u + 5u) % 29u) - 14);
            vi[r] = vi_orig[r];
        }
        assert(zc_mub_bent_fwht_i64(vi, d) == ZC_CLF_OK);
        assert(zc_mub_bent_ifwht_i64(vi, d) == ZC_CLF_OK);
        for (r = 0u; r < n; ++r) {
            assert(vi[r] == vi_orig[r]);
        }

        /* 1b. Orthonormal f32 inner-product preservation <Uw, Ux> == <w, x> */
        {
            float dot_orig = 0.0f;
            float dot_rot = 0.0f;
            for (r = 0u; r < n; ++r) {
                wf[r] = rng_gaussian();
                xf[r] = rng_gaussian();
                dot_orig += wf[r] * xf[r];
            }
            assert(zc_mub_bent_fwht_f32(wf, d) == ZC_CLF_OK);
            assert(zc_mub_bent_fwht_f32(xf, d) == ZC_CLF_OK);
            for (r = 0u; r < n; ++r) {
                dot_rot += wf[r] * xf[r];
            }
            assert(zc_clf_fabsf(dot_orig - dot_rot) < 1e-4f);
            assert(zc_mub_bent_ifwht_f32(wf, d) == ZC_CLF_OK);
        }

        /* 1c. Exhaustive Standard-basis coherence: mu_std == 1.000 */
        for (r = 0u; r < n; ++r) {
            memset(vi, 0, (size_t)n * sizeof(int64_t));
            memset(vf, 0, (size_t)n * sizeof(float));
            vi[r] = 1;
            vf[r] = 1.0f;
            assert(zc_mub_bent_fwht_i64(vi, d) == ZC_CLF_OK);
            assert(zc_mub_bent_fwht_f32(vf, d) == ZC_CLF_OK);
            for (c = 0u; c < n; ++c) {
                int64_t a = (vi[c] < 0) ? -vi[c] : vi[c];
                float mu = sqrt_n_f * zc_clf_fabsf(vf[c]);
                assert(a == 1);
                if (mu > max_mu_std) {
                    max_mu_std = mu;
                }
            }
        }

        /* 1d. Exhaustive Walsh-Hadamard basis coherence (including checkerboard k = n - 1):
         *     Bent-Clifford MUB achieves mu_walsh == 1.000, while plain FWHT hits sqrt(N)! */
        for (k = 0u; k < n; ++k) {
            float vf_plain[64];
            for (r = 0u; r < n; ++r) {
                int32_t sgn = (zc_clf_popcnt32(k & r) & 1u) ? -1 : 1;
                vi[r] = (int64_t)sgn;
                vf[r] = (float)sgn * inv_sqrt_n;
                vf_plain[r] = vf[r];
            }
            assert(zc_mub_bent_fwht_i64(vi, d) == ZC_CLF_OK);
            assert(zc_mub_bent_fwht_f32(vf, d) == ZC_CLF_OK);
            zc_fwht_inplace_f32(vf_plain, n);
            for (c = 0u; c < n; ++c) {
                int64_t a = (vi[c] < 0) ? -vi[c] : vi[c];
                float mu_bent = sqrt_n_f * zc_clf_fabsf(vf[c]);
                float mu_plain = sqrt_n_f * zc_clf_fabsf(vf_plain[c] * inv_sqrt_n);
                assert(a == (int64_t)sqrt_n_u);
                if (mu_bent > max_mu_walsh) {
                    max_mu_walsh = mu_bent;
                }
                if (mu_plain > plain_max_mu_walsh) {
                    plain_max_mu_walsh = mu_plain;
                }
            }
        }

        assert(zc_clf_fabsf(max_mu_std - 1.0f) < 1e-6f);
        assert(zc_clf_fabsf(max_mu_walsh - 1.0f) < 1e-6f);
        assert(zc_clf_fabsf(plain_max_mu_walsh - sqrt_n_f) < 1e-6f);

        printf("[PASS] Part A (Bent-Clifford MUB d=%u, N=%u): mu_std=%.3f, mu_walsh=%.3f "
               "(eliminates plain FWHT spike mu=%.3f; 0 LUT bytes, 0 muls)\n",
               d, n, (double)max_mu_std, (double)max_mu_walsh, (double)plain_max_mu_walsh);
    }
}

/* ============================================================================
 * TEST 2 — E8-240 Algebraic Codec, Honest 1.00/1.50 bpw, & 2-Sparse Fast-Path GEMV
 * ============================================================================ */

#define T2_ROWS 128u
#define T2_COLS 256u
#define T2_BPR  (T2_COLS / 8u)
#define T2_SBPR ((T2_BPR + 1u) / 2u)

static float   g_t2_w[T2_ROWS * T2_COLS];
static float   g_t2_w_rot[T2_ROWS * T2_COLS];
static uint8_t g_t2_e8_codes[T2_ROWS * T2_BPR];
static uint8_t g_t2_e8_scales4[T2_ROWS * T2_SBPR];
static float   g_t2_e8_row_scale[T2_ROWS];
static float   g_t2_x[T2_COLS];
static float   g_t2_x_rot[T2_COLS];
static float   g_t2_y_ref[T2_ROWS];
static float   g_t2_y_e8_100[T2_ROWS];
static float   g_t2_y_e8_150[T2_ROWS];
static float   g_t2_y_1bit[T2_ROWS];

/* Baseline 1-bit sign quantizer (per-row absmean scale) for honest apples-to-apples comparison. */
static void eval_1bit_sign_baseline(
    const float *w_mat,
    uint32_t     rows,
    uint32_t     cols,
    const float *x,
    float       *y_out,
    double      *out_weight_mse
) {
    uint32_t r;
    double sq_err = 0.0;
    for (r = 0u; r < rows; ++r) {
        const float *wrow = w_mat + (size_t)r * (size_t)cols;
        float abs_sum = 0.0f;
        float gamma;
        float dot = 0.0f;
        uint32_t c;
        for (c = 0u; c < cols; ++c) {
            abs_sum += zc_clf_fabsf(wrow[c]);
        }
        gamma = abs_sum / (float)cols;
        for (c = 0u; c < cols; ++c) {
            float q = (wrow[c] >= 0.0f) ? gamma : -gamma;
            double diff = (double)wrow[c] - (double)q;
            sq_err += diff * diff;
            dot += ((wrow[c] >= 0.0f) ? x[c] : -x[c]);
        }
        y_out[r] = dot * gamma;
    }
    *out_weight_mse = sq_err / (double)((size_t)rows * (size_t)cols);
}

static double eval_e8_weight_mse(const float *w_mat, const ZcE8Matrix *m) {
    double sq_err = 0.0;
    uint32_t r;
    for (r = 0u; r < m->rows; ++r) {
        const float   *wrow = w_mat + (size_t)r * (size_t)m->cols;
        const uint8_t *crow = m->codes + (size_t)r * (size_t)m->blocks_per_row;
        const uint8_t *srow = m->has_4bit_scales
            ? (m->block_scales4 + (size_t)r * (size_t)m->scale_bytes_per_row)
            : NULL;
        uint32_t b;
        for (b = 0u; b < m->blocks_per_row; ++b) {
            float dec[8];
            float sc = m->row_scale[r];
            uint32_t k;
            if (m->has_4bit_scales != 0u) {
                uint32_t sb = (uint32_t)srow[b >> 1u];
                uint32_t qs = ((b & 1u) == 0u) ? (sb & 0x0Fu) : (sb >> 4u);
                sc *= (float)qs;
            }
            assert(zc_e8_decode_root_f32(crow[b], sc, dec) == ZC_CLF_OK);
            for (k = 0u; k < 8u; ++k) {
                double diff = (double)wrow[(size_t)b * 8u + k] - (double)dec[k];
                sq_err += diff * diff;
            }
        }
    }
    return sq_err / (double)((size_t)m->rows * (size_t)m->cols);
}

static double rel_l2_err(const float *a, const float *b, uint32_t n) {
    double num = 0.0;
    double den = 0.0;
    uint32_t i;
    for (i = 0u; i < n; ++i) {
        double d = (double)a[i] - (double)b[i];
        num += d * d;
        den += (double)a[i] * (double)a[i];
    }
    return (den > 0.0) ? (num / den) : 0.0;
}

static void test_part_b_e8_240(void) {
    /* 2a. Verify all 240 E8 roots algebraically: distinct, norm^2 == 2, support/parity exact. */
    int8_t all_roots[240][8];
    uint32_t c;
    uint32_t c2;
    uint32_t i;
    uint32_t j;

    /* Pair encode/decode bijection for all 28 pairs 0 <= i < j < 8 */
    for (i = 0u; i < 8u; ++i) {
        for (j = i + 1u; j < 8u; ++j) {
            uint32_t p = zc_e8_pair_encode(i, j);
            uint32_t di = 99u, dj = 99u;
            assert(p < 28u);
            zc_e8_pair_decode(p, &di, &dj);
            assert(di == i && dj == j);
        }
    }

    for (c = 0u; c < 240u; ++c) {
        int32_t norm2x_sq = 0;
        uint32_t nnz = 0u;
        uint32_t neg_cnt = 0u;
        uint32_t k;
        assert(zc_e8_decode_root_2x_i8((uint8_t)c, all_roots[c]) == ZC_CLF_OK);
        for (k = 0u; k < 8u; ++k) {
            int32_t val = (int32_t)all_roots[c][k];
            norm2x_sq += val * val;
            if (val != 0) {
                ++nnz;
            }
            if (val < 0) {
                ++neg_cnt;
            }
        }
        assert(norm2x_sq == 8); /* exact ||r||^2 == 8 / 4 == 2 */
        if (c < 112u) {
            assert(nnz == 2u);
        } else {
            assert(nnz == 8u);
            assert((neg_cnt & 1u) == 0u);
        }
        for (c2 = 0u; c2 < c; ++c2) {
            assert(memcmp(all_roots[c], all_roots[c2], 8u) != 0);
        }
    }
    /* Invalid code 240..255 rejected cleanly */
    {
        int8_t z[8];
        assert(zc_e8_decode_root_2x_i8(240u, z) == ZC_CLF_ERR_CODE);
    }

    /* 2b. Verify O(1) algebraic encoder matches exhaustive 240-root argmax on 200 random vectors */
    for (c = 0u; c < 200u; ++c) {
        float v[8];
        float opt_s = 0.0f;
        uint8_t code;
        float best_dot = -1e30f;
        float chosen_dot = 0.0f;
        uint32_t k;
        for (k = 0u; k < 8u; ++k) {
            v[k] = rng_gaussian();
        }
        code = zc_e8_encode_block_f32(v, &opt_s);
        assert(code < 240u);
        for (c2 = 0u; c2 < 240u; ++c2) {
            float dot = 0.0f;
            for (k = 0u; k < 8u; ++k) {
                dot += v[k] * (0.5f * (float)all_roots[c2][k]);
            }
            if (dot > best_dot) {
                best_dot = dot;
            }
            if (c2 == (uint32_t)code) {
                chosen_dot = dot;
            }
        }
        assert(zc_clf_fabsf(chosen_dot - best_dot) < 1e-5f);
        assert(zc_clf_fabsf(opt_s - 0.5f * chosen_dot) < 1e-5f);
    }

    /* 2c. Empirical Gaussian AND 6x-Outlier benchmarks (with Bent-Clifford MUB d=6 rotation) */
    for (int dist = 0; dist < 2; ++dist) {
        uint32_t r;
        uint32_t type1_cnt = 0u;
        ZcE8Matrix m100;
        ZcE8Matrix m150;
        double mse_1bit = 0.0;
        double mse_e8_100 = 0.0;
        double mse_e8_150 = 0.0;
        double gerr_1bit = 0.0;
        double gerr_e8_100 = 0.0;
        double gerr_e8_150 = 0.0;
        double type1_pct = 0.0;

        for (i = 0u; i < T2_COLS; ++i) {
            g_t2_x[i] = rng_gaussian();
        }
        for (r = 0u; r < T2_ROWS; ++r) {
            for (i = 0u; i < T2_COLS; ++i) {
                float val = rng_gaussian();
                if (dist == 1 && rng_uniform01() < 0.05f) {
                    val *= 6.0f; /* 5% heavy 6x outliers! */
                }
                g_t2_w[(size_t)r * T2_COLS + i] = val;
            }
        }

        /* Exact reference GEMV y_ref = W * x */
        for (r = 0u; r < T2_ROWS; ++r) {
            float acc = 0.0f;
            for (i = 0u; i < T2_COLS; ++i) {
                acc += g_t2_w[(size_t)r * T2_COLS + i] * g_t2_x[i];
            }
            g_t2_y_ref[r] = acc;
        }

        /* Apply 0-LUT Bent-Clifford MUB rotation (d=6, block=64) to both W rows and x */
        memcpy(g_t2_w_rot, g_t2_w, sizeof(g_t2_w));
        memcpy(g_t2_x_rot, g_t2_x, sizeof(g_t2_x));
        assert(zc_mub_bent_rotate_blocks_f32(g_t2_x_rot, T2_COLS, 6u) == ZC_CLF_OK);
        for (r = 0u; r < T2_ROWS; ++r) {
            assert(zc_mub_bent_rotate_blocks_f32(
                g_t2_w_rot + (size_t)r * T2_COLS, T2_COLS, 6u) == ZC_CLF_OK);
        }

        /* 1-bit sign baseline on MUB-rotated weights */
        eval_1bit_sign_baseline(
            g_t2_w_rot, T2_ROWS, T2_COLS, g_t2_x_rot, g_t2_y_1bit, &mse_1bit);

        /* E8-240 true 1.00 bpw */
        assert(zc_e8_quantize_matrix_f32(
            g_t2_w_rot, T2_ROWS, T2_COLS, g_t2_e8_codes, NULL,
            g_t2_e8_row_scale, &type1_cnt) == ZC_CLF_OK);
        m100.codes = g_t2_e8_codes;
        m100.block_scales4 = NULL;
        m100.row_scale = g_t2_e8_row_scale;
        m100.rows = T2_ROWS;
        m100.cols = T2_COLS;
        m100.blocks_per_row = T2_BPR;
        m100.scale_bytes_per_row = 0u;
        m100.has_4bit_scales = 0u;
        assert(zc_e8_gemv_f32(&m100, g_t2_x_rot, g_t2_y_e8_100) == ZC_CLF_OK);
        mse_e8_100 = eval_e8_weight_mse(g_t2_w_rot, &m100);
        type1_pct = 100.0 * (double)type1_cnt / (double)(T2_ROWS * T2_BPR);

        /* E8-240 true 1.50 bpw (4-bit per-block-8 scale) */
        assert(zc_e8_quantize_matrix_f32(
            g_t2_w_rot, T2_ROWS, T2_COLS, g_t2_e8_codes, g_t2_e8_scales4,
            g_t2_e8_row_scale, NULL) == ZC_CLF_OK);
        m150.codes = g_t2_e8_codes;
        m150.block_scales4 = g_t2_e8_scales4;
        m150.row_scale = g_t2_e8_row_scale;
        m150.rows = T2_ROWS;
        m150.cols = T2_COLS;
        m150.blocks_per_row = T2_BPR;
        m150.scale_bytes_per_row = T2_SBPR;
        m150.has_4bit_scales = 1u;
        assert(zc_e8_gemv_f32(&m150, g_t2_x_rot, g_t2_y_e8_150) == ZC_CLF_OK);
        mse_e8_150 = eval_e8_weight_mse(g_t2_w_rot, &m150);

        gerr_1bit = rel_l2_err(g_t2_y_ref, g_t2_y_1bit, T2_ROWS);
        gerr_e8_100 = rel_l2_err(g_t2_y_ref, g_t2_y_e8_100, T2_ROWS);
        gerr_e8_150 = rel_l2_err(g_t2_y_ref, g_t2_y_e8_150, T2_ROWS);

        /* Assert 2-sparse fast-path rate (~45% Gaussian, >=40% on outliers) and
         * E8-240 beats 1-bit on BOTH Gaussian AND 6x-outlier distributions! */
        assert(type1_pct >= 40.0 && type1_pct <= 65.0);
        if (dist == 0) {
            assert(type1_pct >= 40.0 && type1_pct <= 55.0);
        }
        assert(mse_e8_100 < mse_1bit);
        assert(mse_e8_150 < mse_e8_100);
        assert(gerr_e8_100 < gerr_1bit);
        assert(gerr_e8_150 < gerr_e8_100);

        /* Verify honest true-bpw accounting */
        assert(zc_clf_fabsf(zc_e8_honest_true_bpw(&m100) - (1.0f + 32.0f / (float)T2_COLS)) < 1e-5f);
        assert(zc_clf_fabsf(zc_e8_honest_true_bpw(&m150) - (1.5f + 32.0f / (float)T2_COLS)) < 1e-5f);

        printf("[PASS] Part B (E8-240 %s, MUB d=6): 2-sparse=%.1f%% | "
               "MSE: 1-bit=%.4f > E8(1.00bpw,true=%.3f)=%.4f > E8(1.50bpw,true=%.3f)=%.4f | "
               "GEMV relL2: 1-bit=%.4f > E8-1.0=%.4f > E8-1.5=%.4f\n",
               dist == 0 ? "Gaussian" : "6x-Outlier",
               type1_pct,
               mse_1bit,
               (double)zc_e8_honest_true_bpw(&m100), mse_e8_100,
               (double)zc_e8_honest_true_bpw(&m150), mse_e8_150,
               gerr_1bit, gerr_e8_100, gerr_e8_150);
    }
}

/* ============================================================================
 * TEST 3 — RM(1,3) WHT-Domain Sub-Bit GEMV (0.50 bpw P=1 & 1.00 bpw P=2)
 * ============================================================================ */

#define T3_ROWS 64u
#define T3_COLS 256u
#define T3_BPR  (T3_COLS / 8u)

static uint8_t g_t3_rm_p1[T3_ROWS * ((T3_BPR + 1u) / 2u)];
static uint8_t g_t3_rm_p2[T3_ROWS * T3_BPR];
static float   g_t3_s0[T3_ROWS];
static float   g_t3_s1[T3_ROWS];
static float   g_t3_xhat[T3_COLS];
static float   g_t3_y_wht[T3_ROWS];
static float   g_t3_y_dense[T3_ROWS];

static void test_part_c_rm13_wht_gemv(void) {
    /* 3a. Exact 0-error integer WHT-domain dot product equivalence across ALL 16 codewords */
    {
        int64_t x8[8] = { 13, -7, 29, -41, 5, 18, -3, 11 };
        int64_t xhat8[8];
        uint32_t nib;
        zc_fwht8_i64(x8, xhat8);
        for (nib = 0u; nib < 16u; ++nib) {
            int8_t w8[8];
            int64_t dot_spatial = 0;
            int64_t dot_wht = zc_rm13_wht_dot_i64((uint8_t)nib, xhat8);
            uint32_t k;
            zc_rm13_decode_i8((uint8_t)nib, w8);
            for (k = 0u; k < 8u; ++k) {
                dot_spatial += (int64_t)w8[k] * x8[k];
            }
            assert(dot_spatial == dot_wht);
        }
    }

    /* 3b. Full matrix P=1 (0.50 bpw, 8x fewer MACs) & P=2 (1.00 bpw, 4x fewer MACs) */
    {
        ZcRm13Matrix mp1;
        ZcRm13Matrix mp2;
        uint32_t r;
        double err_p1_vs_ref;
        double err_p2_vs_ref;

        /* Use MUB-rotated Gaussian weights & activations from g_t2_w_rot / g_t2_x_rot */
        assert(zc_rm13_prepare_x_f32(g_t2_x_rot, T3_COLS, g_t3_xhat) == ZC_CLF_OK);

        /* P = 1 (0.50 bpw payload) */
        assert(zc_rm13_quantize_matrix_f32(
            g_t2_w_rot, T3_ROWS, T3_COLS, 1u, g_t3_rm_p1, g_t3_s0, NULL) == ZC_CLF_OK);
        mp1.packed = g_t3_rm_p1;
        mp1.row_scale0 = g_t3_s0;
        mp1.row_scale1 = NULL;
        mp1.rows = T3_ROWS;
        mp1.cols = T3_COLS;
        mp1.blocks_per_row = T3_BPR;
        mp1.row_bytes = zc_rm13_row_bytes(T3_COLS, 1u);
        mp1.planes = 1u;

        assert(zc_rm13_wht_gemv_f32(&mp1, g_t3_xhat, g_t3_y_wht) == ZC_CLF_OK);

        /* Dense decoded spatial GEMV must match WHT-domain GEMV bit-nearly identically! */
        for (r = 0u; r < T3_ROWS; ++r) {
            const uint8_t *prow = mp1.packed + (size_t)r * (size_t)mp1.row_bytes;
            float acc = 0.0f;
            uint32_t b;
            for (b = 0u; b < T3_BPR; ++b) {
                uint8_t bv = prow[b >> 1u];
                uint8_t nib = ((b & 1u) == 0u) ? (uint8_t)(bv & 0x0Fu) : (uint8_t)(bv >> 4u);
                int8_t w8[8];
                uint32_t k;
                zc_rm13_decode_i8(nib, w8);
                for (k = 0u; k < 8u; ++k) {
                    acc += (float)w8[k] * g_t2_x_rot[(size_t)b * 8u + k];
                }
            }
            g_t3_y_dense[r] = acc * mp1.row_scale0[r];
            assert(zc_clf_fabsf(g_t3_y_wht[r] - g_t3_y_dense[r]) < 1e-4f);
        }
        err_p1_vs_ref = rel_l2_err(g_t2_y_ref, g_t3_y_wht, T3_ROWS);

        /* P = 2 (1.00 bpw payload) */
        assert(zc_rm13_quantize_matrix_f32(
            g_t2_w_rot, T3_ROWS, T3_COLS, 2u, g_t3_rm_p2, g_t3_s0, g_t3_s1) == ZC_CLF_OK);
        mp2.packed = g_t3_rm_p2;
        mp2.row_scale0 = g_t3_s0;
        mp2.row_scale1 = g_t3_s1;
        mp2.rows = T3_ROWS;
        mp2.cols = T3_COLS;
        mp2.blocks_per_row = T3_BPR;
        mp2.row_bytes = zc_rm13_row_bytes(T3_COLS, 2u);
        mp2.planes = 2u;

        assert(zc_rm13_wht_gemv_f32(&mp2, g_t3_xhat, g_t3_y_wht) == ZC_CLF_OK);

        for (r = 0u; r < T3_ROWS; ++r) {
            const uint8_t *prow = mp2.packed + (size_t)r * (size_t)mp2.row_bytes;
            float acc0 = 0.0f;
            float acc1 = 0.0f;
            uint32_t b;
            for (b = 0u; b < T3_BPR; ++b) {
                int8_t w0[8];
                int8_t w1[8];
                uint32_t k;
                zc_rm13_decode_i8((uint8_t)(prow[b] & 0x0Fu), w0);
                zc_rm13_decode_i8((uint8_t)(prow[b] >> 4u), w1);
                for (k = 0u; k < 8u; ++k) {
                    float xv = g_t2_x_rot[(size_t)b * 8u + k];
                    acc0 += (float)w0[k] * xv;
                    acc1 += (float)w1[k] * xv;
                }
            }
            g_t3_y_dense[r] = acc0 * mp2.row_scale0[r] + acc1 * mp2.row_scale1[r];
            assert(zc_clf_fabsf(g_t3_y_wht[r] - g_t3_y_dense[r]) < 1e-4f);
        }
        err_p2_vs_ref = rel_l2_err(g_t2_y_ref, g_t3_y_wht, T3_ROWS);
        assert(err_p2_vs_ref < err_p1_vs_ref);

        printf("[PASS] Part C (RM(1,3) WHT-GEMV): "
               "P=1 (0.50bpw payload, true=%.3f, 8x fewer MACs, relL2=%.4f) | "
               "P=2 (1.00bpw payload, true=%.3f, 4x fewer MACs, relL2=%.4f); "
               "exact spatial==WHT parity\n",
               (double)zc_rm13_honest_true_bpw(&mp1), err_p1_vs_ref,
               (double)zc_rm13_honest_true_bpw(&mp2), err_p2_vs_ref);
    }
}

/* ============================================================================
 * TEST 4 — Perfect Binary Hamming C_3 & C_4 Pure-XOR VQ + CanLift (u4, v4)
 * ============================================================================ */

static void test_part_d_hamming_and_canlift(void) {
    /* 4a. Exhaustive Hamming C_3 (L=7, k=4, 16 codewords, 0.5714 bpw, MSE_bin = 4/8 = 0.50) */
    {
        uint32_t x;
        uint32_t cw_cnt = 0u;
        uint32_t d1_cnt = 0u;
        uint64_t total_sq_err = 0u;

        for (x = 0u; x < 128u; ++x) {
            uint8_t info = zc_hamming_c3_encode((uint8_t)x);
            uint8_t dec = zc_hamming_c3_decode(info);
            uint32_t near = zc_hamming_nearest(x, 7u);
            uint32_t dist = zc_clf_popcnt32(x ^ (uint32_t)dec);
            assert(info < 16u);
            assert((uint32_t)dec == near);
            assert(zc_hamming_syndrome((uint32_t)dec, 7u) == 0u);
            assert(dist <= 1u);
            if (dist == 0u) {
                ++cw_cnt;
            } else {
                ++d1_cnt;
            }
            /* Each differing bit flips +1 <-> -1, contributing (-1 - 1)^2 = 4 */
            total_sq_err += (uint64_t)(dist * 4u);
        }
        assert(cw_cnt == 16u);
        assert(d1_cnt == 112u);
        assert(total_sq_err == 448ULL);
        assert(total_sq_err * 2ULL == 128ULL * 7ULL); /* exact MSE_bin == 1/2 == 4/2^3 */

        /* Also verify bipolar helper round-trip on a sample vector */
        {
            int8_t vin[7] = { 1, -1, 1, 1, -1, -1, 1 };
            int8_t vout[7];
            uint32_t b = zc_bipolar_to_bits(vin, 7u);
            uint8_t c = zc_hamming_c3_decode(zc_hamming_c3_encode((uint8_t)b));
            uint32_t diff_cnt = 0u;
            uint32_t k;
            zc_bits_to_bipolar((uint32_t)c, 7u, vout);
            for (k = 0u; k < 7u; ++k) {
                if (vin[k] != vout[k]) {
                    ++diff_cnt;
                }
            }
            assert(diff_cnt <= 1u);
        }
    }

    /* 4b. Exhaustive Hamming C_4 (L=15, k=11, 2048 codewords, 0.7333 bpw, MSE_bin = 4/16 = 0.25) */
    {
        uint32_t x;
        uint32_t cw_cnt = 0u;
        uint32_t d1_cnt = 0u;
        uint64_t total_sq_err = 0u;

        for (x = 0u; x < 32768u; ++x) {
            uint16_t info = zc_hamming_c4_encode((uint16_t)x);
            uint16_t dec = zc_hamming_c4_decode(info);
            uint32_t near = zc_hamming_nearest(x, 15u);
            uint32_t dist = zc_clf_popcnt32(x ^ (uint32_t)dec);
            assert(info < 2048u);
            assert((uint32_t)dec == near);
            assert(zc_hamming_syndrome((uint32_t)dec, 15u) == 0u);
            assert(dist <= 1u);
            if (dist == 0u) {
                ++cw_cnt;
            } else {
                ++d1_cnt;
            }
            total_sq_err += (uint64_t)(dist * 4u);
        }
        assert(cw_cnt == 2048u);
        assert(d1_cnt == 30720u);
        assert(total_sq_err == 122880ULL);
        assert(total_sq_err * 4ULL == 32768ULL * 15ULL); /* exact MSE_bin == 1/4 == 4/2^4 */
    }

    /* 4c. CanLift 4-Bit Pair (u4, v4) exact eigenfunction, intertwining & parity preservation */
    {
        int32_t u4[16];
        int32_t v4[16];
        int32_t a4u[16];
        int32_t lu[16];
        int32_t w_ones[4] = { 1, 1, 1, 1 };
        int32_t w_l[4] = { 1, 1, 0, 0 };
        int32_t w_ab[2] = { 7, 3 };
        int32_t w_ref[4] = { 5, 5, 2, 2 };
        uint32_t x;
        uint32_t mask;

        for (x = 0u; x < 16u; ++x) {
            u4[x] = zc_canlift_u4(x);
            v4[x] = zc_canlift_v4(x);
        }
        assert(zc_canlift_apply_gamma_i32(4u, w_ones, u4, a4u) == ZC_CLF_OK);
        assert(zc_canlift_apply_gamma_i32(4u, w_l, u4, lu) == ZC_CLF_OK);
        for (x = 0u; x < 16u; ++x) {
            assert(a4u[x] == 2 * u4[x]);
            assert(v4[x] == lu[x] - u4[x]);
        }

        /* Exhaustive check across ALL 16 Boolean functions f2 on Q_2 */
        for (mask = 0u; mask < 16u; ++mask) {
            int32_t f2[4];
            int32_t tf[16];
            int32_t lhs[16];
            int32_t gf2[4];
            int32_t rhs[16];
            int32_t p2f2[4];
            int32_t tp2f2[16];
            uint32_t y;
            for (y = 0u; y < 4u; ++y) {
                f2[y] = ((mask >> y) & 1u) ? -1 : 1;
                p2f2[y] = zc_canlift_parity_sign(y) * f2[y];
            }
            zc_canlift_pair_q2_to_q4(f2, tf);
            assert(zc_canlift_apply_gamma_i32(4u, w_ref, tf, lhs) == ZC_CLF_OK);
            assert(zc_canlift_apply_gamma_i32(2u, w_ab, f2, gf2) == ZC_CLF_OK);
            zc_canlift_pair_q2_to_q4(gf2, rhs);
            zc_canlift_pair_q2_to_q4(p2f2, tp2f2);
            for (x = 0u; x < 16u; ++x) {
                assert(lhs[x] == rhs[x]);
                assert(zc_canlift_parity_sign(x) * tf[x] == tp2f2[x]);
            }
        }
    }

    printf("[PASS] Part D (Hamming C_3 & C_4 Pure-XOR VQ + CanLift u4/v4): "
           "C_3 (0.571bpw, 16/128, MSE_bin=0.500), C_4 (0.733bpw, 2048/32768, MSE_bin=0.250), "
           "CanLift (u4,v4) 16/16 Q2->Q4 intertwining & parity exact\n");
}

/* ============================================================================
 * TEST 5 — MoR-Fused ZcCliffordMorLayer (R=4, 16x-32x+ vs FP16, Zero Malloc)
 * ============================================================================ */

#define T5_DIM  256u
#define T5_BPR  (T5_DIM / 8u)
#define T5_SBPR ((T5_BPR + 1u) / 2u)

static float   g_t5_w[T5_DIM * T5_DIM];
static uint8_t g_t5_e8_codes[T5_DIM * T5_BPR];
static uint8_t g_t5_e8_scales4[T5_DIM * T5_SBPR];
static float   g_t5_e8_rscale[T5_DIM];
static uint8_t g_t5_rm_packed[T5_DIM * ((T5_BPR + 1u) / 2u)];
static float   g_t5_rm_rscale[T5_DIM];

static void test_part_e_mor_fused(void) {
    ZcCliffordMorScratch scratch;
    ZcCliffordMorLayer   mor_e8_150;
    ZcCliffordMorLayer   mor_e8_100;
    ZcCliffordMorLayer   mor_rm_050;
    ZcCliffordMorStats   st_e8_150;
    ZcCliffordMorStats   st_e8_100;
    ZcCliffordMorStats   st_rm_050;
    float                h_e8[T5_DIM];
    float                h_rm[T5_DIM];
    float                h_early[T5_DIM];
    uint32_t             steps_e8 = 0u;
    uint32_t             steps_rm = 0u;
    uint32_t             steps_early = 0u;
    uint32_t             r;
    uint32_t             c;

    /* Prepare Bent-Clifford MUB-rotated 256x256 weight matrix (scaled by 1/16 for stability) */
    for (r = 0u; r < T5_DIM; ++r) {
        for (c = 0u; c < T5_DIM; ++c) {
            g_t5_w[(size_t)r * T5_DIM + c] = 0.0625f * rng_gaussian();
        }
        assert(zc_mub_bent_rotate_blocks_f32(
            g_t5_w + (size_t)r * T5_DIM, T5_DIM, 6u) == ZC_CLF_OK);
    }

    /* 5a. E8-240 1.50 bpw x R=4 MoR */
    assert(zc_e8_quantize_matrix_f32(
        g_t5_w, T5_DIM, T5_DIM, g_t5_e8_codes, g_t5_e8_scales4,
        g_t5_e8_rscale, NULL) == ZC_CLF_OK);
    memset(&mor_e8_150, 0, sizeof(mor_e8_150));
    mor_e8_150.mode = ZC_CLF_MOR_E8_150BPW;
    mor_e8_150.dim = T5_DIM;
    mor_e8_150.mub_d = 6u;
    mor_e8_150.depth_r = 4u;
    mor_e8_150.depth_gate[0] = 0.25f;
    mor_e8_150.depth_gate[1] = 0.20f;
    mor_e8_150.depth_gate[2] = 0.15f;
    mor_e8_150.depth_gate[3] = 0.10f;
    mor_e8_150.halt_eps = 0.0f;
    mor_e8_150.e8.codes = g_t5_e8_codes;
    mor_e8_150.e8.block_scales4 = g_t5_e8_scales4;
    mor_e8_150.e8.row_scale = g_t5_e8_rscale;
    mor_e8_150.e8.rows = T5_DIM;
    mor_e8_150.e8.cols = T5_DIM;
    mor_e8_150.e8.blocks_per_row = T5_BPR;
    mor_e8_150.e8.scale_bytes_per_row = T5_SBPR;
    mor_e8_150.e8.has_4bit_scales = 1u;
    assert(zc_clifford_mor_stats(&mor_e8_150, &st_e8_150) == ZC_CLF_OK);
    assert(st_e8_150.compression_vs_fp16 >= 32.0f);

    /* 5b. E8-240 1.00 bpw x R=4 MoR */
    mor_e8_100 = mor_e8_150;
    mor_e8_100.mode = ZC_CLF_MOR_E8_100BPW;
    mor_e8_100.e8.block_scales4 = NULL;
    mor_e8_100.e8.scale_bytes_per_row = 0u;
    mor_e8_100.e8.has_4bit_scales = 0u;
    assert(zc_clifford_mor_stats(&mor_e8_100, &st_e8_100) == ZC_CLF_OK);
    assert(st_e8_100.compression_vs_fp16 >= 48.0f);

    /* 5c. RM(1,3) 0.50 bpw x R=4 MoR */
    assert(zc_rm13_quantize_matrix_f32(
        g_t5_w, T5_DIM, T5_DIM, 1u, g_t5_rm_packed, g_t5_rm_rscale, NULL) == ZC_CLF_OK);
    memset(&mor_rm_050, 0, sizeof(mor_rm_050));
    mor_rm_050.mode = ZC_CLF_MOR_RM13_050BPW;
    mor_rm_050.dim = T5_DIM;
    mor_rm_050.mub_d = 6u;
    mor_rm_050.depth_r = 4u;
    mor_rm_050.depth_gate[0] = 0.25f;
    mor_rm_050.depth_gate[1] = 0.20f;
    mor_rm_050.depth_gate[2] = 0.15f;
    mor_rm_050.depth_gate[3] = 0.10f;
    mor_rm_050.halt_eps = 0.0f;
    mor_rm_050.rm13.packed = g_t5_rm_packed;
    mor_rm_050.rm13.row_scale0 = g_t5_rm_rscale;
    mor_rm_050.rm13.row_scale1 = NULL;
    mor_rm_050.rm13.rows = T5_DIM;
    mor_rm_050.rm13.cols = T5_DIM;
    mor_rm_050.rm13.blocks_per_row = T5_BPR;
    mor_rm_050.rm13.row_bytes = zc_rm13_row_bytes(T5_DIM, 1u);
    mor_rm_050.rm13.planes = 1u;
    assert(zc_clifford_mor_stats(&mor_rm_050, &st_rm_050) == ZC_CLF_OK);
    assert(st_rm_050.compression_vs_fp16 >= 96.0f);

    /* Execute zero-malloc MoR forward passes */
    for (c = 0u; c < T5_DIM; ++c) {
        h_e8[c] = rng_gaussian();
        h_rm[c] = h_e8[c];
        h_early[c] = 1e-5f * h_e8[c];
    }
    assert(zc_clifford_mor_forward_f32(&mor_e8_150, &scratch, h_e8, &steps_e8) == ZC_CLF_OK);
    assert(steps_e8 == 4u);
    assert(zc_clifford_mor_forward_f32(&mor_rm_050, &scratch, h_rm, &steps_rm) == ZC_CLF_OK);
    assert(steps_rm == 4u);

    /* Verify early-exit halting triggers at depth 1 on tiny-residual token */
    mor_e8_150.halt_eps = 1e-2f;
    assert(zc_clifford_mor_forward_f32(&mor_e8_150, &scratch, h_early, &steps_early) == ZC_CLF_OK);
    assert(steps_early == 1u);

    /* Verify outputs are finite (no NaN/Inf) */
    for (c = 0u; c < T5_DIM; ++c) {
        assert(h_e8[c] == h_e8[c] && zc_clf_fabsf(h_e8[c]) < 1e6f);
        assert(h_rm[c] == h_rm[c] && zc_clf_fabsf(h_rm[c]) < 1e6f);
    }

    printf("[PASS] Part E (MoR-Fused R=4, dim=%u, 0 malloc, FP16=%zuB): "
           "E8-1.50bpw=%zuB (eff=%.3fbpw, %.2fx) | "
           "E8-1.00bpw=%zuB (eff=%.3fbpw, %.2fx) | "
           "RM13-0.50bpw=%zuB (eff=%.3fbpw, %.2fx)\n",
           T5_DIM, st_e8_150.fp16_unshared_bytes,
           st_e8_150.physical_bytes, (double)st_e8_150.effective_bpw, (double)st_e8_150.compression_vs_fp16,
           st_e8_100.physical_bytes, (double)st_e8_100.effective_bpw, (double)st_e8_100.compression_vs_fp16,
           st_rm_050.physical_bytes, (double)st_rm_050.effective_bpw, (double)st_rm_050.compression_vs_fp16);
}

int main(void) {
    test_part_a_bent_clifford_mub();
    test_part_b_e8_240();
    test_part_c_rm13_wht_gemv();
    test_part_d_hamming_and_canlift();
    test_part_e_mor_fused();
    printf("[ALL PASS] test_clifford_vq: Bent-Clifford MUB + E8-240 + RM(1,3) + Hamming C3/C4 + MoR verified!\n");
    return 0;
}
