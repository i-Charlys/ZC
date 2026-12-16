/*
 * Comprehensive Correctness & Honest Benchmark Suite for
 * `csrc/zc_subbit_codec.h` (Sub-1-Bit & Algebraic Operator Codec Engine).
 *
 * Strictly ISO C11 (zero malloc, zero <stdlib.h>, zero <math.h>).
 */

#include <assert.h>
#include <float.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

#if defined(_WIN32)
#  define WIN32_LEAN_AND_MEAN
#  include <windows.h>
#endif

#include "zc_subbit_codec.h"

/* ============================================================================
 * Portable High-Resolution Timer & Deterministic PRNG
 * ============================================================================ */

static double now_sec(void) {
#if defined(_WIN32)
    LARGE_INTEGER freq, cnt;
    QueryPerformanceFrequency(&freq);
    QueryPerformanceCounter(&cnt);
    return (double)cnt.QuadPart / (double)freq.QuadPart;
#else
    struct timespec ts;
    timespec_get(&ts, TIME_UTC);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
#endif
}

static uint64_t g_rng_state = 0x9E3779B97F4A7C15ULL;

static uint64_t rng_next_u64(void) {
    uint64_t x = g_rng_state;
    x ^= x << 13u;
    x ^= x >> 7u;
    x ^= x << 17u;
    g_rng_state = x;
    return x;
}

static float rng_uniform_f32(float lo, float hi) {
    uint32_t r = (uint32_t)(rng_next_u64() >> 40u);
    float u = (float)r / (float)(1u << 24u);
    return lo + (hi - lo) * u;
}

static float abs_f32(float x) {
    return (x < 0.0f) ? -x : x;
}

static float rel_err_vec(const float *a, const float *b, uint32_t n) {
    float max_diff = 0.0f;
    float max_ref = 0.0f;
    for (uint32_t i = 0u; i < n; ++i) {
        float d = abs_f32(a[i] - b[i]);
        float r = abs_f32(b[i]);
        if (d > max_diff) {
            max_diff = d;
        }
        if (r > max_ref) {
            max_ref = r;
        }
    }
    return (max_ref > 1e-6f) ? (max_diff / max_ref) : max_diff;
}

/* ============================================================================
 * Test 1: Portable Popcount (SWAR vs Hardware vs Bit-by-Bit Reference)
 * ============================================================================ */

static uint32_t ref_popcnt64(uint64_t x) {
    uint32_t c = 0u;
    for (uint32_t i = 0u; i < 64u; ++i) {
        c += (uint32_t)((x >> i) & 1ULL);
    }
    return c;
}

static void test_popcnt64(void) {
    const uint64_t edges[] = {
        0ULL,
        ~0ULL,
        0x5555555555555555ULL,
        0xAAAAAAAAAAAAAAAAULL,
        0x0F0F0F0F0F0F0F0FULL,
        0x8000000000000001ULL,
        0x0123456789ABCDEFULL,
        0xFEDCBA9876543210ULL
    };
    for (size_t i = 0u; i < sizeof(edges) / sizeof(edges[0]); ++i) {
        uint32_t expected = ref_popcnt64(edges[i]);
        assert(zc_subbit_popcnt64_swar(edges[i]) == expected);
        assert(zc_subbit_popcnt64(edges[i]) == expected);
    }
    for (uint32_t bit = 0u; bit < 64u; ++bit) {
        uint64_t v = 1ULL << bit;
        assert(zc_subbit_popcnt64_swar(v) == 1u);
        assert(zc_subbit_popcnt64(v) == 1u);
        assert(zc_subbit_popcnt64_swar(~v) == 63u);
        assert(zc_subbit_popcnt64(~v) == 63u);
    }
    for (uint32_t t = 0u; t < 10000u; ++t) {
        uint64_t v = rng_next_u64();
        uint32_t expected = ref_popcnt64(v);
        assert(zc_subbit_popcnt64_swar(v) == expected);
        assert(zc_subbit_popcnt64(v) == expected);
    }
    printf("[PASS] Test 1: Portable popcnt64 (SWAR == HW == bit-ref across 10,136 patterns)\n");
}

/* ============================================================================
 * Test 2: Mode 1 — BitNet 1.58-bit Exhaustive Bijection & Bit-Identical GEMV
 * ============================================================================ */

static void test_bitnet158(void) {
    /* Exhaustive bijection over all 3^5 = 243 ternary 5-tuples */
    uint32_t seen[256];
    memset(seen, 0, sizeof(seen));
    uint32_t count = 0u;
    for (int8_t w0 = -1; w0 <= 1; ++w0) {
        for (int8_t w1 = -1; w1 <= 1; ++w1) {
            for (int8_t w2 = -1; w2 <= 1; ++w2) {
                for (int8_t w3 = -1; w3 <= 1; ++w3) {
                    for (int8_t w4 = -1; w4 <= 1; ++w4) {
                        uint8_t code = zc_bitnet158_pack_ternary5(w0, w1, w2, w3, w4);
                        assert(code < ZC_BITNET158_LUT_VALID);
                        assert(seen[code] == 0u);
                        seen[code] = 1u;

                        int8_t u[5];
                        zc_bitnet158_unpack_ternary5(code, u);
                        assert(u[0] == w0 && u[1] == w1 && u[2] == w2 && u[3] == w3 && u[4] == w4);
                        ++count;
                    }
                }
            }
        }
    }
    assert(count == 243u);

    /* Safe out-of-range codes 243..255 decode cleanly to 0 */
    for (uint32_t c = 243u; c < 256u; ++c) {
        int8_t u[5];
        zc_bitnet158_unpack_ternary5((uint8_t)c, u);
        assert(u[0] == 0 && u[1] == 0 && u[2] == 0 && u[3] == 0 && u[4] == 0);
    }

    /* Bit-identical GEMV across tricky non-multiple-of-5 dimensions */
    const uint32_t dims[][2] = {
        {1u, 1u}, {3u, 4u}, {5u, 5u}, {7u, 13u},
        {16u, 64u}, {33u, 129u}, {64u, 257u}
    };
    static float w_f32[64u * 257u];
    static uint8_t packed[64u * 52u];
    static float row_scale[64u];
    static float unit_scale[64u];
    static float x[257u];
    static float y_got[64u];
    static float y_ref_exact[64u];
    static float y_ref_deq[64u];
    static float deq_row[257u];

    for (size_t d = 0u; d < sizeof(dims) / sizeof(dims[0]); ++d) {
        uint32_t rows = dims[d][0];
        uint32_t cols = dims[d][1];
        for (uint32_t i = 0u; i < rows * cols; ++i) {
            w_f32[i] = rng_uniform_f32(-2.0f, 2.0f);
        }
        for (uint32_t j = 0u; j < cols; ++j) {
            x[j] = rng_uniform_f32(-1.5f, 1.5f);
        }
        for (uint32_t i = 0u; i < rows; ++i) {
            unit_scale[i] = 1.0f;
        }

        assert(zc_bitnet158_quantize_matrix(w_f32, rows, cols, packed, row_scale) == ZC_SUBBIT_OK);

        ZcBitNet158Matrix mat;
        mat.packed = packed;
        mat.row_scale = row_scale;
        mat.rows = rows;
        mat.cols = cols;
        mat.row_bytes = zc_bitnet158_row_bytes(cols);

        assert(zc_bitnet158_gemv(&mat, x, y_got) == ZC_SUBBIT_OK);

        /* Reference 1: exact unscaled ternary sum * row_scale -> must be BIT-IDENTICAL */
        for (uint32_t i = 0u; i < rows; ++i) {
            const uint8_t *prow = packed + (size_t)i * (size_t)mat.row_bytes;
            float acc = 0.0f;
            for (uint32_t j = 0u; j < cols; ++j) {
                int8_t w5[5];
                zc_bitnet158_unpack_ternary5(prow[j / 5u], w5);
                acc += (float)w5[j % 5u] * x[j];
            }
            y_ref_exact[i] = row_scale[i] * acc;
        }
        assert(memcmp(y_got, y_ref_exact, (size_t)rows * sizeof(float)) == 0);

        /* Reference 2: dequantized FP32 matvec -> relative error < 1e-5 */
        for (uint32_t i = 0u; i < rows; ++i) {
            assert(zc_bitnet158_dequantize_row(&mat, i, deq_row) == ZC_SUBBIT_OK);
            float acc = 0.0f;
            for (uint32_t j = 0u; j < cols; ++j) {
                acc += deq_row[j] * x[j];
            }
            y_ref_deq[i] = acc;
        }
        assert(rel_err_vec(y_got, y_ref_deq, rows) < 1e-5f);

        /* Reference 3: unit scale -> dequantized FP32 matvec is BIT-IDENTICAL */
        mat.row_scale = unit_scale;
        assert(zc_bitnet158_gemv(&mat, x, y_got) == ZC_SUBBIT_OK);
        for (uint32_t i = 0u; i < rows; ++i) {
            assert(zc_bitnet158_dequantize_row(&mat, i, deq_row) == ZC_SUBBIT_OK);
            float acc = 0.0f;
            for (uint32_t j = 0u; j < cols; ++j) {
                acc += deq_row[j] * x[j];
            }
            y_ref_deq[i] = acc;
        }
        assert(memcmp(y_got, y_ref_deq, (size_t)rows * sizeof(float)) == 0);
    }
    printf("[PASS] Test 2: Mode 1 BitNet 1.58-bit (243/243 bijection + bit-identical 0-fmul GEMV)\n");
}

/* ============================================================================
 * Test 3: Mode 2 — FP4 E2M1 Blackwell Pack/Unpack, LUT & GEMV
 * ============================================================================ */

static void test_fp4_e2m1(void) {
    const float expected_mag[8] = {0.0f, 0.5f, 1.0f, 1.5f, 2.0f, 3.0f, 4.0f, 6.0f};
    for (uint8_t n = 0u; n < 8u; ++n) {
        assert(zc_fp4_decode_nibble(n) == expected_mag[n]);
        assert(zc_fp4_decode_nibble((uint8_t)(n | 8u)) == -expected_mag[n]);
    }
    for (uint32_t b = 0u; b < 256u; ++b) {
        uint8_t lo = zc_fp4_unpack_lo((uint8_t)b);
        uint8_t hi = zc_fp4_unpack_hi((uint8_t)b);
        assert(lo < 16u && hi < 16u);
        assert(zc_fp4_pack_pair(lo, hi) == (uint8_t)b);
    }

    const uint32_t dims[][2] = {
        {1u, 1u}, {5u, 17u}, {8u, 32u}, {11u, 33u}, {24u, 64u}, {32u, 129u}, {48u, 193u}
    };
    static float w_f32[48u * 193u];
    static uint8_t packed[48u * 97u];
    static float block_scales[48u * 7u];
    static float x[193u];
    static float y_got[48u];
    static float y_ref[48u];
    static float deq_row[193u];

    for (size_t d = 0u; d < sizeof(dims) / sizeof(dims[0]); ++d) {
        uint32_t rows = dims[d][0];
        uint32_t cols = dims[d][1];
        for (uint32_t i = 0u; i < rows * cols; ++i) {
            w_f32[i] = rng_uniform_f32(-3.0f, 3.0f);
        }
        for (uint32_t j = 0u; j < cols; ++j) {
            x[j] = rng_uniform_f32(-1.0f, 1.0f);
        }
        assert(zc_fp4_quantize_matrix(w_f32, rows, cols, packed, block_scales) == ZC_SUBBIT_OK);

        ZcFp4E2M1Matrix mat;
        mat.packed = packed;
        mat.block_scales = block_scales;
        mat.rows = rows;
        mat.cols = cols;
        mat.row_bytes = zc_fp4_row_bytes(cols);
        mat.num_blocks = zc_fp4_num_blocks(cols);

        assert(zc_fp4_gemv(&mat, x, y_got) == ZC_SUBBIT_OK);

        for (uint32_t i = 0u; i < rows; ++i) {
            assert(zc_fp4_dequantize_row(&mat, i, deq_row) == ZC_SUBBIT_OK);
            float acc = 0.0f;
            for (uint32_t j = 0u; j < cols; ++j) {
                acc += deq_row[j] * x[j];
            }
            y_ref[i] = acc;
        }
        assert(rel_err_vec(y_got, y_ref, rows) < 1e-5f);
    }
    printf("[PASS] Test 3: Mode 2 FP4 E2M1 Blackwell (256/256 nibble bijection + GEMV < 1e-5)\n");
}

/* ============================================================================
 * Test 4: Mode 3 — Sub-Bit 0.5-bit Vector Quantization (256x16 Codebook)
 * ============================================================================ */

static void build_test_vq05_codebook(float cb[ZC_VQ05_CODEBOOK_SIZE][ZC_VQ05_GROUP_SIZE]) {
    for (uint32_t c = 0u; c < ZC_VQ05_CODEBOOK_SIZE; ++c) {
        for (uint32_t k = 0u; k < ZC_VQ05_GROUP_SIZE; ++k) {
            /* Structured quasi-random bipolar + graded codewords in [-1, +1] */
            uint32_t h = (c * 2654435761u) ^ (k * 2246822519u);
            h ^= h >> 13u;
            h *= 1274126177u;
            h ^= h >> 16u;
            float v = ((float)(h & 0xFFFFu) / 32767.5f) - 1.0f;
            cb[c][k] = v;
        }
    }
}

static void test_vq05(void) {
    static float codebook[ZC_VQ05_CODEBOOK_SIZE][ZC_VQ05_GROUP_SIZE];
    build_test_vq05_codebook(codebook);

    const uint32_t dims[][2] = {
        {1u, 1u}, {4u, 15u}, {8u, 16u}, {9u, 17u}, {21u, 64u}, {35u, 131u}
    };
    static float w_f32[35u * 131u];
    static uint8_t indices[35u * 9u];
    static float row_scale[35u];
    static float x[131u];
    static float y_got[35u];
    static float y_ref[35u];
    static float deq_row[131u];

    for (size_t d = 0u; d < sizeof(dims) / sizeof(dims[0]); ++d) {
        uint32_t rows = dims[d][0];
        uint32_t cols = dims[d][1];
        for (uint32_t i = 0u; i < rows * cols; ++i) {
            w_f32[i] = rng_uniform_f32(-1.0f, 1.0f);
        }
        for (uint32_t j = 0u; j < cols; ++j) {
            x[j] = rng_uniform_f32(-2.0f, 2.0f);
        }

        assert(zc_vq05_encode_matrix(w_f32, rows, cols, &codebook[0][0], indices, row_scale) == ZC_SUBBIT_OK);

        ZcVq05Matrix mat;
        zc_vq05_init(&mat, indices, &codebook[0][0], row_scale, rows, cols);
        assert(zc_vq05_gemv(&mat, x, y_got) == ZC_SUBBIT_OK);

        for (uint32_t i = 0u; i < rows; ++i) {
            assert(zc_vq05_dequantize_row(&mat, i, deq_row) == ZC_SUBBIT_OK);
            float acc = 0.0f;
            for (uint32_t j = 0u; j < cols; ++j) {
                acc += deq_row[j] * x[j];
            }
            y_ref[i] = acc;
        }
        assert(rel_err_vec(y_got, y_ref, rows) < 1e-5f);
    }
    printf("[PASS] Test 4: Mode 3 Sub-Bit 0.5-bit VQ (256x16 codebook encode + GEMV < 1e-5)\n");
}

/* ============================================================================
 * Test 5: Mode 4 — NanoQuant / LittleBit-2 Zero-Materialization & XNOR+Popcnt
 *
 * NOTE: Dense materialization helper lives ONLY here in the test suite to
 *       verify mathematical equivalence — NEVER inside the inference header!
 * ============================================================================ */

static void ref_littlebit_materialize_and_gemv(
    const ZcLittleBitMatrix *mat,
    const float *x,
    float *y_out,
    float *w_dense_buf
) {
    const uint32_t m = mat->rows;
    const uint32_t n = mat->cols;
    for (size_t idx = 0u; idx < (size_t)m * (size_t)n; ++idx) {
        w_dense_buf[idx] = 0.0f;
    }
    for (uint32_t c = 0u; c < mat->num_factors; ++c) {
        const ZcLittleBitFactor *f = &mat->factors[c];
        for (uint32_t i = 0u; i < m; ++i) {
            const uint64_t *b1_row = f->b1_bits + (size_t)i * (size_t)f->b1_words;
            float sr = (f->s_r != NULL) ? f->s_r[i] : 1.0f;
            for (uint32_t j = 0u; j < n; ++j) {
                float sc = (f->s_c != NULL) ? f->s_c[j] : 1.0f;
                float inner = 0.0f;
                for (uint32_t k = 0u; k < f->rank; ++k) {
                    const uint64_t *b2_row = f->b2_bits + (size_t)k * (size_t)f->b2_words;
                    float sz = (f->s_z != NULL) ? f->s_z[k] : 1.0f;
                    float b1 = (float)zc_littlebit_get_sign(b1_row, k);
                    float b2 = (float)zc_littlebit_get_sign(b2_row, j);
                    inner += b1 * sz * b2;
                }
                w_dense_buf[(size_t)i * (size_t)n + (size_t)j] += sr * inner * sc;
            }
        }
    }
    for (uint32_t i = 0u; i < m; ++i) {
        float acc = 0.0f;
        for (uint32_t j = 0u; j < n; ++j) {
            acc += w_dense_buf[(size_t)i * (size_t)n + (size_t)j] * x[j];
        }
        y_out[i] = acc;
    }
}

static void fill_random_bits(uint64_t *buf, uint32_t rows, uint32_t words_per_row) {
    for (uint32_t i = 0u; i < rows * words_per_row; ++i) {
        buf[i] = rng_next_u64();
    }
}

static void test_littlebit_and_xnor(void) {
    /* Part A: Exact XNOR + popcount identity for EVERY length 1..260 */
    static uint64_t b_bits[5];
    static uint64_t a_bits[5];
    for (uint32_t len = 1u; len <= 260u; ++len) {
        uint32_t nw = zc_littlebit_words(len);
        for (uint32_t w = 0u; w < nw; ++w) {
            b_bits[w] = rng_next_u64();
            a_bits[w] = rng_next_u64();
        }
        int32_t got = zc_subbit_xnor_popcnt_dot(b_bits, a_bits, len);
        int32_t ref = 0;
        for (uint32_t j = 0u; j < len; ++j) {
            ref += (int32_t)zc_littlebit_get_sign(b_bits, j) *
                   (int32_t)zc_littlebit_get_sign(a_bits, j);
        }
        assert(got == ref);
    }

    /* Part B: Exact integer BIT-EXACT equivalence vs dense W = sum_c S_r B1 S_z B2 S_c */
    static uint64_t b1_store[3][128u * 2u];
    static uint64_t b2_store[3][70u * 3u];
    static float sr_store[3][128u];
    static float sz_store[3][70u];
    static float sc_store[3][135u];
    static float x_buf[135u];
    static float y_got[128u];
    static float y_ref[128u];
    static float scratch[256u];
    static float w_dense[128u * 135u];

    const uint32_t configs[][4] = {
        /* {m, n, r, C} */
        {17u, 13u, 7u, 1u},
        {33u, 65u, 63u, 2u},
        {65u, 129u, 65u, 3u},
        {128u, 131u, 37u, 2u}
    };

    for (size_t cfg = 0u; cfg < sizeof(configs) / sizeof(configs[0]); ++cfg) {
        uint32_t m = configs[cfg][0];
        uint32_t n = configs[cfg][1];
        uint32_t r = configs[cfg][2];
        uint32_t C = configs[cfg][3];

        ZcLittleBitFactor factors[3];
        for (uint32_t c = 0u; c < C; ++c) {
            uint32_t b1w = zc_littlebit_words(r);
            uint32_t b2w = zc_littlebit_words(n);
            fill_random_bits(b1_store[c], m, b1w);
            fill_random_bits(b2_store[c], r, b2w);
            for (uint32_t i = 0u; i < m; ++i) {
                sr_store[c][i] = (float)((int32_t)(rng_next_u64() % 5u) - 2);
            }
            for (uint32_t k = 0u; k < r; ++k) {
                sz_store[c][k] = (float)((int32_t)(rng_next_u64() % 5u) - 2);
            }
            for (uint32_t j = 0u; j < n; ++j) {
                sc_store[c][j] = (float)((int32_t)(rng_next_u64() % 5u) - 2);
            }
            factors[c].b1_bits = b1_store[c];
            factors[c].b2_bits = b2_store[c];
            factors[c].s_r = sr_store[c];
            factors[c].s_z = sz_store[c];
            factors[c].s_c = sc_store[c];
            factors[c].rank = r;
            factors[c].b1_words = b1w;
            factors[c].b2_words = b2w;
        }

        for (uint32_t j = 0u; j < n; ++j) {
            x_buf[j] = (float)((int32_t)(rng_next_u64() % 7u) - 3);
        }

        ZcLittleBitMatrix mat;
        mat.factors = factors;
        mat.num_factors = C;
        mat.rows = m;
        mat.cols = n;

        /* Bit-exact check on exact integer inputs & scales */
        assert(zc_littlebit_gemv_f32(&mat, x_buf, y_got, scratch, sizeof(scratch) / sizeof(scratch[0])) == ZC_SUBBIT_OK);
        ref_littlebit_materialize_and_gemv(&mat, x_buf, y_ref, w_dense);
        for (uint32_t i = 0u; i < m; ++i) {
            assert(y_got[i] == y_ref[i]);
        }

        /* Now test general floating-point inputs & scales: rel error < 1e-4 */
        for (uint32_t c = 0u; c < C; ++c) {
            for (uint32_t i = 0u; i < m; ++i) {
                sr_store[c][i] = rng_uniform_f32(-0.5f, 0.5f);
            }
            for (uint32_t k = 0u; k < r; ++k) {
                sz_store[c][k] = rng_uniform_f32(-0.5f, 0.5f);
            }
            for (uint32_t j = 0u; j < n; ++j) {
                sc_store[c][j] = rng_uniform_f32(-0.5f, 0.5f);
            }
        }
        for (uint32_t j = 0u; j < n; ++j) {
            x_buf[j] = rng_uniform_f32(-1.0f, 1.0f);
        }
        assert(zc_littlebit_gemv_f32(&mat, x_buf, y_got, scratch, sizeof(scratch) / sizeof(scratch[0])) == ZC_SUBBIT_OK);
        ref_littlebit_materialize_and_gemv(&mat, x_buf, y_ref, w_dense);
        assert(rel_err_vec(y_got, y_ref, m) < 1e-4f);
    }

    /* Part C: XNOR+Popcount GEMV (1-bit & 4-bit bit-sliced activations) exact match */
    {
        const uint32_t m = 65u, n = 131u, r = 37u, C = 2u;
        ZcLittleBitFactor factors[2];
        for (uint32_t c = 0u; c < C; ++c) {
            uint32_t b1w = zc_littlebit_words(r);
            uint32_t b2w = zc_littlebit_words(n);
            fill_random_bits(b1_store[c], m, b1w);
            fill_random_bits(b2_store[c], r, b2w);
            for (uint32_t i = 0u; i < m; ++i) {
                sr_store[c][i] = rng_uniform_f32(-0.4f, 0.4f);
            }
            for (uint32_t k = 0u; k < r; ++k) {
                sz_store[c][k] = rng_uniform_f32(-0.4f, 0.4f);
            }
            factors[c].b1_bits = b1_store[c];
            factors[c].b2_bits = b2_store[c];
            factors[c].s_r = sr_store[c];
            factors[c].s_z = sz_store[c];
            factors[c].s_c = NULL;
            factors[c].rank = r;
            factors[c].b1_words = b1w;
            factors[c].b2_words = b2w;
        }
        ZcLittleBitMatrix mat;
        mat.factors = factors;
        mat.num_factors = C;
        mat.rows = m;
        mat.cols = n;

        static float x_orig[131u];
        static float x_recon[131u];
        static float res_buf[131u];
        static uint64_t planes[8u * 3u];
        static float plane_scales[8u];
        for (uint32_t j = 0u; j < n; ++j) {
            x_orig[j] = rng_uniform_f32(-2.0f, 2.0f);
        }

        /* Monotonic bit-slicing MSE decrease across 1, 2, 4, 8 planes */
        const uint32_t plane_counts[] = {1u, 2u, 4u, 8u};
        float prev_mse = FLT_MAX;
        for (size_t p = 0u; p < 4u; ++p) {
            uint32_t B = plane_counts[p];
            uint32_t wpp = zc_littlebit_words(n);
            assert(zc_bitsliced_encode_f32(x_orig, NULL, n, B, planes, plane_scales, res_buf) == ZC_SUBBIT_OK);

            float mse = 0.0f;
            for (uint32_t j = 0u; j < n; ++j) {
                float v = 0.0f;
                for (uint32_t b = 0u; b < B; ++b) {
                    v += plane_scales[b] * (float)zc_littlebit_get_sign(planes + (size_t)b * wpp, j);
                }
                x_recon[j] = v;
                float diff = v - x_orig[j];
                mse += diff * diff;
            }
            mse /= (float)n;
            assert(mse < prev_mse);
            prev_mse = mse;

            ZcBitSlicedVec xv;
            xv.planes = planes;
            xv.scales = plane_scales;
            xv.num_planes = B;
            xv.len = n;
            xv.words_per_plane = wpp;

            assert(zc_littlebit_gemv_xnor_popcnt(&mat, &xv, y_got, scratch, sizeof(scratch) / sizeof(scratch[0])) == ZC_SUBBIT_OK);
            ref_littlebit_materialize_and_gemv(&mat, x_recon, y_ref, w_dense);
            assert(rel_err_vec(y_got, y_ref, m) < 1e-4f);
        }

        /* Exact integer 1-bit XNOR+popcount bit-exact check */
        factors[0].s_r = NULL;
        factors[0].s_z = NULL;
        mat.num_factors = 1u;
        plane_scales[0] = 1.0f;
        uint32_t wpp = zc_littlebit_words(n);
        for (uint32_t j = 0u; j < n; ++j) {
            x_recon[j] = (float)zc_littlebit_get_sign(planes, j);
        }
        ZcBitSlicedVec xv1;
        xv1.planes = planes;
        xv1.scales = plane_scales;
        xv1.num_planes = 1u;
        xv1.len = n;
        xv1.words_per_plane = wpp;
        assert(zc_littlebit_gemv_xnor_popcnt(&mat, &xv1, y_got, scratch, sizeof(scratch) / sizeof(scratch[0])) == ZC_SUBBIT_OK);
        ref_littlebit_materialize_and_gemv(&mat, x_recon, y_ref, w_dense);
        assert(memcmp(y_got, y_ref, (size_t)m * sizeof(float)) == 0);
    }

    printf("[PASS] Test 5: Mode 4 NanoQuant / LittleBit-2 (bit-exact int + <1e-4 float + XNOR+popcnt 1..260)\n");
}

/* ============================================================================
 * Test 6: Mode 5 — Composable Operator Sum (`ZcLinearOp`) & Error Guards
 * ============================================================================ */

static void test_composable_linear_op(void) {
    const uint32_t m = 32u, n = 64u, r_res = 8u;
    static float w_base[32u * 64u];
    static float x[64u];
    static float y_base[32u];
    static float y_res[32u];
    static float y_op[32u];
    static float y_sum[32u];
    static float scratch[128u];

    static uint8_t bn_packed[32u * 13u];
    static float bn_scale[32u];
    static uint8_t fp4_packed[32u * 32u];
    static float fp4_scales[32u * 2u];
    static float vq_cb[ZC_VQ05_CODEBOOK_SIZE][ZC_VQ05_GROUP_SIZE];
    static uint8_t vq_idx[32u * 4u];
    static float vq_scale[32u];

    static uint64_t lb_b1[32u];
    static uint64_t lb_b2[16u];
    static float lb_sr[32u], lb_sz[16u], lb_sc[64u];

    static uint64_t res_b1[32u];
    static uint64_t res_b2[8u];
    static float res_sr[32u], res_sz[8u], res_sc[64u];

    for (uint32_t i = 0u; i < m * n; ++i) {
        w_base[i] = rng_uniform_f32(-1.0f, 1.0f);
    }
    for (uint32_t j = 0u; j < n; ++j) {
        x[j] = rng_uniform_f32(-1.0f, 1.0f);
        lb_sc[j] = rng_uniform_f32(-0.5f, 0.5f);
        res_sc[j] = rng_uniform_f32(-0.25f, 0.25f);
    }
    for (uint32_t i = 0u; i < m; ++i) {
        lb_sr[i] = rng_uniform_f32(-0.5f, 0.5f);
        res_sr[i] = rng_uniform_f32(-0.25f, 0.25f);
    }
    for (uint32_t k = 0u; k < 16u; ++k) {
        lb_sz[k] = rng_uniform_f32(-0.5f, 0.5f);
    }
    for (uint32_t k = 0u; k < r_res; ++k) {
        res_sz[k] = rng_uniform_f32(-0.25f, 0.25f);
    }
    fill_random_bits(lb_b1, m, 1u);
    fill_random_bits(lb_b2, 16u, 1u);
    fill_random_bits(res_b1, m, 1u);
    fill_random_bits(res_b2, r_res, 1u);

    build_test_vq05_codebook(vq_cb);
    assert(zc_bitnet158_quantize_matrix(w_base, m, n, bn_packed, bn_scale) == ZC_SUBBIT_OK);
    assert(zc_fp4_quantize_matrix(w_base, m, n, fp4_packed, fp4_scales) == ZC_SUBBIT_OK);
    assert(zc_vq05_encode_matrix(w_base, m, n, &vq_cb[0][0], vq_idx, vq_scale) == ZC_SUBBIT_OK);

    ZcLittleBitFactor lb_f = {lb_b1, lb_b2, lb_sr, lb_sz, lb_sc, 16u, 1u, 1u};
    ZcLittleBitMatrix lb_m = {&lb_f, 1u, m, n};

    ZcLittleBitFactor res_f = {res_b1, res_b2, res_sr, res_sz, res_sc, r_res, 1u, 1u};
    ZcLittleBitMatrix res_m = {&res_f, 1u, m, n};
    assert(zc_littlebit_gemv_f32(&res_m, x, y_res, scratch, 128u) == ZC_SUBBIT_OK);

    ZcLinearOp ops[4];
    memset(ops, 0, sizeof(ops));

    ops[0].kind = ZC_OP_BITNET158;
    ops[0].rows = m;
    ops[0].cols = n;
    ops[0].base.bitnet158.packed = bn_packed;
    ops[0].base.bitnet158.row_scale = bn_scale;
    ops[0].base.bitnet158.rows = m;
    ops[0].base.bitnet158.cols = n;
    ops[0].base.bitnet158.row_bytes = zc_bitnet158_row_bytes(n);

    ops[1].kind = ZC_OP_FP4_E2M1;
    ops[1].rows = m;
    ops[1].cols = n;
    ops[1].base.fp4.packed = fp4_packed;
    ops[1].base.fp4.block_scales = fp4_scales;
    ops[1].base.fp4.rows = m;
    ops[1].base.fp4.cols = n;
    ops[1].base.fp4.row_bytes = zc_fp4_row_bytes(n);
    ops[1].base.fp4.num_blocks = zc_fp4_num_blocks(n);

    ops[2].kind = ZC_OP_VQ05;
    ops[2].rows = m;
    ops[2].cols = n;
    zc_vq05_init(&ops[2].base.vq05, vq_idx, &vq_cb[0][0], vq_scale, m, n);

    ops[3].kind = ZC_OP_LITTLEBIT;
    ops[3].rows = m;
    ops[3].cols = n;
    ops[3].base.littlebit = lb_m;

    for (int k = 0; k < 4; ++k) {
        ops[k].residual = NULL;
        assert(zc_linear_op_apply(&ops[k], x, y_base, scratch, 128u) == ZC_SUBBIT_OK);

        ops[k].residual = &res_m;
        size_t req = zc_linear_op_scratch_floats(&ops[k]);
        assert(req >= (size_t)(n + r_res));
        assert(zc_linear_op_apply(&ops[k], x, y_op, scratch, req - 1u) == ZC_SUBBIT_ERR_SCRATCH);
        assert(zc_linear_op_apply(&ops[k], x, y_op, scratch, req) == ZC_SUBBIT_OK);

        for (uint32_t i = 0u; i < m; ++i) {
            y_sum[i] = y_base[i] + y_res[i];
        }
        assert(rel_err_vec(y_op, y_sum, m) < 1e-5f);
    }

    /* Error guard checks */
    assert(zc_linear_op_apply(NULL, x, y_op, scratch, 128u) == ZC_SUBBIT_ERR_ARG);
    ZcLinearOp bad_op = ops[0];
    bad_op.kind = (ZcCodecKind)99;
    assert(zc_linear_op_apply(&bad_op, x, y_op, scratch, 128u) == ZC_SUBBIT_ERR_MODE);
    bad_op = ops[0];
    bad_op.rows = m + 1u;
    assert(zc_linear_op_apply(&bad_op, x, y_op, scratch, 128u) == ZC_SUBBIT_ERR_BOUNDS);

    printf("[PASS] Test 6: Mode 5 Composable ZcLinearOp (all 4 bases + LittleBit residual + error guards)\n");
}

/* ============================================================================
 * Benchmarks (1024 x 1024 Matrix): FP32 vs u4 vs FP4 vs BitNet 1.58 vs VQ 0.5
 *             vs NanoQuant/LittleBit-2 (0.25 & 0.50 bpw, f32 & XNOR+popcnt)
 * ============================================================================ */

#define BENCH_M 1024u
#define BENCH_N 1024u
#define BENCH_R 128u  /* 128*(1024+1024) / (1024*1024) = 0.25 bpw (C=1), 0.50 bpw (C=2) */
#define BENCH_R_RES 32u

static float    g_fp32_w[BENCH_M * BENCH_N];
static float    g_x[BENCH_N];
static float    g_y[BENCH_M];
static float    g_scratch[BENCH_N + BENCH_R];

/* Self-contained u4 group-32 reference baseline for honest comparison */
static uint8_t  g_u4_q[BENCH_M * (BENCH_N / 2u)];
static float    g_u4_scales[BENCH_M * (BENCH_N / 32u)];
static float    g_u4_zeros[BENCH_M * (BENCH_N / 32u)];

static uint8_t  g_fp4_packed[BENCH_M * (BENCH_N / 2u)];
static float    g_fp4_scales[BENCH_M * (BENCH_N / 32u)];

static uint8_t  g_bn_packed[BENCH_M * ((BENCH_N + 4u) / 5u)];
static float    g_bn_scales[BENCH_M];

static float    g_vq_cb[ZC_VQ05_CODEBOOK_SIZE][ZC_VQ05_GROUP_SIZE];
static uint8_t  g_vq_idx[BENCH_M * (BENCH_N / 16u)];
static float    g_vq_scales[BENCH_M];

static uint64_t g_lb_b1[2][BENCH_M * (BENCH_R / 64u)];
static uint64_t g_lb_b2[2][BENCH_R * (BENCH_N / 64u)];
static float    g_lb_sr[2][BENCH_M];
static float    g_lb_sz[2][BENCH_R];
static float    g_lb_sc[2][BENCH_N];

static uint64_t g_res_b1[BENCH_M * 1u];
static uint64_t g_res_b2[BENCH_R_RES * (BENCH_N / 64u)];
static float    g_res_sr[BENCH_M];
static float    g_res_sz[BENCH_R_RES];
static float    g_res_sc[BENCH_N];

static uint64_t g_x_planes[4u * (BENCH_N / 64u)];
static float    g_x_scales[4u];
static float    g_x_res_tmp[BENCH_N];

static volatile float g_bench_sink = 0.0f;

static void bench_fp32_gemv(const float *w, const float *x, float *y, uint32_t m, uint32_t n) {
    for (uint32_t i = 0u; i < m; ++i) {
        const float *wrow = w + (size_t)i * (size_t)n;
        float a0 = 0.0f, a1 = 0.0f, a2 = 0.0f, a3 = 0.0f;
        for (uint32_t j = 0u; j < n; j += 4u) {
            a0 += wrow[j + 0u] * x[j + 0u];
            a1 += wrow[j + 1u] * x[j + 1u];
            a2 += wrow[j + 2u] * x[j + 2u];
            a3 += wrow[j + 3u] * x[j + 3u];
        }
        y[i] = (a0 + a1) + (a2 + a3);
    }
}

static void bench_u4_quantize(const float *w, uint32_t m, uint32_t n) {
    const uint32_t ng = n / 32u;
    for (uint32_t i = 0u; i < m; ++i) {
        const float *wrow = w + (size_t)i * n;
        uint8_t *qrow = g_u4_q + (size_t)i * (n / 2u);
        float *srow = g_u4_scales + (size_t)i * ng;
        float *zrow = g_u4_zeros + (size_t)i * ng;
        for (uint32_t g = 0u; g < ng; ++g) {
            float mn = wrow[g * 32u], mx = mn;
            for (uint32_t k = 1u; k < 32u; ++k) {
                float v = wrow[g * 32u + k];
                if (v < mn) mn = v;
                if (v > mx) mx = v;
            }
            float sc = (mx - mn) / 15.0f;
            float inv = (sc > 1e-30f) ? (1.0f / sc) : 0.0f;
            srow[g] = sc;
            zrow[g] = mn;
            for (uint32_t k = 0u; k < 32u; k += 2u) {
                int q0 = (int)((wrow[g * 32u + k] - mn) * inv + 0.5f);
                int q1 = (int)((wrow[g * 32u + k + 1u] - mn) * inv + 0.5f);
                if (q0 < 0) q0 = 0;
                if (q0 > 15) q0 = 15;
                if (q1 < 0) q1 = 0;
                if (q1 > 15) q1 = 15;
                qrow[g * 16u + (k >> 1u)] = (uint8_t)((uint8_t)q0 | ((uint8_t)q1 << 4u));
            }
        }
    }
}

static void bench_u4_gemv(const float *x, float *y, uint32_t m, uint32_t n) {
    const uint32_t ng = n / 32u;
    for (uint32_t i = 0u; i < m; ++i) {
        const uint8_t *qrow = g_u4_q + (size_t)i * (n / 2u);
        const float *srow = g_u4_scales + (size_t)i * ng;
        const float *zrow = g_u4_zeros + (size_t)i * ng;
        float acc = 0.0f;
        for (uint32_t g = 0u; g < ng; ++g) {
            const uint8_t *qg = qrow + (size_t)g * 16u;
            const float *xg = x + (size_t)g * 32u;
            float qdot = 0.0f, xsum = 0.0f;
            for (uint32_t b = 0u; b < 16u; ++b) {
                uint8_t byte = qg[b];
                float x0 = xg[b * 2u + 0u];
                float x1 = xg[b * 2u + 1u];
                qdot += (float)(byte & 0x0Fu) * x0 + (float)(byte >> 4u) * x1;
                xsum += x0 + x1;
            }
            acc += srow[g] * qdot + zrow[g] * xsum;
        }
        y[i] = acc;
    }
}

static void print_bench_row(
    const char *name,
    size_t total_bytes,
    size_t payload_bytes,
    double avg_us,
    double fp32_us
) {
    const double weights = (double)BENCH_M * (double)BENCH_N;
    const double fp32_bytes = weights * 4.0;
    const double total_kb = (double)total_bytes / 1024.0;
    const double payload_bpw = ((double)payload_bytes * 8.0) / weights;
    const double total_bpw = ((double)total_bytes * 8.0) / weights;
    const double comp_ratio = fp32_bytes / (double)total_bytes;
    const double speedup = fp32_us / avg_us;
    const double gops = (2.0 * weights) / (avg_us * 1e3);

    printf(
        "BENCH|%s|%.1f KB|%.2f bpw (%.2f total)|%.1fx|%.2f us|%.2fx|%.2f GOp/s\n",
        name, total_kb, payload_bpw, total_bpw, comp_ratio, avg_us, speedup, gops
    );
}

static void run_benchmarks(void) {
#if defined(ZC_SUBBIT_FAST_SAN)
    const int warmup = 2;
    const int iters = 6;
#else
    const int warmup = 20;
    const int iters = 200;
#endif

    for (uint32_t i = 0u; i < BENCH_M * BENCH_N; ++i) {
        g_fp32_w[i] = rng_uniform_f32(-1.0f, 1.0f);
    }
    for (uint32_t j = 0u; j < BENCH_N; ++j) {
        g_x[j] = rng_uniform_f32(-1.0f, 1.0f);
    }

    bench_u4_quantize(g_fp32_w, BENCH_M, BENCH_N);
    assert(zc_fp4_quantize_matrix(g_fp32_w, BENCH_M, BENCH_N, g_fp4_packed, g_fp4_scales) == ZC_SUBBIT_OK);
    assert(zc_bitnet158_quantize_matrix(g_fp32_w, BENCH_M, BENCH_N, g_bn_packed, g_bn_scales) == ZC_SUBBIT_OK);

    build_test_vq05_codebook(g_vq_cb);
    for (uint32_t i = 0u; i < BENCH_M; ++i) {
        g_vq_scales[i] = rng_uniform_f32(0.1f, 1.0f);
        for (uint32_t g = 0u; g < BENCH_N / 16u; ++g) {
            g_vq_idx[i * (BENCH_N / 16u) + g] = (uint8_t)(rng_next_u64() & 0xFFu);
        }
    }

    ZcFp4E2M1Matrix fp4_mat = {
        g_fp4_packed, g_fp4_scales, BENCH_M, BENCH_N,
        zc_fp4_row_bytes(BENCH_N), zc_fp4_num_blocks(BENCH_N)
    };
    ZcBitNet158Matrix bn_mat = {
        g_bn_packed, g_bn_scales, BENCH_M, BENCH_N,
        zc_bitnet158_row_bytes(BENCH_N)
    };
    ZcVq05Matrix vq_mat;
    zc_vq05_init(&vq_mat, g_vq_idx, &g_vq_cb[0][0], g_vq_scales, BENCH_M, BENCH_N);

    ZcLittleBitFactor lb_factors[2];
    for (uint32_t c = 0u; c < 2u; ++c) {
        fill_random_bits(g_lb_b1[c], BENCH_M, BENCH_R / 64u);
        fill_random_bits(g_lb_b2[c], BENCH_R, BENCH_N / 64u);
        for (uint32_t i = 0u; i < BENCH_M; ++i) g_lb_sr[c][i] = rng_uniform_f32(-0.2f, 0.2f);
        for (uint32_t k = 0u; k < BENCH_R; ++k) g_lb_sz[c][k] = rng_uniform_f32(-0.2f, 0.2f);
        for (uint32_t j = 0u; j < BENCH_N; ++j) g_lb_sc[c][j] = rng_uniform_f32(-0.2f, 0.2f);
        lb_factors[c].b1_bits = g_lb_b1[c];
        lb_factors[c].b2_bits = g_lb_b2[c];
        lb_factors[c].s_r = g_lb_sr[c];
        lb_factors[c].s_z = g_lb_sz[c];
        lb_factors[c].s_c = g_lb_sc[c];
        lb_factors[c].rank = BENCH_R;
        lb_factors[c].b1_words = BENCH_R / 64u;
        lb_factors[c].b2_words = BENCH_N / 64u;
    }
    ZcLittleBitMatrix lb1_mat = {lb_factors, 1u, BENCH_M, BENCH_N};
    ZcLittleBitMatrix lb2_mat = {lb_factors, 2u, BENCH_M, BENCH_N};

    /* Bit-sliced activations for XNOR+popcount */
    assert(zc_bitsliced_encode_f32(g_x, NULL, BENCH_N, 4u, g_x_planes, g_x_scales, g_x_res_tmp) == ZC_SUBBIT_OK);
    ZcBitSlicedVec xv_1b = {g_x_planes, g_x_scales, 1u, BENCH_N, BENCH_N / 64u};
    ZcBitSlicedVec xv_4b = {g_x_planes, g_x_scales, 4u, BENCH_N, BENCH_N / 64u};

    /* Composable residual op: VQ05 + LittleBit rank-32 */
    fill_random_bits(g_res_b1, BENCH_M, 1u);
    fill_random_bits(g_res_b2, BENCH_R_RES, BENCH_N / 64u);
    for (uint32_t i = 0u; i < BENCH_M; ++i) g_res_sr[i] = 0.05f;
    for (uint32_t k = 0u; k < BENCH_R_RES; ++k) g_res_sz[k] = 0.05f;
    for (uint32_t j = 0u; j < BENCH_N; ++j) g_res_sc[j] = 1.0f;
    ZcLittleBitFactor res_f = {g_res_b1, g_res_b2, g_res_sr, g_res_sz, g_res_sc, BENCH_R_RES, 1u, BENCH_N / 64u};
    ZcLittleBitMatrix res_m = {&res_f, 1u, BENCH_M, BENCH_N};
    ZcLinearOp comp_op;
    memset(&comp_op, 0, sizeof(comp_op));
    comp_op.kind = ZC_OP_VQ05;
    comp_op.rows = BENCH_M;
    comp_op.cols = BENCH_N;
    comp_op.base.vq05 = vq_mat;
    comp_op.residual = &res_m;

    double t0, t1, fp32_us;

    /* 1. FP32 baseline */
    for (int i = 0; i < warmup; ++i) bench_fp32_gemv(g_fp32_w, g_x, g_y, BENCH_M, BENCH_N);
    t0 = now_sec();
    for (int i = 0; i < iters; ++i) {
        bench_fp32_gemv(g_fp32_w, g_x, g_y, BENCH_M, BENCH_N);
        g_bench_sink += g_y[i & 1023];
    }
    t1 = now_sec();
    fp32_us = (t1 - t0) * 1e6 / (double)iters;
    print_bench_row("FP32 dense (baseline)", sizeof(g_fp32_w), sizeof(g_fp32_w), fp32_us, fp32_us);

    /* 2. u4 group-32 baseline */
    for (int i = 0; i < warmup; ++i) bench_u4_gemv(g_x, g_y, BENCH_M, BENCH_N);
    t0 = now_sec();
    for (int i = 0; i < iters; ++i) {
        bench_u4_gemv(g_x, g_y, BENCH_M, BENCH_N);
        g_bench_sink += g_y[i & 1023];
    }
    t1 = now_sec();
    print_bench_row(
        "u4 group-32 (ref)",
        sizeof(g_u4_q) + sizeof(g_u4_scales) + sizeof(g_u4_zeros),
        sizeof(g_u4_q),
        (t1 - t0) * 1e6 / (double)iters,
        fp32_us
    );

    /* 3. FP4 E2M1 Blackwell */
    for (int i = 0; i < warmup; ++i) zc_fp4_gemv(&fp4_mat, g_x, g_y);
    t0 = now_sec();
    for (int i = 0; i < iters; ++i) {
        zc_fp4_gemv(&fp4_mat, g_x, g_y);
        g_bench_sink += g_y[i & 1023];
    }
    t1 = now_sec();
    print_bench_row(
        "FP4 E2M1 Blackwell",
        sizeof(g_fp4_packed) + sizeof(g_fp4_scales),
        sizeof(g_fp4_packed),
        (t1 - t0) * 1e6 / (double)iters,
        fp32_us
    );

    /* 4. BitNet 1.58-bit */
    for (int i = 0; i < warmup; ++i) zc_bitnet158_gemv(&bn_mat, g_x, g_y);
    t0 = now_sec();
    for (int i = 0; i < iters; ++i) {
        zc_bitnet158_gemv(&bn_mat, g_x, g_y);
        g_bench_sink += g_y[i & 1023];
    }
    t1 = now_sec();
    print_bench_row(
        "BitNet 1.58-bit (0-fmul)",
        sizeof(g_bn_packed) + sizeof(g_bn_scales),
        sizeof(g_bn_packed),
        (t1 - t0) * 1e6 / (double)iters,
        fp32_us
    );

    /* 5. VQ 0.5-bit */
    for (int i = 0; i < warmup; ++i) zc_vq05_gemv(&vq_mat, g_x, g_y);
    t0 = now_sec();
    for (int i = 0; i < iters; ++i) {
        zc_vq05_gemv(&vq_mat, g_x, g_y);
        g_bench_sink += g_y[i & 1023];
    }
    t1 = now_sec();
    print_bench_row(
        "VQ 0.5-bit (256x16 CB)",
        sizeof(g_vq_idx) + sizeof(g_vq_cb) + sizeof(g_vq_scales),
        sizeof(g_vq_idx),
        (t1 - t0) * 1e6 / (double)iters,
        fp32_us
    );

    /* 6. LittleBit C=1 r=128 (0.25 bpw, f32) */
    for (int i = 0; i < warmup; ++i) {
        zc_littlebit_gemv_f32(&lb1_mat, g_x, g_y, g_scratch, sizeof(g_scratch) / sizeof(g_scratch[0]));
    }
    t0 = now_sec();
    for (int i = 0; i < iters; ++i) {
        zc_littlebit_gemv_f32(&lb1_mat, g_x, g_y, g_scratch, sizeof(g_scratch) / sizeof(g_scratch[0]));
        g_bench_sink += g_y[i & 1023];
    }
    t1 = now_sec();
    print_bench_row(
        "LittleBit C=1 r=128 f32",
        zc_littlebit_storage_bytes(&lb1_mat),
        zc_littlebit_binary_bits(&lb1_mat) / 8u,
        (t1 - t0) * 1e6 / (double)iters,
        fp32_us
    );

    /* 7. LittleBit-2 C=2 r=128 (0.50 bpw, f32) */
    for (int i = 0; i < warmup; ++i) {
        zc_littlebit_gemv_f32(&lb2_mat, g_x, g_y, g_scratch, sizeof(g_scratch) / sizeof(g_scratch[0]));
    }
    t0 = now_sec();
    for (int i = 0; i < iters; ++i) {
        zc_littlebit_gemv_f32(&lb2_mat, g_x, g_y, g_scratch, sizeof(g_scratch) / sizeof(g_scratch[0]));
        g_bench_sink += g_y[i & 1023];
    }
    t1 = now_sec();
    print_bench_row(
        "LittleBit-2 C=2 r=128 f32",
        zc_littlebit_storage_bytes(&lb2_mat),
        zc_littlebit_binary_bits(&lb2_mat) / 8u,
        (t1 - t0) * 1e6 / (double)iters,
        fp32_us
    );

    /* 8. LittleBit C=1 r=128 (XNOR+popcnt 1-bit act) */
    for (int i = 0; i < warmup; ++i) {
        zc_littlebit_gemv_xnor_popcnt(&lb1_mat, &xv_1b, g_y, g_scratch, sizeof(g_scratch) / sizeof(g_scratch[0]));
    }
    t0 = now_sec();
    for (int i = 0; i < iters; ++i) {
        zc_littlebit_gemv_xnor_popcnt(&lb1_mat, &xv_1b, g_y, g_scratch, sizeof(g_scratch) / sizeof(g_scratch[0]));
        g_bench_sink += g_y[i & 1023];
    }
    t1 = now_sec();
    print_bench_row(
        "LittleBit C=1 XNOR-1b",
        zc_littlebit_storage_bytes(&lb1_mat),
        zc_littlebit_binary_bits(&lb1_mat) / 8u,
        (t1 - t0) * 1e6 / (double)iters,
        fp32_us
    );

    /* 9. LittleBit-2 C=2 r=128 (XNOR+popcnt 4-bit bit-sliced act) */
    for (int i = 0; i < warmup; ++i) {
        zc_littlebit_gemv_xnor_popcnt(&lb2_mat, &xv_4b, g_y, g_scratch, sizeof(g_scratch) / sizeof(g_scratch[0]));
    }
    t0 = now_sec();
    for (int i = 0; i < iters; ++i) {
        zc_littlebit_gemv_xnor_popcnt(&lb2_mat, &xv_4b, g_y, g_scratch, sizeof(g_scratch) / sizeof(g_scratch[0]));
        g_bench_sink += g_y[i & 1023];
    }
    t1 = now_sec();
    print_bench_row(
        "LittleBit-2 C=2 XNOR-4b",
        zc_littlebit_storage_bytes(&lb2_mat),
        zc_littlebit_binary_bits(&lb2_mat) / 8u,
        (t1 - t0) * 1e6 / (double)iters,
        fp32_us
    );

    /* 10. Composable ZcLinearOp: VQ 0.5-bit + LittleBit rank-32 residual */
    for (int i = 0; i < warmup; ++i) {
        zc_linear_op_apply(&comp_op, g_x, g_y, g_scratch, sizeof(g_scratch) / sizeof(g_scratch[0]));
    }
    t0 = now_sec();
    for (int i = 0; i < iters; ++i) {
        zc_linear_op_apply(&comp_op, g_x, g_y, g_scratch, sizeof(g_scratch) / sizeof(g_scratch[0]));
        g_bench_sink += g_y[i & 1023];
    }
    t1 = now_sec();
    print_bench_row(
        "ZcLinearOp VQ05+LB-r32",
        sizeof(g_vq_idx) + sizeof(g_vq_cb) + sizeof(g_vq_scales) + zc_littlebit_storage_bytes(&res_m),
        sizeof(g_vq_idx) + zc_littlebit_binary_bits(&res_m) / 8u,
        (t1 - t0) * 1e6 / (double)iters,
        fp32_us
    );
}

/* ============================================================================
 * Wave 2 Tests & Benchmarks:
 *   Test 7: BITCOS (2026) sparse ternary format (2 - z bpw, branchless p - 2n)
 *   Test 8: T-MAC register-tiled K -> N -> M LUT-GEMV (vqtbl1q / pshufb)
 *   Test 9: LittleBit-2 tri-scale + orthogonal Hadamard / Joint-ITQ rotation
 * ============================================================================ */

static int8_t      g_w2_tern[BENCH_M * BENCH_N];
static uint8_t     g_w2_bitcos_p50[BENCH_M * (BENCH_N / 8u)];
static uint8_t     g_w2_bitcos_s50[BENCH_M * (BENCH_N / 8u)];
static ZcBitcosRow g_w2_bitcos_rows50[BENCH_M];
static uint8_t     g_w2_bitcos_p75[BENCH_M * (BENCH_N / 8u)];
static uint8_t     g_w2_bitcos_s75[BENCH_M * (BENCH_N / 8u)];
static ZcBitcosRow g_w2_bitcos_rows75[BENCH_M];
static uint8_t     g_w2_tmac_packed[(BENCH_N / 4u) * BENCH_M];
static float       g_w2_tmac_scales[BENCH_M];

static float vec_cos_sim_f32(const float *a, const float *b, uint32_t n) {
    float dot = 0.0f, na = 0.0f, nb = 0.0f;
    for (uint32_t i = 0u; i < n; ++i) {
        dot += a[i] * b[i];
        na  += a[i] * a[i];
        nb  += b[i] * b[i];
    }
    if (na <= 1e-30f || nb <= 1e-30f) {
        return (na <= 1e-30f && nb <= 1e-30f) ? 1.0f : 0.0f;
    }
    return dot / (zc_subbit_sqrtf(na) * zc_subbit_sqrtf(nb));
}

static void test_wave2_bitcos(void) {
    const uint32_t test_cols[] = {1u, 5u, 7u, 8u, 9u, 13u, 64u, 129u, 257u};
    static int8_t  w_in[257u];
    static int8_t  w_out[257u];
    static uint8_t p_buf[33u];
    static uint8_t s_buf[33u];
    static float   x_vec[257u];

    /* 1. All-zero, all-+1, all--1, and random densities across non-multiple-of-8 widths */
    for (size_t di = 0u; di < sizeof(test_cols) / sizeof(test_cols[0]); ++di) {
        uint32_t cols = test_cols[di];
        for (uint32_t j = 0u; j < cols; ++j) {
            x_vec[j] = rng_uniform_f32(-2.0f, 2.0f);
        }
        for (uint32_t mode = 0u; mode < 5u; ++mode) {
            uint32_t expected_nnz = 0u;
            for (uint32_t j = 0u; j < cols; ++j) {
                if (mode == 0u) {
                    w_in[j] = 0;
                } else if (mode == 1u) {
                    w_in[j] = 1;
                } else if (mode == 2u) {
                    w_in[j] = -1;
                } else if (mode == 3u) {
                    /* ~50% zeros */
                    uint64_t r = rng_next_u64() & 3u;
                    w_in[j] = (r == 0u) ? 1 : ((r == 1u) ? -1 : 0);
                } else {
                    /* ~75% zeros */
                    uint64_t r = rng_next_u64() & 7u;
                    w_in[j] = (r == 0u) ? 1 : ((r == 1u) ? -1 : 0);
                }
                if (w_in[j] != 0) {
                    expected_nnz += 1u;
                }
            }

            ZcBitcosRow row;
            float sc = (mode == 0u) ? 1.0f : rng_uniform_f32(0.25f, 1.75f);
            assert(zc_bitcos_pack(w_in, cols, sc, p_buf, s_buf, &row) == ZC_SUBBIT_OK);
            assert(row.nnz == expected_nnz);
            assert(zc_bitcos_payload_bits(cols, row.nnz) == ((size_t)2u * (size_t)cols - (size_t)(cols - expected_nnz)));

            memset(w_out, 42, sizeof(w_out));
            assert(zc_bitcos_unpack(&row, w_out) == ZC_SUBBIT_OK);
            for (uint32_t j = 0u; j < cols; ++j) {
                assert(w_out[j] == w_in[j]);
            }

            float got = zc_bitcos_dot_f32(&row, x_vec);
            float ref = 0.0f;
            for (uint32_t j = 0u; j < cols; ++j) {
                ref += (float)w_in[j] * x_vec[j];
            }
            ref *= sc;
            assert(abs_f32(got - ref) <= (1e-4f + 1e-5f * abs_f32(ref)));
        }
    }

    /* 2. Exact integer inputs -> 100% bit-exact GEMV */
    {
        const uint32_t rows = 16u;
        const uint32_t cols = 131u;
        static uint8_t     p_mat[16u * 17u];
        static uint8_t     s_mat[16u * 17u];
        static ZcBitcosRow row_arr[16u];
        static float       x_int[131u];
        static float       y_got[16u];
        static float       y_ref[16u];
        for (uint32_t j = 0u; j < cols; ++j) {
            x_int[j] = (float)((int32_t)(rng_next_u64() % 11u) - 5);
        }
        for (uint32_t r = 0u; r < rows; ++r) {
            int8_t wt[131u];
            float acc = 0.0f;
            for (uint32_t j = 0u; j < cols; ++j) {
                uint64_t v = rng_next_u64() % 5u;
                wt[j] = (v == 0u) ? 1 : ((v == 1u) ? -1 : 0); /* 60% zeros -> 1.40 bpw! */
                acc += (float)wt[j] * x_int[j];
            }
            assert(zc_bitcos_pack(wt, cols, 1.0f, p_mat + r * 17u, s_mat + r * 17u, &row_arr[r]) == ZC_SUBBIT_OK);
            y_ref[r] = acc;
        }
        assert(zc_bitcos_gemv_f32(row_arr, rows, x_int, y_got) == ZC_SUBBIT_OK);
        for (uint32_t r = 0u; r < rows; ++r) {
            assert(y_got[r] == y_ref[r]);
        }
    }

    /* 3. Verify BITCOS strictly beats 1.625 bpw at z = 0.50 (1.50 bpw) and z = 0.75 (1.25 bpw) */
    {
        size_t bits_z50 = zc_bitcos_payload_bits(1024u, 512u);
        size_t bits_z75 = zc_bitcos_payload_bits(1024u, 256u);
        assert(bits_z50 * 8u < 13u * 1024u);
        assert(bits_z50 * 5u < 8u * 1024u);
        assert(bits_z75 == 1280u); /* exact 1.25 bpw */
    }

    printf("[PASS] Test 7: BITCOS (2026) sparse ternary (exact pack/unpack, 2-z bpw < 1.625, bit-exact GEMV)\n");
}

static void test_wave2_tmac(void) {
    const uint32_t dims[][2] = {
        {1u, 1u}, {7u, 13u}, {16u, 32u}, {33u, 65u}, {64u, 256u}
    };
    static int8_t  w_tern[64u * 256u];
    static uint8_t packed[64u * 64u];
    static float   scales[64u];
    static float   x_batch[4u * 256u];
    static float   y_got[4u * 64u];
    static float   y_ref[4u * 64u];

    for (size_t di = 0u; di < sizeof(dims) / sizeof(dims[0]); ++di) {
        uint32_t rows = dims[di][0];
        uint32_t cols = dims[di][1];
        for (uint32_t i = 0u; i < rows * cols; ++i) {
            int32_t v = (int32_t)(rng_next_u64() % 3u) - 1;
            w_tern[i] = (int8_t)v;
        }
        for (uint32_t r = 0u; r < rows; ++r) {
            scales[r] = rng_uniform_f32(0.5f, 1.5f);
        }
        for (uint32_t i = 0u; i < 4u * cols; ++i) {
            x_batch[i] = rng_uniform_f32(-1.5f, 1.5f);
        }

        ZcTmacI2Matrix mat;
        assert(zc_tmac_i2_pack(w_tern, rows, cols, scales, packed, &mat) == ZC_SUBBIT_OK);

        /* Single-vector GEMV (N = 1) */
        assert(zc_tmac_gemv_i2_f32(&mat, x_batch, y_got) == ZC_SUBBIT_OK);
        for (uint32_t r = 0u; r < rows; ++r) {
            float acc = 0.0f;
            for (uint32_t c = 0u; c < cols; ++c) {
                acc += (float)w_tern[(size_t)r * cols + c] * x_batch[c];
            }
            y_ref[r] = acc * scales[r];
        }
        assert(rel_err_vec(y_got, y_ref, rows) < 0.025f);
        if (rows >= 16u) {
            assert(vec_cos_sim_f32(y_got, y_ref, rows) > 0.999f);
        }

        /* Multi-vector GEMM (K -> N -> M with N = 4) */
        assert(zc_tmac_gemm_i2_f32(&mat, x_batch, 4u, y_got) == ZC_SUBBIT_OK);
        for (uint32_t bn = 0u; bn < 4u; ++bn) {
            const float *xn = x_batch + (size_t)bn * cols;
            float       *yr = y_ref + (size_t)bn * rows;
            for (uint32_t r = 0u; r < rows; ++r) {
                float acc = 0.0f;
                for (uint32_t c = 0u; c < cols; ++c) {
                    acc += (float)w_tern[(size_t)r * cols + c] * xn[c];
                }
                yr[r] = acc * scales[r];
            }
            assert(rel_err_vec(y_got + (size_t)bn * rows, yr, rows) < 0.025f);
        }
    }

    printf("[PASS] Test 8: T-MAC register-tiled K->N->M LUT-GEMV/GEMM (cos_sim > 0.999, rel_err < 0.025)\n");
}

static void test_wave2_littlebit2_hadamard_itq(void) {
    /* 1. Verify normalized FWHT exact involution & norm preservation */
    const uint32_t pow2s[] = {1u, 2u, 4u, 8u, 16u, 32u, 64u};
    float v_orig[64u];
    float v_work[64u];
    for (size_t pi = 0u; pi < sizeof(pow2s) / sizeof(pow2s[0]); ++pi) {
        uint32_t n = pow2s[pi];
        float norm_before = 0.0f;
        for (uint32_t i = 0u; i < n; ++i) {
            v_orig[i] = rng_uniform_f32(-2.0f, 2.0f);
            v_work[i] = v_orig[i];
            norm_before += v_orig[i] * v_orig[i];
        }
        assert(zc_littlebit2_fwht_f32(v_work, n) == ZC_SUBBIT_OK);
        float norm_mid = 0.0f;
        for (uint32_t i = 0u; i < n; ++i) {
            norm_mid += v_work[i] * v_work[i];
        }
        assert(abs_f32(norm_mid - norm_before) < (1e-4f + 1e-4f * norm_before));
        assert(zc_littlebit2_fwht_f32(v_work, n) == ZC_SUBBIT_OK);
        assert(rel_err_vec(v_work, v_orig, n) < 1e-4f);
    }

    /* 2. Pack a structured 128x128 matrix with C=1 (0.25 bpw) and C=2 (0.50 bpw), rank=16 */
    const uint32_t m = 128u;
    const uint32_t n = 128u;
    const uint32_t r = 16u;
    static float    w_true[128u * 128u];
    static float    u_gt[128u * 8u];
    static float    v_gt[8u * 128u];
    static float    x_vec[128u];
    static float    y_true[128u];
    static float    y_lb1[128u];
    static float    y_lb2[128u];
    static uint64_t b1_buf[2u * 128u * 1u];
    static uint64_t b2_buf[2u * 16u * 2u];
    static float    sr_buf[2u * 128u];
    static float    sz_buf[2u * 16u];
    static float    sc_buf[2u * 128u];
    static ZcLittleBitFactor fac_buf[2u];
    static float    pack_scratch[128u * 128u + 128u * 16u + 16u * 128u + 128u + 128u + 16u];
    static float    gemv_scratch[128u + 16u];

    for (uint32_t i = 0u; i < m * 8u; ++i) { u_gt[i] = rng_uniform_f32(-1.0f, 1.0f); }
    for (uint32_t i = 0u; i < 8u * n; ++i) { v_gt[i] = rng_uniform_f32(-1.0f, 1.0f); }
    for (uint32_t i = 0u; i < m; ++i) {
        for (uint32_t j = 0u; j < n; ++j) {
            float acc = 0.0f;
            for (uint32_t k = 0u; k < 8u; ++k) {
                acc += u_gt[(size_t)i * 8u + k] * v_gt[(size_t)k * n + j];
            }
            w_true[(size_t)i * n + j] = acc;
        }
    }
    for (uint32_t j = 0u; j < n; ++j) {
        x_vec[j] = rng_uniform_f32(-1.0f, 1.0f);
    }
    for (uint32_t i = 0u; i < m; ++i) {
        float acc = 0.0f;
        for (uint32_t j = 0u; j < n; ++j) {
            acc += w_true[(size_t)i * n + j] * x_vec[j];
        }
        y_true[i] = acc;
    }

    ZcLittleBitMatrix mat1, mat2;
    size_t p_scr_len = sizeof(pack_scratch) / sizeof(pack_scratch[0]);
    assert(p_scr_len >= zc_littlebit2_pack_scratch_floats(m, n, r));

    assert(zc_littlebit2_pack(w_true, m, n, r, 1u, b1_buf, b2_buf, sr_buf, sz_buf, sc_buf,
                              fac_buf, &mat1, pack_scratch, p_scr_len) == ZC_SUBBIT_OK);
    assert(zc_littlebit2_gemv_f32(&mat1, x_vec, y_lb1, gemv_scratch, 144u) == ZC_SUBBIT_OK);
    float cos1 = vec_cos_sim_f32(y_lb1, y_true, m);
    double bpw1 = (double)zc_littlebit_binary_bits(&mat1) / (double)(m * n);

    assert(zc_littlebit2_pack(w_true, m, n, r, 2u, b1_buf, b2_buf, sr_buf, sz_buf, sc_buf,
                              fac_buf, &mat2, pack_scratch, p_scr_len) == ZC_SUBBIT_OK);
    assert(zc_littlebit2_gemv_f32(&mat2, x_vec, y_lb2, gemv_scratch, 144u) == ZC_SUBBIT_OK);
    float cos2 = vec_cos_sim_f32(y_lb2, y_true, m);
    double bpw2 = (double)zc_littlebit_binary_bits(&mat2) / (double)(m * n);

    assert(bpw1 > 0.1 && bpw1 <= 0.30);
    assert(bpw2 > 0.4 && bpw2 <= 0.55);
    assert(cos1 > 0.72f);
    assert(cos2 > cos1);
    assert(cos2 > 0.85f);

    printf("[PASS] Test 9: LittleBit-2 tri-scale + Hadamard/Joint-ITQ (C=1 %.2f bpw cos=%.4f -> C=2 %.2f bpw cos=%.4f, 0 rot overhead)\n",
           bpw1, (double)cos1, bpw2, (double)cos2);
}

static void run_wave2_benchmarks(void) {
#if defined(ZC_SUBBIT_FAST_SAN)
    const int warmup = 2;
    const int iters  = 6;
#else
    const int warmup = 10;
    const int iters  = 80;
#endif
    /* Build 1024x1024 ternary weights at z=0.50 (50% zeros) and z=0.75 (75% zeros) */
    size_t total_nnz50 = 0u;
    size_t total_nnz75 = 0u;
    for (uint32_t r = 0u; r < BENCH_M; ++r) {
        g_w2_tmac_scales[r] = 0.25f;
        int8_t *wrow = g_w2_tern + (size_t)r * BENCH_N;
        for (uint32_t c = 0u; c < BENCH_N; ++c) {
            uint64_t v = rng_next_u64() & 3u;
            wrow[c] = (v == 0u) ? 1 : ((v == 1u) ? -1 : 0); /* 50% zeros */
        }
        assert(zc_bitcos_pack(wrow, BENCH_N, 0.25f,
                              g_w2_bitcos_p50 + (size_t)r * (BENCH_N / 8u),
                              g_w2_bitcos_s50 + (size_t)r * (BENCH_N / 8u),
                              &g_w2_bitcos_rows50[r]) == ZC_SUBBIT_OK);
        total_nnz50 += g_w2_bitcos_rows50[r].nnz;
    }

    ZcTmacI2Matrix tmac_mat;
    assert(zc_tmac_i2_pack(g_w2_tern, BENCH_M, BENCH_N, g_w2_tmac_scales, g_w2_tmac_packed, &tmac_mat) == ZC_SUBBIT_OK);

    /* Pack 5-trit BitNet-1.58b on identical z=0.50 ternary matrix for apples-to-apples comparison */
    for (uint32_t r = 0u; r < BENCH_M; ++r) {
        const int8_t *wrow = g_w2_tern + (size_t)r * BENCH_N;
        uint8_t *dst = g_bn_packed + (size_t)r * zc_bitnet158_row_bytes(BENCH_N);
        g_bn_scales[r] = 0.25f;
        for (uint32_t b = 0u; b < zc_bitnet158_row_bytes(BENCH_N); ++b) {
            uint32_t base = b * 5u;
            int8_t w5[5] = {0, 0, 0, 0, 0};
            for (uint32_t k = 0u; k < 5u && (base + k) < BENCH_N; ++k) {
                w5[k] = wrow[base + k];
            }
            dst[b] = zc_bitnet158_pack_ternary5(w5[0], w5[1], w5[2], w5[3], w5[4]);
        }
    }
    ZcBitNet158Matrix bn_mat = {
        g_bn_packed, g_bn_scales, BENCH_M, BENCH_N, zc_bitnet158_row_bytes(BENCH_N)
    };

    /* z=0.75 sparse ternary matrix */
    for (uint32_t r = 0u; r < BENCH_M; ++r) {
        int8_t *wrow = g_w2_tern + (size_t)r * BENCH_N;
        for (uint32_t c = 0u; c < BENCH_N; ++c) {
            uint64_t v = rng_next_u64() & 7u;
            wrow[c] = (v == 0u) ? 1 : ((v == 1u) ? -1 : 0); /* 75% zeros */
        }
        assert(zc_bitcos_pack(wrow, BENCH_N, 0.25f,
                              g_w2_bitcos_p75 + (size_t)r * (BENCH_N / 8u),
                              g_w2_bitcos_s75 + (size_t)r * (BENCH_N / 8u),
                              &g_w2_bitcos_rows75[r]) == ZC_SUBBIT_OK);
        total_nnz75 += g_w2_bitcos_rows75[r].nnz;
    }

    double t0, t1;
    for (int i = 0; i < warmup; ++i) { (void)zc_bitnet158_gemv(&bn_mat, g_x, g_y); }
    t0 = now_sec();
    for (int i = 0; i < iters; ++i) {
        (void)zc_bitnet158_gemv(&bn_mat, g_x, g_y);
        g_bench_sink += g_y[i & 1023];
    }
    t1 = now_sec();
    double bn_us = (t1 - t0) * 1e6 / (double)iters;

    for (int i = 0; i < warmup; ++i) { (void)zc_tmac_gemv_i2_f32(&tmac_mat, g_x, g_y); }
    t0 = now_sec();
    for (int i = 0; i < iters; ++i) {
        (void)zc_tmac_gemv_i2_f32(&tmac_mat, g_x, g_y);
        g_bench_sink += g_y[i & 1023];
    }
    t1 = now_sec();
    double tmac_us = (t1 - t0) * 1e6 / (double)iters;

    for (int i = 0; i < warmup; ++i) { (void)zc_bitcos_gemv_f32(g_w2_bitcos_rows50, BENCH_M, g_x, g_y); }
    t0 = now_sec();
    for (int i = 0; i < iters; ++i) {
        (void)zc_bitcos_gemv_f32(g_w2_bitcos_rows50, BENCH_M, g_x, g_y);
        g_bench_sink += g_y[i & 1023];
    }
    t1 = now_sec();
    double bc50_us = (t1 - t0) * 1e6 / (double)iters;

    for (int i = 0; i < warmup; ++i) { (void)zc_bitcos_gemv_f32(g_w2_bitcos_rows75, BENCH_M, g_x, g_y); }
    t0 = now_sec();
    for (int i = 0; i < iters; ++i) {
        (void)zc_bitcos_gemv_f32(g_w2_bitcos_rows75, BENCH_M, g_x, g_y);
        g_bench_sink += g_y[i & 1023];
    }
    t1 = now_sec();
    double bc75_us = (t1 - t0) * 1e6 / (double)iters;

    double w_cnt     = (double)BENCH_M * (double)BENCH_N;
    double bn_bpw    = ((double)BENCH_M * (double)zc_bitnet158_row_bytes(BENCH_N) * 8.0) / w_cnt;
    double tmac_bpw  = ((double)zc_tmac_i2_packed_bytes(BENCH_M, BENCH_N) * 8.0) / w_cnt;
    double bc50_bpw  = ((double)((size_t)BENCH_M * (size_t)BENCH_N + total_nnz50)) / w_cnt;
    double bc75_bpw  = ((double)((size_t)BENCH_M * (size_t)BENCH_N + total_nnz75)) / w_cnt;

    assert(bc50_bpw < bn_bpw);
    assert(bc75_bpw < bc50_bpw);

    printf("BENCH_W2|5-trit BitNet158 (ref)|%.3f bpw|%.2f us|1.00x|1024x1024 z=0.50\n",
           bn_bpw, bn_us);
    printf("BENCH_W2|T-MAC I2_S LUT-GEMV|%.3f bpw|%.2f us|%.2fx|K->N->M SIMD reg LUT\n",
           tmac_bpw, tmac_us, bn_us / (tmac_us > 1e-6 ? tmac_us : 1e-6));
    printf("BENCH_W2|BITCOS z=0.50|%.3f bpw|%.2f us|%.2fx|beats 5-trit (%.3f < %.3f bpw)\n",
           bc50_bpw, bc50_us, bn_us / (bc50_us > 1e-6 ? bc50_us : 1e-6), bc50_bpw, bn_bpw);
    printf("BENCH_W2|BITCOS z=0.75|%.3f bpw|%.2f us|%.2fx|beats 5-trit (%.3f < %.3f bpw)\n",
           bc75_bpw, bc75_us, bn_us / (bc75_us > 1e-6 ? bc75_us : 1e-6), bc75_bpw, bn_bpw);
}

static void test_wave3_butterfly_and_monarch(void) {
    /* 1. ButterflyQuant Givens: exact match to normalized FWHT at theta=pi/4 + exact L2 norm & inverse at arbitrary angles */
    float x[16], y_fwht[16], y_bf[16];
    float cos_t[4 * 8], sin_t[4 * 8];
    const float inv_sq2 = 0.7071067811865475f;
    for (uint32_t i = 0u; i < 16u; ++i) {
        x[i] = (float)((int)i - 7) * 0.25f;
        y_fwht[i] = x[i];
        y_bf[i] = x[i];
    }
    for (uint32_t k = 0u; k < 32u; ++k) {
        cos_t[k] = inv_sq2;
        sin_t[k] = inv_sq2;
    }
    assert(zc_littlebit2_fwht_f32(y_fwht, 16u) == ZC_SUBBIT_OK);
    assert(zc_butterfly_givens_f32(y_bf, 16u, cos_t, sin_t) == ZC_SUBBIT_OK);
    for (uint32_t i = 0u; i < 16u; ++i) {
        float diff = y_fwht[i] - y_bf[i];
        assert((diff < 0.0f ? -diff : diff) < 1e-5f);
    }
    assert(zc_butterfly_givens_inv_f32(y_bf, 16u, cos_t, sin_t) == ZC_SUBBIT_OK);
    for (uint32_t i = 0u; i < 16u; ++i) {
        float diff = y_bf[i] - x[i];
        assert((diff < 0.0f ? -diff : diff) < 1e-5f);
    }

    /* Arbitrary non-pi/4 angles via exact Pythagorean Givens pairs: c^2 + s^2 == 1 */
    for (uint32_t k = 0u; k < 32u; ++k) {
        float t = 0.15f + 0.04f * (float)k;
        float denom = 1.0f + t * t;
        cos_t[k] = (1.0f - t * t) / denom;
        sin_t[k] = (2.0f * t) / denom;
    }
    double norm_in = 0.0, norm_out = 0.0;
    for (uint32_t i = 0u; i < 16u; ++i) {
        y_bf[i] = x[i];
        norm_in += (double)x[i] * (double)x[i];
    }
    assert(zc_butterfly_givens_f32(y_bf, 16u, cos_t, sin_t) == ZC_SUBBIT_OK);
    for (uint32_t i = 0u; i < 16u; ++i) {
        norm_out += (double)y_bf[i] * (double)y_bf[i];
    }
    {
        double ndiff = norm_in - norm_out;
        assert((ndiff < 0.0 ? -ndiff : ndiff) < 1e-4);
    }
    assert(zc_butterfly_givens_inv_f32(y_bf, 16u, cos_t, sin_t) == ZC_SUBBIT_OK);
    for (uint32_t i = 0u; i < 16u; ++i) {
        float diff = y_bf[i] - x[i];
        assert((diff < 0.0f ? -diff : diff) < 1e-5f);
    }

    /* 2. Monarch / Kronecker Orthogonal Transform on non-power-of-2 n = 12 * 16 = 192 */
    const uint32_t n1 = 12u, n2 = 16u, n = n1 * n2;
    float b1[12 * 12], b2[16 * 16];
    float mv[192], mv_orig[192], scratch[192];
    /* Build orthogonal Householder-like blocks: H = I - 2 * u * u^T / ||u||^2 */
    for (uint32_t d = 0u; d < 2u; ++d) {
        uint32_t sz = (d == 0u) ? n1 : n2;
        float *dst = (d == 0u) ? b1 : b2;
        float u_vec[16];
        double uu = 0.0;
        for (uint32_t i = 0u; i < sz; ++i) {
            u_vec[i] = (float)(i + 1u) * (d == 0u ? 0.3f : -0.2f);
            uu += (double)u_vec[i] * (double)u_vec[i];
        }
        for (uint32_t r = 0u; r < sz; ++r) {
            for (uint32_t c = 0u; c < sz; ++c) {
                dst[r * sz + c] = ((r == c) ? 1.0f : 0.0f) -
                                  (float)(2.0 * (double)u_vec[r] * (double)u_vec[c] / uu);
            }
        }
    }
    double m_norm_in = 0.0, m_norm_out = 0.0;
    for (uint32_t i = 0u; i < n; ++i) {
        mv_orig[i] = (i == 0u) ? 50.0f : ((float)((int)(i % 13u) - 6) * 0.1f);
        mv[i] = mv_orig[i];
        m_norm_in += (double)mv_orig[i] * (double)mv_orig[i];
    }
    assert(zc_monarch_ortho_f32(mv, n1, n2, b1, b2, 1, 1, scratch, n) == ZC_SUBBIT_OK);
    for (uint32_t i = 0u; i < n; ++i) {
        m_norm_out += (double)mv[i] * (double)mv[i];
    }
    {
        double mdiff = m_norm_in - m_norm_out;
        assert((mdiff < 0.0 ? -mdiff : mdiff) < 1e-2);
    }
    assert(zc_monarch_inv_f32(mv, n1, n2, b1, b2, 1, 1, scratch, n) == ZC_SUBBIT_OK);
    for (uint32_t i = 0u; i < n; ++i) {
        float diff = mv[i] - mv_orig[i];
        assert((diff < 0.0f ? -diff : diff) < 1e-4f);
    }
    printf("[PASS] Test 10: Wave 3 ButterflyQuant Givens (n=16) + Monarch Kronecker (n=192 non-2^k) exact L2 & inverse\n");
}

int main(void) {
    printf("=== ZC Sub-1-Bit & Algebraic Operator Codec Test & Benchmark Suite ===\n");
    test_popcnt64();
    test_bitnet158();
    test_fp4_e2m1();
    test_vq05();
    test_littlebit_and_xnor();
    test_composable_linear_op();
    test_wave2_bitcos();
    test_wave2_tmac();
    test_wave2_littlebit2_hadamard_itq();
    test_wave3_butterfly_and_monarch();
    run_benchmarks();
    run_wave2_benchmarks();
    printf("[ALL PASS] Sub-1-Bit & Algebraic Operator Codec tests & benchmarks passed.\n");
    return 0;
}
