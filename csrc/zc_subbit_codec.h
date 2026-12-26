/*
 * ZC Future-Proof Generalized Sub-1-Bit & Algebraic Operator Codec Engine
 * (`csrc/zc_subbit_codec.h`)
 *
 * Strictly ISO C11 header-only runtime:
 *   - ZERO dynamic heap allocation (0 malloc/calloc/realloc/free, 0 <stdlib.h>)
 *   - ZERO POSIX-only headers (portable Linux GCC/Clang, macOS ARM64, Windows MSVC/MinGW)
 *   - ZERO <math.h> / -lm link dependency (self-contained IEEE-754 helpers)
 *   - Portable popcount (__popcnt64 / __builtin_popcountll / SWAR fallback)
 *   - ARM64 NEON + x86-64 AVX2/FMA + strict scalar fallback (-DZC_SUBBIT_FORCE_SCALAR)
 *   - Mechanically certified by `lean4/ZcSubBitCodec.lean` (Lean 4.36.0 Core)
 *
 * Supported Algebraic Operator Modes:
 *   Mode 1: Mixed-Radix BitNet 1.58-bit (`ZcBitNet158Matrix`) — 5 trits/byte (3^5 = 243 <= 256),
 *           add/sub-only GEMV with ZERO floating-point multiplications in the inner loop.
 *   Mode 2: FP4 E2M1 Blackwell (`ZcFp4E2M1Matrix`) — 2 nibbles/byte, 16-entry LUT, 32-elem block scale.
 *   Mode 3: Sub-Bit 0.5-bit Vector Quantization (`ZcVq05Matrix`) — 16 weights/byte via 256x16 codebook.
 *   Mode 4: NanoQuant / LittleBit-2 Factorized Binary Low-Rank (`ZcLittleBitMatrix`) —
 *           W ~= sum_{c=0}^{C-1} diag(s_r) * B1 * diag(s_z) * B2 * diag(s_c),
 *           ZERO materialization of W (O(C * r * (m + n))), supporting both f32 activations
 *           (0 fmul in inner loops) and 1-bit / multi-bit XNOR+popcount activations (64 MACs/word).
 *   Mode 5: Composable Linear Operator Sum (`ZcLinearOp`) — uniform `base + residual` execution.
 */

#ifndef ZCVID_SUBBIT_CODEC_H
#define ZCVID_SUBBIT_CODEC_H

#include <float.h>
#include <limits.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if !defined(ZC_SUBBIT_FORCE_SWAR) && defined(_MSC_VER) && defined(_M_X64)
#  include <intrin.h>
#endif

#if !defined(ZC_SUBBIT_FORCE_SCALAR) && (defined(__aarch64__) || defined(_M_ARM64))
#  if defined(_MSC_VER) && !defined(__clang__)
#    include <arm64_neon.h>
#  else
#    include <arm_neon.h>
#  endif
#  define ZC_SUBBIT_HAS_NEON 1
#else
#  define ZC_SUBBIT_HAS_NEON 0
#endif

#if !defined(ZC_SUBBIT_FORCE_SCALAR) && defined(__AVX2__) && defined(__FMA__)
#  include <immintrin.h>
#  define ZC_SUBBIT_HAS_AVX2 1
#else
#  define ZC_SUBBIT_HAS_AVX2 0
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * Constants & Error Codes
 * ============================================================================ */

#define ZC_SUBBIT_OK              0
#define ZC_SUBBIT_ERR_ARG         (-1)
#define ZC_SUBBIT_ERR_BOUNDS      (-2)
#define ZC_SUBBIT_ERR_SCRATCH     (-3)
#define ZC_SUBBIT_ERR_MODE        (-4)

#define ZC_BITNET158_GROUP_SIZE   5u
#define ZC_BITNET158_LUT_VALID    243u

#define ZC_FP4_BLOCK_SIZE         32u
#define ZC_FP4_LUT_SIZE           16u

#define ZC_VQ05_GROUP_SIZE        16u
#define ZC_VQ05_CODEBOOK_SIZE     256u

/* ============================================================================
 * Portable IEEE-754 & Popcount Helpers (Zero <stdlib.h>, Zero <math.h>)
 * ============================================================================ */

static inline uint32_t zc_subbit_f32_to_u32(float f) {
    uint32_t u = 0u;
    memcpy(&u, &f, sizeof(u));
    return u;
}

static inline float zc_subbit_u32_to_f32(uint32_t u) {
    float f = 0.0f;
    memcpy(&f, &u, sizeof(f));
    return f;
}

static inline float zc_subbit_fabsf(float x) {
    return zc_subbit_u32_to_f32(zc_subbit_f32_to_u32(x) & 0x7FFFFFFFu);
}

/* Portable 64-bit SWAR population count (branchless, zero intrinsics required). */
static inline uint32_t zc_subbit_popcnt64_swar(uint64_t x) {
    x = x - ((x >> 1u) & 0x5555555555555555ULL);
    x = (x & 0x3333333333333333ULL) + ((x >> 2u) & 0x3333333333333333ULL);
    x = (x + (x >> 4u)) & 0x0F0F0F0F0F0F0F0FULL;
    return (uint32_t)((x * 0x0101010101010101ULL) >> 56u);
}

/* Portable hardware-accelerated 64-bit population count with SWAR fallback. */
static inline uint32_t zc_subbit_popcnt64(uint64_t x) {
#if !defined(ZC_SUBBIT_FORCE_SWAR) && defined(_MSC_VER) && defined(_M_X64)
    return (uint32_t)__popcnt64(x);
#elif !defined(ZC_SUBBIT_FORCE_SWAR) && (defined(__GNUC__) || defined(__clang__))
    return (uint32_t)__builtin_popcountll((unsigned long long)x);
#else
    return zc_subbit_popcnt64_swar(x);
#endif
}

/* ============================================================================
 * Mode 1: Mixed-Radix BitNet 1.58-bit (`ZcBitNet158Matrix`)
 *   5 ternary weights {-1, 0, +1} packed into 1 byte (3^5 = 243 <= 256).
 *   Trit encoding: -1 -> 0, 0 -> 1, +1 -> 2.
 *   byte = t0 + 3*t1 + 9*t2 + 27*t3 + 81*t4.
 * ============================================================================ */

typedef struct ZcBitNet158Matrix {
    const uint8_t *packed;    /* rows * row_bytes bytes */
    const float   *row_scale; /* rows floats */
    uint32_t       rows;
    uint32_t       cols;
    uint32_t       row_bytes; /* (cols + 4u) / 5u */
} ZcBitNet158Matrix;

static inline uint32_t zc_bitnet158_row_bytes(uint32_t cols) {
    return (cols + 4u) / 5u;
}

static inline uint8_t zc_bitnet158_weight_to_trit(int8_t w) {
    if (w < 0) {
        return 0u;
    }
    if (w > 0) {
        return 2u;
    }
    return 1u;
}

/* Pack 5 raw trits in {0, 1, 2} into one byte < 243. */
static inline uint8_t zc_bitnet158_pack_trits5(
    uint8_t t0, uint8_t t1, uint8_t t2, uint8_t t3, uint8_t t4
) {
    return (uint8_t)(t0 + 3u * (t1 + 3u * (t2 + 3u * (t3 + 3u * t4))));
}

/* Pack 5 ternary weights in {-1, 0, +1} into one byte < 243. */
static inline uint8_t zc_bitnet158_pack_ternary5(
    int8_t w0, int8_t w1, int8_t w2, int8_t w3, int8_t w4
) {
    return zc_bitnet158_pack_trits5(
        zc_bitnet158_weight_to_trit(w0),
        zc_bitnet158_weight_to_trit(w1),
        zc_bitnet158_weight_to_trit(w2),
        zc_bitnet158_weight_to_trit(w3),
        zc_bitnet158_weight_to_trit(w4)
    );
}

/* Compile-time 256x5 LUT (entries 0..242 exact ternary decode, 243..255 safe zeros). */
static inline const int8_t *zc_bitnet158_lut_row(uint8_t code) {
#define ZC_BN_ROW5(b) { \
    (int8_t)((int)((b) % 3) - 1), \
    (int8_t)((int)(((b) / 3) % 3) - 1), \
    (int8_t)((int)(((b) / 9) % 3) - 1), \
    (int8_t)((int)(((b) / 27) % 3) - 1), \
    (int8_t)((int)(((b) / 81) % 3) - 1) \
}
#define ZC_BN_ROW5_9(base) \
    ZC_BN_ROW5((base) + 0), ZC_BN_ROW5((base) + 1), ZC_BN_ROW5((base) + 2), \
    ZC_BN_ROW5((base) + 3), ZC_BN_ROW5((base) + 4), ZC_BN_ROW5((base) + 5), \
    ZC_BN_ROW5((base) + 6), ZC_BN_ROW5((base) + 7), ZC_BN_ROW5((base) + 8)
#define ZC_BN_ROW5_27(base) \
    ZC_BN_ROW5_9((base) + 0), ZC_BN_ROW5_9((base) + 9), ZC_BN_ROW5_9((base) + 18)
#define ZC_BN_ROW5_81(base) \
    ZC_BN_ROW5_27((base) + 0), ZC_BN_ROW5_27((base) + 27), ZC_BN_ROW5_27((base) + 54)

    static const int8_t table[256][5] = {
        ZC_BN_ROW5_81(0),
        ZC_BN_ROW5_81(81),
        ZC_BN_ROW5_81(162),
        /* 243..255: padded invalid codes decode safely to 0 */
        {0, 0, 0, 0, 0}, {0, 0, 0, 0, 0}, {0, 0, 0, 0, 0}, {0, 0, 0, 0, 0},
        {0, 0, 0, 0, 0}, {0, 0, 0, 0, 0}, {0, 0, 0, 0, 0}, {0, 0, 0, 0, 0},
        {0, 0, 0, 0, 0}, {0, 0, 0, 0, 0}, {0, 0, 0, 0, 0}, {0, 0, 0, 0, 0},
        {0, 0, 0, 0, 0}
    };

#undef ZC_BN_ROW5_81
#undef ZC_BN_ROW5_27
#undef ZC_BN_ROW5_9
#undef ZC_BN_ROW5

    return table[code];
}

/* Unpack 1 mixed-radix byte into 5 ternary weights in {-1, 0, +1}. */
static inline void zc_bitnet158_unpack_ternary5(uint8_t code, int8_t out[5]) {
    const int8_t *row = zc_bitnet158_lut_row(code);
    out[0] = row[0];
    out[1] = row[1];
    out[2] = row[2];
    out[3] = row[3];
    out[4] = row[4];
}

/* Absmean row-wise BitNet 1.58-bit quantization. */
static inline int zc_bitnet158_quantize_matrix(
    const float *w_f32,
    uint32_t rows,
    uint32_t cols,
    uint8_t *out_packed,
    float *out_row_scale
) {
    if (!w_f32 || !out_packed || !out_row_scale || rows == 0u || cols == 0u) {
        return ZC_SUBBIT_ERR_ARG;
    }
    const uint32_t rbytes = zc_bitnet158_row_bytes(cols);
    for (uint32_t i = 0u; i < rows; ++i) {
        const float *wrow = w_f32 + (size_t)i * (size_t)cols;
        uint8_t *prow = out_packed + (size_t)i * (size_t)rbytes;
        float abs_sum = 0.0f;
        for (uint32_t j = 0u; j < cols; ++j) {
            abs_sum += zc_subbit_fabsf(wrow[j]);
        }
        float gamma = abs_sum / (float)cols;
        out_row_scale[i] = gamma;
        if (gamma <= 1e-30f) {
            uint8_t zero_code = zc_bitnet158_pack_ternary5(0, 0, 0, 0, 0);
            memset(prow, (int)zero_code, (size_t)rbytes);
            continue;
        }
        float inv_gamma = 1.0f / gamma;
        for (uint32_t b = 0u; b < rbytes; ++b) {
            uint32_t base = b * 5u;
            int8_t w5[5] = {0, 0, 0, 0, 0};
            for (uint32_t k = 0u; k < 5u; ++k) {
                uint32_t j = base + k;
                if (j < cols) {
                    float v = wrow[j] * inv_gamma;
                    if (v >= 0.5f) {
                        w5[k] = 1;
                    } else if (v <= -0.5f) {
                        w5[k] = -1;
                    } else {
                        w5[k] = 0;
                    }
                }
            }
            prow[b] = zc_bitnet158_pack_ternary5(w5[0], w5[1], w5[2], w5[3], w5[4]);
        }
    }
    return ZC_SUBBIT_OK;
}

static inline int zc_bitnet158_dequantize_row(
    const ZcBitNet158Matrix *mat,
    uint32_t row,
    float *out_f32
) {
    if (!mat || !mat->packed || !mat->row_scale || !out_f32 || row >= mat->rows) {
        return ZC_SUBBIT_ERR_ARG;
    }
    const uint8_t *prow = mat->packed + (size_t)row * (size_t)mat->row_bytes;
    const float scale = mat->row_scale[row];
    for (uint32_t b = 0u; b < mat->row_bytes; ++b) {
        const int8_t *w5 = zc_bitnet158_lut_row(prow[b]);
        uint32_t base = b * 5u;
        for (uint32_t k = 0u; k < 5u && (base + k) < mat->cols; ++k) {
            out_f32[base + k] = (float)w5[k] * scale;
        }
    }
    return ZC_SUBBIT_OK;
}

/* Branchless bitwise masks for BitNet 1.58-bit (0 fmul, 0 branches, 100% IEEE-754 bit-exact). */
static inline const uint32_t *zc_bitnet158_and_mask_row(uint8_t code) {
#define ZC_BN_AND1(t) (((t) == 1) ? 0x00000000u : 0xFFFFFFFFu)
#define ZC_BN_AND5(b) { \
    ZC_BN_AND1((b) % 3), \
    ZC_BN_AND1(((b) / 3) % 3), \
    ZC_BN_AND1(((b) / 9) % 3), \
    ZC_BN_AND1(((b) / 27) % 3), \
    ZC_BN_AND1(((b) / 81) % 3) \
}
#define ZC_BN_AND5_9(base) \
    ZC_BN_AND5((base) + 0), ZC_BN_AND5((base) + 1), ZC_BN_AND5((base) + 2), \
    ZC_BN_AND5((base) + 3), ZC_BN_AND5((base) + 4), ZC_BN_AND5((base) + 5), \
    ZC_BN_AND5((base) + 6), ZC_BN_AND5((base) + 7), ZC_BN_AND5((base) + 8)
#define ZC_BN_AND5_27(base) \
    ZC_BN_AND5_9((base) + 0), ZC_BN_AND5_9((base) + 9), ZC_BN_AND5_9((base) + 18)
#define ZC_BN_AND5_81(base) \
    ZC_BN_AND5_27((base) + 0), ZC_BN_AND5_27((base) + 27), ZC_BN_AND5_27((base) + 54)

    static const uint32_t table[256][5] = {
        ZC_BN_AND5_81(0),
        ZC_BN_AND5_81(81),
        ZC_BN_AND5_81(162),
        {0u, 0u, 0u, 0u, 0u}, {0u, 0u, 0u, 0u, 0u}, {0u, 0u, 0u, 0u, 0u}, {0u, 0u, 0u, 0u, 0u},
        {0u, 0u, 0u, 0u, 0u}, {0u, 0u, 0u, 0u, 0u}, {0u, 0u, 0u, 0u, 0u}, {0u, 0u, 0u, 0u, 0u},
        {0u, 0u, 0u, 0u, 0u}, {0u, 0u, 0u, 0u, 0u}, {0u, 0u, 0u, 0u, 0u}, {0u, 0u, 0u, 0u, 0u},
        {0u, 0u, 0u, 0u, 0u}
    };

#undef ZC_BN_AND5_81
#undef ZC_BN_AND5_27
#undef ZC_BN_AND5_9
#undef ZC_BN_AND5
#undef ZC_BN_AND1
    return table[code];
}

static inline const uint32_t *zc_bitnet158_xor_mask_row(uint8_t code) {
#define ZC_BN_XOR1(t) (((t) == 0) ? 0x80000000u : 0x00000000u)
#define ZC_BN_XOR5(b) { \
    ZC_BN_XOR1((b) % 3), \
    ZC_BN_XOR1(((b) / 3) % 3), \
    ZC_BN_XOR1(((b) / 9) % 3), \
    ZC_BN_XOR1(((b) / 27) % 3), \
    ZC_BN_XOR1(((b) / 81) % 3) \
}
#define ZC_BN_XOR5_9(base) \
    ZC_BN_XOR5((base) + 0), ZC_BN_XOR5((base) + 1), ZC_BN_XOR5((base) + 2), \
    ZC_BN_XOR5((base) + 3), ZC_BN_XOR5((base) + 4), ZC_BN_XOR5((base) + 5), \
    ZC_BN_XOR5((base) + 6), ZC_BN_XOR5((base) + 7), ZC_BN_XOR5((base) + 8)
#define ZC_BN_XOR5_27(base) \
    ZC_BN_XOR5_9((base) + 0), ZC_BN_XOR5_9((base) + 9), ZC_BN_XOR5_9((base) + 18)
#define ZC_BN_XOR5_81(base) \
    ZC_BN_XOR5_27((base) + 0), ZC_BN_XOR5_27((base) + 27), ZC_BN_XOR5_27((base) + 54)

    static const uint32_t table[256][5] = {
        ZC_BN_XOR5_81(0),
        ZC_BN_XOR5_81(81),
        ZC_BN_XOR5_81(162),
        {0u, 0u, 0u, 0u, 0u}, {0u, 0u, 0u, 0u, 0u}, {0u, 0u, 0u, 0u, 0u}, {0u, 0u, 0u, 0u, 0u},
        {0u, 0u, 0u, 0u, 0u}, {0u, 0u, 0u, 0u, 0u}, {0u, 0u, 0u, 0u, 0u}, {0u, 0u, 0u, 0u, 0u},
        {0u, 0u, 0u, 0u, 0u}, {0u, 0u, 0u, 0u, 0u}, {0u, 0u, 0u, 0u, 0u}, {0u, 0u, 0u, 0u, 0u},
        {0u, 0u, 0u, 0u, 0u}
    };

#undef ZC_BN_XOR5_81
#undef ZC_BN_XOR5_27
#undef ZC_BN_XOR5_9
#undef ZC_BN_XOR5
#undef ZC_BN_XOR1
    return table[code];
}

/* Branchless add/sub helper: ZERO floating-point multiplication, ZERO branches! */
static inline float zc_bitnet158_masked_term(uint32_t xbits, uint32_t and_m, uint32_t xor_m) {
    return zc_subbit_u32_to_f32((xbits & and_m) ^ xor_m);
}

/*
 * Add/sub-only BitNet 1.58-bit GEMV (`y = mat * x`).
 * ZERO floating-point multiplications and ZERO branches in the inner loop!
 * Processes 4 rows simultaneously (NEON SIMD or 4-way scalar) while preserving
 * exact left-to-right column summation order per row (100% bit-identical to FP32).
 */
static inline int zc_bitnet158_gemv(
    const ZcBitNet158Matrix *mat,
    const float *x,
    float *y
) {
    if (!mat || !mat->packed || !mat->row_scale || !x || !y) {
        return ZC_SUBBIT_ERR_ARG;
    }
    const uint32_t rows = mat->rows;
    const uint32_t cols = mat->cols;
    const uint32_t rbytes = mat->row_bytes;
    const uint32_t full_bytes = cols / 5u;
    const uint32_t rem = cols % 5u;

    uint32_t i = 0u;
#if ZC_SUBBIT_HAS_NEON
    for (; i + 4u <= rows; i += 4u) {
        const uint8_t *p0 = mat->packed + (size_t)(i + 0u) * (size_t)rbytes;
        const uint8_t *p1 = mat->packed + (size_t)(i + 1u) * (size_t)rbytes;
        const uint8_t *p2 = mat->packed + (size_t)(i + 2u) * (size_t)rbytes;
        const uint8_t *p3 = mat->packed + (size_t)(i + 3u) * (size_t)rbytes;
        float32x4_t acc = vdupq_n_f32(0.0f);

        for (uint32_t b = 0u; b < full_bytes; ++b) {
            const uint32_t j = b * 5u;
            const uint32_t *a0 = zc_bitnet158_and_mask_row(p0[b]);
            const uint32_t *a1 = zc_bitnet158_and_mask_row(p1[b]);
            const uint32_t *a2 = zc_bitnet158_and_mask_row(p2[b]);
            const uint32_t *a3 = zc_bitnet158_and_mask_row(p3[b]);
            const uint32_t *s0 = zc_bitnet158_xor_mask_row(p0[b]);
            const uint32_t *s1 = zc_bitnet158_xor_mask_row(p1[b]);
            const uint32_t *s2 = zc_bitnet158_xor_mask_row(p2[b]);
            const uint32_t *s3 = zc_bitnet158_xor_mask_row(p3[b]);

            for (uint32_t k = 0u; k < 5u; ++k) {
                uint32x4_t vx = vdupq_n_u32(zc_subbit_f32_to_u32(x[j + k]));
                uint32_t am[4] = {a0[k], a1[k], a2[k], a3[k]};
                uint32_t sm[4] = {s0[k], s1[k], s2[k], s3[k]};
                uint32x4_t t = veorq_u32(vandq_u32(vx, vld1q_u32(am)), vld1q_u32(sm));
                acc = vaddq_f32(acc, vreinterpretq_f32_u32(t));
            }
        }
        if (rem != 0u) {
            const uint32_t base = full_bytes * 5u;
            const uint32_t *a0 = zc_bitnet158_and_mask_row(p0[full_bytes]);
            const uint32_t *a1 = zc_bitnet158_and_mask_row(p1[full_bytes]);
            const uint32_t *a2 = zc_bitnet158_and_mask_row(p2[full_bytes]);
            const uint32_t *a3 = zc_bitnet158_and_mask_row(p3[full_bytes]);
            const uint32_t *s0 = zc_bitnet158_xor_mask_row(p0[full_bytes]);
            const uint32_t *s1 = zc_bitnet158_xor_mask_row(p1[full_bytes]);
            const uint32_t *s2 = zc_bitnet158_xor_mask_row(p2[full_bytes]);
            const uint32_t *s3 = zc_bitnet158_xor_mask_row(p3[full_bytes]);
            for (uint32_t k = 0u; k < rem; ++k) {
                uint32x4_t vx = vdupq_n_u32(zc_subbit_f32_to_u32(x[base + k]));
                uint32_t am[4] = {a0[k], a1[k], a2[k], a3[k]};
                uint32_t sm[4] = {s0[k], s1[k], s2[k], s3[k]};
                uint32x4_t t = veorq_u32(vandq_u32(vx, vld1q_u32(am)), vld1q_u32(sm));
                acc = vaddq_f32(acc, vreinterpretq_f32_u32(t));
            }
        }
        float32x4_t vscale = vld1q_f32(mat->row_scale + i);
        vst1q_f32(y + i, vmulq_f32(vscale, acc));
    }
#else
    for (; i + 4u <= rows; i += 4u) {
        const uint8_t *p0 = mat->packed + (size_t)(i + 0u) * (size_t)rbytes;
        const uint8_t *p1 = mat->packed + (size_t)(i + 1u) * (size_t)rbytes;
        const uint8_t *p2 = mat->packed + (size_t)(i + 2u) * (size_t)rbytes;
        const uint8_t *p3 = mat->packed + (size_t)(i + 3u) * (size_t)rbytes;
        float acc0 = 0.0f, acc1 = 0.0f, acc2 = 0.0f, acc3 = 0.0f;

        for (uint32_t b = 0u; b < full_bytes; ++b) {
            const uint32_t j = b * 5u;
            const uint32_t *a0 = zc_bitnet158_and_mask_row(p0[b]);
            const uint32_t *a1 = zc_bitnet158_and_mask_row(p1[b]);
            const uint32_t *a2 = zc_bitnet158_and_mask_row(p2[b]);
            const uint32_t *a3 = zc_bitnet158_and_mask_row(p3[b]);
            const uint32_t *s0 = zc_bitnet158_xor_mask_row(p0[b]);
            const uint32_t *s1 = zc_bitnet158_xor_mask_row(p1[b]);
            const uint32_t *s2 = zc_bitnet158_xor_mask_row(p2[b]);
            const uint32_t *s3 = zc_bitnet158_xor_mask_row(p3[b]);

            for (uint32_t k = 0u; k < 5u; ++k) {
                uint32_t xb = zc_subbit_f32_to_u32(x[j + k]);
                acc0 += zc_bitnet158_masked_term(xb, a0[k], s0[k]);
                acc1 += zc_bitnet158_masked_term(xb, a1[k], s1[k]);
                acc2 += zc_bitnet158_masked_term(xb, a2[k], s2[k]);
                acc3 += zc_bitnet158_masked_term(xb, a3[k], s3[k]);
            }
        }
        if (rem != 0u) {
            const uint32_t base = full_bytes * 5u;
            const uint32_t *a0 = zc_bitnet158_and_mask_row(p0[full_bytes]);
            const uint32_t *a1 = zc_bitnet158_and_mask_row(p1[full_bytes]);
            const uint32_t *a2 = zc_bitnet158_and_mask_row(p2[full_bytes]);
            const uint32_t *a3 = zc_bitnet158_and_mask_row(p3[full_bytes]);
            const uint32_t *s0 = zc_bitnet158_xor_mask_row(p0[full_bytes]);
            const uint32_t *s1 = zc_bitnet158_xor_mask_row(p1[full_bytes]);
            const uint32_t *s2 = zc_bitnet158_xor_mask_row(p2[full_bytes]);
            const uint32_t *s3 = zc_bitnet158_xor_mask_row(p3[full_bytes]);
            for (uint32_t k = 0u; k < rem; ++k) {
                uint32_t xb = zc_subbit_f32_to_u32(x[base + k]);
                acc0 += zc_bitnet158_masked_term(xb, a0[k], s0[k]);
                acc1 += zc_bitnet158_masked_term(xb, a1[k], s1[k]);
                acc2 += zc_bitnet158_masked_term(xb, a2[k], s2[k]);
                acc3 += zc_bitnet158_masked_term(xb, a3[k], s3[k]);
            }
        }
        y[i + 0u] = mat->row_scale[i + 0u] * acc0;
        y[i + 1u] = mat->row_scale[i + 1u] * acc1;
        y[i + 2u] = mat->row_scale[i + 2u] * acc2;
        y[i + 3u] = mat->row_scale[i + 3u] * acc3;
    }
#endif

    for (; i < rows; ++i) {
        const uint8_t *prow = mat->packed + (size_t)i * (size_t)rbytes;
        float acc = 0.0f;
        for (uint32_t b = 0u; b < full_bytes; ++b) {
            const uint32_t j = b * 5u;
            const uint32_t *am = zc_bitnet158_and_mask_row(prow[b]);
            const uint32_t *sm = zc_bitnet158_xor_mask_row(prow[b]);
            acc += zc_bitnet158_masked_term(zc_subbit_f32_to_u32(x[j + 0u]), am[0], sm[0]);
            acc += zc_bitnet158_masked_term(zc_subbit_f32_to_u32(x[j + 1u]), am[1], sm[1]);
            acc += zc_bitnet158_masked_term(zc_subbit_f32_to_u32(x[j + 2u]), am[2], sm[2]);
            acc += zc_bitnet158_masked_term(zc_subbit_f32_to_u32(x[j + 3u]), am[3], sm[3]);
            acc += zc_bitnet158_masked_term(zc_subbit_f32_to_u32(x[j + 4u]), am[4], sm[4]);
        }
        if (rem != 0u) {
            const uint32_t base = full_bytes * 5u;
            const uint32_t *am = zc_bitnet158_and_mask_row(prow[full_bytes]);
            const uint32_t *sm = zc_bitnet158_xor_mask_row(prow[full_bytes]);
            for (uint32_t k = 0u; k < rem; ++k) {
                acc += zc_bitnet158_masked_term(zc_subbit_f32_to_u32(x[base + k]), am[k], sm[k]);
            }
        }
        y[i] = mat->row_scale[i] * acc;
    }
    return ZC_SUBBIT_OK;
}

/* ============================================================================
 * Mode 2: FP4 E2M1 Blackwell (`ZcFp4E2M1Matrix`)
 *   2 FP4 E2M1 values per byte (lo nibble = even index, hi nibble = odd index).
 *   Values: {0, 0.5, 1, 1.5, 2, 3, 4, 6} with sign bit (bit 3).
 *   32-element block scale (`block_scales[row * num_blocks + blk]`).
 * ============================================================================ */

typedef struct ZcFp4E2M1Matrix {
    const uint8_t *packed;       /* rows * row_bytes bytes */
    const float   *block_scales; /* rows * num_blocks floats */
    uint32_t       rows;
    uint32_t       cols;
    uint32_t       row_bytes;    /* (cols + 1u) / 2u */
    uint32_t       num_blocks;   /* (cols + 31u) / 32u */
} ZcFp4E2M1Matrix;

static inline uint32_t zc_fp4_row_bytes(uint32_t cols) {
    return (cols + 1u) / 2u;
}

static inline uint32_t zc_fp4_num_blocks(uint32_t cols) {
    return (cols + (ZC_FP4_BLOCK_SIZE - 1u)) / ZC_FP4_BLOCK_SIZE;
}

static inline uint8_t zc_fp4_pack_pair(uint8_t lo, uint8_t hi) {
    return (uint8_t)((lo & 0x0Fu) | ((hi & 0x0Fu) << 4u));
}

static inline uint8_t zc_fp4_unpack_lo(uint8_t packed) {
    return (uint8_t)(packed & 0x0Fu);
}

static inline uint8_t zc_fp4_unpack_hi(uint8_t packed) {
    return (uint8_t)((packed >> 4u) & 0x0Fu);
}

static inline const float *zc_fp4_lut(void) {
    static const float lut[ZC_FP4_LUT_SIZE] = {
         0.0f,  0.5f,  1.0f,  1.5f,  2.0f,  3.0f,  4.0f,  6.0f,
        -0.0f, -0.5f, -1.0f, -1.5f, -2.0f, -3.0f, -4.0f, -6.0f
    };
    return lut;
}

static inline float zc_fp4_decode_nibble(uint8_t nibble) {
    return zc_fp4_lut()[nibble & 0x0Fu];
}

/* Quantize a normalized float `v` (in roughly [-6, +6]) to nearest FP4 E2M1 nibble. */
static inline uint8_t zc_fp4_encode_val(float v) {
    uint8_t sign = (v < 0.0f) ? 8u : 0u;
    float a = zc_subbit_fabsf(v);
    uint8_t mag = 0u;
    if (a < 0.25f) {
        return 0u; /* canonical +0.0 */
    } else if (a < 0.75f) {
        mag = 1u; /* 0.5 */
    } else if (a < 1.25f) {
        mag = 2u; /* 1.0 */
    } else if (a < 1.75f) {
        mag = 3u; /* 1.5 */
    } else if (a < 2.5f) {
        mag = 4u; /* 2.0 */
    } else if (a < 3.5f) {
        mag = 5u; /* 3.0 */
    } else if (a < 5.0f) {
        mag = 6u; /* 4.0 */
    } else {
        mag = 7u; /* 6.0 */
    }
    return (uint8_t)(sign | mag);
}

static inline int zc_fp4_quantize_matrix(
    const float *w_f32,
    uint32_t rows,
    uint32_t cols,
    uint8_t *out_packed,
    float *out_block_scales
) {
    if (!w_f32 || !out_packed || !out_block_scales || rows == 0u || cols == 0u) {
        return ZC_SUBBIT_ERR_ARG;
    }
    const uint32_t rbytes = zc_fp4_row_bytes(cols);
    const uint32_t nblk = zc_fp4_num_blocks(cols);
    for (uint32_t i = 0u; i < rows; ++i) {
        const float *wrow = w_f32 + (size_t)i * (size_t)cols;
        uint8_t *prow = out_packed + (size_t)i * (size_t)rbytes;
        float *srow = out_block_scales + (size_t)i * (size_t)nblk;

        for (uint32_t blk = 0u; blk < nblk; ++blk) {
            uint32_t start = blk * ZC_FP4_BLOCK_SIZE;
            uint32_t end = start + ZC_FP4_BLOCK_SIZE;
            if (end > cols) {
                end = cols;
            }
            float amax = 0.0f;
            for (uint32_t j = start; j < end; ++j) {
                float a = zc_subbit_fabsf(wrow[j]);
                if (a > amax) {
                    amax = a;
                }
            }
            float scale = amax / 6.0f;
            srow[blk] = scale;
            float inv_scale = (scale > 1e-30f) ? (1.0f / scale) : 0.0f;
            for (uint32_t j = start; j < end; j += 2u) {
                uint8_t lo = zc_fp4_encode_val(wrow[j] * inv_scale);
                uint8_t hi = (j + 1u < end) ? zc_fp4_encode_val(wrow[j + 1u] * inv_scale) : 0u;
                prow[j >> 1u] = zc_fp4_pack_pair(lo, hi);
            }
        }
    }
    return ZC_SUBBIT_OK;
}

static inline int zc_fp4_dequantize_row(
    const ZcFp4E2M1Matrix *mat,
    uint32_t row,
    float *out_f32
) {
    if (!mat || !mat->packed || !mat->block_scales || !out_f32 || row >= mat->rows) {
        return ZC_SUBBIT_ERR_ARG;
    }
    const float *lut = zc_fp4_lut();
    const uint8_t *prow = mat->packed + (size_t)row * (size_t)mat->row_bytes;
    const float *srow = mat->block_scales + (size_t)row * (size_t)mat->num_blocks;
    for (uint32_t blk = 0u; blk < mat->num_blocks; ++blk) {
        uint32_t start = blk * ZC_FP4_BLOCK_SIZE;
        uint32_t end = start + ZC_FP4_BLOCK_SIZE;
        if (end > mat->cols) {
            end = mat->cols;
        }
        float scale = srow[blk];
        for (uint32_t j = start; j < end; j += 2u) {
            uint8_t b = prow[j >> 1u];
            out_f32[j] = lut[b & 0x0Fu] * scale;
            if (j + 1u < end) {
                out_f32[j + 1u] = lut[(b >> 4u) & 0x0Fu] * scale;
            }
        }
    }
    return ZC_SUBBIT_OK;
}

static inline int zc_fp4_gemv(
    const ZcFp4E2M1Matrix *mat,
    const float *x,
    float *y
) {
    if (!mat || !mat->packed || !mat->block_scales || !x || !y) {
        return ZC_SUBBIT_ERR_ARG;
    }
    const float *lut = zc_fp4_lut();
    const uint32_t rows = mat->rows;
    const uint32_t cols = mat->cols;
    const uint32_t rbytes = mat->row_bytes;
    const uint32_t nblk = mat->num_blocks;
    const uint32_t full_blocks = cols / ZC_FP4_BLOCK_SIZE;

    for (uint32_t i = 0u; i < rows; ++i) {
        const uint8_t *prow = mat->packed + (size_t)i * (size_t)rbytes;
        const float *srow = mat->block_scales + (size_t)i * (size_t)nblk;
        float row_acc = 0.0f;

        for (uint32_t blk = 0u; blk < full_blocks; ++blk) {
            const uint8_t *pb = prow + (size_t)blk * 16u;
            const float *xb = x + (size_t)blk * 32u;
#if ZC_SUBBIT_HAS_NEON
            /* 2x-scaled exact int8 E2M1 LUT in a single 128-bit NEON register!
             * Values: {0, 1, 2, 3, 4, 6, 8, 12, 0, -1, -2, -3, -4, -6, -8, -12} * 0.5 */
            static const int8_t k_fp4_i8x2[16] = {
                0, 1, 2, 3, 4, 6, 8, 12,
                0, -1, -2, -3, -4, -6, -8, -12
            };
            const int8x16_t vtbl = vld1q_s8(k_fp4_i8x2);
            const uint8x16_t vmask = vdupq_n_u8(0x0Fu);
            const uint8x16_t raw = vld1q_u8(pb);
            const uint8x16_t lo_nib = vandq_u8(raw, vmask);
            const uint8x16_t hi_nib = vshrq_n_u8(raw, 4);
            const uint8x16_t nib0 = vzip1q_u8(lo_nib, hi_nib);
            const uint8x16_t nib1 = vzip2q_u8(lo_nib, hi_nib);
            const int8x16_t q0 = vqtbl1q_s8(vtbl, nib0);
            const int8x16_t q1 = vqtbl1q_s8(vtbl, nib1);

            const int16x8_t q0_lo = vmovl_s8(vget_low_s8(q0));
            const int16x8_t q0_hi = vmovl_s8(vget_high_s8(q0));
            const int16x8_t q1_lo = vmovl_s8(vget_low_s8(q1));
            const int16x8_t q1_hi = vmovl_s8(vget_high_s8(q1));

            float32x4_t a0 = vmulq_f32(vcvtq_f32_s32(vmovl_s16(vget_low_s16(q0_lo))),  vld1q_f32(xb + 0u));
            float32x4_t a1 = vmulq_f32(vcvtq_f32_s32(vmovl_s16(vget_high_s16(q0_lo))), vld1q_f32(xb + 4u));
            float32x4_t a2 = vmulq_f32(vcvtq_f32_s32(vmovl_s16(vget_low_s16(q0_hi))),  vld1q_f32(xb + 8u));
            float32x4_t a3 = vmulq_f32(vcvtq_f32_s32(vmovl_s16(vget_high_s16(q0_hi))), vld1q_f32(xb + 12u));

            a0 = vfmaq_f32(a0, vcvtq_f32_s32(vmovl_s16(vget_low_s16(q1_lo))),  vld1q_f32(xb + 16u));
            a1 = vfmaq_f32(a1, vcvtq_f32_s32(vmovl_s16(vget_high_s16(q1_lo))), vld1q_f32(xb + 20u));
            a2 = vfmaq_f32(a2, vcvtq_f32_s32(vmovl_s16(vget_low_s16(q1_hi))),  vld1q_f32(xb + 24u));
            a3 = vfmaq_f32(a3, vcvtq_f32_s32(vmovl_s16(vget_high_s16(q1_hi))), vld1q_f32(xb + 28u));

            float blk_acc = vaddvq_f32(vaddq_f32(vaddq_f32(a0, a1), vaddq_f32(a2, a3)));
            row_acc += (0.5f * srow[blk]) * blk_acc;
#elif ZC_SUBBIT_HAS_AVX2
            __m256 v_acc0 = _mm256_setzero_ps();
            __m256 v_acc1 = _mm256_setzero_ps();
            for (uint32_t g = 0u; g < 16u; g += 8u) {
                uint8_t b0 = pb[g + 0u], b1 = pb[g + 1u], b2 = pb[g + 2u], b3 = pb[g + 3u];
                uint8_t b4 = pb[g + 4u], b5 = pb[g + 5u], b6 = pb[g + 6u], b7 = pb[g + 7u];
                __m256 w0 = _mm256_set_ps(
                    lut[b3 >> 4u], lut[b3 & 0x0Fu], lut[b2 >> 4u], lut[b2 & 0x0Fu],
                    lut[b1 >> 4u], lut[b1 & 0x0Fu], lut[b0 >> 4u], lut[b0 & 0x0Fu]
                );
                __m256 w1 = _mm256_set_ps(
                    lut[b7 >> 4u], lut[b7 & 0x0Fu], lut[b6 >> 4u], lut[b6 & 0x0Fu],
                    lut[b5 >> 4u], lut[b5 & 0x0Fu], lut[b4 >> 4u], lut[b4 & 0x0Fu]
                );
                v_acc0 = _mm256_fmadd_ps(w0, _mm256_loadu_ps(xb + g * 2u), v_acc0);
                v_acc1 = _mm256_fmadd_ps(w1, _mm256_loadu_ps(xb + g * 2u + 8u), v_acc1);
            }
            __m256 v_sum = _mm256_add_ps(v_acc0, v_acc1);
            __m128 lo = _mm256_castps256_ps128(v_sum);
            __m128 hi = _mm256_extractf128_ps(v_sum, 1);
            __m128 s4 = _mm_add_ps(lo, hi);
            s4 = _mm_add_ps(s4, _mm_movehl_ps(s4, s4));
            s4 = _mm_add_ss(s4, _mm_shuffle_ps(s4, s4, 1));
            row_acc += srow[blk] * _mm_cvtss_f32(s4);
#else
            float a0 = 0.0f, a1 = 0.0f, a2 = 0.0f, a3 = 0.0f;
            for (uint32_t g = 0u; g < 16u; g += 2u) {
                uint8_t b0 = pb[g + 0u];
                uint8_t b1 = pb[g + 1u];
                uint32_t j = g * 2u;
                a0 += lut[b0 & 0x0Fu] * xb[j + 0u];
                a1 += lut[b0 >> 4u]   * xb[j + 1u];
                a2 += lut[b1 & 0x0Fu] * xb[j + 2u];
                a3 += lut[b1 >> 4u]   * xb[j + 3u];
            }
            row_acc += srow[blk] * ((a0 + a1) + (a2 + a3));
#endif
        }

        if (full_blocks < nblk) {
            uint32_t start = full_blocks * ZC_FP4_BLOCK_SIZE;
            float blk_acc = 0.0f;
            for (uint32_t j = start; j < cols; j += 2u) {
                uint8_t b = prow[j >> 1u];
                blk_acc += lut[b & 0x0Fu] * x[j];
                if (j + 1u < cols) {
                    blk_acc += lut[(b >> 4u) & 0x0Fu] * x[j + 1u];
                }
            }
            row_acc += srow[full_blocks] * blk_acc;
        }
        y[i] = row_acc;
    }
    return ZC_SUBBIT_OK;
}

/* ============================================================================
 * Mode 3: Sub-Bit 0.5-bit Vector Quantization (`ZcVq05Matrix`)
 *   16 weights packed into 1 byte (0.5 bpw) via a 256x16 float codebook LUT
 *   plus 1 per-row scale.
 * ============================================================================ */

typedef struct ZcVq05Matrix {
    const uint8_t *indices;   /* rows * row_bytes bytes; 1 byte per 16 weights */
    const float   *codebook;  /* 256 x 16 contiguous float codebook LUT (`&codebook[0][0]`) */
    const float   *row_scale; /* rows floats */
    uint32_t       rows;
    uint32_t       cols;
    uint32_t       row_bytes; /* (cols + 15u) / 16u */
} ZcVq05Matrix;

static inline uint32_t zc_vq05_row_bytes(uint32_t cols) {
    return (cols + (ZC_VQ05_GROUP_SIZE - 1u)) / ZC_VQ05_GROUP_SIZE;
}

static inline void zc_vq05_init(
    ZcVq05Matrix *mat,
    const uint8_t *indices,
    const float *codebook_256x16,
    const float *row_scale,
    uint32_t rows,
    uint32_t cols
) {
    mat->indices = indices;
    mat->codebook = codebook_256x16;
    mat->row_scale = row_scale;
    mat->rows = rows;
    mat->cols = cols;
    mat->row_bytes = zc_vq05_row_bytes(cols);
}

/* Encode an FP32 weight matrix into 0.5-bit VQ indices given a 256x16 flat codebook. */
static inline int zc_vq05_encode_matrix(
    const float *w_f32,
    uint32_t rows,
    uint32_t cols,
    const float *codebook_256x16,
    uint8_t *out_indices,
    float *out_row_scale
) {
    if (!w_f32 || !codebook_256x16 || !out_indices || !out_row_scale || rows == 0u || cols == 0u) {
        return ZC_SUBBIT_ERR_ARG;
    }
    const uint32_t rbytes = zc_vq05_row_bytes(cols);
    for (uint32_t i = 0u; i < rows; ++i) {
        const float *wrow = w_f32 + (size_t)i * (size_t)cols;
        uint8_t *irow = out_indices + (size_t)i * (size_t)rbytes;
        float amax = 0.0f;
        for (uint32_t j = 0u; j < cols; ++j) {
            float a = zc_subbit_fabsf(wrow[j]);
            if (a > amax) {
                amax = a;
            }
        }
        out_row_scale[i] = amax;
        float inv_scale = (amax > 1e-30f) ? (1.0f / amax) : 0.0f;
        for (uint32_t g = 0u; g < rbytes; ++g) {
            uint32_t base = g * ZC_VQ05_GROUP_SIZE;
            uint32_t len = (base + ZC_VQ05_GROUP_SIZE <= cols)
                         ? ZC_VQ05_GROUP_SIZE
                         : (cols - base);
            float norm[ZC_VQ05_GROUP_SIZE];
            for (uint32_t k = 0u; k < ZC_VQ05_GROUP_SIZE; ++k) {
                norm[k] = (k < len) ? (wrow[base + k] * inv_scale) : 0.0f;
            }
            uint8_t best_idx = 0u;
            float best_dist = FLT_MAX;
            for (uint32_t c = 0u; c < ZC_VQ05_CODEBOOK_SIZE; ++c) {
                const float *cb = codebook_256x16 + (size_t)c * ZC_VQ05_GROUP_SIZE;
                float dist = 0.0f;
                for (uint32_t k = 0u; k < len; ++k) {
                    float d = norm[k] - cb[k];
                    dist += d * d;
                }
                if (dist < best_dist) {
                    best_dist = dist;
                    best_idx = (uint8_t)c;
                }
            }
            irow[g] = best_idx;
        }
    }
    return ZC_SUBBIT_OK;
}

static inline int zc_vq05_dequantize_row(
    const ZcVq05Matrix *mat,
    uint32_t row,
    float *out_f32
) {
    if (!mat || !mat->indices || !mat->codebook || !mat->row_scale || !out_f32 || row >= mat->rows) {
        return ZC_SUBBIT_ERR_ARG;
    }
    const uint8_t *irow = mat->indices + (size_t)row * (size_t)mat->row_bytes;
    const float scale = mat->row_scale[row];
    for (uint32_t g = 0u; g < mat->row_bytes; ++g) {
        const float *cb = mat->codebook + (size_t)irow[g] * ZC_VQ05_GROUP_SIZE;
        uint32_t base = g * ZC_VQ05_GROUP_SIZE;
        for (uint32_t k = 0u; k < ZC_VQ05_GROUP_SIZE && (base + k) < mat->cols; ++k) {
            out_f32[base + k] = cb[k] * scale;
        }
    }
    return ZC_SUBBIT_OK;
}

static inline int zc_vq05_gemv(
    const ZcVq05Matrix *mat,
    const float *x,
    float *y
) {
    if (!mat || !mat->indices || !mat->codebook || !mat->row_scale || !x || !y) {
        return ZC_SUBBIT_ERR_ARG;
    }
    const uint32_t rows = mat->rows;
    const uint32_t cols = mat->cols;
    const uint32_t rbytes = mat->row_bytes;
    const uint32_t full_groups = cols / ZC_VQ05_GROUP_SIZE;
    const uint32_t rem = cols % ZC_VQ05_GROUP_SIZE;

    uint32_t i = 0u;
#if ZC_SUBBIT_HAS_NEON
    for (; i + 2u <= rows; i += 2u) {
        const uint8_t *ir0 = mat->indices + (size_t)(i + 0u) * (size_t)rbytes;
        const uint8_t *ir1 = mat->indices + (size_t)(i + 1u) * (size_t)rbytes;
        float32x4_t a0_0 = vdupq_n_f32(0.0f), a0_1 = vdupq_n_f32(0.0f);
        float32x4_t a0_2 = vdupq_n_f32(0.0f), a0_3 = vdupq_n_f32(0.0f);
        float32x4_t a1_0 = vdupq_n_f32(0.0f), a1_1 = vdupq_n_f32(0.0f);
        float32x4_t a1_2 = vdupq_n_f32(0.0f), a1_3 = vdupq_n_f32(0.0f);

        for (uint32_t g = 0u; g < full_groups; ++g) {
            const float *xg = x + (size_t)g * ZC_VQ05_GROUP_SIZE;
            const float *cb0 = mat->codebook + (size_t)ir0[g] * ZC_VQ05_GROUP_SIZE;
            const float *cb1 = mat->codebook + (size_t)ir1[g] * ZC_VQ05_GROUP_SIZE;
            float32x4_t vx0 = vld1q_f32(xg + 0u);
            float32x4_t vx1 = vld1q_f32(xg + 4u);
            float32x4_t vx2 = vld1q_f32(xg + 8u);
            float32x4_t vx3 = vld1q_f32(xg + 12u);

            a0_0 = vfmaq_f32(a0_0, vld1q_f32(cb0 + 0u),  vx0);
            a0_1 = vfmaq_f32(a0_1, vld1q_f32(cb0 + 4u),  vx1);
            a0_2 = vfmaq_f32(a0_2, vld1q_f32(cb0 + 8u),  vx2);
            a0_3 = vfmaq_f32(a0_3, vld1q_f32(cb0 + 12u), vx3);

            a1_0 = vfmaq_f32(a1_0, vld1q_f32(cb1 + 0u),  vx0);
            a1_1 = vfmaq_f32(a1_1, vld1q_f32(cb1 + 4u),  vx1);
            a1_2 = vfmaq_f32(a1_2, vld1q_f32(cb1 + 8u),  vx2);
            a1_3 = vfmaq_f32(a1_3, vld1q_f32(cb1 + 12u), vx3);
        }

        float s0 = vaddvq_f32(vaddq_f32(vaddq_f32(a0_0, a0_1), vaddq_f32(a0_2, a0_3)));
        float s1 = vaddvq_f32(vaddq_f32(vaddq_f32(a1_0, a1_1), vaddq_f32(a1_2, a1_3)));
        if (rem != 0u) {
            const uint32_t base = full_groups * ZC_VQ05_GROUP_SIZE;
            const float *cb0 = mat->codebook + (size_t)ir0[full_groups] * ZC_VQ05_GROUP_SIZE;
            const float *cb1 = mat->codebook + (size_t)ir1[full_groups] * ZC_VQ05_GROUP_SIZE;
            for (uint32_t k = 0u; k < rem; ++k) {
                float xk = x[base + k];
                s0 += cb0[k] * xk;
                s1 += cb1[k] * xk;
            }
        }
        y[i + 0u] = mat->row_scale[i + 0u] * s0;
        y[i + 1u] = mat->row_scale[i + 1u] * s1;
    }
#elif ZC_SUBBIT_HAS_AVX2
    for (; i + 2u <= rows; i += 2u) {
        const uint8_t *ir0 = mat->indices + (size_t)(i + 0u) * (size_t)rbytes;
        const uint8_t *ir1 = mat->indices + (size_t)(i + 1u) * (size_t)rbytes;
        __m256 a0_0 = _mm256_setzero_ps(), a0_1 = _mm256_setzero_ps();
        __m256 a1_0 = _mm256_setzero_ps(), a1_1 = _mm256_setzero_ps();
        for (uint32_t g = 0u; g < full_groups; ++g) {
            const float *xg = x + (size_t)g * ZC_VQ05_GROUP_SIZE;
            const float *cb0 = mat->codebook + (size_t)ir0[g] * ZC_VQ05_GROUP_SIZE;
            const float *cb1 = mat->codebook + (size_t)ir1[g] * ZC_VQ05_GROUP_SIZE;
            __m256 vx0 = _mm256_loadu_ps(xg + 0u);
            __m256 vx1 = _mm256_loadu_ps(xg + 8u);
            a0_0 = _mm256_fmadd_ps(_mm256_loadu_ps(cb0 + 0u), vx0, a0_0);
            a0_1 = _mm256_fmadd_ps(_mm256_loadu_ps(cb0 + 8u), vx1, a0_1);
            a1_0 = _mm256_fmadd_ps(_mm256_loadu_ps(cb1 + 0u), vx0, a1_0);
            a1_1 = _mm256_fmadd_ps(_mm256_loadu_ps(cb1 + 8u), vx1, a1_1);
        }
        __m256 v0 = _mm256_add_ps(a0_0, a0_1);
        __m256 v1 = _mm256_add_ps(a1_0, a1_1);
        __m128 t0 = _mm_add_ps(_mm256_castps256_ps128(v0), _mm256_extractf128_ps(v0, 1));
        t0 = _mm_add_ps(t0, _mm_movehl_ps(t0, t0));
        t0 = _mm_add_ss(t0, _mm_shuffle_ps(t0, t0, 1));
        __m128 t1 = _mm_add_ps(_mm256_castps256_ps128(v1), _mm256_extractf128_ps(v1, 1));
        t1 = _mm_add_ps(t1, _mm_movehl_ps(t1, t1));
        t1 = _mm_add_ss(t1, _mm_shuffle_ps(t1, t1, 1));
        float s0 = _mm_cvtss_f32(t0);
        float s1 = _mm_cvtss_f32(t1);
        if (rem != 0u) {
            const uint32_t base = full_groups * ZC_VQ05_GROUP_SIZE;
            const float *cb0 = mat->codebook + (size_t)ir0[full_groups] * ZC_VQ05_GROUP_SIZE;
            const float *cb1 = mat->codebook + (size_t)ir1[full_groups] * ZC_VQ05_GROUP_SIZE;
            for (uint32_t k = 0u; k < rem; ++k) {
                float xk = x[base + k];
                s0 += cb0[k] * xk;
                s1 += cb1[k] * xk;
            }
        }
        y[i + 0u] = mat->row_scale[i + 0u] * s0;
        y[i + 1u] = mat->row_scale[i + 1u] * s1;
    }
#endif

    for (; i < rows; ++i) {
        const uint8_t *irow = mat->indices + (size_t)i * (size_t)rbytes;
        float a0 = 0.0f, a1 = 0.0f, a2 = 0.0f, a3 = 0.0f;
        for (uint32_t g = 0u; g < full_groups; ++g) {
            const float *cb = mat->codebook + (size_t)irow[g] * ZC_VQ05_GROUP_SIZE;
            const float *xg = x + (size_t)g * ZC_VQ05_GROUP_SIZE;
            for (uint32_t k = 0u; k < ZC_VQ05_GROUP_SIZE; k += 4u) {
                a0 += cb[k + 0u] * xg[k + 0u];
                a1 += cb[k + 1u] * xg[k + 1u];
                a2 += cb[k + 2u] * xg[k + 2u];
                a3 += cb[k + 3u] * xg[k + 3u];
            }
        }
        float sum = (a0 + a1) + (a2 + a3);
        if (rem != 0u) {
            const uint32_t base = full_groups * ZC_VQ05_GROUP_SIZE;
            const float *cb = mat->codebook + (size_t)irow[full_groups] * ZC_VQ05_GROUP_SIZE;
            for (uint32_t k = 0u; k < rem; ++k) {
                sum += cb[k] * x[base + k];
            }
        }
        y[i] = mat->row_scale[i] * sum;
    }
    return ZC_SUBBIT_OK;
}

/* ============================================================================
 * Mode 4: NanoQuant / LittleBit-2 Factorized Binary Low-Rank (`ZcLittleBitMatrix`)
 *
 *   W ~= sum_{c=0}^{C-1} diag(s_r^(c)) * B1^(c) * diag(s_z^(c)) * B2^(c) * diag(s_c^(c))
 *   where B1^(c) in {-1,+1}^{m x r}, B2^(c) in {-1,+1}^{r x n} are bit-packed
 *   64 signs per uint64_t (bit 1 = +1, bit 0 = -1, word-aligned rows).
 *
 *   ZERO materialization of W: executes in O(C * r * (m + n)) using caller scratch.
 * ============================================================================ */

typedef struct ZcLittleBitFactor {
    const uint64_t *b1_bits;  /* m * b1_words uint64_t: B1 in {-1, +1}^{m x r} */
    const uint64_t *b2_bits;  /* r * b2_words uint64_t: B2 in {-1, +1}^{r x n} */
    const float    *s_r;      /* m floats (NULL treated as all 1.0f) */
    const float    *s_z;      /* r floats (NULL treated as all 1.0f) */
    const float    *s_c;      /* n floats (NULL treated as all 1.0f) */
    uint32_t        rank;     /* r */
    uint32_t        b1_words; /* (r + 63u) / 64u */
    uint32_t        b2_words; /* (n + 63u) / 64u */
} ZcLittleBitFactor;

typedef struct ZcLittleBitMatrix {
    const ZcLittleBitFactor *factors;     /* C factors */
    uint32_t                 num_factors; /* C >= 1 (1=LittleBit, 2+=LittleBit-2/NanoQuant) */
    uint32_t                 rows;        /* m */
    uint32_t                 cols;        /* n */
} ZcLittleBitMatrix;

/* Multi-bit bit-sliced activation vector: x ~= sum_{b=0}^{B-1} scales[b] * sign(planes[b]). */
typedef struct ZcBitSlicedVec {
    const uint64_t *planes;          /* num_planes * words_per_plane uint64_t */
    const float    *scales;          /* num_planes floats (alpha_b) */
    uint32_t        num_planes;      /* B >= 1 */
    uint32_t        len;             /* n */
    uint32_t        words_per_plane; /* (n + 63u) / 64u */
} ZcBitSlicedVec;

static inline uint32_t zc_littlebit_words(uint32_t len) {
    return (len + 63u) / 64u;
}

static inline void zc_littlebit_pack_signs_f32(
    const float *src,
    uint32_t len,
    uint64_t *dst_bits
) {
    const uint32_t nwords = zc_littlebit_words(len);
    for (uint32_t w = 0u; w < nwords; ++w) {
        uint64_t word = 0ULL;
        uint32_t base = w * 64u;
        uint32_t lim = (base + 64u <= len) ? 64u : (len - base);
        for (uint32_t b = 0u; b < lim; ++b) {
            if (src[base + b] >= 0.0f) {
                word |= (1ULL << b);
            }
        }
        dst_bits[w] = word;
    }
}

static inline void zc_littlebit_pack_signs_i8(
    const int8_t *src,
    uint32_t len,
    uint64_t *dst_bits
) {
    const uint32_t nwords = zc_littlebit_words(len);
    for (uint32_t w = 0u; w < nwords; ++w) {
        uint64_t word = 0ULL;
        uint32_t base = w * 64u;
        uint32_t lim = (base + 64u <= len) ? 64u : (len - base);
        for (uint32_t b = 0u; b < lim; ++b) {
            if (src[base + b] >= 0) {
                word |= (1ULL << b);
            }
        }
        dst_bits[w] = word;
    }
}

static inline int8_t zc_littlebit_get_sign(const uint64_t *bits, uint32_t idx) {
    return ((bits[idx >> 6u] >> (idx & 63u)) & 1ULL) ? (int8_t)1 : (int8_t)(-1);
}

/* Required scratch floats for zero-malloc LittleBit GEMV: cols + max_rank. */
static inline size_t zc_littlebit_scratch_floats(const ZcLittleBitMatrix *mat) {
    if (!mat || !mat->factors || mat->num_factors == 0u) {
        return 0u;
    }
    uint32_t max_r = 0u;
    for (uint32_t c = 0u; c < mat->num_factors; ++c) {
        if (mat->factors[c].rank > max_r) {
            max_r = mat->factors[c].rank;
        }
    }
    return (size_t)mat->cols + (size_t)max_r;
}

/* Logical binary weight bit count: sum_c r_c * (m + n). */
static inline size_t zc_littlebit_binary_bits(const ZcLittleBitMatrix *mat) {
    if (!mat || !mat->factors) {
        return 0u;
    }
    size_t total_bits = 0u;
    for (uint32_t c = 0u; c < mat->num_factors; ++c) {
        total_bits += (size_t)mat->factors[c].rank * ((size_t)mat->rows + (size_t)mat->cols);
    }
    return total_bits;
}

/* Total physical storage bytes including 64-bit padded binary matrices + present scale vectors. */
static inline size_t zc_littlebit_storage_bytes(const ZcLittleBitMatrix *mat) {
    if (!mat || !mat->factors) {
        return 0u;
    }
    size_t total = 0u;
    for (uint32_t c = 0u; c < mat->num_factors; ++c) {
        const ZcLittleBitFactor *f = &mat->factors[c];
        total += (size_t)mat->rows * (size_t)f->b1_words * sizeof(uint64_t);
        total += (size_t)f->rank   * (size_t)f->b2_words * sizeof(uint64_t);
        if (f->s_r) {
            total += (size_t)mat->rows * sizeof(float);
        }
        if (f->s_z) {
            total += (size_t)f->rank * sizeof(float);
        }
        if (f->s_c) {
            total += (size_t)mat->cols * sizeof(float);
        }
    }
    return total;
}

/* 16-entry IEEE-754 sign-flip mask table for 4-bit sign nibbles (bit=1 -> +0, bit=0 -> sign flip). */
static inline const uint32_t *zc_subbit_sign_mask4_lut(uint32_t nibble) {
    static const uint32_t lut[16][4] = {
        {0x80000000u, 0x80000000u, 0x80000000u, 0x80000000u}, /* 0000 */
        {0x00000000u, 0x80000000u, 0x80000000u, 0x80000000u}, /* 0001 */
        {0x80000000u, 0x00000000u, 0x80000000u, 0x80000000u}, /* 0010 */
        {0x00000000u, 0x00000000u, 0x80000000u, 0x80000000u}, /* 0011 */
        {0x80000000u, 0x80000000u, 0x00000000u, 0x80000000u}, /* 0100 */
        {0x00000000u, 0x80000000u, 0x00000000u, 0x80000000u}, /* 0101 */
        {0x80000000u, 0x00000000u, 0x00000000u, 0x80000000u}, /* 0110 */
        {0x00000000u, 0x00000000u, 0x00000000u, 0x80000000u}, /* 0111 */
        {0x80000000u, 0x80000000u, 0x80000000u, 0x00000000u}, /* 1000 */
        {0x00000000u, 0x80000000u, 0x80000000u, 0x00000000u}, /* 1001 */
        {0x80000000u, 0x00000000u, 0x80000000u, 0x00000000u}, /* 1010 */
        {0x00000000u, 0x00000000u, 0x80000000u, 0x00000000u}, /* 1011 */
        {0x80000000u, 0x80000000u, 0x00000000u, 0x00000000u}, /* 1100 */
        {0x00000000u, 0x80000000u, 0x00000000u, 0x00000000u}, /* 1101 */
        {0x80000000u, 0x00000000u, 0x00000000u, 0x00000000u}, /* 1110 */
        {0x00000000u, 0x00000000u, 0x00000000u, 0x00000000u}  /* 1111 */
    };
    return lut[nibble & 0x0Fu];
}

/*
 * Bipolar sign-dot product `sum_{j=0}^{len-1} sign(bits[j]) * v[j]`.
 * ZERO floating-point multiplications inside the inner loop (pure sign-XOR + fadd)!
 */
static inline float zc_subbit_sign_dot_f32(
    const uint64_t *bits,
    const float *v,
    uint32_t len
) {
    const uint32_t full_words = len >> 6u;
    const uint32_t rem = len & 63u;

#if ZC_SUBBIT_HAS_NEON
    float32x4_t acc0 = vdupq_n_f32(0.0f);
    float32x4_t acc1 = vdupq_n_f32(0.0f);
    float32x4_t acc2 = vdupq_n_f32(0.0f);
    float32x4_t acc3 = vdupq_n_f32(0.0f);

    for (uint32_t w = 0u; w < full_words; ++w) {
        uint64_t word = bits[w];
        const float *vw = v + (size_t)w * 64u;
        for (uint32_t g = 0u; g < 64u; g += 16u) {
            uint32x4_t m0 = vld1q_u32(zc_subbit_sign_mask4_lut((uint32_t)(word & 0xFu)));
            word >>= 4u;
            uint32x4_t m1 = vld1q_u32(zc_subbit_sign_mask4_lut((uint32_t)(word & 0xFu)));
            word >>= 4u;
            uint32x4_t m2 = vld1q_u32(zc_subbit_sign_mask4_lut((uint32_t)(word & 0xFu)));
            word >>= 4u;
            uint32x4_t m3 = vld1q_u32(zc_subbit_sign_mask4_lut((uint32_t)(word & 0xFu)));
            word >>= 4u;

            uint32x4_t x0 = vreinterpretq_u32_f32(vld1q_f32(vw + g + 0u));
            uint32x4_t x1 = vreinterpretq_u32_f32(vld1q_f32(vw + g + 4u));
            uint32x4_t x2 = vreinterpretq_u32_f32(vld1q_f32(vw + g + 8u));
            uint32x4_t x3 = vreinterpretq_u32_f32(vld1q_f32(vw + g + 12u));

            acc0 = vaddq_f32(acc0, vreinterpretq_f32_u32(veorq_u32(x0, m0)));
            acc1 = vaddq_f32(acc1, vreinterpretq_f32_u32(veorq_u32(x1, m1)));
            acc2 = vaddq_f32(acc2, vreinterpretq_f32_u32(veorq_u32(x2, m2)));
            acc3 = vaddq_f32(acc3, vreinterpretq_f32_u32(veorq_u32(x3, m3)));
        }
    }
    float total = vaddvq_f32(vaddq_f32(vaddq_f32(acc0, acc1), vaddq_f32(acc2, acc3)));
#elif ZC_SUBBIT_HAS_AVX2
    __m256 acc0 = _mm256_setzero_ps();
    __m256 acc1 = _mm256_setzero_ps();

    for (uint32_t w = 0u; w < full_words; ++w) {
        uint64_t word = bits[w];
        const float *vw = v + (size_t)w * 64u;
        for (uint32_t g = 0u; g < 64u; g += 16u) {
            __m128i m0 = _mm_loadu_si128((const __m128i *)zc_subbit_sign_mask4_lut((uint32_t)(word & 0xFu)));
            word >>= 4u;
            __m128i m1 = _mm_loadu_si128((const __m128i *)zc_subbit_sign_mask4_lut((uint32_t)(word & 0xFu)));
            word >>= 4u;
            __m128i m2 = _mm_loadu_si128((const __m128i *)zc_subbit_sign_mask4_lut((uint32_t)(word & 0xFu)));
            word >>= 4u;
            __m128i m3 = _mm_loadu_si128((const __m128i *)zc_subbit_sign_mask4_lut((uint32_t)(word & 0xFu)));
            word >>= 4u;

            __m256 mask01 = _mm256_castsi256_ps(_mm256_insertf128_si256(_mm256_castsi128_si256(m0), m1, 1));
            __m256 mask23 = _mm256_castsi256_ps(_mm256_insertf128_si256(_mm256_castsi128_si256(m2), m3, 1));

            __m256 x0 = _mm256_loadu_ps(vw + g + 0u);
            __m256 x1 = _mm256_loadu_ps(vw + g + 8u);

            acc0 = _mm256_add_ps(acc0, _mm256_xor_ps(x0, mask01));
            acc1 = _mm256_add_ps(acc1, _mm256_xor_ps(x1, mask23));
        }
    }
    __m256 vsum = _mm256_add_ps(acc0, acc1);
    __m128 lo = _mm256_castps256_ps128(vsum);
    __m128 hi = _mm256_extractf128_ps(vsum, 1);
    __m128 s4 = _mm_add_ps(lo, hi);
    s4 = _mm_add_ps(s4, _mm_movehl_ps(s4, s4));
    s4 = _mm_add_ss(s4, _mm_shuffle_ps(s4, s4, 1));
    float total = _mm_cvtss_f32(s4);
#else
    float a0 = 0.0f, a1 = 0.0f, a2 = 0.0f, a3 = 0.0f;
    for (uint32_t w = 0u; w < full_words; ++w) {
        uint64_t word = bits[w];
        const float *vw = v + (size_t)w * 64u;
        for (uint32_t b = 0u; b < 64u; b += 4u) {
            a0 += ((word & 1ULL) ? vw[b + 0u] : -vw[b + 0u]);
            word >>= 1u;
            a1 += ((word & 1ULL) ? vw[b + 1u] : -vw[b + 1u]);
            word >>= 1u;
            a2 += ((word & 1ULL) ? vw[b + 2u] : -vw[b + 2u]);
            word >>= 1u;
            a3 += ((word & 1ULL) ? vw[b + 3u] : -vw[b + 3u]);
            word >>= 1u;
        }
    }
    float total = (a0 + a1) + (a2 + a3);
#endif

    if (rem != 0u) {
        uint64_t tail = bits[full_words];
        const float *vt = v + (size_t)full_words * 64u;
        for (uint32_t b = 0u; b < rem; ++b) {
            total += ((tail & 1ULL) ? vt[b] : -vt[b]);
            tail >>= 1u;
        }
    }
    return total;
}

/*
 * Exact 1-bit XNOR + popcount bipolar inner product (64 MACs per word!):
 *   sum_{j=0}^{len-1} sign(b_j) * sign(a_j) = 2 * popcount(~(b ^ a)) - len
 * Certified in `lean4/ZcSubBitCodec.lean` (`xnor_popcount_dot_identity`).
 */
static inline int32_t zc_subbit_xnor_popcnt_dot(
    const uint64_t *b_bits,
    const uint64_t *a_bits,
    uint32_t len
) {
    const uint32_t full_words = len >> 6u;
    const uint32_t rem = len & 63u;
    uint32_t eq_count = 0u;

    for (uint32_t w = 0u; w < full_words; ++w) {
        eq_count += zc_subbit_popcnt64(~(b_bits[w] ^ a_bits[w]));
    }
    if (rem != 0u) {
        uint64_t mask = (1ULL << rem) - 1ULL;
        eq_count += zc_subbit_popcnt64((~(b_bits[full_words] ^ a_bits[full_words])) & mask);
    }
    return (int32_t)((int64_t)eq_count * 2LL - (int64_t)len);
}

/*
 * Zero-materialization NanoQuant / LittleBit-2 GEMV accumulating into `y`:
 *   y += sum_{c=0}^{C-1} diag(s_r) * B1 * diag(s_z) * B2 * diag(s_c) * x
 * Uses caller-provided `scratch` (length >= cols + max_rank), ZERO malloc!
 */
static inline int zc_littlebit_gemv_f32_accum(
    const ZcLittleBitMatrix *mat,
    const float *x,
    float *y,
    float *scratch,
    size_t scratch_len
) {
    if (!mat || !mat->factors || mat->num_factors == 0u || !x || !y || !scratch) {
        return ZC_SUBBIT_ERR_ARG;
    }
    const size_t req = zc_littlebit_scratch_floats(mat);
    if (scratch_len < req) {
        return ZC_SUBBIT_ERR_SCRATCH;
    }
    const uint32_t m = mat->rows;
    const uint32_t n = mat->cols;
    float *x_scaled = scratch;
    float *z_buf = scratch + (size_t)n;

    for (uint32_t c = 0u; c < mat->num_factors; ++c) {
        const ZcLittleBitFactor *f = &mat->factors[c];
        if (!f->b1_bits || !f->b2_bits || f->rank == 0u) {
            return ZC_SUBBIT_ERR_ARG;
        }
        const uint32_t r = f->rank;

        /* Stage 1: x_scaled[j] = s_c[j] * x[j] (skip copy if s_c == NULL) */
        const float *x_in = x;
        if (f->s_c != NULL) {
            for (uint32_t j = 0u; j < n; ++j) {
                x_scaled[j] = f->s_c[j] * x[j];
            }
            x_in = x_scaled;
        }

        /* Stage 2: z[k] = s_z[k] * sign_dot(B2[k], x_in) — 0 fmul in inner loop */
        for (uint32_t k = 0u; k < r; ++k) {
            const uint64_t *b2_row = f->b2_bits + (size_t)k * (size_t)f->b2_words;
            float dot = zc_subbit_sign_dot_f32(b2_row, x_in, n);
            z_buf[k] = (f->s_z != NULL) ? (f->s_z[k] * dot) : dot;
        }

        /* Stage 3: y[i] += s_r[i] * sign_dot(B1[i], z) — 0 fmul in inner loop */
        for (uint32_t i = 0u; i < m; ++i) {
            const uint64_t *b1_row = f->b1_bits + (size_t)i * (size_t)f->b1_words;
            float dot = zc_subbit_sign_dot_f32(b1_row, z_buf, r);
            y[i] += (f->s_r != NULL) ? (f->s_r[i] * dot) : dot;
        }
    }
    return ZC_SUBBIT_OK;
}

static inline int zc_littlebit_gemv_f32(
    const ZcLittleBitMatrix *mat,
    const float *x,
    float *y,
    float *scratch,
    size_t scratch_len
) {
    if (!mat || !y) {
        return ZC_SUBBIT_ERR_ARG;
    }
    for (uint32_t i = 0u; i < mat->rows; ++i) {
        y[i] = 0.0f;
    }
    return zc_littlebit_gemv_f32_accum(mat, x, y, scratch, scratch_len);
}

/*
 * Greedy residual multi-bit activation bit-slicer (zero malloc, uses caller `residual_buf[n]`):
 *   x ~= sum_{b=0}^{num_planes-1} out_scales[b] * sign(out_planes[b]).
 * If `s_c != NULL`, absorbs column scale `s_c[j] * x[j]` prior to bit-slicing.
 */
static inline int zc_bitsliced_encode_f32(
    const float *x,
    const float *s_c,
    uint32_t n,
    uint32_t num_planes,
    uint64_t *out_planes,
    float *out_scales,
    float *residual_buf
) {
    if (!x || !out_planes || !out_scales || !residual_buf || n == 0u || num_planes == 0u) {
        return ZC_SUBBIT_ERR_ARG;
    }
    const uint32_t wpp = zc_littlebit_words(n);
    for (uint32_t j = 0u; j < n; ++j) {
        residual_buf[j] = (s_c != NULL) ? (s_c[j] * x[j]) : x[j];
    }
    for (uint32_t b = 0u; b < num_planes; ++b) {
        uint64_t *plane = out_planes + (size_t)b * (size_t)wpp;
        float abs_sum = 0.0f;
        for (uint32_t j = 0u; j < n; ++j) {
            abs_sum += zc_subbit_fabsf(residual_buf[j]);
        }
        float alpha = abs_sum / (float)n;
        out_scales[b] = alpha;
        zc_littlebit_pack_signs_f32(residual_buf, n, plane);
        for (uint32_t j = 0u; j < n; ++j) {
            float sgn = (residual_buf[j] >= 0.0f) ? 1.0f : -1.0f;
            residual_buf[j] -= alpha * sgn;
        }
    }
    return ZC_SUBBIT_OK;
}

/*
 * Zero-materialization XNOR + Popcount GEMV for 1-bit or multi-bit bit-sliced activations:
 *   x_bits represents x ~= sum_{b=0}^{B-1} alpha_b * a_b (with s_c absorbed or unit).
 *   Stage 1 (B2 * x_bits): 64 MACs per `xnor` + `popcnt` instruction!
 *   Stage 2 (B1 * z): 0-fmul sign-dot accumulation into `y`.
 * Uses caller-provided `scratch` (length >= max_rank), ZERO malloc!
 */
static inline int zc_littlebit_gemv_xnor_popcnt(
    const ZcLittleBitMatrix *mat,
    const ZcBitSlicedVec *x_bits,
    float *y,
    float *scratch,
    size_t scratch_len
) {
    if (!mat || !mat->factors || mat->num_factors == 0u || !x_bits ||
        !x_bits->planes || !x_bits->scales || x_bits->num_planes == 0u || !y || !scratch) {
        return ZC_SUBBIT_ERR_ARG;
    }
    if (x_bits->len != mat->cols) {
        return ZC_SUBBIT_ERR_BOUNDS;
    }
    const uint32_t m = mat->rows;
    const uint32_t n = mat->cols;
    uint32_t max_r = 0u;
    for (uint32_t c = 0u; c < mat->num_factors; ++c) {
        if (mat->factors[c].rank > max_r) {
            max_r = mat->factors[c].rank;
        }
    }
    if (scratch_len < (size_t)max_r) {
        return ZC_SUBBIT_ERR_SCRATCH;
    }

    for (uint32_t i = 0u; i < m; ++i) {
        y[i] = 0.0f;
    }

    for (uint32_t c = 0u; c < mat->num_factors; ++c) {
        const ZcLittleBitFactor *f = &mat->factors[c];
        if (!f->b1_bits || !f->b2_bits || f->rank == 0u) {
            return ZC_SUBBIT_ERR_ARG;
        }
        const uint32_t r = f->rank;

        /* Stage 1: z[k] = s_z[k] * sum_b alpha_b * (2 * popcnt(~(B2[k] ^ a_b)) - n) */
        for (uint32_t k = 0u; k < r; ++k) {
            const uint64_t *b2_row = f->b2_bits + (size_t)k * (size_t)f->b2_words;
            float dot_k = 0.0f;
            for (uint32_t b = 0u; b < x_bits->num_planes; ++b) {
                const uint64_t *a_plane = x_bits->planes + (size_t)b * (size_t)x_bits->words_per_plane;
                int32_t ip = zc_subbit_xnor_popcnt_dot(b2_row, a_plane, n);
                dot_k += x_bits->scales[b] * (float)ip;
            }
            scratch[k] = (f->s_z != NULL) ? (f->s_z[k] * dot_k) : dot_k;
        }

        /* Stage 2: y[i] += s_r[i] * sign_dot(B1[i], z) */
        for (uint32_t i = 0u; i < m; ++i) {
            const uint64_t *b1_row = f->b1_bits + (size_t)i * (size_t)f->b1_words;
            float dot = zc_subbit_sign_dot_f32(b1_row, scratch, r);
            y[i] += (f->s_r != NULL) ? (f->s_r[i] * dot) : dot;
        }
    }
    return ZC_SUBBIT_OK;
}

/* ============================================================================
 * Mode 5: Composable Linear Operator Sum (`ZcLinearOp`)
 *   y = BaseCodec(x) + ResidualLittleBit(x) with ZERO malloc!
 * ============================================================================ */

typedef enum {
    ZC_OP_BITNET158 = 0,
    ZC_OP_FP4_E2M1  = 1,
    ZC_OP_VQ05      = 2,
    ZC_OP_LITTLEBIT = 3
} ZcCodecKind;

typedef struct ZcLinearOp ZcLinearOp;
struct ZcLinearOp {
    ZcCodecKind kind;
    uint32_t    rows;
    uint32_t    cols;
    union {
        ZcBitNet158Matrix bitnet158;
        ZcFp4E2M1Matrix   fp4;
        ZcVq05Matrix      vq05;
        ZcLittleBitMatrix littlebit;
    } base;
    const ZcLittleBitMatrix *residual; /* optional low-rank binary residual / LoRA (NULL if none) */
};

static inline size_t zc_linear_op_scratch_floats(const ZcLinearOp *op) {
    if (!op) {
        return 0u;
    }
    size_t req = 0u;
    if (op->kind == ZC_OP_LITTLEBIT) {
        req = zc_littlebit_scratch_floats(&op->base.littlebit);
    }
    if (op->residual != NULL) {
        size_t res_req = zc_littlebit_scratch_floats(op->residual);
        if (res_req > req) {
            req = res_req;
        }
    }
    return req;
}

static inline int zc_linear_op_apply(
    const ZcLinearOp *op,
    const float *x,
    float *y,
    float *scratch,
    size_t scratch_len
) {
    if (!op || !x || !y) {
        return ZC_SUBBIT_ERR_ARG;
    }
    int rc = ZC_SUBBIT_OK;
    switch (op->kind) {
    case ZC_OP_BITNET158:
        if (op->base.bitnet158.rows != op->rows || op->base.bitnet158.cols != op->cols) {
            return ZC_SUBBIT_ERR_BOUNDS;
        }
        rc = zc_bitnet158_gemv(&op->base.bitnet158, x, y);
        break;
    case ZC_OP_FP4_E2M1:
        if (op->base.fp4.rows != op->rows || op->base.fp4.cols != op->cols) {
            return ZC_SUBBIT_ERR_BOUNDS;
        }
        rc = zc_fp4_gemv(&op->base.fp4, x, y);
        break;
    case ZC_OP_VQ05:
        if (op->base.vq05.rows != op->rows || op->base.vq05.cols != op->cols) {
            return ZC_SUBBIT_ERR_BOUNDS;
        }
        rc = zc_vq05_gemv(&op->base.vq05, x, y);
        break;
    case ZC_OP_LITTLEBIT:
        if (op->base.littlebit.rows != op->rows || op->base.littlebit.cols != op->cols) {
            return ZC_SUBBIT_ERR_BOUNDS;
        }
        rc = zc_littlebit_gemv_f32(&op->base.littlebit, x, y, scratch, scratch_len);
        break;
    default:
        return ZC_SUBBIT_ERR_MODE;
    }
    if (rc != ZC_SUBBIT_OK) {
        return rc;
    }
    if (op->residual != NULL) {
        if (op->residual->rows != op->rows || op->residual->cols != op->cols) {
            return ZC_SUBBIT_ERR_BOUNDS;
        }
        rc = zc_littlebit_gemv_f32_accum(op->residual, x, y, scratch, scratch_len);
    }
    return rc;
}

/* ============================================================================
 * Mode 6: BITCOS (2026) Sparse Ternary Codec (`ZcBitcosRow`)
 *
 *   1-bit presence bitmap `p_i` + packed sign bit `n_i` ONLY for non-zero weights:
 *     - Exact payload bit budget: `N + (N - Z) = 2*N - Z` bits = `2 - z` bpw.
 *     - Strictly beats 1.625 bpw whenever zero-density `z > 0.375` (`8*Z > 3*N`)
 *       and beats 5-trit 1.60 bpw whenever `z > 0.40` (`5*Z > 2*N`).
 *     - Branchless reconstruction: `w_i = p_i - 2 * n_i` in {-1, 0, +1} (n_i <= p_i).
 *     - 0 floating-point multiplications in inner dot-product (AVX2 / NEON / scalar).
 *   Certified in `lean4/ZcAiUltraMemV2Cert.lean`.
 * ============================================================================ */

typedef struct ZcBitcosRow {
    const uint8_t *presence; /* ceil(cols / 8) bytes: bit j = 1 iff w_j != 0 */
    const uint8_t *signs;    /* ceil(nnz / 8) bytes: bit k = 1 iff k-th nz is -1, 0 iff +1 */
    uint32_t       cols;
    uint32_t       nnz;      /* non-zero count <= cols */
    float          scale;    /* per-row float scale */
} ZcBitcosRow;

static inline uint32_t zc_bitcos_presence_bytes(uint32_t cols) {
    return (cols + 7u) / 8u;
}

static inline uint32_t zc_bitcos_sign_bytes(uint32_t nnz) {
    return (nnz + 7u) / 8u;
}

static inline size_t zc_bitcos_payload_bits(uint32_t cols, uint32_t nnz) {
    return (size_t)cols + (size_t)nnz;
}

static inline uint32_t zc_bitcos_popcnt4(uint32_t nib) {
    static const uint8_t lut[16] = {
        0u, 1u, 1u, 2u, 1u, 2u, 2u, 3u,
        1u, 2u, 2u, 3u, 2u, 3u, 3u, 4u
    };
    return (uint32_t)lut[nib & 0x0Fu];
}

static inline uint32_t zc_bitcos_popcnt8(uint8_t x) {
    return zc_bitcos_popcnt4((uint32_t)(x & 0x0Fu))
         + zc_bitcos_popcnt4((uint32_t)((x >> 4u) & 0x0Fu));
}

/* Extract `count` (0..8) consecutive sign bits starting at `sign_bit_off` without OOB reads. */
static inline uint32_t zc_bitcos_extract_signs8(
    const uint8_t *signs,
    uint32_t       sign_bit_off,
    uint32_t       count
) {
    uint32_t byte_i;
    uint32_t bit_o;
    uint32_t v;
    if (count == 0u) {
        return 0u;
    }
    byte_i = sign_bit_off >> 3u;
    bit_o  = sign_bit_off & 7u;
    v = (uint32_t)signs[byte_i] >> bit_o;
    if ((bit_o + count) > 8u) {
        v |= ((uint32_t)signs[byte_i + 1u]) << (8u - bit_o);
    }
    return v & ((1u << count) - 1u);
}

/* O(1) branchless 4-bit PDEP LUT: deposits packed sign bits into set bits of 4-bit `p_nib`. */
static inline uint8_t zc_bitcos_pdep4(uint32_t p_nib, uint32_t s_bits) {
    static const uint8_t tbl[16][16] = {
        {0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0},
        {0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1},
        {0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2},
        {0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3},
        {0,4,0,4,0,4,0,4,0,4,0,4,0,4,0,4},
        {0,1,4,5,0,1,4,5,0,1,4,5,0,1,4,5},
        {0,2,4,6,0,2,4,6,0,2,4,6,0,2,4,6},
        {0,1,2,3,4,5,6,7,0,1,2,3,4,5,6,7},
        {0,8,0,8,0,8,0,8,0,8,0,8,0,8,0,8},
        {0,1,8,9,0,1,8,9,0,1,8,9,0,1,8,9},
        {0,2,8,10,0,2,8,10,0,2,8,10,0,2,8,10},
        {0,1,2,3,8,9,10,11,0,1,2,3,8,9,10,11},
        {0,4,8,12,0,4,8,12,0,4,8,12,0,4,8,12},
        {0,1,4,5,8,9,12,13,0,1,4,5,8,9,12,13},
        {0,2,4,6,8,10,12,14,0,2,4,6,8,10,12,14},
        {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15}
    };
    return tbl[p_nib & 0x0Fu][s_bits & 0x0Fu];
}

/* Deposit packed sign bits into set-bit positions of `p_byte` -> `n_byte` (n_byte & ~p_byte == 0). */
static inline uint8_t zc_bitcos_scatter_neg8(uint8_t p_byte, uint32_t packed_signs) {
    uint32_t p_lo = (uint32_t)(p_byte & 0x0Fu);
    uint32_t p_hi = (uint32_t)((p_byte >> 4u) & 0x0Fu);
    uint32_t c_lo = zc_bitcos_popcnt4(p_lo);
    uint8_t  n_lo = zc_bitcos_pdep4(p_lo, packed_signs);
    uint8_t  n_hi = zc_bitcos_pdep4(p_hi, packed_signs >> c_lo);
    return (uint8_t)(n_lo | (uint8_t)(n_hi << 4u));
}

/* 16-entry 4-lane IEEE-754 AND mask LUT for BITCOS presence nibbles (bit=1 -> all 1s, 0 -> 0). */
static inline const uint32_t *zc_bitcos_and_mask4_lut(uint32_t nibble) {
    static const uint32_t lut[16][4] = {
        {0x00000000u, 0x00000000u, 0x00000000u, 0x00000000u},
        {0xFFFFFFFFu, 0x00000000u, 0x00000000u, 0x00000000u},
        {0x00000000u, 0xFFFFFFFFu, 0x00000000u, 0x00000000u},
        {0xFFFFFFFFu, 0xFFFFFFFFu, 0x00000000u, 0x00000000u},
        {0x00000000u, 0x00000000u, 0xFFFFFFFFu, 0x00000000u},
        {0xFFFFFFFFu, 0x00000000u, 0xFFFFFFFFu, 0x00000000u},
        {0x00000000u, 0xFFFFFFFFu, 0xFFFFFFFFu, 0x00000000u},
        {0xFFFFFFFFu, 0xFFFFFFFFu, 0xFFFFFFFFu, 0x00000000u},
        {0x00000000u, 0x00000000u, 0x00000000u, 0xFFFFFFFFu},
        {0xFFFFFFFFu, 0x00000000u, 0x00000000u, 0xFFFFFFFFu},
        {0x00000000u, 0xFFFFFFFFu, 0x00000000u, 0xFFFFFFFFu},
        {0xFFFFFFFFu, 0xFFFFFFFFu, 0x00000000u, 0xFFFFFFFFu},
        {0x00000000u, 0x00000000u, 0xFFFFFFFFu, 0xFFFFFFFFu},
        {0xFFFFFFFFu, 0x00000000u, 0xFFFFFFFFu, 0xFFFFFFFFu},
        {0x00000000u, 0xFFFFFFFFu, 0xFFFFFFFFu, 0xFFFFFFFFu},
        {0xFFFFFFFFu, 0xFFFFFFFFu, 0xFFFFFFFFu, 0xFFFFFFFFu}
    };
    return lut[nibble & 0x0Fu];
}

/* 16-entry 4-lane IEEE-754 XOR sign-flip LUT for BITCOS negative nibbles (bit=1 -> 0x80000000). */
static inline const uint32_t *zc_bitcos_xor_mask4_lut(uint32_t nibble) {
    static const uint32_t lut[16][4] = {
        {0x00000000u, 0x00000000u, 0x00000000u, 0x00000000u},
        {0x80000000u, 0x00000000u, 0x00000000u, 0x00000000u},
        {0x00000000u, 0x80000000u, 0x00000000u, 0x00000000u},
        {0x80000000u, 0x80000000u, 0x00000000u, 0x00000000u},
        {0x00000000u, 0x00000000u, 0x80000000u, 0x00000000u},
        {0x80000000u, 0x00000000u, 0x80000000u, 0x00000000u},
        {0x00000000u, 0x80000000u, 0x80000000u, 0x00000000u},
        {0x80000000u, 0x80000000u, 0x80000000u, 0x00000000u},
        {0x00000000u, 0x00000000u, 0x00000000u, 0x80000000u},
        {0x80000000u, 0x00000000u, 0x00000000u, 0x80000000u},
        {0x00000000u, 0x80000000u, 0x00000000u, 0x80000000u},
        {0x80000000u, 0x80000000u, 0x00000000u, 0x80000000u},
        {0x00000000u, 0x00000000u, 0x80000000u, 0x80000000u},
        {0x80000000u, 0x00000000u, 0x80000000u, 0x80000000u},
        {0x00000000u, 0x80000000u, 0x80000000u, 0x80000000u},
        {0x80000000u, 0x80000000u, 0x80000000u, 0x80000000u}
    };
    return lut[nibble & 0x0Fu];
}

/* Pack `cols` ternary weights in {-1, 0, +1} into BITCOS presence + packed sign bitstreams. */
static inline int zc_bitcos_pack(
    const int8_t *w_ternary,
    uint32_t      cols,
    float         scale,
    uint8_t      *out_presence,
    uint8_t      *out_signs,
    ZcBitcosRow  *out_row
) {
    uint32_t pbytes;
    uint32_t nnz = 0u;
    uint32_t j;
    if (!w_ternary || !out_presence || !out_row || cols == 0u) {
        return ZC_SUBBIT_ERR_ARG;
    }
    pbytes = zc_bitcos_presence_bytes(cols);
    memset(out_presence, 0, (size_t)pbytes);
    for (j = 0u; j < cols; ++j) {
        int8_t w = w_ternary[j];
        if (w != 0) {
            if (!out_signs) {
                return ZC_SUBBIT_ERR_ARG;
            }
            out_presence[j >> 3u] = (uint8_t)(out_presence[j >> 3u] | (uint8_t)(1u << (j & 7u)));
            if ((nnz & 7u) == 0u) {
                out_signs[nnz >> 3u] = 0u;
            }
            if (w < 0) {
                out_signs[nnz >> 3u] = (uint8_t)(out_signs[nnz >> 3u] | (uint8_t)(1u << (nnz & 7u)));
            }
            nnz += 1u;
        }
    }
    out_row->presence = out_presence;
    out_row->signs    = out_signs;
    out_row->cols     = cols;
    out_row->nnz      = nnz;
    out_row->scale    = scale;
    return ZC_SUBBIT_OK;
}

/* Branchless unpack of a BITCOS row into {-1, 0, +1} using `w_i = p_i - 2 * n_i`. */
static inline int zc_bitcos_unpack(const ZcBitcosRow *row, int8_t *out_ternary) {
    uint32_t pbytes;
    uint32_t sign_off = 0u;
    uint32_t bi;
    if (!row || !row->presence || !out_ternary || row->cols == 0u) {
        return ZC_SUBBIT_ERR_ARG;
    }
    if (row->nnz > 0u && !row->signs) {
        return ZC_SUBBIT_ERR_ARG;
    }
    pbytes = zc_bitcos_presence_bytes(row->cols);
    for (bi = 0u; bi < pbytes; ++bi) {
        uint32_t base = bi * 8u;
        uint32_t lim  = ((base + 8u) <= row->cols) ? 8u : (row->cols - base);
        uint8_t  valid_mask = (lim == 8u) ? 0xFFu : (uint8_t)((1u << lim) - 1u);
        uint8_t  p_byte = (uint8_t)(row->presence[bi] & valid_mask);
        uint32_t cnt    = zc_bitcos_popcnt8(p_byte);
        uint32_t s_bits = (cnt > 0u) ? zc_bitcos_extract_signs8(row->signs, sign_off, cnt) : 0u;
        uint8_t  n_byte = zc_bitcos_scatter_neg8(p_byte, s_bits);
        uint32_t b;
        sign_off += cnt;
        for (b = 0u; b < lim; ++b) {
            int32_t p_i = (int32_t)((p_byte >> b) & 1u);
            int32_t n_i = (int32_t)((n_byte >> b) & 1u);
            out_ternary[base + b] = (int8_t)(p_i - (2 * n_i));
        }
    }
    return ZC_SUBBIT_OK;
}

/* Branchless 0-fmul BITCOS sparse ternary dot product (AVX2 / NEON / scalar fallback). */
static inline float zc_bitcos_dot_f32(const ZcBitcosRow *row, const float *x) {
    uint32_t full_bytes;
    uint32_t rem;
    uint32_t sign_off = 0u;
    uint32_t bi;
    float    total = 0.0f;

    if (!row || !row->presence || !x || row->cols == 0u) {
        return 0.0f;
    }
    if (row->nnz == 0u) {
        return 0.0f;
    }
    if (!row->signs) {
        return 0.0f;
    }

    full_bytes = row->cols >> 3u;
    rem        = row->cols & 7u;

#if ZC_SUBBIT_HAS_AVX2
    {
        __m256 vacc = _mm256_setzero_ps();
        for (bi = 0u; bi < full_bytes; ++bi) {
            uint8_t p_byte = row->presence[bi];
            if (p_byte == 0u) {
                continue;
            }
            uint32_t cnt    = zc_bitcos_popcnt8(p_byte);
            uint32_t s_bits = zc_bitcos_extract_signs8(row->signs, sign_off, cnt);
            uint8_t  n_byte = zc_bitcos_scatter_neg8(p_byte, s_bits);
            sign_off += cnt;

            __m128i a_lo = _mm_loadu_si128((const __m128i *)zc_bitcos_and_mask4_lut((uint32_t)(p_byte & 0x0Fu)));
            __m128i a_hi = _mm_loadu_si128((const __m128i *)zc_bitcos_and_mask4_lut((uint32_t)(p_byte >> 4u)));
            __m128i x_lo = _mm_loadu_si128((const __m128i *)zc_bitcos_xor_mask4_lut((uint32_t)(n_byte & 0x0Fu)));
            __m128i x_hi = _mm_loadu_si128((const __m128i *)zc_bitcos_xor_mask4_lut((uint32_t)(n_byte >> 4u)));

            __m256 and_m = _mm256_castsi256_ps(_mm256_insertf128_si256(_mm256_castsi128_si256(a_lo), a_hi, 1));
            __m256 xor_m = _mm256_castsi256_ps(_mm256_insertf128_si256(_mm256_castsi128_si256(x_lo), x_hi, 1));
            __m256 vx    = _mm256_loadu_ps(x + ((size_t)bi * 8u));
            vacc = _mm256_add_ps(vacc, _mm256_xor_ps(_mm256_and_ps(vx, and_m), xor_m));
        }
        {
            __m128 lo = _mm256_castps256_ps128(vacc);
            __m128 hi = _mm256_extractf128_ps(vacc, 1);
            __m128 s4 = _mm_add_ps(lo, hi);
            s4 = _mm_add_ps(s4, _mm_movehl_ps(s4, s4));
            s4 = _mm_add_ss(s4, _mm_shuffle_ps(s4, s4, 1));
            total = _mm_cvtss_f32(s4);
        }
    }
#elif ZC_SUBBIT_HAS_NEON
    {
        float32x4_t acc0 = vdupq_n_f32(0.0f);
        float32x4_t acc1 = vdupq_n_f32(0.0f);
        for (bi = 0u; bi < full_bytes; ++bi) {
            uint8_t p_byte = row->presence[bi];
            if (p_byte == 0u) {
                continue;
            }
            uint32_t cnt    = zc_bitcos_popcnt8(p_byte);
            uint32_t s_bits = zc_bitcos_extract_signs8(row->signs, sign_off, cnt);
            uint8_t  n_byte = zc_bitcos_scatter_neg8(p_byte, s_bits);
            sign_off += cnt;

            const float *xb = x + ((size_t)bi * 8u);
            uint32x4_t am0 = vld1q_u32(zc_bitcos_and_mask4_lut((uint32_t)(p_byte & 0x0Fu)));
            uint32x4_t am1 = vld1q_u32(zc_bitcos_and_mask4_lut((uint32_t)(p_byte >> 4u)));
            uint32x4_t xm0 = vld1q_u32(zc_bitcos_xor_mask4_lut((uint32_t)(n_byte & 0x0Fu)));
            uint32x4_t xm1 = vld1q_u32(zc_bitcos_xor_mask4_lut((uint32_t)(n_byte >> 4u)));

            uint32x4_t vx0 = vreinterpretq_u32_f32(vld1q_f32(xb + 0u));
            uint32x4_t vx1 = vreinterpretq_u32_f32(vld1q_f32(xb + 4u));
            acc0 = vaddq_f32(acc0, vreinterpretq_f32_u32(veorq_u32(vandq_u32(vx0, am0), xm0)));
            acc1 = vaddq_f32(acc1, vreinterpretq_f32_u32(veorq_u32(vandq_u32(vx1, am1), xm1)));
        }
        total = vaddvq_f32(vaddq_f32(acc0, acc1));
    }
#else
    {
        float a0 = 0.0f, a1 = 0.0f, a2 = 0.0f, a3 = 0.0f;
        for (bi = 0u; bi < full_bytes; ++bi) {
            uint8_t p_byte = row->presence[bi];
            if (p_byte == 0u) {
                continue;
            }
            uint32_t cnt    = zc_bitcos_popcnt8(p_byte);
            uint32_t s_bits = zc_bitcos_extract_signs8(row->signs, sign_off, cnt);
            uint8_t  n_byte = zc_bitcos_scatter_neg8(p_byte, s_bits);
            sign_off += cnt;

            const float    *xb  = x + ((size_t)bi * 8u);
            const uint32_t *am0 = zc_bitcos_and_mask4_lut((uint32_t)(p_byte & 0x0Fu));
            const uint32_t *am1 = zc_bitcos_and_mask4_lut((uint32_t)(p_byte >> 4u));
            const uint32_t *xm0 = zc_bitcos_xor_mask4_lut((uint32_t)(n_byte & 0x0Fu));
            const uint32_t *xm1 = zc_bitcos_xor_mask4_lut((uint32_t)(n_byte >> 4u));

            a0 += zc_subbit_u32_to_f32((zc_subbit_f32_to_u32(xb[0]) & am0[0]) ^ xm0[0]);
            a1 += zc_subbit_u32_to_f32((zc_subbit_f32_to_u32(xb[1]) & am0[1]) ^ xm0[1]);
            a2 += zc_subbit_u32_to_f32((zc_subbit_f32_to_u32(xb[2]) & am0[2]) ^ xm0[2]);
            a3 += zc_subbit_u32_to_f32((zc_subbit_f32_to_u32(xb[3]) & am0[3]) ^ xm0[3]);
            a0 += zc_subbit_u32_to_f32((zc_subbit_f32_to_u32(xb[4]) & am1[0]) ^ xm1[0]);
            a1 += zc_subbit_u32_to_f32((zc_subbit_f32_to_u32(xb[5]) & am1[1]) ^ xm1[1]);
            a2 += zc_subbit_u32_to_f32((zc_subbit_f32_to_u32(xb[6]) & am1[2]) ^ xm1[2]);
            a3 += zc_subbit_u32_to_f32((zc_subbit_f32_to_u32(xb[7]) & am1[3]) ^ xm1[3]);
        }
        total = (a0 + a1) + (a2 + a3);
    }
#endif

    if (rem != 0u) {
        uint8_t  valid_mask = (uint8_t)((1u << rem) - 1u);
        uint8_t  p_byte = (uint8_t)(row->presence[full_bytes] & valid_mask);
        if (p_byte != 0u) {
            uint32_t cnt    = zc_bitcos_popcnt8(p_byte);
            uint32_t s_bits = zc_bitcos_extract_signs8(row->signs, sign_off, cnt);
            uint8_t  n_byte = zc_bitcos_scatter_neg8(p_byte, s_bits);
            const float *xt = x + ((size_t)full_bytes * 8u);
            uint32_t b;
            for (b = 0u; b < rem; ++b) {
                uint32_t p_m = 0u - ((uint32_t)((p_byte >> b) & 1u));
                uint32_t n_m = ((uint32_t)((n_byte >> b) & 1u)) << 31u;
                total += zc_subbit_u32_to_f32((zc_subbit_f32_to_u32(xt[b]) & p_m) ^ n_m);
            }
        }
    }
    return row->scale * total;
}

static inline int zc_bitcos_gemv_f32(
    const ZcBitcosRow *rows_arr,
    uint32_t           num_rows,
    const float       *x,
    float             *y
) {
    uint32_t r;
    if (!rows_arr || !x || !y || num_rows == 0u) {
        return ZC_SUBBIT_ERR_ARG;
    }
    for (r = 0u; r < num_rows; ++r) {
        y[r] = zc_bitcos_dot_f32(&rows_arr[r], x);
    }
    return ZC_SUBBIT_OK;
}

/* ============================================================================
 * Mode 7: T-MAC Register-Tiled `K -> N -> M` LUT-GEMV (`zc_tmac_gemv_i2_f32`)
 *
 *   Keeps the 16-entry subset-sum LUT pinned in a 128-bit SIMD register
 *   (`vqtbl1q_s8` on ARM64 NEON / `_mm256_shuffle_epi8` (`pshufb`) on AVX2 +
 *   portable scalar fallback) while streaming 2-bit I2_S ternary weight bytes
 *   along `M` in `K -> N -> M` tile order — zero L1 LUT cache thrashing!
 *   Byte encoding per 4 weights: `lo_nib = pos_mask (w==+1)`, `hi_nib = neg_mask (w==-1)`.
 * ============================================================================ */

typedef struct ZcTmacI2Matrix {
    const uint8_t *packed_k_major; /* k_groups * rows bytes: [kg * rows + m] */
    const float   *row_scale;      /* rows floats (NULL => 1.0f) */
    uint32_t       rows;           /* M */
    uint32_t       cols;           /* K */
    uint32_t       k_groups;       /* (cols + 3u) / 4u */
} ZcTmacI2Matrix;

static inline uint32_t zc_tmac_i2_k_groups(uint32_t cols) {
    return (cols + 3u) / 4u;
}

static inline size_t zc_tmac_i2_packed_bytes(uint32_t rows, uint32_t cols) {
    return (size_t)zc_tmac_i2_k_groups(cols) * (size_t)rows;
}

static inline int zc_tmac_i2_pack(
    const int8_t   *w_ternary_rm,
    uint32_t        rows,
    uint32_t        cols,
    const float    *row_scale,
    uint8_t        *out_packed_k_major,
    ZcTmacI2Matrix *out_mat
) {
    uint32_t kg_cnt;
    uint32_t kg;
    if (!w_ternary_rm || !out_packed_k_major || !out_mat || rows == 0u || cols == 0u) {
        return ZC_SUBBIT_ERR_ARG;
    }
    kg_cnt = zc_tmac_i2_k_groups(cols);
    for (kg = 0u; kg < kg_cnt; ++kg) {
        uint32_t base = kg * 4u;
        uint32_t lim  = ((base + 4u) <= cols) ? 4u : (cols - base);
        uint8_t *dst  = out_packed_k_major + ((size_t)kg * (size_t)rows);
        uint32_t m;
        for (m = 0u; m < rows; ++m) {
            const int8_t *wrow = w_ternary_rm + ((size_t)m * (size_t)cols) + base;
            uint8_t pos_nib = 0u;
            uint8_t neg_nib = 0u;
            uint32_t b;
            for (b = 0u; b < lim; ++b) {
                if (wrow[b] > 0) {
                    pos_nib = (uint8_t)(pos_nib | (uint8_t)(1u << b));
                } else if (wrow[b] < 0) {
                    neg_nib = (uint8_t)(neg_nib | (uint8_t)(1u << b));
                }
            }
            dst[m] = (uint8_t)(pos_nib | (uint8_t)(neg_nib << 4u));
        }
    }
    out_mat->packed_k_major = out_packed_k_major;
    out_mat->row_scale      = row_scale;
    out_mat->rows           = rows;
    out_mat->cols           = cols;
    out_mat->k_groups       = kg_cnt;
    return ZC_SUBBIT_OK;
}

static inline void zc_tmac_build_lut16_i8(
    float   x0,
    float   x1,
    float   x2,
    float   x3,
    int8_t  out_lut[16],
    float  *out_scale
) {
    float f_lut[16];
    float amax = 0.0f;
    uint32_t idx;
    f_lut[0]  = 0.0f;
    f_lut[1]  = x0;
    f_lut[2]  = x1;
    f_lut[3]  = x0 + x1;
    f_lut[4]  = x2;
    f_lut[5]  = x0 + x2;
    f_lut[6]  = x1 + x2;
    f_lut[7]  = x0 + x1 + x2;
    f_lut[8]  = x3;
    f_lut[9]  = x0 + x3;
    f_lut[10] = x1 + x3;
    f_lut[11] = x0 + x1 + x3;
    f_lut[12] = x2 + x3;
    f_lut[13] = x0 + x2 + x3;
    f_lut[14] = x1 + x2 + x3;
    f_lut[15] = x0 + x1 + x2 + x3;

    for (idx = 1u; idx < 16u; ++idx) {
        float a = zc_subbit_fabsf(f_lut[idx]);
        if (a > amax) {
            amax = a;
        }
    }
    if (amax <= 1e-30f) {
        memset(out_lut, 0, 16u);
        *out_scale = 0.0f;
        return;
    }
    {
        float sc  = amax / 127.0f;
        float inv = 127.0f / amax;
        *out_scale = sc;
        out_lut[0] = 0;
        for (idx = 1u; idx < 16u; ++idx) {
            float v = f_lut[idx] * inv;
            int32_t q = (v >= 0.0f) ? (int32_t)(v + 0.5f) : (int32_t)(v - 0.5f);
            if (q > 127) {
                q = 127;
            } else if (q < -127) {
                q = -127;
            }
            out_lut[idx] = (int8_t)q;
        }
    }
}

/* Register-tiled `K -> N -> M` T-MAC I2_S LUT-GEMM (`x_col_major`: [batch_n x K], `y`: [batch_n x M]). */
static inline int zc_tmac_gemm_i2_f32(
    const ZcTmacI2Matrix *mat,
    const float          *x_col_major,
    uint32_t              batch_n,
    float                *y_col_major
) {
    uint32_t M;
    uint32_t K;
    uint32_t kg_cnt;
    uint32_t kg;
    uint32_t bn;
    uint32_t m;

    if (!mat || !mat->packed_k_major || !x_col_major || !y_col_major ||
        mat->rows == 0u || mat->cols == 0u || batch_n == 0u) {
        return ZC_SUBBIT_ERR_ARG;
    }

    M      = mat->rows;
    K      = mat->cols;
    kg_cnt = mat->k_groups;
    for (bn = 0u; bn < batch_n; ++bn) {
        float *yn = y_col_major + ((size_t)bn * (size_t)M);
        for (m = 0u; m < M; ++m) {
            yn[m] = 0.0f;
        }
    }

    /* K -> N -> M register-tiled loop order: LUT stays pinned in SIMD registers across M! */
    for (kg = 0u; kg < kg_cnt; ++kg) {
        const uint32_t kbase = kg * 4u;
        const uint8_t *w_col = mat->packed_k_major + ((size_t)kg * (size_t)M);

        for (bn = 0u; bn < batch_n; ++bn) {
            const float *xn = x_col_major + ((size_t)bn * (size_t)K);
            float       *yn = y_col_major + ((size_t)bn * (size_t)M);
            float x0 = (kbase + 0u < K) ? xn[kbase + 0u] : 0.0f;
            float x1 = (kbase + 1u < K) ? xn[kbase + 1u] : 0.0f;
            float x2 = (kbase + 2u < K) ? xn[kbase + 2u] : 0.0f;
            float x3 = (kbase + 3u < K) ? xn[kbase + 3u] : 0.0f;
            int8_t lut_i8[16];
            float  lscale = 0.0f;

            zc_tmac_build_lut16_i8(x0, x1, x2, x3, lut_i8, &lscale);
            if (lscale == 0.0f) {
                continue;
            }

            m = 0u;
#if ZC_SUBBIT_HAS_AVX2
            {
                const __m128i vtbl128 = _mm_loadu_si128((const __m128i *)lut_i8);
                const __m256i vtbl    = _mm256_broadcastsi128_si256(vtbl128);
                const __m256i vmask0f = _mm256_set1_epi8(0x0F);
                const __m256  vscale  = _mm256_set1_ps(lscale);

                for (; m + 32u <= M; m += 32u) {
                    __m256i raw  = _mm256_loadu_si256((const __m256i *)(w_col + m));
                    __m256i pidx = _mm256_and_si256(raw, vmask0f);
                    __m256i nidx = _mm256_and_si256(_mm256_srli_epi16(raw, 4), vmask0f);
                    __m256i vp   = _mm256_shuffle_epi8(vtbl, pidx);
                    __m256i vn   = _mm256_shuffle_epi8(vtbl, nidx);

                    __m128i vp_lo = _mm256_castsi256_si128(vp);
                    __m128i vp_hi = _mm256_extracti128_si256(vp, 1);
                    __m128i vn_lo = _mm256_castsi256_si128(vn);
                    __m128i vn_hi = _mm256_extracti128_si256(vn, 1);

                    __m256i d0 = _mm256_sub_epi32(_mm256_cvtepi8_epi32(vp_lo), _mm256_cvtepi8_epi32(vn_lo));
                    __m256i d1 = _mm256_sub_epi32(_mm256_cvtepi8_epi32(_mm_srli_si128(vp_lo, 8)),
                                                  _mm256_cvtepi8_epi32(_mm_srli_si128(vn_lo, 8)));
                    __m256i d2 = _mm256_sub_epi32(_mm256_cvtepi8_epi32(vp_hi), _mm256_cvtepi8_epi32(vn_hi));
                    __m256i d3 = _mm256_sub_epi32(_mm256_cvtepi8_epi32(_mm_srli_si128(vp_hi, 8)),
                                                  _mm256_cvtepi8_epi32(_mm_srli_si128(vn_hi, 8)));

                    _mm256_storeu_ps(yn + m + 0u,  _mm256_fmadd_ps(_mm256_cvtepi32_ps(d0), vscale, _mm256_loadu_ps(yn + m + 0u)));
                    _mm256_storeu_ps(yn + m + 8u,  _mm256_fmadd_ps(_mm256_cvtepi32_ps(d1), vscale, _mm256_loadu_ps(yn + m + 8u)));
                    _mm256_storeu_ps(yn + m + 16u, _mm256_fmadd_ps(_mm256_cvtepi32_ps(d2), vscale, _mm256_loadu_ps(yn + m + 16u)));
                    _mm256_storeu_ps(yn + m + 24u, _mm256_fmadd_ps(_mm256_cvtepi32_ps(d3), vscale, _mm256_loadu_ps(yn + m + 24u)));
                }
            }
#elif ZC_SUBBIT_HAS_NEON
            {
                const int8x16_t   vtbl    = vld1q_s8(lut_i8);
                const uint8x16_t  vmask0f = vdupq_n_u8(0x0Fu);
                const float32x4_t vscale  = vdupq_n_f32(lscale);

                for (; m + 16u <= M; m += 16u) {
                    uint8x16_t raw  = vld1q_u8(w_col + m);
                    uint8x16_t pidx = vandq_u8(raw, vmask0f);
                    uint8x16_t nidx = vshrq_n_u8(raw, 4);
                    int8x16_t  vp   = vqtbl1q_s8(vtbl, pidx);
                    int8x16_t  vn   = vqtbl1q_s8(vtbl, nidx);

                    int16x8_t d_lo = vsubl_s8(vget_low_s8(vp), vget_low_s8(vn));
                    int16x8_t d_hi = vsubl_s8(vget_high_s8(vp), vget_high_s8(vn));

                    float32x4_t f0 = vcvtq_f32_s32(vmovl_s16(vget_low_s16(d_lo)));
                    float32x4_t f1 = vcvtq_f32_s32(vmovl_s16(vget_high_s16(d_lo)));
                    float32x4_t f2 = vcvtq_f32_s32(vmovl_s16(vget_low_s16(d_hi)));
                    float32x4_t f3 = vcvtq_f32_s32(vmovl_s16(vget_high_s16(d_hi)));

                    vst1q_f32(yn + m + 0u,  vfmaq_f32(vld1q_f32(yn + m + 0u),  f0, vscale));
                    vst1q_f32(yn + m + 4u,  vfmaq_f32(vld1q_f32(yn + m + 4u),  f1, vscale));
                    vst1q_f32(yn + m + 8u,  vfmaq_f32(vld1q_f32(yn + m + 8u),  f2, vscale));
                    vst1q_f32(yn + m + 12u, vfmaq_f32(vld1q_f32(yn + m + 12u), f3, vscale));
                }
            }
#endif
            for (; m < M; ++m) {
                uint8_t packed_b = w_col[m];
                int32_t diff = (int32_t)lut_i8[packed_b & 0x0Fu]
                             - (int32_t)lut_i8[(packed_b >> 4u) & 0x0Fu];
                yn[m] += lscale * (float)diff;
            }
        }
    }

    if (mat->row_scale != NULL) {
        for (bn = 0u; bn < batch_n; ++bn) {
            float *yn = y_col_major + ((size_t)bn * (size_t)M);
            for (m = 0u; m < M; ++m) {
                yn[m] *= mat->row_scale[m];
            }
        }
    }
    return ZC_SUBBIT_OK;
}

static inline int zc_tmac_gemv_i2_f32(
    const ZcTmacI2Matrix *mat,
    const float          *x,
    float                *y
) {
    return zc_tmac_gemm_i2_f32(mat, x, 1u, y);
}

/* ============================================================================
 * Mode 8: LittleBit-2 Tri-Scale + Orthogonal Hadamard / Joint-ITQ Packing
 *         (`zc_littlebit2_pack`, `zc_littlebit2_gemv_f32`)
 *
 *   Absorbs orthogonal Hadamard + Joint-ITQ Givens rotation `R` (`R * R^T = I`)
 *   into latent binary factors `B1, B2` at pack time -> ZERO inference-time
 *   rotation overhead at `~0.1 - 0.5 bpw`!
 * ============================================================================ */

static inline float zc_subbit_sqrtf(float x) {
    uint32_t bits;
    uint32_t guess_bits;
    float    y;
    if (x <= 0.0f) {
        return 0.0f;
    }
    bits       = zc_subbit_f32_to_u32(x);
    guess_bits = (bits >> 1u) + 0x1FC00000u;
    y = zc_subbit_u32_to_f32(guess_bits);
    y = 0.5f * (y + (x / y));
    y = 0.5f * (y + (x / y));
    y = 0.5f * (y + (x / y));
    y = 0.5f * (y + (x / y));
    return y;
}

/* Normalized in-place Fast Walsh-Hadamard Transform (`H * H = I`) for power-of-2 `n_pow2`. */
static inline int zc_littlebit2_fwht_f32(float *vec, uint32_t n_pow2) {
    uint32_t h = 1u;
    uint32_t i;
    float    inv_sqrt;
    if (!vec || n_pow2 == 0u || (n_pow2 & (n_pow2 - 1u)) != 0u) {
        return ZC_SUBBIT_ERR_ARG;
    }
    if (n_pow2 == 1u) {
        return ZC_SUBBIT_OK;
    }
    if (n_pow2 >= 8u) {
        /* Radix-8 register-tiled fusion of stages h = 1, 2, 4. */
        for (i = 0u; i < n_pow2; i += 8u) {
            float x0 = vec[i + 0u], x1 = vec[i + 1u];
            float x2 = vec[i + 2u], x3 = vec[i + 3u];
            float x4 = vec[i + 4u], x5 = vec[i + 5u];
            float x6 = vec[i + 6u], x7 = vec[i + 7u];
            float s0 = x0 + x1, d0 = x0 - x1;
            float s1 = x2 + x3, d1 = x2 - x3;
            float s2 = x4 + x5, d2 = x4 - x5;
            float s3 = x6 + x7, d3 = x6 - x7;
            x0 = s0 + s1; x2 = s0 - s1;
            x1 = d0 + d1; x3 = d0 - d1;
            x4 = s2 + s3; x6 = s2 - s3;
            x5 = d2 + d3; x7 = d2 - d3;
            vec[i + 0u] = x0 + x4; vec[i + 4u] = x0 - x4;
            vec[i + 1u] = x1 + x5; vec[i + 5u] = x1 - x5;
            vec[i + 2u] = x2 + x6; vec[i + 6u] = x2 - x6;
            vec[i + 3u] = x3 + x7; vec[i + 7u] = x3 - x7;
        }
        h = 8u;
    }
    for (; h < n_pow2; h <<= 1u) {
        uint32_t step = h << 1u;
        for (i = 0u; i < n_pow2; i += step) {
            uint32_t j;
            for (j = i; j < i + h; ++j) {
                float a = vec[j];
                float b = vec[j + h];
                vec[j]     = a + b;
                vec[j + h] = a - b;
            }
        }
    }
    inv_sqrt = 1.0f / zc_subbit_sqrtf((float)n_pow2);
    for (i = 0u; i < n_pow2; ++i) {
        vec[i] *= inv_sqrt;
    }
    return ZC_SUBBIT_OK;
}

static inline size_t zc_littlebit2_pack_scratch_floats(
    uint32_t rows,
    uint32_t cols,
    uint32_t rank
) {
    return ((size_t)rows * (size_t)cols)
         + ((size_t)rows * (size_t)rank)
         + ((size_t)rank * (size_t)cols)
         + (size_t)rows + (size_t)cols + (size_t)rank;
}

/*
 * Offline LittleBit-2 packer with tri-scale `(s_r, s_z, s_c)` + orthogonal
 * Hadamard / Joint-ITQ rotation absorbed into `(B1, B2)` (0 malloc!).
 */
static inline int zc_littlebit2_pack(
    const float       *w_f32,
    uint32_t           rows,
    uint32_t           cols,
    uint32_t           rank,
    uint32_t           num_factors,
    uint64_t          *out_b1_bits,
    uint64_t          *out_b2_bits,
    float             *out_sr,
    float             *out_sz,
    float             *out_sc,
    ZcLittleBitFactor *out_factors,
    ZcLittleBitMatrix *out_mat,
    float             *scratch,
    size_t             scratch_len
) {
    size_t   req;
    uint32_t b1_words;
    uint32_t b2_words;
    uint32_t r_pow2;
    float   *res_mat;
    float   *u_mat;
    float   *v_mat;
    float   *u_vec;
    float   *v_vec;
    float   *tmp_r;
    uint32_t c;

    if (!w_f32 || !out_b1_bits || !out_b2_bits || !out_sr || !out_sz || !out_sc ||
        !out_factors || !out_mat || !scratch ||
        rows == 0u || cols == 0u || rank == 0u || num_factors == 0u) {
        return ZC_SUBBIT_ERR_ARG;
    }
    req = zc_littlebit2_pack_scratch_floats(rows, cols, rank);
    if (scratch_len < req) {
        return ZC_SUBBIT_ERR_SCRATCH;
    }

    b1_words = zc_littlebit_words(rank);
    b2_words = zc_littlebit_words(cols);

    r_pow2 = 1u;
    while ((r_pow2 << 1u) <= rank) {
        r_pow2 <<= 1u;
    }

    res_mat = scratch;
    u_mat   = res_mat + ((size_t)rows * (size_t)cols);
    v_mat   = u_mat   + ((size_t)rows * (size_t)rank);
    u_vec   = v_mat   + ((size_t)rank * (size_t)cols);
    v_vec   = u_vec   + (size_t)rows;
    tmp_r   = v_vec   + (size_t)cols;

    memcpy(res_mat, w_f32, (size_t)rows * (size_t)cols * sizeof(float));

    for (c = 0u; c < num_factors; ++c) {
        uint64_t *b1_c = out_b1_bits + ((size_t)c * (size_t)rows * (size_t)b1_words);
        uint64_t *b2_c = out_b2_bits + ((size_t)c * (size_t)rank * (size_t)b2_words);
        float    *sr_c = out_sr + ((size_t)c * (size_t)rows);
        float    *sz_c = out_sz + ((size_t)c * (size_t)rank);
        float    *sc_c = out_sc + ((size_t)c * (size_t)cols);
        uint32_t  i;
        uint32_t  j;
        uint32_t  k;

        /* 1. Column scale s_c[j] = absmean(R[:, j]), normalize residual columns. */
        for (j = 0u; j < cols; ++j) {
            float asum = 0.0f;
            for (i = 0u; i < rows; ++i) {
                asum += zc_subbit_fabsf(res_mat[(size_t)i * (size_t)cols + (size_t)j]);
            }
            float sc = asum / (float)rows;
            sc_c[j] = (sc > 1e-7f) ? sc : 1.0f;
            {
                float inv_sc = 1.0f / sc_c[j];
                for (i = 0u; i < rows; ++i) {
                    res_mat[(size_t)i * (size_t)cols + (size_t)j] *= inv_sc;
                }
            }
        }

        /* 2. Extract rank-r latent factors U[m x r], V[r x n] via deflated power iteration. */
        for (k = 0u; k < rank; ++k) {
            uint32_t it;
            float    v_norm = 0.0f;
            for (j = 0u; j < cols; ++j) {
                /* Deterministic non-degenerate seed per rank component */
                uint32_t h = ((k + 1u) * 2654435761u) ^ ((j + 1u) * 2246822519u);
                v_vec[j] = ((h & 1u) != 0u) ? 1.0f : -1.0f;
            }
            for (it = 0u; it < 5u; ++it) {
                float u_norm2 = 0.0f;
                for (i = 0u; i < rows; ++i) {
                    const float *rrow = res_mat + ((size_t)i * (size_t)cols);
                    float acc = 0.0f;
                    for (j = 0u; j < cols; ++j) {
                        acc += rrow[j] * v_vec[j];
                    }
                    u_vec[i] = acc;
                    u_norm2 += acc * acc;
                }
                if (u_norm2 <= 1e-24f) {
                    for (i = 0u; i < rows; ++i) { u_vec[i] = 0.0f; }
                    for (j = 0u; j < cols; ++j) { v_vec[j] = 0.0f; }
                    break;
                }
                {
                    float inv_u = 1.0f / zc_subbit_sqrtf(u_norm2);
                    for (i = 0u; i < rows; ++i) { u_vec[i] *= inv_u; }
                }
                {
                    float v_norm2 = 0.0f;
                    for (j = 0u; j < cols; ++j) {
                        float acc = 0.0f;
                        for (i = 0u; i < rows; ++i) {
                            acc += res_mat[(size_t)i * (size_t)cols + (size_t)j] * u_vec[i];
                        }
                        v_vec[j] = acc;
                        v_norm2 += acc * acc;
                    }
                    v_norm = zc_subbit_sqrtf(v_norm2);
                    if (v_norm <= 1e-12f) {
                        for (j = 0u; j < cols; ++j) { v_vec[j] = 0.0f; }
                        break;
                    }
                    if (it + 1u < 5u) {
                        float inv_v = 1.0f / v_norm;
                        for (j = 0u; j < cols; ++j) { v_vec[j] *= inv_v; }
                    }
                }
            }
            /* Split singular magnitude symmetrically: U[:, k] = sqrt(sigma)*u, V[k, :] = v/sqrt(sigma). */
            {
                float s_half = (v_norm > 1e-12f) ? zc_subbit_sqrtf(v_norm) : 0.0f;
                float inv_s  = (s_half > 1e-12f) ? (1.0f / s_half) : 0.0f;
                for (i = 0u; i < rows; ++i) {
                    float ui = u_vec[i] * s_half;
                    u_mat[(size_t)i * (size_t)rank + (size_t)k] = ui;
                }
                for (j = 0u; j < cols; ++j) {
                    float vj = v_vec[j] * inv_s;
                    v_mat[(size_t)k * (size_t)cols + (size_t)j] = vj;
                }
                /* Deflate res_mat for next rank component */
                for (i = 0u; i < rows; ++i) {
                    float ui = u_vec[i];
                    float *rrow = res_mat + ((size_t)i * (size_t)cols);
                    for (j = 0u; j < cols; ++j) {
                        rrow[j] -= ui * v_vec[j];
                    }
                }
            }
        }

        /* 3. Orthogonal Walsh-Hadamard + Joint-ITQ Givens rotation in latent rank space:
         *    U_rot = U * R, V_rot = R^T * V  (R * R^T = I => U_rot * V_rot == U * V!). */
        if (r_pow2 > 1u) {
            for (i = 0u; i < rows; ++i) {
                (void)zc_littlebit2_fwht_f32(u_mat + ((size_t)i * (size_t)rank), r_pow2);
            }
            for (j = 0u; j < cols; ++j) {
                for (k = 0u; k < r_pow2; ++k) {
                    tmp_r[k] = v_mat[(size_t)k * (size_t)cols + (size_t)j];
                }
                (void)zc_littlebit2_fwht_f32(tmp_r, r_pow2);
                for (k = 0u; k < r_pow2; ++k) {
                    v_mat[(size_t)k * (size_t)cols + (size_t)j] = tmp_r[k];
                }
            }

            /* 2 Joint-ITQ orthogonal Givens sweeps maximizing alignment of (U, V) with {-1, +1}. */
            for (uint32_t sweep = 0u; sweep < 2u; ++sweep) {
                uint32_t offset = sweep & 1u;
                for (k = offset; k + 1u < r_pow2; k += 2u) {
                    float c_sum = 0.0f;
                    float s_sum = 0.0f;
                    for (i = 0u; i < rows; ++i) {
                        float a = u_mat[(size_t)i * (size_t)rank + (size_t)k];
                        float b = u_mat[(size_t)i * (size_t)rank + (size_t)(k + 1u)];
                        float sa = (a >= 0.0f) ? 1.0f : -1.0f;
                        float sb = (b >= 0.0f) ? 1.0f : -1.0f;
                        c_sum += (a * sa) + (b * sb);
                        s_sum += (b * sa) - (a * sb);
                    }
                    for (j = 0u; j < cols; ++j) {
                        float a = v_mat[(size_t)k * (size_t)cols + (size_t)j];
                        float b = v_mat[(size_t)(k + 1u) * (size_t)cols + (size_t)j];
                        float sa = (a >= 0.0f) ? 1.0f : -1.0f;
                        float sb = (b >= 0.0f) ? 1.0f : -1.0f;
                        c_sum += (a * sa) + (b * sb);
                        s_sum += (b * sa) - (a * sb);
                    }
                    {
                        float norm = zc_subbit_sqrtf((c_sum * c_sum) + (s_sum * s_sum));
                        if (norm > 1e-12f) {
                            float cg = c_sum / norm;
                            float sg = s_sum / norm;
                            for (i = 0u; i < rows; ++i) {
                                float *ur = u_mat + ((size_t)i * (size_t)rank);
                                float a = ur[k];
                                float b = ur[k + 1u];
                                ur[k]      = (cg * a) + (sg * b);
                                ur[k + 1u] = (-sg * a) + (cg * b);
                            }
                            for (j = 0u; j < cols; ++j) {
                                float a = v_mat[(size_t)k * (size_t)cols + (size_t)j];
                                float b = v_mat[(size_t)(k + 1u) * (size_t)cols + (size_t)j];
                                v_mat[(size_t)k * (size_t)cols + (size_t)j]        = (cg * a) + (sg * b);
                                v_mat[(size_t)(k + 1u) * (size_t)cols + (size_t)j] = (-sg * a) + (cg * b);
                            }
                        }
                    }
                }
            }
        }

        /* 4. Pack binary signs (B1, B2) and fit tri-scale (s_r, s_z, s_c). */
        for (i = 0u; i < rows; ++i) {
            const float *ur = u_mat + ((size_t)i * (size_t)rank);
            float asum = 0.0f;
            for (k = 0u; k < rank; ++k) {
                asum += zc_subbit_fabsf(ur[k]);
            }
            sr_c[i] = asum / (float)rank;
            zc_littlebit_pack_signs_f32(ur, rank, b1_c + ((size_t)i * (size_t)b1_words));
        }
        for (k = 0u; k < rank; ++k) {
            const float *vr = v_mat + ((size_t)k * (size_t)cols);
            float asum = 0.0f;
            for (j = 0u; j < cols; ++j) {
                asum += zc_subbit_fabsf(vr[j]);
            }
            sz_c[k] = asum / (float)cols;
            zc_littlebit_pack_signs_f32(vr, cols, b2_c + ((size_t)k * (size_t)b2_words));
        }

        /* Optimal least-squares factor scale alpha_c absorbed into sz_c (guarantees monotone MSE drop). */
        {
            float num = 0.0f;
            float den = 0.0f;
            for (i = 0u; i < rows; ++i) {
                const float    *rrow = res_mat + ((size_t)i * (size_t)cols);
                const float    *ur   = u_mat + ((size_t)i * (size_t)rank);
                const uint64_t *b1r  = b1_c + ((size_t)i * (size_t)b1_words);
                float           sr_i = sr_c[i];
                for (j = 0u; j < cols; ++j) {
                    float uv_ij = 0.0f;
                    float q_ij  = 0.0f;
                    for (k = 0u; k < rank; ++k) {
                        uv_ij += ur[k] * v_mat[(size_t)k * (size_t)cols + (size_t)j];
                        {
                            float b1s = (float)zc_littlebit_get_sign(b1r, k);
                            float b2s = (float)zc_littlebit_get_sign(b2_c + ((size_t)k * (size_t)b2_words), j);
                            q_ij += b1s * sz_c[k] * b2s;
                        }
                    }
                    {
                        float t_ij = rrow[j] + uv_ij;
                        float fq   = sr_i * q_ij;
                        num += t_ij * fq;
                        den += fq * fq;
                    }
                }
            }
            if (den > 1e-24f) {
                float alpha_c = num / den;
                for (k = 0u; k < rank; ++k) {
                    sz_c[k] *= alpha_c;
                }
            }
        }

        out_factors[c].b1_bits  = b1_c;
        out_factors[c].b2_bits  = b2_c;
        out_factors[c].s_r      = sr_c;
        out_factors[c].s_z      = sz_c;
        out_factors[c].s_c      = sc_c;
        out_factors[c].rank     = rank;
        out_factors[c].b1_words = b1_words;
        out_factors[c].b2_words = b2_words;

        /* 5. Recompute exact residual for factor c+1: W - sum_{t<=c} Factor_t. */
        if (c + 1u < num_factors) {
            for (i = 0u; i < rows; ++i) {
                float *rrow = res_mat + ((size_t)i * (size_t)cols);
                const float *ur = u_mat + ((size_t)i * (size_t)rank);
                const uint64_t *b1r = b1_c + ((size_t)i * (size_t)b1_words);
                float sr_i = sr_c[i];
                for (j = 0u; j < cols; ++j) {
                    float uv_ij = 0.0f;
                    float q_ij  = 0.0f;
                    for (k = 0u; k < rank; ++k) {
                        uv_ij += ur[k] * v_mat[(size_t)k * (size_t)cols + (size_t)j];
                        {
                            float b1s = (float)zc_littlebit_get_sign(b1r, k);
                            float b2s = (float)zc_littlebit_get_sign(b2_c + ((size_t)k * (size_t)b2_words), j);
                            q_ij += b1s * sz_c[k] * b2s;
                        }
                    }
                    rrow[j] = (rrow[j] + uv_ij - (sr_i * q_ij)) * sc_c[j];
                }
            }
        }
    }

    out_mat->factors     = out_factors;
    out_mat->num_factors = num_factors;
    out_mat->rows        = rows;
    out_mat->cols        = cols;
    return ZC_SUBBIT_OK;
}

/* Zero-rotation-overhead LittleBit-2 inference GEMV (orthogonal R absorbed at pack time). */
static inline int zc_littlebit2_gemv_f32(
    const ZcLittleBitMatrix *mat,
    const float             *x,
    float                   *y,
    float                   *scratch,
    size_t                   scratch_len
) {
    return zc_littlebit_gemv_f32(mat, x, y, scratch, scratch_len);
}

/* ============================================================================
 * Wave 3: Beyond-Hadamard Structured Orthogonal Transforms (0 malloc!)
 *   1. ButterflyQuant Continuous Givens Butterfly (`O(n log n)`, exact L2 norm):
 *      replaces discrete {+1,-1} with learnable (cos theta, sin theta) pairs.
 *      For theta = pi/4 (c = s = 1/sqrt(2)), equals normalized FWHT.
 *   2. Monarch / Kronecker Orthogonal Transform (`n = n1 * n2`, arbitrary non-2^k):
 *      M = P * (I_{n1} x B2) * P^T * (I_{n2} x B1), executed as 2 L1-friendly GEMMs.
 * ============================================================================ */

static inline int zc_butterfly_givens_f32(
    float       *vec,
    uint32_t     n_pow2,
    const float *cos_thetas,
    const float *sin_thetas
) {
    uint32_t h;
    uint32_t stage = 0u;
    uint32_t half_n;
    if (!vec || !cos_thetas || !sin_thetas || n_pow2 == 0u || (n_pow2 & (n_pow2 - 1u)) != 0u) {
        return ZC_SUBBIT_ERR_ARG;
    }
    if (n_pow2 == 1u) {
        return ZC_SUBBIT_OK;
    }
    half_n = n_pow2 >> 1u;
    for (h = 1u; h < n_pow2; h <<= 1u) {
        uint32_t step = h << 1u;
        uint32_t k_idx = 0u;
        const float *cs = cos_thetas + ((size_t)stage * (size_t)half_n);
        const float *ss = sin_thetas + ((size_t)stage * (size_t)half_n);
        for (uint32_t i = 0u; i < n_pow2; i += step) {
            for (uint32_t j = i; j < i + h; ++j) {
                float a = vec[j];
                float b = vec[j + h];
                float c = cs[k_idx];
                float s = ss[k_idx];
                vec[j]     = (c * a) + (s * b);
                vec[j + h] = (s * a) - (c * b);
                ++k_idx;
            }
        }
        ++stage;
    }
    return ZC_SUBBIT_OK;
}

static inline int zc_butterfly_givens_inv_f32(
    float       *vec,
    uint32_t     n_pow2,
    const float *cos_thetas,
    const float *sin_thetas
) {
    uint32_t log2_n = 0u;
    uint32_t tmp = n_pow2;
    uint32_t half_n;
    if (!vec || !cos_thetas || !sin_thetas || n_pow2 == 0u || (n_pow2 & (n_pow2 - 1u)) != 0u) {
        return ZC_SUBBIT_ERR_ARG;
    }
    if (n_pow2 == 1u) {
        return ZC_SUBBIT_OK;
    }
    while (tmp > 1u) {
        tmp >>= 1u;
        ++log2_n;
    }
    half_n = n_pow2 >> 1u;
    for (uint32_t s_rev = log2_n; s_rev > 0u; --s_rev) {
        uint32_t stage = s_rev - 1u;
        uint32_t h = (uint32_t)1u << stage;
        uint32_t step = h << 1u;
        uint32_t k_idx = 0u;
        const float *cs = cos_thetas + ((size_t)stage * (size_t)half_n);
        const float *ss = sin_thetas + ((size_t)stage * (size_t)half_n);
        for (uint32_t i = 0u; i < n_pow2; i += step) {
            for (uint32_t j = i; j < i + h; ++j) {
                float u = vec[j];
                float v = vec[j + h];
                float c = cs[k_idx];
                float s = ss[k_idx];
                vec[j]     = (c * u) + (s * v);
                vec[j + h] = (s * u) - (c * v);
                ++k_idx;
            }
        }
    }
    return ZC_SUBBIT_OK;
}

/*
 * Monarch / Kronecker Orthogonal Transform for arbitrary composite `n = n1 * n2`:
 *   b1: [n2][n1][n1] block-diagonal orthogonal factors (or shared if b1_shared != 0)
 *   b2: [n1][n2][n2] block-diagonal orthogonal factors (or shared if b2_shared != 0)
 *   scratch: `n` floats (0 malloc).
 */
static inline int zc_monarch_ortho_f32(
    float       *vec,
    uint32_t     n1,
    uint32_t     n2,
    const float *b1,
    const float *b2,
    int          b1_shared,
    int          b2_shared,
    float       *scratch,
    size_t       scratch_len
) {
    size_t n;
    if (!vec || !b1 || !b2 || !scratch || n1 == 0u || n2 == 0u) {
        return ZC_SUBBIT_ERR_ARG;
    }
    n = (size_t)n1 * (size_t)n2;
    if (scratch_len < n) {
        return ZC_SUBBIT_ERR_ARG;
    }
    /* Stage 1: apply B1 blocks of size n1 x n1 and transpose into scratch[n1][n2] */
    for (uint32_t blk = 0u; blk < n2; ++blk) {
        const float *x_blk = vec + ((size_t)blk * (size_t)n1);
        const float *m1 = b1_shared ? b1 : (b1 + ((size_t)blk * (size_t)n1 * (size_t)n1));
        for (uint32_t r = 0u; r < n1; ++r) {
            const float *mrow = m1 + ((size_t)r * (size_t)n1);
            float acc = 0.0f;
            for (uint32_t c = 0u; c < n1; ++c) {
                acc += mrow[c] * x_blk[c];
            }
            scratch[(size_t)r * (size_t)n2 + (size_t)blk] = acc;
        }
    }
    /* Stage 2: apply B2 blocks of size n2 x n2 on contiguous rows and transpose back */
    for (uint32_t blk = 0u; blk < n1; ++blk) {
        const float *x_blk = scratch + ((size_t)blk * (size_t)n2);
        const float *m2 = b2_shared ? b2 : (b2 + ((size_t)blk * (size_t)n2 * (size_t)n2));
        for (uint32_t r = 0u; r < n2; ++r) {
            const float *mrow = m2 + ((size_t)r * (size_t)n2);
            float acc = 0.0f;
            for (uint32_t c = 0u; c < n2; ++c) {
                acc += mrow[c] * x_blk[c];
            }
            vec[(size_t)r * (size_t)n1 + (size_t)blk] = acc;
        }
    }
    return ZC_SUBBIT_OK;
}

static inline int zc_monarch_inv_f32(
    float       *vec,
    uint32_t     n1,
    uint32_t     n2,
    const float *b1,
    const float *b2,
    int          b1_shared,
    int          b2_shared,
    float       *scratch,
    size_t       scratch_len
) {
    size_t n;
    if (!vec || !b1 || !b2 || !scratch || n1 == 0u || n2 == 0u) {
        return ZC_SUBBIT_ERR_ARG;
    }
    n = (size_t)n1 * (size_t)n2;
    if (scratch_len < n) {
        return ZC_SUBBIT_ERR_ARG;
    }
    /* Inverse Stage 2: transpose into scratch[n1][n2] while applying B2^T */
    for (uint32_t blk = 0u; blk < n1; ++blk) {
        const float *m2 = b2_shared ? b2 : (b2 + ((size_t)blk * (size_t)n2 * (size_t)n2));
        for (uint32_t c = 0u; c < n2; ++c) {
            float acc = 0.0f;
            for (uint32_t r = 0u; r < n2; ++r) {
                acc += m2[(size_t)r * (size_t)n2 + (size_t)c] *
                       vec[(size_t)r * (size_t)n1 + (size_t)blk];
            }
            scratch[(size_t)blk * (size_t)n2 + (size_t)c] = acc;
        }
    }
    /* Inverse Stage 1: apply B1^T and write back to vec[n2][n1] */
    for (uint32_t blk = 0u; blk < n2; ++blk) {
        const float *m1 = b1_shared ? b1 : (b1 + ((size_t)blk * (size_t)n1 * (size_t)n1));
        for (uint32_t c = 0u; c < n1; ++c) {
            float acc = 0.0f;
            for (uint32_t r = 0u; r < n1; ++r) {
                acc += m1[(size_t)r * (size_t)n1 + (size_t)c] *
                       scratch[(size_t)r * (size_t)n2 + (size_t)blk];
            }
            vec[(size_t)blk * (size_t)n1 + (size_t)c] = acc;
        }
    }
    return ZC_SUBBIT_OK;
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_SUBBIT_CODEC_H */
