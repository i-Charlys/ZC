/*
 * ZC AI Revolution #2 — Zero-Malloc `u4` Quantized Transformer / MoE Inference
 * Engine & Copy-on-Write Forkable Paged KV-Cache (`csrc/zc_ai_infer.h`)
 *
 * Strictly ISO C11 header-only runtime:
 *   - ZERO dynamic heap allocation (0 malloc/calloc/realloc/free, 0 <stdlib.h>)
 *   - ZERO POSIX-only headers in compute paths (portable Linux/macOS ARM64/Windows MSVC/MinGW)
 *   - ZERO libm (-lm) link dependency (self-contained IEEE-754 bit-deterministic math)
 *   - ARM64 NEON + x86 AVX2/FMA + strict scalar fallback (-DZC_AI_FORCE_SCALAR)
 *   - Multi-core deterministic GEMV via `zc_par_for.h` (bit-exact across 1..16 threads)
 *   - Mechanically certified by `lean4/ZcAiInferCert.lean` (Lean 4.36.0 Core)
 *
 * Components:
 *   1. Block-Quantized `u4` Packing (group size = 32) & NEON/AVX2/Parallel GEMV
 *   2. Sparse MoE Top-2 Expert Router (`zc_ai_moe_top2_route`) & Prefetched `u4` FFN
 *   3. Zero-Copy Copy-on-Write Forkable Paged KV-Cache (`ZcKvPool`, `ZcKvSeq`)
 *   4. Full Zero-Malloc Transformer Decoder Block (RMSNorm, RoPE, Paged GQA, SwiGLU/MoE, Argmax)
 */

#ifndef ZCVID_AI_INFER_H
#define ZCVID_AI_INFER_H

#include <float.h>
#include <limits.h>
#include <stdalign.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#include "zc_par_for.h"

#if !defined(ZC_AI_FORCE_SCALAR) && (defined(__aarch64__) || defined(_M_ARM64))
#  if defined(_MSC_VER) && !defined(__clang__)
#    include <arm64_neon.h>
#  else
#    include <arm_neon.h>
#  endif
#  define ZC_AI_HAS_NEON 1
#else
#  define ZC_AI_HAS_NEON 0
#endif

#if !defined(ZC_AI_FORCE_SCALAR) && defined(__AVX2__) && defined(__FMA__)
#  include <immintrin.h>
#  define ZC_AI_HAS_AVX2 1
#else
#  define ZC_AI_HAS_AVX2 0
#endif

#if defined(_MSC_VER) && (defined(_M_X64) || defined(_M_IX86)) && !defined(ZC_AI_FORCE_SCALAR)
#  include <xmmintrin.h>
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * Constants & Error Codes
 * ============================================================================ */

#define ZC_AI_U4_GROUP_SIZE       32u
#define ZC_AI_U4_BYTES_PER_GROUP  16u
#define ZC_AI_MAX_EXPERTS         64u

#define ZC_KV_PAGE_TOKENS         16u
#define ZC_KV_MAX_PAGES_PER_SEQ   256u
#define ZC_KV_ALIGN_BYTES         64u

#define ZC_AI_OK                  0
#define ZC_AI_ERR_ARG             (-1)
#define ZC_AI_ERR_OOM             (-2)
#define ZC_AI_ERR_BOUNDS          (-3)
#define ZC_AI_ERR_OVERFLOW        (-4)
#define ZC_AI_ERR_STATE           (-5)

/* ============================================================================
 * Portable Software Prefetch & IEEE-754 Strict-Aliasing-Safe Math Helpers
 * (Zero <math.h> / -lm dependency; bit-deterministic across OSes/compilers)
 * ============================================================================ */

static inline void zc_ai_prefetch_read(const void *ptr) {
#if defined(__GNUC__) || defined(__clang__)
    __builtin_prefetch(ptr, 0, 1);
#elif defined(_MSC_VER) && (defined(_M_X64) || defined(_M_IX86)) && !defined(ZC_AI_FORCE_SCALAR)
    _mm_prefetch((const char *)ptr, _MM_HINT_T0);
#else
    (void)ptr;
#endif
}

static inline uint32_t zc_ai_f32_to_bits(float f) {
    uint32_t u = 0u;
    memcpy(&u, &f, sizeof(u));
    return u;
}

static inline float zc_ai_bits_to_f32(uint32_t u) {
    float f = 0.0f;
    memcpy(&f, &u, sizeof(f));
    return f;
}

static inline float zc_ai_fabsf(float x) {
    return zc_ai_bits_to_f32(zc_ai_f32_to_bits(x) & 0x7FFFFFFFu);
}

static inline float zc_ai_sqrtf(float x) {
    if (x <= 0.0f) {
        return 0.0f;
    }
    /* IEEE-754 fast initial approximation + 4 Newton-Raphson iterations -> full 24-bit precision */
    uint32_t bits = zc_ai_f32_to_bits(x);
    uint32_t guess_bits = (bits >> 1u) + 0x1FC00000u;
    float y = zc_ai_bits_to_f32(guess_bits);
    y = 0.5f * (y + x / y);
    y = 0.5f * (y + x / y);
    y = 0.5f * (y + x / y);
    y = 0.5f * (y + x / y);
    return y;
}

static inline float zc_ai_expf(float x) {
    if (x > 88.3762626647949f) {
        return 3.402823466e+38f;
    }
    if (x < -87.3365447505531f) {
        return 0.0f;
    }
    /* Range reduction: x = k * ln(2) + r, |r| <= ln(2)/2 */
    const float inv_ln2 = 1.4426950408889634f;
    const float ln2_hi  = 0.693145751953125f;
    const float ln2_lo  = 1.428606765330187e-6f;

    float kf = x * inv_ln2;
    int32_t k = (kf >= 0.0f) ? (int32_t)(kf + 0.5f) : (int32_t)(kf - 0.5f);
    float r = (x - (float)k * ln2_hi) - (float)k * ln2_lo;

    /* Degree-6 Horner polynomial for exp(r) on [-ln2/2, ln2/2] (< 1 ULP) */
    float p = 1.0f / 720.0f;
    p = p * r + (1.0f / 120.0f);
    p = p * r + (1.0f / 24.0f);
    p = p * r + (1.0f / 6.0f);
    p = p * r + 0.5f;
    p = p * r + 1.0f;
    p = p * r + 1.0f;

    /* Multiply by 2^k via IEEE-754 exponent construction */
    if (k < -126) {
        return 0.0f;
    }
    if (k > 127) {
        return 3.402823466e+38f;
    }
    uint32_t pow2_bits = (uint32_t)(k + 127) << 23u;
    return p * zc_ai_bits_to_f32(pow2_bits);
}

static inline float zc_ai_logf(float x) {
    if (x <= 0.0f) {
        return -FLT_MAX;
    }
    uint32_t bits = zc_ai_f32_to_bits(x);
    int32_t exp_unbiased = (int32_t)((bits >> 23u) & 0xFFu) - 127;
    uint32_t mant_bits = (bits & 0x007FFFFFu) | 0x3F800000u;
    float m = zc_ai_bits_to_f32(mant_bits); /* m in [1, 2) */

    if (m > 1.4142135623730951f) {
        m *= 0.5f;
        exp_unbiased += 1;
    }
    /* Atanh series: ln(m) = 2 * (t + t^3/3 + t^5/5 + t^7/7 + t^9/9), |t| <= 0.1716 */
    float t = (m - 1.0f) / (m + 1.0f);
    float t2 = t * t;
    float poly = (1.0f / 9.0f);
    poly = poly * t2 + (1.0f / 7.0f);
    poly = poly * t2 + (1.0f / 5.0f);
    poly = poly * t2 + (1.0f / 3.0f);
    poly = poly * t2 + 1.0f;
    const float ln2 = 0.6931471805599453f;
    return 2.0f * t * poly + (float)exp_unbiased * ln2;
}

static inline void zc_ai_sincosf(float x, float *out_sin, float *out_cos) {
    /* Range reduction modulo pi/2 */
    const float inv_pio2 = 0.6366197723675814f;
    const float pio2_hi  = 1.5707963705062866f;
    const float pio2_lo  = -4.3711390001862428e-8f;

    float qf = x * inv_pio2;
    int32_t q = (qf >= 0.0f) ? (int32_t)(qf + 0.5f) : (int32_t)(qf - 0.5f);
    float r = (x - (float)q * pio2_hi) - (float)q * pio2_lo;
    float r2 = r * r;

    /* Minimax polynomials on [-pi/4, pi/4] */
    float s = -1.950727e-4f;
    s = s * r2 + 8.332161e-3f;
    s = s * r2 - 1.666665e-1f;
    s = s * r2 * r + r;

    float c = 2.443316e-5f;
    c = c * r2 - 1.388732e-3f;
    c = c * r2 + 4.166664e-2f;
    c = c * r2 - 0.5f;
    c = c * r2 + 1.0f;

    uint32_t quad = (uint32_t)q & 3u;
    switch (quad) {
        case 0u:
            *out_sin = s;
            *out_cos = c;
            break;
        case 1u:
            *out_sin = c;
            *out_cos = -s;
            break;
        case 2u:
            *out_sin = -s;
            *out_cos = -c;
            break;
        default:
            *out_sin = -c;
            *out_cos = s;
            break;
    }
}

/* ============================================================================
 * Component 1: Block-Quantized `u4` Packing & Fast NEON/AVX2/Parallel GEMV
 * Certified by `ZcvidAiInferCert.u4_pack_unpack_roundtrip` and
 * `ZcvidAiInferCert.u4_nibble_in_range`.
 * ============================================================================ */

typedef struct ZcU4Group {
    uint8_t q[ZC_AI_U4_BYTES_PER_GROUP];
    float scale;
    float zero_point;
} ZcU4Group;

_Static_assert(sizeof(ZcU4Group) == 24u, "ZcU4Group must be 24 bytes (16B packed u4 + 4B scale + 4B zero)");

static inline uint32_t zc_ai_u4_num_groups(uint32_t cols) {
    return (cols + ZC_AI_U4_GROUP_SIZE - 1u) / ZC_AI_U4_GROUP_SIZE;
}

static inline uint32_t zc_ai_u4_row_bytes(uint32_t cols) {
    return zc_ai_u4_num_groups(cols) * ZC_AI_U4_BYTES_PER_GROUP;
}

/* Exact Lean-certified bijection: pack(lo, hi) = lo + 16 * hi */
static inline uint8_t zc_ai_u4_pack_pair(uint8_t lo, uint8_t hi) {
    return (uint8_t)((lo & 0x0Fu) | (uint8_t)((hi & 0x0Fu) << 4u));
}

static inline uint8_t zc_ai_u4_unpack_lo(uint8_t packed) {
    return (uint8_t)(packed & 0x0Fu);
}

static inline uint8_t zc_ai_u4_unpack_hi(uint8_t packed) {
    return (uint8_t)((packed >> 4u) & 0x0Fu);
}

static inline uint8_t zc_ai_u4_quantize_nibble(float v, float min_v, float inv_scale) {
    float norm = (v - min_v) * inv_scale;
    int32_t qi = (int32_t)(norm + 0.5f);
    if (qi < 0) {
        qi = 0;
    } else if (qi > 15) {
        qi = 15;
    }
    return (uint8_t)qi;
}

/*
 * Quantizes a single 32-weight group into split-half packed `u4`:
 *   byte j (0..15) holds lo = q[j] (weights 0..15) and hi = q[16 + j] (weights 16..31).
 * Split-half packing gives contiguous 16-lane NEON and 8-lane AVX2 unpacking with zero shuffles!
 */
static inline void zc_ai_u4_quantize_group_n(
    const float *src,
    uint32_t count,
    uint8_t *dst_q4_16,
    float *out_scale,
    float *out_zero
) {
    uint32_t n = (count > ZC_AI_U4_GROUP_SIZE) ? ZC_AI_U4_GROUP_SIZE : count;
    if (n == 0u) {
        memset(dst_q4_16, 0, ZC_AI_U4_BYTES_PER_GROUP);
        *out_scale = 0.0f;
        *out_zero = 0.0f;
        return;
    }

    float min_v = src[0];
    float max_v = src[0];
    for (uint32_t i = 1u; i < n; ++i) {
        if (src[i] < min_v) {
            min_v = src[i];
        }
        if (src[i] > max_v) {
            max_v = src[i];
        }
    }

    float span = max_v - min_v;
    float scale = 0.0f;
    float inv_scale = 0.0f;
    if (span > 1e-30f) {
        scale = span / 15.0f;
        inv_scale = 15.0f / span;
    }
    *out_scale = scale;
    *out_zero = min_v;

    if (n == ZC_AI_U4_GROUP_SIZE) {
        for (uint32_t j = 0u; j < ZC_AI_U4_BYTES_PER_GROUP; ++j) {
            uint8_t lo = zc_ai_u4_quantize_nibble(src[j], min_v, inv_scale);
            uint8_t hi = zc_ai_u4_quantize_nibble(src[j + ZC_AI_U4_BYTES_PER_GROUP], min_v, inv_scale);
            dst_q4_16[j] = zc_ai_u4_pack_pair(lo, hi);
        }
    } else {
        for (uint32_t j = 0u; j < ZC_AI_U4_BYTES_PER_GROUP; ++j) {
            uint8_t lo = (j < n) ? zc_ai_u4_quantize_nibble(src[j], min_v, inv_scale) : 0u;
            uint8_t hi = (j + ZC_AI_U4_BYTES_PER_GROUP < n)
                ? zc_ai_u4_quantize_nibble(src[j + ZC_AI_U4_BYTES_PER_GROUP], min_v, inv_scale)
                : 0u;
            dst_q4_16[j] = zc_ai_u4_pack_pair(lo, hi);
        }
    }
}

static inline void zc_ai_u4_group_quantize(const float *src32, ZcU4Group *dst) {
    if (src32 == NULL || dst == NULL) {
        return;
    }
    zc_ai_u4_quantize_group_n(src32, ZC_AI_U4_GROUP_SIZE, dst->q, &dst->scale, &dst->zero_point);
}

static inline void zc_ai_u4_group_dequantize(const ZcU4Group *src, float *dst32) {
    if (src == NULL || dst32 == NULL) {
        return;
    }
    float s = src->scale;
    float z = src->zero_point;
    for (uint32_t j = 0u; j < ZC_AI_U4_BYTES_PER_GROUP; ++j) {
        uint8_t b = src->q[j];
        dst32[j] = z + s * (float)zc_ai_u4_unpack_lo(b);
        dst32[j + ZC_AI_U4_BYTES_PER_GROUP] = z + s * (float)zc_ai_u4_unpack_hi(b);
    }
}

static inline void zc_ai_u4_quantize_row(
    const float *src,
    uint32_t cols,
    uint8_t *dst_q4,
    float *dst_scales,
    float *dst_zeros
) {
    if (src == NULL || dst_q4 == NULL || dst_scales == NULL || dst_zeros == NULL || cols == 0u) {
        return;
    }
    uint32_t ng = zc_ai_u4_num_groups(cols);
    for (uint32_t g = 0u; g < ng; ++g) {
        uint32_t base = g * ZC_AI_U4_GROUP_SIZE;
        uint32_t rem = cols - base;
        uint32_t cnt = (rem < ZC_AI_U4_GROUP_SIZE) ? rem : ZC_AI_U4_GROUP_SIZE;
        zc_ai_u4_quantize_group_n(
            src + base,
            cnt,
            dst_q4 + (size_t)g * ZC_AI_U4_BYTES_PER_GROUP,
            &dst_scales[g],
            &dst_zeros[g]
        );
    }
}

static inline void zc_ai_u4_quantize_matrix(
    const float *src,
    uint32_t rows,
    uint32_t cols,
    uint8_t *dst_q4,
    float *dst_scales,
    float *dst_zeros
) {
    if (src == NULL || dst_q4 == NULL || dst_scales == NULL || dst_zeros == NULL || rows == 0u || cols == 0u) {
        return;
    }
    uint32_t ng = zc_ai_u4_num_groups(cols);
    size_t row_q_bytes = (size_t)ng * ZC_AI_U4_BYTES_PER_GROUP;
    for (uint32_t r = 0u; r < rows; ++r) {
        zc_ai_u4_quantize_row(
            src + (size_t)r * cols,
            cols,
            dst_q4 + (size_t)r * row_q_bytes,
            dst_scales + (size_t)r * ng,
            dst_zeros + (size_t)r * ng
        );
    }
}

static inline void zc_ai_u4_dequantize_row(
    const uint8_t *src_q4,
    const float *scales,
    const float *zeros,
    uint32_t cols,
    float *dst
) {
    if (src_q4 == NULL || scales == NULL || zeros == NULL || dst == NULL || cols == 0u) {
        return;
    }
    uint32_t ng = zc_ai_u4_num_groups(cols);
    for (uint32_t g = 0u; g < ng; ++g) {
        uint32_t base = g * ZC_AI_U4_GROUP_SIZE;
        float s = scales[g];
        float z = zeros[g];
        const uint8_t *qp = src_q4 + (size_t)g * ZC_AI_U4_BYTES_PER_GROUP;
        for (uint32_t j = 0u; j < ZC_AI_U4_BYTES_PER_GROUP; ++j) {
            uint8_t b = qp[j];
            if (base + j < cols) {
                dst[base + j] = z + s * (float)zc_ai_u4_unpack_lo(b);
            }
            if (base + ZC_AI_U4_BYTES_PER_GROUP + j < cols) {
                dst[base + ZC_AI_U4_BYTES_PER_GROUP + j] = z + s * (float)zc_ai_u4_unpack_hi(b);
            }
        }
    }
}

/* ============================================================================
 * Fast `u4` Dot-Product & 4-Row Unrolled GEMV Kernels (NEON / AVX2 / Scalar)
 * Algebraic factorization:
 *   sum_{i=0}^{31} (z + s * q_i) * x_i = s * sum(q_i * x_i) + z * sum(x_i)
 * ============================================================================ */

#define ZC_AI_Q8_TILE_GROUPS 256u

typedef struct ZcAiQ8GroupTile {
    int8_t  qx[ZC_AI_Q8_TILE_GROUPS][ZC_AI_U4_GROUP_SIZE];
    float   x_scale[ZC_AI_Q8_TILE_GROUPS];
    float   x_sum[ZC_AI_Q8_TILE_GROUPS];
} ZcAiQ8GroupTile;

#if ZC_AI_HAS_NEON

#if defined(__ARM_FEATURE_DOTPROD)

static inline void zc_ai_quantize_x_tile_q8_neon(
    const float *x,
    uint32_t g_start,
    uint32_t g_count,
    ZcAiQ8GroupTile *tile
) {
    for (uint32_t t = 0u; t < g_count; ++t) {
        const float *xg = x + (size_t)(g_start + t) * ZC_AI_U4_GROUP_SIZE;
        float32x4_t v0 = vld1q_f32(xg + 0u);
        float32x4_t v1 = vld1q_f32(xg + 4u);
        float32x4_t v2 = vld1q_f32(xg + 8u);
        float32x4_t v3 = vld1q_f32(xg + 12u);
        float32x4_t v4 = vld1q_f32(xg + 16u);
        float32x4_t v5 = vld1q_f32(xg + 20u);
        float32x4_t v6 = vld1q_f32(xg + 24u);
        float32x4_t v7 = vld1q_f32(xg + 28u);

        float32x4_t am0 = vmaxq_f32(vmaxq_f32(vabsq_f32(v0), vabsq_f32(v1)),
                                    vmaxq_f32(vabsq_f32(v2), vabsq_f32(v3)));
        float32x4_t am1 = vmaxq_f32(vmaxq_f32(vabsq_f32(v4), vabsq_f32(v5)),
                                    vmaxq_f32(vabsq_f32(v6), vabsq_f32(v7)));
        float amax = vmaxvq_f32(vmaxq_f32(am0, am1));

        float32x4_t s01 = vaddq_f32(vaddq_f32(v0, v1), vaddq_f32(v2, v3));
        float32x4_t s23 = vaddq_f32(vaddq_f32(v4, v5), vaddq_f32(v6, v7));
        tile->x_sum[t] = vaddvq_f32(vaddq_f32(s01, s23));

        if (amax <= 1e-30f) {
            tile->x_scale[t] = 0.0f;
            memset(tile->qx[t], 0, ZC_AI_U4_GROUP_SIZE);
        } else {
            float sc = amax / 127.0f;
            float inv = 127.0f / amax;
            tile->x_scale[t] = sc;
            float32x4_t vinv = vdupq_n_f32(inv);

            int32x4_t i0 = vcvtnq_s32_f32(vmulq_f32(v0, vinv));
            int32x4_t i1 = vcvtnq_s32_f32(vmulq_f32(v1, vinv));
            int32x4_t i2 = vcvtnq_s32_f32(vmulq_f32(v2, vinv));
            int32x4_t i3 = vcvtnq_s32_f32(vmulq_f32(v3, vinv));
            int32x4_t i4 = vcvtnq_s32_f32(vmulq_f32(v4, vinv));
            int32x4_t i5 = vcvtnq_s32_f32(vmulq_f32(v5, vinv));
            int32x4_t i6 = vcvtnq_s32_f32(vmulq_f32(v6, vinv));
            int32x4_t i7 = vcvtnq_s32_f32(vmulq_f32(v7, vinv));

            int16x8_t h0 = vcombine_s16(vqmovn_s32(i0), vqmovn_s32(i1));
            int16x8_t h1 = vcombine_s16(vqmovn_s32(i2), vqmovn_s32(i3));
            int16x8_t h2 = vcombine_s16(vqmovn_s32(i4), vqmovn_s32(i5));
            int16x8_t h3 = vcombine_s16(vqmovn_s32(i6), vqmovn_s32(i7));

            int8x16_t b0 = vcombine_s8(vqmovn_s16(h0), vqmovn_s16(h1));
            int8x16_t b1 = vcombine_s8(vqmovn_s16(h2), vqmovn_s16(h3));

            vst1q_s8(tile->qx[t] + 0u, b0);
            vst1q_s8(tile->qx[t] + 16u, b1);
        }
    }
}

#else

static inline float32x4_t zc_ai_u4_accum_group32_neon(
    float32x4_t vacc,
    const uint8_t *qp,
    float32x4_t x0, float32x4_t x1, float32x4_t x2, float32x4_t x3,
    float32x4_t x4, float32x4_t x5, float32x4_t x6, float32x4_t x7,
    float32x4_t vx_sum,
    float scale,
    float zero
) {
    uint8x16_t packed = vld1q_u8(qp);
    uint8x16_t lo8 = vandq_u8(packed, vdupq_n_u8(0x0Fu));
    uint8x16_t hi8 = vshrq_n_u8(packed, 4);

    uint16x8_t lo16_0 = vmovl_u8(vget_low_u8(lo8));
    uint16x8_t lo16_1 = vmovl_high_u8(lo8);
    uint16x8_t hi16_0 = vmovl_u8(vget_low_u8(hi8));
    uint16x8_t hi16_1 = vmovl_high_u8(hi8);

    float32x4_t a0 = vmulq_f32(vcvtq_f32_u32(vmovl_u16(vget_low_u16(lo16_0))), x0);
    float32x4_t a1 = vmulq_f32(vcvtq_f32_u32(vmovl_high_u16(lo16_0)), x1);
    float32x4_t a2 = vmulq_f32(vcvtq_f32_u32(vmovl_u16(vget_low_u16(lo16_1))), x2);
    float32x4_t a3 = vmulq_f32(vcvtq_f32_u32(vmovl_high_u16(lo16_1)), x3);

    a0 = vfmaq_f32(a0, vcvtq_f32_u32(vmovl_u16(vget_low_u16(hi16_0))), x4);
    a1 = vfmaq_f32(a1, vcvtq_f32_u32(vmovl_high_u16(hi16_0)), x5);
    a2 = vfmaq_f32(a2, vcvtq_f32_u32(vmovl_u16(vget_low_u16(hi16_1))), x6);
    a3 = vfmaq_f32(a3, vcvtq_f32_u32(vmovl_high_u16(hi16_1)), x7);

    float32x4_t sqx = vaddq_f32(vaddq_f32(a0, a1), vaddq_f32(a2, a3));
    vacc = vfmaq_f32(vacc, sqx, vdupq_n_f32(scale));
    vacc = vfmaq_f32(vacc, vx_sum, vdupq_n_f32(zero));
    return vacc;
}

#endif /* __ARM_FEATURE_DOTPROD */

#elif ZC_AI_HAS_AVX2

static inline float zc_ai_avx2_hsum256(__m256 v) {
    __m128 lo = _mm256_castps256_ps128(v);
    __m128 hi = _mm256_extractf128_ps(v, 1);
    __m128 s = _mm_add_ps(lo, hi);
    __m128 shuf = _mm_movehdup_ps(s);
    __m128 s2 = _mm_add_ps(s, shuf);
    shuf = _mm_movehl_ps(shuf, s2);
    return _mm_cvtss_f32(_mm_add_ss(s2, shuf));
}

static inline __m256 zc_ai_u4_accum_group32_avx2(
    __m256 vacc,
    const uint8_t *qp,
    __m256 x0, __m256 x1, __m256 x2, __m256 x3,
    __m256 vx_sum,
    float scale,
    float zero
) {
    __m128i packed = _mm_loadu_si128((const __m128i *)qp);
    __m128i mask0f = _mm_set1_epi8(0x0F);
    __m128i lo8 = _mm_and_si128(packed, mask0f);
    __m128i hi8 = _mm_and_si128(_mm_srli_epi16(packed, 4), mask0f);

    __m256 q0 = _mm256_cvtepi32_ps(_mm256_cvtepu8_epi32(lo8));
    __m256 q1 = _mm256_cvtepi32_ps(_mm256_cvtepu8_epi32(_mm_srli_si128(lo8, 8)));
    __m256 q2 = _mm256_cvtepi32_ps(_mm256_cvtepu8_epi32(hi8));
    __m256 q3 = _mm256_cvtepi32_ps(_mm256_cvtepu8_epi32(_mm_srli_si128(hi8, 8)));

    __m256 acc0 = _mm256_mul_ps(q0, x0);
    __m256 acc1 = _mm256_mul_ps(q1, x1);
    acc0 = _mm256_fmadd_ps(q2, x2, acc0);
    acc1 = _mm256_fmadd_ps(q3, x3, acc1);

    __m256 sqx = _mm256_add_ps(acc0, acc1);
    vacc = _mm256_fmadd_ps(sqx, _mm256_set1_ps(scale), vacc);
    vacc = _mm256_fmadd_ps(vx_sum, _mm256_set1_ps(zero), vacc);
    return vacc;
}

#endif

static inline float zc_ai_u4_dot_tail_scalar(
    const uint8_t *qp,
    const float *xg,
    uint32_t rem,
    float scale,
    float zero
) {
    float sum_qx = 0.0f;
    float sum_x = 0.0f;
    for (uint32_t j = 0u; j < ZC_AI_U4_BYTES_PER_GROUP; ++j) {
        uint8_t b = qp[j];
        if (j < rem) {
            float xv = xg[j];
            sum_qx += (float)zc_ai_u4_unpack_lo(b) * xv;
            sum_x += xv;
        }
        uint32_t j_hi = j + ZC_AI_U4_BYTES_PER_GROUP;
        if (j_hi < rem) {
            float xv = xg[j_hi];
            sum_qx += (float)zc_ai_u4_unpack_hi(b) * xv;
            sum_x += xv;
        }
    }
    return scale * sum_qx + zero * sum_x;
}

/*
 * Computes rows [row_lo, row_hi) of `y = W_u4 * x`.
 * 4-row unrolled so `x` vector loads and `sum_x` are amortized 4x across rows,
 * while each row's arithmetic sequence is 100% independent (bit-exact across any chunk split!).
 */
static inline void zc_ai_u4_gemv_rows(
    const uint8_t *w_q4,
    const float *scales,
    const float *zeros,
    const float *x,
    float *y,
    uint32_t row_lo,
    uint32_t row_hi,
    uint32_t cols
) {
    uint32_t ng = zc_ai_u4_num_groups(cols);
    uint32_t full_groups = cols / ZC_AI_U4_GROUP_SIZE;
    uint32_t tail_rem = cols % ZC_AI_U4_GROUP_SIZE;
    size_t row_q_bytes = (size_t)ng * ZC_AI_U4_BYTES_PER_GROUP;

#if ZC_AI_HAS_NEON && defined(__ARM_FEATURE_DOTPROD)
    /* ARMv8.2 SDOT path: stack-tiled Q8 activation packing (0 malloc) + 4-row vpaddq_s32 */
    for (uint32_t r = row_lo; r < row_hi; ++r) {
        y[r] = 0.0f;
    }

    const uint8x16_t mask0f = vdupq_n_u8(0x0Fu);
    for (uint32_t g_base = 0u; g_base < full_groups; g_base += ZC_AI_Q8_TILE_GROUPS) {
        uint32_t g_cnt = full_groups - g_base;
        if (g_cnt > ZC_AI_Q8_TILE_GROUPS) {
            g_cnt = ZC_AI_Q8_TILE_GROUPS;
        }
        ZcAiQ8GroupTile tile;
        zc_ai_quantize_x_tile_q8_neon(x, g_base, g_cnt, &tile);

        uint32_t r = row_lo;
        for (; r + 4u <= row_hi; r += 4u) {
            const uint8_t *q0 = w_q4 + (size_t)(r + 0u) * row_q_bytes + (size_t)g_base * ZC_AI_U4_BYTES_PER_GROUP;
            const uint8_t *q1 = w_q4 + (size_t)(r + 1u) * row_q_bytes + (size_t)g_base * ZC_AI_U4_BYTES_PER_GROUP;
            const uint8_t *q2 = w_q4 + (size_t)(r + 2u) * row_q_bytes + (size_t)g_base * ZC_AI_U4_BYTES_PER_GROUP;
            const uint8_t *q3 = w_q4 + (size_t)(r + 3u) * row_q_bytes + (size_t)g_base * ZC_AI_U4_BYTES_PER_GROUP;

            const float *s0 = scales + (size_t)(r + 0u) * ng + g_base;
            const float *s1 = scales + (size_t)(r + 1u) * ng + g_base;
            const float *s2 = scales + (size_t)(r + 2u) * ng + g_base;
            const float *s3 = scales + (size_t)(r + 3u) * ng + g_base;

            const float *z0 = zeros + (size_t)(r + 0u) * ng + g_base;
            const float *z1 = zeros + (size_t)(r + 1u) * ng + g_base;
            const float *z2 = zeros + (size_t)(r + 2u) * ng + g_base;
            const float *z3 = zeros + (size_t)(r + 3u) * ng + g_base;

            float32x4_t vacc = vld1q_f32(y + r);

            for (uint32_t t = 0u; t < g_cnt; ++t) {
                size_t qoff = (size_t)t * ZC_AI_U4_BYTES_PER_GROUP;
                if (t + 4u < g_cnt) {
                    size_t poff = (size_t)(t + 4u) * ZC_AI_U4_BYTES_PER_GROUP;
                    zc_ai_prefetch_read(q0 + poff);
                    zc_ai_prefetch_read(q1 + poff);
                    zc_ai_prefetch_read(q2 + poff);
                    zc_ai_prefetch_read(q3 + poff);
                }
                int8x16_t xlo = vld1q_s8(tile.qx[t] + 0u);
                int8x16_t xhi = vld1q_s8(tile.qx[t] + 16u);

                uint8x16_t p0 = vld1q_u8(q0 + qoff);
                uint8x16_t p1 = vld1q_u8(q1 + qoff);
                uint8x16_t p2 = vld1q_u8(q2 + qoff);
                uint8x16_t p3 = vld1q_u8(q3 + qoff);

                int32x4_t d0 = vdotq_s32(vdupq_n_s32(0), vreinterpretq_s8_u8(vandq_u8(p0, mask0f)), xlo);
                d0 = vdotq_s32(d0, vreinterpretq_s8_u8(vshrq_n_u8(p0, 4)), xhi);

                int32x4_t d1 = vdotq_s32(vdupq_n_s32(0), vreinterpretq_s8_u8(vandq_u8(p1, mask0f)), xlo);
                d1 = vdotq_s32(d1, vreinterpretq_s8_u8(vshrq_n_u8(p1, 4)), xhi);

                int32x4_t d2 = vdotq_s32(vdupq_n_s32(0), vreinterpretq_s8_u8(vandq_u8(p2, mask0f)), xlo);
                d2 = vdotq_s32(d2, vreinterpretq_s8_u8(vshrq_n_u8(p2, 4)), xhi);

                int32x4_t d3 = vdotq_s32(vdupq_n_s32(0), vreinterpretq_s8_u8(vandq_u8(p3, mask0f)), xlo);
                d3 = vdotq_s32(d3, vreinterpretq_s8_u8(vshrq_n_u8(p3, 4)), xhi);

                int32x4_t d0123 = vpaddq_s32(vpaddq_s32(d0, d1), vpaddq_s32(d2, d3));
                float32x4_t f_qx = vcvtq_f32_s32(d0123);

                float sc_arr[4] = { s0[t], s1[t], s2[t], s3[t] };
                float zp_arr[4] = { z0[t], z1[t], z2[t], z3[t] };
                float32x4_t v_sc = vmulq_f32(vld1q_f32(sc_arr), vdupq_n_f32(tile.x_scale[t]));
                float32x4_t v_zp = vld1q_f32(zp_arr);
                vacc = vfmaq_f32(vacc, v_sc, f_qx);
                vacc = vfmaq_f32(vacc, v_zp, vdupq_n_f32(tile.x_sum[t]));
            }
            vst1q_f32(y + r, vacc);
        }

        for (; r < row_hi; ++r) {
            const uint8_t *qr = w_q4 + (size_t)r * row_q_bytes + (size_t)g_base * ZC_AI_U4_BYTES_PER_GROUP;
            const float *sr = scales + (size_t)r * ng + g_base;
            const float *zr = zeros + (size_t)r * ng + g_base;
            float32x4_t vacc = vdupq_n_f32(y[r]);
            for (uint32_t t = 0u; t < g_cnt; ++t) {
                size_t qoff = (size_t)t * ZC_AI_U4_BYTES_PER_GROUP;
                int8x16_t xlo = vld1q_s8(tile.qx[t] + 0u);
                int8x16_t xhi = vld1q_s8(tile.qx[t] + 16u);
                uint8x16_t pr = vld1q_u8(qr + qoff);
                int32x4_t dr = vdotq_s32(vdupq_n_s32(0), vreinterpretq_s8_u8(vandq_u8(pr, mask0f)), xlo);
                dr = vdotq_s32(dr, vreinterpretq_s8_u8(vshrq_n_u8(pr, 4)), xhi);
                float f_qx = (float)vaddvq_s32(dr);
                float32x4_t v_sc = vdupq_n_f32(sr[t] * tile.x_scale[t]);
                vacc = vfmaq_f32(vacc, v_sc, vdupq_n_f32(f_qx));
                vacc = vfmaq_f32(vacc, vdupq_n_f32(zr[t]), vdupq_n_f32(tile.x_sum[t]));
            }
            y[r] = vgetq_lane_f32(vacc, 0);
        }
    }

    if (tail_rem > 0u) {
        uint32_t g = full_groups;
        const float *xg = x + (size_t)g * ZC_AI_U4_GROUP_SIZE;
        size_t qoff = (size_t)g * ZC_AI_U4_BYTES_PER_GROUP;
        for (uint32_t r = row_lo; r < row_hi; ++r) {
            const uint8_t *qr = w_q4 + (size_t)r * row_q_bytes;
            const float *sr = scales + (size_t)r * ng;
            const float *zr = zeros + (size_t)r * ng;
            y[r] += zc_ai_u4_dot_tail_scalar(qr + qoff, xg, tail_rem, sr[g], zr[g]);
        }
    }
    return;
#else
    uint32_t r = row_lo;
    for (; r + 4u <= row_hi; r += 4u) {
        const uint8_t *q0 = w_q4 + (size_t)(r + 0u) * row_q_bytes;
        const uint8_t *q1 = w_q4 + (size_t)(r + 1u) * row_q_bytes;
        const uint8_t *q2 = w_q4 + (size_t)(r + 2u) * row_q_bytes;
        const uint8_t *q3 = w_q4 + (size_t)(r + 3u) * row_q_bytes;

        const float *s0 = scales + (size_t)(r + 0u) * ng;
        const float *s1 = scales + (size_t)(r + 1u) * ng;
        const float *s2 = scales + (size_t)(r + 2u) * ng;
        const float *s3 = scales + (size_t)(r + 3u) * ng;

        const float *z0 = zeros + (size_t)(r + 0u) * ng;
        const float *z1 = zeros + (size_t)(r + 1u) * ng;
        const float *z2 = zeros + (size_t)(r + 2u) * ng;
        const float *z3 = zeros + (size_t)(r + 3u) * ng;

#if ZC_AI_HAS_NEON
        float32x4_t vacc0 = vdupq_n_f32(0.0f);
        float32x4_t vacc1 = vdupq_n_f32(0.0f);
        float32x4_t vacc2 = vdupq_n_f32(0.0f);
        float32x4_t vacc3 = vdupq_n_f32(0.0f);
#elif ZC_AI_HAS_AVX2
        __m256 vacc0 = _mm256_setzero_ps();
        __m256 vacc1 = _mm256_setzero_ps();
        __m256 vacc2 = _mm256_setzero_ps();
        __m256 vacc3 = _mm256_setzero_ps();
#else
        float acc0 = 0.0f;
        float acc1 = 0.0f;
        float acc2 = 0.0f;
        float acc3 = 0.0f;
#endif

        for (uint32_t g = 0u; g < full_groups; ++g) {
            const float *xg = x + (size_t)g * ZC_AI_U4_GROUP_SIZE;
            size_t qoff = (size_t)g * ZC_AI_U4_BYTES_PER_GROUP;
            if (g + 4u < full_groups) {
                size_t poff = (size_t)(g + 4u) * ZC_AI_U4_BYTES_PER_GROUP;
                zc_ai_prefetch_read(q0 + poff);
                zc_ai_prefetch_read(q1 + poff);
                zc_ai_prefetch_read(q2 + poff);
                zc_ai_prefetch_read(q3 + poff);
            }
#if ZC_AI_HAS_NEON
            float32x4_t vx0 = vld1q_f32(xg + 0u);
            float32x4_t vx1 = vld1q_f32(xg + 4u);
            float32x4_t vx2 = vld1q_f32(xg + 8u);
            float32x4_t vx3 = vld1q_f32(xg + 12u);
            float32x4_t vx4 = vld1q_f32(xg + 16u);
            float32x4_t vx5 = vld1q_f32(xg + 20u);
            float32x4_t vx6 = vld1q_f32(xg + 24u);
            float32x4_t vx7 = vld1q_f32(xg + 28u);

            float32x4_t vx_sum = vaddq_f32(
                vaddq_f32(vaddq_f32(vx0, vx1), vaddq_f32(vx2, vx3)),
                vaddq_f32(vaddq_f32(vx4, vx5), vaddq_f32(vx6, vx7))
            );

            vacc0 = zc_ai_u4_accum_group32_neon(vacc0, q0 + qoff, vx0, vx1, vx2, vx3, vx4, vx5, vx6, vx7, vx_sum, s0[g], z0[g]);
            vacc1 = zc_ai_u4_accum_group32_neon(vacc1, q1 + qoff, vx0, vx1, vx2, vx3, vx4, vx5, vx6, vx7, vx_sum, s1[g], z1[g]);
            vacc2 = zc_ai_u4_accum_group32_neon(vacc2, q2 + qoff, vx0, vx1, vx2, vx3, vx4, vx5, vx6, vx7, vx_sum, s2[g], z2[g]);
            vacc3 = zc_ai_u4_accum_group32_neon(vacc3, q3 + qoff, vx0, vx1, vx2, vx3, vx4, vx5, vx6, vx7, vx_sum, s3[g], z3[g]);
#elif ZC_AI_HAS_AVX2
            __m256 vx0 = _mm256_loadu_ps(xg + 0u);
            __m256 vx1 = _mm256_loadu_ps(xg + 8u);
            __m256 vx2 = _mm256_loadu_ps(xg + 16u);
            __m256 vx3 = _mm256_loadu_ps(xg + 24u);
            __m256 vx_sum = _mm256_add_ps(_mm256_add_ps(vx0, vx1), _mm256_add_ps(vx2, vx3));

            vacc0 = zc_ai_u4_accum_group32_avx2(vacc0, q0 + qoff, vx0, vx1, vx2, vx3, vx_sum, s0[g], z0[g]);
            vacc1 = zc_ai_u4_accum_group32_avx2(vacc1, q1 + qoff, vx0, vx1, vx2, vx3, vx_sum, s1[g], z1[g]);
            vacc2 = zc_ai_u4_accum_group32_avx2(vacc2, q2 + qoff, vx0, vx1, vx2, vx3, vx_sum, s2[g], z2[g]);
            vacc3 = zc_ai_u4_accum_group32_avx2(vacc3, q3 + qoff, vx0, vx1, vx2, vx3, vx_sum, s3[g], z3[g]);
#else
            float sum_x = 0.0f;
            float qx0 = 0.0f, qx1 = 0.0f, qx2 = 0.0f, qx3 = 0.0f;
            for (uint32_t j = 0u; j < ZC_AI_U4_BYTES_PER_GROUP; ++j) {
                float xlo = xg[j];
                float xhi = xg[j + ZC_AI_U4_BYTES_PER_GROUP];
                sum_x += xlo + xhi;

                uint8_t b0 = q0[qoff + j];
                uint8_t b1 = q1[qoff + j];
                uint8_t b2 = q2[qoff + j];
                uint8_t b3 = q3[qoff + j];

                qx0 += (float)zc_ai_u4_unpack_lo(b0) * xlo + (float)zc_ai_u4_unpack_hi(b0) * xhi;
                qx1 += (float)zc_ai_u4_unpack_lo(b1) * xlo + (float)zc_ai_u4_unpack_hi(b1) * xhi;
                qx2 += (float)zc_ai_u4_unpack_lo(b2) * xlo + (float)zc_ai_u4_unpack_hi(b2) * xhi;
                qx3 += (float)zc_ai_u4_unpack_lo(b3) * xlo + (float)zc_ai_u4_unpack_hi(b3) * xhi;
            }
            acc0 += s0[g] * qx0 + z0[g] * sum_x;
            acc1 += s1[g] * qx1 + z1[g] * sum_x;
            acc2 += s2[g] * qx2 + z2[g] * sum_x;
            acc3 += s3[g] * qx3 + z3[g] * sum_x;
#endif
        }

#if ZC_AI_HAS_NEON
        float acc0 = vaddvq_f32(vacc0);
        float acc1 = vaddvq_f32(vacc1);
        float acc2 = vaddvq_f32(vacc2);
        float acc3 = vaddvq_f32(vacc3);
#elif ZC_AI_HAS_AVX2
        float acc0 = zc_ai_avx2_hsum256(vacc0);
        float acc1 = zc_ai_avx2_hsum256(vacc1);
        float acc2 = zc_ai_avx2_hsum256(vacc2);
        float acc3 = zc_ai_avx2_hsum256(vacc3);
#endif

        if (tail_rem > 0u) {
            uint32_t g = full_groups;
            const float *xg = x + (size_t)g * ZC_AI_U4_GROUP_SIZE;
            size_t qoff = (size_t)g * ZC_AI_U4_BYTES_PER_GROUP;
            acc0 += zc_ai_u4_dot_tail_scalar(q0 + qoff, xg, tail_rem, s0[g], z0[g]);
            acc1 += zc_ai_u4_dot_tail_scalar(q1 + qoff, xg, tail_rem, s1[g], z1[g]);
            acc2 += zc_ai_u4_dot_tail_scalar(q2 + qoff, xg, tail_rem, s2[g], z2[g]);
            acc3 += zc_ai_u4_dot_tail_scalar(q3 + qoff, xg, tail_rem, s3[g], z3[g]);
        }

        y[r + 0u] = acc0;
        y[r + 1u] = acc1;
        y[r + 2u] = acc2;
        y[r + 3u] = acc3;
    }

    for (; r < row_hi; ++r) {
        const uint8_t *qr = w_q4 + (size_t)r * row_q_bytes;
        const float *sr = scales + (size_t)r * ng;
        const float *zr = zeros + (size_t)r * ng;
#if ZC_AI_HAS_NEON
        float32x4_t vacc = vdupq_n_f32(0.0f);
#elif ZC_AI_HAS_AVX2
        __m256 vacc = _mm256_setzero_ps();
#else
        float acc = 0.0f;
#endif

        for (uint32_t g = 0u; g < full_groups; ++g) {
            const float *xg = x + (size_t)g * ZC_AI_U4_GROUP_SIZE;
            size_t qoff = (size_t)g * ZC_AI_U4_BYTES_PER_GROUP;
#if ZC_AI_HAS_NEON
            float32x4_t vx0 = vld1q_f32(xg + 0u);
            float32x4_t vx1 = vld1q_f32(xg + 4u);
            float32x4_t vx2 = vld1q_f32(xg + 8u);
            float32x4_t vx3 = vld1q_f32(xg + 12u);
            float32x4_t vx4 = vld1q_f32(xg + 16u);
            float32x4_t vx5 = vld1q_f32(xg + 20u);
            float32x4_t vx6 = vld1q_f32(xg + 24u);
            float32x4_t vx7 = vld1q_f32(xg + 28u);

            float32x4_t vx_sum = vaddq_f32(
                vaddq_f32(vaddq_f32(vx0, vx1), vaddq_f32(vx2, vx3)),
                vaddq_f32(vaddq_f32(vx4, vx5), vaddq_f32(vx6, vx7))
            );
            vacc = zc_ai_u4_accum_group32_neon(vacc, qr + qoff, vx0, vx1, vx2, vx3, vx4, vx5, vx6, vx7, vx_sum, sr[g], zr[g]);
#elif ZC_AI_HAS_AVX2
            __m256 vx0 = _mm256_loadu_ps(xg + 0u);
            __m256 vx1 = _mm256_loadu_ps(xg + 8u);
            __m256 vx2 = _mm256_loadu_ps(xg + 16u);
            __m256 vx3 = _mm256_loadu_ps(xg + 24u);
            __m256 vx_sum = _mm256_add_ps(_mm256_add_ps(vx0, vx1), _mm256_add_ps(vx2, vx3));
            vacc = zc_ai_u4_accum_group32_avx2(vacc, qr + qoff, vx0, vx1, vx2, vx3, vx_sum, sr[g], zr[g]);
#else
            float sum_x = 0.0f;
            float qx = 0.0f;
            for (uint32_t j = 0u; j < ZC_AI_U4_BYTES_PER_GROUP; ++j) {
                float xlo = xg[j];
                float xhi = xg[j + ZC_AI_U4_BYTES_PER_GROUP];
                sum_x += xlo + xhi;
                uint8_t b = qr[qoff + j];
                qx += (float)zc_ai_u4_unpack_lo(b) * xlo + (float)zc_ai_u4_unpack_hi(b) * xhi;
            }
            acc += sr[g] * qx + zr[g] * sum_x;
#endif
        }

#if ZC_AI_HAS_NEON
        float acc = vaddvq_f32(vacc);
#elif ZC_AI_HAS_AVX2
        float acc = zc_ai_avx2_hsum256(vacc);
#endif

        if (tail_rem > 0u) {
            uint32_t g = full_groups;
            const float *xg = x + (size_t)g * ZC_AI_U4_GROUP_SIZE;
            size_t qoff = (size_t)g * ZC_AI_U4_BYTES_PER_GROUP;
            acc += zc_ai_u4_dot_tail_scalar(qr + qoff, xg, tail_rem, sr[g], zr[g]);
        }

        y[r] = acc;
    }
#endif
}

static inline void zc_ai_u4_gemv(
    const uint8_t *w_q4,
    const float *scales,
    const float *zeros,
    const float *x,
    float *y,
    uint32_t rows,
    uint32_t cols
) {
    if (w_q4 == NULL || scales == NULL || zeros == NULL || x == NULL || y == NULL || rows == 0u || cols == 0u) {
        return;
    }
    zc_ai_u4_gemv_rows(w_q4, scales, zeros, x, y, 0u, rows, cols);
}

typedef struct ZcAiU4GemvParCtx {
    const uint8_t *w_q4;
    const float *scales;
    const float *zeros;
    const float *x;
    float *y;
    uint32_t cols;
} ZcAiU4GemvParCtx;

static inline void zc_ai_u4_gemv_par_worker(int64_t chunk_lo, int64_t chunk_hi, uint32_t worker_id, void *raw_ctx) {
    (void)worker_id;
    ZcAiU4GemvParCtx *ctx = (ZcAiU4GemvParCtx *)raw_ctx;
    zc_ai_u4_gemv_rows(
        ctx->w_q4,
        ctx->scales,
        ctx->zeros,
        ctx->x,
        ctx->y,
        (uint32_t)chunk_lo,
        (uint32_t)chunk_hi,
        ctx->cols
    );
}

/*
 * Multi-core deterministic `u4` GEMV via `zc_par_for.h`.
 * Because each row's dot-product is strictly independent and uses the identical
 * per-group reduction order, output is 100% bit-exact identical across 1..16 threads.
 */
static inline void zc_ai_u4_gemv_par(
    const uint8_t *w_q4,
    const float *scales,
    const float *zeros,
    const float *x,
    float *y,
    uint32_t rows,
    uint32_t cols,
    uint32_t max_threads
) {
    if (w_q4 == NULL || scales == NULL || zeros == NULL || x == NULL || y == NULL || rows == 0u || cols == 0u) {
        return;
    }
    if (max_threads <= 1u || rows < 32u) {
        zc_ai_u4_gemv_rows(w_q4, scales, zeros, x, y, 0u, rows, cols);
        return;
    }
    ZcAiU4GemvParCtx ctx;
    ctx.w_q4 = w_q4;
    ctx.scales = scales;
    ctx.zeros = zeros;
    ctx.x = x;
    ctx.y = y;
    ctx.cols = cols;
    zc_par_for_range(0, (int64_t)rows, 16, max_threads, zc_ai_u4_gemv_par_worker, &ctx);
}

/* Reference FP32 GEMV (SIMD accelerated, for honest baseline & router projections) */
static inline void zc_ai_fp32_gemv_rows(
    const float *w,
    const float *x,
    float *y,
    uint32_t row_lo,
    uint32_t row_hi,
    uint32_t cols
) {
    for (uint32_t r = row_lo; r < row_hi; ++r) {
        const float *wr = w + (size_t)r * cols;
        uint32_t c = 0u;
        float acc = 0.0f;
#if ZC_AI_HAS_NEON
        float32x4_t v0 = vdupq_n_f32(0.0f);
        float32x4_t v1 = vdupq_n_f32(0.0f);
        float32x4_t v2 = vdupq_n_f32(0.0f);
        float32x4_t v3 = vdupq_n_f32(0.0f);
        for (; c + 16u <= cols; c += 16u) {
            v0 = vfmaq_f32(v0, vld1q_f32(wr + c + 0u), vld1q_f32(x + c + 0u));
            v1 = vfmaq_f32(v1, vld1q_f32(wr + c + 4u), vld1q_f32(x + c + 4u));
            v2 = vfmaq_f32(v2, vld1q_f32(wr + c + 8u), vld1q_f32(x + c + 8u));
            v3 = vfmaq_f32(v3, vld1q_f32(wr + c + 12u), vld1q_f32(x + c + 12u));
        }
        acc = vaddvq_f32(vaddq_f32(vaddq_f32(v0, v1), vaddq_f32(v2, v3)));
#elif ZC_AI_HAS_AVX2
        __m256 v0 = _mm256_setzero_ps();
        __m256 v1 = _mm256_setzero_ps();
        for (; c + 16u <= cols; c += 16u) {
            v0 = _mm256_fmadd_ps(_mm256_loadu_ps(wr + c + 0u), _mm256_loadu_ps(x + c + 0u), v0);
            v1 = _mm256_fmadd_ps(_mm256_loadu_ps(wr + c + 8u), _mm256_loadu_ps(x + c + 8u), v1);
        }
        acc = zc_ai_avx2_hsum256(_mm256_add_ps(v0, v1));
#endif
        for (; c < cols; ++c) {
            acc += wr[c] * x[c];
        }
        y[r] = acc;
    }
}

typedef struct ZcAiFp32GemvParCtx {
    const float *w;
    const float *x;
    float *y;
    uint32_t cols;
} ZcAiFp32GemvParCtx;

static inline void zc_ai_fp32_gemv_par_worker(int64_t chunk_lo, int64_t chunk_hi, uint32_t worker_id, void *raw_ctx) {
    (void)worker_id;
    ZcAiFp32GemvParCtx *ctx = (ZcAiFp32GemvParCtx *)raw_ctx;
    zc_ai_fp32_gemv_rows(ctx->w, ctx->x, ctx->y, (uint32_t)chunk_lo, (uint32_t)chunk_hi, ctx->cols);
}

static inline void zc_ai_fp32_gemv(const float *w, const float *x, float *y, uint32_t rows, uint32_t cols) {
    if (w == NULL || x == NULL || y == NULL || rows == 0u || cols == 0u) {
        return;
    }
    zc_ai_fp32_gemv_rows(w, x, y, 0u, rows, cols);
}

static inline void zc_ai_fp32_gemv_par(
    const float *w,
    const float *x,
    float *y,
    uint32_t rows,
    uint32_t cols,
    uint32_t max_threads
) {
    if (w == NULL || x == NULL || y == NULL || rows == 0u || cols == 0u) {
        return;
    }
    if (max_threads <= 1u || rows < 32u) {
        zc_ai_fp32_gemv_rows(w, x, y, 0u, rows, cols);
        return;
    }
    ZcAiFp32GemvParCtx ctx;
    ctx.w = w;
    ctx.x = x;
    ctx.y = y;
    ctx.cols = cols;
    zc_par_for_range(0, (int64_t)rows, 16, max_threads, zc_ai_fp32_gemv_par_worker, &ctx);
}

/* ============================================================================
 * Component 2: MoE Sparse Top-2 Expert Router & Prefetched `u4` FFN
 * Certified by `ZcvidAiInferCert.moe_topk_distinct_and_bounded`.
 * ============================================================================ */

typedef struct ZcAiU4Matrix {
    const uint8_t *q4;
    const float *scales;
    const float *zeros;
    uint32_t rows;
    uint32_t cols;
} ZcAiU4Matrix;

typedef struct ZcAiMoeRouteInfo {
    uint32_t expert0;
    uint32_t expert1;
    float weight0;
    float weight1;
} ZcAiMoeRouteInfo;

/*
 * Selects Top-2 distinct experts in [0, num_experts) and computes exact
 * numerically-stable softmax gating weights (w0 + w1 == 1.0f).
 */
static inline int32_t zc_ai_moe_top2_route(
    const float *router_logits,
    uint32_t num_experts,
    uint32_t *out_idx0,
    uint32_t *out_idx1,
    float *out_w0,
    float *out_w1
) {
    if (router_logits == NULL || out_idx0 == NULL || out_idx1 == NULL ||
        out_w0 == NULL || out_w1 == NULL || num_experts < 2u) {
        return ZC_AI_ERR_ARG;
    }

    uint32_t e0 = 0u;
    uint32_t e1 = 1u;
    if (router_logits[1] > router_logits[0]) {
        e0 = 1u;
        e1 = 0u;
    }

    for (uint32_t k = 2u; k < num_experts; ++k) {
        float score = router_logits[k];
        if (score > router_logits[e0]) {
            e1 = e0;
            e0 = k;
        } else if (score > router_logits[e1]) {
            e1 = k;
        }
    }

    /* Numerically stable exact 2-way softmax (router_logits[e0] >= router_logits[e1]) */
    float m = router_logits[e0];
    float a0 = 1.0f;
    float a1 = zc_ai_expf(router_logits[e1] - m);
    float inv_sum = 1.0f / (a0 + a1);

    *out_idx0 = e0;
    *out_idx1 = e1;
    *out_w0 = a0 * inv_sum;
    *out_w1 = a1 * inv_sum;
    return ZC_AI_OK;
}

/* Dense `u4` SwiGLU FFN: out = W_down * (SiLU(W_gate * x) * (W_up * x)).
 * Caller supplies `scratch` with at least `2 * hidden_dim` floats (0 malloc). */
static inline int32_t zc_ai_swiglu_u4_ffn(
    const ZcAiU4Matrix *w_gate,
    const ZcAiU4Matrix *w_up,
    const ZcAiU4Matrix *w_down,
    const float *x,
    float *out,
    float *scratch,
    uint32_t max_threads
) {
    if (w_gate == NULL || w_up == NULL || w_down == NULL ||
        x == NULL || out == NULL || scratch == NULL) {
        return ZC_AI_ERR_ARG;
    }
    uint32_t dim = w_gate->cols;
    uint32_t hidden_dim = w_gate->rows;
    if (dim == 0u || hidden_dim == 0u ||
        w_up->rows != hidden_dim || w_up->cols != dim ||
        w_down->rows != dim || w_down->cols != hidden_dim) {
        return ZC_AI_ERR_ARG;
    }

    float *gate_buf = scratch;
    float *up_buf = scratch + hidden_dim;

    if (max_threads > 1u) {
        zc_ai_u4_gemv_par(w_gate->q4, w_gate->scales, w_gate->zeros, x, gate_buf, hidden_dim, dim, max_threads);
        zc_ai_u4_gemv_par(w_up->q4, w_up->scales, w_up->zeros, x, up_buf, hidden_dim, dim, max_threads);
    } else {
        zc_ai_u4_gemv(w_gate->q4, w_gate->scales, w_gate->zeros, x, gate_buf, hidden_dim, dim);
        zc_ai_u4_gemv(w_up->q4, w_up->scales, w_up->zeros, x, up_buf, hidden_dim, dim);
    }

    for (uint32_t i = 0u; i < hidden_dim; ++i) {
        float g = gate_buf[i];
        float sig = 1.0f / (1.0f + zc_ai_expf(-g));
        gate_buf[i] = (g * sig) * up_buf[i];
    }

    if (max_threads > 1u) {
        zc_ai_u4_gemv_par(w_down->q4, w_down->scales, w_down->zeros, gate_buf, out, dim, hidden_dim, max_threads);
    } else {
        zc_ai_u4_gemv(w_down->q4, w_down->scales, w_down->zeros, gate_buf, out, dim, hidden_dim);
    }
    return ZC_AI_OK;
}

typedef struct ZcAiMoeU4Layer {
    uint32_t num_experts;
    uint32_t dim;
    uint32_t hidden_dim;
    const float *router_w;          /* [num_experts, dim] FP32 router weights */
    const ZcAiU4Matrix *w_gate;     /* array of [num_experts] matrices [hidden_dim, dim] */
    const ZcAiU4Matrix *w_up;       /* array of [num_experts] matrices [hidden_dim, dim] */
    const ZcAiU4Matrix *w_down;     /* array of [num_experts] matrices [dim, hidden_dim] */
} ZcAiMoeU4Layer;

/*
 * Sparse MoE Top-2 `u4` SwiGLU FFN:
 *   - Routes to Top-2 distinct experts via `zc_ai_moe_top2_route`.
 *   - Software-prefetches active expert weight blocks, skipping all inactive experts.
 *   - Caller supplies `scratch` with at least `2 * hidden_dim + 2 * dim` floats (0 malloc).
 */
static inline int32_t zc_ai_moe_u4_ffn(
    const ZcAiMoeU4Layer *moe,
    const float *x,
    float *out,
    float *scratch,
    uint32_t max_threads,
    ZcAiMoeRouteInfo *out_route
) {
    if (moe == NULL || x == NULL || out == NULL || scratch == NULL ||
        moe->router_w == NULL || moe->w_gate == NULL || moe->w_up == NULL || moe->w_down == NULL) {
        return ZC_AI_ERR_ARG;
    }
    if (moe->num_experts < 2u || moe->num_experts > ZC_AI_MAX_EXPERTS ||
        moe->dim == 0u || moe->hidden_dim == 0u) {
        return ZC_AI_ERR_ARG;
    }

    float router_logits[ZC_AI_MAX_EXPERTS];
    zc_ai_fp32_gemv(moe->router_w, x, router_logits, moe->num_experts, moe->dim);

    uint32_t e0 = 0u;
    uint32_t e1 = 1u;
    float w0 = 0.0f;
    float w1 = 0.0f;
    int32_t rc = zc_ai_moe_top2_route(router_logits, moe->num_experts, &e0, &e1, &w0, &w1);
    if (rc != ZC_AI_OK) {
        return rc;
    }

    /* Prefetch initial cache lines of the 2 active experts (skipping inactive 75-87.5%) */
    zc_ai_prefetch_read(moe->w_gate[e0].q4);
    zc_ai_prefetch_read(moe->w_up[e0].q4);
    zc_ai_prefetch_read(moe->w_down[e0].q4);
    zc_ai_prefetch_read(moe->w_gate[e1].q4);
    zc_ai_prefetch_read(moe->w_up[e1].q4);
    zc_ai_prefetch_read(moe->w_down[e1].q4);

    float *ffn_scratch = scratch;
    float *y0 = scratch + (size_t)2u * moe->hidden_dim;
    float *y1 = y0 + moe->dim;

    rc = zc_ai_swiglu_u4_ffn(&moe->w_gate[e0], &moe->w_up[e0], &moe->w_down[e0], x, y0, ffn_scratch, max_threads);
    if (rc != ZC_AI_OK) {
        return rc;
    }
    rc = zc_ai_swiglu_u4_ffn(&moe->w_gate[e1], &moe->w_up[e1], &moe->w_down[e1], x, y1, ffn_scratch, max_threads);
    if (rc != ZC_AI_OK) {
        return rc;
    }

    for (uint32_t i = 0u; i < moe->dim; ++i) {
        out[i] = w0 * y0[i] + w1 * y1[i];
    }

    if (out_route != NULL) {
        out_route->expert0 = e0;
        out_route->expert1 = e1;
        out_route->weight0 = w0;
        out_route->weight1 = w1;
    }
    return ZC_AI_OK;
}

/* ============================================================================
 * Component 3: Zero-Copy Copy-on-Write Forkable Paged KV-Cache
 * Certified by `ZcvidAiInferCert.kv_fork_cow_isolation` and
 * `ZcvidAiInferCert.kv_refcnt_conservation`.
 * ============================================================================ */

typedef struct ZcKvPool {
    uint32_t max_pages;
    uint32_t kv_dim;
    uint32_t free_top;
    uint32_t *refcnt;
    uint32_t *free_stack;
    float *k_data;
    float *v_data;
    uint64_t total_cow_copies;
    uint64_t total_forks;
} ZcKvPool;

typedef struct ZcKvSeq {
    uint32_t token_len;
    uint32_t num_pages;
    uint32_t page_ids[ZC_KV_MAX_PAGES_PER_SEQ];
} ZcKvSeq;

static inline size_t zc_ai_align_up(size_t val, size_t align) {
    return (val + (align - 1u)) & ~(align - 1u);
}

static inline size_t zc_kv_pool_required_bytes(uint32_t max_pages, uint32_t kv_dim) {
    if (max_pages == 0u || kv_dim == 0u) {
        return 0u;
    }
    size_t meta_ref = zc_ai_align_up((size_t)max_pages * sizeof(uint32_t), ZC_KV_ALIGN_BYTES);
    size_t meta_free = zc_ai_align_up((size_t)max_pages * sizeof(uint32_t), ZC_KV_ALIGN_BYTES);
    size_t page_floats = (size_t)ZC_KV_PAGE_TOKENS * (size_t)kv_dim;
    size_t slab_bytes = zc_ai_align_up((size_t)max_pages * page_floats * sizeof(float), ZC_KV_ALIGN_BYTES);
    /* Include extra ZC_KV_ALIGN_BYTES for arbitrary backing pointer alignment */
    return ZC_KV_ALIGN_BYTES + meta_ref + meta_free + slab_bytes + slab_bytes;
}

static inline int32_t zc_kv_pool_init(
    ZcKvPool *pool,
    uint32_t max_pages,
    uint32_t kv_dim,
    uint8_t *backing,
    size_t backing_bytes
) {
    if (pool == NULL || backing == NULL || max_pages == 0u || kv_dim == 0u) {
        return ZC_AI_ERR_ARG;
    }
    size_t need = zc_kv_pool_required_bytes(max_pages, kv_dim);
    if (backing_bytes < need) {
        return ZC_AI_ERR_OOM;
    }

    uintptr_t raw_addr = (uintptr_t)backing;
    uintptr_t aligned_addr = (raw_addr + (uintptr_t)(ZC_KV_ALIGN_BYTES - 1u)) &
                             ~(uintptr_t)(ZC_KV_ALIGN_BYTES - 1u);
    size_t head_pad = (size_t)(aligned_addr - raw_addr);

    size_t meta_ref = zc_ai_align_up((size_t)max_pages * sizeof(uint32_t), ZC_KV_ALIGN_BYTES);
    size_t meta_free = zc_ai_align_up((size_t)max_pages * sizeof(uint32_t), ZC_KV_ALIGN_BYTES);
    size_t page_floats = (size_t)ZC_KV_PAGE_TOKENS * (size_t)kv_dim;
    size_t slab_bytes = zc_ai_align_up((size_t)max_pages * page_floats * sizeof(float), ZC_KV_ALIGN_BYTES);

    if (head_pad + meta_ref + meta_free + slab_bytes + slab_bytes > backing_bytes) {
        return ZC_AI_ERR_OOM;
    }

    uint8_t *cursor = backing + head_pad;
    memset(cursor, 0, meta_ref + meta_free);

    pool->max_pages = max_pages;
    pool->kv_dim = kv_dim;
    pool->free_top = max_pages;
    pool->refcnt = (uint32_t *)(void *)cursor;
    cursor += meta_ref;
    pool->free_stack = (uint32_t *)(void *)cursor;
    cursor += meta_free;
    pool->k_data = (float *)(void *)cursor;
    cursor += slab_bytes;
    pool->v_data = (float *)(void *)cursor;
    pool->total_cow_copies = 0u;
    pool->total_forks = 0u;

    /* Push pages so page 0 is allocated first (deterministic ordering) */
    for (uint32_t i = 0u; i < max_pages; ++i) {
        pool->refcnt[i] = 0u;
        pool->free_stack[i] = (max_pages - 1u) - i;
    }
    return ZC_AI_OK;
}

static inline void zc_kv_seq_init(ZcKvSeq *seq) {
    if (seq == NULL) {
        return;
    }
    memset(seq, 0, sizeof(*seq));
}

static inline uint32_t zc_kv_pool_used_pages(const ZcKvPool *pool) {
    if (pool == NULL || pool->free_top > pool->max_pages) {
        return 0u;
    }
    return pool->max_pages - pool->free_top;
}

static inline uint32_t zc_kv_seq_token_len(const ZcKvSeq *seq) {
    return (seq == NULL) ? 0u : seq->token_len;
}

static inline uint32_t zc_kv_seq_refcnt(const ZcKvPool *pool, const ZcKvSeq *seq, uint32_t logical_page) {
    if (pool == NULL || seq == NULL || logical_page >= seq->num_pages) {
        return 0u;
    }
    uint32_t pid = seq->page_ids[logical_page];
    if (pid >= pool->max_pages) {
        return 0u;
    }
    return pool->refcnt[pid];
}

static inline int32_t zc_kv_pool_alloc_page(ZcKvPool *pool, uint32_t *out_pid) {
    if (pool->free_top == 0u) {
        return ZC_AI_ERR_OOM;
    }
    pool->free_top -= 1u;
    uint32_t pid = pool->free_stack[pool->free_top];
    pool->refcnt[pid] = 1u;
    *out_pid = pid;
    return ZC_AI_OK;
}

static inline void zc_kv_pool_reclaim_page(ZcKvPool *pool, uint32_t pid) {
    if (pid < pool->max_pages && pool->free_top < pool->max_pages) {
        pool->free_stack[pool->free_top] = pid;
        pool->free_top += 1u;
    }
}

/*
 * Zero-Copy O(num_pages) CoW Fork:
 * Forks `src_seq` into `dst_seq` by incrementing refcounts on shared pages.
 * Copies ZERO KV floats!
 */
static inline int32_t zc_kv_fork(ZcKvPool *pool, const ZcKvSeq *src_seq, ZcKvSeq *dst_seq) {
    if (pool == NULL || src_seq == NULL || dst_seq == NULL || src_seq == dst_seq) {
        return ZC_AI_ERR_ARG;
    }
    if (src_seq->num_pages > ZC_KV_MAX_PAGES_PER_SEQ) {
        return ZC_AI_ERR_BOUNDS;
    }
    /* Validate all page IDs & refcounts before mutating anything (atomic on error) */
    for (uint32_t i = 0u; i < src_seq->num_pages; ++i) {
        uint32_t pid = src_seq->page_ids[i];
        if (pid >= pool->max_pages || pool->refcnt[pid] == 0u || pool->refcnt[pid] == UINT32_MAX) {
            return ZC_AI_ERR_STATE;
        }
    }

    dst_seq->token_len = src_seq->token_len;
    dst_seq->num_pages = src_seq->num_pages;
    for (uint32_t i = 0u; i < src_seq->num_pages; ++i) {
        uint32_t pid = src_seq->page_ids[i];
        dst_seq->page_ids[i] = pid;
        pool->refcnt[pid] += 1u;
    }
    pool->total_forks += 1u;
    return ZC_AI_OK;
}

/*
 * Appends one token's (K, V) vectors into `seq`:
 *   - At page boundary (`slot == 0`): allocates 1 fresh page (0 CoW copies).
 *   - Inside a shared tail page (`refcnt > 1`): performs Copy-on-Write on ONLY
 *     that single 16-token tail page, leaving all shared prefix pages and all
 *     sibling branches bit-for-bit untouched!
 */
static inline int32_t zc_kv_append(
    ZcKvPool *pool,
    ZcKvSeq *seq,
    const float *k_vec,
    const float *v_vec
) {
    if (pool == NULL || seq == NULL || k_vec == NULL || v_vec == NULL) {
        return ZC_AI_ERR_ARG;
    }
    if (seq->token_len >= ZC_KV_MAX_PAGES_PER_SEQ * ZC_KV_PAGE_TOKENS) {
        return ZC_AI_ERR_BOUNDS;
    }

    uint32_t page_idx = seq->token_len / ZC_KV_PAGE_TOKENS;
    uint32_t slot = seq->token_len % ZC_KV_PAGE_TOKENS;
    size_t page_floats = (size_t)ZC_KV_PAGE_TOKENS * (size_t)pool->kv_dim;
    uint32_t pid = 0u;

    if (slot == 0u) {
        int32_t rc = zc_kv_pool_alloc_page(pool, &pid);
        if (rc != ZC_AI_OK) {
            return rc;
        }
        seq->page_ids[page_idx] = pid;
        seq->num_pages = page_idx + 1u;
    } else {
        if (page_idx >= seq->num_pages) {
            return ZC_AI_ERR_STATE;
        }
        uint32_t old_pid = seq->page_ids[page_idx];
        if (old_pid >= pool->max_pages || pool->refcnt[old_pid] == 0u) {
            return ZC_AI_ERR_STATE;
        }
        if (pool->refcnt[old_pid] > 1u) {
            /* Copy-on-Write ONLY this single 16-token tail page */
            int32_t rc = zc_kv_pool_alloc_page(pool, &pid);
            if (rc != ZC_AI_OK) {
                return rc;
            }
            size_t copy_bytes = (size_t)slot * (size_t)pool->kv_dim * sizeof(float);
            memcpy(pool->k_data + (size_t)pid * page_floats,
                   pool->k_data + (size_t)old_pid * page_floats,
                   copy_bytes);
            memcpy(pool->v_data + (size_t)pid * page_floats,
                   pool->v_data + (size_t)old_pid * page_floats,
                   copy_bytes);
            pool->refcnt[old_pid] -= 1u;
            seq->page_ids[page_idx] = pid;
            pool->total_cow_copies += 1u;
        } else {
            pid = old_pid;
        }
    }

    size_t tok_off = (size_t)pid * page_floats + (size_t)slot * (size_t)pool->kv_dim;
    size_t vec_bytes = (size_t)pool->kv_dim * sizeof(float);
    memcpy(pool->k_data + tok_off, k_vec, vec_bytes);
    memcpy(pool->v_data + tok_off, v_vec, vec_bytes);
    seq->token_len += 1u;
    return ZC_AI_OK;
}

/*
 * Releases all pages referenced by `seq`. Decrements refcounts and reclaims
 * each page to the free stack iff its refcount reaches 0 (exact conservation).
 */
static inline int32_t zc_kv_release(ZcKvPool *pool, ZcKvSeq *seq) {
    if (pool == NULL || seq == NULL) {
        return ZC_AI_ERR_ARG;
    }
    if (seq->num_pages > ZC_KV_MAX_PAGES_PER_SEQ) {
        return ZC_AI_ERR_BOUNDS;
    }
    for (uint32_t i = 0u; i < seq->num_pages; ++i) {
        uint32_t pid = seq->page_ids[i];
        if (pid < pool->max_pages && pool->refcnt[pid] > 0u) {
            pool->refcnt[pid] -= 1u;
            if (pool->refcnt[pid] == 0u) {
                zc_kv_pool_reclaim_page(pool, pid);
            }
        }
    }
    seq->token_len = 0u;
    seq->num_pages = 0u;
    return ZC_AI_OK;
}

static inline const float *zc_kv_get_k(const ZcKvPool *pool, const ZcKvSeq *seq, uint32_t token_pos) {
    if (pool == NULL || seq == NULL || token_pos >= seq->token_len) {
        return NULL;
    }
    uint32_t page_idx = token_pos / ZC_KV_PAGE_TOKENS;
    uint32_t slot = token_pos % ZC_KV_PAGE_TOKENS;
    uint32_t pid = seq->page_ids[page_idx];
    size_t page_floats = (size_t)ZC_KV_PAGE_TOKENS * (size_t)pool->kv_dim;
    return pool->k_data + (size_t)pid * page_floats + (size_t)slot * (size_t)pool->kv_dim;
}

static inline const float *zc_kv_get_v(const ZcKvPool *pool, const ZcKvSeq *seq, uint32_t token_pos) {
    if (pool == NULL || seq == NULL || token_pos >= seq->token_len) {
        return NULL;
    }
    uint32_t page_idx = token_pos / ZC_KV_PAGE_TOKENS;
    uint32_t slot = token_pos % ZC_KV_PAGE_TOKENS;
    uint32_t pid = seq->page_ids[page_idx];
    size_t page_floats = (size_t)ZC_KV_PAGE_TOKENS * (size_t)pool->kv_dim;
    return pool->v_data + (size_t)pid * page_floats + (size_t)slot * (size_t)pool->kv_dim;
}

/* ============================================================================
 * Component 4: Full Zero-Malloc Transformer Decoder Block
 *   - RMSNorm (`zc_ai_rmsnorm`)
 *   - RoPE (`zc_ai_rope_apply`)
 *   - Online Flash-Decoding Paged GQA (`zc_ai_gqa_attention_step`)
 *   - Full Decoder Block (`zc_ai_transformer_block_step`, Dense or MoE)
 *   - Deterministic Greedy Argmax (`zc_ai_argmax`)
 * ============================================================================ */

static inline void zc_ai_rmsnorm(
    const float *x,
    const float *weight,
    float *out,
    uint32_t dim,
    float eps
) {
    if (x == NULL || weight == NULL || out == NULL || dim == 0u) {
        return;
    }
    float ss = 0.0f;
    uint32_t i = 0u;
#if ZC_AI_HAS_NEON
    float32x4_t vss = vdupq_n_f32(0.0f);
    for (; i + 4u <= dim; i += 4u) {
        float32x4_t vx = vld1q_f32(x + i);
        vss = vfmaq_f32(vss, vx, vx);
    }
    ss = vaddvq_f32(vss);
#elif ZC_AI_HAS_AVX2
    __m256 vss = _mm256_setzero_ps();
    for (; i + 8u <= dim; i += 8u) {
        __m256 vx = _mm256_loadu_ps(x + i);
        vss = _mm256_fmadd_ps(vx, vx, vss);
    }
    ss = zc_ai_avx2_hsum256(vss);
#endif
    for (; i < dim; ++i) {
        ss += x[i] * x[i];
    }
    float inv_rms = 1.0f / zc_ai_sqrtf(ss / (float)dim + eps);

    i = 0u;
#if ZC_AI_HAS_NEON
    float32x4_t vinv = vdupq_n_f32(inv_rms);
    for (; i + 4u <= dim; i += 4u) {
        float32x4_t vx = vld1q_f32(x + i);
        float32x4_t vw = vld1q_f32(weight + i);
        vst1q_f32(out + i, vmulq_f32(vmulq_f32(vx, vinv), vw));
    }
#elif ZC_AI_HAS_AVX2
    __m256 vinv = _mm256_set1_ps(inv_rms);
    for (; i + 8u <= dim; i += 8u) {
        __m256 vx = _mm256_loadu_ps(x + i);
        __m256 vw = _mm256_loadu_ps(weight + i);
        _mm256_storeu_ps(out + i, _mm256_mul_ps(_mm256_mul_ps(vx, vinv), vw));
    }
#endif
    for (; i < dim; ++i) {
        out[i] = (x[i] * inv_rms) * weight[i];
    }
}

static inline void zc_ai_rope_apply(
    float *vec,
    uint32_t num_heads,
    uint32_t head_dim,
    uint32_t pos,
    float theta_base
) {
    if (vec == NULL || num_heads == 0u || head_dim < 2u || (head_dim & 1u) != 0u || theta_base <= 0.0f) {
        return;
    }
    float log_theta = zc_ai_logf(theta_base);
    float fpos = (float)pos;
    float inv_hd = 1.0f / (float)head_dim;

    for (uint32_t k = 0u; k < head_dim; k += 2u) {
        float freq = zc_ai_expf(-log_theta * ((float)k * inv_hd));
        float angle = fpos * freq;
        float s = 0.0f;
        float c = 1.0f;
        zc_ai_sincosf(angle, &s, &c);
        for (uint32_t h = 0u; h < num_heads; ++h) {
            float *hp = vec + (size_t)h * head_dim;
            float x0 = hp[k];
            float x1 = hp[k + 1u];
            hp[k]      = x0 * c - x1 * s;
            hp[k + 1u] = x0 * s + x1 * c;
        }
    }
}

static inline float zc_ai_dot_f32(const float *a, const float *b, uint32_t n) {
    uint32_t i = 0u;
    float acc = 0.0f;
#if ZC_AI_HAS_NEON
    float32x4_t v0 = vdupq_n_f32(0.0f);
    float32x4_t v1 = vdupq_n_f32(0.0f);
    for (; i + 8u <= n; i += 8u) {
        v0 = vfmaq_f32(v0, vld1q_f32(a + i), vld1q_f32(b + i));
        v1 = vfmaq_f32(v1, vld1q_f32(a + i + 4u), vld1q_f32(b + i + 4u));
    }
    acc = vaddvq_f32(vaddq_f32(v0, v1));
#elif ZC_AI_HAS_AVX2
    __m256 v0 = _mm256_setzero_ps();
    for (; i + 8u <= n; i += 8u) {
        v0 = _mm256_fmadd_ps(_mm256_loadu_ps(a + i), _mm256_loadu_ps(b + i), v0);
    }
    acc = zc_ai_avx2_hsum256(v0);
#endif
    for (; i < n; ++i) {
        acc += a[i] * b[i];
    }
    return acc;
}

static inline void zc_ai_scale_add_f32(float *dst, float alpha, const float *v, float beta, uint32_t n) {
    uint32_t i = 0u;
#if ZC_AI_HAS_NEON
    float32x4_t va = vdupq_n_f32(alpha);
    float32x4_t vb = vdupq_n_f32(beta);
    for (; i + 4u <= n; i += 4u) {
        float32x4_t vd = vld1q_f32(dst + i);
        float32x4_t vv = vld1q_f32(v + i);
        vst1q_f32(dst + i, vfmaq_f32(vmulq_f32(vd, va), vv, vb));
    }
#elif ZC_AI_HAS_AVX2
    __m256 va = _mm256_set1_ps(alpha);
    __m256 vb = _mm256_set1_ps(beta);
    for (; i + 8u <= n; i += 8u) {
        __m256 vd = _mm256_loadu_ps(dst + i);
        __m256 vv = _mm256_loadu_ps(v + i);
        _mm256_storeu_ps(dst + i, _mm256_fmadd_ps(vv, vb, _mm256_mul_ps(vd, va)));
    }
#endif
    for (; i < n; ++i) {
        dst[i] = dst[i] * alpha + v[i] * beta;
    }
}

/*
 * Online Flash-Decoding Grouped-Query Attention (GQA) over `ZcKvSeq`:
 *   - Appends current (k_cur, v_cur) to `kv_seq` (triggering CoW automatically if forked!).
 *   - Zero dynamic score buffer (O(1) stack memory for ANY sequence length!).
 *   - Bit-exact deterministic page traversal -> forked CoW branches match deep-copied caches bit-for-bit!
 */
static inline int32_t zc_ai_gqa_attention_step(
    ZcKvPool *pool,
    ZcKvSeq *kv_seq,
    const float *q,
    const float *k_cur,
    const float *v_cur,
    float *attn_out,
    uint32_t num_q_heads,
    uint32_t num_kv_heads,
    uint32_t head_dim
) {
    if (pool == NULL || kv_seq == NULL || q == NULL || k_cur == NULL ||
        v_cur == NULL || attn_out == NULL) {
        return ZC_AI_ERR_ARG;
    }
    if (num_q_heads == 0u || num_kv_heads == 0u || head_dim == 0u ||
        (num_q_heads % num_kv_heads) != 0u ||
        pool->kv_dim != num_kv_heads * head_dim) {
        return ZC_AI_ERR_ARG;
    }

    int32_t rc = zc_kv_append(pool, kv_seq, k_cur, v_cur);
    if (rc != ZC_AI_OK) {
        return rc;
    }

    uint32_t group_ratio = num_q_heads / num_kv_heads;
    float scale = 1.0f / zc_ai_sqrtf((float)head_dim);
    size_t page_floats = (size_t)ZC_KV_PAGE_TOKENS * (size_t)pool->kv_dim;
    uint32_t total_tokens = kv_seq->token_len;
    uint32_t num_pages = kv_seq->num_pages;

    for (uint32_t qh = 0u; qh < num_q_heads; ++qh) {
        uint32_t kvh = qh / group_ratio;
        const float *qh_ptr = q + (size_t)qh * head_dim;
        float *oh_ptr = attn_out + (size_t)qh * head_dim;
        for (uint32_t d = 0u; d < head_dim; ++d) {
            oh_ptr[d] = 0.0f;
        }

        float m = -FLT_MAX;
        float l = 0.0f;
        uint32_t seen = 0u;

        for (uint32_t p = 0u; p < num_pages; ++p) {
            uint32_t pid = kv_seq->page_ids[p];
            if (p + 1u < num_pages) {
                uint32_t next_pid = kv_seq->page_ids[p + 1u];
                zc_ai_prefetch_read(pool->k_data + (size_t)next_pid * page_floats);
                zc_ai_prefetch_read(pool->v_data + (size_t)next_pid * page_floats);
            }
            const float *k_page = pool->k_data + (size_t)pid * page_floats;
            const float *v_page = pool->v_data + (size_t)pid * page_floats;

            uint32_t rem = total_tokens - seen;
            uint32_t ntok = (rem < ZC_KV_PAGE_TOKENS) ? rem : ZC_KV_PAGE_TOKENS;
            for (uint32_t t = 0u; t < ntok; ++t) {
                const float *kt = k_page + (size_t)t * pool->kv_dim + (size_t)kvh * head_dim;
                const float *vt = v_page + (size_t)t * pool->kv_dim + (size_t)kvh * head_dim;
                float score = zc_ai_dot_f32(qh_ptr, kt, head_dim) * scale;
                if (seen == 0u && t == 0u) {
                    m = score;
                    l = 1.0f;
                    memcpy(oh_ptr, vt, (size_t)head_dim * sizeof(float));
                } else if (score > m) {
                    float alpha = zc_ai_expf(m - score);
                    l = l * alpha + 1.0f;
                    zc_ai_scale_add_f32(oh_ptr, alpha, vt, 1.0f, head_dim);
                    m = score;
                } else {
                    float w = zc_ai_expf(score - m);
                    l += w;
                    zc_ai_scale_add_f32(oh_ptr, 1.0f, vt, w, head_dim);
                }
            }
            seen += ntok;
        }

        float inv_l = (l > 0.0f) ? (1.0f / l) : 0.0f;
        for (uint32_t d = 0u; d < head_dim; ++d) {
            oh_ptr[d] *= inv_l;
        }
    }
    return ZC_AI_OK;
}

typedef struct ZcAiTransformerBlock {
    uint32_t dim;
    uint32_t hidden_dim;
    uint32_t num_q_heads;
    uint32_t num_kv_heads;
    uint32_t head_dim;
    float rms_eps;
    float rope_theta;

    const float *attn_norm_w;  /* [dim] */
    const float *ffn_norm_w;   /* [dim] */

    ZcAiU4Matrix w_q;          /* [dim, dim] */
    ZcAiU4Matrix w_k;          /* [kv_dim, dim] */
    ZcAiU4Matrix w_v;          /* [kv_dim, dim] */
    ZcAiU4Matrix w_o;          /* [dim, dim] */

    /* Dense SwiGLU FFN (used when use_moe == 0) */
    uint32_t use_moe;
    ZcAiU4Matrix w_gate;       /* [hidden_dim, dim] */
    ZcAiU4Matrix w_up;         /* [hidden_dim, dim] */
    ZcAiU4Matrix w_down;       /* [dim, hidden_dim] */

    /* Sparse Top-2 MoE FFN (used when use_moe != 0) */
    ZcAiMoeU4Layer moe;
} ZcAiTransformerBlock;

/* Exact number of `float`s required in `scratch` for `zc_ai_transformer_block_step`. */
static inline size_t zc_ai_block_scratch_floats(uint32_t dim, uint32_t kv_dim, uint32_t hidden_dim) {
    /* x_norm(dim) + q(dim) + k(kv_dim) + v(kv_dim) + attn_out(dim) + proj(dim) + resid(dim)
     * + ffn_scratch(2 * hidden_dim + 2 * dim) */
    return (size_t)7u * dim + (size_t)2u * kv_dim + (size_t)2u * hidden_dim;
}

static inline int32_t zc_ai_transformer_block_step(
    const ZcAiTransformerBlock *blk,
    ZcKvPool *kv_pool,
    ZcKvSeq *kv_seq,
    const float *x_in,
    float *x_out,
    float *scratch,
    size_t scratch_floats,
    uint32_t max_threads,
    ZcAiMoeRouteInfo *out_route
) {
    if (blk == NULL || kv_pool == NULL || kv_seq == NULL ||
        x_in == NULL || x_out == NULL || scratch == NULL) {
        return ZC_AI_ERR_ARG;
    }
    uint32_t dim = blk->dim;
    uint32_t kv_dim = blk->num_kv_heads * blk->head_dim;
    if (dim == 0u || kv_dim == 0u || dim != blk->num_q_heads * blk->head_dim) {
        return ZC_AI_ERR_ARG;
    }
    size_t need = zc_ai_block_scratch_floats(dim, kv_dim, blk->hidden_dim);
    if (scratch_floats < need) {
        return ZC_AI_ERR_OOM;
    }

    float *x_norm   = scratch;
    float *q_buf    = x_norm + dim;
    float *k_buf    = q_buf + dim;
    float *v_buf    = k_buf + kv_dim;
    float *attn_out = v_buf + kv_dim;
    float *proj_buf = attn_out + dim;
    float *resid1   = proj_buf + dim;
    float *ffn_tmp  = resid1 + dim;

    uint32_t pos = kv_seq->token_len;

    /* 1. Pre-Attention RMSNorm */
    zc_ai_rmsnorm(x_in, blk->attn_norm_w, x_norm, dim, blk->rms_eps);

    /* 2. Q / K / V `u4` quantized projections */
    if (max_threads > 1u) {
        zc_ai_u4_gemv_par(blk->w_q.q4, blk->w_q.scales, blk->w_q.zeros, x_norm, q_buf, dim, dim, max_threads);
        zc_ai_u4_gemv_par(blk->w_k.q4, blk->w_k.scales, blk->w_k.zeros, x_norm, k_buf, kv_dim, dim, max_threads);
        zc_ai_u4_gemv_par(blk->w_v.q4, blk->w_v.scales, blk->w_v.zeros, x_norm, v_buf, kv_dim, dim, max_threads);
    } else {
        zc_ai_u4_gemv(blk->w_q.q4, blk->w_q.scales, blk->w_q.zeros, x_norm, q_buf, dim, dim);
        zc_ai_u4_gemv(blk->w_k.q4, blk->w_k.scales, blk->w_k.zeros, x_norm, k_buf, kv_dim, dim);
        zc_ai_u4_gemv(blk->w_v.q4, blk->w_v.scales, blk->w_v.zeros, x_norm, v_buf, kv_dim, dim);
    }

    /* 3. Rotary Position Embeddings (RoPE) */
    zc_ai_rope_apply(q_buf, blk->num_q_heads, blk->head_dim, pos, blk->rope_theta);
    zc_ai_rope_apply(k_buf, blk->num_kv_heads, blk->head_dim, pos, blk->rope_theta);

    /* 4. Paged GQA Attention over `ZcKvSeq` (auto-CoW on forked sequences) */
    int32_t rc = zc_ai_gqa_attention_step(
        kv_pool, kv_seq, q_buf, k_buf, v_buf, attn_out,
        blk->num_q_heads, blk->num_kv_heads, blk->head_dim
    );
    if (rc != ZC_AI_OK) {
        return rc;
    }

    /* 5. Output projection + Residual 1 */
    if (max_threads > 1u) {
        zc_ai_u4_gemv_par(blk->w_o.q4, blk->w_o.scales, blk->w_o.zeros, attn_out, proj_buf, dim, dim, max_threads);
    } else {
        zc_ai_u4_gemv(blk->w_o.q4, blk->w_o.scales, blk->w_o.zeros, attn_out, proj_buf, dim, dim);
    }
    for (uint32_t i = 0u; i < dim; ++i) {
        resid1[i] = x_in[i] + proj_buf[i];
    }

    /* 6. Pre-FFN RMSNorm */
    zc_ai_rmsnorm(resid1, blk->ffn_norm_w, x_norm, dim, blk->rms_eps);

    /* 7. Dense SwiGLU or Sparse Top-2 MoE `u4` FFN */
    if (blk->use_moe != 0u) {
        rc = zc_ai_moe_u4_ffn(&blk->moe, x_norm, proj_buf, ffn_tmp, max_threads, out_route);
    } else {
        rc = zc_ai_swiglu_u4_ffn(&blk->w_gate, &blk->w_up, &blk->w_down, x_norm, proj_buf, ffn_tmp, max_threads);
    }
    if (rc != ZC_AI_OK) {
        return rc;
    }

    /* 8. Residual 2 */
    for (uint32_t i = 0u; i < dim; ++i) {
        x_out[i] = resid1[i] + proj_buf[i];
    }
    return ZC_AI_OK;
}

/* Deterministic greedy argmax (tie-breaking strictly by lowest index). */
static inline uint32_t zc_ai_argmax(const float *logits, uint32_t n) {
    if (logits == NULL || n == 0u) {
        return 0u;
    }
    uint32_t best_idx = 0u;
    float best_val = logits[0];
    for (uint32_t i = 1u; i < n; ++i) {
        if (logits[i] > best_val) {
            best_val = logits[i];
            best_idx = i;
        }
    }
    return best_idx;
}

/* ============================================================================
 * Component 5: Wave 2 AI Inference Upgrades
 *   5A. Dge Delayed Page-Aligned KV Eviction (`zc_kv_dge_evict_pages`)
 *   5B. Pre-`lm_head` Sparse Grammar-Masked Projection (`zc_ai_lm_head_sparse_masked`)
 *   5C. Roofline M_cross Speculative Draft Guard (`zc_ai_roofline_max_draft_tokens`)
 * ============================================================================ */

/*
 * 5A. Dge Delayed Page-Aligned KV Eviction (`zc_kv_dge_evict_pages`):
 *   - Defers eviction strictly until `decode_step >= 2` so attention sinks stabilize.
 *   - Evicts strictly at whole-page granularity (`ZC_KV_PAGE_TOKENS` = 16 tokens),
 *     always protecting `sink_pages` prefix pages and `recent_pages` suffix pages
 *     (plus any partially-filled tail page) -> 0 fragmentation, physical pages truly
 *     reclaimed when refcount drops to 0, CoW refcount conservation preserved!
 */
static inline int32_t zc_kv_dge_evict_pages(
    ZcKvPool    *pool,
    ZcKvSeq     *seq,
    uint32_t     decode_step,
    const float *page_importance,
    uint32_t     sink_pages,
    uint32_t     recent_pages,
    uint32_t     target_max_pages,
    uint32_t    *out_evicted_pages,
    uint32_t    *out_reclaimed_phys
) {
    uint32_t eff_recent;
    uint32_t protected_total;
    uint32_t evictable_end;
    uint32_t evictable_cnt;
    uint32_t need_evict;
    uint32_t to_evict;
    uint64_t evict_bits[4] = { 0ULL, 0ULL, 0ULL, 0ULL };
    uint32_t k;
    uint32_t p;
    uint32_t write_idx = 0u;
    uint32_t reclaimed = 0u;

    if (out_evicted_pages != NULL)  { *out_evicted_pages  = 0u; }
    if (out_reclaimed_phys != NULL) { *out_reclaimed_phys = 0u; }

    if (pool == NULL || seq == NULL || page_importance == NULL) {
        return ZC_AI_ERR_ARG;
    }
    if (seq->num_pages > ZC_KV_MAX_PAGES_PER_SEQ) {
        return ZC_AI_ERR_BOUNDS;
    }

    /* Rule 1: Delay eviction until decode_step >= 2! */
    if (decode_step < 2u || seq->num_pages <= target_max_pages) {
        return ZC_AI_OK;
    }

    /* Always protect a partially-filled tail page so token_len % ZC_KV_PAGE_TOKENS is exact. */
    eff_recent = recent_pages;
    if ((seq->token_len % ZC_KV_PAGE_TOKENS) != 0u && eff_recent < 1u) {
        eff_recent = 1u;
    }
    protected_total = sink_pages + eff_recent;
    if (protected_total >= seq->num_pages) {
        return ZC_AI_OK;
    }

    evictable_end = seq->num_pages - eff_recent;
    evictable_cnt = evictable_end - sink_pages;
    need_evict    = seq->num_pages - target_max_pages;
    to_evict      = (need_evict < evictable_cnt) ? need_evict : evictable_cnt;

    /* Deterministically select `to_evict` lowest-importance whole pages (tie-break: lowest index). */
    for (k = 0u; k < to_evict; ++k) {
        uint32_t best_p   = evictable_end;
        float    best_imp = FLT_MAX;
        for (p = sink_pages; p < evictable_end; ++p) {
            if (((evict_bits[p >> 6u] >> (p & 63u)) & 1ULL) != 0ULL) {
                continue;
            }
            if (best_p == evictable_end || page_importance[p] < best_imp) {
                best_p   = p;
                best_imp = page_importance[p];
            }
        }
        if (best_p >= evictable_end) {
            break;
        }
        evict_bits[best_p >> 6u] |= (1ULL << (best_p & 63u));
    }

    /* Validate & execute whole-page eviction + compaction in a single linear pass. */
    for (p = 0u; p < seq->num_pages; ++p) {
        uint32_t pid = seq->page_ids[p];
        if (((evict_bits[p >> 6u] >> (p & 63u)) & 1ULL) != 0ULL) {
            if (pid < pool->max_pages && pool->refcnt[pid] > 0u) {
                pool->refcnt[pid] -= 1u;
                if (pool->refcnt[pid] == 0u) {
                    zc_kv_pool_reclaim_page(pool, pid);
                    reclaimed += 1u;
                }
            }
        } else {
            seq->page_ids[write_idx] = pid;
            write_idx += 1u;
        }
    }

    {
        uint32_t evicted = seq->num_pages - write_idx;
        seq->num_pages  = write_idx;
        seq->token_len -= evicted * ZC_KV_PAGE_TOKENS;
        if (out_evicted_pages != NULL)  { *out_evicted_pages  = evicted; }
        if (out_reclaimed_phys != NULL) { *out_reclaimed_phys = reclaimed; }
    }
    return ZC_AI_OK;
}

/*
 * 5B. Pre-`lm_head` Sparse Grammar-Masked Projection (`zc_ai_lm_head_sparse_masked`):
 *   Reads ONLY the legal rows of `w_lm_head` selected by the compact bitmask
 *   `legal_mask[ceil(vocab_size / 64)]` and scatters IEEE-754 `-inf` to masked logits.
 *   Mathematically identical argmax to dense `lm_head` + post-masking, saving >90% DRAM!
 */

typedef struct ZcAiSparseLmHeadStats {
    uint32_t vocab_size;
    uint32_t legal_tokens;
    size_t   dense_dram_bytes;
    size_t   sparse_dram_bytes;
    size_t   bytes_saved;
} ZcAiSparseLmHeadStats;

static inline uint32_t zc_ai_ctz64(uint64_t x) {
#if (defined(__GNUC__) || defined(__clang__)) && !defined(ZC_AI_FORCE_SCALAR)
    return (uint32_t)__builtin_ctzll((unsigned long long)x);
#else
    uint32_t n = 0u;
    if ((x & 0x00000000FFFFFFFFULL) == 0ULL) { n += 32u; x >>= 32u; }
    if ((x & 0x000000000000FFFFULL) == 0ULL) { n += 16u; x >>= 16u; }
    if ((x & 0x00000000000000FFULL) == 0ULL) { n += 8u;  x >>= 8u;  }
    if ((x & 0x000000000000000FULL) == 0ULL) { n += 4u;  x >>= 4u;  }
    if ((x & 0x0000000000000003ULL) == 0ULL) { n += 2u;  x >>= 2u;  }
    if ((x & 0x0000000000000001ULL) == 0ULL) { n += 1u; }
    return n;
#endif
}

static inline int32_t zc_ai_lm_head_sparse_masked(
    const float           *w_lm_head,
    const float           *hidden,
    const uint64_t        *legal_mask,
    uint32_t               vocab_size,
    uint32_t               dim,
    float                 *out_logits,
    ZcAiSparseLmHeadStats *out_stats
) {
    const float neg_inf = zc_ai_bits_to_f32(0xFF800000u);
    uint32_t    nwords;
    uint32_t    legal_cnt = 0u;
    uint32_t    v;
    uint32_t    w_idx;

    if (w_lm_head == NULL || hidden == NULL || legal_mask == NULL ||
        out_logits == NULL || vocab_size == 0u || dim == 0u) {
        return ZC_AI_ERR_ARG;
    }

    for (v = 0u; v < vocab_size; ++v) {
        out_logits[v] = neg_inf;
    }

    nwords = (vocab_size + 63u) / 64u;
    for (w_idx = 0u; w_idx < nwords; ++w_idx) {
        uint64_t word = legal_mask[w_idx];
        uint32_t base = w_idx * 64u;
        if (base + 64u > vocab_size) {
            uint32_t valid_bits = vocab_size - base;
            word &= ((1ULL << valid_bits) - 1ULL);
        }
        while (word != 0ULL) {
            uint32_t bit = zc_ai_ctz64(word);
            uint32_t tok = base + bit;
            out_logits[tok] = zc_ai_dot_f32(w_lm_head + ((size_t)tok * (size_t)dim), hidden, dim);
            legal_cnt += 1u;
            word &= (word - 1ULL);
        }
    }

    if (out_stats != NULL) {
        size_t row_bytes    = (size_t)dim * sizeof(float);
        size_t dense_bytes  = (size_t)vocab_size * row_bytes;
        size_t sparse_bytes = (size_t)legal_cnt * row_bytes;
        out_stats->vocab_size        = vocab_size;
        out_stats->legal_tokens      = legal_cnt;
        out_stats->dense_dram_bytes  = dense_bytes;
        out_stats->sparse_dram_bytes = sparse_bytes;
        out_stats->bytes_saved       = dense_bytes - sparse_bytes;
    }
    return ZC_AI_OK;
}

/*
 * 5C. Roofline M_cross = floor(I_ridge * bpw / 16) Speculative Draft Guard
 *     (100% exact integer math — zero floats!):
 *   - `zc_ai_roofline_m_cross_int`: exact `floor(i_ridge * bpw / 16)` for integer `bpw`.
 *   - `zc_ai_roofline_max_draft_tokens`: supports milli-bits-per-weight (`bpw_milli`, e.g.
 *     4000 for 4.0 bpw, 1580 for 1.58 bpw) and MoE bandwidth dilution (`active_experts /
 *     total_experts`), disabling wide speculative trees (`0` drafts) on low-ridge CPU/UMA
 *     and MoE configurations!
 */
static inline uint64_t zc_ai_roofline_m_cross_int(uint64_t i_ridge, uint64_t bpw) {
    return (i_ridge * bpw) / 16ULL;
}

static inline uint32_t zc_ai_roofline_max_draft_tokens(
    uint64_t ridge_ops_per_byte,
    uint32_t bpw_milli,
    uint32_t total_experts,
    uint32_t active_experts,
    uint32_t max_tree_cap
) {
    uint64_t m_cross;
    uint64_t draft_budget;

    if (ridge_ops_per_byte == 0ULL || bpw_milli == 0u || max_tree_cap == 0u) {
        return 0u;
    }
    /* Exact integer M_cross = floor((I_ridge * bpw_milli) / 16000) */
    m_cross = (ridge_ops_per_byte * (uint64_t)bpw_milli) / 16000ULL;

    /* For MoE (total_experts > active_experts), drafting multiple tokens activates
     * disjoint experts and proportionally lowers the effective batch crossover ridge. */
    if (total_experts > 1u && active_experts > 0u && active_experts < total_experts) {
        m_cross = (m_cross * (uint64_t)active_experts) / (uint64_t)total_experts;
    }

    if (m_cross <= 1ULL) {
        return 0u;
    }
    draft_budget = m_cross - 1ULL;
    if (draft_budget > (uint64_t)max_tree_cap) {
        draft_budget = (uint64_t)max_tree_cap;
    }
    return (uint32_t)draft_budget;
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_AI_INFER_H */
