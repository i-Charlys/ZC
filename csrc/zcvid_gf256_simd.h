/*
 * zcvid_gf256_simd.h — Unified Polynomial-Parameterized 4-Bit Nibble-LUT SIMD GF(256)
 *
 * Strictly ISO C11 header-only implementation:
 *   - ZERO dynamic allocation (0 malloc / calloc / realloc / free)
 *   - ZERO <stdlib.h>, ZERO <math.h>, ZERO POSIX-only headers
 *   - ZERO __int128 / __uint128_t, ZERO binary floating-point types or arithmetic
 *   - Strict-aliasing safe, zero UB under -std=c11 -O3 -Wall -Wextra -Werror
 *     -Wpedantic -Wvla -Wshadow and ASan+UBSan (-fno-sanitize-recover=all)
 *   - Portable across Linux GCC/Clang, macOS ARM64, Windows MSVC & MinGW:
 *       * AVX2   (`__AVX2__`): `_mm256_shuffle_epi8` (32 bytes/iter)
 *       * NEON   (`__aarch64__` / `_M_ARM64`): `vqtbl1q_u8` (16/32 bytes/iter)
 *       * Scalar (`-DZC_GF256_FORCE_SCALAR` or fallback): 2-lookup nibble LUT
 *
 * Shared across ZC subsystems with arbitrary irreducible polynomial:
 *   - ZC_GF256_POLY_0X1D (0x1D): x^8 + x^4 + x^3 + x^2 + 1 (ZCRUDP Cauchy FEC)
 *   - ZC_GF256_POLY_0X1B (0x1B): x^8 + x^4 + x^3 + x + 1   (Catalytic AES-GF256)
 */

#ifndef ZCVID_GF256_SIMD_H
#define ZCVID_GF256_SIMD_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#if !defined(ZC_GF256_FORCE_SCALAR) && defined(__AVX2__)
#  include <immintrin.h>
#  define ZC_GF256_SIMD_AVX2 1
#  define ZC_GF256_SIMD_BACKEND_NAME "avx2"
#elif !defined(ZC_GF256_FORCE_SCALAR) && (defined(__aarch64__) || defined(_M_ARM64))
#  if defined(_MSC_VER) && !defined(__clang__)
#    include <arm64_neon.h>
#  else
#    include <arm_neon.h>
#  endif
#  define ZC_GF256_SIMD_NEON 1
#  define ZC_GF256_SIMD_BACKEND_NAME "neon"
#else
#  define ZC_GF256_SIMD_SCALAR 1
#  define ZC_GF256_SIMD_BACKEND_NAME "scalar"
#endif

#if defined(__GNUC__) || defined(__clang__)
#  define ZC_GF256_UNUSED __attribute__((unused))
#else
#  define ZC_GF256_UNUSED
#endif

#ifdef __cplusplus
extern "C" {
#endif

#define ZC_GF256_POLY_0X1D ((uint8_t)0x1DU) /* x^8 + x^4 + x^3 + x^2 + 1 (ZCRUDP Cauchy FEC) */
#define ZC_GF256_POLY_0X1B ((uint8_t)0x1BU) /* x^8 + x^4 + x^3 + x + 1   (Catalytic AES-GF256) */

/*
 * Static 256-byte multiplicative inverse LUT in GF(2^8) modulo 0x11D (0x1D).
 * Entry 0 maps to 0; for every a in [1, 255], gf256_mul(a, ZC_GF256_INV_0X1D[a], 0x1D) == 1.
 * Replaces the 112-iteration scalar repeated-squaring loop with a single O(1) L1 table load.
 */
static const uint8_t ZC_GF256_INV_0X1D[256] ZC_GF256_UNUSED = {
    0x00U, 0x01U, 0x8EU, 0xF4U, 0x47U, 0xA7U, 0x7AU, 0xBAU, 0xADU, 0x9DU, 0xDDU, 0x98U, 0x3DU, 0xAAU, 0x5DU, 0x96U,
    0xD8U, 0x72U, 0xC0U, 0x58U, 0xE0U, 0x3EU, 0x4CU, 0x66U, 0x90U, 0xDEU, 0x55U, 0x80U, 0xA0U, 0x83U, 0x4BU, 0x2AU,
    0x6CU, 0xEDU, 0x39U, 0x51U, 0x60U, 0x56U, 0x2CU, 0x8AU, 0x70U, 0xD0U, 0x1FU, 0x4AU, 0x26U, 0x8BU, 0x33U, 0x6EU,
    0x48U, 0x89U, 0x6FU, 0x2EU, 0xA4U, 0xC3U, 0x40U, 0x5EU, 0x50U, 0x22U, 0xCFU, 0xA9U, 0xABU, 0x0CU, 0x15U, 0xE1U,
    0x36U, 0x5FU, 0xF8U, 0xD5U, 0x92U, 0x4EU, 0xA6U, 0x04U, 0x30U, 0x88U, 0x2BU, 0x1EU, 0x16U, 0x67U, 0x45U, 0x93U,
    0x38U, 0x23U, 0x68U, 0x8CU, 0x81U, 0x1AU, 0x25U, 0x61U, 0x13U, 0xC1U, 0xCBU, 0x63U, 0x97U, 0x0EU, 0x37U, 0x41U,
    0x24U, 0x57U, 0xCAU, 0x5BU, 0xB9U, 0xC4U, 0x17U, 0x4DU, 0x52U, 0x8DU, 0xEFU, 0xB3U, 0x20U, 0xECU, 0x2FU, 0x32U,
    0x28U, 0xD1U, 0x11U, 0xD9U, 0xE9U, 0xFBU, 0xDAU, 0x79U, 0xDBU, 0x77U, 0x06U, 0xBBU, 0x84U, 0xCDU, 0xFEU, 0xFCU,
    0x1BU, 0x54U, 0xA1U, 0x1DU, 0x7CU, 0xCCU, 0xE4U, 0xB0U, 0x49U, 0x31U, 0x27U, 0x2DU, 0x53U, 0x69U, 0x02U, 0xF5U,
    0x18U, 0xDFU, 0x44U, 0x4FU, 0x9BU, 0xBCU, 0x0FU, 0x5CU, 0x0BU, 0xDCU, 0xBDU, 0x94U, 0xACU, 0x09U, 0xC7U, 0xA2U,
    0x1CU, 0x82U, 0x9FU, 0xC6U, 0x34U, 0xC2U, 0x46U, 0x05U, 0xCEU, 0x3BU, 0x0DU, 0x3CU, 0x9CU, 0x08U, 0xBEU, 0xB7U,
    0x87U, 0xE5U, 0xEEU, 0x6BU, 0xEBU, 0xF2U, 0xBFU, 0xAFU, 0xC5U, 0x64U, 0x07U, 0x7BU, 0x95U, 0x9AU, 0xAEU, 0xB6U,
    0x12U, 0x59U, 0xA5U, 0x35U, 0x65U, 0xB8U, 0xA3U, 0x9EU, 0xD2U, 0xF7U, 0x62U, 0x5AU, 0x85U, 0x7DU, 0xA8U, 0x3AU,
    0x29U, 0x71U, 0xC8U, 0xF6U, 0xF9U, 0x43U, 0xD7U, 0xD6U, 0x10U, 0x73U, 0x76U, 0x78U, 0x99U, 0x0AU, 0x19U, 0x91U,
    0x14U, 0x3FU, 0xE6U, 0xF0U, 0x86U, 0xB1U, 0xE2U, 0xF1U, 0xFAU, 0x74U, 0xF3U, 0xB4U, 0x6DU, 0x21U, 0xB2U, 0x6AU,
    0xE3U, 0xE7U, 0xB5U, 0xEAU, 0x03U, 0x8FU, 0xD3U, 0xC9U, 0x42U, 0xD4U, 0xE8U, 0x75U, 0x7FU, 0xFFU, 0x7EU, 0xFDU
};

static inline const char *zc_gf256_simd_backend(void) {
    return ZC_GF256_SIMD_BACKEND_NAME;
}

static inline uint8_t zc_gf256_xtime(uint8_t a, uint8_t poly) {
    return (uint8_t)((uint8_t)(a << 1U) ^ ((a & 0x80U) ? poly : 0U));
}

static inline uint8_t zc_gf256_mul_poly(uint8_t a, uint8_t b, uint8_t poly) {
    uint8_t acc = 0U;
    for (uint32_t i = 0U; i < 8U; ++i) {
        acc = (uint8_t)(acc ^ ((b & 1U) ? a : 0U));
        a = zc_gf256_xtime(a, poly);
        b = (uint8_t)(b >> 1U);
    }
    return acc;
}

static inline uint8_t zc_gf256_inv_0x1d(uint8_t a) {
    return ZC_GF256_INV_0X1D[a];
}

/*
 * Build 4-bit low/high nibble lookup tables for multiplication by `coeff`
 * modulo `0x100 | poly`:
 *   lo[n] = gf256_mul(n,       coeff, poly)   for n in 0..15
 *   hi[n] = gf256_mul(n << 4,  coeff, poly)   for n in 0..15
 * By GF(2)-linearity, for every byte x:
 *   gf256_mul(x, coeff, poly) == lo[x & 0x0F] ^ hi[x >> 4].
 */
static inline void zc_gf256_build_nibble_luts(
    uint8_t coeff,
    uint8_t poly,
    uint8_t lo[16],
    uint8_t hi[16]
) {
    uint8_t c0 = coeff;
    uint8_t c1 = zc_gf256_xtime(c0, poly);
    uint8_t c2 = zc_gf256_xtime(c1, poly);
    uint8_t c3 = zc_gf256_xtime(c2, poly);
    uint8_t c4 = zc_gf256_xtime(c3, poly);
    uint8_t c5 = zc_gf256_xtime(c4, poly);
    uint8_t c6 = zc_gf256_xtime(c5, poly);
    uint8_t c7 = zc_gf256_xtime(c6, poly);

    lo[0]  = 0U;
    lo[1]  = c0;
    lo[2]  = c1;
    lo[3]  = (uint8_t)(c1 ^ c0);
    lo[4]  = c2;
    lo[5]  = (uint8_t)(c2 ^ c0);
    lo[6]  = (uint8_t)(c2 ^ c1);
    lo[7]  = (uint8_t)(lo[6] ^ c0);
    lo[8]  = c3;
    lo[9]  = (uint8_t)(c3 ^ c0);
    lo[10] = (uint8_t)(c3 ^ c1);
    lo[11] = (uint8_t)(lo[10] ^ c0);
    lo[12] = (uint8_t)(c3 ^ c2);
    lo[13] = (uint8_t)(lo[12] ^ c0);
    lo[14] = (uint8_t)(lo[12] ^ c1);
    lo[15] = (uint8_t)(lo[14] ^ c0);

    hi[0]  = 0U;
    hi[1]  = c4;
    hi[2]  = c5;
    hi[3]  = (uint8_t)(c5 ^ c4);
    hi[4]  = c6;
    hi[5]  = (uint8_t)(c6 ^ c4);
    hi[6]  = (uint8_t)(c6 ^ c5);
    hi[7]  = (uint8_t)(hi[6] ^ c4);
    hi[8]  = c7;
    hi[9]  = (uint8_t)(c7 ^ c4);
    hi[10] = (uint8_t)(c7 ^ c5);
    hi[11] = (uint8_t)(hi[10] ^ c4);
    hi[12] = (uint8_t)(c7 ^ c6);
    hi[13] = (uint8_t)(hi[12] ^ c4);
    hi[14] = (uint8_t)(hi[12] ^ c5);
    hi[15] = (uint8_t)(hi[14] ^ c4);
}

/*
 * Vectorized GF(2^8) multiply-accumulate:
 *   dst[i] ^= gf256_mul(src[i], coeff, poly)   for 0 <= i < len.
 * Dispatches to AVX2 (32B/iter), ARM64 NEON (16/32B/iter), or fast 2-lookup
 * scalar nibble-LUT fallback.
 */
static inline void zc_gf256_muladd_buf(
    uint8_t *dst,
    const uint8_t *src,
    size_t len,
    uint8_t coeff,
    uint8_t poly
) {
    if (dst == NULL || src == NULL || len == 0U || coeff == 0U) {
        return;
    }

    size_t i = 0U;
    if (coeff == 1U) {
#if defined(ZC_GF256_SIMD_AVX2)
        for (; i + 32U <= len; i += 32U) {
            __m256i s = _mm256_loadu_si256((const __m256i *)(const void *)(src + i));
            __m256i d = _mm256_loadu_si256((const __m256i *)(const void *)(dst + i));
            _mm256_storeu_si256((__m256i *)(void *)(dst + i), _mm256_xor_si256(d, s));
        }
#elif defined(ZC_GF256_SIMD_NEON)
        for (; i + 32U <= len; i += 32U) {
            uint8x16_t s0 = vld1q_u8(src + i);
            uint8x16_t s1 = vld1q_u8(src + i + 16U);
            uint8x16_t d0 = vld1q_u8(dst + i);
            uint8x16_t d1 = vld1q_u8(dst + i + 16U);
            vst1q_u8(dst + i, veorq_u8(d0, s0));
            vst1q_u8(dst + i + 16U, veorq_u8(d1, s1));
        }
        for (; i + 16U <= len; i += 16U) {
            uint8x16_t s = vld1q_u8(src + i);
            uint8x16_t d = vld1q_u8(dst + i);
            vst1q_u8(dst + i, veorq_u8(d, s));
        }
#endif
        for (; i < len; ++i) {
            dst[i] = (uint8_t)(dst[i] ^ src[i]);
        }
        return;
    }

    uint8_t lo[16];
    uint8_t hi[16];
    zc_gf256_build_nibble_luts(coeff, poly, lo, hi);

#if defined(ZC_GF256_SIMD_AVX2)
    __m128i lo128 = _mm_loadu_si128((const __m128i *)(const void *)lo);
    __m128i hi128 = _mm_loadu_si128((const __m128i *)(const void *)hi);
    __m256i vlo = _mm256_broadcastsi128_si256(lo128);
    __m256i vhi = _mm256_broadcastsi128_si256(hi128);
    __m256i vmask = _mm256_set1_epi8(0x0F);

    for (; i + 32U <= len; i += 32U) {
        __m256i s = _mm256_loadu_si256((const __m256i *)(const void *)(src + i));
        __m256i d = _mm256_loadu_si256((const __m256i *)(const void *)(dst + i));
        __m256i slo = _mm256_and_si256(s, vmask);
        __m256i shi = _mm256_and_si256(_mm256_srli_epi16(s, 4), vmask);
        __m256i prod = _mm256_xor_si256(_mm256_shuffle_epi8(vlo, slo),
                                        _mm256_shuffle_epi8(vhi, shi));
        _mm256_storeu_si256((__m256i *)(void *)(dst + i), _mm256_xor_si256(d, prod));
    }
#elif defined(ZC_GF256_SIMD_NEON)
    uint8x16_t vlo = vld1q_u8(lo);
    uint8x16_t vhi = vld1q_u8(hi);
    uint8x16_t vmask = vdupq_n_u8(0x0FU);

    for (; i + 32U <= len; i += 32U) {
        uint8x16_t s0 = vld1q_u8(src + i);
        uint8x16_t s1 = vld1q_u8(src + i + 16U);
        uint8x16_t d0 = vld1q_u8(dst + i);
        uint8x16_t d1 = vld1q_u8(dst + i + 16U);
        uint8x16_t p0 = veorq_u8(vqtbl1q_u8(vlo, vandq_u8(s0, vmask)),
                                 vqtbl1q_u8(vhi, vshrq_n_u8(s0, 4)));
        uint8x16_t p1 = veorq_u8(vqtbl1q_u8(vlo, vandq_u8(s1, vmask)),
                                 vqtbl1q_u8(vhi, vshrq_n_u8(s1, 4)));
        vst1q_u8(dst + i, veorq_u8(d0, p0));
        vst1q_u8(dst + i + 16U, veorq_u8(d1, p1));
    }
    for (; i + 16U <= len; i += 16U) {
        uint8x16_t s = vld1q_u8(src + i);
        uint8x16_t d = vld1q_u8(dst + i);
        uint8x16_t prod = veorq_u8(vqtbl1q_u8(vlo, vandq_u8(s, vmask)),
                                   vqtbl1q_u8(vhi, vshrq_n_u8(s, 4)));
        vst1q_u8(dst + i, veorq_u8(d, prod));
    }
#endif

    for (; i + 4U <= len; i += 4U) {
        uint8_t s0 = src[i + 0U];
        uint8_t s1 = src[i + 1U];
        uint8_t s2 = src[i + 2U];
        uint8_t s3 = src[i + 3U];
        dst[i + 0U] = (uint8_t)(dst[i + 0U] ^ lo[s0 & 0x0FU] ^ hi[s0 >> 4U]);
        dst[i + 1U] = (uint8_t)(dst[i + 1U] ^ lo[s1 & 0x0FU] ^ hi[s1 >> 4U]);
        dst[i + 2U] = (uint8_t)(dst[i + 2U] ^ lo[s2 & 0x0FU] ^ hi[s2 >> 4U]);
        dst[i + 3U] = (uint8_t)(dst[i + 3U] ^ lo[s3 & 0x0FU] ^ hi[s3 >> 4U]);
    }
    for (; i < len; ++i) {
        uint8_t s = src[i];
        dst[i] = (uint8_t)(dst[i] ^ lo[s & 0x0FU] ^ hi[s >> 4U]);
    }
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_GF256_SIMD_H */
