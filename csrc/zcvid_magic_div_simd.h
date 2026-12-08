/*
 * zcvid_magic_div_simd.h — Brique 11: Formally Verified Granlund–Montgomery
 * Magic-Multiplier SIMD Division & Modulo (ISO C11, Header-Only, Zero-Heap)
 *
 * Machine-checked correspondence: `lean4/ZcvidMagicDivSimd.lean`
 *   - `magic_div_exact`            (Theorem 1: universal u32 sharp GM exactness)
 *   - `magic_mod_exact`            (Theorem 2: zero-underflow exact modulo)
 *   - `magic_div_addshift_exact`   (Theorem 3: 33-bit overflow-free add-shift)
 *   - `magic_div_neon_vhadd_exact` (ARM NEON `vhaddq_u32` equivalence)
 *   - `magic_div_exists_all_u32`   (Theorem 4: constructive existence for all u32 d >= 1)
 *   - `magicInit_sound`            (exact mirror of `zc_magic_u32_init`)
 *   - `ceil_div_eq_pred_div_succ`  (overflow-free `uint64_t` init up to B = 2^64)
 *   - `simd_multi_divisor_divmod_exact` (heterogeneous multi-divisor SIMD rANS/buckets)
 *
 * SIMD Backends:
 *   - Native ARM NEON (`vmull_u32` + `vuzp2q_u32` + `vhaddq_u32` + `vmlsq_u32`)
 *   - Native x86 AVX2 (`_mm256_mul_epu32` + `_mm256_blend_epi32` + `_mm256_mullo_epi32`)
 *   - Portable ISO C11 scalar fallback (`-DZC_RT_FORCE_SCALAR_SIMD` or other targets)
 *
 * Guardrails:
 *   - Pure ISO C11 (`-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG`)
 *   - Zero heap allocations (`malloc`/`calloc`/`realloc`/`free` never called)
 *   - Strict-aliasing & UBSan/ASan clean
 */

#ifndef ZCVID_MAGIC_DIV_SIMD_H
#define ZCVID_MAGIC_DIV_SIMD_H

#ifndef __cplusplus
#  include <stdalign.h>
#  define ZC_MD_ALIGNAS(n) _Alignas(n)
#else
#  define ZC_MD_ALIGNAS(n) alignas(n)
#endif
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if !defined(ZC_RT_FORCE_SCALAR_SIMD) && (defined(__ARM_NEON) || defined(__aarch64__) || defined(_M_ARM64))
#  include <arm_neon.h>
#  define ZC_MD_SIMD_NEON 1
#elif !defined(ZC_RT_FORCE_SCALAR_SIMD) && defined(__AVX2__)
#  include <immintrin.h>
#  define ZC_MD_SIMD_AVX2 1
#else
#  define ZC_MD_SIMD_SCALAR 1
#endif

#ifndef ZC_MD_LITTLE_ENDIAN
#  if (defined(__BYTE_ORDER__) && defined(__ORDER_LITTLE_ENDIAN__) && (__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__)) || \
      defined(_WIN32) || defined(__x86_64__) || defined(__i386__) || defined(__aarch64__) || defined(_M_ARM64)
#    define ZC_MD_LITTLE_ENDIAN 1
#  else
#    define ZC_MD_LITTLE_ENDIAN 0
#  endif
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * 1. Core Certified Magic-Multiplier Struct & Constructive Initializer
 * ========================================================================= */

typedef struct {
    uint32_t d;
    uint32_t mult;
    uint32_t shift;
    uint32_t is_add_shift;
} ZcMagicU32;

typedef struct {
    ZC_MD_ALIGNAS(16) uint32_t v[4];
} ZcU32x4;

typedef struct {
    ZC_MD_ALIGNAS(32) uint32_t v[8];
} ZcU32x8;

/* SoA multi-divisor descriptor for branchless 4-wide heterogeneous SIMD divmod. */
typedef struct {
    ZC_MD_ALIGNAS(16) uint32_t d[4];
    ZC_MD_ALIGNAS(16) uint32_t mult[4];
    ZC_MD_ALIGNAS(16) uint32_t post_shift[4];
    ZC_MD_ALIGNAS(16) uint32_t add_mask[4]; /* 0xFFFFFFFFu if add-shift else 0 */
    ZC_MD_ALIGNAS(16) uint32_t one_mask[4]; /* 0xFFFFFFFFu if d == 1    else 0 */
} ZcMagicMultiU32x4;

/* SoA multi-divisor descriptor for branchless 8-wide heterogeneous SIMD divmod. */
typedef struct {
    ZC_MD_ALIGNAS(32) uint32_t d[8];
    ZC_MD_ALIGNAS(32) uint32_t mult[8];
    ZC_MD_ALIGNAS(32) uint32_t post_shift[8];
    ZC_MD_ALIGNAS(32) uint32_t add_mask[8];
    ZC_MD_ALIGNAS(32) uint32_t one_mask[8];
} ZcMagicMultiU32x8;

/* Portable ISO C11 floor(log2(d)) for d >= 1 (returns 0..31). */
static inline uint32_t zc_md_floor_log2_u32(uint32_t d) {
    uint32_t l = 0u;
    if (d >= 0x10000u) { d >>= 16u; l += 16u; }
    if (d >= 0x100u)   { d >>= 8u;  l += 8u;  }
    if (d >= 0x10u)    { d >>= 4u;  l += 4u;  }
    if (d >= 0x4u)     { d >>= 2u;  l += 2u;  }
    if (d >= 0x2u)     { l += 1u; }
    return l;
}

/*
 * Exact C11 mirror of Lean 4 `ZcvidMagicDivSimd.magicInit`.
 * Precondition: d >= 1 (if d == 0, returns an all-zero sentinel).
 * Overflow-free pure ISO C11 `uint64_t` arithmetic (zero `__uint128_t`),
 * certified by `ceil_div_eq_pred_div_succ`, `ceil_div_err_eq_pred_mod`,
 * `gm_err_le_pow2_iff`, and `magicInit_sound`.
 */
static inline ZcMagicU32 zc_magic_u32_init(uint32_t d) {
    ZcMagicU32 m;
    if (d == 0u) {
        m.d = 0u;
        m.mult = 0u;
        m.shift = 0u;
        m.is_add_shift = 0u;
        return m;
    }
    if (d == 1u) {
        m.d = 1u;
        m.mult = 0u;
        m.shift = 0u;
        m.is_add_shift = 0u;
        return m;
    }

    uint32_t l = zc_md_floor_log2_u32(d); /* 1 <= l <= 31 */
    if ((d & (d - 1u)) == 0u) {
        /* Exact power of two: d = 2^l, l >= 1 -> M = 2^31, s = l - 1 */
        m.d = d;
        m.mult = 0x80000000u;
        m.shift = l - 1u;
        m.is_add_shift = 0u;
        return m;
    }

    /* Non-power-of-two: try minimal shift s_lo = l (32-bit mul-shift). */
    uint64_t b_lo = 1ULL << (32u + l); /* 33 <= 32 + l <= 63 */
    uint64_t b_lo_m1 = b_lo - 1ULL;
    uint64_t M_lo = (b_lo_m1 / (uint64_t)d) + 1ULL;
    uint64_t e_lo = (uint64_t)(d - 1u) - (b_lo_m1 % (uint64_t)d);

    /* Exact GM sharp bound check: e_lo * (2^32 - 1) < 2^(32 + l). */
    if (e_lo * 0xFFFFFFFFULL < b_lo) {
        m.d = d;
        m.mult = (uint32_t)M_lo;
        m.shift = l;
        m.is_add_shift = 0u;
        return m;
    }

    /* Fallback to constructive ceilLog2(d) = l + 1 (33-bit add-shift). */
    uint32_t s = l + 1u; /* 2 <= s <= 32 */
    uint64_t b_hi_m1 = (s == 32u) ? UINT64_MAX : ((1ULL << (32u + s)) - 1ULL);
    uint64_t M_hi = (b_hi_m1 / (uint64_t)d) + 1ULL;

    m.d = d;
    m.mult = (uint32_t)(M_hi - (1ULL << 32u));
    m.shift = s;
    m.is_add_shift = 1u;
    return m;
}

static inline const char *zc_magic_simd_backend_name(void) {
#if defined(ZC_MD_SIMD_NEON)
    return "ARM_NEON";
#elif defined(ZC_MD_SIMD_AVX2)
    return "X86_AVX2";
#else
    return "SCALAR_C11";
#endif
}

/* =========================================================================
 * 2. Scalar Certified Exact Division, Modulo & DivMod
 * ========================================================================= */

static inline uint32_t zc_magic_u32_div(uint32_t x, ZcMagicU32 m) {
    if (m.d <= 1u) {
        return x;
    }
    uint32_t q0 = (uint32_t)(((uint64_t)x * (uint64_t)m.mult) >> 32u);
    if (m.is_add_shift != 0u) {
        uint32_t t = q0 + ((x - q0) >> 1u);
        return t >> (m.shift - 1u);
    }
    return q0 >> m.shift;
}

static inline uint32_t zc_magic_u32_mod(uint32_t x, ZcMagicU32 m) {
    if (m.d <= 1u) {
        return 0u;
    }
    uint32_t q = zc_magic_u32_div(x, m);
    return x - q * m.d;
}

static inline uint32_t zc_magic_u32_divmod(uint32_t x, ZcMagicU32 m, uint32_t *out_rem) {
    if (m.d <= 1u) {
        *out_rem = 0u;
        return x;
    }
    uint32_t q = zc_magic_u32_div(x, m);
    *out_rem = x - q * m.d;
    return q;
}

/* =========================================================================
 * 3. Internal SIMD Primitives (NEON / AVX2 / Scalar)
 * ========================================================================= */

#if defined(ZC_MD_SIMD_NEON)

static inline uint32x4_t zc_md_neon_mulhi_u32(uint32x4_t vx, uint32x4_t vmult) {
    uint64x2_t p_lo = vmull_u32(vget_low_u32(vx), vget_low_u32(vmult));
#if defined(__aarch64__) || defined(_M_ARM64)
    uint64x2_t p_hi = vmull_high_u32(vx, vmult);
#else
    uint64x2_t p_hi = vmull_u32(vget_high_u32(vx), vget_high_u32(vmult));
#endif
#if (defined(__aarch64__) || defined(_M_ARM64)) && ZC_MD_LITTLE_ENDIAN
    return vuzp2q_u32(vreinterpretq_u32_u64(p_lo), vreinterpretq_u32_u64(p_hi));
#else
    return vcombine_u32(vshrn_n_u64(p_lo, 32), vshrn_n_u64(p_hi, 32));
#endif
}

static inline uint32x4_t zc_md_neon_div_mulshift_q(uint32x4_t vx, uint32x4_t vmult, int32x4_t vneg_shift) {
    uint32x4_t q0 = zc_md_neon_mulhi_u32(vx, vmult);
    return vshlq_u32(q0, vneg_shift);
}

static inline uint32x4_t zc_md_neon_div_addshift_q(uint32x4_t vx, uint32x4_t vmult, int32x4_t vneg_shift) {
    uint32x4_t q0 = zc_md_neon_mulhi_u32(vx, vmult);
    /* Certified by Lean `magic_div_neon_vhadd_exact`: vhaddq_u32(vx, q0) == q0 + ((vx - q0) >> 1). */
    uint32x4_t t = vhaddq_u32(vx, q0);
    return vshlq_u32(t, vneg_shift);
}

#elif defined(ZC_MD_SIMD_AVX2)

/* Strict-aliasing & alignment-safe loads/stores (zero pointer casts; compiles to vmovdqu). */
static inline __m128i zc_md_avx2_load128(const uint32_t *p) {
    __m128i v;
    memcpy(&v, p, sizeof(v));
    return v;
}

static inline void zc_md_avx2_store128(uint32_t *p, __m128i v) {
    memcpy(p, &v, sizeof(v));
}

static inline __m256i zc_md_avx2_load256(const uint32_t *p) {
    __m256i v;
    memcpy(&v, p, sizeof(v));
    return v;
}

static inline void zc_md_avx2_store256(uint32_t *p, __m256i v) {
    memcpy(p, &v, sizeof(v));
}

static inline __m128i zc_md_avx2_mulhi_u32x4(__m128i vx, __m128i vmult) {
    __m128i p_even = _mm_mul_epu32(vx, vmult);
    __m128i vx_odd = _mm_srli_epi64(vx, 32);
    __m128i vm_odd = _mm_srli_epi64(vmult, 32);
    __m128i p_odd = _mm_mul_epu32(vx_odd, vm_odd);
    __m128i hi_even = _mm_srli_epi64(p_even, 32);
    return _mm_blend_epi32(hi_even, p_odd, 0xA);
}

static inline __m256i zc_md_avx2_mulhi_u32x8(__m256i vx, __m256i vmult) {
    __m256i p_even = _mm256_mul_epu32(vx, vmult);
    __m256i vx_odd = _mm256_srli_epi64(vx, 32);
    __m256i vm_odd = _mm256_srli_epi64(vmult, 32);
    __m256i p_odd = _mm256_mul_epu32(vx_odd, vm_odd);
    __m256i hi_even = _mm256_srli_epi64(p_even, 32);
    return _mm256_blend_epi32(hi_even, p_odd, 0xAA);
}

static inline __m256i zc_md_avx2_div_mulshift_8(__m256i vx, __m256i vmult, __m128i vshift) {
    __m256i q0 = zc_md_avx2_mulhi_u32x8(vx, vmult);
    return _mm256_srl_epi32(q0, vshift);
}

static inline __m256i zc_md_avx2_div_addshift_8(__m256i vx, __m256i vmult, __m128i vshift) {
    __m256i q0 = zc_md_avx2_mulhi_u32x8(vx, vmult);
    __m256i diff = _mm256_sub_epi32(vx, q0);
    __m256i t = _mm256_add_epi32(q0, _mm256_srli_epi32(diff, 1));
    return _mm256_srl_epi32(t, vshift);
}

#endif

/* =========================================================================
 * 4. Portable 4-Wide (`ZcU32x4`) & 8-Wide (`ZcU32x8`) Vector Div / Mod
 * ========================================================================= */

static inline ZcU32x4 zc_magic_u32_div_4(ZcU32x4 x, ZcMagicU32 m) {
    ZcU32x4 out;
    if (m.d <= 1u) {
        return x;
    }
#if defined(ZC_MD_SIMD_NEON)
    uint32x4_t vx = vld1q_u32(x.v);
    uint32x4_t vmult = vdupq_n_u32(m.mult);
    uint32x4_t vq;
    if (m.is_add_shift != 0u) {
        int32x4_t vns = vdupq_n_s32(-(int32_t)(m.shift - 1u));
        vq = zc_md_neon_div_addshift_q(vx, vmult, vns);
    } else {
        int32x4_t vns = vdupq_n_s32(-(int32_t)m.shift);
        vq = zc_md_neon_div_mulshift_q(vx, vmult, vns);
    }
    vst1q_u32(out.v, vq);
#elif defined(ZC_MD_SIMD_AVX2)
    __m128i vx = zc_md_avx2_load128(x.v);
    __m128i vmult = _mm_set1_epi32((int)m.mult);
    __m128i q0 = zc_md_avx2_mulhi_u32x4(vx, vmult);
    __m128i vq;
    if (m.is_add_shift != 0u) {
        __m128i t = _mm_add_epi32(q0, _mm_srli_epi32(_mm_sub_epi32(vx, q0), 1));
        vq = _mm_srl_epi32(t, _mm_cvtsi32_si128((int)(m.shift - 1u)));
    } else {
        vq = _mm_srl_epi32(q0, _mm_cvtsi32_si128((int)m.shift));
    }
    zc_md_avx2_store128(out.v, vq);
#else
    for (size_t i = 0u; i < 4u; ++i) {
        out.v[i] = zc_magic_u32_div(x.v[i], m);
    }
#endif
    return out;
}

static inline ZcU32x4 zc_magic_u32_mod_4(ZcU32x4 x, ZcMagicU32 m) {
    ZcU32x4 out;
    if (m.d <= 1u) {
        memset(&out, 0, sizeof(out));
        return out;
    }
#if defined(ZC_MD_SIMD_NEON)
    uint32x4_t vx = vld1q_u32(x.v);
    uint32x4_t vmult = vdupq_n_u32(m.mult);
    uint32x4_t vd = vdupq_n_u32(m.d);
    uint32x4_t vq;
    if (m.is_add_shift != 0u) {
        int32x4_t vns = vdupq_n_s32(-(int32_t)(m.shift - 1u));
        vq = zc_md_neon_div_addshift_q(vx, vmult, vns);
    } else {
        int32x4_t vns = vdupq_n_s32(-(int32_t)m.shift);
        vq = zc_md_neon_div_mulshift_q(vx, vmult, vns);
    }
    uint32x4_t vr = vmlsq_u32(vx, vq, vd);
    vst1q_u32(out.v, vr);
#elif defined(ZC_MD_SIMD_AVX2)
    __m128i vx = zc_md_avx2_load128(x.v);
    __m128i vmult = _mm_set1_epi32((int)m.mult);
    __m128i vd = _mm_set1_epi32((int)m.d);
    __m128i q0 = zc_md_avx2_mulhi_u32x4(vx, vmult);
    __m128i vq;
    if (m.is_add_shift != 0u) {
        __m128i t = _mm_add_epi32(q0, _mm_srli_epi32(_mm_sub_epi32(vx, q0), 1));
        vq = _mm_srl_epi32(t, _mm_cvtsi32_si128((int)(m.shift - 1u)));
    } else {
        vq = _mm_srl_epi32(q0, _mm_cvtsi32_si128((int)m.shift));
    }
    __m128i vr = _mm_sub_epi32(vx, _mm_mullo_epi32(vq, vd));
    zc_md_avx2_store128(out.v, vr);
#else
    for (size_t i = 0u; i < 4u; ++i) {
        out.v[i] = zc_magic_u32_mod(x.v[i], m);
    }
#endif
    return out;
}

static inline ZcU32x8 zc_magic_u32_div_8(ZcU32x8 x, ZcMagicU32 m) {
    ZcU32x8 out;
    if (m.d <= 1u) {
        return x;
    }
#if defined(ZC_MD_SIMD_NEON)
    uint32x4_t vx0 = vld1q_u32(x.v);
    uint32x4_t vx1 = vld1q_u32(x.v + 4u);
    uint32x4_t vmult = vdupq_n_u32(m.mult);
    uint32x4_t vq0, vq1;
    if (m.is_add_shift != 0u) {
        int32x4_t vns = vdupq_n_s32(-(int32_t)(m.shift - 1u));
        vq0 = zc_md_neon_div_addshift_q(vx0, vmult, vns);
        vq1 = zc_md_neon_div_addshift_q(vx1, vmult, vns);
    } else {
        int32x4_t vns = vdupq_n_s32(-(int32_t)m.shift);
        vq0 = zc_md_neon_div_mulshift_q(vx0, vmult, vns);
        vq1 = zc_md_neon_div_mulshift_q(vx1, vmult, vns);
    }
    vst1q_u32(out.v, vq0);
    vst1q_u32(out.v + 4u, vq1);
#elif defined(ZC_MD_SIMD_AVX2)
    __m256i vx = zc_md_avx2_load256(x.v);
    __m256i vmult = _mm256_set1_epi32((int)m.mult);
    __m256i vq;
    if (m.is_add_shift != 0u) {
        __m128i vs = _mm_cvtsi32_si128((int)(m.shift - 1u));
        vq = zc_md_avx2_div_addshift_8(vx, vmult, vs);
    } else {
        __m128i vs = _mm_cvtsi32_si128((int)m.shift);
        vq = zc_md_avx2_div_mulshift_8(vx, vmult, vs);
    }
    zc_md_avx2_store256(out.v, vq);
#else
    for (size_t i = 0u; i < 8u; ++i) {
        out.v[i] = zc_magic_u32_div(x.v[i], m);
    }
#endif
    return out;
}

static inline ZcU32x8 zc_magic_u32_mod_8(ZcU32x8 x, ZcMagicU32 m) {
    ZcU32x8 out;
    if (m.d <= 1u) {
        memset(&out, 0, sizeof(out));
        return out;
    }
#if defined(ZC_MD_SIMD_NEON)
    uint32x4_t vx0 = vld1q_u32(x.v);
    uint32x4_t vx1 = vld1q_u32(x.v + 4u);
    uint32x4_t vmult = vdupq_n_u32(m.mult);
    uint32x4_t vd = vdupq_n_u32(m.d);
    uint32x4_t vq0, vq1;
    if (m.is_add_shift != 0u) {
        int32x4_t vns = vdupq_n_s32(-(int32_t)(m.shift - 1u));
        vq0 = zc_md_neon_div_addshift_q(vx0, vmult, vns);
        vq1 = zc_md_neon_div_addshift_q(vx1, vmult, vns);
    } else {
        int32x4_t vns = vdupq_n_s32(-(int32_t)m.shift);
        vq0 = zc_md_neon_div_mulshift_q(vx0, vmult, vns);
        vq1 = zc_md_neon_div_mulshift_q(vx1, vmult, vns);
    }
    vst1q_u32(out.v, vmlsq_u32(vx0, vq0, vd));
    vst1q_u32(out.v + 4u, vmlsq_u32(vx1, vq1, vd));
#elif defined(ZC_MD_SIMD_AVX2)
    __m256i vx = zc_md_avx2_load256(x.v);
    __m256i vmult = _mm256_set1_epi32((int)m.mult);
    __m256i vd = _mm256_set1_epi32((int)m.d);
    __m256i vq;
    if (m.is_add_shift != 0u) {
        __m128i vs = _mm_cvtsi32_si128((int)(m.shift - 1u));
        vq = zc_md_avx2_div_addshift_8(vx, vmult, vs);
    } else {
        __m128i vs = _mm_cvtsi32_si128((int)m.shift);
        vq = zc_md_avx2_div_mulshift_8(vx, vmult, vs);
    }
    __m256i vr = _mm256_sub_epi32(vx, _mm256_mullo_epi32(vq, vd));
    zc_md_avx2_store256(out.v, vr);
#else
    for (size_t i = 0u; i < 8u; ++i) {
        out.v[i] = zc_magic_u32_mod(x.v[i], m);
    }
#endif
    return out;
}

/* =========================================================================
 * 5. Vectorized Buffer Division, Modulo & Simultaneous DivMod
 * ========================================================================= */

/* Overflow-free, strict-ISO-C11 overlap predicates (uintptr_t avoids UB on
 * relational comparison of pointers to unrelated objects). */
static inline bool zc_md_overlap_dst_after_src(const uint32_t *src, const uint32_t *dst, size_t n) {
    uintptr_t s = (uintptr_t)src;
    uintptr_t d = (uintptr_t)dst;
    return (d > s) && (((d - s) / sizeof(uint32_t)) < (uintptr_t)n);
}

static inline bool zc_md_overlap_dst_before_src(const uint32_t *src, const uint32_t *dst, size_t n) {
    uintptr_t s = (uintptr_t)src;
    uintptr_t d = (uintptr_t)dst;
    return (d < s) && (((s - d) / sizeof(uint32_t)) < (uintptr_t)n);
}

static inline bool zc_md_ranges_overlap(const uint32_t *a, const uint32_t *b, size_t n) {
    if (n == 0u) {
        return false;
    }
    uintptr_t pa = (uintptr_t)a;
    uintptr_t pb = (uintptr_t)b;
    uintptr_t diff = (pa >= pb) ? (pa - pb) : (pb - pa);
    return (diff / sizeof(uint32_t)) < (uintptr_t)n;
}

static inline void zc_md_reverse_u32(uint32_t *buf, size_t len) {
    size_t lo = 0u;
    size_t hi = len;
    while (lo + 1u < hi) {
        --hi;
        uint32_t tmp = buf[lo];
        buf[lo] = buf[hi];
        buf[hi] = tmp;
        ++lo;
    }
}

static inline void zc_magic_u32_div_buf_backward(
    const uint32_t *src, uint32_t *dst, size_t n, ZcMagicU32 m
) {
    size_t rem = n;
#if defined(ZC_MD_SIMD_NEON)
    if ((m.d & (m.d - 1u)) == 0u) {
        int32x4_t vns = vdupq_n_s32(-(int32_t)(m.shift + 1u));
        while (rem >= 8u) {
            rem -= 8u;
            uint32x4_t vx0 = vld1q_u32(src + rem);
            uint32x4_t vx1 = vld1q_u32(src + rem + 4u);
            vst1q_u32(dst + rem + 4u, vshlq_u32(vx1, vns));
            vst1q_u32(dst + rem, vshlq_u32(vx0, vns));
        }
        while (rem >= 4u) {
            rem -= 4u;
            uint32x4_t vx = vld1q_u32(src + rem);
            vst1q_u32(dst + rem, vshlq_u32(vx, vns));
        }
    } else if (m.is_add_shift != 0u) {
        uint32x4_t vmult = vdupq_n_u32(m.mult);
        int32x4_t vns = vdupq_n_s32(-(int32_t)(m.shift - 1u));
        while (rem >= 8u) {
            rem -= 8u;
            uint32x4_t vx0 = vld1q_u32(src + rem);
            uint32x4_t vx1 = vld1q_u32(src + rem + 4u);
            vst1q_u32(dst + rem + 4u, zc_md_neon_div_addshift_q(vx1, vmult, vns));
            vst1q_u32(dst + rem, zc_md_neon_div_addshift_q(vx0, vmult, vns));
        }
        while (rem >= 4u) {
            rem -= 4u;
            uint32x4_t vx = vld1q_u32(src + rem);
            vst1q_u32(dst + rem, zc_md_neon_div_addshift_q(vx, vmult, vns));
        }
    } else {
        uint32x4_t vmult = vdupq_n_u32(m.mult);
        int32x4_t vns = vdupq_n_s32(-(int32_t)m.shift);
        while (rem >= 8u) {
            rem -= 8u;
            uint32x4_t vx0 = vld1q_u32(src + rem);
            uint32x4_t vx1 = vld1q_u32(src + rem + 4u);
            vst1q_u32(dst + rem + 4u, zc_md_neon_div_mulshift_q(vx1, vmult, vns));
            vst1q_u32(dst + rem, zc_md_neon_div_mulshift_q(vx0, vmult, vns));
        }
        while (rem >= 4u) {
            rem -= 4u;
            uint32x4_t vx = vld1q_u32(src + rem);
            vst1q_u32(dst + rem, zc_md_neon_div_mulshift_q(vx, vmult, vns));
        }
    }
#elif defined(ZC_MD_SIMD_AVX2)
    if ((m.d & (m.d - 1u)) == 0u) {
        __m128i vs = _mm_cvtsi32_si128((int)(m.shift + 1u));
        while (rem >= 8u) {
            rem -= 8u;
            __m256i vx = zc_md_avx2_load256(src + rem);
            zc_md_avx2_store256(dst + rem, _mm256_srl_epi32(vx, vs));
        }
    } else if (m.is_add_shift != 0u) {
        __m256i vmult = _mm256_set1_epi32((int)m.mult);
        __m128i vs = _mm_cvtsi32_si128((int)(m.shift - 1u));
        while (rem >= 8u) {
            rem -= 8u;
            __m256i vx = zc_md_avx2_load256(src + rem);
            zc_md_avx2_store256(dst + rem, zc_md_avx2_div_addshift_8(vx, vmult, vs));
        }
    } else {
        __m256i vmult = _mm256_set1_epi32((int)m.mult);
        __m128i vs = _mm_cvtsi32_si128((int)m.shift);
        while (rem >= 8u) {
            rem -= 8u;
            __m256i vx = zc_md_avx2_load256(src + rem);
            zc_md_avx2_store256(dst + rem, zc_md_avx2_div_mulshift_8(vx, vmult, vs));
        }
    }
#endif
    if (m.is_add_shift != 0u) {
        uint32_t post = m.shift - 1u;
        while (rem > 0u) {
            --rem;
            uint32_t x = src[rem];
            uint32_t q0 = (uint32_t)(((uint64_t)x * (uint64_t)m.mult) >> 32u);
            dst[rem] = (q0 + ((x - q0) >> 1u)) >> post;
        }
    } else {
        while (rem > 0u) {
            --rem;
            uint32_t x = src[rem];
            uint32_t q0 = (uint32_t)(((uint64_t)x * (uint64_t)m.mult) >> 32u);
            dst[rem] = q0 >> m.shift;
        }
    }
}

static inline void zc_magic_u32_mod_buf_backward(
    const uint32_t *src, uint32_t *dst, size_t n, ZcMagicU32 m
) {
    size_t rem = n;
#if defined(ZC_MD_SIMD_NEON)
    if ((m.d & (m.d - 1u)) == 0u) {
        uint32x4_t vmask = vdupq_n_u32(m.d - 1u);
        while (rem >= 8u) {
            rem -= 8u;
            uint32x4_t vx0 = vld1q_u32(src + rem);
            uint32x4_t vx1 = vld1q_u32(src + rem + 4u);
            vst1q_u32(dst + rem + 4u, vandq_u32(vx1, vmask));
            vst1q_u32(dst + rem, vandq_u32(vx0, vmask));
        }
        while (rem >= 4u) {
            rem -= 4u;
            uint32x4_t vx = vld1q_u32(src + rem);
            vst1q_u32(dst + rem, vandq_u32(vx, vmask));
        }
    } else if (m.is_add_shift != 0u) {
        uint32x4_t vmult = vdupq_n_u32(m.mult);
        int32x4_t vns = vdupq_n_s32(-(int32_t)(m.shift - 1u));
        uint32x4_t vd = vdupq_n_u32(m.d);
        while (rem >= 8u) {
            rem -= 8u;
            uint32x4_t vx0 = vld1q_u32(src + rem);
            uint32x4_t vx1 = vld1q_u32(src + rem + 4u);
            uint32x4_t vq0 = zc_md_neon_div_addshift_q(vx0, vmult, vns);
            uint32x4_t vq1 = zc_md_neon_div_addshift_q(vx1, vmult, vns);
            vst1q_u32(dst + rem + 4u, vmlsq_u32(vx1, vq1, vd));
            vst1q_u32(dst + rem, vmlsq_u32(vx0, vq0, vd));
        }
        while (rem >= 4u) {
            rem -= 4u;
            uint32x4_t vx = vld1q_u32(src + rem);
            uint32x4_t vq = zc_md_neon_div_addshift_q(vx, vmult, vns);
            vst1q_u32(dst + rem, vmlsq_u32(vx, vq, vd));
        }
    } else {
        uint32x4_t vmult = vdupq_n_u32(m.mult);
        int32x4_t vns = vdupq_n_s32(-(int32_t)m.shift);
        uint32x4_t vd = vdupq_n_u32(m.d);
        while (rem >= 8u) {
            rem -= 8u;
            uint32x4_t vx0 = vld1q_u32(src + rem);
            uint32x4_t vx1 = vld1q_u32(src + rem + 4u);
            uint32x4_t vq0 = zc_md_neon_div_mulshift_q(vx0, vmult, vns);
            uint32x4_t vq1 = zc_md_neon_div_mulshift_q(vx1, vmult, vns);
            vst1q_u32(dst + rem + 4u, vmlsq_u32(vx1, vq1, vd));
            vst1q_u32(dst + rem, vmlsq_u32(vx0, vq0, vd));
        }
        while (rem >= 4u) {
            rem -= 4u;
            uint32x4_t vx = vld1q_u32(src + rem);
            uint32x4_t vq = zc_md_neon_div_mulshift_q(vx, vmult, vns);
            vst1q_u32(dst + rem, vmlsq_u32(vx, vq, vd));
        }
    }
#elif defined(ZC_MD_SIMD_AVX2)
    if ((m.d & (m.d - 1u)) == 0u) {
        __m256i vmask = _mm256_set1_epi32((int)(m.d - 1u));
        while (rem >= 8u) {
            rem -= 8u;
            __m256i vx = zc_md_avx2_load256(src + rem);
            zc_md_avx2_store256(dst + rem, _mm256_and_si256(vx, vmask));
        }
    } else if (m.is_add_shift != 0u) {
        __m256i vmult = _mm256_set1_epi32((int)m.mult);
        __m128i vs = _mm_cvtsi32_si128((int)(m.shift - 1u));
        __m256i vd = _mm256_set1_epi32((int)m.d);
        while (rem >= 8u) {
            rem -= 8u;
            __m256i vx = zc_md_avx2_load256(src + rem);
            __m256i vq = zc_md_avx2_div_addshift_8(vx, vmult, vs);
            zc_md_avx2_store256(dst + rem, _mm256_sub_epi32(vx, _mm256_mullo_epi32(vq, vd)));
        }
    } else {
        __m256i vmult = _mm256_set1_epi32((int)m.mult);
        __m128i vs = _mm_cvtsi32_si128((int)m.shift);
        __m256i vd = _mm256_set1_epi32((int)m.d);
        while (rem >= 8u) {
            rem -= 8u;
            __m256i vx = zc_md_avx2_load256(src + rem);
            __m256i vq = zc_md_avx2_div_mulshift_8(vx, vmult, vs);
            zc_md_avx2_store256(dst + rem, _mm256_sub_epi32(vx, _mm256_mullo_epi32(vq, vd)));
        }
    }
#endif
    if (m.is_add_shift != 0u) {
        uint32_t post = m.shift - 1u;
        while (rem > 0u) {
            --rem;
            uint32_t x = src[rem];
            uint32_t q0 = (uint32_t)(((uint64_t)x * (uint64_t)m.mult) >> 32u);
            uint32_t q = (q0 + ((x - q0) >> 1u)) >> post;
            dst[rem] = x - q * m.d;
        }
    } else {
        while (rem > 0u) {
            --rem;
            uint32_t x = src[rem];
            uint32_t q0 = (uint32_t)(((uint64_t)x * (uint64_t)m.mult) >> 32u);
            uint32_t q = q0 >> m.shift;
            dst[rem] = x - q * m.d;
        }
    }
}

static inline void zc_magic_u32_divmod_buf_backward(
    const uint32_t *src, uint32_t *dst_q, uint32_t *dst_r, size_t n, ZcMagicU32 m
) {
    size_t rem = n;
#if defined(ZC_MD_SIMD_NEON)
    if ((m.d & (m.d - 1u)) == 0u) {
        int32x4_t vns = vdupq_n_s32(-(int32_t)(m.shift + 1u));
        uint32x4_t vmask = vdupq_n_u32(m.d - 1u);
        while (rem >= 8u) {
            rem -= 8u;
            uint32x4_t vx0 = vld1q_u32(src + rem);
            uint32x4_t vx1 = vld1q_u32(src + rem + 4u);
            vst1q_u32(dst_q + rem + 4u, vshlq_u32(vx1, vns));
            vst1q_u32(dst_q + rem, vshlq_u32(vx0, vns));
            vst1q_u32(dst_r + rem + 4u, vandq_u32(vx1, vmask));
            vst1q_u32(dst_r + rem, vandq_u32(vx0, vmask));
        }
        while (rem >= 4u) {
            rem -= 4u;
            uint32x4_t vx = vld1q_u32(src + rem);
            vst1q_u32(dst_q + rem, vshlq_u32(vx, vns));
            vst1q_u32(dst_r + rem, vandq_u32(vx, vmask));
        }
    } else if (m.is_add_shift != 0u) {
        uint32x4_t vmult = vdupq_n_u32(m.mult);
        int32x4_t vns = vdupq_n_s32(-(int32_t)(m.shift - 1u));
        uint32x4_t vd = vdupq_n_u32(m.d);
        while (rem >= 8u) {
            rem -= 8u;
            uint32x4_t vx0 = vld1q_u32(src + rem);
            uint32x4_t vx1 = vld1q_u32(src + rem + 4u);
            uint32x4_t vq0 = zc_md_neon_div_addshift_q(vx0, vmult, vns);
            uint32x4_t vq1 = zc_md_neon_div_addshift_q(vx1, vmult, vns);
            vst1q_u32(dst_q + rem + 4u, vq1);
            vst1q_u32(dst_q + rem, vq0);
            vst1q_u32(dst_r + rem + 4u, vmlsq_u32(vx1, vq1, vd));
            vst1q_u32(dst_r + rem, vmlsq_u32(vx0, vq0, vd));
        }
        while (rem >= 4u) {
            rem -= 4u;
            uint32x4_t vx = vld1q_u32(src + rem);
            uint32x4_t vq = zc_md_neon_div_addshift_q(vx, vmult, vns);
            vst1q_u32(dst_q + rem, vq);
            vst1q_u32(dst_r + rem, vmlsq_u32(vx, vq, vd));
        }
    } else {
        uint32x4_t vmult = vdupq_n_u32(m.mult);
        int32x4_t vns = vdupq_n_s32(-(int32_t)m.shift);
        uint32x4_t vd = vdupq_n_u32(m.d);
        while (rem >= 8u) {
            rem -= 8u;
            uint32x4_t vx0 = vld1q_u32(src + rem);
            uint32x4_t vx1 = vld1q_u32(src + rem + 4u);
            uint32x4_t vq0 = zc_md_neon_div_mulshift_q(vx0, vmult, vns);
            uint32x4_t vq1 = zc_md_neon_div_mulshift_q(vx1, vmult, vns);
            vst1q_u32(dst_q + rem + 4u, vq1);
            vst1q_u32(dst_q + rem, vq0);
            vst1q_u32(dst_r + rem + 4u, vmlsq_u32(vx1, vq1, vd));
            vst1q_u32(dst_r + rem, vmlsq_u32(vx0, vq0, vd));
        }
        while (rem >= 4u) {
            rem -= 4u;
            uint32x4_t vx = vld1q_u32(src + rem);
            uint32x4_t vq = zc_md_neon_div_mulshift_q(vx, vmult, vns);
            vst1q_u32(dst_q + rem, vq);
            vst1q_u32(dst_r + rem, vmlsq_u32(vx, vq, vd));
        }
    }
#elif defined(ZC_MD_SIMD_AVX2)
    if ((m.d & (m.d - 1u)) == 0u) {
        __m128i vs = _mm_cvtsi32_si128((int)(m.shift + 1u));
        __m256i vmask = _mm256_set1_epi32((int)(m.d - 1u));
        while (rem >= 8u) {
            rem -= 8u;
            __m256i vx = zc_md_avx2_load256(src + rem);
            zc_md_avx2_store256(dst_q + rem, _mm256_srl_epi32(vx, vs));
            zc_md_avx2_store256(dst_r + rem, _mm256_and_si256(vx, vmask));
        }
    } else if (m.is_add_shift != 0u) {
        __m256i vmult = _mm256_set1_epi32((int)m.mult);
        __m128i vs = _mm_cvtsi32_si128((int)(m.shift - 1u));
        __m256i vd = _mm256_set1_epi32((int)m.d);
        while (rem >= 8u) {
            rem -= 8u;
            __m256i vx = zc_md_avx2_load256(src + rem);
            __m256i vq = zc_md_avx2_div_addshift_8(vx, vmult, vs);
            zc_md_avx2_store256(dst_q + rem, vq);
            zc_md_avx2_store256(dst_r + rem, _mm256_sub_epi32(vx, _mm256_mullo_epi32(vq, vd)));
        }
    } else {
        __m256i vmult = _mm256_set1_epi32((int)m.mult);
        __m128i vs = _mm_cvtsi32_si128((int)m.shift);
        __m256i vd = _mm256_set1_epi32((int)m.d);
        while (rem >= 8u) {
            rem -= 8u;
            __m256i vx = zc_md_avx2_load256(src + rem);
            __m256i vq = zc_md_avx2_div_mulshift_8(vx, vmult, vs);
            zc_md_avx2_store256(dst_q + rem, vq);
            zc_md_avx2_store256(dst_r + rem, _mm256_sub_epi32(vx, _mm256_mullo_epi32(vq, vd)));
        }
    }
#endif
    if (m.is_add_shift != 0u) {
        uint32_t post = m.shift - 1u;
        while (rem > 0u) {
            --rem;
            uint32_t x = src[rem];
            uint32_t q0 = (uint32_t)(((uint64_t)x * (uint64_t)m.mult) >> 32u);
            uint32_t q = (q0 + ((x - q0) >> 1u)) >> post;
            dst_q[rem] = q;
            dst_r[rem] = x - q * m.d;
        }
    } else {
        while (rem > 0u) {
            --rem;
            uint32_t x = src[rem];
            uint32_t q0 = (uint32_t)(((uint64_t)x * (uint64_t)m.mult) >> 32u);
            uint32_t q = q0 >> m.shift;
            dst_q[rem] = q;
            dst_r[rem] = x - q * m.d;
        }
    }
}

/* Safe for disjoint, in-place (dst == src), and arbitrary shifted overlaps. */
static inline void zc_magic_u32_div_buf(const uint32_t *src, uint32_t *dst, size_t n, ZcMagicU32 m) {
    if (n == 0u) {
        return;
    }
    if (m.d <= 1u) {
        if (dst != src) {
            memmove(dst, src, n * sizeof(uint32_t));
        }
        return;
    }
    if (zc_md_overlap_dst_after_src(src, dst, n)) {
        zc_magic_u32_div_buf_backward(src, dst, n, m);
        return;
    }

    size_t i = 0u;
    const size_t n8 = n & ~(size_t)7u;
#if defined(ZC_MD_SIMD_NEON)
    const size_t n4 = n & ~(size_t)3u;
    if ((m.d & (m.d - 1u)) == 0u) {
        /* Fast exact power-of-two SIMD right shift (m.shift == log2(d) - 1, so total shift = m.shift + 1). */
        int32x4_t vns = vdupq_n_s32(-(int32_t)(m.shift + 1u));
        for (; i < n8; i += 8u) {
            uint32x4_t vx0 = vld1q_u32(src + i);
            uint32x4_t vx1 = vld1q_u32(src + i + 4u);
            vst1q_u32(dst + i, vshlq_u32(vx0, vns));
            vst1q_u32(dst + i + 4u, vshlq_u32(vx1, vns));
        }
        for (; i < n4; i += 4u) {
            uint32x4_t vx = vld1q_u32(src + i);
            vst1q_u32(dst + i, vshlq_u32(vx, vns));
        }
    } else if (m.is_add_shift != 0u) {
        uint32x4_t vmult = vdupq_n_u32(m.mult);
        int32x4_t vns = vdupq_n_s32(-(int32_t)(m.shift - 1u));
        for (; i < n8; i += 8u) {
            uint32x4_t vx0 = vld1q_u32(src + i);
            uint32x4_t vx1 = vld1q_u32(src + i + 4u);
            vst1q_u32(dst + i, zc_md_neon_div_addshift_q(vx0, vmult, vns));
            vst1q_u32(dst + i + 4u, zc_md_neon_div_addshift_q(vx1, vmult, vns));
        }
        for (; i < n4; i += 4u) {
            uint32x4_t vx = vld1q_u32(src + i);
            vst1q_u32(dst + i, zc_md_neon_div_addshift_q(vx, vmult, vns));
        }
    } else {
        uint32x4_t vmult = vdupq_n_u32(m.mult);
        int32x4_t vns = vdupq_n_s32(-(int32_t)m.shift);
        for (; i < n8; i += 8u) {
            uint32x4_t vx0 = vld1q_u32(src + i);
            uint32x4_t vx1 = vld1q_u32(src + i + 4u);
            vst1q_u32(dst + i, zc_md_neon_div_mulshift_q(vx0, vmult, vns));
            vst1q_u32(dst + i + 4u, zc_md_neon_div_mulshift_q(vx1, vmult, vns));
        }
        for (; i < n4; i += 4u) {
            uint32x4_t vx = vld1q_u32(src + i);
            vst1q_u32(dst + i, zc_md_neon_div_mulshift_q(vx, vmult, vns));
        }
    }
#elif defined(ZC_MD_SIMD_AVX2)
    if ((m.d & (m.d - 1u)) == 0u) {
        __m128i vs = _mm_cvtsi32_si128((int)(m.shift + 1u));
        for (; i < n8; i += 8u) {
            __m256i vx = zc_md_avx2_load256(src + i);
            zc_md_avx2_store256(dst + i, _mm256_srl_epi32(vx, vs));
        }
    } else if (m.is_add_shift != 0u) {
        __m256i vmult = _mm256_set1_epi32((int)m.mult);
        __m128i vs = _mm_cvtsi32_si128((int)(m.shift - 1u));
        for (; i < n8; i += 8u) {
            __m256i vx = zc_md_avx2_load256(src + i);
            zc_md_avx2_store256(dst + i, zc_md_avx2_div_addshift_8(vx, vmult, vs));
        }
    } else {
        __m256i vmult = _mm256_set1_epi32((int)m.mult);
        __m128i vs = _mm_cvtsi32_si128((int)m.shift);
        for (; i < n8; i += 8u) {
            __m256i vx = zc_md_avx2_load256(src + i);
            zc_md_avx2_store256(dst + i, zc_md_avx2_div_mulshift_8(vx, vmult, vs));
        }
    }
#else
    (void)n8;
#endif
    if (i >= n) {
        return;
    }
    if (m.is_add_shift != 0u) {
        uint32_t post = m.shift - 1u;
        for (; i < n; ++i) {
            uint32_t x = src[i];
            uint32_t q0 = (uint32_t)(((uint64_t)x * (uint64_t)m.mult) >> 32u);
            dst[i] = (q0 + ((x - q0) >> 1u)) >> post;
        }
    } else {
        for (; i < n; ++i) {
            uint32_t x = src[i];
            uint32_t q0 = (uint32_t)(((uint64_t)x * (uint64_t)m.mult) >> 32u);
            dst[i] = q0 >> m.shift;
        }
    }
}

/* Safe for disjoint, in-place (dst == src), and arbitrary shifted overlaps. */
static inline void zc_magic_u32_mod_buf(const uint32_t *src, uint32_t *dst, size_t n, ZcMagicU32 m) {
    if (n == 0u) {
        return;
    }
    if (m.d <= 1u) {
        memset(dst, 0, n * sizeof(uint32_t));
        return;
    }
    if (zc_md_overlap_dst_after_src(src, dst, n)) {
        zc_magic_u32_mod_buf_backward(src, dst, n, m);
        return;
    }

    size_t i = 0u;
    const size_t n8 = n & ~(size_t)7u;
#if defined(ZC_MD_SIMD_NEON)
    const size_t n4 = n & ~(size_t)3u;
    if ((m.d & (m.d - 1u)) == 0u) {
        uint32x4_t vmask = vdupq_n_u32(m.d - 1u);
        for (; i < n8; i += 8u) {
            uint32x4_t vx0 = vld1q_u32(src + i);
            uint32x4_t vx1 = vld1q_u32(src + i + 4u);
            vst1q_u32(dst + i, vandq_u32(vx0, vmask));
            vst1q_u32(dst + i + 4u, vandq_u32(vx1, vmask));
        }
        for (; i < n4; i += 4u) {
            uint32x4_t vx = vld1q_u32(src + i);
            vst1q_u32(dst + i, vandq_u32(vx, vmask));
        }
    } else if (m.is_add_shift != 0u) {
        uint32x4_t vmult = vdupq_n_u32(m.mult);
        int32x4_t vns = vdupq_n_s32(-(int32_t)(m.shift - 1u));
        uint32x4_t vd = vdupq_n_u32(m.d);
        for (; i < n8; i += 8u) {
            uint32x4_t vx0 = vld1q_u32(src + i);
            uint32x4_t vx1 = vld1q_u32(src + i + 4u);
            uint32x4_t vq0 = zc_md_neon_div_addshift_q(vx0, vmult, vns);
            uint32x4_t vq1 = zc_md_neon_div_addshift_q(vx1, vmult, vns);
            vst1q_u32(dst + i, vmlsq_u32(vx0, vq0, vd));
            vst1q_u32(dst + i + 4u, vmlsq_u32(vx1, vq1, vd));
        }
        for (; i < n4; i += 4u) {
            uint32x4_t vx = vld1q_u32(src + i);
            uint32x4_t vq = zc_md_neon_div_addshift_q(vx, vmult, vns);
            vst1q_u32(dst + i, vmlsq_u32(vx, vq, vd));
        }
    } else {
        uint32x4_t vmult = vdupq_n_u32(m.mult);
        int32x4_t vns = vdupq_n_s32(-(int32_t)m.shift);
        uint32x4_t vd = vdupq_n_u32(m.d);
        for (; i < n8; i += 8u) {
            uint32x4_t vx0 = vld1q_u32(src + i);
            uint32x4_t vx1 = vld1q_u32(src + i + 4u);
            uint32x4_t vq0 = zc_md_neon_div_mulshift_q(vx0, vmult, vns);
            uint32x4_t vq1 = zc_md_neon_div_mulshift_q(vx1, vmult, vns);
            vst1q_u32(dst + i, vmlsq_u32(vx0, vq0, vd));
            vst1q_u32(dst + i + 4u, vmlsq_u32(vx1, vq1, vd));
        }
        for (; i < n4; i += 4u) {
            uint32x4_t vx = vld1q_u32(src + i);
            uint32x4_t vq = zc_md_neon_div_mulshift_q(vx, vmult, vns);
            vst1q_u32(dst + i, vmlsq_u32(vx, vq, vd));
        }
    }
#elif defined(ZC_MD_SIMD_AVX2)
    if ((m.d & (m.d - 1u)) == 0u) {
        __m256i vmask = _mm256_set1_epi32((int)(m.d - 1u));
        for (; i < n8; i += 8u) {
            __m256i vx = zc_md_avx2_load256(src + i);
            zc_md_avx2_store256(dst + i, _mm256_and_si256(vx, vmask));
        }
    } else if (m.is_add_shift != 0u) {
        __m256i vmult = _mm256_set1_epi32((int)m.mult);
        __m128i vs = _mm_cvtsi32_si128((int)(m.shift - 1u));
        __m256i vd = _mm256_set1_epi32((int)m.d);
        for (; i < n8; i += 8u) {
            __m256i vx = zc_md_avx2_load256(src + i);
            __m256i vq = zc_md_avx2_div_addshift_8(vx, vmult, vs);
            zc_md_avx2_store256(dst + i, _mm256_sub_epi32(vx, _mm256_mullo_epi32(vq, vd)));
        }
    } else {
        __m256i vmult = _mm256_set1_epi32((int)m.mult);
        __m128i vs = _mm_cvtsi32_si128((int)m.shift);
        __m256i vd = _mm256_set1_epi32((int)m.d);
        for (; i < n8; i += 8u) {
            __m256i vx = zc_md_avx2_load256(src + i);
            __m256i vq = zc_md_avx2_div_mulshift_8(vx, vmult, vs);
            zc_md_avx2_store256(dst + i, _mm256_sub_epi32(vx, _mm256_mullo_epi32(vq, vd)));
        }
    }
#else
    (void)n8;
#endif
    if (i >= n) {
        return;
    }
    if (m.is_add_shift != 0u) {
        uint32_t post = m.shift - 1u;
        for (; i < n; ++i) {
            uint32_t x = src[i];
            uint32_t q0 = (uint32_t)(((uint64_t)x * (uint64_t)m.mult) >> 32u);
            uint32_t q = (q0 + ((x - q0) >> 1u)) >> post;
            dst[i] = x - q * m.d;
        }
    } else {
        for (; i < n; ++i) {
            uint32_t x = src[i];
            uint32_t q0 = (uint32_t)(((uint64_t)x * (uint64_t)m.mult) >> 32u);
            uint32_t q = q0 >> m.shift;
            dst[i] = x - q * m.d;
        }
    }
}

/*
 * Simultaneous SIMD divmod (optimal for rANS decode steps & 2D/bucket indexing).
 *
 * Aliasing & overlap contract:
 *   - If dst_q and dst_r overlap (including dst_q == dst_r), returns immediately
 *     as a safe no-op without mutating either buffer.
 *   - Disjoint, in-place (src == dst_q or src == dst_r), and arbitrary shifted
 *     overlaps between src and dst_q/dst_r are handled safely without corrupting
 *     unread inputs (forward SIMD when neither dst overlaps above src; backward
 *     SIMD when neither dst overlaps below src; O(n) zero-heap 3-reversal
 *     straddle solver when dst_q and dst_r straddle src from opposite sides).
 */
static inline void zc_magic_u32_divmod_buf(
    const uint32_t *src, uint32_t *dst_q, uint32_t *dst_r, size_t n, ZcMagicU32 m
) {
    if (n == 0u) {
        return;
    }
    if (zc_md_ranges_overlap(dst_q, dst_r, n)) {
        return;
    }
    if (m.d <= 1u) {
        if (dst_q != src) {
            memmove(dst_q, src, n * sizeof(uint32_t));
        }
        memset(dst_r, 0, n * sizeof(uint32_t));
        return;
    }

    const bool q_fwd_unsafe = zc_md_overlap_dst_after_src(src, dst_q, n);
    const bool r_fwd_unsafe = zc_md_overlap_dst_after_src(src, dst_r, n);
    if (q_fwd_unsafe || r_fwd_unsafe) {
        const bool q_bwd_unsafe = zc_md_overlap_dst_before_src(src, dst_q, n);
        const bool r_bwd_unsafe = zc_md_overlap_dst_before_src(src, dst_r, n);
        if (!q_bwd_unsafe && !r_bwd_unsafe) {
            zc_magic_u32_divmod_buf_backward(src, dst_q, dst_r, n, m);
            return;
        }
        /* Two-sided straddle: dst_lo < src < dst_lo + n <= dst_hi < src + n.
         * Zero-heap O(n) solver: strictly in-bounds of src[0..n), dst_lo[0..n), dst_hi[0..n),
         * and never mutates any gap element of src outside dst_lo U dst_hi. */
        const bool q_is_lo = ((uintptr_t)dst_q < (uintptr_t)dst_r);
        uint32_t *dst_lo = q_is_lo ? dst_q : dst_r;
        uint32_t *dst_hi = q_is_lo ? dst_r : dst_q;
        const size_t d_lo = (size_t)((uintptr_t)src - (uintptr_t)dst_lo) / sizeof(uint32_t);
        const size_t d_hi = (size_t)((uintptr_t)dst_hi - (uintptr_t)src) / sizeof(uint32_t);
        const size_t m_lo = n - d_lo;
        const size_t m_hi = n - d_hi;

        /* 1. Save src[0 .. m_lo - 1] into disjoint dst_hi[m_hi .. m_hi + m_lo - 1]. */
        memcpy(dst_hi + m_hi, src, m_lo * sizeof(uint32_t));

        /* 2. Compute dst_lo forward (leaves src[m_lo .. d_hi - 1] and dst_hi[0 .. n - 1] intact). */
        if (q_is_lo) {
            zc_magic_u32_div_buf(src, dst_lo, n, m);
        } else {
            zc_magic_u32_mod_buf(src, dst_lo, n, m);
        }

        /* 3a. Rotate dst_hi[0 .. m_hi + m_lo - 1] right by m_lo so:
         *       dst_hi[0 .. m_lo - 1]             == orig_src[0 .. m_lo - 1]
         *       dst_hi[m_lo .. m_lo + m_hi - 1]   == orig_src[d_hi .. n - 1] */
        zc_md_reverse_u32(dst_hi, m_hi);
        zc_md_reverse_u32(dst_hi + m_hi, m_lo);
        zc_md_reverse_u32(dst_hi, m_hi + m_lo);

        /* 3b. Fill dst_hi[d_hi .. n - 1] from dst_hi[m_lo .. m_lo + m_hi - 1] (d_hi >= m_lo). */
        /* 3c. Fill dst_hi[0 .. m_lo - 1] in-place. */
        /* 3d. Fill dst_hi[m_lo .. d_hi - 1] from untouched gap src[m_lo .. d_hi - 1]. */
        if (q_is_lo) {
            zc_magic_u32_mod_buf(dst_hi + m_lo, dst_hi + d_hi, m_hi, m);
            zc_magic_u32_mod_buf(dst_hi, dst_hi, m_lo, m);
            if (d_hi > m_lo) {
                zc_magic_u32_mod_buf(src + m_lo, dst_hi + m_lo, d_hi - m_lo, m);
            }
        } else {
            zc_magic_u32_div_buf(dst_hi + m_lo, dst_hi + d_hi, m_hi, m);
            zc_magic_u32_div_buf(dst_hi, dst_hi, m_lo, m);
            if (d_hi > m_lo) {
                zc_magic_u32_div_buf(src + m_lo, dst_hi + m_lo, d_hi - m_lo, m);
            }
        }
        return;
    }

    size_t i = 0u;
    const size_t n8 = n & ~(size_t)7u;
#if defined(ZC_MD_SIMD_NEON)
    const size_t n4 = n & ~(size_t)3u;
    if ((m.d & (m.d - 1u)) == 0u) {
        int32x4_t vns = vdupq_n_s32(-(int32_t)(m.shift + 1u));
        uint32x4_t vmask = vdupq_n_u32(m.d - 1u);
        for (; i < n8; i += 8u) {
            uint32x4_t vx0 = vld1q_u32(src + i);
            uint32x4_t vx1 = vld1q_u32(src + i + 4u);
            vst1q_u32(dst_q + i, vshlq_u32(vx0, vns));
            vst1q_u32(dst_q + i + 4u, vshlq_u32(vx1, vns));
            vst1q_u32(dst_r + i, vandq_u32(vx0, vmask));
            vst1q_u32(dst_r + i + 4u, vandq_u32(vx1, vmask));
        }
        for (; i < n4; i += 4u) {
            uint32x4_t vx = vld1q_u32(src + i);
            vst1q_u32(dst_q + i, vshlq_u32(vx, vns));
            vst1q_u32(dst_r + i, vandq_u32(vx, vmask));
        }
    } else if (m.is_add_shift != 0u) {
        uint32x4_t vmult = vdupq_n_u32(m.mult);
        int32x4_t vns = vdupq_n_s32(-(int32_t)(m.shift - 1u));
        uint32x4_t vd = vdupq_n_u32(m.d);
        for (; i < n8; i += 8u) {
            uint32x4_t vx0 = vld1q_u32(src + i);
            uint32x4_t vx1 = vld1q_u32(src + i + 4u);
            uint32x4_t vq0 = zc_md_neon_div_addshift_q(vx0, vmult, vns);
            uint32x4_t vq1 = zc_md_neon_div_addshift_q(vx1, vmult, vns);
            vst1q_u32(dst_q + i, vq0);
            vst1q_u32(dst_q + i + 4u, vq1);
            vst1q_u32(dst_r + i, vmlsq_u32(vx0, vq0, vd));
            vst1q_u32(dst_r + i + 4u, vmlsq_u32(vx1, vq1, vd));
        }
        for (; i < n4; i += 4u) {
            uint32x4_t vx = vld1q_u32(src + i);
            uint32x4_t vq = zc_md_neon_div_addshift_q(vx, vmult, vns);
            vst1q_u32(dst_q + i, vq);
            vst1q_u32(dst_r + i, vmlsq_u32(vx, vq, vd));
        }
    } else {
        uint32x4_t vmult = vdupq_n_u32(m.mult);
        int32x4_t vns = vdupq_n_s32(-(int32_t)m.shift);
        uint32x4_t vd = vdupq_n_u32(m.d);
        for (; i < n8; i += 8u) {
            uint32x4_t vx0 = vld1q_u32(src + i);
            uint32x4_t vx1 = vld1q_u32(src + i + 4u);
            uint32x4_t vq0 = zc_md_neon_div_mulshift_q(vx0, vmult, vns);
            uint32x4_t vq1 = zc_md_neon_div_mulshift_q(vx1, vmult, vns);
            vst1q_u32(dst_q + i, vq0);
            vst1q_u32(dst_q + i + 4u, vq1);
            vst1q_u32(dst_r + i, vmlsq_u32(vx0, vq0, vd));
            vst1q_u32(dst_r + i + 4u, vmlsq_u32(vx1, vq1, vd));
        }
        for (; i < n4; i += 4u) {
            uint32x4_t vx = vld1q_u32(src + i);
            uint32x4_t vq = zc_md_neon_div_mulshift_q(vx, vmult, vns);
            vst1q_u32(dst_q + i, vq);
            vst1q_u32(dst_r + i, vmlsq_u32(vx, vq, vd));
        }
    }
#elif defined(ZC_MD_SIMD_AVX2)
    if ((m.d & (m.d - 1u)) == 0u) {
        __m128i vs = _mm_cvtsi32_si128((int)(m.shift + 1u));
        __m256i vmask = _mm256_set1_epi32((int)(m.d - 1u));
        for (; i < n8; i += 8u) {
            __m256i vx = zc_md_avx2_load256(src + i);
            zc_md_avx2_store256(dst_q + i, _mm256_srl_epi32(vx, vs));
            zc_md_avx2_store256(dst_r + i, _mm256_and_si256(vx, vmask));
        }
    } else if (m.is_add_shift != 0u) {
        __m256i vmult = _mm256_set1_epi32((int)m.mult);
        __m128i vs = _mm_cvtsi32_si128((int)(m.shift - 1u));
        __m256i vd = _mm256_set1_epi32((int)m.d);
        for (; i < n8; i += 8u) {
            __m256i vx = zc_md_avx2_load256(src + i);
            __m256i vq = zc_md_avx2_div_addshift_8(vx, vmult, vs);
            zc_md_avx2_store256(dst_q + i, vq);
            zc_md_avx2_store256(dst_r + i, _mm256_sub_epi32(vx, _mm256_mullo_epi32(vq, vd)));
        }
    } else {
        __m256i vmult = _mm256_set1_epi32((int)m.mult);
        __m128i vs = _mm_cvtsi32_si128((int)m.shift);
        __m256i vd = _mm256_set1_epi32((int)m.d);
        for (; i < n8; i += 8u) {
            __m256i vx = zc_md_avx2_load256(src + i);
            __m256i vq = zc_md_avx2_div_mulshift_8(vx, vmult, vs);
            zc_md_avx2_store256(dst_q + i, vq);
            zc_md_avx2_store256(dst_r + i, _mm256_sub_epi32(vx, _mm256_mullo_epi32(vq, vd)));
        }
    }
#else
    (void)n8;
#endif
    if (i >= n) {
        return;
    }
    if (m.is_add_shift != 0u) {
        uint32_t post = m.shift - 1u;
        for (; i < n; ++i) {
            uint32_t x = src[i];
            uint32_t q0 = (uint32_t)(((uint64_t)x * (uint64_t)m.mult) >> 32u);
            uint32_t q = (q0 + ((x - q0) >> 1u)) >> post;
            dst_q[i] = q;
            dst_r[i] = x - q * m.d;
        }
    } else {
        for (; i < n; ++i) {
            uint32_t x = src[i];
            uint32_t q0 = (uint32_t)(((uint64_t)x * (uint64_t)m.mult) >> 32u);
            uint32_t q = q0 >> m.shift;
            dst_q[i] = q;
            dst_r[i] = x - q * m.d;
        }
    }
}

/* =========================================================================
 * 6. SIMD rANS / Bucket Multi-Divisor Vectorizer (Heterogeneous Per-Lane d[k])
 *    Supports mixing d = 1, regular mul-shift (e.g. 60, 1200), and 33-bit
 *    add-shift (e.g. 7, 1404) branchlessly in a single SIMD instruction stream!
 * ========================================================================= */

static inline ZcMagicMultiU32x4 zc_magic_multi_u32x4_init(const uint32_t d[4]) {
    ZcMagicMultiU32x4 mm;
    for (size_t k = 0u; k < 4u; ++k) {
        ZcMagicU32 s = zc_magic_u32_init(d[k]);
        mm.d[k] = s.d;
        mm.mult[k] = s.mult;
        mm.post_shift[k] = (s.is_add_shift != 0u) ? (s.shift - 1u) : s.shift;
        mm.add_mask[k] = (s.is_add_shift != 0u) ? 0xFFFFFFFFu : 0u;
        mm.one_mask[k] = (s.d <= 1u) ? 0xFFFFFFFFu : 0u;
    }
    return mm;
}

static inline ZcMagicMultiU32x8 zc_magic_multi_u32x8_init(const uint32_t d[8]) {
    ZcMagicMultiU32x8 mm;
    for (size_t k = 0u; k < 8u; ++k) {
        ZcMagicU32 s = zc_magic_u32_init(d[k]);
        mm.d[k] = s.d;
        mm.mult[k] = s.mult;
        mm.post_shift[k] = (s.is_add_shift != 0u) ? (s.shift - 1u) : s.shift;
        mm.add_mask[k] = (s.is_add_shift != 0u) ? 0xFFFFFFFFu : 0u;
        mm.one_mask[k] = (s.d <= 1u) ? 0xFFFFFFFFu : 0u;
    }
    return mm;
}

static inline void zc_magic_multi_u32x4_divmod(
    ZcU32x4 x, const ZcMagicMultiU32x4 *m, ZcU32x4 *out_q, ZcU32x4 *out_r
) {
#if defined(ZC_MD_SIMD_NEON)
    uint32x4_t vx = vld1q_u32(x.v);
    uint32x4_t vd = vld1q_u32(m->d);
    uint32x4_t vmult = vld1q_u32(m->mult);
    int32x4_t vneg_shift = vnegq_s32(vreinterpretq_s32_u32(vld1q_u32(m->post_shift)));
    uint32x4_t vadd_mask = vld1q_u32(m->add_mask);
    uint32x4_t vone_mask = vld1q_u32(m->one_mask);

    uint32x4_t q0 = zc_md_neon_mulhi_u32(vx, vmult);
    uint32x4_t t_add = vhaddq_u32(vx, q0);
    uint32x4_t base = vbslq_u32(vadd_mask, t_add, q0);
    uint32x4_t q_sh = vshlq_u32(base, vneg_shift);
    uint32x4_t vq = vbslq_u32(vone_mask, vx, q_sh);
    uint32x4_t vr = vbicq_u32(vmlsq_u32(vx, vq, vd), vone_mask);
    vst1q_u32(out_q->v, vq);
    vst1q_u32(out_r->v, vr);
#elif defined(ZC_MD_SIMD_AVX2)
    __m128i vx = zc_md_avx2_load128(x.v);
    __m128i vd = zc_md_avx2_load128(m->d);
    __m128i vmult = zc_md_avx2_load128(m->mult);
    __m128i vshift = zc_md_avx2_load128(m->post_shift);
    __m128i vadd_mask = zc_md_avx2_load128(m->add_mask);
    __m128i vone_mask = zc_md_avx2_load128(m->one_mask);

    __m128i q0 = zc_md_avx2_mulhi_u32x4(vx, vmult);
    __m128i t_add = _mm_add_epi32(q0, _mm_srli_epi32(_mm_sub_epi32(vx, q0), 1));
    __m128i base = _mm_blendv_epi8(q0, t_add, vadd_mask);
    __m128i q_sh = _mm_srlv_epi32(base, vshift);
    __m128i vq = _mm_blendv_epi8(q_sh, vx, vone_mask);
    __m128i vr = _mm_andnot_si128(vone_mask, _mm_sub_epi32(vx, _mm_mullo_epi32(vq, vd)));
    zc_md_avx2_store128(out_q->v, vq);
    zc_md_avx2_store128(out_r->v, vr);
#else
    for (size_t k = 0u; k < 4u; ++k) {
        uint32_t xv = x.v[k];
        uint32_t q0 = (uint32_t)(((uint64_t)xv * (uint64_t)m->mult[k]) >> 32u);
        uint32_t t_add = q0 + ((xv - q0) >> 1u);
        uint32_t base = (m->add_mask[k] != 0u) ? t_add : q0;
        uint32_t q = (m->one_mask[k] != 0u) ? xv : (base >> m->post_shift[k]);
        out_q->v[k] = q;
        out_r->v[k] = (m->one_mask[k] != 0u) ? 0u : (xv - q * m->d[k]);
    }
#endif
}

static inline void zc_magic_multi_u32x8_divmod(
    ZcU32x8 x, const ZcMagicMultiU32x8 *m, ZcU32x8 *out_q, ZcU32x8 *out_r
) {
#if defined(ZC_MD_SIMD_NEON)
    for (size_t half = 0u; half < 8u; half += 4u) {
        uint32x4_t vx = vld1q_u32(x.v + half);
        uint32x4_t vd = vld1q_u32(m->d + half);
        uint32x4_t vmult = vld1q_u32(m->mult + half);
        int32x4_t vneg_shift = vnegq_s32(vreinterpretq_s32_u32(vld1q_u32(m->post_shift + half)));
        uint32x4_t vadd_mask = vld1q_u32(m->add_mask + half);
        uint32x4_t vone_mask = vld1q_u32(m->one_mask + half);

        uint32x4_t q0 = zc_md_neon_mulhi_u32(vx, vmult);
        uint32x4_t t_add = vhaddq_u32(vx, q0);
        uint32x4_t base = vbslq_u32(vadd_mask, t_add, q0);
        uint32x4_t q_sh = vshlq_u32(base, vneg_shift);
        uint32x4_t vq = vbslq_u32(vone_mask, vx, q_sh);
        uint32x4_t vr = vbicq_u32(vmlsq_u32(vx, vq, vd), vone_mask);
        vst1q_u32(out_q->v + half, vq);
        vst1q_u32(out_r->v + half, vr);
    }
#elif defined(ZC_MD_SIMD_AVX2)
    __m256i vx = zc_md_avx2_load256(x.v);
    __m256i vd = zc_md_avx2_load256(m->d);
    __m256i vmult = zc_md_avx2_load256(m->mult);
    __m256i vshift = zc_md_avx2_load256(m->post_shift);
    __m256i vadd_mask = zc_md_avx2_load256(m->add_mask);
    __m256i vone_mask = zc_md_avx2_load256(m->one_mask);

    __m256i q0 = zc_md_avx2_mulhi_u32x8(vx, vmult);
    __m256i t_add = _mm256_add_epi32(q0, _mm256_srli_epi32(_mm256_sub_epi32(vx, q0), 1));
    __m256i base = _mm256_blendv_epi8(q0, t_add, vadd_mask);
    __m256i q_sh = _mm256_srlv_epi32(base, vshift);
    __m256i vq = _mm256_blendv_epi8(q_sh, vx, vone_mask);
    __m256i vr = _mm256_andnot_si256(vone_mask, _mm256_sub_epi32(vx, _mm256_mullo_epi32(vq, vd)));
    zc_md_avx2_store256(out_q->v, vq);
    zc_md_avx2_store256(out_r->v, vr);
#else
    for (size_t k = 0u; k < 8u; ++k) {
        uint32_t xv = x.v[k];
        uint32_t q0 = (uint32_t)(((uint64_t)xv * (uint64_t)m->mult[k]) >> 32u);
        uint32_t t_add = q0 + ((xv - q0) >> 1u);
        uint32_t base = (m->add_mask[k] != 0u) ? t_add : q0;
        uint32_t q = (m->one_mask[k] != 0u) ? xv : (base >> m->post_shift[k]);
        out_q->v[k] = q;
        out_r->v[k] = (m->one_mask[k] != 0u) ? 0u : (xv - q * m->d[k]);
    }
#endif
}

/* Batch heterogeneous 4-channel rANS / bucket vectorizer (`n_quads * 4` elements). */
static inline void zc_magic_multi_u32x4_divmod_buf(
    const uint32_t *src, uint32_t *dst_q, uint32_t *dst_r,
    size_t n_quads, const ZcMagicMultiU32x4 *m
) {
    if (n_quads == 0u) {
        return;
    }
#if defined(ZC_MD_SIMD_NEON)
    uint32x4_t vd = vld1q_u32(m->d);
    uint32x4_t vmult = vld1q_u32(m->mult);
    int32x4_t vneg_shift = vnegq_s32(vreinterpretq_s32_u32(vld1q_u32(m->post_shift)));
    uint32x4_t vadd_mask = vld1q_u32(m->add_mask);
    uint32x4_t vone_mask = vld1q_u32(m->one_mask);
    for (size_t b = 0u; b < n_quads; ++b) {
        size_t off = b * 4u;
        uint32x4_t vx = vld1q_u32(src + off);
        uint32x4_t q0 = zc_md_neon_mulhi_u32(vx, vmult);
        uint32x4_t t_add = vhaddq_u32(vx, q0);
        uint32x4_t base = vbslq_u32(vadd_mask, t_add, q0);
        uint32x4_t q_sh = vshlq_u32(base, vneg_shift);
        uint32x4_t vq = vbslq_u32(vone_mask, vx, q_sh);
        uint32x4_t vr = vbicq_u32(vmlsq_u32(vx, vq, vd), vone_mask);
        vst1q_u32(dst_q + off, vq);
        vst1q_u32(dst_r + off, vr);
    }
#elif defined(ZC_MD_SIMD_AVX2)
    __m128i vd = zc_md_avx2_load128(m->d);
    __m128i vmult = zc_md_avx2_load128(m->mult);
    __m128i vshift = zc_md_avx2_load128(m->post_shift);
    __m128i vadd_mask = zc_md_avx2_load128(m->add_mask);
    __m128i vone_mask = zc_md_avx2_load128(m->one_mask);
    for (size_t b = 0u; b < n_quads; ++b) {
        size_t off = b * 4u;
        __m128i vx = zc_md_avx2_load128(src + off);
        __m128i q0 = zc_md_avx2_mulhi_u32x4(vx, vmult);
        __m128i t_add = _mm_add_epi32(q0, _mm_srli_epi32(_mm_sub_epi32(vx, q0), 1));
        __m128i base = _mm_blendv_epi8(q0, t_add, vadd_mask);
        __m128i q_sh = _mm_srlv_epi32(base, vshift);
        __m128i vq = _mm_blendv_epi8(q_sh, vx, vone_mask);
        __m128i vr = _mm_andnot_si128(vone_mask, _mm_sub_epi32(vx, _mm_mullo_epi32(vq, vd)));
        zc_md_avx2_store128(dst_q + off, vq);
        zc_md_avx2_store128(dst_r + off, vr);
    }
#else
    for (size_t b = 0u; b < n_quads; ++b) {
        size_t off = b * 4u;
        ZcU32x4 xv, qv, rv;
        memcpy(xv.v, src + off, sizeof(xv.v));
        zc_magic_multi_u32x4_divmod(xv, m, &qv, &rv);
        memcpy(dst_q + off, qv.v, sizeof(qv.v));
        memcpy(dst_r + off, rv.v, sizeof(rv.v));
    }
#endif
}

/* Batch heterogeneous 8-channel rANS / bucket vectorizer (`n_octs * 8` elements). */
static inline void zc_magic_multi_u32x8_divmod_buf(
    const uint32_t *src, uint32_t *dst_q, uint32_t *dst_r,
    size_t n_octs, const ZcMagicMultiU32x8 *m
) {
    if (n_octs == 0u) {
        return;
    }
#if defined(ZC_MD_SIMD_NEON)
    uint32x4_t vd0 = vld1q_u32(m->d);
    uint32x4_t vd1 = vld1q_u32(m->d + 4u);
    uint32x4_t vm0 = vld1q_u32(m->mult);
    uint32x4_t vm1 = vld1q_u32(m->mult + 4u);
    int32x4_t vs0 = vnegq_s32(vreinterpretq_s32_u32(vld1q_u32(m->post_shift)));
    int32x4_t vs1 = vnegq_s32(vreinterpretq_s32_u32(vld1q_u32(m->post_shift + 4u)));
    uint32x4_t va0 = vld1q_u32(m->add_mask);
    uint32x4_t va1 = vld1q_u32(m->add_mask + 4u);
    uint32x4_t vo0 = vld1q_u32(m->one_mask);
    uint32x4_t vo1 = vld1q_u32(m->one_mask + 4u);
    for (size_t b = 0u; b < n_octs; ++b) {
        size_t off = b * 8u;
        uint32x4_t vx0 = vld1q_u32(src + off);
        uint32x4_t vx1 = vld1q_u32(src + off + 4u);
        uint32x4_t q0_0 = zc_md_neon_mulhi_u32(vx0, vm0);
        uint32x4_t q0_1 = zc_md_neon_mulhi_u32(vx1, vm1);
        uint32x4_t base0 = vbslq_u32(va0, vhaddq_u32(vx0, q0_0), q0_0);
        uint32x4_t base1 = vbslq_u32(va1, vhaddq_u32(vx1, q0_1), q0_1);
        uint32x4_t vq0 = vbslq_u32(vo0, vx0, vshlq_u32(base0, vs0));
        uint32x4_t vq1 = vbslq_u32(vo1, vx1, vshlq_u32(base1, vs1));
        vst1q_u32(dst_q + off, vq0);
        vst1q_u32(dst_q + off + 4u, vq1);
        vst1q_u32(dst_r + off, vbicq_u32(vmlsq_u32(vx0, vq0, vd0), vo0));
        vst1q_u32(dst_r + off + 4u, vbicq_u32(vmlsq_u32(vx1, vq1, vd1), vo1));
    }
#elif defined(ZC_MD_SIMD_AVX2)
    __m256i vd = zc_md_avx2_load256(m->d);
    __m256i vmult = zc_md_avx2_load256(m->mult);
    __m256i vshift = zc_md_avx2_load256(m->post_shift);
    __m256i vadd_mask = zc_md_avx2_load256(m->add_mask);
    __m256i vone_mask = zc_md_avx2_load256(m->one_mask);
    for (size_t b = 0u; b < n_octs; ++b) {
        size_t off = b * 8u;
        __m256i vx = zc_md_avx2_load256(src + off);
        __m256i q0 = zc_md_avx2_mulhi_u32x8(vx, vmult);
        __m256i t_add = _mm256_add_epi32(q0, _mm256_srli_epi32(_mm256_sub_epi32(vx, q0), 1));
        __m256i base = _mm256_blendv_epi8(q0, t_add, vadd_mask);
        __m256i q_sh = _mm256_srlv_epi32(base, vshift);
        __m256i vq = _mm256_blendv_epi8(q_sh, vx, vone_mask);
        __m256i vr = _mm256_andnot_si256(vone_mask, _mm256_sub_epi32(vx, _mm256_mullo_epi32(vq, vd)));
        zc_md_avx2_store256(dst_q + off, vq);
        zc_md_avx2_store256(dst_r + off, vr);
    }
#else
    for (size_t b = 0u; b < n_octs; ++b) {
        size_t off = b * 8u;
        ZcU32x8 xv, qv, rv;
        memcpy(xv.v, src + off, sizeof(xv.v));
        zc_magic_multi_u32x8_divmod(xv, m, &qv, &rv);
        memcpy(dst_q + off, qv.v, sizeof(qv.v));
        memcpy(dst_r + off, rv.v, sizeof(rv.v));
    }
#endif
}

/* Uniform non-power-of-two rANS / bucket batch step (`q = state / M`, `slot = state % M`). */
static inline void zc_magic_rans_bucket_divmod_buf(
    const uint32_t *states, uint32_t *out_q, uint32_t *out_slot, size_t n, ZcMagicU32 radix
) {
    zc_magic_u32_divmod_buf(states, out_q, out_slot, n, radix);
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_MAGIC_DIV_SIMD_H */
