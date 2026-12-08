/*
 * zcvid_algebraic_layout.h - Brique 8: Algebraic Layout & Cache-Conflict-Free
 *                            AoS <-> SoA / AoSoA Tensor Compilation
 *
 * Pure header-only ISO C11:
 *   - ZERO `malloc`/`calloc`/`realloc`/`free`
 *   - Strict-aliasing clean (`memcpy` + `_Alignas(128)`), ZERO raw `T*` casts
 *     inside heterogeneous `uint8_t[]` buffers
 *   - Exact C11 mirror of `lean4/ZcvidAlgebraicLayout.lean`:
 *       * `zc_layout_aos_offset` / `zc_layout_soa_offset` / `zc_layout_aosoa_offset`
 *       * `zc_layout_cache_set`
 *       * `zc_layout_conflict_free_stride` (minimal odd-cache-line stride, `< 2*L` overhead)
 *   - 6-field N-body / particle integrator (`ZcSoaParticles4096`, `_Alignas(128)`,
 *     odd-line stride `4096 * 4 + 128 = 16512` bytes = 129 * 128B) with portable
 *     bit-exact IEEE-754 FMA SIMD backends:
 *       * ARM NEON dual-128b (`vfmaq_f32`, 8 floats/tile)
 *       * x86 AVX2 + FMA (`_mm256_fmadd_ps`, 8 floats/tile)
 *       * ISO C11 scalar fallback (`fmaf`, also forced via `-DZC_RT_FORCE_SCALAR_SIMD`)
 *   - Idiomatic C11 AoS (`ZcAosParticle`) and naive power-of-2 SoA
 *     (`ZcNaiveSoaParticles4096`) baselines for bit-exact parity & benchmarking.
 */

#ifndef ZCVID_ALGEBRAIC_LAYOUT_H
#define ZCVID_ALGEBRAIC_LAYOUT_H

#include <math.h>
#include <stdalign.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if !defined(ZC_RT_FORCE_SCALAR_SIMD) && \
    (defined(__aarch64__) || defined(_M_ARM64) || \
     (defined(__ARM_NEON) && defined(__ARM_FEATURE_FMA)))
#  include <arm_neon.h>
#  define ZC_LAYOUT_SIMD_NEON 1
#elif !defined(ZC_RT_FORCE_SCALAR_SIMD) && defined(__AVX2__) && \
      (defined(__FMA__) || defined(_MSC_VER))
#  include <immintrin.h>
#  define ZC_LAYOUT_SIMD_AVX2 1
#else
#  define ZC_LAYOUT_SIMD_SCALAR 1
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * 0. Hardware & ABI Constants and Compile-Time Proofs
 * ========================================================================= */

#define ZC_LAYOUT_PARTICLE_CAP      4096u
#define ZC_LAYOUT_CACHELINE_BYTES   128u
#define ZC_LAYOUT_RAW_FIELD_BYTES   (ZC_LAYOUT_PARTICLE_CAP * sizeof(float))
#define ZC_LAYOUT_CF_STRIDE_BYTES   16512u /* 4096 * 4 + 128 = 129 * 128 */
#define ZC_LAYOUT_CF_STRIDE_FLOATS  (ZC_LAYOUT_CF_STRIDE_BYTES / sizeof(float))
#define ZC_LAYOUT_SIMD_TILE_K       8u
#define ZC_LAYOUT_NUM_FIELDS        6u

_Static_assert(sizeof(float) == 4u, "IEEE-754 binary32 float must be 4 bytes");
_Static_assert(ZC_LAYOUT_RAW_FIELD_BYTES == 16384u, "4096 floats must be 16384 bytes");
_Static_assert(ZC_LAYOUT_CF_STRIDE_BYTES == ZC_LAYOUT_RAW_FIELD_BYTES + ZC_LAYOUT_CACHELINE_BYTES,
               "Conflict-free 128B stride must equal 4096 * 4 + 128 = 16512 bytes");
_Static_assert((ZC_LAYOUT_CF_STRIDE_BYTES % ZC_LAYOUT_CACHELINE_BYTES) == 0u,
               "Conflict-free stride must be 128B cache-line aligned");
_Static_assert(((ZC_LAYOUT_CF_STRIDE_BYTES / ZC_LAYOUT_CACHELINE_BYTES) % 2u) == 1u,
               "Conflict-free stride must span an odd number of 128B cache lines (129)");
_Static_assert((ZC_LAYOUT_CF_STRIDE_BYTES % (ZC_LAYOUT_SIMD_TILE_K * sizeof(float))) == 0u,
               "Conflict-free stride must preserve 32B SIMD alignment");

static inline const char *zc_layout_simd_backend_name(void) {
#if defined(ZC_LAYOUT_SIMD_NEON)
    return "NEON-dual-128b";
#elif defined(ZC_LAYOUT_SIMD_AVX2)
    return "AVX2-256b-FMA";
#else
    return "SCALAR-C11";
#endif
}

/* =========================================================================
 * 1. Exact C11 Mirrors of Lean 4 Addressing & Cache-Set Functions
 * ========================================================================= */

/** AoS byte offset: `i * stride + field_off` (mirrors Lean `aosOffset`). */
static inline size_t zc_layout_aos_offset(size_t stride, size_t field_off, size_t i) {
    return i * stride + field_off;
}

/** SoA byte offset: `field_base + i * elem_size` (mirrors Lean `soaOffset`). */
static inline size_t zc_layout_soa_offset(size_t field_base, size_t elem_size, size_t i) {
    return field_base + i * elem_size;
}

/** Tiled AoSoA byte offset: `(i / tile_k) * tile_bytes + field_tile_off + (i % tile_k) * elem_size`
    (mirrors Lean `aosoaOffset`). Returns `0` if `tile_k == 0`. */
static inline size_t zc_layout_aosoa_offset(size_t tile_k, size_t tile_bytes,
                                            size_t field_tile_off, size_t elem_size,
                                            size_t i) {
    if (tile_k == 0u) {
        return 0u;
    }
    return (i / tile_k) * tile_bytes + field_tile_off + (i % tile_k) * elem_size;
}

/** Set-associative cache set index: `(addr / line_bytes) % num_sets`
    (mirrors Lean `cacheSet`). Returns `0` if `line_bytes == 0 || num_sets == 0`. */
static inline size_t zc_layout_cache_set(size_t addr, size_t line_bytes, size_t num_sets) {
    if (line_bytes == 0u || num_sets == 0u) {
        return 0u;
    }
    return (addr / line_bytes) % num_sets;
}

/** Minimal odd-cache-line conflict-free stride (mirrors Lean `conflictFreeStride`):
    - `>= raw_bytes`
    - multiple of `line_bytes`
    - `(stride / line_bytes) % 2 == 1` (coprime to every `2^s` cache-set count!)
    - overhead strictly `< 2 * line_bytes`
    Overflow-safe: returns `0` if `line_bytes == 0` or the result would overflow `size_t`. */
static inline size_t zc_layout_conflict_free_stride(size_t raw_bytes, size_t line_bytes) {
    if (line_bytes == 0u) {
        return 0u;
    }
    size_t lines = (raw_bytes == 0u) ? 0u : (1u + (raw_bytes - 1u) / line_bytes);
    size_t odd_lines = ((lines % 2u) == 0u) ? (lines + 1u) : lines;
    if (odd_lines > (SIZE_MAX / line_bytes)) {
        return 0u;
    }
    return odd_lines * line_bytes;
}

/* =========================================================================
 * 2. Strict-Aliasing-Safe Flat Byte-Buffer Accessors & AoS <-> AoSoA Repack
 *    (Zero raw `T*` casts inside `uint8_t[]` — `memcpy` only!)
 * ========================================================================= */

static inline bool zc_layout_read_f32(const uint8_t *buf, size_t buf_bytes,
                                      size_t byte_off, float *out_val) {
    if (buf == NULL || out_val == NULL || sizeof(float) > buf_bytes ||
        byte_off > buf_bytes - sizeof(float)) {
        return false;
    }
    memcpy(out_val, buf + byte_off, sizeof(float));
    return true;
}

static inline bool zc_layout_write_f32(uint8_t *buf, size_t buf_bytes,
                                       size_t byte_off, float val) {
    if (buf == NULL || sizeof(float) > buf_bytes ||
        byte_off > buf_bytes - sizeof(float)) {
        return false;
    }
    memcpy(buf + byte_off, &val, sizeof(float));
    return true;
}

/** Strict-aliasing-safe generic AoS -> AoSoA repack over flat `uint8_t[]` buffers. */
static inline bool zc_layout_repack_aos_to_aosoa_f32(
    const uint8_t * restrict aos_buf, size_t aos_bytes, size_t aos_stride,
    uint8_t * restrict aosoa_buf, size_t aosoa_bytes,
    size_t tile_k, size_t tile_bytes, size_t tile_field_stride,
    size_t num_fields, size_t n) {
    if (aos_buf == NULL || aosoa_buf == NULL || tile_k == 0u) {
        return false;
    }
    if (num_fields > (SIZE_MAX / sizeof(float)) ||
        tile_k > (SIZE_MAX / sizeof(float)) ||
        (tile_field_stride > 0u && num_fields > (SIZE_MAX / tile_field_stride))) {
        return false;
    }
    if (num_fields * sizeof(float) > aos_stride ||
        tile_k * sizeof(float) > tile_field_stride ||
        num_fields * tile_field_stride > tile_bytes) {
        return false;
    }
    if (n == 0u || num_fields == 0u) {
        return true;
    }
    if (aos_stride == 0u || tile_bytes == 0u ||
        n > (aos_bytes / aos_stride)) {
        return false;
    }
    {
        size_t num_tiles = 1u + (n - 1u) / tile_k;
        if (num_tiles > (aosoa_bytes / tile_bytes)) {
            return false;
        }
    }
    for (size_t i = 0u; i < n; ++i) {
        for (size_t f = 0u; f < num_fields; ++f) {
            float v = 0.0f;
            size_t src_off = zc_layout_aos_offset(aos_stride, f * sizeof(float), i);
            size_t dst_off = zc_layout_aosoa_offset(tile_k, tile_bytes,
                                                    f * tile_field_stride, sizeof(float), i);
            if (!zc_layout_read_f32(aos_buf, aos_bytes, src_off, &v) ||
                !zc_layout_write_f32(aosoa_buf, aosoa_bytes, dst_off, v)) {
                return false;
            }
        }
    }
    return true;
}

/** Strict-aliasing-safe generic AoSoA -> AoS repack over flat `uint8_t[]` buffers. */
static inline bool zc_layout_repack_aosoa_to_aos_f32(
    const uint8_t * restrict aosoa_buf, size_t aosoa_bytes,
    size_t tile_k, size_t tile_bytes, size_t tile_field_stride,
    uint8_t * restrict aos_buf, size_t aos_bytes, size_t aos_stride,
    size_t num_fields, size_t n) {
    if (aos_buf == NULL || aosoa_buf == NULL || tile_k == 0u) {
        return false;
    }
    if (num_fields > (SIZE_MAX / sizeof(float)) ||
        tile_k > (SIZE_MAX / sizeof(float)) ||
        (tile_field_stride > 0u && num_fields > (SIZE_MAX / tile_field_stride))) {
        return false;
    }
    if (num_fields * sizeof(float) > aos_stride ||
        tile_k * sizeof(float) > tile_field_stride ||
        num_fields * tile_field_stride > tile_bytes) {
        return false;
    }
    if (n == 0u || num_fields == 0u) {
        return true;
    }
    if (aos_stride == 0u || tile_bytes == 0u ||
        n > (aos_bytes / aos_stride)) {
        return false;
    }
    {
        size_t num_tiles = 1u + (n - 1u) / tile_k;
        if (num_tiles > (aosoa_bytes / tile_bytes)) {
            return false;
        }
    }
    for (size_t i = 0u; i < n; ++i) {
        for (size_t f = 0u; f < num_fields; ++f) {
            float v = 0.0f;
            size_t src_off = zc_layout_aosoa_offset(tile_k, tile_bytes,
                                                    f * tile_field_stride, sizeof(float), i);
            size_t dst_off = zc_layout_aos_offset(aos_stride, f * sizeof(float), i);
            if (!zc_layout_read_f32(aosoa_buf, aosoa_bytes, src_off, &v) ||
                !zc_layout_write_f32(aos_buf, aos_bytes, dst_off, v)) {
                return false;
            }
        }
    }
    return true;
}

/* =========================================================================
 * 3. 6-Field N-Body / Particle Integrator Layouts (AoS, Naive SoA, CF SoA)
 * ========================================================================= */

/** Idiomatic C11 AoS baseline particle (6 floats = 24 bytes). */
typedef struct {
    float x;
    float y;
    float z;
    float vx;
    float vy;
    float vz;
} ZcAosParticle;

_Static_assert(sizeof(ZcAosParticle) == 24u, "ZcAosParticle must be 24 bytes");

/** Naive power-of-two SoA baseline (stride = 4096 * 4 = 16384B = 128 * 128B = 256 * 64B).
    All 6 streams collide onto the EXACT SAME L1/L2 cache set at every index `i`! */
typedef struct {
    _Alignas(ZC_LAYOUT_CACHELINE_BYTES) float x[ZC_LAYOUT_PARTICLE_CAP];
    _Alignas(ZC_LAYOUT_CACHELINE_BYTES) float y[ZC_LAYOUT_PARTICLE_CAP];
    _Alignas(ZC_LAYOUT_CACHELINE_BYTES) float z[ZC_LAYOUT_PARTICLE_CAP];
    _Alignas(ZC_LAYOUT_CACHELINE_BYTES) float vx[ZC_LAYOUT_PARTICLE_CAP];
    _Alignas(ZC_LAYOUT_CACHELINE_BYTES) float vy[ZC_LAYOUT_PARTICLE_CAP];
    _Alignas(ZC_LAYOUT_CACHELINE_BYTES) float vz[ZC_LAYOUT_PARTICLE_CAP];
} ZcNaiveSoaParticles4096;

_Static_assert(_Alignof(ZcNaiveSoaParticles4096) == ZC_LAYOUT_CACHELINE_BYTES,
               "ZcNaiveSoaParticles4096 must be 128B aligned");
_Static_assert(offsetof(ZcNaiveSoaParticles4096, y) - offsetof(ZcNaiveSoaParticles4096, x) == 16384u,
               "Naive SoA field stride must be exact power-of-two 16384 bytes");

/** Conflict-free odd-cache-line padded SoA particle array:
    - `_Alignas(128)`
    - Odd-line field stride `4096 * 4 + 128 = 16512` bytes (`129 * 128B`, `4128` floats)
    - Provably ZERO set-associative conflicts across all 6 streams on 128B caches
      (all `S = 2^s` sets reachable) and on 64B caches (up to `S/2 >= 32` streams)! */
typedef struct {
    _Alignas(ZC_LAYOUT_CACHELINE_BYTES) float x[ZC_LAYOUT_CF_STRIDE_FLOATS];
    _Alignas(ZC_LAYOUT_CACHELINE_BYTES) float y[ZC_LAYOUT_CF_STRIDE_FLOATS];
    _Alignas(ZC_LAYOUT_CACHELINE_BYTES) float z[ZC_LAYOUT_CF_STRIDE_FLOATS];
    _Alignas(ZC_LAYOUT_CACHELINE_BYTES) float vx[ZC_LAYOUT_CF_STRIDE_FLOATS];
    _Alignas(ZC_LAYOUT_CACHELINE_BYTES) float vy[ZC_LAYOUT_CF_STRIDE_FLOATS];
    _Alignas(ZC_LAYOUT_CACHELINE_BYTES) float vz[ZC_LAYOUT_CF_STRIDE_FLOATS];
} ZcSoaParticles4096;

_Static_assert(_Alignof(ZcSoaParticles4096) == ZC_LAYOUT_CACHELINE_BYTES,
               "ZcSoaParticles4096 must be 128B aligned");
_Static_assert(offsetof(ZcSoaParticles4096, y)  - offsetof(ZcSoaParticles4096, x)  == 16512u,
               "CF SoA x->y stride must be 16512 bytes");
_Static_assert(offsetof(ZcSoaParticles4096, z)  - offsetof(ZcSoaParticles4096, y)  == 16512u,
               "CF SoA y->z stride must be 16512 bytes");
_Static_assert(offsetof(ZcSoaParticles4096, vx) - offsetof(ZcSoaParticles4096, z)  == 16512u,
               "CF SoA z->vx stride must be 16512 bytes");
_Static_assert(offsetof(ZcSoaParticles4096, vy) - offsetof(ZcSoaParticles4096, vx) == 16512u,
               "CF SoA vx->vy stride must be 16512 bytes");
_Static_assert(offsetof(ZcSoaParticles4096, vz) - offsetof(ZcSoaParticles4096, vy) == 16512u,
               "CF SoA vy->vz stride must be 16512 bytes");
_Static_assert(sizeof(ZcSoaParticles4096) == ZC_LAYOUT_NUM_FIELDS * ZC_LAYOUT_CF_STRIDE_BYTES,
               "ZcSoaParticles4096 size must equal 6 * 16512 = 99072 bytes");

/* =========================================================================
 * 4. Exact AoS <-> SoA Bijective Conversion Helpers
 * ========================================================================= */

static inline bool zc_particles_aos_to_cf_soa(const ZcAosParticle * restrict src,
                                              ZcSoaParticles4096 * restrict dst,
                                              size_t n) {
    if (src == NULL || dst == NULL || n > ZC_LAYOUT_PARTICLE_CAP) {
        return false;
    }
    for (size_t i = 0u; i < n; ++i) {
        dst->x[i]  = src[i].x;
        dst->y[i]  = src[i].y;
        dst->z[i]  = src[i].z;
        dst->vx[i] = src[i].vx;
        dst->vy[i] = src[i].vy;
        dst->vz[i] = src[i].vz;
    }
    return true;
}

static inline bool zc_particles_cf_soa_to_aos(const ZcSoaParticles4096 * restrict src,
                                              ZcAosParticle * restrict dst,
                                              size_t n) {
    if (src == NULL || dst == NULL || n > ZC_LAYOUT_PARTICLE_CAP) {
        return false;
    }
    for (size_t i = 0u; i < n; ++i) {
        dst[i].x  = src->x[i];
        dst[i].y  = src->y[i];
        dst[i].z  = src->z[i];
        dst[i].vx = src->vx[i];
        dst[i].vy = src->vy[i];
        dst[i].vz = src->vz[i];
    }
    return true;
}

static inline bool zc_particles_aos_to_naive_soa(const ZcAosParticle * restrict src,
                                                 ZcNaiveSoaParticles4096 * restrict dst,
                                                 size_t n) {
    if (src == NULL || dst == NULL || n > ZC_LAYOUT_PARTICLE_CAP) {
        return false;
    }
    for (size_t i = 0u; i < n; ++i) {
        dst->x[i]  = src[i].x;
        dst->y[i]  = src[i].y;
        dst->z[i]  = src[i].z;
        dst->vx[i] = src[i].vx;
        dst->vy[i] = src[i].vy;
        dst->vz[i] = src[i].vz;
    }
    return true;
}

static inline bool zc_particles_naive_soa_to_aos(const ZcNaiveSoaParticles4096 * restrict src,
                                                 ZcAosParticle * restrict dst,
                                                 size_t n) {
    if (src == NULL || dst == NULL || n > ZC_LAYOUT_PARTICLE_CAP) {
        return false;
    }
    for (size_t i = 0u; i < n; ++i) {
        dst[i].x  = src->x[i];
        dst[i].y  = src->y[i];
        dst[i].z  = src->z[i];
        dst[i].vx = src->vx[i];
        dst[i].vy = src->vy[i];
        dst[i].vz = src->vz[i];
    }
    return true;
}

/* =========================================================================
 * 5. Bit-Exact Symplectic Euler Kick-Drift Integrators (AoS, Naive SoA, CF SoA)
 *
 *    For each particle `i < n`:
 *      vx[i] = fmaf(ax, dt, vx[i]);   vy[i] = fmaf(ay, dt, vy[i]);   vz[i] = fmaf(az, dt, vz[i]);
 *      x[i]  = fmaf(vx[i], dt, x[i]); y[i]  = fmaf(vy[i], dt, y[i]); z[i]  = fmaf(vz[i], dt, z[i]);
 *
 *    Using IEEE-754 single-rounding FMA across scalar (`fmaf`), ARM NEON (`vfmaq_f32`),
 *    and x86 AVX2 (`_mm256_fmadd_ps`) guarantees 100% bit-exact parity across all
 *    architectures, SIMD widths, and scalar epilogues.
 * ========================================================================= */

/** Shared certified `restrict` SoA SIMD kernel (sound by Lean `soa_fields_disjoint`,
    `aos_soa_read_write_equiv`, `tile_decomp_bijection`, and `simd_tile_addr_aligned`). */
static inline void zc_particles_step_soa_kernel_(
    float * restrict px, float * restrict py, float * restrict pz,
    float * restrict pvx, float * restrict pvy, float * restrict pvz,
    size_t n, float ax, float ay, float az, float dt) {
    size_t i = 0u;
    const size_t vec_end = (n / ZC_LAYOUT_SIMD_TILE_K) * ZC_LAYOUT_SIMD_TILE_K;

#if defined(ZC_LAYOUT_SIMD_NEON)
    const float32x4_t vax = vdupq_n_f32(ax);
    const float32x4_t vay = vdupq_n_f32(ay);
    const float32x4_t vaz = vdupq_n_f32(az);
    const float32x4_t vdt = vdupq_n_f32(dt);

    for (; i < vec_end; i += 8u) {
        /* Lane block 0: [i .. i+3], lane block 1: [i+4 .. i+7] */
        float32x4_t vx0 = vfmaq_f32(vld1q_f32(pvx + i),      vax, vdt);
        float32x4_t vx1 = vfmaq_f32(vld1q_f32(pvx + i + 4u), vax, vdt);
        float32x4_t vy0 = vfmaq_f32(vld1q_f32(pvy + i),      vay, vdt);
        float32x4_t vy1 = vfmaq_f32(vld1q_f32(pvy + i + 4u), vay, vdt);
        float32x4_t vz0 = vfmaq_f32(vld1q_f32(pvz + i),      vaz, vdt);
        float32x4_t vz1 = vfmaq_f32(vld1q_f32(pvz + i + 4u), vaz, vdt);

        vst1q_f32(pvx + i,      vx0);
        vst1q_f32(pvx + i + 4u, vx1);
        vst1q_f32(pvy + i,      vy0);
        vst1q_f32(pvy + i + 4u, vy1);
        vst1q_f32(pvz + i,      vz0);
        vst1q_f32(pvz + i + 4u, vz1);

        float32x4_t x0 = vfmaq_f32(vld1q_f32(px + i),      vx0, vdt);
        float32x4_t x1 = vfmaq_f32(vld1q_f32(px + i + 4u), vx1, vdt);
        float32x4_t y0 = vfmaq_f32(vld1q_f32(py + i),      vy0, vdt);
        float32x4_t y1 = vfmaq_f32(vld1q_f32(py + i + 4u), vy1, vdt);
        float32x4_t z0 = vfmaq_f32(vld1q_f32(pz + i),      vz0, vdt);
        float32x4_t z1 = vfmaq_f32(vld1q_f32(pz + i + 4u), vz1, vdt);

        vst1q_f32(px + i,      x0);
        vst1q_f32(px + i + 4u, x1);
        vst1q_f32(py + i,      y0);
        vst1q_f32(py + i + 4u, y1);
        vst1q_f32(pz + i,      z0);
        vst1q_f32(pz + i + 4u, z1);
    }
#elif defined(ZC_LAYOUT_SIMD_AVX2)
    const __m256 vax = _mm256_set1_ps(ax);
    const __m256 vay = _mm256_set1_ps(ay);
    const __m256 vaz = _mm256_set1_ps(az);
    const __m256 vdt = _mm256_set1_ps(dt);

    for (; i < vec_end; i += 8u) {
        __m256 vx = _mm256_fmadd_ps(vax, vdt, _mm256_loadu_ps(pvx + i));
        __m256 vy = _mm256_fmadd_ps(vay, vdt, _mm256_loadu_ps(pvy + i));
        __m256 vz = _mm256_fmadd_ps(vaz, vdt, _mm256_loadu_ps(pvz + i));

        _mm256_storeu_ps(pvx + i, vx);
        _mm256_storeu_ps(pvy + i, vy);
        _mm256_storeu_ps(pvz + i, vz);

        __m256 x = _mm256_fmadd_ps(vx, vdt, _mm256_loadu_ps(px + i));
        __m256 y = _mm256_fmadd_ps(vy, vdt, _mm256_loadu_ps(py + i));
        __m256 z = _mm256_fmadd_ps(vz, vdt, _mm256_loadu_ps(pz + i));

        _mm256_storeu_ps(px + i, x);
        _mm256_storeu_ps(py + i, y);
        _mm256_storeu_ps(pz + i, z);
    }
#else
    /* ISO C11 scalar fallback mirroring `tile_decomp_bijection` (K = 8 tiles + epilogue) */
    for (; i < vec_end; i += ZC_LAYOUT_SIMD_TILE_K) {
        for (size_t lane = 0u; lane < ZC_LAYOUT_SIMD_TILE_K; ++lane) {
            const size_t idx = i + lane;
            const float vx = fmaf(ax, dt, pvx[idx]);
            const float vy = fmaf(ay, dt, pvy[idx]);
            const float vz = fmaf(az, dt, pvz[idx]);
            pvx[idx] = vx;
            pvy[idx] = vy;
            pvz[idx] = vz;
            px[idx] = fmaf(vx, dt, px[idx]);
            py[idx] = fmaf(vy, dt, py[idx]);
            pz[idx] = fmaf(vz, dt, pz[idx]);
        }
    }
#endif

    /* Scalar epilogue for `i in [(n / 8) * 8, n)` (exact bijection by `tile_decomp_bijection`) */
    for (; i < n; ++i) {
        const float vx = fmaf(ax, dt, pvx[i]);
        const float vy = fmaf(ay, dt, pvy[i]);
        const float vz = fmaf(az, dt, pvz[i]);
        pvx[i] = vx;
        pvy[i] = vy;
        pvz[i] = vz;
        px[i] = fmaf(vx, dt, px[i]);
        py[i] = fmaf(vy, dt, py[i]);
        pz[i] = fmaf(vz, dt, pz[i]);
    }
}

/** Conflict-free padded SoA 6-field particle integrator step. */
static inline bool zc_particles_step_cf_soa(ZcSoaParticles4096 * restrict p,
                                            size_t n,
                                            float ax, float ay, float az, float dt) {
    if (p == NULL || n > ZC_LAYOUT_PARTICLE_CAP) {
        return false;
    }
    zc_particles_step_soa_kernel_(p->x, p->y, p->z, p->vx, p->vy, p->vz,
                                  n, ax, ay, az, dt);
    return true;
}

/** Naive power-of-2 SoA 6-field particle integrator step (same SIMD kernel, colliding stride). */
static inline bool zc_particles_step_naive_soa(ZcNaiveSoaParticles4096 * restrict p,
                                               size_t n,
                                               float ax, float ay, float az, float dt) {
    if (p == NULL || n > ZC_LAYOUT_PARTICLE_CAP) {
        return false;
    }
    zc_particles_step_soa_kernel_(p->x, p->y, p->z, p->vx, p->vy, p->vz,
                                  n, ax, ay, az, dt);
    return true;
}

/** Idiomatic C11 AoS baseline 6-field particle integrator step. */
static inline bool zc_particles_step_aos(ZcAosParticle * restrict p,
                                         size_t n,
                                         float ax, float ay, float az, float dt) {
    if (p == NULL || n > ZC_LAYOUT_PARTICLE_CAP) {
        return false;
    }
    for (size_t i = 0u; i < n; ++i) {
        const float vx = fmaf(ax, dt, p[i].vx);
        const float vy = fmaf(ay, dt, p[i].vy);
        const float vz = fmaf(az, dt, p[i].vz);
        p[i].vx = vx;
        p[i].vy = vy;
        p[i].vz = vz;
        p[i].x = fmaf(vx, dt, p[i].x);
        p[i].y = fmaf(vy, dt, p[i].y);
        p[i].z = fmaf(vz, dt, p[i].z);
    }
    return true;
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_ALGEBRAIC_LAYOUT_H */
