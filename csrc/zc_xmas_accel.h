/*
 * ZC CodSpeed xMas Top-50 Hardware/Algorithmic Acceleration Primitives
 * (`csrc/zc_xmas_accel.h`)
 *
 * Strictly ISO C11 header-only runtime:
 *   - ZERO dynamic heap allocation (0 malloc/calloc/realloc/free, 0 <stdlib.h>)
 *   - ZERO <math.h> / -lm link dependency
 *   - Strict-aliasing safe (`memcpy` for all float/int bit casts)
 *   - Portable across Linux GCC/Clang, macOS ARM64, Windows MSVC/MinGW
 *
 * Primitives:
 *   1. ZcNvfp4MlaToken (`352 B/token`): 512-dim E2M1 + 32 E4M3 scales + 64-dim FP8 RoPE
 *      with register-level dequant dot product (`elwhyjay/nvfp4-mla`).
 *   2. Branchless BGV Z_65537 mux: `R + b * (L - R)` halving ciphertext products 2 -> 1
 *      (`LotorSec/ProkyonFHE`).
 *   3. Zero-RAM 4-bit planar weight matrix (`ZcBitPlane4Matrix`): exact 4-plane GEMV +
 *      MSB-2 in-place self-speculation draft (`devinwatson/silicon-llm`).
 *   4. Cached unconstrained bitmask template fast-path (`ZcBitmaskTemplateCache`)
 *      (`vllm#66230`).
 *   5. Hoisted batch fast-path dispatch (`ZcHoistedBatchCtx`)
 *      (`ita9naiwa`, `sglang#41113`/`#41116`).
 */

#ifndef ZC_XMAS_ACCEL_H
#define ZC_XMAS_ACCEL_H

#include <stddef.h>
#include <stdint.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * 1. Portable Float/Bit Helpers & NVFP4 MLA 352 B/token KV Layout
 * ============================================================================ */

#define ZC_NVFP4_MLA_LATENT_DIM  512u
#define ZC_NVFP4_MLA_GROUP_SIZE   16u
#define ZC_NVFP4_MLA_NUM_SCALES   32u
#define ZC_NVFP4_MLA_ROPE_DIM     64u
#define ZC_NVFP4_MLA_TOKEN_BYTES 352u

typedef struct ZcNvfp4MlaToken {
    uint8_t latent_e2m1[256];       /* 512 x 4-bit E2M1 (2 nibbles per byte) */
    uint8_t latent_scales_e4m3[32]; /* 1 E4M3 scale per 16 latent channels   */
    uint8_t rope_e4m3[64];          /* 64 x FP8 E4M3 RoPE channels           */
} ZcNvfp4MlaToken;

_Static_assert(sizeof(ZcNvfp4MlaToken) == ZC_NVFP4_MLA_TOKEN_BYTES,
               "NVFP4 MLA token must be exactly 352 bytes");

static inline uint32_t zc_xa_f32_to_u32(float f) {
    uint32_t u = 0u;
    memcpy(&u, &f, sizeof(u));
    return u;
}

static inline float zc_xa_u32_to_f32(uint32_t u) {
    float f = 0.0f;
    memcpy(&f, &u, sizeof(f));
    return f;
}

static inline float zc_xa_fabsf(float x) {
    return zc_xa_u32_to_f32(zc_xa_f32_to_u32(x) & 0x7FFFFFFFu);
}

static inline float zc_xa_pow2_int(int exp) {
    /* Exact power of two for IEEE-754 binary32 normal exponents [-126, 127]. */
    if (exp < -126) {
        return 0.0f;
    }
    if (exp > 127) {
        return zc_xa_u32_to_f32(0x7F7FFFFFu);
    }
    uint32_t bits = (uint32_t)(exp + 127) << 23u;
    return zc_xa_u32_to_f32(bits);
}

/* Exact 16-entry FP4 E2M1 lookup table. */
static inline float zc_e2m1_to_f32(uint8_t nibble) {
    static const float k_lut[16] = {
         0.0f,  0.5f,  1.0f,  1.5f,  2.0f,  3.0f,  4.0f,  6.0f,
        -0.0f, -0.5f, -1.0f, -1.5f, -2.0f, -3.0f, -4.0f, -6.0f
    };
    return k_lut[nibble & 0x0Fu];
}

/* Nearest FP4 E2M1 code (0..15) for a scalar value. */
static inline uint8_t zc_f32_to_e2m1(float x) {
    uint8_t sign = (zc_xa_f32_to_u32(x) >> 31u) & 1u;
    float ax = zc_xa_fabsf(x);
    uint8_t mag = 0u;
    if (ax >= 5.0f) {
        mag = 7u;
    } else if (ax >= 3.5f) {
        mag = 6u;
    } else if (ax >= 2.5f) {
        mag = 5u;
    } else if (ax >= 1.75f) {
        mag = 4u;
    } else if (ax >= 1.25f) {
        mag = 3u;
    } else if (ax >= 0.75f) {
        mag = 2u;
    } else if (ax >= 0.25f) {
        mag = 1u;
    } else {
        mag = 0u;
    }
    return (uint8_t)((sign << 3u) | mag);
}

/* Portable FP8 E4M3 (bias 7, finite values up to 448.0f) decode. */
static inline float zc_e4m3_to_f32(uint8_t code) {
    uint32_t sign = ((uint32_t)code >> 7u) & 1u;
    uint32_t exp = ((uint32_t)code >> 3u) & 0x0Fu;
    uint32_t mant = (uint32_t)code & 0x07u;
    float mag = 0.0f;
    if (exp == 0u) {
        /* Subnormal: (mant / 8) * 2^(-6) = mant * 2^(-9) */
        mag = (float)mant * zc_xa_pow2_int(-9);
    } else if (exp == 15u && mant == 7u) {
        mag = 0.0f; /* NaN slot mapped safely to 0 in non-exception codec */
    } else {
        /* Normal: (1 + mant / 8) * 2^(exp - 7) = (8 + mant) * 2^(exp - 10) */
        mag = (float)(8u + mant) * zc_xa_pow2_int((int)exp - 10);
    }
    return sign ? -mag : mag;
}

/* Portable FP8 E4M3 (bias 7) encode with clamp to [-448.0f, 448.0f]. */
static inline uint8_t zc_f32_to_e4m3(float x) {
    uint32_t bits = zc_xa_f32_to_u32(x);
    uint8_t sign = (uint8_t)((bits >> 31u) & 1u);
    float ax = zc_xa_u32_to_f32(bits & 0x7FFFFFFFu);
    if (!(ax > 0.0f)) {
        return (uint8_t)(sign << 7u);
    }
    if (ax >= 448.0f) {
        return (uint8_t)((sign << 7u) | 0x7Eu); /* exp=15, mant=6 => 448.0 */
    }
    uint32_t abits = zc_xa_f32_to_u32(ax);
    int fexp = (int)((abits >> 23u) & 0xFFu) - 127;
    uint32_t fmant = abits & 0x7FFFFFu;

    /* Subnormal E4M3 range: < 2^-6 */
    if (fexp < -6) {
        uint32_t q = (uint32_t)(ax * 512.0f + 0.5f);
        if (q > 7u) {
            return (uint8_t)((sign << 7u) | (1u << 3u));
        }
        return (uint8_t)((sign << 7u) | (uint8_t)q);
    }

    int e4 = fexp + 7;
    uint32_t m3 = (fmant + (1u << 19u)) >> 20u; /* round-to-nearest on top 3 mantissa bits */
    if (m3 >= 8u) {
        m3 = 0u;
        e4 += 1;
    }
    if (e4 > 15 || (e4 == 15 && m3 >= 7u)) {
        return (uint8_t)((sign << 7u) | 0x7Eu);
    }
    return (uint8_t)((sign << 7u) | ((uint8_t)e4 << 3u) | (uint8_t)m3);
}

static inline void zc_nvfp4_mla_pack_token(
    ZcNvfp4MlaToken *out,
    const float latent512[512],
    const float rope64[64]
) {
    if (!out || !latent512 || !rope64) {
        return;
    }
    for (uint32_t g = 0u; g < ZC_NVFP4_MLA_NUM_SCALES; ++g) {
        uint32_t base = g * ZC_NVFP4_MLA_GROUP_SIZE;
        float max_abs = 0.0f;
        for (uint32_t i = 0u; i < ZC_NVFP4_MLA_GROUP_SIZE; ++i) {
            float ax = zc_xa_fabsf(latent512[base + i]);
            if (ax > max_abs) {
                max_abs = ax;
            }
        }
        float raw_scale = max_abs * (1.0f / 6.0f);
        uint8_t sc_code = zc_f32_to_e4m3(raw_scale);
        float scale = zc_e4m3_to_f32(sc_code);
        float inv_scale = (scale > 0.0f) ? (1.0f / scale) : 0.0f;
        out->latent_scales_e4m3[g] = sc_code;
        for (uint32_t p = 0u; p < (ZC_NVFP4_MLA_GROUP_SIZE / 2u); ++p) {
            uint8_t lo = zc_f32_to_e2m1(latent512[base + 2u * p] * inv_scale);
            uint8_t hi = zc_f32_to_e2m1(latent512[base + 2u * p + 1u] * inv_scale);
            out->latent_e2m1[(base / 2u) + p] = (uint8_t)((lo & 0x0Fu) | ((hi & 0x0Fu) << 4u));
        }
    }
    for (uint32_t i = 0u; i < ZC_NVFP4_MLA_ROPE_DIM; ++i) {
        out->rope_e4m3[i] = zc_f32_to_e4m3(rope64[i]);
    }
}

/* Register-level dequant dot product directly over the 352-byte packed token. */
static inline float zc_nvfp4_mla_dot_f32(
    const ZcNvfp4MlaToken *tok,
    const float q_latent512[512],
    const float q_rope64[64]
) {
    if (!tok || !q_latent512 || !q_rope64) {
        return 0.0f;
    }
    float acc = 0.0f;
    for (uint32_t g = 0u; g < ZC_NVFP4_MLA_NUM_SCALES; ++g) {
        float scale = zc_e4m3_to_f32(tok->latent_scales_e4m3[g]);
        uint32_t base = g * ZC_NVFP4_MLA_GROUP_SIZE;
        float gacc = 0.0f;
        for (uint32_t p = 0u; p < (ZC_NVFP4_MLA_GROUP_SIZE / 2u); ++p) {
            uint8_t packed = tok->latent_e2m1[(base / 2u) + p];
            float v0 = zc_e2m1_to_f32(packed & 0x0Fu);
            float v1 = zc_e2m1_to_f32((uint8_t)(packed >> 4u));
            gacc += v0 * q_latent512[base + 2u * p] + v1 * q_latent512[base + 2u * p + 1u];
        }
        acc += scale * gacc;
    }
    for (uint32_t i = 0u; i < ZC_NVFP4_MLA_ROPE_DIM; ++i) {
        acc += zc_e4m3_to_f32(tok->rope_e4m3[i]) * q_rope64[i];
    }
    return acc;
}

/* ============================================================================
 * 2. Branchless BGV Z_65537 Mux (1 Multiply Instead of 2)
 *    b*L + (1 - b)*R == R + b*(L - R)  (mod 65537), b in {0, 1}
 * ============================================================================ */

#define ZC_BGV_MOD_65537 65537u

static inline uint32_t zc_bgv_mux_mod65537(uint32_t b, uint32_t L, uint32_t R) {
    uint32_t lm = L % ZC_BGV_MOD_65537;
    uint32_t rm = R % ZC_BGV_MOD_65537;
    uint32_t bm = b & 1u;
    uint64_t diff = (uint64_t)((lm + ZC_BGV_MOD_65537 - rm) % ZC_BGV_MOD_65537);
    return (uint32_t)(((uint64_t)rm + (uint64_t)bm * diff) % (uint64_t)ZC_BGV_MOD_65537);
}

static inline void zc_bgv_mux_batch_mod65537(
    uint32_t *out,
    const uint32_t *flags,
    const uint32_t *L,
    const uint32_t *R,
    size_t count
) {
    if (!out || !flags || !L || !R) {
        return;
    }
    for (size_t i = 0u; i < count; ++i) {
        out[i] = zc_bgv_mux_mod65537(flags[i], L[i], R[i]);
    }
}

/* ============================================================================
 * 3. Zero-RAM 4-Bit Planar Weight Matrix (Bit-Plane Self-Speculation)
 *    w in [-8, 7] encoded as two's-complement 4-bit integer:
 *      w = -8*p3 + 4*p2 + 2*p1 + 1*p0
 *    Draft mode reads ONLY planes[3] & planes[2] in-place (50% bandwidth, 0 copy).
 * ============================================================================ */

typedef struct ZcBitPlane4Matrix {
    uint32_t  rows;
    uint32_t  cols;
    uint32_t  words_per_row;
    uint64_t *planes[4]; /* planes[0]=+1, planes[1]=+2, planes[2]=+4, planes[3]=-8 */
} ZcBitPlane4Matrix;

static inline int zc_bitplane4_pack(
    ZcBitPlane4Matrix *mat,
    const int8_t *weights,
    uint32_t rows,
    uint32_t cols,
    uint64_t *plane_bufs[4],
    size_t words_per_plane
) {
    if (!mat || !weights || !plane_bufs || rows == 0u || cols == 0u) {
        return -1;
    }
    uint32_t wpr = (cols + 63u) / 64u;
    size_t needed = (size_t)rows * (size_t)wpr;
    if (words_per_plane < needed) {
        return -2;
    }
    for (int p = 0; p < 4; ++p) {
        if (!plane_bufs[p]) {
            return -1;
        }
        memset(plane_bufs[p], 0, needed * sizeof(uint64_t));
        mat->planes[p] = plane_bufs[p];
    }
    mat->rows = rows;
    mat->cols = cols;
    mat->words_per_row = wpr;
    for (uint32_t r = 0u; r < rows; ++r) {
        size_t rbase = (size_t)r * (size_t)wpr;
        for (uint32_t c = 0u; c < cols; ++c) {
            int8_t w = weights[(size_t)r * (size_t)cols + (size_t)c];
            if (w < -8) {
                w = -8;
            }
            if (w > 7) {
                w = 7;
            }
            uint32_t u4 = (uint32_t)((uint8_t)w & 0x0Fu);
            uint32_t wi = c >> 6u;
            uint64_t bit = (uint64_t)1u << (c & 63u);
            for (int p = 0; p < 4; ++p) {
                if ((u4 >> (uint32_t)p) & 1u) {
                    mat->planes[p][rbase + wi] |= bit;
                }
            }
        }
    }
    return 0;
}

static inline void zc_bitplane4_gemv_exact(
    const ZcBitPlane4Matrix *mat,
    const int32_t *x,
    int64_t *y_out
) {
    if (!mat || !x || !y_out) {
        return;
    }
    for (uint32_t r = 0u; r < mat->rows; ++r) {
        size_t rbase = (size_t)r * (size_t)mat->words_per_row;
        int64_t acc = 0;
        for (uint32_t wi = 0u; wi < mat->words_per_row; ++wi) {
            uint64_t w0 = mat->planes[0][rbase + wi];
            uint64_t w1 = mat->planes[1][rbase + wi];
            uint64_t w2 = mat->planes[2][rbase + wi];
            uint64_t w3 = mat->planes[3][rbase + wi];
            uint32_t cbase = wi << 6u;
            uint32_t limit = mat->cols - cbase;
            if (limit > 64u) {
                limit = 64u;
            }
            for (uint32_t b = 0u; b < limit; ++b) {
                int64_t wt = (int64_t)((w0 >> b) & 1u) * 1
                           + (int64_t)((w1 >> b) & 1u) * 2
                           + (int64_t)((w2 >> b) & 1u) * 4
                           - (int64_t)((w3 >> b) & 1u) * 8;
                acc += wt * (int64_t)x[cbase + b];
            }
        }
        y_out[r] = acc;
    }
}

/* MSB-2 draft: reads ONLY planes[3] (-8) and planes[2] (+4), plus +1.5 bias correction (~0 mean). */
static inline void zc_bitplane4_gemv_msb2_draft(
    const ZcBitPlane4Matrix *mat,
    const int32_t *x,
    int64_t *y_out
) {
    if (!mat || !x || !y_out) {
        return;
    }
    for (uint32_t r = 0u; r < mat->rows; ++r) {
        size_t rbase = (size_t)r * (size_t)mat->words_per_row;
        int64_t acc = 0;
        for (uint32_t wi = 0u; wi < mat->words_per_row; ++wi) {
            uint64_t w2 = mat->planes[2][rbase + wi];
            uint64_t w3 = mat->planes[3][rbase + wi];
            uint32_t cbase = wi << 6u;
            uint32_t limit = mat->cols - cbase;
            if (limit > 64u) {
                limit = 64u;
            }
            for (uint32_t b = 0u; b < limit; ++b) {
                /* Top two planes carry w_hi in {-8, -4, 0, +4}; midpoint offset +1.5 approximated as +2 for int draft */
                int64_t wt = (int64_t)((w2 >> b) & 1u) * 4
                           - (int64_t)((w3 >> b) & 1u) * 8
                           + 2;
                acc += wt * (int64_t)x[cbase + b];
            }
        }
        y_out[r] = acc;
    }
}

/* ============================================================================
 * 4. Cached Unconstrained Bitmask Template Fast-Path (vllm#66230)
 * ============================================================================ */

#define ZC_BITMASK_CACHE_SLOTS 8u
#define ZC_BITMASK_MAX_WORDS   64u

typedef struct ZcBitmaskTemplateSlot {
    uint64_t sig_hash;
    uint32_t vocab_words;
    uint8_t  valid;
    uint32_t words[ZC_BITMASK_MAX_WORDS];
} ZcBitmaskTemplateSlot;

typedef struct ZcBitmaskTemplateCache {
    ZcBitmaskTemplateSlot slots[ZC_BITMASK_CACHE_SLOTS];
    uint32_t              next_evict;
    uint64_t              hits;
    uint64_t              misses;
} ZcBitmaskTemplateCache;

static inline uint64_t zc_bitmask_hash_masked_ids(
    uint32_t vocab_words,
    const uint32_t *masked_ids,
    size_t masked_count
) {
    /* FNV-1a 64-bit hash over (vocab_words, masked_ids). */
    uint64_t h = 14695981039346656037ULL;
    h ^= (uint64_t)vocab_words;
    h *= 1099511628211ULL;
    for (size_t i = 0u; i < masked_count; ++i) {
        h ^= (uint64_t)masked_ids[i];
        h *= 1099511628211ULL;
    }
    return h;
}

static inline void zc_bitmask_cache_init(ZcBitmaskTemplateCache *cache) {
    if (!cache) {
        return;
    }
    memset(cache, 0, sizeof(*cache));
}

static inline int zc_bitmask_fill_row(
    ZcBitmaskTemplateCache *cache,
    uint32_t *out_row,
    uint32_t vocab_words,
    const uint32_t *masked_ids,
    size_t masked_count
) {
    if (!cache || !out_row || vocab_words == 0u || vocab_words > ZC_BITMASK_MAX_WORDS) {
        return -1;
    }
    uint64_t sig = zc_bitmask_hash_masked_ids(vocab_words, masked_ids, masked_count);
    for (uint32_t s = 0u; s < ZC_BITMASK_CACHE_SLOTS; ++s) {
        if (cache->slots[s].valid &&
            cache->slots[s].sig_hash == sig &&
            cache->slots[s].vocab_words == vocab_words) {
            memcpy(out_row, cache->slots[s].words, (size_t)vocab_words * sizeof(uint32_t));
            cache->hits += 1u;
            return 1; /* cache hit */
        }
    }
    /* Cache miss: build unconstrained all-1s mask and clear masked token bits. */
    uint32_t slot = cache->next_evict % ZC_BITMASK_CACHE_SLOTS;
    cache->next_evict = (cache->next_evict + 1u) % ZC_BITMASK_CACHE_SLOTS;
    uint32_t *dst = cache->slots[slot].words;
    memset(dst, 0xFF, (size_t)vocab_words * sizeof(uint32_t));
    if (masked_ids) {
        uint32_t total_bits = vocab_words * 32u;
        for (size_t i = 0u; i < masked_count; ++i) {
            uint32_t id = masked_ids[i];
            if (id < total_bits) {
                dst[id >> 5u] &= ~((uint32_t)1u << (id & 31u));
            }
        }
    }
    cache->slots[slot].sig_hash = sig;
    cache->slots[slot].vocab_words = vocab_words;
    cache->slots[slot].valid = 1u;
    memcpy(out_row, dst, (size_t)vocab_words * sizeof(uint32_t));
    cache->misses += 1u;
    return 0; /* cache miss */
}

/* ============================================================================
 * 5. Hoisted Batch Fast-Path Dispatch (ita9naiwa: sglang#41113/#41116)
 * ============================================================================ */

typedef uint32_t (*ZcBatchItemFn)(uint32_t item, uint32_t config_version);

typedef struct ZcHoistedBatchCtx {
    uint32_t      config_version;
    ZcBatchItemFn direct_fn;
} ZcHoistedBatchCtx;

static inline ZcHoistedBatchCtx zc_hoisted_batch_prepare(
    uint32_t (*lookup_version)(const void *cfg),
    const void *cfg,
    ZcBatchItemFn direct_fn
) {
    ZcHoistedBatchCtx ctx;
    ctx.config_version = lookup_version ? lookup_version(cfg) : 0u;
    ctx.direct_fn = direct_fn;
    return ctx;
}

static inline void zc_hoisted_batch_run(
    const ZcHoistedBatchCtx *ctx,
    const uint32_t *in_items,
    uint32_t *out_items,
    size_t count
) {
    if (!ctx || !ctx->direct_fn || !in_items || !out_items) {
        return;
    }
    uint32_t ver = ctx->config_version;
    ZcBatchItemFn fn = ctx->direct_fn;
    for (size_t i = 0u; i < count; ++i) {
        out_items[i] = fn(in_items[i], ver);
    }
}

#ifdef __cplusplus
}
#endif

#endif /* ZC_XMAS_ACCEL_H */
