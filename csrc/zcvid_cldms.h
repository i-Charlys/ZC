/*
 * zcvid_cldms.h — Certified Linear Dual-Semiring Machine (CLDSM) Engine
 *
 * Header-only, strict ISO C11, ZERO malloc/calloc/realloc/free,
 * ZERO <stdlib.h>, ZERO <math.h>, ZERO POSIX-only headers, ZERO __int128.
 * Portable across Linux GCC/Clang, macOS ARM64 Clang, and Windows MSVC/MinGW.
 *
 * Unified algebraic architecture across three certified pillars:
 *   Pillar A — Chamber-Conditioned Tropical-Ring DBSP (ZcTropDbspLayer):
 *     Exact incremental ReLU(W * x) via Farkas chamber slack certificates
 *     s[i] = (2 * sigma[i] - 1) * z[i] >= 0, turning intra-chamber updates
 *     into a pure linear ring homomorphism and resolving wall crossings in
 *     exact closed form.
 *   Pillar B — Adelic 3-Place Silicon Arithmetic (ZcAdelicRing):
 *     - 2-adic Hensel-Newton inverses (zc_odd_inv_u32 / zc_odd_inv_u64)
 *       unifying Coprime SRAM Stride and division-free Montgomery32 arithmetic.
 *     - XOR-Involution Bank Swizzling (zc_xor_swizzle / zc_xor_unswizzle):
 *       0-padding, conflict-free, bijective SRAM bank layout.
 *     - Cyclic Z_p[X]/(X^N - 1) and Negacyclic Z_p[X]/(X^N + 1) NTT over
 *       BabyBear (p = 2013265921, g = 31) and KoalaBear (p = 2130706433, g = 3)
 *       using pure 32/64-bit Montgomery arithmetic.
 *     - 0-Mul Walsh-Hadamard Transform (zc_wht_i64) over int64_t.
 *   Pillar C — Dual-RNS Keyed Homomorphic PolyMAC + ZcRingDelta +
 *              Unified DBSP Leibniz / Nova & LatticeFold IVC Bilinear Folding.
 *
 * Formally certified by `lean4/ZcvidCldsmAlgebra.lean` (pure Lean 4.36.0 Core).
 */

#ifndef ZCVID_CLDMS_H
#define ZCVID_CLDMS_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * Status Codes & Field Constants
 * ============================================================================ */

#define ZC_CLDMS_OK           0
#define ZC_CLDMS_ERR_ARG     -1
#define ZC_CLDMS_ERR_BOUNDS  -2
#define ZC_CLDMS_ERR_SIZE    -3
#define ZC_CLDMS_ERR_SCRATCH -4
#define ZC_CLDMS_ERR_MISMATCH -5

/* BabyBear: p = 15 * 2^27 + 1 = 2013265921 < 2^31, primitive root g = 31 */
#define ZC_CLDMS_BABYBEAR_P        2013265921u
#define ZC_CLDMS_BABYBEAR_G        31u
#define ZC_CLDMS_BABYBEAR_TWO_ADIC 27u

/* KoalaBear: p = 127 * 2^24 + 1 = 2130706433 < 2^31, primitive root g = 3 */
#define ZC_CLDMS_KOALABEAR_P        2130706433u
#define ZC_CLDMS_KOALABEAR_G        3u
#define ZC_CLDMS_KOALABEAR_TWO_ADIC 24u

static inline bool zc_cldms_is_pow2_u32(uint32_t x) {
    return (x != 0u) && ((x & (x - 1u)) == 0u);
}

static inline bool zc_cldms_is_pow2_size(size_t x) {
    return (x != 0u) && ((x & (x - 1u)) == 0u);
}

static inline uint32_t zc_cldms_i64_mod_p(int64_t val, uint32_t p) {
    int64_t pm = (int64_t)p;
    int64_t rem = val % pm;
    if (rem < 0) {
        rem += pm;
    }
    return (uint32_t)rem;
}

/* ============================================================================
 * PILLAR A — Chamber-Conditioned Tropical-Ring DBSP (ZcTropDbspLayer)
 * ============================================================================
 *
 * State invariants for every neuron i in [0, m):
 *   1. z[i]     = sum_{j=0}^{n-1} W[i, j] * x[j]
 *   2. sigma[i] in {0, 1}
 *   3. s[i]     = (2 * sigma[i] - 1) * z[i] >= 0   (Farkas chamber slack)
 *   4. y[i]     = sigma[i] ? z[i] : 0 = max(0, z[i])
 *
 * Note: z[i] = (2 * sigma[i] - 1) * s[i] always holds because (2*sigma - 1)^2 = 1.
 */

typedef struct {
    uint32_t      m;
    uint32_t      n;
    const int8_t *w;      /* Row-major weights [m * n], caller-owned */
    const int8_t *w_t;    /* Optional col-major transpose [n * m], caller-owned or NULL */
    int64_t      *z;      /* Pre-activation state [m], caller-owned */
    uint8_t      *sigma;  /* Active tropical chamber [m] in {0, 1}, caller-owned */
    int64_t      *s;      /* Farkas slack [m] >= 0, caller-owned */
    int64_t      *y;      /* ReLU output [m] = max(0, z[i]), caller-owned */
    uint64_t      total_steps;
    uint64_t      wall_crossings;
    uint64_t      intrachamber_updates;
} ZcTropDbspLayer;

/* Helper: transpose row-major W[m * n] into col-major W_t[n * m] (0 malloc). */
static inline int zc_trop_dbsp_transpose_w(
    const int8_t *w_row_major,
    int8_t       *w_col_major,
    uint32_t      m,
    uint32_t      n
) {
    uint32_t i;
    uint32_t j;
    if ((w_row_major == NULL) || (w_col_major == NULL) || (m == 0u) || (n == 0u)) {
        return ZC_CLDMS_ERR_ARG;
    }
    for (i = 0u; i < m; ++i) {
        const int8_t *row = w_row_major + ((size_t)i * (size_t)n);
        for (j = 0u; j < n; ++j) {
            w_col_major[(size_t)j * (size_t)m + (size_t)i] = row[j];
        }
    }
    return ZC_CLDMS_OK;
}

/* Reference dense ReLU(W * x) over exact int64_t. */
static inline int zc_trop_dense_relu_ref(
    const int8_t  *w,
    const int64_t *x,
    int64_t       *y_out,
    uint32_t       m,
    uint32_t       n
) {
    uint32_t i;
    uint32_t j;
    if ((w == NULL) || (x == NULL) || (y_out == NULL) || (m == 0u) || (n == 0u)) {
        return ZC_CLDMS_ERR_ARG;
    }
    for (i = 0u; i < m; ++i) {
        const int8_t *row = w + ((size_t)i * (size_t)n);
        int64_t acc = 0;
        for (j = 0u; j < n; ++j) {
            acc += (int64_t)row[j] * x[j];
        }
        y_out[i] = (acc > 0) ? acc : 0;
    }
    return ZC_CLDMS_OK;
}

/* Initialize a Tropical-Ring DBSP layer from initial dense input x[n]. */
static inline int zc_trop_dbsp_init(
    ZcTropDbspLayer *layer,
    uint32_t         m,
    uint32_t         n,
    const int8_t    *w,
    const int64_t   *x_init,
    int64_t         *z_buf,
    uint8_t         *sigma_buf,
    int64_t         *s_buf,
    int64_t         *y_buf
) {
    uint32_t i;
    uint32_t j;
    if ((layer == NULL) || (w == NULL) || (x_init == NULL) ||
        (z_buf == NULL) || (sigma_buf == NULL) || (s_buf == NULL) || (y_buf == NULL) ||
        (m == 0u) || (n == 0u)) {
        return ZC_CLDMS_ERR_ARG;
    }

    layer->m                    = m;
    layer->n                    = n;
    layer->w                    = w;
    layer->w_t                  = NULL;
    layer->z                    = z_buf;
    layer->sigma                = sigma_buf;
    layer->s                    = s_buf;
    layer->y                    = y_buf;
    layer->total_steps          = 0u;
    layer->wall_crossings       = 0u;
    layer->intrachamber_updates = 0u;

    for (i = 0u; i < m; ++i) {
        const int8_t *row = w + ((size_t)i * (size_t)n);
        int64_t acc = 0;
        for (j = 0u; j < n; ++j) {
            acc += (int64_t)row[j] * x_init[j];
        }
        z_buf[i] = acc;
        if (acc >= 0) {
            sigma_buf[i] = 1u;
            s_buf[i]     = acc;
            y_buf[i]     = acc;
        } else {
            sigma_buf[i] = 0u;
            s_buf[i]     = -acc;
            y_buf[i]     = 0;
        }
    }
    return ZC_CLDMS_OK;
}

/* Optionally attach pre-transposed col-major W_t[n * m] for contiguous sparse steps. */
static inline int zc_trop_dbsp_attach_col_major(
    ZcTropDbspLayer *layer,
    const int8_t    *w_col_major
) {
    if (layer == NULL) {
        return ZC_CLDMS_ERR_ARG;
    }
    layer->w_t = w_col_major;
    return ZC_CLDMS_OK;
}

/*
 * Chamber-conditioned incremental step given sparse input deltas (idx[k], dx[k]).
 * Supports duplicate indices in idx[] and zero-nnz no-op steps.
 * Strictly 0 heap allocations.
 */
static inline int zc_trop_dbsp_step_sparse(
    ZcTropDbspLayer *layer,
    const uint32_t  *idx,
    const int64_t   *dx,
    uint32_t         nnz
) {
    uint32_t i;
    uint32_t k;
    uint64_t step_crossings = 0u;
    uint64_t step_intra     = 0u;

    if (layer == NULL) {
        return ZC_CLDMS_ERR_ARG;
    }
    if ((nnz > 0u) && ((idx == NULL) || (dx == NULL))) {
        return ZC_CLDMS_ERR_ARG;
    }
    for (k = 0u; k < nnz; ++k) {
        if (idx[k] >= layer->n) {
            return ZC_CLDMS_ERR_BOUNDS;
        }
    }

    layer->total_steps += 1u;
    if (nnz == 0u) {
        layer->intrachamber_updates += (uint64_t)layer->m;
        return ZC_CLDMS_OK;
    }

    if (layer->w_t != NULL) {
        /* Contiguous column-major accumulation into z[0..m-1]. */
        const uint32_t m = layer->m;
        int64_t *z_arr   = layer->z;
        uint8_t *sig_arr = layer->sigma;
        int64_t *s_arr   = layer->s;
        int64_t *y_arr   = layer->y;

        for (k = 0u; k < nnz; ++k) {
            const int8_t *col = layer->w_t + ((size_t)idx[k] * (size_t)m);
            const int64_t d   = dx[k];
            if (d == 0) {
                continue;
            }
            for (i = 0u; i < m; ++i) {
                z_arr[i] += (int64_t)col[i] * d;
            }
        }

        /* Chamber slack certification & exact wall-crossing resolution. */
        for (i = 0u; i < m; ++i) {
            uint8_t sig    = sig_arr[i];
            int64_t s_cur  = s_arr[i];
            int64_t z_old  = (sig != 0u) ? s_cur : -s_cur;
            int64_t z_new  = z_arr[i];
            int64_t dz     = z_new - z_old;
            int64_t s_try  = (sig != 0u) ? (s_cur + dz) : (s_cur - dz);

            if (s_try >= 0) {
                /* Intra-chamber: pure linear ring homomorphism */
                if (sig != 0u) {
                    y_arr[i] += dz;
                }
                s_arr[i] = s_try;
                step_intra += 1u;
            } else {
                /* Wall-crossing: flip chamber, reflect Farkas slack, hinge output */
                sig ^= 1u;
                sig_arr[i] = sig;
                s_arr[i]   = -s_try;
                y_arr[i]   = (sig != 0u) ? z_new : 0;
                step_crossings += 1u;
            }
        }
    } else {
        /* Row-major fallback path (no transpose required). */
        const uint32_t m = layer->m;
        const uint32_t n = layer->n;
        int64_t *z_arr   = layer->z;
        uint8_t *sig_arr = layer->sigma;
        int64_t *s_arr   = layer->s;
        int64_t *y_arr   = layer->y;

        for (i = 0u; i < m; ++i) {
            const int8_t *row = layer->w + ((size_t)i * (size_t)n);
            int64_t dz = 0;
            uint8_t sig;
            int64_t s_try;

            for (k = 0u; k < nnz; ++k) {
                dz += (int64_t)row[idx[k]] * dx[k];
            }
            z_arr[i] += dz;
            sig   = sig_arr[i];
            s_try = (sig != 0u) ? (s_arr[i] + dz) : (s_arr[i] - dz);

            if (s_try >= 0) {
                if (sig != 0u) {
                    y_arr[i] += dz;
                }
                s_arr[i] = s_try;
                step_intra += 1u;
            } else {
                sig ^= 1u;
                sig_arr[i] = sig;
                s_arr[i]   = -s_try;
                y_arr[i]   = (sig != 0u) ? z_arr[i] : 0;
                step_crossings += 1u;
            }
        }
    }

    layer->wall_crossings       += step_crossings;
    layer->intrachamber_updates += step_intra;
    return ZC_CLDMS_OK;
}

/* ============================================================================
 * PILLAR B — Adelic 3-Place Silicon Arithmetic (ZcAdelicRing)
 * ============================================================================ */

/* --- B.1: 2-adic Hensel-Newton Inverses (mod 2^32 and mod 2^64) --- */

/*
 * Computes inv such that (odd_val * inv) == 1 (mod 2^32) using 5-step
 * Newton-Hensel quadratic lifting: x_{k+1} = x_k * (2 - a * x_k).
 * Returns 0 if odd_val is even.
 */
static inline uint32_t zc_odd_inv_u32(uint32_t odd_val) {
    uint32_t inv;
    if ((odd_val & 1u) == 0u) {
        return 0u;
    }
    /* odd_val * 1 == 1 (mod 2^1); 5 quadratic steps lift precision 1->2->4->8->16->32 bits. */
    inv = 1u;
    inv = inv * (2u - odd_val * inv);
    inv = inv * (2u - odd_val * inv);
    inv = inv * (2u - odd_val * inv);
    inv = inv * (2u - odd_val * inv);
    inv = inv * (2u - odd_val * inv);
    return inv;
}

/*
 * Computes inv such that (odd_val * inv) == 1 (mod 2^64) using 5-step
 * Newton-Hensel lifting starting from inv = odd_val (since odd^2 == 1 mod 8,
 * precision lifts 3->6->12->24->48->96 >= 64 bits).
 * Returns 0 if odd_val is even.
 */
static inline uint64_t zc_odd_inv_u64(uint64_t odd_val) {
    uint64_t inv;
    if ((odd_val & 1ULL) == 0ULL) {
        return 0ULL;
    }
    inv = odd_val;
    inv = inv * (2ULL - odd_val * inv);
    inv = inv * (2ULL - odd_val * inv);
    inv = inv * (2ULL - odd_val * inv);
    inv = inv * (2ULL - odd_val * inv);
    inv = inv * (2ULL - odd_val * inv);
    return inv;
}

/* Coprime SRAM Stride forward & 2-adic inverse recovery over power-of-2 ring size. */
static inline uint32_t zc_coprime_stride_fwd(
    uint32_t logical_idx,
    uint32_t odd_stride,
    uint32_t ring_pow2
) {
    return (logical_idx * odd_stride) & (ring_pow2 - 1u);
}

static inline uint32_t zc_coprime_stride_inv(
    uint32_t phys_idx,
    uint32_t odd_stride_inv_u32,
    uint32_t ring_pow2
) {
    return (phys_idx * odd_stride_inv_u32) & (ring_pow2 - 1u);
}

/* --- B.2: 32-bit Montgomery Arithmetic (R = 2^32, p < 2^31, ZERO __int128) --- */

typedef struct {
    uint32_t p;          /* Odd prime modulus < 2^31 */
    uint32_t g;          /* Primitive root modulo p */
    uint32_t two_adicity;/* Max k such that 2^k | (p - 1) */
    uint32_t p_inv;      /* p * p_inv == 1 (mod 2^32) via 2-adic Hensel */
    uint32_t p_neg_inv;  /* p * p_neg_inv == -1 (mod 2^32) */
    uint32_t r_mod_p;    /* 2^32 mod p (Montgomery representation of 1) */
    uint32_t r2_mod_p;   /* (2^32)^2 mod p (conversion factor to Montgomery) */
} ZcMont32Ctx;

static inline int zc_mont32_init(
    ZcMont32Ctx *ctx,
    uint32_t     p,
    uint32_t     g,
    uint32_t     two_adicity
) {
    uint32_t p_inv;
    uint32_t r_mod_p;
    uint32_t r2_mod_p;
    if ((ctx == NULL) || (p < 3u) || ((p & 1u) == 0u) || (p >= 0x80000000u)) {
        return ZC_CLDMS_ERR_ARG;
    }
    p_inv    = zc_odd_inv_u32(p);
    /* Cold setup only: compute R mod p and R^2 mod p once outside hot loops. */
    r_mod_p  = (uint32_t)((1ULL << 32) % (uint64_t)p);
    r2_mod_p = (uint32_t)(((uint64_t)r_mod_p * (uint64_t)r_mod_p) % (uint64_t)p);

    ctx->p           = p;
    ctx->g           = g;
    ctx->two_adicity = two_adicity;
    ctx->p_inv       = p_inv;
    ctx->p_neg_inv   = (uint32_t)(0u - p_inv);
    ctx->r_mod_p     = r_mod_p;
    ctx->r2_mod_p    = r2_mod_p;
    return ZC_CLDMS_OK;
}

static inline int zc_mont32_init_babybear(ZcMont32Ctx *ctx) {
    return zc_mont32_init(
        ctx,
        ZC_CLDMS_BABYBEAR_P,
        ZC_CLDMS_BABYBEAR_G,
        ZC_CLDMS_BABYBEAR_TWO_ADIC
    );
}

static inline int zc_mont32_init_koalabear(ZcMont32Ctx *ctx) {
    return zc_mont32_init(
        ctx,
        ZC_CLDMS_KOALABEAR_P,
        ZC_CLDMS_KOALABEAR_G,
        ZC_CLDMS_KOALABEAR_TWO_ADIC
    );
}

/*
 * Montgomery reduction: computes t * R^{-1} mod p for t < p * 2^32.
 * Strictly 0 hardware divisions or modulo instructions.
 * Safe against uint64_t overflow because p < 2^31 => t + m*p < 2*p*2^32 < 2^64.
 */
static inline uint32_t zc_mont32_reduce(const ZcMont32Ctx *ctx, uint64_t t) {
    uint32_t m = (uint32_t)t * ctx->p_neg_inv;
    uint64_t u = (t + ((uint64_t)m * (uint64_t)ctx->p)) >> 32;
    uint32_t r = (uint32_t)u;
    return (r >= ctx->p) ? (r - ctx->p) : r;
}

static inline uint32_t zc_mont32_mul(
    const ZcMont32Ctx *ctx,
    uint32_t           a,
    uint32_t           b
) {
    return zc_mont32_reduce(ctx, (uint64_t)a * (uint64_t)b);
}

static inline uint32_t zc_mont32_add(
    const ZcMont32Ctx *ctx,
    uint32_t           a,
    uint32_t           b
) {
    uint32_t sum = a + b;
    return (sum >= ctx->p) ? (sum - ctx->p) : sum;
}

static inline uint32_t zc_mont32_sub(
    const ZcMont32Ctx *ctx,
    uint32_t           a,
    uint32_t           b
) {
    return (a >= b) ? (a - b) : (a + ctx->p - b);
}

static inline uint32_t zc_mont32_to(const ZcMont32Ctx *ctx, uint32_t a) {
    return zc_mont32_mul(ctx, a, ctx->r2_mod_p);
}

static inline uint32_t zc_mont32_from(const ZcMont32Ctx *ctx, uint32_t a_mont) {
    return zc_mont32_reduce(ctx, (uint64_t)a_mont);
}

static inline uint32_t zc_mont32_pow(
    const ZcMont32Ctx *ctx,
    uint32_t           base_mont,
    uint32_t           exp
) {
    uint32_t res = ctx->r_mod_p; /* Montgomery 1 */
    uint32_t cur = base_mont;
    while (exp > 0u) {
        if ((exp & 1u) != 0u) {
            res = zc_mont32_mul(ctx, res, cur);
        }
        cur = zc_mont32_mul(ctx, cur, cur);
        exp >>= 1u;
    }
    return res;
}

static inline uint32_t zc_mont32_inv(const ZcMont32Ctx *ctx, uint32_t a_mont) {
    /* Fermat's Little Theorem: a^(p - 2) == a^(-1) mod p */
    return zc_mont32_pow(ctx, a_mont, ctx->p - 2u);
}

/* --- B.3: XOR-Involution SRAM Bank Swizzling (0 padding, conflict-free) --- */

static inline uint32_t zc_xor_swizzle(
    uint32_t row,
    uint32_t col,
    uint32_t bank_count
) {
    return col ^ (row & (bank_count - 1u));
}

static inline uint32_t zc_xor_unswizzle(
    uint32_t row,
    uint32_t phys_col,
    uint32_t bank_count
) {
    return phys_col ^ (row & (bank_count - 1u));
}

/* --- B.4: Cyclic & Negacyclic NTT over BabyBear / KoalaBear (0 malloc) --- */

/* Required caller-provided uint32_t scratch elements for NTT convolution of size n. */
static inline size_t zc_ntt_scratch_u32s(uint32_t n) {
    return (size_t)n * 3u;
}

static inline void zc_ntt_bit_reverse_permute(uint32_t *a, uint32_t n) {
    uint32_t i;
    uint32_t j = 0u;
    for (i = 1u; i < n; ++i) {
        uint32_t bit = n >> 1u;
        while ((j & bit) != 0u) {
            j ^= bit;
            bit >>= 1u;
        }
        j ^= bit;
        if (i < j) {
            uint32_t tmp = a[i];
            a[i] = a[j];
            a[j] = tmp;
        }
    }
}

/*
 * In-place radix-2 Cooley-Tukey NTT over standard-form elements in [0, p),
 * using Montgomery-form root `root_mont = omega * R mod p` where omega^n == 1.
 * `tw_scratch` must have capacity at least `n / 2` uint32_t elements.
 *
 * Algebraic invariant: since each butterfly multiplies by w_mont = w * R mod p,
 * `mont_mul(x, w_mont) = x * (w * R) * R^{-1} = x * w mod p`, preserving
 * standard form with ZERO domain conversion overhead.
 */
static inline void zc_ntt_core_radix2(
    const ZcMont32Ctx *ctx,
    uint32_t          *a,
    uint32_t           n,
    uint32_t           root_mont,
    uint32_t          *tw_scratch
) {
    uint32_t len;
    zc_ntt_bit_reverse_permute(a, n);

    for (len = 2u; len <= n; len <<= 1u) {
        uint32_t half = len >> 1u;
        uint32_t step_exp = n / len;
        uint32_t wlen_mont = zc_mont32_pow(ctx, root_mont, step_exp);
        uint32_t w_cur = ctx->r_mod_p; /* Montgomery 1 */
        uint32_t i;
        uint32_t j;

        /* Precompute half stage twiddles once per stage (total N - 1 muls). */
        for (j = 0u; j < half; ++j) {
            tw_scratch[j] = w_cur;
            w_cur = zc_mont32_mul(ctx, w_cur, wlen_mont);
        }

        for (i = 0u; i < n; i += len) {
            uint32_t *lo = a + i;
            uint32_t *hi = lo + half;
            for (j = 0u; j < half; ++j) {
                uint32_t u = lo[j];
                uint32_t v = zc_mont32_mul(ctx, hi[j], tw_scratch[j]);
                lo[j] = zc_mont32_add(ctx, u, v);
                hi[j] = zc_mont32_sub(ctx, u, v);
            }
        }
    }
}

/* Validate N is a power of 2 supported by the prime's 2-adicity. */
static inline int zc_ntt_check_size(
    const ZcMont32Ctx *ctx,
    uint32_t           n,
    bool               negacyclic
) {
    uint32_t log2_n = 0u;
    uint32_t tmp = n;
    if ((ctx == NULL) || !zc_cldms_is_pow2_u32(n)) {
        return ZC_CLDMS_ERR_SIZE;
    }
    while (tmp > 1u) {
        tmp >>= 1u;
        log2_n += 1u;
    }
    if (negacyclic) {
        if ((log2_n + 1u) > ctx->two_adicity) {
            return ZC_CLDMS_ERR_SIZE;
        }
    } else {
        if (log2_n > ctx->two_adicity) {
            return ZC_CLDMS_ERR_SIZE;
        }
    }
    return ZC_CLDMS_OK;
}

/*
 * Exact cyclic convolution in Z_p[X]/(X^N - 1) via Montgomery NTT.
 * Inputs `a[n]`, `b[n]` must be canonical elements in [0, p).
 * `scratch` must have length >= zc_ntt_scratch_u32s(n) == 3 * n.
 */
static inline int zc_ntt_cyclic_convolve(
    const ZcMont32Ctx *ctx,
    const uint32_t    *a,
    const uint32_t    *b,
    uint32_t          *out,
    uint32_t           n,
    uint32_t          *scratch,
    size_t             scratch_u32s
) {
    int rc;
    uint32_t *a_buf;
    uint32_t *b_buf;
    uint32_t *tw_buf;
    uint32_t g_mont;
    uint32_t omega_mont;
    uint32_t omega_inv_mont;
    uint32_t n_mont;
    uint32_t n_inv_mont;
    uint32_t scale_r2;
    uint32_t i;

    if ((ctx == NULL) || (a == NULL) || (b == NULL) || (out == NULL) || (scratch == NULL)) {
        return ZC_CLDMS_ERR_ARG;
    }
    rc = zc_ntt_check_size(ctx, n, false);
    if (rc != ZC_CLDMS_OK) {
        return rc;
    }
    if (scratch_u32s < zc_ntt_scratch_u32s(n)) {
        return ZC_CLDMS_ERR_SCRATCH;
    }
    if (n == 1u) {
        out[0] = zc_mont32_mul(ctx, zc_mont32_mul(ctx, a[0], b[0]), ctx->r2_mod_p);
        return ZC_CLDMS_OK;
    }

    a_buf  = scratch;
    b_buf  = scratch + n;
    tw_buf = scratch + ((size_t)n * 2u);
    memcpy(a_buf, a, (size_t)n * sizeof(uint32_t));
    memcpy(b_buf, b, (size_t)n * sizeof(uint32_t));

    g_mont         = zc_mont32_to(ctx, ctx->g);
    omega_mont     = zc_mont32_pow(ctx, g_mont, (ctx->p - 1u) / n);
    omega_inv_mont = zc_mont32_pow(ctx, omega_mont, n - 1u);

    /* Forward NTTs (standard -> standard) */
    zc_ntt_core_radix2(ctx, a_buf, n, omega_mont, tw_buf);
    zc_ntt_core_radix2(ctx, b_buf, n, omega_mont, tw_buf);

    /* Pointwise product: produces A[i] * B[i] * R^{-1} mod p */
    for (i = 0u; i < n; ++i) {
        a_buf[i] = zc_mont32_mul(ctx, a_buf[i], b_buf[i]);
    }

    /* Inverse NTT: produces N * (a * b)[i] * R^{-1} mod p */
    zc_ntt_core_radix2(ctx, a_buf, n, omega_inv_mont, tw_buf);

    /*
     * Final scale by (N^{-1} * R^2 mod p):
     *   mont_mul(N * conv * R^{-1}, N^{-1} * R^2) = conv mod p!
     */
    n_mont     = zc_mont32_to(ctx, n);
    n_inv_mont = zc_mont32_inv(ctx, n_mont);                  /* N^{-1} * R mod p */
    scale_r2   = zc_mont32_mul(ctx, n_inv_mont, ctx->r2_mod_p);/* N^{-1} * R^2 mod p */
    for (i = 0u; i < n; ++i) {
        out[i] = zc_mont32_mul(ctx, a_buf[i], scale_r2);
    }
    return ZC_CLDMS_OK;
}

/*
 * Exact negacyclic convolution in Z_p[X]/(X^N + 1) via twisted Montgomery NTT.
 * Uses primitive 2N-th root psi (psi^N == -1 mod p, psi^2 == omega mod p).
 * `scratch` must have length >= zc_ntt_scratch_u32s(n) == 3 * n.
 */
static inline int zc_ntt_negacyclic_convolve(
    const ZcMont32Ctx *ctx,
    const uint32_t    *a,
    const uint32_t    *b,
    uint32_t          *out,
    uint32_t           n,
    uint32_t          *scratch,
    size_t             scratch_u32s
) {
    int rc;
    uint32_t *a_buf;
    uint32_t *b_buf;
    uint32_t *tw_buf;
    uint32_t g_mont;
    uint32_t psi_mont;
    uint32_t psi_inv_mont;
    uint32_t omega_mont;
    uint32_t omega_inv_mont;
    uint32_t psi_cur;
    uint32_t n_mont;
    uint32_t n_inv_mont;
    uint32_t scale_cur;
    uint32_t i;

    if ((ctx == NULL) || (a == NULL) || (b == NULL) || (out == NULL) || (scratch == NULL)) {
        return ZC_CLDMS_ERR_ARG;
    }
    rc = zc_ntt_check_size(ctx, n, true);
    if (rc != ZC_CLDMS_OK) {
        return rc;
    }
    if (scratch_u32s < zc_ntt_scratch_u32s(n)) {
        return ZC_CLDMS_ERR_SCRATCH;
    }
    if (n == 1u) {
        out[0] = zc_mont32_mul(ctx, zc_mont32_mul(ctx, a[0], b[0]), ctx->r2_mod_p);
        return ZC_CLDMS_OK;
    }

    a_buf  = scratch;
    b_buf  = scratch + n;
    tw_buf = scratch + ((size_t)n * 2u);

    g_mont         = zc_mont32_to(ctx, ctx->g);
    psi_mont       = zc_mont32_pow(ctx, g_mont, (ctx->p - 1u) / (2u * n));
    psi_inv_mont   = zc_mont32_inv(ctx, psi_mont);
    omega_mont     = zc_mont32_mul(ctx, psi_mont, psi_mont);
    omega_inv_mont = zc_mont32_mul(ctx, psi_inv_mont, psi_inv_mont);

    /* Twist inputs: a_buf[i] = a[i] * psi^i, b_buf[i] = b[i] * psi^i */
    psi_cur = ctx->r_mod_p; /* psi^0 * R */
    for (i = 0u; i < n; ++i) {
        a_buf[i] = zc_mont32_mul(ctx, a[i], psi_cur);
        b_buf[i] = zc_mont32_mul(ctx, b[i], psi_cur);
        psi_cur  = zc_mont32_mul(ctx, psi_cur, psi_mont);
    }

    /* Cyclic NTT of twisted inputs */
    zc_ntt_core_radix2(ctx, a_buf, n, omega_mont, tw_buf);
    zc_ntt_core_radix2(ctx, b_buf, n, omega_mont, tw_buf);

    /* Pointwise multiply */
    for (i = 0u; i < n; ++i) {
        a_buf[i] = zc_mont32_mul(ctx, a_buf[i], b_buf[i]);
    }

    /* Inverse cyclic NTT */
    zc_ntt_core_radix2(ctx, a_buf, n, omega_inv_mont, tw_buf);

    /* Fused untwist + N^{-1} scaling: scale_cur = N^{-1} * psi^{-i} * R^2 mod p */
    n_mont     = zc_mont32_to(ctx, n);
    n_inv_mont = zc_mont32_inv(ctx, n_mont);
    scale_cur  = zc_mont32_mul(ctx, n_inv_mont, ctx->r2_mod_p);
    for (i = 0u; i < n; ++i) {
        out[i]    = zc_mont32_mul(ctx, a_buf[i], scale_cur);
        scale_cur = zc_mont32_mul(ctx, scale_cur, psi_inv_mont);
    }
    return ZC_CLDMS_OK;
}

/* O(N^2) exact schoolbook cyclic convolution (mod X^N - 1) for reference & benchmarking. */
static inline int zc_ntt_schoolbook_cyclic(
    const ZcMont32Ctx *ctx,
    const uint32_t    *a,
    const uint32_t    *b,
    uint32_t          *out,
    uint32_t           n
) {
    uint32_t i;
    uint32_t j;
    if ((ctx == NULL) || (a == NULL) || (b == NULL) || (out == NULL) || (n == 0u)) {
        return ZC_CLDMS_ERR_ARG;
    }
    memset(out, 0, (size_t)n * sizeof(uint32_t));
    for (i = 0u; i < n; ++i) {
        uint32_t ai_mont = zc_mont32_to(ctx, a[i]);
        for (j = 0u; j < n; ++j) {
            uint32_t prod = zc_mont32_mul(ctx, ai_mont, b[j]);
            uint32_t k = i + j;
            if (k >= n) {
                k -= n;
            }
            out[k] = zc_mont32_add(ctx, out[k], prod);
        }
    }
    return ZC_CLDMS_OK;
}

/* O(N^2) exact schoolbook negacyclic convolution (mod X^N + 1) for reference & benchmarking. */
static inline int zc_ntt_schoolbook_negacyclic(
    const ZcMont32Ctx *ctx,
    const uint32_t    *a,
    const uint32_t    *b,
    uint32_t          *out,
    uint32_t           n
) {
    uint32_t i;
    uint32_t j;
    if ((ctx == NULL) || (a == NULL) || (b == NULL) || (out == NULL) || (n == 0u)) {
        return ZC_CLDMS_ERR_ARG;
    }
    memset(out, 0, (size_t)n * sizeof(uint32_t));
    for (i = 0u; i < n; ++i) {
        uint32_t ai_mont = zc_mont32_to(ctx, a[i]);
        for (j = 0u; j < n; ++j) {
            uint32_t prod = zc_mont32_mul(ctx, ai_mont, b[j]);
            uint32_t k = i + j;
            if (k < n) {
                out[k] = zc_mont32_add(ctx, out[k], prod);
            } else {
                out[k - n] = zc_mont32_sub(ctx, out[k - n], prod);
            }
        }
    }
    return ZC_CLDMS_OK;
}

/* --- B.5: 0-Mul Walsh-Hadamard Transform (zc_wht_i64) --- */

/*
 * In-place exact O(N log N) Walsh-Hadamard Transform over int64_t.
 * Strictly 0 multiplications (pure add/sub butterflies).
 * Satisfies:
 *   - Involution: WHT(WHT(x))[i] == (int64_t)n * x[i]
 *   - Parseval:   sum(WHT(x)^2)  == n * sum(x^2)
 */
static inline int zc_wht_i64(int64_t *data, size_t n) {
    size_t half;
    if ((data == NULL) || !zc_cldms_is_pow2_size(n)) {
        return ZC_CLDMS_ERR_SIZE;
    }
    for (half = 1u; half < n; half <<= 1u) {
        size_t step = half << 1u;
        size_t i;
        for (i = 0u; i < n; i += step) {
            int64_t *lo = data + i;
            int64_t *hi = lo + half;
            size_t j;
            for (j = 0u; j < half; ++j) {
                int64_t u = lo[j];
                int64_t v = hi[j];
                lo[j] = u + v;
                hi[j] = u - v;
            }
        }
    }
    return ZC_CLDMS_OK;
}

/* ============================================================================
 * PILLAR C — Dual-RNS Keyed Homomorphic PolyMAC + ZcRingDelta +
 *            Unified DBSP Leibniz / IVC Bilinear Folding
 * ============================================================================ */

typedef struct {
    uint32_t tag_p1; /* BabyBear (p1 = 2013265921) evaluation */
    uint32_t tag_p2; /* KoalaBear (p2 = 2130706433) evaluation */
} ZcPolyMacTag;

typedef struct {
    ZcMont32Ctx m1;
    ZcMont32Ctx m2;
    uint32_t    k1_mont; /* Key k1 * R mod p1 */
    uint32_t    k2_mont; /* Key k2 * R mod p2 */
} ZcPolyMacCtx;

typedef struct {
    uint32_t idx;
    int64_t  delta;
} ZcRingDelta;

static inline int zc_polymac_init(
    ZcPolyMacCtx *ctx,
    uint32_t      key1,
    uint32_t      key2
) {
    uint32_t k1;
    uint32_t k2;
    if (ctx == NULL) {
        return ZC_CLDMS_ERR_ARG;
    }
    (void)zc_mont32_init_babybear(&ctx->m1);
    (void)zc_mont32_init_koalabear(&ctx->m2);

    k1 = key1 % ctx->m1.p;
    if (k1 == 0u) {
        k1 = 1u;
    }
    k2 = key2 % ctx->m2.p;
    if (k2 == 0u) {
        k2 = 1u;
    }
    ctx->k1_mont = zc_mont32_to(&ctx->m1, k1);
    ctx->k2_mont = zc_mont32_to(&ctx->m2, k2);
    return ZC_CLDMS_OK;
}

static inline ZcPolyMacTag zc_polymac_tag_zero(void) {
    ZcPolyMacTag t;
    t.tag_p1 = 0u;
    t.tag_p2 = 0u;
    return t;
}

static inline bool zc_polymac_tag_equal(ZcPolyMacTag a, ZcPolyMacTag b) {
    return (a.tag_p1 == b.tag_p1) && (a.tag_p2 == b.tag_p2);
}

static inline ZcPolyMacTag zc_polymac_tag_add(
    const ZcPolyMacCtx *ctx,
    ZcPolyMacTag        a,
    ZcPolyMacTag        b
) {
    ZcPolyMacTag out;
    out.tag_p1 = zc_mont32_add(&ctx->m1, a.tag_p1, b.tag_p1);
    out.tag_p2 = zc_mont32_add(&ctx->m2, a.tag_p2, b.tag_p2);
    return out;
}

static inline ZcPolyMacTag zc_polymac_tag_sub(
    const ZcPolyMacCtx *ctx,
    ZcPolyMacTag        a,
    ZcPolyMacTag        b
) {
    ZcPolyMacTag out;
    out.tag_p1 = zc_mont32_sub(&ctx->m1, a.tag_p1, b.tag_p1);
    out.tag_p2 = zc_mont32_sub(&ctx->m2, a.tag_p2, b.tag_p2);
    return out;
}

/* Precompute k1^j * R mod p1 and k2^j * R mod p2 into caller buffers for O(1) sparse updates. */
static inline int zc_polymac_precompute_pows(
    const ZcPolyMacCtx *ctx,
    uint32_t           *k1_pows_mont,
    uint32_t           *k2_pows_mont,
    size_t              len
) {
    uint32_t c1;
    uint32_t c2;
    size_t j;
    if ((ctx == NULL) || (k1_pows_mont == NULL) || (k2_pows_mont == NULL)) {
        return ZC_CLDMS_ERR_ARG;
    }
    c1 = ctx->m1.r_mod_p;
    c2 = ctx->m2.r_mod_p;
    for (j = 0u; j < len; ++j) {
        k1_pows_mont[j] = c1;
        k2_pows_mont[j] = c2;
        c1 = zc_mont32_mul(&ctx->m1, c1, ctx->k1_mont);
        c2 = zc_mont32_mul(&ctx->m2, c2, ctx->k2_mont);
    }
    return ZC_CLDMS_OK;
}

/*
 * Full keyed PolyMAC evaluation via Horner's rule:
 *   H_k(v) = (sum_{j=0}^{len-1} v[j] * k1^j mod p1,
 *             sum_{j=0}^{len-1} v[j] * k2^j mod p2)
 */
static inline ZcPolyMacTag zc_polymac_eval_i64(
    const ZcPolyMacCtx *ctx,
    const int64_t      *v,
    size_t              len
) {
    uint32_t acc1 = 0u;
    uint32_t acc2 = 0u;
    size_t j;
    ZcPolyMacTag out;

    if ((ctx == NULL) || (v == NULL) || (len == 0u)) {
        return zc_polymac_tag_zero();
    }
    j = len;
    while (j > 0u) {
        uint32_t v1;
        uint32_t v2;
        j -= 1u;
        v1 = zc_cldms_i64_mod_p(v[j], ctx->m1.p);
        v2 = zc_cldms_i64_mod_p(v[j], ctx->m2.p);
        acc1 = zc_mont32_add(&ctx->m1, zc_mont32_mul(&ctx->m1, acc1, ctx->k1_mont), v1);
        acc2 = zc_mont32_add(&ctx->m2, zc_mont32_mul(&ctx->m2, acc2, ctx->k2_mont), v2);
    }
    out.tag_p1 = acc1;
    out.tag_p2 = acc2;
    return out;
}

/*
 * Fast full keyed PolyMAC evaluation over canonical uint32_t values in [0, min(p1,p2)).
 * Strictly ZERO hardware division/modulo in the inner loop!
 */
static inline ZcPolyMacTag zc_polymac_eval_u32_canon(
    const ZcPolyMacCtx *ctx,
    const uint32_t     *v,
    size_t              len
) {
    uint32_t acc1 = 0u;
    uint32_t acc2 = 0u;
    size_t j;
    ZcPolyMacTag out;

    if ((ctx == NULL) || (v == NULL) || (len == 0u)) {
        return zc_polymac_tag_zero();
    }
    j = len;
    while (j > 0u) {
        uint32_t vj;
        j -= 1u;
        vj   = v[j];
        acc1 = zc_mont32_add(&ctx->m1, zc_mont32_mul(&ctx->m1, acc1, ctx->k1_mont), vj);
        acc2 = zc_mont32_add(&ctx->m2, zc_mont32_mul(&ctx->m2, acc2, ctx->k2_mont), vj);
    }
    out.tag_p1 = acc1;
    out.tag_p2 = acc2;
    return out;
}

/*
 * Evaluate a contiguous shard v_shard[0..shard_len-1] located at global offset
 * `start_idx`: returns sum_{t=0}^{shard_len-1} v_shard[t] * k^(start_idx + t) mod p.
 * Arbitrary shard partitions summed in ANY order reproduce H_k(full) bit-for-bit!
 */
static inline ZcPolyMacTag zc_polymac_eval_shard_i64(
    const ZcPolyMacCtx *ctx,
    const int64_t      *v_shard,
    uint32_t            start_idx,
    size_t              shard_len
) {
    ZcPolyMacTag local_tag;
    uint32_t shift1_mont;
    uint32_t shift2_mont;
    ZcPolyMacTag out;

    if ((ctx == NULL) || (v_shard == NULL) || (shard_len == 0u)) {
        return zc_polymac_tag_zero();
    }
    local_tag   = zc_polymac_eval_i64(ctx, v_shard, shard_len);
    shift1_mont = zc_mont32_pow(&ctx->m1, ctx->k1_mont, start_idx);
    shift2_mont = zc_mont32_pow(&ctx->m2, ctx->k2_mont, start_idx);
    out.tag_p1  = zc_mont32_mul(&ctx->m1, local_tag.tag_p1, shift1_mont);
    out.tag_p2  = zc_mont32_mul(&ctx->m2, local_tag.tag_p2, shift2_mont);
    return out;
}

/*
 * Incremental sparse delta update on an existing PolyMAC tag:
 *   H_k(v + delta) = H_k(v) + sum_{t=0}^{nnz-1} dv[t] * k^{idx[t]} mod p.
 * If k1_pows_mont & k2_pows_mont are non-NULL (length >= max_idx + 1), uses O(1)
 * lookup; otherwise computes k^{idx[t]} on the fly via Montgomery exponentiation.
 */
static inline int zc_polymac_update_sparse_i64(
    const ZcPolyMacCtx *ctx,
    ZcPolyMacTag       *tag,
    const uint32_t     *idx,
    const int64_t      *dv,
    size_t              nnz,
    const uint32_t     *k1_pows_mont_opt,
    const uint32_t     *k2_pows_mont_opt,
    size_t              pows_len
) {
    uint32_t acc1;
    uint32_t acc2;
    size_t t;

    if ((ctx == NULL) || (tag == NULL)) {
        return ZC_CLDMS_ERR_ARG;
    }
    if ((nnz > 0u) && ((idx == NULL) || (dv == NULL))) {
        return ZC_CLDMS_ERR_ARG;
    }
    acc1 = tag->tag_p1;
    acc2 = tag->tag_p2;

    if ((k1_pows_mont_opt != NULL) && (k2_pows_mont_opt != NULL)) {
        for (t = 0u; t < nnz; ++t) {
            uint32_t pos = idx[t];
            uint32_t d1;
            uint32_t d2;
            if ((size_t)pos >= pows_len) {
                return ZC_CLDMS_ERR_BOUNDS;
            }
            d1 = zc_cldms_i64_mod_p(dv[t], ctx->m1.p);
            d2 = zc_cldms_i64_mod_p(dv[t], ctx->m2.p);
            acc1 = zc_mont32_add(&ctx->m1, acc1, zc_mont32_mul(&ctx->m1, d1, k1_pows_mont_opt[pos]));
            acc2 = zc_mont32_add(&ctx->m2, acc2, zc_mont32_mul(&ctx->m2, d2, k2_pows_mont_opt[pos]));
        }
    } else {
        for (t = 0u; t < nnz; ++t) {
            uint32_t pos = idx[t];
            uint32_t d1  = zc_cldms_i64_mod_p(dv[t], ctx->m1.p);
            uint32_t d2  = zc_cldms_i64_mod_p(dv[t], ctx->m2.p);
            uint32_t p1m = zc_mont32_pow(&ctx->m1, ctx->k1_mont, pos);
            uint32_t p2m = zc_mont32_pow(&ctx->m2, ctx->k2_mont, pos);
            acc1 = zc_mont32_add(&ctx->m1, acc1, zc_mont32_mul(&ctx->m1, d1, p1m));
            acc2 = zc_mont32_add(&ctx->m2, acc2, zc_mont32_mul(&ctx->m2, d2, p2m));
        }
    }

    tag->tag_p1 = acc1;
    tag->tag_p2 = acc2;
    return ZC_CLDMS_OK;
}

/* Systematic ZcRingDelta batch application onto a PolyMAC tag. */
static inline int zc_polymac_apply_ring_deltas(
    const ZcPolyMacCtx *ctx,
    ZcPolyMacTag       *tag,
    const ZcRingDelta  *deltas,
    size_t              count,
    const uint32_t     *k1_pows_mont_opt,
    const uint32_t     *k2_pows_mont_opt,
    size_t              pows_len
) {
    uint32_t acc1;
    uint32_t acc2;
    size_t t;

    if ((ctx == NULL) || (tag == NULL)) {
        return ZC_CLDMS_ERR_ARG;
    }
    if ((count > 0u) && (deltas == NULL)) {
        return ZC_CLDMS_ERR_ARG;
    }
    acc1 = tag->tag_p1;
    acc2 = tag->tag_p2;

    for (t = 0u; t < count; ++t) {
        uint32_t pos = deltas[t].idx;
        uint32_t d1  = zc_cldms_i64_mod_p(deltas[t].delta, ctx->m1.p);
        uint32_t d2  = zc_cldms_i64_mod_p(deltas[t].delta, ctx->m2.p);
        uint32_t p1m;
        uint32_t p2m;

        if ((k1_pows_mont_opt != NULL) && (k2_pows_mont_opt != NULL)) {
            if ((size_t)pos >= pows_len) {
                return ZC_CLDMS_ERR_BOUNDS;
            }
            p1m = k1_pows_mont_opt[pos];
            p2m = k2_pows_mont_opt[pos];
        } else {
            p1m = zc_mont32_pow(&ctx->m1, ctx->k1_mont, pos);
            p2m = zc_mont32_pow(&ctx->m2, ctx->k2_mont, pos);
        }
        acc1 = zc_mont32_add(&ctx->m1, acc1, zc_mont32_mul(&ctx->m1, d1, p1m));
        acc2 = zc_mont32_add(&ctx->m2, acc2, zc_mont32_mul(&ctx->m2, d2, p2m));
    }

    tag->tag_p1 = acc1;
    tag->tag_p2 = acc2;
    return ZC_CLDMS_OK;
}

/*
 * Unified DBSP Leibniz / Nova & LatticeFold IVC Bilinear Folding verifier:
 *   (a + r * da) * (b + r * db) == a*b + r*(a*db + da*b) + r^2*(da*db) (mod p)
 *
 * Special cases:
 *   - r = 1: exact DBSP Leibniz delta-join rule!
 *   - arbitrary Fiat-Shamir r in F_p: exact Nova / LatticeFold IVC cross-term fold!
 * All inputs must be canonical elements in [0, ctx->p).
 */
static inline bool zc_cldms_bilinear_fold_verify(
    const ZcMont32Ctx *ctx,
    uint32_t           a,
    uint32_t           da,
    uint32_t           b,
    uint32_t           db,
    uint32_t           r,
    uint32_t          *out_lhs,
    uint32_t          *out_rhs
) {
    uint32_t a_m;
    uint32_t da_m;
    uint32_t b_m;
    uint32_t db_m;
    uint32_t r_m;
    uint32_t r2_m;
    uint32_t fold_a_m;
    uint32_t fold_b_m;
    uint32_t lhs_m;
    uint32_t ab_m;
    uint32_t cross_m;
    uint32_t quad_m;
    uint32_t rhs_m;
    uint32_t lhs;
    uint32_t rhs;

    if (ctx == NULL) {
        return false;
    }

    a_m  = zc_mont32_to(ctx, a);
    da_m = zc_mont32_to(ctx, da);
    b_m  = zc_mont32_to(ctx, b);
    db_m = zc_mont32_to(ctx, db);
    r_m  = zc_mont32_to(ctx, r);
    r2_m = zc_mont32_mul(ctx, r_m, r_m);

    fold_a_m = zc_mont32_add(ctx, a_m, zc_mont32_mul(ctx, r_m, da_m));
    fold_b_m = zc_mont32_add(ctx, b_m, zc_mont32_mul(ctx, r_m, db_m));
    lhs_m    = zc_mont32_mul(ctx, fold_a_m, fold_b_m);

    ab_m    = zc_mont32_mul(ctx, a_m, b_m);
    cross_m = zc_mont32_add(ctx, zc_mont32_mul(ctx, a_m, db_m), zc_mont32_mul(ctx, da_m, b_m));
    quad_m  = zc_mont32_mul(ctx, da_m, db_m);
    rhs_m   = zc_mont32_add(
        ctx,
        zc_mont32_add(ctx, ab_m, zc_mont32_mul(ctx, r_m, cross_m)),
        zc_mont32_mul(ctx, r2_m, quad_m)
    );

    lhs = zc_mont32_from(ctx, lhs_m);
    rhs = zc_mont32_from(ctx, rhs_m);
    if (out_lhs != NULL) {
        *out_lhs = lhs;
    }
    if (out_rhs != NULL) {
        *out_rhs = rhs;
    }
    return lhs == rhs;
}

/* Vector inner-product bilinear fold verifier over F_p. */
static inline bool zc_cldms_bilinear_dot_fold_verify(
    const ZcMont32Ctx *ctx,
    const uint32_t    *a,
    const uint32_t    *da,
    const uint32_t    *b,
    const uint32_t    *db,
    size_t             len,
    uint32_t           r,
    uint32_t          *out_lhs,
    uint32_t          *out_rhs
) {
    uint32_t r_m;
    uint32_t r2_m;
    uint32_t lhs_m   = 0u;
    uint32_t ab_m    = 0u;
    uint32_t cross_m = 0u;
    uint32_t quad_m  = 0u;
    uint32_t rhs_m;
    uint32_t lhs;
    uint32_t rhs;
    size_t i;

    if ((ctx == NULL) || ((len > 0u) && ((a == NULL) || (da == NULL) || (b == NULL) || (db == NULL)))) {
        return false;
    }

    r_m  = zc_mont32_to(ctx, r);
    r2_m = zc_mont32_mul(ctx, r_m, r_m);

    for (i = 0u; i < len; ++i) {
        uint32_t a_m  = zc_mont32_to(ctx, a[i]);
        uint32_t da_m = zc_mont32_to(ctx, da[i]);
        uint32_t b_m  = zc_mont32_to(ctx, b[i]);
        uint32_t db_m = zc_mont32_to(ctx, db[i]);
        uint32_t fa_m = zc_mont32_add(ctx, a_m, zc_mont32_mul(ctx, r_m, da_m));
        uint32_t fb_m = zc_mont32_add(ctx, b_m, zc_mont32_mul(ctx, r_m, db_m));

        lhs_m   = zc_mont32_add(ctx, lhs_m, zc_mont32_mul(ctx, fa_m, fb_m));
        ab_m    = zc_mont32_add(ctx, ab_m, zc_mont32_mul(ctx, a_m, b_m));
        cross_m = zc_mont32_add(
            ctx,
            cross_m,
            zc_mont32_add(ctx, zc_mont32_mul(ctx, a_m, db_m), zc_mont32_mul(ctx, da_m, b_m))
        );
        quad_m  = zc_mont32_add(ctx, quad_m, zc_mont32_mul(ctx, da_m, db_m));
    }

    rhs_m = zc_mont32_add(
        ctx,
        zc_mont32_add(ctx, ab_m, zc_mont32_mul(ctx, r_m, cross_m)),
        zc_mont32_mul(ctx, r2_m, quad_m)
    );
    lhs = zc_mont32_from(ctx, lhs_m);
    rhs = zc_mont32_from(ctx, rhs_m);
    if (out_lhs != NULL) {
        *out_lhs = lhs;
    }
    if (out_rhs != NULL) {
        *out_rhs = rhs;
    }
    return lhs == rhs;
}

/* ============================================================================
 * PILLAR D (Wave 2) — Signed Plantard Modular Multiplication & NTT Butterfly
 *
 * Constant-time 32-bit/RISC-V friendly modular multiplication for signed 16-bit
 * lattice cryptography (e.g. ML-KEM / Kyber q = 3329) using ONLY 32-bit
 * multiplies (ZERO 64-bit multiplies, ZERO division, ZERO branches!).
 *
 * Certified by `lean4/ZcvidHwFabricV2Cert.lean` (signed Plantard congruence).
 * ============================================================================ */

#define ZC_CLDMS_KYBER_Q        3329u
#define ZC_CLDMS_PLANTARD_ALPHA 1u

typedef struct ZcPlantard16Ctx {
    uint16_t q;       /* Odd modulus in [3 .. 16383] (e.g. Kyber q = 3329) */
    uint32_t q_inv32; /* q * q_inv32 == 1 (mod 2^32) via 2-adic Hensel */
    uint32_t alpha;   /* Shift margin alpha = 1 (2^alpha = 2) */
} ZcPlantard16Ctx;

static inline int zc_plantard16_init(ZcPlantard16Ctx *ctx, uint16_t q) {
    if (ctx == NULL || q < 3u || (q & 1u) == 0u || q > 16383u) {
        return ZC_CLDMS_ERR_ARG;
    }
    ctx->q       = q;
    ctx->q_inv32 = zc_odd_inv_u32((uint32_t)q);
    ctx->alpha   = ZC_CLDMS_PLANTARD_ALPHA;
    return ZC_CLDMS_OK;
}

/*
 * Precompute 32-bit Plantard twiddle factor for signed operand `b`:
 *   c = centered residue of (-b * 2^32) mod q in [-(q-1)/2, +(q-1)/2]
 *   b_plant = (uint32_t)(int32_t)c * q_inv32 (mod 2^32)
 * Cold setup only; hot path `zc_plantard_mul_i16` uses zero 64-bit math.
 */
static inline uint32_t zc_plantard16_precompute_factor(
    const ZcPlantard16Ctx *ctx,
    int16_t                b
) {
    int64_t q64 = (int64_t)ctx->q;
    int64_t r2_mod_q = (int64_t)((UINT64_C(1) << 32u) % (uint64_t)ctx->q);
    int64_t prod = -((int64_t)b * r2_mod_q);
    int64_t rem = prod % q64;
    if (rem < 0) {
        rem += q64;
    }
    if (rem > (q64 / 2)) {
        rem -= q64;
    }
    return (uint32_t)(int32_t)rem * ctx->q_inv32;
}

/*
 * Constant-time Signed Plantard Modular Multiplication (32-bit only!):
 * Given `a` in [-32768, 32767] and precomputed `b_plant = precompute_factor(ctx, b)`,
 * returns `r` in [-(q+1)/2, +(q+1)/2] satisfying:
 *   r == a * b (mod q)
 * Uses strictly two 32-bit multiplies, zero 64-bit multiplies, zero branches, zero UB.
 */
static inline int16_t zc_plantard_mul_i16(
    const ZcPlantard16Ctx *ctx,
    int16_t                a,
    uint32_t               b_plant
) {
    uint32_t prod = (uint32_t)(int32_t)a * b_plant;
    uint16_t hi_u = (uint16_t)(prod >> 16u);
    int16_t  hi_s = 0;
    int32_t  h_adj;
    int32_t  num;
    int32_t  bias;
    uint32_t shifted;
    int32_t  res;

    memcpy(&hi_s, &hi_u, sizeof(hi_s));
    h_adj   = (int32_t)hi_s + (int32_t)(1u << ctx->alpha);
    num     = h_adj * (int32_t)ctx->q;
    /* Exact branchless floor(num / 2^16) using non-negative shift bias q * 2^16 */
    bias    = (int32_t)ctx->q * 65536;
    shifted = ((uint32_t)(num + bias)) >> 16u;
    res     = (int32_t)shifted - (int32_t)ctx->q;
    return (int16_t)res;
}

/* Constant-time Cooley-Tukey NTT butterfly using signed Plantard multiplication. */
static inline void zc_plantard_ntt_butterfly(
    const ZcPlantard16Ctx *ctx,
    int16_t               *u,
    int16_t               *v,
    uint32_t               twiddle_plant
) {
    int16_t u_val = *u;
    int16_t t     = zc_plantard_mul_i16(ctx, *v, twiddle_plant);
    *u = (int16_t)(u_val + t);
    *v = (int16_t)(u_val - t);
}

/* Constant-time Gentleman-Sande INTT butterfly using signed Plantard multiplication. */
static inline void zc_plantard_intt_butterfly(
    const ZcPlantard16Ctx *ctx,
    int16_t               *u,
    int16_t               *v,
    uint32_t               twiddle_plant
) {
    int16_t u_val = *u;
    int16_t v_val = *v;
    *u = (int16_t)(u_val + v_val);
    *v = zc_plantard_mul_i16(ctx, (int16_t)(u_val - v_val), twiddle_plant);
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_CLDMS_H */
