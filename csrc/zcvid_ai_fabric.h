/*
 * zcvid_ai_fabric.h — ZC Flagship Fused Cross-Subsystem AI Runtime Fabric
 *
 * Strictly ISO C11 header-only library:
 *   - ZERO dynamic heap allocation (0 malloc/calloc/realloc/free)
 *   - ZERO <stdlib.h>, ZERO <math.h>, ZERO POSIX headers, ZERO __int128
 *   - Portable across Linux GCC/Clang, macOS ARM64 Clang, Windows MSVC/MinGW
 *   - Strict-aliasing & alignment safe under -O3 -Werror -Wpedantic -Wvla -Wshadow
 *     and ASan+UBSan (-fsanitize=address,undefined -fno-sanitize-recover=all)
 *
 * Fuses 5 verified ZC subsystems into 3 zero-malloc engines:
 *   Engine 1 (`ZcBitNetTropDbsp`):
 *     BitNet-1.58b (5 trits/byte = 1.6 bpw, 5x smaller than int8_t, 0 muls)
 *     x Chamber-Conditioned Tropical-Ring DBSP (Farkas slacks)
 *     x Incremental Dual-RNS Homomorphic PolyMAC (BabyBear + KoalaBear).
 *   Engine 2 (`ZcHybridSubBitMoe` + `ZcKvFp4Page`):
 *     Polymorphic Top-2 Hybrid Sub-1-Bit MoE FFN (`ZcLinearOp`: LittleBit-2
 *     0.25-0.50 bpw, BitNet-1.58b, FP4 E2M1, VQ05 + optional binary LoRA)
 *     + FP4 E2M1 Cold CoW KV-Page Compression (~4.5 bpw = 7.11x smaller,
 *     16-way CoW x FP4 = 113.8x > 110x KV RAM reduction) with fused NEON/scalar
 *     attention dot-product without full-page decompression.
 *   Engine 3 (`ZcQuorumDbspCluster`):
 *     11-replica deterministic replicated DBSP state cluster with live additive
 *     Dual-RNS PolyMAC + 1-instruction Quorum11 `(q_w & q_r) != 0` intersection
 *     witness verification across all 121x121 quorum pairs.
 *
 * Formally certified by `lean4/ZcvidInterconnectCert.lean` (pure Lean 4.36.0 Core).
 */

#ifndef ZCVID_AI_FABRIC_H
#define ZCVID_AI_FABRIC_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#include "zcvid_ai_infer.h"
#include "zcvid_subbit_codec.h"
#include "zcvid_cldms.h"
#include "zcvid_dbsp.h"
#include "zcvid_quorum_spectral.h"

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * Status Codes & Constants
 * ============================================================================ */

#define ZC_FABRIC_OK              0
#define ZC_FABRIC_ERR_ARG        (-1)
#define ZC_FABRIC_ERR_BOUNDS     (-2)
#define ZC_FABRIC_ERR_SCRATCH    (-3)
#define ZC_FABRIC_ERR_MISMATCH   (-4)
#define ZC_FABRIC_ERR_STATE      (-5)

#define ZC_FABRIC_CLUSTER_REPLICAS 11u
_Static_assert(ZC_FABRIC_CLUSTER_REPLICAS == ZC_QUORUM11_FULL_NODES,
               "Cluster replica count must match ZC_QUORUM11_FULL_NODES (11)");

/* ============================================================================
 * ENGINE 1: BitNet-1.58b x Chamber-Conditioned Tropical-Ring DBSP
 *           + Incremental Dual-RNS Homomorphic PolyMAC (`ZcBitNetTropDbsp`)
 *
 * 100% Exact Integer Arithmetic (0 floats, 0 multiplications in weight updates).
 * ============================================================================ */

typedef struct ZcBitNetTropDbsp ZcBitNetTropDbsp;
struct ZcBitNetTropDbsp {
    ZcBitNet158Matrix w_row;          /* Row-major BitNet-1.58b [m x n], 1.6 bpw */
    const uint8_t    *w_col_packed;   /* Optional col-major [n x col_bytes] or NULL */
    uint32_t          col_bytes;      /* (m + 4u) / 5u */
    uint32_t          m;              /* Output neurons */
    uint32_t          n;              /* Input features */
    int64_t          *z;              /* Exact pre-activations [m], caller-owned */
    uint8_t          *sigma;          /* Tropical chamber [m] in {0, 1}, caller-owned */
    int64_t          *s;              /* Farkas slack [m] >= 0, caller-owned */
    int64_t          *y;              /* ReLU output [m] = max(0, z[i]), caller-owned */
    ZcPolyMacCtx      pmac_ctx;       /* Dual-RNS BabyBear + KoalaBear PolyMAC ctx */
    ZcPolyMacTag      y_tag;          /* Live authenticated PolyMAC tag over y[0..m-1] */
    const uint32_t   *k1_pows;        /* Optional precomputed k1^i * R mod p1 [m] */
    const uint32_t   *k2_pows;        /* Optional precomputed k2^i * R mod p2 [m] */
    uint64_t          total_steps;
    uint64_t          wall_crossings;
    uint64_t          intrachamber_updates;
    uint64_t          changed_outputs_last;
    uint64_t          changed_outputs_total;
};

static inline uint32_t zc_bitnet_trop_col_bytes(uint32_t m) {
    return zc_bitnet158_row_bytes(m);
}

static inline size_t zc_bitnet_trop_weight_bytes(uint32_t m, uint32_t n) {
    return (size_t)m * (size_t)zc_bitnet158_row_bytes(n);
}

/* Exact ternary apply: trit in {-1, 0, +1}, 0 multiplications! */
static inline int64_t zc_bitnet_trop_trit_apply_i64(int8_t trit, int64_t val) {
    if (trit > 0) {
        return val;
    }
    if (trit < 0) {
        return -val;
    }
    return 0;
}

/* Pack row-major int8_t ternary weights {-1, 0, +1} [m x n] into BitNet-1.58b. */
static inline int zc_bitnet_trop_pack_row_major(
    const int8_t *w_i8,
    uint32_t      m,
    uint32_t      n,
    uint8_t      *out_packed
) {
    uint32_t i;
    uint32_t rbytes;
    if ((w_i8 == NULL) || (out_packed == NULL) || (m == 0u) || (n == 0u)) {
        return ZC_FABRIC_ERR_ARG;
    }
    rbytes = zc_bitnet158_row_bytes(n);
    for (i = 0u; i < m; ++i) {
        const int8_t *src = w_i8 + ((size_t)i * (size_t)n);
        uint8_t *dst = out_packed + ((size_t)i * (size_t)rbytes);
        uint32_t b;
        for (b = 0u; b < rbytes; ++b) {
            uint32_t base = b * 5u;
            int8_t w5[5] = { 0, 0, 0, 0, 0 };
            uint32_t lane;
            for (lane = 0u; lane < 5u; ++lane) {
                uint32_t j = base + lane;
                if (j < n) {
                    w5[lane] = src[j];
                }
            }
            dst[b] = zc_bitnet158_pack_ternary5(w5[0], w5[1], w5[2], w5[3], w5[4]);
        }
    }
    return ZC_FABRIC_OK;
}

/* Pack column-major BitNet-1.58b [n x col_bytes] from row-major int8_t [m x n]. */
static inline int zc_bitnet_trop_pack_col_major(
    const int8_t *w_i8,
    uint32_t      m,
    uint32_t      n,
    uint8_t      *out_col_packed
) {
    uint32_t j;
    uint32_t cbytes;
    if ((w_i8 == NULL) || (out_col_packed == NULL) || (m == 0u) || (n == 0u)) {
        return ZC_FABRIC_ERR_ARG;
    }
    cbytes = zc_bitnet_trop_col_bytes(m);
    for (j = 0u; j < n; ++j) {
        uint8_t *dst = out_col_packed + ((size_t)j * (size_t)cbytes);
        uint32_t b;
        for (b = 0u; b < cbytes; ++b) {
            uint32_t base = b * 5u;
            int8_t w5[5] = { 0, 0, 0, 0, 0 };
            uint32_t lane;
            for (lane = 0u; lane < 5u; ++lane) {
                uint32_t i = base + lane;
                if (i < m) {
                    w5[lane] = w_i8[(size_t)i * (size_t)n + (size_t)j];
                }
            }
            dst[b] = zc_bitnet158_pack_ternary5(w5[0], w5[1], w5[2], w5[3], w5[4]);
        }
    }
    return ZC_FABRIC_OK;
}

/* Reference exact integer dense ReLU(W_bitnet158 * x), 0 multiplications! */
static inline int zc_bitnet_trop_dense_relu_ref(
    const ZcBitNet158Matrix *w_row,
    const int64_t           *x,
    int64_t                 *y_out
) {
    uint32_t i;
    uint32_t full_bytes;
    uint32_t rem;
    if ((w_row == NULL) || (w_row->packed == NULL) || (x == NULL) || (y_out == NULL) ||
        (w_row->rows == 0u) || (w_row->cols == 0u)) {
        return ZC_FABRIC_ERR_ARG;
    }
    full_bytes = w_row->cols / 5u;
    rem = w_row->cols % 5u;

    for (i = 0u; i < w_row->rows; ++i) {
        const uint8_t *prow = w_row->packed + ((size_t)i * (size_t)w_row->row_bytes);
        int64_t acc = 0;
        uint32_t b;
        for (b = 0u; b < full_bytes; ++b) {
            const int8_t *t5 = zc_bitnet158_lut_row(prow[b]);
            uint32_t base = b * 5u;
            acc += zc_bitnet_trop_trit_apply_i64(t5[0], x[base + 0u]);
            acc += zc_bitnet_trop_trit_apply_i64(t5[1], x[base + 1u]);
            acc += zc_bitnet_trop_trit_apply_i64(t5[2], x[base + 2u]);
            acc += zc_bitnet_trop_trit_apply_i64(t5[3], x[base + 3u]);
            acc += zc_bitnet_trop_trit_apply_i64(t5[4], x[base + 4u]);
        }
        if (rem != 0u) {
            const int8_t *t5 = zc_bitnet158_lut_row(prow[full_bytes]);
            uint32_t base = full_bytes * 5u;
            uint32_t lane;
            for (lane = 0u; lane < rem; ++lane) {
                acc += zc_bitnet_trop_trit_apply_i64(t5[lane], x[base + lane]);
            }
        }
        y_out[i] = (acc > 0) ? acc : 0;
    }
    return ZC_FABRIC_OK;
}

/* Initialize BitNet-1.58b Tropical-Ring DBSP layer + live PolyMAC commitment. */
static inline int zc_bitnet_trop_init(
    ZcBitNetTropDbsp        *layer,
    const ZcBitNet158Matrix *w_row,
    const int64_t           *x_init,
    int64_t                 *z_buf,
    uint8_t                 *sigma_buf,
    int64_t                 *s_buf,
    int64_t                 *y_buf,
    uint32_t                 polymac_key1,
    uint32_t                 polymac_key2
) {
    uint32_t i;
    uint32_t full_bytes;
    uint32_t rem;
    if ((layer == NULL) || (w_row == NULL) || (w_row->packed == NULL) || (x_init == NULL) ||
        (z_buf == NULL) || (sigma_buf == NULL) || (s_buf == NULL) || (y_buf == NULL) ||
        (w_row->rows == 0u) || (w_row->cols == 0u)) {
        return ZC_FABRIC_ERR_ARG;
    }

    layer->w_row                 = *w_row;
    layer->w_col_packed          = NULL;
    layer->col_bytes             = zc_bitnet_trop_col_bytes(w_row->rows);
    layer->m                     = w_row->rows;
    layer->n                     = w_row->cols;
    layer->z                     = z_buf;
    layer->sigma                 = sigma_buf;
    layer->s                     = s_buf;
    layer->y                     = y_buf;
    layer->k1_pows               = NULL;
    layer->k2_pows               = NULL;
    layer->total_steps           = 0u;
    layer->wall_crossings        = 0u;
    layer->intrachamber_updates  = 0u;
    layer->changed_outputs_last  = 0u;
    layer->changed_outputs_total = 0u;

    (void)zc_polymac_init(&layer->pmac_ctx, polymac_key1, polymac_key2);

    full_bytes = layer->n / 5u;
    rem = layer->n % 5u;

    for (i = 0u; i < layer->m; ++i) {
        const uint8_t *prow = w_row->packed + ((size_t)i * (size_t)w_row->row_bytes);
        int64_t acc = 0;
        uint32_t b;
        for (b = 0u; b < full_bytes; ++b) {
            const int8_t *t5 = zc_bitnet158_lut_row(prow[b]);
            uint32_t base = b * 5u;
            acc += zc_bitnet_trop_trit_apply_i64(t5[0], x_init[base + 0u]);
            acc += zc_bitnet_trop_trit_apply_i64(t5[1], x_init[base + 1u]);
            acc += zc_bitnet_trop_trit_apply_i64(t5[2], x_init[base + 2u]);
            acc += zc_bitnet_trop_trit_apply_i64(t5[3], x_init[base + 3u]);
            acc += zc_bitnet_trop_trit_apply_i64(t5[4], x_init[base + 4u]);
        }
        if (rem != 0u) {
            const int8_t *t5 = zc_bitnet158_lut_row(prow[full_bytes]);
            uint32_t base = full_bytes * 5u;
            uint32_t lane;
            for (lane = 0u; lane < rem; ++lane) {
                acc += zc_bitnet_trop_trit_apply_i64(t5[lane], x_init[base + lane]);
            }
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

    layer->y_tag = zc_polymac_eval_i64(&layer->pmac_ctx, y_buf, (size_t)layer->m);
    return ZC_FABRIC_OK;
}

/* Attach optional column-major BitNet-1.58b packed buffer for contiguous sparse steps. */
static inline int zc_bitnet_trop_attach_col_major(
    ZcBitNetTropDbsp *layer,
    const uint8_t    *w_col_packed
) {
    if (layer == NULL) {
        return ZC_FABRIC_ERR_ARG;
    }
    layer->w_col_packed = w_col_packed;
    return ZC_FABRIC_OK;
}

/* Precompute and attach PolyMAC key powers into caller buffers [m] for O(1) output updates. */
static inline int zc_bitnet_trop_attach_polymac_pows(
    ZcBitNetTropDbsp *layer,
    uint32_t         *k1_pows_buf,
    uint32_t         *k2_pows_buf
) {
    int rc;
    if ((layer == NULL) || (k1_pows_buf == NULL) || (k2_pows_buf == NULL)) {
        return ZC_FABRIC_ERR_ARG;
    }
    rc = zc_polymac_precompute_pows(&layer->pmac_ctx, k1_pows_buf, k2_pows_buf, (size_t)layer->m);
    if (rc != ZC_CLDMS_OK) {
        return ZC_FABRIC_ERR_ARG;
    }
    layer->k1_pows = k1_pows_buf;
    layer->k2_pows = k2_pows_buf;
    return ZC_FABRIC_OK;
}

/*
 * Incremental sparse delta step on BitNet-1.58b Tropical-Ring DBSP + PolyMAC:
 *   - Unpacks ONLY the touched columns `idx[0..nnz-1]` of BitNet-1.58b
 *     (pure add/sub, 0 multiplications!).
 *   - Updates `z`, Farkas slack `s`, chamber `sigma`, and `y = max(0, z)`.
 *   - Updates the authenticated Dual-RNS PolyMAC commitment `y_tag` in
 *     O(changed outputs) — untouched or inactive-chamber neurons cost 0 MAC work!
 */
static inline int zc_bitnet_trop_step_sparse(
    ZcBitNetTropDbsp *layer,
    const uint32_t   *idx,
    const int64_t    *dx,
    uint32_t          nnz
) {
    uint32_t i;
    uint32_t k;
    uint32_t m;
    uint32_t acc1;
    uint32_t acc2;
    bool     has_pows;
    uint64_t step_crossings = 0u;
    uint64_t step_intra     = 0u;
    uint64_t step_changed   = 0u;

    if (layer == NULL) {
        return ZC_FABRIC_ERR_ARG;
    }
    if ((nnz > 0u) && ((idx == NULL) || (dx == NULL))) {
        return ZC_FABRIC_ERR_ARG;
    }
    for (k = 0u; k < nnz; ++k) {
        if (idx[k] >= layer->n) {
            return ZC_FABRIC_ERR_BOUNDS;
        }
    }

    m = layer->m;
    layer->total_steps += 1u;
    if (nnz == 0u) {
        layer->intrachamber_updates += (uint64_t)m;
        layer->changed_outputs_last = 0u;
        return ZC_FABRIC_OK;
    }

    acc1 = layer->y_tag.tag_p1;
    acc2 = layer->y_tag.tag_p2;
    has_pows = (layer->k1_pows != NULL) && (layer->k2_pows != NULL);

    if (layer->w_col_packed != NULL) {
        /* Contiguous column-major BitNet-1.58b unpack: 0 muls, 0 branches per trit! */
        const uint32_t full_bytes = m / 5u;
        const uint32_t rem        = m % 5u;
        int64_t *z_arr            = layer->z;
        uint8_t *sig_arr          = layer->sigma;
        int64_t *s_arr            = layer->s;
        int64_t *y_arr            = layer->y;

        for (k = 0u; k < nnz; ++k) {
            const int64_t d = dx[k];
            const uint8_t *col;
            int64_t lut3[3];
            uint32_t b;
            if (d == 0) {
                continue;
            }
            lut3[0] = -d;
            lut3[1] = 0;
            lut3[2] = d;
            col = layer->w_col_packed + ((size_t)idx[k] * (size_t)layer->col_bytes);

            for (b = 0u; b < full_bytes; ++b) {
                const int8_t *t5 = zc_bitnet158_lut_row(col[b]);
                uint32_t base = b * 5u;
                z_arr[base + 0u] += lut3[(uint32_t)(t5[0] + 1)];
                z_arr[base + 1u] += lut3[(uint32_t)(t5[1] + 1)];
                z_arr[base + 2u] += lut3[(uint32_t)(t5[2] + 1)];
                z_arr[base + 3u] += lut3[(uint32_t)(t5[3] + 1)];
                z_arr[base + 4u] += lut3[(uint32_t)(t5[4] + 1)];
            }
            if (rem != 0u) {
                const int8_t *t5 = zc_bitnet158_lut_row(col[full_bytes]);
                uint32_t base = full_bytes * 5u;
                uint32_t lane;
                for (lane = 0u; lane < rem; ++lane) {
                    z_arr[base + lane] += lut3[(uint32_t)(t5[lane] + 1)];
                }
            }
        }

        /* Farkas chamber slack resolution + O(changed outputs) PolyMAC update. */
        for (i = 0u; i < m; ++i) {
            uint8_t sig   = sig_arr[i];
            int64_t s_cur = s_arr[i];
            int64_t z_old = (sig != 0u) ? s_cur : -s_cur;
            int64_t z_new = z_arr[i];
            int64_t dz    = z_new - z_old;
            int64_t s_try = (sig != 0u) ? (s_cur + dz) : (s_cur - dz);
            int64_t y_old = y_arr[i];
            int64_t dy;

            if (s_try >= 0) {
                if (sig != 0u) {
                    y_arr[i] = y_old + dz;
                }
                s_arr[i] = s_try;
                step_intra += 1u;
            } else {
                sig ^= 1u;
                sig_arr[i] = sig;
                s_arr[i]   = -s_try;
                y_arr[i]   = (sig != 0u) ? z_new : 0;
                step_crossings += 1u;
            }

            dy = y_arr[i] - y_old;
            if (dy != 0) {
                uint32_t d1 = zc_cldms_i64_mod_p(dy, layer->pmac_ctx.m1.p);
                uint32_t d2 = zc_cldms_i64_mod_p(dy, layer->pmac_ctx.m2.p);
                uint32_t p1m = has_pows
                    ? layer->k1_pows[i]
                    : zc_mont32_pow(&layer->pmac_ctx.m1, layer->pmac_ctx.k1_mont, i);
                uint32_t p2m = has_pows
                    ? layer->k2_pows[i]
                    : zc_mont32_pow(&layer->pmac_ctx.m2, layer->pmac_ctx.k2_mont, i);
                acc1 = zc_mont32_add(&layer->pmac_ctx.m1, acc1, zc_mont32_mul(&layer->pmac_ctx.m1, d1, p1m));
                acc2 = zc_mont32_add(&layer->pmac_ctx.m2, acc2, zc_mont32_mul(&layer->pmac_ctx.m2, d2, p2m));
                step_changed += 1u;
            }
        }
    } else {
        /* Row-major BitNet-1.58b fallback: unpacks only touched columns (0 muls). */
        const uint32_t rbytes = layer->w_row.row_bytes;
        int64_t *z_arr        = layer->z;
        uint8_t *sig_arr      = layer->sigma;
        int64_t *s_arr        = layer->s;
        int64_t *y_arr        = layer->y;

        for (i = 0u; i < m; ++i) {
            const uint8_t *prow = layer->w_row.packed + ((size_t)i * (size_t)rbytes);
            int64_t dz = 0;
            uint8_t sig;
            int64_t s_try;
            int64_t y_old;
            int64_t dy;

            for (k = 0u; k < nnz; ++k) {
                uint32_t col_j = idx[k];
                int8_t trit = zc_bitnet158_lut_row(prow[col_j / 5u])[col_j % 5u];
                dz += zc_bitnet_trop_trit_apply_i64(trit, dx[k]);
            }

            z_arr[i] += dz;
            sig   = sig_arr[i];
            s_try = (sig != 0u) ? (s_arr[i] + dz) : (s_arr[i] - dz);
            y_old = y_arr[i];

            if (s_try >= 0) {
                if (sig != 0u) {
                    y_arr[i] = y_old + dz;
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

            dy = y_arr[i] - y_old;
            if (dy != 0) {
                uint32_t d1 = zc_cldms_i64_mod_p(dy, layer->pmac_ctx.m1.p);
                uint32_t d2 = zc_cldms_i64_mod_p(dy, layer->pmac_ctx.m2.p);
                uint32_t p1m = has_pows
                    ? layer->k1_pows[i]
                    : zc_mont32_pow(&layer->pmac_ctx.m1, layer->pmac_ctx.k1_mont, i);
                uint32_t p2m = has_pows
                    ? layer->k2_pows[i]
                    : zc_mont32_pow(&layer->pmac_ctx.m2, layer->pmac_ctx.k2_mont, i);
                acc1 = zc_mont32_add(&layer->pmac_ctx.m1, acc1, zc_mont32_mul(&layer->pmac_ctx.m1, d1, p1m));
                acc2 = zc_mont32_add(&layer->pmac_ctx.m2, acc2, zc_mont32_mul(&layer->pmac_ctx.m2, d2, p2m));
                step_changed += 1u;
            }
        }
    }

    layer->y_tag.tag_p1          = acc1;
    layer->y_tag.tag_p2          = acc2;
    layer->wall_crossings       += step_crossings;
    layer->intrachamber_updates += step_intra;
    layer->changed_outputs_last  = step_changed;
    layer->changed_outputs_total += step_changed;
    return ZC_FABRIC_OK;
}

/* Re-evaluate PolyMAC over y[0..m-1] and verify bit-exact match against live y_tag. */
static inline bool zc_bitnet_trop_verify_polymac(const ZcBitNetTropDbsp *layer) {
    ZcPolyMacTag recomputed;
    if ((layer == NULL) || (layer->y == NULL)) {
        return false;
    }
    recomputed = zc_polymac_eval_i64(&layer->pmac_ctx, layer->y, (size_t)layer->m);
    return zc_polymac_tag_equal(recomputed, layer->y_tag);
}

/* Required uint64_t words for caller-owned stack/static placement of `ZcBitNetTropDbsp`. */
static inline size_t zc_bitnet_trop_state_u64s(void) {
    return (sizeof(ZcBitNetTropDbsp) + sizeof(uint64_t) - 1u) / sizeof(uint64_t);
}

/* Place a zeroed `ZcBitNetTropDbsp` inside an 8-byte-aligned caller uint64_t buffer. */
static inline ZcBitNetTropDbsp *zc_bitnet_trop_place_u64(uint64_t *buf, size_t buf_u64s) {
    _Static_assert(_Alignof(ZcBitNetTropDbsp) <= _Alignof(uint64_t),
                   "ZcBitNetTropDbsp alignment must fit in uint64_t");
    if ((buf == NULL) || (buf_u64s < zc_bitnet_trop_state_u64s())) {
        return NULL;
    }
    memset(buf, 0, sizeof(ZcBitNetTropDbsp));
    return (ZcBitNetTropDbsp *)(void *)buf;
}

/* Flat-buffer init wrapper (usable directly from ZC stdlib without cross-header struct args). */
static inline int zc_bitnet_trop_init_raw(
    ZcBitNetTropDbsp *layer,
    const uint8_t    *w_row_packed,
    uint32_t          m,
    uint32_t          n,
    const int64_t    *x_init,
    int64_t          *z_buf,
    uint8_t          *sigma_buf,
    int64_t          *s_buf,
    int64_t          *y_buf,
    uint32_t          polymac_key1,
    uint32_t          polymac_key2
) {
    ZcBitNet158Matrix mat;
    if ((w_row_packed == NULL) || (m == 0u) || (n == 0u)) {
        return ZC_FABRIC_ERR_ARG;
    }
    mat.packed    = w_row_packed;
    mat.row_scale = NULL;
    mat.rows      = m;
    mat.cols      = n;
    mat.row_bytes = zc_bitnet158_row_bytes(n);
    return zc_bitnet_trop_init(
        layer, &mat, x_init, z_buf, sigma_buf, s_buf, y_buf, polymac_key1, polymac_key2
    );
}

/* Flat-buffer dense reference wrapper (0 multiplications). */
static inline int zc_bitnet_trop_dense_relu_raw(
    const uint8_t *w_row_packed,
    uint32_t       m,
    uint32_t       n,
    const int64_t *x,
    int64_t       *y_out
) {
    ZcBitNet158Matrix mat;
    if ((w_row_packed == NULL) || (m == 0u) || (n == 0u)) {
        return ZC_FABRIC_ERR_ARG;
    }
    mat.packed    = w_row_packed;
    mat.row_scale = NULL;
    mat.rows      = m;
    mat.cols      = n;
    mat.row_bytes = zc_bitnet158_row_bytes(n);
    return zc_bitnet_trop_dense_relu_ref(&mat, x, y_out);
}

static inline uint32_t zc_bitnet_trop_tag_p1(const ZcBitNetTropDbsp *layer) {
    return (layer != NULL) ? layer->y_tag.tag_p1 : 0u;
}

static inline uint32_t zc_bitnet_trop_tag_p2(const ZcBitNetTropDbsp *layer) {
    return (layer != NULL) ? layer->y_tag.tag_p2 : 0u;
}

/* ============================================================================
 * ENGINE 2A: Polymorphic Hybrid Sub-1-Bit MoE FFN (`ZcHybridSubBitMoe`)
 *
 * Routes Top-2 of E experts where every projection is a polymorphic `ZcLinearOp`
 * (LittleBit-2 0.25-0.50 bpw, BitNet-1.58b, FP4 E2M1, VQ05 + optional binary LoRA).
 * ============================================================================ */

typedef struct ZcHybridSubBitExpert ZcHybridSubBitExpert;
struct ZcHybridSubBitExpert {
    ZcLinearOp w_gate; /* [hidden_dim x dim] */
    ZcLinearOp w_up;   /* [hidden_dim x dim] */
    ZcLinearOp w_down; /* [dim x hidden_dim] */
};

typedef struct ZcHybridSubBitMoe ZcHybridSubBitMoe;
struct ZcHybridSubBitMoe {
    uint32_t                    num_experts;
    uint32_t                    dim;
    uint32_t                    hidden_dim;
    const float                *router_w; /* [num_experts x dim] FP32 router */
    const ZcHybridSubBitExpert *experts;  /* [num_experts] polymorphic experts */
};

/* Exact physical storage bytes of any polymorphic `ZcLinearOp` (base + residual). */
static inline size_t zc_fabric_linear_op_storage_bytes(const ZcLinearOp *op) {
    size_t total = 0u;
    if (op == NULL) {
        return 0u;
    }
    switch (op->kind) {
    case ZC_OP_BITNET158:
        total += (size_t)op->base.bitnet158.rows * (size_t)op->base.bitnet158.row_bytes;
        total += (size_t)op->base.bitnet158.rows * sizeof(float);
        break;
    case ZC_OP_FP4_E2M1:
        total += (size_t)op->base.fp4.rows * (size_t)op->base.fp4.row_bytes;
        total += (size_t)op->base.fp4.rows * (size_t)op->base.fp4.num_blocks * sizeof(float);
        break;
    case ZC_OP_VQ05:
        total += (size_t)op->base.vq05.rows * (size_t)op->base.vq05.row_bytes;
        total += (size_t)op->base.vq05.rows * sizeof(float);
        break;
    case ZC_OP_LITTLEBIT:
        total += zc_littlebit_storage_bytes(&op->base.littlebit);
        break;
    default:
        break;
    }
    if (op->residual != NULL) {
        total += zc_littlebit_storage_bytes(op->residual);
    }
    return total;
}

/* Total physical expert weight bytes across all E experts (gate + up + down). */
static inline size_t zc_hybrid_moe_total_weight_bytes(const ZcHybridSubBitMoe *moe) {
    size_t total = 0u;
    uint32_t e;
    if ((moe == NULL) || (moe->experts == NULL)) {
        return 0u;
    }
    for (e = 0u; e < moe->num_experts; ++e) {
        total += zc_fabric_linear_op_storage_bytes(&moe->experts[e].w_gate);
        total += zc_fabric_linear_op_storage_bytes(&moe->experts[e].w_up);
        total += zc_fabric_linear_op_storage_bytes(&moe->experts[e].w_down);
    }
    return total;
}

/* Baseline `u4` (6.0 bpw) expert weight bytes for identical MoE dimensions. */
static inline size_t zc_hybrid_moe_u4_baseline_bytes(
    uint32_t num_experts,
    uint32_t dim,
    uint32_t hidden_dim
) {
    size_t gate_bytes = (size_t)hidden_dim * (size_t)zc_ai_u4_num_groups(dim) * sizeof(ZcU4Group);
    size_t down_bytes = (size_t)dim * (size_t)zc_ai_u4_num_groups(hidden_dim) * sizeof(ZcU4Group);
    return (size_t)num_experts * ((gate_bytes * 2u) + down_bytes);
}

/* Baseline FP32 (32.0 bpw) expert weight bytes for identical MoE dimensions. */
static inline size_t zc_hybrid_moe_fp32_baseline_bytes(
    uint32_t num_experts,
    uint32_t dim,
    uint32_t hidden_dim
) {
    return (size_t)num_experts * (size_t)3u * (size_t)dim * (size_t)hidden_dim * sizeof(float);
}

/* Required caller scratch floats for zero-malloc `zc_hybrid_moe_ffn`. */
static inline size_t zc_hybrid_moe_scratch_floats(const ZcHybridSubBitMoe *moe) {
    size_t max_op_scratch = 0u;
    uint32_t e;
    if ((moe == NULL) || (moe->experts == NULL)) {
        return 0u;
    }
    for (e = 0u; e < moe->num_experts; ++e) {
        size_t s0 = zc_linear_op_scratch_floats(&moe->experts[e].w_gate);
        size_t s1 = zc_linear_op_scratch_floats(&moe->experts[e].w_up);
        size_t s2 = zc_linear_op_scratch_floats(&moe->experts[e].w_down);
        if (s0 > max_op_scratch) { max_op_scratch = s0; }
        if (s1 > max_op_scratch) { max_op_scratch = s1; }
        if (s2 > max_op_scratch) { max_op_scratch = s2; }
    }
    return ((size_t)2u * (size_t)moe->hidden_dim)
         + ((size_t)2u * (size_t)moe->dim)
         + max_op_scratch;
}

/* Single polymorphic sub-1-bit SwiGLU expert FFN (zero malloc). */
static inline int zc_hybrid_swiglu_ffn(
    const ZcHybridSubBitExpert *expert,
    const float                *x,
    float                      *out,
    float                      *scratch,
    size_t                      scratch_len
) {
    uint32_t dim;
    uint32_t hidden_dim;
    size_t   op_req;
    size_t   s0;
    size_t   s1;
    size_t   s2;
    float   *gate_buf;
    float   *up_buf;
    float   *op_scratch;
    size_t   op_scratch_len;
    uint32_t i;
    int      rc;

    if ((expert == NULL) || (x == NULL) || (out == NULL) || (scratch == NULL)) {
        return ZC_FABRIC_ERR_ARG;
    }
    hidden_dim = expert->w_gate.rows;
    dim        = expert->w_gate.cols;
    if ((dim == 0u) || (hidden_dim == 0u) ||
        (expert->w_up.rows != hidden_dim) || (expert->w_up.cols != dim) ||
        (expert->w_down.rows != dim) || (expert->w_down.cols != hidden_dim)) {
        return ZC_FABRIC_ERR_BOUNDS;
    }

    s0 = zc_linear_op_scratch_floats(&expert->w_gate);
    s1 = zc_linear_op_scratch_floats(&expert->w_up);
    s2 = zc_linear_op_scratch_floats(&expert->w_down);
    op_req = s0;
    if (s1 > op_req) { op_req = s1; }
    if (s2 > op_req) { op_req = s2; }

    if (scratch_len < (((size_t)2u * (size_t)hidden_dim) + op_req)) {
        return ZC_FABRIC_ERR_SCRATCH;
    }

    gate_buf       = scratch;
    up_buf         = scratch + (size_t)hidden_dim;
    op_scratch     = scratch + ((size_t)2u * (size_t)hidden_dim);
    op_scratch_len = scratch_len - ((size_t)2u * (size_t)hidden_dim);

    rc = zc_linear_op_apply(&expert->w_gate, x, gate_buf, op_scratch, op_scratch_len);
    if (rc != ZC_SUBBIT_OK) {
        return rc;
    }
    rc = zc_linear_op_apply(&expert->w_up, x, up_buf, op_scratch, op_scratch_len);
    if (rc != ZC_SUBBIT_OK) {
        return rc;
    }

    for (i = 0u; i < hidden_dim; ++i) {
        float g   = gate_buf[i];
        float sig = 1.0f / (1.0f + zc_ai_expf(-g));
        gate_buf[i] = (g * sig) * up_buf[i];
    }

    rc = zc_linear_op_apply(&expert->w_down, gate_buf, out, op_scratch, op_scratch_len);
    if (rc != ZC_SUBBIT_OK) {
        return rc;
    }
    return ZC_FABRIC_OK;
}

/* Top-2 Sparse Polymorphic Hybrid Sub-1-Bit MoE FFN (zero malloc). */
static inline int zc_hybrid_moe_ffn(
    const ZcHybridSubBitMoe *moe,
    const float             *x,
    float                   *out,
    float                   *scratch,
    size_t                   scratch_len,
    ZcAiMoeRouteInfo        *out_route
) {
    float    router_logits[ZC_AI_MAX_EXPERTS];
    uint32_t e0 = 0u;
    uint32_t e1 = 1u;
    float    w0 = 0.0f;
    float    w1 = 0.0f;
    size_t   req;
    float   *y0;
    float   *y1;
    float   *ffn_scratch;
    size_t   ffn_scratch_len;
    uint32_t i;
    int      rc;

    if ((moe == NULL) || (x == NULL) || (out == NULL) || (scratch == NULL) ||
        (moe->router_w == NULL) || (moe->experts == NULL)) {
        return ZC_FABRIC_ERR_ARG;
    }
    if ((moe->num_experts < 2u) || (moe->num_experts > ZC_AI_MAX_EXPERTS) ||
        (moe->dim == 0u) || (moe->hidden_dim == 0u)) {
        return ZC_FABRIC_ERR_ARG;
    }

    req = zc_hybrid_moe_scratch_floats(moe);
    if (scratch_len < req) {
        return ZC_FABRIC_ERR_SCRATCH;
    }

    zc_ai_fp32_gemv(moe->router_w, x, router_logits, moe->num_experts, moe->dim);
    rc = (int)zc_ai_moe_top2_route(router_logits, moe->num_experts, &e0, &e1, &w0, &w1);
    if (rc != ZC_AI_OK) {
        return ZC_FABRIC_ERR_ARG;
    }

    y0              = scratch;
    y1              = scratch + (size_t)moe->dim;
    ffn_scratch     = scratch + ((size_t)2u * (size_t)moe->dim);
    ffn_scratch_len = scratch_len - ((size_t)2u * (size_t)moe->dim);

    rc = zc_hybrid_swiglu_ffn(&moe->experts[e0], x, y0, ffn_scratch, ffn_scratch_len);
    if (rc != ZC_FABRIC_OK) {
        return rc;
    }
    rc = zc_hybrid_swiglu_ffn(&moe->experts[e1], x, y1, ffn_scratch, ffn_scratch_len);
    if (rc != ZC_FABRIC_OK) {
        return rc;
    }

    for (i = 0u; i < moe->dim; ++i) {
        out[i] = (w0 * y0[i]) + (w1 * y1[i]);
    }

    if (out_route != NULL) {
        out_route->expert0 = e0;
        out_route->expert1 = e1;
        out_route->weight0 = w0;
        out_route->weight1 = w1;
    }
    return ZC_FABRIC_OK;
}

/* ============================================================================
 * ENGINE 2B: FP4 E2M1 Cold CoW KV-Page Compression (`ZcKvFp4Page`)
 *
 * Compresses frozen 16-token `ZcKvPool` prefix pages from FP32 (32.0 bpw) into
 * FP4 E2M1 + IEEE-754 FP16 32-elem block scales (exact 4.5 bpw = 7.11x smaller).
 * Combined with 16-way CoW prefix sharing: 16 x 7.11x = 113.78x (>110x) RAM reduction!
 * Runs fused FP4-key attention dot-product directly without decompressing the page.
 * ============================================================================ */

/* Portable strict-aliasing-safe IEEE-754 FP32 -> FP16 (0 <math.h>). */
static inline uint16_t zc_fabric_f32_to_f16(float x) {
    uint32_t bits = zc_ai_f32_to_bits(x);
    uint32_t sign = (bits >> 16u) & 0x8000u;
    int32_t  exp  = (int32_t)((bits >> 23u) & 0xFFu) - 127;
    uint32_t mant = bits & 0x007FFFFFu;

    if (exp == 128) {
        if (mant != 0u) {
            return 0u; /* NaN -> 0 safe fallback for scales */
        }
        return (uint16_t)(sign | 0x7BFFu); /* Clamp Inf to max finite f16 (65504) */
    }
    if (exp > 15) {
        return (uint16_t)(sign | 0x7BFFu);
    }
    if (exp >= -14) {
        uint32_t r = mant + 0x00000FFFu + ((mant >> 13u) & 1u);
        if (r >= 0x00800000u) {
            r = 0u;
            exp += 1;
            if (exp > 15) {
                return (uint16_t)(sign | 0x7BFFu);
            }
        }
        return (uint16_t)(sign | ((uint32_t)(exp + 15) << 10u) | (r >> 13u));
    }
    if (exp >= -24) {
        uint32_t m_full = mant | 0x00800000u;
        uint32_t shift  = (uint32_t)(-14 - exp) + 13u;
        uint32_t half_b = 1u << (shift - 1u);
        uint32_t sub    = (m_full + half_b) >> shift;
        return (uint16_t)(sign | sub);
    }
    return (uint16_t)sign;
}

/* Portable strict-aliasing-safe IEEE-754 FP16 -> FP32 (0 <math.h>). */
static inline float zc_fabric_f16_to_f32(uint16_t h) {
    uint32_t sign = ((uint32_t)h & 0x8000u) << 16u;
    uint32_t exp  = ((uint32_t)h >> 10u) & 0x1Fu;
    uint32_t mant = (uint32_t)h & 0x03FFu;

    if (exp == 0u) {
        int32_t e = -14;
        if (mant == 0u) {
            return zc_ai_bits_to_f32(sign);
        }
        while ((mant & 0x0400u) == 0u) {
            mant <<= 1u;
            e -= 1;
        }
        mant &= 0x03FFu;
        return zc_ai_bits_to_f32(sign | ((uint32_t)(e + 127) << 23u) | (mant << 13u));
    }
    if (exp == 31u) {
        return zc_ai_bits_to_f32(sign | 0x7F800000u | (mant << 13u));
    }
    return zc_ai_bits_to_f32(sign | ((exp + 112u) << 23u) | (mant << 13u));
}

typedef struct ZcKvFp4Page {
    uint8_t  *k_packed;     /* ZC_KV_PAGE_TOKENS * row_bytes bytes */
    uint16_t *k_scales_f16; /* ZC_KV_PAGE_TOKENS * num_blocks FP16 scales */
    uint8_t  *v_packed;     /* ZC_KV_PAGE_TOKENS * row_bytes bytes */
    uint16_t *v_scales_f16; /* ZC_KV_PAGE_TOKENS * num_blocks FP16 scales */
    uint32_t  kv_dim;
    uint32_t  row_bytes;    /* (kv_dim + 1u) / 2u */
    uint32_t  num_blocks;   /* (kv_dim + 31u) / 32u */
    uint32_t  valid_tokens; /* <= ZC_KV_PAGE_TOKENS (16) */
    uint32_t  refcnt;       /* CoW sharing count across forked sequences */
} ZcKvFp4Page;

/* Exact compressed payload bytes for one 16-token K+V FP4 E2M1 page (~4.5 bpw). */
static inline size_t zc_kv_fp4_page_data_bytes(uint32_t kv_dim) {
    size_t rbytes = (size_t)zc_fp4_row_bytes(kv_dim);
    size_t nblk   = (size_t)zc_fp4_num_blocks(kv_dim);
    return (size_t)2u * (size_t)ZC_KV_PAGE_TOKENS * (rbytes + (nblk * sizeof(uint16_t)));
}

/* Uncompressed FP32 K+V page bytes (16 tokens x kv_dim x 4B x 2). */
static inline size_t zc_kv_fp32_page_data_bytes(uint32_t kv_dim) {
    return (size_t)2u * (size_t)ZC_KV_PAGE_TOKENS * (size_t)kv_dim * sizeof(float);
}

/* Required caller backing bytes (includes 16B alignment slack for arbitrary pointers). */
static inline size_t zc_kv_fp4_page_required_bytes(uint32_t kv_dim) {
    if (kv_dim == 0u) {
        return 0u;
    }
    return zc_kv_fp4_page_data_bytes(kv_dim) + 16u;
}

/* Initialize a zero-malloc `ZcKvFp4Page` inside caller-provided `backing`. */
static inline int zc_kv_fp4_page_init(
    ZcKvFp4Page *page,
    uint32_t     kv_dim,
    uint8_t     *backing,
    size_t       backing_bytes
) {
    uint32_t  rbytes;
    uint32_t  nblk;
    size_t    packed_bytes;
    size_t    scale_bytes;
    uintptr_t raw_addr;
    uintptr_t aligned_addr;
    size_t    head_pad;
    size_t    packed_total;
    size_t    scale_off;
    uint8_t  *base_ptr;

    if ((page == NULL) || (backing == NULL) || (kv_dim == 0u)) {
        return ZC_FABRIC_ERR_ARG;
    }
    rbytes       = zc_fp4_row_bytes(kv_dim);
    nblk         = zc_fp4_num_blocks(kv_dim);
    packed_bytes = (size_t)ZC_KV_PAGE_TOKENS * (size_t)rbytes;
    scale_bytes  = (size_t)ZC_KV_PAGE_TOKENS * (size_t)nblk * sizeof(uint16_t);

    raw_addr     = (uintptr_t)backing;
    aligned_addr = (raw_addr + (uintptr_t)3u) & ~(uintptr_t)3u;
    head_pad     = (size_t)(aligned_addr - raw_addr);
    packed_total = packed_bytes * 2u;
    scale_off    = (packed_total + 1u) & ~(size_t)1u;

    if ((head_pad + scale_off + (scale_bytes * 2u)) > backing_bytes) {
        return ZC_FABRIC_ERR_SCRATCH;
    }

    base_ptr           = backing + head_pad;
    page->k_packed     = base_ptr;
    page->v_packed     = base_ptr + packed_bytes;
    page->k_scales_f16 = (uint16_t *)(void *)(base_ptr + scale_off);
    page->v_scales_f16 = (uint16_t *)(void *)(base_ptr + scale_off + scale_bytes);
    page->kv_dim       = kv_dim;
    page->row_bytes    = rbytes;
    page->num_blocks   = nblk;
    page->valid_tokens = 0u;
    page->refcnt       = 0u;

    memset(base_ptr, 0, scale_off + (scale_bytes * 2u));
    return ZC_FABRIC_OK;
}

/* Compress one FP32 vector [kv_dim] into FP4 E2M1 + FP16 32-elem block scales. */
static inline void zc_kv_fp4_quantize_vec(
    const float *src,
    uint32_t     kv_dim,
    uint8_t     *dst_packed,
    uint16_t    *dst_scales_f16
) {
    uint32_t nblk = zc_fp4_num_blocks(kv_dim);
    uint32_t blk;
    for (blk = 0u; blk < nblk; ++blk) {
        uint32_t start = blk * ZC_FP4_BLOCK_SIZE;
        uint32_t end   = start + ZC_FP4_BLOCK_SIZE;
        float    amax  = 0.0f;
        float    scale;
        uint16_t scale_h;
        float    q_scale;
        float    inv_scale;
        uint32_t j;
        if (end > kv_dim) {
            end = kv_dim;
        }
        for (j = start; j < end; ++j) {
            float a = zc_ai_fabsf(src[j]);
            if (a > amax) {
                amax = a;
            }
        }
        scale   = amax / 6.0f;
        scale_h = zc_fabric_f32_to_f16(scale);
        dst_scales_f16[blk] = scale_h;
        /* Quantize using the exact decoded FP16 scale to eliminate scale drift! */
        q_scale   = zc_fabric_f16_to_f32(scale_h);
        inv_scale = (q_scale > 1e-30f) ? (1.0f / q_scale) : 0.0f;
        for (j = start; j < end; j += 2u) {
            uint8_t lo = zc_fp4_encode_val(src[j] * inv_scale);
            uint8_t hi = (j + 1u < end) ? zc_fp4_encode_val(src[j + 1u] * inv_scale) : 0u;
            dst_packed[j >> 1u] = zc_fp4_pack_pair(lo, hi);
        }
    }
}

/* Compress a frozen 16-token `ZcKvPool` physical page directly into `ZcKvFp4Page`. */
static inline int zc_kv_fp4_compress_pool_page(
    const ZcKvPool *pool,
    uint32_t        phys_page_id,
    uint32_t        valid_tokens,
    ZcKvFp4Page    *dst_page
) {
    size_t   page_floats;
    const float *k_base;
    const float *v_base;
    uint32_t tok;

    if ((pool == NULL) || (dst_page == NULL) || (phys_page_id >= pool->max_pages) ||
        (dst_page->kv_dim != pool->kv_dim) || (valid_tokens > ZC_KV_PAGE_TOKENS)) {
        return ZC_FABRIC_ERR_ARG;
    }

    page_floats = (size_t)ZC_KV_PAGE_TOKENS * (size_t)pool->kv_dim;
    k_base = pool->k_data + ((size_t)phys_page_id * page_floats);
    v_base = pool->v_data + ((size_t)phys_page_id * page_floats);

    for (tok = 0u; tok < valid_tokens; ++tok) {
        const float *k_src = k_base + ((size_t)tok * (size_t)pool->kv_dim);
        const float *v_src = v_base + ((size_t)tok * (size_t)pool->kv_dim);
        zc_kv_fp4_quantize_vec(
            k_src,
            pool->kv_dim,
            dst_page->k_packed + ((size_t)tok * (size_t)dst_page->row_bytes),
            dst_page->k_scales_f16 + ((size_t)tok * (size_t)dst_page->num_blocks)
        );
        zc_kv_fp4_quantize_vec(
            v_src,
            pool->kv_dim,
            dst_page->v_packed + ((size_t)tok * (size_t)dst_page->row_bytes),
            dst_page->v_scales_f16 + ((size_t)tok * (size_t)dst_page->num_blocks)
        );
    }

    dst_page->valid_tokens = valid_tokens;
    dst_page->refcnt       = pool->refcnt[phys_page_id];
    return ZC_FABRIC_OK;
}

/* Compress raw contiguous FP32 [valid_tokens x kv_dim] K and V buffers into `ZcKvFp4Page`. */
static inline int zc_kv_fp4_compress_raw_page(
    const float *k_tokens_f32,
    const float *v_tokens_f32,
    uint32_t     valid_tokens,
    uint32_t     refcnt,
    ZcKvFp4Page *dst_page
) {
    uint32_t tok;
    if ((k_tokens_f32 == NULL) || (v_tokens_f32 == NULL) || (dst_page == NULL) ||
        (valid_tokens > ZC_KV_PAGE_TOKENS)) {
        return ZC_FABRIC_ERR_ARG;
    }
    for (tok = 0u; tok < valid_tokens; ++tok) {
        const float *k_src = k_tokens_f32 + ((size_t)tok * (size_t)dst_page->kv_dim);
        const float *v_src = v_tokens_f32 + ((size_t)tok * (size_t)dst_page->kv_dim);
        zc_kv_fp4_quantize_vec(
            k_src,
            dst_page->kv_dim,
            dst_page->k_packed + ((size_t)tok * (size_t)dst_page->row_bytes),
            dst_page->k_scales_f16 + ((size_t)tok * (size_t)dst_page->num_blocks)
        );
        zc_kv_fp4_quantize_vec(
            v_src,
            dst_page->kv_dim,
            dst_page->v_packed + ((size_t)tok * (size_t)dst_page->row_bytes),
            dst_page->v_scales_f16 + ((size_t)tok * (size_t)dst_page->num_blocks)
        );
    }
    dst_page->valid_tokens = valid_tokens;
    dst_page->refcnt       = refcnt;
    return ZC_FABRIC_OK;
}

/*
 * Fused FP4-Key dot-product for a single token slot directly on packed nibbles
 * (ZERO full-page decompression, ARM64 NEON `vqtbl1q_s8` accelerated!).
 */
static inline float zc_kv_fp4_key_dot_token(
    const ZcKvFp4Page *page,
    uint32_t           tok_slot,
    uint32_t           head_offset,
    uint32_t           head_dim,
    const float       *q_head
) {
    const float    *lut;
    const uint8_t  *k_row;
    const uint16_t *k_sc;
    float           acc = 0.0f;
    uint32_t        d   = 0u;

    if ((page == NULL) || (q_head == NULL) || (tok_slot >= page->valid_tokens) ||
        (head_offset > page->kv_dim) || (head_dim > (page->kv_dim - head_offset))) {
        return 0.0f;
    }

    lut   = zc_fp4_lut();
    k_row = page->k_packed + ((size_t)tok_slot * (size_t)page->row_bytes);
    k_sc  = page->k_scales_f16 + ((size_t)tok_slot * (size_t)page->num_blocks);

    /* Fast aligned 32-element block loop (typical GQA head_dim = 64 or 128). */
    if (((head_offset & 31u) == 0u) && ((head_dim & 31u) == 0u)) {
        uint32_t blk_start = head_offset >> 5u;
        uint32_t blk_count = head_dim >> 5u;
        uint32_t b;
        for (b = 0u; b < blk_count; ++b) {
            uint32_t       blk = blk_start + b;
            const uint8_t *pb  = k_row + ((size_t)blk * 16u);
            const float   *qb  = q_head + ((size_t)b * 32u);
            float          sc  = zc_fabric_f16_to_f32(k_sc[blk]);
#if ZC_SUBBIT_HAS_NEON
            static const int8_t k_kv_fp4_i8x2[16] = {
                0, 1, 2, 3, 4, 6, 8, 12,
                0, -1, -2, -3, -4, -6, -8, -12
            };
            const int8x16_t  vtbl   = vld1q_s8(k_kv_fp4_i8x2);
            const uint8x16_t vmask  = vdupq_n_u8(0x0Fu);
            const uint8x16_t raw    = vld1q_u8(pb);
            const uint8x16_t lo_nib = vandq_u8(raw, vmask);
            const uint8x16_t hi_nib = vshrq_n_u8(raw, 4);
            const uint8x16_t nib0   = vzip1q_u8(lo_nib, hi_nib);
            const uint8x16_t nib1   = vzip2q_u8(lo_nib, hi_nib);
            const int8x16_t  q0     = vqtbl1q_s8(vtbl, nib0);
            const int8x16_t  q1     = vqtbl1q_s8(vtbl, nib1);

            const int16x8_t q0_lo = vmovl_s8(vget_low_s8(q0));
            const int16x8_t q0_hi = vmovl_s8(vget_high_s8(q0));
            const int16x8_t q1_lo = vmovl_s8(vget_low_s8(q1));
            const int16x8_t q1_hi = vmovl_s8(vget_high_s8(q1));

            float32x4_t a0 = vmulq_f32(vcvtq_f32_s32(vmovl_s16(vget_low_s16(q0_lo))),  vld1q_f32(qb + 0u));
            float32x4_t a1 = vmulq_f32(vcvtq_f32_s32(vmovl_s16(vget_high_s16(q0_lo))), vld1q_f32(qb + 4u));
            float32x4_t a2 = vmulq_f32(vcvtq_f32_s32(vmovl_s16(vget_low_s16(q0_hi))),  vld1q_f32(qb + 8u));
            float32x4_t a3 = vmulq_f32(vcvtq_f32_s32(vmovl_s16(vget_high_s16(q0_hi))), vld1q_f32(qb + 12u));

            a0 = vfmaq_f32(a0, vcvtq_f32_s32(vmovl_s16(vget_low_s16(q1_lo))),  vld1q_f32(qb + 16u));
            a1 = vfmaq_f32(a1, vcvtq_f32_s32(vmovl_s16(vget_high_s16(q1_lo))), vld1q_f32(qb + 20u));
            a2 = vfmaq_f32(a2, vcvtq_f32_s32(vmovl_s16(vget_low_s16(q1_hi))),  vld1q_f32(qb + 24u));
            a3 = vfmaq_f32(a3, vcvtq_f32_s32(vmovl_s16(vget_high_s16(q1_hi))), vld1q_f32(qb + 28u));

            acc += (0.5f * sc) * vaddvq_f32(vaddq_f32(vaddq_f32(a0, a1), vaddq_f32(a2, a3)));
#else
            float blk_acc = 0.0f;
            uint32_t g;
            for (g = 0u; g < 16u; ++g) {
                uint8_t packed_b = pb[g];
                uint32_t j = g * 2u;
                blk_acc += lut[packed_b & 0x0Fu] * qb[j + 0u];
                blk_acc += lut[(packed_b >> 4u) & 0x0Fu] * qb[j + 1u];
            }
            acc += sc * blk_acc;
#endif
        }
        return acc;
    }

    /* General unaligned fallback */
    for (d = 0u; d < head_dim; ++d) {
        uint32_t col = head_offset + d;
        uint8_t  pb  = k_row[col >> 1u];
        uint8_t  nib = ((col & 1u) == 0u) ? (uint8_t)(pb & 0x0Fu) : (uint8_t)((pb >> 4u) & 0x0Fu);
        float    sc  = zc_fabric_f16_to_f32(k_sc[col >> 5u]);
        acc += (lut[nib] * sc) * q_head[d];
    }
    return acc;
}

/* Fused FP4-Key attention scores for all valid tokens in a frozen `ZcKvFp4Page`. */
static inline int zc_kv_fp4_page_attention_scores(
    const ZcKvFp4Page *page,
    const float       *q_head,
    uint32_t           head_offset,
    uint32_t           head_dim,
    float              inv_sqrt_d,
    float             *out_scores
) {
    uint32_t tok;
    if ((page == NULL) || (q_head == NULL) || (out_scores == NULL) ||
        (head_offset > page->kv_dim) || (head_dim > (page->kv_dim - head_offset))) {
        return ZC_FABRIC_ERR_ARG;
    }
    for (tok = 0u; tok < page->valid_tokens; ++tok) {
        float dot = zc_kv_fp4_key_dot_token(page, tok, head_offset, head_dim, q_head);
        out_scores[tok] = dot * inv_sqrt_d;
    }
    return ZC_FABRIC_OK;
}

/* Fused FP4-Value weighted accumulation `out_vec[d] += sum_t probs[t] * V_fp4[t, d]`. */
static inline int zc_kv_fp4_page_weighted_v_accum(
    const ZcKvFp4Page *page,
    const float       *probs,
    uint32_t           head_offset,
    uint32_t           head_dim,
    float             *out_vec
) {
    const float *lut;
    uint32_t     tok;
    if ((page == NULL) || (probs == NULL) || (out_vec == NULL) ||
        (head_offset > page->kv_dim) || (head_dim > (page->kv_dim - head_offset))) {
        return ZC_FABRIC_ERR_ARG;
    }
    lut = zc_fp4_lut();
    for (tok = 0u; tok < page->valid_tokens; ++tok) {
        float           p     = probs[tok];
        const uint8_t  *v_row = page->v_packed + ((size_t)tok * (size_t)page->row_bytes);
        const uint16_t *v_sc  = page->v_scales_f16 + ((size_t)tok * (size_t)page->num_blocks);
        uint32_t        d;
        for (d = 0u; d < head_dim; ++d) {
            uint32_t col = head_offset + d;
            uint8_t  pb  = v_row[col >> 1u];
            uint8_t  nib = ((col & 1u) == 0u) ? (uint8_t)(pb & 0x0Fu) : (uint8_t)((pb >> 4u) & 0x0Fu);
            float    sc  = zc_fabric_f16_to_f32(v_sc[col >> 5u]);
            out_vec[d] += p * (lut[nib] * sc);
        }
    }
    return ZC_FABRIC_OK;
}

/* ============================================================================
 * ENGINE 3: Authenticated Incremental DBSP + Quorum11 Replicated State Fabric
 *           (`ZcQuorumDbspCluster`)
 *
 * 100% Exact Integer Arithmetic (0 floats, 0 malloc):
 *   - 11 deterministic replicas, each holding `int64_t state[state_len]` +
 *     live additive Dual-RNS `ZcPolyMacTag` (BabyBear + KoalaBear).
 *   - Sparse `ZcRingDelta` or `ZcZSet` commits applied to ANY `ZcQuorum11`
 *     write quorum `q_w` in O(|Delta|) (repairing stale replicas from the
 *     guaranteed intersection witness).
 *   - Reads from ANY `ZcQuorum11` read quorum `q_r` use the 1-instruction
 *     `(q_w & q_r) != 0` overlap witness and verify identical PolyMAC digests!
 * ============================================================================ */

typedef struct ZcQuorumDbspReplica ZcQuorumDbspReplica;
struct ZcQuorumDbspReplica {
    int64_t      *state; /* [state_len], caller-owned */
    ZcPolyMacTag  tag;   /* Live additive Dual-RNS PolyMAC commitment */
    uint64_t      epoch; /* Committed logical epoch on this replica */
};

typedef struct ZcQuorumDbspReadResult ZcQuorumDbspReadResult;
struct ZcQuorumDbspReadResult {
    uint32_t       witness_replica; /* Replica index in [0, 10] holding latest epoch */
    uint16_t       overlap_mask;    /* 1-instruction (last_write_mask & read_mask) */
    uint64_t       epoch;           /* Committed epoch observed */
    ZcPolyMacTag   tag;             /* Authenticated Dual-RNS PolyMAC digest */
    const int64_t *state;           /* Pointer to witness replica's state vector */
    bool           verified;        /* True iff intersection & all max-epoch tags match */
};

typedef struct ZcQuorumDbspCluster ZcQuorumDbspCluster;
struct ZcQuorumDbspCluster {
    ZcQuorumDbspReplica replicas[ZC_FABRIC_CLUSTER_REPLICAS];
    uint32_t            state_len;
    ZcPolyMacCtx        pmac_ctx;
    const uint32_t     *k1_pows;         /* Optional precomputed k1^i * R mod p1 [state_len] */
    const uint32_t     *k2_pows;         /* Optional precomputed k2^i * R mod p2 [state_len] */
    uint64_t            committed_epoch;
    uint16_t            last_write_mask; /* Last committed write quorum mask */
    ZcPolyMacTag        committed_tag;
    uint64_t            total_writes;
    uint64_t            total_reads;
    uint64_t            sync_repairs;
};

/* Required int64_t elements in caller backing buffer for 11 replicas. */
static inline size_t zc_quorum_dbsp_backing_i64s(uint32_t state_len) {
    return (size_t)ZC_FABRIC_CLUSTER_REPLICAS * (size_t)state_len;
}

/* Initialize an 11-replica authenticated DBSP cluster (zero malloc). */
static inline int zc_quorum_dbsp_init(
    ZcQuorumDbspCluster *cluster,
    uint32_t             state_len,
    int64_t             *replica_states_backing,
    size_t               backing_i64s,
    const int64_t       *init_state_opt,
    uint32_t             polymac_key1,
    uint32_t             polymac_key2
) {
    uint32_t     r;
    ZcPolyMacTag init_tag;

    if ((cluster == NULL) || (replica_states_backing == NULL) || (state_len == 0u)) {
        return ZC_FABRIC_ERR_ARG;
    }
    if (backing_i64s < zc_quorum_dbsp_backing_i64s(state_len)) {
        return ZC_FABRIC_ERR_SCRATCH;
    }

    cluster->state_len       = state_len;
    cluster->k1_pows         = NULL;
    cluster->k2_pows         = NULL;
    cluster->committed_epoch = 0u;
    cluster->last_write_mask = (uint16_t)ZC_QUORUM11_FULL_MASK_MAX;
    cluster->total_writes    = 0u;
    cluster->total_reads     = 0u;
    cluster->sync_repairs    = 0u;

    (void)zc_polymac_init(&cluster->pmac_ctx, polymac_key1, polymac_key2);

    if (init_state_opt != NULL) {
        init_tag = zc_polymac_eval_i64(&cluster->pmac_ctx, init_state_opt, (size_t)state_len);
    } else {
        init_tag = zc_polymac_tag_zero();
    }
    cluster->committed_tag = init_tag;

    for (r = 0u; r < ZC_FABRIC_CLUSTER_REPLICAS; ++r) {
        int64_t *dst = replica_states_backing + ((size_t)r * (size_t)state_len);
        if (init_state_opt != NULL) {
            memcpy(dst, init_state_opt, (size_t)state_len * sizeof(int64_t));
        } else {
            memset(dst, 0, (size_t)state_len * sizeof(int64_t));
        }
        cluster->replicas[r].state = dst;
        cluster->replicas[r].tag   = init_tag;
        cluster->replicas[r].epoch = 0u;
    }
    return ZC_FABRIC_OK;
}

/* Precompute & attach PolyMAC powers for O(1)-per-delta updates on replicas. */
static inline int zc_quorum_dbsp_attach_polymac_pows(
    ZcQuorumDbspCluster *cluster,
    uint32_t            *k1_pows_buf,
    uint32_t            *k2_pows_buf
) {
    int rc;
    if ((cluster == NULL) || (k1_pows_buf == NULL) || (k2_pows_buf == NULL)) {
        return ZC_FABRIC_ERR_ARG;
    }
    rc = zc_polymac_precompute_pows(
        &cluster->pmac_ctx, k1_pows_buf, k2_pows_buf, (size_t)cluster->state_len
    );
    if (rc != ZC_CLDMS_OK) {
        return ZC_FABRIC_ERR_ARG;
    }
    cluster->k1_pows = k1_pows_buf;
    cluster->k2_pows = k2_pows_buf;
    return ZC_FABRIC_OK;
}

/* Internal: locate max-epoch witness in `mask` and sync any stale replica in `mask`. */
static inline int zc_quorum_dbsp_prepare_write_quorum(
    ZcQuorumDbspCluster *cluster,
    uint16_t             write_mask,
    uint32_t            *out_src_replica
) {
    uint32_t r;
    uint32_t best_r     = ZC_FABRIC_CLUSTER_REPLICAS;
    uint64_t best_epoch = 0u;

    if ((write_mask == 0u) || ((write_mask & (uint16_t)~ZC_QUORUM11_FULL_MASK_MAX) != 0u)) {
        return ZC_FABRIC_ERR_ARG;
    }
    /* 1-instruction intersection invariant: write_mask must intersect last_write_mask! */
    if (!zc_quorum11_intersects(cluster->last_write_mask, write_mask)) {
        return ZC_FABRIC_ERR_STATE;
    }

    for (r = 0u; r < ZC_FABRIC_CLUSTER_REPLICAS; ++r) {
        if (((write_mask >> r) & 1u) != 0u) {
            if ((best_r == ZC_FABRIC_CLUSTER_REPLICAS) ||
                (cluster->replicas[r].epoch > best_epoch)) {
                best_r     = r;
                best_epoch = cluster->replicas[r].epoch;
            }
        }
    }
    if ((best_r >= ZC_FABRIC_CLUSTER_REPLICAS) || (best_epoch != cluster->committed_epoch)) {
        return ZC_FABRIC_ERR_STATE;
    }

    /* Repair any stale replica in write_mask from the fresh intersection witness. */
    for (r = 0u; r < ZC_FABRIC_CLUSTER_REPLICAS; ++r) {
        if ((((write_mask >> r) & 1u) != 0u) && (cluster->replicas[r].epoch < best_epoch)) {
            memcpy(
                cluster->replicas[r].state,
                cluster->replicas[best_r].state,
                (size_t)cluster->state_len * sizeof(int64_t)
            );
            cluster->replicas[r].tag   = cluster->replicas[best_r].tag;
            cluster->replicas[r].epoch = best_epoch;
            cluster->sync_repairs += 1u;
        }
    }

    *out_src_replica = best_r;
    return ZC_FABRIC_OK;
}

/*
 * Commit a sparse `ZcRingDelta` batch to write quorum `write_mask` (e.g.
 * `zc_quorum11_mask(w_idx)`): updates replica states and PolyMAC tags in O(|Delta|)!
 */
static inline int zc_quorum_dbsp_write_deltas(
    ZcQuorumDbspCluster *cluster,
    uint16_t             write_mask,
    const ZcRingDelta   *deltas,
    size_t               count
) {
    uint32_t     src_r = 0u;
    uint32_t     r;
    size_t       k;
    int          rc;
    ZcPolyMacTag delta_tag;
    ZcPolyMacTag new_tag;
    uint64_t     new_epoch;

    if (cluster == NULL) {
        return ZC_FABRIC_ERR_ARG;
    }
    if ((count > 0u) && (deltas == NULL)) {
        return ZC_FABRIC_ERR_ARG;
    }
    for (k = 0u; k < count; ++k) {
        if (deltas[k].idx >= cluster->state_len) {
            return ZC_FABRIC_ERR_BOUNDS;
        }
    }

    rc = zc_quorum_dbsp_prepare_write_quorum(cluster, write_mask, &src_r);
    if (rc != ZC_FABRIC_OK) {
        return rc;
    }

    /* Compute additive PolyMAC delta tag ONCE in O(|Delta|) and fold into every quorum replica! */
    delta_tag = zc_polymac_tag_zero();
    rc = zc_polymac_apply_ring_deltas(
        &cluster->pmac_ctx,
        &delta_tag,
        deltas,
        count,
        cluster->k1_pows,
        cluster->k2_pows,
        (size_t)cluster->state_len
    );
    if (rc != ZC_CLDMS_OK) {
        return ZC_FABRIC_ERR_BOUNDS;
    }

    new_epoch = cluster->committed_epoch + 1u;
    new_tag   = zc_polymac_tag_add(&cluster->pmac_ctx, cluster->replicas[src_r].tag, delta_tag);

    for (r = 0u; r < ZC_FABRIC_CLUSTER_REPLICAS; ++r) {
        if (((write_mask >> r) & 1u) != 0u) {
            int64_t *st = cluster->replicas[r].state;
            for (k = 0u; k < count; ++k) {
                st[deltas[k].idx] += deltas[k].delta;
            }
            cluster->replicas[r].tag = zc_polymac_tag_add(
                &cluster->pmac_ctx, cluster->replicas[r].tag, delta_tag
            );
            cluster->replicas[r].epoch = new_epoch;
        }
    }

    cluster->committed_epoch = new_epoch;
    cluster->last_write_mask = write_mask;
    cluster->committed_tag   = new_tag;
    cluster->total_writes   += 1u;
    return ZC_FABRIC_OK;
}

/*
 * Commit a flat DBSP `ZcZSet` delta (`zcvid_dbsp.h`) to write quorum `write_mask`:
 * each occupied entry `(key, weight)` adds `(int64_t)weight` at `state[key]`.
 */
static inline int zc_quorum_dbsp_write_zset(
    ZcQuorumDbspCluster *cluster,
    uint16_t             write_mask,
    const ZcZSet        *delta_zset
) {
    uint32_t     src_r = 0u;
    uint32_t     i;
    uint32_t     r;
    int          rc;
    ZcPolyMacTag delta_tag;
    ZcPolyMacTag new_tag;
    uint64_t     new_epoch;

    if ((cluster == NULL) || (delta_zset == NULL) || (delta_zset->entries == NULL)) {
        return ZC_FABRIC_ERR_ARG;
    }
    for (i = 0u; i < delta_zset->cap; ++i) {
        const ZcZSetEntry *e = &delta_zset->entries[i];
        if (e->state == ZC_ZSET_OCCUPIED) {
            if (e->key >= (uint64_t)cluster->state_len) {
                return ZC_FABRIC_ERR_BOUNDS;
            }
        }
    }

    rc = zc_quorum_dbsp_prepare_write_quorum(cluster, write_mask, &src_r);
    if (rc != ZC_FABRIC_OK) {
        return rc;
    }

    delta_tag = zc_polymac_tag_zero();
    for (i = 0u; i < delta_zset->cap; ++i) {
        const ZcZSetEntry *e = &delta_zset->entries[i];
        if (e->state == ZC_ZSET_OCCUPIED) {
            ZcRingDelta rd;
            rd.idx   = (uint32_t)e->key;
            rd.delta = (int64_t)e->weight;
            rc = zc_polymac_apply_ring_deltas(
                &cluster->pmac_ctx,
                &delta_tag,
                &rd,
                1u,
                cluster->k1_pows,
                cluster->k2_pows,
                (size_t)cluster->state_len
            );
            if (rc != ZC_CLDMS_OK) {
                return ZC_FABRIC_ERR_BOUNDS;
            }
        }
    }

    new_epoch = cluster->committed_epoch + 1u;
    new_tag   = zc_polymac_tag_add(&cluster->pmac_ctx, cluster->replicas[src_r].tag, delta_tag);

    for (r = 0u; r < ZC_FABRIC_CLUSTER_REPLICAS; ++r) {
        if (((write_mask >> r) & 1u) != 0u) {
            int64_t *st = cluster->replicas[r].state;
            for (i = 0u; i < delta_zset->cap; ++i) {
                const ZcZSetEntry *e = &delta_zset->entries[i];
                if (e->state == ZC_ZSET_OCCUPIED) {
                    st[e->key] += (int64_t)e->weight;
                }
            }
            cluster->replicas[r].tag = zc_polymac_tag_add(
                &cluster->pmac_ctx, cluster->replicas[r].tag, delta_tag
            );
            cluster->replicas[r].epoch = new_epoch;
        }
    }

    cluster->committed_epoch = new_epoch;
    cluster->last_write_mask = write_mask;
    cluster->committed_tag   = new_tag;
    cluster->total_writes   += 1u;
    return ZC_FABRIC_OK;
}

/*
 * Read from ANY `ZcQuorum11` read quorum `read_mask` (e.g. `zc_quorum11_mask(r_idx)`):
 *   - Verifies 1-instruction intersection witness `(last_write_mask & read_mask) != 0`.
 *   - Selects the highest-epoch witness replica in `read_mask`.
 *   - Verifies all replicas in `read_mask` at that epoch agree bit-for-bit on `ZcPolyMacTag`.
 */
static inline int zc_quorum_dbsp_read_quorum(
    ZcQuorumDbspCluster    *cluster,
    uint16_t                read_mask,
    ZcQuorumDbspReadResult *out_res
) {
    uint16_t overlap;
    uint32_t r;
    uint32_t best_r     = ZC_FABRIC_CLUSTER_REPLICAS;
    uint64_t best_epoch = 0u;
    bool     tags_agree = true;

    if ((cluster == NULL) || (out_res == NULL) || (read_mask == 0u) ||
        ((read_mask & (uint16_t)~ZC_QUORUM11_FULL_MASK_MAX) != 0u)) {
        return ZC_FABRIC_ERR_ARG;
    }

    overlap = zc_quorum11_overlap(cluster->last_write_mask, read_mask);
    if (overlap == 0u) {
        out_res->witness_replica = ZC_FABRIC_CLUSTER_REPLICAS;
        out_res->overlap_mask    = 0u;
        out_res->epoch           = 0u;
        out_res->tag             = zc_polymac_tag_zero();
        out_res->state           = NULL;
        out_res->verified        = false;
        return ZC_FABRIC_ERR_STATE;
    }

    for (r = 0u; r < ZC_FABRIC_CLUSTER_REPLICAS; ++r) {
        if (((read_mask >> r) & 1u) != 0u) {
            if ((best_r == ZC_FABRIC_CLUSTER_REPLICAS) ||
                (cluster->replicas[r].epoch > best_epoch)) {
                best_r     = r;
                best_epoch = cluster->replicas[r].epoch;
            }
        }
    }

    if (best_r >= ZC_FABRIC_CLUSTER_REPLICAS) {
        return ZC_FABRIC_ERR_STATE;
    }

    for (r = 0u; r < ZC_FABRIC_CLUSTER_REPLICAS; ++r) {
        if ((((read_mask >> r) & 1u) != 0u) && (cluster->replicas[r].epoch == best_epoch)) {
            if (!zc_polymac_tag_equal(cluster->replicas[r].tag, cluster->replicas[best_r].tag)) {
                tags_agree = false;
                break;
            }
        }
    }

    out_res->witness_replica = best_r;
    out_res->overlap_mask    = overlap;
    out_res->epoch           = best_epoch;
    out_res->tag             = cluster->replicas[best_r].tag;
    out_res->state           = cluster->replicas[best_r].state;
    out_res->verified        = tags_agree
                            && (best_epoch == cluster->committed_epoch)
                            && zc_polymac_tag_equal(cluster->replicas[best_r].tag, cluster->committed_tag);
    cluster->total_reads    += 1u;

    return out_res->verified ? ZC_FABRIC_OK : ZC_FABRIC_ERR_MISMATCH;
}

/* Full cryptographic audit of a specific replica's state against its live PolyMAC tag. */
static inline bool zc_quorum_dbsp_verify_replica_tag(
    const ZcQuorumDbspCluster *cluster,
    uint32_t                   replica_id
) {
    ZcPolyMacTag recomputed;
    if ((cluster == NULL) || (replica_id >= ZC_FABRIC_CLUSTER_REPLICAS) ||
        (cluster->replicas[replica_id].state == NULL)) {
        return false;
    }
    recomputed = zc_polymac_eval_i64(
        &cluster->pmac_ctx,
        cluster->replicas[replica_id].state,
        (size_t)cluster->state_len
    );
    return zc_polymac_tag_equal(recomputed, cluster->replicas[replica_id].tag);
}

/* Required uint64_t words for caller-owned stack/static placement of `ZcQuorumDbspCluster`. */
static inline size_t zc_quorum_dbsp_cluster_u64s(void) {
    return (sizeof(ZcQuorumDbspCluster) + sizeof(uint64_t) - 1u) / sizeof(uint64_t);
}

/* Place a zeroed `ZcQuorumDbspCluster` inside an 8-byte-aligned caller uint64_t buffer. */
static inline ZcQuorumDbspCluster *zc_quorum_dbsp_place_u64(uint64_t *buf, size_t buf_u64s) {
    _Static_assert(_Alignof(ZcQuorumDbspCluster) <= _Alignof(uint64_t),
                   "ZcQuorumDbspCluster alignment must fit in uint64_t");
    if ((buf == NULL) || (buf_u64s < zc_quorum_dbsp_cluster_u64s())) {
        return NULL;
    }
    memset(buf, 0, sizeof(ZcQuorumDbspCluster));
    return (ZcQuorumDbspCluster *)(void *)buf;
}

/* Flat-array sparse write wrapper (usable directly from ZC stdlib). */
static inline int zc_quorum_dbsp_write_sparse(
    ZcQuorumDbspCluster *cluster,
    uint16_t             write_mask,
    const uint32_t      *idx,
    const int64_t       *dx,
    size_t               count
) {
    uint32_t     src_r = 0u;
    uint32_t     r;
    size_t       k;
    int          rc;
    ZcPolyMacTag delta_tag;
    ZcPolyMacTag new_tag;
    uint64_t     new_epoch;

    if (cluster == NULL) {
        return ZC_FABRIC_ERR_ARG;
    }
    if ((count > 0u) && ((idx == NULL) || (dx == NULL))) {
        return ZC_FABRIC_ERR_ARG;
    }
    for (k = 0u; k < count; ++k) {
        if (idx[k] >= cluster->state_len) {
            return ZC_FABRIC_ERR_BOUNDS;
        }
    }
    rc = zc_quorum_dbsp_prepare_write_quorum(cluster, write_mask, &src_r);
    if (rc != ZC_FABRIC_OK) {
        return rc;
    }
    delta_tag = zc_polymac_tag_zero();
    rc = zc_polymac_update_sparse_i64(
        &cluster->pmac_ctx,
        &delta_tag,
        idx,
        dx,
        count,
        cluster->k1_pows,
        cluster->k2_pows,
        (size_t)cluster->state_len
    );
    if (rc != ZC_CLDMS_OK) {
        return ZC_FABRIC_ERR_BOUNDS;
    }
    new_epoch = cluster->committed_epoch + 1u;
    new_tag   = zc_polymac_tag_add(&cluster->pmac_ctx, cluster->replicas[src_r].tag, delta_tag);
    for (r = 0u; r < ZC_FABRIC_CLUSTER_REPLICAS; ++r) {
        if (((write_mask >> r) & 1u) != 0u) {
            int64_t *st = cluster->replicas[r].state;
            for (k = 0u; k < count; ++k) {
                st[idx[k]] += dx[k];
            }
            cluster->replicas[r].tag = zc_polymac_tag_add(
                &cluster->pmac_ctx, cluster->replicas[r].tag, delta_tag
            );
            cluster->replicas[r].epoch = new_epoch;
        }
    }
    cluster->committed_epoch = new_epoch;
    cluster->last_write_mask = write_mask;
    cluster->committed_tag   = new_tag;
    cluster->total_writes   += 1u;
    return ZC_FABRIC_OK;
}

/* Flat-scalar quorum read witness wrapper (usable directly from ZC stdlib). */
static inline int zc_quorum_dbsp_read_witness(
    ZcQuorumDbspCluster *cluster,
    uint16_t             read_mask,
    uint32_t            *out_replica,
    uint16_t            *out_overlap,
    uint64_t            *out_epoch,
    uint32_t            *out_tag_p1,
    uint32_t            *out_tag_p2
) {
    ZcQuorumDbspReadResult res;
    int rc = zc_quorum_dbsp_read_quorum(cluster, read_mask, &res);
    if (out_replica != NULL) { *out_replica = res.witness_replica; }
    if (out_overlap != NULL) { *out_overlap = res.overlap_mask; }
    if (out_epoch != NULL)   { *out_epoch   = res.epoch; }
    if (out_tag_p1 != NULL)  { *out_tag_p1  = res.tag.tag_p1; }
    if (out_tag_p2 != NULL)  { *out_tag_p2  = res.tag.tag_p2; }
    return rc;
}

static inline uint64_t zc_quorum_dbsp_committed_epoch(const ZcQuorumDbspCluster *cluster) {
    return (cluster != NULL) ? cluster->committed_epoch : 0u;
}

static inline uint32_t zc_quorum_dbsp_committed_tag_p1(const ZcQuorumDbspCluster *cluster) {
    return (cluster != NULL) ? cluster->committed_tag.tag_p1 : 0u;
}

static inline uint32_t zc_quorum_dbsp_committed_tag_p2(const ZcQuorumDbspCluster *cluster) {
    return (cluster != NULL) ? cluster->committed_tag.tag_p2 : 0u;
}

/* ============================================================================
 * ENGINE 2C (Wave 2): PolarQuant L=4 Recursive Polar KV-Cache Compression
 *                     (`ZcKvPolarVec128`, `ZcKvPolarPage`)
 *
 *   Compresses each d=128 key vector via 4-level recursive pairwise polar
 *   coordinates with ZERO per-group min/max metadata:
 *     - Level 1 (128 -> 64): 64 angles in [-pi, pi) quantized to 4 bits (32 B)
 *     - Level 2 ( 64 -> 32): 32 angles in [0, pi/2] quantized to 2 bits ( 8 B)
 *     - Level 3 ( 32 -> 16): 16 angles in [0, pi/2] quantized to 2 bits ( 4 B)
 *     - Level 4 ( 16 ->  8):  8 angles in [0, pi/2] quantized to 2 bits ( 2 B)
 *     - 8 final non-negative radii stored as unsigned UE4M4 (8 bits each, 8 B)
 *   Dimension conservation: 8 + 64 + 56 = 128.
 *   Exact bit budget: 64 + 256 + 112 = 432 bits = 54 B = 3.375 bits/coord!
 *   Compression vs FP16 (256 B): 4.74x (> 4.2x); vs FP32 (512 B): 9.48x!
 *   Certified in `lean4/ZcvidAiUltraMemV2Cert.lean`.
 * ============================================================================ */

#define ZC_KV_POLAR_VEC_DIM      128u
#define ZC_KV_POLAR_RADII_COUNT  8u
#define ZC_KV_POLAR_L1_BYTES     32u
#define ZC_KV_POLAR_L234_BYTES   14u
#define ZC_KV_POLAR_VEC_BYTES    54u

typedef struct ZcKvPolarVec128 {
    uint8_t radii_ue4m4[ZC_KV_POLAR_RADII_COUNT]; /* 8 x 8b unsigned float radii (64 bits) */
    uint8_t angles_l1[ZC_KV_POLAR_L1_BYTES];      /* 64 x 4b L1 angles in [-pi, pi) (256 bits) */
    uint8_t angles_l234[ZC_KV_POLAR_L234_BYTES];  /* 56 x 2b L2(32)+L3(16)+L4(8) angles (112 bits) */
} ZcKvPolarVec128;

_Static_assert(sizeof(ZcKvPolarVec128) == ZC_KV_POLAR_VEC_BYTES,
               "ZcKvPolarVec128 must be strictly 54 bytes (432 bits = 3.375 b/coord)");

typedef struct ZcKvPolarPage {
    ZcKvPolarVec128 *k_blocks;     /* ZC_KV_PAGE_TOKENS * blocks_per_tok */
    uint32_t         kv_dim;       /* multiple of 128 */
    uint32_t         blocks_per_tok; /* kv_dim / 128 */
    uint32_t         valid_tokens; /* <= ZC_KV_PAGE_TOKENS (16) */
    uint32_t         refcnt;       /* CoW refcount mirror */
} ZcKvPolarPage;

/* Unsigned 8-bit float (UE4M4, bias=6) for non-negative PolarQuant radii: 0..992, 0 sign bit wasted. */
static inline uint8_t zc_fabric_f32_to_ue4m4(float r) {
    uint32_t bits;
    int32_t  e;
    uint32_t mant;
    if (r <= 0.0f) {
        return 0u;
    }
    bits = zc_ai_f32_to_bits(r) & 0x7FFFFFFFu;
    e    = (int32_t)((bits >> 23u) & 0xFFu) - 127;
    mant = bits & 0x007FFFFFu;
    if (e >= 10) {
        return 0xFFu;
    }
    if (e >= -5) {
        int32_t  ef = e + 6;
        uint32_t rm = mant + 0x00040000u;
        if (rm >= 0x00800000u) {
            rm = 0u;
            ef += 1;
            if (ef > 15) {
                return 0xFFu;
            }
        }
        return (uint8_t)(((uint32_t)ef << 4u) | (rm >> 19u));
    }
    {
        uint32_t sub = (uint32_t)((r * 512.0f) + 0.5f);
        if (sub >= 16u) {
            return 0x10u;
        }
        return (uint8_t)sub;
    }
}

static inline float zc_fabric_ue4m4_to_f32(uint8_t u) {
    uint32_t ef = ((uint32_t)u >> 4u) & 0x0Fu;
    uint32_t m  = (uint32_t)u & 0x0Fu;
    if (ef == 0u) {
        return (float)m * (1.0f / 512.0f);
    }
    return zc_ai_bits_to_f32(((ef + 121u) << 23u) | (m << 19u));
}

/* Self-contained zero-<math.h> minimax atan(t) on [0, 1] (max err < 1e-5 rad). */
static inline float zc_fabric_atan_unit(float t) {
    float t2 = t * t;
    float p  = 0.0208351f;
    p = (p * t2) - 0.0851330f;
    p = (p * t2) + 0.1801410f;
    p = (p * t2) - 0.3302995f;
    p = (p * t2) + 0.9998660f;
    return t * p;
}

static inline float zc_fabric_atan2f(float y, float x) {
    const float pi     = 3.1415926535897932f;
    const float half_p = 1.5707963267948966f;
    float ax = zc_ai_fabsf(x);
    float ay = zc_ai_fabsf(y);
    float a;
    if (ax <= 1e-30f && ay <= 1e-30f) {
        return 0.0f;
    }
    if (ax >= ay) {
        a = zc_fabric_atan_unit(ay / ax);
    } else {
        a = half_p - zc_fabric_atan_unit(ax / ay);
    }
    if (x < 0.0f) {
        a = pi - a;
    }
    if (y < 0.0f) {
        a = -a;
    }
    return a;
}

static inline uint8_t zc_kv_polar_quant_l1(float y, float x) {
    const float pi = 3.1415926535897932f;
    const float inv_step = 2.5464790894703255f; /* 16 / (2*pi) */
    float theta = zc_fabric_atan2f(y, x);     /* [-pi, pi] */
    int32_t q = (int32_t)((theta + pi) * inv_step);
    if (q < 0)  { q = 0; }
    if (q > 15) { q = 15; }
    return (uint8_t)q;
}

static inline uint8_t zc_kv_polar_quant_pos(float y, float x) {
    const float inv_step = 2.5464790894703255f; /* 4 / (pi/2) == 8/pi */
    float phi = zc_fabric_atan2f(y, x);         /* [0, pi/2] */
    int32_t q = (int32_t)(phi * inv_step);
    if (q < 0) { q = 0; }
    if (q > 3) { q = 3; }
    return (uint8_t)q;
}

/* Pack one d=128 key vector into L=4 recursive PolarQuant representation (54 bytes = 3.375 b/coord). */
static inline int zc_kv_polar_pack_128(const float *k128, ZcKvPolarVec128 *out) {
    float r1[64];
    float r2[32];
    float r3[16];
    uint32_t i;

    if ((k128 == NULL) || (out == NULL)) {
        return ZC_FABRIC_ERR_ARG;
    }
    memset(out, 0, sizeof(*out));

    /* Level 1: 128 -> 64 radii + 64 4-bit angles in [-pi, pi) */
    for (i = 0u; i < 64u; ++i) {
        float x0 = k128[2u * i];
        float x1 = k128[(2u * i) + 1u];
        uint8_t q = zc_kv_polar_quant_l1(x1, x0);
        r1[i] = zc_ai_sqrtf((x0 * x0) + (x1 * x1));
        if ((i & 1u) == 0u) {
            out->angles_l1[i >> 1u] = q;
        } else {
            out->angles_l1[i >> 1u] = (uint8_t)(out->angles_l1[i >> 1u] | (uint8_t)(q << 4u));
        }
    }

    /* Level 2: 64 -> 32 radii + 32 2-bit angles in [0, pi/2] (bytes 0..7 of angles_l234) */
    for (i = 0u; i < 32u; ++i) {
        float a = r1[2u * i];
        float b = r1[(2u * i) + 1u];
        uint8_t q = zc_kv_polar_quant_pos(b, a);
        r2[i] = zc_ai_sqrtf((a * a) + (b * b));
        out->angles_l234[i >> 2u] = (uint8_t)(out->angles_l234[i >> 2u] | (uint8_t)(q << ((i & 3u) * 2u)));
    }

    /* Level 3: 32 -> 16 radii + 16 2-bit angles in [0, pi/2] (bytes 8..11 of angles_l234) */
    for (i = 0u; i < 16u; ++i) {
        float a = r2[2u * i];
        float b = r2[(2u * i) + 1u];
        uint8_t q = zc_kv_polar_quant_pos(b, a);
        r3[i] = zc_ai_sqrtf((a * a) + (b * b));
        out->angles_l234[8u + (i >> 2u)] =
            (uint8_t)(out->angles_l234[8u + (i >> 2u)] | (uint8_t)(q << ((i & 3u) * 2u)));
    }

    /* Level 4: 16 -> 8 UE4M4 radii + 8 2-bit angles in [0, pi/2] (bytes 12..13 of angles_l234) */
    for (i = 0u; i < 8u; ++i) {
        float a = r3[2u * i];
        float b = r3[(2u * i) + 1u];
        uint8_t q = zc_kv_polar_quant_pos(b, a);
        float r4 = zc_ai_sqrtf((a * a) + (b * b));
        out->radii_ue4m4[i] = zc_fabric_f32_to_ue4m4(r4);
        out->angles_l234[12u + (i >> 2u)] =
            (uint8_t)(out->angles_l234[12u + (i >> 2u)] | (uint8_t)(q << ((i & 3u) * 2u)));
    }
    return ZC_FABRIC_OK;
}

/* LUT-only L=4 PolarQuant unpack (ZERO trig calls, pure exact bin-midpoint LUT multiplies!). */
static inline int zc_kv_polar_unpack_128(const ZcKvPolarVec128 *in, float *out128) {
    /* Exact bin midpoints for 4 bins over [0, pi/2]: (2q+1)*pi/16 */
    static const float cos_q2[4] = {
        0.98078528f, 0.83146961f, 0.55557023f, 0.19509032f
    };
    static const float sin_q2[4] = {
        0.19509032f, 0.55557023f, 0.83146961f, 0.98078528f
    };
    /* Exact bin midpoints for 16 bins over [-pi, pi): (2q-15)*pi/16 */
    static const float cos_q4[16] = {
        -0.98078528f, -0.83146961f, -0.55557023f, -0.19509032f,
         0.19509032f,  0.55557023f,  0.83146961f,  0.98078528f,
         0.98078528f,  0.83146961f,  0.55557023f,  0.19509032f,
        -0.19509032f, -0.55557023f, -0.83146961f, -0.98078528f
    };
    static const float sin_q4[16] = {
        -0.19509032f, -0.55557023f, -0.83146961f, -0.98078528f,
        -0.98078528f, -0.83146961f, -0.55557023f, -0.19509032f,
         0.19509032f,  0.55557023f,  0.83146961f,  0.98078528f,
         0.98078528f,  0.83146961f,  0.55557023f,  0.19509032f
    };

    float r3[16];
    float r2[32];
    float r1[64];
    uint32_t i;

    if ((in == NULL) || (out128 == NULL)) {
        return ZC_FABRIC_ERR_ARG;
    }

    /* Level 4 -> Level 3 (8 -> 16) */
    for (i = 0u; i < 8u; ++i) {
        float   r = zc_fabric_ue4m4_to_f32(in->radii_ue4m4[i]);
        uint8_t q = (uint8_t)((in->angles_l234[12u + (i >> 2u)] >> ((i & 3u) * 2u)) & 3u);
        r3[2u * i]        = r * cos_q2[q];
        r3[(2u * i) + 1u] = r * sin_q2[q];
    }
    /* Level 3 -> Level 2 (16 -> 32) */
    for (i = 0u; i < 16u; ++i) {
        float   r = r3[i];
        uint8_t q = (uint8_t)((in->angles_l234[8u + (i >> 2u)] >> ((i & 3u) * 2u)) & 3u);
        r2[2u * i]        = r * cos_q2[q];
        r2[(2u * i) + 1u] = r * sin_q2[q];
    }
    /* Level 2 -> Level 1 (32 -> 64) */
    for (i = 0u; i < 32u; ++i) {
        float   r = r2[i];
        uint8_t q = (uint8_t)((in->angles_l234[i >> 2u] >> ((i & 3u) * 2u)) & 3u);
        r1[2u * i]        = r * cos_q2[q];
        r1[(2u * i) + 1u] = r * sin_q2[q];
    }
    /* Level 1 -> d=128 coordinates (64 -> 128) */
    for (i = 0u; i < 64u; ++i) {
        float   r = r1[i];
        uint8_t b = in->angles_l1[i >> 1u];
        uint8_t q = ((i & 1u) == 0u) ? (uint8_t)(b & 0x0Fu) : (uint8_t)((b >> 4u) & 0x0Fu);
        out128[2u * i]        = r * cos_q4[q];
        out128[(2u * i) + 1u] = r * sin_q4[q];
    }
    return ZC_FABRIC_OK;
}

/* Fused zero-malloc PolarQuant dot product <q128, unpack(k_polar)>. */
static inline float zc_kv_polar_dot_128(const ZcKvPolarVec128 *k_polar, const float *q128) {
    float k_dec[ZC_KV_POLAR_VEC_DIM];
    if ((k_polar == NULL) || (q128 == NULL)) {
        return 0.0f;
    }
    (void)zc_kv_polar_unpack_128(k_polar, k_dec);
    return zc_ai_dot_f32(k_dec, q128, ZC_KV_POLAR_VEC_DIM);
}

static inline size_t zc_kv_polar_page_data_bytes(uint32_t kv_dim) {
    if ((kv_dim == 0u) || ((kv_dim % ZC_KV_POLAR_VEC_DIM) != 0u)) {
        return 0u;
    }
    return (size_t)ZC_KV_PAGE_TOKENS * (size_t)(kv_dim / ZC_KV_POLAR_VEC_DIM) * sizeof(ZcKvPolarVec128);
}

static inline size_t zc_kv_polar_page_required_bytes(uint32_t kv_dim) {
    size_t db = zc_kv_polar_page_data_bytes(kv_dim);
    return (db == 0u) ? 0u : (db + 16u);
}

static inline int zc_kv_polar_page_init(
    ZcKvPolarPage *page,
    uint32_t       kv_dim,
    uint8_t       *backing,
    size_t         backing_bytes
) {
    size_t need;
    if ((page == NULL) || (backing == NULL) || (kv_dim == 0u) ||
        ((kv_dim % ZC_KV_POLAR_VEC_DIM) != 0u)) {
        return ZC_FABRIC_ERR_ARG;
    }
    need = zc_kv_polar_page_data_bytes(kv_dim);
    if (backing_bytes < need) {
        return ZC_FABRIC_ERR_SCRATCH;
    }
    page->k_blocks       = (ZcKvPolarVec128 *)(void *)backing;
    page->kv_dim         = kv_dim;
    page->blocks_per_tok = kv_dim / ZC_KV_POLAR_VEC_DIM;
    page->valid_tokens   = 0u;
    page->refcnt         = 0u;
    memset(backing, 0, need);
    return ZC_FABRIC_OK;
}

static inline int zc_kv_polar_page_compress_pool(
    const ZcKvPool *pool,
    uint32_t        phys_page_id,
    uint32_t        valid_tokens,
    ZcKvPolarPage  *dst_page
) {
    size_t       page_floats;
    const float *k_base;
    uint32_t     tok;
    if ((pool == NULL) || (dst_page == NULL) || (dst_page->k_blocks == NULL) ||
        (phys_page_id >= pool->max_pages) || (dst_page->kv_dim != pool->kv_dim) ||
        (valid_tokens > ZC_KV_PAGE_TOKENS)) {
        return ZC_FABRIC_ERR_ARG;
    }
    page_floats = (size_t)ZC_KV_PAGE_TOKENS * (size_t)pool->kv_dim;
    k_base      = pool->k_data + ((size_t)phys_page_id * page_floats);
    for (tok = 0u; tok < valid_tokens; ++tok) {
        const float *k_tok = k_base + ((size_t)tok * (size_t)pool->kv_dim);
        uint32_t blk;
        for (blk = 0u; blk < dst_page->blocks_per_tok; ++blk) {
            int rc = zc_kv_polar_pack_128(
                k_tok + ((size_t)blk * ZC_KV_POLAR_VEC_DIM),
                &dst_page->k_blocks[((size_t)tok * (size_t)dst_page->blocks_per_tok) + (size_t)blk]
            );
            if (rc != ZC_FABRIC_OK) {
                return rc;
            }
        }
    }
    dst_page->valid_tokens = valid_tokens;
    dst_page->refcnt       = pool->refcnt[phys_page_id];
    return ZC_FABRIC_OK;
}

static inline int zc_kv_polar_page_attention_scores(
    const ZcKvPolarPage *page,
    const float         *q_head,
    uint32_t             head_block_idx,
    float                inv_sqrt_d,
    float               *out_scores
) {
    uint32_t tok;
    if ((page == NULL) || (page->k_blocks == NULL) || (q_head == NULL) || (out_scores == NULL) ||
        (head_block_idx >= page->blocks_per_tok)) {
        return ZC_FABRIC_ERR_ARG;
    }
    for (tok = 0u; tok < page->valid_tokens; ++tok) {
        const ZcKvPolarVec128 *kv =
            &page->k_blocks[((size_t)tok * (size_t)page->blocks_per_tok) + (size_t)head_block_idx];
        out_scores[tok] = zc_kv_polar_dot_128(kv, q_head) * inv_sqrt_d;
    }
    return ZC_FABRIC_OK;
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_AI_FABRIC_H */
