/*
 * ZC 5.1 — Wall 1 2D Morton Z-Order & L1/L2 Cache-Aware Auto-Tiling Engine
 *          (`csrc/zcvid_morton_tile.h`)
 *
 * Strictly ISO C11 header-only implementation:
 *   - ZERO dynamic heap allocation (no malloc/calloc/realloc/free, no <stdlib.h>)
 *   - ZERO binary floating-point types or operations (exact integer math only)
 *   - Portable branchless 5-stage SWAR Morton 2D encode/decode default
 *     (fast across ARM64, Apple Silicon, Zen 1/2, MSVC; opt-in BMI2 PDEP/PEXT)
 *   - O(1) dilated-integer neighbor increments/decrements (`inc_x`, `inc_y`, `dec_x`, `dec_y`)
 *   - Morton-Hybrid tiled 2D grid (`ZcMortonGrid2D`): B x B row-major SIMD micro-tiles
 *     ordered globally by Morton Z-order across macro-tiles
 *   - L1/L2 cache-aware 2D tiled transpose & 5-point Jacobi stencil helpers
 *   - Bijection certified by `lean4/ZcvidNumaHierarchy.lean` (`morton2d_encode_decode_bijection`)
 */

#ifndef ZCVID_MORTON_TILE_H
#define ZCVID_MORTON_TILE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if defined(__BMI2__) && !defined(ZC_MORTON_AVOID_SLOW_PDEP) && !defined(ZC_MORTON_FORCE_SWAR)
#  include <immintrin.h>
#  define ZC_MORTON_USE_BMI2 1
#endif

#ifdef __cplusplus
#  define ZC_MORTON_RESTRICT
#else
#  define ZC_MORTON_RESTRICT restrict
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * Component 1: 2D Morton Z-Order Encode / Decode Bijection (32-bit & 64-bit)
 * ============================================================================ */

static inline uint32_t zc_morton2d_part1by1_swar(uint32_t n) {
    n &= UINT32_C(0x0000FFFF);
    n = (n ^ (n << 8u)) & UINT32_C(0x00FF00FF);
    n = (n ^ (n << 4u)) & UINT32_C(0x0F0F0F0F);
    n = (n ^ (n << 2u)) & UINT32_C(0x33333333);
    n = (n ^ (n << 1u)) & UINT32_C(0x55555555);
    return n;
}

static inline uint32_t zc_morton2d_compact1by1_swar(uint32_t x) {
    x &= UINT32_C(0x55555555);
    x = (x ^ (x >> 1u)) & UINT32_C(0x33333333);
    x = (x ^ (x >> 2u)) & UINT32_C(0x0F0F0F0F);
    x = (x ^ (x >> 4u)) & UINT32_C(0x00FF00FF);
    x = (x ^ (x >> 8u)) & UINT32_C(0x0000FFFF);
    return x;
}

static inline uint32_t zc_morton2d_encode(uint16_t x, uint16_t y) {
#if defined(ZC_MORTON_USE_BMI2)
    return _pdep_u32((uint32_t)x, UINT32_C(0x55555555)) |
           _pdep_u32((uint32_t)y, UINT32_C(0xAAAAAAAA));
#else
    return zc_morton2d_part1by1_swar((uint32_t)x) |
           (zc_morton2d_part1by1_swar((uint32_t)y) << 1u);
#endif
}

static inline void zc_morton2d_decode(uint32_t m, uint16_t *out_x, uint16_t *out_y) {
#if defined(ZC_MORTON_USE_BMI2)
    uint32_t x = _pext_u32(m, UINT32_C(0x55555555));
    uint32_t y = _pext_u32(m, UINT32_C(0xAAAAAAAA));
#else
    uint32_t x = zc_morton2d_compact1by1_swar(m);
    uint32_t y = zc_morton2d_compact1by1_swar(m >> 1u);
#endif
    if (out_x != NULL) {
        *out_x = (uint16_t)x;
    }
    if (out_y != NULL) {
        *out_y = (uint16_t)y;
    }
}

static inline uint64_t zc_morton2d_part1by1_u64(uint32_t v) {
    uint64_t n = (uint64_t)v;
    n = (n ^ (n << 16u)) & UINT64_C(0x0000FFFF0000FFFF);
    n = (n ^ (n << 8u))  & UINT64_C(0x00FF00FF00FF00FF);
    n = (n ^ (n << 4u))  & UINT64_C(0x0F0F0F0F0F0F0F0F);
    n = (n ^ (n << 2u))  & UINT64_C(0x3333333333333333);
    n = (n ^ (n << 1u))  & UINT64_C(0x5555555555555555);
    return n;
}

static inline uint32_t zc_morton2d_compact1by1_u64(uint64_t x) {
    x &= UINT64_C(0x5555555555555555);
    x = (x ^ (x >> 1u))  & UINT64_C(0x3333333333333333);
    x = (x ^ (x >> 2u))  & UINT64_C(0x0F0F0F0F0F0F0F0F);
    x = (x ^ (x >> 4u))  & UINT64_C(0x00FF00FF00FF00FF);
    x = (x ^ (x >> 8u))  & UINT64_C(0x0000FFFF0000FFFF);
    x = (x ^ (x >> 16u)) & UINT64_C(0x00000000FFFFFFFF);
    return (uint32_t)x;
}

static inline uint64_t zc_morton2d_encode64(uint32_t x, uint32_t y) {
#if defined(ZC_MORTON_USE_BMI2) && (defined(__x86_64__) || defined(_M_X64))
    return _pdep_u64((uint64_t)x, UINT64_C(0x5555555555555555)) |
           _pdep_u64((uint64_t)y, UINT64_C(0xAAAAAAAAAAAAAAAA));
#else
    return zc_morton2d_part1by1_u64(x) | (zc_morton2d_part1by1_u64(y) << 1u);
#endif
}

static inline void zc_morton2d_decode64(uint64_t m, uint32_t *out_x, uint32_t *out_y) {
#if defined(ZC_MORTON_USE_BMI2) && (defined(__x86_64__) || defined(_M_X64))
    uint64_t x = _pext_u64(m, UINT64_C(0x5555555555555555));
    uint64_t y = _pext_u64(m, UINT64_C(0xAAAAAAAAAAAAAAAA));
#else
    uint64_t x = (uint64_t)zc_morton2d_compact1by1_u64(m);
    uint64_t y = (uint64_t)zc_morton2d_compact1by1_u64(m >> 1u);
#endif
    if (out_x != NULL) {
        *out_x = (uint32_t)x;
    }
    if (out_y != NULL) {
        *out_y = (uint32_t)y;
    }
}

/* ============================================================================
 * Component 2: O(1) Dilated-Integer Neighbor Arithmetic (Zero Decode/Re-Encode)
 * ============================================================================ */

static inline uint32_t zc_morton2d_inc_x(uint32_t m) {
    return (((m | UINT32_C(0xAAAAAAAA)) + UINT32_C(1)) & UINT32_C(0x55555555)) |
           (m & UINT32_C(0xAAAAAAAA));
}

static inline uint32_t zc_morton2d_inc_y(uint32_t m) {
    return (((m | UINT32_C(0x55555555)) + UINT32_C(1)) & UINT32_C(0xAAAAAAAA)) |
           (m & UINT32_C(0x55555555));
}

static inline uint32_t zc_morton2d_dec_x(uint32_t m) {
    return (((m & UINT32_C(0x55555555)) - UINT32_C(1)) & UINT32_C(0x55555555)) |
           (m & UINT32_C(0xAAAAAAAA));
}

static inline uint32_t zc_morton2d_dec_y(uint32_t m) {
    return (((m & UINT32_C(0xAAAAAAAA)) - UINT32_C(1)) & UINT32_C(0xAAAAAAAA)) |
           (m & UINT32_C(0x55555555));
}

static inline uint64_t zc_morton2d_inc_x64(uint64_t m) {
    return (((m | UINT64_C(0xAAAAAAAAAAAAAAAA)) + UINT64_C(1)) & UINT64_C(0x5555555555555555)) |
           (m & UINT64_C(0xAAAAAAAAAAAAAAAA));
}

static inline uint64_t zc_morton2d_inc_y64(uint64_t m) {
    return (((m | UINT64_C(0x5555555555555555)) + UINT64_C(1)) & UINT64_C(0xAAAAAAAAAAAAAAAA)) |
           (m & UINT64_C(0x5555555555555555));
}

/* ============================================================================
 * Component 3: Morton-Hybrid Tiled 2D Grid (`ZcMortonGrid2D`)
 *
 * Micro-tiles of size B x B (B = 1 << tile_shift, default 8 or 16) are stored
 * row-major for full 8-wide SIMD inside each tile; macro-tiles are ordered by
 * Morton Z-order `morton2d(tx, ty)` up to power-of-two padded side for optimal
 * L1/L2/TLB 2D spatial locality.
 * ============================================================================ */

typedef struct ZcMortonGrid2D {
    uint32_t rows;
    uint32_t cols;
    uint32_t tile_shift;      /* B = 1 << tile_shift (e.g., 3 -> 8x8, 4 -> 16x16) */
    uint32_t tile_dim;        /* B */
    uint32_t tile_mask;       /* B - 1 */
    uint32_t tiles_x;         /* ceil(cols / B) */
    uint32_t tiles_y;         /* ceil(rows / B) */
    uint32_t morton_pow2_dim; /* next power-of-two >= max(tiles_x, tiles_y) */
} ZcMortonGrid2D;

static inline uint32_t zc_morton_next_pow2_u32(uint32_t v) {
    uint32_t p = 1u;
    while (p < v && p < UINT32_C(0x80000000)) {
        p <<= 1u;
    }
    return p;
}

static inline bool zc_morton_grid_init(
    ZcMortonGrid2D *g,
    uint32_t rows,
    uint32_t cols,
    uint32_t tile_shift
) {
    if (g == NULL || rows == 0u || cols == 0u || tile_shift > 8u) {
        return false;
    }
    uint32_t b  = UINT32_C(1) << tile_shift;
    uint32_t tx = (cols + b - 1u) / b;
    uint32_t ty = (rows + b - 1u) / b;
    uint32_t max_t = (tx > ty) ? tx : ty;
    if (max_t > 65535u) {
        return false;
    }
    g->rows            = rows;
    g->cols            = cols;
    g->tile_shift      = tile_shift;
    g->tile_dim        = b;
    g->tile_mask       = b - 1u;
    g->tiles_x         = tx;
    g->tiles_y         = ty;
    g->morton_pow2_dim = zc_morton_next_pow2_u32(max_t);
    return true;
}

static inline size_t zc_morton_grid_required_elems(const ZcMortonGrid2D *g) {
    if (g == NULL) {
        return 0u;
    }
    size_t macro_slots = (size_t)g->morton_pow2_dim * (size_t)g->morton_pow2_dim;
    size_t tile_elems  = (size_t)g->tile_dim * (size_t)g->tile_dim;
    return macro_slots * tile_elems;
}

static inline size_t zc_morton_grid_index(const ZcMortonGrid2D *g, uint32_t row, uint32_t col) {
    uint32_t tx = col >> g->tile_shift;
    uint32_t ty = row >> g->tile_shift;
    uint32_t lx = col & g->tile_mask;
    uint32_t ly = row & g->tile_mask;
    uint32_t macro = zc_morton2d_encode((uint16_t)tx, (uint16_t)ty);
    size_t tile_area = (size_t)g->tile_dim * (size_t)g->tile_dim;
    return (size_t)macro * tile_area + ((size_t)ly << g->tile_shift) + (size_t)lx;
}

/*
 * Zero-padding conflict-free XOR-involution column bank swizzle:
 *   swz_x = (lx ^ ly) & tile_mask
 * Self-inverse involution for every (ly, lx) in [0, B-1]^2:
 *   zc_morton_xor_swizzle_col(ly, zc_morton_xor_swizzle_col(ly, lx, mask), mask) == lx.
 * Eliminates power-of-two SRAM / shared-memory bank conflicts on both row and
 * column accesses with strictly 0 bytes of padding overhead.
 */
static inline uint32_t zc_morton_xor_swizzle_col(
    uint32_t ly,
    uint32_t lx,
    uint32_t tile_mask
) {
    return (lx ^ ly) & tile_mask;
}

/* Composed Morton Z-order macro-tile + XOR-swizzled micro-tile linear index.
 * Strictly bijective over all (y, x) coordinates with exact 0-padding area. */
static inline size_t zc_morton_swizzled_idx(
    const ZcMortonGrid2D *g,
    uint32_t y,
    uint32_t x
) {
    uint32_t tx = x >> g->tile_shift;
    uint32_t ty = y >> g->tile_shift;
    uint32_t lx = x & g->tile_mask;
    uint32_t ly = y & g->tile_mask;
    uint32_t swz_x = zc_morton_xor_swizzle_col(ly, lx, g->tile_mask);
    uint32_t macro = zc_morton2d_encode((uint16_t)tx, (uint16_t)ty);
    size_t tile_area = (size_t)g->tile_dim * (size_t)g->tile_dim;
    return (size_t)macro * tile_area + ((size_t)ly << g->tile_shift) + (size_t)swz_x;
}

/* Exact inverse of `zc_morton_swizzled_idx` (recovers `(y, x)` via Morton decode + XOR involution). */
static inline void zc_morton_swizzled_decode(
    const ZcMortonGrid2D *g,
    size_t idx,
    uint32_t *out_y,
    uint32_t *out_x
) {
    uint32_t shift2 = g->tile_shift * 2u;
    size_t tile_area = (size_t)g->tile_dim * (size_t)g->tile_dim;
    uint32_t macro = (uint32_t)(idx >> shift2);
    uint32_t local = (uint32_t)(idx & (tile_area - 1u));
    uint32_t ly = local >> g->tile_shift;
    uint32_t swz_x = local & g->tile_mask;
    uint32_t lx = zc_morton_xor_swizzle_col(ly, swz_x, g->tile_mask);
    uint16_t tx = 0u;
    uint16_t ty = 0u;
    zc_morton2d_decode(macro, &tx, &ty);
    if (out_y != NULL) {
        *out_y = ((uint32_t)ty << g->tile_shift) | ly;
    }
    if (out_x != NULL) {
        *out_x = ((uint32_t)tx << g->tile_shift) | lx;
    }
}

/* ============================================================================
 * Component 4: L1/L2 Cache-Aware 2D Auto-Tiling Helpers (Transpose & Stencil)
 * ============================================================================ */

#define ZC_TILE2D_DEFAULT_L1_BUDGET ((uint32_t)(16u * 1024u))

/* Exact integer AARA tile selector: largest power-of-two T in [8, 64] such that
 *   num_arrays * T * T * elem_bytes <= l1_budget_bytes */
static inline uint32_t zc_tile2d_choose_tile(
    uint32_t num_arrays,
    uint32_t elem_bytes,
    uint32_t l1_budget_bytes
) {
    if (num_arrays == 0u || elem_bytes == 0u) {
        return 32u;
    }
    uint32_t budget = (l1_budget_bytes == 0u) ? ZC_TILE2D_DEFAULT_L1_BUDGET : l1_budget_bytes;
    uint32_t best = 8u;
    for (uint32_t t = 8u; t <= 64u; t <<= 1u) {
        uint64_t ws = (uint64_t)num_arrays * (uint64_t)t * (uint64_t)t * (uint64_t)elem_bytes;
        if (ws <= (uint64_t)budget) {
            best = t;
        }
    }
    return best;
}

/* Cache-tiled 2D out-of-place transpose (`u32`, works for `f32`/`i32` bit-patterns) */
static inline void zc_tile2d_transpose_u32(
    const uint32_t * ZC_MORTON_RESTRICT src,
    uint32_t * ZC_MORTON_RESTRICT dst,
    uint32_t rows,
    uint32_t cols,
    uint32_t tile
) {
    if (src == NULL || dst == NULL || rows == 0u || cols == 0u) {
        return;
    }
    uint32_t T = (tile == 0u) ? zc_tile2d_choose_tile(2u, (uint32_t)sizeof(uint32_t), 0u) : tile;
    for (uint32_t ii = 0u; ii < rows; ii += T) {
        uint32_t i_end = (ii + T < rows) ? (ii + T) : rows;
        for (uint32_t jj = 0u; jj < cols; jj += T) {
            uint32_t j_end = (jj + T < cols) ? (jj + T) : cols;
            for (uint32_t i = ii; i < i_end; ++i) {
                size_t row_off = (size_t)i * (size_t)cols;
                for (uint32_t j = jj; j < j_end; ++j) {
                    dst[(size_t)j * (size_t)rows + (size_t)i] = src[row_off + (size_t)j];
                }
            }
        }
    }
}

/* Cache-tiled 2D out-of-place transpose (`u64`, works for `f64`/`i64` bit-patterns) */
static inline void zc_tile2d_transpose_u64(
    const uint64_t * ZC_MORTON_RESTRICT src,
    uint64_t * ZC_MORTON_RESTRICT dst,
    uint32_t rows,
    uint32_t cols,
    uint32_t tile
) {
    if (src == NULL || dst == NULL || rows == 0u || cols == 0u) {
        return;
    }
    uint32_t T = (tile == 0u) ? zc_tile2d_choose_tile(2u, (uint32_t)sizeof(uint64_t), 0u) : tile;
    for (uint32_t ii = 0u; ii < rows; ii += T) {
        uint32_t i_end = (ii + T < rows) ? (ii + T) : rows;
        for (uint32_t jj = 0u; jj < cols; jj += T) {
            uint32_t j_end = (jj + T < cols) ? (jj + T) : cols;
            for (uint32_t i = ii; i < i_end; ++i) {
                size_t row_off = (size_t)i * (size_t)cols;
                for (uint32_t j = jj; j < j_end; ++j) {
                    dst[(size_t)j * (size_t)rows + (size_t)i] = src[row_off + (size_t)j];
                }
            }
        }
    }
}

/* Exact UB-free integer 5-point 2D Jacobi stencil kernel:
 *   dst[i, j] = (4*src[i, j] + src[i-1, j] + src[i+1, j] + src[i, j-1] + src[i, j+1]) / 8
 * (wrapping arithmetic for total determinism, preserving boundary cells). */
static inline int64_t zc_tile2d_stencil5_kernel(
    int64_t c, int64_t n, int64_t s, int64_t w, int64_t e
) {
    uint64_t sum = ((uint64_t)c << 2u) + (uint64_t)n + (uint64_t)s + (uint64_t)w + (uint64_t)e;
    int64_t signed_sum = 0;
    memcpy(&signed_sum, &sum, sizeof(signed_sum));
    return signed_sum / 8;
}

/* L1/L2 Cache-Tiled 5-Point 2D Jacobi Stencil (row-major buffers) */
static inline void zc_tile2d_stencil5_i64(
    const int64_t * ZC_MORTON_RESTRICT src,
    int64_t * ZC_MORTON_RESTRICT dst,
    uint32_t rows,
    uint32_t cols,
    uint32_t tile
) {
    if (src == NULL || dst == NULL || rows < 3u || cols < 3u) {
        return;
    }
    uint32_t T = (tile == 0u) ? zc_tile2d_choose_tile(2u, (uint32_t)sizeof(int64_t), 0u) : tile;
    /* Copy boundary halo cells */
    memcpy(dst, src, (size_t)cols * sizeof(int64_t));
    memcpy(dst + (size_t)(rows - 1u) * (size_t)cols,
           src + (size_t)(rows - 1u) * (size_t)cols,
           (size_t)cols * sizeof(int64_t));
    for (uint32_t i = 1u; i + 1u < rows; ++i) {
        size_t ro = (size_t)i * (size_t)cols;
        dst[ro]              = src[ro];
        dst[ro + cols - 1u]  = src[ro + cols - 1u];
    }

    for (uint32_t ii = 1u; ii + 1u < rows; ii += T) {
        uint32_t i_end = (ii + T < rows - 1u) ? (ii + T) : (rows - 1u);
        for (uint32_t jj = 1u; jj + 1u < cols; jj += T) {
            uint32_t j_end = (jj + T < cols - 1u) ? (jj + T) : (cols - 1u);
            for (uint32_t i = ii; i < i_end; ++i) {
                size_t r_prev = (size_t)(i - 1u) * (size_t)cols;
                size_t r_cur  = (size_t)i * (size_t)cols;
                size_t r_next = (size_t)(i + 1u) * (size_t)cols;
                for (uint32_t j = jj; j < j_end; ++j) {
                    dst[r_cur + j] = zc_tile2d_stencil5_kernel(
                        src[r_cur + j],
                        src[r_prev + j],
                        src[r_next + j],
                        src[r_cur + j - 1u],
                        src[r_cur + j + 1u]
                    );
                }
            }
        }
    }
}

/* Morton-Hybrid 5-Point 2D Stencil: traverses macro-tiles in Morton Z-order! */
static inline void zc_morton_stencil5_i64(
    const ZcMortonGrid2D *g,
    const int64_t * ZC_MORTON_RESTRICT src,
    int64_t * ZC_MORTON_RESTRICT dst
) {
    if (g == NULL || src == NULL || dst == NULL || g->rows < 3u || g->cols < 3u) {
        return;
    }
    uint32_t b = g->tile_dim;
    size_t tile_area = (size_t)b * (size_t)b;
    uint32_t total_macro = g->morton_pow2_dim * g->morton_pow2_dim;

    for (uint32_t m = 0u; m < total_macro; ++m) {
        uint16_t tx = 0u;
        uint16_t ty = 0u;
        zc_morton2d_decode(m, &tx, &ty);
        if ((uint32_t)tx >= g->tiles_x || (uint32_t)ty >= g->tiles_y) {
            continue;
        }
        uint32_t base_r = (uint32_t)ty << g->tile_shift;
        uint32_t base_c = (uint32_t)tx << g->tile_shift;
        uint32_t max_lr = (base_r + b <= g->rows) ? b : (g->rows - base_r);
        uint32_t max_lc = (base_c + b <= g->cols) ? b : (g->cols - base_c);

        size_t tile_base = (size_t)m * tile_area;
        const int64_t *tsrc = src + tile_base;
        int64_t       *tdst = dst + tile_base;

        /* Precompute dilated-integer neighbor macro-tile bases in O(1) */
        const int64_t *north_tile = ((uint32_t)ty > 0u)
            ? (src + (size_t)zc_morton2d_dec_y(m) * tile_area) : NULL;
        const int64_t *south_tile = ((uint32_t)ty + 1u < g->tiles_y)
            ? (src + (size_t)zc_morton2d_inc_y(m) * tile_area) : NULL;
        const int64_t *west_tile  = ((uint32_t)tx > 0u)
            ? (src + (size_t)zc_morton2d_dec_x(m) * tile_area) : NULL;
        const int64_t *east_tile  = ((uint32_t)tx + 1u < g->tiles_x)
            ? (src + (size_t)zc_morton2d_inc_x(m) * tile_area) : NULL;

        /* Fast branchless interior for full interior macro-tiles (SIMD-vectorizable!) */
        bool full_interior_tile = (max_lr == b) && (max_lc == b) &&
                                  (base_r > 0u) && (base_r + b < g->rows) &&
                                  (base_c > 0u) && (base_c + b < g->cols);
        if (full_interior_tile) {
            /* Interior rows 1..b-2, cols 1..b-2: zero branches! */
            for (uint32_t lr = 1u; lr + 1u < b; ++lr) {
                size_t r_prev = ((size_t)(lr - 1u) << g->tile_shift);
                size_t r_cur  = ((size_t)lr << g->tile_shift);
                size_t r_next = ((size_t)(lr + 1u) << g->tile_shift);
                for (uint32_t lc = 1u; lc + 1u < b; ++lc) {
                    tdst[r_cur + lc] = zc_tile2d_stencil5_kernel(
                        tsrc[r_cur + lc], tsrc[r_prev + lc], tsrc[r_next + lc],
                        tsrc[r_cur + lc - 1u], tsrc[r_cur + lc + 1u]);
                }
                /* West & east border columns of interior rows */
                tdst[r_cur] = zc_tile2d_stencil5_kernel(
                    tsrc[r_cur], tsrc[r_prev], tsrc[r_next],
                    west_tile[r_cur + (size_t)(b - 1u)], tsrc[r_cur + 1u]);
                tdst[r_cur + b - 1u] = zc_tile2d_stencil5_kernel(
                    tsrc[r_cur + b - 1u], tsrc[r_prev + b - 1u], tsrc[r_next + b - 1u],
                    tsrc[r_cur + b - 2u], east_tile[r_cur]);
            }
            /* Top row (lr == 0) & bottom row (lr == b - 1) */
            size_t bot_row = ((size_t)(b - 1u) << g->tile_shift);
            for (uint32_t lc = 0u; lc < b; ++lc) {
                int64_t vw0 = (lc > 0u) ? tsrc[lc - 1u] : west_tile[b - 1u];
                int64_t ve0 = (lc + 1u < b) ? tsrc[lc + 1u] : east_tile[0u];
                tdst[lc] = zc_tile2d_stencil5_kernel(
                    tsrc[lc], north_tile[bot_row + lc], tsrc[b + lc], vw0, ve0);

                int64_t vw1 = (lc > 0u) ? tsrc[bot_row + lc - 1u] : west_tile[bot_row + b - 1u];
                int64_t ve1 = (lc + 1u < b) ? tsrc[bot_row + lc + 1u] : east_tile[bot_row];
                tdst[bot_row + lc] = zc_tile2d_stencil5_kernel(
                    tsrc[bot_row + lc], tsrc[bot_row - b + lc], south_tile[lc], vw1, ve1);
            }
            continue;
        }

        for (uint32_t lr = 0u; lr < max_lr; ++lr) {
            uint32_t r = base_r + lr;
            size_t row_off = ((size_t)lr << g->tile_shift);
            for (uint32_t lc = 0u; lc < max_lc; ++lc) {
                uint32_t c = base_c + lc;
                if (r == 0u || r + 1u == g->rows || c == 0u || c + 1u == g->cols) {
                    tdst[row_off + lc] = tsrc[row_off + lc];
                    continue;
                }
                int64_t vc = tsrc[row_off + lc];
                int64_t vn = (lr > 0u)
                    ? tsrc[row_off - (size_t)b + lc]
                    : north_tile[((size_t)(b - 1u) << g->tile_shift) + lc];
                int64_t vs = (lr + 1u < b)
                    ? tsrc[row_off + (size_t)b + lc]
                    : south_tile[lc];
                int64_t vw = (lc > 0u)
                    ? tsrc[row_off + lc - 1u]
                    : west_tile[row_off + (size_t)(b - 1u)];
                int64_t ve = (lc + 1u < b)
                    ? tsrc[row_off + lc + 1u]
                    : east_tile[row_off];
                tdst[row_off + lc] = zc_tile2d_stencil5_kernel(vc, vn, vs, vw, ve);
            }
        }
    }
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_MORTON_TILE_H */
