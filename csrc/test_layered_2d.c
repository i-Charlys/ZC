/*
 * test_layered_2d.c — Correctness & Head-to-Head Benchmark Suite for zc_layered_2d.h
 *
 * Build & run (no -lm required):
 *   cc -std=c11 -O3 -Wall -Wextra -Werror -UNDEBUG test_layered_2d.c -o /tmp/test_layered_2d_opt
 *   cc -std=c11 -O1 -g -Wall -Wextra -Wpedantic -Werror -UNDEBUG \
 *      -fsanitize=undefined -fno-sanitize-recover=all test_layered_2d.c -o /tmp/test_layered_2d_ubsan
 */

#define _POSIX_C_SOURCE 200809L

#include "zc_layered_2d.h"

#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

_Static_assert(sizeof(ZcTriplane2D64) == 64u + 3u * 4096u * sizeof(int32_t),
               "ZcTriplane2D64 exact packed size check");
_Static_assert(offsetof(ZcTriplane2D64, plane_xy) == 64u,
               "ZcTriplane2D64 64-byte plane alignment");

/* Static backing buffers (zero malloc anywhere in test or benchmark). */
static int32_t g_dense_grid[ZC_L2D_DENSE_VOXELS];
static ZcSliceStack2D64 g_slice_stack;
static ZcTriplane2D64 g_triplane;
static int64_t g_fit_scratch[3u * ZC_L2D_SLICE_CELLS];
static int32_t g_edit_slice_buf[ZC_L2D_SLICE_CELLS];
static int32_t g_edit_row_xz[ZC_L2D_DIM_N];
static int32_t g_edit_row_yz[ZC_L2D_DIM_N];

static uint64_t now_ns(void) {
    struct timespec ts;
    int rc = clock_gettime(CLOCK_MONOTONIC, &ts);
    assert(rc == 0);
    return (uint64_t)ts.tv_sec * 1000000000ull + (uint64_t)ts.tv_nsec;
}

static inline uint32_t xorshift32(uint32_t *state) {
    uint32_t x = *state;
    x ^= x << 13u;
    x ^= x >> 17u;
    x ^= x << 5u;
    *state = x;
    return x;
}

/* Portable Newton-Raphson sqrt so test links cleanly without -lm. */
static double test_sqrt_d(double x) {
    if (x <= 0.0) {
        return 0.0;
    }
    double g = x > 1.0 ? x * 0.5 : 1.0;
    for (int i = 0; i < 40; ++i) {
        g = 0.5 * (g + x / g);
    }
    return g;
}

static int32_t double_to_q16(double v) {
    double scaled = v * (double)ZC_L2D_Q16_ONE;
    if (scaled >= 0.0) {
        return (int32_t)(scaled + 0.5);
    }
    return (int32_t)(scaled - 0.5);
}

/* ============================================================================
 * 1. Correctness Unit Tests
 * ============================================================================ */

static void test_morton6_bijection(void) {
    uint8_t seen[ZC_L2D_SLICE_CELLS];
    memset(seen, 0, sizeof(seen));

    for (uint32_t y = 0u; y < ZC_L2D_DIM_N; ++y) {
        for (uint32_t x = 0u; x < ZC_L2D_DIM_N; ++x) {
            uint32_t m = zc_l2d_morton2d_encode6(x, y);
            assert(m < ZC_L2D_SLICE_CELLS);
            assert(seen[m] == 0u);
            seen[m] = 1u;

            uint32_t dx = 0u, dy = 0u;
            zc_l2d_morton2d_decode6(m, &dx, &dy);
            assert(dx == x && dy == y);

            /* Verify 8x8 tile mapping: m >> 6 depends only on (x >> 3, y >> 3). */
            uint32_t tid = m >> 6u;
            uint32_t expected_tid = zc_l2d_morton2d_encode6(x >> 3u, y >> 3u);
            assert(tid == expected_tid);
            assert(tid < ZC_L2D_TILES_PER_SLICE);
        }
    }
}

static void test_disjoint_slices_and_dirty_flush(void) {
    zc_slice_stack_init(&g_slice_stack.meta, g_slice_stack.cells, ZC_L2D_MAX_SLICES);

    /* Prove all distinct slice handles are strictly disjoint. */
    for (uint32_t z1 = 0u; z1 < ZC_L2D_MAX_SLICES; ++z1) {
        ZcSliceHandle h1 = zc_slice_stack_handle(&g_slice_stack.meta, z1);
        assert((h1.cell_offset * sizeof(int32_t)) % 64u == 0u);
        for (uint32_t z2 = 0u; z2 < ZC_L2D_MAX_SLICES; ++z2) {
            ZcSliceHandle h2 = zc_slice_stack_handle(&g_slice_stack.meta, z2);
            if (z1 != z2) {
                assert(zc_slice_handles_disjoint(h1, h2));
            } else {
                assert(!zc_slice_handles_disjoint(h1, h2));
            }
        }
    }

    /* Single-voxel edits mark only exact slices & 8x8 tiles dirty. */
    zc_slice_stack_set(&g_slice_stack.meta, g_slice_stack.cells, 5u, 7u, 3u, 1000);
    zc_slice_stack_set(&g_slice_stack.meta, g_slice_stack.cells, 60u, 61u, 19u, -250);
    assert(zc_l2d_popcount64(g_slice_stack.meta.dirty_slices) == 2u);
    assert(zc_l2d_popcount64(g_slice_stack.meta.dirty_tiles[3]) == 1u);
    assert(zc_l2d_popcount64(g_slice_stack.meta.dirty_tiles[19]) == 1u);

    ZcSliceFlushStats st = zc_slice_stack_flush_dirty(&g_slice_stack.meta, g_slice_stack.cells);
    assert(st.dirty_slices_flushed == 2u);
    assert(st.dirty_tiles_flushed == 2u);
    assert(st.cells_visited == 2u * ZC_L2D_SLICE_CELLS);
    assert(st.total_volume_sum == 750);
    assert(g_slice_stack.meta.slice_max[3] == 1000);
    assert(g_slice_stack.meta.slice_min[19] == -250);
    assert(g_slice_stack.meta.dirty_slices == 0u);

    /* Tile-granular flush visits ONLY 64 cells for a 1-voxel edit. */
    zc_slice_stack_set(&g_slice_stack.meta, g_slice_stack.cells, 5u, 7u, 3u, 2000);
    int64_t tile_sum = 0;
    ZcSliceFlushStats tst = zc_slice_stack_flush_dirty_tiles(
        &g_slice_stack.meta, g_slice_stack.cells, &tile_sum);
    assert(tst.dirty_slices_flushed == 1u);
    assert(tst.dirty_tiles_flushed == 1u);
    assert(tst.cells_visited == ZC_L2D_TILE_CELLS);
    assert(tile_sum == 2000);
}

/* ============================================================================
 * 2. Numerical Parity & Honest Non-Separable Error Evaluation
 * ============================================================================ */

typedef struct FieldErrorStats {
    int64_t max_abs_ticks;
    double  max_abs_real;
    double  mae_real;
    double  rmse_real;
    double  rel_rmse_pct;
} FieldErrorStats;

static FieldErrorStats eval_triplane_error(const int32_t *dense_xyz,
                                           const ZcTriplane2D64 *tp) {
    int64_t max_abs = 0;
    double sum_abs = 0.0;
    double sum_sq_err = 0.0;
    double sum_sq_ref = 0.0;
    const double inv_q16 = 1.0 / (double)ZC_L2D_Q16_ONE;

    for (uint32_t z = 0u; z < ZC_L2D_DIM_N; ++z) {
        for (uint32_t y = 0u; y < ZC_L2D_DIM_N; ++y) {
            for (uint32_t x = 0u; x < ZC_L2D_DIM_N; ++x) {
                int64_t ref = (int64_t)dense_xyz[zc_l2d_dense3d_index(x, y, z)];
                int64_t got = zc_triplane2d_query_i64(tp, x, y, z);
                int64_t diff = got - ref;
                int64_t adiff = diff < 0 ? -diff : diff;
                if (adiff > max_abs) {
                    max_abs = adiff;
                }
                double er = (double)adiff * inv_q16;
                double rr = (double)ref * inv_q16;
                sum_abs += er;
                sum_sq_err += er * er;
                sum_sq_ref += rr * rr;
            }
        }
    }

    FieldErrorStats out;
    out.max_abs_ticks = max_abs;
    out.max_abs_real = (double)max_abs * inv_q16;
    out.mae_real = sum_abs / (double)ZC_L2D_DENSE_VOXELS;
    out.rmse_real = test_sqrt_d(sum_sq_err / (double)ZC_L2D_DENSE_VOXELS);
    out.rel_rmse_pct = (sum_sq_ref > 0.0)
                     ? (100.0 * test_sqrt_d(sum_sq_err / sum_sq_ref))
                     : 0.0;
    return out;
}

static int64_t eval_slice_stack_max_err(const int32_t *dense_xyz,
                                        const ZcSliceStack2D64 *ss) {
    int64_t max_abs = 0;
    for (uint32_t z = 0u; z < ZC_L2D_DIM_N; ++z) {
        for (uint32_t y = 0u; y < ZC_L2D_DIM_N; ++y) {
            for (uint32_t x = 0u; x < ZC_L2D_DIM_N; ++x) {
                int64_t ref = (int64_t)dense_xyz[zc_l2d_dense3d_index(x, y, z)];
                int64_t got = (int64_t)zc_slice_stack_get(&ss->meta, ss->cells, x, y, z);
                int64_t diff = got - ref;
                int64_t adiff = diff < 0 ? -diff : diff;
                if (adiff > max_abs) {
                    max_abs = adiff;
                }
            }
        }
    }
    return max_abs;
}

static void run_numerical_parity_suite(void) {
    printf("\n=== Numerical Parity & Non-Separable Error (N=64, 262,144 voxels, Q16.16) ===\n");
    printf("%-34s | %-10s | %-10s | %-10s | %-10s\n",
           "Field / Representation", "MaxAbs(tk)", "MaxAbs", "RMSE", "RelRMSE%");
    printf("-----------------------------------+------------+------------+------------+-----------\n");

    /* Field A: Separable Quadratic Sphere: (x-32)^2 + (y-32)^2 + (z-32)^2 - 400 */
    zc_triplane2d_init(&g_triplane);
    for (uint32_t z = 0u; z < ZC_L2D_DIM_N; ++z) {
        int32_t dz = (int32_t)z - 32;
        for (uint32_t y = 0u; y < ZC_L2D_DIM_N; ++y) {
            int32_t dy = (int32_t)y - 32;
            for (uint32_t x = 0u; x < ZC_L2D_DIM_N; ++x) {
                int32_t dx = (int32_t)x - 32;
                int32_t v = (dx * dx + dy * dy + dz * dz - 400) * ZC_L2D_Q16_ONE;
                g_dense_grid[zc_l2d_dense3d_index(x, y, z)] = v;
            }
        }
    }
    for (uint32_t b = 0u; b < ZC_L2D_DIM_N; ++b) {
        int32_t db = (int32_t)b - 32;
        for (uint32_t a = 0u; a < ZC_L2D_DIM_N; ++a) {
            int32_t da = (int32_t)a - 32;
            zc_triplane2d_set_xy(&g_triplane, a, b, (da * da + db * db - 400) * ZC_L2D_Q16_ONE);
            zc_triplane2d_set_xz(&g_triplane, a, b, (db * db) * ZC_L2D_Q16_ONE);
            zc_triplane2d_set_yz(&g_triplane, a, b, 0);
        }
    }
    FieldErrorStats ea_dir = eval_triplane_error(g_dense_grid, &g_triplane);
    assert(ea_dir.max_abs_ticks == 0);

    zc_triplane2d_fit_from_dense(&g_triplane, g_dense_grid, g_fit_scratch);
    FieldErrorStats ea_fit = eval_triplane_error(g_dense_grid, &g_triplane);
    assert(ea_fit.max_abs_ticks <= 2);

    zc_slice_stack_init(&g_slice_stack.meta, g_slice_stack.cells, ZC_L2D_MAX_SLICES);
    zc_slice_stack_load_dense(&g_slice_stack.meta, g_slice_stack.cells, g_dense_grid);
    assert(eval_slice_stack_max_err(g_dense_grid, &g_slice_stack) == 0);

    printf("%-34s | %10lld | %10.6f | %10.6f | %8.4f%%\n",
           "A. QuadSphere (Triplane direct)", (long long)ea_dir.max_abs_ticks,
           ea_dir.max_abs_real, ea_dir.rmse_real, ea_dir.rel_rmse_pct);
    printf("%-34s | %10lld | %10.6f | %10.6f | %8.4f%%\n",
           "A. QuadSphere (Triplane ANOVA)", (long long)ea_fit.max_abs_ticks,
           ea_fit.max_abs_real, ea_fit.rmse_real, ea_fit.rel_rmse_pct);
    printf("%-34s | %10d | %10.6f | %10.6f | %8.4f%%\n",
           "A. QuadSphere (SliceStack K=64)", 0, 0.0, 0.0, 0.0);

    /* Field B: Pairwise-Coupled Bilinear Field: (x-32)(y-32) + (x-32)(z-32) + (y-32)(z-32) */
    zc_triplane2d_init(&g_triplane);
    for (uint32_t z = 0u; z < ZC_L2D_DIM_N; ++z) {
        int32_t dz = (int32_t)z - 32;
        for (uint32_t y = 0u; y < ZC_L2D_DIM_N; ++y) {
            int32_t dy = (int32_t)y - 32;
            for (uint32_t x = 0u; x < ZC_L2D_DIM_N; ++x) {
                int32_t dx = (int32_t)x - 32;
                int32_t v = (dx * dy + dx * dz + dy * dz) * ZC_L2D_Q16_ONE;
                g_dense_grid[zc_l2d_dense3d_index(x, y, z)] = v;
            }
        }
    }
    for (uint32_t b = 0u; b < ZC_L2D_DIM_N; ++b) {
        int32_t db = (int32_t)b - 32;
        for (uint32_t a = 0u; a < ZC_L2D_DIM_N; ++a) {
            int32_t da = (int32_t)a - 32;
            zc_triplane2d_set_xy(&g_triplane, a, b, (da * db) * ZC_L2D_Q16_ONE);
            zc_triplane2d_set_xz(&g_triplane, a, b, (da * db) * ZC_L2D_Q16_ONE);
            zc_triplane2d_set_yz(&g_triplane, a, b, (da * db) * ZC_L2D_Q16_ONE);
        }
    }
    FieldErrorStats eb_dir = eval_triplane_error(g_dense_grid, &g_triplane);
    assert(eb_dir.max_abs_ticks == 0);
    zc_triplane2d_fit_from_dense(&g_triplane, g_dense_grid, g_fit_scratch);
    FieldErrorStats eb_fit = eval_triplane_error(g_dense_grid, &g_triplane);
    assert(eb_fit.max_abs_ticks <= 2);

    printf("%-34s | %10lld | %10.6f | %10.6f | %8.4f%%\n",
           "B. Pairwise3D (Triplane direct)", (long long)eb_dir.max_abs_ticks,
           eb_dir.max_abs_real, eb_dir.rmse_real, eb_dir.rel_rmse_pct);
    printf("%-34s | %10lld | %10.6f | %10.6f | %8.4f%%\n",
           "B. Pairwise3D (Triplane ANOVA)", (long long)eb_fit.max_abs_ticks,
           eb_fit.max_abs_real, eb_fit.rmse_real, eb_fit.rel_rmse_pct);

    /* Field C (Non-separable): True Euclidean Sphere SDF sqrt(dx^2+dy^2+dz^2) - 20 */
    for (uint32_t z = 0u; z < ZC_L2D_DIM_N; ++z) {
        double dz = (double)z - 31.5;
        for (uint32_t y = 0u; y < ZC_L2D_DIM_N; ++y) {
            double dy = (double)y - 31.5;
            for (uint32_t x = 0u; x < ZC_L2D_DIM_N; ++x) {
                double dx = (double)x - 31.5;
                double sdf = test_sqrt_d(dx * dx + dy * dy + dz * dz) - 20.0;
                g_dense_grid[zc_l2d_dense3d_index(x, y, z)] = double_to_q16(sdf);
            }
        }
    }
    zc_triplane2d_fit_from_dense(&g_triplane, g_dense_grid, g_fit_scratch);
    FieldErrorStats ec = eval_triplane_error(g_dense_grid, &g_triplane);
    zc_slice_stack_load_dense(&g_slice_stack.meta, g_slice_stack.cells, g_dense_grid);
    assert(eval_slice_stack_max_err(g_dense_grid, &g_slice_stack) == 0);

    printf("%-34s | %10lld | %10.4f | %10.4f | %8.3f%%\n",
           "C. EuclSphereSDF (Triplane ANOVA)", (long long)ec.max_abs_ticks,
           ec.max_abs_real, ec.rmse_real, ec.rel_rmse_pct);
    printf("%-34s | %10d | %10.6f | %10.6f | %8.4f%%\n",
           "C. EuclSphereSDF (SliceStack K=64)", 0, 0.0, 0.0, 0.0);

    /* Field D (Non-separable): 3D Torus SDF (R=16, r=6) */
    for (uint32_t z = 0u; z < ZC_L2D_DIM_N; ++z) {
        double dz = (double)z - 31.5;
        for (uint32_t y = 0u; y < ZC_L2D_DIM_N; ++y) {
            double dy = (double)y - 31.5;
            for (uint32_t x = 0u; x < ZC_L2D_DIM_N; ++x) {
                double dx = (double)x - 31.5;
                double q = test_sqrt_d(dx * dx + dy * dy) - 16.0;
                double sdf = test_sqrt_d(q * q + dz * dz) - 6.0;
                g_dense_grid[zc_l2d_dense3d_index(x, y, z)] = double_to_q16(sdf);
            }
        }
    }
    zc_triplane2d_fit_from_dense(&g_triplane, g_dense_grid, g_fit_scratch);
    FieldErrorStats ed = eval_triplane_error(g_dense_grid, &g_triplane);
    zc_slice_stack_load_dense(&g_slice_stack.meta, g_slice_stack.cells, g_dense_grid);
    assert(eval_slice_stack_max_err(g_dense_grid, &g_slice_stack) == 0);

    printf("%-34s | %10lld | %10.4f | %10.4f | %8.3f%%\n",
           "D. TorusSDF (Triplane ANOVA)", (long long)ed.max_abs_ticks,
           ed.max_abs_real, ed.rmse_real, ed.rel_rmse_pct);

    /* Field E (Adversarial non-separable): Pure 3-way interaction (x-31.5)(y-31.5)(z-31.5)/1024 */
    for (uint32_t z = 0u; z < ZC_L2D_DIM_N; ++z) {
        double dz = (double)z - 31.5;
        for (uint32_t y = 0u; y < ZC_L2D_DIM_N; ++y) {
            double dy = (double)y - 31.5;
            for (uint32_t x = 0u; x < ZC_L2D_DIM_N; ++x) {
                double dx = (double)x - 31.5;
                double v = (dx * dy * dz) / 1024.0;
                g_dense_grid[zc_l2d_dense3d_index(x, y, z)] = double_to_q16(v);
            }
        }
    }
    zc_triplane2d_fit_from_dense(&g_triplane, g_dense_grid, g_fit_scratch);
    FieldErrorStats ee = eval_triplane_error(g_dense_grid, &g_triplane);
    assert(ee.rel_rmse_pct > 99.0); /* Orthogonal to all 2D planes */

    printf("%-34s | %10lld | %10.4f | %10.4f | %8.3f%%\n",
           "E. Pure3Way x*y*z (Triplane ANOVA)", (long long)ee.max_abs_ticks,
           ee.max_abs_real, ee.rmse_real, ee.rel_rmse_pct);
}

/* ============================================================================
 * 3. Head-to-Head Performance Benchmarks
 * ============================================================================ */

static void run_benchmarks(void) {
    /* Populate structures with Euclidean sphere SDF data for realistic queries. */
    for (uint32_t z = 0u; z < ZC_L2D_DIM_N; ++z) {
        double dz = (double)z - 31.5;
        for (uint32_t y = 0u; y < ZC_L2D_DIM_N; ++y) {
            double dy = (double)y - 31.5;
            for (uint32_t x = 0u; x < ZC_L2D_DIM_N; ++x) {
                double dx = (double)x - 31.5;
                double sdf = test_sqrt_d(dx * dx + dy * dy + dz * dz) - 20.0;
                g_dense_grid[zc_l2d_dense3d_index(x, y, z)] = double_to_q16(sdf);
            }
        }
    }
    zc_slice_stack_init(&g_slice_stack.meta, g_slice_stack.cells, ZC_L2D_MAX_SLICES);
    zc_slice_stack_load_dense(&g_slice_stack.meta, g_slice_stack.cells, g_dense_grid);
    (void)zc_slice_stack_flush_dirty(&g_slice_stack.meta, g_slice_stack.cells);
    zc_triplane2d_fit_from_dense(&g_triplane, g_dense_grid, g_fit_scratch);

    /* 3.1 Memory Footprint */
    size_t dense_bytes = sizeof(g_dense_grid);
    size_t stack_data_bytes = sizeof(g_slice_stack.cells);
    size_t stack_total_bytes = sizeof(g_slice_stack);
    size_t stack_k16_bytes = sizeof(ZcSliceStack2DMeta) + 16u * ZC_L2D_SLICE_CELLS * sizeof(int32_t);
    size_t tri_data_bytes = 3u * ZC_L2D_SLICE_CELLS * sizeof(int32_t);
    size_t tri_total_bytes = sizeof(g_triplane);

    printf("\n=== Memory Footprint (N=64, 4-byte Q16.16 cells) ===\n");
    printf("Dense 3D (64^3)           : %10zu B (%7.2f KiB)  [1.00x baseline]\n",
           dense_bytes, (double)dense_bytes / 1024.0);
    printf("SliceStack2D (K=64 full)  : %10zu B (%7.2f KiB)  [%.4fx dense; data=%zu B, meta=%zu B]\n",
           stack_total_bytes, (double)stack_total_bytes / 1024.0,
           (double)stack_total_bytes / (double)dense_bytes,
           stack_data_bytes, sizeof(ZcSliceStack2DMeta));
    printf("SliceStack2D (K=16 sparse): %10zu B (%7.2f KiB)  [%.2fx smaller]\n",
           stack_k16_bytes, (double)stack_k16_bytes / 1024.0,
           (double)dense_bytes / (double)stack_k16_bytes);
    printf("Triplane2D (3*64^2)       : %10zu B (%7.2f KiB)  [%.2fx smaller; data=%zu B = %.2fx]\n",
           tri_total_bytes, (double)tri_total_bytes / 1024.0,
           (double)dense_bytes / (double)tri_total_bytes,
           tri_data_bytes, (double)dense_bytes / (double)tri_data_bytes);

    /* 3.2 Random 3D Query Throughput (4,000,000 queries) */
    const uint32_t N_QUERIES = 4000000u;
    volatile int64_t sink = 0;

    uint32_t rng = 0x12345678u;
    uint64_t t0 = now_ns();
    int64_t acc_prng = 0;
    for (uint32_t i = 0u; i < N_QUERIES; ++i) {
        uint32_t r = xorshift32(&rng);
        acc_prng += (int64_t)(r & 0x3FFFFu);
    }
    uint64_t t_prng = now_ns() - t0;
    sink ^= acc_prng;

    rng = 0x12345678u;
    t0 = now_ns();
    int64_t acc_dense = 0;
    for (uint32_t i = 0u; i < N_QUERIES; ++i) {
        uint32_t r = xorshift32(&rng);
        uint32_t x = r & 63u;
        uint32_t y = (r >> 6u) & 63u;
        uint32_t z = (r >> 12u) & 63u;
        acc_dense += (int64_t)g_dense_grid[zc_l2d_dense3d_index(x, y, z)];
    }
    uint64_t t_dense = now_ns() - t0;
    sink ^= acc_dense;

    rng = 0x12345678u;
    t0 = now_ns();
    int64_t acc_stack = 0;
    for (uint32_t i = 0u; i < N_QUERIES; ++i) {
        uint32_t r = xorshift32(&rng);
        uint32_t x = r & 63u;
        uint32_t y = (r >> 6u) & 63u;
        uint32_t z = (r >> 12u) & 63u;
        acc_stack += (int64_t)zc_slice_stack_get(&g_slice_stack.meta, g_slice_stack.cells, x, y, z);
    }
    uint64_t t_stack = now_ns() - t0;
    sink ^= acc_stack;

    /* Exact sum parity check between Dense 3D and SliceStack2D over all 4M queries! */
    assert(acc_dense == acc_stack);

    rng = 0x12345678u;
    t0 = now_ns();
    int64_t acc_tri = 0;
    for (uint32_t i = 0u; i < N_QUERIES; ++i) {
        uint32_t r = xorshift32(&rng);
        uint32_t x = r & 63u;
        uint32_t y = (r >> 6u) & 63u;
        uint32_t z = (r >> 12u) & 63u;
        acc_tri += (int64_t)zc_triplane2d_query(&g_triplane, x, y, z);
    }
    uint64_t t_tri = now_ns() - t0;
    sink ^= acc_tri;

    double ns_prng  = (double)t_prng  / (double)N_QUERIES;
    double ns_dense = (double)t_dense / (double)N_QUERIES;
    double ns_stack = (double)t_stack / (double)N_QUERIES;
    double ns_tri   = (double)t_tri   / (double)N_QUERIES;

    printf("\n=== Random 3D Query Throughput (%u queries) ===\n", N_QUERIES);
    printf("PRNG-only baseline  : %6.2f ns/iter\n", ns_prng);
    printf("Dense 3D (64^3)     : %6.2f ns/query (%6.1f Mq/s) [1.00x]\n",
           ns_dense, 1000.0 / ns_dense);
    printf("SliceStack2D (K=64) : %6.2f ns/query (%6.1f Mq/s) [%.2fx vs Dense]\n",
           ns_stack, 1000.0 / ns_stack, ns_dense / ns_stack);
    printf("Triplane2D (3*64^2) : %6.2f ns/query (%6.1f Mq/s) [%.2fx vs Dense]\n",
           ns_tri, 1000.0 / ns_tri, ns_dense / ns_tri);

    /* 3.3 Incremental Single-Slice Edit Latency (ns/edit) */
    for (uint32_t i = 0u; i < ZC_L2D_SLICE_CELLS; ++i) {
        g_edit_slice_buf[i] = (int32_t)((i * 37u) & 0xFFFFu);
    }
    for (uint32_t i = 0u; i < ZC_L2D_DIM_N; ++i) {
        g_edit_row_xz[i] = (int32_t)(i * 1024u);
        g_edit_row_yz[i] = (int32_t)((63u - i) * 512u);
    }

    /* Dense 3D: edit 1 slice + full-volume summary scan (262,144 voxels). */
    const uint32_t N_DENSE_EDITS = 400u;
    t0 = now_ns();
    int64_t dense_edit_acc = 0;
    for (uint32_t it = 0u; it < N_DENSE_EDITS; ++it) {
        uint32_t z = it & 63u;
        g_edit_slice_buf[0] = (int32_t)it;
        memcpy(g_dense_grid + (size_t)(z * ZC_L2D_SLICE_CELLS),
               g_edit_slice_buf,
               ZC_L2D_SLICE_CELLS * sizeof(int32_t));
        int64_t sum = 0;
        int32_t vmin = g_dense_grid[0];
        int32_t vmax = g_dense_grid[0];
        for (uint32_t i = 0u; i < ZC_L2D_DENSE_VOXELS; ++i) {
            int32_t v = g_dense_grid[i];
            sum += (int64_t)v;
            if (v < vmin) { vmin = v; }
            if (v > vmax) { vmax = v; }
        }
        dense_edit_acc += sum + (int64_t)vmin + (int64_t)vmax;
    }
    uint64_t t_dense_edit = now_ns() - t0;
    sink ^= dense_edit_acc;

    /* SliceStack2D: write 1 disjoint Morton slice + O(|Delta|) flush_dirty (4,096 voxels). */
    const uint32_t N_STACK_EDITS = 10000u;
    t0 = now_ns();
    int64_t stack_edit_acc = 0;
    for (uint32_t it = 0u; it < N_STACK_EDITS; ++it) {
        uint32_t z = it & 63u;
        g_edit_slice_buf[0] = (int32_t)it;
        zc_slice_stack_write_slice(&g_slice_stack.meta, g_slice_stack.cells, z, g_edit_slice_buf);
        ZcSliceFlushStats st = zc_slice_stack_flush_dirty(&g_slice_stack.meta, g_slice_stack.cells);
        stack_edit_acc += st.total_volume_sum;
    }
    uint64_t t_stack_edit = now_ns() - t0;
    sink ^= stack_edit_acc;

    /* SliceStack2D: single-voxel edit + O(|dirty_tiles|) tile flush (64 voxels). */
    const uint32_t N_TILE_EDITS = 100000u;
    t0 = now_ns();
    int64_t tile_edit_acc = 0;
    for (uint32_t it = 0u; it < N_TILE_EDITS; ++it) {
        uint32_t x = it & 63u;
        uint32_t y = (it >> 6u) & 63u;
        uint32_t z = (it >> 12u) & 63u;
        zc_slice_stack_set(&g_slice_stack.meta, g_slice_stack.cells, x, y, z, (int32_t)it);
        int64_t tsum = 0;
        (void)zc_slice_stack_flush_dirty_tiles(&g_slice_stack.meta, g_slice_stack.cells, &tsum);
        tile_edit_acc += tsum;
    }
    uint64_t t_tile_edit = now_ns() - t0;
    sink ^= tile_edit_acc;

    /* Triplane2D: single-z-slice edit (128 cells, maintains exact volume sum in O(N)). */
    const uint32_t N_TRI_EDITS = 200000u;
    t0 = now_ns();
    int64_t tri_edit_acc = 0;
    for (uint32_t it = 0u; it < N_TRI_EDITS; ++it) {
        uint32_t z = it & 63u;
        g_edit_row_xz[0] = (int32_t)it;
        zc_triplane2d_edit_z_slice(&g_triplane, z, g_edit_row_xz, g_edit_row_yz);
        tri_edit_acc += g_triplane.total_volume_sum;
    }
    uint64_t t_tri_edit = now_ns() - t0;
    sink ^= tri_edit_acc;

    double ns_dense_edit = (double)t_dense_edit / (double)N_DENSE_EDITS;
    double ns_stack_edit = (double)t_stack_edit / (double)N_STACK_EDITS;
    double ns_tile_edit  = (double)t_tile_edit  / (double)N_TILE_EDITS;
    double ns_tri_edit   = (double)t_tri_edit   / (double)N_TRI_EDITS;

    printf("\n=== Incremental Single-Slice Edit Latency (ns/edit) ===\n");
    printf("Dense 3D (1-slice write + full 262,144-voxel scan) : %10.1f ns/edit [1.00x]\n",
           ns_dense_edit);
    printf("SliceStack2D (1-slice write + O(|Delta|) flush)    : %10.1f ns/edit [%.1fx faster]\n",
           ns_stack_edit, ns_dense_edit / ns_stack_edit);
    printf("SliceStack2D (1-voxel edit + 8x8 tile flush)       : %10.1f ns/edit [%.1fx faster]\n",
           ns_tile_edit, ns_dense_edit / ns_tile_edit);
    printf("Triplane2D (1-z-slice edit, 128 cells O(N))        : %10.1f ns/edit [%.1fx faster]\n",
           ns_tri_edit, ns_dense_edit / ns_tri_edit);

    printf("\n[sink=%lld] ALL TESTS & BENCHMARKS PASSED\n", (long long)sink);
}

int main(void) {
    test_morton6_bijection();
    test_disjoint_slices_and_dirty_flush();
    run_numerical_parity_suite();
    run_benchmarks();
    return 0;
}
