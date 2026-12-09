/*
 * test_cldms.c — Mathematical Correctness Suite & ARM64 Benchmarks for CLDSM
 *
 * Strict ISO C11, ZERO malloc/free, ZERO <stdlib.h>, ZERO <math.h>, ZERO __int128.
 * Compiles cleanly with:
 *   -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG
 *   -std=c11 -O1 -g -DZC_CLDMS_FAST_SAN -fsanitize=address,undefined -fno-sanitize-recover=all -Wpedantic
 */

#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

#include "zcvid_cldms.h"

/* ============================================================================
 * Deterministic PRNG (SplitMix64) & Portable ISO C11 Timer
 * ============================================================================ */

typedef struct {
    uint64_t state;
} ZcTestRng;

static uint64_t rng_next_u64(ZcTestRng *rng) {
    uint64_t z = (rng->state += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

static uint32_t rng_next_u32(ZcTestRng *rng) {
    return (uint32_t)(rng_next_u64(rng) >> 32);
}

static int64_t rng_range_i64(ZcTestRng *rng, int64_t lo, int64_t hi) {
    uint64_t span = (uint64_t)(hi - lo + 1);
    return lo + (int64_t)(rng_next_u64(rng) % span);
}

static double now_sec(void) {
    struct timespec ts;
    int ok = timespec_get(&ts, TIME_UTC);
    assert(ok == TIME_UTC);
    (void)ok;
    return (double)ts.tv_sec + ((double)ts.tv_nsec * 1e-9);
}

static volatile uint64_t g_bench_sink = 0u;

/* ============================================================================
 * Static Backing Buffers (0 heap allocations, 0 large stack frames)
 * ============================================================================ */

#define BENCH_DIM 1024u
#define WHT_BENCH_N 4096u
#define NTT_MAX_N 1024u

static int8_t   g_w_row[BENCH_DIM * BENCH_DIM];
static int8_t   g_w_col[BENCH_DIM * BENCH_DIM];
static int64_t  g_x_vec[BENCH_DIM];
static int64_t  g_x_save[BENCH_DIM];
static int64_t  g_z_buf[BENCH_DIM];
static uint8_t  g_sigma_buf[BENCH_DIM];
static int64_t  g_s_buf[BENCH_DIM];
static int64_t  g_y_buf[BENCH_DIM];
static int64_t  g_y_ref[BENCH_DIM];
static uint32_t g_sparse_idx[BENCH_DIM];
static int64_t  g_sparse_dx[BENCH_DIM];

static uint32_t g_ntt_a[NTT_MAX_N];
static uint32_t g_ntt_b[NTT_MAX_N];
static uint32_t g_ntt_out[NTT_MAX_N];
static uint32_t g_ntt_ref[NTT_MAX_N];
static uint32_t g_ntt_scratch[NTT_MAX_N * 3u];

static int64_t  g_wht_orig[WHT_BENCH_N];
static int64_t  g_wht_buf[WHT_BENCH_N];

static int64_t  g_pm_vec_a[BENCH_DIM];
static int64_t  g_pm_vec_b[BENCH_DIM];
static int64_t  g_pm_vec_sum[BENCH_DIM];
static uint32_t g_pm_k1_pows[BENCH_DIM];
static uint32_t g_pm_k2_pows[BENCH_DIM];

/* ============================================================================
 * TEST 1 — Pillar A: Chamber-Conditioned Tropical-Ring DBSP
 * ============================================================================ */

static void verify_trop_layer_invariants(
    const ZcTropDbspLayer *layer,
    const int64_t         *y_ref
) {
    uint32_t i;
    assert(memcmp(layer->y, y_ref, (size_t)layer->m * sizeof(int64_t)) == 0);
    for (i = 0u; i < layer->m; ++i) {
        int64_t sign = (layer->sigma[i] != 0u) ? 1 : -1;
        assert((layer->sigma[i] == 0u) || (layer->sigma[i] == 1u));
        assert(layer->s[i] >= 0);
        assert(layer->s[i] == sign * layer->z[i]);
        assert(layer->y[i] == ((layer->z[i] > 0) ? layer->z[i] : 0));
    }
}

static void test_pillar_a_tropical_dbsp(void) {
    ZcTestRng rng = { 0xC1D5A001ULL };
    ZcTropDbspLayer layer;
    uint32_t step;
    uint32_t i;
    int rc;

    /* 1a. Exact boundary & zero-crossing unit tests (4x4 identity matrix). */
    {
        static const int8_t w_id[16] = {
            1, 0, 0, 0,
            0, 1, 0, 0,
            0, 0, 1, 0,
            0, 0, 0, 1
        };
        int64_t x[4] = { 0, -5, 5, 0 };
        int64_t z[4], s[4], y[4], y_ref[4];
        uint8_t sig[4];
        uint32_t idx[4] = { 0u, 1u, 2u, 3u };
        int64_t  dx1[4] = { -1, 5, -5, 1 };    /* hits 0->-1, -5->0, 5->0, 0->+1 */
        int64_t  dx2[4] = { 1, 3, -4, -1 };    /* crosses -1->0, 0->+3, 0->-4, 1->0 */
        int64_t  dx3[4] = { 7, -10, 9, -2 };   /* crosses 0->+7, 3->-7, -4->+5, 0->-2 */
        uint32_t dup_idx[3] = { 0u, 0u, 2u };  /* duplicate index test */
        int64_t  dup_dx[3]  = { -5, -5, -10 };

        rc = zc_trop_dbsp_init(&layer, 4u, 4u, w_id, x, z, sig, s, y);
        assert(rc == ZC_CLDMS_OK);
        rc = zc_trop_dense_relu_ref(w_id, x, y_ref, 4u, 4u);
        assert(rc == ZC_CLDMS_OK);
        verify_trop_layer_invariants(&layer, y_ref);

        /* Step 1 */
        for (i = 0u; i < 4u; ++i) x[i] += dx1[i];
        assert(zc_trop_dbsp_step_sparse(&layer, idx, dx1, 4u) == ZC_CLDMS_OK);
        assert(zc_trop_dense_relu_ref(w_id, x, y_ref, 4u, 4u) == ZC_CLDMS_OK);
        verify_trop_layer_invariants(&layer, y_ref);

        /* Step 2 */
        for (i = 0u; i < 4u; ++i) x[i] += dx2[i];
        assert(zc_trop_dbsp_step_sparse(&layer, idx, dx2, 4u) == ZC_CLDMS_OK);
        assert(zc_trop_dense_relu_ref(w_id, x, y_ref, 4u, 4u) == ZC_CLDMS_OK);
        verify_trop_layer_invariants(&layer, y_ref);

        /* Step 3 */
        for (i = 0u; i < 4u; ++i) x[i] += dx3[i];
        assert(zc_trop_dbsp_step_sparse(&layer, idx, dx3, 4u) == ZC_CLDMS_OK);
        assert(zc_trop_dense_relu_ref(w_id, x, y_ref, 4u, 4u) == ZC_CLDMS_OK);
        verify_trop_layer_invariants(&layer, y_ref);

        /* Duplicate indices */
        for (i = 0u; i < 3u; ++i) x[dup_idx[i]] += dup_dx[i];
        assert(zc_trop_dbsp_step_sparse(&layer, dup_idx, dup_dx, 3u) == ZC_CLDMS_OK);
        assert(zc_trop_dense_relu_ref(w_id, x, y_ref, 4u, 4u) == ZC_CLDMS_OK);
        verify_trop_layer_invariants(&layer, y_ref);

        /* Zero-nnz step & out-of-bounds guard */
        assert(zc_trop_dbsp_step_sparse(&layer, NULL, NULL, 0u) == ZC_CLDMS_OK);
        {
            uint32_t bad_idx[1] = { 4u };
            int64_t  bad_dx[1]  = { 1 };
            assert(zc_trop_dbsp_step_sparse(&layer, bad_idx, bad_dx, 1u) == ZC_CLDMS_ERR_BOUNDS);
        }
    }

    /* 1b. 200 randomized intra-chamber & wall-crossing steps (row-major AND col-major). */
    for (int mode = 0; mode < 2; ++mode) {
        const uint32_t m = (mode == 0) ? 64u : 256u;
        const uint32_t n = (mode == 0) ? 64u : 256u;
        uint32_t k;

        for (i = 0u; i < m * n; ++i) {
            g_w_row[i] = (int8_t)rng_range_i64(&rng, -64, 63);
        }
        for (i = 0u; i < n; ++i) {
            g_x_vec[i] = rng_range_i64(&rng, -20, 20);
        }

        rc = zc_trop_dbsp_init(
            &layer, m, n, g_w_row, g_x_vec,
            g_z_buf, g_sigma_buf, g_s_buf, g_y_buf
        );
        assert(rc == ZC_CLDMS_OK);

        if (mode == 1) {
            assert(zc_trop_dbsp_transpose_w(g_w_row, g_w_col, m, n) == ZC_CLDMS_OK);
            assert(zc_trop_dbsp_attach_col_major(&layer, g_w_col) == ZC_CLDMS_OK);
        }

        assert(zc_trop_dense_relu_ref(g_w_row, g_x_vec, g_y_ref, m, n) == ZC_CLDMS_OK);
        verify_trop_layer_invariants(&layer, g_y_ref);

        for (step = 0u; step < 200u; ++step) {
            /* Alternate small intra-chamber perturbations and larger wall-crossing perturbations. */
            uint32_t nnz = 1u + (rng_next_u32(&rng) % (n / 8u));
            int64_t amp  = ((step % 4u) == 0u) ? 40 : 4;
            for (k = 0u; k < nnz; ++k) {
                uint32_t col = rng_next_u32(&rng) % n;
                int64_t  dv  = rng_range_i64(&rng, -amp, amp);
                g_sparse_idx[k] = col;
                g_sparse_dx[k]  = dv;
                g_x_vec[col]   += dv;
            }
            assert(zc_trop_dbsp_step_sparse(&layer, g_sparse_idx, g_sparse_dx, nnz) == ZC_CLDMS_OK);
            assert(zc_trop_dense_relu_ref(g_w_row, g_x_vec, g_y_ref, m, n) == ZC_CLDMS_OK);
            verify_trop_layer_invariants(&layer, g_y_ref);
        }
        assert(layer.wall_crossings > 0u);
        assert(layer.intrachamber_updates > 0u);
    }

    printf("[PASS] Pillar A — Tropical-Ring DBSP: 400 randomized steps (row/col-major), 100%% bit-exact\n");
}

/* ============================================================================
 * TEST 2 — Pillar B: Adelic 3-Place Silicon Arithmetic
 * ============================================================================ */

static void test_pillar_b_adelic_arithmetic(void) {
    ZcTestRng rng = { 0xADE11C02ULL };
    uint32_t i;

    /* 2a. 2-adic Hensel inverses (u32 & u64) + Coprime SRAM Stride recovery. */
    assert(zc_odd_inv_u32(0u) == 0u);
    assert(zc_odd_inv_u32(2u) == 0u);
    assert(zc_odd_inv_u64(0ULL) == 0ULL);
    assert(zc_odd_inv_u64(42ULL) == 0ULL);

    {
        static const uint32_t edge_u32[] = {
            1u, 3u, 5u, 7u, 17u, 255u,
            ZC_CLDMS_BABYBEAR_P, ZC_CLDMS_KOALABEAR_P, 0xFFFFFFFFu
        };
        for (i = 0u; i < (uint32_t)(sizeof(edge_u32) / sizeof(edge_u32[0])); ++i) {
            uint32_t v   = edge_u32[i];
            uint32_t inv = zc_odd_inv_u32(v);
            assert((uint32_t)(v * inv) == 1u);
        }
        for (i = 0u; i < 10000u; ++i) {
            uint32_t v32 = rng_next_u32(&rng) | 1u;
            uint32_t i32 = zc_odd_inv_u32(v32);
            uint64_t v64 = rng_next_u64(&rng) | 1ULL;
            uint64_t i64 = zc_odd_inv_u64(v64);
            assert((uint32_t)(v32 * i32) == 1u);
            assert((uint64_t)(v64 * i64) == 1ULL);
        }
        /* Coprime SRAM stride roundtrip on power-of-2 rings */
        {
            static const uint32_t rings[3] = { 32u, 64u, 1024u };
            for (uint32_t ri = 0u; ri < 3u; ++ri) {
                uint32_t ring = rings[ri];
                uint32_t stride = 19u;
                uint32_t stride_inv = zc_odd_inv_u32(stride);
                for (uint32_t idx = 0u; idx < ring; ++idx) {
                    uint32_t phys = zc_coprime_stride_fwd(idx, stride, ring);
                    uint32_t back = zc_coprime_stride_inv(phys, stride_inv, ring);
                    assert(back == idx);
                }
            }
        }
    }

    /* 2b. Montgomery32 arithmetic over BabyBear & KoalaBear. */
    {
        ZcMont32Ctx ctxs[2];
        assert(zc_mont32_init_babybear(&ctxs[0]) == ZC_CLDMS_OK);
        assert(zc_mont32_init_koalabear(&ctxs[1]) == ZC_CLDMS_OK);

        for (int f = 0; f < 2; ++f) {
            const ZcMont32Ctx *c = &ctxs[f];
            uint32_t p = c->p;
            assert((uint32_t)(p * c->p_inv) == 1u);
            assert((uint32_t)(p * c->p_neg_inv) == 0xFFFFFFFFu);

            for (i = 0u; i < 10000u; ++i) {
                uint32_t a = (i < 4u) ? (i == 0u ? 0u : (i == 1u ? 1u : (i == 2u ? p - 1u : p - 2u)))
                                      : (rng_next_u32(&rng) % p);
                uint32_t b = (i < 4u) ? (p - 1u - i) : (rng_next_u32(&rng) % p);
                uint32_t am = zc_mont32_to(c, a);
                uint32_t bm = zc_mont32_to(c, b);
                uint32_t prod = zc_mont32_from(c, zc_mont32_mul(c, am, bm));
                uint32_t ref_prod = (uint32_t)(((uint64_t)a * (uint64_t)b) % (uint64_t)p);
                uint32_t ref_add  = (uint32_t)(((uint64_t)a + (uint64_t)b) % (uint64_t)p);
                uint32_t ref_sub  = (a >= b) ? (a - b) : (a + p - b);

                assert(zc_mont32_from(c, am) == a);
                assert(prod == ref_prod);
                assert(zc_mont32_add(c, a, b) == ref_add);
                assert(zc_mont32_sub(c, a, b) == ref_sub);

                if ((i < 128u) && (a != 0u)) {
                    uint32_t ainv_m = zc_mont32_inv(c, am);
                    assert(zc_mont32_from(c, zc_mont32_mul(c, am, ainv_m)) == 1u);
                }
            }
        }
    }

    /* 2c. XOR-Involution Bank Swizzling: bijective & 0 bank conflicts on rows & cols. */
    {
        static const uint32_t banks_list[4] = { 8u, 16u, 32u, 64u };
        uint8_t seen[64];
        for (uint32_t bi = 0u; bi < 4u; ++bi) {
            uint32_t B = banks_list[bi];
            uint32_t r;
            uint32_t c;
            /* Every row across cols 0..B-1 hits all B distinct banks */
            for (r = 0u; r < B * 2u; ++r) {
                memset(seen, 0, B);
                for (c = 0u; c < B; ++c) {
                    uint32_t pcol = zc_xor_swizzle(r, c, B);
                    uint32_t back = zc_xor_unswizzle(r, pcol, B);
                    uint32_t bank = pcol & (B - 1u);
                    assert(back == c);
                    assert(seen[bank] == 0u);
                    seen[bank] = 1u;
                }
            }
            /* Every column across rows 0..B-1 hits all B distinct banks */
            for (c = 0u; c < B * 2u; ++c) {
                memset(seen, 0, B);
                for (r = 0u; r < B; ++r) {
                    uint32_t pcol = zc_xor_swizzle(r, c, B);
                    uint32_t bank = pcol & (B - 1u);
                    assert(seen[bank] == 0u);
                    seen[bank] = 1u;
                }
            }
        }
    }

    /* 2d. Cyclic & Negacyclic NTT vs O(N^2) schoolbook (BabyBear & KoalaBear, N=8,64,256,1024). */
    {
        static const uint32_t sizes[4] = { 8u, 64u, 256u, 1024u };
        ZcMont32Ctx ctxs[2];
        assert(zc_mont32_init_babybear(&ctxs[0]) == ZC_CLDMS_OK);
        assert(zc_mont32_init_koalabear(&ctxs[1]) == ZC_CLDMS_OK);

        for (int f = 0; f < 2; ++f) {
            const ZcMont32Ctx *ctx = &ctxs[f];
            for (uint32_t si = 0u; si < 4u; ++si) {
                uint32_t n = sizes[si];
                for (i = 0u; i < n; ++i) {
                    g_ntt_a[i] = rng_next_u32(&rng) % ctx->p;
                    g_ntt_b[i] = rng_next_u32(&rng) % ctx->p;
                }
                /* Cyclic Z_p[X]/(X^N - 1) */
                assert(zc_ntt_cyclic_convolve(
                    ctx, g_ntt_a, g_ntt_b, g_ntt_out, n,
                    g_ntt_scratch, sizeof(g_ntt_scratch) / sizeof(g_ntt_scratch[0])
                ) == ZC_CLDMS_OK);
                assert(zc_ntt_schoolbook_cyclic(ctx, g_ntt_a, g_ntt_b, g_ntt_ref, n) == ZC_CLDMS_OK);
                assert(memcmp(g_ntt_out, g_ntt_ref, (size_t)n * sizeof(uint32_t)) == 0);

                /* Negacyclic Z_p[X]/(X^N + 1) */
                assert(zc_ntt_negacyclic_convolve(
                    ctx, g_ntt_a, g_ntt_b, g_ntt_out, n,
                    g_ntt_scratch, sizeof(g_ntt_scratch) / sizeof(g_ntt_scratch[0])
                ) == ZC_CLDMS_OK);
                assert(zc_ntt_schoolbook_negacyclic(ctx, g_ntt_a, g_ntt_b, g_ntt_ref, n) == ZC_CLDMS_OK);
                assert(memcmp(g_ntt_out, g_ntt_ref, (size_t)n * sizeof(uint32_t)) == 0);
            }
        }
        /* Reject non-power-of-2 & undersized scratch */
        assert(zc_ntt_cyclic_convolve(
            &ctxs[0], g_ntt_a, g_ntt_b, g_ntt_out, 12u,
            g_ntt_scratch, 36u
        ) == ZC_CLDMS_ERR_SIZE);
        assert(zc_ntt_negacyclic_convolve(
            &ctxs[0], g_ntt_a, g_ntt_b, g_ntt_out, 64u,
            g_ntt_scratch, 64u
        ) == ZC_CLDMS_ERR_SCRATCH);
    }

    /* 2e. 0-Mul Walsh-Hadamard Transform: exact involution + Parseval energy conservation. */
    {
        static const size_t wht_sizes[6] = { 2u, 8u, 64u, 256u, 1024u, 4096u };
        for (size_t si = 0u; si < 6u; ++si) {
            size_t n = wht_sizes[si];
            uint64_t energy_in  = 0u;
            uint64_t energy_out = 0u;
            size_t k;

            for (k = 0u; k < n; ++k) {
                int64_t val = rng_range_i64(&rng, -250, 250);
                g_wht_orig[k] = val;
                g_wht_buf[k]  = val;
                energy_in    += (uint64_t)(val * val);
            }
            assert(zc_wht_i64(g_wht_buf, n) == ZC_CLDMS_OK);
            for (k = 0u; k < n; ++k) {
                int64_t wv = g_wht_buf[k];
                energy_out += (uint64_t)(wv * wv);
            }
            assert(energy_out == (uint64_t)n * energy_in);

            /* Second application: exact involution WHT(WHT(x)) == N * x */
            assert(zc_wht_i64(g_wht_buf, n) == ZC_CLDMS_OK);
            for (k = 0u; k < n; ++k) {
                assert(g_wht_buf[k] == (int64_t)n * g_wht_orig[k]);
            }
        }
        assert(zc_wht_i64(g_wht_buf, 3u) == ZC_CLDMS_ERR_SIZE);
    }

    printf("[PASS] Pillar B — Adelic Arithmetic (2-adic Hensel, Mont32, XOR-Swizzle, Cyclic/Negacyclic NTT, 0-mul WHT): 100%% bit-exact\n");
}

/* ============================================================================
 * TEST 3 — Pillar C: Dual-RNS PolyMAC + ZcRingDelta + DBSP/IVC Bilinear Folding
 * ============================================================================ */

static void test_pillar_c_polymac_and_folding(void) {
    ZcTestRng rng = { 0xF01D0003ULL };
    ZcPolyMacCtx pm;
    size_t i;
    int trial;

    assert(zc_polymac_init(&pm, 0x5A17C0DEu, 0x31415927u) == ZC_CLDMS_OK);
    assert(zc_polymac_precompute_pows(&pm, g_pm_k1_pows, g_pm_k2_pows, BENCH_DIM) == ZC_CLDMS_OK);

    /* 3a. Exact additivity H(A + B) == H(A) + H(B) over signed int64_t vectors. */
    for (trial = 0; trial < 100; ++trial) {
        size_t len = 1u + (size_t)(rng_next_u32(&rng) % 256u);
        ZcPolyMacTag ha, hb, hsum, hadd;
        for (i = 0u; i < len; ++i) {
            g_pm_vec_a[i]   = rng_range_i64(&rng, -1000000000LL, 1000000000LL);
            g_pm_vec_b[i]   = rng_range_i64(&rng, -1000000000LL, 1000000000LL);
            g_pm_vec_sum[i] = g_pm_vec_a[i] + g_pm_vec_b[i];
        }
        ha   = zc_polymac_eval_i64(&pm, g_pm_vec_a, len);
        hb   = zc_polymac_eval_i64(&pm, g_pm_vec_b, len);
        hsum = zc_polymac_eval_i64(&pm, g_pm_vec_sum, len);
        hadd = zc_polymac_tag_add(&pm, ha, hb);
        assert(zc_polymac_tag_equal(hsum, hadd));
        assert(zc_polymac_tag_equal(zc_polymac_tag_sub(&pm, hsum, hb), ha));
    }

    /* 3b. 100% shard order-independence across 7 unequal shards in 4 permutations. */
    {
        static const uint32_t shard_lens[7] = { 13u, 117u, 256u, 5u, 409u, 91u, 133u };
        static const uint32_t perms[4][7] = {
            { 0u, 1u, 2u, 3u, 4u, 5u, 6u },
            { 6u, 5u, 4u, 3u, 2u, 1u, 0u },
            { 3u, 0u, 6u, 2u, 5u, 1u, 4u },
            { 4u, 2u, 6u, 0u, 5u, 3u, 1u }
        };
        ZcPolyMacTag shard_tags[7];
        ZcPolyMacTag full_tag;
        uint32_t off = 0u;

        for (i = 0u; i < BENCH_DIM; ++i) {
            g_pm_vec_a[i] = rng_range_i64(&rng, -500000000LL, 500000000LL);
        }
        full_tag = zc_polymac_eval_i64(&pm, g_pm_vec_a, BENCH_DIM);

        for (i = 0u; i < 7u; ++i) {
            shard_tags[i] = zc_polymac_eval_shard_i64(&pm, g_pm_vec_a + off, off, shard_lens[i]);
            off += shard_lens[i];
        }
        assert(off == BENCH_DIM);

        for (int p = 0; p < 4; ++p) {
            ZcPolyMacTag acc = zc_polymac_tag_zero();
            for (i = 0u; i < 7u; ++i) {
                acc = zc_polymac_tag_add(&pm, acc, shard_tags[perms[p][i]]);
            }
            assert(zc_polymac_tag_equal(acc, full_tag));
        }
    }

    /* 3c. Incremental sparse update (table & on-the-fly) + ZcRingDelta batch equivalence. */
    {
        ZcPolyMacTag tag_tbl;
        ZcPolyMacTag tag_otf;
        ZcPolyMacTag tag_rd;
        ZcRingDelta rds[32];

        for (i = 0u; i < BENCH_DIM; ++i) {
            g_pm_vec_a[i] = rng_range_i64(&rng, -100000LL, 100000LL);
        }
        tag_tbl = zc_polymac_eval_i64(&pm, g_pm_vec_a, BENCH_DIM);
        tag_otf = tag_tbl;
        tag_rd  = tag_tbl;

        for (trial = 0; trial < 50; ++trial) {
            size_t nnz = 1u + (size_t)(rng_next_u32(&rng) % 24u);
            ZcPolyMacTag tag_ref;
            for (i = 0u; i < nnz; ++i) {
                uint32_t pos = rng_next_u32(&rng) % BENCH_DIM;
                int64_t  dv  = rng_range_i64(&rng, -50000LL, 50000LL);
                g_sparse_idx[i] = pos;
                g_sparse_dx[i]  = dv;
                rds[i].idx      = pos;
                rds[i].delta    = dv;
                g_pm_vec_a[pos] += dv;
            }
            assert(zc_polymac_update_sparse_i64(
                &pm, &tag_tbl, g_sparse_idx, g_sparse_dx, nnz,
                g_pm_k1_pows, g_pm_k2_pows, BENCH_DIM
            ) == ZC_CLDMS_OK);
            assert(zc_polymac_update_sparse_i64(
                &pm, &tag_otf, g_sparse_idx, g_sparse_dx, nnz,
                NULL, NULL, 0u
            ) == ZC_CLDMS_OK);
            assert(zc_polymac_apply_ring_deltas(
                &pm, &tag_rd, rds, nnz,
                g_pm_k1_pows, g_pm_k2_pows, BENCH_DIM
            ) == ZC_CLDMS_OK);

            tag_ref = zc_polymac_eval_i64(&pm, g_pm_vec_a, BENCH_DIM);
            assert(zc_polymac_tag_equal(tag_tbl, tag_ref));
            assert(zc_polymac_tag_equal(tag_otf, tag_ref));
            assert(zc_polymac_tag_equal(tag_rd, tag_ref));
        }
    }

    /* 3d. Unified DBSP Leibniz (r = 1) & Nova/LatticeFold IVC Bilinear Folding. */
    {
        ZcMont32Ctx ctxs[2];
        assert(zc_mont32_init_babybear(&ctxs[0]) == ZC_CLDMS_OK);
        assert(zc_mont32_init_koalabear(&ctxs[1]) == ZC_CLDMS_OK);

        for (int f = 0; f < 2; ++f) {
            const ZcMont32Ctx *c = &ctxs[f];
            uint32_t lhs = 0u;
            uint32_t rhs = 0u;

            for (trial = 0; trial < 1000; ++trial) {
                uint32_t a  = rng_next_u32(&rng) % c->p;
                uint32_t da = rng_next_u32(&rng) % c->p;
                uint32_t b  = rng_next_u32(&rng) % c->p;
                uint32_t db = rng_next_u32(&rng) % c->p;
                /* First 100 trials test r = 1 (exact DBSP Leibniz), rest test random r in F_p */
                uint32_t r  = (trial < 100) ? 1u : (rng_next_u32(&rng) % c->p);
                assert(zc_cldms_bilinear_fold_verify(c, a, da, b, db, r, &lhs, &rhs));
                assert(lhs == rhs);
            }

            /* Vector inner-product bilinear fold check (len = 128) */
            {
                uint32_t va[128], vda[128], vb[128], vdb[128];
                for (i = 0u; i < 128u; ++i) {
                    va[i]  = rng_next_u32(&rng) % c->p;
                    vda[i] = rng_next_u32(&rng) % c->p;
                    vb[i]  = rng_next_u32(&rng) % c->p;
                    vdb[i] = rng_next_u32(&rng) % c->p;
                }
                assert(zc_cldms_bilinear_dot_fold_verify(c, va, vda, vb, vdb, 128u, 1u, &lhs, &rhs));
                assert(zc_cldms_bilinear_dot_fold_verify(
                    c, va, vda, vb, vdb, 128u, rng_next_u32(&rng) % c->p, &lhs, &rhs
                ));
            }
        }
    }

    printf("[PASS] Pillar C — Dual-RNS PolyMAC + ZcRingDelta + DBSP/IVC Bilinear Folding: 100%% bit-exact\n");
}

/* ============================================================================
 * BENCHMARKS — Honest ARM64 Measurements (-O3)
 * ============================================================================ */

static void run_benchmarks(void) {
    ZcTestRng rng = { 0xBEEF2026ULL };
    uint32_t i;

#ifdef ZC_CLDMS_FAST_SAN
    const int trop_dense_iters = 4;
    const int trop_sparse_iters = 20;
    const int ntt_school_iters = 2;
    const int ntt_fast_iters   = 10;
    const int wht_iters        = 20;
    const int pm_full_iters    = 40;
    const int pm_delta_iters   = 400;
#else
    const int trop_dense_iters = 100;
    const int trop_sparse_iters = 2000;
    const int ntt_school_iters = 15;
    const int ntt_fast_iters   = 400;
    const int wht_iters        = 2000;
    const int pm_full_iters    = 5000;
    const int pm_delta_iters   = 100000;
#endif

    /* --- Benchmark 1: Tropical-Ring DBSP ReLU(W*x) (1024x1024) --- */
    {
        ZcTropDbspLayer layer;
        double t0, t1, dense_us;
        static const uint32_t nnz_cases[3] = { 10u, 51u, 102u };
        static const char *case_labels[3] = {
            "TropDBSP 1% (10 nnz)",
            "TropDBSP 5% (51 nnz)",
            "TropDBSP 10% (102 nnz)"
        };

        for (i = 0u; i < BENCH_DIM * BENCH_DIM; ++i) {
            g_w_row[i] = (int8_t)rng_range_i64(&rng, -32, 31);
        }
        assert(zc_trop_dbsp_transpose_w(g_w_row, g_w_col, BENCH_DIM, BENCH_DIM) == ZC_CLDMS_OK);
        for (i = 0u; i < BENCH_DIM; ++i) {
            g_x_vec[i]  = rng_range_i64(&rng, -16, 16);
            g_x_save[i] = g_x_vec[i];
        }

        /* Warmup + Dense baseline */
        assert(zc_trop_dense_relu_ref(g_w_row, g_x_vec, g_y_ref, BENCH_DIM, BENCH_DIM) == ZC_CLDMS_OK);
        t0 = now_sec();
        for (int it = 0; it < trop_dense_iters; ++it) {
            g_x_vec[0] += (it & 1) ? 1 : -1;
            (void)zc_trop_dense_relu_ref(g_w_row, g_x_vec, g_y_ref, BENCH_DIM, BENCH_DIM);
            g_bench_sink ^= (uint64_t)g_y_ref[it & 1023];
        }
        t1 = now_sec();
        dense_us = ((t1 - t0) * 1e6) / (double)trop_dense_iters;
        printf("BENCH|Dense ReLU(W*x) 1024x1024|%.2f us|1.00x|baseline (100%% dense)|\n", dense_us);

        for (int ci = 0; ci < 3; ++ci) {
            uint32_t nnz = nnz_cases[ci];
            double sparse_us;
            double speedup;
            uint32_t k;

            memcpy(g_x_vec, g_x_save, sizeof(g_x_vec));
            assert(zc_trop_dbsp_init(
                &layer, BENCH_DIM, BENCH_DIM, g_w_row, g_x_vec,
                g_z_buf, g_sigma_buf, g_s_buf, g_y_buf
            ) == ZC_CLDMS_OK);
            assert(zc_trop_dbsp_attach_col_major(&layer, g_w_col) == ZC_CLDMS_OK);

            /* Prepare distinct sparse indices & bounded alternating deltas (oscillating +/-) */
            for (k = 0u; k < nnz; ++k) {
                g_sparse_idx[k] = (k * (BENCH_DIM / nnz)) % BENCH_DIM;
                g_sparse_dx[k]  = rng_range_i64(&rng, -12, 12);
                if (g_sparse_dx[k] == 0) g_sparse_dx[k] = 3;
            }

            t0 = now_sec();
            for (int it = 0; it < trop_sparse_iters; ++it) {
                /* Flip delta sign every odd iteration so x stays bounded while crossing walls */
                if ((it & 1) != 0) {
                    for (k = 0u; k < nnz; ++k) {
                        g_sparse_dx[k] = -g_sparse_dx[k];
                    }
                }
                (void)zc_trop_dbsp_step_sparse(&layer, g_sparse_idx, g_sparse_dx, nnz);
                for (k = 0u; k < nnz; ++k) {
                    g_x_vec[g_sparse_idx[k]] += g_sparse_dx[k];
                }
                g_bench_sink ^= (uint64_t)layer.y[it & 1023];
            }
            t1 = now_sec();

            /* Bit-exact check after all iterations! */
            assert(zc_trop_dense_relu_ref(g_w_row, g_x_vec, g_y_ref, BENCH_DIM, BENCH_DIM) == ZC_CLDMS_OK);
            verify_trop_layer_invariants(&layer, g_y_ref);

            sparse_us = ((t1 - t0) * 1e6) / (double)trop_sparse_iters;
            speedup   = (sparse_us > 0.0) ? (dense_us / sparse_us) : 0.0;
            printf(
                "BENCH|%s|%.2f us|%.2fx|bit-exact, walls=%" PRIu64 "/%" PRIu64 "|\n",
                case_labels[ci],
                sparse_us,
                speedup,
                layer.wall_crossings,
                (uint64_t)trop_sparse_iters * (uint64_t)BENCH_DIM
            );
        }
    }

    /* --- Benchmark 2: Negacyclic NTT Z_p[X]/(X^N + 1) (N = 1024, BabyBear) --- */
    {
        ZcMont32Ctx bb;
        double t0, t1, school_us, ntt_us, speedup;
        assert(zc_mont32_init_babybear(&bb) == ZC_CLDMS_OK);

        for (i = 0u; i < NTT_MAX_N; ++i) {
            g_ntt_a[i] = rng_next_u32(&rng) % bb.p;
            g_ntt_b[i] = rng_next_u32(&rng) % bb.p;
        }

        /* Verify exact match first */
        assert(zc_ntt_schoolbook_negacyclic(&bb, g_ntt_a, g_ntt_b, g_ntt_ref, NTT_MAX_N) == ZC_CLDMS_OK);
        assert(zc_ntt_negacyclic_convolve(
            &bb, g_ntt_a, g_ntt_b, g_ntt_out, NTT_MAX_N,
            g_ntt_scratch, sizeof(g_ntt_scratch) / sizeof(g_ntt_scratch[0])
        ) == ZC_CLDMS_OK);
        assert(memcmp(g_ntt_out, g_ntt_ref, NTT_MAX_N * sizeof(uint32_t)) == 0);

        t0 = now_sec();
        for (int it = 0; it < ntt_school_iters; ++it) {
            g_ntt_a[0] = (g_ntt_a[0] + 1u) % bb.p;
            (void)zc_ntt_schoolbook_negacyclic(&bb, g_ntt_a, g_ntt_b, g_ntt_ref, NTT_MAX_N);
            g_bench_sink ^= g_ntt_ref[it & 1023];
        }
        t1 = now_sec();
        school_us = ((t1 - t0) * 1e6) / (double)ntt_school_iters;

        t0 = now_sec();
        for (int it = 0; it < ntt_fast_iters; ++it) {
            g_ntt_a[0] = (g_ntt_a[0] + 1u) % bb.p;
            (void)zc_ntt_negacyclic_convolve(
                &bb, g_ntt_a, g_ntt_b, g_ntt_out, NTT_MAX_N,
                g_ntt_scratch, sizeof(g_ntt_scratch) / sizeof(g_ntt_scratch[0])
            );
            g_bench_sink ^= g_ntt_out[it & 1023];
        }
        t1 = now_sec();
        ntt_us  = ((t1 - t0) * 1e6) / (double)ntt_fast_iters;
        speedup = (ntt_us > 0.0) ? (school_us / ntt_us) : 0.0;

        printf("BENCH|Negacyclic Schoolbook N=1024|%.2f us|1.00x|O(N^2) BabyBear|\n", school_us);
        printf("BENCH|Negacyclic MontNTT N=1024|%.2f us|%.2fx|O(N log N) bit-exact|\n", ntt_us, speedup);
    }

    /* --- Benchmark 3: 0-Mul Walsh-Hadamard Transform (N = 4096) --- */
    {
        double total_wht_sec = 0.0;
        double wht_us, arr_gbps, traffic_gbps;
        const double array_bytes = (double)(WHT_BENCH_N * sizeof(int64_t)); /* 32768 B */
        /* 12 stages * 2 (R+W) * 32768 B = 786432 B logical butterfly traffic */
        const double stage_traffic_bytes = 12.0 * 2.0 * array_bytes;
        const int batches = (wht_iters >= 4) ? (wht_iters / 4) : 1;
        const int total_calls = batches * 4;

        for (i = 0u; i < WHT_BENCH_N; ++i) {
            g_wht_orig[i] = rng_range_i64(&rng, -2, 2);
        }
        memcpy(g_wht_buf, g_wht_orig, sizeof(g_wht_buf));
        (void)zc_wht_i64(g_wht_buf, WHT_BENCH_N);

        for (int b = 0; b < batches; ++b) {
            double t0, t1;
            memcpy(g_wht_buf, g_wht_orig, sizeof(g_wht_buf));
            g_wht_buf[b & 4095] += 1;
            t0 = now_sec();
            /* 4 consecutive WHTs grow max |val| by <= 4096^4 = 2^48 (safe in int64_t). */
            (void)zc_wht_i64(g_wht_buf, WHT_BENCH_N);
            (void)zc_wht_i64(g_wht_buf, WHT_BENCH_N);
            (void)zc_wht_i64(g_wht_buf, WHT_BENCH_N);
            (void)zc_wht_i64(g_wht_buf, WHT_BENCH_N);
            t1 = now_sec();
            total_wht_sec += (t1 - t0);
            g_bench_sink ^= (uint64_t)g_wht_buf[b & 4095];
        }
        wht_us       = (total_wht_sec * 1e6) / (double)total_calls;
        arr_gbps     = (wht_us > 0.0) ? ((array_bytes / (wht_us * 1e-6)) / 1e9) : 0.0;
        traffic_gbps = (wht_us > 0.0) ? ((stage_traffic_bytes / (wht_us * 1e-6)) / 1e9) : 0.0;

        printf(
            "BENCH|0-Mul WHT int64 N=4096|%.2f us|%.2f GB/s|effective (%.2f GB/s stage R+W)|\n",
            wht_us, arr_gbps, traffic_gbps
        );
    }

    /* --- Benchmark 4: Dual-RNS Homomorphic PolyMAC (N = 1024, full vs 1% delta) --- */
    {
        ZcPolyMacCtx pm;
        ZcPolyMacTag tag_full;
        ZcPolyMacTag tag_inc;
        double t0, t1, full_us, delta_us, speedup;
        const size_t nnz = 10u; /* ~1% of 1024 */
        static uint32_t delta_idx_pool[64][10];
        static int64_t  delta_dv_pool[64][10];
        size_t k;

        assert(zc_polymac_init(&pm, 0x12345679u, 0x9E3779B1u) == ZC_CLDMS_OK);
        assert(zc_polymac_precompute_pows(&pm, g_pm_k1_pows, g_pm_k2_pows, BENCH_DIM) == ZC_CLDMS_OK);

        for (i = 0u; i < BENCH_DIM; ++i) {
            g_pm_vec_a[i] = rng_range_i64(&rng, -100000LL, 100000LL);
        }
        for (int b = 0; b < 64; ++b) {
            for (k = 0u; k < nnz; ++k) {
                delta_idx_pool[b][k] = rng_next_u32(&rng) % BENCH_DIM;
                delta_dv_pool[b][k]  = rng_range_i64(&rng, -5000LL, 5000LL);
            }
        }

        tag_full = zc_polymac_eval_i64(&pm, g_pm_vec_a, BENCH_DIM);
        tag_inc  = tag_full;

        t0 = now_sec();
        for (int it = 0; it < pm_full_iters; ++it) {
            g_pm_vec_a[it & 1023] += (it & 1) ? 1 : -1;
            tag_full = zc_polymac_eval_i64(&pm, g_pm_vec_a, BENCH_DIM);
            g_bench_sink ^= ((uint64_t)tag_full.tag_p1 << 32) | (uint64_t)tag_full.tag_p2;
        }
        t1 = now_sec();
        full_us = ((t1 - t0) * 1e6) / (double)pm_full_iters;

        /* Verify exact incremental update before timing loop */
        tag_inc = zc_polymac_eval_i64(&pm, g_pm_vec_a, BENCH_DIM);
        for (k = 0u; k < nnz; ++k) {
            g_pm_vec_a[delta_idx_pool[0][k]] += delta_dv_pool[0][k];
        }
        assert(zc_polymac_update_sparse_i64(
            &pm, &tag_inc, delta_idx_pool[0], delta_dv_pool[0], nnz,
            g_pm_k1_pows, g_pm_k2_pows, BENCH_DIM
        ) == ZC_CLDMS_OK);
        tag_full = zc_polymac_eval_i64(&pm, g_pm_vec_a, BENCH_DIM);
        assert(zc_polymac_tag_equal(tag_inc, tag_full));

        t0 = now_sec();
        for (int it = 0; it < pm_delta_iters; ++it) {
            int b = it & 63;
            delta_dv_pool[b][0] += (it & 1) ? 1 : -1;
            (void)zc_polymac_update_sparse_i64(
                &pm, &tag_inc, delta_idx_pool[b], delta_dv_pool[b], nnz,
                g_pm_k1_pows, g_pm_k2_pows, BENCH_DIM
            );
            g_bench_sink ^= tag_inc.tag_p1;
        }
        t1 = now_sec();
        delta_us = ((t1 - t0) * 1e6) / (double)pm_delta_iters;
        speedup  = (delta_us > 0.0) ? (full_us / delta_us) : 0.0;

        printf("BENCH|PolyMAC Dual-RNS Full N=1024|%.3f us|1.00x|62-bit BabyBear+KoalaBear|\n", full_us);
        printf("BENCH|PolyMAC 1%% Delta (10 nnz)|%.3f us|%.2fx|O(nnz) bit-exact|\n", delta_us, speedup);
    }
}

/* ============================================================================
 * TEST 4 (Wave 2) — Signed Plantard Modular Multiplication & NTT Butterfly
 * ============================================================================ */

static int32_t mod_canon_i32(int32_t x, int32_t q) {
    int32_t r = x % q;
    return (r < 0) ? (r + q) : r;
}

static void test_pillar_d_signed_plantard(void) {
    ZcPlantard16Ctx pctx;
    int rc = zc_plantard16_init(&pctx, ZC_CLDMS_KYBER_Q);
    assert(rc == ZC_CLDMS_OK);
    assert((uint32_t)pctx.q * pctx.q_inv32 == 1u);

    /* Reject invalid moduli */
    assert(zc_plantard16_init(&pctx, 2u) == ZC_CLDMS_ERR_ARG);
    assert(zc_plantard16_init(&pctx, 3328u) == ZC_CLDMS_ERR_ARG);
    assert(zc_plantard16_init(&pctx, 20000u) == ZC_CLDMS_ERR_ARG);

    /* Exhaustive verification over representative full signed int16_t range x Kyber twiddles */
    {
        static const int16_t test_bs[10] = {
            0, 1, -1, 17, -17, 1664, -1664, 1729, -1729, 3328
        };
        size_t bi;
        int32_t a;
        int32_t q = (int32_t)pctx.q;
        int32_t half_q = (q + 1) / 2;
        for (bi = 0u; bi < 10u; ++bi) {
            int16_t b = test_bs[bi];
            uint32_t bp = zc_plantard16_precompute_factor(&pctx, b);
            for (a = -32768; a <= 32767; a += 7) {
                int16_t r = zc_plantard_mul_i16(&pctx, (int16_t)a, bp);
                assert((int32_t)r >= -half_q && (int32_t)r <= half_q);
                assert(mod_canon_i32((int32_t)r, q) ==
                       mod_canon_i32(a * (int32_t)b, q));
            }
        }
    }

    /* NTT + INTT butterfly round-trip: INTT(NTT(u, v, w), w^{-1}) == (2*u, 2*v) mod q */
    {
        int32_t q = (int32_t)pctx.q;
        int16_t w = 17;         /* primitive root in Kyber Z_3329 */
        /* 17 * 1175 = 19975 = 6 * 3329 + 1 => w^{-1} = 1175 mod 3329 */
        int16_t w_inv = 1175;
        uint32_t w_p     = zc_plantard16_precompute_factor(&pctx, w);
        uint32_t w_inv_p = zc_plantard16_precompute_factor(&pctx, w_inv);
        int32_t k;
        for (k = -1664; k <= 1664; k += 37) {
            int16_t u0 = (int16_t)k;
            int16_t v0 = (int16_t)((k * 13) % 1600);
            int16_t u  = u0;
            int16_t v  = v0;
            zc_plantard_ntt_butterfly(&pctx, &u, &v, w_p);
            assert(mod_canon_i32((int32_t)u, q) ==
                   mod_canon_i32((int32_t)u0 + (int32_t)v0 * (int32_t)w, q));
            assert(mod_canon_i32((int32_t)v, q) ==
                   mod_canon_i32((int32_t)u0 - (int32_t)v0 * (int32_t)w, q));
            zc_plantard_intt_butterfly(&pctx, &u, &v, w_inv_p);
            assert(mod_canon_i32((int32_t)u, q) == mod_canon_i32(2 * (int32_t)u0, q));
            assert(mod_canon_i32((int32_t)v, q) == mod_canon_i32(2 * (int32_t)v0, q));
        }
    }

    printf("[PASS] Pillar D: Signed Plantard 16-bit (q=3329, 0 64-bit muls) + NTT/INTT butterfly exact\n");
}

int main(void) {
    test_pillar_a_tropical_dbsp();
    test_pillar_b_adelic_arithmetic();
    test_pillar_c_polymac_and_folding();
    test_pillar_d_signed_plantard();
    run_benchmarks();
    printf("[ALL PASS] test_cldms.c completed (sink=0x%016" PRIx64 ")\n", (uint64_t)g_bench_sink);
    return 0;
}
