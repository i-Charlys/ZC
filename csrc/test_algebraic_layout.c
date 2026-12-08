/*
 * test_algebraic_layout.c - Brique 8 C11 Verification & Micro-Benchmark Suite
 *
 * Verifies:
 *   1. Exact cache-set conflict-freedom (odd-line stride injectivity & surjectivity
 *      across S = 64, 128, 256 sets) and power-of-two total-collision obstruction.
 *   2. Minimal odd-line padding formula (`zc_layout_conflict_free_stride`) properties,
 *      minimality, and edge/overflow guards.
 *   3. Real runtime address alignment & cache-set separation on `ZcSoaParticles4096`
 *      vs total collision on `ZcNaiveSoaParticles4096`.
 *   4. Strict-aliasing-safe AoS <-> AoSoA `uint8_t[]` byte-buffer repack roundtrip
 *      and error-path rejection.
 *   5. 100% IEEE-754 bit-exact parity (`memcpy` to `uint32_t`) between AoS,
 *      naive power-of-2 SoA, and conflict-free SIMD SoA across
 *      N in {0, 1, 2, 7, 8, 9, 13, 15, 16, 17, 63, 64, 65, 1023, 1024, 4095, 4096},
 *      plus tail-canary non-overwrite checks and OOB/NULL rejection.
 *   6. Host CPU micro-benchmark comparing AoS, Naive power-of-2 SoA, and
 *      Conflict-Free SIMD SoA on N = 4096.
 *
 * Zero heap allocation (`malloc`/`calloc`/`realloc`/`free`).
 */

#if !defined(_WIN32)
#  ifndef _POSIX_C_SOURCE
#    define _POSIX_C_SOURCE 200809L
#  endif
#endif

#include <assert.h>
#include <float.h>
#include <math.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

#include "zcvid_algebraic_layout.h"

/* Static storage: zero heap allocation, safe under ASan/UBSan stack limits. */
static ZcAosParticle           g_aos[ZC_LAYOUT_PARTICLE_CAP];
static ZcAosParticle           g_aos_back[ZC_LAYOUT_PARTICLE_CAP];
static ZcAosParticle           g_aos_naive_back[ZC_LAYOUT_PARTICLE_CAP];
static ZcNaiveSoaParticles4096 g_naive_soa;
static ZcSoaParticles4096      g_cf_soa;
static uint8_t                 g_raw_aos_buf[256u * 8u * sizeof(float)];
static uint8_t                 g_raw_aosoa_buf[512u * 8u * sizeof(float)];
static uint8_t                 g_raw_aos_roundtrip[256u * 8u * sizeof(float)];

static volatile float g_bench_sink = 0.0f;

static uint32_t f32_bits(float v) {
    uint32_t u = 0u;
    memcpy(&u, &v, sizeof(u));
    return u;
}

static bool f32_bit_exact(float a, float b) {
    return f32_bits(a) == f32_bits(b);
}

static uint64_t now_ns(void) {
#if defined(CLOCK_MONOTONIC)
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) == 0) {
        return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
    }
#endif
    {
        struct timespec ts_utc;
        if (timespec_get(&ts_utc, TIME_UTC) == TIME_UTC) {
            return (uint64_t)ts_utc.tv_sec * 1000000000ULL + (uint64_t)ts_utc.tv_nsec;
        }
    }
    {
        clock_t c = clock();
        if (c == (clock_t)-1) {
            return 0ULL;
        }
        return ((uint64_t)c * 1000000000ULL) / (uint64_t)CLOCKS_PER_SEC;
    }
}

/* Deterministic pseudo-random float generator (exact bit-reproducible, no rand()). */
static float det_float(uint32_t seed) {
    uint32_t x = seed * 747796405u + 2891336453u;
    x = ((x >> ((x >> 28u) + 4u)) ^ x) * 277803737u;
    x = (x >> 22u) ^ x;
    int32_t s = (int32_t)(x & 0xFFFFu) - 32768;
    return (float)s * 0.001953125f + ((float)(x >> 16u) * 1e-6f);
}

static void init_particles(ZcAosParticle *aos, size_t n) {
    for (size_t i = 0u; i < n; ++i) {
        uint32_t base = (uint32_t)(i * 6u + 1u);
        aos[i].x  = det_float(base + 0u);
        aos[i].y  = det_float(base + 1u);
        aos[i].z  = det_float(base + 2u);
        aos[i].vx = det_float(base + 3u);
        aos[i].vy = det_float(base + 4u);
        aos[i].vz = det_float(base + 5u);
    }
}

/* -------------------------------------------------------------------------
 * Test 1: Number-Theoretic Cache-Set Injectivity & Power-of-Two Collision
 * ------------------------------------------------------------------------- */
static void test_cache_set_theorems(void) {
    const size_t set_counts[] = {64u, 128u, 256u};
    const size_t line_sizes[] = {64u, 128u};
    const size_t odd_qs[]     = {1u, 3u, 5u, 7u, 129u, 257u, 513u};
    const size_t bases[]      = {0u, 17u, 64u, 128u, 4096u, 16384u + 37u};

    for (size_t si = 0u; si < sizeof(set_counts) / sizeof(set_counts[0]); ++si) {
        const size_t S = set_counts[si];
        for (size_t li = 0u; li < sizeof(line_sizes) / sizeof(line_sizes[0]); ++li) {
            const size_t L = line_sizes[li];
            for (size_t bi = 0u; bi < sizeof(bases) / sizeof(bases[0]); ++bi) {
                const size_t base = bases[bi];

                /* 1a. Power-of-two total-collision obstruction */
                for (size_t m = 1u; m <= 4u; ++m) {
                    const size_t bad_stride = m * S * L;
                    const size_t ref_set = zc_layout_cache_set(base, L, S);
                    for (size_t f = 0u; f < 16u; ++f) {
                        const size_t s_f = zc_layout_cache_set(base + f * bad_stride, L, S);
                        assert(s_f == ref_set);
                    }
                }

                /* 1b. Odd-cache-line conflict-free bijection (injective + surjective) */
                for (size_t qi = 0u; qi < sizeof(odd_qs) / sizeof(odd_qs[0]); ++qi) {
                    const size_t q = odd_qs[qi];
                    const size_t stride = q * L;
                    uint8_t seen[256];
                    memset(seen, 0, sizeof(seen));
                    for (size_t f = 0u; f < S; ++f) {
                        const size_t s_f = zc_layout_cache_set(base + f * stride, L, S);
                        assert(s_f < S);
                        assert(seen[s_f] == 0u); /* Strict injectivity: zero collisions! */
                        seen[s_f] = 1u;
                    }
                    for (size_t s_idx = 0u; s_idx < S; ++s_idx) {
                        assert(seen[s_idx] == 1u); /* Strict surjectivity: 100% set coverage! */
                    }
                }
            }
        }
    }

    /* Edge cases for cache_set */
    assert(zc_layout_cache_set(1024u, 0u, 64u) == 0u);
    assert(zc_layout_cache_set(1024u, 64u, 0u) == 0u);
    printf("[PASS] Test 1: Odd-line cache-set bijection (S=64,128,256) & pow2 collision\n");
}

/* -------------------------------------------------------------------------
 * Test 2: Minimal Conflict-Free Padding Formula & Edge Guards
 * ------------------------------------------------------------------------- */
static void test_conflict_free_stride_formula(void) {
    /* Hardware witnesses matching Lean `by decide` */
    assert(zc_layout_conflict_free_stride(4096u * 4u, 128u) == 16512u);
    assert(zc_layout_conflict_free_stride(4096u * 4u, 64u)  == 16448u);
    assert(zc_layout_conflict_free_stride(0u, 128u) == 128u);
    assert(zc_layout_conflict_free_stride(1u, 128u) == 128u);
    assert(zc_layout_conflict_free_stride(128u, 128u) == 128u);
    assert(zc_layout_conflict_free_stride(129u, 128u) == 384u);
    assert(zc_layout_conflict_free_stride(256u, 128u) == 384u);

    /* Guard against zero line_bytes and exact size_t overflow boundaries */
    assert(zc_layout_conflict_free_stride(4096u, 0u) == 0u);
    assert(zc_layout_conflict_free_stride(SIZE_MAX, 1u) == SIZE_MAX);
    assert(zc_layout_conflict_free_stride(SIZE_MAX - 1u, 1u) == SIZE_MAX);
    assert(zc_layout_conflict_free_stride(SIZE_MAX, 2u) == 0u);
    assert(zc_layout_conflict_free_stride(SIZE_MAX, 128u) == 0u);
    {
        /* Largest representable odd multiple of 128B in size_t */
        size_t max_q = SIZE_MAX / 128u;
        size_t max_odd_q = ((max_q % 2u) == 0u) ? (max_q - 1u) : max_q;
        size_t max_odd_bytes = max_odd_q * 128u;
        assert(zc_layout_conflict_free_stride(max_odd_bytes, 128u) == max_odd_bytes);
        assert(zc_layout_conflict_free_stride(max_odd_bytes + 1u, 128u) == 0u);
    }

    /* Exhaustive verification over raw_bytes in 0..4096 and line_bytes in {1,2,3,16,32,64,128,256} */
    const size_t line_sizes[] = {1u, 2u, 3u, 16u, 32u, 64u, 128u, 256u};
    for (size_t li = 0u; li < sizeof(line_sizes) / sizeof(line_sizes[0]); ++li) {
        const size_t L = line_sizes[li];
        for (size_t raw = 0u; raw <= 4096u; ++raw) {
            const size_t st = zc_layout_conflict_free_stride(raw, L);
            assert(st >= raw);
            assert((st % L) == 0u);
            assert(((st / L) % 2u) == 1u);
            assert(st < raw + 2u * L);
            /* Minimality: no strictly smaller odd-line stride >= raw exists */
            if (st >= 2u * L) {
                const size_t prev_odd = st - 2u * L;
                assert(prev_odd < raw);
            }
        }
    }
    printf("[PASS] Test 2: Minimal conflict-free padding formula & overflow/zero guards\n");
}

/* -------------------------------------------------------------------------
 * Test 3: Runtime Pointer Alignment & Cache-Set Separation on Real Structs
 * ------------------------------------------------------------------------- */
static void test_runtime_struct_cache_sets(void) {
    const uintptr_t cf_ptrs[6] = {
        (uintptr_t)&g_cf_soa.x[0],
        (uintptr_t)&g_cf_soa.y[0],
        (uintptr_t)&g_cf_soa.z[0],
        (uintptr_t)&g_cf_soa.vx[0],
        (uintptr_t)&g_cf_soa.vy[0],
        (uintptr_t)&g_cf_soa.vz[0]
    };
    const uintptr_t naive_ptrs[6] = {
        (uintptr_t)&g_naive_soa.x[0],
        (uintptr_t)&g_naive_soa.y[0],
        (uintptr_t)&g_naive_soa.z[0],
        (uintptr_t)&g_naive_soa.vx[0],
        (uintptr_t)&g_naive_soa.vy[0],
        (uintptr_t)&g_naive_soa.vz[0]
    };

    /* Verify 128B alignment and exact stride on every field */
    for (size_t f = 0u; f < 6u; ++f) {
        assert((cf_ptrs[f] % 128u) == 0u);
        assert((naive_ptrs[f] % 128u) == 0u);
        if (f > 0u) {
            assert(cf_ptrs[f] - cf_ptrs[f - 1u] == 16512u);
            assert(naive_ptrs[f] - naive_ptrs[f - 1u] == 16384u);
        }
    }

    /* Naive power-of-2 SoA: ALL 6 streams collapse to the EXACT SAME set on:
       - L=128, S=128 (Apple M-series L2/L1)
       - L=64,  S=64  (x86-64 32KB 8-way L1D)
       - L=64,  S=128 (ARM Neoverse 64KB 8-way L1D)
       - L=64,  S=256 (128KB 8-way cache) */
    const size_t cfgs[4][2] = {{128u, 128u}, {64u, 64u}, {64u, 128u}, {64u, 256u}};
    for (size_t c = 0u; c < 4u; ++c) {
        const size_t L = cfgs[c][0];
        const size_t S = cfgs[c][1];
        const size_t naive_set0 = zc_layout_cache_set((size_t)naive_ptrs[0], L, S);
        for (size_t f = 1u; f < 6u; ++f) {
            assert(zc_layout_cache_set((size_t)naive_ptrs[f], L, S) == naive_set0);
        }

        /* Conflict-Free SoA: ALL 6 streams hit 6 STRICTLY DISTINCT sets at every index i! */
        for (size_t i = 0u; i < ZC_LAYOUT_PARTICLE_CAP; i += 64u) {
            size_t sets[6];
            for (size_t f = 0u; f < 6u; ++f) {
                sets[f] = zc_layout_cache_set((size_t)(cf_ptrs[f] + i * sizeof(float)), L, S);
                for (size_t g = 0u; g < f; ++g) {
                    assert(sets[f] != sets[g]);
                }
            }
        }
    }
    printf("[PASS] Test 3: Runtime struct alignment (128B) & 6-stream cache-set separation\n");
}

/* -------------------------------------------------------------------------
 * Test 4: Strict-Aliasing-Safe AoS <-> AoSoA Byte-Buffer Repack
 * ------------------------------------------------------------------------- */
static void test_aosoa_byte_buffer_repack(void) {
    const size_t tile_ks[] = {1u, 4u, 8u, 16u, 64u};
    const size_t ns[]      = {0u, 1u, 7u, 13u, 65u, 200u};
    const size_t F = 6u;
    const size_t aos_stride = F * sizeof(float);

    for (size_t ti = 0u; ti < sizeof(tile_ks) / sizeof(tile_ks[0]); ++ti) {
        const size_t K = tile_ks[ti];
        /* Test both tightly packed (pad=0) and padded (pad=4B) strides */
        for (size_t pad = 0u; pad <= 4u; pad += 4u) {
            const size_t cur_aos_stride = aos_stride + pad;
            const size_t tile_field_stride = K * sizeof(float) + pad;
            const size_t tile_bytes = F * tile_field_stride + pad;

            for (size_t ni = 0u; ni < sizeof(ns) / sizeof(ns[0]); ++ni) {
                const size_t n = ns[ni];
                memset(g_raw_aos_buf, 0xA5, sizeof(g_raw_aos_buf));
                memset(g_raw_aosoa_buf, 0x5A, sizeof(g_raw_aosoa_buf));
                memset(g_raw_aos_roundtrip, 0x3C, sizeof(g_raw_aos_roundtrip));

                for (size_t i = 0u; i < n; ++i) {
                    for (size_t f = 0u; f < F; ++f) {
                        float val = det_float((uint32_t)(i * 13u + f + 7u));
                        size_t off = zc_layout_aos_offset(cur_aos_stride, f * sizeof(float), i);
                        assert(zc_layout_write_f32(g_raw_aos_buf, sizeof(g_raw_aos_buf), off, val));
                    }
                }

                assert(zc_layout_repack_aos_to_aosoa_f32(
                    g_raw_aos_buf, sizeof(g_raw_aos_buf), cur_aos_stride,
                    g_raw_aosoa_buf, sizeof(g_raw_aosoa_buf),
                    K, tile_bytes, tile_field_stride, F, n));

                /* Verify boundary unification: K = 1, pad = 0 matches AoS byte-for-byte */
                if (K == 1u && pad == 0u && n > 0u) {
                    assert(memcmp(g_raw_aos_buf, g_raw_aosoa_buf, n * cur_aos_stride) == 0);
                }

                assert(zc_layout_repack_aosoa_to_aos_f32(
                    g_raw_aosoa_buf, sizeof(g_raw_aosoa_buf),
                    K, tile_bytes, tile_field_stride,
                    g_raw_aos_roundtrip, sizeof(g_raw_aos_roundtrip), cur_aos_stride, F, n));

                for (size_t i = 0u; i < n; ++i) {
                    for (size_t f = 0u; f < F; ++f) {
                        float a = 0.0f, b = 0.0f;
                        size_t off = zc_layout_aos_offset(cur_aos_stride, f * sizeof(float), i);
                        assert(zc_layout_read_f32(g_raw_aos_buf, sizeof(g_raw_aos_buf), off, &a));
                        assert(zc_layout_read_f32(g_raw_aos_roundtrip, sizeof(g_raw_aos_roundtrip), off, &b));
                        assert(f32_bit_exact(a, b));
                    }
                }
            }
        }
    }

    /* Zero-field O(1) early-exit regression check (must not spin when num_fields == 0, n == SIZE_MAX) */
    assert(zc_layout_repack_aos_to_aosoa_f32(
        g_raw_aos_buf, 0u, 0u, g_raw_aosoa_buf, 0u, 8u, 0u, 32u, 0u, SIZE_MAX));
    assert(zc_layout_repack_aosoa_to_aos_f32(
        g_raw_aosoa_buf, 0u, 8u, 0u, 32u, g_raw_aos_buf, 0u, 0u, 0u, SIZE_MAX));

    /* Negative / error-path checks */
    float tmp = 0.0f;
    assert(!zc_layout_read_f32(NULL, 16u, 0u, &tmp));
    assert(!zc_layout_read_f32(g_raw_aos_buf, 3u, 0u, &tmp));
    assert(!zc_layout_read_f32(g_raw_aos_buf, 16u, 13u, &tmp));
    assert(!zc_layout_write_f32(NULL, 16u, 0u, 1.0f));
    assert(!zc_layout_write_f32(g_raw_aos_buf, 16u, 13u, 1.0f));
    assert(zc_layout_aosoa_offset(0u, 64u, 0u, 4u, 5u) == 0u);
    assert(!zc_layout_repack_aos_to_aosoa_f32(
        g_raw_aos_buf, sizeof(g_raw_aos_buf), aos_stride,
        g_raw_aosoa_buf, sizeof(g_raw_aosoa_buf), 0u, 64u, 16u, F, 4u));
    assert(!zc_layout_repack_aos_to_aosoa_f32(
        g_raw_aos_buf, sizeof(g_raw_aos_buf), aos_stride,
        g_raw_aosoa_buf, sizeof(g_raw_aosoa_buf), 8u, 192u, 32u, SIZE_MAX, 4u));
    assert(!zc_layout_repack_aosoa_to_aos_f32(
        g_raw_aosoa_buf, sizeof(g_raw_aosoa_buf), 8u, 192u, 32u,
        g_raw_aos_buf, 16u, aos_stride, F, 100u));
    printf("[PASS] Test 4: Strict-aliasing-safe AoS <-> AoSoA byte-buffer repack & bounds\n");
}

/* -------------------------------------------------------------------------
 * Test 5: 100% Bit-Exact Parity Across AoS, Naive SoA, and CF SIMD SoA
 * ------------------------------------------------------------------------- */
static void test_bit_exact_particle_parity(void) {
    const size_t test_ns[] = {
        0u, 1u, 2u, 7u, 8u, 9u, 13u, 15u, 16u, 17u,
        63u, 64u, 65u, 1023u, 1024u, 4095u, 4096u
    };
    const float canary = -98765.4321f;
    const float ax = 1.6180339f;
    const float ay = -9.80665f;
    const float az = 0.31415927f;
    const float dt = 0.015625f + 1.234567e-4f; /* Non-dyadic dt exercises FMA rounding */
    const size_t num_steps = 16u;

    for (size_t ni = 0u; ni < sizeof(test_ns) / sizeof(test_ns[0]); ++ni) {
        const size_t n = test_ns[ni];

        /* Fill entire capacity + CF padding zone [4096..4128) with canary */
        for (size_t i = 0u; i < ZC_LAYOUT_PARTICLE_CAP; ++i) {
            g_aos[i].x = g_aos[i].y = g_aos[i].z = canary;
            g_aos[i].vx = g_aos[i].vy = g_aos[i].vz = canary;
        }
        for (size_t i = ZC_LAYOUT_PARTICLE_CAP; i < ZC_LAYOUT_CF_STRIDE_FLOATS; ++i) {
            g_cf_soa.x[i] = g_cf_soa.y[i] = g_cf_soa.z[i] = canary;
            g_cf_soa.vx[i] = g_cf_soa.vy[i] = g_cf_soa.vz[i] = canary;
        }
        init_particles(g_aos, n);

        assert(zc_particles_aos_to_naive_soa(g_aos, &g_naive_soa, ZC_LAYOUT_PARTICLE_CAP));
        assert(zc_particles_aos_to_cf_soa(g_aos, &g_cf_soa, ZC_LAYOUT_PARTICLE_CAP));

        for (size_t step = 0u; step < num_steps; ++step) {
            assert(zc_particles_step_aos(g_aos, n, ax, ay, az, dt));
            assert(zc_particles_step_naive_soa(&g_naive_soa, n, ax, ay, az, dt));
            assert(zc_particles_step_cf_soa(&g_cf_soa, n, ax, ay, az, dt));
        }

        /* Check 100% bit-exact parity for every active particle [0..n) */
        assert(zc_particles_cf_soa_to_aos(&g_cf_soa, g_aos_back, n));
        assert(zc_particles_naive_soa_to_aos(&g_naive_soa, g_aos_naive_back, n));
        for (size_t i = 0u; i < n; ++i) {
            assert(f32_bit_exact(g_aos[i].x,  g_cf_soa.x[i]));
            assert(f32_bit_exact(g_aos[i].y,  g_cf_soa.y[i]));
            assert(f32_bit_exact(g_aos[i].z,  g_cf_soa.z[i]));
            assert(f32_bit_exact(g_aos[i].vx, g_cf_soa.vx[i]));
            assert(f32_bit_exact(g_aos[i].vy, g_cf_soa.vy[i]));
            assert(f32_bit_exact(g_aos[i].vz, g_cf_soa.vz[i]));

            assert(f32_bit_exact(g_aos[i].x,  g_naive_soa.x[i]));
            assert(f32_bit_exact(g_aos[i].y,  g_naive_soa.y[i]));
            assert(f32_bit_exact(g_aos[i].z,  g_naive_soa.z[i]));
            assert(f32_bit_exact(g_aos[i].vx, g_naive_soa.vx[i]));
            assert(f32_bit_exact(g_aos[i].vy, g_naive_soa.vy[i]));
            assert(f32_bit_exact(g_aos[i].vz, g_naive_soa.vz[i]));

            assert(f32_bit_exact(g_aos[i].x,  g_aos_back[i].x));
            assert(f32_bit_exact(g_aos[i].y,  g_aos_back[i].y));
            assert(f32_bit_exact(g_aos[i].z,  g_aos_back[i].z));
            assert(f32_bit_exact(g_aos[i].vx, g_aos_back[i].vx));
            assert(f32_bit_exact(g_aos[i].vy, g_aos_back[i].vy));
            assert(f32_bit_exact(g_aos[i].vz, g_aos_back[i].vz));

            assert(f32_bit_exact(g_aos[i].x,  g_aos_naive_back[i].x));
            assert(f32_bit_exact(g_aos[i].y,  g_aos_naive_back[i].y));
            assert(f32_bit_exact(g_aos[i].z,  g_aos_naive_back[i].z));
            assert(f32_bit_exact(g_aos[i].vx, g_aos_naive_back[i].vx));
            assert(f32_bit_exact(g_aos[i].vy, g_aos_naive_back[i].vy));
            assert(f32_bit_exact(g_aos[i].vz, g_aos_naive_back[i].vz));
        }

        /* Check canary preservation across ALL 6 fields in untouched tail [n..cap)
           and across the 128B conflict-free padding zone [cap..4128) */
        for (size_t i = n; i < ZC_LAYOUT_PARTICLE_CAP; ++i) {
            assert(f32_bit_exact(g_aos[i].x,  canary));
            assert(f32_bit_exact(g_aos[i].y,  canary));
            assert(f32_bit_exact(g_aos[i].z,  canary));
            assert(f32_bit_exact(g_aos[i].vx, canary));
            assert(f32_bit_exact(g_aos[i].vy, canary));
            assert(f32_bit_exact(g_aos[i].vz, canary));

            assert(f32_bit_exact(g_cf_soa.x[i],  canary));
            assert(f32_bit_exact(g_cf_soa.y[i],  canary));
            assert(f32_bit_exact(g_cf_soa.z[i],  canary));
            assert(f32_bit_exact(g_cf_soa.vx[i], canary));
            assert(f32_bit_exact(g_cf_soa.vy[i], canary));
            assert(f32_bit_exact(g_cf_soa.vz[i], canary));

            assert(f32_bit_exact(g_naive_soa.x[i],  canary));
            assert(f32_bit_exact(g_naive_soa.y[i],  canary));
            assert(f32_bit_exact(g_naive_soa.z[i],  canary));
            assert(f32_bit_exact(g_naive_soa.vx[i], canary));
            assert(f32_bit_exact(g_naive_soa.vy[i], canary));
            assert(f32_bit_exact(g_naive_soa.vz[i], canary));
        }
        for (size_t i = ZC_LAYOUT_PARTICLE_CAP; i < ZC_LAYOUT_CF_STRIDE_FLOATS; ++i) {
            assert(f32_bit_exact(g_cf_soa.x[i],  canary));
            assert(f32_bit_exact(g_cf_soa.y[i],  canary));
            assert(f32_bit_exact(g_cf_soa.z[i],  canary));
            assert(f32_bit_exact(g_cf_soa.vx[i], canary));
            assert(f32_bit_exact(g_cf_soa.vy[i], canary));
            assert(f32_bit_exact(g_cf_soa.vz[i], canary));
        }
    }

    /* IEEE-754 corner-case bit-exactness: -0.0f, subnormals, FLT_MAX, Inf, NaN, FMA cancellation */
    {
        float edges[17] = {
            0.0f, -0.0f, 1.0f, -1.0f,
            FLT_TRUE_MIN, -FLT_TRUE_MIN, FLT_MIN, -FLT_MIN,
            FLT_MAX, -FLT_MAX, 1e38f, -1e38f,
            INFINITY, -INFINITY, NAN, 0.0f,
            -0.5f /* exercises exact cancellation with ax=1.0, dt=0.5 */
        };
        uint32_t qnan_payload = 0x7fc12345u;
        memcpy(&edges[15], &qnan_payload, sizeof(float));

        const size_t edge_n = 17u; /* 2 full SIMD tiles (16) + 1 scalar epilogue lane */
        for (size_t i = 0u; i < edge_n; ++i) {
            g_aos[i].x  = edges[i];
            g_aos[i].y  = edges[edge_n - 1u - i];
            g_aos[i].z  = edges[(i * 3u) % edge_n];
            g_aos[i].vx = edges[(i + 1u) % edge_n];
            g_aos[i].vy = edges[(i + 5u) % edge_n];
            g_aos[i].vz = edges[(i + 9u) % edge_n];
        }
        assert(zc_particles_aos_to_naive_soa(g_aos, &g_naive_soa, edge_n));
        assert(zc_particles_aos_to_cf_soa(g_aos, &g_cf_soa, edge_n));

        assert(zc_particles_step_aos(g_aos, edge_n, -0.0f, 1.0f, 1e20f, 0.5f));
        assert(zc_particles_step_naive_soa(&g_naive_soa, edge_n, -0.0f, 1.0f, 1e20f, 0.5f));
        assert(zc_particles_step_cf_soa(&g_cf_soa, edge_n, -0.0f, 1.0f, 1e20f, 0.5f));

        for (size_t i = 0u; i < edge_n; ++i) {
            assert(f32_bit_exact(g_aos[i].x,  g_cf_soa.x[i]));
            assert(f32_bit_exact(g_aos[i].y,  g_cf_soa.y[i]));
            assert(f32_bit_exact(g_aos[i].z,  g_cf_soa.z[i]));
            assert(f32_bit_exact(g_aos[i].vx, g_cf_soa.vx[i]));
            assert(f32_bit_exact(g_aos[i].vy, g_cf_soa.vy[i]));
            assert(f32_bit_exact(g_aos[i].vz, g_cf_soa.vz[i]));

            assert(f32_bit_exact(g_aos[i].x,  g_naive_soa.x[i]));
            assert(f32_bit_exact(g_aos[i].y,  g_naive_soa.y[i]));
            assert(f32_bit_exact(g_aos[i].z,  g_naive_soa.z[i]));
            assert(f32_bit_exact(g_aos[i].vx, g_naive_soa.vx[i]));
            assert(f32_bit_exact(g_aos[i].vy, g_naive_soa.vy[i]));
            assert(f32_bit_exact(g_aos[i].vz, g_naive_soa.vz[i]));
        }
    }

    /* Negative / bounds checks */
    assert(!zc_particles_step_aos(NULL, 10u, ax, ay, az, dt));
    assert(!zc_particles_step_aos(g_aos, ZC_LAYOUT_PARTICLE_CAP + 1u, ax, ay, az, dt));
    assert(!zc_particles_step_naive_soa(NULL, 10u, ax, ay, az, dt));
    assert(!zc_particles_step_naive_soa(&g_naive_soa, ZC_LAYOUT_PARTICLE_CAP + 1u, ax, ay, az, dt));
    assert(!zc_particles_step_cf_soa(NULL, 10u, ax, ay, az, dt));
    assert(!zc_particles_step_cf_soa(&g_cf_soa, ZC_LAYOUT_PARTICLE_CAP + 1u, ax, ay, az, dt));
    assert(!zc_particles_aos_to_cf_soa(g_aos, &g_cf_soa, ZC_LAYOUT_PARTICLE_CAP + 1u));
    assert(!zc_particles_cf_soa_to_aos(&g_cf_soa, g_aos, ZC_LAYOUT_PARTICLE_CAP + 1u));
    assert(!zc_particles_aos_to_naive_soa(g_aos, &g_naive_soa, ZC_LAYOUT_PARTICLE_CAP + 1u));
    assert(!zc_particles_naive_soa_to_aos(&g_naive_soa, g_aos, ZC_LAYOUT_PARTICLE_CAP + 1u));

    printf("[PASS] Test 5: 100%% IEEE-754 bit-exact parity (AoS == Naive SoA == CF SIMD SoA) across 17 sizes\n");
}

/* -------------------------------------------------------------------------
 * Test 6: Host CPU Micro-Benchmark (N = 4096, 6-Field Integrator)
 * ------------------------------------------------------------------------- */
static void run_micro_benchmark(void) {
    const size_t n = ZC_LAYOUT_PARTICLE_CAP;
    const size_t warmup = 200u;
    const size_t iters  = 4000u;
    const float ax = 0.25f, ay = -9.81f, az = 0.125f, dt = 0.001f;

    init_particles(g_aos, n);
    assert(zc_particles_aos_to_naive_soa(g_aos, &g_naive_soa, n));
    assert(zc_particles_aos_to_cf_soa(g_aos, &g_cf_soa, n));

    /* Warmup */
    for (size_t w = 0u; w < warmup; ++w) {
        (void)zc_particles_step_aos(g_aos, n, ax, ay, az, dt);
        (void)zc_particles_step_naive_soa(&g_naive_soa, n, ax, ay, az, dt);
        (void)zc_particles_step_cf_soa(&g_cf_soa, n, ax, ay, az, dt);
    }

    uint64_t t0 = now_ns();
    for (size_t k = 0u; k < iters; ++k) {
        (void)zc_particles_step_aos(g_aos, n, ax, ay, az, dt);
    }
    uint64_t t1 = now_ns();

    uint64_t t2 = now_ns();
    for (size_t k = 0u; k < iters; ++k) {
        (void)zc_particles_step_naive_soa(&g_naive_soa, n, ax, ay, az, dt);
    }
    uint64_t t3 = now_ns();

    uint64_t t4 = now_ns();
    for (size_t k = 0u; k < iters; ++k) {
        (void)zc_particles_step_cf_soa(&g_cf_soa, n, ax, ay, az, dt);
    }
    uint64_t t5 = now_ns();

    /* Final parity check after 4200 benchmark steps & prevent DCE */
    assert(f32_bit_exact(g_aos[4095u].x, g_cf_soa.x[4095u]));
    assert(f32_bit_exact(g_aos[4095u].z, g_naive_soa.z[4095u]));
    g_bench_sink = g_aos[0u].x + g_naive_soa.y[0u] + g_cf_soa.z[0u];

    const double aos_ns   = (double)(t1 - t0) / (double)iters;
    const double naive_ns = (double)(t3 - t2) / (double)iters;
    const double cf_ns    = (double)(t5 - t4) / (double)iters;
    const double ratio_aos_vs_cf   = (cf_ns > 0.0) ? (aos_ns / cf_ns) : 0.0;
    const double ratio_naive_vs_cf = (cf_ns > 0.0) ? (naive_ns / cf_ns) : 0.0;

    printf("[BENCH] Backend=%s | N=%zu | iters=%zu\n",
           zc_layout_simd_backend_name(), n, iters);
    printf("        AoS baseline       : %8.1f ns/step\n", aos_ns);
    printf("        Naive pow2 SoA     : %8.1f ns/step\n", naive_ns);
    printf("        Conflict-Free SoA  : %8.1f ns/step\n", cf_ns);
    printf("        Speedup vs AoS     : %6.2fx | Speedup vs Naive SoA : %6.2fx\n",
           ratio_aos_vs_cf, ratio_naive_vs_cf);
}

int main(void) {
    printf("=== Brique 8 Algebraic Layout C11 Suite (backend: %s) ===\n",
           zc_layout_simd_backend_name());
    test_cache_set_theorems();
    test_conflict_free_stride_formula();
    test_runtime_struct_cache_sets();
    test_aosoa_byte_buffer_repack();
    test_bit_exact_particle_parity();
    run_micro_benchmark();
    printf("=== ALL BRIQUE 8 C11 TESTS PASSED ===\n");
    return 0;
}
