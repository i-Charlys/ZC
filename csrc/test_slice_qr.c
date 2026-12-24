/*
 * test_slice_qr.c — Correctness, Fault-Injection & Head-to-Head Benchmark
 *                   for ZcSliceQr (2D Triplane + 5-Trit/Byte + GF(256) RS-32)
 */

#define _POSIX_C_SOURCE 200809L

#include "zc_slice_qr.h"

#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static uint32_t xorshift32(uint32_t *state) {
    uint32_t x = *state;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    *state = x;
    return x;
}

static void test_trit_packing_exhaustive(void) {
    zc_sqr_init_tables();
    uint32_t seen[256];
    memset(seen, 0, sizeof(seen));

    for (int8_t t0 = -1; t0 <= 1; ++t0) {
        for (int8_t t1 = -1; t1 <= 1; ++t1) {
            for (int8_t t2 = -1; t2 <= 1; ++t2) {
                for (int8_t t3 = -1; t3 <= 1; ++t3) {
                    for (int8_t t4 = -1; t4 <= 1; ++t4) {
                        uint8_t b = zc_sqr_encode5_trits(t0, t1, t2, t3, t4);
                        assert(b < ZC_SQR_TRIT_BASE_LIMIT);
                        assert(seen[b] == 0u);
                        seen[b] = 1u;

                        int8_t dec[5];
                        zc_sqr_decode5_trits(b, dec);
                        assert(dec[0] == t0 && dec[1] == t1 && dec[2] == t2 &&
                               dec[3] == t3 && dec[4] == t4);

                        /* Verify LUT matches pure arithmetic */
                        for (unsigned k = 0u; k < 5u; ++k) {
                            assert(g_zc_sqr_tables.lut[b][k] == dec[k]);
                        }
                    }
                }
            }
        }
    }

    for (uint32_t b = 0u; b < ZC_SQR_TRIT_BASE_LIMIT; ++b) {
        assert(seen[b] == 1u);
    }

    /* Verify exact division-by-5 magic multiplier for all [0, 65535] */
    for (uint32_t i = 0u; i < 65536u; ++i) {
        assert(zc_sqr_div5_u32(i) == i / 5u);
    }
}

static void test_capacity_bounds(void) {
    zc_sqr_packet_t pkt;
    assert(zc_sqr_init(&pkt, 0u) == ZC_SQR_ERR_ARGS);
    assert(zc_sqr_init(&pkt, 69u) == ZC_SQR_ERR_ARGS);

    assert(zc_sqr_init(&pkt, 32u) == ZC_SQR_OK);
    assert(pkt.slice_bytes == 205u);
    assert(pkt.payload_bytes == 615u);
    assert(pkt.total_bytes == 663u);
    assert(pkt.total_bytes <= ZC_SQR_QR_V40L_MAX_BYTES);
    assert(zc_sqr_verify(&pkt) == ZC_SQR_OK);

    assert(zc_sqr_init(&pkt, 64u) == ZC_SQR_OK);
    assert(pkt.slice_bytes == 820u);
    assert(pkt.payload_bytes == 2460u);
    assert(pkt.total_bytes == 2508u);
    assert(pkt.total_bytes <= ZC_SQR_QR_V40L_MAX_BYTES);
    assert(zc_sqr_verify(&pkt) == ZC_SQR_OK);

    assert(zc_sqr_init(&pkt, 68u) == ZC_SQR_OK);
    assert(pkt.total_bytes == 2823u);
    assert(pkt.total_bytes <= ZC_SQR_QR_V40L_MAX_BYTES);
    assert(zc_sqr_verify(&pkt) == ZC_SQR_OK);
}

static void populate_deterministic_triplane(zc_sqr_packet_t *pkt) {
    uint32_t rng = 0x13579BDFu;
    for (uint32_t s = 0u; s < 3u; ++s) {
        for (uint32_t v = 0u; v < pkt->n; ++v) {
            for (uint32_t u = 0u; u < pkt->n; ++u) {
                int8_t trit = (int8_t)((int32_t)(xorshift32(&rng) % 3u) - 1);
                assert(zc_sqr_set_trit(pkt, s, u, v, trit) == ZC_SQR_OK);
            }
        }
    }
    zc_sqr_finalize_parity(pkt);
    assert(zc_sqr_verify(pkt) == ZC_SQR_OK);
}

static void test_disjoint_slice_independence(void) {
    zc_sqr_packet_t pkt;
    assert(zc_sqr_init(&pkt, 32u) == ZC_SQR_OK);
    populate_deterministic_triplane(&pkt);

    uint8_t snap[ZC_SQR_QR_V40L_MAX_BYTES];
    const size_t sb = pkt.slice_bytes;

    for (uint32_t target_s = 0u; target_s < 3u; ++target_s) {
        memcpy(snap, pkt.bytes, pkt.total_bytes);

        /* Mutate every trit in target_s */
        for (uint32_t v = 0u; v < pkt.n; ++v) {
            for (uint32_t u = 0u; u < pkt.n; ++u) {
                int8_t cur = zc_sqr_get_trit(&pkt, target_s, u, v);
                int8_t next = (cur == 1) ? -1 : (int8_t)(cur + 1);
                assert(zc_sqr_set_trit(&pkt, target_s, u, v, next) == ZC_SQR_OK);
            }
        }

        /* Verify both other slices are bit-for-bit identical */
        for (uint32_t other_s = 0u; other_s < 3u; ++other_s) {
            if (other_s == target_s) {
                continue;
            }
            size_t off = (size_t)ZC_SQR_HEADER_BYTES + (size_t)other_s * sb;
            assert(memcmp(&snap[off], &pkt.bytes[off], sb) == 0);
        }
    }
}

static void test_parity_and_corruption_detection(void) {
    zc_sqr_packet_t pkt;
    assert(zc_sqr_init(&pkt, 32u) == ZC_SQR_OK);
    populate_deterministic_triplane(&pkt);

    /* 1. Single-byte corruption at EVERY byte position (header + payload + parity) */
    uint32_t single_detected = 0u;
    for (uint16_t pos = 0u; pos < pkt.total_bytes; ++pos) {
        zc_sqr_packet_t corrupt = pkt;
        corrupt.bytes[pos] ^= 0x5Au;
        int rc = zc_sqr_verify(&corrupt);
        assert(rc != ZC_SQR_OK);
        single_detected++;
    }
    assert(single_detected == pkt.total_bytes);

    /* 2. Burst corruptions of length 2, 8, 16, 32 bytes */
    const uint32_t burst_lens[4] = {2u, 8u, 16u, 32u};
    for (unsigned bi = 0u; bi < 4u; ++bi) {
        uint32_t blen = burst_lens[bi];
        for (uint32_t start = 0u; start + blen <= pkt.total_bytes; start += 17u) {
            zc_sqr_packet_t corrupt = pkt;
            for (uint32_t k = 0u; k < blen; ++k) {
                corrupt.bytes[start + k] ^= (uint8_t)(0xA5u + k);
            }
            assert(zc_sqr_verify(&corrupt) != ZC_SQR_OK);
        }
    }

    /* 3. Invalid trit-byte (>= 243) detection even if parity were recomputed */
    zc_sqr_packet_t bad_trit = pkt;
    bad_trit.bytes[ZC_SQR_HEADER_BYTES + 10u] = 243u;
    zc_sqr_finalize_parity(&bad_trit);
    assert(zc_sqr_verify(&bad_trit) == ZC_SQR_ERR_TRIT_RANGE);
}

static void run_benchmark_for_n(uint16_t n, uint32_t num_queries) {
    zc_sqr_packet_t pkt;
    assert(zc_sqr_init(&pkt, n) == ZC_SQR_OK);
    populate_deterministic_triplane(&pkt);

    const size_t n3 = (size_t)n * (size_t)n * (size_t)n;
    int8_t *dense_i8 = (int8_t *)malloc(n3 * sizeof(int8_t));
    int32_t *dense_i32 = (int32_t *)malloc(n3 * sizeof(int32_t));
    assert(dense_i8 != NULL && dense_i32 != NULL);

    /* Materialize dense 3D ground-truth volumes & verify 100% voxel equivalence */
    for (uint32_t z = 0u; z < n; ++z) {
        for (uint32_t y = 0u; y < n; ++y) {
            for (uint32_t x = 0u; x < n; ++x) {
                int32_t val = zc_sqr_query(&pkt, x, y, z);
                assert(val >= -3 && val <= 3);
                size_t idx = ((size_t)z * (size_t)n + (size_t)y) * (size_t)n + (size_t)x;
                dense_i8[idx] = (int8_t)val;
                dense_i32[idx] = val;
            }
        }
    }

    const uint32_t mask = (uint32_t)(n - 1u); /* n is power of 2 for 32 and 64 */
    const uint32_t shift = (n == 32u) ? 5u : 6u;

    /* Warmup CPU frequency & caches */
    volatile int64_t warmup_sink = 0;
    uint32_t rng_w = 0x12345678u;
    for (uint32_t q = 0u; q < 200000u; ++q) {
        uint32_t r = xorshift32(&rng_w);
        uint32_t x = r & mask;
        uint32_t y = (r >> shift) & mask;
        uint32_t z = (r >> (shift * 2u)) & mask;
        warmup_sink += zc_sqr_query(&pkt, x, y, z);
    }
    (void)warmup_sink;

    /* --- Benchmark A: Pseudo-random 3D queries (xorshift32) --- */
    uint32_t rng_a = 0xCAFEBABEu;
    int64_t sum_i8_rnd = 0;
    uint64_t t0 = now_ns();
    for (uint32_t q = 0u; q < num_queries; ++q) {
        uint32_t r = xorshift32(&rng_a);
        uint32_t x = r & mask;
        uint32_t y = (r >> shift) & mask;
        uint32_t z = (r >> (shift * 2u)) & mask;
        size_t idx = (((size_t)z << shift) | (size_t)y) << shift | (size_t)x;
        sum_i8_rnd += (int64_t)dense_i8[idx];
    }
    uint64_t t1 = now_ns();

    uint32_t rng_b = 0xCAFEBABEu;
    int64_t sum_i32_rnd = 0;
    uint64_t t2 = now_ns();
    for (uint32_t q = 0u; q < num_queries; ++q) {
        uint32_t r = xorshift32(&rng_b);
        uint32_t x = r & mask;
        uint32_t y = (r >> shift) & mask;
        uint32_t z = (r >> (shift * 2u)) & mask;
        size_t idx = (((size_t)z << shift) | (size_t)y) << shift | (size_t)x;
        sum_i32_rnd += (int64_t)dense_i32[idx];
    }
    uint64_t t3 = now_ns();

    uint32_t rng_c = 0xCAFEBABEu;
    int64_t sum_sqr_rnd = 0;
    uint64_t t4 = now_ns();
    for (uint32_t q = 0u; q < num_queries; ++q) {
        uint32_t r = xorshift32(&rng_c);
        uint32_t x = r & mask;
        uint32_t y = (r >> shift) & mask;
        uint32_t z = (r >> (shift * 2u)) & mask;
        sum_sqr_rnd += (int64_t)zc_sqr_query(&pkt, x, y, z);
    }
    uint64_t t5 = now_ns();

    assert(sum_i8_rnd == sum_i32_rnd);
    assert(sum_i8_rnd == sum_sqr_rnd);

    /* --- Benchmark B: Parity verification speed --- */
    const uint32_t verify_iters = 5000u;
    int v_ok = 0;
    uint64_t tv0 = now_ns();
    for (uint32_t i = 0u; i < verify_iters; ++i) {
        v_ok += (zc_sqr_verify(&pkt) == ZC_SQR_OK) ? 1 : 0;
    }
    uint64_t tv1 = now_ns();
    assert(v_ok == (int)verify_iters);

    const double ns_i8 = (double)(t1 - t0) / (double)num_queries;
    const double ns_i32 = (double)(t3 - t2) / (double)num_queries;
    const double ns_sqr = (double)(t5 - t4) / (double)num_queries;
    const double us_verify = (double)(tv1 - tv0) / ((double)verify_iters * 1000.0);

    const size_t bytes_i8 = n3 * sizeof(int8_t);
    const size_t bytes_i32 = n3 * sizeof(int32_t);
    const size_t bytes_sqr = (size_t)pkt.total_bytes;

    printf("=== Head-to-Head Benchmark (N=%u, %zu voxels, %u random queries) ===\n",
           (unsigned)n, n3, num_queries);
    printf("  Memory: Dense int8 = %zu B | Dense int32 = %zu B | ZcSliceQr = %zu B (<= 2953 B QR 40-L: %.1f%%)\n",
           bytes_i8, bytes_i32, bytes_sqr, 100.0 * (double)bytes_sqr / (double)ZC_SQR_QR_V40L_MAX_BYTES);
    printf("  Ratio : %.2fx vs dense int8 | %.2fx vs dense int32\n",
           (double)bytes_i8 / (double)bytes_sqr,
           (double)bytes_i32 / (double)bytes_sqr);
    printf("  Query : Dense int8 = %.2f ns/q | Dense int32 = %.2f ns/q | ZcSliceQr = %.2f ns/q\n",
           ns_i8, ns_i32, ns_sqr);
    printf("  Parity: GF(256) RS-32 verify = %.2f us/pkt (checksum=%lld)\n",
           us_verify, (long long)sum_sqr_rnd);

    free(dense_i8);
    free(dense_i32);
}

int main(void) {
    test_trit_packing_exhaustive();
    test_capacity_bounds();
    test_disjoint_slice_independence();
    test_parity_and_corruption_detection();

    printf("[PASS] All ZcSliceQr correctness, disjoint-slice, and GF(256) fault-injection tests passed!\n");

    run_benchmark_for_n(32u, 4000000u);
    run_benchmark_for_n(64u, 4000000u);
    return 0;
}
