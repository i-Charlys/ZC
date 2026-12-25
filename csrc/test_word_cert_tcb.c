/*
 * test_word_cert_tcb.c — Exhaustive tests & throughput benchmark for zc_word_cert_tcb.h
 *
 * Build & run (optimized):
 *   cc -std=c11 -O3 -Wall -Wextra -Werror -UNDEBUG \
 *      /home/kylian/workspace/ZC/csrc/test_word_cert_tcb.c -o /tmp/test_word_cert_tcb && /tmp/test_word_cert_tcb
 *
 * Build & run (UBSan):
 *   cc -std=c11 -O1 -g -Wall -Wextra -Wpedantic -Werror -UNDEBUG \
 *      -fsanitize=undefined -fno-sanitize-recover=all \
 *      /home/kylian/workspace/ZC/csrc/test_word_cert_tcb.c -o /tmp/test_word_cert_tcb_ubsan && /tmp/test_word_cert_tcb_ubsan
 */

#include "zc_word_cert_tcb.h"

#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <time.h>

static uint64_t g_checks_passed = 0u;

#define CHECK(cond)                  \
    do {                             \
        assert(cond);                \
        g_checks_passed += 1u;       \
    } while (0)

static uint64_t xorshift64(uint64_t *state) {
    uint64_t x = *state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *state = x;
    return x;
}

static uint64_t now_ns(void) {
    struct timespec ts;
    int rc = timespec_get(&ts, TIME_UTC);
    assert(rc == TIME_UTC);
    (void)rc;
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
}

/* =========================================================================
 * 1. ZcWordCert exhaustive disjoint / overlapping / fail-closed tests
 * ========================================================================= */

static void test_word_cert_disjoint(void) {
    /* All 64 * 63 = 4032 distinct single-bit pairs must be disjoint */
    for (unsigned i = 0u; i < 64u; ++i) {
        const uint64_t bit_i = UINT64_C(1) << i;
        for (unsigned j = 0u; j < 64u; ++j) {
            if (i == j) {
                continue;
            }
            const uint64_t bit_j = UINT64_C(1) << j;
            const ZcWordCert c = { bit_i, bit_j, ZC_CERT_GUARD_ACTIVE, 0u };
            uint64_t overlap = UINT64_C(0xDEADBEEF);
            CHECK(zc_word_cert_verify(&c) == ZC_CERT_CLOSED);
            CHECK(zc_word_cert_check(&c, &overlap) == ZC_CERT_CLOSED);
            CHECK(overlap == UINT64_C(0));
        }
    }

    /* Complementary masks and edge patterns */
    const uint64_t patterns[] = {
        UINT64_C(0x0000000000000000),
        UINT64_C(0xFFFFFFFFFFFFFFFF),
        UINT64_C(0x5555555555555555),
        UINT64_C(0xAAAAAAAAAAAAAAAA),
        UINT64_C(0x0F0F0F0F0F0F0F0F),
        UINT64_C(0x00000000FFFFFFFF),
        UINT64_C(0xFFFFFFFF00000000),
        UINT64_C(0x8000000000000001),
        UINT64_C(0x0123456789ABCDEF)
    };
    const size_t n_pat = sizeof(patterns) / sizeof(patterns[0]);
    for (size_t i = 0u; i < n_pat; ++i) {
        const ZcWordCert c = { patterns[i], ~patterns[i], ZC_CERT_GUARD_ACTIVE, 0u };
        uint64_t overlap = UINT64_C(1);
        CHECK(zc_word_cert_verify(&c) == ZC_CERT_CLOSED);
        CHECK(zc_word_cert_check(&c, &overlap) == ZC_CERT_CLOSED);
        CHECK(overlap == UINT64_C(0));
    }

    /* Zero masks */
    {
        const ZcWordCert c0 = { 0u, 0u, ZC_CERT_GUARD_ACTIVE, 0u };
        const ZcWordCert c1 = { 0u, ~UINT64_C(0), ZC_CERT_GUARD_ACTIVE, 0u };
        const ZcWordCert c2 = { ~UINT64_C(0), 0u, ZC_CERT_GUARD_ACTIVE, 0u };
        CHECK(zc_word_cert_verify(&c0) == ZC_CERT_CLOSED);
        CHECK(zc_word_cert_verify(&c1) == ZC_CERT_CLOSED);
        CHECK(zc_word_cert_verify(&c2) == ZC_CERT_CLOSED);
    }
}

static void test_word_cert_overlapping(void) {
    /* All 64 single-bit self-overlaps must refute with exact overlap bit */
    for (unsigned i = 0u; i < 64u; ++i) {
        const uint64_t bit_i = UINT64_C(1) << i;
        const ZcWordCert c = { bit_i, bit_i, ZC_CERT_GUARD_ACTIVE, 0u };
        uint64_t overlap = UINT64_C(0);
        CHECK(zc_word_cert_verify(&c) == ZC_CERT_REFUTATION);
        CHECK(zc_word_cert_check(&c, &overlap) == ZC_CERT_REFUTATION);
        CHECK(overlap == bit_i);
    }

    /* Multi-bit overlaps */
    {
        const ZcWordCert c = {
            UINT64_C(0xF0000000000000FF),
            UINT64_C(0x800000000000000F),
            ZC_CERT_GUARD_ACTIVE,
            0u
        };
        uint64_t overlap = UINT64_C(0);
        CHECK(zc_word_cert_verify(&c) == ZC_CERT_REFUTATION);
        CHECK(zc_word_cert_check(&c, &overlap) == ZC_CERT_REFUTATION);
        CHECK(overlap == UINT64_C(0x800000000000000F));
    }

    /* Randomized 1000 checks comparing against bitwise ground truth */
    uint64_t rng = UINT64_C(0x9E3779B97F4A7C15);
    for (unsigned i = 0u; i < 1000u; ++i) {
        const uint64_t a = xorshift64(&rng);
        const uint64_t b = xorshift64(&rng);
        const ZcWordCert c = { a, b, ZC_CERT_GUARD_ACTIVE, 0u };
        uint64_t overlap = UINT64_C(0);
        const ZcCertStatus st = zc_word_cert_check(&c, &overlap);
        if ((a & b) == UINT64_C(0)) {
            CHECK(st == ZC_CERT_CLOSED);
            CHECK(overlap == UINT64_C(0));
        } else {
            CHECK(st == ZC_CERT_REFUTATION);
            CHECK(overlap == (a & b));
        }
    }
}

static void test_word_cert_disabled_guard_and_null(void) {
    /* Fail-closed: guard bit 0 unset MUST always return ZC_CERT_ERR_DISABLED_GUARD */
    const uint32_t bad_flags[] = {
        UINT32_C(0x00000000),
        UINT32_C(0x00000002),
        UINT32_C(0x80000000),
        UINT32_C(0xFFFFFFFE)
    };
    for (size_t i = 0u; i < sizeof(bad_flags) / sizeof(bad_flags[0]); ++i) {
        /* Disjoint masks with disabled guard -> still rejected */
        const ZcWordCert c_disj = { UINT64_C(0x1), UINT64_C(0x2), bad_flags[i], 0u };
        uint64_t overlap = UINT64_C(0xFF);
        CHECK(zc_word_cert_verify(&c_disj) == ZC_CERT_ERR_DISABLED_GUARD);
        CHECK(zc_word_cert_check(&c_disj, &overlap) == ZC_CERT_ERR_DISABLED_GUARD);
        CHECK(overlap == UINT64_C(0));

        /* Overlapping masks with disabled guard -> guard check takes precedence */
        const ZcWordCert c_ov = { UINT64_C(0xFF), UINT64_C(0xFF), bad_flags[i], 0u };
        CHECK(zc_word_cert_verify(&c_ov) == ZC_CERT_ERR_DISABLED_GUARD);
        CHECK(zc_word_cert_check(&c_ov, &overlap) == ZC_CERT_ERR_DISABLED_GUARD);
        CHECK(overlap == UINT64_C(0));
    }

    /* Null pointer checks */
    {
        uint64_t overlap = UINT64_C(7);
        CHECK(zc_word_cert_verify(NULL) == ZC_CERT_ERR_NULL);
        CHECK(zc_word_cert_check(NULL, &overlap) == ZC_CERT_ERR_NULL);
        CHECK(overlap == UINT64_C(0));
    }
}

static void test_word_cert_multi_and_decode(void) {
    const uint64_t wa[4] = {
        UINT64_C(0x00FF00FF00FF00FF),
        UINT64_C(0x00000000FFFFFFFF),
        UINT64_C(0x5555555555555555),
        UINT64_C(0x0000000000000001)
    };
    uint64_t wb[4] = {
        UINT64_C(0xFF00FF00FF00FF00),
        UINT64_C(0xFFFFFFFF00000000),
        UINT64_C(0xAAAAAAAAAAAAAAAA),
        UINT64_C(0xFFFFFFFFFFFFFFFE)
    };
    size_t bad_idx = 99u;
    uint64_t overlap = 99u;

    CHECK(zc_word_cert_check_multi(wa, wb, 4u, ZC_CERT_GUARD_ACTIVE, &bad_idx, &overlap) == ZC_CERT_CLOSED);
    CHECK(bad_idx == 0u);
    CHECK(overlap == UINT64_C(0));

    /* Disabled guard fails closed even on disjoint multi-word */
    CHECK(zc_word_cert_check_multi(wa, wb, 4u, 0u, &bad_idx, &overlap) == ZC_CERT_ERR_DISABLED_GUARD);

    /* Introduce single-bit conflict in word 2 */
    wb[2] |= (UINT64_C(1) << 40);
    CHECK(zc_word_cert_check_multi(wa, wb, 4u, ZC_CERT_GUARD_ACTIVE, &bad_idx, &overlap) == ZC_CERT_REFUTATION);
    CHECK(bad_idx == 2u);
    CHECK(overlap == (UINT64_C(1) << 40));

    /* Null array with n_words > 0 */
    CHECK(zc_word_cert_check_multi(NULL, wb, 4u, ZC_CERT_GUARD_ACTIVE, NULL, NULL) == ZC_CERT_ERR_NULL);

    /* Little-endian strict-aliasing-safe decode */
    const uint8_t raw[24] = {
        0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, /* w_a = 0x8000000000000001 */
        0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x40, /* w_b = 0x4000000000000002 */
        0x01, 0x00, 0x00, 0x00,                         /* flags = 1 */
        0x00, 0x00, 0x00, 0x00                          /* reserved = 0 */
    };
    ZcWordCert decoded;
    CHECK(zc_word_cert_decode_le(raw, &decoded));
    CHECK(decoded.w_a == UINT64_C(0x8000000000000001));
    CHECK(decoded.w_b == UINT64_C(0x4000000000000002));
    CHECK(decoded.flags == ZC_CERT_GUARD_ACTIVE);
    CHECK(decoded.reserved == 0u);
    CHECK(zc_word_cert_verify(&decoded) == ZC_CERT_CLOSED);
    CHECK(!zc_word_cert_decode_le(NULL, &decoded));
    CHECK(!zc_word_cert_decode_le(raw, NULL));
}

/* =========================================================================
 * 2. ZcEgraphExpl exhaustive valid / broken / fail-closed tests
 * ========================================================================= */

static void test_egraph_expl_valid(void) {
    ZcEgraphRefutation ref;

    /* 0-step reflexivity: start == target */
    {
        const ZcEgraphExpl expl = { 42u, 42u, NULL, 0u, ZC_CERT_GUARD_ACTIVE, 0u };
        CHECK(zc_egraph_expl_verify(&expl, &ref) == ZC_CERT_CLOSED);
        CHECK(ref.reason == (uint32_t)ZC_EGRAPH_OK);
    }

    /* 1-step valid chain */
    {
        const ZcEgraphStep steps[1] = { { 10u, 20u, 3u, 0u } };
        const ZcEgraphExpl expl = { 10u, 20u, steps, 1u, ZC_CERT_GUARD_ACTIVE, 16u };
        CHECK(zc_egraph_expl_verify(&expl, &ref) == ZC_CERT_CLOSED);
        CHECK(ref.reason == (uint32_t)ZC_EGRAPH_OK);
    }

    /* Multi-step chain with cycle and revisit: 1 -> 2 -> 3 -> 1 -> 99 */
    {
        const ZcEgraphStep steps[4] = {
            { 1u, 2u, 0u, 0u },
            { 2u, 3u, 1u, 0u },
            { 3u, 1u, 2u, 0u },
            { 1u, 99u, 7u, 0u }
        };
        const ZcEgraphExpl expl = { 1u, 99u, steps, 4u, ZC_CERT_GUARD_ACTIVE, 8u };
        CHECK(zc_egraph_expl_verify(&expl, &ref) == ZC_CERT_CLOSED);
        CHECK(ref.reason == (uint32_t)ZC_EGRAPH_OK);
    }

    /* Long 256-step chain */
    {
        ZcEgraphStep steps[256];
        for (size_t k = 0u; k < 256u; ++k) {
            steps[k].lhs = (uint64_t)(1000u + k);
            steps[k].rhs = (uint64_t)(1000u + k + 1u);
            steps[k].rule_id = (uint32_t)(k % 17u);
            steps[k].flags = 0u;
        }
        const ZcEgraphExpl expl = { 1000u, 1256u, steps, 256u, ZC_CERT_GUARD_ACTIVE, 17u };
        CHECK(zc_egraph_expl_verify(&expl, &ref) == ZC_CERT_CLOSED);
        CHECK(ref.reason == (uint32_t)ZC_EGRAPH_OK);
    }
}

static void test_egraph_expl_refutations(void) {
    ZcEgraphRefutation ref;

    /* 0-step mismatch: start != target */
    {
        const ZcEgraphExpl expl = { 10u, 11u, NULL, 0u, ZC_CERT_GUARD_ACTIVE, 0u };
        CHECK(zc_egraph_expl_verify(&expl, &ref) == ZC_CERT_REFUTATION);
        CHECK(ref.fail_step == 0u);
        CHECK(ref.expected_node == 11u);
        CHECK(ref.actual_node == 10u);
        CHECK(ref.reason == (uint32_t)ZC_EGRAPH_ERR_TARGET_MISMATCH);
    }

    /* Broken at step 0 (start mismatch) */
    {
        const ZcEgraphStep steps[3] = {
            { 999u, 2u, 1u, 0u },
            { 2u,   3u, 2u, 0u },
            { 3u,   4u, 3u, 0u }
        };
        const ZcEgraphExpl expl = { 1u, 4u, steps, 3u, ZC_CERT_GUARD_ACTIVE, 0u };
        CHECK(zc_egraph_expl_verify(&expl, &ref) == ZC_CERT_REFUTATION);
        CHECK(ref.fail_step == 0u);
        CHECK(ref.expected_node == 1u);
        CHECK(ref.actual_node == 999u);
        CHECK(ref.bad_rule_id == 1u);
        CHECK(ref.reason == (uint32_t)ZC_EGRAPH_ERR_STEP_LINK);
    }

    /* Broken at middle step k = 2 */
    {
        const ZcEgraphStep steps[5] = {
            { 10u, 20u, 1u, 0u },
            { 20u, 30u, 2u, 0u },
            { 31u, 40u, 5u, 0u }, /* expected 30, got 31 */
            { 40u, 50u, 4u, 0u },
            { 50u, 60u, 3u, 0u }
        };
        const ZcEgraphExpl expl = { 10u, 60u, steps, 5u, ZC_CERT_GUARD_ACTIVE, 0u };
        CHECK(zc_egraph_expl_verify(&expl, &ref) == ZC_CERT_REFUTATION);
        CHECK(ref.fail_step == 2u);
        CHECK(ref.expected_node == 30u);
        CHECK(ref.actual_node == 31u);
        CHECK(ref.bad_rule_id == 5u);
        CHECK(ref.reason == (uint32_t)ZC_EGRAPH_ERR_STEP_LINK);
    }

    /* Broken at last step k = 4 */
    {
        const ZcEgraphStep steps[5] = {
            { 10u, 20u, 1u, 0u },
            { 20u, 30u, 2u, 0u },
            { 30u, 40u, 3u, 0u },
            { 40u, 50u, 4u, 0u },
            { 55u, 60u, 9u, 0u } /* expected 50, got 55 */
        };
        const ZcEgraphExpl expl = { 10u, 60u, steps, 5u, ZC_CERT_GUARD_ACTIVE, 0u };
        CHECK(zc_egraph_expl_verify(&expl, &ref) == ZC_CERT_REFUTATION);
        CHECK(ref.fail_step == 4u);
        CHECK(ref.expected_node == 50u);
        CHECK(ref.actual_node == 55u);
        CHECK(ref.bad_rule_id == 9u);
        CHECK(ref.reason == (uint32_t)ZC_EGRAPH_ERR_STEP_LINK);
    }

    /* Valid internal links, wrong final target */
    {
        const ZcEgraphStep steps[3] = {
            { 1u, 2u, 0u, 0u },
            { 2u, 3u, 1u, 0u },
            { 3u, 4u, 2u, 0u }
        };
        const ZcEgraphExpl expl = { 1u, 777u, steps, 3u, ZC_CERT_GUARD_ACTIVE, 0u };
        CHECK(zc_egraph_expl_verify(&expl, &ref) == ZC_CERT_REFUTATION);
        CHECK(ref.fail_step == 3u);
        CHECK(ref.expected_node == 777u);
        CHECK(ref.actual_node == 4u);
        CHECK(ref.reason == (uint32_t)ZC_EGRAPH_ERR_TARGET_MISMATCH);
    }

    /* Out-of-range rule_id when max_rule_id is set */
    {
        const ZcEgraphStep steps[2] = {
            { 1u, 2u, 4u, 0u },
            { 2u, 3u, 5u, 0u } /* rule_id 5 >= max_rule_id 5 */
        };
        const ZcEgraphExpl expl = { 1u, 3u, steps, 2u, ZC_CERT_GUARD_ACTIVE, 5u };
        CHECK(zc_egraph_expl_verify(&expl, &ref) == ZC_CERT_REFUTATION);
        CHECK(ref.fail_step == 1u);
        CHECK(ref.bad_rule_id == 5u);
        CHECK(ref.reason == (uint32_t)ZC_EGRAPH_ERR_INVALID_RULE);
    }

    /* Disabled guard on valid chain -> fail closed */
    {
        const ZcEgraphStep steps[1] = { { 1u, 2u, 0u, 0u } };
        const ZcEgraphExpl expl = { 1u, 2u, steps, 1u, 0u, 0u };
        CHECK(zc_egraph_expl_verify(&expl, &ref) == ZC_CERT_ERR_DISABLED_GUARD);
        CHECK(ref.reason == (uint32_t)ZC_EGRAPH_ERR_DISABLED_GUARD);
    }

    /* Null checks */
    {
        const ZcEgraphExpl bad = { 1u, 2u, NULL, 1u, ZC_CERT_GUARD_ACTIVE, 0u };
        CHECK(zc_egraph_expl_verify(NULL, &ref) == ZC_CERT_ERR_NULL);
        CHECK(ref.reason == (uint32_t)ZC_EGRAPH_ERR_NULL);
        CHECK(zc_egraph_expl_verify(&bad, &ref) == ZC_CERT_ERR_NULL);
        CHECK(ref.reason == (uint32_t)ZC_EGRAPH_ERR_NULL);
    }
}

/* =========================================================================
 * 3. Throughput benchmarks (>= 1M certs)
 * ========================================================================= */

static void print_ns_per_op(const char *label, uint64_t ops, uint64_t elapsed_ns) {
    /* Fixed-point hundredths of a nanosecond (zero floating-point) */
    const uint64_t ns_x100 = (elapsed_ns * UINT64_C(100)) / ops;
    printf("  %-26s : %" PRIu64 " ops in %" PRIu64 " ns (%" PRIu64 ".%02" PRIu64 " ns/cert)\n",
           label, ops, elapsed_ns, ns_x100 / UINT64_C(100), ns_x100 % UINT64_C(100));
}

static void bench_word_cert_and_egraph(void) {
    /* Benchmark 1: 10,000,000 ZcWordCert checks over a 64-entry table */
    ZcWordCert table[64];
    for (unsigned i = 0u; i < 64u; ++i) {
        const uint64_t m = UINT64_C(1) << i;
        table[i].w_a = m;
        table[i].w_b = ~m;
        table[i].flags = ZC_CERT_GUARD_ACTIVE;
        table[i].reserved = 0u;
    }

    const uint64_t word_iters = UINT64_C(10000000);
    volatile uint64_t sink = 0u;
    uint64_t acc = 0u;

    const uint64_t t0 = now_ns();
    for (uint64_t i = 0u; i < word_iters; ++i) {
        acc += (uint64_t)zc_word_cert_verify(&table[i & 63u]);
    }
    const uint64_t t1 = now_ns();
    sink = acc;
    CHECK(sink == 0u);
    print_ns_per_op("ZcWordCert (64-bit)", word_iters, t1 - t0);

    /* Benchmark 2: 2,000,000 8-step ZcEgraphExpl checks (16M rewrite steps)
     * Use a runtime-populated table + volatile pointer barrier so -O3 cannot
     * constant-fold the verification loop away. */
    ZcEgraphStep step_bank[64][8];
    ZcEgraphExpl expl_table[64];
    uint64_t rng = UINT64_C(0xD1B54A32D192ED03);
    for (unsigned t = 0u; t < 64u; ++t) {
        uint64_t cur = xorshift64(&rng);
        expl_table[t].start_node = cur;
        for (unsigned k = 0u; k < 8u; ++k) {
            const uint64_t next = xorshift64(&rng);
            step_bank[t][k].lhs = cur;
            step_bank[t][k].rhs = next;
            step_bank[t][k].rule_id = (uint32_t)((t + k) & 15u);
            step_bank[t][k].flags = 0u;
            cur = next;
        }
        expl_table[t].target_node = cur;
        expl_table[t].steps = step_bank[t];
        expl_table[t].step_count = 8u;
        expl_table[t].flags = ZC_CERT_GUARD_ACTIVE;
        expl_table[t].max_rule_id = 16u;
    }

    const uint64_t egraph_iters = UINT64_C(2000000);
    const ZcEgraphExpl *volatile expl_base = expl_table;
    acc = 0u;

    const uint64_t t2 = now_ns();
    for (uint64_t i = 0u; i < egraph_iters; ++i) {
        acc += (uint64_t)zc_egraph_expl_verify(&expl_base[i & 63u], NULL);
    }
    const uint64_t t3 = now_ns();
    sink = acc;
    CHECK(sink == 0u);
    print_ns_per_op("ZcEgraphExpl (8-step)", egraph_iters, t3 - t2);
}

int main(void) {
    test_word_cert_disjoint();
    test_word_cert_overlapping();
    test_word_cert_disabled_guard_and_null();
    test_word_cert_multi_and_decode();
    test_egraph_expl_valid();
    test_egraph_expl_refutations();

    printf("[PASS] test_word_cert_tcb: %" PRIu64 " assertions passed\n", g_checks_passed);
    bench_word_cert_and_egraph();
    return 0;
}
