/*
 * test_syscall_math.c - Verification & Hardware Benchmark Suite for
 * `csrc/zcvid_syscall_math.h` (ZC 3.0 Mathematical Syscall Optimization Layer).
 *
 * Strictly ISO C11:
 *   - ZERO malloc/calloc/realloc/free (no <stdlib.h>)
 *   - ZERO float/double
 *   - Clean under:
 *       gcc -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG
 *       gcc -std=c11 -O1 -g -Wall -Wextra -Werror -Wpedantic -UNDEBUG \
 *           -fsanitize=undefined,address -fno-sanitize-recover=all
 */

#if !defined(_POSIX_C_SOURCE) && !defined(_GNU_SOURCE) && !defined(_WIN32)
#define _POSIX_C_SOURCE 200809L
#endif

#include "zcvid_syscall_math.h"

#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <time.h>

/* =========================================================================
 * Deterministic Zero-Malloc PRNG (xorshift64*)
 * ========================================================================= */

static uint64_t xorshift64(uint64_t *state) {
    uint64_t x = *state;
    x ^= x >> 12U;
    x ^= x << 25U;
    x ^= x >> 27U;
    *state = x;
    return x * UINT64_C(2685821657736338717);
}

/* =========================================================================
 * Test 1: Zero-Syscall Hardware Clock (ZcHwClock) + 1M-Call Benchmark
 * ========================================================================= */

static void test_hwclock(void) {
    printf("[1/4] test_hwclock...\n");

    /* 1a. Verify exact calibration parameters & Lean Theorem 2 enclosure on synthetic freqs */
    const uint64_t test_freqs[] = {
        UINT64_C(19200000),
        UINT64_C(24000000),
        UINT64_C(25000000),
        UINT64_C(100000000),
        UINT64_C(1000000000),
        UINT64_C(2400000000),
        UINT64_C(3133700000)
    };
    for (size_t fi = 0U; fi < sizeof(test_freqs) / sizeof(test_freqs[0]); ++fi) {
        uint64_t mult = UINT64_C(0);
        uint32_t shift = 0U;
        assert(zc_hwclock_calibrate_params(test_freqs[fi], &mult, &shift));
        assert(shift == 32U);
        assert(mult > UINT64_C(0));

        ZcHwClock synth;
        synth.freq_hz = test_freqs[fi];
        synth.mult = mult;
        synth.shift = shift;
        synth.base_ticks = UINT64_C(0);
        synth.base_ns = UINT64_C(0);
        synth.mode = ZC_HWCLOCK_MODE_AARCH64;

        uint64_t prev_ns = UINT64_C(0);
        for (uint64_t ticks = UINT64_C(0); ticks <= UINT64_C(1000000); ticks += UINT64_C(1337)) {
            const uint64_t ns = zc_hwclock_ticks_to_ns(&synth, ticks);
            /* Monotonicity (Lean hwclock_monotone) */
            assert(ns >= prev_ns);
            prev_ns = ns;
            /* Enclosure check: ns <= floor(ticks * 1e9 / freq) without overflow */
            /* Using exact identity: ns * freq <= ticks * 1e9 for small ticks (<= 1e6, freq <= 3.2e9 -> product <= 3.2e15 < 2^64) */
            assert(ns * test_freqs[fi] <= ticks * UINT64_C(1000000000));
        }
    }
    assert(!zc_hwclock_calibrate_params(UINT64_C(0), NULL, NULL));

    /* 1b. Initialize real hardware clock */
    ZcHwClock clk;
    assert(zc_hwclock_init(&clk));
    assert(clk.freq_hz > UINT64_C(0));

    /* 1c. Monotonicity over 100,000 consecutive samples */
    uint64_t prev = zc_hwclock_now_ns(&clk);
    for (uint32_t i = 0U; i < 100000U; ++i) {
        const uint64_t cur = zc_hwclock_now_ns(&clk);
        assert(cur >= prev);
        prev = cur;
    }

    /* 1d. Cross-check elapsed time over ~10 ms against clock_gettime(CLOCK_MONOTONIC) */
    const uint64_t os_t0 = zc_os_monotonic_ns();
    const uint64_t hw_t0 = zc_hwclock_now_ns(&clk);
#if defined(_WIN32)
    Sleep(10U);
#else
    struct timespec req;
    req.tv_sec = 0;
    req.tv_nsec = 10000000L; /* 10 ms */
    while (nanosleep(&req, &req) == -1 && errno == EINTR) {
        /* retry */
    }
#endif
    const uint64_t hw_t1 = zc_hwclock_now_ns(&clk);
    const uint64_t os_t1 = zc_os_monotonic_ns();

    assert(hw_t1 > hw_t0);
    assert(os_t1 > os_t0);
    const uint64_t hw_dt = hw_t1 - hw_t0;
    const uint64_t os_dt = os_t1 - os_t0;
    const uint64_t abs_diff = (hw_dt >= os_dt) ? (hw_dt - os_dt) : (os_dt - hw_dt);
    /* Strictly within < 5% tolerance (integer arithmetic, 0 floats) */
    assert(abs_diff * UINT64_C(100) <= os_dt * UINT64_C(5));

    /* 1e. Benchmark: 1,000,000 calls to clock_gettime(CLOCK_MONOTONIC) vs zc_hwclock_now_ns() */
    const uint64_t iters = UINT64_C(1000000);
    volatile uint64_t sink = UINT64_C(0);

    const uint64_t b_os_start = zc_os_monotonic_ns();
    uint64_t os_acc = UINT64_C(0);
    for (uint64_t i = UINT64_C(0); i < iters; ++i) {
        os_acc += zc_os_monotonic_ns();
    }
    const uint64_t b_os_end = zc_os_monotonic_ns();
    sink ^= os_acc;

    const uint64_t b_hw_start = zc_os_monotonic_ns();
    uint64_t hw_acc = UINT64_C(0);
    for (uint64_t i = UINT64_C(0); i < iters; ++i) {
        hw_acc += zc_hwclock_now_ns(&clk);
    }
    const uint64_t b_hw_end = zc_os_monotonic_ns();
    sink ^= hw_acc;
    (void)sink;

    const uint64_t os_bench_ns = (b_os_end > b_os_start) ? (b_os_end - b_os_start) : UINT64_C(1);
    const uint64_t hw_bench_ns = (b_hw_end > b_hw_start) ? (b_hw_end - b_hw_start) : UINT64_C(1);

    /* Express ns/call with 2 decimal digits via pure integer scaling (x100) */
    const uint64_t os_cns = (os_bench_ns * UINT64_C(100)) / iters;
    const uint64_t hw_cns = (hw_bench_ns * UINT64_C(100)) / iters;
    const uint64_t speedup_x100 = (os_bench_ns * UINT64_C(100)) / hw_bench_ns;

    printf("  hwclock mode=%u freq=%" PRIu64 " Hz mult=%" PRIu64 " shift=%u\n",
           clk.mode, clk.freq_hz, clk.mult, clk.shift);
    printf("  10ms accuracy check: hw=%" PRIu64 " ns vs clock_gettime=%" PRIu64 " ns (diff=%" PRIu64 " ns)\n",
           hw_dt, os_dt, abs_diff);
    printf("  BENCHMARK (1,000,000 calls):\n");
    printf("    clock_gettime(CLOCK_MONOTONIC): %" PRIu64 " ns total (%" PRIu64 ".%02" PRIu64 " ns/call)\n",
           os_bench_ns, os_cns / UINT64_C(100), os_cns % UINT64_C(100));
    printf("    zc_hwclock_now_ns():            %" PRIu64 " ns total (%" PRIu64 ".%02" PRIu64 " ns/call)\n",
           hw_bench_ns, hw_cns / UINT64_C(100), hw_cns % UINT64_C(100));
    printf("    speedup: %" PRIu64 ".%02" PRIu64 "x\n",
           speedup_x100 / UINT64_C(100), speedup_x100 % UINT64_C(100));
}

/* =========================================================================
 * Test 2: 2-Competitive Adaptive Spin-to-Sleep Poller (ZcAdaptivePoller)
 * ========================================================================= */

typedef struct {
    uint32_t polls_until_ready;
    uint32_t poll_count;
    uint32_t sleep_calls;
    bool never_ready;
} PollMockCtx;

static bool mock_try_fn(void *raw) {
    PollMockCtx *ctx = (PollMockCtx *)raw;
    ctx->poll_count += 1U;
    if (ctx->never_ready) {
        return false;
    }
    return (ctx->poll_count >= ctx->polls_until_ready);
}

static void mock_sleep_fn(void *raw) {
    PollMockCtx *ctx = (PollMockCtx *)raw;
    ctx->sleep_calls += 1U;
}

static void test_adaptive_poller_2comp(void) {
    printf("[2/4] test_adaptive_poller_2comp...\n");

    ZcHwClock clk;
    assert(zc_hwclock_init(&clk));

    /* 2a. Control-plane wakeup calibration */
    const uint64_t cal_wake_ns = zc_adaptive_poller_calibrate_wakeup_ns(&clk);
    assert(cal_wake_ns >= ZC_POLL_MIN_WAKEUP_NS);
    assert(cal_wake_ns <= ZC_POLL_MAX_WAKEUP_NS);

    /* 2b. Burst arrivals (w <= C_wake) -> strictly 0 sleep syscalls! */
    ZcAdaptivePoller poller;
    assert(zc_adaptive_poller_init(&poller, &clk, UINT64_C(500000))); /* 500 us budget */

    for (uint32_t burst = 0U; burst < 64U; ++burst) {
        PollMockCtx ctx;
        ctx.polls_until_ready = (burst % 8U) + 1U; /* arrives well within budget */
        ctx.poll_count = 0U;
        ctx.sleep_calls = 0U;
        ctx.never_ready = false;

        const bool hit = zc_adaptive_poll_wait(&poller, mock_try_fn, &ctx, mock_sleep_fn);
        assert(hit);
        assert(ctx.sleep_calls == 0U);
    }
    assert(poller.zero_syscall_hits == UINT64_C(64));
    assert(poller.sleep_fallbacks == UINT64_C(0));

    /* 2c. Idle arrival (w > C_wake) -> cleanly falls back to sleep_fn once */
    ZcAdaptivePoller idle_poller;
    const uint64_t short_budget_ns = UINT64_C(5000); /* 5 us */
    assert(zc_adaptive_poller_init(&idle_poller, &clk, short_budget_ns));

    PollMockCtx idle_ctx;
    idle_ctx.polls_until_ready = 0U;
    idle_ctx.poll_count = 0U;
    idle_ctx.sleep_calls = 0U;
    idle_ctx.never_ready = true;

    const uint64_t t0 = zc_hwclock_now_ns(&clk);
    const bool idle_hit = zc_adaptive_poll_wait(&idle_poller, mock_try_fn, &idle_ctx, mock_sleep_fn);
    const uint64_t t1 = zc_hwclock_now_ns(&clk);
    assert(!idle_hit);
    assert(idle_ctx.sleep_calls == 1U);
    assert(idle_poller.zero_syscall_hits == UINT64_C(0));
    assert(idle_poller.sleep_fallbacks == UINT64_C(1));
    assert((t1 - t0) >= short_budget_ns);

    /* 2d. Empirical verification across 500 synthetic traces: online_cost <= 2 * opt_cost */
    uint64_t rng = UINT64_C(0x9E3779B97F4A7C15);
    uint64_t max_ratio_x1000 = UINT64_C(0);
    uint64_t burst_traces_verified = UINT64_C(0);
    uint64_t tight_traces_verified = UINT64_C(0);

    for (uint32_t trace = 0U; trace < 500U; ++trace) {
        const uint64_t c_wake = UINT64_C(500) + (xorshift64(&rng) % UINT64_C(50000));
        uint64_t sum_online = UINT64_C(0);
        uint64_t sum_opt = UINT64_C(0);
        uint64_t sum_syscalls = UINT64_C(0);
        const uint32_t regime = trace % 5U;

        for (uint32_t step = 0U; step < 64U; ++step) {
            uint64_t wait_ns = UINT64_C(0);
            if (regime == 0U) {
                /* Pure burst: w <= c_wake */
                wait_ns = xorshift64(&rng) % (c_wake + UINT64_C(1));
            } else if (regime == 1U) {
                /* Adversarial threshold: w = c_wake + 1 */
                wait_ns = c_wake + UINT64_C(1);
            } else if (regime == 2U) {
                /* Pure idle: w > c_wake */
                wait_ns = c_wake + UINT64_C(1) + (xorshift64(&rng) % (c_wake * UINT64_C(8)));
            } else if (regime == 3U) {
                /* Bimodal burst + idle */
                if ((step & 1U) == 0U) {
                    wait_ns = xorshift64(&rng) % (c_wake + UINT64_C(1));
                } else {
                    wait_ns = c_wake * UINT64_C(2) + (xorshift64(&rng) % c_wake);
                }
            } else {
                /* Wide random uniform across [0, 4*c_wake] */
                wait_ns = xorshift64(&rng) % (c_wake * UINT64_C(4) + UINT64_C(1));
            }

            uint64_t on_c = UINT64_C(0);
            uint64_t opt_c = UINT64_C(0);
            uint64_t sys_c = UINT64_C(0);
            zc_ski_rental_eval(c_wake, wait_ns, &on_c, &opt_c, &sys_c);
            assert(on_c <= UINT64_C(2) * opt_c);
            sum_online += on_c;
            sum_opt += opt_c;
            sum_syscalls += sys_c;
        }

        assert(sum_online <= UINT64_C(2) * sum_opt);
        if (regime == 0U) {
            assert(sum_syscalls == UINT64_C(0));
            assert(sum_online == sum_opt);
            burst_traces_verified += UINT64_C(1);
        } else if (regime == 1U) {
            assert(sum_online == UINT64_C(2) * sum_opt);
            tight_traces_verified += UINT64_C(1);
        }
        if (sum_opt > UINT64_C(0)) {
            const uint64_t ratio_x1000 = (sum_online * UINT64_C(1000)) / sum_opt;
            assert(ratio_x1000 <= UINT64_C(2000));
            if (ratio_x1000 > max_ratio_x1000) {
                max_ratio_x1000 = ratio_x1000;
            }
        }
    }

    printf("  calibrated wakeup_cost_ns=%" PRIu64 " ns\n", cal_wake_ns);
    printf("  live burst: 64/64 zero-syscall hits; live idle: 1/1 clean sleep fallback\n");
    printf("  500 traces verified: max competitive ratio=%" PRIu64 ".%03" PRIu64 " (<= 2.000), "
           "burst_traces=%" PRIu64 ", tight_traces=%" PRIu64 "\n",
           max_ratio_x1000 / UINT64_C(1000), max_ratio_x1000 % UINT64_C(1000),
           burst_traces_verified, tight_traces_verified);
}

/* =========================================================================
 * Test 3: Mixed-Priority & Convex-Hull Batch Coalescer (ZcBatchCoalescer)
 * ========================================================================= */

static void test_batch_coalescer(void) {
    printf("[3/4] test_batch_coalescer...\n");

    ZcBatchCoalescer c;
    /* max_batch_pkts=8, max_batch_bytes=4096, max_coalesce_ns=50000, max_ctrl_streak=3 */
    assert(zc_coalescer_init(&c, 8U, 4096U, UINT64_C(50000), 3U));
    assert(zc_coalescer_should_flush(&c, UINT64_C(1000)) == ZC_FLUSH_NONE);
    assert(zc_coalescer_next_deadline_ns(&c) == UINT64_MAX);

    /* 3a. Control-frame immediate priority while data is waiting */
    assert(zc_coalescer_enqueue_data(&c, 512U, UINT64_C(10000)));
    assert(zc_coalescer_should_flush(&c, UINT64_C(10000)) == ZC_FLUSH_NONE);
    assert(zc_coalescer_next_deadline_ns(&c) == UINT64_C(60000));

    assert(zc_coalescer_enqueue_ctrl(&c, 64U, UINT64_C(11000)));
    /* Tropical min selects earlier control deadline (11000 < 60000) */
    assert(zc_coalescer_next_deadline_ns(&c) == UINT64_C(11000));
    assert(zc_coalescer_should_flush(&c, UINT64_C(11000)) == ZC_FLUSH_CTRL_PRIORITY);

    zc_coalescer_mark_flushed(&c, UINT64_C(11000));
    assert(c.ctrl_pkts == 0U);
    assert(c.data_pkts == 1U);       /* data stays coalescing on streak 1 */
    assert(c.ctrl_streak == 1U);
    assert(c.ctrl_flushes == UINT64_C(1));

    /* 3b. Zero starvation of data queue under continuous control load */
    uint64_t t = UINT64_C(12000);
    for (uint32_t k = 0U; k < 20U; ++k) {
        if (c.data_pkts == 0U) {
            assert(zc_coalescer_enqueue_data(&c, 256U, t));
        }
        assert(zc_coalescer_enqueue_ctrl(&c, 64U, t));
        const ZcFlushReason r = zc_coalescer_should_flush(&c, t);
        assert(r == ZC_FLUSH_CTRL_PRIORITY || r == ZC_FLUSH_DEADLINE_REACHED);
        zc_coalescer_mark_flushed(&c, t);
        assert(c.ctrl_streak <= c.max_ctrl_streak);
        t += UINT64_C(500);
    }
    /* Under 20 continuous control packets with max_ctrl_streak=3, data MUST have flushed >= 5 times */
    assert(c.data_flushes >= UINT64_C(5));
    assert(c.flushed_data_pkts >= UINT64_C(5));

    /* 3c. Batch-full flush by packet count */
    assert(zc_coalescer_init(&c, 4U, 65536U, UINT64_C(100000), 3U));
    for (uint32_t i = 0U; i < 3U; ++i) {
        assert(zc_coalescer_enqueue_data(&c, 128U, UINT64_C(1000) + (uint64_t)i * UINT64_C(10)));
        assert(zc_coalescer_should_flush(&c, UINT64_C(1050)) == ZC_FLUSH_NONE);
    }
    assert(zc_coalescer_enqueue_data(&c, 128U, UINT64_C(1060)));
    assert(zc_coalescer_should_flush(&c, UINT64_C(1060)) == ZC_FLUSH_BATCH_FULL);
    zc_coalescer_mark_flushed(&c, UINT64_C(1060));
    assert(c.data_pkts == 0U);
    assert(c.flushed_data_pkts == UINT64_C(4));

    /* 3d. Batch-full flush by byte threshold */
    assert(zc_coalescer_init(&c, 64U, 1024U, UINT64_C(100000), 3U));
    assert(zc_coalescer_enqueue_data(&c, 600U, UINT64_C(2000)));
    assert(zc_coalescer_should_flush(&c, UINT64_C(2000)) == ZC_FLUSH_NONE);
    assert(zc_coalescer_enqueue_data(&c, 500U, UINT64_C(2010)));
    assert(zc_coalescer_should_flush(&c, UINT64_C(2010)) == ZC_FLUSH_BATCH_FULL);
    zc_coalescer_mark_flushed(&c, UINT64_C(2010));
    assert(c.data_bytes == 0U);

    /* 3e. Integer convex-hull deadline & pacing flush (0 floats) */
    assert(zc_coalescer_init(&c, 16U, 65536U, UINT64_C(25000), 3U));
    /* Pace at 100 MB/s = 100,000,000 bytes/sec => 10,000 bytes takes 100,000 ns */
    zc_coalescer_set_pacing(&c, UINT64_C(100000000), UINT64_C(500000));
    assert(zc_coalescer_enqueue_data(&c, 10000U, UINT64_C(500000)));
    assert(zc_coalescer_should_flush(&c, UINT64_C(524999)) == ZC_FLUSH_NONE);
    assert(zc_coalescer_should_flush(&c, UINT64_C(525000)) == ZC_FLUSH_DEADLINE_REACHED);
    zc_coalescer_mark_flushed(&c, UINT64_C(525000));
    /* Next convex pacing release time should be 525000 + 100000 = 625000 ns */
    assert(c.pacer_next_ns == UINT64_C(625000));
    assert(zc_coalescer_enqueue_data(&c, 1000U, UINT64_C(530000)));
    /* Base deadline is 555000, but convex pacer holds until 625000 */
    assert(zc_coalescer_next_deadline_ns(&c) == UINT64_C(625000));
    assert(zc_coalescer_should_flush(&c, UINT64_C(624999)) == ZC_FLUSH_NONE);
    assert(zc_coalescer_should_flush(&c, UINT64_C(625000)) == ZC_FLUSH_DEADLINE_REACHED);

    printf("  control priority, zero-starvation bounded deficit, batch-full, and integer convex deadline PASSED\n");
}

/* =========================================================================
 * Test 4: Farkas Disjoint-Slice, Strided Affine & Zero-Copy IoVec
 * ========================================================================= */

static void test_farkas_disjoint_and_iovec(void) {
    printf("[4/4] test_farkas_disjoint_and_iovec...\n");

    /* 4a. Interval disjointness */
    assert(zc_farkas_intervals_disjoint(0, 64, 64, 128));      /* adjacent disjoint */
    assert(zc_farkas_intervals_disjoint(64, 128, 0, 64));      /* symmetric adjacent */
    assert(zc_farkas_intervals_disjoint(0, 0, 0, 128));        /* empty interval */
    assert(!zc_farkas_intervals_disjoint(0, 65, 64, 128));     /* 1-byte overlap */
    assert(!zc_farkas_intervals_disjoint(10, 20, 10, 20));     /* identical */
    assert(!zc_farkas_intervals_disjoint(0, 100, 20, 30));     /* nested */
    assert(!zc_farkas_intervals_disjoint(20, 10, 30, 40));     /* malformed l > r */

    /* 4b. Strided affine non-aliasing (parity stride=2, RGBX stride=4) */
    assert(zc_farkas_affine_disjoint(2, 0, 1));
    assert(zc_farkas_affine_disjoint(2, 1, 0));
    assert(!zc_farkas_affine_disjoint(2, 0, 0));
    assert(!zc_farkas_affine_disjoint(2, 0, 2));
    assert(!zc_farkas_affine_disjoint(0, 0, 1));
    assert(!zc_farkas_affine_disjoint(-4, 0, 1));

    for (int64_t c1 = 0; c1 < 4; ++c1) {
        for (int64_t c2 = 0; c2 < 4; ++c2) {
            const bool disj = zc_farkas_affine_disjoint(4, c1, c2);
            assert(disj == (c1 != c2));
            if (disj) {
                /* Empirical collision check over i, j in [-20, 20] */
                for (int64_t i = -20; i <= 20; ++i) {
                    for (int64_t j = -20; j <= 20; ++j) {
                        assert((INT64_C(1024) + INT64_C(4) * i + c1) !=
                               (INT64_C(1024) + INT64_C(4) * j + c2));
                    }
                }
            }
        }
    }

    /* 4c. Zero-copy vectored I/O batch certification */
    uint64_t total_bytes = UINT64_C(0);

    /* Ordered disjoint slices (O(K) fast path) */
    const ZcIoSlice ordered_ok[4] = {
        { 0, 64 },
        { 64, 128 },
        { 256, 512 },
        { 1024, 1024 }
    };
    assert(zc_farkas_verify_iovec_batch(ordered_ok, 4U, 4096, &total_bytes));
    assert(total_bytes == UINT64_C(64 + 128 + 512 + 1024));

    /* Unordered disjoint slices (O(K^2) general Farkas path) */
    const ZcIoSlice unordered_ok[4] = {
        { 1024, 512 },
        { 0, 64 },
        { 512, 256 },
        { 64, 128 }
    };
    assert(zc_farkas_verify_iovec_batch(unordered_ok, 4U, 2048, &total_bytes));
    assert(total_bytes == UINT64_C(512 + 64 + 256 + 128));

    /* Overlapping unordered batch -> MUST reject */
    const ZcIoSlice overlap_bad[3] = {
        { 512, 256 },
        { 0, 100 },
        { 700, 100 }
    };
    assert(!zc_farkas_verify_iovec_batch(overlap_bad, 3U, 2048, &total_bytes));

    /* Out-of-bounds & signed-overflow edge cases -> MUST reject cleanly (0 UB) */
    const ZcIoSlice oob_bad[1] = { { 1000, 100 } };
    assert(!zc_farkas_verify_iovec_batch(oob_bad, 1U, 1024, &total_bytes));

    const ZcIoSlice neg_off[1] = { { -1, 16 } };
    assert(!zc_farkas_verify_iovec_batch(neg_off, 1U, 1024, &total_bytes));

    const ZcIoSlice neg_len[1] = { { 0, -4 } };
    assert(!zc_farkas_verify_iovec_batch(neg_len, 1U, 1024, &total_bytes));

    const ZcIoSlice overflow_bad[1] = { { INT64_MAX - INT64_C(4), INT64_C(16) } };
    assert(!zc_farkas_verify_iovec_batch(overflow_bad, 1U, INT64_MAX, &total_bytes));

    /* Empty batch -> valid with 0 bytes */
    assert(zc_farkas_verify_iovec_batch(NULL, 0U, 1024, &total_bytes));
    assert(total_bytes == UINT64_C(0));
    assert(!zc_farkas_verify_iovec_batch(NULL, 1U, 1024, &total_bytes));
    assert(!zc_farkas_verify_iovec_batch(ordered_ok, 4U, -1, &total_bytes));

    printf("  Farkas disjoint intervals, strided affine non-aliasing, and zero-copy iovec PASSED\n");
}

int main(void) {
    printf("=== ZC 3.0 Mathematical Syscall Optimization Layer Test Suite ===\n");
    test_hwclock();
    test_adaptive_poller_2comp();
    test_batch_coalescer();
    test_farkas_disjoint_and_iovec();
    printf("=== ALL 4 SYSCALL-MATH TEST SUITES PASSED ===\n");
    return 0;
}
