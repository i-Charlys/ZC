#ifndef ZCVID_SYSCALL_MATH_H
#define ZCVID_SYSCALL_MATH_H

/**
 * @file zcvid_syscall_math.h
 * @brief ZC 3.0 Mathematical Syscall Optimization Layer.
 *
 * Strictly ISO C11, header-only, zero-malloc (no <stdlib.h>), zero float/double,
 * zero __int128, strict-aliasing safe, UBSan/ASan clean.
 *
 * Formally verified mathematical counterparts in:
 *   - lean4/ZcvidAdaptiveSpinClock.lean (Lean 4.36.0 pure Core)
 *   - python/test_syscall_math.py (exact int / fractions.Fraction audit)
 *
 * Components:
 *   1. ZcHwClock        -- Zero-syscall integer hardware clock (CNTVCT_EL0 / RDTSC)
 *   2. ZcAdaptivePoller -- 2-competitive ski-rental spin-to-sleep poller
 *   3. ZcBatchCoalescer -- Mixed-priority, bounded-deficit, convex-hull integer coalescer
 *   4. ZcFarkasIoVec    -- Farkas disjoint-slice & strided affine zero-copy iovec verifier
 */

#if !defined(_POSIX_C_SOURCE) && !defined(_GNU_SOURCE) && !defined(_WIN32)
#define _POSIX_C_SOURCE 200809L
#endif

#if defined(_WIN32)
#  ifndef WIN32_LEAN_AND_MEAN
#    define WIN32_LEAN_AND_MEAN
#  endif
#  include <windows.h>
#endif

#include <errno.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <time.h>

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * Internal Portable Exact Integer Helpers (Zero float, zero __uint128_t)
 * ========================================================================= */

/**
 * Computes floor((a * b) / 2^shift) with full 128-bit intermediate precision
 * using strictly portable ISO C11 32-bit limbs (zero UB, zero __uint128_t).
 * Precondition: shift < 64.
 */
static inline uint64_t zc_mul_u64_shr_(uint64_t a, uint64_t b, uint32_t shift) {
    const uint64_t mask32 = UINT64_C(0xFFFFFFFF);
    const uint64_t a0 = a & mask32;
    const uint64_t a1 = a >> 32U;
    const uint64_t b0 = b & mask32;
    const uint64_t b1 = b >> 32U;

    const uint64_t p0 = a0 * b0;
    const uint64_t p1 = a0 * b1;
    const uint64_t p2 = a1 * b0;
    const uint64_t p3 = a1 * b1;

    const uint64_t mid = (p0 >> 32U) + (p1 & mask32) + (p2 & mask32);
    const uint64_t lo = (p0 & mask32) | (mid << 32U);
    const uint64_t hi = p3 + (p1 >> 32U) + (p2 >> 32U) + (mid >> 32U);

    if (shift == 0U) {
        return lo;
    }
    return (lo >> shift) | (hi << (64U - shift));
}

/**
 * Portable hardware spin-wait hint (yield on AArch64, pause on x86).
 */
static inline void zc_cpu_relax(void) {
#if defined(_MSC_VER) && !defined(__clang__)
    YieldProcessor();
#elif defined(__aarch64__)
    __asm__ __volatile__("yield" ::: "memory");
#elif defined(__x86_64__) || defined(__i386__)
    __asm__ __volatile__("pause" ::: "memory");
#else
    (void)0;
#endif
}

/**
 * Fallback OS monotonic timestamp in nanoseconds (QueryPerformanceCounter on Win32,
 * clock_gettime(CLOCK_MONOTONIC) on POSIX).
 */
static inline uint64_t zc_os_monotonic_ns(void) {
#if defined(_WIN32)
    LARGE_INTEGER freq;
    LARGE_INTEGER cnt;
    if (!QueryPerformanceFrequency(&freq) || freq.QuadPart <= 0 ||
        !QueryPerformanceCounter(&cnt) || cnt.QuadPart < 0) {
        return UINT64_C(0);
    }
    const uint64_t f = (uint64_t)freq.QuadPart;
    const uint64_t c = (uint64_t)cnt.QuadPart;
    return (c / f) * UINT64_C(1000000000) + ((c % f) * UINT64_C(1000000000)) / f;
#else
    struct timespec ts;
    ts.tv_sec = 0;
    ts.tv_nsec = 0;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) {
        return UINT64_C(0);
    }
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
#endif
}

/**
 * Tropical addition (branchless integer min) matching Lean `tropicalMin`.
 */
static inline uint64_t zc_tropical_min_u64(uint64_t a, uint64_t b) {
    return (a < b) ? a : b;
}

/* =========================================================================
 * Component 1: Zero-Syscall Hardware Clock (ZcHwClock)
 * Backed by Lean Theorem 2 (`hwclock_monotone`, `hwclock_enclosure`).
 * ========================================================================= */

#define ZC_HWCLOCK_MODE_FALLBACK 0U
#define ZC_HWCLOCK_MODE_AARCH64  1U
#define ZC_HWCLOCK_MODE_X86_64   2U

typedef struct {
    uint64_t freq_hz;
    uint64_t mult;
    uint64_t base_ticks;
    uint64_t base_ns;
    uint32_t shift;
    uint32_t mode;
} ZcHwClock;

/**
 * Reads the raw hardware cycle/counter register with 0 syscalls on AArch64 and x86-64.
 */
static inline uint64_t zc_hwclock_read_ticks(void) {
#if defined(__aarch64__)
    uint64_t v = 0U;
    __asm__ __volatile__("mrs %0, cntvct_el0" : "=r"(v));
    return v;
#elif defined(__x86_64__)
    uint32_t lo = 0U;
    uint32_t hi = 0U;
    __asm__ __volatile__("rdtsc" : "=a"(lo), "=d"(hi) :: "memory");
    return ((uint64_t)hi << 32U) | (uint64_t)lo;
#else
    return zc_os_monotonic_ns();
#endif
}

/**
 * Computes exact integer calibration parameters (mult, shift) matching Lean Theorem 2:
 *   shift = max { s <= 32 | 1000000000 * 2^s <= UINT64_MAX }
 *   mult  = floor((1000000000 * 2^shift) / freq_hz)
 * Returns true on success (freq_hz > 0), false otherwise.
 */
static inline bool zc_hwclock_calibrate_params(uint64_t freq_hz,
                                               uint64_t *out_mult,
                                               uint32_t *out_shift) {
    if (freq_hz == UINT64_C(0) || out_mult == NULL || out_shift == NULL) {
        return false;
    }
    uint32_t shift = 0U;
    for (uint32_t s = 32U; s > 0U; --s) {
        if (UINT64_C(1000000000) <= (UINT64_MAX >> s)) {
            shift = s;
            break;
        }
    }
    const uint64_t numer = UINT64_C(1000000000) << shift;
    *out_mult = numer / freq_hz;
    *out_shift = shift;
    return true;
}

/**
 * Converts a tick delta to nanoseconds via exact integer multiply-shift:
 *   ticksToNs(mult, shift, ticks) = floor((ticks * mult) / 2^shift)
 * Zero syscalls, zero floats, zero runtime division.
 */
static inline uint64_t zc_hwclock_ticks_to_ns(const ZcHwClock *clk, uint64_t ticks) {
    if (clk == NULL) {
        return UINT64_C(0);
    }
    if (clk->mode == ZC_HWCLOCK_MODE_FALLBACK) {
        return ticks;
    }
    return zc_mul_u64_shr_(ticks, clk->mult, clk->shift);
}

/**
 * Initializes ZcHwClock once in the Control Plane.
 * - AArch64: reads CNTFRQ_EL0 directly (0 syscalls for freq discovery).
 * - x86-64: calibrates RDTSC frequency once over ~10 ms against CLOCK_MONOTONIC.
 * - Fallback: uses CLOCK_MONOTONIC directly.
 */
static inline bool zc_hwclock_init(ZcHwClock *clk) {
    if (clk == NULL) {
        return false;
    }
    clk->freq_hz = UINT64_C(0);
    clk->mult = UINT64_C(1);
    clk->base_ticks = UINT64_C(0);
    clk->base_ns = UINT64_C(0);
    clk->shift = 0U;
    clk->mode = ZC_HWCLOCK_MODE_FALLBACK;

#if defined(__aarch64__)
    {
        uint64_t freq = UINT64_C(0);
        __asm__ __volatile__("mrs %0, cntfrq_el0" : "=r"(freq));
        if (freq > UINT64_C(0) && zc_hwclock_calibrate_params(freq, &clk->mult, &clk->shift)) {
            clk->freq_hz = freq;
            clk->base_ns = zc_os_monotonic_ns();
            clk->base_ticks = zc_hwclock_read_ticks();
            clk->mode = ZC_HWCLOCK_MODE_AARCH64;
            return true;
        }
    }
#elif defined(__x86_64__)
    {
        const uint64_t ns0 = zc_os_monotonic_ns();
        const uint64_t t0 = zc_hwclock_read_ticks();
#if defined(_WIN32)
        Sleep(10U);
#else
        struct timespec req;
        req.tv_sec = 0;
        req.tv_nsec = 10000000L; /* 10 ms one-time Control Plane calibration */
        while (nanosleep(&req, &req) == -1 && errno == EINTR) {
            /* retry remaining interval */
        }
#endif
        const uint64_t ns1 = zc_os_monotonic_ns();
        const uint64_t t1 = zc_hwclock_read_ticks();
        if (ns1 > ns0 && t1 > t0) {
            const uint64_t dt_ns = ns1 - ns0;
            const uint64_t dt_ticks = t1 - t0;
            /* Compute freq_hz = (dt_ticks * 1e9) / dt_ns safely via 64-bit limbs or scaling */
            const uint64_t q = dt_ticks / dt_ns;
            const uint64_t r = dt_ticks % dt_ns;
            const uint64_t freq = q * UINT64_C(1000000000) + (r * UINT64_C(1000000000)) / dt_ns;
            if (freq > UINT64_C(0) && zc_hwclock_calibrate_params(freq, &clk->mult, &clk->shift)) {
                clk->freq_hz = freq;
                clk->base_ns = ns1;
                clk->base_ticks = t1;
                clk->mode = ZC_HWCLOCK_MODE_X86_64;
                return true;
            }
        }
    }
#endif

    clk->freq_hz = UINT64_C(1000000000);
    clk->mult = UINT64_C(1);
    clk->shift = 0U;
    clk->base_ns = zc_os_monotonic_ns();
    clk->base_ticks = clk->base_ns;
    clk->mode = ZC_HWCLOCK_MODE_FALLBACK;
    return true;
}

/**
 * Hot-path zero-syscall monotonic clock in nanoseconds.
 * Backed by Lean Theorem 2 (`hwclock_monotone` & `hwclock_enclosure`).
 */
static inline uint64_t zc_hwclock_now_ns(const ZcHwClock *clk) {
    if (clk == NULL || clk->mode == ZC_HWCLOCK_MODE_FALLBACK) {
        return zc_os_monotonic_ns();
    }
    const uint64_t raw = zc_hwclock_read_ticks();
    const uint64_t delta_ticks = (raw >= clk->base_ticks) ? (raw - clk->base_ticks) : UINT64_C(0);
    return clk->base_ns + zc_mul_u64_shr_(delta_ticks, clk->mult, clk->shift);
}

/* =========================================================================
 * Component 2: 2-Competitive Adaptive Spin-to-Sleep Poller (ZcAdaptivePoller)
 * Backed by Lean Theorem 1 (`spin_sleep_two_competitive`,
 * `spin_sleep_burst_zero_syscalls`, `spin_sleep_tight_at_threshold`).
 * ========================================================================= */

#define ZC_POLL_MIN_WAKEUP_NS UINT64_C(1000)    /*   1 us lower clamp */
#define ZC_POLL_MAX_WAKEUP_NS UINT64_C(200000)  /* 200 us upper clamp */

typedef struct {
    const ZcHwClock *clk;
    uint64_t wakeup_cost_ns;
    uint64_t zero_syscall_hits;
    uint64_t sleep_fallbacks;
    uint64_t total_spin_ns;
    uint64_t total_waits;
} ZcAdaptivePoller;

/**
 * Exact ski-rental cost evaluator matching Lean Theorem 1 definitions.
 */
static inline void zc_ski_rental_eval(uint64_t c_wake,
                                      uint64_t wait_ns,
                                      uint64_t *out_online_cost,
                                      uint64_t *out_opt_cost,
                                      uint64_t *out_syscalls) {
    const bool burst = (wait_ns <= c_wake);
    const uint64_t online = burst ? wait_ns : (c_wake + c_wake);
    const uint64_t opt = (wait_ns < c_wake) ? wait_ns : c_wake;
    const uint64_t syscalls = burst ? UINT64_C(0) : UINT64_C(1);
    if (out_online_cost != NULL) {
        *out_online_cost = online;
    }
    if (out_opt_cost != NULL) {
        *out_opt_cost = opt;
    }
    if (out_syscalls != NULL) {
        *out_syscalls = syscalls;
    }
}

/**
 * One-time Control Plane helper measuring a real minimal kernel sleep/wakeup
 * round-trip (via minimal nanosleep) and clamping to [1 us, 200 us].
 */
static inline uint64_t zc_adaptive_poller_calibrate_wakeup_ns(const ZcHwClock *clk) {
    uint64_t samples[5];
    for (size_t i = 0U; i < 5U; ++i) {
        const uint64_t t0 = zc_hwclock_now_ns(clk);
#if defined(_WIN32)
        Sleep(1U);
#else
        struct timespec req;
        req.tv_sec = 0;
        req.tv_nsec = 1L;
        while (nanosleep(&req, &req) == -1 && errno == EINTR) {
            /* retry */
        }
#endif
        const uint64_t t1 = zc_hwclock_now_ns(clk);
        samples[i] = (t1 >= t0) ? (t1 - t0) : ZC_POLL_MIN_WAKEUP_NS;
    }
    /* Insertion sort 5 samples (zero malloc) and pick median samples[2]. */
    for (size_t i = 1U; i < 5U; ++i) {
        const uint64_t key = samples[i];
        size_t j = i;
        while (j > 0U && samples[j - 1U] > key) {
            samples[j] = samples[j - 1U];
            --j;
        }
        samples[j] = key;
    }
    uint64_t med = samples[2];
    if (med < ZC_POLL_MIN_WAKEUP_NS) {
        med = ZC_POLL_MIN_WAKEUP_NS;
    } else if (med > ZC_POLL_MAX_WAKEUP_NS) {
        med = ZC_POLL_MAX_WAKEUP_NS;
    }
    return med;
}

static inline bool zc_adaptive_poller_init(ZcAdaptivePoller *p,
                                           const ZcHwClock *clk,
                                           uint64_t wakeup_cost_ns) {
    if (p == NULL || clk == NULL) {
        return false;
    }
    p->clk = clk;
    p->wakeup_cost_ns = wakeup_cost_ns;
    p->zero_syscall_hits = UINT64_C(0);
    p->sleep_fallbacks = UINT64_C(0);
    p->total_spin_ns = UINT64_C(0);
    p->total_waits = UINT64_C(0);
    return true;
}

/**
 * 2-competitive spin-to-sleep wait:
 *   - Calls try_fn(ctx) in a tight hardware-yield spin loop up to wakeup_cost_ns.
 *   - If try_fn(ctx) returns true within wakeup_cost_ns:
 *       0 sleep syscalls, increments zero_syscall_hits, returns true.
 *   - Once elapsed >= wakeup_cost_ns:
 *       increments sleep_fallbacks, invokes sleep_fn(ctx) once (if non-NULL), returns false.
 */
static inline bool zc_adaptive_poll_wait(ZcAdaptivePoller *p,
                                         bool (*try_fn)(void *ctx),
                                         void *ctx,
                                         void (*sleep_fn)(void *ctx)) {
    if (p == NULL || try_fn == NULL) {
        return false;
    }
    p->total_waits += UINT64_C(1);

    /* Fast path: immediate hit incurs 0 clock reads and 0 syscalls. */
    if (try_fn(ctx)) {
        p->zero_syscall_hits += UINT64_C(1);
        return true;
    }

    const uint64_t start_ns = zc_hwclock_now_ns(p->clk);
    for (;;) {
        const uint64_t now_ns = zc_hwclock_now_ns(p->clk);
        const uint64_t elapsed = (now_ns >= start_ns) ? (now_ns - start_ns) : UINT64_C(0);
        if (elapsed >= p->wakeup_cost_ns) {
            p->total_spin_ns += elapsed;
            p->sleep_fallbacks += UINT64_C(1);
            if (sleep_fn != NULL) {
                sleep_fn(ctx);
            }
            return false;
        }
        zc_cpu_relax();
        if (try_fn(ctx)) {
            const uint64_t hit_ns = zc_hwclock_now_ns(p->clk);
            p->total_spin_ns += (hit_ns >= start_ns) ? (hit_ns - start_ns) : elapsed;
            p->zero_syscall_hits += UINT64_C(1);
            return true;
        }
    }
}

/* =========================================================================
 * Component 3: Mixed-Priority & Convex-Hull Batch Coalescer (ZcBatchCoalescer)
 * Pure integer (0 floats), tropical min deadline selection, zero starvation.
 * ========================================================================= */

typedef enum {
    ZC_FLUSH_NONE = 0,
    ZC_FLUSH_CTRL_PRIORITY = 1,
    ZC_FLUSH_BATCH_FULL = 2,
    ZC_FLUSH_DEADLINE_REACHED = 3
} ZcFlushReason;

typedef struct {
    /* Configuration */
    uint32_t max_batch_pkts;
    uint32_t max_batch_bytes;
    uint64_t max_coalesce_ns;
    uint64_t ctrl_deadline_ns;
    uint32_t max_ctrl_streak;
    uint32_t _pad0;

    /* Integer convex-hull pacing state (0 floats) */
    uint64_t rate_bytes_per_sec;
    uint64_t pacer_next_ns;

    /* Queued state */
    uint32_t ctrl_pkts;
    uint32_t ctrl_bytes;
    uint32_t data_pkts;
    uint32_t data_bytes;
    uint64_t first_ctrl_ns;
    uint64_t first_data_ns;

    /* Bounded data deficit & anti-starvation counters */
    uint32_t ctrl_streak;
    uint32_t _pad1;
    uint64_t data_deficit_bytes;

    /* Telemetry */
    uint64_t total_flushes;
    uint64_t ctrl_flushes;
    uint64_t data_flushes;
    uint64_t flushed_ctrl_pkts;
    uint64_t flushed_data_pkts;
} ZcBatchCoalescer;

static inline bool zc_coalescer_init(ZcBatchCoalescer *c,
                                     uint32_t max_batch_pkts,
                                     uint32_t max_batch_bytes,
                                     uint64_t max_coalesce_ns,
                                     uint32_t max_ctrl_streak) {
    if (c == NULL || max_batch_pkts == 0U || max_batch_bytes == 0U || max_ctrl_streak == 0U) {
        return false;
    }
    c->max_batch_pkts = max_batch_pkts;
    c->max_batch_bytes = max_batch_bytes;
    c->max_coalesce_ns = max_coalesce_ns;
    c->ctrl_deadline_ns = UINT64_C(0);
    c->max_ctrl_streak = max_ctrl_streak;
    c->_pad0 = 0U;

    c->rate_bytes_per_sec = UINT64_C(0);
    c->pacer_next_ns = UINT64_C(0);

    c->ctrl_pkts = 0U;
    c->ctrl_bytes = 0U;
    c->data_pkts = 0U;
    c->data_bytes = 0U;
    c->first_ctrl_ns = UINT64_C(0);
    c->first_data_ns = UINT64_C(0);

    c->ctrl_streak = 0U;
    c->_pad1 = 0U;
    c->data_deficit_bytes = UINT64_C(0);

    c->total_flushes = UINT64_C(0);
    c->ctrl_flushes = UINT64_C(0);
    c->data_flushes = UINT64_C(0);
    c->flushed_ctrl_pkts = UINT64_C(0);
    c->flushed_data_pkts = UINT64_C(0);
    return true;
}

static inline void zc_coalescer_set_pacing(ZcBatchCoalescer *c,
                                           uint64_t rate_bytes_per_sec,
                                           uint64_t now_ns) {
    if (c == NULL) {
        return;
    }
    c->rate_bytes_per_sec = rate_bytes_per_sec;
    c->pacer_next_ns = now_ns;
}

static inline bool zc_coalescer_enqueue_ctrl(ZcBatchCoalescer *c,
                                             uint32_t bytes,
                                             uint64_t now_ns) {
    if (c == NULL || bytes == 0U) {
        return false;
    }
    if (c->ctrl_pkts == UINT32_MAX || (UINT32_MAX - c->ctrl_bytes) < bytes) {
        return false;
    }
    if (c->ctrl_pkts == 0U) {
        c->first_ctrl_ns = now_ns;
    }
    c->ctrl_pkts += 1U;
    c->ctrl_bytes += bytes;
    return true;
}

static inline bool zc_coalescer_enqueue_data(ZcBatchCoalescer *c,
                                             uint32_t bytes,
                                             uint64_t now_ns) {
    if (c == NULL || bytes == 0U) {
        return false;
    }
    if (c->data_pkts == UINT32_MAX || (UINT32_MAX - c->data_bytes) < bytes) {
        return false;
    }
    if (c->data_pkts == 0U) {
        c->first_data_ns = now_ns;
    }
    c->data_pkts += 1U;
    c->data_bytes += bytes;
    return true;
}

/**
 * Computes the next flush deadline in nanoseconds using branchless tropical min
 * across control and data deadlines, respecting convex-hull pacing for data.
 */
static inline uint64_t zc_coalescer_next_deadline_ns(const ZcBatchCoalescer *c) {
    if (c == NULL) {
        return UINT64_MAX;
    }
    uint64_t ctrl_dl = UINT64_MAX;
    if (c->ctrl_pkts > 0U) {
        ctrl_dl = (UINT64_MAX - c->first_ctrl_ns < c->ctrl_deadline_ns)
                      ? UINT64_MAX
                      : (c->first_ctrl_ns + c->ctrl_deadline_ns);
    }

    uint64_t data_dl = UINT64_MAX;
    if (c->data_pkts > 0U) {
        if (c->ctrl_streak >= c->max_ctrl_streak) {
            /* Starvation guard: data deadline becomes immediate. */
            data_dl = c->first_data_ns;
        } else {
            const uint64_t base_dl = (UINT64_MAX - c->first_data_ns < c->max_coalesce_ns)
                                         ? UINT64_MAX
                                         : (c->first_data_ns + c->max_coalesce_ns);
            /* Convex-hull lower envelope pacing: release no earlier than pacer_next_ns
               when pacing is active, bounded above by base_dl if base_dl >= pacer_next_ns. */
            if (c->rate_bytes_per_sec > UINT64_C(0) && c->pacer_next_ns > base_dl) {
                data_dl = c->pacer_next_ns;
            } else {
                data_dl = base_dl;
            }
        }
    }

    return zc_tropical_min_u64(ctrl_dl, data_dl);
}

/**
 * Evaluates whether the coalescer should flush at `now_ns` and why.
 */
static inline ZcFlushReason zc_coalescer_should_flush(const ZcBatchCoalescer *c,
                                                      uint64_t now_ns) {
    if (c == NULL || (c->ctrl_pkts == 0U && c->data_pkts == 0U)) {
        return ZC_FLUSH_NONE;
    }

    const uint64_t total_pkts = (uint64_t)c->ctrl_pkts + (uint64_t)c->data_pkts;
    const uint64_t total_bytes = (uint64_t)c->ctrl_bytes + (uint64_t)c->data_bytes;

    /* 1. Anti-starvation data deficit guard: after max_ctrl_streak control-only
          flushes while data is waiting, data MUST be flushed immediately. */
    if (c->data_pkts > 0U && c->ctrl_streak >= c->max_ctrl_streak) {
        return ZC_FLUSH_DEADLINE_REACHED;
    }

    /* 2. Control-frame immediate priority (with bounded data deficit). */
    if (c->ctrl_pkts > 0U) {
        return ZC_FLUSH_CTRL_PRIORITY;
    }

    /* 3. Batch-full threshold (packet count or byte volume). */
    if (total_pkts >= (uint64_t)c->max_batch_pkts ||
        total_bytes >= (uint64_t)c->max_batch_bytes) {
        return ZC_FLUSH_BATCH_FULL;
    }

    /* 4. Tropical min convex deadline reached. */
    if (now_ns >= zc_coalescer_next_deadline_ns(c)) {
        return ZC_FLUSH_DEADLINE_REACHED;
    }

    return ZC_FLUSH_NONE;
}

/**
 * Marks a flush completed at `now_ns`.
 * - Under pure control-priority flush (with `ctrl_streak < max_ctrl_streak` and
 *   data still below batch/deadline limits), flushes control frames immediately
 *   and increments `ctrl_streak` so data keeps coalescing without starving.
 * - Otherwise flushes all queued control + data frames and resets `ctrl_streak = 0`.
 */
static inline void zc_coalescer_mark_flushed(ZcBatchCoalescer *c, uint64_t now_ns) {
    if (c == NULL || (c->ctrl_pkts == 0U && c->data_pkts == 0U)) {
        return;
    }

    const uint64_t total_pkts = (uint64_t)c->ctrl_pkts + (uint64_t)c->data_pkts;
    const uint64_t total_bytes = (uint64_t)c->ctrl_bytes + (uint64_t)c->data_bytes;
    const bool batch_full = (total_pkts >= (uint64_t)c->max_batch_pkts) ||
                            (total_bytes >= (uint64_t)c->max_batch_bytes);
    const bool data_starved = (c->data_pkts > 0U) && (c->ctrl_streak >= c->max_ctrl_streak);
    const uint64_t data_base_dl = (c->data_pkts > 0U)
                                      ? ((UINT64_MAX - c->first_data_ns < c->max_coalesce_ns)
                                             ? UINT64_MAX
                                             : (c->first_data_ns + c->max_coalesce_ns))
                                      : UINT64_MAX;
    const bool data_dl_hit = (c->data_pkts > 0U) && (now_ns >= data_base_dl);

    const bool ctrl_only = (c->ctrl_pkts > 0U) && (c->data_pkts > 0U) &&
                           !data_starved && !batch_full && !data_dl_hit;

    uint64_t flushed_bytes = UINT64_C(0);

    if (ctrl_only) {
        flushed_bytes = (uint64_t)c->ctrl_bytes;
        c->flushed_ctrl_pkts += (uint64_t)c->ctrl_pkts;
        c->ctrl_flushes += UINT64_C(1);
        c->ctrl_pkts = 0U;
        c->ctrl_bytes = 0U;
        c->first_ctrl_ns = UINT64_C(0);
        c->ctrl_streak += 1U;
        c->data_deficit_bytes += (uint64_t)c->data_bytes;
    } else {
        flushed_bytes = total_bytes;
        if (c->ctrl_pkts > 0U) {
            c->flushed_ctrl_pkts += (uint64_t)c->ctrl_pkts;
            c->ctrl_flushes += UINT64_C(1);
            c->ctrl_pkts = 0U;
            c->ctrl_bytes = 0U;
            c->first_ctrl_ns = UINT64_C(0);
        }
        if (c->data_pkts > 0U) {
            c->flushed_data_pkts += (uint64_t)c->data_pkts;
            c->data_flushes += UINT64_C(1);
            c->data_pkts = 0U;
            c->data_bytes = 0U;
            c->first_data_ns = UINT64_C(0);
        }
        c->ctrl_streak = 0U;
        c->data_deficit_bytes = UINT64_C(0);
    }

    c->total_flushes += UINT64_C(1);

    /* Integer convex-hull pacer update: advance pacer_next_ns by ceil(flushed_bytes * 1e9 / rate). */
    if (c->rate_bytes_per_sec > UINT64_C(0) && flushed_bytes > UINT64_C(0)) {
        const uint64_t rate = c->rate_bytes_per_sec;
        const uint64_t q = flushed_bytes / rate;
        const uint64_t r = flushed_bytes % rate;
        /* r <= flushed_bytes <= 2*UINT32_MAX < 2^33, so r * 1e9 < 2^63 (zero overflow). */
        const uint64_t r_ns = r * UINT64_C(1000000000);
        const uint64_t rem_tx_ns = (r_ns / rate) + ((r_ns % rate != UINT64_C(0)) ? UINT64_C(1) : UINT64_C(0));
        const uint64_t tx_ns = q * UINT64_C(1000000000) + rem_tx_ns;
        const uint64_t base_t = (now_ns > c->pacer_next_ns) ? now_ns : c->pacer_next_ns;
        c->pacer_next_ns = (UINT64_MAX - base_t < tx_ns) ? UINT64_MAX : (base_t + tx_ns);
    }
}

/* =========================================================================
 * Component 4: Farkas Disjoint-Slice & Zero-Copy Vectored I/O (ZcFarkasIoVec)
 * Backed by Lean Theorem 3 (`farkas_disjoint_intervals`,
 * `farkas_disjoint_affine_stride`, `iovec_coalesce_total_bytes`,
 * `iovec_coalesce_chain_le_cap`).
 * ========================================================================= */

typedef struct {
    int64_t offset;
    int64_t length;
} ZcIoSlice;

/**
 * Exact Farkas certificate check for half-open integer intervals [l1, r1) and [l2, r2).
 * Rejects malformed intervals (l > r). Empty intervals (l == r) are disjoint from all valid ones.
 */
static inline bool zc_farkas_intervals_disjoint(int64_t l1, int64_t r1,
                                                int64_t l2, int64_t r2) {
    if (l1 > r1 || l2 > r2) {
        return false;
    }
    if (l1 == r1 || l2 == r2) {
        return true;
    }
    return (r1 <= l2) || (r2 <= l1);
}

/**
 * Exact Farkas non-aliasing certificate for strided affine lanes:
 *   base + stride * i + off1  !=  base + stride * j + off2   for ALL i, j in Z
 * Matches Lean Theorem `farkas_disjoint_affine_stride` verbatim.
 */
static inline bool zc_farkas_affine_disjoint(int64_t stride,
                                             int64_t off1,
                                             int64_t off2) {
    return (stride > INT64_C(0)) &&
           (off1 >= INT64_C(0)) && (off1 < stride) &&
           (off2 >= INT64_C(0)) && (off2 < stride) &&
           (off1 != off2);
}

/**
 * Certifies a batch of K slices for zero-copy vectored I/O (iovec / ZcUmemDesc[K]):
 *   1. Every slice satisfies 0 <= offset <= offset + length <= buf_cap (overflow-safe).
 *   2. Slices are pairwise disjoint (O(K) fast path if ordered, O(K^2) general check).
 *   3. Computes exact total byte count <= (uint64_t)buf_cap.
 */
static inline bool zc_farkas_verify_iovec_batch(const ZcIoSlice *slices,
                                                uint32_t count,
                                                int64_t buf_cap,
                                                uint64_t *out_total_bytes) {
    if (buf_cap < INT64_C(0)) {
        return false;
    }
    if (count == 0U) {
        if (out_total_bytes != NULL) {
            *out_total_bytes = UINT64_C(0);
        }
        return true;
    }
    if (slices == NULL) {
        return false;
    }

    uint64_t total = UINT64_C(0);
    bool ordered_disjoint = true;
    int64_t prev_end = INT64_C(0);

    for (uint32_t i = 0U; i < count; ++i) {
        const int64_t off = slices[i].offset;
        const int64_t len = slices[i].length;
        if (off < INT64_C(0) || len < INT64_C(0) ||
            off > buf_cap || len > (buf_cap - off)) {
            return false;
        }
        if (i > 0U && prev_end > off) {
            ordered_disjoint = false;
        }
        prev_end = off + len;
        total += (uint64_t)len;
    }

    if (!ordered_disjoint) {
        for (uint32_t i = 0U; i < count; ++i) {
            const int64_t l1 = slices[i].offset;
            const int64_t r1 = l1 + slices[i].length;
            for (uint32_t j = i + 1U; j < count; ++j) {
                const int64_t l2 = slices[j].offset;
                const int64_t r2 = l2 + slices[j].length;
                if (!zc_farkas_intervals_disjoint(l1, r1, l2, r2)) {
                    return false;
                }
            }
        }
    }

    if (total > (uint64_t)buf_cap) {
        return false;
    }
    if (out_total_bytes != NULL) {
        *out_total_bytes = total;
    }
    return true;
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_SYSCALL_MATH_H */
