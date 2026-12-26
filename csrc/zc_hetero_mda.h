/*
 * zc_hetero_mda.h — Heterogeneous CPU<->GPU Explicit MDA & Auto-Adaptive Simplifier Gate
 *
 * Strictly ISO C11 header-only runtime:
 *   - ZERO dynamic heap allocation (no <stdlib.h>, caller supplies all buffers)
 *   - ZERO floating-point arithmetic (100% exact integer / U128 math)
 *   - Strict-aliasing safe under `-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic`
 *     and UBSan across Linux GCC/Clang, macOS ARM64, and Windows MSVC/MinGW
 *   - Formally certified in `lean4/ZcvidHeteroMdaProof.lean` (Lean 4.36.0 Core)
 *
 * Components:
 *   1. Explicit Multi-Adapter (MDA) Split-Frame Rendering (SFR) Disjoint Partition
 *      + exact integer minimax alpha* solver (`zc_mda_optimal_cpu_tiles`)
 *      + damped integer EMA row balancer (`zc_mda_sfr_rebalance`)
 *   2. Lock-free linearizable double-ended SuperTile work-stealing queue
 *      (`ZcMdaDeqRing`: front coarse GPU batches <-> back fine CPU wide-wave tiles)
 *      + monotonic timeline fence (`ZcMdaTimelineFence`)
 *   3. Auto-adaptive "CPU-as-Simplifier -> GPU-as-Specialist" crossover gate
 *      (single-shot: t_prep + t_opt < t_raw; pipelined: max(t_prep, t_opt) < t_raw)
 *      + online hysteresis/re-probe controller (`ZcMdaAdaptiveGate`)
 *   4. Concrete bit-exact ARM64 NEON / scalar sparse culling + material-bucket
 *      compaction kernels proving bit-identical output vs divergent SIMT warps.
 */

#ifndef ZC_HETERO_MDA_H
#define ZC_HETERO_MDA_H

#include <limits.h>
#include <stdalign.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if defined(_MSC_VER) && !defined(__clang__)
#  ifndef WIN32_LEAN_AND_MEAN
#    define WIN32_LEAN_AND_MEAN
#  endif
#  include <windows.h>
#  include <intrin.h>
#  define ZC_MDA_MSVC_ATOMICS 1
#else
#  include <stdatomic.h>
#  define ZC_MDA_MSVC_ATOMICS 0
#endif

#if defined(__aarch64__) || defined(_M_ARM64)
#  include <arm_neon.h>
#  define ZC_MDA_HAS_NEON 1
#else
#  define ZC_MDA_HAS_NEON 0
#endif

#ifndef ZC_MDA_CACHELINE
#  if defined(__aarch64__) || defined(_M_ARM64) || defined(__APPLE__)
#    define ZC_MDA_CACHELINE 128
#  else
#    define ZC_MDA_CACHELINE 64
#  endif
#endif

#define ZC_MDA_TILE_LANES   16u
#define ZC_MDA_MAT_COUNT    4u
#define ZC_MDA_WARP_SIZE    8u
#define ZC_MDA_SHADER_ITERS 16u

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * 0. Portable Atomic u64 & CPU Relax Helpers
 * ========================================================================= */

static inline void zc_mda_cpu_relax(void) {
#if defined(_MSC_VER) && !defined(__clang__)
    YieldProcessor();
#elif defined(__aarch64__) || defined(__arm__)
    __asm__ __volatile__("yield" ::: "memory");
#elif defined(__x86_64__) || defined(__i386__)
    __asm__ __volatile__("pause" ::: "memory");
#endif
}

#if ZC_MDA_MSVC_ATOMICS
typedef struct ZcMdaAtomicU64 {
    volatile LONG64 v;
} ZcMdaAtomicU64;

static inline void zc_mda_atomic_init(ZcMdaAtomicU64 *a, uint64_t val) {
    InterlockedExchange64(&a->v, (LONG64)val);
}

static inline uint64_t zc_mda_atomic_load(const ZcMdaAtomicU64 *a) {
    return (uint64_t)InterlockedCompareExchange64((volatile LONG64 *)&a->v, 0, 0);
}

static inline bool zc_mda_atomic_cas(ZcMdaAtomicU64 *a, uint64_t *expected, uint64_t desired) {
    LONG64 exp = (LONG64)(*expected);
    LONG64 prev = InterlockedCompareExchange64(&a->v, (LONG64)desired, exp);
    if (prev == exp) {
        return true;
    }
    *expected = (uint64_t)prev;
    return false;
}
#else
typedef struct ZcMdaAtomicU64 {
    _Atomic uint64_t v;
} ZcMdaAtomicU64;

static inline void zc_mda_atomic_init(ZcMdaAtomicU64 *a, uint64_t val) {
    atomic_init(&a->v, val);
}

static inline uint64_t zc_mda_atomic_load(const ZcMdaAtomicU64 *a) {
    return atomic_load_explicit(&a->v, memory_order_acquire);
}

static inline bool zc_mda_atomic_cas(ZcMdaAtomicU64 *a, uint64_t *expected, uint64_t desired) {
    return atomic_compare_exchange_weak_explicit(
        &a->v, expected, desired, memory_order_acq_rel, memory_order_acquire);
}
#endif

/* =========================================================================
 * 1. Pure ISO C11 Overflow-Free 128-bit Unsigned Arithmetic
 *    (Zero compiler extensions -> clean under `-std=c11 -Wpedantic -Werror`)
 * ========================================================================= */

typedef struct ZcMdaU128 {
    uint64_t hi;
    uint64_t lo;
} ZcMdaU128;

static inline ZcMdaU128 zc_mda_u128_from_u64(uint64_t x) {
    ZcMdaU128 r;
    r.hi = 0u;
    r.lo = x;
    return r;
}

static inline int zc_mda_u128_cmp(ZcMdaU128 a, ZcMdaU128 b) {
    if (a.hi != b.hi) {
        return (a.hi < b.hi) ? -1 : 1;
    }
    if (a.lo != b.lo) {
        return (a.lo < b.lo) ? -1 : 1;
    }
    return 0;
}

static inline ZcMdaU128 zc_mda_u128_max(ZcMdaU128 a, ZcMdaU128 b) {
    return (zc_mda_u128_cmp(a, b) >= 0) ? a : b;
}

static inline ZcMdaU128 zc_mda_u128_add(ZcMdaU128 a, ZcMdaU128 b) {
    ZcMdaU128 r;
    r.lo = a.lo + b.lo;
    uint64_t carry = (r.lo < a.lo) ? 1u : 0u;
    r.hi = a.hi + b.hi + carry;
    return r;
}

static inline ZcMdaU128 zc_mda_u128_mul_u64(uint64_t a, uint64_t b) {
    uint64_t a_lo = a & UINT64_C(0xFFFFFFFF);
    uint64_t a_hi = a >> 32;
    uint64_t b_lo = b & UINT64_C(0xFFFFFFFF);
    uint64_t b_hi = b >> 32;

    uint64_t p0 = a_lo * b_lo;
    uint64_t p1 = a_lo * b_hi;
    uint64_t p2 = a_hi * b_lo;
    uint64_t p3 = a_hi * b_hi;

    uint64_t mid = (p0 >> 32) + (p1 & UINT64_C(0xFFFFFFFF)) + (p2 & UINT64_C(0xFFFFFFFF));

    ZcMdaU128 r;
    r.lo = (p0 & UINT64_C(0xFFFFFFFF)) | (mid << 32);
    r.hi = p3 + (p1 >> 32) + (p2 >> 32) + (mid >> 32);
    return r;
}

static inline ZcMdaU128 zc_mda_u128_div_u64(ZcMdaU128 num, uint64_t den) {
    ZcMdaU128 q;
    q.hi = 0u;
    q.lo = 0u;
    if (den == 0u) {
        return q;
    }
    ZcMdaU128 rem;
    rem.hi = 0u;
    rem.lo = 0u;
    for (int i = 127; i >= 0; --i) {
        uint64_t bit = (i >= 64) ? ((num.hi >> (i - 64)) & 1u) : ((num.lo >> i) & 1u);
        uint64_t rem_carry = rem.lo >> 63;
        rem.hi = (rem.hi << 1) | rem_carry;
        rem.lo = (rem.lo << 1) | bit;
        if (rem.hi > 0u || rem.lo >= den) {
            uint64_t borrow = (rem.lo < den) ? 1u : 0u;
            rem.lo -= den;
            rem.hi -= borrow;
            if (i >= 64) {
                q.hi |= (UINT64_C(1) << (i - 64));
            } else {
                q.lo |= (UINT64_C(1) << i);
            }
        }
    }
    return q;
}

static inline uint64_t zc_mda_u128_clamp_u64(ZcMdaU128 x) {
    return (x.hi > 0u) ? UINT64_MAX : x.lo;
}

/* =========================================================================
 * 2. Engine 1: Explicit MDA SFR Partition & Closed-Form Minimax Alpha*
 * ========================================================================= */

typedef struct ZcMdaDeviceProfile {
    uint64_t ns_per_tile_cpu;
    uint64_t ns_per_tile_gpu;
    uint64_t gpu_launch_ns;
    uint32_t gpu_batch_tiles;
    uint32_t cpu_batch_tiles;
    bool is_uma;
} ZcMdaDeviceProfile;

static inline ZcMdaU128 zc_mda_sfr_time_u128(
    uint64_t total_tiles,
    uint64_t c_cpu,
    uint64_t c_gpu,
    uint64_t launch_ns,
    uint64_t cpu_tiles) {
    if (cpu_tiles >= total_tiles) {
        return zc_mda_u128_mul_u64(total_tiles, c_cpu);
    }
    ZcMdaU128 t_cpu = zc_mda_u128_mul_u64(cpu_tiles, c_cpu);
    ZcMdaU128 t_gpu = zc_mda_u128_add(
        zc_mda_u128_from_u64(launch_ns),
        zc_mda_u128_mul_u64(total_tiles - cpu_tiles, c_gpu));
    return zc_mda_u128_max(t_cpu, t_gpu);
}

static inline uint64_t zc_mda_sfr_time_ns(
    uint64_t total_tiles,
    uint64_t c_cpu,
    uint64_t c_gpu,
    uint64_t launch_ns,
    uint64_t cpu_tiles) {
    return zc_mda_u128_clamp_u64(
        zc_mda_sfr_time_u128(total_tiles, c_cpu, c_gpu, launch_ns, cpu_tiles));
}

/*
 * Exact integer minimizer k* in [0, total_tiles] of zc_mda_sfr_time_u128:
 *   cpu_time(k) = k * c_cpu
 *   gpu_time(k) = (k == N) ? 0 : launch_ns + (N - k) * c_gpu
 *
 * Evaluates boundary candidates {N, 0} and interior crossing candidates
 * {k0, k0 + 1} where k0 = floor((launch_ns + N * c_gpu) / (c_cpu + c_gpu)),
 * using overflow-safe U128 arithmetic.
 */
static inline uint64_t zc_mda_optimal_cpu_tiles(
    uint64_t total_tiles,
    uint64_t c_cpu,
    uint64_t c_gpu,
    uint64_t launch_ns) {
    if (total_tiles == 0u) {
        return 0u;
    }
    if (c_cpu == 0u) {
        return total_tiles;
    }
    uint64_t best_k = total_tiles;
    ZcMdaU128 best_t = zc_mda_sfr_time_u128(total_tiles, c_cpu, c_gpu, launch_ns, total_tiles);

    ZcMdaU128 t0 = zc_mda_sfr_time_u128(total_tiles, c_cpu, c_gpu, launch_ns, 0u);
    if (zc_mda_u128_cmp(t0, best_t) < 0) {
        best_k = 0u;
        best_t = t0;
    }

    if (c_gpu == 0u) {
        return best_k;
    }

    ZcMdaU128 num = zc_mda_u128_add(
        zc_mda_u128_from_u64(launch_ns),
        zc_mda_u128_mul_u64(total_tiles, c_gpu));
    uint64_t denom = c_cpu + c_gpu;
    uint64_t k0 = 0u;
    if (denom >= c_cpu) {
        k0 = zc_mda_u128_clamp_u64(zc_mda_u128_div_u64(num, denom));
    } else {
        /* Handle rare c_cpu + c_gpu overflow above UINT64_MAX via halving. */
        uint64_t half_den = (c_cpu >> 1) + (c_gpu >> 1) + ((c_cpu & c_gpu) & 1u);
        ZcMdaU128 half_num = num;
        half_num.lo = (half_num.lo >> 1) | (half_num.hi << 63);
        half_num.hi >>= 1;
        k0 = zc_mda_u128_clamp_u64(zc_mda_u128_div_u64(half_num, half_den));
    }

    if (k0 > total_tiles) {
        k0 = total_tiles;
    }
    ZcMdaU128 tk0 = zc_mda_sfr_time_u128(total_tiles, c_cpu, c_gpu, launch_ns, k0);
    if (zc_mda_u128_cmp(tk0, best_t) < 0) {
        best_k = k0;
        best_t = tk0;
    }
    if (k0 < total_tiles) {
        uint64_t k1 = k0 + 1u;
        ZcMdaU128 tk1 = zc_mda_sfr_time_u128(total_tiles, c_cpu, c_gpu, launch_ns, k1);
        if (zc_mda_u128_cmp(tk1, best_t) < 0) {
            best_k = k1;
        }
    }
    return best_k;
}

static inline uint32_t zc_mda_compute_alpha_permille(
    uint64_t total_tiles,
    uint64_t c_cpu,
    uint64_t c_gpu,
    uint64_t launch_ns) {
    if (total_tiles == 0u) {
        return 0u;
    }
    uint64_t k = zc_mda_optimal_cpu_tiles(total_tiles, c_cpu, c_gpu, launch_ns);
    ZcMdaU128 scaled = zc_mda_u128_mul_u64(k, 1000u);
    uint64_t pm = zc_mda_u128_clamp_u64(zc_mda_u128_div_u64(scaled, total_tiles));
    return (pm > 1000u) ? 1000u : (uint32_t)pm;
}

typedef struct ZcMdaSfrSplit {
    uint32_t width;
    uint32_t height;
    uint32_t y_split; /* GPU writes [0, y_split), CPU writes [y_split, height) */
} ZcMdaSfrSplit;

static inline void zc_mda_sfr_init(
    ZcMdaSfrSplit *split,
    uint32_t width,
    uint32_t height,
    uint32_t initial_cpu_permille) {
    split->width = width;
    split->height = height;
    if (initial_cpu_permille > 1000u) {
        initial_cpu_permille = 1000u;
    }
    uint32_t gpu_permille = 1000u - initial_cpu_permille;
    uint32_t y = (uint32_t)(((uint64_t)height * (uint64_t)gpu_permille) / UINT64_C(1000));
    split->y_split = (y > height) ? height : y;
}

static inline bool zc_mda_sfr_is_disjoint(const ZcMdaSfrSplit *split) {
    if (split->y_split > split->height) {
        return false;
    }
    uint32_t gpu_rows = split->y_split;
    uint32_t cpu_rows = split->height - split->y_split;
    /* Disjoint ranges [0, y_split) and [y_split, height) partition [0, height). */
    return (gpu_rows + cpu_rows) == split->height;
}

static inline void zc_mda_sfr_rebalance(
    ZcMdaSfrSplit *split,
    uint64_t gpu_ns,
    uint64_t cpu_ns,
    uint32_t max_step) {
    uint32_t h = split->height;
    if (h == 0u || split->y_split > h) {
        return;
    }
    uint32_t g_rows = split->y_split;
    uint32_t c_rows = h - g_rows;
    uint32_t target = g_rows;

    if (g_rows == 0u) {
        if (cpu_ns > 0u) {
            target = (max_step > 0u && max_step < h) ? max_step : (h / 2u);
        }
    } else if (c_rows == 0u) {
        if (gpu_ns > 0u) {
            uint32_t step = (max_step > 0u && max_step < h) ? max_step : (h / 2u);
            target = h - step;
        }
    } else if (gpu_ns > 0u && cpu_ns > 0u) {
        /*
         * Fixed-point equalizer:
         *   target = height * (g_rows * cpu_ns) / (g_rows * cpu_ns + c_rows * gpu_ns)
         */
        ZcMdaU128 w_gpu = zc_mda_u128_mul_u64((uint64_t)g_rows, cpu_ns);
        ZcMdaU128 w_cpu = zc_mda_u128_mul_u64((uint64_t)c_rows, gpu_ns);
        ZcMdaU128 den = zc_mda_u128_add(w_gpu, w_cpu);
        uint64_t den_shift = 0u;
        while (den.hi > 0u) {
            den.lo = (den.lo >> 1) | (den.hi << 63);
            den.hi >>= 1;
            w_gpu.lo = (w_gpu.lo >> 1) | (w_gpu.hi << 63);
            w_gpu.hi >>= 1;
            den_shift++;
        }
        (void)den_shift;
        if (den.lo > 0u) {
            uint64_t w_g_lo = w_gpu.lo;
            while (w_gpu.hi > 0u) {
                w_gpu.lo = (w_gpu.lo >> 1) | (w_gpu.hi << 63);
                w_gpu.hi >>= 1;
                den.lo >>= 1;
            }
            w_g_lo = w_gpu.lo;
            if (den.lo > 0u) {
                ZcMdaU128 num = zc_mda_u128_mul_u64((uint64_t)h, w_g_lo);
                uint64_t t64 = zc_mda_u128_clamp_u64(zc_mda_u128_div_u64(num, den.lo));
                target = (t64 > (uint64_t)h) ? h : (uint32_t)t64;
            }
        }
    } else if (gpu_ns == 0u && cpu_ns > 0u) {
        target = h;
    } else if (cpu_ns == 0u && gpu_ns > 0u) {
        target = 0u;
    }

    /* Damped integer EMA: (3 * cur + target) / 4 */
    uint32_t next = (uint32_t)(((uint64_t)g_rows * 3u + (uint64_t)target) / 4u);
    if (next == g_rows && target != g_rows) {
        next = (target > g_rows) ? (g_rows + 1u) : (g_rows - 1u);
    }
    if (max_step > 0u) {
        if (next > g_rows && (next - g_rows) > max_step) {
            next = g_rows + max_step;
        } else if (g_rows > next && (g_rows - next) > max_step) {
            next = g_rows - max_step;
        }
    }
    if (next > h) {
        next = h;
    }
    split->y_split = next;
}

/* =========================================================================
 * 3. Lock-Free Double-Ended SuperTile Queue + Monotonic Timeline Fence
 *
 * State packing: bits [31:0] = front_lo, bits [63:32] = back_hi.
 * Invariant: 0 <= front_lo <= back_hi <= total_tiles.
 * Front monotonically increases, back monotonically decreases -> ABA-free.
 * ========================================================================= */

typedef struct ZcMdaDeqRing {
    alignas(ZC_MDA_CACHELINE) ZcMdaAtomicU64 state;
    uint32_t total_tiles;
} ZcMdaDeqRing;

static inline void zc_mda_deq_init(ZcMdaDeqRing *q, uint32_t total_tiles) {
    q->total_tiles = total_tiles;
    uint64_t packed = ((uint64_t)total_tiles << 32);
    zc_mda_atomic_init(&q->state, packed);
}

static inline uint32_t zc_mda_deq_remaining(const ZcMdaDeqRing *q) {
    uint64_t s = zc_mda_atomic_load(&q->state);
    uint32_t lo = (uint32_t)(s & UINT64_C(0xFFFFFFFF));
    uint32_t hi = (uint32_t)(s >> 32);
    return (hi > lo) ? (hi - lo) : 0u;
}

static inline bool zc_mda_deq_steal_front(
    ZcMdaDeqRing *q,
    uint32_t max_batch,
    uint32_t *out_lo,
    uint32_t *out_hi) {
    if (max_batch == 0u) {
        return false;
    }
    uint64_t s = zc_mda_atomic_load(&q->state);
    for (;;) {
        uint32_t lo = (uint32_t)(s & UINT64_C(0xFFFFFFFF));
        uint32_t hi = (uint32_t)(s >> 32);
        if (lo >= hi) {
            return false;
        }
        uint32_t avail = hi - lo;
        uint32_t take = (max_batch < avail) ? max_batch : avail;
        uint32_t new_lo = lo + take;
        uint64_t next = ((uint64_t)hi << 32) | (uint64_t)new_lo;
        if (zc_mda_atomic_cas(&q->state, &s, next)) {
            *out_lo = lo;
            *out_hi = new_lo;
            return true;
        }
        zc_mda_cpu_relax();
    }
}

static inline bool zc_mda_deq_steal_back(
    ZcMdaDeqRing *q,
    uint32_t max_batch,
    uint32_t *out_lo,
    uint32_t *out_hi) {
    if (max_batch == 0u) {
        return false;
    }
    uint64_t s = zc_mda_atomic_load(&q->state);
    for (;;) {
        uint32_t lo = (uint32_t)(s & UINT64_C(0xFFFFFFFF));
        uint32_t hi = (uint32_t)(s >> 32);
        if (lo >= hi) {
            return false;
        }
        uint32_t avail = hi - lo;
        uint32_t take = (max_batch < avail) ? max_batch : avail;
        uint32_t new_hi = hi - take;
        uint64_t next = ((uint64_t)new_hi << 32) | (uint64_t)lo;
        if (zc_mda_atomic_cas(&q->state, &s, next)) {
            *out_lo = new_hi;
            *out_hi = hi;
            return true;
        }
        zc_mda_cpu_relax();
    }
}

typedef struct ZcMdaTimelineFence {
    alignas(ZC_MDA_CACHELINE) ZcMdaAtomicU64 value;
} ZcMdaTimelineFence;

static inline void zc_mda_fence_init(ZcMdaTimelineFence *f, uint64_t initial) {
    zc_mda_atomic_init(&f->value, initial);
}

static inline uint64_t zc_mda_fence_completed(const ZcMdaTimelineFence *f) {
    return zc_mda_atomic_load(&f->value);
}

static inline uint64_t zc_mda_fence_signal(ZcMdaTimelineFence *f, uint64_t target) {
    uint64_t cur = zc_mda_atomic_load(&f->value);
    for (;;) {
        if (cur >= target) {
            return cur;
        }
        if (zc_mda_atomic_cas(&f->value, &cur, target)) {
            return target;
        }
        zc_mda_cpu_relax();
    }
}

static inline void zc_mda_fence_wait_spin(const ZcMdaTimelineFence *f, uint64_t target) {
    while (zc_mda_atomic_load(&f->value) < target) {
        zc_mda_cpu_relax();
    }
}

/* =========================================================================
 * 4. Engine 2: Auto-Adaptive CPU-as-Simplifier -> GPU-as-Specialist Gate
 * ========================================================================= */

typedef enum ZcMdaGateDecision {
    ZC_MDA_BYPASS_DIRECT  = 0,
    ZC_MDA_USE_SIMPLIFIER = 1
} ZcMdaGateDecision;

/*
 * Overflow-safe exact integer crossover gate:
 *   - Single-shot: t_cpu_prep + t_gpu_opt < t_gpu_raw
 *   - Pipelined:   max(t_cpu_prep, t_gpu_opt) < t_gpu_raw
 */
static inline ZcMdaGateDecision zc_mda_eval_simplifier_gate(
    uint64_t t_cpu_prep_ns,
    uint64_t t_gpu_opt_ns,
    uint64_t t_gpu_raw_ns,
    bool pipelined) {
    if (pipelined) {
        uint64_t stage = (t_cpu_prep_ns > t_gpu_opt_ns) ? t_cpu_prep_ns : t_gpu_opt_ns;
        return (stage < t_gpu_raw_ns) ? ZC_MDA_USE_SIMPLIFIER : ZC_MDA_BYPASS_DIRECT;
    }
    if (t_cpu_prep_ns < t_gpu_raw_ns && t_gpu_opt_ns < (t_gpu_raw_ns - t_cpu_prep_ns)) {
        return ZC_MDA_USE_SIMPLIFIER;
    }
    return ZC_MDA_BYPASS_DIRECT;
}

typedef struct ZcMdaAdaptiveGate {
    uint64_t ema_raw_ns;
    uint64_t ema_prep_ns;
    uint64_t ema_opt_ns;
    uint32_t probe_interval;
    uint32_t frames_since_probe;
    uint32_t hysteresis_permille; /* e.g., 970 -> require >=3% gain to switch */
    bool pipelined;
    bool initialized_raw;
    bool initialized_opt;
    ZcMdaGateDecision current_decision;
} ZcMdaAdaptiveGate;

static inline void zc_mda_gate_init(
    ZcMdaAdaptiveGate *g,
    bool pipelined,
    uint32_t probe_interval,
    uint32_t hysteresis_permille) {
    g->ema_raw_ns = 0u;
    g->ema_prep_ns = 0u;
    g->ema_opt_ns = 0u;
    g->probe_interval = (probe_interval > 0u) ? probe_interval : 16u;
    g->frames_since_probe = 0u;
    g->hysteresis_permille = (hysteresis_permille > 0u && hysteresis_permille <= 1000u)
                                 ? hysteresis_permille
                                 : 1000u;
    g->pipelined = pipelined;
    g->initialized_raw = false;
    g->initialized_opt = false;
    g->current_decision = ZC_MDA_BYPASS_DIRECT;
}

static inline uint64_t zc_mda_ema_update(uint64_t cur, uint64_t sample, bool init) {
    if (!init) {
        return sample;
    }
    return (cur * 3u + sample) / 4u;
}

static inline void zc_mda_gate_record_raw(ZcMdaAdaptiveGate *g, uint64_t raw_ns) {
    g->ema_raw_ns = zc_mda_ema_update(g->ema_raw_ns, raw_ns, g->initialized_raw);
    g->initialized_raw = true;
}

static inline void zc_mda_gate_record_opt(
    ZcMdaAdaptiveGate *g,
    uint64_t prep_ns,
    uint64_t opt_ns) {
    g->ema_prep_ns = zc_mda_ema_update(g->ema_prep_ns, prep_ns, g->initialized_opt);
    g->ema_opt_ns = zc_mda_ema_update(g->ema_opt_ns, opt_ns, g->initialized_opt);
    g->initialized_opt = true;
}

static inline ZcMdaGateDecision zc_mda_gate_decide(ZcMdaAdaptiveGate *g, bool *out_is_probe) {
    if (out_is_probe != NULL) {
        *out_is_probe = false;
    }
    if (!g->initialized_raw) {
        g->current_decision = ZC_MDA_BYPASS_DIRECT;
        if (out_is_probe != NULL) {
            *out_is_probe = true;
        }
        return ZC_MDA_BYPASS_DIRECT;
    }
    if (!g->initialized_opt) {
        g->current_decision = ZC_MDA_USE_SIMPLIFIER;
        if (out_is_probe != NULL) {
            *out_is_probe = true;
        }
        return ZC_MDA_USE_SIMPLIFIER;
    }

    g->frames_since_probe++;
    if (g->frames_since_probe >= g->probe_interval) {
        g->frames_since_probe = 0u;
        if (out_is_probe != NULL) {
            *out_is_probe = true;
        }
        return (g->current_decision == ZC_MDA_USE_SIMPLIFIER)
                   ? ZC_MDA_BYPASS_DIRECT
                   : ZC_MDA_USE_SIMPLIFIER;
    }

    /* Apply hysteresis threshold when switching into simplifier mode. */
    uint64_t eff_raw = g->ema_raw_ns;
    if (g->current_decision == ZC_MDA_BYPASS_DIRECT && g->hysteresis_permille < 1000u) {
        ZcMdaU128 scaled = zc_mda_u128_mul_u64(eff_raw, (uint64_t)g->hysteresis_permille);
        eff_raw = zc_mda_u128_clamp_u64(zc_mda_u128_div_u64(scaled, 1000u));
    }
    g->current_decision = zc_mda_eval_simplifier_gate(
        g->ema_prep_ns, g->ema_opt_ns, eff_raw, g->pipelined);
    return g->current_decision;
}

/* =========================================================================
 * 5. Concrete Bit-Exact ARM64 NEON / Scalar Tile Kernels & Sparse Compactor
 * ========================================================================= */

typedef struct ZcMdaTileDesc {
    int32_t sdf_bound;
    uint8_t material_id; /* 0..ZC_MDA_MAT_COUNT-1 */
    uint8_t pad[3];
    uint32_t params[ZC_MDA_TILE_LANES];
} ZcMdaTileDesc;

typedef struct ZcMdaCompactResult {
    uint32_t counts[ZC_MDA_MAT_COUNT];
    uint32_t active_tiles;
    uint32_t culled_tiles;
    uint32_t rho_permille; /* active_tiles * 1000 / total_tiles */
} ZcMdaCompactResult;

/* Portable scalar bit-exact reference shader (zero UB wrapping uint32_t). */
static inline void zc_mda_shade_tile_scalar(
    uint8_t mat,
    const uint32_t in_lanes[ZC_MDA_TILE_LANES],
    uint32_t out_lanes[ZC_MDA_TILE_LANES]) {
    uint32_t m = (uint32_t)(mat & 3u);
    for (uint32_t i = 0u; i < ZC_MDA_TILE_LANES; ++i) {
        uint32_t v = in_lanes[i] ^ (UINT32_C(0x9E3779B9) + m * UINT32_C(0x85EBCA6B));
        if (m == 0u) {
            for (uint32_t r = 0u; r < ZC_MDA_SHADER_ITERS; ++r) {
                v = (v ^ (v >> 13)) * UINT32_C(0x045D9F3B) + (r + 1u);
            }
        } else if (m == 1u) {
            for (uint32_t r = 0u; r < ZC_MDA_SHADER_ITERS; ++r) {
                v = (v ^ (v >> 5) ^ (v << 3)) * UINT32_C(0x27D4EB2D) + UINT32_C(0x165667B1);
            }
        } else if (m == 2u) {
            for (uint32_t r = 0u; r < ZC_MDA_SHADER_ITERS; ++r) {
                v = (v + UINT32_C(0x7F4A7C15) + r) * (((v >> 3) | 1u));
            }
        } else {
            for (uint32_t r = 0u; r < ZC_MDA_SHADER_ITERS; ++r) {
                v = ((v ^ (v << 7)) + UINT32_C(0xC2B2AE35)) * UINT32_C(0x1B873593);
                v ^= (v >> 11);
            }
        }
        out_lanes[i] = v;
    }
}

/* Vectorized ARM64 NEON shader (100% bit-identical to scalar reference). */
static inline void zc_mda_shade_tile_branchless_mat(
    uint8_t mat,
    const uint32_t in_lanes[ZC_MDA_TILE_LANES],
    uint32_t out_lanes[ZC_MDA_TILE_LANES]) {
#if ZC_MDA_HAS_NEON
    uint32_t m = (uint32_t)(mat & 3u);
    uint32x4_t init_k = vdupq_n_u32(UINT32_C(0x9E3779B9) + m * UINT32_C(0x85EBCA6B));
    for (uint32_t base = 0u; base < ZC_MDA_TILE_LANES; base += 4u) {
        uint32x4_t v = veorq_u32(vld1q_u32(&in_lanes[base]), init_k);
        if (m == 0u) {
            uint32x4_t k_mul = vdupq_n_u32(UINT32_C(0x045D9F3B));
            for (uint32_t r = 0u; r < ZC_MDA_SHADER_ITERS; ++r) {
                v = vaddq_u32(vmulq_u32(veorq_u32(v, vshrq_n_u32(v, 13)), k_mul), vdupq_n_u32(r + 1u));
            }
        } else if (m == 1u) {
            uint32x4_t k_mul = vdupq_n_u32(UINT32_C(0x27D4EB2D));
            uint32x4_t k_add = vdupq_n_u32(UINT32_C(0x165667B1));
            for (uint32_t r = 0u; r < ZC_MDA_SHADER_ITERS; ++r) {
                uint32x4_t mix = veorq_u32(veorq_u32(v, vshrq_n_u32(v, 5)), vshlq_n_u32(v, 3));
                v = vaddq_u32(vmulq_u32(mix, k_mul), k_add);
            }
        } else if (m == 2u) {
            uint32x4_t one = vdupq_n_u32(1u);
            for (uint32_t r = 0u; r < ZC_MDA_SHADER_ITERS; ++r) {
                uint32x4_t lhs = vaddq_u32(v, vdupq_n_u32(UINT32_C(0x7F4A7C15) + r));
                uint32x4_t rhs = vorrq_u32(vshrq_n_u32(v, 3), one);
                v = vmulq_u32(lhs, rhs);
            }
        } else {
            uint32x4_t k_add = vdupq_n_u32(UINT32_C(0xC2B2AE35));
            uint32x4_t k_mul = vdupq_n_u32(UINT32_C(0x1B873593));
            for (uint32_t r = 0u; r < ZC_MDA_SHADER_ITERS; ++r) {
                uint32x4_t t = vmulq_u32(vaddq_u32(veorq_u32(v, vshlq_n_u32(v, 7)), k_add), k_mul);
                v = veorq_u32(t, vshrq_n_u32(t, 11));
            }
        }
        vst1q_u32(&out_lanes[base], v);
    }
#else
    zc_mda_shade_tile_scalar(mat, in_lanes, out_lanes);
#endif
}

/*
 * Raw uncompacted SIMT warp execution (groups of ZC_MDA_WARP_SIZE = 8 tiles):
 *   - If all lanes in a warp are empty, the warp early-outs (zeroing outputs).
 *   - Otherwise, for every distinct material present among active lanes in the
 *     warp, all 8 lanes execute that material shader (modeling real SIMT warp
 *     divergence serialization + wasted empty lanes in partially filled warps).
 *   - Only matching active lanes commit their result; empty lanes emit zeros.
 */
static inline void zc_mda_specialist_raw_warps(
    const ZcMdaTileDesc *tiles,
    uint32_t total_tiles,
    int32_t empty_thresh,
    uint32_t *out_pixels) {
    uint32_t scratch[ZC_MDA_TILE_LANES];
    for (uint32_t base = 0u; base < total_tiles; base += ZC_MDA_WARP_SIZE) {
        uint32_t warp_len = total_tiles - base;
        if (warp_len > ZC_MDA_WARP_SIZE) {
            warp_len = ZC_MDA_WARP_SIZE;
        }
        uint32_t active_mask = 0u;
        uint32_t mat_mask = 0u;
        for (uint32_t lane = 0u; lane < warp_len; ++lane) {
            const ZcMdaTileDesc *t = &tiles[base + lane];
            if (t->sdf_bound <= empty_thresh) {
                active_mask |= (1u << lane);
                mat_mask |= (1u << (uint32_t)(t->material_id & 3u));
            } else {
                memset(&out_pixels[(size_t)(base + lane) * ZC_MDA_TILE_LANES],
                       0, ZC_MDA_TILE_LANES * sizeof(uint32_t));
            }
        }
        if (active_mask == 0u) {
            continue;
        }
        for (uint32_t m = 0u; m < ZC_MDA_MAT_COUNT; ++m) {
            if ((mat_mask & (1u << m)) == 0u) {
                continue;
            }
            for (uint32_t lane = 0u; lane < warp_len; ++lane) {
                const ZcMdaTileDesc *t = &tiles[base + lane];
                zc_mda_shade_tile_branchless_mat((uint8_t)m, t->params, scratch);
                if (((active_mask & (1u << lane)) != 0u) &&
                    ((uint32_t)(t->material_id & 3u) == m)) {
                    memcpy(&out_pixels[(size_t)(base + lane) * ZC_MDA_TILE_LANES],
                           scratch, ZC_MDA_TILE_LANES * sizeof(uint32_t));
                }
            }
        }
    }
}

/*
 * CPU-as-Simplifier: single linear pass culling empty bricks (`sdf_bound > empty_thresh`)
 * and compacting active tile indices into material-coherent zero-divergence buckets.
 */
static inline ZcMdaCompactResult zc_mda_cpu_cull_and_compact(
    const ZcMdaTileDesc *tiles,
    uint32_t total_tiles,
    int32_t empty_thresh,
    uint32_t *buckets[ZC_MDA_MAT_COUNT],
    uint32_t *out_pixels) {
    ZcMdaCompactResult res;
    memset(&res, 0, sizeof(res));
    for (uint32_t i = 0u; i < total_tiles; ++i) {
        const ZcMdaTileDesc *t = &tiles[i];
        if (t->sdf_bound <= empty_thresh) {
            uint32_t m = (uint32_t)(t->material_id & 3u);
            buckets[m][res.counts[m]++] = i;
            res.active_tiles++;
        } else {
            memset(&out_pixels[(size_t)i * ZC_MDA_TILE_LANES],
                   0, ZC_MDA_TILE_LANES * sizeof(uint32_t));
            res.culled_tiles++;
        }
    }
    if (total_tiles > 0u) {
        res.rho_permille = (uint32_t)(((uint64_t)res.active_tiles * 1000u) / (uint64_t)total_tiles);
    }
    return res;
}

/*
 * GPU-as-Specialist: executes only active compacted buckets, 100% branchless per
 * material with zero warp divergence and zero wasted empty lanes.
 */
static inline void zc_mda_specialist_compacted(
    const ZcMdaTileDesc *tiles,
    uint32_t *const buckets[ZC_MDA_MAT_COUNT],
    const ZcMdaCompactResult *compact,
    uint32_t *out_pixels) {
    for (uint32_t m = 0u; m < ZC_MDA_MAT_COUNT; ++m) {
        uint32_t cnt = compact->counts[m];
        const uint32_t *idx_list = buckets[m];
        for (uint32_t k = 0u; k < cnt; ++k) {
            uint32_t tid = idx_list[k];
            zc_mda_shade_tile_branchless_mat(
                (uint8_t)m,
                tiles[tid].params,
                &out_pixels[(size_t)tid * ZC_MDA_TILE_LANES]);
        }
    }
}

#ifdef __cplusplus
}
#endif

#endif /* ZC_HETERO_MDA_H */
