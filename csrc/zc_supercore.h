/*
 * ZC Wave 4 Flagship 4 — Virtual Mono-Core / Software Super-Core Runtime
 *                        (`csrc/zc_supercore.h`)
 *
 * Four real multi-core & UMA-ready mechanisms accelerating seemingly-sequential
 * code with ZERO dynamic heap allocation:
 *   1. Mechanism 1 — Helper-Thread Run-Ahead Prefetcher ("Ghost Core"):
 *        Core 0 runs a serial pointer-chasing / sparse-gather loop while Core 1
 *        runs a stripped read-only address slice K steps ahead issuing hardware
 *        prefetches, synchronized ONLY by a relaxed monotonic progress watermark
 *        (0 locks, 0 helper writes to main state, clean acquire/release shutdown).
 *   2. Mechanism 2 — Speculative Master/Slave Parallelizer with Exact Commit/Rollback:
 *        Master generates speculative segment entry states; worker cores execute
 *        segments in parallel; sequential verifier O(1)-commits exact matches and
 *        deterministically rolls back & recomputes from the first misprediction.
 *   3. Mechanism 3 — Associative Semiring / Monoid Parallel Prefix Lifting:
 *        (a) Linear affine recurrence  x_i = a_i * x_{i-1} + b_i (mod 2^64)
 *        (b) Tropical min-plus DP      d_i = min(d_{i-1} + w_i, c_i)
 *        (c) 8-State JSON/Lexer FSM    via transition-table composition T2 o T1
 *   4. Mechanism 4 — Lock-Free 3-Stage Decoupled Access-Execute-Verify Pipeline
 *                    (128B-padded SPSC rings with acquire/release)
 *                    + Speculative B-Branch & Depth-D Branch-Tree Lookahead.
 *
 * Strictly ISO C11 header-only implementation:
 *   - ZERO heap allocation (no stdlib.h, no dynamic allocator calls)
 *   - ZERO floating-point types, ZERO __int128, ZERO VLAs, ZERO 0b literals
 *   - ZERO mutable global state (100% caller/stack-owned, fully re-entrant)
 *   - 128-byte cache-line isolation for Apple Silicon ARM64 & x86-64 immunity
 *   - Portable Linux GCC/Clang, macOS ARM64 Clang, Windows MSVC & MinGW
 *   - Mathematical model checked in `lean4/ZcSupercoreCert.lean` (Lean 4.36.0 Core);
 *     C11 implementation verified by tests & sanitizers.
 */

#ifndef ZCVID_SUPERCORE_H
#define ZCVID_SUPERCORE_H

#include <limits.h>
#include <stdalign.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if defined(_WIN32)
#  ifndef WIN32_LEAN_AND_MEAN
#    define WIN32_LEAN_AND_MEAN
#  endif
#  ifndef _WIN32_WINNT
#    define _WIN32_WINNT 0x0601
#  endif
#  include <windows.h>
#  if defined(_MSC_VER)
#    include <intrin.h>
#  endif
#else
#  include <pthread.h>
#  include <sched.h>
#endif

/* ============================================================================
 * Platform Alignment, Cache-Line Constants, Prefetch & CPU Relax
 * ============================================================================ */

#define ZC_SC_CACHELINE         128u
#define ZC_SC_MAX_THREADS       16u
#define ZC_SC_SPEC_MAX_SEGMENTS 128u
#define ZC_SC_FSM_STATES        8u
#define ZC_SC_RING_CAP          32u
#define ZC_SC_RING_MASK         (ZC_SC_RING_CAP - 1u)
#define ZC_SC_PIPE_BATCH        64u
#define ZC_SC_MAX_BRANCHES      8u
#define ZC_SC_MAX_TREE_DEPTH    3u

#define ZC_SC_TROP_INF          (INT64_MAX / 2)

#if defined(_MSC_VER) && !defined(__clang__)
#  define ZC_SC_ALIGNAS(n) __declspec(align(n))
#  define ZC_SC_UNUSED
#else
#  define ZC_SC_ALIGNAS(n) _Alignas(n)
#  if defined(__GNUC__) || defined(__clang__)
#    define ZC_SC_UNUSED __attribute__((unused))
#  else
#    define ZC_SC_UNUSED
#  endif
#endif

static inline void zc_sc_cpu_relax(void) {
#if defined(_MSC_VER) && !defined(__clang__)
    YieldProcessor();
#elif defined(__aarch64__) || defined(__arm__)
    __asm__ __volatile__("yield" ::: "memory");
#elif defined(__x86_64__) || defined(__i386__)
    __asm__ __volatile__("pause" ::: "memory");
#endif
}

static inline void zc_sc_thread_yield(void) {
#if defined(_WIN32)
    (void)SwitchToThread();
#else
    (void)sched_yield();
#endif
}

static inline void zc_sc_prefetch_ro(const void *addr) {
#if defined(__GNUC__) || defined(__clang__)
    __builtin_prefetch(addr, 0, 3);
#elif defined(_MSC_VER) && (defined(_M_X64) || defined(_M_IX86))
    _mm_prefetch((const char *)addr, _MM_HINT_T0);
#elif defined(_MSC_VER) && defined(_M_ARM64)
    __prefetch(addr);
#else
    (void)addr;
#endif
}

/* ============================================================================
 * Portable Atomics (C11 <stdatomic.h> / MSVC Interlocked* / __atomic_*)
 * Explicit ARM64-safe memory orderings on all cross-thread handoffs.
 * ============================================================================ */

#if !defined(ZC_SC_FORCE_NO_ATOMICS) && !defined(_MSC_VER) && !defined(__STDC_NO_ATOMICS__)
#  include <stdatomic.h>
typedef atomic_uint_least32_t zc_sc_au32;
typedef atomic_uint_least64_t zc_sc_au64;

static inline uint32_t zc_sc_u32_load_rlx(zc_sc_au32 *p) {
    return (uint32_t)atomic_load_explicit(p, memory_order_relaxed);
}
static inline uint32_t zc_sc_u32_load_acq(zc_sc_au32 *p) {
    return (uint32_t)atomic_load_explicit(p, memory_order_acquire);
}
static inline void zc_sc_u32_store_rlx(zc_sc_au32 *p, uint32_t v) {
    atomic_store_explicit(p, (uint_least32_t)v, memory_order_relaxed);
}
static inline void zc_sc_u32_store_rel(zc_sc_au32 *p, uint32_t v) {
    atomic_store_explicit(p, (uint_least32_t)v, memory_order_release);
}
static inline uint64_t zc_sc_u64_load_rlx(zc_sc_au64 *p) {
    return (uint64_t)atomic_load_explicit(p, memory_order_relaxed);
}
static inline uint64_t zc_sc_u64_load_acq(zc_sc_au64 *p) {
    return (uint64_t)atomic_load_explicit(p, memory_order_acquire);
}
static inline void zc_sc_u64_store_rlx(zc_sc_au64 *p, uint64_t v) {
    atomic_store_explicit(p, (uint_least64_t)v, memory_order_relaxed);
}
static inline void zc_sc_u64_store_rel(zc_sc_au64 *p, uint64_t v) {
    atomic_store_explicit(p, (uint_least64_t)v, memory_order_release);
}
#elif defined(_WIN32)
typedef volatile LONG   zc_sc_au32;
typedef volatile LONG64 zc_sc_au64;

static inline uint32_t zc_sc_u32_load_rlx(zc_sc_au32 *p) {
    return (uint32_t)InterlockedCompareExchange(p, 0, 0);
}
static inline uint32_t zc_sc_u32_load_acq(zc_sc_au32 *p) {
    return (uint32_t)InterlockedCompareExchange(p, 0, 0);
}
static inline void zc_sc_u32_store_rlx(zc_sc_au32 *p, uint32_t v) {
    (void)InterlockedExchange(p, (LONG)v);
}
static inline void zc_sc_u32_store_rel(zc_sc_au32 *p, uint32_t v) {
    (void)InterlockedExchange(p, (LONG)v);
}
static inline uint64_t zc_sc_u64_load_rlx(zc_sc_au64 *p) {
    return (uint64_t)InterlockedCompareExchange64(p, 0, 0);
}
static inline uint64_t zc_sc_u64_load_acq(zc_sc_au64 *p) {
    return (uint64_t)InterlockedCompareExchange64(p, 0, 0);
}
static inline void zc_sc_u64_store_rlx(zc_sc_au64 *p, uint64_t v) {
    (void)InterlockedExchange64(p, (LONG64)v);
}
static inline void zc_sc_u64_store_rel(zc_sc_au64 *p, uint64_t v) {
    (void)InterlockedExchange64(p, (LONG64)v);
}
#else
typedef uint32_t zc_sc_au32;
typedef uint64_t zc_sc_au64;

static inline uint32_t zc_sc_u32_load_rlx(zc_sc_au32 *p) {
    return __atomic_load_n(p, __ATOMIC_RELAXED);
}
static inline uint32_t zc_sc_u32_load_acq(zc_sc_au32 *p) {
    return __atomic_load_n(p, __ATOMIC_ACQUIRE);
}
static inline void zc_sc_u32_store_rlx(zc_sc_au32 *p, uint32_t v) {
    __atomic_store_n(p, v, __ATOMIC_RELAXED);
}
static inline void zc_sc_u32_store_rel(zc_sc_au32 *p, uint32_t v) {
    __atomic_store_n(p, v, __ATOMIC_RELEASE);
}
static inline uint64_t zc_sc_u64_load_rlx(zc_sc_au64 *p) {
    return __atomic_load_n(p, __ATOMIC_RELAXED);
}
static inline uint64_t zc_sc_u64_load_acq(zc_sc_au64 *p) {
    return __atomic_load_n(p, __ATOMIC_ACQUIRE);
}
static inline void zc_sc_u64_store_rlx(zc_sc_au64 *p, uint64_t v) {
    __atomic_store_n(p, v, __ATOMIC_RELAXED);
}
static inline void zc_sc_u64_store_rel(zc_sc_au64 *p, uint64_t v) {
    __atomic_store_n(p, v, __ATOMIC_RELEASE);
}
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * Portable Zero-Malloc Thread Wrapper & Balanced Parallel Dispatcher
 * ============================================================================ */

typedef void (*ZcScThreadFn)(void *arg);

typedef struct {
    ZcScThreadFn fn;
    void *arg;
#if defined(_WIN32)
    HANDLE handle;
#else
    pthread_t handle;
#endif
    uint32_t started;
    uint32_t pad0;
} ZcScThread;

#if defined(_WIN32)
static DWORD WINAPI zc_sc_win32_thread_entry(LPVOID raw) {
    ZcScThread *t = (ZcScThread *)raw;
    t->fn(t->arg);
    return 0;
}
#else
static void *zc_sc_posix_thread_entry(void *raw) {
    ZcScThread *t = (ZcScThread *)raw;
    t->fn(t->arg);
    return NULL;
}
#endif

static inline bool zc_sc_thread_spawn(ZcScThread *t, ZcScThreadFn fn, void *arg) {
    if (t == NULL || fn == NULL) {
        return false;
    }
    t->fn = fn;
    t->arg = arg;
    t->started = 0u;
    t->pad0 = 0u;
#if defined(_WIN32)
    t->handle = CreateThread(NULL, 0, zc_sc_win32_thread_entry, t, 0, NULL);
    if (t->handle != NULL) {
        t->started = 1u;
        return true;
    }
    return false;
#else
    if (pthread_create(&t->handle, NULL, zc_sc_posix_thread_entry, t) == 0) {
        t->started = 1u;
        return true;
    }
    return false;
#endif
}

static inline void zc_sc_thread_join(ZcScThread *t) {
    if (t == NULL || t->started == 0u) {
        return;
    }
#if defined(_WIN32)
    (void)WaitForSingleObject(t->handle, INFINITE);
    (void)CloseHandle(t->handle);
    t->handle = NULL;
#else
    (void)pthread_join(t->handle, NULL);
#endif
    t->started = 0u;
}

typedef void (*ZcScWorkerFn)(uint32_t worker_id, uint32_t num_workers, void *ctx);

typedef struct {
    ZcScWorkerFn fn;
    void *ctx;
    uint32_t worker_id;
    uint32_t num_workers;
} ZcScParallelArg;

static inline void zc_sc_parallel_trampoline(void *raw) {
    ZcScParallelArg *a = (ZcScParallelArg *)raw;
    a->fn(a->worker_id, a->num_workers, a->ctx);
}

static inline uint32_t zc_sc_clamp_threads(uint32_t req, size_t work_items) {
    uint32_t p = req;
    if (p < 1u) {
        p = 1u;
    }
    if (p > ZC_SC_MAX_THREADS) {
        p = ZC_SC_MAX_THREADS;
    }
    if (work_items <= 1u) {
        return 1u;
    }
    if ((size_t)p > work_items) {
        p = (uint32_t)work_items;
    }
    return (p < 1u) ? 1u : p;
}

/* Overflow-safe balanced partition boundary: offset(k) = k*(n/p) + (k*(n%p))/p */
static inline size_t zc_sc_chunk_bound(size_t n, uint32_t parts, uint32_t k) {
    size_t p = (size_t)parts;
    size_t ku = (size_t)k;
    size_t q = n / p;
    size_t r = n % p;
    return ku * q + (ku * r) / p;
}

/* Zero-malloc, zero-global-state fork-join dispatcher (100% re-entrant). */
static inline void zc_sc_parallel_dispatch(
    uint32_t num_workers,
    ZcScWorkerFn fn,
    void *ctx
) {
    if (fn == NULL || num_workers == 0u) {
        return;
    }
    if (num_workers > ZC_SC_MAX_THREADS) {
        num_workers = ZC_SC_MAX_THREADS;
    }
    if (num_workers == 1u) {
        fn(0u, 1u, ctx);
        return;
    }

    ZcScThread threads[ZC_SC_MAX_THREADS];
    ZcScParallelArg args[ZC_SC_MAX_THREADS];

    for (uint32_t w = 0u; w < num_workers; ++w) {
        args[w].fn = fn;
        args[w].ctx = ctx;
        args[w].worker_id = w;
        args[w].num_workers = num_workers;
        threads[w].started = 0u;
    }

    for (uint32_t w = 1u; w < num_workers; ++w) {
        (void)zc_sc_thread_spawn(&threads[w], zc_sc_parallel_trampoline, &args[w]);
    }

    /* Calling core executes worker 0 concurrently. */
    fn(0u, num_workers, ctx);

    /* Safe inline fallback if OS declined to spawn any helper thread. */
    for (uint32_t w = 1u; w < num_workers; ++w) {
        if (threads[w].started == 0u) {
            fn(w, num_workers, ctx);
        }
    }

    for (uint32_t w = 1u; w < num_workers; ++w) {
        zc_sc_thread_join(&threads[w]);
    }
}

/* ============================================================================
 * Mechanism 1 — Helper-Thread Run-Ahead Prefetcher ("Ghost Core")
 * ============================================================================ */

static inline void zc_sc_wait_ready(zc_sc_au32 *ready_flag) {
    uint32_t spins = 0u;
    while (zc_sc_u32_load_acq(ready_flag) == 0u) {
        if ((spins & 255u) == 255u) {
            zc_sc_thread_yield();
        } else {
            zc_sc_cpu_relax();
        }
        spins += 1u;
    }
}

typedef struct {
    uint64_t words[8];
} ZcScGhostNode;

_Static_assert(sizeof(ZcScGhostNode) == 64u, "ZcScGhostNode must be 64 bytes");

typedef struct {
    uint64_t prefetches_issued;
    uint64_t fast_forwards;
    uint64_t throttle_spins;
    uint32_t helper_spawned;
    uint32_t pad0;
} ZcScGhostStats;

static inline uint64_t zc_sc_rotl64(uint64_t x, uint32_t k) {
    uint32_t s = k & 63u;
    if (s == 0u) {
        return x;
    }
    return (x << s) | (x >> (64u - s));
}

/* Serial dependent accumulation across a 64B node payload. */
static inline uint64_t zc_sc_ghost_mix_node(uint64_t state, const ZcScGhostNode *node) {
    uint64_t h = state ^ node->words[0];
    h = zc_sc_rotl64(h, 13u) * UINT64_C(0x9E3779B97F4A7C15) + node->words[1];
    h ^= node->words[2] + (h >> 29u);
    h = zc_sc_rotl64(h, 27u) + node->words[3];
    h ^= (node->words[4] ^ node->words[5]) * UINT64_C(0xBF58476D1CE4E5B9);
    h += node->words[6] ^ zc_sc_rotl64(node->words[7], 7u);
    return h ^ (h >> 31u);
}

/* 1a: Serial reference for indirect sparse-gather walk. */
static inline uint64_t zc_sc_serial_sparse_walk(
    const uint32_t *indices,
    size_t n_steps,
    const ZcScGhostNode *table,
    size_t table_len,
    uint64_t init_state
) {
    if (indices == NULL || table == NULL || n_steps == 0u || table_len == 0u) {
        return init_state;
    }
    uint64_t state = init_state;
    for (size_t i = 0u; i < n_steps; ++i) {
        size_t idx = (size_t)indices[i];
        if (idx >= table_len) {
            idx %= table_len;
        }
        state = zc_sc_ghost_mix_node(state, &table[idx]);
    }
    return state;
}

typedef struct {
    const uint32_t *indices;
    const ZcScGhostNode *table;
    size_t n_steps;
    size_t table_len;
    size_t lookahead;

    /* Main-core owned monotonic watermark (relaxed) on its own 128B line. */
    ZC_SC_ALIGNAS(ZC_SC_CACHELINE) zc_sc_au64 main_step;
    uint8_t pad_main[ZC_SC_CACHELINE - sizeof(zc_sc_au64)];

    /* Acquire/release clean shutdown flag on its own 128B line. */
    ZC_SC_ALIGNAS(ZC_SC_CACHELINE) zc_sc_au32 stop_flag;
    uint8_t pad_stop[ZC_SC_CACHELINE - sizeof(zc_sc_au32)];

    /* Acquire/release helper startup handshake on its own 128B line. */
    ZC_SC_ALIGNAS(ZC_SC_CACHELINE) zc_sc_au32 helper_ready;
    uint8_t pad_ready[ZC_SC_CACHELINE - sizeof(zc_sc_au32)];

    /* Helper-core private diagnostics (read by main ONLY after thread join). */
    ZC_SC_ALIGNAS(ZC_SC_CACHELINE) ZcScGhostStats stats;
} ZcScGhostSparseCtx;

static inline void zc_sc_ghost_sparse_helper(void *raw) {
    ZcScGhostSparseCtx *ctx = (ZcScGhostSparseCtx *)raw;
    const uint32_t *indices = ctx->indices;
    const ZcScGhostNode *table = ctx->table;
    const size_t n = ctx->n_steps;
    const size_t tlen = ctx->table_len;
    const size_t dist = ctx->lookahead;

    uint64_t prefetched = 0u;
    uint64_t jumps = 0u;
    uint64_t spins = 0u;
    size_t h_idx = 0u;

    /* Bounded initial run-ahead prime before releasing main core. */
    size_t prime_end = (dist < n) ? dist : n;
    if (prime_end > 64u) {
        prime_end = 64u;
    }
    while (h_idx < prime_end) {
        size_t idx = (size_t)indices[h_idx];
        if (idx >= tlen) {
            idx %= tlen;
        }
        zc_sc_prefetch_ro(&table[idx]);
        if (h_idx + 16u < n) {
            zc_sc_prefetch_ro(&indices[h_idx + 16u]);
        }
        prefetched += 1u;
        h_idx += 1u;
    }
    zc_sc_u32_store_rel(&ctx->helper_ready, 1u);

    while (h_idx < n) {
        if (zc_sc_u32_load_acq(&ctx->stop_flag) != 0u) {
            break;
        }
        size_t main_pos = (size_t)zc_sc_u64_load_rlx(&ctx->main_step);
        if (main_pos >= n) {
            break;
        }
        /* Fast-forward if helper fell behind main core. */
        if (h_idx <= main_pos) {
            size_t jump_to = main_pos + 1u;
            if (jump_to > h_idx) {
                h_idx = jump_to;
                jumps += 1u;
            }
            if (h_idx >= n) {
                break;
            }
        }
        size_t limit = (dist > n || main_pos > n - dist) ? n : (main_pos + dist);
        if (h_idx >= limit) {
            spins += 1u;
            zc_sc_cpu_relax();
            continue;
        }
        while (h_idx < limit) {
            size_t idx = (size_t)indices[h_idx];
            if (idx >= tlen) {
                idx %= tlen;
            }
            zc_sc_prefetch_ro(&table[idx]);
            if (h_idx + 16u < n) {
                zc_sc_prefetch_ro(&indices[h_idx + 16u]);
            }
            prefetched += 1u;
            h_idx += 1u;
        }
    }

    ctx->stats.prefetches_issued = prefetched;
    ctx->stats.fast_forwards = jumps;
    ctx->stats.throttle_spins = spins;
}

#ifndef ZC_SC_GHOST_SPAWN_MIN_BYTES
#  define ZC_SC_GHOST_SPAWN_MIN_BYTES ((size_t)24u * 1024u * 1024u)
#endif

/* 1a (inline): Single-thread inline software prefetch walk (0 thread-spawn overhead).
 * Optimal when `table` fits inside L3 / SoC System-Level Cache (<= 24 MiB). */
static inline uint64_t zc_sc_ghost_sparse_walk_inline(
    const uint32_t *indices,
    size_t n_steps,
    const ZcScGhostNode *table,
    size_t table_len,
    uint64_t init_state,
    size_t lookahead,
    ZcScGhostStats *out_stats
) {
    if (out_stats != NULL) {
        memset(out_stats, 0, sizeof(*out_stats));
    }
    if (indices == NULL || table == NULL || n_steps == 0u || table_len == 0u) {
        return init_state;
    }

    size_t pf_dist = (lookahead == 0u) ? 32u : lookahead;
    if (pf_dist > 32u) {
        pf_dist = 32u;
    }
    size_t pf_limit = (n_steps > pf_dist) ? (n_steps - pf_dist) : 0u;
    uint64_t state = init_state;
    size_t i = 0u;

    for (; i < pf_limit; ++i) {
        size_t pf_idx = (size_t)indices[i + pf_dist];
        if (pf_idx >= table_len) {
            pf_idx %= table_len;
        }
        zc_sc_prefetch_ro(&table[pf_idx]);

        size_t idx = (size_t)indices[i];
        if (idx >= table_len) {
            idx %= table_len;
        }
        state = zc_sc_ghost_mix_node(state, &table[idx]);
    }
    for (; i < n_steps; ++i) {
        size_t idx = (size_t)indices[i];
        if (idx >= table_len) {
            idx %= table_len;
        }
        state = zc_sc_ghost_mix_node(state, &table[idx]);
    }

    if (out_stats != NULL) {
        out_stats->prefetches_issued = (uint64_t)pf_limit;
        out_stats->fast_forwards = 0u;
        out_stats->throttle_spins = 0u;
        out_stats->helper_spawned = 0u;
    }
    return state;
}

/* 1a (forced helper): Always spawns helper run-ahead core + main-core inline prefetch. */
static inline uint64_t zc_sc_ghost_sparse_walk_forced(
    const uint32_t *indices,
    size_t n_steps,
    const ZcScGhostNode *table,
    size_t table_len,
    uint64_t init_state,
    size_t lookahead,
    ZcScGhostStats *out_stats
) {
    if (out_stats != NULL) {
        memset(out_stats, 0, sizeof(*out_stats));
    }
    if (indices == NULL || table == NULL || n_steps == 0u || table_len == 0u) {
        return init_state;
    }

    size_t eff_lookahead = (lookahead == 0u) ? 64u : lookahead;
    ZcScGhostSparseCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.indices = indices;
    ctx.table = table;
    ctx.n_steps = n_steps;
    ctx.table_len = table_len;
    ctx.lookahead = eff_lookahead;
    zc_sc_u64_store_rlx(&ctx.main_step, 0u);
    zc_sc_u32_store_rlx(&ctx.stop_flag, 0u);
    zc_sc_u32_store_rlx(&ctx.helper_ready, 0u);

    ZcScThread helper;
    bool spawned = zc_sc_thread_spawn(&helper, zc_sc_ghost_sparse_helper, &ctx);
    if (spawned) {
        zc_sc_wait_ready(&ctx.helper_ready);
    }

    const size_t pf_dist = 16u;
    size_t pf_limit = (n_steps > pf_dist) ? (n_steps - pf_dist) : 0u;
    uint64_t state = init_state;
    size_t i = 0u;
    for (; i < pf_limit; ++i) {
        if ((i & 63u) == 0u) {
            zc_sc_u64_store_rlx(&ctx.main_step, (uint64_t)i);
        }
        size_t pf_idx = (size_t)indices[i + pf_dist];
        if (pf_idx >= table_len) {
            pf_idx %= table_len;
        }
        zc_sc_prefetch_ro(&table[pf_idx]);

        size_t idx = (size_t)indices[i];
        if (idx >= table_len) {
            idx %= table_len;
        }
        state = zc_sc_ghost_mix_node(state, &table[idx]);
    }
    for (; i < n_steps; ++i) {
        if ((i & 63u) == 0u) {
            zc_sc_u64_store_rlx(&ctx.main_step, (uint64_t)i);
        }
        size_t idx = (size_t)indices[i];
        if (idx >= table_len) {
            idx %= table_len;
        }
        state = zc_sc_ghost_mix_node(state, &table[idx]);
    }

    zc_sc_u64_store_rlx(&ctx.main_step, (uint64_t)n_steps);
    zc_sc_u32_store_rel(&ctx.stop_flag, 1u);
    zc_sc_thread_join(&helper);

    if (out_stats != NULL) {
        *out_stats = ctx.stats;
        out_stats->helper_spawned = spawned ? 1u : 0u;
    }
    return state;
}

/* 1a: Ghost-Core accelerated sparse-gather walk (100% bit-exact vs serial).
 * Preserves backwards-compatible helper-thread spawn semantics for callers/tests. */
static inline uint64_t zc_sc_ghost_sparse_walk(
    const uint32_t *indices,
    size_t n_steps,
    const ZcScGhostNode *table,
    size_t table_len,
    uint64_t init_state,
    size_t lookahead,
    ZcScGhostStats *out_stats
) {
    return zc_sc_ghost_sparse_walk_forced(
        indices, n_steps, table, table_len, init_state, lookahead, out_stats);
}

/* 1a (auto SLC/L3 guard): Uses zero-spawn inline software prefetch when the table
 * fits in L3/SLC (<= ZC_SC_GHOST_SPAWN_MIN_BYTES, default 24 MiB), and launches
 * the Ghost-Core helper thread automatically for DRAM-spilling tables (> 24 MiB). */
static inline uint64_t zc_sc_ghost_sparse_walk_auto(
    const uint32_t *indices,
    size_t n_steps,
    const ZcScGhostNode *table,
    size_t table_len,
    uint64_t init_state,
    size_t lookahead,
    ZcScGhostStats *out_stats
) {
    size_t ws_bytes = (table_len <= (SIZE_MAX / sizeof(ZcScGhostNode)))
        ? (table_len * sizeof(ZcScGhostNode))
        : SIZE_MAX;
    if (ws_bytes <= (size_t)ZC_SC_GHOST_SPAWN_MIN_BYTES) {
        return zc_sc_ghost_sparse_walk_inline(
            indices, n_steps, table, table_len, init_state, lookahead, out_stats);
    }
    return zc_sc_ghost_sparse_walk_forced(
        indices, n_steps, table, table_len, init_state, lookahead, out_stats);
}

/* 1b: Serial reference for true pointer-chasing linked chain walk. */
static inline uint64_t zc_sc_serial_chain_walk(
    const uint32_t *next_idx,
    const ZcScGhostNode *payloads,
    size_t table_len,
    uint32_t start_node,
    size_t n_steps,
    uint64_t init_state
) {
    if (next_idx == NULL || payloads == NULL || table_len == 0u || n_steps == 0u) {
        return init_state;
    }
    size_t cur = (size_t)start_node % table_len;
    uint64_t state = init_state;
    for (size_t i = 0u; i < n_steps; ++i) {
        state = zc_sc_ghost_mix_node(state, &payloads[cur]);
        size_t nxt = (size_t)next_idx[cur];
        cur = (nxt < table_len) ? nxt : (nxt % table_len);
    }
    return state;
}

typedef struct {
    const uint32_t *next_idx;
    const ZcScGhostNode *payloads;
    size_t table_len;
    size_t n_steps;
    size_t lookahead;
    uint32_t start_node;
    uint32_t pad_hdr;

    ZC_SC_ALIGNAS(ZC_SC_CACHELINE) zc_sc_au64 main_step;
    uint8_t pad_main[ZC_SC_CACHELINE - sizeof(zc_sc_au64)];

    ZC_SC_ALIGNAS(ZC_SC_CACHELINE) zc_sc_au32 stop_flag;
    uint8_t pad_stop[ZC_SC_CACHELINE - sizeof(zc_sc_au32)];

    ZC_SC_ALIGNAS(ZC_SC_CACHELINE) zc_sc_au32 helper_ready;
    uint8_t pad_ready[ZC_SC_CACHELINE - sizeof(zc_sc_au32)];

    ZC_SC_ALIGNAS(ZC_SC_CACHELINE) ZcScGhostStats stats;
} ZcScGhostChainCtx;

static inline void zc_sc_ghost_chain_helper(void *raw) {
    ZcScGhostChainCtx *ctx = (ZcScGhostChainCtx *)raw;
    const uint32_t *next_idx = ctx->next_idx;
    const ZcScGhostNode *payloads = ctx->payloads;
    const size_t tlen = ctx->table_len;
    const size_t n = ctx->n_steps;
    const size_t dist = ctx->lookahead;

    size_t cur = (size_t)ctx->start_node % tlen;
    size_t h_step = 0u;
    uint64_t prefetched = 0u;
    uint64_t spins = 0u;

    /* Bounded initial run-ahead prime before releasing main core. */
    size_t prime_end = (dist < n) ? dist : n;
    if (prime_end > 64u) {
        prime_end = 64u;
    }
    while (h_step < prime_end) {
        zc_sc_prefetch_ro(&payloads[cur]);
        size_t nxt = (size_t)next_idx[cur];
        cur = (nxt < tlen) ? nxt : (nxt % tlen);
        zc_sc_prefetch_ro(&next_idx[cur]);
        prefetched += 1u;
        h_step += 1u;
    }
    zc_sc_u32_store_rel(&ctx->helper_ready, 1u);

    while (h_step < n) {
        if (zc_sc_u32_load_acq(&ctx->stop_flag) != 0u) {
            break;
        }
        size_t main_pos = (size_t)zc_sc_u64_load_rlx(&ctx->main_step);
        size_t limit = (dist > n || main_pos > n - dist) ? n : (main_pos + dist);
        if (h_step >= limit) {
            spins += 1u;
            zc_sc_cpu_relax();
            continue;
        }
        while (h_step < limit) {
            zc_sc_prefetch_ro(&payloads[cur]);
            size_t nxt = (size_t)next_idx[cur];
            cur = (nxt < tlen) ? nxt : (nxt % tlen);
            zc_sc_prefetch_ro(&next_idx[cur]);
            prefetched += 1u;
            h_step += 1u;
        }
    }

    ctx->stats.prefetches_issued = prefetched;
    ctx->stats.fast_forwards = 0u;
    ctx->stats.throttle_spins = spins;
}

/* 1b: Ghost-Core pointer-chasing chain walk (stripped address slice on Core 1). */
static inline uint64_t zc_sc_ghost_chain_walk(
    const uint32_t *next_idx,
    const ZcScGhostNode *payloads,
    size_t table_len,
    uint32_t start_node,
    size_t n_steps,
    uint64_t init_state,
    size_t lookahead,
    ZcScGhostStats *out_stats
) {
    if (out_stats != NULL) {
        memset(out_stats, 0, sizeof(*out_stats));
    }
    if (next_idx == NULL || payloads == NULL || table_len == 0u || n_steps == 0u) {
        return init_state;
    }

    size_t eff_lookahead = (lookahead == 0u) ? 64u : lookahead;
    ZcScGhostChainCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.next_idx = next_idx;
    ctx.payloads = payloads;
    ctx.table_len = table_len;
    ctx.n_steps = n_steps;
    ctx.lookahead = eff_lookahead;
    ctx.start_node = start_node;
    zc_sc_u64_store_rlx(&ctx.main_step, 0u);
    zc_sc_u32_store_rlx(&ctx.stop_flag, 0u);
    zc_sc_u32_store_rlx(&ctx.helper_ready, 0u);

    ZcScThread helper;
    bool spawned = zc_sc_thread_spawn(&helper, zc_sc_ghost_chain_helper, &ctx);
    if (spawned) {
        zc_sc_wait_ready(&ctx.helper_ready);
    }

    size_t cur = (size_t)start_node % table_len;
    uint64_t state = init_state;
    for (size_t i = 0u; i < n_steps; ++i) {
        if ((i & 15u) == 0u) {
            zc_sc_u64_store_rlx(&ctx.main_step, (uint64_t)i);
        }
        state = zc_sc_ghost_mix_node(state, &payloads[cur]);
        size_t nxt = (size_t)next_idx[cur];
        cur = (nxt < table_len) ? nxt : (nxt % table_len);
    }

    zc_sc_u64_store_rlx(&ctx.main_step, (uint64_t)n_steps);
    zc_sc_u32_store_rel(&ctx.stop_flag, 1u);
    zc_sc_thread_join(&helper);

    if (out_stats != NULL) {
        *out_stats = ctx.stats;
        out_stats->helper_spawned = spawned ? 1u : 0u;
    }
    return state;
}

/* ============================================================================
 * Mechanism 2 — Speculative Master/Slave Parallelizer with Exact Commit/Rollback
 * ============================================================================ */

typedef uint64_t (*ZcScSpecStepFn)(uint64_t state, uint64_t input, size_t idx, void *user_ctx);
typedef uint64_t (*ZcScSpecPredictFn)(
    uint32_t seg_idx,
    size_t seg_lo,
    size_t seg_hi,
    uint64_t init_state,
    const uint64_t *inputs,
    size_t n,
    void *pred_ctx
);

typedef struct {
    uint32_t total_segments;
    uint32_t committed_segments;
    uint32_t rolled_back_segments;
    uint32_t first_mismatch_seg; /* UINT32_MAX if 0 mispredictions */
    uint32_t workers_used;
    uint32_t pad0;
} ZcScSpecStats;

/* Cache-line isolated per-segment speculative result slot (zero false sharing). */
typedef struct {
    ZC_SC_ALIGNAS(ZC_SC_CACHELINE) size_t lo;
    size_t hi;
    uint64_t predicted_in;
    uint64_t actual_out;
    uint8_t pad[ZC_SC_CACHELINE - (2u * sizeof(size_t) + 2u * sizeof(uint64_t))];
} ZcScSpecSegSlot;

_Static_assert(sizeof(ZcScSpecSegSlot) == ZC_SC_CACHELINE,
               "ZcScSpecSegSlot must be 128-byte cache-line padded");

typedef struct {
    ZcScSpecSegSlot segs[ZC_SC_SPEC_MAX_SEGMENTS];
} ZcScSpecWorkspace;

typedef struct {
    const uint64_t *inputs;
    uint64_t *out_states;
    ZcScSpecStepFn step_fn;
    void *user_ctx;
    ZcScSpecWorkspace *ws;
    uint32_t num_segments;
    uint32_t pad0;
} ZcScSpecWorkerCtx;

static inline void zc_sc_spec_worker(uint32_t worker_id, uint32_t num_workers, void *raw) {
    ZcScSpecWorkerCtx *ctx = (ZcScSpecWorkerCtx *)raw;
    uint32_t seg_lo = (uint32_t)zc_sc_chunk_bound((size_t)ctx->num_segments, num_workers, worker_id);
    uint32_t seg_hi = (uint32_t)zc_sc_chunk_bound((size_t)ctx->num_segments, num_workers, worker_id + 1u);

    for (uint32_t s = seg_lo; s < seg_hi; ++s) {
        ZcScSpecSegSlot *slot = &ctx->ws->segs[s];
        uint64_t st = slot->predicted_in;
        for (size_t i = slot->lo; i < slot->hi; ++i) {
            st = ctx->step_fn(st, ctx->inputs[i], i, ctx->user_ctx);
            if (ctx->out_states != NULL) {
                ctx->out_states[i] = st;
            }
        }
        slot->actual_out = st;
    }
}

static inline uint64_t zc_sc_speculative_serial_ref(
    const uint64_t *inputs,
    size_t n,
    uint64_t init_state,
    ZcScSpecStepFn step_fn,
    void *user_ctx,
    uint64_t *out_states
) {
    if (inputs == NULL || step_fn == NULL || n == 0u) {
        return init_state;
    }
    uint64_t st = init_state;
    for (size_t i = 0u; i < n; ++i) {
        st = step_fn(st, inputs[i], i, user_ctx);
        if (out_states != NULL) {
            out_states[i] = st;
        }
    }
    return st;
}

/*
 * Master/Slave Speculative Parallel Execution with Exact Deterministic Commit/Rollback.
 * Certified by `ZcvidSupercoreCert.speculative_commit_rollback_eq_serial`.
 */
static inline uint64_t zc_sc_speculative_run(
    const uint64_t *inputs,
    size_t n,
    uint64_t init_state,
    uint32_t num_segments,
    uint32_t num_threads,
    ZcScSpecStepFn step_fn,
    void *user_ctx,
    ZcScSpecPredictFn predict_fn,
    void *pred_ctx,
    uint64_t *out_states,
    ZcScSpecWorkspace *ws,
    ZcScSpecStats *out_stats
) {
    ZcScSpecStats stats;
    stats.total_segments = 0u;
    stats.committed_segments = 0u;
    stats.rolled_back_segments = 0u;
    stats.first_mismatch_seg = UINT32_MAX;
    stats.workers_used = 1u;
    stats.pad0 = 0u;

    if (inputs == NULL || step_fn == NULL || ws == NULL || n == 0u) {
        if (out_stats != NULL) {
            *out_stats = stats;
        }
        return init_state;
    }

    uint32_t segs = num_segments;
    if (segs < 1u) {
        segs = 1u;
    }
    if (segs > ZC_SC_SPEC_MAX_SEGMENTS) {
        segs = ZC_SC_SPEC_MAX_SEGMENTS;
    }
    if ((size_t)segs > n) {
        segs = (uint32_t)n;
    }

    uint32_t workers = zc_sc_clamp_threads(num_threads, (size_t)segs);
    stats.total_segments = segs;
    stats.workers_used = workers;

    /* Phase 1: Master generates speculative segment entry states. */
    for (uint32_t s = 0u; s < segs; ++s) {
        size_t lo = zc_sc_chunk_bound(n, segs, s);
        size_t hi = zc_sc_chunk_bound(n, segs, s + 1u);
        ws->segs[s].lo = lo;
        ws->segs[s].hi = hi;
        if (s == 0u) {
            ws->segs[s].predicted_in = init_state;
        } else if (predict_fn != NULL) {
            ws->segs[s].predicted_in = predict_fn(s, lo, hi, init_state, inputs, n, pred_ctx);
        } else {
            ws->segs[s].predicted_in = init_state;
        }
        ws->segs[s].actual_out = 0u;
    }

    /* Phase 2: Worker cores execute all speculative segments in parallel. */
    ZcScSpecWorkerCtx wctx;
    wctx.inputs = inputs;
    wctx.out_states = out_states;
    wctx.step_fn = step_fn;
    wctx.user_ctx = user_ctx;
    wctx.ws = ws;
    wctx.num_segments = segs;
    wctx.pad0 = 0u;
    zc_sc_parallel_dispatch(workers, zc_sc_spec_worker, &wctx);

    /* Phase 3: Sequential exact verifier — O(1) commit on match, deterministic
     * rollback & exact re-execution on misprediction. */
    uint64_t verified = init_state;
    for (uint32_t s = 0u; s < segs; ++s) {
        ZcScSpecSegSlot *slot = &ws->segs[s];
        if (verified == slot->predicted_in) {
            verified = slot->actual_out;
            stats.committed_segments += 1u;
        } else {
            if (stats.first_mismatch_seg == UINT32_MAX) {
                stats.first_mismatch_seg = s;
            }
            uint64_t st = verified;
            for (size_t i = slot->lo; i < slot->hi; ++i) {
                st = step_fn(st, inputs[i], i, user_ctx);
                if (out_states != NULL) {
                    out_states[i] = st;
                }
            }
            verified = st;
            stats.rolled_back_segments += 1u;
        }
    }

    if (out_stats != NULL) {
        *out_stats = stats;
    }
    return verified;
}

/* ============================================================================
 * Mechanism 3 — Associative Semiring / Monoid Parallel Prefix Lifting
 *   3a) Linear Affine Recurrence  x_i = a_i * x_{i-1} + b_i (mod 2^64)
 *   3b) Tropical Min-Plus DP      d_i = min(d_{i-1} + w_i, c_i)
 *   3c) 8-State JSON/Lexer FSM    via transition-table composition T2 o T1
 * ============================================================================ */

/* --- 3a: Affine Recurrence (`mod 2^64`) --- */

typedef struct {
    uint64_t a;
    uint64_t b;
} ZcScAffineU64;

static inline ZcScAffineU64 zc_sc_affine_id(void) {
    ZcScAffineU64 id;
    id.a = UINT64_C(1);
    id.b = UINT64_C(0);
    return id;
}

static inline uint64_t zc_sc_affine_apply(ZcScAffineU64 f, uint64_t x) {
    return f.a * x + f.b;
}

/* Apply `first`, then `second` (`second o first`). Certified associative in Lean 4. */
static inline ZcScAffineU64 zc_sc_affine_compose(ZcScAffineU64 first, ZcScAffineU64 second) {
    ZcScAffineU64 out;
    out.a = second.a * first.a;
    out.b = second.a * first.b + second.b;
    return out;
}

static inline uint64_t zc_sc_affine_scan_serial(
    const uint64_t *a,
    const uint64_t *b,
    size_t n,
    uint64_t init_x,
    uint64_t *out_x
) {
    if (a == NULL || b == NULL || n == 0u) {
        return init_x;
    }
    uint64_t x = init_x;
    for (size_t i = 0u; i < n; ++i) {
        x = a[i] * x + b[i];
        if (out_x != NULL) {
            out_x[i] = x;
        }
    }
    return x;
}

typedef struct {
    ZC_SC_ALIGNAS(ZC_SC_CACHELINE) ZcScAffineU64 summary;
    uint64_t entry_state;
    uint8_t pad[ZC_SC_CACHELINE - (sizeof(ZcScAffineU64) + sizeof(uint64_t))];
} ZcScAffineSlot;

_Static_assert(sizeof(ZcScAffineSlot) == ZC_SC_CACHELINE,
               "ZcScAffineSlot must be 128-byte cache-line padded");

typedef struct {
    const uint64_t *a;
    const uint64_t *b;
    uint64_t *out_x;
    size_t n;
    ZcScAffineSlot slots[ZC_SC_MAX_THREADS];
} ZcScAffineCtx;

static inline void zc_sc_affine_phase1_worker(uint32_t wid, uint32_t p, void *raw) {
    ZcScAffineCtx *ctx = (ZcScAffineCtx *)raw;
    size_t lo = zc_sc_chunk_bound(ctx->n, p, wid);
    size_t hi = zc_sc_chunk_bound(ctx->n, p, wid + 1u);
    ZcScAffineU64 acc = zc_sc_affine_id();
    for (size_t i = lo; i < hi; ++i) {
        ZcScAffineU64 step;
        step.a = ctx->a[i];
        step.b = ctx->b[i];
        acc = zc_sc_affine_compose(acc, step);
    }
    ctx->slots[wid].summary = acc;
}

static inline void zc_sc_affine_phase3_worker(uint32_t wid, uint32_t p, void *raw) {
    ZcScAffineCtx *ctx = (ZcScAffineCtx *)raw;
    size_t lo = zc_sc_chunk_bound(ctx->n, p, wid);
    size_t hi = zc_sc_chunk_bound(ctx->n, p, wid + 1u);
    uint64_t x = ctx->slots[wid].entry_state;
    for (size_t i = lo; i < hi; ++i) {
        x = ctx->a[i] * x + ctx->b[i];
        ctx->out_x[i] = x;
    }
}

static inline uint64_t zc_sc_affine_scan_parallel(
    const uint64_t *a,
    const uint64_t *b,
    size_t n,
    uint64_t init_x,
    uint32_t num_threads,
    uint64_t *out_x
) {
    if (a == NULL || b == NULL || n == 0u) {
        return init_x;
    }
    uint32_t p = zc_sc_clamp_threads(num_threads, n);
    if (p <= 1u) {
        return zc_sc_affine_scan_serial(a, b, n, init_x, out_x);
    }

    ZcScAffineCtx ctx;
    ctx.a = a;
    ctx.b = b;
    ctx.out_x = out_x;
    ctx.n = n;

    /* Phase 1: Parallel chunk summary fold. */
    zc_sc_parallel_dispatch(p, zc_sc_affine_phase1_worker, &ctx);

    /* Phase 2: O(P) serial prefix over chunk summaries. */
    uint64_t carry = init_x;
    for (uint32_t w = 0u; w < p; ++w) {
        ctx.slots[w].entry_state = carry;
        carry = zc_sc_affine_apply(ctx.slots[w].summary, carry);
    }

    /* Phase 3: Parallel local prefix apply (if caller requested full array). */
    if (out_x != NULL) {
        zc_sc_parallel_dispatch(p, zc_sc_affine_phase3_worker, &ctx);
    }
    return carry;
}

/* --- 3b: Tropical Min-Plus DP (`d_i = min(d_{i-1} + w_i, c_i)`) --- */

typedef struct {
    int64_t w;
    int64_t c;
} ZcScTropAffine;

/* Overflow-safe extended tropical addition (`+INF = ZC_SC_TROP_INF` absorbing). */
static inline int64_t zc_sc_trop_add(int64_t x, int64_t y) {
    if (x >= ZC_SC_TROP_INF || y >= ZC_SC_TROP_INF) {
        return ZC_SC_TROP_INF;
    }
    if (y > 0 && x > ZC_SC_TROP_INF - y) {
        return ZC_SC_TROP_INF;
    }
    if (y < 0 && x < -ZC_SC_TROP_INF - y) {
        return -ZC_SC_TROP_INF;
    }
    return x + y;
}

static inline int64_t zc_sc_trop_min(int64_t x, int64_t y) {
    return (x <= y) ? x : y;
}

static inline ZcScTropAffine zc_sc_trop_id(void) {
    ZcScTropAffine id;
    id.w = 0;
    id.c = ZC_SC_TROP_INF;
    return id;
}

static inline int64_t zc_sc_trop_apply(ZcScTropAffine f, int64_t d) {
    return zc_sc_trop_min(zc_sc_trop_add(d, f.w), f.c);
}

/* Apply `first`, then `second`. Certified associative in `ZcvidSupercoreCert`. */
static inline ZcScTropAffine zc_sc_trop_compose(ZcScTropAffine first, ZcScTropAffine second) {
    ZcScTropAffine out;
    out.w = zc_sc_trop_add(first.w, second.w);
    out.c = zc_sc_trop_min(zc_sc_trop_add(first.c, second.w), second.c);
    return out;
}

static inline int64_t zc_sc_trop_scan_serial(
    const int64_t *w,
    const int64_t *c,
    size_t n,
    int64_t init_d,
    int64_t *out_d
) {
    if (w == NULL || c == NULL || n == 0u) {
        return init_d;
    }
    int64_t d = init_d;
    for (size_t i = 0u; i < n; ++i) {
        d = zc_sc_trop_min(zc_sc_trop_add(d, w[i]), c[i]);
        if (out_d != NULL) {
            out_d[i] = d;
        }
    }
    return d;
}

typedef struct {
    ZC_SC_ALIGNAS(ZC_SC_CACHELINE) ZcScTropAffine summary;
    int64_t entry_d;
    uint8_t pad[ZC_SC_CACHELINE - (sizeof(ZcScTropAffine) + sizeof(int64_t))];
} ZcScTropSlot;

_Static_assert(sizeof(ZcScTropSlot) == ZC_SC_CACHELINE,
               "ZcScTropSlot must be 128-byte cache-line padded");

typedef struct {
    const int64_t *w;
    const int64_t *c;
    int64_t *out_d;
    size_t n;
    ZcScTropSlot slots[ZC_SC_MAX_THREADS];
} ZcScTropCtx;

static inline void zc_sc_trop_phase1_worker(uint32_t wid, uint32_t p, void *raw) {
    ZcScTropCtx *ctx = (ZcScTropCtx *)raw;
    size_t lo = zc_sc_chunk_bound(ctx->n, p, wid);
    size_t hi = zc_sc_chunk_bound(ctx->n, p, wid + 1u);
    ZcScTropAffine acc = zc_sc_trop_id();
    for (size_t i = lo; i < hi; ++i) {
        ZcScTropAffine step;
        step.w = ctx->w[i];
        step.c = ctx->c[i];
        acc = zc_sc_trop_compose(acc, step);
    }
    ctx->slots[wid].summary = acc;
}

static inline void zc_sc_trop_phase3_worker(uint32_t wid, uint32_t p, void *raw) {
    ZcScTropCtx *ctx = (ZcScTropCtx *)raw;
    size_t lo = zc_sc_chunk_bound(ctx->n, p, wid);
    size_t hi = zc_sc_chunk_bound(ctx->n, p, wid + 1u);
    int64_t d = ctx->slots[wid].entry_d;
    for (size_t i = lo; i < hi; ++i) {
        d = zc_sc_trop_min(zc_sc_trop_add(d, ctx->w[i]), ctx->c[i]);
        ctx->out_d[i] = d;
    }
}

static inline int64_t zc_sc_trop_scan_parallel(
    const int64_t *w,
    const int64_t *c,
    size_t n,
    int64_t init_d,
    uint32_t num_threads,
    int64_t *out_d
) {
    if (w == NULL || c == NULL || n == 0u) {
        return init_d;
    }
    uint32_t p = zc_sc_clamp_threads(num_threads, n);
    if (p <= 1u) {
        return zc_sc_trop_scan_serial(w, c, n, init_d, out_d);
    }

    ZcScTropCtx ctx;
    ctx.w = w;
    ctx.c = c;
    ctx.out_d = out_d;
    ctx.n = n;

    zc_sc_parallel_dispatch(p, zc_sc_trop_phase1_worker, &ctx);

    int64_t carry = init_d;
    for (uint32_t wid = 0u; wid < p; ++wid) {
        ctx.slots[wid].entry_d = carry;
        carry = zc_sc_trop_apply(ctx.slots[wid].summary, carry);
    }

    if (out_d != NULL) {
        zc_sc_parallel_dispatch(p, zc_sc_trop_phase3_worker, &ctx);
    }
    return carry;
}

/* --- 3c: 8-State JSON/Lexer FSM via Transition-Table Composition (`T2 o T1`) --- */

typedef enum {
    ZC_FSM_WS      = 0u,
    ZC_FSM_STRING  = 1u,
    ZC_FSM_ESCAPE  = 2u,
    ZC_FSM_NUMBER  = 3u,
    ZC_FSM_IDENT   = 4u,
    ZC_FSM_PUNCT   = 5u,
    ZC_FSM_COMMENT = 6u,
    ZC_FSM_ERROR   = 7u
} ZcScFsmJsonState;

typedef struct {
    uint8_t map[ZC_SC_FSM_STATES];
} ZcScFsmTable8;

typedef struct {
    uint8_t next[256][ZC_SC_FSM_STATES];
} ZcScFsmDef8;

static inline ZcScFsmTable8 zc_sc_fsm8_id(void) {
    ZcScFsmTable8 t;
    for (uint32_t q = 0u; q < ZC_SC_FSM_STATES; ++q) {
        t.map[q] = (uint8_t)q;
    }
    return t;
}

/* Composition: run `first`, then `second` (`second o first`). Certified associative. */
static inline ZcScFsmTable8 zc_sc_fsm8_compose(ZcScFsmTable8 first, ZcScFsmTable8 second) {
    ZcScFsmTable8 out;
    for (uint32_t q = 0u; q < ZC_SC_FSM_STATES; ++q) {
        uint8_t mid = first.map[q] & 7u;
        out.map[q] = second.map[mid] & 7u;
    }
    return out;
}

static inline uint8_t zc_sc_fsm8_json_classify_outside(uint32_t ch) {
    if (ch == ' ' || ch == '\t' || ch == '\r' || ch == '\n') {
        return (uint8_t)ZC_FSM_WS;
    }
    if (ch == '"') {
        return (uint8_t)ZC_FSM_STRING;
    }
    if (ch == '#' || ch == '/') {
        return (uint8_t)ZC_FSM_COMMENT;
    }
    if ((ch >= '0' && ch <= '9') || ch == '-') {
        return (uint8_t)ZC_FSM_NUMBER;
    }
    if ((ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') || ch == '_') {
        return (uint8_t)ZC_FSM_IDENT;
    }
    if (ch == '{' || ch == '}' || ch == '[' || ch == ']' || ch == ':' || ch == ',') {
        return (uint8_t)ZC_FSM_PUNCT;
    }
    return (uint8_t)ZC_FSM_ERROR;
}

static inline void zc_sc_fsm8_init_json_lexer(ZcScFsmDef8 *def) {
    if (def == NULL) {
        return;
    }
    for (uint32_t ch = 0u; ch < 256u; ++ch) {
        uint8_t outside = zc_sc_fsm8_json_classify_outside(ch);

        /* From WS / PUNCT */
        def->next[ch][ZC_FSM_WS] = outside;
        def->next[ch][ZC_FSM_PUNCT] = outside;

        /* From STRING */
        if (ch == '\\') {
            def->next[ch][ZC_FSM_STRING] = (uint8_t)ZC_FSM_ESCAPE;
        } else if (ch == '"') {
            def->next[ch][ZC_FSM_STRING] = (uint8_t)ZC_FSM_WS;
        } else if (ch < 0x20u) {
            def->next[ch][ZC_FSM_STRING] = (uint8_t)ZC_FSM_ERROR;
        } else {
            def->next[ch][ZC_FSM_STRING] = (uint8_t)ZC_FSM_STRING;
        }

        /* From ESCAPE (inside string) */
        def->next[ch][ZC_FSM_ESCAPE] = (ch < 0x20u) ? (uint8_t)ZC_FSM_ERROR : (uint8_t)ZC_FSM_STRING;

        /* From NUMBER */
        if ((ch >= '0' && ch <= '9') || ch == '.' || ch == 'e' || ch == 'E' ||
            ch == '+' || ch == '-') {
            def->next[ch][ZC_FSM_NUMBER] = (uint8_t)ZC_FSM_NUMBER;
        } else {
            def->next[ch][ZC_FSM_NUMBER] = outside;
        }

        /* From IDENT */
        if ((ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') ||
            (ch >= '0' && ch <= '9') || ch == '_') {
            def->next[ch][ZC_FSM_IDENT] = (uint8_t)ZC_FSM_IDENT;
        } else {
            def->next[ch][ZC_FSM_IDENT] = outside;
        }

        /* From COMMENT (runs until newline) */
        def->next[ch][ZC_FSM_COMMENT] = (ch == '\n') ? (uint8_t)ZC_FSM_WS : (uint8_t)ZC_FSM_COMMENT;

        /* From ERROR (recovers on newline) */
        def->next[ch][ZC_FSM_ERROR] = (ch == '\n') ? (uint8_t)ZC_FSM_WS : (uint8_t)ZC_FSM_ERROR;
    }
}

static inline uint8_t zc_sc_fsm8_scan_serial(
    const ZcScFsmDef8 *def,
    const uint8_t *bytes,
    size_t n,
    uint8_t init_state,
    uint8_t *out_states
) {
    uint8_t st = init_state & 7u;
    if (def == NULL || bytes == NULL || n == 0u) {
        return st;
    }
    for (size_t i = 0u; i < n; ++i) {
        st = def->next[bytes[i]][st] & 7u;
        if (out_states != NULL) {
            out_states[i] = st;
        }
    }
    return st;
}

typedef struct {
    ZC_SC_ALIGNAS(ZC_SC_CACHELINE) ZcScFsmTable8 summary;
    uint8_t entry_state;
    uint8_t pad[ZC_SC_CACHELINE - (sizeof(ZcScFsmTable8) + sizeof(uint8_t))];
} ZcScFsmSlot;

_Static_assert(sizeof(ZcScFsmSlot) == ZC_SC_CACHELINE,
               "ZcScFsmSlot must be 128-byte cache-line padded");

typedef struct {
    const ZcScFsmDef8 *def;
    const uint8_t *bytes;
    uint8_t *out_states;
    size_t n;
    ZcScFsmSlot slots[ZC_SC_MAX_THREADS];
} ZcScFsmCtx;

static inline void zc_sc_fsm8_phase1_worker(uint32_t wid, uint32_t p, void *raw) {
    ZcScFsmCtx *ctx = (ZcScFsmCtx *)raw;
    const ZcScFsmDef8 *def = ctx->def;
    const uint8_t *bytes = ctx->bytes;
    size_t lo = zc_sc_chunk_bound(ctx->n, p, wid);
    size_t hi = zc_sc_chunk_bound(ctx->n, p, wid + 1u);

    ZcScFsmTable8 tbl = zc_sc_fsm8_id();
    for (size_t i = lo; i < hi; ++i) {
        const uint8_t *row = def->next[bytes[i]];
        tbl.map[0] = row[tbl.map[0]] & 7u;
        tbl.map[1] = row[tbl.map[1]] & 7u;
        tbl.map[2] = row[tbl.map[2]] & 7u;
        tbl.map[3] = row[tbl.map[3]] & 7u;
        tbl.map[4] = row[tbl.map[4]] & 7u;
        tbl.map[5] = row[tbl.map[5]] & 7u;
        tbl.map[6] = row[tbl.map[6]] & 7u;
        tbl.map[7] = row[tbl.map[7]] & 7u;
    }
    ctx->slots[wid].summary = tbl;
}

static inline void zc_sc_fsm8_phase3_worker(uint32_t wid, uint32_t p, void *raw) {
    ZcScFsmCtx *ctx = (ZcScFsmCtx *)raw;
    const ZcScFsmDef8 *def = ctx->def;
    const uint8_t *bytes = ctx->bytes;
    uint8_t *out = ctx->out_states;
    size_t lo = zc_sc_chunk_bound(ctx->n, p, wid);
    size_t hi = zc_sc_chunk_bound(ctx->n, p, wid + 1u);

    uint8_t st = ctx->slots[wid].entry_state & 7u;
    for (size_t i = lo; i < hi; ++i) {
        st = def->next[bytes[i]][st] & 7u;
        out[i] = st;
    }
}

static inline uint8_t zc_sc_fsm8_scan_parallel(
    const ZcScFsmDef8 *def,
    const uint8_t *bytes,
    size_t n,
    uint8_t init_state,
    uint32_t num_threads,
    uint8_t *out_states
) {
    uint8_t st0 = init_state & 7u;
    if (def == NULL || bytes == NULL || n == 0u) {
        return st0;
    }
    uint32_t p = zc_sc_clamp_threads(num_threads, n);
    if (p <= 1u) {
        return zc_sc_fsm8_scan_serial(def, bytes, n, st0, out_states);
    }

    ZcScFsmCtx ctx;
    ctx.def = def;
    ctx.bytes = bytes;
    ctx.out_states = out_states;
    ctx.n = n;

    zc_sc_parallel_dispatch(p, zc_sc_fsm8_phase1_worker, &ctx);

    uint8_t carry = st0;
    for (uint32_t wid = 0u; wid < p; ++wid) {
        ctx.slots[wid].entry_state = carry;
        carry = ctx.slots[wid].summary.map[carry] & 7u;
    }

    if (out_states != NULL) {
        zc_sc_parallel_dispatch(p, zc_sc_fsm8_phase3_worker, &ctx);
    }
    return carry;
}

/* ============================================================================
 * Mechanism 4A — Lock-Free 3-Stage Decoupled Access-Execute-Verify Pipeline
 *                (128B-Padded SPSC Ring Buffers with Acquire/Release)
 * ============================================================================ */

typedef struct {
    uint64_t seq;
    uint64_t base_idx;
    uint32_t count;
    uint32_t eos;
    uint64_t data[ZC_SC_PIPE_BATCH];
} ZcScPipePacket;

typedef struct {
    ZC_SC_ALIGNAS(ZC_SC_CACHELINE) zc_sc_au64 head;
    uint64_t cached_tail;
    uint8_t pad_head[ZC_SC_CACHELINE - (sizeof(zc_sc_au64) + sizeof(uint64_t))];

    ZC_SC_ALIGNAS(ZC_SC_CACHELINE) zc_sc_au64 tail;
    uint64_t cached_head;
    uint8_t pad_tail[ZC_SC_CACHELINE - (sizeof(zc_sc_au64) + sizeof(uint64_t))];

    ZC_SC_ALIGNAS(ZC_SC_CACHELINE) ZcScPipePacket slots[ZC_SC_RING_CAP];
} ZcScSpscRing;

_Static_assert(offsetof(ZcScSpscRing, tail) >= ZC_SC_CACHELINE,
               "SPSC head and tail must be on distinct 128B cache lines");
_Static_assert(offsetof(ZcScSpscRing, slots) >= 2u * ZC_SC_CACHELINE,
               "SPSC slots must be separated from head/tail cache lines");

static inline void zc_sc_spsc_init(ZcScSpscRing *ring) {
    if (ring == NULL) {
        return;
    }
    zc_sc_u64_store_rlx(&ring->head, 0u);
    ring->cached_tail = 0u;
    zc_sc_u64_store_rlx(&ring->tail, 0u);
    ring->cached_head = 0u;
}

static inline bool zc_sc_spsc_try_push(ZcScSpscRing *ring, const ZcScPipePacket *pkt) {
    uint64_t h = zc_sc_u64_load_rlx(&ring->head);
    if ((h - ring->cached_tail) >= (uint64_t)ZC_SC_RING_CAP) {
        ring->cached_tail = zc_sc_u64_load_acq(&ring->tail);
        if ((h - ring->cached_tail) >= (uint64_t)ZC_SC_RING_CAP) {
            return false;
        }
    }
    ring->slots[h & (uint64_t)ZC_SC_RING_MASK] = *pkt;
    /* Release publishes packet payload before advancing head (ARM64 safe). */
    zc_sc_u64_store_rel(&ring->head, h + UINT64_C(1));
    return true;
}

static inline bool zc_sc_spsc_try_pop(ZcScSpscRing *ring, ZcScPipePacket *out_pkt) {
    uint64_t t = zc_sc_u64_load_rlx(&ring->tail);
    if (t == ring->cached_head) {
        ring->cached_head = zc_sc_u64_load_acq(&ring->head);
        if (t == ring->cached_head) {
            return false;
        }
    }
    *out_pkt = ring->slots[t & (uint64_t)ZC_SC_RING_MASK];
    /* Release guarantees slot read completes before producer can reuse it. */
    zc_sc_u64_store_rel(&ring->tail, t + UINT64_C(1));
    return true;
}

static inline void zc_sc_spsc_push_spin(ZcScSpscRing *ring, const ZcScPipePacket *pkt) {
    while (!zc_sc_spsc_try_push(ring, pkt)) {
        zc_sc_cpu_relax();
    }
}

static inline void zc_sc_spsc_pop_spin(ZcScSpscRing *ring, ZcScPipePacket *out_pkt) {
    while (!zc_sc_spsc_try_pop(ring, out_pkt)) {
        zc_sc_cpu_relax();
    }
}

/* Stage 0 kernel: zigzag-unencode + delta-reconstruct value. */
static inline uint64_t zc_sc_pipe_decode_step(uint64_t *delta_acc, uint64_t encoded) {
    uint64_t signed_mag = (encoded >> 1u) ^ (UINT64_C(0) - (encoded & UINT64_C(1)));
    *delta_acc += signed_mag;
    return *delta_acc;
}

/* Stage 1 kernel: 8-round deterministic ARX execution transform. */
static inline uint64_t zc_sc_pipe_execute_step(uint64_t decoded, uint64_t seed, uint64_t idx) {
    uint64_t x = decoded ^ seed ^ (idx * UINT64_C(0x9E3779B97F4A7C15));
    for (uint32_t r = 0u; r < 8u; ++r) {
        x ^= x >> 30u;
        x *= UINT64_C(0xBF58476D1CE4E5B9);
        x = zc_sc_rotl64(x, 17u) + UINT64_C(0x94D049BB133111EB);
        x ^= x >> 27u;
    }
    return x;
}

/* Stage 2 kernel: sequential cryptographic-style verification digest fold. */
static inline uint64_t zc_sc_pipe_verify_step(uint64_t digest, uint64_t executed, uint64_t idx) {
    uint64_t d = digest ^ executed ^ (idx + UINT64_C(1));
    d *= UINT64_C(0x100000001B3);
    return zc_sc_rotl64(d, 11u) ^ (d >> 23u);
}

typedef struct {
    uint64_t packets_decoded;
    uint64_t packets_executed;
    uint64_t packets_verified;
    uint64_t seq_errors;
    uint32_t threads_spawned;
    uint32_t pad0;
} ZcScPipe3Stats;

typedef struct {
    ZcScSpscRing ring01;
    ZcScSpscRing ring12;
    const uint64_t *encoded_deltas;
    uint64_t *out_exec;
    size_t n;
    uint64_t seed;

    ZC_SC_ALIGNAS(ZC_SC_CACHELINE) uint64_t stage0_packets;
    uint8_t pad_s0[ZC_SC_CACHELINE - sizeof(uint64_t)];

    ZC_SC_ALIGNAS(ZC_SC_CACHELINE) uint64_t stage1_packets;
    uint8_t pad_s1[ZC_SC_CACHELINE - sizeof(uint64_t)];
} ZcScPipe3Workspace;

static inline void zc_sc_pipe3_stage0_thread(void *raw) {
    ZcScPipe3Workspace *ws = (ZcScPipe3Workspace *)raw;
    const uint64_t *enc = ws->encoded_deltas;
    const size_t n = ws->n;
    uint64_t delta_acc = ws->seed;
    uint64_t seq = 0u;
    size_t pos = 0u;

    while (pos < n) {
        ZcScPipePacket pkt;
        memset(&pkt, 0, sizeof(pkt));
        pkt.seq = seq;
        pkt.base_idx = (uint64_t)pos;
        uint32_t cnt = 0u;
        while (cnt < ZC_SC_PIPE_BATCH && pos < n) {
            pkt.data[cnt] = zc_sc_pipe_decode_step(&delta_acc, enc[pos]);
            cnt += 1u;
            pos += 1u;
        }
        pkt.count = cnt;
        pkt.eos = 0u;
        zc_sc_spsc_push_spin(&ws->ring01, &pkt);
        seq += 1u;
    }

    ZcScPipePacket eos_pkt;
    memset(&eos_pkt, 0, sizeof(eos_pkt));
    eos_pkt.seq = seq;
    eos_pkt.eos = 1u;
    zc_sc_spsc_push_spin(&ws->ring01, &eos_pkt);
    ws->stage0_packets = seq;
}

static inline void zc_sc_pipe3_stage1_thread(void *raw) {
    ZcScPipe3Workspace *ws = (ZcScPipe3Workspace *)raw;
    uint64_t *out = ws->out_exec;
    const uint64_t seed = ws->seed;
    uint64_t processed = 0u;

    for (;;) {
        ZcScPipePacket pkt;
        zc_sc_spsc_pop_spin(&ws->ring01, &pkt);
        if (pkt.eos != 0u) {
            zc_sc_spsc_push_spin(&ws->ring12, &pkt);
            break;
        }
        for (uint32_t i = 0u; i < pkt.count; ++i) {
            uint64_t idx = pkt.base_idx + (uint64_t)i;
            uint64_t v = zc_sc_pipe_execute_step(pkt.data[i], seed, idx);
            pkt.data[i] = v;
            if (out != NULL) {
                out[(size_t)idx] = v;
            }
        }
        zc_sc_spsc_push_spin(&ws->ring12, &pkt);
        processed += 1u;
    }
    ws->stage1_packets = processed;
}

static inline void zc_sc_pipe3_serial_ref(
    const uint64_t *encoded_deltas,
    size_t n,
    uint64_t seed,
    uint64_t *out_exec,
    uint64_t *out_digest
) {
    uint64_t digest = UINT64_C(0xCBF29CE484222325) ^ seed;
    if (encoded_deltas == NULL || n == 0u) {
        if (out_digest != NULL) {
            *out_digest = digest;
        }
        return;
    }
    uint64_t delta_acc = seed;
    for (size_t i = 0u; i < n; ++i) {
        uint64_t dec = zc_sc_pipe_decode_step(&delta_acc, encoded_deltas[i]);
        uint64_t ex = zc_sc_pipe_execute_step(dec, seed, (uint64_t)i);
        if (out_exec != NULL) {
            out_exec[i] = ex;
        }
        digest = zc_sc_pipe_verify_step(digest, ex, (uint64_t)i);
    }
    if (out_digest != NULL) {
        *out_digest = digest;
    }
}

/*
 * Executes 3-stage lock-free software pipeline across 3 threads:
 *   Thread 1: Stage 0 (Decode/Decompress) -> ring01
 *   Thread 2: Stage 1 (Execute)           -> ring12
 *   Main    : Stage 2 (Verify/Hash)       <- ring12
 * 100% bit-exact parity with `zc_sc_pipe3_serial_ref`, 0 malloc, ARM64-safe.
 */
static inline void zc_sc_pipe3_run(
    const uint64_t *encoded_deltas,
    size_t n,
    uint64_t seed,
    uint64_t *out_exec,
    uint64_t *out_digest,
    ZcScPipe3Workspace *ws,
    ZcScPipe3Stats *out_stats
) {
    ZcScPipe3Stats stats;
    memset(&stats, 0, sizeof(stats));

    uint64_t digest = UINT64_C(0xCBF29CE484222325) ^ seed;
    if (encoded_deltas == NULL || ws == NULL || n == 0u) {
        if (out_digest != NULL) {
            *out_digest = digest;
        }
        if (out_stats != NULL) {
            *out_stats = stats;
        }
        return;
    }

    zc_sc_spsc_init(&ws->ring01);
    zc_sc_spsc_init(&ws->ring12);
    ws->encoded_deltas = encoded_deltas;
    ws->out_exec = out_exec;
    ws->n = n;
    ws->seed = seed;
    ws->stage0_packets = 0u;
    ws->stage1_packets = 0u;

    ZcScThread t_stage0;
    ZcScThread t_stage1;
    bool ok0 = zc_sc_thread_spawn(&t_stage0, zc_sc_pipe3_stage0_thread, ws);
    bool ok1 = false;
    if (ok0) {
        ok1 = zc_sc_thread_spawn(&t_stage1, zc_sc_pipe3_stage1_thread, ws);
    }

    if (!ok0 || !ok1) {
        /* Clean deadlock-free fallback if OS refused one of the worker threads. */
        if (ok0) {
            /* Drain ring01 inline, fusing Stage 1 (Execute) + Stage 2 (Verify). */
            uint64_t expected_seq = 0u;
            for (;;) {
                ZcScPipePacket pkt;
                zc_sc_spsc_pop_spin(&ws->ring01, &pkt);
                if (pkt.eos != 0u) {
                    if (pkt.seq != expected_seq) {
                        stats.seq_errors += 1u;
                    }
                    break;
                }
                if (pkt.seq != expected_seq) {
                    stats.seq_errors += 1u;
                }
                expected_seq += 1u;
                for (uint32_t i = 0u; i < pkt.count; ++i) {
                    uint64_t idx = pkt.base_idx + (uint64_t)i;
                    uint64_t v = zc_sc_pipe_execute_step(pkt.data[i], seed, idx);
                    if (out_exec != NULL) {
                        out_exec[(size_t)idx] = v;
                    }
                    digest = zc_sc_pipe_verify_step(digest, v, idx);
                }
                stats.packets_executed += 1u;
                stats.packets_verified += 1u;
            }
            zc_sc_thread_join(&t_stage0);
            stats.packets_decoded = ws->stage0_packets;
            stats.threads_spawned = 1u;
        } else {
            zc_sc_pipe3_serial_ref(encoded_deltas, n, seed, out_exec, &digest);
            stats.threads_spawned = 0u;
        }
    } else {
        /* Main thread runs Stage 2 (Verify / Hash) concurrently with Stages 0 & 1. */
        uint64_t expected_seq = 0u;
        for (;;) {
            ZcScPipePacket pkt;
            zc_sc_spsc_pop_spin(&ws->ring12, &pkt);
            if (pkt.eos != 0u) {
                if (pkt.seq != expected_seq) {
                    stats.seq_errors += 1u;
                }
                break;
            }
            if (pkt.seq != expected_seq) {
                stats.seq_errors += 1u;
            }
            expected_seq += 1u;
            for (uint32_t i = 0u; i < pkt.count; ++i) {
                digest = zc_sc_pipe_verify_step(digest, pkt.data[i], pkt.base_idx + (uint64_t)i);
            }
            stats.packets_verified += 1u;
        }

        zc_sc_thread_join(&t_stage0);
        zc_sc_thread_join(&t_stage1);
        stats.packets_decoded = ws->stage0_packets;
        stats.packets_executed = ws->stage1_packets;
        stats.threads_spawned = 2u;
    }

    if (out_digest != NULL) {
        *out_digest = digest;
    }
    if (out_stats != NULL) {
        *out_stats = stats;
    }
}

/* ============================================================================
 * Mechanism 4B — Speculative B-Branch & Depth-D Branch-Tree Lookahead Evaluator
 * ============================================================================ */

typedef uint32_t (*ZcScBranchCondFn)(uint64_t state, void *user_ctx);
typedef uint64_t (*ZcScBranchBodyFn)(uint64_t state, uint32_t branch_id, void *user_ctx);

typedef struct {
    ZC_SC_ALIGNAS(ZC_SC_CACHELINE) uint64_t result;
    uint8_t pad[ZC_SC_CACHELINE - sizeof(uint64_t)];
} ZcScBranchSlot;

_Static_assert(sizeof(ZcScBranchSlot) == ZC_SC_CACHELINE,
               "ZcScBranchSlot must be 128-byte cache-line padded");

typedef struct {
    uint64_t init_state;
    uint32_t num_branches;
    uint32_t selected_branch;
    ZcScBranchCondFn cond_fn;
    ZcScBranchBodyFn body_fn;
    void *user_ctx;
    ZcScBranchSlot slots[ZC_SC_MAX_BRANCHES];
} ZcScBranchSelectCtx;

static inline void zc_sc_branch_select_worker(uint32_t wid, uint32_t num_workers, void *raw) {
    ZcScBranchSelectCtx *ctx = (ZcScBranchSelectCtx *)raw;
    if (wid == 0u) {
        /* Worker 0 computes the slow branch predicate AND any extra branch slot. */
        uint32_t sel = ctx->cond_fn(ctx->init_state, ctx->user_ctx);
        ctx->selected_branch = (sel < ctx->num_branches) ? sel : (sel % ctx->num_branches);
    } else {
        uint32_t b_idx = wid - 1u;
        for (uint32_t b = b_idx; b < ctx->num_branches; b += (num_workers - 1u)) {
            ctx->slots[b].result = ctx->body_fn(ctx->init_state, b, ctx->user_ctx);
        }
    }
}

static inline uint64_t zc_sc_branch_select_serial(
    uint64_t state,
    uint32_t num_branches,
    ZcScBranchCondFn cond_fn,
    ZcScBranchBodyFn body_fn,
    void *user_ctx,
    uint32_t *out_selected
) {
    if (cond_fn == NULL || body_fn == NULL || num_branches == 0u) {
        if (out_selected != NULL) {
            *out_selected = 0u;
        }
        return state;
    }
    uint32_t b = (num_branches > ZC_SC_MAX_BRANCHES) ? ZC_SC_MAX_BRANCHES : num_branches;
    uint32_t sel = cond_fn(state, user_ctx);
    if (sel >= b) {
        sel %= b;
    }
    if (out_selected != NULL) {
        *out_selected = sel;
    }
    return body_fn(state, sel, user_ctx);
}

/*
 * 1-Level B-Way Speculative Branch Evaluator:
 * Evaluates slow condition concurrently with all B speculative branch bodies
 * across (B + 1) cores, then selects the exact winning branch in O(1).
 */
static inline uint64_t zc_sc_branch_select_parallel(
    uint64_t state,
    uint32_t num_branches,
    ZcScBranchCondFn cond_fn,
    ZcScBranchBodyFn body_fn,
    void *user_ctx,
    uint32_t *out_selected
) {
    if (cond_fn == NULL || body_fn == NULL || num_branches == 0u) {
        if (out_selected != NULL) {
            *out_selected = 0u;
        }
        return state;
    }
    uint32_t b = (num_branches > ZC_SC_MAX_BRANCHES) ? ZC_SC_MAX_BRANCHES : num_branches;
    if (b == 1u) {
        return zc_sc_branch_select_serial(state, 1u, cond_fn, body_fn, user_ctx, out_selected);
    }

    ZcScBranchSelectCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.init_state = state;
    ctx.num_branches = b;
    ctx.cond_fn = cond_fn;
    ctx.body_fn = body_fn;
    ctx.user_ctx = user_ctx;

    /* 1 thread for predicate + B threads for speculative branch bodies. */
    zc_sc_parallel_dispatch(b + 1u, zc_sc_branch_select_worker, &ctx);

    if (out_selected != NULL) {
        *out_selected = ctx.selected_branch;
    }
    return ctx.slots[ctx.selected_branch].result;
}

/* Depth-D (1 <= D <= 3, B = 2^D <= 8 leaf paths) Speculative Branch-Tree Lookahead. */
typedef uint32_t (*ZcScTreeCondFn)(uint64_t state, uint64_t input, uint32_t level, void *user_ctx);
typedef uint64_t (*ZcScTreeStepFn)(uint64_t state, uint64_t input, uint32_t bit, uint32_t level, void *user_ctx);

typedef struct {
    ZC_SC_ALIGNAS(ZC_SC_CACHELINE) uint64_t final_state;
    uint32_t valid;
    uint32_t pad0;
    uint8_t pad[ZC_SC_CACHELINE - (sizeof(uint64_t) + 2u * sizeof(uint32_t))];
} ZcScTreeLeafSlot;

_Static_assert(sizeof(ZcScTreeLeafSlot) == ZC_SC_CACHELINE,
               "ZcScTreeLeafSlot must be 128-byte cache-line padded");

typedef struct {
    uint64_t init_state;
    const uint64_t *inputs;
    uint32_t depth;
    uint32_t num_paths;
    ZcScTreeCondFn cond_fn;
    ZcScTreeStepFn step_fn;
    void *user_ctx;
    ZcScTreeLeafSlot leaves[ZC_SC_MAX_BRANCHES];
} ZcScBranchTreeCtx;

static inline void zc_sc_branch_tree_worker(uint32_t wid, uint32_t num_workers, void *raw) {
    ZcScBranchTreeCtx *ctx = (ZcScBranchTreeCtx *)raw;
    for (uint32_t path = wid; path < ctx->num_paths; path += num_workers) {
        uint64_t st = ctx->init_state;
        uint32_t ok = 1u;
        for (uint32_t lvl = 0u; lvl < ctx->depth; ++lvl) {
            uint32_t spec_bit = (path >> lvl) & 1u;
            uint32_t actual_bit = ctx->cond_fn(st, ctx->inputs[lvl], lvl, ctx->user_ctx) & 1u;
            if (actual_bit != spec_bit) {
                ok = 0u;
            }
            st = ctx->step_fn(st, ctx->inputs[lvl], spec_bit, lvl, ctx->user_ctx);
        }
        ctx->leaves[path].final_state = st;
        ctx->leaves[path].valid = ok;
    }
}

static inline uint64_t zc_sc_branch_tree_serial(
    uint64_t init_state,
    const uint64_t *inputs,
    uint32_t depth,
    ZcScTreeCondFn cond_fn,
    ZcScTreeStepFn step_fn,
    void *user_ctx,
    uint32_t *out_path_bits
) {
    if (inputs == NULL || cond_fn == NULL || step_fn == NULL || depth == 0u) {
        if (out_path_bits != NULL) {
            *out_path_bits = 0u;
        }
        return init_state;
    }
    uint32_t d = (depth > ZC_SC_MAX_TREE_DEPTH) ? ZC_SC_MAX_TREE_DEPTH : depth;
    uint64_t st = init_state;
    uint32_t bits = 0u;
    for (uint32_t lvl = 0u; lvl < d; ++lvl) {
        uint32_t b = cond_fn(st, inputs[lvl], lvl, user_ctx) & 1u;
        bits |= (b << lvl);
        st = step_fn(st, inputs[lvl], b, lvl, user_ctx);
    }
    if (out_path_bits != NULL) {
        *out_path_bits = bits;
    }
    return st;
}

/*
 * Evaluates all 2^D leaf trajectories in parallel across 2^D cores, then selects
 * the unique valid path matching actual conditions at every depth 0..D-1.
 * Certified by `ZcvidSupercoreCert.branch_tree_unique_path_exact`.
 */
static inline uint64_t zc_sc_branch_tree_parallel(
    uint64_t init_state,
    const uint64_t *inputs,
    uint32_t depth,
    ZcScTreeCondFn cond_fn,
    ZcScTreeStepFn step_fn,
    void *user_ctx,
    uint32_t *out_path_bits
) {
    if (inputs == NULL || cond_fn == NULL || step_fn == NULL || depth == 0u) {
        if (out_path_bits != NULL) {
            *out_path_bits = 0u;
        }
        return init_state;
    }
    uint32_t d = (depth > ZC_SC_MAX_TREE_DEPTH) ? ZC_SC_MAX_TREE_DEPTH : depth;
    uint32_t num_paths = 1u << d;

    ZcScBranchTreeCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.init_state = init_state;
    ctx.inputs = inputs;
    ctx.depth = d;
    ctx.num_paths = num_paths;
    ctx.cond_fn = cond_fn;
    ctx.step_fn = step_fn;
    ctx.user_ctx = user_ctx;

    zc_sc_parallel_dispatch(num_paths, zc_sc_branch_tree_worker, &ctx);

    for (uint32_t p = 0u; p < num_paths; ++p) {
        if (ctx.leaves[p].valid != 0u) {
            if (out_path_bits != NULL) {
                *out_path_bits = p;
            }
            return ctx.leaves[p].final_state;
        }
    }

    /* Unreachable by Lean theorem `branch_tree_unique_path_exact`; safe fallback. */
    return zc_sc_branch_tree_serial(init_state, inputs, d, cond_fn, step_fn, user_ctx, out_path_bits);
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_SUPERCORE_H */
