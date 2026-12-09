/*
 * ZC 5.0 — Proof-Carrying Automatic Parallelization Runtime (`zcvid_par_for.h`)
 *
 * Strictly ISO C11 header-only runtime:
 *   - ZERO dynamic heap allocation (no malloc/calloc/realloc/free, no <stdlib.h>)
 *   - ZERO IEEE binary-radix fractional types (exact integer arithmetic only)
 *   - Fixed-capacity stack worker slots (ZC_PAR_MAX_THREADS = 16)
 *   - Portable POSIX <pthread.h> (Linux/macOS) + Win32 CreateThread (#ifdef _WIN32)
 *   - Mechanically certified by `lean4/ZcvidParForCert.lean` (Lean 4.36.0 Core)
 *
 * Components:
 *   1. `zc_par_for_range`              — Balanced zero-malloc fork-join parallel loop
 *   2. `zc_par_reduce_i64` / `_u64`    — Bit-exact deterministic monoid tree reduction
 *   3. `zc_par_stencil_1d_red_black`   — 2-phase race-free even/odd parallel stencil
 *   4. `zc_farkas_check_par_accesses`  — Exact Farkas/Diophantine affine verifier
 */

#ifndef ZCVID_PAR_FOR_H
#define ZCVID_PAR_FOR_H

#include <limits.h>
#include <stdalign.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#ifdef _WIN32
#  ifndef WIN32_LEAN_AND_MEAN
#    define WIN32_LEAN_AND_MEAN
#  endif
#  include <windows.h>
#else
#  include <pthread.h>
#  if !defined(__STDC_NO_ATOMICS__)
#    include <stdatomic.h>
#    define ZC_PAR_USE_PERSISTENT_POOL 1
#  endif
#endif

#ifndef ZC_PAR_CACHELINE
#  if defined(__aarch64__) || defined(_M_ARM64) || defined(__APPLE__)
#    define ZC_PAR_CACHELINE 128
#  else
#    define ZC_PAR_CACHELINE 64
#  endif
#endif

#if defined(__GNUC__) || defined(__clang__)
#  define ZC_PAR_UNUSED __attribute__((unused))
#else
#  define ZC_PAR_UNUSED
#endif

static inline void zc_par_cpu_relax(void) {
#if defined(_MSC_VER) && !defined(__clang__)
    YieldProcessor();
#elif defined(__aarch64__) || defined(__arm__)
    __asm__ __volatile__("yield" ::: "memory");
#elif defined(__x86_64__) || defined(__i386__)
    __asm__ __volatile__("pause" ::: "memory");
#endif
}

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * Constants & Low-Level UB-Free Integer Helpers
 * ============================================================================ */

#define ZC_PAR_MAX_THREADS  16u
#define ZC_PAR_MAX_ACCESSES 32u

static inline uint64_t zc_par_i64_to_u64(int64_t s) {
    uint64_t u = 0u;
    memcpy(&u, &s, sizeof(u));
    return u;
}

static inline int64_t zc_par_u64_to_i64(uint64_t u) {
    int64_t s = 0;
    memcpy(&s, &u, sizeof(s));
    return s;
}

static inline int64_t zc_par_add_wrap_i64(int64_t a, int64_t b) {
    return zc_par_u64_to_i64(zc_par_i64_to_u64(a) + zc_par_i64_to_u64(b));
}

static inline int64_t zc_par_mul_wrap_i64(int64_t a, int64_t b) {
    return zc_par_u64_to_i64(zc_par_i64_to_u64(a) * zc_par_i64_to_u64(b));
}

static inline int64_t zc_par_xor_i64(int64_t a, int64_t b) {
    return zc_par_u64_to_i64(zc_par_i64_to_u64(a) ^ zc_par_i64_to_u64(b));
}

/*
 * Overflow-safe Lean-verified balanced chunk boundary:
 *   offset(k) = k * (span / P) + (k * (span % P)) / P == (k * span) / P
 * Certified by `ZcvidParForCert.chunkLo_overflow_safe_eq` and
 * `ZcvidParForCert.chunk_partition_covers_range`.
 */
static inline int64_t zc_par_chunk_bound(int64_t lo, uint64_t span, uint32_t num_threads, uint32_t k) {
    uint64_t p = (uint64_t)num_threads;
    uint64_t ku = (uint64_t)k;
    uint64_t q = span / p;
    uint64_t r = span % p;
    uint64_t off = ku * q + (ku * r) / p;
    return zc_par_u64_to_i64(zc_par_i64_to_u64(lo) + off);
}

/* ============================================================================
 * Component 1: Zero-Malloc Balanced Fork-Join `zc_par_for_range`
 * ============================================================================ */

typedef void (*ZcParRangeFn)(int64_t chunk_lo, int64_t chunk_hi, uint32_t worker_id, void *ctx);

typedef struct {
    _Alignas(ZC_PAR_CACHELINE) ZcParRangeFn fn;
    void *ctx;
    int64_t chunk_lo;
    int64_t chunk_hi;
    uint32_t worker_id;
    uint32_t started;
} ZcParTaskSlot;

#if defined(ZC_PAR_USE_PERSISTENT_POOL)

struct ZcParPoolTag;

typedef struct {
    struct ZcParPoolTag *pool;
    uint32_t worker_id;
} ZcParPoolWorkerArg;

typedef struct {
    _Alignas(ZC_PAR_CACHELINE) atomic_uint req_epoch;
    atomic_uint done_epoch;
    ZcParRangeFn fn;
    void *ctx;
    int64_t chunk_lo;
    int64_t chunk_hi;
    uint32_t worker_id;
    uint32_t started;
} ZcParPoolSlot;

typedef struct ZcParPoolTag {
    _Alignas(ZC_PAR_CACHELINE) atomic_uint busy;
    _Alignas(ZC_PAR_CACHELINE) atomic_uint sleeping;
    _Alignas(ZC_PAR_CACHELINE) atomic_uint shutdown;
    uint32_t spawned;
    uint32_t target_epoch[ZC_PAR_MAX_THREADS];
    pthread_mutex_t mtx;
    pthread_cond_t cv;
    pthread_t threads[ZC_PAR_MAX_THREADS];
    ZcParPoolWorkerArg wargs[ZC_PAR_MAX_THREADS];
    ZcParPoolSlot slots[ZC_PAR_MAX_THREADS];
} ZcParPool;

static ZcParPool g_zc_par_pool = {
    .mtx = PTHREAD_MUTEX_INITIALIZER,
    .cv  = PTHREAD_COND_INITIALIZER
};

ZC_PAR_UNUSED
static void *zc_par_pool_worker_main(void *arg) {
    ZcParPoolWorkerArg *wa = (ZcParPoolWorkerArg *)arg;
    uint32_t wid = wa->worker_id;
    ZcParPool *pool = wa->pool;
    ZcParPoolSlot *slot = &pool->slots[wid];
    uint32_t seen_epoch = 0u;

    for (;;) {
        uint32_t cur = atomic_load_explicit(&slot->req_epoch, memory_order_acquire);
        uint32_t spins = 0u;
        while (cur == seen_epoch) {
            if (atomic_load_explicit(&pool->shutdown, memory_order_acquire) != 0u) {
                return NULL;
            }
            if (spins < 65536u) {
                zc_par_cpu_relax();
                spins += 1u;
                cur = atomic_load_explicit(&slot->req_epoch, memory_order_acquire);
            } else {
                (void)pthread_mutex_lock(&pool->mtx);
                (void)atomic_fetch_add_explicit(&pool->sleeping, 1u, memory_order_seq_cst);
                cur = atomic_load_explicit(&slot->req_epoch, memory_order_seq_cst);
                while (cur == seen_epoch &&
                       atomic_load_explicit(&pool->shutdown, memory_order_seq_cst) == 0u) {
                    (void)pthread_cond_wait(&pool->cv, &pool->mtx);
                    cur = atomic_load_explicit(&slot->req_epoch, memory_order_seq_cst);
                }
                (void)atomic_fetch_sub_explicit(&pool->sleeping, 1u, memory_order_release);
                (void)pthread_mutex_unlock(&pool->mtx);
                spins = 0u;
            }
        }
        seen_epoch = cur;
        if (atomic_load_explicit(&pool->shutdown, memory_order_acquire) != 0u) {
            return NULL;
        }
        if (slot->chunk_lo < slot->chunk_hi && slot->fn != NULL) {
            slot->fn(slot->chunk_lo, slot->chunk_hi, wid, slot->ctx);
        }
        atomic_store_explicit(&slot->done_epoch, seen_epoch, memory_order_release);
    }
}

static inline void zc_par_pool_init(ZcParPool *pool) {
    if (pool == NULL) {
        return;
    }
    memset(pool, 0, sizeof(*pool));
    atomic_init(&pool->busy, 0u);
    atomic_init(&pool->sleeping, 0u);
    atomic_init(&pool->shutdown, 0u);
    for (uint32_t k = 0u; k < ZC_PAR_MAX_THREADS; ++k) {
        atomic_init(&pool->slots[k].req_epoch, 0u);
        atomic_init(&pool->slots[k].done_epoch, 0u);
    }
    (void)pthread_mutex_init(&pool->mtx, NULL);
    (void)pthread_cond_init(&pool->cv, NULL);
}

static inline void zc_par_pool_stop_workers(ZcParPool *pool) {
    if (pool == NULL || pool->spawned == 0u) {
        return;
    }
    (void)pthread_mutex_lock(&pool->mtx);
    atomic_store_explicit(&pool->shutdown, 1u, memory_order_seq_cst);
    (void)pthread_cond_broadcast(&pool->cv);
    (void)pthread_mutex_unlock(&pool->mtx);
    for (uint32_t k = 1u; k <= pool->spawned; ++k) {
        (void)pthread_join(pool->threads[k], NULL);
        atomic_store_explicit(&pool->slots[k].req_epoch, 0u, memory_order_relaxed);
        atomic_store_explicit(&pool->slots[k].done_epoch, 0u, memory_order_relaxed);
        pool->target_epoch[k] = 0u;
    }
    pool->spawned = 0u;
    atomic_store_explicit(&pool->shutdown, 0u, memory_order_relaxed);
}

static inline void zc_par_pool_destroy(ZcParPool *pool) {
    if (pool == NULL) {
        return;
    }
    zc_par_pool_stop_workers(pool);
    (void)pthread_cond_destroy(&pool->cv);
    (void)pthread_mutex_destroy(&pool->mtx);
}

#if defined(__GNUC__) || defined(__clang__)
__attribute__((destructor))
#endif
ZC_PAR_UNUSED
static void zc_par_pool_shutdown(void) {
    zc_par_pool_stop_workers(&g_zc_par_pool);
}

#elif defined(_WIN32)
typedef struct ZcParPoolTag {
    uint32_t initialized;
    uint32_t pad0;
} ZcParPool;

static inline void zc_par_pool_init(ZcParPool *pool) {
    if (pool != NULL) {
        pool->initialized = 1u;
        pool->pad0 = 0u;
    }
}

static inline void zc_par_pool_destroy(ZcParPool *pool) {
    if (pool != NULL) {
        pool->initialized = 0u;
    }
}

static inline DWORD WINAPI zc_par_win32_trampoline(LPVOID arg) {
    ZcParTaskSlot *slot = (ZcParTaskSlot *)arg;
    slot->fn(slot->chunk_lo, slot->chunk_hi, slot->worker_id, slot->ctx);
    return 0;
}
#else
typedef struct ZcParPoolTag {
    uint32_t initialized;
    uint32_t pad0;
} ZcParPool;

static inline void zc_par_pool_init(ZcParPool *pool) {
    if (pool != NULL) {
        pool->initialized = 1u;
        pool->pad0 = 0u;
    }
}

static inline void zc_par_pool_destroy(ZcParPool *pool) {
    if (pool != NULL) {
        pool->initialized = 0u;
    }
}

static inline void *zc_par_pthread_trampoline(void *arg) {
    ZcParTaskSlot *slot = (ZcParTaskSlot *)arg;
    slot->fn(slot->chunk_lo, slot->chunk_hi, slot->worker_id, slot->ctx);
    return NULL;
}
#endif

static inline uint32_t zc_par_effective_threads(uint64_t span, int64_t min_chunk, uint32_t max_threads) {
    uint32_t p = max_threads;
    if (p > ZC_PAR_MAX_THREADS) {
        p = ZC_PAR_MAX_THREADS;
    }
    if (p <= 1u || span <= 1u) {
        return 1u;
    }
    if (min_chunk > 0) {
        uint64_t mc = (uint64_t)min_chunk;
        if (span <= mc) {
            return 1u;
        }
        uint64_t max_chunks = span / mc;
        if (max_chunks < (uint64_t)p) {
            p = (uint32_t)max_chunks;
        }
    }
    if ((uint64_t)p > span) {
        p = (uint32_t)span;
    }
    return (p < 1u) ? 1u : p;
}

static inline void zc_par_pool_for_range(
    ZcParPool *pool,
    int64_t lo,
    int64_t hi,
    int64_t min_chunk,
    uint32_t max_threads,
    ZcParRangeFn fn,
    void *ctx
) {
    if (fn == NULL || hi <= lo) {
        return;
    }

    uint64_t span = zc_par_i64_to_u64(hi) - zc_par_i64_to_u64(lo);
    uint32_t p = zc_par_effective_threads(span, min_chunk, max_threads);

    /* Automatic sequential fast-path: zero thread creation overhead */
    if (p <= 1u) {
        fn(lo, hi, 0u, ctx);
        return;
    }

#if defined(ZC_PAR_USE_PERSISTENT_POOL)
    if (pool == NULL) {
        pool = &g_zc_par_pool;
    }
    if (atomic_exchange_explicit(&pool->busy, 1u, memory_order_acquire) == 0u) {
        uint64_t pu = (uint64_t)p;
        uint64_t q = span / pu;
        uint64_t r = span % pu;
        uint64_t lo_u = zc_par_i64_to_u64(lo);
        uint32_t need_workers = p - 1u;

        /* Lazy-spawn persistent workers up to need_workers (0 malloc, reused across all loops) */
        if (pool->spawned < need_workers) {
            for (uint32_t k = pool->spawned + 1u; k <= need_workers; ++k) {
                pool->wargs[k].pool = pool;
                pool->wargs[k].worker_id = k;
                pool->target_epoch[k] = 0u;
                atomic_store_explicit(&pool->slots[k].req_epoch, 0u, memory_order_relaxed);
                atomic_store_explicit(&pool->slots[k].done_epoch, 0u, memory_order_relaxed);
                if (pthread_create(&pool->threads[k], NULL, zc_par_pool_worker_main, &pool->wargs[k]) == 0) {
                    pool->spawned = k;
                } else {
                    break;
                }
            }
        }
        uint32_t eff_p = (pool->spawned + 1u < p) ? (pool->spawned + 1u) : p;
        if (eff_p <= 1u) {
            atomic_store_explicit(&pool->busy, 0u, memory_order_release);
            fn(lo, hi, 0u, ctx);
            return;
        }
        if (eff_p != p) {
            pu = (uint64_t)eff_p;
            q = span / pu;
            r = span % pu;
        }
        int64_t lo0 = zc_par_u64_to_i64(lo_u);
        int64_t hi0 = zc_par_u64_to_i64(lo_u + q + r / pu);
        for (uint32_t k = 1u; k < eff_p; ++k) {
            uint64_t ku = (uint64_t)k;
            uint64_t ku1 = ku + 1u;
            uint64_t off0 = ku * q + (ku * r) / pu;
            uint64_t off1 = ku1 * q + (ku1 * r) / pu;
            ZcParPoolSlot *slot = &pool->slots[k];
            slot->fn = fn;
            slot->ctx = ctx;
            slot->chunk_lo = zc_par_u64_to_i64(lo_u + off0);
            slot->chunk_hi = zc_par_u64_to_i64(lo_u + off1);
            slot->worker_id = k;
            slot->started = 1u;
            uint32_t next_ep = pool->target_epoch[k] + 1u;
            pool->target_epoch[k] = next_ep;
            atomic_store_explicit(&slot->req_epoch, next_ep, memory_order_release);
        }
        atomic_thread_fence(memory_order_seq_cst);
        if (atomic_load_explicit(&pool->sleeping, memory_order_relaxed) > 0u) {
            (void)pthread_mutex_lock(&pool->mtx);
            (void)pthread_cond_broadcast(&pool->cv);
            (void)pthread_mutex_unlock(&pool->mtx);
        }
        if (lo0 < hi0) {
            fn(lo0, hi0, 0u, ctx);
        }
        for (uint32_t k = 1u; k < eff_p; ++k) {
            uint32_t target = pool->target_epoch[k];
            while (atomic_load_explicit(&pool->slots[k].done_epoch, memory_order_acquire) != target) {
                zc_par_cpu_relax();
            }
        }
        atomic_store_explicit(&pool->busy, 0u, memory_order_release);
        return;
    }
    /* Nested/re-entrant fallback: execute chunks sequentially with exact partition */
    for (uint32_t k = 0u; k < p; ++k) {
        int64_t clo = zc_par_chunk_bound(lo, span, p, k);
        int64_t chi = zc_par_chunk_bound(lo, span, p, k + 1u);
        if (clo < chi) {
            fn(clo, chi, k, ctx);
        }
    }
    return;
#else
    (void)pool;
    ZcParTaskSlot slots[ZC_PAR_MAX_THREADS];
    for (uint32_t k = 0u; k < p; ++k) {
        slots[k].fn = fn;
        slots[k].ctx = ctx;
        slots[k].chunk_lo = zc_par_chunk_bound(lo, span, p, k);
        slots[k].chunk_hi = zc_par_chunk_bound(lo, span, p, k + 1u);
        slots[k].worker_id = k;
        slots[k].started = 0u;
    }

#ifdef _WIN32
    HANDLE handles[ZC_PAR_MAX_THREADS];
    DWORD handle_count = 0u;
    for (uint32_t k = 1u; k < p; ++k) {
        if (slots[k].chunk_lo < slots[k].chunk_hi) {
            HANDLE h = CreateThread(NULL, 0, zc_par_win32_trampoline, &slots[k], 0, NULL);
            if (h != NULL) {
                handles[handle_count++] = h;
                slots[k].started = 1u;
            }
        }
    }

    /* Main thread executes chunk 0 concurrently */
    if (slots[0].chunk_lo < slots[0].chunk_hi) {
        fn(slots[0].chunk_lo, slots[0].chunk_hi, 0u, ctx);
    }

    /* Fallback execution for any chunk whose worker thread could not be spawned */
    for (uint32_t k = 1u; k < p; ++k) {
        if (slots[k].started == 0u && slots[k].chunk_lo < slots[k].chunk_hi) {
            fn(slots[k].chunk_lo, slots[k].chunk_hi, k, ctx);
        }
    }

    if (handle_count > 0u) {
        WaitForMultipleObjects(handle_count, handles, TRUE, INFINITE);
        for (DWORD i = 0u; i < handle_count; ++i) {
            CloseHandle(handles[i]);
        }
    }
#else
    pthread_t threads[ZC_PAR_MAX_THREADS];
    for (uint32_t k = 1u; k < p; ++k) {
        if (slots[k].chunk_lo < slots[k].chunk_hi) {
            if (pthread_create(&threads[k], NULL, zc_par_pthread_trampoline, &slots[k]) == 0) {
                slots[k].started = 1u;
            }
        }
    }

    /* Main thread executes chunk 0 concurrently */
    if (slots[0].chunk_lo < slots[0].chunk_hi) {
        fn(slots[0].chunk_lo, slots[0].chunk_hi, 0u, ctx);
    }

    /* Fallback execution if OS refused a worker thread */
    for (uint32_t k = 1u; k < p; ++k) {
        if (slots[k].started == 0u && slots[k].chunk_lo < slots[k].chunk_hi) {
            fn(slots[k].chunk_lo, slots[k].chunk_hi, k, ctx);
        }
    }

    for (uint32_t k = 1u; k < p; ++k) {
        if (slots[k].started != 0u) {
            (void)pthread_join(threads[k], NULL);
        }
    }
#endif
#endif
}

static inline void zc_par_for_range(
    int64_t lo,
    int64_t hi,
    int64_t min_chunk,
    uint32_t max_threads,
    ZcParRangeFn fn,
    void *ctx
) {
#if defined(ZC_PAR_USE_PERSISTENT_POOL)
    zc_par_pool_for_range(&g_zc_par_pool, lo, hi, min_chunk, max_threads, fn, ctx);
#else
    zc_par_pool_for_range(NULL, lo, hi, min_chunk, max_threads, fn, ctx);
#endif
}

/* ============================================================================
 * Component 2: Deterministic Bit-Exact Monoid Tree Reduction
 * ============================================================================ */

typedef enum {
    ZC_MONOID_ADD = 0,
    ZC_MONOID_MUL = 1,
    ZC_MONOID_XOR = 2,
    ZC_MONOID_MIN = 3,
    ZC_MONOID_MAX = 4
} ZcMonoidOp;

typedef int64_t  (*ZcParMapI64Fn)(int64_t idx, void *ctx);
typedef uint64_t (*ZcParMapU64Fn)(int64_t idx, void *ctx);

static inline int64_t zc_monoid_identity_i64(ZcMonoidOp op) {
    switch (op) {
        case ZC_MONOID_ADD: return 0;
        case ZC_MONOID_MUL: return 1;
        case ZC_MONOID_XOR: return 0;
        case ZC_MONOID_MIN: return INT64_MAX;
        case ZC_MONOID_MAX: return INT64_MIN;
    }
    return 0;
}

static inline int64_t zc_monoid_combine_i64(ZcMonoidOp op, int64_t a, int64_t b) {
    switch (op) {
        case ZC_MONOID_ADD: return zc_par_add_wrap_i64(a, b);
        case ZC_MONOID_MUL: return zc_par_mul_wrap_i64(a, b);
        case ZC_MONOID_XOR: return zc_par_xor_i64(a, b);
        case ZC_MONOID_MIN: return (a < b) ? a : b;
        case ZC_MONOID_MAX: return (a > b) ? a : b;
    }
    return a;
}

static inline uint64_t zc_monoid_identity_u64(ZcMonoidOp op) {
    switch (op) {
        case ZC_MONOID_ADD: return 0u;
        case ZC_MONOID_MUL: return 1u;
        case ZC_MONOID_XOR: return 0u;
        case ZC_MONOID_MIN: return UINT64_MAX;
        case ZC_MONOID_MAX: return 0u;
    }
    return 0u;
}

static inline uint64_t zc_monoid_combine_u64(ZcMonoidOp op, uint64_t a, uint64_t b) {
    switch (op) {
        case ZC_MONOID_ADD: return a + b;
        case ZC_MONOID_MUL: return a * b;
        case ZC_MONOID_XOR: return a ^ b;
        case ZC_MONOID_MIN: return (a < b) ? a : b;
        case ZC_MONOID_MAX: return (a > b) ? a : b;
    }
    return a;
}

/* Cache-line-padded private accumulator slots (0 false sharing) */
typedef struct {
    _Alignas(64) int64_t value;
    uint8_t pad[56];
} ZcParAccumI64;

typedef struct {
    _Alignas(64) uint64_t value;
    uint8_t pad[56];
} ZcParAccumU64;

_Static_assert(sizeof(ZcParAccumI64) == 64u, "ZcParAccumI64 must be 64-byte cache-line padded");
_Static_assert(sizeof(ZcParAccumU64) == 64u, "ZcParAccumU64 must be 64-byte cache-line padded");

typedef struct {
    ZcMonoidOp op;
    ZcParMapI64Fn map_fn;
    void *user_ctx;
    ZcParAccumI64 slots[ZC_PAR_MAX_THREADS];
} ZcParReduceI64Ctx;

static inline void zc_par_reduce_i64_worker(int64_t chunk_lo, int64_t chunk_hi, uint32_t worker_id, void *raw_ctx) {
    ZcParReduceI64Ctx *rctx = (ZcParReduceI64Ctx *)raw_ctx;
    ZcMonoidOp op = rctx->op;
    ZcParMapI64Fn map_fn = rctx->map_fn;
    void *uctx = rctx->user_ctx;
    int64_t acc = zc_monoid_identity_i64(op);

    switch (op) {
        case ZC_MONOID_ADD:
            for (int64_t i = chunk_lo; i < chunk_hi; ++i) {
                acc = zc_par_add_wrap_i64(acc, map_fn(i, uctx));
            }
            break;
        case ZC_MONOID_MUL:
            for (int64_t i = chunk_lo; i < chunk_hi; ++i) {
                acc = zc_par_mul_wrap_i64(acc, map_fn(i, uctx));
            }
            break;
        case ZC_MONOID_XOR:
            for (int64_t i = chunk_lo; i < chunk_hi; ++i) {
                acc = zc_par_xor_i64(acc, map_fn(i, uctx));
            }
            break;
        case ZC_MONOID_MIN:
            for (int64_t i = chunk_lo; i < chunk_hi; ++i) {
                int64_t v = map_fn(i, uctx);
                if (v < acc) {
                    acc = v;
                }
            }
            break;
        case ZC_MONOID_MAX:
            for (int64_t i = chunk_lo; i < chunk_hi; ++i) {
                int64_t v = map_fn(i, uctx);
                if (v > acc) {
                    acc = v;
                }
            }
            break;
    }

    rctx->slots[worker_id].value = acc;
}

static inline int64_t zc_par_reduce_i64(
    int64_t lo,
    int64_t hi,
    int64_t min_chunk,
    uint32_t max_threads,
    ZcMonoidOp op,
    ZcParMapI64Fn map_fn,
    void *ctx
) {
    int64_t id = zc_monoid_identity_i64(op);
    if (map_fn == NULL || hi <= lo) {
        return id;
    }

    uint64_t span = zc_par_i64_to_u64(hi) - zc_par_i64_to_u64(lo);
    uint32_t p = zc_par_effective_threads(span, min_chunk, max_threads);

    ZcParReduceI64Ctx rctx;
    rctx.op = op;
    rctx.map_fn = map_fn;
    rctx.user_ctx = ctx;
    for (uint32_t k = 0u; k < p; ++k) {
        rctx.slots[k].value = id;
    }

    zc_par_for_range(lo, hi, min_chunk, p, zc_par_reduce_i64_worker, &rctx);

    /* Deterministic combination in chunk order 0..P-1 (certified bit-exact) */
    int64_t total = id;
    for (uint32_t k = 0u; k < p; ++k) {
        total = zc_monoid_combine_i64(op, total, rctx.slots[k].value);
    }
    return total;
}

typedef struct {
    ZcMonoidOp op;
    ZcParMapU64Fn map_fn;
    void *user_ctx;
    ZcParAccumU64 slots[ZC_PAR_MAX_THREADS];
} ZcParReduceU64Ctx;

static inline void zc_par_reduce_u64_worker(int64_t chunk_lo, int64_t chunk_hi, uint32_t worker_id, void *raw_ctx) {
    ZcParReduceU64Ctx *rctx = (ZcParReduceU64Ctx *)raw_ctx;
    ZcMonoidOp op = rctx->op;
    ZcParMapU64Fn map_fn = rctx->map_fn;
    void *uctx = rctx->user_ctx;
    uint64_t acc = zc_monoid_identity_u64(op);

    switch (op) {
        case ZC_MONOID_ADD:
            for (int64_t i = chunk_lo; i < chunk_hi; ++i) {
                acc += map_fn(i, uctx);
            }
            break;
        case ZC_MONOID_MUL:
            for (int64_t i = chunk_lo; i < chunk_hi; ++i) {
                acc *= map_fn(i, uctx);
            }
            break;
        case ZC_MONOID_XOR:
            for (int64_t i = chunk_lo; i < chunk_hi; ++i) {
                acc ^= map_fn(i, uctx);
            }
            break;
        case ZC_MONOID_MIN:
            for (int64_t i = chunk_lo; i < chunk_hi; ++i) {
                uint64_t v = map_fn(i, uctx);
                if (v < acc) {
                    acc = v;
                }
            }
            break;
        case ZC_MONOID_MAX:
            for (int64_t i = chunk_lo; i < chunk_hi; ++i) {
                uint64_t v = map_fn(i, uctx);
                if (v > acc) {
                    acc = v;
                }
            }
            break;
    }

    rctx->slots[worker_id].value = acc;
}

static inline uint64_t zc_par_reduce_u64(
    int64_t lo,
    int64_t hi,
    int64_t min_chunk,
    uint32_t max_threads,
    ZcMonoidOp op,
    ZcParMapU64Fn map_fn,
    void *ctx
) {
    uint64_t id = zc_monoid_identity_u64(op);
    if (map_fn == NULL || hi <= lo) {
        return id;
    }

    uint64_t span = zc_par_i64_to_u64(hi) - zc_par_i64_to_u64(lo);
    uint32_t p = zc_par_effective_threads(span, min_chunk, max_threads);

    ZcParReduceU64Ctx rctx;
    rctx.op = op;
    rctx.map_fn = map_fn;
    rctx.user_ctx = ctx;
    for (uint32_t k = 0u; k < p; ++k) {
        rctx.slots[k].value = id;
    }

    zc_par_for_range(lo, hi, min_chunk, p, zc_par_reduce_u64_worker, &rctx);

    /* Deterministic combination in chunk order 0..P-1 (certified bit-exact) */
    uint64_t total = id;
    for (uint32_t k = 0u; k < p; ++k) {
        total = zc_monoid_combine_u64(op, total, rctx.slots[k].value);
    }
    return total;
}

/* ============================================================================
 * Component 2b: Vectorizable Chunked Parallel Monoid Reduction
 *   Eliminates per-element indirect function calls so GCC/Clang auto-vectorize
 *   each worker's tight inner loop (`[chunk_lo, chunk_hi)`).
 *   Certified by `ZcvidRecursionAndPerfCert.par_reduce_range_eq_elementwise`.
 * ============================================================================ */

typedef int64_t  (*ZcParChunkI64Fn)(int64_t chunk_lo, int64_t chunk_hi, uint32_t worker_id, void *ctx);
typedef uint64_t (*ZcParChunkU64Fn)(int64_t chunk_lo, int64_t chunk_hi, uint32_t worker_id, void *ctx);

typedef struct {
    _Alignas(ZC_PAR_CACHELINE) int64_t value;
    uint8_t pad[ZC_PAR_CACHELINE - sizeof(int64_t)];
} ZcParRangeAccumI64;

typedef struct {
    _Alignas(ZC_PAR_CACHELINE) uint64_t value;
    uint8_t pad[ZC_PAR_CACHELINE - sizeof(uint64_t)];
} ZcParRangeAccumU64;

typedef struct {
    ZcParChunkI64Fn chunk_fn;
    void *user_ctx;
    ZcParRangeAccumI64 slots[ZC_PAR_MAX_THREADS];
} ZcParReduceRangeI64Ctx;

static inline void zc_par_reduce_range_i64_worker(
    int64_t chunk_lo,
    int64_t chunk_hi,
    uint32_t worker_id,
    void *raw_ctx
) {
    ZcParReduceRangeI64Ctx *rctx = (ZcParReduceRangeI64Ctx *)raw_ctx;
    rctx->slots[worker_id].value = rctx->chunk_fn(chunk_lo, chunk_hi, worker_id, rctx->user_ctx);
}

static inline int64_t zc_par_pool_reduce_range_i64(
    ZcParPool *pool,
    int64_t lo,
    int64_t hi,
    int64_t min_chunk,
    uint32_t max_threads,
    ZcMonoidOp op,
    ZcParChunkI64Fn chunk_fn,
    void *ctx
) {
    int64_t id = zc_monoid_identity_i64(op);
    if (chunk_fn == NULL || hi <= lo) {
        return id;
    }

    uint64_t span = zc_par_i64_to_u64(hi) - zc_par_i64_to_u64(lo);
    uint32_t p = zc_par_effective_threads(span, min_chunk, max_threads);
    if (p <= 1u) {
        return chunk_fn(lo, hi, 0u, ctx);
    }

    ZcParReduceRangeI64Ctx rctx;
    rctx.chunk_fn = chunk_fn;
    rctx.user_ctx = ctx;
    for (uint32_t k = 0u; k < p; ++k) {
        rctx.slots[k].value = id;
    }

    zc_par_pool_for_range(pool, lo, hi, min_chunk, p, zc_par_reduce_range_i64_worker, &rctx);

    int64_t total = id;
    for (uint32_t k = 0u; k < p; ++k) {
        total = zc_monoid_combine_i64(op, total, rctx.slots[k].value);
    }
    return total;
}

static inline int64_t zc_par_reduce_range_i64(
    int64_t lo,
    int64_t hi,
    int64_t min_chunk,
    uint32_t max_threads,
    ZcMonoidOp op,
    ZcParChunkI64Fn chunk_fn,
    void *ctx
) {
#if defined(ZC_PAR_USE_PERSISTENT_POOL)
    return zc_par_pool_reduce_range_i64(&g_zc_par_pool, lo, hi, min_chunk, max_threads, op, chunk_fn, ctx);
#else
    return zc_par_pool_reduce_range_i64(NULL, lo, hi, min_chunk, max_threads, op, chunk_fn, ctx);
#endif
}

typedef struct {
    ZcParChunkU64Fn chunk_fn;
    void *user_ctx;
    ZcParRangeAccumU64 slots[ZC_PAR_MAX_THREADS];
} ZcParReduceRangeU64Ctx;

static inline void zc_par_reduce_range_u64_worker(
    int64_t chunk_lo,
    int64_t chunk_hi,
    uint32_t worker_id,
    void *raw_ctx
) {
    ZcParReduceRangeU64Ctx *rctx = (ZcParReduceRangeU64Ctx *)raw_ctx;
    rctx->slots[worker_id].value = rctx->chunk_fn(chunk_lo, chunk_hi, worker_id, rctx->user_ctx);
}

static inline uint64_t zc_par_pool_reduce_range_u64(
    ZcParPool *pool,
    int64_t lo,
    int64_t hi,
    int64_t min_chunk,
    uint32_t max_threads,
    ZcMonoidOp op,
    ZcParChunkU64Fn chunk_fn,
    void *ctx
) {
    uint64_t id = zc_monoid_identity_u64(op);
    if (chunk_fn == NULL || hi <= lo) {
        return id;
    }

    uint64_t span = zc_par_i64_to_u64(hi) - zc_par_i64_to_u64(lo);
    uint32_t p = zc_par_effective_threads(span, min_chunk, max_threads);
    if (p <= 1u) {
        return chunk_fn(lo, hi, 0u, ctx);
    }

    ZcParReduceRangeU64Ctx rctx;
    rctx.chunk_fn = chunk_fn;
    rctx.user_ctx = ctx;
    for (uint32_t k = 0u; k < p; ++k) {
        rctx.slots[k].value = id;
    }

    zc_par_pool_for_range(pool, lo, hi, min_chunk, p, zc_par_reduce_range_u64_worker, &rctx);

    uint64_t total = id;
    for (uint32_t k = 0u; k < p; ++k) {
        total = zc_monoid_combine_u64(op, total, rctx.slots[k].value);
    }
    return total;
}

static inline uint64_t zc_par_reduce_range_u64(
    int64_t lo,
    int64_t hi,
    int64_t min_chunk,
    uint32_t max_threads,
    ZcMonoidOp op,
    ZcParChunkU64Fn chunk_fn,
    void *ctx
) {
#if defined(ZC_PAR_USE_PERSISTENT_POOL)
    return zc_par_pool_reduce_range_u64(&g_zc_par_pool, lo, hi, min_chunk, max_threads, op, chunk_fn, ctx);
#else
    return zc_par_pool_reduce_range_u64(NULL, lo, hi, min_chunk, max_threads, op, chunk_fn, ctx);
#endif
}

/* ============================================================================
 * Component 3: 2-Phase Red-Black Parallel Stencil Driver
 * ============================================================================ */

typedef void (*ZcParStencil1DFn)(int64_t idx, void *ctx);

typedef struct {
    int64_t first_idx;
    ZcParStencil1DFn fn;
    void *user_ctx;
} ZcParRedBlackCtx;

static inline void zc_par_rb_phase_worker(int64_t chunk_lo, int64_t chunk_hi, uint32_t worker_id, void *raw_ctx) {
    (void)worker_id;
    ZcParRedBlackCtx *rb = (ZcParRedBlackCtx *)raw_ctx;
    int64_t first = rb->first_idx;
    ZcParStencil1DFn fn = rb->fn;
    void *uctx = rb->user_ctx;
    for (int64_t k = chunk_lo; k < chunk_hi; ++k) {
        fn(first + 2 * k, uctx);
    }
}

/*
 * Executes a 1D stencil over `[lo, hi)` in 2 strictly race-free phases:
 *   Phase 0 (Red):   all even indices in `[lo, hi)` in parallel, then full join barrier.
 *   Phase 1 (Black): all odd  indices in `[lo, hi)` in parallel, then full join barrier.
 * Certified by `ZcvidParForCert.red_black_even_odd_independent`.
 */
static inline void zc_par_stencil_1d_red_black(
    int64_t lo,
    int64_t hi,
    int64_t min_chunk,
    uint32_t max_threads,
    ZcParStencil1DFn fn,
    void *ctx
) {
    if (fn == NULL || hi <= lo) {
        return;
    }

    /* Phase 0: even indices `2 * k` inside `[lo, hi)` */
    int64_t even_first = ((zc_par_i64_to_u64(lo) & 1u) == 0u) ? lo : (lo + 1);
    if (even_first < hi) {
        int64_t even_count = ((hi - 1) - even_first) / 2 + 1;
        ZcParRedBlackCtx rb_even;
        rb_even.first_idx = even_first;
        rb_even.fn = fn;
        rb_even.user_ctx = ctx;
        zc_par_for_range(0, even_count, min_chunk, max_threads, zc_par_rb_phase_worker, &rb_even);
    }

    /* Phase 1: odd indices `2 * k + 1` inside `[lo, hi)` */
    int64_t odd_first = ((zc_par_i64_to_u64(lo) & 1u) != 0u) ? lo : (lo + 1);
    if (odd_first < hi) {
        int64_t odd_count = ((hi - 1) - odd_first) / 2 + 1;
        ZcParRedBlackCtx rb_odd;
        rb_odd.first_idx = odd_first;
        rb_odd.fn = fn;
        rb_odd.user_ctx = ctx;
        zc_par_for_range(0, odd_count, min_chunk, max_threads, zc_par_rb_phase_worker, &rb_odd);
    }
}

/* ============================================================================
 * Component 4: Exact C11 Farkas / Diophantine Affine Dependency Verifier
 * ============================================================================ */

typedef struct {
    uint32_t array_id;
    uint32_t is_write; /* 1 = write, 0 = read */
    int64_t coeff_a;   /* index(i) = coeff_a * i + offset_b */
    int64_t offset_b;
} ZcParAffineAccess;

typedef enum {
    ZC_PAR_CERT_RACE_FREE = 0,
    ZC_PAR_CERT_CONFLICT  = 1,
    ZC_PAR_CERT_INVALID   = 2
} ZcParCertStatus;

typedef enum {
    ZC_FARKAS_TRIVIAL_RANGE    = 0,
    ZC_FARKAS_ALL_CERTIFIED    = 1,
    ZC_FARKAS_WITNESS_FOUND    = 2,
    ZC_FARKAS_INVALID_INPUT    = 3
} ZcParFarkasReason;

typedef struct {
    ZcParCertStatus status;
    ZcParFarkasReason reason;
    uint32_t access_a_idx;
    uint32_t access_b_idx;
    int64_t iter_a;
    int64_t iter_b;
    int64_t collided_index;
} ZcParFarkasResult;

static inline int64_t zc_farkas_floor_div(int64_t num, int64_t den) {
    /* Precondition: den > 0 */
    int64_t q = num / den;
    int64_t r = num % den;
    if (r < 0) {
        q -= 1;
    }
    return q;
}

static inline int64_t zc_farkas_ceil_div(int64_t num, int64_t den) {
    /* Precondition: den > 0 */
    int64_t q = num / den;
    int64_t r = num % den;
    if (r > 0) {
        q += 1;
    }
    return q;
}

static inline int64_t zc_farkas_mod_pos(int64_t x, int64_t m) {
    /* Precondition: m > 0. Returns r in [0, m - 1]. */
    int64_t r = x % m;
    if (r < 0) {
        r += m;
    }
    return r;
}

/* Overflow-free Russian-peasant modular multiplication: (a * b) % m for m > 0 */
static inline uint64_t zc_farkas_mul_mod_u64(uint64_t a, uint64_t b, uint64_t m) {
    uint64_t res = 0u;
    a %= m;
    b %= m;
    while (b > 0u) {
        if ((b & 1u) != 0u) {
            uint64_t diff = m - res;
            res = (a >= diff) ? (a - diff) : (res + a);
        }
        b >>= 1u;
        if (b > 0u) {
            uint64_t diff = m - a;
            a = (a >= diff) ? (a - diff) : (a + a);
        }
    }
    return res;
}

/* Iterative extended Euclidean algorithm: for u >= 0, v >= 0 (not both 0),
 * returns g = gcd(u, v) > 0 and sets (*out_x, *out_y) with u * x + v * y = g. */
static inline int64_t zc_farkas_egcd(int64_t u, int64_t v, int64_t *out_x, int64_t *out_y) {
    int64_t old_r = u, r = v;
    int64_t old_s = 1, s = 0;
    int64_t old_t = 0, t = 1;
    while (r != 0) {
        int64_t q = old_r / r;
        int64_t tmp_r = old_r - q * r;
        old_r = r;
        r = tmp_r;

        int64_t tmp_s = old_s - q * s;
        old_s = s;
        s = tmp_s;

        int64_t tmp_t = old_t - q * t;
        old_t = t;
        t = tmp_t;
    }
    *out_x = old_s;
    *out_y = old_t;
    return old_r;
}

static inline bool zc_farkas_check_pair(
    const ZcParAffineAccess *acc1,
    const ZcParAffineAccess *acc2,
    int64_t lo,
    int64_t hi,
    int64_t *out_iter_a,
    int64_t *out_iter_b,
    int64_t *out_idx
) {
    int64_t a1 = acc1->coeff_a;
    int64_t b1 = acc1->offset_b;
    int64_t a2 = acc2->coeff_a;
    int64_t b2 = acc2->offset_b;
    int64_t span = hi - lo;

    /* Fewer than 2 iterations => cross-iteration conflict (i != j) impossible */
    if (span <= 1) {
        return false;
    }

    /* Fast Farkas Certificate 1: Bounding-box interval separation */
    int64_t f1_lo = a1 * lo + b1;
    int64_t f1_hi = a1 * (hi - 1) + b1;
    int64_t min1 = (f1_lo < f1_hi) ? f1_lo : f1_hi;
    int64_t max1 = (f1_lo > f1_hi) ? f1_lo : f1_hi;

    int64_t f2_lo = a2 * lo + b2;
    int64_t f2_hi = a2 * (hi - 1) + b2;
    int64_t min2 = (f2_lo < f2_hi) ? f2_lo : f2_hi;
    int64_t max2 = (f2_lo > f2_hi) ? f2_lo : f2_hi;

    if (max1 < min2 || max2 < min1) {
        return false;
    }

    /* Degenerate constant accesses: a1 == 0 or a2 == 0 */
    if (a1 == 0 && a2 == 0) {
        if (b1 != b2) {
            return false;
        }
        *out_iter_a = lo;
        *out_iter_b = lo + 1;
        *out_idx = b1;
        return true;
    }

    if (a1 == 0) {
        int64_t rhs = b1 - b2;
        if (rhs % a2 != 0) {
            return false;
        }
        int64_t j = rhs / a2;
        if (j < lo || j >= hi) {
            return false;
        }
        *out_iter_a = (j == lo) ? (lo + 1) : lo;
        *out_iter_b = j;
        *out_idx = b1;
        return true;
    }

    if (a2 == 0) {
        int64_t rhs = b2 - b1;
        if (rhs % a1 != 0) {
            return false;
        }
        int64_t i = rhs / a1;
        if (i < lo || i >= hi) {
            return false;
        }
        *out_iter_a = i;
        *out_iter_b = (i == lo) ? (lo + 1) : lo;
        *out_idx = b2;
        return true;
    }

    /* General affine case: a1 != 0 and a2 != 0.
     * Shift i = lo + i', j = lo + j' so i', j' in [0, span - 1].
     * Equation: a1 * i' - a2 * j' = (a2 * lo + b2) - (a1 * lo + b1) = c. */
    int64_t c = (a2 * lo + b2) - (a1 * lo + b1);
    int64_t u1 = (a1 > 0) ? a1 : -a1;
    int64_t u2 = (a2 > 0) ? a2 : -a2;
    int64_t x = 0, y = 0;
    int64_t g = zc_farkas_egcd(u1, u2, &x, &y);

    /* Fast Farkas Certificate 2: GCD non-divisibility (subsumes multi-lane stride!) */
    if (c % g != 0) {
        return false;
    }

    int64_t a1p = a1 / g;
    int64_t a2p = a2 / g;
    int64_t cp  = c  / g;
    int64_t s1  = (a1 > 0) ? 1 : -1;
    int64_t m   = (a2p > 0) ? a2p : -a2p; /* |a2p| > 0 */

    /* Minimal non-negative particular solution i0 in [0, m - 1] */
    int64_t x_mod  = zc_farkas_mod_pos(s1 * x, m);
    int64_t cp_mod = zc_farkas_mod_pos(cp, m);
    int64_t i0     = (int64_t)zc_farkas_mul_mod_u64((uint64_t)x_mod, (uint64_t)cp_mod, (uint64_t)m);
    int64_t j0     = (a1p * i0 - cp) / a2p;

    /* General family: i'(t) = i0 + step_i * t, j'(t) = j0 + step_j * t with step_i = m > 0 */
    int64_t step_i = m;
    int64_t step_j = (a2p > 0) ? a1p : -a1p;

    /* Constrain 0 <= i'(t) <= span - 1 */
    int64_t t_lo = zc_farkas_ceil_div(-i0, step_i);
    int64_t t_hi = zc_farkas_floor_div((span - 1) - i0, step_i);

    /* Constrain 0 <= j'(t) <= span - 1 */
    int64_t t_lo2 = 0, t_hi2 = 0;
    if (step_j > 0) {
        t_lo2 = zc_farkas_ceil_div(-j0, step_j);
        t_hi2 = zc_farkas_floor_div((span - 1) - j0, step_j);
    } else {
        int64_t d = -step_j;
        t_lo2 = zc_farkas_ceil_div(j0 - (span - 1), d);
        t_hi2 = zc_farkas_floor_div(j0, d);
    }

    if (t_lo2 > t_lo) {
        t_lo = t_lo2;
    }
    if (t_hi2 < t_hi) {
        t_hi = t_hi2;
    }

    /* Farkas Certificate 3: Integer polytope empty */
    if (t_lo > t_hi) {
        return false;
    }

    /* Check smallest feasible t for cross-iteration witness i' != j' */
    int64_t ip = i0 + step_i * t_lo;
    int64_t jp = j0 + step_j * t_lo;
    if (ip == jp) {
        if (step_i == step_j) {
            /* All feasible solutions lie on diagonal i == j (same-iteration only) */
            return false;
        }
        if (t_lo == t_hi) {
            /* Unique feasible point lies on diagonal i == j */
            return false;
        }
        int64_t t_next = t_lo + 1;
        ip = i0 + step_i * t_next;
        jp = j0 + step_j * t_next;
    }

    *out_iter_a = lo + ip;
    *out_iter_b = lo + jp;
    *out_idx    = a1 * (lo + ip) + b1;
    return true;
}

static inline ZcParFarkasResult zc_farkas_check_par_accesses(
    const ZcParAffineAccess *accesses,
    uint32_t count,
    int64_t lo,
    int64_t hi
) {
    ZcParFarkasResult res;
    res.status = ZC_PAR_CERT_RACE_FREE;
    res.reason = ZC_FARKAS_ALL_CERTIFIED;
    res.access_a_idx = 0u;
    res.access_b_idx = 0u;
    res.iter_a = 0;
    res.iter_b = 0;
    res.collided_index = 0;

    if (count > ZC_PAR_MAX_ACCESSES || (count > 0u && accesses == NULL)) {
        res.status = ZC_PAR_CERT_INVALID;
        res.reason = ZC_FARKAS_INVALID_INPUT;
        return res;
    }

    if (hi <= lo || (hi - lo) <= 1 || count == 0u) {
        res.reason = ZC_FARKAS_TRIVIAL_RANGE;
        return res;
    }

    for (uint32_t p = 0u; p < count; ++p) {
        /* 1. Self-dependence WAW check on write access p */
        if (accesses[p].is_write != 0u) {
            if (accesses[p].coeff_a == 0) {
                res.status = ZC_PAR_CERT_CONFLICT;
                res.reason = ZC_FARKAS_WITNESS_FOUND;
                res.access_a_idx = p;
                res.access_b_idx = p;
                res.iter_a = lo;
                res.iter_b = lo + 1;
                res.collided_index = accesses[p].offset_b;
                return res;
            }
            /* coeff_a != 0: certified injective by `affine_injective_no_waw` */
        }

        /* 2. Pairwise WAW / RAW / WAR checks for p < q on same array_id */
        for (uint32_t q = p + 1u; q < count; ++q) {
            if (accesses[p].array_id != accesses[q].array_id) {
                continue;
            }
            if (accesses[p].is_write == 0u && accesses[q].is_write == 0u) {
                continue; /* Read-Read never races */
            }

            int64_t ia = 0, ib = 0, idx = 0;
            if (zc_farkas_check_pair(&accesses[p], &accesses[q], lo, hi, &ia, &ib, &idx)) {
                res.status = ZC_PAR_CERT_CONFLICT;
                res.reason = ZC_FARKAS_WITNESS_FOUND;
                res.access_a_idx = p;
                res.access_b_idx = q;
                res.iter_a = ia;
                res.iter_b = ib;
                res.collided_index = idx;
                return res;
            }
        }
    }

    return res;
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_PAR_FOR_H */
