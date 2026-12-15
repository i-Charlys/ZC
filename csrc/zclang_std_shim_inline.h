/*
 * zclang_std_shim_inline.h — Wave 2 (#21) Header-Only Hot-Path Inline Shim
 *
 * Exposes zero-call-overhead `static inline` hot paths for ZcLang stdlib
 * primitives without requiring `--flto`, while sharing the exact static `.bss`
 * slot pools defined in `csrc/zclang_std_shim.c` via `extern` linkage.
 *
 * Exported `static inline` hot paths:
 *   - `zc_std_now_ns_inline()`
 *   - `zc_std_seqlock_read_u64x4_inline(h, out4, out4_len)`
 *   - `zc_std_seqlock_write_u64x4_inline(h, a, b, c, d)`
 *   - `zc_std_tbuf_read_inline(h, dst, dst_len)` (alias: `zc_std_tbuf_read_latest_inline`)
 *   - `zc_std_tbuf_publish_inline(h, src, src_len)`
 *   - `zc_std_vvec_len_inline(h)` (alias: `zc_std_vvec_len_u64_inline`)
 *   - `zc_std_vvec_get_u64_inline(h, idx, out_err)`
 *   - `zc_std_vvec_push_u64_inline(h, v)`
 *   - `zc_std_smap_is_valid_inline(h)`
 *   - `zc_std_smap_len_inline(h)`
 *   - `zc_std_smap_get_inline(h, key, out_found)`
 *   - `zc_std_smap_put_inline(h, key, val)`
 *   - `zc_std_smap_del_inline(h, key)`
 *
 * Opt-in transparent macro redirection:
 *   Define `#define ZC_SHIM_HEADER_INLINE 1` before including this header
 *   (after any `extern` prototypes for `zc_std_*`) to redirect standard call
 *   sites directly to the `static inline` implementations.
 *
 * Guardrails:
 *   - ZERO dynamic heap allocation (zero malloc/calloc/realloc/free, zero <stdlib.h>).
 *   - Strictly ISO C11 (`-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG`)
 *     and UBSan clean across Linux, macOS ARM64, Windows MSVC/MinGW, and
 *     `-DZC_DMA_FORCE_NO_ATOMICS=1`.
 *   - Multi-TU safe: all hot functions are `static inline` and all pool arrays
 *     are declared `extern` here and defined once in `csrc/zclang_std_shim.c`.
 */

#ifndef ZCLANG_STD_SHIM_INLINE_H
#define ZCLANG_STD_SHIM_INLINE_H

#if defined(__linux__)
#  ifndef _GNU_SOURCE
#    define _GNU_SOURCE
#  endif
#elif defined(__APPLE__)
#  ifndef _DARWIN_C_SOURCE
#    define _DARWIN_C_SOURCE
#  endif
#elif !defined(_WIN32)
#  ifndef _POSIX_C_SOURCE
#    define _POSIX_C_SOURCE 200809L
#  endif
#  ifndef _DEFAULT_SOURCE
#    define _DEFAULT_SOURCE
#  endif
#endif

#if defined(ZC_SHIM_IMPL_TU)
#  define ZC_INLINE_WANT_CORE  ZC_SHIM_WANT_CORE_PRIMS
#  define ZC_INLINE_WANT_TIME  (ZC_SHIM_WANT_TIME || ZC_SHIM_WANT_NET)
#  define ZC_INLINE_WANT_VMEM  ZC_SHIM_WANT_VMEM
#  define ZC_INLINE_WANT_UMA   ZC_SHIM_WANT_UMA
#elif !defined(ZC_STD_SELECTIVE)
#  define ZC_INLINE_WANT_CORE  1
#  define ZC_INLINE_WANT_TIME  1
#  define ZC_INLINE_WANT_VMEM  1
#  define ZC_INLINE_WANT_UMA   1
#else
#  if defined(ZC_STD_NEED_VMEM)
#    define ZC_INLINE_WANT_VMEM 1
#  else
#    define ZC_INLINE_WANT_VMEM 0
#  endif
#  if defined(ZC_STD_NEED_UMA)
#    define ZC_INLINE_WANT_UMA 1
#  else
#    define ZC_INLINE_WANT_UMA 0
#  endif
#  if defined(ZC_STD_NEED_TIME) || defined(ZC_STD_NEED_NET) || defined(ZC_STD_NEED_URING)
#    define ZC_INLINE_WANT_TIME 1
#  else
#    define ZC_INLINE_WANT_TIME 0
#  endif
#  define ZC_INLINE_WANT_CORE (ZC_INLINE_WANT_VMEM || ZC_INLINE_WANT_UMA)
#endif

#if ZC_INLINE_WANT_VMEM
#  include "zc_vmem.h"
#endif
#if ZC_INLINE_WANT_UMA
#  include "zc_dma_uma.h"
#endif

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#ifdef _WIN32
#  if ZC_INLINE_WANT_CORE || ZC_INLINE_WANT_TIME
#    ifndef WIN32_LEAN_AND_MEAN
#      define WIN32_LEAN_AND_MEAN
#    endif
#    include <windows.h>
#  endif
#else
#  if ZC_INLINE_WANT_TIME
#    include <time.h>
#  endif
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * 1. Core Slot-State, Spinlock & O(1) Handle-Index Primitives
 * ========================================================================= */

#if ZC_INLINE_WANT_CORE
#ifndef ZC_SHIM_CORE_PRIMITIVES_DEFINED
#define ZC_SHIM_CORE_PRIMITIVES_DEFINED 1

static inline void zc_shim_cpu_relax(void) {
#if defined(_MSC_VER) && !defined(__clang__)
    YieldProcessor();
#elif defined(__aarch64__) || defined(__arm__)
    __asm__ __volatile__("yield" ::: "memory");
#elif defined(__x86_64__) || defined(__i386__)
    __asm__ __volatile__("pause" ::: "memory");
#endif
}

static inline int zc_shim_ptr_to_slot_idx(
    const void *handle,
    const void *pool_base,
    size_t elem_size,
    size_t max_slots
) {
    if (handle == NULL || elem_size == 0u) {
        return -1;
    }
    uintptr_t h = (uintptr_t)handle;
    uintptr_t base = (uintptr_t)pool_base;
    uintptr_t span = (uintptr_t)(elem_size * max_slots);
    if (h < base || (h - base) >= span) {
        return -1;
    }
    uintptr_t off = h - base;
    if ((off % (uintptr_t)elem_size) != 0u) {
        return -1;
    }
    return (int)(off / (uintptr_t)elem_size);
}

#define ZC_SLOT_READY_BIT 0x80000000u
#define ZC_SLOT_EXCL_BIT  0x40000000u

#if defined(_MSC_VER) && !defined(__clang__)
typedef volatile LONG zc_spinlock_t;
#define ZC_SPINLOCK_INIT 0L

static inline int zc_spinlock_try_lock(zc_spinlock_t *lock) {
    return InterlockedExchange(lock, 1L) == 0L;
}

static inline void zc_spinlock_lock(zc_spinlock_t *lock) {
    for (;;) {
        if (InterlockedExchange(lock, 1L) == 0L) {
            return;
        }
        while (*lock != 0L) {
            zc_shim_cpu_relax();
        }
    }
}

static inline void zc_spinlock_unlock(zc_spinlock_t *lock) {
    InterlockedExchange(lock, 0L);
}

typedef volatile LONG zc_slot_state_t;

static inline void zc_slot_state_init(zc_slot_state_t *st, uint32_t v) {
    InterlockedExchange(st, (LONG)v);
}

static inline LONG zc_msvc_load_long_rlx(const volatile LONG *st) {
#if defined(_M_ARM64)
    return ReadNoFence((volatile LONG *)st);
#else
    return *st;
#endif
}

static inline LONG zc_msvc_load_long_acq(const volatile LONG *st) {
#if defined(_M_ARM64)
    return ReadAcquire((volatile LONG *)st);
#elif defined(_M_X64) || defined(_M_AMD64) || defined(_M_IX86)
    LONG v = *st;
    _ReadWriteBarrier();
    return v;
#else
    LONG v = *st;
    MemoryBarrier();
    return v;
#endif
}

static inline bool zc_slot_state_is_ready(const zc_slot_state_t *st) {
    LONG v = zc_msvc_load_long_acq(st);
    return (((uint32_t)v) & ZC_SLOT_READY_BIT) != 0u;
}

static inline bool zc_slot_state_acquire(zc_slot_state_t *st) {
    LONG cur = zc_msvc_load_long_rlx(st);
    for (;;) {
        uint32_t u = (uint32_t)cur;
        if ((u & ZC_SLOT_READY_BIT) == 0u) {
            return false;
        }
        if ((u & ZC_SLOT_EXCL_BIT) != 0u) {
            zc_shim_cpu_relax();
            cur = zc_msvc_load_long_rlx(st);
            continue;
        }
        LONG prev = InterlockedCompareExchange(st, (LONG)(u + 1u), cur);
        if (prev == cur) {
            return true;
        }
        cur = prev;
    }
}

static inline void zc_slot_state_release(zc_slot_state_t *st) {
    (void)InterlockedDecrement(st);
}

static inline bool zc_slot_state_lock_excl(zc_slot_state_t *st) {
    for (;;) {
        uint32_t cur = (uint32_t)zc_msvc_load_long_rlx(st);
        if ((cur & ZC_SLOT_READY_BIT) == 0u) {
            return false;
        }
        if (cur != ZC_SLOT_READY_BIT) {
            zc_shim_cpu_relax();
            continue;
        }
        LONG expected = (LONG)ZC_SLOT_READY_BIT;
        LONG prev = InterlockedCompareExchange(st, (LONG)(ZC_SLOT_READY_BIT | ZC_SLOT_EXCL_BIT), expected);
        if (prev == expected) {
            return true;
        }
        if ((((uint32_t)prev) & ZC_SLOT_READY_BIT) == 0u) {
            return false;
        }
        zc_shim_cpu_relax();
    }
}

static inline void zc_slot_state_unlock_excl(zc_slot_state_t *st) {
    (void)InterlockedAnd(st, (LONG)(~ZC_SLOT_EXCL_BIT));
}

static inline bool zc_slot_state_try_close_idle(zc_slot_state_t *st) {
    LONG expected = (LONG)ZC_SLOT_READY_BIT;
    return InterlockedCompareExchange(st, 0L, expected) == expected;
}

static inline void zc_slot_state_close_drain(zc_slot_state_t *st) {
    (void)InterlockedAnd(st, (LONG)(~ZC_SLOT_READY_BIT));
    while ((((uint32_t)zc_msvc_load_long_acq(st)) & ~ZC_SLOT_READY_BIT) != 0u) {
        zc_shim_cpu_relax();
    }
}
#elif defined(__STDC_NO_ATOMICS__) || defined(ZC_DMA_FORCE_NO_ATOMICS)
typedef volatile uint32_t zc_spinlock_t;
#define ZC_SPINLOCK_INIT 0u

static inline int zc_spinlock_try_lock(zc_spinlock_t *lock) {
    if (*lock == 0u) {
        *lock = 1u;
        return 1;
    }
    return 0;
}

static inline void zc_spinlock_lock(zc_spinlock_t *lock) {
    while (*lock != 0u) {
        zc_shim_cpu_relax();
    }
    *lock = 1u;
}

static inline void zc_spinlock_unlock(zc_spinlock_t *lock) {
    *lock = 0u;
}

typedef volatile uint32_t zc_slot_state_t;

static inline void zc_slot_state_init(zc_slot_state_t *st, uint32_t v) {
    *st = v;
}

static inline bool zc_slot_state_is_ready(const zc_slot_state_t *st) {
    return ((*st) & ZC_SLOT_READY_BIT) != 0u;
}

static inline bool zc_slot_state_acquire(zc_slot_state_t *st) {
    uint32_t cur = *st;
    if ((cur & ZC_SLOT_READY_BIT) == 0u || (cur & ZC_SLOT_EXCL_BIT) != 0u) {
        return false;
    }
    *st = cur + 1u;
    return true;
}

static inline void zc_slot_state_release(zc_slot_state_t *st) {
    *st = (*st) - 1u;
}

static inline bool zc_slot_state_lock_excl(zc_slot_state_t *st) {
    if ((*st & ZC_SLOT_READY_BIT) == 0u) {
        return false;
    }
    *st = (*st) | ZC_SLOT_EXCL_BIT;
    return true;
}

static inline void zc_slot_state_unlock_excl(zc_slot_state_t *st) {
    *st = (*st) & ~ZC_SLOT_EXCL_BIT;
}

static inline bool zc_slot_state_try_close_idle(zc_slot_state_t *st) {
    if (*st == ZC_SLOT_READY_BIT) {
        *st = 0u;
        return true;
    }
    return false;
}

static inline void zc_slot_state_close_drain(zc_slot_state_t *st) {
    *st &= ~ZC_SLOT_READY_BIT;
}
#else
#include <stdatomic.h>
typedef atomic_uint zc_spinlock_t;
#define ZC_SPINLOCK_INIT 0u

static inline int zc_spinlock_try_lock(zc_spinlock_t *lock) {
    return atomic_exchange_explicit(lock, 1u, memory_order_acquire) == 0u;
}

static inline void zc_spinlock_lock(zc_spinlock_t *lock) {
    for (;;) {
        if (atomic_exchange_explicit(lock, 1u, memory_order_acquire) == 0u) {
            return;
        }
        while (atomic_load_explicit(lock, memory_order_relaxed) != 0u) {
            zc_shim_cpu_relax();
        }
    }
}

static inline void zc_spinlock_unlock(zc_spinlock_t *lock) {
    atomic_store_explicit(lock, 0u, memory_order_release);
}

typedef atomic_uint zc_slot_state_t;

static inline void zc_slot_state_init(zc_slot_state_t *st, uint32_t v) {
    atomic_store_explicit(st, v, memory_order_release);
}

static inline bool zc_slot_state_is_ready(const zc_slot_state_t *st) {
    return (atomic_load_explicit(st, memory_order_acquire) & ZC_SLOT_READY_BIT) != 0u;
}

static inline bool zc_slot_state_acquire(zc_slot_state_t *st) {
    uint32_t cur = atomic_load_explicit(st, memory_order_relaxed);
    for (;;) {
        if ((cur & ZC_SLOT_READY_BIT) == 0u) {
            return false;
        }
        if ((cur & ZC_SLOT_EXCL_BIT) != 0u) {
            zc_shim_cpu_relax();
            cur = atomic_load_explicit(st, memory_order_relaxed);
            continue;
        }
        if (atomic_compare_exchange_weak_explicit(
                st, &cur, cur + 1u, memory_order_acquire, memory_order_relaxed)) {
            return true;
        }
    }
}

static inline void zc_slot_state_release(zc_slot_state_t *st) {
    (void)atomic_fetch_sub_explicit(st, 1u, memory_order_release);
}

static inline bool zc_slot_state_lock_excl(zc_slot_state_t *st) {
    for (;;) {
        uint32_t expected = ZC_SLOT_READY_BIT;
        if (atomic_compare_exchange_weak_explicit(
                st, &expected, ZC_SLOT_READY_BIT | ZC_SLOT_EXCL_BIT,
                memory_order_acquire, memory_order_relaxed)) {
            return true;
        }
        if ((expected & ZC_SLOT_READY_BIT) == 0u) {
            return false;
        }
        zc_shim_cpu_relax();
    }
}

static inline void zc_slot_state_unlock_excl(zc_slot_state_t *st) {
    (void)atomic_fetch_and_explicit(st, ~ZC_SLOT_EXCL_BIT, memory_order_release);
}

static inline bool zc_slot_state_try_close_idle(zc_slot_state_t *st) {
    uint32_t expected = ZC_SLOT_READY_BIT;
    return atomic_compare_exchange_strong_explicit(
        st, &expected, 0u, memory_order_acq_rel, memory_order_acquire);
}

static inline void zc_slot_state_close_drain(zc_slot_state_t *st) {
    (void)atomic_fetch_and_explicit(st, ~ZC_SLOT_READY_BIT, memory_order_acq_rel);
    while ((atomic_load_explicit(st, memory_order_acquire) & ~ZC_SLOT_READY_BIT) != 0u) {
        zc_shim_cpu_relax();
    }
}
#endif

#endif /* ZC_SHIM_CORE_PRIMITIVES_DEFINED */
#endif /* ZC_INLINE_WANT_CORE */

/* =========================================================================
 * 2. Shared Pool Slot Definitions & Extern Declarations (Defined in .c)
 * ========================================================================= */

#if ZC_INLINE_WANT_VMEM
#ifndef ZC_STD_MAX_VMEM_SLOTS
#define ZC_STD_MAX_VMEM_SLOTS 64u
#endif

typedef struct ZcStdVvecSlot {
    uint8_t         in_use;
    zc_slot_state_t state;
    ZcVmemVec       vec;
} ZcStdVvecSlot;

typedef struct ZcStdSmapSlot {
    uint8_t         in_use;
    zc_slot_state_t state;
    ZcSwissMap      map;
} ZcStdSmapSlot;

extern ZcStdVvecSlot g_zc_vvec_pool[ZC_STD_MAX_VMEM_SLOTS];
extern ZcStdSmapSlot g_zc_smap_pool[ZC_STD_MAX_VMEM_SLOTS];

static inline int32_t zc_shim_vmem_status_to_errno(ZcVmemStatus st) {
    switch (st) {
        case ZC_VMEM_OK:              return 0;
        case ZC_VMEM_ERR_INVALID_ARG: return -22; /* -EINVAL */
        case ZC_VMEM_ERR_OVERFLOW:    return -75; /* -EOVERFLOW */
        case ZC_VMEM_ERR_OS_RESERVE:  return -12; /* -ENOMEM */
        case ZC_VMEM_ERR_OS_COMMIT:   return -12; /* -ENOMEM */
        case ZC_VMEM_ERR_OS_RELEASE:  return -5;  /* -EIO */
        case ZC_VMEM_ERR_OOM:         return -12; /* -ENOMEM */
        case ZC_VMEM_ERR_BOUNDS:      return -34; /* -ERANGE */
        case ZC_VMEM_ERR_NOT_FOUND:   return -2;  /* -ENOENT */
        case ZC_VMEM_ERR_STATE:       return -22; /* -EINVAL */
    }
    return -5; /* -EIO */
}
#endif /* ZC_INLINE_WANT_VMEM */

#if ZC_INLINE_WANT_UMA
#ifndef ZC_STD_MAX_UMA_SLOTS
#define ZC_STD_MAX_UMA_SLOTS 32u
#endif

typedef struct ZcStdTbufSlot {
    uint8_t         in_use;
    zc_slot_state_t state;
    ZcUmaBuffer     uma;
    ZcTripleBuf     tb;
} ZcStdTbufSlot;

typedef struct ZcStdSeqLockSlot {
    uint8_t         in_use;
    zc_slot_state_t state;
    zc_spinlock_t   write_lock;
    ZcSeqLock       sl;
} ZcStdSeqLockSlot;

extern ZcStdTbufSlot    g_zc_tbuf_pool[ZC_STD_MAX_UMA_SLOTS];
extern ZcStdSeqLockSlot g_zc_seqlock_pool[ZC_STD_MAX_UMA_SLOTS];
#endif /* ZC_INLINE_WANT_UMA */

/* =========================================================================
 * 3. Header-Only Hot-Path `static inline` Implementations
 * ========================================================================= */

#if ZC_INLINE_WANT_TIME
/** Monotonic nanosecond clock (inline hot path, cached Win32 QPF via native Interlocked*). */
static inline uint64_t zc_std_now_ns_inline(void) {
#ifdef _WIN32
    static volatile LONG zc_qpf_state = 0L; /* 0=uninit, 1=init, 2=ready */
    static uint64_t zc_qpf_cached_hz = 0u;
    LONG st = InterlockedCompareExchange(&zc_qpf_state, 0L, 0L);
    uint64_t hz = 0u;
    if (st == 2L) {
        hz = zc_qpf_cached_hz;
    } else {
        LARGE_INTEGER freq;
        if (!QueryPerformanceFrequency(&freq) || freq.QuadPart <= 0) {
            return 0u;
        }
        hz = (uint64_t)freq.QuadPart;
        if (InterlockedCompareExchange(&zc_qpf_state, 1L, 0L) == 0L) {
            zc_qpf_cached_hz = hz;
            (void)InterlockedExchange(&zc_qpf_state, 2L);
        }
    }
    LARGE_INTEGER cnt;
    if (!QueryPerformanceCounter(&cnt) || cnt.QuadPart < 0) {
        return 0u;
    }
    uint64_t ticks = (uint64_t)cnt.QuadPart;
    uint64_t secs = ticks / hz;
    uint64_t rem = ticks % hz;
    return secs * UINT64_C(1000000000) + (rem * UINT64_C(1000000000)) / hz;
#else
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) {
        return 0u;
    }
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
#endif
}
#endif /* ZC_INLINE_WANT_TIME */

#if ZC_INLINE_WANT_UMA
/** Inline O(1) lock-free SeqLock 4x u64 read (0 global spinlock, 0 cross-TU call). */
static inline int32_t zc_std_seqlock_read_u64x4_inline(
    void     *h,
    uint64_t *out4,
    int64_t   out4_len
) {
    if (out4 == NULL || out4_len < 4) {
        return -22; /* -EINVAL */
    }
    int idx = zc_shim_ptr_to_slot_idx(
        h, g_zc_seqlock_pool, sizeof(g_zc_seqlock_pool[0]), ZC_STD_MAX_UMA_SLOTS);
    if (idx < 0 || !zc_slot_state_acquire(&g_zc_seqlock_pool[(unsigned)idx].state)) {
        return -9; /* -EBADF */
    }
    const ZcSeqLock *sl = &g_zc_seqlock_pool[(unsigned)idx].sl;
    uint64_t w0, w1, w2, w3;
    for (;;) {
        uint64_t s = zc_seqlock_read_begin(sl);
        w0 = zc_dma_atomic_load_u64_rlx(&sl->words[0]);
        w1 = zc_dma_atomic_load_u64_rlx(&sl->words[1]);
        w2 = zc_dma_atomic_load_u64_rlx(&sl->words[2]);
        w3 = zc_dma_atomic_load_u64_rlx(&sl->words[3]);
        if (!zc_seqlock_read_retry(sl, s)) {
            break;
        }
    }
    zc_slot_state_release(&g_zc_seqlock_pool[(unsigned)idx].state);
    out4[0] = w0;
    out4[1] = w1;
    out4[2] = w2;
    out4[3] = w3;
    return 0;
}

/** Inline O(1) lock-free SeqLock 4x u64 write (0 global spinlock, 0 cross-TU call). */
static inline int32_t zc_std_seqlock_write_u64x4_inline(
    void    *h,
    uint64_t a,
    uint64_t b,
    uint64_t c,
    uint64_t d
) {
    int idx = zc_shim_ptr_to_slot_idx(
        h, g_zc_seqlock_pool, sizeof(g_zc_seqlock_pool[0]), ZC_STD_MAX_UMA_SLOTS);
    if (idx < 0 || !zc_slot_state_acquire(&g_zc_seqlock_pool[(unsigned)idx].state)) {
        return -9; /* -EBADF */
    }
    ZcStdSeqLockSlot *slot = &g_zc_seqlock_pool[(unsigned)idx];
    ZcSeqLock *sl = &slot->sl;
    zc_spinlock_lock(&slot->write_lock);
    zc_seqlock_write_begin(sl);
    zc_dma_atomic_store_u64_rlx(&sl->words[0], a);
    zc_dma_atomic_store_u64_rlx(&sl->words[1], b);
    zc_dma_atomic_store_u64_rlx(&sl->words[2], c);
    zc_dma_atomic_store_u64_rlx(&sl->words[3], d);
    zc_seqlock_write_end(sl);
    zc_spinlock_unlock(&slot->write_lock);
    zc_slot_state_release(&slot->state);
    return 0;
}

/** Inline O(1) lock-free TripleBuf latest-slot read (0 global spinlock, 0 cross-TU call). */
static inline int64_t zc_std_tbuf_read_inline(void *h, uint8_t *dst, int64_t dst_len) {
    if (dst_len < 0 || (dst_len > 0 && dst == NULL)) {
        return -22; /* -EINVAL */
    }
    int idx = zc_shim_ptr_to_slot_idx(
        h, g_zc_tbuf_pool, sizeof(g_zc_tbuf_pool[0]), ZC_STD_MAX_UMA_SLOTS);
    if (idx < 0 || !zc_slot_state_acquire(&g_zc_tbuf_pool[(unsigned)idx].state)) {
        return -9; /* -EBADF */
    }
    ZcTripleBuf *tb = &g_zc_tbuf_pool[(unsigned)idx].tb;
    (void)zc_tbuf_reader_acquire(tb);
    const uint8_t *rslot = zc_tbuf_reader_slot(tb);
    if (rslot == NULL) {
        zc_slot_state_release(&g_zc_tbuf_pool[(unsigned)idx].state);
        return -9; /* -EBADF */
    }
    size_t to_copy = tb->slot_bytes;
    if ((uint64_t)dst_len < (uint64_t)to_copy) {
        to_copy = (size_t)dst_len;
    }
    if (to_copy > 0u) {
        memcpy(dst, rslot, to_copy);
    }
    zc_slot_state_release(&g_zc_tbuf_pool[(unsigned)idx].state);
    return (int64_t)to_copy;
}

static inline int64_t zc_std_tbuf_read_latest_inline(void *h, uint8_t *dst, int64_t dst_len) {
    return zc_std_tbuf_read_inline(h, dst, dst_len);
}

/** Inline O(1) lock-free TripleBuf publish (0 global spinlock, 0 cross-TU call). */
static inline int32_t zc_std_tbuf_publish_inline(void *h, const uint8_t *src, int64_t src_len) {
    if (src_len < 0 || (src_len > 0 && src == NULL)) {
        return -22; /* -EINVAL */
    }
    int idx = zc_shim_ptr_to_slot_idx(
        h, g_zc_tbuf_pool, sizeof(g_zc_tbuf_pool[0]), ZC_STD_MAX_UMA_SLOTS);
    if (idx < 0 || !zc_slot_state_acquire(&g_zc_tbuf_pool[(unsigned)idx].state)) {
        return -9; /* -EBADF */
    }
    ZcTripleBuf *tb = &g_zc_tbuf_pool[(unsigned)idx].tb;
    if ((uint64_t)src_len > (uint64_t)tb->slot_bytes) {
        zc_slot_state_release(&g_zc_tbuf_pool[(unsigned)idx].state);
        return -34; /* -ERANGE */
    }
    uint8_t *wslot = zc_tbuf_writer_slot(tb);
    if (wslot == NULL) {
        zc_slot_state_release(&g_zc_tbuf_pool[(unsigned)idx].state);
        return -9; /* -EBADF */
    }
    if (src_len > 0) {
        memcpy(wslot, src, (size_t)src_len);
    }
    if ((size_t)src_len < tb->slot_bytes) {
        memset(wslot + (size_t)src_len, 0, tb->slot_bytes - (size_t)src_len);
    }
    (void)zc_tbuf_writer_publish(tb);
    zc_slot_state_release(&g_zc_tbuf_pool[(unsigned)idx].state);
    return 0;
}
#endif /* ZC_INLINE_WANT_UMA */

#if ZC_INLINE_WANT_VMEM
/** Inline O(1) VmemVec u64 length query (per-slot 1-word lock, 0 cross-TU call). */
static inline uint64_t zc_std_vvec_len_inline(void *h) {
    int idx = zc_shim_ptr_to_slot_idx(
        h, g_zc_vvec_pool, sizeof(g_zc_vvec_pool[0]), ZC_STD_MAX_VMEM_SLOTS);
    if (idx < 0 || !zc_slot_state_lock_excl(&g_zc_vvec_pool[(unsigned)idx].state)) {
        return 0u;
    }
    uint64_t len = (uint64_t)zc_vvec_len_u64(&g_zc_vvec_pool[(unsigned)idx].vec);
    zc_slot_state_unlock_excl(&g_zc_vvec_pool[(unsigned)idx].state);
    return len;
}

static inline uint64_t zc_std_vvec_len_u64_inline(void *h) {
    return zc_std_vvec_len_inline(h);
}

/** Inline O(1) VmemVec u64 element read (per-slot 1-word lock, 0 cross-TU call). */
static inline uint64_t zc_std_vvec_get_u64_inline(void *h, uint64_t idx, int32_t *out_err) {
    if (out_err != NULL) {
        *out_err = 0;
    }
    if (idx > (uint64_t)SIZE_MAX) {
        if (out_err != NULL) {
            *out_err = -34; /* -ERANGE */
        }
        return 0u;
    }
    int sidx = zc_shim_ptr_to_slot_idx(
        h, g_zc_vvec_pool, sizeof(g_zc_vvec_pool[0]), ZC_STD_MAX_VMEM_SLOTS);
    if (sidx < 0 || !zc_slot_state_lock_excl(&g_zc_vvec_pool[(unsigned)sidx].state)) {
        if (out_err != NULL) {
            *out_err = -9; /* -EBADF */
        }
        return 0u;
    }
    uint64_t val = 0u;
    ZcVmemStatus st = zc_vvec_try_at_u64(&g_zc_vvec_pool[(unsigned)sidx].vec, (size_t)idx, &val);
    zc_slot_state_unlock_excl(&g_zc_vvec_pool[(unsigned)sidx].state);
    int32_t err = zc_shim_vmem_status_to_errno(st);
    if (out_err != NULL) {
        *out_err = err;
    }
    return (err == 0) ? val : 0u;
}

/** Inline O(1) VmemVec u64 push (per-slot 1-word lock, 0 cross-TU call). */
static inline int32_t zc_std_vvec_push_u64_inline(void *h, uint64_t v) {
    int idx = zc_shim_ptr_to_slot_idx(
        h, g_zc_vvec_pool, sizeof(g_zc_vvec_pool[0]), ZC_STD_MAX_VMEM_SLOTS);
    if (idx < 0 || !zc_slot_state_lock_excl(&g_zc_vvec_pool[(unsigned)idx].state)) {
        return -9; /* -EBADF */
    }
    ZcVmemStatus st = zc_vvec_push_u64(&g_zc_vvec_pool[(unsigned)idx].vec, v);
    zc_slot_state_unlock_excl(&g_zc_vvec_pool[(unsigned)idx].state);
    return zc_shim_vmem_status_to_errno(st);
}

/** Inline O(1) shared-reader SwissMap validity check (0 global lock, 0 cross-TU call). */
static inline bool zc_std_smap_is_valid_inline(void *h) {
    int idx = zc_shim_ptr_to_slot_idx(
        h, g_zc_smap_pool, sizeof(g_zc_smap_pool[0]), ZC_STD_MAX_VMEM_SLOTS);
    if (idx < 0 || !zc_slot_state_acquire(&g_zc_smap_pool[(unsigned)idx].state)) {
        return false;
    }
    bool ok = zc_smap_is_initialized(&g_zc_smap_pool[(unsigned)idx].map);
    zc_slot_state_release(&g_zc_smap_pool[(unsigned)idx].state);
    return ok;
}

/** Inline O(1) shared-reader SwissMap length query (0 global lock, concurrent readers). */
static inline uint64_t zc_std_smap_len_inline(void *h) {
    int idx = zc_shim_ptr_to_slot_idx(
        h, g_zc_smap_pool, sizeof(g_zc_smap_pool[0]), ZC_STD_MAX_VMEM_SLOTS);
    if (idx < 0 || !zc_slot_state_acquire(&g_zc_smap_pool[(unsigned)idx].state)) {
        return 0u;
    }
    uint64_t len = (uint64_t)zc_smap_len(&g_zc_smap_pool[(unsigned)idx].map);
    zc_slot_state_release(&g_zc_smap_pool[(unsigned)idx].state);
    return len;
}

/** Inline O(1) shared-reader SwissMap lookup (0 global lock, concurrent readers). */
static inline uint64_t zc_std_smap_get_inline(void *h, uint64_t key, bool *out_found) {
    if (out_found != NULL) {
        *out_found = false;
    }
    int idx = zc_shim_ptr_to_slot_idx(
        h, g_zc_smap_pool, sizeof(g_zc_smap_pool[0]), ZC_STD_MAX_VMEM_SLOTS);
    if (idx < 0 || !zc_slot_state_acquire(&g_zc_smap_pool[(unsigned)idx].state)) {
        return 0u;
    }
    uint64_t val = 0u;
    ZcVmemStatus st = zc_smap_get(&g_zc_smap_pool[(unsigned)idx].map, key, &val);
    zc_slot_state_release(&g_zc_smap_pool[(unsigned)idx].state);
    if (st == ZC_VMEM_OK) {
        if (out_found != NULL) {
            *out_found = true;
        }
        return val;
    }
    return 0u;
}

/** Inline O(1) per-slot exclusive SwissMap put (0 global lock, zero cross-map contention). */
static inline int32_t zc_std_smap_put_inline(void *h, uint64_t key, uint64_t val) {
    int idx = zc_shim_ptr_to_slot_idx(
        h, g_zc_smap_pool, sizeof(g_zc_smap_pool[0]), ZC_STD_MAX_VMEM_SLOTS);
    if (idx < 0 || !zc_slot_state_lock_excl(&g_zc_smap_pool[(unsigned)idx].state)) {
        return -9; /* -EBADF */
    }
    ZcVmemStatus st = zc_smap_put(&g_zc_smap_pool[(unsigned)idx].map, key, val);
    zc_slot_state_unlock_excl(&g_zc_smap_pool[(unsigned)idx].state);
    return zc_shim_vmem_status_to_errno(st);
}

/** Inline O(1) per-slot exclusive SwissMap delete (0 global lock, zero cross-map contention). */
static inline bool zc_std_smap_del_inline(void *h, uint64_t key) {
    int idx = zc_shim_ptr_to_slot_idx(
        h, g_zc_smap_pool, sizeof(g_zc_smap_pool[0]), ZC_STD_MAX_VMEM_SLOTS);
    if (idx < 0 || !zc_slot_state_lock_excl(&g_zc_smap_pool[(unsigned)idx].state)) {
        return false;
    }
    bool removed = (zc_smap_del(&g_zc_smap_pool[(unsigned)idx].map, key) == ZC_VMEM_OK);
    zc_slot_state_unlock_excl(&g_zc_smap_pool[(unsigned)idx].state);
    return removed;
}
#endif /* ZC_INLINE_WANT_VMEM */

/* =========================================================================
 * 4. Opt-In Transparent Macro Redirection (`#define ZC_SHIM_HEADER_INLINE 1`)
 * ========================================================================= */

#if defined(ZC_SHIM_HEADER_INLINE) && (ZC_SHIM_HEADER_INLINE != 0) && !defined(ZC_SHIM_IMPL_TU)
#  if ZC_INLINE_WANT_TIME
#    define zc_std_now_ns()                         zc_std_now_ns_inline()
#  endif
#  if ZC_INLINE_WANT_UMA
#    define zc_std_seqlock_read_u64x4(h, o, l)      zc_std_seqlock_read_u64x4_inline((h), (o), (l))
#    define zc_std_seqlock_write_u64x4(h,a,b,c,d)   zc_std_seqlock_write_u64x4_inline((h), (a), (b), (c), (d))
#    define zc_std_tbuf_read_latest(h, d, l)        zc_std_tbuf_read_inline((h), (d), (l))
#    define zc_std_tbuf_publish(h, s, l)            zc_std_tbuf_publish_inline((h), (s), (l))
#  endif
#  if ZC_INLINE_WANT_VMEM
#    define zc_std_vvec_len_u64(h)                  zc_std_vvec_len_inline((h))
#    define zc_std_vvec_get_u64(h, i, e)            zc_std_vvec_get_u64_inline((h), (i), (e))
#    define zc_std_vvec_push_u64(h, v)              zc_std_vvec_push_u64_inline((h), (v))
#    define zc_std_smap_is_valid(h)                 zc_std_smap_is_valid_inline((h))
#    define zc_std_smap_put(h, k, v)                zc_std_smap_put_inline((h), (k), (v))
#    define zc_std_smap_get(h, k, f)                zc_std_smap_get_inline((h), (k), (f))
#    define zc_std_smap_del(h, k)                   zc_std_smap_del_inline((h), (k))
#    define zc_std_smap_len(h)                      zc_std_smap_len_inline((h))
#  endif
#endif

#ifdef __cplusplus
}
#endif

#endif /* ZCLANG_STD_SHIM_INLINE_H */
