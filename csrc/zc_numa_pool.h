/*
 * ZC 5.1 — Wall 1 Multi-CPU NUMA Topology & Chase-Lev Work-Stealing Runtime
 *          (`csrc/zc_numa_pool.h`)
 *
 * Strictly ISO C11 header-only implementation:
 *   - ZERO dynamic heap allocation (no malloc/calloc/realloc/free, no <stdlib.h>)
 *   - ZERO binary floating-point types or operations (exact integer math only)
 *   - Zero `.bss` bloat on laptops while scaling to 512+ threads & 32+ NUMA nodes:
 *       * Control-Plane OS virtual memory allocation (`mmap(MAP_PRIVATE|MAP_ANONYMOUS)`
 *         on POSIX / `VirtualAlloc(MEM_COMMIT|MEM_RESERVE)` on Win32) sized once to
 *         `actual_threads = min(discovered_cpus, ZC_NUMA_MAX_THREADS)` and released
 *         cleanly in destructor (`munmap` / `VirtualFree`), plus a tiny <=16-thread
 *         static fallback if virtual allocation is disabled or fails.
 *   - Cacheline-isolated slots & atomics:
 *       * 128B on ARM64 / Apple Silicon (`__aarch64__`, `_M_ARM64`, `__APPLE__`)
 *       * 64B  on x86-64 / other platforms
 *   - Multi-word CPU bitset `uint64_t cpu_mask[ZC_NUMA_MASK_WORDS]` (512+ CPUs, 0 shift UB):
 *       * Linux:   sysfs `/sys/devices/system/node/nodeK/cpulist`,
 *                  cgroups v2 `/sys/fs/cgroup/cpu.max` quota cap,
 *                  raw `SYS_sched_setaffinity` / `SYS_getcpu` (0 libnuma dep)
 *       * macOS:   `sysctlbyname("hw.perflevel0.physicalcpu")` P-core discovery,
 *                  `hw.cachelinesize`, `pthread_set_qos_class_self_np(QOS_CLASS_USER_INITIATED)`
 *       * Windows: `GetActiveProcessorCount(ALL_PROCESSOR_GROUPS)`,
 *                  `GetLogicalProcessorInformationEx(RelationNumaNodeEx / RelationNumaNode)`,
 *                  `SetThreadGroupAffinity` (>64-core Processor Group safe),
 *                  persistent `SRWLOCK` + `CONDITION_VARIABLE` pool (0 per-loop CreateThread)
 *   - Fixed-capacity (`CAP = 256`) Chase-Lev work-stealing deque (Lê et al. PPoPP 2013)
 *     with ARM64-safe memory orderings & graceful inline execution on local overflow
 *   - 2-level hierarchical NUMA barrier (`O(N_nodes)` cross-socket traffic)
 *   - Bit-exact 2-level hierarchical NUMA monoid reduction across P = 1..512+ cores
 *   - Mechanically certified by `lean4/ZcNumaHierarchy.lean` (Lean 4.36.0 Core)
 */

#ifndef ZCVID_NUMA_POOL_H
#define ZCVID_NUMA_POOL_H

#if defined(__linux__) && !defined(_GNU_SOURCE)
#  define _GNU_SOURCE
#elif defined(__APPLE__) && !defined(_DARWIN_C_SOURCE)
#  define _DARWIN_C_SOURCE
#elif !defined(_WIN32) && !defined(_DEFAULT_SOURCE) && !defined(_GNU_SOURCE)
#  define _DEFAULT_SOURCE
#endif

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
#else
#  include <fcntl.h>
#  include <pthread.h>
#  include <sched.h>
#  include <sys/mman.h>
#  include <time.h>
#  include <unistd.h>
#  if defined(MAP_ANONYMOUS)
#    define ZC_NUMA_MAP_ANON MAP_ANONYMOUS
#  elif defined(MAP_ANON)
#    define ZC_NUMA_MAP_ANON MAP_ANON
#  elif defined(__linux__)
#    include <linux/mman.h>
#    define ZC_NUMA_MAP_ANON MAP_ANONYMOUS
#  else
#    define ZC_NUMA_MAP_ANON 0
#    define ZC_NUMA_NO_ANON_MMAP 1
#  endif
#  if defined(__linux__)
#    include <sys/syscall.h>
#  elif defined(__APPLE__)
#    include <sys/qos.h>
#    include <sys/sysctl.h>
#    include <sys/types.h>
#  endif
#endif

/* ============================================================================
 * Platform Alignment, Atomics & CPU Relax
 * ============================================================================ */

#ifndef ZC_NUMA_CACHELINE
#  if defined(__aarch64__) || defined(_M_ARM64) || defined(__APPLE__)
#    define ZC_NUMA_CACHELINE 128
#  else
#    define ZC_NUMA_CACHELINE 64
#  endif
#endif

#if defined(_MSC_VER) && !defined(__clang__)
#  define ZC_NUMA_ALIGNAS(n) __declspec(align(n))
#  define ZC_NUMA_UNUSED
#else
#  define ZC_NUMA_ALIGNAS(n) _Alignas(n)
#  if defined(__GNUC__) || defined(__clang__)
#    define ZC_NUMA_UNUSED __attribute__((unused))
#  else
#    define ZC_NUMA_UNUSED
#  endif
#endif

#ifndef ZC_NUMA_MAX_THREADS
#  define ZC_NUMA_MAX_THREADS 512u
#endif
#ifndef ZC_NUMA_MAX_NODES
#  define ZC_NUMA_MAX_NODES 32u
#endif
#ifndef ZC_NUMA_MAX_CPUS
#  define ZC_NUMA_MAX_CPUS ZC_NUMA_MAX_THREADS
#endif

#define ZC_NUMA_MASK_WORDS (((ZC_NUMA_MAX_THREADS) + 63u) / 64u)
#define ZC_NUMA_MASK_BITS  ((ZC_NUMA_MASK_WORDS) * 64u)

#ifndef ZC_NUMA_STATIC_FALLBACK_THREADS
#  if (ZC_NUMA_MAX_THREADS) < 16u
#    define ZC_NUMA_STATIC_FALLBACK_THREADS ZC_NUMA_MAX_THREADS
#  else
#    define ZC_NUMA_STATIC_FALLBACK_THREADS 16u
#  endif
#endif

#define ZC_NUMA_DEQUE_CAP    256u
#define ZC_NUMA_DEQUE_MASK   (ZC_NUMA_DEQUE_CAP - 1u)

#define ZC_NUMA_SCHED_STATIC 0u
#define ZC_NUMA_SCHED_NUMA   1u
#define ZC_NUMA_SCHED_STEAL  2u

#define ZC_NUMA_REDUCE_ADD   0u
#define ZC_NUMA_REDUCE_MUL   1u
#define ZC_NUMA_REDUCE_MIN   2u
#define ZC_NUMA_REDUCE_MAX   3u
#define ZC_NUMA_REDUCE_XOR   4u

static inline void zc_numa_cpu_relax(void) {
#if defined(_MSC_VER) && !defined(__clang__)
    YieldProcessor();
#elif defined(__aarch64__) || defined(__arm__)
    __asm__ __volatile__("yield" ::: "memory");
#elif defined(__x86_64__) || defined(__i386__)
    __asm__ __volatile__("pause" ::: "memory");
#endif
}

/* Portable atomic primitives supporting C11 <stdatomic.h>, MSVC Interlocked*,
 * and GCC/Clang __atomic_* builtins. */
#if !defined(ZC_NUMA_FORCE_NO_ATOMICS) && !defined(_MSC_VER) && !defined(__STDC_NO_ATOMICS__)
#  include <stdatomic.h>
#  define ZC_NUMA_USE_C11_ATOMICS 1
typedef atomic_uint_least32_t zc_numa_au32;
typedef atomic_int_least64_t  zc_numa_ai64;
typedef _Atomic uintptr_t     zc_numa_auptr;

static inline uintptr_t zc_numa_uptr_load_rlx(const zc_numa_auptr *p) {
    return atomic_load_explicit((zc_numa_auptr *)p, memory_order_relaxed);
}
static inline uintptr_t zc_numa_uptr_load_acq(const zc_numa_auptr *p) {
    return atomic_load_explicit((zc_numa_auptr *)p, memory_order_acquire);
}
static inline void zc_numa_uptr_store_rlx(zc_numa_auptr *p, uintptr_t v) {
    atomic_store_explicit(p, v, memory_order_relaxed);
}
static inline void zc_numa_uptr_store_rel(zc_numa_auptr *p, uintptr_t v) {
    atomic_store_explicit(p, v, memory_order_release);
}
static inline uintptr_t zc_numa_uptr_xchg_acqrel(zc_numa_auptr *p, uintptr_t v) {
    return atomic_exchange_explicit(p, v, memory_order_acq_rel);
}
static inline bool zc_numa_uptr_cas_acqrel(zc_numa_auptr *p, uintptr_t *expected, uintptr_t desired) {
    return atomic_compare_exchange_strong_explicit(
        p, expected, desired, memory_order_acq_rel, memory_order_acquire);
}

static inline uint32_t zc_numa_u32_load_rlx(const zc_numa_au32 *p) {
    return (uint32_t)atomic_load_explicit((zc_numa_au32 *)p, memory_order_relaxed);
}
static inline uint32_t zc_numa_u32_load_acq(const zc_numa_au32 *p) {
    return (uint32_t)atomic_load_explicit((zc_numa_au32 *)p, memory_order_acquire);
}
static inline uint32_t zc_numa_u32_load_sc(const zc_numa_au32 *p) {
    return (uint32_t)atomic_load_explicit((zc_numa_au32 *)p, memory_order_seq_cst);
}
static inline void zc_numa_u32_store_rlx(zc_numa_au32 *p, uint32_t v) {
    atomic_store_explicit(p, v, memory_order_relaxed);
}
static inline void zc_numa_u32_store_rel(zc_numa_au32 *p, uint32_t v) {
    atomic_store_explicit(p, v, memory_order_release);
}
static inline void zc_numa_u32_store_sc(zc_numa_au32 *p, uint32_t v) {
    atomic_store_explicit(p, v, memory_order_seq_cst);
}
static inline uint32_t zc_numa_u32_xchg_acq(zc_numa_au32 *p, uint32_t v) {
    return (uint32_t)atomic_exchange_explicit(p, v, memory_order_acquire);
}
static inline uint32_t zc_numa_u32_fadd_rel(zc_numa_au32 *p, uint32_t d) {
    return (uint32_t)atomic_fetch_add_explicit(p, d, memory_order_release);
}
static inline uint32_t zc_numa_u32_fadd_acqrel(zc_numa_au32 *p, uint32_t d) {
    return (uint32_t)atomic_fetch_add_explicit(p, d, memory_order_acq_rel);
}
static inline uint32_t zc_numa_u32_fadd_sc(zc_numa_au32 *p, uint32_t d) {
    return (uint32_t)atomic_fetch_add_explicit(p, d, memory_order_seq_cst);
}
static inline uint32_t zc_numa_u32_fsub_rel(zc_numa_au32 *p, uint32_t d) {
    return (uint32_t)atomic_fetch_sub_explicit(p, d, memory_order_release);
}

static inline int64_t zc_numa_i64_load_rlx(const zc_numa_ai64 *p) {
    return (int64_t)atomic_load_explicit((zc_numa_ai64 *)p, memory_order_relaxed);
}
static inline int64_t zc_numa_i64_load_acq(const zc_numa_ai64 *p) {
    return (int64_t)atomic_load_explicit((zc_numa_ai64 *)p, memory_order_acquire);
}
static inline void zc_numa_i64_store_rlx(zc_numa_ai64 *p, int64_t v) {
    atomic_store_explicit(p, v, memory_order_relaxed);
}
static inline void zc_numa_i64_store_rel(zc_numa_ai64 *p, int64_t v) {
    atomic_store_explicit(p, v, memory_order_release);
}
static inline bool zc_numa_i64_cas_sc(zc_numa_ai64 *p, int64_t *expected, int64_t desired) {
    int_least64_t exp = (int_least64_t)(*expected);
    bool ok = atomic_compare_exchange_strong_explicit(
        p, &exp, (int_least64_t)desired, memory_order_seq_cst, memory_order_relaxed);
    *expected = (int64_t)exp;
    return ok;
}
static inline int64_t zc_numa_i64_fadd_rlx(zc_numa_ai64 *p, int64_t d) {
    return (int64_t)atomic_fetch_add_explicit(p, d, memory_order_relaxed);
}
static inline void zc_numa_fence_rel(void) {
    atomic_thread_fence(memory_order_release);
}
static inline void zc_numa_fence_sc(void) {
    atomic_thread_fence(memory_order_seq_cst);
}
#elif defined(_WIN32)
typedef volatile LONG    zc_numa_au32;
typedef volatile LONG64  zc_numa_ai64;
typedef void *volatile   zc_numa_auptr;

static inline uintptr_t zc_numa_uptr_load_rlx(const zc_numa_auptr *p) {
    return (uintptr_t)InterlockedCompareExchangePointer((PVOID volatile *)p, NULL, NULL);
}
static inline uintptr_t zc_numa_uptr_load_acq(const zc_numa_auptr *p) {
    return (uintptr_t)InterlockedCompareExchangePointer((PVOID volatile *)p, NULL, NULL);
}
static inline void zc_numa_uptr_store_rlx(zc_numa_auptr *p, uintptr_t v) {
    (void)InterlockedExchangePointer((PVOID volatile *)p, (PVOID)v);
}
static inline void zc_numa_uptr_store_rel(zc_numa_auptr *p, uintptr_t v) {
    (void)InterlockedExchangePointer((PVOID volatile *)p, (PVOID)v);
}
static inline uintptr_t zc_numa_uptr_xchg_acqrel(zc_numa_auptr *p, uintptr_t v) {
    return (uintptr_t)InterlockedExchangePointer((PVOID volatile *)p, (PVOID)v);
}
static inline bool zc_numa_uptr_cas_acqrel(zc_numa_auptr *p, uintptr_t *expected, uintptr_t desired) {
    PVOID exp = (PVOID)(*expected);
    PVOID prev = InterlockedCompareExchangePointer((PVOID volatile *)p, (PVOID)desired, exp);
    if (prev == exp) {
        return true;
    }
    *expected = (uintptr_t)prev;
    return false;
}

static inline uint32_t zc_numa_u32_load_rlx(const zc_numa_au32 *p) {
    return (uint32_t)InterlockedCompareExchange((volatile LONG *)p, 0, 0);
}
static inline uint32_t zc_numa_u32_load_acq(const zc_numa_au32 *p) {
    return (uint32_t)InterlockedCompareExchange((volatile LONG *)p, 0, 0);
}
static inline uint32_t zc_numa_u32_load_sc(const zc_numa_au32 *p) {
    return (uint32_t)InterlockedCompareExchange((volatile LONG *)p, 0, 0);
}
static inline void zc_numa_u32_store_rlx(zc_numa_au32 *p, uint32_t v) {
    (void)InterlockedExchange(p, (LONG)v);
}
static inline void zc_numa_u32_store_rel(zc_numa_au32 *p, uint32_t v) {
    (void)InterlockedExchange(p, (LONG)v);
}
static inline void zc_numa_u32_store_sc(zc_numa_au32 *p, uint32_t v) {
    (void)InterlockedExchange(p, (LONG)v);
}
static inline uint32_t zc_numa_u32_xchg_acq(zc_numa_au32 *p, uint32_t v) {
    return (uint32_t)InterlockedExchange(p, (LONG)v);
}
static inline uint32_t zc_numa_u32_fadd_rel(zc_numa_au32 *p, uint32_t d) {
    return (uint32_t)InterlockedExchangeAdd(p, (LONG)d);
}
static inline uint32_t zc_numa_u32_fadd_acqrel(zc_numa_au32 *p, uint32_t d) {
    return (uint32_t)InterlockedExchangeAdd(p, (LONG)d);
}
static inline uint32_t zc_numa_u32_fadd_sc(zc_numa_au32 *p, uint32_t d) {
    return (uint32_t)InterlockedExchangeAdd(p, (LONG)d);
}
static inline uint32_t zc_numa_u32_fsub_rel(zc_numa_au32 *p, uint32_t d) {
    return (uint32_t)InterlockedExchangeAdd(p, (LONG)(UINT32_C(0) - d));
}
static inline int64_t zc_numa_i64_load_rlx(const zc_numa_ai64 *p) {
    return (int64_t)InterlockedCompareExchange64((volatile LONG64 *)p, 0, 0);
}
static inline int64_t zc_numa_i64_load_acq(const zc_numa_ai64 *p) {
    return (int64_t)InterlockedCompareExchange64((volatile LONG64 *)p, 0, 0);
}
static inline void zc_numa_i64_store_rlx(zc_numa_ai64 *p, int64_t v) {
    (void)InterlockedExchange64(p, (LONG64)v);
}
static inline void zc_numa_i64_store_rel(zc_numa_ai64 *p, int64_t v) {
    (void)InterlockedExchange64(p, (LONG64)v);
}
static inline bool zc_numa_i64_cas_sc(zc_numa_ai64 *p, int64_t *expected, int64_t desired) {
    LONG64 exp = (LONG64)(*expected);
    LONG64 prev = InterlockedCompareExchange64(p, (LONG64)desired, exp);
    if (prev == exp) {
        return true;
    }
    *expected = (int64_t)prev;
    return false;
}
static inline int64_t zc_numa_i64_fadd_rlx(zc_numa_ai64 *p, int64_t d) {
    return (int64_t)InterlockedExchangeAdd64(p, (LONG64)d);
}
static inline void zc_numa_fence_rel(void) { MemoryBarrier(); }
static inline void zc_numa_fence_sc(void)  { MemoryBarrier(); }
#else
/* Compiler __atomic_* fallback when __STDC_NO_ATOMICS__ or ZC_NUMA_FORCE_NO_ATOMICS */
typedef uint32_t  zc_numa_au32;
typedef int64_t   zc_numa_ai64;
typedef uintptr_t zc_numa_auptr;

static inline uintptr_t zc_numa_uptr_load_rlx(const zc_numa_auptr *p) {
    return __atomic_load_n(p, __ATOMIC_RELAXED);
}
static inline uintptr_t zc_numa_uptr_load_acq(const zc_numa_auptr *p) {
    return __atomic_load_n(p, __ATOMIC_ACQUIRE);
}
static inline void zc_numa_uptr_store_rlx(zc_numa_auptr *p, uintptr_t v) {
    __atomic_store_n(p, v, __ATOMIC_RELAXED);
}
static inline void zc_numa_uptr_store_rel(zc_numa_auptr *p, uintptr_t v) {
    __atomic_store_n(p, v, __ATOMIC_RELEASE);
}
static inline uintptr_t zc_numa_uptr_xchg_acqrel(zc_numa_auptr *p, uintptr_t v) {
    return __atomic_exchange_n(p, v, __ATOMIC_ACQ_REL);
}
static inline bool zc_numa_uptr_cas_acqrel(zc_numa_auptr *p, uintptr_t *expected, uintptr_t desired) {
    return __atomic_compare_exchange_n(
        p, expected, desired, false, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
}

static inline uint32_t zc_numa_u32_load_rlx(const zc_numa_au32 *p) {
    return __atomic_load_n(p, __ATOMIC_RELAXED);
}
static inline uint32_t zc_numa_u32_load_acq(const zc_numa_au32 *p) {
    return __atomic_load_n(p, __ATOMIC_ACQUIRE);
}
static inline uint32_t zc_numa_u32_load_sc(const zc_numa_au32 *p) {
    return __atomic_load_n(p, __ATOMIC_SEQ_CST);
}
static inline void zc_numa_u32_store_rlx(zc_numa_au32 *p, uint32_t v) {
    __atomic_store_n(p, v, __ATOMIC_RELAXED);
}
static inline void zc_numa_u32_store_rel(zc_numa_au32 *p, uint32_t v) {
    __atomic_store_n(p, v, __ATOMIC_RELEASE);
}
static inline void zc_numa_u32_store_sc(zc_numa_au32 *p, uint32_t v) {
    __atomic_store_n(p, v, __ATOMIC_SEQ_CST);
}
static inline uint32_t zc_numa_u32_xchg_acq(zc_numa_au32 *p, uint32_t v) {
    return __atomic_exchange_n(p, v, __ATOMIC_ACQUIRE);
}
static inline uint32_t zc_numa_u32_fadd_rel(zc_numa_au32 *p, uint32_t d) {
    return __atomic_fetch_add(p, d, __ATOMIC_RELEASE);
}
static inline uint32_t zc_numa_u32_fadd_acqrel(zc_numa_au32 *p, uint32_t d) {
    return __atomic_fetch_add(p, d, __ATOMIC_ACQ_REL);
}
static inline uint32_t zc_numa_u32_fadd_sc(zc_numa_au32 *p, uint32_t d) {
    return __atomic_fetch_add(p, d, __ATOMIC_SEQ_CST);
}
static inline uint32_t zc_numa_u32_fsub_rel(zc_numa_au32 *p, uint32_t d) {
    return __atomic_fetch_sub(p, d, __ATOMIC_RELEASE);
}
static inline int64_t zc_numa_i64_load_rlx(const zc_numa_ai64 *p) {
    return __atomic_load_n(p, __ATOMIC_RELAXED);
}
static inline int64_t zc_numa_i64_load_acq(const zc_numa_ai64 *p) {
    return __atomic_load_n(p, __ATOMIC_ACQUIRE);
}
static inline void zc_numa_i64_store_rlx(zc_numa_ai64 *p, int64_t v) {
    __atomic_store_n(p, v, __ATOMIC_RELAXED);
}
static inline void zc_numa_i64_store_rel(zc_numa_ai64 *p, int64_t v) {
    __atomic_store_n(p, v, __ATOMIC_RELEASE);
}
static inline bool zc_numa_i64_cas_sc(zc_numa_ai64 *p, int64_t *expected, int64_t desired) {
    return __atomic_compare_exchange_n(
        p, expected, desired, false, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED);
}
static inline int64_t zc_numa_i64_fadd_rlx(zc_numa_ai64 *p, int64_t d) {
    return __atomic_fetch_add(p, d, __ATOMIC_RELAXED);
}
static inline void zc_numa_fence_rel(void) { __atomic_thread_fence(__ATOMIC_RELEASE); }
static inline void zc_numa_fence_sc(void)  { __atomic_thread_fence(__ATOMIC_SEQ_CST); }
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * UB-Free Bit-Exact Integer Helpers & Balanced Chunk Boundaries
 * ============================================================================ */

static inline uint64_t zc_numa_i64_to_u64(int64_t s) {
    uint64_t u = 0u;
    memcpy(&u, &s, sizeof(u));
    return u;
}

static inline int64_t zc_numa_u64_to_i64(uint64_t u) {
    int64_t s = 0;
    memcpy(&s, &u, sizeof(s));
    return s;
}

static inline int64_t zc_numa_add_wrap_i64(int64_t a, int64_t b) {
    return zc_numa_u64_to_i64(zc_numa_i64_to_u64(a) + zc_numa_i64_to_u64(b));
}

static inline int64_t zc_numa_mul_wrap_i64(int64_t a, int64_t b) {
    return zc_numa_u64_to_i64(zc_numa_i64_to_u64(a) * zc_numa_i64_to_u64(b));
}

static inline int64_t zc_numa_xor_i64(int64_t a, int64_t b) {
    return zc_numa_u64_to_i64(zc_numa_i64_to_u64(a) ^ zc_numa_i64_to_u64(b));
}

/* Overflow-safe chunk boundary certified by `ZcvidNumaHierarchy.numa_two_level_partition_covers`:
 *   offset(k) = k * (span / P) + (k * (span % P)) / P == (k * span) / P */
static inline int64_t zc_numa_chunk_bound(int64_t lo, uint64_t span, uint32_t parts, uint32_t k) {
    uint64_t p  = (uint64_t)parts;
    uint64_t ku = (uint64_t)k;
    uint64_t q  = span / p;
    uint64_t r  = span % p;
    uint64_t off = ku * q + (ku * r) / p;
    return zc_numa_u64_to_i64(zc_numa_i64_to_u64(lo) + off);
}

static inline int64_t zc_numa_monoid_ident_i64(uint32_t op) {
    switch (op) {
    case ZC_NUMA_REDUCE_ADD: return 0;
    case ZC_NUMA_REDUCE_MUL: return 1;
    case ZC_NUMA_REDUCE_MIN: return INT64_MAX;
    case ZC_NUMA_REDUCE_MAX: return INT64_MIN;
    case ZC_NUMA_REDUCE_XOR: return 0;
    default:                 return 0;
    }
}

static inline int64_t zc_numa_monoid_combine_i64(uint32_t op, int64_t a, int64_t b) {
    switch (op) {
    case ZC_NUMA_REDUCE_ADD: return zc_numa_add_wrap_i64(a, b);
    case ZC_NUMA_REDUCE_MUL: return zc_numa_mul_wrap_i64(a, b);
    case ZC_NUMA_REDUCE_MIN: return (a < b) ? a : b;
    case ZC_NUMA_REDUCE_MAX: return (a > b) ? a : b;
    case ZC_NUMA_REDUCE_XOR: return zc_numa_xor_i64(a, b);
    default:                 return zc_numa_add_wrap_i64(a, b);
    }
}

static inline uint64_t zc_numa_monoid_ident_u64(uint32_t op) {
    switch (op) {
    case ZC_NUMA_REDUCE_ADD: return UINT64_C(0);
    case ZC_NUMA_REDUCE_MUL: return UINT64_C(1);
    case ZC_NUMA_REDUCE_MIN: return UINT64_MAX;
    case ZC_NUMA_REDUCE_MAX: return UINT64_C(0);
    case ZC_NUMA_REDUCE_XOR: return UINT64_C(0);
    default:                 return UINT64_C(0);
    }
}

static inline uint64_t zc_numa_monoid_combine_u64(uint32_t op, uint64_t a, uint64_t b) {
    switch (op) {
    case ZC_NUMA_REDUCE_ADD: return a + b;
    case ZC_NUMA_REDUCE_MUL: return a * b;
    case ZC_NUMA_REDUCE_MIN: return (a < b) ? a : b;
    case ZC_NUMA_REDUCE_MAX: return (a > b) ? a : b;
    case ZC_NUMA_REDUCE_XOR: return a ^ b;
    default:                 return a + b;
    }
}

/* ============================================================================
 * Component 1: Zero-Malloc Multi-OS CPU / NUMA Topology Discovery
 *              & 512+ CPU Multi-Word Bitset (`uint64_t cpu_mask[ZC_NUMA_MASK_WORDS]`)
 * ============================================================================ */

static inline uint32_t zc_numa_popcount64(uint64_t x) {
#if defined(__GNUC__) || defined(__clang__)
    return (uint32_t)__builtin_popcountll((unsigned long long)x);
#else
    x = x - ((x >> 1u) & UINT64_C(0x5555555555555555));
    x = (x & UINT64_C(0x3333333333333333)) + ((x >> 2u) & UINT64_C(0x3333333333333333));
    x = (x + (x >> 4u)) & UINT64_C(0x0F0F0F0F0F0F0F0F);
    return (uint32_t)((x * UINT64_C(0x0101010101010101)) >> 56u);
#endif
}

static inline uint32_t zc_numa_ctz64(uint64_t x) {
    if (x == UINT64_C(0)) {
        return 64u;
    }
#if defined(__GNUC__) || defined(__clang__)
    return (uint32_t)__builtin_ctzll((unsigned long long)x);
#else
    uint32_t n = 0u;
    if ((x & UINT64_C(0x00000000FFFFFFFF)) == UINT64_C(0)) { n += 32u; x >>= 32u; }
    if ((x & UINT64_C(0x000000000000FFFF)) == UINT64_C(0)) { n += 16u; x >>= 16u; }
    if ((x & UINT64_C(0x00000000000000FF)) == UINT64_C(0)) { n += 8u;  x >>= 8u;  }
    if ((x & UINT64_C(0x000000000000000F)) == UINT64_C(0)) { n += 4u;  x >>= 4u;  }
    if ((x & UINT64_C(0x0000000000000003)) == UINT64_C(0)) { n += 2u;  x >>= 2u;  }
    if ((x & UINT64_C(0x0000000000000001)) == UINT64_C(0)) { n += 1u; }
    return n;
#endif
}

static inline void zc_numa_mask_zero(uint64_t mask[ZC_NUMA_MASK_WORDS]) {
    memset(mask, 0, sizeof(uint64_t) * (size_t)ZC_NUMA_MASK_WORDS);
}

static inline void zc_numa_mask_set(uint64_t mask[ZC_NUMA_MASK_WORDS], uint32_t cpu) {
    uint32_t word = cpu >> 6u;
    uint32_t bit  = cpu & 63u;
    if (word < ZC_NUMA_MASK_WORDS) {
        mask[word] |= (UINT64_C(1) << bit);
    }
}

static inline void zc_numa_mask_clear(uint64_t mask[ZC_NUMA_MASK_WORDS], uint32_t cpu) {
    uint32_t word = cpu >> 6u;
    uint32_t bit  = cpu & 63u;
    if (word < ZC_NUMA_MASK_WORDS) {
        mask[word] &= ~(UINT64_C(1) << bit);
    }
}

static inline bool zc_numa_mask_test(const uint64_t mask[ZC_NUMA_MASK_WORDS], uint32_t cpu) {
    uint32_t word = cpu >> 6u;
    uint32_t bit  = cpu & 63u;
    if (word >= ZC_NUMA_MASK_WORDS) {
        return false;
    }
    return (mask[word] & (UINT64_C(1) << bit)) != UINT64_C(0);
}

static inline uint32_t zc_numa_mask_count(const uint64_t mask[ZC_NUMA_MASK_WORDS]) {
    uint32_t total = 0u;
    for (uint32_t w = 0u; w < ZC_NUMA_MASK_WORDS; ++w) {
        total += zc_numa_popcount64(mask[w]);
    }
    return total;
}

static inline bool zc_numa_mask_nth_cpu(
    const uint64_t mask[ZC_NUMA_MASK_WORDS],
    uint32_t nth,
    uint32_t *out_cpu
) {
    uint32_t rem = nth;
    for (uint32_t w = 0u; w < ZC_NUMA_MASK_WORDS; ++w) {
        uint64_t v = mask[w];
        if (v == UINT64_C(0)) {
            continue;
        }
        uint32_t cnt = zc_numa_popcount64(v);
        if (rem >= cnt) {
            rem -= cnt;
            continue;
        }
        while (v != UINT64_C(0)) {
            uint32_t b = zc_numa_ctz64(v);
            if (rem == 0u) {
                if (out_cpu != NULL) {
                    *out_cpu = (w << 6u) + b;
                }
                return true;
            }
            rem -= 1u;
            v &= (v - UINT64_C(1));
        }
    }
    return false;
}

typedef struct ZcCpuTopology {
    uint32_t logical_cpus;
    uint32_t physical_p_cores;
    uint32_t physical_e_cores;
    uint32_t cgroup_quota_cpus; /* 0 = unlimited, else ceil(quota/period) */
    uint32_t effective_cpus;    /* min(logical_cpus, cgroup_quota) clamped to [1, ZC_NUMA_MAX_THREADS] */
    uint32_t numa_nodes;        /* 1..ZC_NUMA_MAX_NODES */
    uint32_t cacheline_bytes;   /* 64 or 128 dynamically queried */
    uint32_t page_size_bytes;   /* dynamic OS page size (4096 or 16384 on Apple Silicon) */
    uint64_t cpu_mask[ZC_NUMA_MASK_WORDS];
    uint64_t node_cpu_mask[ZC_NUMA_MAX_NODES][ZC_NUMA_MASK_WORDS];
    uint32_t node_cpu_count[ZC_NUMA_MAX_NODES];
    uint8_t  cpu_to_node[ZC_NUMA_MAX_CPUS];
} ZcCpuTopology;

static inline bool zc_numa_topo_add_cpu(
    ZcCpuTopology *topo,
    uint32_t node_id,
    uint32_t cpu_id
) {
    if (topo == NULL || node_id >= ZC_NUMA_MAX_NODES ||
        cpu_id >= ZC_NUMA_MAX_THREADS || cpu_id >= ZC_NUMA_MASK_BITS) {
        return false;
    }
    if (cpu_id < ZC_NUMA_MAX_CPUS) {
        topo->cpu_to_node[cpu_id] = (uint8_t)node_id;
    }
    zc_numa_mask_set(topo->cpu_mask, cpu_id);
    if (!zc_numa_mask_test(topo->node_cpu_mask[node_id], cpu_id)) {
        zc_numa_mask_set(topo->node_cpu_mask[node_id], cpu_id);
        topo->node_cpu_count[node_id] += 1u;
        return true;
    }
    return false;
}

static inline size_t zc_numa_parse_u64_prefix(const char *s, size_t len, uint64_t *out) {
    uint64_t acc = 0u;
    size_t i = 0u;
    while (i < len && s[i] >= '0' && s[i] <= '9') {
        uint64_t d = (uint64_t)(s[i] - '0');
        if (acc <= (UINT64_MAX - d) / UINT64_C(10)) {
            acc = acc * UINT64_C(10) + d;
        }
        ++i;
    }
    if (i > 0u && out != NULL) {
        *out = acc;
    }
    return i;
}

/* Portable sysfs-format cpulist parser (e.g. "0-15,256-271"): works on all OSes */
static inline uint32_t zc_numa_parse_cpulist(
    const char *text,
    size_t len,
    uint32_t node_id,
    ZcCpuTopology *topo
) {
    if (text == NULL || topo == NULL || node_id >= ZC_NUMA_MAX_NODES) {
        return 0u;
    }
    uint32_t added = 0u;
    size_t pos = 0u;
    const uint64_t max_cpu_limit = (uint64_t)ZC_NUMA_MAX_THREADS;
    while (pos < len) {
        while (pos < len && (text[pos] == ' ' || text[pos] == ',' ||
                             text[pos] == '\n' || text[pos] == '\r' || text[pos] == '\t')) {
            ++pos;
        }
        if (pos >= len) {
            break;
        }
        uint64_t start_cpu = 0u;
        size_t n1 = zc_numa_parse_u64_prefix(text + pos, len - pos, &start_cpu);
        if (n1 == 0u) {
            ++pos;
            continue;
        }
        pos += n1;
        uint64_t end_cpu = start_cpu;
        if (pos < len && text[pos] == '-') {
            ++pos;
            uint64_t parsed_end = start_cpu;
            size_t n2 = zc_numa_parse_u64_prefix(text + pos, len - pos, &parsed_end);
            if (n2 > 0u) {
                end_cpu = parsed_end;
                pos += n2;
            }
        }
        if (start_cpu >= max_cpu_limit || end_cpu < start_cpu) {
            continue;
        }
        if (end_cpu >= max_cpu_limit) {
            end_cpu = max_cpu_limit - 1u;
        }
        for (uint64_t c = start_cpu; c <= end_cpu; ++c) {
            if (zc_numa_topo_add_cpu(topo, node_id, (uint32_t)c)) {
                added += 1u;
            }
        }
    }
    return added;
}

#if defined(__linux__)
static inline size_t zc_numa_linux_read_small_file(const char *path, char *buf, size_t cap) {
    if (path == NULL || buf == NULL || cap < 2u) {
        return 0u;
    }
    int fd = open(path, O_RDONLY);
    if (fd < 0) {
        return 0u;
    }
    size_t total = 0u;
    while (total + 1u < cap) {
        ssize_t n = read(fd, buf + total, cap - 1u - total);
        if (n <= 0) {
            break;
        }
        total += (size_t)n;
    }
    (void)close(fd);
    buf[total] = '\0';
    return total;
}

static inline uint32_t zc_numa_linux_parse_cpulist(
    const char *text,
    size_t len,
    uint32_t node_id,
    ZcCpuTopology *topo
) {
    return zc_numa_parse_cpulist(text, len, node_id, topo);
}

static inline uint32_t zc_numa_linux_read_cgroup_quota(void) {
    char buf[128];
    /* cgroups v2: `/sys/fs/cgroup/cpu.max` -> "max 100000" or "<quota> <period>" */
    size_t n = zc_numa_linux_read_small_file("/sys/fs/cgroup/cpu.max", buf, sizeof(buf));
    if (n > 0u) {
        size_t pos = 0u;
        while (pos < n && (buf[pos] == ' ' || buf[pos] == '\t')) {
            ++pos;
        }
        if (pos + 3u <= n && buf[pos] == 'm' && buf[pos + 1u] == 'a' && buf[pos + 2u] == 'x') {
            return 0u; /* unlimited */
        }
        uint64_t quota = 0u;
        size_t qn = zc_numa_parse_u64_prefix(buf + pos, n - pos, &quota);
        if (qn > 0u && quota > 0u) {
            pos += qn;
            while (pos < n && (buf[pos] == ' ' || buf[pos] == '\t')) {
                ++pos;
            }
            uint64_t period = 100000u;
            (void)zc_numa_parse_u64_prefix(buf + pos, n - pos, &period);
            if (period > 0u) {
                uint64_t eff = (quota + period - 1u) / period;
                if (eff < 1u) {
                    eff = 1u;
                }
                if (eff > (uint64_t)ZC_NUMA_MAX_THREADS) {
                    eff = (uint64_t)ZC_NUMA_MAX_THREADS;
                }
                return (uint32_t)eff;
            }
        }
    }
    return 0u;
}
#endif

static inline uint32_t zc_numa_query_page_size(void) {
#if defined(_WIN32)
    SYSTEM_INFO si;
    GetSystemInfo(&si);
    return (si.dwPageSize >= 4096u) ? (uint32_t)si.dwPageSize : 4096u;
#else
    long ps = sysconf(_SC_PAGESIZE);
    return (ps >= 4096L) ? (uint32_t)ps : 4096u;
#endif
}

static inline void zc_numa_discover_topology(ZcCpuTopology *out) {
    if (out == NULL) {
        return;
    }
    memset(out, 0, sizeof(*out));
    out->cacheline_bytes = (uint32_t)ZC_NUMA_CACHELINE;
    out->page_size_bytes = zc_numa_query_page_size();

#if defined(_WIN32)
    DWORD active_all = GetActiveProcessorCount(ALL_PROCESSOR_GROUPS);
    if (active_all > 0u) {
        out->logical_cpus = (uint32_t)active_all;
    } else {
        SYSTEM_INFO si;
        GetSystemInfo(&si);
        out->logical_cpus = (si.dwNumberOfProcessors > 0u) ? (uint32_t)si.dwNumberOfProcessors : 1u;
    }
    out->physical_p_cores = out->logical_cpus;
    out->physical_e_cores = 0u;
    out->cgroup_quota_cpus = 0u;

    /* Zero-malloc aligned stack buffer for GetLogicalProcessorInformationEx
     * (tries RelationNumaNodeEx = 6 first for >64-core multi-group nodes, then RelationNumaNode). */
    ZC_NUMA_ALIGNAS(16) uint8_t stack_buf[16384];
    DWORD len = (DWORD)sizeof(stack_buf);
    BOOL ok = GetLogicalProcessorInformationEx(
        (LOGICAL_PROCESSOR_RELATIONSHIP)6,
        (PSYSTEM_LOGICAL_PROCESSOR_INFORMATION_EX)(void *)stack_buf,
        &len);
    if (!ok) {
        len = (DWORD)sizeof(stack_buf);
        ok = GetLogicalProcessorInformationEx(
            RelationNumaNode,
            (PSYSTEM_LOGICAL_PROCESSOR_INFORMATION_EX)(void *)stack_buf,
            &len);
    }

    uint32_t found_nodes = 0u;
    if (ok) {
        size_t off = 0u;
        const size_t total_len = (size_t)len;
        const uint32_t kbits = (uint32_t)(sizeof(KAFFINITY) * 8u);
        const size_t rel_off = offsetof(SYSTEM_LOGICAL_PROCESSOR_INFORMATION_EX, Relationship);
        const size_t sz_off  = offsetof(SYSTEM_LOGICAL_PROCESSOR_INFORMATION_EX, Size);
        const size_t hdr_end = sz_off + sizeof(DWORD);
        const size_t ga_off  = offsetof(SYSTEM_LOGICAL_PROCESSOR_INFORMATION_EX, NumaNode.GroupMask);
        while (off + hdr_end <= total_len && found_nodes < ZC_NUMA_MAX_NODES) {
            LOGICAL_PROCESSOR_RELATIONSHIP rel = RelationProcessorCore;
            DWORD rec_size = 0u;
            memcpy(&rel, stack_buf + off + rel_off, sizeof(rel));
            memcpy(&rec_size, stack_buf + off + sz_off, sizeof(rec_size));
            if (rec_size < (DWORD)hdr_end || off + (size_t)rec_size > total_len) {
                break;
            }
            if ((rel == RelationNumaNode || (int)rel == 6) &&
                (size_t)rec_size >= ga_off + sizeof(GROUP_AFFINITY)) {
                uint32_t nid = found_nodes;
                WORD gcnt = 0u;
                if (ga_off >= sizeof(WORD)) {
                    memcpy(&gcnt, stack_buf + off + (ga_off - sizeof(WORD)), sizeof(gcnt));
                }
                if (gcnt == 0u) {
                    gcnt = 1u;
                }
                for (WORD g = 0u; g < gcnt; ++g) {
                    size_t cur_ga = ga_off + (size_t)g * sizeof(GROUP_AFFINITY);
                    if (cur_ga + sizeof(GROUP_AFFINITY) > (size_t)rec_size) {
                        break;
                    }
                    GROUP_AFFINITY ga;
                    memcpy(&ga, stack_buf + off + cur_ga, sizeof(ga));
                    KAFFINITY mask = ga.Mask;
                    uint32_t grp_base = (uint32_t)ga.Group * kbits;
                    for (uint32_t bit = 0u; bit < kbits; ++bit) {
                        if ((mask & (((KAFFINITY)1u) << bit)) != (KAFFINITY)0u) {
                            (void)zc_numa_topo_add_cpu(out, nid, grp_base + bit);
                        }
                    }
                }
                if (out->node_cpu_count[nid] > 0u) {
                    found_nodes += 1u;
                }
            }
            off += (size_t)rec_size;
        }
    }
    out->numa_nodes = found_nodes;

#elif defined(__APPLE__)
    uint32_t ncpu = 1u;
    size_t sz = sizeof(ncpu);
    if (sysctlbyname("hw.ncpu", &ncpu, &sz, NULL, 0) != 0 || ncpu == 0u) {
        long sc = sysconf(_SC_NPROCESSORS_ONLN);
        ncpu = (sc > 0L) ? (uint32_t)sc : 1u;
    }
    out->logical_cpus = ncpu;

    uint32_t pcores = 0u;
    sz = sizeof(pcores);
    if (sysctlbyname("hw.perflevel0.physicalcpu", &pcores, &sz, NULL, 0) == 0 && pcores > 0u) {
        out->physical_p_cores = pcores;
    } else {
        out->physical_p_cores = ncpu;
    }
    uint32_t ecores = 0u;
    sz = sizeof(ecores);
    if (sysctlbyname("hw.perflevel1.physicalcpu", &ecores, &sz, NULL, 0) == 0) {
        out->physical_e_cores = ecores;
    }
    uint64_t cls = 0u;
    sz = sizeof(cls);
    if (sysctlbyname("hw.cachelinesize", &cls, &sz, NULL, 0) == 0 && cls >= 32u && cls <= 256u) {
        out->cacheline_bytes = (uint32_t)cls;
    }
    out->numa_nodes = 1u;
    uint32_t lim = (ncpu < ZC_NUMA_MAX_THREADS) ? ncpu : ZC_NUMA_MAX_THREADS;
    for (uint32_t c = 0u; c < lim; ++c) {
        (void)zc_numa_topo_add_cpu(out, 0u, c);
    }

#elif defined(__linux__)
    long sc = sysconf(_SC_NPROCESSORS_ONLN);
    out->logical_cpus = (sc > 0L) ? (uint32_t)sc : 1u;
    out->physical_p_cores = out->logical_cpus;
    out->physical_e_cores = 0u;
    out->cgroup_quota_cpus = zc_numa_linux_read_cgroup_quota();

    char cls_buf[32];
    size_t clsn = zc_numa_linux_read_small_file(
        "/sys/devices/system/cpu/cpu0/cache/index0/coherency_line_size",
        cls_buf, sizeof(cls_buf));
    if (clsn > 0u) {
        uint64_t cls_val = 0u;
        if (zc_numa_parse_u64_prefix(cls_buf, clsn, &cls_val) > 0u &&
            cls_val >= 32u && cls_val <= 256u) {
            out->cacheline_bytes = (uint32_t)cls_val;
        }
    }

#  if !defined(ZC_NUMA_FORCE_SINGLE_NODE)
    uint32_t found_nodes = 0u;
    for (uint32_t k = 0u; k < ZC_NUMA_MAX_NODES; ++k) {
        /* Construct `/sys/devices/system/node/nodeK/cpulist` without stdio */
        char path[80];
        static const char prefix[] = "/sys/devices/system/node/node";
        static const char suffix[] = "/cpulist";
        size_t plen = sizeof(prefix) - 1u;
        size_t slen = sizeof(suffix) - 1u;
        memcpy(path, prefix, plen);
        size_t pos = plen;
        char digits[12];
        size_t dlen = 0u;
        uint32_t tmp = k;
        do {
            digits[dlen++] = (char)('0' + (tmp % 10u));
            tmp /= 10u;
        } while (tmp > 0u && dlen < sizeof(digits));
        while (dlen > 0u) {
            path[pos++] = digits[--dlen];
        }
        memcpy(path + pos, suffix, slen);
        pos += slen;
        path[pos] = '\0';

        char list_buf[2048];
        size_t ln = zc_numa_linux_read_small_file(path, list_buf, sizeof(list_buf));
        if (ln > 0u) {
            if (zc_numa_linux_parse_cpulist(list_buf, ln, found_nodes, out) > 0u) {
                found_nodes += 1u;
            }
        }
    }
    out->numa_nodes = found_nodes;
#  else
    out->numa_nodes = 0u;
#  endif

#else
    long sc = sysconf(_SC_NPROCESSORS_ONLN);
    out->logical_cpus = (sc > 0L) ? (uint32_t)sc : 1u;
    out->physical_p_cores = out->logical_cpus;
    out->numa_nodes = 0u;
#endif

    /* Fallback uniform 1-node topology if OS sysfs/Win32 query reported 0 nodes */
    if (out->numa_nodes == 0u) {
        out->numa_nodes = 1u;
        uint32_t lim = (out->logical_cpus < ZC_NUMA_MAX_THREADS)
                           ? out->logical_cpus
                           : ZC_NUMA_MAX_THREADS;
        if (lim == 0u) {
            lim = 1u;
        }
        for (uint32_t c = 0u; c < lim; ++c) {
            (void)zc_numa_topo_add_cpu(out, 0u, c);
        }
    }

    uint32_t eff = out->logical_cpus;
    if (out->cgroup_quota_cpus > 0u && out->cgroup_quota_cpus < eff) {
        eff = out->cgroup_quota_cpus;
    }
    if (eff > ZC_NUMA_MAX_THREADS) {
        eff = ZC_NUMA_MAX_THREADS;
    }
    if (eff == 0u) {
        eff = 1u;
    }
    out->effective_cpus = eff;
}

static inline bool zc_numa_pin_current_thread_mask(
    const uint64_t cpu_mask[ZC_NUMA_MASK_WORDS]
) {
    if (cpu_mask == NULL) {
        return false;
    }
#if defined(_WIN32)
    uint32_t first_cpu = 0u;
    if (!zc_numa_mask_nth_cpu(cpu_mask, 0u, &first_cpu)) {
        return false;
    }
    const uint32_t kbits = (uint32_t)(sizeof(KAFFINITY) * 8u);
    uint32_t grp = first_cpu / kbits;
    GROUP_AFFINITY ga;
    memset(&ga, 0, sizeof(ga));
    ga.Group = (WORD)grp;
    for (uint32_t bit = 0u; bit < kbits; ++bit) {
        uint32_t cid = grp * kbits + bit;
        if (cid < ZC_NUMA_MASK_BITS && zc_numa_mask_test(cpu_mask, cid)) {
            ga.Mask |= ((KAFFINITY)1u) << bit;
        }
    }
    if (ga.Mask == (KAFFINITY)0u) {
        return false;
    }
    return SetThreadGroupAffinity(GetCurrentThread(), &ga, NULL) != 0;
#elif defined(__APPLE__)
    (void)cpu_mask;
    return pthread_set_qos_class_self_np(QOS_CLASS_USER_INITIATED, 0) == 0;
#elif defined(__linux__) && defined(SYS_sched_setaffinity)
    const uint32_t ul_bits = (uint32_t)(sizeof(unsigned long) * 8u);
    unsigned long kmask[((ZC_NUMA_MASK_BITS > 1024u ? ZC_NUMA_MASK_BITS : 1024u) +
                         (sizeof(unsigned long) * 8u) - 1u) / (sizeof(unsigned long) * 8u)];
    memset(kmask, 0, sizeof(kmask));
    bool any = false;
    for (uint32_t w = 0u; w < ZC_NUMA_MASK_WORDS; ++w) {
        uint64_t bits = cpu_mask[w];
        while (bits != UINT64_C(0)) {
            uint32_t b = zc_numa_ctz64(bits);
            uint32_t c = (w << 6u) + b;
            size_t kw = (size_t)(c / ul_bits);
            uint32_t kb = c % ul_bits;
            kmask[kw] |= ((unsigned long)1u) << kb;
            bits &= (bits - UINT64_C(1));
            any = true;
        }
    }
    if (!any) {
        return false;
    }
    long rc = syscall(SYS_sched_setaffinity, 0, sizeof(kmask), kmask);
    return (rc == 0L);
#else
    (void)cpu_mask;
    return false;
#endif
}

static inline bool zc_numa_pin_current_thread(uint32_t cpu_id) {
#if defined(__APPLE__)
    (void)cpu_id;
    return pthread_set_qos_class_self_np(QOS_CLASS_USER_INITIATED, 0) == 0;
#else
    if (cpu_id >= ZC_NUMA_MASK_BITS) {
        return false;
    }
    uint64_t cpu_mask[ZC_NUMA_MASK_WORDS];
    zc_numa_mask_zero(cpu_mask);
    zc_numa_mask_set(cpu_mask, cpu_id);
    return zc_numa_pin_current_thread_mask(cpu_mask);
#endif
}

static inline void zc_numa_current_cpu_and_node(uint32_t *out_cpu, uint32_t *out_node) {
    uint32_t c = 0u;
    uint32_t n = 0u;
#if defined(_WIN32)
    const uint32_t kbits = (uint32_t)(sizeof(KAFFINITY) * 8u);
    PROCESSOR_NUMBER pn;
    GetCurrentProcessorNumberEx(&pn);
    c = (uint32_t)pn.Group * kbits + (uint32_t)pn.Number;
    USHORT node_num = 0u;
    if (GetNumaProcessorNodeEx(&pn, &node_num)) {
        n = (uint32_t)node_num;
    }
#elif defined(__linux__) && defined(SYS_getcpu)
    unsigned cpu_tmp = 0u;
    unsigned node_tmp = 0u;
    if (syscall(SYS_getcpu, &cpu_tmp, &node_tmp, NULL) == 0L) {
        c = (uint32_t)cpu_tmp;
        n = (uint32_t)node_tmp;
    }
#endif
    if (out_cpu != NULL) {
        *out_cpu = c;
    }
    if (out_node != NULL) {
        *out_node = n;
    }
}

/* ============================================================================
 * Component 2: Fixed-Capacity Cache-Line-Isolated Chase-Lev Work-Stealing Deque
 *
 * Implements Lê et al. (PPoPP 2013) weak-memory-model Chase-Lev deque with
 * fixed ring capacity `ZC_NUMA_DEQUE_CAP = 256` (zero malloc, zero GC/hazard
 * pointers). Ring entries use relaxed atomic 64-bit stores/loads so concurrent
 * thief probes are 100% C11 data-race free.
 * Certified by `ZcvidNumaHierarchy.chase_lev_fixed_ring_no_overflow_and_disjoint`.
 * ============================================================================ */

typedef struct ZcWorkTask {
    int64_t lo;
    int64_t hi;
} ZcWorkTask;

typedef struct ZcChaseLevDeque {
    ZC_NUMA_ALIGNAS(ZC_NUMA_CACHELINE) zc_numa_ai64 top;
    ZC_NUMA_ALIGNAS(ZC_NUMA_CACHELINE) zc_numa_ai64 bottom;
    ZC_NUMA_ALIGNAS(ZC_NUMA_CACHELINE) zc_numa_ai64 ring_lo[ZC_NUMA_DEQUE_CAP];
    zc_numa_ai64 ring_hi[ZC_NUMA_DEQUE_CAP];
} ZcChaseLevDeque;

static inline void zc_deque_init(ZcChaseLevDeque *dq) {
    if (dq == NULL) {
        return;
    }
    zc_numa_i64_store_rlx(&dq->top, 0);
    zc_numa_i64_store_rlx(&dq->bottom, 0);
    for (uint32_t i = 0u; i < ZC_NUMA_DEQUE_CAP; ++i) {
        zc_numa_i64_store_rlx(&dq->ring_lo[i], 0);
        zc_numa_i64_store_rlx(&dq->ring_hi[i], 0);
    }
}

static inline int64_t zc_deque_approx_size(const ZcChaseLevDeque *dq) {
    int64_t b = zc_numa_i64_load_rlx(&dq->bottom);
    int64_t t = zc_numa_i64_load_rlx(&dq->top);
    return (b > t) ? (b - t) : 0;
}

/* Owner-only bottom push. Returns false if full (caller executes task inline!). */
static inline bool zc_deque_push(ZcChaseLevDeque *dq, ZcWorkTask task) {
    int64_t b = zc_numa_i64_load_rlx(&dq->bottom);
    int64_t t = zc_numa_i64_load_acq(&dq->top);
    if (b - t >= (int64_t)ZC_NUMA_DEQUE_CAP) {
        return false;
    }
    uint32_t idx = (uint32_t)((uint64_t)b & (uint64_t)ZC_NUMA_DEQUE_MASK);
    zc_numa_i64_store_rlx(&dq->ring_lo[idx], task.lo);
    zc_numa_i64_store_rlx(&dq->ring_hi[idx], task.hi);
    zc_numa_fence_rel();
    zc_numa_i64_store_rlx(&dq->bottom, b + 1);
    return true;
}

/* Owner-only LIFO bottom pop (ARM64-safe memory orderings). */
static inline bool zc_deque_pop(ZcChaseLevDeque *dq, ZcWorkTask *out) {
    int64_t b = zc_numa_i64_load_rlx(&dq->bottom) - 1;
    zc_numa_i64_store_rlx(&dq->bottom, b);
    zc_numa_fence_sc();
    int64_t t = zc_numa_i64_load_rlx(&dq->top);
    if (t <= b) {
        uint32_t idx = (uint32_t)((uint64_t)b & (uint64_t)ZC_NUMA_DEQUE_MASK);
        ZcWorkTask task;
        task.lo = zc_numa_i64_load_rlx(&dq->ring_lo[idx]);
        task.hi = zc_numa_i64_load_rlx(&dq->ring_hi[idx]);
        if (t == b) {
            int64_t expected = t;
            if (!zc_numa_i64_cas_sc(&dq->top, &expected, t + 1)) {
                zc_numa_i64_store_rlx(&dq->bottom, b + 1);
                return false;
            }
            zc_numa_i64_store_rlx(&dq->bottom, b + 1);
        }
        if (out != NULL) {
            *out = task;
        }
        return true;
    }
    zc_numa_i64_store_rlx(&dq->bottom, b + 1);
    return false;
}

/* Concurrent thief FIFO top steal (ARM64-safe memory orderings).
 * Returns: 1 = stolen, 0 = empty, -1 = contended (retry). */
static inline int zc_deque_steal(ZcChaseLevDeque *dq, ZcWorkTask *out) {
    int64_t t = zc_numa_i64_load_acq(&dq->top);
    zc_numa_fence_sc();
    int64_t b = zc_numa_i64_load_acq(&dq->bottom);
    if (t < b) {
        uint32_t idx = (uint32_t)((uint64_t)t & (uint64_t)ZC_NUMA_DEQUE_MASK);
        ZcWorkTask task;
        task.lo = zc_numa_i64_load_rlx(&dq->ring_lo[idx]);
        task.hi = zc_numa_i64_load_rlx(&dq->ring_hi[idx]);
        int64_t expected = t;
        if (!zc_numa_i64_cas_sc(&dq->top, &expected, t + 1)) {
            return -1;
        }
        if (out != NULL) {
            *out = task;
        }
        return 1;
    }
    return 0;
}

/* ============================================================================
 * Component 3: Control-Plane OS Virtual-Memory Pool & 2-Level NUMA Barriers
 *
 * Zero `.bss` bloat on laptops while scaling seamlessly to 512+ threads:
 *   - All per-thread arrays (`deques`, `slots`, `threads`, `wargs`) are
 *     allocated ONCE at Control-Plane init via OS virtual memory
 *     (`mmap(MAP_PRIVATE|MAP_ANONYMOUS)` on POSIX / `VirtualAlloc(MEM_COMMIT|
 *     MEM_RESERVE)` on Win32) sized to `actual_threads = min(discovered_cpus,
 *     ZC_NUMA_MAX_THREADS)`, and released cleanly in destructor (`munmap` /
 *     `VirtualFree`).
 *   - If virtual allocation is disabled (`ZC_NUMA_DISABLE_VMEM`) or fails,
 *     falls back to a tiny <=16-thread static buffer (0 `malloc`, 0 `<stdlib.h>`).
 * ============================================================================ */

typedef void (*ZcNumaRangeFn)(
    int64_t chunk_lo,
    int64_t chunk_hi,
    uint32_t worker_id,
    uint32_t numa_node,
    void *ctx
);

typedef int64_t (*ZcNumaReduceI64Fn)(
    int64_t chunk_lo,
    int64_t chunk_hi,
    uint32_t worker_id,
    void *ctx
);

typedef uint64_t (*ZcNumaReduceU64Fn)(
    int64_t chunk_lo,
    int64_t chunk_hi,
    uint32_t worker_id,
    void *ctx
);

typedef struct ZcNumaNodeBarrier {
    ZC_NUMA_ALIGNAS(ZC_NUMA_CACHELINE) zc_numa_au32 done_in_node;
    uint32_t expected_in_node;
    uint32_t first_worker;
    uint32_t worker_count;
} ZcNumaNodeBarrier;

typedef struct ZcNumaWorkerSlot {
    ZC_NUMA_ALIGNAS(ZC_NUMA_CACHELINE) zc_numa_au32 req_epoch;
    ZcNumaRangeFn fn;
    void         *ctx;
    int64_t       chunk_lo;
    int64_t       chunk_hi;
    int64_t       red_i64;
    uint64_t      red_u64;
    uint32_t      worker_id;
    uint32_t      numa_node;
    uint32_t      os_cpu_id;
    uint32_t      sched_mode;
    uint32_t      active_workers;
    uint32_t      active_nodes;
    uint32_t      rng_state;
} ZcNumaWorkerSlot;

typedef struct ZcNumaPool ZcNumaPool;

typedef struct ZcNumaPoolWorkerArg {
    ZcNumaPool *pool;
    uint32_t    worker_id;
} ZcNumaPoolWorkerArg;

#if defined(_WIN32)
typedef HANDLE ZcNumaOsThread;
#else
typedef pthread_t ZcNumaOsThread;
#endif

typedef struct ZcNumaStaticFallback {
    ZcChaseLevDeque     deques[ZC_NUMA_STATIC_FALLBACK_THREADS];
    ZcNumaWorkerSlot    slots[ZC_NUMA_STATIC_FALLBACK_THREADS];
    ZcNumaPoolWorkerArg wargs[ZC_NUMA_STATIC_FALLBACK_THREADS];
    ZcNumaOsThread      threads[ZC_NUMA_STATIC_FALLBACK_THREADS];
} ZcNumaStaticFallback;

struct ZcNumaPool {
    ZC_NUMA_ALIGNAS(ZC_NUMA_CACHELINE) zc_numa_au32 busy;
    ZC_NUMA_ALIGNAS(ZC_NUMA_CACHELINE) zc_numa_au32 nodes_finished;
    ZC_NUMA_ALIGNAS(ZC_NUMA_CACHELINE) zc_numa_au32 sleeping;
    ZC_NUMA_ALIGNAS(ZC_NUMA_CACHELINE) zc_numa_au32 shutdown;
    ZC_NUMA_ALIGNAS(ZC_NUMA_CACHELINE) zc_numa_ai64 steal_remaining;

    uint32_t      topo_ready;
    uint32_t      spawned;
    uint32_t      next_epoch;
    uint32_t      capacity;
    uint32_t      using_static_fallback;
    uint32_t      sync_init;
    void         *vm_base;
    size_t        vm_bytes;
    ZcCpuTopology topo;

#if defined(_WIN32)
    SRWLOCK            mtx;
    CONDITION_VARIABLE cv;
#else
    pthread_mutex_t    mtx;
    pthread_cond_t     cv;
#endif

    ZcNumaOsThread      *threads;
    ZcNumaPoolWorkerArg *wargs;
    ZcNumaWorkerSlot    *slots;
    ZcChaseLevDeque     *deques;
    ZcNumaNodeBarrier    node_barriers[ZC_NUMA_MAX_NODES];
};

static ZcNumaStaticFallback g_zc_numa_static_fallback;
static zc_numa_au32         g_zc_numa_fallback_claimed;

#if defined(_WIN32)
static ZcNumaPool g_zc_numa_pool;
#else
static ZcNumaPool g_zc_numa_pool = {
    .mtx       = PTHREAD_MUTEX_INITIALIZER,
    .cv        = PTHREAD_COND_INITIALIZER,
    .sync_init = 2u
};
#endif

static inline size_t zc_numa_align_up(size_t n, size_t align) {
    if (align <= 1u) {
        return n;
    }
    size_t add = align - 1u;
    if (n > SIZE_MAX - add) {
        return 0u;
    }
    return ((n + add) / align) * align;
}

static inline void *zc_numa_vm_alloc(size_t req_bytes, size_t *out_bytes) {
    if (req_bytes == 0u || out_bytes == NULL) {
        return NULL;
    }
#if defined(ZC_NUMA_DISABLE_VMEM) || defined(ZC_NUMA_NO_ANON_MMAP)
    (void)req_bytes;
    *out_bytes = 0u;
    return NULL;
#elif defined(_WIN32)
    size_t ps = (size_t)zc_numa_query_page_size();
    size_t bytes = zc_numa_align_up(req_bytes, ps);
    if (bytes == 0u) {
        *out_bytes = 0u;
        return NULL;
    }
    void *ptr = VirtualAlloc(NULL, bytes, MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE);
    if (ptr == NULL) {
        *out_bytes = 0u;
        return NULL;
    }
    *out_bytes = bytes;
    return ptr;
#else
    size_t ps = (size_t)zc_numa_query_page_size();
    size_t bytes = zc_numa_align_up(req_bytes, ps);
    if (bytes == 0u) {
        *out_bytes = 0u;
        return NULL;
    }
    void *ptr = mmap(NULL, bytes, PROT_READ | PROT_WRITE,
                     MAP_PRIVATE | ZC_NUMA_MAP_ANON, -1, 0);
    if (ptr == MAP_FAILED) {
        *out_bytes = 0u;
        return NULL;
    }
    *out_bytes = bytes;
    return ptr;
#endif
}

static inline void zc_numa_vm_release(void *base, size_t bytes) {
    if (base == NULL || bytes == 0u) {
        return;
    }
#if defined(_WIN32)
    (void)bytes;
    (void)VirtualFree(base, 0u, MEM_RELEASE);
#elif !defined(ZC_NUMA_NO_ANON_MMAP)
    (void)munmap(base, bytes);
#else
    (void)base;
    (void)bytes;
#endif
}

static inline uint32_t zc_numa_xorshift32(uint32_t *state) {
    uint32_t x = *state;
    if (x == 0u) {
        x = UINT32_C(0x9E3779B9);
    }
    x ^= x << 13u;
    x ^= x >> 17u;
    x ^= x << 5u;
    *state = x;
    return x;
}

static inline void zc_numa_pool_signal_node_done(ZcNumaPool *pool, uint32_t node_id) {
    ZcNumaNodeBarrier *nb = &pool->node_barriers[node_id];
    /* acq_rel ensures the last arriving worker on this node acquires all
     * prior sibling workers' stores before publishing node completion (ARM64!). */
    uint32_t prev = zc_numa_u32_fadd_acqrel(&nb->done_in_node, 1u);
    if (prev + 1u == nb->expected_in_node) {
        (void)zc_numa_u32_fadd_acqrel(&pool->nodes_finished, 1u);
    }
}

/* Execute local deque + hierarchical NUMA-first work-stealing loop */
static inline void zc_numa_worker_run_steal(ZcNumaPool *pool, uint32_t wid) {
    ZcNumaWorkerSlot *slot = &pool->slots[wid];
    ZcNumaRangeFn fn = slot->fn;
    void *ctx = slot->ctx;
    uint32_t nworkers = slot->active_workers;
    uint32_t my_node  = slot->numa_node;
    ZcNumaNodeBarrier *my_nb = &pool->node_barriers[my_node];
    uint32_t rng = slot->rng_state ^ (wid * UINT32_C(2654435761) + 1u);

    ZcWorkTask task;
    uint32_t empty_spins = 0u;

    for (;;) {
        /* 1. Fast local LIFO pop */
        if (zc_deque_pop(&pool->deques[wid], &task)) {
            if (task.lo < task.hi && fn != NULL) {
                fn(task.lo, task.hi, wid, my_node, ctx);
            }
            (void)zc_numa_i64_fadd_rlx(&pool->steal_remaining, -1);
            empty_spins = 0u;
            continue;
        }

        if (zc_numa_i64_load_acq(&pool->steal_remaining) <= 0) {
            break;
        }

        bool got = false;
        /* 2. Intra-NUMA-node sibling steal first (preserves L3/NUMA locality) */
        if (my_nb->worker_count > 1u) {
            uint32_t start = zc_numa_xorshift32(&rng) % my_nb->worker_count;
            for (uint32_t attempt = 0u; attempt < my_nb->worker_count; ++attempt) {
                uint32_t victim = my_nb->first_worker +
                                  ((start + attempt) % my_nb->worker_count);
                if (victim == wid || victim >= nworkers) {
                    continue;
                }
                for (uint32_t retry = 0u; retry < 4u; ++retry) {
                    int sr = zc_deque_steal(&pool->deques[victim], &task);
                    if (sr == 1) {
                        got = true;
                        break;
                    }
                    if (sr == 0) {
                        break;
                    }
                }
                if (got) {
                    break;
                }
            }
        }

        /* 3. Inter-NUMA steal across all active workers */
        if (!got && nworkers > 1u) {
            uint32_t start = zc_numa_xorshift32(&rng) % nworkers;
            for (uint32_t attempt = 0u; attempt < nworkers; ++attempt) {
                uint32_t victim = (start + attempt) % nworkers;
                if (victim == wid) {
                    continue;
                }
                for (uint32_t retry = 0u; retry < 4u; ++retry) {
                    int sr = zc_deque_steal(&pool->deques[victim], &task);
                    if (sr == 1) {
                        got = true;
                        break;
                    }
                    if (sr == 0) {
                        break;
                    }
                }
                if (got) {
                    break;
                }
            }
        }

        if (got) {
            if (task.lo < task.hi && fn != NULL) {
                fn(task.lo, task.hi, wid, my_node, ctx);
            }
            (void)zc_numa_i64_fadd_rlx(&pool->steal_remaining, -1);
            empty_spins = 0u;
        } else {
            if (zc_numa_i64_load_acq(&pool->steal_remaining) <= 0) {
                break;
            }
            empty_spins += 1u;
            if (empty_spins < 64u) {
                zc_numa_cpu_relax();
            } else {
                zc_numa_cpu_relax();
                zc_numa_cpu_relax();
            }
        }
    }
    slot->rng_state = rng;
}

static inline void zc_numa_worker_execute_slot(ZcNumaPool *pool, uint32_t wid) {
    ZcNumaWorkerSlot *slot = &pool->slots[wid];
    if (slot->sched_mode == ZC_NUMA_SCHED_STEAL) {
        zc_numa_worker_run_steal(pool, wid);
    } else {
        if (slot->chunk_lo < slot->chunk_hi && slot->fn != NULL) {
            slot->fn(slot->chunk_lo, slot->chunk_hi, wid, slot->numa_node, slot->ctx);
        }
    }
}

#if defined(_WIN32)
ZC_NUMA_UNUSED static DWORD WINAPI zc_numa_win32_worker_main(LPVOID arg) {
    ZcNumaPoolWorkerArg *wa = (ZcNumaPoolWorkerArg *)arg;
    uint32_t wid = wa->worker_id;
    ZcNumaPool *pool = (wa->pool != NULL) ? wa->pool : &g_zc_numa_pool;
    uint32_t seen_epoch = 0u;

    (void)zc_numa_pin_current_thread(pool->slots[wid].os_cpu_id);

    for (;;) {
        uint32_t cur = zc_numa_u32_load_acq(&pool->slots[wid].req_epoch);
        uint32_t spins = 0u;
        while (cur == seen_epoch) {
            if (zc_numa_u32_load_acq(&pool->shutdown) != 0u) {
                return 0;
            }
            if (spins < 4096u) {
                zc_numa_cpu_relax();
                spins += 1u;
                cur = zc_numa_u32_load_acq(&pool->slots[wid].req_epoch);
            } else {
                AcquireSRWLockExclusive(&pool->mtx);
                (void)zc_numa_u32_fadd_sc(&pool->sleeping, 1u);
                cur = zc_numa_u32_load_sc(&pool->slots[wid].req_epoch);
                while (cur == seen_epoch &&
                       zc_numa_u32_load_sc(&pool->shutdown) == 0u) {
                    (void)SleepConditionVariableSRW(&pool->cv, &pool->mtx, INFINITE, 0);
                    cur = zc_numa_u32_load_sc(&pool->slots[wid].req_epoch);
                }
                (void)zc_numa_u32_fsub_rel(&pool->sleeping, 1u);
                ReleaseSRWLockExclusive(&pool->mtx);
                spins = 0u;
            }
        }
        seen_epoch = cur;
        if (zc_numa_u32_load_acq(&pool->shutdown) != 0u) {
            return 0;
        }
        zc_numa_worker_execute_slot(pool, wid);
        zc_numa_pool_signal_node_done(pool, pool->slots[wid].numa_node);
    }
}
#else
ZC_NUMA_UNUSED static void *zc_numa_pthread_worker_main(void *arg) {
#ifdef ZC_STACK_GUARD_THREAD
    ZC_STACK_GUARD_THREAD();
#endif
    ZcNumaPoolWorkerArg *wa = (ZcNumaPoolWorkerArg *)arg;
    uint32_t wid = wa->worker_id;
    ZcNumaPool *pool = (wa->pool != NULL) ? wa->pool : &g_zc_numa_pool;
    uint32_t seen_epoch = 0u;

    (void)zc_numa_pin_current_thread(pool->slots[wid].os_cpu_id);

    for (;;) {
        uint32_t cur = zc_numa_u32_load_acq(&pool->slots[wid].req_epoch);
        uint32_t spins = 0u;
        while (cur == seen_epoch) {
            if (zc_numa_u32_load_acq(&pool->shutdown) != 0u) {
                return NULL;
            }
            if (spins < 8192u) {
                zc_numa_cpu_relax();
                spins += 1u;
                cur = zc_numa_u32_load_acq(&pool->slots[wid].req_epoch);
            } else {
                (void)pthread_mutex_lock(&pool->mtx);
                (void)zc_numa_u32_fadd_sc(&pool->sleeping, 1u);
                cur = zc_numa_u32_load_sc(&pool->slots[wid].req_epoch);
                while (cur == seen_epoch &&
                       zc_numa_u32_load_sc(&pool->shutdown) == 0u) {
                    (void)pthread_cond_wait(&pool->cv, &pool->mtx);
                    cur = zc_numa_u32_load_sc(&pool->slots[wid].req_epoch);
                }
                (void)zc_numa_u32_fsub_rel(&pool->sleeping, 1u);
                (void)pthread_mutex_unlock(&pool->mtx);
                spins = 0u;
            }
        }
        seen_epoch = cur;
        if (zc_numa_u32_load_acq(&pool->shutdown) != 0u) {
            return NULL;
        }
        zc_numa_worker_execute_slot(pool, wid);
        zc_numa_pool_signal_node_done(pool, pool->slots[wid].numa_node);
    }
}
#endif

static inline void zc_numa_pool_init_sync(ZcNumaPool *pool) {
    if (pool == NULL || pool->sync_init != 0u) {
        return;
    }
#if defined(_WIN32)
    InitializeSRWLock(&pool->mtx);
    InitializeConditionVariable(&pool->cv);
    pool->sync_init = 1u;
#else
    (void)pthread_mutex_init(&pool->mtx, NULL);
    (void)pthread_cond_init(&pool->cv, NULL);
    pool->sync_init = 1u;
#endif
}

static inline void zc_numa_pool_destroy(ZcNumaPool *pool) {
    if (pool == NULL) {
        return;
    }
    /* Acquire busy lock before shutting down workers / releasing VM to prevent deadlock & UAF. */
    while (zc_numa_u32_xchg_acq(&pool->busy, 1u) != 0u) {
        zc_numa_cpu_relax();
    }
    if (pool->spawned > 0u) {
#if defined(_WIN32)
        AcquireSRWLockExclusive(&pool->mtx);
        zc_numa_u32_store_sc(&pool->shutdown, 1u);
        WakeAllConditionVariable(&pool->cv);
        ReleaseSRWLockExclusive(&pool->mtx);
        for (uint32_t k = 1u; k <= pool->spawned; ++k) {
            if (pool->threads != NULL && pool->threads[k] != NULL) {
                (void)WaitForSingleObject(pool->threads[k], INFINITE);
                (void)CloseHandle(pool->threads[k]);
                pool->threads[k] = NULL;
            }
            if (pool->slots != NULL) {
                zc_numa_u32_store_rlx(&pool->slots[k].req_epoch, 0u);
            }
        }
#else
        (void)pthread_mutex_lock(&pool->mtx);
        zc_numa_u32_store_sc(&pool->shutdown, 1u);
        (void)pthread_cond_broadcast(&pool->cv);
        (void)pthread_mutex_unlock(&pool->mtx);
        for (uint32_t k = 1u; k <= pool->spawned; ++k) {
            if (pool->threads != NULL) {
                (void)pthread_join(pool->threads[k], NULL);
            }
            if (pool->slots != NULL) {
                zc_numa_u32_store_rlx(&pool->slots[k].req_epoch, 0u);
            }
        }
#endif
        pool->spawned = 0u;
    }

    if (pool->vm_base != NULL) {
        zc_numa_vm_release(pool->vm_base, pool->vm_bytes);
        pool->vm_base  = NULL;
        pool->vm_bytes = 0u;
    } else if (pool->using_static_fallback != 0u) {
        zc_numa_u32_store_rel(&g_zc_numa_fallback_claimed, 0u);
    }

    pool->threads               = NULL;
    pool->wargs                 = NULL;
    pool->slots                 = NULL;
    pool->deques                = NULL;
    pool->capacity              = 0u;
    pool->using_static_fallback = 0u;
    pool->topo_ready            = 0u;
    pool->next_epoch            = 0u;
    zc_numa_u32_store_rlx(&pool->shutdown, 0u);
    zc_numa_u32_store_rlx(&pool->sleeping, 0u);
    zc_numa_u32_store_rlx(&pool->nodes_finished, 0u);

#if !defined(_WIN32)
    if (pool->sync_init == 1u) {
        (void)pthread_cond_destroy(&pool->cv);
        (void)pthread_mutex_destroy(&pool->mtx);
        pool->sync_init = 0u;
    }
#endif
    zc_numa_u32_store_rel(&pool->busy, 0u);
}

static inline void zc_numa_pool_shutdown(void) {
    zc_numa_pool_destroy(&g_zc_numa_pool);
}

#if defined(__GNUC__) || defined(__clang__)
__attribute__((destructor))
ZC_NUMA_UNUSED static void zc_numa_pool_dtor(void) {
    zc_numa_pool_shutdown();
}
#endif

static inline bool zc_numa_pool_alloc_storage(ZcNumaPool *pool, uint32_t target_cap) {
    if (pool == NULL || target_cap == 0u) {
        return false;
    }
    if (target_cap > ZC_NUMA_MAX_THREADS) {
        target_cap = ZC_NUMA_MAX_THREADS;
    }
    size_t cap   = (size_t)target_cap;
    size_t align = (size_t)ZC_NUMA_CACHELINE;

    size_t sz_deques  = cap * sizeof(ZcChaseLevDeque);
    size_t sz_slots   = cap * sizeof(ZcNumaWorkerSlot);
    size_t sz_threads = cap * sizeof(ZcNumaOsThread);
    size_t sz_wargs   = cap * sizeof(ZcNumaPoolWorkerArg);

    size_t off_deques  = 0u;
    size_t off_slots   = zc_numa_align_up(off_deques + sz_deques, align);
    size_t off_threads = zc_numa_align_up(off_slots + sz_slots, align);
    size_t off_wargs   = zc_numa_align_up(off_threads + sz_threads, align);
    size_t total_req   = zc_numa_align_up(off_wargs + sz_wargs, align);

    size_t vm_bytes = 0u;
    void *vm_base = zc_numa_vm_alloc(total_req, &vm_bytes);
    if (vm_base != NULL) {
        uint8_t *raw = (uint8_t *)vm_base;
        pool->vm_base               = vm_base;
        pool->vm_bytes              = vm_bytes;
        pool->deques                = (ZcChaseLevDeque *)(void *)(raw + off_deques);
        pool->slots                 = (ZcNumaWorkerSlot *)(void *)(raw + off_slots);
        pool->threads               = (ZcNumaOsThread *)(void *)(raw + off_threads);
        pool->wargs                 = (ZcNumaPoolWorkerArg *)(void *)(raw + off_wargs);
        pool->capacity              = target_cap;
        pool->using_static_fallback = 0u;
        return true;
    }

    /* Clean tiny static fallback for <= 16 threads when VM allocation is disabled or fails */
    if (zc_numa_u32_xchg_acq(&g_zc_numa_fallback_claimed, 1u) == 0u) {
        uint32_t fb_cap = (target_cap < ZC_NUMA_STATIC_FALLBACK_THREADS)
                              ? target_cap
                              : ZC_NUMA_STATIC_FALLBACK_THREADS;
        memset(&g_zc_numa_static_fallback, 0, sizeof(g_zc_numa_static_fallback));
        pool->vm_base               = NULL;
        pool->vm_bytes              = 0u;
        pool->deques                = g_zc_numa_static_fallback.deques;
        pool->slots                 = g_zc_numa_static_fallback.slots;
        pool->threads               = g_zc_numa_static_fallback.threads;
        pool->wargs                 = g_zc_numa_static_fallback.wargs;
        pool->capacity              = fb_cap;
        pool->using_static_fallback = 1u;
        return true;
    }

    pool->vm_base               = NULL;
    pool->vm_bytes              = 0u;
    pool->deques                = NULL;
    pool->slots                 = NULL;
    pool->threads               = NULL;
    pool->wargs                 = NULL;
    pool->capacity              = 0u;
    pool->using_static_fallback = 0u;
    return false;
}

/* Control-Plane pool initializer: allocates per-thread arrays once via OS VM
 * (or tiny <=16-thread static fallback) and maps workers 0..capacity-1 to NUMA CPUs. */
static inline bool zc_numa_pool_init_vm(
    ZcNumaPool *pool,
    uint32_t target_threads,
    const ZcCpuTopology *opt_topo
) {
    if (pool == NULL) {
        return false;
    }
    if (pool->topo_ready != 0u || pool->vm_base != NULL ||
        pool->using_static_fallback != 0u || pool->spawned != 0u) {
        zc_numa_pool_destroy(pool);
    }

    zc_numa_pool_init_sync(pool);
    if (opt_topo != NULL) {
        if (opt_topo != &pool->topo) {
            pool->topo = *opt_topo;
        }
    } else {
        zc_numa_discover_topology(&pool->topo);
    }

    if (pool->topo.numa_nodes == 0u) {
        pool->topo.numa_nodes = 1u;
    }
    if (pool->topo.numa_nodes > ZC_NUMA_MAX_NODES) {
        pool->topo.numa_nodes = ZC_NUMA_MAX_NODES;
    }

    uint32_t actual_threads = (target_threads == 0u) ? pool->topo.effective_cpus : target_threads;
    if (actual_threads > ZC_NUMA_MAX_THREADS) {
        actual_threads = ZC_NUMA_MAX_THREADS;
    }
    if (actual_threads == 0u) {
        actual_threads = 1u;
    }

    bool ok = zc_numa_pool_alloc_storage(pool, actual_threads);
    uint32_t cap = pool->capacity;

    if (ok && pool->slots != NULL && pool->deques != NULL) {
        /* Map logical worker indices 0..cap-1 in contiguous NUMA-node blocks */
        uint32_t wid = 0u;
        for (uint32_t n = 0u; n < pool->topo.numa_nodes && wid < cap; ++n) {
            for (uint32_t w = 0u; w < ZC_NUMA_MASK_WORDS && wid < cap; ++w) {
                uint64_t bits = pool->topo.node_cpu_mask[n][w];
                while (bits != UINT64_C(0) && wid < cap) {
                    uint32_t b = zc_numa_ctz64(bits);
                    uint32_t cpu = (w << 6u) + b;
                    zc_numa_u32_store_rlx(&pool->slots[wid].req_epoch, 0u);
                    pool->slots[wid].worker_id = wid;
                    pool->slots[wid].numa_node = n;
                    pool->slots[wid].os_cpu_id = cpu;
                    pool->slots[wid].rng_state =
                        UINT32_C(0xA5A5A5A5) ^ (wid * UINT32_C(0x9E3779B9) + 1u);
                    zc_deque_init(&pool->deques[wid]);
                    ++wid;
                    bits &= (bits - UINT64_C(1));
                }
            }
        }
        while (wid < cap) {
            /* Keep oversubscribed workers contiguous on the last real NUMA node. */
            uint32_t n = (wid == 0u) ? 0u : pool->slots[wid - 1u].numa_node;
            uint32_t cnt = pool->topo.node_cpu_count[n];
            uint32_t cpu = wid;
            if (cnt > 0u) {
                (void)zc_numa_mask_nth_cpu(pool->topo.node_cpu_mask[n], wid % cnt, &cpu);
            }
            zc_numa_u32_store_rlx(&pool->slots[wid].req_epoch, 0u);
            pool->slots[wid].worker_id = wid;
            pool->slots[wid].numa_node = n;
            pool->slots[wid].os_cpu_id = cpu;
            pool->slots[wid].rng_state =
                UINT32_C(0xA5A5A5A5) ^ (wid * UINT32_C(0x9E3779B9) + 1u);
            zc_deque_init(&pool->deques[wid]);
            ++wid;
        }
    }

    if (ok) {
        pool->topo_ready = 1u;
    }
    return ok;
}

static inline void zc_numa_pool_ensure_init(ZcNumaPool *pool) {
    if (pool->topo_ready == 0u) {
        (void)zc_numa_pool_init_vm(pool, 0u, NULL);
    }
}

static inline uint32_t zc_numa_effective_threads(
    const ZcCpuTopology *topo,
    uint64_t span,
    int64_t min_chunk,
    uint32_t max_threads
) {
    uint32_t p = (max_threads == 0u) ? topo->effective_cpus : max_threads;
    if (p > ZC_NUMA_MAX_THREADS) {
        p = ZC_NUMA_MAX_THREADS;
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

static inline uint32_t zc_numa_pool_spawn_up_to(ZcNumaPool *pool, uint32_t need_workers) {
    if (pool == NULL || pool->capacity <= 1u || pool->slots == NULL ||
        pool->threads == NULL || pool->wargs == NULL) {
        return 0u;
    }
    uint32_t max_bg = pool->capacity - 1u;
    if (need_workers > max_bg) {
        need_workers = max_bg;
    }
    if (pool->spawned < need_workers) {
        for (uint32_t k = pool->spawned + 1u; k <= need_workers; ++k) {
            pool->wargs[k].pool      = pool;
            pool->wargs[k].worker_id = k;
            zc_numa_u32_store_rlx(&pool->slots[k].req_epoch, 0u);
#if defined(_WIN32)
            HANDLE h = CreateThread(NULL, 0, zc_numa_win32_worker_main, &pool->wargs[k], 0, NULL);
            if (h != NULL) {
                pool->threads[k] = h;
                pool->spawned = k;
            } else {
                break;
            }
#else
            if (pthread_create(&pool->threads[k], NULL, zc_numa_pthread_worker_main, &pool->wargs[k]) == 0) {
                pool->spawned = k;
            } else {
                break;
            }
#endif
        }
    }
    return pool->spawned;
}

/* Group active workers 0..eff_p-1 by their real contiguous OS NUMA node assignments
 * (preserving slot->numa_node) and configure the 2-level hierarchical barrier.
 * Falls back to uniform slices only if slot->numa_node is not contiguous 0..k. */
static inline uint32_t zc_numa_setup_node_groups(ZcNumaPool *pool, uint32_t eff_p) {
    bool contiguous_real = (eff_p > 0u && pool->slots != NULL && pool->slots[0].numa_node == 0u);
    uint32_t real_nodes = 0u;
    if (contiguous_real) {
        uint32_t cur_node = 0u;
        real_nodes = 1u;
        for (uint32_t w = 1u; w < eff_p; ++w) {
            uint32_t nd = pool->slots[w].numa_node;
            if (nd == cur_node) {
                continue;
            }
            if (nd == cur_node + 1u && nd < ZC_NUMA_MAX_NODES) {
                cur_node = nd;
                real_nodes = nd + 1u;
            } else {
                contiguous_real = false;
                break;
            }
        }
    }

    if (contiguous_real && real_nodes > 0u) {
        uint32_t w = 0u;
        for (uint32_t n = 0u; n < real_nodes; ++n) {
            uint32_t w_lo = w;
            while (w < eff_p && pool->slots[w].numa_node == n) {
                pool->slots[w].active_workers = eff_p;
                pool->slots[w].active_nodes   = real_nodes;
                ++w;
            }
            uint32_t cnt = w - w_lo;
            pool->node_barriers[n].first_worker     = w_lo;
            pool->node_barriers[n].worker_count     = cnt;
            pool->node_barriers[n].expected_in_node = cnt;
            zc_numa_u32_store_rlx(&pool->node_barriers[n].done_in_node, 0u);
        }
        zc_numa_u32_store_rlx(&pool->nodes_finished, 0u);
        return real_nodes;
    }

    uint32_t total_nodes = pool->topo.numa_nodes;
    if (total_nodes == 0u) {
        total_nodes = 1u;
    }
    uint32_t active_nodes = (total_nodes < eff_p) ? total_nodes : eff_p;
    if (active_nodes > ZC_NUMA_MAX_NODES) {
        active_nodes = ZC_NUMA_MAX_NODES;
    }

    for (uint32_t n = 0u; n < active_nodes; ++n) {
        uint32_t w_lo = (uint32_t)(((uint64_t)n * (uint64_t)eff_p) / (uint64_t)active_nodes);
        uint32_t w_hi = (uint32_t)(((uint64_t)(n + 1u) * (uint64_t)eff_p) / (uint64_t)active_nodes);
        uint32_t cnt  = w_hi - w_lo;
        pool->node_barriers[n].first_worker     = w_lo;
        pool->node_barriers[n].worker_count     = cnt;
        pool->node_barriers[n].expected_in_node = cnt;
        zc_numa_u32_store_rlx(&pool->node_barriers[n].done_in_node, 0u);
        for (uint32_t w = w_lo; w < w_hi; ++w) {
            pool->slots[w].numa_node      = n;
            pool->slots[w].active_workers = eff_p;
            pool->slots[w].active_nodes   = active_nodes;
        }
    }
    zc_numa_u32_store_rlx(&pool->nodes_finished, 0u);
    return active_nodes;
}

/* 2-level NUMA partition certified by `ZcvidNumaHierarchy.numa_two_level_partition_covers`:
 *   Level 1: [lo, hi) -> active_nodes NUMA blocks proportional to worker_count
 *   Level 2: node block -> node_barriers[n].worker_count core chunks */
static inline void zc_numa_assign_two_level_chunks(
    ZcNumaPool *pool,
    int64_t lo,
    int64_t hi,
    uint32_t eff_p,
    uint32_t active_nodes,
    ZcNumaRangeFn fn,
    void *ctx,
    uint32_t sched_mode
) {
    uint64_t span = zc_numa_i64_to_u64(hi) - zc_numa_i64_to_u64(lo);
    for (uint32_t n = 0u; n < active_nodes; ++n) {
        uint32_t w_lo = pool->node_barriers[n].first_worker;
        uint32_t cnt  = pool->node_barriers[n].worker_count;
        int64_t node_lo = zc_numa_chunk_bound(lo, span, eff_p, w_lo);
        int64_t node_hi = zc_numa_chunk_bound(lo, span, eff_p, w_lo + cnt);
        uint64_t node_span = zc_numa_i64_to_u64(node_hi) - zc_numa_i64_to_u64(node_lo);
        for (uint32_t j = 0u; j < cnt; ++j) {
            uint32_t wid = w_lo + j;
            pool->slots[wid].fn         = fn;
            pool->slots[wid].ctx        = ctx;
            pool->slots[wid].chunk_lo   = zc_numa_chunk_bound(node_lo, node_span, cnt, j);
            pool->slots[wid].chunk_hi   = zc_numa_chunk_bound(node_lo, node_span, cnt, j + 1u);
            pool->slots[wid].sched_mode = sched_mode;
        }
    }
}

/* Dispatch workers 1..eff_p-1 and execute worker 0 on calling thread with 2-level barrier. */
static inline void zc_numa_pool_dispatch_and_join(
    ZcNumaPool *pool,
    uint32_t eff_p,
    uint32_t active_nodes
) {
    pool->next_epoch += 1u;
    if (pool->next_epoch == 0u) {
        pool->next_epoch = 1u;
    }
    uint32_t epoch = pool->next_epoch;

    for (uint32_t k = 1u; k < eff_p; ++k) {
        zc_numa_u32_store_rel(&pool->slots[k].req_epoch, epoch);
    }

    /* Full Dekker seq_cst fence between req_epoch stores and sleeping load:
     * prevents x86_64 TSO store-load reordering that can cause lost wakeups. */
    zc_numa_fence_sc();

    /* Wake sleeping workers only when needed */
    if (zc_numa_u32_load_sc(&pool->sleeping) != 0u) {
#if defined(_WIN32)
        AcquireSRWLockExclusive(&pool->mtx);
        WakeAllConditionVariable(&pool->cv);
        ReleaseSRWLockExclusive(&pool->mtx);
#else
        (void)pthread_mutex_lock(&pool->mtx);
        (void)pthread_cond_broadcast(&pool->cv);
        (void)pthread_mutex_unlock(&pool->mtx);
#endif
    }

    /* Calling thread executes worker 0 */
    zc_numa_worker_execute_slot(pool, 0u);
    zc_numa_pool_signal_node_done(pool, pool->slots[0].numa_node);

    /* Wait only on O(active_nodes) root counter! */
    while (zc_numa_u32_load_acq(&pool->nodes_finished) < active_nodes) {
        zc_numa_cpu_relax();
    }
}

/* ============================================================================
 * Component 4: Public Parallel Loops (`par(numa)` / `par(steal)` / `par(cpu)`)
 * ============================================================================ */

static inline void zc_numa_par_for_static(
    int64_t lo,
    int64_t hi,
    int64_t min_chunk,
    uint32_t max_threads,
    ZcNumaRangeFn fn,
    void *ctx
) {
    if (fn == NULL || hi <= lo) {
        return;
    }
    ZcNumaPool *pool = &g_zc_numa_pool;
    if (zc_numa_u32_xchg_acq(&pool->busy, 1u) != 0u) {
        /* Nested or concurrent caller: deterministic sequential fallback */
        fn(lo, hi, 0u, 0u, ctx);
        return;
    }

    zc_numa_pool_ensure_init(pool);
    uint64_t span = zc_numa_i64_to_u64(hi) - zc_numa_i64_to_u64(lo);
    uint32_t p = zc_numa_effective_threads(&pool->topo, span, min_chunk, max_threads);
    if (p > pool->capacity) {
        p = pool->capacity;
    }
    if (p <= 1u) {
        zc_numa_u32_store_rel(&pool->busy, 0u);
        fn(lo, hi, 0u, 0u, ctx);
        return;
    }

    uint32_t spawned = zc_numa_pool_spawn_up_to(pool, p - 1u);
    uint32_t eff_p = (spawned + 1u < p) ? (spawned + 1u) : p;
    if (eff_p <= 1u) {
        zc_numa_u32_store_rel(&pool->busy, 0u);
        fn(lo, hi, 0u, 0u, ctx);
        return;
    }

    uint32_t active_nodes = zc_numa_setup_node_groups(pool, eff_p);
    zc_numa_assign_two_level_chunks(
        pool, lo, hi, eff_p, active_nodes, fn, ctx, ZC_NUMA_SCHED_NUMA);

    zc_numa_pool_dispatch_and_join(pool, eff_p, active_nodes);
    zc_numa_u32_store_rel(&pool->busy, 0u);
}

static inline void zc_numa_par_for_steal(
    int64_t lo,
    int64_t hi,
    int64_t grain,
    uint32_t max_threads,
    ZcNumaRangeFn fn,
    void *ctx
) {
    if (fn == NULL || hi <= lo) {
        return;
    }
    ZcNumaPool *pool = &g_zc_numa_pool;
    if (zc_numa_u32_xchg_acq(&pool->busy, 1u) != 0u) {
        fn(lo, hi, 0u, 0u, ctx);
        return;
    }

    zc_numa_pool_ensure_init(pool);
    uint64_t span = zc_numa_i64_to_u64(hi) - zc_numa_i64_to_u64(lo);
    int64_t eff_grain = (grain > 0) ? grain : 1;
    uint32_t p = zc_numa_effective_threads(&pool->topo, span, eff_grain, max_threads);
    if (p > pool->capacity) {
        p = pool->capacity;
    }
    if (p <= 1u) {
        zc_numa_u32_store_rel(&pool->busy, 0u);
        fn(lo, hi, 0u, 0u, ctx);
        return;
    }

    uint32_t spawned = zc_numa_pool_spawn_up_to(pool, p - 1u);
    uint32_t eff_p = (spawned + 1u < p) ? (spawned + 1u) : p;
    if (eff_p <= 1u) {
        zc_numa_u32_store_rel(&pool->busy, 0u);
        fn(lo, hi, 0u, 0u, ctx);
        return;
    }

    uint32_t active_nodes = zc_numa_setup_node_groups(pool, eff_p);

    /* Choose fine-grained micro-tasks (target 16 tasks per worker, capped at ZC_NUMA_DEQUE_CAP) */
    uint64_t eg = (uint64_t)eff_grain;
    uint64_t max_by_grain = (span / eg) + (((span % eg) != UINT64_C(0)) ? UINT64_C(1) : UINT64_C(0));
    uint64_t target_tasks = (uint64_t)eff_p * 16u;
    uint64_t cap_total    = (uint64_t)eff_p * (uint64_t)ZC_NUMA_DEQUE_CAP;
    if (target_tasks > max_by_grain) {
        target_tasks = max_by_grain;
    }
    if (target_tasks > cap_total) {
        target_tasks = cap_total;
    }
    if (target_tasks < (uint64_t)eff_p) {
        target_tasks = (uint64_t)eff_p;
    }
    uint32_t num_tasks = (uint32_t)target_tasks;

    for (uint32_t w = 0u; w < eff_p; ++w) {
        zc_deque_init(&pool->deques[w]);
        pool->slots[w].fn         = fn;
        pool->slots[w].ctx        = ctx;
        pool->slots[w].chunk_lo   = 0;
        pool->slots[w].chunk_hi   = 0;
        pool->slots[w].sched_mode = ZC_NUMA_SCHED_STEAL;
    }

    /* Seed per-worker deques with contiguous blocks of micro-tasks (preserving locality) */
    int64_t seeded = 0;
    for (uint32_t t = 0u; t < num_tasks; ++t) {
        ZcWorkTask wt;
        wt.lo = zc_numa_chunk_bound(lo, span, num_tasks, t);
        wt.hi = zc_numa_chunk_bound(lo, span, num_tasks, t + 1u);
        if (wt.lo >= wt.hi) {
            continue;
        }
        uint32_t owner = (uint32_t)(((uint64_t)t * (uint64_t)eff_p) / (uint64_t)num_tasks);
        if (owner >= eff_p) {
            owner = eff_p - 1u;
        }
        if (zc_deque_push(&pool->deques[owner], wt)) {
            seeded += 1;
        } else {
            /* Graceful inline fallback on overflow: zero malloc, zero lost task */
            fn(wt.lo, wt.hi, 0u, 0u, ctx);
        }
    }
    zc_numa_i64_store_rel(&pool->steal_remaining, seeded);

    if (seeded > 0) {
        zc_numa_pool_dispatch_and_join(pool, eff_p, active_nodes);
    }
    zc_numa_u32_store_rel(&pool->busy, 0u);
}

static inline void zc_numa_par_for(
    int64_t lo,
    int64_t hi,
    int64_t min_chunk,
    uint32_t max_threads,
    uint32_t sched_mode,
    ZcNumaRangeFn fn,
    void *ctx
) {
    if (sched_mode == ZC_NUMA_SCHED_STEAL) {
        zc_numa_par_for_steal(lo, hi, min_chunk, max_threads, fn, ctx);
    } else {
        zc_numa_par_for_static(lo, hi, min_chunk, max_threads, fn, ctx);
    }
}

/* ============================================================================
 * Component 5: Bit-Exact 2-Level Hierarchical NUMA Reduction
 *
 * Certified by `ZcvidNumaHierarchy.numa_hierarchical_reduce_eq_seq`:
 *   Level 1: each worker reduces its canonical chunk into its cacheline-isolated
 *            slot (`pool->slots[wid].red_i64` / `red_u64`) — zero false sharing!
 *   Level 2: combine worker accumulators per NUMA node in exact order 0..C_n-1
 *   Level 3: combine node accumulators in exact order 0..N_nodes-1
 * Identical bit-for-bit across P = 1, 2, 4, 8, ..., 512+ threads!
 * ============================================================================ */

typedef struct ZcNumaRedI64Ctx {
    ZcNumaReduceI64Fn fn;
    void             *user_ctx;
    ZcNumaWorkerSlot *slots;
} ZcNumaRedI64Ctx;

static inline void zc_numa_red_i64_trampoline(
    int64_t chunk_lo,
    int64_t chunk_hi,
    uint32_t worker_id,
    uint32_t numa_node,
    void *ctx
) {
    (void)numa_node;
    ZcNumaRedI64Ctx *rc = (ZcNumaRedI64Ctx *)ctx;
    rc->slots[worker_id].red_i64 = rc->fn(chunk_lo, chunk_hi, worker_id, rc->user_ctx);
}

/* Level 2 (per-NUMA-node) + Level 3 (across nodes) canonical deterministic i64 fold */
static inline int64_t zc_numa_fold_reduce_i64(
    const ZcNumaPool *pool,
    uint32_t active_nodes,
    uint32_t op
) {
    int64_t ident = zc_numa_monoid_ident_i64(op);
    int64_t node_accs[ZC_NUMA_MAX_NODES];
    switch (op) {
    case ZC_NUMA_REDUCE_MUL:
        for (uint32_t n = 0u; n < active_nodes; ++n) {
            uint32_t w_lo = pool->node_barriers[n].first_worker;
            uint32_t cnt  = pool->node_barriers[n].worker_count;
            int64_t nacc  = ident;
            for (uint32_t j = 0u; j < cnt; ++j) {
                nacc = zc_numa_mul_wrap_i64(nacc, pool->slots[w_lo + j].red_i64);
            }
            node_accs[n] = nacc;
        }
        {
            int64_t total = ident;
            for (uint32_t n = 0u; n < active_nodes; ++n) {
                total = zc_numa_mul_wrap_i64(total, node_accs[n]);
            }
            return total;
        }
    case ZC_NUMA_REDUCE_MIN:
        for (uint32_t n = 0u; n < active_nodes; ++n) {
            uint32_t w_lo = pool->node_barriers[n].first_worker;
            uint32_t cnt  = pool->node_barriers[n].worker_count;
            int64_t nacc  = ident;
            for (uint32_t j = 0u; j < cnt; ++j) {
                int64_t v = pool->slots[w_lo + j].red_i64;
                if (v < nacc) {
                    nacc = v;
                }
            }
            node_accs[n] = nacc;
        }
        {
            int64_t total = ident;
            for (uint32_t n = 0u; n < active_nodes; ++n) {
                if (node_accs[n] < total) {
                    total = node_accs[n];
                }
            }
            return total;
        }
    case ZC_NUMA_REDUCE_MAX:
        for (uint32_t n = 0u; n < active_nodes; ++n) {
            uint32_t w_lo = pool->node_barriers[n].first_worker;
            uint32_t cnt  = pool->node_barriers[n].worker_count;
            int64_t nacc  = ident;
            for (uint32_t j = 0u; j < cnt; ++j) {
                int64_t v = pool->slots[w_lo + j].red_i64;
                if (v > nacc) {
                    nacc = v;
                }
            }
            node_accs[n] = nacc;
        }
        {
            int64_t total = ident;
            for (uint32_t n = 0u; n < active_nodes; ++n) {
                if (node_accs[n] > total) {
                    total = node_accs[n];
                }
            }
            return total;
        }
    case ZC_NUMA_REDUCE_XOR:
        for (uint32_t n = 0u; n < active_nodes; ++n) {
            uint32_t w_lo = pool->node_barriers[n].first_worker;
            uint32_t cnt  = pool->node_barriers[n].worker_count;
            int64_t nacc  = ident;
            for (uint32_t j = 0u; j < cnt; ++j) {
                nacc = zc_numa_xor_i64(nacc, pool->slots[w_lo + j].red_i64);
            }
            node_accs[n] = nacc;
        }
        {
            int64_t total = ident;
            for (uint32_t n = 0u; n < active_nodes; ++n) {
                total = zc_numa_xor_i64(total, node_accs[n]);
            }
            return total;
        }
    case ZC_NUMA_REDUCE_ADD:
    default:
        for (uint32_t n = 0u; n < active_nodes; ++n) {
            uint32_t w_lo = pool->node_barriers[n].first_worker;
            uint32_t cnt  = pool->node_barriers[n].worker_count;
            int64_t nacc  = ident;
            for (uint32_t j = 0u; j < cnt; ++j) {
                nacc = zc_numa_add_wrap_i64(nacc, pool->slots[w_lo + j].red_i64);
            }
            node_accs[n] = nacc;
        }
        {
            int64_t total = ident;
            for (uint32_t n = 0u; n < active_nodes; ++n) {
                total = zc_numa_add_wrap_i64(total, node_accs[n]);
            }
            return total;
        }
    }
}

static inline int64_t zc_numa_par_reduce_i64(
    int64_t lo,
    int64_t hi,
    int64_t min_chunk,
    uint32_t max_threads,
    uint32_t op,
    ZcNumaReduceI64Fn fn,
    void *ctx
) {
    int64_t ident = zc_numa_monoid_ident_i64(op);
    if (fn == NULL || hi <= lo) {
        return ident;
    }
    ZcNumaPool *pool = &g_zc_numa_pool;
    if (zc_numa_u32_xchg_acq(&pool->busy, 1u) != 0u) {
        return fn(lo, hi, 0u, ctx);
    }

    zc_numa_pool_ensure_init(pool);
    uint64_t span = zc_numa_i64_to_u64(hi) - zc_numa_i64_to_u64(lo);
    uint32_t p = zc_numa_effective_threads(&pool->topo, span, min_chunk, max_threads);
    if (p > pool->capacity) {
        p = pool->capacity;
    }
    if (p <= 1u) {
        zc_numa_u32_store_rel(&pool->busy, 0u);
        return fn(lo, hi, 0u, ctx);
    }

    uint32_t spawned = zc_numa_pool_spawn_up_to(pool, p - 1u);
    uint32_t eff_p = (spawned + 1u < p) ? (spawned + 1u) : p;
    if (eff_p <= 1u) {
        zc_numa_u32_store_rel(&pool->busy, 0u);
        return fn(lo, hi, 0u, ctx);
    }

    ZcNumaRedI64Ctx rctx;
    rctx.fn       = fn;
    rctx.user_ctx = ctx;
    rctx.slots    = pool->slots;
    for (uint32_t w = 0u; w < eff_p; ++w) {
        pool->slots[w].red_i64 = ident;
    }

    uint32_t active_nodes = zc_numa_setup_node_groups(pool, eff_p);
    zc_numa_assign_two_level_chunks(
        pool, lo, hi, eff_p, active_nodes, zc_numa_red_i64_trampoline, &rctx, ZC_NUMA_SCHED_NUMA);

    zc_numa_pool_dispatch_and_join(pool, eff_p, active_nodes);

    int64_t total = zc_numa_fold_reduce_i64(pool, active_nodes, op);

    zc_numa_u32_store_rel(&pool->busy, 0u);
    return total;
}

typedef struct ZcNumaRedU64Ctx {
    ZcNumaReduceU64Fn fn;
    void             *user_ctx;
    ZcNumaWorkerSlot *slots;
} ZcNumaRedU64Ctx;

static inline void zc_numa_red_u64_trampoline(
    int64_t chunk_lo,
    int64_t chunk_hi,
    uint32_t worker_id,
    uint32_t numa_node,
    void *ctx
) {
    (void)numa_node;
    ZcNumaRedU64Ctx *rc = (ZcNumaRedU64Ctx *)ctx;
    rc->slots[worker_id].red_u64 = rc->fn(chunk_lo, chunk_hi, worker_id, rc->user_ctx);
}

/* Level 2 (per-NUMA-node) + Level 3 (across nodes) canonical deterministic u64 fold */
static inline uint64_t zc_numa_fold_reduce_u64(
    const ZcNumaPool *pool,
    uint32_t active_nodes,
    uint32_t op
) {
    uint64_t ident = zc_numa_monoid_ident_u64(op);
    uint64_t node_accs[ZC_NUMA_MAX_NODES];
    switch (op) {
    case ZC_NUMA_REDUCE_MUL:
        for (uint32_t n = 0u; n < active_nodes; ++n) {
            uint32_t w_lo = pool->node_barriers[n].first_worker;
            uint32_t cnt  = pool->node_barriers[n].worker_count;
            uint64_t nacc = ident;
            for (uint32_t j = 0u; j < cnt; ++j) {
                nacc *= pool->slots[w_lo + j].red_u64;
            }
            node_accs[n] = nacc;
        }
        {
            uint64_t total = ident;
            for (uint32_t n = 0u; n < active_nodes; ++n) {
                total *= node_accs[n];
            }
            return total;
        }
    case ZC_NUMA_REDUCE_MIN:
        for (uint32_t n = 0u; n < active_nodes; ++n) {
            uint32_t w_lo = pool->node_barriers[n].first_worker;
            uint32_t cnt  = pool->node_barriers[n].worker_count;
            uint64_t nacc = ident;
            for (uint32_t j = 0u; j < cnt; ++j) {
                uint64_t v = pool->slots[w_lo + j].red_u64;
                if (v < nacc) {
                    nacc = v;
                }
            }
            node_accs[n] = nacc;
        }
        {
            uint64_t total = ident;
            for (uint32_t n = 0u; n < active_nodes; ++n) {
                if (node_accs[n] < total) {
                    total = node_accs[n];
                }
            }
            return total;
        }
    case ZC_NUMA_REDUCE_MAX:
        for (uint32_t n = 0u; n < active_nodes; ++n) {
            uint32_t w_lo = pool->node_barriers[n].first_worker;
            uint32_t cnt  = pool->node_barriers[n].worker_count;
            uint64_t nacc = ident;
            for (uint32_t j = 0u; j < cnt; ++j) {
                uint64_t v = pool->slots[w_lo + j].red_u64;
                if (v > nacc) {
                    nacc = v;
                }
            }
            node_accs[n] = nacc;
        }
        {
            uint64_t total = ident;
            for (uint32_t n = 0u; n < active_nodes; ++n) {
                if (node_accs[n] > total) {
                    total = node_accs[n];
                }
            }
            return total;
        }
    case ZC_NUMA_REDUCE_XOR:
        for (uint32_t n = 0u; n < active_nodes; ++n) {
            uint32_t w_lo = pool->node_barriers[n].first_worker;
            uint32_t cnt  = pool->node_barriers[n].worker_count;
            uint64_t nacc = ident;
            for (uint32_t j = 0u; j < cnt; ++j) {
                nacc ^= pool->slots[w_lo + j].red_u64;
            }
            node_accs[n] = nacc;
        }
        {
            uint64_t total = ident;
            for (uint32_t n = 0u; n < active_nodes; ++n) {
                total ^= node_accs[n];
            }
            return total;
        }
    case ZC_NUMA_REDUCE_ADD:
    default:
        for (uint32_t n = 0u; n < active_nodes; ++n) {
            uint32_t w_lo = pool->node_barriers[n].first_worker;
            uint32_t cnt  = pool->node_barriers[n].worker_count;
            uint64_t nacc = ident;
            for (uint32_t j = 0u; j < cnt; ++j) {
                nacc += pool->slots[w_lo + j].red_u64;
            }
            node_accs[n] = nacc;
        }
        {
            uint64_t total = ident;
            for (uint32_t n = 0u; n < active_nodes; ++n) {
                total += node_accs[n];
            }
            return total;
        }
    }
}

static inline uint64_t zc_numa_par_reduce_u64(
    int64_t lo,
    int64_t hi,
    int64_t min_chunk,
    uint32_t max_threads,
    uint32_t op,
    ZcNumaReduceU64Fn fn,
    void *ctx
) {
    uint64_t ident = zc_numa_monoid_ident_u64(op);
    if (fn == NULL || hi <= lo) {
        return ident;
    }
    ZcNumaPool *pool = &g_zc_numa_pool;
    if (zc_numa_u32_xchg_acq(&pool->busy, 1u) != 0u) {
        return fn(lo, hi, 0u, ctx);
    }

    zc_numa_pool_ensure_init(pool);
    uint64_t span = zc_numa_i64_to_u64(hi) - zc_numa_i64_to_u64(lo);
    uint32_t p = zc_numa_effective_threads(&pool->topo, span, min_chunk, max_threads);
    if (p > pool->capacity) {
        p = pool->capacity;
    }
    if (p <= 1u) {
        zc_numa_u32_store_rel(&pool->busy, 0u);
        return fn(lo, hi, 0u, ctx);
    }

    uint32_t spawned = zc_numa_pool_spawn_up_to(pool, p - 1u);
    uint32_t eff_p = (spawned + 1u < p) ? (spawned + 1u) : p;
    if (eff_p <= 1u) {
        zc_numa_u32_store_rel(&pool->busy, 0u);
        return fn(lo, hi, 0u, ctx);
    }

    ZcNumaRedU64Ctx rctx;
    rctx.fn       = fn;
    rctx.user_ctx = ctx;
    rctx.slots    = pool->slots;
    for (uint32_t w = 0u; w < eff_p; ++w) {
        pool->slots[w].red_u64 = ident;
    }

    uint32_t active_nodes = zc_numa_setup_node_groups(pool, eff_p);
    zc_numa_assign_two_level_chunks(
        pool, lo, hi, eff_p, active_nodes, zc_numa_red_u64_trampoline, &rctx, ZC_NUMA_SCHED_NUMA);

    zc_numa_pool_dispatch_and_join(pool, eff_p, active_nodes);

    uint64_t total = zc_numa_fold_reduce_u64(pool, active_nodes, op);

    zc_numa_u32_store_rel(&pool->busy, 0u);
    return total;
}

/* ============================================================================
 * Component 6: Parallel NUMA-Aware First-Touch Page Faulting
 *
 * Uses dynamic OS page size (`sysconf(_SC_PAGESIZE)` — 16 KiB on Apple Silicon,
 * 4 KiB on x86-64/ARM64-4k) so each NUMA worker faults physical pages locally!
 * ============================================================================ */

typedef struct ZcNumaFirstTouchCtx {
    uint8_t *base;
    size_t   len_bytes;
    size_t   page_size;
} ZcNumaFirstTouchCtx;

static inline void zc_numa_first_touch_worker(
    int64_t page_lo,
    int64_t page_hi,
    uint32_t worker_id,
    uint32_t numa_node,
    void *ctx
) {
    (void)worker_id;
    (void)numa_node;
    ZcNumaFirstTouchCtx *ft = (ZcNumaFirstTouchCtx *)ctx;
    for (int64_t p = page_lo; p < page_hi; ++p) {
        size_t off = (size_t)p * ft->page_size;
        if (off < ft->len_bytes) {
            ft->base[off] = 0u;
        }
    }
}

static inline void zc_numa_first_touch_par(void *base, size_t len_bytes, uint32_t max_threads) {
    if (base == NULL || len_bytes == 0u) {
        return;
    }
    uint32_t ps = zc_numa_query_page_size();
    size_t num_pages = (len_bytes + (size_t)ps - 1u) / (size_t)ps;
    if (num_pages == 0u) {
        return;
    }
    ZcNumaFirstTouchCtx ft;
    ft.base      = (uint8_t *)base;
    ft.len_bytes = len_bytes;
    ft.page_size = (size_t)ps;
    zc_numa_par_for_static(0, (int64_t)num_pages, 1, max_threads, zc_numa_first_touch_worker, &ft);
}

/* ============================================================================
 * Component 7: Adaptive Spin-Yield-Suspend Backoff & CNA/ShfL Socket-Local Lock
 *
 * Prevents pure-yield collapse under oversubscription (threads > physical cores)
 * and keeps MCS lock handoffs inside the same NUMA socket with bounded
 * anti-starvation flushing (Dice & Kogan EuroSys 2019 CNA pattern).
 * Zero malloc, zero floats, strictly ISO C11 portable across Linux/macOS/Win32.
 * ============================================================================ */

#define ZC_NUMA_BACKOFF_SPIN           0u
#define ZC_NUMA_BACKOFF_YIELD          1u
#define ZC_NUMA_BACKOFF_SUSPEND        2u

#define ZC_NUMA_BACKOFF_DEFAULT_SPIN   64u
#define ZC_NUMA_BACKOFF_DEFAULT_YIELD  80u
#define ZC_NUMA_CNA_DEFAULT_STARVE     64u

static inline void zc_numa_thread_yield_os(void) {
#if defined(_WIN32)
    (void)SwitchToThread();
#else
    (void)sched_yield();
#endif
}

static inline void zc_numa_thread_suspend_us(uint32_t usec) {
#if defined(_WIN32)
    DWORD ms = (usec >= 1000u) ? (DWORD)(usec / 1000u) : 1u;
    Sleep(ms);
#else
    struct timespec req;
    req.tv_sec  = (time_t)(usec / 1000000u);
    req.tv_nsec = (long)((usec % 1000000u) * 1000u);
    (void)nanosleep(&req, NULL);
#endif
}

/*
 * Adaptive 3-tier Spin -> Yield -> Suspend backoff step.
 *   - iter < spin_limit  : exponential CPU pause/yield (1..32 relax instructions)
 *   - iter < yield_limit : OS scheduler yield (sched_yield / SwitchToThread)
 *   - iter >= yield_limit: bounded micro-sleep (50..1000 us) preventing pure-yield
 *                          collapse when active threads > physical cores
 * Returns the executed tier (ZC_NUMA_BACKOFF_SPIN / YIELD / SUSPEND).
 */
static inline uint32_t zc_numa_backoff_step(
    uint32_t *iter,
    uint32_t spin_limit,
    uint32_t yield_limit
) {
    uint32_t cur = (iter != NULL) ? *iter : 0u;
    if (spin_limit == 0u) {
        spin_limit = ZC_NUMA_BACKOFF_DEFAULT_SPIN;
    }
    if (yield_limit < spin_limit) {
        yield_limit = spin_limit;
    }

    if (iter != NULL && *iter < UINT32_MAX) {
        *iter = cur + 1u;
    }

    if (cur < spin_limit) {
        uint32_t shift = (cur < 5u) ? cur : 5u;
        uint32_t reps  = 1u << shift;
        for (uint32_t r = 0u; r < reps; ++r) {
            zc_numa_cpu_relax();
        }
        return ZC_NUMA_BACKOFF_SPIN;
    }
    if (cur < yield_limit) {
        zc_numa_thread_yield_os();
        return ZC_NUMA_BACKOFF_YIELD;
    }
    {
        uint32_t extra = cur - yield_limit;
        uint32_t usec  = 50u + ((extra < 19u) ? (extra * 50u) : 950u);
        zc_numa_thread_suspend_us(usec);
        return ZC_NUMA_BACKOFF_SUSPEND;
    }
}

typedef struct ZcNumaBackoff {
    uint32_t iter;
    uint32_t spin_limit;
    uint32_t yield_limit;
    uint64_t spin_steps;
    uint64_t yield_steps;
    uint64_t suspend_steps;
} ZcNumaBackoff;

static inline void zc_numa_backoff_init(
    ZcNumaBackoff *bo,
    uint32_t spin_limit,
    uint32_t yield_limit
) {
    if (bo == NULL) {
        return;
    }
    bo->iter          = 0u;
    bo->spin_limit    = (spin_limit > 0u) ? spin_limit : ZC_NUMA_BACKOFF_DEFAULT_SPIN;
    bo->yield_limit   = (yield_limit >= bo->spin_limit) ? yield_limit : (bo->spin_limit + 16u);
    bo->spin_steps    = 0u;
    bo->yield_steps   = 0u;
    bo->suspend_steps = 0u;
}

static inline void zc_numa_backoff_reset(ZcNumaBackoff *bo) {
    if (bo != NULL) {
        bo->iter = 0u;
    }
}

static inline uint32_t zc_numa_backoff_wait(ZcNumaBackoff *bo) {
    if (bo == NULL) {
        zc_numa_cpu_relax();
        return ZC_NUMA_BACKOFF_SPIN;
    }
    uint32_t tier = zc_numa_backoff_step(&bo->iter, bo->spin_limit, bo->yield_limit);
    if (tier == ZC_NUMA_BACKOFF_SPIN) {
        bo->spin_steps += 1u;
    } else if (tier == ZC_NUMA_BACKOFF_YIELD) {
        bo->yield_steps += 1u;
    } else {
        bo->suspend_steps += 1u;
    }
    return tier;
}

/*
 * CNA / ShfL Socket-Local MCS Queue-Shuffling Lock (Zero-Malloc, Stack-Allocated Nodes).
 *
 * Each waiter allocates a `ZcNumaCnaNode` on its stack (0 heap). On unlock,
 * the lock holder scans the primary MCS waiter queue for a waiter on the SAME
 * NUMA socket, deferring remote-socket waiters into a secondary queue until
 * either no same-socket waiter exists or `starve_threshold` consecutive local
 * handoffs occur (guaranteeing starvation freedom).
 */
typedef struct ZcNumaCnaNode {
    ZC_NUMA_ALIGNAS(ZC_NUMA_CACHELINE) zc_numa_auptr next;
    zc_numa_au32                                     granted;
    uint32_t                                         socket;
    uint32_t                                         handoff_streak;
    struct ZcNumaCnaNode                            *sec_head;
    struct ZcNumaCnaNode                            *sec_tail;
} ZcNumaCnaNode;

typedef struct ZcNumaCnaLock {
    ZC_NUMA_ALIGNAS(ZC_NUMA_CACHELINE) zc_numa_auptr tail;
    uint32_t                                         starve_threshold;
    uint32_t                                         pad0;
    ZC_NUMA_ALIGNAS(ZC_NUMA_CACHELINE) zc_numa_ai64  local_handoffs;
    zc_numa_ai64                                     remote_handoffs;
    zc_numa_ai64                                     flush_handoffs;
} ZcNumaCnaLock;

static inline void zc_numa_cna_init(ZcNumaCnaLock *lock, uint32_t starve_threshold) {
    if (lock == NULL) {
        return;
    }
    zc_numa_uptr_store_rlx(&lock->tail, (uintptr_t)0u);
    lock->starve_threshold = (starve_threshold > 0u) ? starve_threshold : ZC_NUMA_CNA_DEFAULT_STARVE;
    lock->pad0             = 0u;
    zc_numa_i64_store_rlx(&lock->local_handoffs, 0);
    zc_numa_i64_store_rlx(&lock->remote_handoffs, 0);
    zc_numa_i64_store_rlx(&lock->flush_handoffs, 0);
}

static inline bool zc_numa_cna_trylock(
    ZcNumaCnaLock *lock,
    ZcNumaCnaNode *me,
    uint32_t socket_id
) {
    if (lock == NULL || me == NULL) {
        return false;
    }
    zc_numa_uptr_store_rlx(&me->next, (uintptr_t)0u);
    zc_numa_u32_store_rlx(&me->granted, 0u);
    me->socket         = socket_id;
    me->handoff_streak = 0u;
    me->sec_head       = NULL;
    me->sec_tail       = NULL;

    uintptr_t expected = (uintptr_t)0u;
    if (zc_numa_uptr_cas_acqrel(&lock->tail, &expected, (uintptr_t)me)) {
        zc_numa_u32_store_rlx(&me->granted, 1u);
        return true;
    }
    return false;
}

static inline void zc_numa_cna_lock(
    ZcNumaCnaLock *lock,
    ZcNumaCnaNode *me,
    uint32_t socket_id
) {
    if (lock == NULL || me == NULL) {
        return;
    }
    zc_numa_uptr_store_rlx(&me->next, (uintptr_t)0u);
    zc_numa_u32_store_rlx(&me->granted, 0u);
    me->socket         = socket_id;
    me->handoff_streak = 0u;
    me->sec_head       = NULL;
    me->sec_tail       = NULL;

    uintptr_t prev_raw = zc_numa_uptr_xchg_acqrel(&lock->tail, (uintptr_t)me);
    if (prev_raw == (uintptr_t)0u) {
        zc_numa_u32_store_rlx(&me->granted, 1u);
        return;
    }

    ZcNumaCnaNode *prev = (ZcNumaCnaNode *)prev_raw;
    zc_numa_uptr_store_rel(&prev->next, (uintptr_t)me);

    uint32_t iter = 0u;
    while (zc_numa_u32_load_acq(&me->granted) == 0u) {
        (void)zc_numa_backoff_step(&iter, ZC_NUMA_BACKOFF_DEFAULT_SPIN, ZC_NUMA_BACKOFF_DEFAULT_YIELD);
    }
}

static inline ZcNumaCnaNode *zc_numa_cna_wait_next(ZcNumaCnaNode *node) {
    uint32_t iter = 0u;
    for (;;) {
        uintptr_t nxt = zc_numa_uptr_load_acq(&node->next);
        if (nxt != (uintptr_t)0u) {
            return (ZcNumaCnaNode *)nxt;
        }
        (void)zc_numa_backoff_step(&iter, ZC_NUMA_BACKOFF_DEFAULT_SPIN, ZC_NUMA_BACKOFF_DEFAULT_YIELD);
    }
}

static inline void zc_numa_cna_unlock(ZcNumaCnaLock *lock, ZcNumaCnaNode *me) {
    if (lock == NULL || me == NULL) {
        return;
    }
    ZcNumaCnaNode *sec  = me->sec_head;
    ZcNumaCnaNode *succ = (ZcNumaCnaNode *)zc_numa_uptr_load_acq(&me->next);

    if (succ == NULL) {
        if (sec == NULL) {
            uintptr_t expected = (uintptr_t)me;
            if (zc_numa_uptr_cas_acqrel(&lock->tail, &expected, (uintptr_t)0u)) {
                return;
            }
            succ = zc_numa_cna_wait_next(me);
        } else {
            /* Splice secondary queue back onto lock->tail if nobody arrived after `me`. */
            ZcNumaCnaNode *sec_tail = sec->sec_tail;
            uintptr_t expected = (uintptr_t)me;
            if (zc_numa_uptr_cas_acqrel(&lock->tail, &expected, (uintptr_t)sec_tail)) {
                sec->sec_head       = NULL;
                sec->sec_tail       = NULL;
                sec->handoff_streak = 0u;
                (void)zc_numa_i64_fadd_rlx(&lock->remote_handoffs, 1);
                zc_numa_u32_store_rel(&sec->granted, 1u);
                return;
            }
            succ = zc_numa_cna_wait_next(me);
        }
    }

    /* Anti-starvation flush: after starve_threshold consecutive local handoffs,
     * hand off to the oldest deferred remote waiter in `sec`. */
    if (sec != NULL && me->handoff_streak >= lock->starve_threshold) {
        ZcNumaCnaNode *sec_tail = sec->sec_tail;
        zc_numa_uptr_store_rel(&sec_tail->next, (uintptr_t)succ);
        sec->sec_head       = NULL;
        sec->sec_tail       = NULL;
        sec->handoff_streak = 0u;
        (void)zc_numa_i64_fadd_rlx(&lock->flush_handoffs, 1);
        (void)zc_numa_i64_fadd_rlx(&lock->remote_handoffs, 1);
        zc_numa_u32_store_rel(&sec->granted, 1u);
        return;
    }

    /* Fast path: immediate primary successor is already on our socket. */
    if (succ->socket == me->socket) {
        succ->sec_head       = sec;
        succ->handoff_streak = me->handoff_streak + 1u;
        (void)zc_numa_i64_fadd_rlx(&lock->local_handoffs, 1);
        zc_numa_u32_store_rel(&succ->granted, 1u);
        return;
    }

    /* Socket-local queue shuffling: scan primary chain for a waiter on `me->socket`. */
    ZcNumaCnaNode *cur = succ;
    for (;;) {
        ZcNumaCnaNode *nxt = (ZcNumaCnaNode *)zc_numa_uptr_load_acq(&cur->next);
        if (nxt == NULL) {
            break;
        }
        if (nxt->socket == me->socket) {
            /* Detach remote prefix [succ .. cur] and append to secondary queue. */
            zc_numa_uptr_store_rel(&cur->next, (uintptr_t)0u);
            if (sec == NULL) {
                sec           = succ;
                sec->sec_tail = cur;
            } else {
                zc_numa_uptr_store_rel(&sec->sec_tail->next, (uintptr_t)succ);
                sec->sec_tail = cur;
            }
            nxt->sec_head       = sec;
            nxt->handoff_streak = me->handoff_streak + 1u;
            (void)zc_numa_i64_fadd_rlx(&lock->local_handoffs, 1);
            zc_numa_u32_store_rel(&nxt->granted, 1u);
            return;
        }
        cur = nxt;
    }

    /* No same-socket waiter in primary queue: drain secondary queue first, else wake `succ`. */
    if (sec != NULL) {
        ZcNumaCnaNode *sec_tail = sec->sec_tail;
        zc_numa_uptr_store_rel(&sec_tail->next, (uintptr_t)succ);
        sec->sec_head       = NULL;
        sec->sec_tail       = NULL;
        sec->handoff_streak = 0u;
        (void)zc_numa_i64_fadd_rlx(&lock->remote_handoffs, 1);
        zc_numa_u32_store_rel(&sec->granted, 1u);
        return;
    }

    succ->sec_head       = NULL;
    succ->handoff_streak = 0u;
    (void)zc_numa_i64_fadd_rlx(&lock->remote_handoffs, 1);
    zc_numa_u32_store_rel(&succ->granted, 1u);
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_NUMA_POOL_H */
