/*
 * zclang_rt.h - Certified C11 Runtime Shim for ZcLang
 *
 * Unifies all 7 certified bricks (plus opt-in ZcPackBuffer and ZcVmGraph)
 * behind strict-aliasing-safe (`memcpy` + `_Alignas`), zero-raw-pointer,
 * zero-heap-allocation inline adapters.
 */

/* Outside the include guard on purpose. With a precompiled header gcc does not keep the state
 * of `#pragma GCC diagnostic`, so the second include, from the program itself, sets it again. */
#if defined(__GNUC__) && !defined(__clang__)
/* A hoisted loop runs unchecked only after its interval test. GCC reads that body even when
 * the test is always false, warns about iterations that never run, and `-Werror` rejects a
 * program that would have stopped on its own check. */
#  pragma GCC diagnostic ignored "-Waggressive-loop-optimizations"
/* The same for a vectorized copy of a checked access: GCC 15 for AVX2 machines reports a
 * 32 byte write past an array on a path that the index check has already stopped. */
#  pragma GCC diagnostic ignored "-Wstringop-overflow"
/* And for a subscript: in the unchecked copy of a loop over a fixed array, GCC takes an index
 * range the interval test in front of it excludes, and reports it as out of bounds. */
#  pragma GCC diagnostic ignored "-Warray-bounds"
#endif

#ifndef ZCLANG_RT_H
#define ZCLANG_RT_H

/* GCC wrong-code: `ipa-modref` can lose the store made by a scalar tail after a vector loop (the
 * shape of every `soa` loop), so the element reads back as if never written, silently.
 * Reproduced on 12.4, 13.3 and 14.1; not on 11.4, 12.5, 13.4, 14.2 or 15.2.
 * Set here rather than on zc's command line so that `--emit-c` output is covered too. */
#if defined(__GNUC__) && !defined(__clang__)
#  if (__GNUC__ == 12 && __GNUC_MINOR__ < 5) || (__GNUC__ == 13 && __GNUC_MINOR__ < 4) || \
      (__GNUC__ == 14 && __GNUC_MINOR__ < 2)
#    pragma GCC optimize ("no-ipa-modref")
#  endif
#endif

#if !defined(_WIN32)
#  ifndef _DEFAULT_SOURCE
#    define _DEFAULT_SOURCE
#  endif
#  ifndef _POSIX_C_SOURCE
#    define _POSIX_C_SOURCE 200809L
#  endif
#endif

#include <math.h>
#include <stdalign.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* A 64-bit integer passed after the `...` of a C function. */
#if defined(__LP64__)
#  define ZC_VA_S64(x) ((long)(x))
#  define ZC_VA_U64(x) ((unsigned long)(x))
#else
#  define ZC_VA_S64(x) ((long long)(x))
#  define ZC_VA_U64(x) ((unsigned long long)(x))
#endif

#if !defined(ZC_RT_FORCE_SCALAR_SIMD) && (defined(__ARM_NEON) || defined(__aarch64__) || defined(_M_ARM64))
#  include <arm_neon.h>
#  define ZC_RT_SIMD_NEON 1
#elif !defined(ZC_RT_FORCE_SCALAR_SIMD) && (defined(__x86_64__) || defined(_M_X64) || defined(__SSE2__) || defined(__AVX2__))
   /* <immintrin.h> costs about 0.2 s of C compile time: a baseline x86-64
      build only uses SSE2, so take the full header when a flag asks for more. */
#  if defined(__SSE3__) || defined(__AVX__) || defined(__BMI__) || defined(__BMI2__) || \
      defined(__POPCNT__) || defined(__LZCNT__) || (defined(_MSC_VER) && !defined(__clang__))
#    include <immintrin.h>
#  else
#    include <emmintrin.h>
#  endif
#  define ZC_RT_SIMD_SSE 1
#else
#  define ZC_RT_SIMD_SCALAR 1
#endif

#ifndef ZC_RT_LITTLE_ENDIAN
#  if (defined(__BYTE_ORDER__) && defined(__ORDER_LITTLE_ENDIAN__) && (__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__)) || \
      defined(_WIN32) || defined(__x86_64__) || defined(__i386__) || defined(__aarch64__) || defined(_M_X64) || defined(_M_ARM64)
#    define ZC_RT_LITTLE_ENDIAN 1
#  else
#    define ZC_RT_LITTLE_ENDIAN 0
#  endif
#endif

#if defined(__GNUC__) || defined(__clang__)
#  define ZC_RT_LIKELY(x)   __builtin_expect(!!(x), 1)
#  define ZC_RT_UNLIKELY(x) __builtin_expect(!!(x), 0)
#  ifndef ZC_COLD_NOINLINE
#    define ZC_COLD_NOINLINE __attribute__((cold, noinline))
#  endif
#  ifndef ZC_RT_UNUSED
#    define ZC_RT_UNUSED __attribute__((unused))
#  endif
#elif defined(_MSC_VER)
#  define ZC_RT_LIKELY(x)   (x)
#  define ZC_RT_UNLIKELY(x) (x)
#  ifndef ZC_COLD_NOINLINE
#    define ZC_COLD_NOINLINE __declspec(noinline)
#  endif
#  ifndef ZC_RT_UNUSED
#    define ZC_RT_UNUSED
#  endif
#else
#  define ZC_RT_LIKELY(x)   (x)
#  define ZC_RT_UNLIKELY(x) (x)
#  ifndef ZC_COLD_NOINLINE
#    define ZC_COLD_NOINLINE
#  endif
#  ifndef ZC_RT_UNUSED
#    define ZC_RT_UNUSED
#  endif
#endif

/* Copy one whole struct between a byte buffer and a local. Safe at any
   alignment and under any alias, like memcpy, but gcc splits it into the
   struct's fields, where a memcpy is kept whole and stalls on reload. */
#if defined(__GNUC__) || defined(__clang__)
#  define ZC_RT_LOAD(out, addr) \
    ((out) = ((const struct __attribute__((packed, may_alias)) { __typeof__(out) v; } *)(const void *)(addr))->v)
#  define ZC_RT_STORE(addr, val) \
    (((struct __attribute__((packed, may_alias)) { __typeof__(val) v; } *)(void *)(addr))->v = (val))
#else
#  define ZC_RT_LOAD(out, addr)  memcpy(&(out), (addr), sizeof(out))
#  define ZC_RT_STORE(addr, val) memcpy((addr), &(val), sizeof(val))
#endif

#ifndef ZC_RT_HAVE_STRUCTURED_CONCURRENCY
#  if defined(_MSC_VER) || defined(__STDC_NO_ATOMICS__)
#    define ZC_RT_HAVE_STRUCTURED_CONCURRENCY 0
#  else
#    define ZC_RT_HAVE_STRUCTURED_CONCURRENCY 1
#  endif
#endif

/* Indirect reads asked for a few loop rows ahead (zclang/prefetch.py). A hint only:
 * tables smaller than ZC_PF_MIN_BYTES are taken to be in cache and left alone. */
#ifndef ZC_PF_MIN_BYTES
#  define ZC_PF_MIN_BYTES UINT64_C(4194304)
#endif
#if (defined(__GNUC__) || defined(__clang__)) && !defined(__COMPCERT__)
#  define ZC_PF(p, w) __builtin_prefetch((const void *)(p), (w), 3)
#else
#  define ZC_PF(p, w) ((void)(p))
#endif

#include "zc_region_dps.h"
#include "zc_aara_stack.h"
#define zc_zip_init zc_im_zip_init
#include "zc_inplace_mutation.h"
#undef zc_zip_init
#include "zc_recursion_closures.h"
#include "zc_certified_flat_comp.h"
#define zc_zip_init zc_b6_zip_init
#include "zc_bipolar_zipper_logaara.h"
#undef zc_zip_init
#if ZC_RT_HAVE_STRUCTURED_CONCURRENCY
#include "zc_structured_concurrency.h"
#endif
#include "zc_algebraic_layout.h"
#ifndef ZC_MD_LITTLE_ENDIAN
#  define ZC_MD_LITTLE_ENDIAN ZC_RT_LITTLE_ENDIAN
#endif
#include "zc_magic_div_simd.h"
#include "zc_multi_bipolar.h"

#ifdef ZCLANG_USE_PACKED_COMPACT
#include "zc_packed_compact.h"
#endif

#ifdef ZCLANG_USE_VM_GRAPH
#include "zc_vm_graph.h"
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * 0. Runtime Trap / Bounds-Assertion Helpers
 * ========================================================================= */

/* In what runs ahead of an exact answer (`ahead`, zc_ahead.h) a trap gives the
 * thread up instead of the program: it may be a trap the program never reaches. */
#ifdef ZC_RT_CAN_RETREAT
#include <setjmp.h>
#ifdef _MSC_VER
static __declspec(thread) jmp_buf *zc_rt_retreat_to;
#else
static _Thread_local jmp_buf *zc_rt_retreat_to;
#endif
#define zc_rt_retreat() do { if (zc_rt_retreat_to != NULL) { longjmp(*zc_rt_retreat_to, 1); } } while (0)
#else
#define zc_rt_retreat() ((void)0)
#endif

_Noreturn static ZC_RT_UNUSED ZC_COLD_NOINLINE void zc_rt_trap(const char *msg, uint64_t a, uint64_t b) {
    zc_rt_retreat();
    fprintf(stderr, "zclang runtime trap: %s (%llu, %llu)\n",
            msg ? msg : "error",
            (unsigned long long)a,
            (unsigned long long)b);
    abort();
}

/* A recursion deeper than its thread's stack stops with a message, not a bare
 * crash. The handler runs on its own stack; a fault anywhere else goes on to the
 * handler that was there before. Nothing is done per call. */
#if defined(__linux__) && __STDC_HOSTED__ && !defined(__SANITIZE_ADDRESS__) && !defined(__SANITIZE_THREAD__)
#include <signal.h>
#include <sys/resource.h>
#include <unistd.h>
static __thread uintptr_t zc_rt_stack_top, zc_rt_stack_span;
static __thread unsigned char zc_rt_stack_alt[16384] __attribute__((aligned(16)));
static struct sigaction zc_rt_stack_prev;

static ZC_RT_UNUSED void zc_rt_stack_fault(int sig, siginfo_t *info, void *context) {
    uintptr_t at = (uintptr_t)info->si_addr;
    (void)context;
    if (at < zc_rt_stack_top && zc_rt_stack_top - at <= zc_rt_stack_span) {
        static const char msg[] = "zclang runtime trap: recursion too deep for the stack\n";
        if (write(2, msg, sizeof(msg) - 1u) < 0) {
        }
        abort();
    }
    sigaction(sig, &zc_rt_stack_prev, NULL); /* not ours: it faults again */
}

/* Called first by each thread that runs ZC code. */
static ZC_RT_UNUSED ZC_COLD_NOINLINE void zc_rt_stack_guard_thread(void) {
    struct rlimit limit;
    stack_t alt;
    unsigned char here = 0;
    size_t size = (size_t)8 << 20;
    if (getrlimit(RLIMIT_STACK, &limit) == 0 && limit.rlim_cur != RLIM_INFINITY && limit.rlim_cur < ((rlim_t)1 << 30))
        size = (size_t)limit.rlim_cur;
    memset(&alt, 0, sizeof(alt));
    alt.ss_sp = zc_rt_stack_alt;
    alt.ss_size = sizeof(zc_rt_stack_alt);
    if (sigaltstack(&alt, NULL) != 0)
        return;
    zc_rt_stack_top = (uintptr_t)&here + ((uintptr_t)1 << 16);
    zc_rt_stack_span = size + ((uintptr_t)1 << 20);
}

static ZC_RT_UNUSED ZC_COLD_NOINLINE void zc_rt_stack_guard(void) {
    struct sigaction action;
    zc_rt_stack_guard_thread();
    memset(&action, 0, sizeof(action));
    action.sa_sigaction = zc_rt_stack_fault;
    action.sa_flags = SA_SIGINFO | SA_ONSTACK;
    sigemptyset(&action.sa_mask);
    (void)sigaction(SIGSEGV, &action, &zc_rt_stack_prev);
}
#define ZC_STACK_GUARD_THREAD() zc_rt_stack_guard_thread()
#else
static inline void zc_rt_stack_guard(void) {}
#endif

/* `assert(cond[, "msg"])` failures: source location, then both operands when the
 * condition is a scalar comparison. */
static ZC_RT_UNUSED ZC_COLD_NOINLINE void zc_rt_assert_head(const char *where, const char *msg) {
    fprintf(stderr, "zclang assertion failed at %s%s%s\n", where, msg ? ": " : "", msg ? msg : "");
}

_Noreturn static ZC_RT_UNUSED ZC_COLD_NOINLINE void zc_rt_assert_fail(const char *where, const char *msg) {
    zc_rt_retreat();
    zc_rt_assert_head(where, msg);
    abort();
}

_Noreturn static ZC_RT_UNUSED ZC_COLD_NOINLINE void zc_rt_assert_fail_i64(const char *where, const char *msg,
                                                                        int64_t a, int64_t b) {
    zc_rt_retreat();
    zc_rt_assert_head(where, msg);
    fprintf(stderr, "  left:  %lld\n  right: %lld\n", (long long)a, (long long)b);
    abort();
}

_Noreturn static ZC_RT_UNUSED ZC_COLD_NOINLINE void zc_rt_assert_fail_u64(const char *where, const char *msg,
                                                                        uint64_t a, uint64_t b) {
    zc_rt_retreat();
    zc_rt_assert_head(where, msg);
    fprintf(stderr, "  left:  %llu\n  right: %llu\n", (unsigned long long)a, (unsigned long long)b);
    abort();
}

_Noreturn static ZC_RT_UNUSED ZC_COLD_NOINLINE void zc_rt_assert_fail_f64(const char *where, const char *msg,
                                                                        double a, double b) {
    zc_rt_retreat();
    zc_rt_assert_head(where, msg);
    fprintf(stderr, "  left:  %.17g\n  right: %.17g\n", a, b);
    abort();
}

static inline void zc_rt_assert(bool cond, const char *msg) {
    if (ZC_RT_UNLIKELY(!cond)) {
        zc_rt_trap(msg, 0u, 0u);
    }
}

// Byte-string order for std/string: memcmp on the common prefix, then length.
static inline int32_t zc_rt_bytes_cmp(const uint8_t *a, uint64_t na, const uint8_t *b, uint64_t nb) {
    uint64_t n = na < nb ? na : nb;
    int r = n != 0 ? memcmp(a, b, (size_t)n) : 0;
    // only the sign is meaningful; no branch on it, sorts call this in a loop
    return r != 0 ? (int32_t)r : (int32_t)(na > nb) - (int32_t)(na < nb);
}

static inline void zc_rt_check_idx(uint64_t idx, uint64_t len, const char *msg) {
    if (ZC_RT_UNLIKELY(idx >= len)) {
        zc_rt_trap(msg, idx, len);
    }
}

static inline void zc_rt_check_slice(uint64_t off, uint64_t width, uint64_t len, const char *msg) {
    if (ZC_RT_UNLIKELY(width > len || off > len - width)) {
        zc_rt_trap(msg, off, len);
    }
}

// `width` elements from `start` fit in `len`; one branch, and no sum that could wrap.
static inline void zc_rt_check_span(uint64_t start, uint64_t width, uint64_t len, const char *msg) {
    if (ZC_RT_UNLIKELY((width > len) | (start > len - width))) {
        zc_rt_trap(msg, start, width);
    }
}

static inline void zc_rt_check_subslice(uint64_t start, uint64_t end, uint64_t len, const char *msg) {
    if (ZC_RT_UNLIKELY(start > end || end > len)) {
        zc_rt_trap(msg, start, end);
    }
}

static inline uint32_t zc_rt_idx_u32(uint64_t idx) {
    if (ZC_RT_UNLIKELY(idx > (uint64_t)UINT32_MAX)) {
        zc_rt_trap("vararray index OOB (> UINT32_MAX)", idx, (uint64_t)UINT32_MAX);
    }
    return (uint32_t)idx;
}

static inline void zc_rt_cpu_relax(void) {
#if defined(_MSC_VER) && !defined(__clang__)
    /* MSVC fallback without forcing <windows.h> */
#  if defined(_M_X64) || defined(_M_IX86)
    _mm_pause();
#  endif
#elif defined(__aarch64__) || defined(__arm__)
    __asm__ __volatile__("yield" ::: "memory");
#elif defined(__x86_64__) || defined(__i386__)
    __asm__ __volatile__("pause" ::: "memory");
#endif
}

static inline void zc_rt_yield(void) {
#if !defined(_WIN32) && ZC_RT_HAVE_STRUCTURED_CONCURRENCY
    (void)sched_yield();
#endif
}

static inline void zc_rt_backoff(uint32_t *spins) {
    uint32_t s = (*spins)++;
    if (s < 32u) {
        zc_rt_cpu_relax();
    } else {
        zc_rt_yield();
    }
}

static inline uint64_t zc_rt_align16_u64(uint64_t n) {
    return (n + 15ULL) & ~15ULL;
}

static inline uint64_t zc_rt_align32_u64(uint64_t n) {
    return (n + 31ULL) & ~31ULL;
}

/* =========================================================================
 * 1. LIFO Region Array (`ZcRtLifoArray` over `ZcRegionStack` + `ZcDpsCursor`)
 * ========================================================================= */

typedef struct {
    ZcRegionStack *rs;
    ZcDpsCursor    cur;
    uint32_t       elem_size;
    uint32_t       len;
    uint32_t       cap;
} ZcRtLifoArray;

static inline bool zc_rt_lifo_is_readable(const ZcRtLifoArray *arr) {
    if (!arr || !arr->rs || arr->elem_size == 0u) return false;
    if (arr->cur.active) {
        return zc_dps_validate_cursor(arr->rs, &arr->cur) == ZC_RD_OK;
    }
    ZcPackedSlice s = {0};
    s.region    = arr->cur.region;
    s.gen       = arr->cur.gen;
    s.start_off = arr->cur.start_off;
    s.len_bytes = arr->cur.cur_off - arr->cur.start_off;
    return zc_dps_validate_slice(arr->rs, s) == ZC_RD_OK;
}

static inline void zc_rt_lifo_init(
    ZcRtLifoArray *arr,
    ZcRegionStack *rs,
    uint32_t region_id,
    uint32_t cap,
    uint32_t elem_size
) {
    if (!arr || !rs || elem_size == 0u) {
        zc_rt_trap("lifo_init invalid arg", (uint64_t)cap, (uint64_t)elem_size);
    }
    uint64_t raw_bytes = (uint64_t)cap * (uint64_t)elem_size;
    if (raw_bytes > (uint64_t)UINT32_MAX - 31ULL) {
        zc_rt_trap("lifo_init byte overflow", (uint64_t)cap, (uint64_t)elem_size);
    }
    uint64_t req_bytes = zc_rt_align32_u64(raw_bytes);
    memset(arr, 0, sizeof(*arr));
    ZcRdStatus st = zc_rstack_alloc_cursor(rs, region_id, (uint32_t)req_bytes, &arr->cur);
    if (st != ZC_RD_OK) {
        zc_rt_trap("lifo_init alloc_cursor failed", (uint64_t)(int64_t)st, req_bytes);
    }
    arr->rs        = rs;
    arr->elem_size = elem_size;
    arr->len       = 0u;
    arr->cap       = cap;
}

static inline void zc_rt_lifo_push(ZcRtLifoArray *arr, const void *elem) {
    if (!arr || !arr->rs || !elem) {
        zc_rt_trap("lifo_push invalid arg", 0u, 0u);
    }
    ZcRdStatus st = zc_dps_validate_cursor(arr->rs, &arr->cur);
    if (st != ZC_RD_OK) {
        zc_rt_trap("lifo_push inactive/stale cursor", (uint64_t)(int64_t)st, 0u);
    }
    if (arr->len >= arr->cap) {
        zc_rt_trap("lifo_push capacity overflow", (uint64_t)arr->len, (uint64_t)arr->cap);
    }
    size_t base = (size_t)arr->rs->frames[arr->cur.region].base_off +
                  (size_t)arr->cur.start_off;
    size_t off  = base + (size_t)arr->len * (size_t)arr->elem_size;
    memcpy(arr->rs->buf + off, elem, (size_t)arr->elem_size);
    arr->len++;
    arr->cur.cur_off = arr->cur.start_off + arr->len * arr->elem_size;
}

static inline void zc_rt_lifo_pop(ZcRtLifoArray *arr, void *out_elem) {
    if (!arr || !arr->rs) {
        zc_rt_trap("lifo_pop invalid arg", 0u, 0u);
    }
    ZcRdStatus st = zc_dps_validate_cursor(arr->rs, &arr->cur);
    if (st != ZC_RD_OK) {
        zc_rt_trap("lifo_pop inactive/stale cursor", (uint64_t)(int64_t)st, 0u);
    }
    if (arr->len == 0u) {
        zc_rt_trap("lifo_pop empty array", 0u, 0u);
    }
    arr->len--;
    if (out_elem != NULL) {
        size_t base = (size_t)arr->rs->frames[arr->cur.region].base_off +
                      (size_t)arr->cur.start_off;
        size_t off  = base + (size_t)arr->len * (size_t)arr->elem_size;
        memcpy(out_elem, arr->rs->buf + off, (size_t)arr->elem_size);
    }
    arr->cur.cur_off = arr->cur.start_off + arr->len * arr->elem_size;
}

static inline void zc_rt_lifo_get(const ZcRtLifoArray *arr, uint32_t idx, void *out_elem) {
    if (!zc_rt_lifo_is_readable(arr) || !out_elem) {
        zc_rt_trap("lifo_get invalid/stale array", (uint64_t)idx, 0u);
    }
    if (idx >= arr->len) {
        zc_rt_trap("lifo_get index OOB", (uint64_t)idx, (uint64_t)arr->len);
    }
    size_t base = (size_t)arr->rs->frames[arr->cur.region].base_off +
                  (size_t)arr->cur.start_off;
    size_t off  = base + (size_t)idx * (size_t)arr->elem_size;
    memcpy(out_elem, arr->rs->buf + off, (size_t)arr->elem_size);
}

static inline void zc_rt_lifo_set(ZcRtLifoArray *arr, uint32_t idx, const void *elem) {
    if (!arr || !arr->rs || !elem) {
        zc_rt_trap("lifo_set invalid arg", (uint64_t)idx, 0u);
    }
    ZcRdStatus st = zc_dps_validate_cursor(arr->rs, &arr->cur);
    if (st != ZC_RD_OK) {
        zc_rt_trap("lifo_set inactive/stale cursor", (uint64_t)(int64_t)st, (uint64_t)idx);
    }
    if (idx >= arr->len) {
        zc_rt_trap("lifo_set index OOB", (uint64_t)idx, (uint64_t)arr->len);
    }
    size_t base = (size_t)arr->rs->frames[arr->cur.region].base_off +
                  (size_t)arr->cur.start_off;
    size_t off  = base + (size_t)idx * (size_t)arr->elem_size;
    memcpy(arr->rs->buf + off, elem, (size_t)arr->elem_size);
}

static inline uint32_t zc_rt_lifo_len(const ZcRtLifoArray *arr) {
    return arr ? arr->len : 0u;
}

static inline uint32_t zc_rt_lifo_cap(const ZcRtLifoArray *arr) {
    return arr ? arr->cap : 0u;
}

static inline void zc_rt_lifo_seal(ZcRtLifoArray *arr, ZcPackedSlice *out_slice) {
    if (!arr || !arr->rs) {
        zc_rt_trap("lifo_seal invalid arg", 0u, 0u);
    }
    ZcPackedSlice tmp = {0};
    ZcPackedSlice *dst = out_slice ? out_slice : &tmp;
    ZcRdStatus st = zc_dps_seal(arr->rs, &arr->cur, dst);
    if (st != ZC_RD_OK) {
        zc_rt_trap("lifo_seal failed", (uint64_t)(int64_t)st, 0u);
    }
}

static inline void *zc_rt_lifo_raw_ptr(ZcRtLifoArray *arr) {
    if (!zc_rt_lifo_is_readable(arr)) {
        zc_rt_trap("lifo_raw_ptr invalid/stale array", 0u, 0u);
    }
    size_t base = (size_t)arr->rs->frames[arr->cur.region].base_off +
                  (size_t)arr->cur.start_off;
    return (void *)(arr->rs->buf + base);
}

/* =========================================================================
 * 2. Bipolar Stack Array (`ZcRtBipolarArray` over `ZcBipolarStack`)
 * ========================================================================= */

typedef struct {
    ZcBipolarStack *bs;
    ZcBipHandle     h;
    uint32_t        elem_size;
    uint32_t        len;
    uint32_t        cap;
    bool            live;
} ZcRtBipolarArray;

static inline bool zc_rt_bip_is_live(const ZcRtBipolarArray *arr) {
    if (!arr || !arr->live || !arr->bs || arr->h.off < 0 || arr->elem_size == 0u) {
        return false;
    }
    if ((uint64_t)arr->cap * (uint64_t)arr->elem_size > (uint64_t)arr->h.size) {
        return false;
    }
    uint32_t uoff = (uint32_t)arr->h.off;
    if (arr->h.side == ZC_BIP_LEFT) {
        return arr->h.size <= arr->bs->top_l && uoff <= arr->bs->top_l - arr->h.size;
    }
    if (arr->h.side == ZC_BIP_RIGHT) {
        return uoff >= arr->bs->top_r && uoff <= arr->bs->cap &&
               arr->h.size <= arr->bs->cap - uoff;
    }
    return false;
}

static inline void zc_rt_bip_init_left(
    ZcRtBipolarArray *arr,
    ZcBipolarStack *bs,
    uint32_t id,
    uint32_t cap,
    uint32_t elem_size,
    uint32_t birth,
    uint32_t death
) {
    if (!arr || !bs || elem_size == 0u) {
        zc_rt_trap("bip_init_left invalid arg", (uint64_t)cap, (uint64_t)elem_size);
    }
    uint64_t raw_bytes = (uint64_t)cap * (uint64_t)elem_size;
    if (raw_bytes > (uint64_t)INT32_MAX - 31ULL) {
        zc_rt_trap("bip_init_left byte overflow", (uint64_t)cap, (uint64_t)elem_size);
    }
    uint64_t req_bytes = zc_rt_align32_u64(raw_bytes);
    memset(arr, 0, sizeof(*arr));
    ZcB6Status st = zc_bip_push_left(bs, id, (uint32_t)req_bytes, birth, death, NULL, &arr->h);
    if (st != ZC_B6_OK) {
        zc_rt_trap("bip_init_left push_left failed", (uint64_t)st, req_bytes);
    }
    arr->bs        = bs;
    arr->elem_size = elem_size;
    arr->len       = 0u;
    arr->cap       = cap;
    arr->live      = true;
}

static inline void zc_rt_bip_init_right(
    ZcRtBipolarArray *arr,
    ZcBipolarStack *bs,
    uint32_t id,
    uint32_t cap,
    uint32_t elem_size,
    uint32_t birth,
    uint32_t death
) {
    if (!arr || !bs || elem_size == 0u) {
        zc_rt_trap("bip_init_right invalid arg", (uint64_t)cap, (uint64_t)elem_size);
    }
    uint64_t raw_bytes = (uint64_t)cap * (uint64_t)elem_size;
    if (raw_bytes > (uint64_t)INT32_MAX - 31ULL) {
        zc_rt_trap("bip_init_right byte overflow", (uint64_t)cap, (uint64_t)elem_size);
    }
    uint64_t req_bytes = zc_rt_align32_u64(raw_bytes);
    memset(arr, 0, sizeof(*arr));
    ZcB6Status st = zc_bip_push_right(bs, id, (uint32_t)req_bytes, birth, death, NULL, &arr->h);
    if (st != ZC_B6_OK) {
        zc_rt_trap("bip_init_right push_right failed", (uint64_t)st, req_bytes);
    }
    arr->bs        = bs;
    arr->elem_size = elem_size;
    arr->len       = 0u;
    arr->cap       = cap;
    arr->live      = true;
}

static inline void zc_rt_bip_push(ZcRtBipolarArray *arr, const void *elem) {
    if (!zc_rt_bip_is_live(arr) || !elem) {
        zc_rt_trap("bip_push invalid/stale array", 0u, 0u);
    }
    if (arr->len >= arr->cap) {
        zc_rt_trap("bip_push capacity overflow", (uint64_t)arr->len, (uint64_t)arr->cap);
    }
    size_t off = (size_t)(uint32_t)arr->h.off + (size_t)arr->len * (size_t)arr->elem_size;
    memcpy(arr->bs->buf + off, elem, (size_t)arr->elem_size);
    arr->len++;
}

static inline void zc_rt_bip_pop(ZcRtBipolarArray *arr, void *out_elem) {
    if (!zc_rt_bip_is_live(arr)) {
        zc_rt_trap("bip_pop invalid/stale array", 0u, 0u);
    }
    if (arr->len == 0u) {
        zc_rt_trap("bip_pop empty array", 0u, 0u);
    }
    arr->len--;
    if (out_elem != NULL) {
        size_t off = (size_t)(uint32_t)arr->h.off + (size_t)arr->len * (size_t)arr->elem_size;
        memcpy(out_elem, arr->bs->buf + off, (size_t)arr->elem_size);
    }
}

static inline void zc_rt_bip_get(const ZcRtBipolarArray *arr, uint32_t idx, void *out_elem) {
    if (!zc_rt_bip_is_live(arr) || !out_elem) {
        zc_rt_trap("bip_get invalid/stale array", (uint64_t)idx, 0u);
    }
    if (idx >= arr->len) {
        zc_rt_trap("bip_get index OOB", (uint64_t)idx, (uint64_t)arr->len);
    }
    size_t off = (size_t)(uint32_t)arr->h.off + (size_t)idx * (size_t)arr->elem_size;
    memcpy(out_elem, arr->bs->buf + off, (size_t)arr->elem_size);
}

static inline void zc_rt_bip_set(ZcRtBipolarArray *arr, uint32_t idx, const void *elem) {
    if (!zc_rt_bip_is_live(arr) || !elem) {
        zc_rt_trap("bip_set invalid/stale array", (uint64_t)idx, 0u);
    }
    if (idx >= arr->len) {
        zc_rt_trap("bip_set index OOB", (uint64_t)idx, (uint64_t)arr->len);
    }
    size_t off = (size_t)(uint32_t)arr->h.off + (size_t)idx * (size_t)arr->elem_size;
    memcpy(arr->bs->buf + off, elem, (size_t)arr->elem_size);
}

static inline uint32_t zc_rt_bip_len(const ZcRtBipolarArray *arr) {
    return arr ? arr->len : 0u;
}

static inline uint32_t zc_rt_bip_cap(const ZcRtBipolarArray *arr) {
    return arr ? arr->cap : 0u;
}

static inline void zc_rt_bip_free_side(ZcRtBipolarArray *arr) {
    if (!zc_rt_bip_is_live(arr)) {
        zc_rt_trap("bip_free_side invalid/stale array", 0u, 0u);
    }
    uint32_t popped_id = 0u;
    ZcB6Status st = (arr->h.side == ZC_BIP_LEFT)
        ? zc_bip_pop_left(arr->bs, &popped_id)
        : zc_bip_pop_right(arr->bs, &popped_id);
    if (st != ZC_B6_OK || popped_id != arr->h.id) {
        zc_rt_trap("bip_free_side LIFO mismatch", (uint64_t)popped_id, (uint64_t)arr->h.id);
    }
    arr->live = false;
}

static inline void *zc_rt_bip_raw_ptr(ZcRtBipolarArray *arr) {
    if (!zc_rt_bip_is_live(arr)) {
        zc_rt_trap("bip_raw_ptr invalid/stale array", 0u, 0u);
    }
    return (void *)(arr->bs->buf + (size_t)(uint32_t)arr->h.off);
}

/* =========================================================================
 * 2B. Multi-Bipolar Lane Array (`ZcRtMbLaneArray` over `ZcMultiBipolarArena`)
 *     Brique 10: Zero-relocation k-colorable dynamic arrays (K_3 .. K_16)
 *     - Zero malloc, 32-byte aligned lanes, ascending element order inside
 *       each array's reserved lane block, LIFO nesting per (lane, side).
 *     - 100% stable Slice<T>/MutSlice<T> pointers across push on ALL arrays.
 * ========================================================================= */

typedef struct {
    ZcMultiBipolarArena *arena;
    uint32_t             lane_idx;
    ZcMbSide             side;
    size_t               base_off;
    size_t               alloc_bytes;
    uint32_t             elem_size;
    uint32_t             len;
    uint32_t             cap;
    bool                 live;
} ZcRtMbLaneArray;

static inline bool zc_rt_mb_is_live(const ZcRtMbLaneArray *arr) {
    if (!arr || !arr->live || !arr->arena || arr->elem_size == 0u) {
        return false;
    }
    if (arr->lane_idx >= arr->arena->num_lanes) {
        return false;
    }
    const ZcMbLane *lane = &arr->arena->lanes[arr->lane_idx];
    if (!lane->buf || arr->base_off > lane->cap || arr->alloc_bytes > lane->cap - arr->base_off) {
        return false;
    }
    if ((uint64_t)arr->cap * (uint64_t)arr->elem_size > (uint64_t)arr->alloc_bytes) {
        return false;
    }
    return true;
}

static inline void zc_rt_mb_init(
    ZcRtMbLaneArray *arr,
    ZcMultiBipolarArena *arena,
    uint32_t lane_idx,
    ZcMbSide side,
    uint32_t cap,
    uint32_t elem_size
) {
    if (!arr || !arena || elem_size == 0u) {
        zc_rt_trap("mb_init invalid arg", (uint64_t)cap, (uint64_t)elem_size);
    }
    if (lane_idx >= arena->num_lanes) {
        zc_rt_trap("mb_init invalid lane_idx", (uint64_t)lane_idx, (uint64_t)arena->num_lanes);
    }
    if (side != ZC_MB_LEFT && side != ZC_MB_RIGHT) {
        zc_rt_trap("mb_init invalid side", (uint64_t)side, 0u);
    }
    uint64_t raw_bytes = (uint64_t)cap * (uint64_t)elem_size;
    if (raw_bytes > (uint64_t)UINT32_MAX - 31ULL) {
        zc_rt_trap("mb_init byte overflow", (uint64_t)cap, (uint64_t)elem_size);
    }
    size_t req_bytes = (size_t)zc_rt_align32_u64(raw_bytes);
    if (req_bytes == 0u) {
        req_bytes = ZC_MB_ALIGN;
    }
    ZcMbLane *lane = &arena->lanes[lane_idx];
    size_t live = lane->left_bytes + lane->right_bytes;
    if (req_bytes > lane->cap - live) {
        zc_rt_trap("mb_init lane OOM", (uint64_t)req_bytes, (uint64_t)(lane->cap - live));
    }

    memset(arr, 0, sizeof(*arr));
    size_t base_off = 0u;
    if (side == ZC_MB_LEFT) {
        base_off = lane->left_bytes;
        lane->left_bytes += req_bytes;
        lane->left_used = (uint8_t)(lane->left_used + 1u);
    } else {
        lane->right_bytes += req_bytes;
        base_off = lane->cap - lane->right_bytes;
        lane->right_used = (uint8_t)(lane->right_used + 1u);
    }
    size_t new_live = lane->left_bytes + lane->right_bytes;
    if (new_live > lane->peak_bytes) {
        lane->peak_bytes = new_live;
    }

    arr->arena       = arena;
    arr->lane_idx    = lane_idx;
    arr->side        = side;
    arr->base_off    = base_off;
    arr->alloc_bytes = req_bytes;
    arr->elem_size   = elem_size;
    arr->len         = 0u;
    arr->cap         = cap;
    arr->live        = true;
}

static inline void zc_rt_mb_push(ZcRtMbLaneArray *arr, const void *elem) {
    if (!zc_rt_mb_is_live(arr) || !elem) {
        zc_rt_trap("mb_push invalid/stale array", 0u, 0u);
    }
    if (arr->len >= arr->cap) {
        zc_rt_trap("mb_push capacity overflow", (uint64_t)arr->len, (uint64_t)arr->cap);
    }
    ZcMbLane *lane = &arr->arena->lanes[arr->lane_idx];
    size_t off = arr->base_off + (size_t)arr->len * (size_t)arr->elem_size;
    memcpy(lane->buf + off, elem, (size_t)arr->elem_size);
    arr->len++;
}

static inline void zc_rt_mb_pop(ZcRtMbLaneArray *arr, void *out_elem) {
    if (!zc_rt_mb_is_live(arr)) {
        zc_rt_trap("mb_pop invalid/stale array", 0u, 0u);
    }
    if (arr->len == 0u) {
        zc_rt_trap("mb_pop empty array", 0u, 0u);
    }
    arr->len--;
    if (out_elem != NULL) {
        const ZcMbLane *lane = &arr->arena->lanes[arr->lane_idx];
        size_t off = arr->base_off + (size_t)arr->len * (size_t)arr->elem_size;
        memcpy(out_elem, lane->buf + off, (size_t)arr->elem_size);
    }
}

static inline void zc_rt_mb_get(const ZcRtMbLaneArray *arr, uint32_t idx, void *out_elem) {
    if (!zc_rt_mb_is_live(arr) || !out_elem) {
        zc_rt_trap("mb_get invalid/stale array", (uint64_t)idx, 0u);
    }
    if (idx >= arr->len) {
        zc_rt_trap("mb_get index OOB", (uint64_t)idx, (uint64_t)arr->len);
    }
    const ZcMbLane *lane = &arr->arena->lanes[arr->lane_idx];
    size_t off = arr->base_off + (size_t)idx * (size_t)arr->elem_size;
    memcpy(out_elem, lane->buf + off, (size_t)arr->elem_size);
}

static inline void zc_rt_mb_set(ZcRtMbLaneArray *arr, uint32_t idx, const void *elem) {
    if (!zc_rt_mb_is_live(arr) || !elem) {
        zc_rt_trap("mb_set invalid/stale array", (uint64_t)idx, 0u);
    }
    if (idx >= arr->len) {
        zc_rt_trap("mb_set index OOB", (uint64_t)idx, (uint64_t)arr->len);
    }
    ZcMbLane *lane = &arr->arena->lanes[arr->lane_idx];
    size_t off = arr->base_off + (size_t)idx * (size_t)arr->elem_size;
    memcpy(lane->buf + off, elem, (size_t)arr->elem_size);
}

static inline uint32_t zc_rt_mb_len(const ZcRtMbLaneArray *arr) {
    return arr ? arr->len : 0u;
}

static inline uint32_t zc_rt_mb_cap(const ZcRtMbLaneArray *arr) {
    return arr ? arr->cap : 0u;
}

static inline void zc_rt_mb_free(ZcRtMbLaneArray *arr) {
    if (!zc_rt_mb_is_live(arr)) {
        zc_rt_trap("mb_free invalid/stale array", 0u, 0u);
    }
    ZcMbLane *lane = &arr->arena->lanes[arr->lane_idx];
    if (arr->side == ZC_MB_LEFT) {
        if (arr->base_off + arr->alloc_bytes == lane->left_bytes) {
            lane->left_bytes -= arr->alloc_bytes;
        }
        if (lane->left_used > 0u) {
            lane->left_used = (uint8_t)(lane->left_used - 1u);
            if (lane->left_used == 0u) {
                lane->left_bytes = 0u;
            }
        }
    } else {
        if (arr->base_off == lane->cap - lane->right_bytes) {
            lane->right_bytes -= arr->alloc_bytes;
        }
        if (lane->right_used > 0u) {
            lane->right_used = (uint8_t)(lane->right_used - 1u);
            if (lane->right_used == 0u) {
                lane->right_bytes = 0u;
            }
        }
    }
    arr->live = false;
}

static inline void *zc_rt_mb_raw_ptr(ZcRtMbLaneArray *arr) {
    if (!zc_rt_mb_is_live(arr)) {
        zc_rt_trap("mb_raw_ptr invalid/stale array", 0u, 0u);
    }
    return (void *)(arr->arena->lanes[arr->lane_idx].buf + arr->base_off);
}

/* =========================================================================
 * 3. Ring Buffer Array (`ZcRtRingArray` over `ZcRingBuf`)
 * ========================================================================= */

typedef struct {
    ZcRingBuf rb;
} ZcRtRingArray;

static inline void zc_rt_ring_init(
    ZcRtRingArray *arr,
    uint8_t *buf,
    uint32_t cap,
    uint32_t elem_size
) {
    if (!arr) {
        zc_rt_trap("ring_init null arr", (uint64_t)cap, (uint64_t)elem_size);
    }
    memset(arr, 0, sizeof(*arr));
    ZcB6Status st = zc_ring_init(&arr->rb, buf, cap, elem_size);
    if (st != ZC_B6_OK) {
        zc_rt_trap("ring_init failed", (uint64_t)st, (uint64_t)cap);
    }
}

static inline void zc_rt_ring_push_back(ZcRtRingArray *arr, const void *elem) {
    if (!arr) {
        zc_rt_trap("ring_push_back null arr", 0u, 0u);
    }
    ZcB6Status st = zc_ring_push_back(&arr->rb, elem);
    if (st != ZC_B6_OK) {
        zc_rt_trap("ring_push_back failed", (uint64_t)st, (uint64_t)arr->rb.cap);
    }
}

static inline void zc_rt_ring_pop_front(ZcRtRingArray *arr, void *out_elem) {
    if (!arr) {
        zc_rt_trap("ring_pop_front null arr", 0u, 0u);
    }
    ZcB6Status st = zc_ring_pop_front(&arr->rb, out_elem);
    if (st != ZC_B6_OK) {
        zc_rt_trap("ring_pop_front failed", (uint64_t)st, 0u);
    }
}

static inline void zc_rt_ring_pop_back(ZcRtRingArray *arr, void *out_elem) {
    if (!arr || !arr->rb.buf || arr->rb.len == 0u) {
        zc_rt_trap("ring_pop_back empty/invalid", 0u, 0u);
    }
    arr->rb.len -= 1u;
    if (out_elem != NULL) {
        uint32_t slot = zc_ring_slot_add(arr->rb.head, arr->rb.len, arr->rb.cap);
        memcpy(out_elem,
               arr->rb.buf + (size_t)slot * (size_t)arr->rb.elem_size,
               (size_t)arr->rb.elem_size);
    }
}

static inline void zc_rt_ring_peek_at(const ZcRtRingArray *arr, uint32_t idx, void *out_elem) {
    if (!arr) {
        zc_rt_trap("ring_peek_at null arr", (uint64_t)idx, 0u);
    }
    ZcB6Status st = zc_ring_peek_at(&arr->rb, idx, out_elem);
    if (st != ZC_B6_OK) {
        zc_rt_trap("ring_peek_at OOB", (uint64_t)idx, (uint64_t)arr->rb.len);
    }
}

static inline void zc_rt_ring_set_at(ZcRtRingArray *arr, uint32_t idx, const void *elem) {
    if (!arr || !arr->rb.buf || !elem) {
        zc_rt_trap("ring_set_at invalid arg", (uint64_t)idx, 0u);
    }
    if (idx >= arr->rb.len) {
        zc_rt_trap("ring_set_at index OOB", (uint64_t)idx, (uint64_t)arr->rb.len);
    }
    uint32_t slot = zc_ring_slot_add(arr->rb.head, idx, arr->rb.cap);
    memcpy(arr->rb.buf + (size_t)slot * (size_t)arr->rb.elem_size,
           elem,
           (size_t)arr->rb.elem_size);
}

static inline uint32_t zc_rt_ring_len(const ZcRtRingArray *arr) {
    return arr ? arr->rb.len : 0u;
}

static inline uint32_t zc_rt_ring_cap(const ZcRtRingArray *arr) {
    return arr ? arr->rb.cap : 0u;
}

/* =========================================================================
 * 4. PackedCompact Array (`ZcRtPackArray` over `ZcPackBuffer`)
 * ========================================================================= */

#ifdef ZCLANG_USE_PACKED_COMPACT

typedef struct {
    ZcPackBuffer *pb;
    ZcPackHandle  h;
    uint32_t      elem_size;
    uint32_t      len;
    uint32_t      cap;
} ZcRtPackArray;

static inline uint32_t zc_rt_pack_elem_off(const ZcRtPackArray *arr, uint32_t idx) {
    const ZcPackSlot *sl = &arr->pb->slots[arr->h.slot];
    uint32_t p_off = zc_pack_payload_off((uint32_t)sl->byte_off, sl->out_degree);
    return p_off + idx * arr->elem_size;
}

static inline void zc_rt_pack_init(
    ZcRtPackArray *arr,
    ZcPackBuffer *pb,
    uint16_t type_tag,
    uint32_t cap,
    uint32_t elem_size
) {
    if (!arr || !pb || elem_size == 0u) {
        zc_rt_trap("pack_init invalid arg", (uint64_t)cap, (uint64_t)elem_size);
    }
    uint64_t req_bytes = (uint64_t)cap * (uint64_t)elem_size;
    if (req_bytes > (uint64_t)UINT32_MAX) {
        zc_rt_trap("pack_init byte overflow", (uint64_t)cap, (uint64_t)elem_size);
    }
    memset(arr, 0, sizeof(*arr));
    arr->h = zc_pack_insert(pb, type_tag, NULL, (uint32_t)req_bytes, NULL, NULL, 0u);
    if (zc_pack_handle_is_null(arr->h)) {
        zc_rt_trap("pack_init insert failed", req_bytes, (uint64_t)type_tag);
    }
    arr->pb        = pb;
    arr->elem_size = elem_size;
    arr->len       = 0u;
    arr->cap       = cap;
}

static inline void zc_rt_pack_resize(ZcRtPackArray *arr, uint32_t new_cap) {
    if (!arr || !zc_pack_is_alive(arr->pb, arr->h)) {
        zc_rt_trap("pack_resize invalid/dead handle", (uint64_t)new_cap, 0u);
    }
    uint64_t req_bytes = (uint64_t)new_cap * (uint64_t)arr->elem_size;
    if (req_bytes > (uint64_t)UINT32_MAX) {
        zc_rt_trap("pack_resize byte overflow", (uint64_t)new_cap, (uint64_t)arr->elem_size);
    }
    if (!zc_pack_resize(arr->pb, arr->h, NULL, (uint32_t)req_bytes)) {
        zc_rt_trap("pack_resize failed", req_bytes, 0u);
    }
    arr->cap = new_cap;
    if (arr->len > new_cap) {
        arr->len = new_cap;
    }
}

static inline void zc_rt_pack_push(ZcRtPackArray *arr, const void *elem) {
    if (!arr || !elem || !zc_pack_is_alive(arr->pb, arr->h)) {
        zc_rt_trap("pack_push invalid/dead handle", 0u, 0u);
    }
    if (arr->len >= arr->cap) {
        uint32_t new_cap = (arr->cap == 0u)
            ? 4u
            : ((arr->cap <= UINT32_MAX / 2u) ? (arr->cap * 2u) : UINT32_MAX);
        if (new_cap <= arr->len) {
            zc_rt_trap("pack_push capacity overflow", (uint64_t)arr->len, (uint64_t)arr->cap);
        }
        zc_rt_pack_resize(arr, new_cap);
    }
    uint32_t off = zc_rt_pack_elem_off(arr, arr->len);
    memcpy(arr->pb->data + off, elem, (size_t)arr->elem_size);
    arr->len++;
}

static inline void zc_rt_pack_pop(ZcRtPackArray *arr, void *out_elem) {
    if (!arr || !zc_pack_is_alive(arr->pb, arr->h)) {
        zc_rt_trap("pack_pop invalid/dead handle", 0u, 0u);
    }
    if (arr->len == 0u) {
        zc_rt_trap("pack_pop empty array", 0u, 0u);
    }
    arr->len--;
    if (out_elem != NULL) {
        uint32_t off = zc_rt_pack_elem_off(arr, arr->len);
        memcpy(out_elem, arr->pb->data + off, (size_t)arr->elem_size);
    }
}

static inline void zc_rt_pack_get(const ZcRtPackArray *arr, uint32_t idx, void *out_elem) {
    if (!arr || !out_elem || !zc_pack_is_alive(arr->pb, arr->h)) {
        zc_rt_trap("pack_get invalid/dead handle", (uint64_t)idx, 0u);
    }
    if (idx >= arr->len) {
        zc_rt_trap("pack_get index OOB", (uint64_t)idx, (uint64_t)arr->len);
    }
    uint32_t off = zc_rt_pack_elem_off(arr, idx);
    memcpy(out_elem, arr->pb->data + off, (size_t)arr->elem_size);
}

static inline void zc_rt_pack_set(ZcRtPackArray *arr, uint32_t idx, const void *elem) {
    if (!arr || !elem || !zc_pack_is_alive(arr->pb, arr->h)) {
        zc_rt_trap("pack_set invalid/dead handle", (uint64_t)idx, 0u);
    }
    if (idx >= arr->len) {
        zc_rt_trap("pack_set index OOB", (uint64_t)idx, (uint64_t)arr->len);
    }
    uint32_t off = zc_rt_pack_elem_off(arr, idx);
    memcpy(arr->pb->data + off, elem, (size_t)arr->elem_size);
}

static inline uint32_t zc_rt_pack_len(const ZcRtPackArray *arr) {
    return arr ? arr->len : 0u;
}

static inline uint32_t zc_rt_pack_cap(const ZcRtPackArray *arr) {
    return arr ? arr->cap : 0u;
}

static inline void zc_rt_pack_delete(ZcRtPackArray *arr) {
    if (!arr || !arr->pb) return;
    if (zc_pack_is_alive(arr->pb, arr->h)) {
        (void)zc_pack_delete(arr->pb, arr->h);
    }
    arr->h   = zc_pack_handle_null();
    arr->len = 0u;
    arr->cap = 0u;
}

static inline void *zc_rt_pack_raw_ptr(ZcRtPackArray *arr) {
    if (!arr || !zc_pack_is_alive(arr->pb, arr->h)) {
        zc_rt_trap("pack_raw_ptr invalid/dead handle", 0u, 0u);
    }
    const ZcPackSlot *sl = &arr->pb->slots[arr->h.slot];
    uint32_t p_off = zc_pack_payload_off((uint32_t)sl->byte_off, sl->out_degree);
    return (void *)(arr->pb->data + p_off);
}

#endif /* ZCLANG_USE_PACKED_COMPACT */

/* =========================================================================
 * 5. VM-Lane Array (`ZcRtVmArray` over `ZcVmGraph` + `ZcVmRef`)
 * ========================================================================= */

#ifdef ZCLANG_USE_VM_GRAPH

typedef struct {
    ZcVmGraph *g;
    ZcVmRef    node_ref;
    uint32_t   elem_size;
    uint32_t   len;
    uint32_t   cap;
} ZcRtVmArray;

static inline void zc_rt_vm_init(
    ZcRtVmArray *arr,
    ZcVmGraph *g,
    uint32_t user_tag,
    uint32_t init_cap,
    uint32_t elem_size
) {
    if (!arr || !g || !g->base || elem_size == 0u) {
        zc_rt_trap("vm_init invalid arg", (uint64_t)init_cap, (uint64_t)elem_size);
    }
    memset(arr, 0, sizeof(*arr));
    ZcVmRef ref = zc_vm_graph_add_node_tier1(g, user_tag, false);
    if (zc_vm_ref_is_null(ref)) {
        zc_rt_trap("vm_init add_node_tier1 failed", (uint64_t)user_tag, 0u);
    }
    uint32_t cap = 0u;
    if (init_cap > 0u) {
        uint64_t need = (uint64_t)init_cap * (uint64_t)elem_size;
        if (need > (uint64_t)g->tier1_lane_va_bytes) {
            zc_rt_trap("vm_init exceeds tier1 lane VA", need, (uint64_t)g->tier1_lane_va_bytes);
        }
        ZcVmNode nd = {0};
        zc_vm_load_node(g->base, ref, &nd);
        if (!zc_vm_tier1_ensure_bytes(g, &nd, (size_t)need)) {
            zc_rt_trap("vm_init tier1_ensure_bytes failed", need, 0u);
        }
        nd.capacity = (uint32_t)((size_t)nd.committed_bytes / (size_t)elem_size);
        zc_vm_store_node(g->base, ref, &nd);
        cap = nd.capacity;
    }
    arr->g         = g;
    arr->node_ref  = ref;
    arr->elem_size = elem_size;
    arr->len       = 0u;
    arr->cap       = cap;
}

static inline void zc_rt_vm_push(ZcRtVmArray *arr, const void *elem) {
    if (!arr || !arr->g || !arr->g->base || zc_vm_ref_is_null(arr->node_ref) || !elem) {
        zc_rt_trap("vm_push invalid arg", 0u, 0u);
    }
    ZcVmNode nd = {0};
    zc_vm_load_node(arr->g->base, arr->node_ref, &nd);
    uint64_t needed = ((uint64_t)arr->len + 1ULL) * (uint64_t)arr->elem_size;
    if (needed > (uint64_t)nd.committed_bytes) {
        if (needed > (uint64_t)arr->g->tier1_lane_va_bytes ||
            !zc_vm_tier1_ensure_bytes(arr->g, &nd, (size_t)needed)) {
            zc_rt_trap("vm_push tier1_ensure_bytes failed", needed, 0u);
        }
        nd.capacity = (uint32_t)((size_t)nd.committed_bytes / (size_t)arr->elem_size);
    }
    size_t off = (size_t)nd.adj_ref.off + (size_t)arr->len * (size_t)arr->elem_size;
    memcpy(arr->g->base + off, elem, (size_t)arr->elem_size);
    arr->len++;
    nd.degree = arr->len;
    arr->cap  = nd.capacity;
    zc_vm_store_node(arr->g->base, arr->node_ref, &nd);
}

static inline void zc_rt_vm_pop(ZcRtVmArray *arr, void *out_elem) {
    if (!arr || !arr->g || !arr->g->base || zc_vm_ref_is_null(arr->node_ref)) {
        zc_rt_trap("vm_pop invalid arg", 0u, 0u);
    }
    if (arr->len == 0u) {
        zc_rt_trap("vm_pop empty array", 0u, 0u);
    }
    ZcVmNode nd = {0};
    zc_vm_load_node(arr->g->base, arr->node_ref, &nd);
    arr->len--;
    if (out_elem != NULL) {
        size_t off = (size_t)nd.adj_ref.off + (size_t)arr->len * (size_t)arr->elem_size;
        memcpy(out_elem, arr->g->base + off, (size_t)arr->elem_size);
    }
    nd.degree = arr->len;
    zc_vm_store_node(arr->g->base, arr->node_ref, &nd);
}

static inline void zc_rt_vm_get(const ZcRtVmArray *arr, uint32_t idx, void *out_elem) {
    if (!arr || !arr->g || !arr->g->base || zc_vm_ref_is_null(arr->node_ref) || !out_elem) {
        zc_rt_trap("vm_get invalid arg", (uint64_t)idx, 0u);
    }
    if (idx >= arr->len) {
        zc_rt_trap("vm_get index OOB", (uint64_t)idx, (uint64_t)arr->len);
    }
    ZcVmNode nd = {0};
    zc_vm_load_node(arr->g->base, arr->node_ref, &nd);
    size_t rel = (size_t)idx * (size_t)arr->elem_size;
    if (rel + (size_t)arr->elem_size > (size_t)nd.committed_bytes) {
        zc_rt_trap("vm_get uncommitted OOB", (uint64_t)idx, (uint64_t)nd.committed_bytes);
    }
    memcpy(out_elem, arr->g->base + (size_t)nd.adj_ref.off + rel, (size_t)arr->elem_size);
}

static inline void zc_rt_vm_set(ZcRtVmArray *arr, uint32_t idx, const void *elem) {
    if (!arr || !arr->g || !arr->g->base || zc_vm_ref_is_null(arr->node_ref) || !elem) {
        zc_rt_trap("vm_set invalid arg", (uint64_t)idx, 0u);
    }
    if (idx >= arr->len) {
        zc_rt_trap("vm_set index OOB", (uint64_t)idx, (uint64_t)arr->len);
    }
    ZcVmNode nd = {0};
    zc_vm_load_node(arr->g->base, arr->node_ref, &nd);
    size_t rel = (size_t)idx * (size_t)arr->elem_size;
    if (rel + (size_t)arr->elem_size > (size_t)nd.committed_bytes) {
        zc_rt_trap("vm_set uncommitted OOB", (uint64_t)idx, (uint64_t)nd.committed_bytes);
    }
    memcpy(arr->g->base + (size_t)nd.adj_ref.off + rel, elem, (size_t)arr->elem_size);
}

static inline uint32_t zc_rt_vm_len(const ZcRtVmArray *arr) {
    return arr ? arr->len : 0u;
}

static inline uint32_t zc_rt_vm_cap(const ZcRtVmArray *arr) {
    return arr ? arr->cap : 0u;
}

static inline void *zc_rt_vm_raw_ptr(ZcRtVmArray *arr) {
    if (!arr || !arr->g || !arr->g->base || zc_vm_ref_is_null(arr->node_ref)) {
        zc_rt_trap("vm_raw_ptr invalid arg", 0u, 0u);
    }
    ZcVmNode nd = {0};
    zc_vm_load_node(arr->g->base, arr->node_ref, &nd);
    return (void *)(arr->g->base + (size_t)nd.adj_ref.off);
}

static inline void zc_rt_vm_free(ZcRtVmArray *arr) {
    if (!arr || !arr->g || !arr->g->base || zc_vm_ref_is_null(arr->node_ref)) return;
    ZcVmGraph *g = arr->g;
    ZcVmNode nd = {0};
    zc_vm_load_node(g->base, arr->node_ref, &nd);
    if (nd.tier == (uint8_t)ZC_VM_TIER_1 && nd.tier1_lane_id != ZC_VM_TIER1_NONE) {
        if (nd.committed_bytes > 0u) {
            size_t lane_off = zc_vm_tier1_lane_offset(g, nd.tier1_lane_id);
            (void)zc_vm_os_decommit(g->base + lane_off, (size_t)nd.committed_bytes);
            if (g->tier1_committed_bytes >= (size_t)nd.committed_bytes) {
                g->tier1_committed_bytes -= (size_t)nd.committed_bytes;
            }
            if (g->pim_block_bytes > 0u) {
                g->pim_decommitted_chunks += (uint32_t)((size_t)nd.committed_bytes / g->pim_block_bytes);
            }
        }
        if (g->tier1_free_lanes && g->tier1_free_top < g->max_tier1_lanes) {
            g->tier1_free_lanes[g->tier1_free_top++] = nd.tier1_lane_id;
        }
        if (g->active_tier1_lanes > 0u) g->active_tier1_lanes -= 1u;
        if (g->tier1_nodes > 0u) g->tier1_nodes -= 1u;
        nd.committed_bytes = 0u;
        nd.capacity = 0u;
        nd.degree = 0u;
        nd.tier = (uint8_t)ZC_VM_TIER_EMPTY;
        nd.tier1_lane_id = ZC_VM_TIER1_NONE;
        nd.adj_ref = zc_vm_ref_null();
        zc_vm_store_node(g->base, arr->node_ref, &nd);
    }
    arr->node_ref = zc_vm_ref_null();
    arr->len = 0u;
    arr->cap = 0u;
}

#endif /* ZCLANG_USE_VM_GRAPH */

/* =========================================================================
 * 5B. Uniform Tagged Array Handle (`ZcRtAnyArray`) Across All Storage Classes
 * ========================================================================= */

typedef enum {
    ZC_RT_ARR_NONE = 0u,
    ZC_RT_ARR_LIFO = 1u,
    ZC_RT_ARR_BIP  = 2u,
    ZC_RT_ARR_RING = 3u,
    ZC_RT_ARR_PACK = 4u,
    ZC_RT_ARR_VM   = 5u,
    ZC_RT_ARR_MB   = 6u
} ZcRtArrayKind;

typedef struct {
    ZcRtArrayKind kind;
    union {
        ZcRtLifoArray    lifo;
        ZcRtBipolarArray bip;
        ZcRtRingArray    ring;
        ZcRtMbLaneArray  mb;
#ifdef ZCLANG_USE_PACKED_COMPACT
        ZcRtPackArray    pack;
#endif
#ifdef ZCLANG_USE_VM_GRAPH
        ZcRtVmArray      vm;
#endif
    } u;
} ZcRtAnyArray;

static inline ZcRtAnyArray zc_rt_any_from_lifo(ZcRtLifoArray a) {
    ZcRtAnyArray r;
    memset(&r, 0, sizeof(r));
    r.kind   = ZC_RT_ARR_LIFO;
    r.u.lifo = a;
    return r;
}

static inline ZcRtAnyArray zc_rt_any_from_bip(ZcRtBipolarArray a) {
    ZcRtAnyArray r;
    memset(&r, 0, sizeof(r));
    r.kind  = ZC_RT_ARR_BIP;
    r.u.bip = a;
    return r;
}

static inline ZcRtAnyArray zc_rt_any_from_ring(ZcRtRingArray a) {
    ZcRtAnyArray r;
    memset(&r, 0, sizeof(r));
    r.kind   = ZC_RT_ARR_RING;
    r.u.ring = a;
    return r;
}

static inline ZcRtAnyArray zc_rt_any_from_mb(ZcRtMbLaneArray a) {
    ZcRtAnyArray r;
    memset(&r, 0, sizeof(r));
    r.kind = ZC_RT_ARR_MB;
    r.u.mb = a;
    return r;
}

#ifdef ZCLANG_USE_PACKED_COMPACT
static inline ZcRtAnyArray zc_rt_any_from_pack(ZcRtPackArray a) {
    ZcRtAnyArray r;
    memset(&r, 0, sizeof(r));
    r.kind   = ZC_RT_ARR_PACK;
    r.u.pack = a;
    return r;
}
#endif

#ifdef ZCLANG_USE_VM_GRAPH
static inline ZcRtAnyArray zc_rt_any_from_vm(ZcRtVmArray a) {
    ZcRtAnyArray r;
    memset(&r, 0, sizeof(r));
    r.kind = ZC_RT_ARR_VM;
    r.u.vm = a;
    return r;
}
#endif

static inline void zc_rt_any_push(ZcRtAnyArray *arr, const void *elem) {
    if (!arr) zc_rt_trap("any_push null", 0u, 0u);
    switch (arr->kind) {
        case ZC_RT_ARR_LIFO: zc_rt_lifo_push(&arr->u.lifo, elem); return;
        case ZC_RT_ARR_BIP:  zc_rt_bip_push(&arr->u.bip, elem); return;
        case ZC_RT_ARR_RING: zc_rt_ring_push_back(&arr->u.ring, elem); return;
        case ZC_RT_ARR_MB:   zc_rt_mb_push(&arr->u.mb, elem); return;
#ifdef ZCLANG_USE_PACKED_COMPACT
        case ZC_RT_ARR_PACK: zc_rt_pack_push(&arr->u.pack, elem); return;
#endif
#ifdef ZCLANG_USE_VM_GRAPH
        case ZC_RT_ARR_VM:   zc_rt_vm_push(&arr->u.vm, elem); return;
#endif
        default: zc_rt_trap("any_push invalid kind", (uint64_t)arr->kind, 0u);
    }
}

static inline void zc_rt_any_pop(ZcRtAnyArray *arr, void *out_elem) {
    if (!arr) zc_rt_trap("any_pop null", 0u, 0u);
    switch (arr->kind) {
        case ZC_RT_ARR_LIFO: zc_rt_lifo_pop(&arr->u.lifo, out_elem); return;
        case ZC_RT_ARR_BIP:  zc_rt_bip_pop(&arr->u.bip, out_elem); return;
        case ZC_RT_ARR_RING: zc_rt_ring_pop_front(&arr->u.ring, out_elem); return;
        case ZC_RT_ARR_MB:   zc_rt_mb_pop(&arr->u.mb, out_elem); return;
#ifdef ZCLANG_USE_PACKED_COMPACT
        case ZC_RT_ARR_PACK: zc_rt_pack_pop(&arr->u.pack, out_elem); return;
#endif
#ifdef ZCLANG_USE_VM_GRAPH
        case ZC_RT_ARR_VM:   zc_rt_vm_pop(&arr->u.vm, out_elem); return;
#endif
        default: zc_rt_trap("any_pop invalid kind", (uint64_t)arr->kind, 0u);
    }
}

static inline void zc_rt_any_get(const ZcRtAnyArray *arr, uint32_t idx, void *out_elem) {
    if (!arr) zc_rt_trap("any_get null", (uint64_t)idx, 0u);
    switch (arr->kind) {
        case ZC_RT_ARR_LIFO: zc_rt_lifo_get(&arr->u.lifo, idx, out_elem); return;
        case ZC_RT_ARR_BIP:  zc_rt_bip_get(&arr->u.bip, idx, out_elem); return;
        case ZC_RT_ARR_RING: zc_rt_ring_peek_at(&arr->u.ring, idx, out_elem); return;
        case ZC_RT_ARR_MB:   zc_rt_mb_get(&arr->u.mb, idx, out_elem); return;
#ifdef ZCLANG_USE_PACKED_COMPACT
        case ZC_RT_ARR_PACK: zc_rt_pack_get(&arr->u.pack, idx, out_elem); return;
#endif
#ifdef ZCLANG_USE_VM_GRAPH
        case ZC_RT_ARR_VM:   zc_rt_vm_get(&arr->u.vm, idx, out_elem); return;
#endif
        default: zc_rt_trap("any_get invalid kind", (uint64_t)arr->kind, (uint64_t)idx);
    }
}

static inline void zc_rt_any_set(ZcRtAnyArray *arr, uint32_t idx, const void *elem) {
    if (!arr) zc_rt_trap("any_set null", (uint64_t)idx, 0u);
    switch (arr->kind) {
        case ZC_RT_ARR_LIFO: zc_rt_lifo_set(&arr->u.lifo, idx, elem); return;
        case ZC_RT_ARR_BIP:  zc_rt_bip_set(&arr->u.bip, idx, elem); return;
        case ZC_RT_ARR_RING: zc_rt_ring_set_at(&arr->u.ring, idx, elem); return;
        case ZC_RT_ARR_MB:   zc_rt_mb_set(&arr->u.mb, idx, elem); return;
#ifdef ZCLANG_USE_PACKED_COMPACT
        case ZC_RT_ARR_PACK: zc_rt_pack_set(&arr->u.pack, idx, elem); return;
#endif
#ifdef ZCLANG_USE_VM_GRAPH
        case ZC_RT_ARR_VM:   zc_rt_vm_set(&arr->u.vm, idx, elem); return;
#endif
        default: zc_rt_trap("any_set invalid kind", (uint64_t)arr->kind, (uint64_t)idx);
    }
}

static inline uint32_t zc_rt_any_len(const ZcRtAnyArray *arr) {
    if (!arr) return 0u;
    switch (arr->kind) {
        case ZC_RT_ARR_LIFO: return zc_rt_lifo_len(&arr->u.lifo);
        case ZC_RT_ARR_BIP:  return zc_rt_bip_len(&arr->u.bip);
        case ZC_RT_ARR_RING: return zc_rt_ring_len(&arr->u.ring);
        case ZC_RT_ARR_MB:   return zc_rt_mb_len(&arr->u.mb);
#ifdef ZCLANG_USE_PACKED_COMPACT
        case ZC_RT_ARR_PACK: return zc_rt_pack_len(&arr->u.pack);
#endif
#ifdef ZCLANG_USE_VM_GRAPH
        case ZC_RT_ARR_VM:   return zc_rt_vm_len(&arr->u.vm);
#endif
        default: return 0u;
    }
}

static inline uint32_t zc_rt_any_cap(const ZcRtAnyArray *arr) {
    if (!arr) return 0u;
    switch (arr->kind) {
        case ZC_RT_ARR_LIFO: return zc_rt_lifo_cap(&arr->u.lifo);
        case ZC_RT_ARR_BIP:  return zc_rt_bip_cap(&arr->u.bip);
        case ZC_RT_ARR_RING: return zc_rt_ring_cap(&arr->u.ring);
        case ZC_RT_ARR_MB:   return zc_rt_mb_cap(&arr->u.mb);
#ifdef ZCLANG_USE_PACKED_COMPACT
        case ZC_RT_ARR_PACK: return zc_rt_pack_cap(&arr->u.pack);
#endif
#ifdef ZCLANG_USE_VM_GRAPH
        case ZC_RT_ARR_VM:   return zc_rt_vm_cap(&arr->u.vm);
#endif
        default: return 0u;
    }
}

static inline void *zc_rt_any_raw_ptr(ZcRtAnyArray *arr) {
    if (!arr) zc_rt_trap("any_raw_ptr null", 0u, 0u);
    switch (arr->kind) {
        case ZC_RT_ARR_LIFO: return zc_rt_lifo_raw_ptr(&arr->u.lifo);
        case ZC_RT_ARR_BIP:  return zc_rt_bip_raw_ptr(&arr->u.bip);
        case ZC_RT_ARR_MB:   return zc_rt_mb_raw_ptr(&arr->u.mb);
#ifdef ZCLANG_USE_PACKED_COMPACT
        case ZC_RT_ARR_PACK: return zc_rt_pack_raw_ptr(&arr->u.pack);
#endif
#ifdef ZCLANG_USE_VM_GRAPH
        case ZC_RT_ARR_VM:   return zc_rt_vm_raw_ptr(&arr->u.vm);
#endif
        default: zc_rt_trap("any_raw_ptr invalid kind", (uint64_t)arr->kind, 0u);
    }
}

static inline void zc_rt_any_cleanup(ZcRtAnyArray *arr) {
    if (!arr) return;
    switch (arr->kind) {
        case ZC_RT_ARR_LIFO:
            if (arr->u.lifo.cur.active) zc_rt_lifo_seal(&arr->u.lifo, NULL);
            break;
        case ZC_RT_ARR_BIP:
            if (arr->u.bip.live) zc_rt_bip_free_side(&arr->u.bip);
            break;
        case ZC_RT_ARR_MB:
            if (arr->u.mb.live) zc_rt_mb_free(&arr->u.mb);
            break;
#ifdef ZCLANG_USE_PACKED_COMPACT
        case ZC_RT_ARR_PACK:
            zc_rt_pack_delete(&arr->u.pack);
            break;
#endif
#ifdef ZCLANG_USE_VM_GRAPH
        case ZC_RT_ARR_VM:
            zc_rt_vm_free(&arr->u.vm);
            break;
#endif
        default:
            break;
    }
    arr->kind = ZC_RT_ARR_NONE;
}

/* =========================================================================
 * 5C. Unboxed Contiguous Views & Loop-Hoisting Validation Helpers
 * ========================================================================= */

typedef struct {
    uint8_t *data;
    uint32_t len;
    uint32_t elem_size;
    bool     valid;
} ZcRtContigView;

typedef struct {
    const uint8_t *data;
    uint32_t       len;
    uint32_t       elem_size;
    bool           valid;
} ZcRtConstContigView;

static inline bool zc_rt_disjoint_ranges(
    const void *a,
    size_t a_bytes,
    const void *b,
    size_t b_bytes
) {
    if (a_bytes == 0u || b_bytes == 0u) return true;
    uintptr_t pa = (uintptr_t)a;
    uintptr_t pb = (uintptr_t)b;
    if (pa > UINTPTR_MAX - a_bytes || pb > UINTPTR_MAX - b_bytes) return false;
    return (pa + a_bytes <= pb) || (pb + b_bytes <= pa);
}

static inline ZcRtConstContigView zc_rt_lifo_view_ro(const ZcRtLifoArray *arr) {
    ZcRtConstContigView v = {0};
    if (!zc_rt_lifo_is_readable(arr)) return v;
    size_t base = (size_t)arr->rs->frames[arr->cur.region].base_off +
                  (size_t)arr->cur.start_off;
    v.data      = arr->rs->buf + base;
    v.len       = arr->len;
    v.elem_size = arr->elem_size;
    v.valid     = true;
    return v;
}

static inline ZcRtContigView zc_rt_lifo_view_rw(ZcRtLifoArray *arr) {
    ZcRtContigView v = {0};
    if (!arr || !arr->rs || arr->elem_size == 0u) return v;
    if (zc_dps_validate_cursor(arr->rs, &arr->cur) != ZC_RD_OK) return v;
    size_t base = (size_t)arr->rs->frames[arr->cur.region].base_off +
                  (size_t)arr->cur.start_off;
    v.data      = arr->rs->buf + base;
    v.len       = arr->len;
    v.elem_size = arr->elem_size;
    v.valid     = true;
    return v;
}

static inline ZcRtConstContigView zc_rt_bip_view_ro(const ZcRtBipolarArray *arr) {
    ZcRtConstContigView v = {0};
    if (!zc_rt_bip_is_live(arr)) return v;
    v.data      = arr->bs->buf + (size_t)(uint32_t)arr->h.off;
    v.len       = arr->len;
    v.elem_size = arr->elem_size;
    v.valid     = true;
    return v;
}

static inline ZcRtContigView zc_rt_bip_view_rw(ZcRtBipolarArray *arr) {
    ZcRtContigView v = {0};
    if (!zc_rt_bip_is_live(arr)) return v;
    v.data      = arr->bs->buf + (size_t)(uint32_t)arr->h.off;
    v.len       = arr->len;
    v.elem_size = arr->elem_size;
    v.valid     = true;
    return v;
}

static inline ZcRtConstContigView zc_rt_mb_view_ro(const ZcRtMbLaneArray *arr) {
    ZcRtConstContigView v = {0};
    if (!zc_rt_mb_is_live(arr)) return v;
    v.data      = arr->arena->lanes[arr->lane_idx].buf + arr->base_off;
    v.len       = arr->len;
    v.elem_size = arr->elem_size;
    v.valid     = true;
    return v;
}

static inline ZcRtContigView zc_rt_mb_view_rw(ZcRtMbLaneArray *arr) {
    ZcRtContigView v = {0};
    if (!zc_rt_mb_is_live(arr)) return v;
    v.data      = arr->arena->lanes[arr->lane_idx].buf + arr->base_off;
    v.len       = arr->len;
    v.elem_size = arr->elem_size;
    v.valid     = true;
    return v;
}

static inline ZcRtConstContigView zc_rt_ring_view_ro(const ZcRtRingArray *arr) {
    ZcRtConstContigView v = {0};
    if (!arr || !arr->rb.buf || arr->rb.elem_size == 0u) return v;
    if (arr->rb.len == 0u) {
        v.data      = arr->rb.buf;
        v.len       = 0u;
        v.elem_size = arr->rb.elem_size;
        v.valid     = true;
        return v;
    }
    if (arr->rb.head <= arr->rb.cap && arr->rb.len <= arr->rb.cap - arr->rb.head) {
        v.data      = arr->rb.buf + (size_t)arr->rb.head * (size_t)arr->rb.elem_size;
        v.len       = arr->rb.len;
        v.elem_size = arr->rb.elem_size;
        v.valid     = true;
    }
    return v;
}

static inline ZcRtContigView zc_rt_ring_view_rw(ZcRtRingArray *arr) {
    ZcRtContigView v = {0};
    if (!arr || !arr->rb.buf || arr->rb.elem_size == 0u) return v;
    if (arr->rb.len == 0u) {
        v.data      = arr->rb.buf;
        v.len       = 0u;
        v.elem_size = arr->rb.elem_size;
        v.valid     = true;
        return v;
    }
    if (arr->rb.head <= arr->rb.cap && arr->rb.len <= arr->rb.cap - arr->rb.head) {
        v.data      = arr->rb.buf + (size_t)arr->rb.head * (size_t)arr->rb.elem_size;
        v.len       = arr->rb.len;
        v.elem_size = arr->rb.elem_size;
        v.valid     = true;
    }
    return v;
}

#ifdef ZCLANG_USE_PACKED_COMPACT
static inline ZcRtConstContigView zc_rt_pack_view_ro(const ZcRtPackArray *arr) {
    ZcRtConstContigView v = {0};
    if (!arr || !zc_pack_is_alive(arr->pb, arr->h) || arr->elem_size == 0u) return v;
    const ZcPackSlot *sl = &arr->pb->slots[arr->h.slot];
    uint32_t p_off = zc_pack_payload_off((uint32_t)sl->byte_off, sl->out_degree);
    v.data      = arr->pb->data + p_off;
    v.len       = arr->len;
    v.elem_size = arr->elem_size;
    v.valid     = true;
    return v;
}

static inline ZcRtContigView zc_rt_pack_view_rw(ZcRtPackArray *arr) {
    ZcRtContigView v = {0};
    if (!arr || !zc_pack_is_alive(arr->pb, arr->h) || arr->elem_size == 0u) return v;
    const ZcPackSlot *sl = &arr->pb->slots[arr->h.slot];
    uint32_t p_off = zc_pack_payload_off((uint32_t)sl->byte_off, sl->out_degree);
    v.data      = arr->pb->data + p_off;
    v.len       = arr->len;
    v.elem_size = arr->elem_size;
    v.valid     = true;
    return v;
}
#endif

#ifdef ZCLANG_USE_VM_GRAPH
static inline ZcRtConstContigView zc_rt_vm_view_ro(const ZcRtVmArray *arr) {
    ZcRtConstContigView v = {0};
    if (!arr || !arr->g || !arr->g->base || zc_vm_ref_is_null(arr->node_ref) || arr->elem_size == 0u) {
        return v;
    }
    ZcVmNode nd = {0};
    zc_vm_load_node(arr->g->base, arr->node_ref, &nd);
    if ((uint64_t)arr->len * (uint64_t)arr->elem_size > (uint64_t)nd.committed_bytes) {
        return v;
    }
    v.data      = arr->g->base + (size_t)nd.adj_ref.off;
    v.len       = arr->len;
    v.elem_size = arr->elem_size;
    v.valid     = true;
    return v;
}

static inline ZcRtContigView zc_rt_vm_view_rw(ZcRtVmArray *arr) {
    ZcRtContigView v = {0};
    if (!arr || !arr->g || !arr->g->base || zc_vm_ref_is_null(arr->node_ref) || arr->elem_size == 0u) {
        return v;
    }
    ZcVmNode nd = {0};
    zc_vm_load_node(arr->g->base, arr->node_ref, &nd);
    if ((uint64_t)arr->len * (uint64_t)arr->elem_size > (uint64_t)nd.committed_bytes) {
        return v;
    }
    v.data      = arr->g->base + (size_t)nd.adj_ref.off;
    v.len       = arr->len;
    v.elem_size = arr->elem_size;
    v.valid     = true;
    return v;
}
#endif

static inline ZcRtConstContigView zc_rt_any_view_ro(const ZcRtAnyArray *arr) {
    ZcRtConstContigView v = {0};
    if (!arr) return v;
    switch (arr->kind) {
        case ZC_RT_ARR_LIFO: return zc_rt_lifo_view_ro(&arr->u.lifo);
        case ZC_RT_ARR_BIP:  return zc_rt_bip_view_ro(&arr->u.bip);
        case ZC_RT_ARR_RING: return zc_rt_ring_view_ro(&arr->u.ring);
        case ZC_RT_ARR_MB:   return zc_rt_mb_view_ro(&arr->u.mb);
#ifdef ZCLANG_USE_PACKED_COMPACT
        case ZC_RT_ARR_PACK: return zc_rt_pack_view_ro(&arr->u.pack);
#endif
#ifdef ZCLANG_USE_VM_GRAPH
        case ZC_RT_ARR_VM:   return zc_rt_vm_view_ro(&arr->u.vm);
#endif
        default: return v;
    }
}

static inline ZcRtContigView zc_rt_any_view_rw(ZcRtAnyArray *arr) {
    ZcRtContigView v = {0};
    if (!arr) return v;
    switch (arr->kind) {
        case ZC_RT_ARR_LIFO: return zc_rt_lifo_view_rw(&arr->u.lifo);
        case ZC_RT_ARR_BIP:  return zc_rt_bip_view_rw(&arr->u.bip);
        case ZC_RT_ARR_RING: return zc_rt_ring_view_rw(&arr->u.ring);
        case ZC_RT_ARR_MB:   return zc_rt_mb_view_rw(&arr->u.mb);
#ifdef ZCLANG_USE_PACKED_COMPACT
        case ZC_RT_ARR_PACK: return zc_rt_pack_view_rw(&arr->u.pack);
#endif
#ifdef ZCLANG_USE_VM_GRAPH
        case ZC_RT_ARR_VM:   return zc_rt_vm_view_rw(&arr->u.vm);
#endif
        default: return v;
    }
}

static inline ZcRtConstContigView zc_rt_require_view_ro(ZcRtConstContigView v) {
    if (!v.valid) {
        zc_rt_trap("unboxed contiguous view_ro invalid/non-contiguous", (uint64_t)v.len, (uint64_t)v.elem_size);
    }
    return v;
}

static inline ZcRtContigView zc_rt_require_view_rw(ZcRtContigView v) {
    if (!v.valid) {
        zc_rt_trap("unboxed contiguous view_rw invalid/non-contiguous", (uint64_t)v.len, (uint64_t)v.elem_size);
    }
    return v;
}

typedef struct {
    int64_t lo;
    int64_t hi;
    bool    ok;
} ZcRtIdxRange;

/* The steps `for k in start..end { if s[p..] == pat { break } p++ }` takes, or
 * -1 when the search could leave `s` and the loop itself must say where.
 * Inlined so that `m` is a constant: a short pattern is then one comparison per
 * position, cheaper than a call to `memchr` for a hit that is a few bytes away. */
#if defined(__GNUC__) || defined(__clang__)
__attribute__((always_inline))
#endif
static inline int64_t zc_rt_find_bytes(const uint8_t *s, uint64_t len, int64_t p, int64_t start, int64_t end,
                                       const uint8_t *pat, uint64_t m) {
    if (start >= end)
        return 0;
    uint64_t n = (uint64_t)end - (uint64_t)start;
    if (n > len || (uint64_t)p > len - n || m - 1u > len - n - (uint64_t)p)
        return -1;
    const uint8_t *base = s + p;
    if (m == 1u) {
        const uint8_t *hit = (const uint8_t *)memchr(base, pat[0], (size_t)n);
        return hit == NULL ? (int64_t)n : (int64_t)(hit - base);
    }
    /* The first bytes in one load, and a counted loop that clang unrolls:
     * with `memcmp` on the whole pattern it does neither. */
    size_t head = m < 4u ? (size_t)m : 4u;
    uint32_t want = 0;
    memcpy(&want, pat, head);
    uint64_t k = 0;
    for (; k < n; k++) {
        uint32_t got = 0;
        memcpy(&got, base + k, head);
        if (got == want && memcmp(base + k + head, pat + head, (size_t)m - head) == 0)
            break;
    }
    return (int64_t)k;
}

/* Whether `for i in start..end { if a[i + ka] != b[i + kb] .. }` would find
 * nothing: both spans inside their slices and holding the same bytes. */
static inline bool zc_rt_spans_equal(const void *a, uint64_t alen, int64_t ka, const void *b, uint64_t blen,
                                     int64_t kb, int64_t start, int64_t end, size_t size) {
    if (start >= end)
        return true;
    int64_t alo, ahi, blo, bhi;
    if (__builtin_add_overflow(start, ka, &alo) || __builtin_add_overflow(end, ka, &ahi) ||
        __builtin_add_overflow(start, kb, &blo) || __builtin_add_overflow(end, kb, &bhi))
        return false;
    if (alo < 0 || (uint64_t)ahi > alen || blo < 0 || (uint64_t)bhi > blen)
        return false;
    return memcmp((const char *)a + (size_t)alo * size, (const char *)b + (size_t)blo * size,
                  (size_t)(end - start) * size) == 0;
}

static inline uint64_t zc_rt_max_u64(uint64_t a, uint64_t b) { return a > b ? a : b; }

/* A recursion that follows indices stored in a slice nests at most once per element:
 * going deeper means an index came back, and the calls would repeat for ever. */
static inline uint64_t zc_rt_walk_step(uint64_t left) {
    if (left == 0u) zc_rt_trap("recursion comes back to an index it is visiting", 0u, 0u);
    return left - 1u;
}

/* The same bound for a loop that follows stored indices: one turn per element. */
static inline uint64_t zc_rt_link_step(uint64_t left) {
    if (left == 0u) zc_rt_trap("a loop followed more stored indices than the slice holds", 0u, 0u);
    return left - 1u;
}

static inline ZcRtIdxRange zc_rt_irange_const(int64_t v) {
    ZcRtIdxRange r = { v, v, true };
    return r;
}

static inline ZcRtIdxRange zc_rt_irange_span(int64_t lo, int64_t hi_incl) {
    ZcRtIdxRange r = { lo, hi_incl, lo <= hi_incl };
    return r;
}

/* Values of `for i in lo..hi_excl`; not ok when the loop is empty, so `hi_excl - 1` is never INT64_MIN - 1. */
static inline ZcRtIdxRange zc_rt_irange_half_open(int64_t lo, int64_t hi_excl) {
    ZcRtIdxRange r = { 0, 0, false };
    if (lo >= hi_excl) return r;
    r.lo = lo;
    r.hi = hi_excl - 1;
    r.ok = true;
    return r;
}

static inline ZcRtIdxRange zc_rt_irange_u64_span(uint64_t lo, uint64_t hi_excl) {
    ZcRtIdxRange r = { 0, 0, false };
    if (lo >= hi_excl) return r;
    uint64_t hi_incl = hi_excl - 1u;
    if (hi_incl > (uint64_t)INT64_MAX) return r;
    r.lo = (int64_t)lo;
    r.hi = (int64_t)hi_incl;
    r.ok = true;
    return r;
}

static inline bool zc_rt_i64_add_ovf(int64_t a, int64_t b, int64_t *out) {
#if defined(__GNUC__) || defined(__clang__)
    return __builtin_add_overflow(a, b, out);
#else
    if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b)) return true;
    *out = a + b;
    return false;
#endif
}

static inline bool zc_rt_i64_sub_ovf(int64_t a, int64_t b, int64_t *out) {
#if defined(__GNUC__) || defined(__clang__)
    return __builtin_sub_overflow(a, b, out);
#else
    if ((b < 0 && a > INT64_MAX + b) || (b > 0 && a < INT64_MIN + b)) return true;
    *out = a - b;
    return false;
#endif
}

static inline bool zc_rt_i64_mul_pos_ovf(int64_t a, int64_t k, int64_t *out) {
    if (k <= 0) return true;
#if defined(__GNUC__) || defined(__clang__)
    return __builtin_mul_overflow(a, k, out);
#else
    if (a > INT64_MAX / k || a < INT64_MIN / k) return true;
    *out = a * k;
    return false;
#endif
}

static inline ZcRtIdxRange zc_rt_irange_add(ZcRtIdxRange a, ZcRtIdxRange b) {
    ZcRtIdxRange r = { 0, 0, false };
    if (!a.ok || !b.ok) return r;
    if (zc_rt_i64_add_ovf(a.lo, b.lo, &r.lo) || zc_rt_i64_add_ovf(a.hi, b.hi, &r.hi)) return r;
    r.ok = (r.lo <= r.hi);
    return r;
}

static inline ZcRtIdxRange zc_rt_irange_sub(ZcRtIdxRange a, ZcRtIdxRange b) {
    ZcRtIdxRange r = { 0, 0, false };
    if (!a.ok || !b.ok) return r;
    if (zc_rt_i64_sub_ovf(a.lo, b.hi, &r.lo) || zc_rt_i64_sub_ovf(a.hi, b.lo, &r.hi)) return r;
    r.ok = (r.lo <= r.hi);
    return r;
}

static inline bool zc_rt_i64_mul_ovf(int64_t a, int64_t b, int64_t *out) {
#if defined(__GNUC__) || defined(__clang__)
    return __builtin_mul_overflow(a, b, out);
#else
    if (a == 0 || b == 0) {
        *out = 0;
        return false;
    }
    if (a > 0) {
        if (b > 0) {
            if (a > INT64_MAX / b) return true;
        } else {
            if (b < INT64_MIN / a) return true;
        }
    } else {
        if (b > 0) {
            if (a < INT64_MIN / b) return true;
        } else {
            if (a == INT64_MIN || b == INT64_MIN || (-a) > INT64_MAX / (-b)) return true;
        }
    }
    *out = a * b;
    return false;
#endif
}

static inline int64_t zc_rt_i64_add_chk(int64_t a, int64_t b) {
    int64_t out = 0;
    if (ZC_RT_UNLIKELY(zc_rt_i64_add_ovf(a, b, &out))) {
        zc_rt_trap("signed integer overflow in +", (uint64_t)a, (uint64_t)b);
    }
    return out;
}

static inline int64_t zc_rt_i64_sub_chk(int64_t a, int64_t b) {
    int64_t out = 0;
    if (ZC_RT_UNLIKELY(zc_rt_i64_sub_ovf(a, b, &out))) {
        zc_rt_trap("signed integer overflow in -", (uint64_t)a, (uint64_t)b);
    }
    return out;
}

static inline int64_t zc_rt_i64_mul_chk(int64_t a, int64_t b) {
    int64_t out = 0;
    if (ZC_RT_UNLIKELY(zc_rt_i64_mul_ovf(a, b, &out))) {
        zc_rt_trap("signed integer overflow in *", (uint64_t)a, (uint64_t)b);
    }
    return out;
}

/* `a * k + b` for a constant k > 0 and a byte b. While |a| <= (MAX - 255) / k
 * neither step can overflow, so reading a number costs one comparison a digit. */
static inline int64_t zc_rt_i64_mul_add_u8_chk(int64_t a, int64_t k, uint8_t b) {
    const uint64_t m = (uint64_t)((INT64_MAX - 255) / k);
    if (ZC_RT_LIKELY((uint64_t)a + m <= 2u * m)) {
        return a * k + (int64_t)b;
    }
    return zc_rt_i64_add_chk(zc_rt_i64_mul_chk(a, k), (int64_t)b);
}

static inline int64_t zc_rt_i64_div_chk(int64_t a, int64_t b) {
    if (ZC_RT_UNLIKELY(b == 0)) {
        zc_rt_trap("signed division by zero", (uint64_t)a, (uint64_t)b);
    }
    if (ZC_RT_UNLIKELY(a == INT64_MIN && b == -1)) {
        zc_rt_trap("signed integer overflow in /", (uint64_t)a, (uint64_t)b);
    }
    return a / b;
}

static inline int64_t zc_rt_i64_rem_chk(int64_t a, int64_t b) {
    if (ZC_RT_UNLIKELY(b == 0)) {
        zc_rt_trap("signed remainder by zero", (uint64_t)a, (uint64_t)b);
    }
    if (ZC_RT_UNLIKELY(a == INT64_MIN && b == -1)) {
        zc_rt_trap("signed integer overflow in %", (uint64_t)a, (uint64_t)b);
    }
    return a % b;
}

static inline int64_t zc_rt_i64_neg_chk(int64_t a) {
    if (ZC_RT_UNLIKELY(a == INT64_MIN)) {
        zc_rt_trap("signed integer overflow in unary -", (uint64_t)a, 0u);
    }
    return -a;
}

static inline int32_t zc_rt_i32_add_chk(int32_t a, int32_t b) {
    int32_t out;
#if defined(__GNUC__) || defined(__clang__)
    /* the CPU's own overflow flag, not a widening and two compares */
    bool over = __builtin_add_overflow(a, b, &out);
#else
    int64_t s = (int64_t)a + (int64_t)b;
    bool over = s < INT32_MIN || s > INT32_MAX;
    out = (int32_t)s;
#endif
    if (ZC_RT_UNLIKELY(over)) {
        zc_rt_trap("signed i32 overflow in +", (uint64_t)(int64_t)a, (uint64_t)(int64_t)b);
    }
    return out;
}

static inline int32_t zc_rt_i32_sub_chk(int32_t a, int32_t b) {
    int32_t out;
#if defined(__GNUC__) || defined(__clang__)
    /* the CPU's own overflow flag, not a widening and two compares */
    bool over = __builtin_sub_overflow(a, b, &out);
#else
    int64_t s = (int64_t)a - (int64_t)b;
    bool over = s < INT32_MIN || s > INT32_MAX;
    out = (int32_t)s;
#endif
    if (ZC_RT_UNLIKELY(over)) {
        zc_rt_trap("signed i32 overflow in -", (uint64_t)(int64_t)a, (uint64_t)(int64_t)b);
    }
    return out;
}

static inline int32_t zc_rt_i32_mul_chk(int32_t a, int32_t b) {
    int32_t out;
#if defined(__GNUC__) || defined(__clang__)
    /* the CPU's own overflow flag, not a widening and two compares */
    bool over = __builtin_mul_overflow(a, b, &out);
#else
    int64_t s = (int64_t)a * (int64_t)b;
    bool over = s < INT32_MIN || s > INT32_MAX;
    out = (int32_t)s;
#endif
    if (ZC_RT_UNLIKELY(over)) {
        zc_rt_trap("signed i32 overflow in *", (uint64_t)(int64_t)a, (uint64_t)(int64_t)b);
    }
    return out;
}

/* Unsigned `/` and `%` wrap nothing, but a zero divisor is C undefined behaviour: trap like signed.
 * A constant divisor folds the test away, so magic-number division is unchanged. */
static inline uint32_t zc_rt_u32_div_chk(uint32_t a, uint32_t b) {
    if (ZC_RT_UNLIKELY(b == 0u)) {
        zc_rt_trap("unsigned division by zero", (uint64_t)a, (uint64_t)b);
    }
    return a / b;
}

static inline uint32_t zc_rt_u32_rem_chk(uint32_t a, uint32_t b) {
    if (ZC_RT_UNLIKELY(b == 0u)) {
        zc_rt_trap("unsigned remainder by zero", (uint64_t)a, (uint64_t)b);
    }
    return a % b;
}

static inline uint64_t zc_rt_u64_div_chk(uint64_t a, uint64_t b) {
    if (ZC_RT_UNLIKELY(b == 0u)) {
        zc_rt_trap("unsigned division by zero", (uint64_t)a, (uint64_t)b);
    }
    return a / b;
}

static inline uint64_t zc_rt_u64_rem_chk(uint64_t a, uint64_t b) {
    if (ZC_RT_UNLIKELY(b == 0u)) {
        zc_rt_trap("unsigned remainder by zero", (uint64_t)a, (uint64_t)b);
    }
    return a % b;
}

/* A count outside 0..width-1 is C undefined behaviour: trap. A negative count becomes a
 * huge unsigned one. A constant or masked count folds the test away. */
static inline uint32_t zc_rt_shamt(uint64_t s, uint32_t width) {
    if (ZC_RT_UNLIKELY(s >= (uint64_t)width)) {
        zc_rt_trap("shift count out of range", s, (uint64_t)width);
    }
    return (uint32_t)s;
}

/* `abs` of the smallest value of a signed type does not fit that type. */
static inline int64_t zc_rt_abs_chk(int64_t x, uint32_t width) {
    if (ZC_RT_UNLIKELY(x == (int64_t)(0u - (UINT64_C(1) << (width - 1u))))) {
        zc_rt_trap("signed integer overflow in abs", (uint64_t)x, (uint64_t)width);
    }
    return x < 0 ? -x : x;
}

static inline int32_t zc_rt_i32_div_chk(int32_t a, int32_t b) {
    if (ZC_RT_UNLIKELY(b == 0)) {
        zc_rt_trap("signed i32 division by zero", (uint64_t)(int64_t)a, (uint64_t)(int64_t)b);
    }
    if (ZC_RT_UNLIKELY(a == INT32_MIN && b == -1)) {
        zc_rt_trap("signed i32 overflow in /", (uint64_t)(int64_t)a, (uint64_t)(int64_t)b);
    }
    return a / b;
}

static inline int32_t zc_rt_i32_rem_chk(int32_t a, int32_t b) {
    if (ZC_RT_UNLIKELY(b == 0)) {
        zc_rt_trap("signed i32 remainder by zero", (uint64_t)(int64_t)a, (uint64_t)(int64_t)b);
    }
    if (ZC_RT_UNLIKELY(a == INT32_MIN && b == -1)) {
        zc_rt_trap("signed i32 overflow in %", (uint64_t)(int64_t)a, (uint64_t)(int64_t)b);
    }
    return a % b;
}

static inline int32_t zc_rt_i32_neg_chk(int32_t a) {
    if (ZC_RT_UNLIKELY(a == INT32_MIN)) {
        zc_rt_trap("signed i32 overflow in unary -", (uint64_t)(int64_t)a, 0u);
    }
    return -a;
}

static inline int64_t zc_rt_iW_check_range(int64_t val, uint32_t width, const char *msg) {
    int64_t min_v = -(int64_t)(1ULL << (width - 1u));
    int64_t max_v = (int64_t)((1ULL << (width - 1u)) - 1ULL);
    if (ZC_RT_UNLIKELY(val < min_v || val > max_v)) {
        zc_rt_trap(msg, (uint64_t)val, (uint64_t)width);
    }
    return val;
}

/* A recursion `return x + f(..)` or `x * f(..)` run as a loop meets its terms in the reverse
 * of the source order. These accumulators keep what is needed to trap exactly when one of
 * the partial results of the source would leave [lo, hi]. */
typedef struct { int64_t hi; uint64_t lo; } zc_rt_wide;
typedef struct { zc_rt_wide sum, min, max; } zc_rt_accsum;

static inline int zc_rt_wide_less(zc_rt_wide a, zc_rt_wide b) {
    return a.hi < b.hi || (a.hi == b.hi && a.lo < b.lo);
}

static inline zc_rt_wide zc_rt_wide_add(zc_rt_wide a, int64_t b) {
    uint64_t lo = a.lo + (uint64_t)b;
    a.hi += (b < 0 ? -1 : 0) + (lo < a.lo ? 1 : 0);
    a.lo = lo;
    return a;
}

static inline zc_rt_wide zc_rt_wide_sub(zc_rt_wide a, zc_rt_wide b) {
    zc_rt_wide r;
    r.hi = a.hi - b.hi - (a.lo < b.lo ? 1 : 0);
    r.lo = a.lo - b.lo;
    return r;
}

static inline void zc_rt_accsum_push(zc_rt_accsum *a, int64_t term) {
    a->sum = zc_rt_wide_add(a->sum, term);
    if (zc_rt_wide_less(a->sum, a->min)) a->min = a->sum;
    if (zc_rt_wide_less(a->max, a->sum)) a->max = a->sum;
}

static inline int64_t zc_rt_accsum_finish(const zc_rt_accsum *a, int64_t base, int64_t lo, int64_t hi) {
    zc_rt_wide total = zc_rt_wide_add(a->sum, base);
    zc_rt_wide zero = {0, 0};
    /* The partial results of the source are `total - p` for every prefix sum p of the loop. */
    if (ZC_RT_UNLIKELY(zc_rt_wide_less(zc_rt_wide_add(zero, hi), zc_rt_wide_sub(total, a->min)) ||
                       zc_rt_wide_less(zc_rt_wide_sub(total, a->max), zc_rt_wide_add(zero, lo)))) {
        zc_rt_trap("signed integer overflow in a recursive sum", (uint64_t)base, total.lo);
    }
    return (int64_t)total.lo;
}

/* `mag` and `neg` describe the product of the terms since the last zero. */
typedef struct { uint64_t mag; int neg, zero, lead_neg; } zc_rt_accprod;

static inline uint64_t zc_rt_sat_mul_mag(uint64_t a, uint64_t b) {
    return b != 0u && a > UINT64_MAX / b ? UINT64_MAX : a * b;
}

static inline void zc_rt_accprod_push(zc_rt_accprod *a, int64_t term) {
    if (term == 0) {
        a->mag = 1u;
        a->neg = 0;
        a->lead_neg = 0;
        a->zero = 1;
        return;
    }
    a->mag = zc_rt_sat_mul_mag(a->mag, term < 0 ? 0u - (uint64_t)term : (uint64_t)term);
    a->neg ^= term < 0;
    if (a->mag == 1u && a->neg) a->lead_neg = 1;
}

static inline int64_t zc_rt_accprod_finish(const zc_rt_accprod *a, int64_t base, int64_t lo, int64_t hi) {
    (void)lo; /* always -hi - 1 */
    if (base == 0) return 0;
    uint64_t mag = zc_rt_sat_mul_mag(a->mag, base < 0 ? 0u - (uint64_t)base : (uint64_t)base);
    int neg = a->neg ^ (base < 0);
    uint64_t top = (uint64_t)hi + 1u;
    if (ZC_RT_UNLIKELY(mag > top || (mag == top && (!neg || a->lead_neg)))) {
        zc_rt_trap("signed integer overflow in a recursive product", (uint64_t)base, mag);
    }
    if (a->zero) return 0;
    return (int64_t)(neg ? 0u - mag : mag);
}

static inline int64_t zc_rt_iW_add_chk(int64_t a, int64_t b, uint32_t width) {
    return zc_rt_iW_check_range(zc_rt_i64_add_chk(a, b), width, "signed narrow overflow in +");
}

static inline int64_t zc_rt_iW_sub_chk(int64_t a, int64_t b, uint32_t width) {
    return zc_rt_iW_check_range(zc_rt_i64_sub_chk(a, b), width, "signed narrow overflow in -");
}

static inline int64_t zc_rt_iW_mul_chk(int64_t a, int64_t b, uint32_t width) {
    return zc_rt_iW_check_range(zc_rt_i64_mul_chk(a, b), width, "signed narrow overflow in *");
}

static inline int64_t zc_rt_iW_div_chk(int64_t a, int64_t b, uint32_t width) {
    return zc_rt_iW_check_range(zc_rt_i64_div_chk(a, b), width, "signed narrow overflow in /");
}

static inline int64_t zc_rt_iW_rem_chk(int64_t a, int64_t b, uint32_t width) {
    return zc_rt_iW_check_range(zc_rt_i64_rem_chk(a, b), width, "signed narrow overflow in %");
}

static inline int64_t zc_rt_iW_neg_chk(int64_t a, uint32_t width) {
    return zc_rt_iW_check_range(zc_rt_i64_neg_chk(a), width, "signed narrow overflow in unary -");
}

static inline ZcRtIdxRange zc_rt_irange_mul_pos(ZcRtIdxRange a, int64_t k) {
    ZcRtIdxRange r = { 0, 0, false };
    if (!a.ok || k <= 0) return r;
    if (zc_rt_i64_mul_pos_ovf(a.lo, k, &r.lo) || zc_rt_i64_mul_pos_ovf(a.hi, k, &r.hi)) return r;
    r.ok = (r.lo <= r.hi);
    return r;
}

static inline ZcRtIdxRange zc_rt_irange_mul(ZcRtIdxRange a, ZcRtIdxRange b) {
    ZcRtIdxRange r = { 0, 0, false };
    if (!a.ok || !b.ok) return r;
    int64_t p0 = 0, p1 = 0, p2 = 0, p3 = 0;
    if (zc_rt_i64_mul_ovf(a.lo, b.lo, &p0) ||
        zc_rt_i64_mul_ovf(a.lo, b.hi, &p1) ||
        zc_rt_i64_mul_ovf(a.hi, b.lo, &p2) ||
        zc_rt_i64_mul_ovf(a.hi, b.hi, &p3)) {
        return r;
    }
    int64_t lo = p0;
    if (p1 < lo) lo = p1;
    if (p2 < lo) lo = p2;
    if (p3 < lo) lo = p3;
    int64_t hi = p0;
    if (p1 > hi) hi = p1;
    if (p2 > hi) hi = p2;
    if (p3 > hi) hi = p3;
    r.lo = lo;
    r.hi = hi;
    r.ok = (lo <= hi);
    return r;
}

static inline bool zc_rt_irange_in_bounds(ZcRtIdxRange r, uint64_t len) {
    return r.ok && r.lo >= 0 && (uint64_t)r.hi < len;
}

/* =========================================================================
 * 6. FBIP Enum Cell Helpers (`ZcFbipSlab` + `ZcReuseTok`) & Aux Tuples
 *    Wave 2 (#27a): Immediate Nullary Tagged Sentinels (0 slab alloc, 0 RC)
 * ========================================================================= */

#define ZC_FBIP_SENTINEL_BIT   0x80000000u
#define ZC_FBIP_SENTINEL_MASK  0x0000FFFFu

static inline uint32_t zc_rt_fbip_sentinel(uint16_t tag) {
    return ZC_FBIP_SENTINEL_BIT | (uint32_t)tag;
}

/* Excludes ZC_IM_NONE (0xFFFFFFFFu), which denotes absent child rather than a tagged sentinel. */
static inline bool zc_rt_fbip_is_sentinel(uint32_t h) {
    return ((h & ZC_FBIP_SENTINEL_BIT) != 0u) && (h != ZC_IM_NONE);
}

static inline uint16_t zc_rt_fbip_sentinel_tag(uint32_t h) {
    return (uint16_t)(h & ZC_FBIP_SENTINEL_MASK);
}

static inline uint16_t zc_rt_fbip_tag(const ZcFbipSlab *s, uint32_t h) {
    if (zc_rt_fbip_is_sentinel(h)) {
        return zc_rt_fbip_sentinel_tag(h);
    }
    return zc_slab_tag(s, h);
}

static inline bool zc_rt_fbip_is_unique(const ZcFbipSlab *s, uint32_t h) {
    if ((h & ZC_FBIP_SENTINEL_BIT) != 0u) {
        return false;
    }
    if (s == NULL || s->buf == NULL || h >= s->capacity) {
        return false;
    }
    return zc_slab_rc(s, h) == 1u;
}

static inline uint32_t zc_rt_fbip_alloc(
    ZcFbipSlab *s,
    uint16_t tag,
    int64_t val,
    uint32_t left,
    uint32_t right
) {
    uint32_t idx = ZC_IM_NONE;
    bool left_sent  = zc_rt_fbip_is_sentinel(left);
    bool right_sent = zc_rt_fbip_is_sentinel(right);
    uint32_t alloc_left  = left_sent  ? ZC_IM_NONE : left;
    uint32_t alloc_right = right_sent ? ZC_IM_NONE : right;
    ZcImStatus st = zc_fbip_alloc_cell(s, (uint16_t)ZC_IM_CELL_BYTES, tag, val, alloc_left, alloc_right, &idx);
    if (st != ZC_IM_OK) {
        zc_rt_trap("fbip_alloc failed", (uint64_t)st, (uint64_t)tag);
    }
    if (left_sent) {
        zc_im_store_u32(s->buf, (size_t)idx * ZC_IM_CELL_BYTES + 8u, left);
    }
    if (right_sent) {
        zc_im_store_u32(s->buf, (size_t)idx * ZC_IM_CELL_BYTES + 12u, right);
    }
    return idx;
}

static inline void zc_rt_fbip_inc_rc(ZcFbipSlab *s, uint32_t idx) {
    /* 1-branch fast path for both nullary sentinels and ZC_IM_NONE: 0 slab traffic. */
    if ((idx & ZC_FBIP_SENTINEL_BIT) != 0u) return;
    ZcImStatus st = zc_fbip_inc_rc(s, idx);
    if (st != ZC_IM_OK) {
        zc_rt_trap("fbip_inc_rc failed", (uint64_t)st, (uint64_t)idx);
    }
}

static inline void zc_rt_fbip_retain(ZcFbipSlab *s, uint32_t h) {
    if ((h & ZC_FBIP_SENTINEL_BIT) != 0u) return;
    zc_rt_fbip_inc_rc(s, h);
}

static inline bool zc_rt_fbip_drop_or_reuse(
    ZcFbipSlab *s,
    uint32_t idx,
    ZcReuseTok *out_tok
) {
    if (zc_rt_fbip_is_sentinel(idx)) {
        if (out_tok != NULL) {
            out_tok->addr = ZC_IM_NONE;
            out_tok->tok_size = 0u;
            out_tok->valid = false;
        }
        return false;
    }
    ZcImStatus st = zc_fbip_try_drop_reuse(s, idx, out_tok);
    if (st == ZC_IM_OK) {
        return true;
    }
    if (st == ZC_IM_ERR_SHARED_ALIAS) {
        return false;
    }
    zc_rt_trap("fbip_drop_or_reuse failed", (uint64_t)st, (uint64_t)idx);
}

static inline void zc_rt_fbip_drop(ZcFbipSlab *s, uint32_t idx) {
    /* 1-branch fast path for both nullary sentinels and ZC_IM_NONE: 0 slab traffic. */
    if ((idx & ZC_FBIP_SENTINEL_BIT) != 0u) return;
    ZcReuseTok tok = {0};
    (void)zc_rt_fbip_drop_or_reuse(s, idx, &tok);
}

static inline void zc_rt_fbip_release(ZcFbipSlab *s, uint32_t h) {
    if ((h & ZC_FBIP_SENTINEL_BIT) != 0u) return;
    zc_rt_fbip_drop(s, h);
}

static inline uint32_t zc_rt_fbip_reuse_write(
    ZcFbipSlab *s,
    ZcReuseTok *tok,
    uint16_t tag,
    int64_t val,
    uint32_t left,
    uint32_t right
) {
    if (tok != NULL && tok->valid) {
        uint32_t addr = tok->addr;
        bool left_sent  = zc_rt_fbip_is_sentinel(left);
        bool right_sent = zc_rt_fbip_is_sentinel(right);
        uint32_t wr_left  = left_sent  ? ZC_IM_NONE : left;
        uint32_t wr_right = right_sent ? ZC_IM_NONE : right;
        ZcImStatus st = zc_fbip_reuse_overwrite(
            s, tok, (uint16_t)ZC_IM_CELL_BYTES, tag, val, wr_left, wr_right);
        if (st != ZC_IM_OK) {
            zc_rt_trap("fbip_reuse_write overwrite failed", (uint64_t)st, (uint64_t)addr);
        }
        if (left_sent) {
            zc_im_store_u32(s->buf, (size_t)addr * ZC_IM_CELL_BYTES + 8u, left);
        }
        if (right_sent) {
            zc_im_store_u32(s->buf, (size_t)addr * ZC_IM_CELL_BYTES + 12u, right);
        }
        return addr;
    }
    if (tok != NULL && tok->addr != ZC_IM_NONE) {
        zc_rt_trap("fbip_reuse_write double reuse", (uint64_t)tok->addr, (uint64_t)tag);
    }
    return zc_rt_fbip_alloc(s, tag, val, left, right);
}

/* Auxiliary scalar-tuple slot pool over ZcRegionStack (for FBIP variants with > 1 scalar field) */
typedef struct {
    ZcRegionStack *rs;
    ZcDpsCursor    cur;
    uint32_t       fields_per_slot;
    uint32_t       count;
    uint32_t       cap;
} ZcRtAuxRstackPool;

static inline void zc_rt_aux_rstack_init(
    ZcRtAuxRstackPool *p,
    ZcRegionStack *rs,
    uint32_t region_id,
    uint32_t cap_slots,
    uint32_t fields_per_slot
) {
    if (!p || !rs || fields_per_slot == 0u) {
        zc_rt_trap("aux_rstack_init invalid arg", (uint64_t)cap_slots, (uint64_t)fields_per_slot);
    }
    uint64_t raw_req = (uint64_t)cap_slots * (uint64_t)fields_per_slot * sizeof(int64_t);
    if (raw_req > (uint64_t)UINT32_MAX - 31ULL) {
        zc_rt_trap("aux_rstack_init byte overflow", raw_req, 0u);
    }
    uint64_t req = zc_rt_align32_u64(raw_req);
    memset(p, 0, sizeof(*p));
    ZcRdStatus st = zc_rstack_alloc_cursor(rs, region_id, (uint32_t)req, &p->cur);
    if (st != ZC_RD_OK) {
        zc_rt_trap("aux_rstack_init alloc failed", (uint64_t)(int64_t)st, req);
    }
    p->rs              = rs;
    p->fields_per_slot = fields_per_slot;
    p->count           = 0u;
    p->cap             = cap_slots;
}

static inline void zc_rt_aux_rstack_write(
    ZcRtAuxRstackPool *p,
    uint32_t slot_idx,
    const int64_t *fields,
    uint32_t nfields
) {
    if (!p || !p->rs || !fields || nfields > p->fields_per_slot) {
        zc_rt_trap("aux_rstack_write invalid arg", (uint64_t)slot_idx, (uint64_t)nfields);
    }
    ZcRdStatus st = zc_dps_validate_cursor(p->rs, &p->cur);
    if (st != ZC_RD_OK || slot_idx >= p->count) {
        zc_rt_trap("aux_rstack_write OOB/stale", (uint64_t)slot_idx, (uint64_t)p->count);
    }
    size_t base = (size_t)p->rs->frames[p->cur.region].base_off +
                  (size_t)p->cur.start_off +
                  (size_t)slot_idx * (size_t)p->fields_per_slot * sizeof(int64_t);
    if (nfields > 0u) {
        memcpy(p->rs->buf + base, fields, (size_t)nfields * sizeof(int64_t));
    }
}

static inline uint32_t zc_rt_aux_rstack_alloc(
    ZcRtAuxRstackPool *p,
    const int64_t *fields,
    uint32_t nfields
) {
    if (!p || !p->rs || nfields > p->fields_per_slot) {
        zc_rt_trap("aux_rstack_alloc invalid arg", (uint64_t)nfields, 0u);
    }
    ZcRdStatus st = zc_dps_validate_cursor(p->rs, &p->cur);
    if (st != ZC_RD_OK || p->count >= p->cap) {
        zc_rt_trap("aux_rstack_alloc overflow", (uint64_t)p->count, (uint64_t)p->cap);
    }
    uint32_t slot = p->count++;
    p->cur.cur_off = p->cur.start_off + p->count * p->fields_per_slot * (uint32_t)sizeof(int64_t);
    if (fields && nfields > 0u) {
        zc_rt_aux_rstack_write(p, slot, fields, nfields);
    }
    return slot;
}

static inline void zc_rt_aux_rstack_read(
    const ZcRtAuxRstackPool *p,
    uint32_t slot_idx,
    int64_t *out_fields,
    uint32_t nfields
) {
    if (!p || !p->rs || !out_fields || nfields > p->fields_per_slot || slot_idx >= p->count) {
        zc_rt_trap("aux_rstack_read OOB", (uint64_t)slot_idx, (uint64_t)(p ? p->count : 0u));
    }
    size_t base = (size_t)p->rs->frames[p->cur.region].base_off +
                  (size_t)p->cur.start_off +
                  (size_t)slot_idx * (size_t)p->fields_per_slot * sizeof(int64_t);
    if (nfields > 0u) {
        memcpy(out_fields, p->rs->buf + base, (size_t)nfields * sizeof(int64_t));
    }
}

static inline int64_t zc_rt_aux_rstack_get(
    const ZcRtAuxRstackPool *p,
    uint32_t slot_idx,
    uint32_t field_idx
) {
    if (!p || !p->rs || field_idx >= p->fields_per_slot || slot_idx >= p->count) {
        zc_rt_trap("aux_rstack_get OOB", (uint64_t)slot_idx, (uint64_t)field_idx);
    }
    size_t off = (size_t)p->rs->frames[p->cur.region].base_off +
                 (size_t)p->cur.start_off +
                 ((size_t)slot_idx * (size_t)p->fields_per_slot + (size_t)field_idx) * sizeof(int64_t);
    int64_t v = 0;
    memcpy(&v, p->rs->buf + off, sizeof(v));
    return v;
}

static inline void zc_rt_aux_rstack_seal(ZcRtAuxRstackPool *p) {
    if (!p || !p->rs) return;
    if (p->cur.active) {
        ZcPackedSlice dummy = {0};
        ZcRdStatus st = zc_dps_seal(p->rs, &p->cur, &dummy);
        if (st != ZC_RD_OK) {
            zc_rt_trap("aux_rstack_seal failed", (uint64_t)(int64_t)st, 0u);
        }
    }
}

/* Auxiliary scalar-tuple slot pool over ZcBipolarStack */
typedef struct {
    ZcBipolarStack *bs;
    ZcBipHandle     h;
    uint32_t        fields_per_slot;
    uint32_t        count;
    uint32_t        cap;
    bool            live;
} ZcRtAuxBipPool;

static inline void zc_rt_aux_bip_init_side(
    ZcRtAuxBipPool *p,
    ZcBipolarStack *bs,
    ZcBipSide side,
    uint32_t id,
    uint32_t cap_slots,
    uint32_t fields_per_slot,
    uint32_t birth,
    uint32_t death
) {
    if (!p || !bs || fields_per_slot == 0u) {
        zc_rt_trap("aux_bip_init invalid arg", (uint64_t)cap_slots, (uint64_t)fields_per_slot);
    }
    uint64_t raw_req = (uint64_t)cap_slots * (uint64_t)fields_per_slot * sizeof(int64_t);
    if (raw_req > (uint64_t)INT32_MAX - 31ULL) {
        zc_rt_trap("aux_bip_init byte overflow", raw_req, 0u);
    }
    uint64_t req = zc_rt_align32_u64(raw_req);
    memset(p, 0, sizeof(*p));
    ZcB6Status st = (side == ZC_BIP_LEFT)
        ? zc_bip_push_left(bs, id, (uint32_t)req, birth, death, NULL, &p->h)
        : zc_bip_push_right(bs, id, (uint32_t)req, birth, death, NULL, &p->h);
    if (st != ZC_B6_OK) {
        zc_rt_trap("aux_bip_init push failed", (uint64_t)st, req);
    }
    p->bs              = bs;
    p->fields_per_slot = fields_per_slot;
    p->count           = 0u;
    p->cap             = cap_slots;
    p->live            = true;
}

static inline void zc_rt_aux_bip_write(
    ZcRtAuxBipPool *p,
    uint32_t slot_idx,
    const int64_t *fields,
    uint32_t nfields
) {
    if (!p || !p->live || !p->bs || !fields ||
        nfields > p->fields_per_slot || slot_idx >= p->count) {
        zc_rt_trap("aux_bip_write OOB", (uint64_t)slot_idx, (uint64_t)nfields);
    }
    size_t off = (size_t)(uint32_t)p->h.off +
                 (size_t)slot_idx * (size_t)p->fields_per_slot * sizeof(int64_t);
    if (nfields > 0u) {
        memcpy(p->bs->buf + off, fields, (size_t)nfields * sizeof(int64_t));
    }
}

static inline uint32_t zc_rt_aux_bip_alloc(
    ZcRtAuxBipPool *p,
    const int64_t *fields,
    uint32_t nfields
) {
    if (!p || !p->live || !p->bs || nfields > p->fields_per_slot || p->count >= p->cap) {
        zc_rt_trap("aux_bip_alloc overflow", (uint64_t)(p ? p->count : 0u), (uint64_t)(p ? p->cap : 0u));
    }
    uint32_t slot = p->count++;
    if (fields && nfields > 0u) {
        zc_rt_aux_bip_write(p, slot, fields, nfields);
    }
    return slot;
}

static inline void zc_rt_aux_bip_read(
    const ZcRtAuxBipPool *p,
    uint32_t slot_idx,
    int64_t *out_fields,
    uint32_t nfields
) {
    if (!p || !p->live || !p->bs || !out_fields ||
        nfields > p->fields_per_slot || slot_idx >= p->count) {
        zc_rt_trap("aux_bip_read OOB", (uint64_t)slot_idx, (uint64_t)(p ? p->count : 0u));
    }
    size_t off = (size_t)(uint32_t)p->h.off +
                 (size_t)slot_idx * (size_t)p->fields_per_slot * sizeof(int64_t);
    if (nfields > 0u) {
        memcpy(out_fields, p->bs->buf + off, (size_t)nfields * sizeof(int64_t));
    }
}

static inline int64_t zc_rt_aux_bip_get(
    const ZcRtAuxBipPool *p,
    uint32_t slot_idx,
    uint32_t field_idx
) {
    if (!p || !p->live || !p->bs || field_idx >= p->fields_per_slot || slot_idx >= p->count) {
        zc_rt_trap("aux_bip_get OOB", (uint64_t)slot_idx, (uint64_t)field_idx);
    }
    size_t off = (size_t)(uint32_t)p->h.off +
                 ((size_t)slot_idx * (size_t)p->fields_per_slot + (size_t)field_idx) * sizeof(int64_t);
    int64_t v = 0;
    memcpy(&v, p->bs->buf + off, sizeof(v));
    return v;
}

static inline void zc_rt_aux_bip_side_pop(ZcRtAuxBipPool *p) {
    if (!p || !p->live || !p->bs) return;
    uint32_t pid = 0u;
    ZcB6Status st = (p->h.side == ZC_BIP_LEFT)
        ? zc_bip_pop_left(p->bs, &pid)
        : zc_bip_pop_right(p->bs, &pid);
    if (st != ZC_B6_OK || pid != p->h.id) {
        zc_rt_trap("aux_bip_side_pop LIFO mismatch", (uint64_t)pid, (uint64_t)p->h.id);
    }
    p->live = false;
}

#if ZC_RT_HAVE_STRUCTURED_CONCURRENCY
/* =========================================================================
 * 7. Zero-Copy Channel Helpers (SPSC Scalar/Composite & MPSC Scalar/Composite)
 * ========================================================================= */

/* --- 7A. SPSC Scalar u64 Fast-Path --- */

static inline bool zc_rt_spsc_try_send_u64(ZcSpscChan *ch, uint64_t val) {
    ZcConcStatus st = zc_spsc_try_push_u64(ch, val);
    if (st == ZC_CONC_OK) return true;
    if (st == ZC_CONC_ERR_FULL) return false;
    zc_rt_trap("spsc_try_send_u64 failed", (uint64_t)(int64_t)st, 0u);
}

static inline void zc_rt_spsc_send_u64(ZcSpscChan *ch, uint64_t val) {
    while (!zc_rt_spsc_try_send_u64(ch, val)) {
        zc_rt_yield();
    }
}

static inline bool zc_rt_spsc_try_recv_u64(ZcSpscChan *ch, uint64_t *out_val) {
    ZcConcStatus st = zc_spsc_try_pop_u64(ch, out_val);
    if (st == ZC_CONC_OK) return true;
    if (st == ZC_CONC_ERR_EMPTY) return false;
    zc_rt_trap("spsc_try_recv_u64 failed", (uint64_t)(int64_t)st, 0u);
}

static inline uint64_t zc_rt_spsc_recv_u64(ZcSpscChan *ch) {
    uint64_t v = 0u;
    while (!zc_rt_spsc_try_recv_u64(ch, &v)) {
        zc_rt_yield();
    }
    return v;
}

/* Scalar pipes of ZC programs (`ZcSpscSlotChan`). */
static inline bool zc_rt_slot_try_send_u64(ZcSpscSlotChan *ch, uint64_t val) {
    ZcConcStatus st = zc_spsc_slot_try_push(ch, val);
    if (st == ZC_CONC_OK) return true;
    if (st == ZC_CONC_ERR_FULL) return false;
    zc_rt_trap("spsc_try_send_u64 failed", (uint64_t)(int64_t)st, 0u);
}

static inline void zc_rt_slot_send_u64(ZcSpscSlotChan *ch, uint64_t val) {
    while (!zc_rt_slot_try_send_u64(ch, val)) {
        zc_rt_yield();
    }
}

static inline bool zc_rt_slot_try_recv_u64(ZcSpscSlotChan *ch, uint64_t *out_val) {
    ZcConcStatus st = zc_spsc_slot_try_pop(ch, out_val);
    if (st == ZC_CONC_OK) return true;
    if (st == ZC_CONC_ERR_EMPTY) return false;
    zc_rt_trap("spsc_try_recv_u64 failed", (uint64_t)(int64_t)st, 0u);
}

static inline uint64_t zc_rt_slot_recv_u64(ZcSpscSlotChan *ch) {
    uint64_t v = 0u;
    while (!zc_rt_slot_try_recv_u64(ch, &v)) {
        zc_rt_yield();
    }
    return v;
}

/* --- 7B. SPSC Composite (<= 4096 B) via ZcPingPongPool + ZcOwnedExtent --- */

static inline void zc_rt_pp_unalloc_local(
    ZcPingPongPool *pool,
    uint32_t pid,
    ZcOwnedExtent *ext
) {
    if (!pool || !ext || pid >= pool->num_producers || pool->pages_per_prod == 0u) {
        zc_rt_trap("pp_unalloc_local invalid arg", (uint64_t)pid, 0u);
    }
    uint32_t local = (uint32_t)ext->ext.page_id % pool->pages_per_prod;
    ZcPpShard *sh = &pool->shards[pid];
    if (sh->free_top >= ZC_PP_MAX_SHARD_PAGES) {
        zc_rt_trap("pp_unalloc_local shard full", (uint64_t)pid, (uint64_t)sh->free_top);
    }
    sh->local_state[local] = ZC_PP_LOC_FREE;
    sh->free_stack[sh->free_top++] = ext->ext.page_id;
    ext->active = 0u;
}

static inline bool zc_rt_spsc_try_send_bytes(
    ZcSpscChan *ch,
    ZcPingPongPool *pool,
    const void *data,
    uint16_t len
) {
    if (!ch || !pool || !data || len == 0u || len > ZCRUDP_PAGE_SIZE) {
        zc_rt_trap("spsc_try_send_bytes invalid arg", (uint64_t)len, (uint64_t)ZCRUDP_PAGE_SIZE);
    }
    ZcOwnedExtent ext = {0};
    ZcConcStatus st = zc_pp_alloc(pool, 0u, len, &ext);
    if (st == ZC_CONC_ERR_EMPTY || st == ZC_CONC_ERR_DMA_PINNED) {
        return false;
    }
    if (st != ZC_CONC_OK) {
        zc_rt_trap("spsc_try_send_bytes pp_alloc failed", (uint64_t)(int64_t)st, (uint64_t)len);
    }
    uint8_t *pg = zc_pp_page_ptr(pool, ext.ext.page_id);
    if (!pg) {
        zc_rt_trap("spsc_try_send_bytes null page", (uint64_t)ext.ext.page_id, 0u);
    }
    memcpy(pg + ext.ext.offset, data, (size_t)len);
    st = zc_spsc_try_push(ch, &ext);
    if (st == ZC_CONC_OK) return true;
    if (st == ZC_CONC_ERR_FULL) {
        /* Return page locally to producer-private shard 0 (zero race on ret_rings[0]) */
        zc_rt_pp_unalloc_local(pool, 0u, &ext);
        return false;
    }
    zc_rt_trap("spsc_try_send_bytes push failed", (uint64_t)(int64_t)st, 0u);
}

static inline void zc_rt_spsc_send_bytes(
    ZcSpscChan *ch,
    ZcPingPongPool *pool,
    const void *data,
    uint16_t len
) {
    while (!zc_rt_spsc_try_send_bytes(ch, pool, data, len)) {
        zc_rt_yield();
    }
}

static inline bool zc_rt_spsc_try_recv_bytes(
    ZcSpscChan *ch,
    ZcPingPongPool *pool,
    void *out_data,
    uint16_t max_len,
    uint16_t *out_len
) {
    if (!ch || !pool || !out_data) {
        zc_rt_trap("spsc_try_recv_bytes invalid arg", (uint64_t)max_len, 0u);
    }
    ZcOwnedExtent ext = {0};
    ZcConcStatus st = zc_spsc_try_pop(ch, &ext);
    if (st == ZC_CONC_ERR_EMPTY) return false;
    if (st != ZC_CONC_OK) {
        zc_rt_trap("spsc_try_recv_bytes pop failed", (uint64_t)(int64_t)st, 0u);
    }
    if (ext.ext.len > max_len) {
        zc_rt_trap("spsc_try_recv_bytes len > max_len", (uint64_t)ext.ext.len, (uint64_t)max_len);
    }
    const uint8_t *pg = zc_pp_page_ptr(pool, ext.ext.page_id);
    if (!pg) {
        zc_rt_trap("spsc_try_recv_bytes null page", (uint64_t)ext.ext.page_id, 0u);
    }
    memcpy(out_data, pg + ext.ext.offset, (size_t)ext.ext.len);
    if (out_len) *out_len = ext.ext.len;
    ZcConcStatus rst = zc_pp_return(pool, &ext);
    if (rst != ZC_CONC_OK) {
        zc_rt_trap("spsc_try_recv_bytes pp_return failed", (uint64_t)(int64_t)rst, 0u);
    }
    return true;
}

static inline uint16_t zc_rt_spsc_recv_bytes(
    ZcSpscChan *ch,
    ZcPingPongPool *pool,
    void *out_data,
    uint16_t max_len
) {
    uint16_t n = 0u;
    while (!zc_rt_spsc_try_recv_bytes(ch, pool, out_data, max_len, &n)) {
        zc_rt_yield();
    }
    return n;
}

/* --- 7C. MPSC Scalar u64 Fast-Path (`ZcMpscWfChan`) --- */

static inline bool zc_rt_mpsc_try_send_u64(ZcMpscWfChan *m, uint32_t pid, uint64_t val) {
    if (!m || pid >= m->num_producers) {
        zc_rt_trap("mpsc_try_send_u64 invalid pid", (uint64_t)pid, 0u);
    }
    return zc_rt_spsc_try_send_u64(&m->lanes[pid], val);
}

static inline void zc_rt_mpsc_send_u64(ZcMpscWfChan *m, uint32_t pid, uint64_t val) {
    while (!zc_rt_mpsc_try_send_u64(m, pid, val)) {
        zc_rt_yield();
    }
}

static inline bool zc_rt_mpsc_try_recv_u64(
    ZcMpscWfChan *m,
    uint32_t *out_pid,
    uint64_t *out_val
) {
    if (!m || !out_val || m->num_producers == 0u) {
        zc_rt_trap("mpsc_try_recv_u64 invalid arg", 0u, 0u);
    }
    uint32_t P     = m->num_producers;
    uint32_t start = m->rr_cursor;
    for (uint32_t k = 0u; k < P; ++k) {
        uint32_t pid = (start + k) % P;
        if (zc_rt_spsc_try_recv_u64(&m->lanes[pid], out_val)) {
            m->rr_cursor = (pid + 1u) % P;
            if (out_pid) *out_pid = pid;
            return true;
        }
    }
    return false;
}

static inline uint64_t zc_rt_mpsc_recv_u64(ZcMpscWfChan *m, uint32_t *out_pid) {
    uint64_t v = 0u;
    while (!zc_rt_mpsc_try_recv_u64(m, out_pid, &v)) {
        zc_rt_yield();
    }
    return v;
}

/* --- 7D. MPSC Composite (<= 4096 B) via ZcMpscWfChan + ZcPingPongPool + ZcOwnedExtent --- */

static inline bool zc_rt_mpsc_try_send_bytes(
    ZcMpscWfChan *m,
    ZcPingPongPool *pool,
    uint32_t pid,
    const void *data,
    uint16_t len
) {
    if (!m || !pool || !data || pid >= m->num_producers || len == 0u || len > ZCRUDP_PAGE_SIZE) {
        zc_rt_trap("mpsc_try_send_bytes invalid arg", (uint64_t)pid, (uint64_t)len);
    }
    ZcOwnedExtent ext = {0};
    ZcConcStatus st = zc_pp_alloc(pool, pid, len, &ext);
    if (st == ZC_CONC_ERR_EMPTY || st == ZC_CONC_ERR_DMA_PINNED) {
        return false;
    }
    if (st != ZC_CONC_OK) {
        zc_rt_trap("mpsc_try_send_bytes pp_alloc failed", (uint64_t)(int64_t)st, (uint64_t)pid);
    }
    uint8_t *pg = zc_pp_page_ptr(pool, ext.ext.page_id);
    if (!pg) {
        zc_rt_trap("mpsc_try_send_bytes null page", (uint64_t)ext.ext.page_id, 0u);
    }
    memcpy(pg + ext.ext.offset, data, (size_t)len);
    st = zc_mpsc_wf_try_push(m, pid, &ext);
    if (st == ZC_CONC_OK) return true;
    if (st == ZC_CONC_ERR_FULL) {
        /* Return page locally to producer-private shard pid (zero race on ret_rings[pid]) */
        zc_rt_pp_unalloc_local(pool, pid, &ext);
        return false;
    }
    zc_rt_trap("mpsc_try_send_bytes push failed", (uint64_t)(int64_t)st, (uint64_t)pid);
}

static inline void zc_rt_mpsc_send_bytes(
    ZcMpscWfChan *m,
    ZcPingPongPool *pool,
    uint32_t pid,
    const void *data,
    uint16_t len
) {
    while (!zc_rt_mpsc_try_send_bytes(m, pool, pid, data, len)) {
        zc_rt_yield();
    }
}

static inline bool zc_rt_mpsc_try_recv_bytes(
    ZcMpscWfChan *m,
    ZcPingPongPool *pool,
    uint32_t *out_pid,
    void *out_data,
    uint16_t max_len,
    uint16_t *out_len
) {
    if (!m || !pool || !out_data) {
        zc_rt_trap("mpsc_try_recv_bytes invalid arg", (uint64_t)max_len, 0u);
    }
    ZcOwnedExtent ext = {0};
    ZcConcStatus st = zc_mpsc_wf_try_pop(m, out_pid, &ext);
    if (st == ZC_CONC_ERR_EMPTY) return false;
    if (st != ZC_CONC_OK) {
        zc_rt_trap("mpsc_try_recv_bytes pop failed", (uint64_t)(int64_t)st, 0u);
    }
    if (ext.ext.len > max_len) {
        zc_rt_trap("mpsc_try_recv_bytes len > max_len", (uint64_t)ext.ext.len, (uint64_t)max_len);
    }
    const uint8_t *pg = zc_pp_page_ptr(pool, ext.ext.page_id);
    if (!pg) {
        zc_rt_trap("mpsc_try_recv_bytes null page", (uint64_t)ext.ext.page_id, 0u);
    }
    memcpy(out_data, pg + ext.ext.offset, (size_t)ext.ext.len);
    if (out_len) *out_len = ext.ext.len;
    ZcConcStatus rst = zc_pp_return(pool, &ext);
    if (rst != ZC_CONC_OK) {
        zc_rt_trap("mpsc_try_recv_bytes pp_return failed", (uint64_t)(int64_t)rst, 0u);
    }
    return true;
}

static inline uint16_t zc_rt_mpsc_recv_bytes(
    ZcMpscWfChan *m,
    ZcPingPongPool *pool,
    uint32_t *out_pid,
    void *out_data,
    uint16_t max_len
) {
    uint16_t n = 0u;
    while (!zc_rt_mpsc_try_recv_bytes(m, pool, out_pid, out_data, max_len, &n)) {
        zc_rt_yield();
    }
    return n;
}

/* =========================================================================
 * 8. Structured Fork-Join Wrappers (`ZcFjPool`, `ZcParWriteView`, `ZcParReadView`)
 * ========================================================================= */

static inline void zc_rt_fj_pool_init(ZcFjPool *pool, uint32_t num_workers) {
    ZcConcStatus st = zc_fj_pool_init(pool, num_workers);
    if (st != ZC_CONC_OK) {
        zc_rt_trap("fj_pool_init failed", (uint64_t)(int64_t)st, (uint64_t)num_workers);
    }
}

static inline void zc_rt_fj_pool_destroy(ZcFjPool *pool) {
    zc_fj_pool_destroy(pool);
}

static inline ZcPackedSlice zc_rt_rstack_push_bytes_slice(
    ZcRegionStack *rs,
    uint32_t region_id,
    const void *data,
    uint32_t len_bytes
) {
    if (!rs || (len_bytes > 0u && !data)) {
        zc_rt_trap("rstack_push_bytes_slice invalid arg", (uint64_t)region_id, (uint64_t)len_bytes);
    }
    if (len_bytes > UINT32_MAX - 31u) {
        zc_rt_trap("rstack_push_bytes_slice byte overflow", (uint64_t)region_id, (uint64_t)len_bytes);
    }
    uint32_t alloc_bytes = (uint32_t)zc_rt_align32_u64((uint64_t)len_bytes);
    ZcDpsCursor cur = {0};
    ZcRdStatus st = zc_rstack_alloc_cursor(rs, region_id, alloc_bytes, &cur);
    if (st != ZC_RD_OK) {
        zc_rt_trap("rstack_push_bytes_slice alloc failed", (uint64_t)(int64_t)st, (uint64_t)len_bytes);
    }
    if (len_bytes > 0u) {
        size_t abs_off = (size_t)rs->frames[cur.region].base_off + (size_t)cur.start_off;
        memcpy(rs->buf + abs_off, data, (size_t)len_bytes);
        cur.cur_off = cur.start_off + len_bytes;
    }
    ZcPackedSlice slice = {0};
    st = zc_dps_seal(rs, &cur, &slice);
    if (st != ZC_RD_OK) {
        zc_rt_trap("rstack_push_bytes_slice seal failed", (uint64_t)(int64_t)st, 0u);
    }
    return slice;
}

static inline void zc_rt_fj_parallel(
    ZcFjPool *pool,
    ZcRegionStack *rs,
    ZcDpsCursor *parent_cur,
    uint32_t left_bytes,
    bool has_shared,
    ZcPackedSlice shared_sealed,
    ZcFjBranchFn fn_l,
    void *ctx_l,
    ZcFjBranchFn fn_r,
    void *ctx_r,
    ZcDpsCursor *out_l,
    ZcDpsCursor *out_r
) {
    ZcConcStatus st = zc_fj_parallel(
        pool, rs, parent_cur, left_bytes, has_shared, shared_sealed,
        fn_l, ctx_l, fn_r, ctx_r, out_l, out_r);
    if (st != ZC_CONC_OK) {
        zc_rt_trap("fj_parallel failed", (uint64_t)(int64_t)st, (uint64_t)left_bytes);
    }
}

static inline void zc_rt_fj_run_pair(
    ZcFjPool *pool,
    ZcRegionStack *rs,
    uint32_t region_id,
    uint32_t left_bytes,
    uint32_t right_bytes,
    bool has_shared,
    ZcPackedSlice shared_sealed,
    ZcFjBranchFn fn_l,
    void *ctx_l,
    ZcFjBranchFn fn_r,
    void *ctx_r
) {
    uint64_t raw_total = (uint64_t)left_bytes + (uint64_t)right_bytes;
    if (raw_total > (uint64_t)UINT32_MAX - 31ULL) {
        zc_rt_trap("fj_run_pair byte overflow", (uint64_t)left_bytes, (uint64_t)right_bytes);
    }
    uint64_t total = zc_rt_align32_u64(raw_total);
    ZcDpsCursor parent_cur = {0}, out_l = {0}, out_r = {0};
    ZcRdStatus rst = zc_rstack_alloc_cursor(rs, region_id, (uint32_t)total, &parent_cur);
    if (rst != ZC_RD_OK) {
        zc_rt_trap("fj_run_pair alloc_cursor failed", (uint64_t)(int64_t)rst, total);
    }
    ZcConcStatus cst = zc_fj_parallel(
        pool, rs, &parent_cur, left_bytes, has_shared, shared_sealed,
        fn_l, ctx_l, fn_r, ctx_r, &out_l, &out_r);
    ZcPackedSlice sl_l = {0}, sl_r = {0};
    if (out_l.active) (void)zc_dps_seal(rs, &out_l, &sl_l);
    if (out_r.active) (void)zc_dps_seal(rs, &out_r, &sl_r);
    if (cst != ZC_CONC_OK) {
        zc_rt_trap("fj_run_pair parallel failed", (uint64_t)(int64_t)cst, total);
    }
}

static inline void zc_rt_par_write_bytes(ZcParWriteView *v, const void *src, size_t len) {
    if (!v || !v->buf || (len > 0u && !src)) {
        zc_rt_trap("par_write_bytes invalid arg", (uint64_t)len, 0u);
    }
    if (v->abs_lim - v->abs_cur < len) {
        zc_rt_trap("par_write_bytes overflow", (uint64_t)len, (uint64_t)(v->abs_lim - v->abs_cur));
    }
    if (len > 0u) {
        memcpy(v->buf + v->abs_cur, src, len);
        v->abs_cur += len;
    }
}

static inline void zc_rt_par_read_bytes(
    const ZcParReadView *v,
    size_t rel_off,
    void *dst,
    size_t len
) {
    if (!v || !v->valid || !v->buf || (len > 0u && !dst)) {
        zc_rt_trap("par_read_bytes invalid arg", (uint64_t)rel_off, (uint64_t)len);
    }
    if (rel_off > v->len_bytes || v->len_bytes - rel_off < len) {
        zc_rt_trap("par_read_bytes OOB", (uint64_t)rel_off, (uint64_t)v->len_bytes);
    }
    if (len > 0u) {
        memcpy(dst, v->buf + v->abs_start + rel_off, len);
    }
}

static inline void zc_rt_par_write_u32(ZcParWriteView *v, uint32_t val) {
    ZcConcStatus st = zc_par_write_u32(v, val);
    if (st != ZC_CONC_OK) {
        zc_rt_trap("par_write_u32 failed", (uint64_t)(int64_t)st, 0u);
    }
}

static inline void zc_rt_par_write_i64(ZcParWriteView *v, int64_t val) {
    ZcConcStatus st = zc_par_write_i64(v, val);
    if (st != ZC_CONC_OK) {
        zc_rt_trap("par_write_i64 failed", (uint64_t)(int64_t)st, 0u);
    }
}

static inline uint32_t zc_rt_par_read_u32(const ZcParReadView *v, uint32_t rel_off) {
    uint32_t out = 0u;
    ZcConcStatus st = zc_par_read_u32(v, rel_off, &out);
    if (st != ZC_CONC_OK) {
        zc_rt_trap("par_read_u32 failed", (uint64_t)(int64_t)st, (uint64_t)rel_off);
    }
    return out;
}

static inline int64_t zc_rt_par_read_i64(const ZcParReadView *v, uint32_t rel_off) {
    int64_t out = 0;
    ZcConcStatus st = zc_par_read_i64(v, rel_off, &out);
    if (st != ZC_CONC_OK) {
        zc_rt_trap("par_read_i64 failed", (uint64_t)(int64_t)st, (uint64_t)rel_off);
    }
    return out;
}
#endif /* ZC_RT_HAVE_STRUCTURED_CONCURRENCY */

/* =========================================================================
 * 9. Portable First-Class 128-Bit SIMD Value Types (NEON / SSE / ISO C11)
 * ========================================================================= */

#if defined(ZC_RT_SIMD_NEON)

typedef struct { _Alignas(16) uint8x16_t  v; } zc_u8x16;
typedef struct { _Alignas(16) int32x4_t   v; } zc_i32x4;
typedef struct { _Alignas(16) uint32x4_t  v; } zc_u32x4;
typedef struct { _Alignas(16) float32x4_t v; } zc_f32x4;

static inline zc_u8x16 zc_rt_u8x16_splat(uint8_t b) {
    zc_u8x16 r; r.v = vdupq_n_u8(b); return r;
}
static inline zc_u8x16 zc_rt_u8x16_xor(zc_u8x16 a, zc_u8x16 b) {
    zc_u8x16 r; r.v = veorq_u8(a.v, b.v); return r;
}
static inline zc_u8x16 zc_rt_u8x16_and(zc_u8x16 a, zc_u8x16 b) {
    zc_u8x16 r; r.v = vandq_u8(a.v, b.v); return r;
}
static inline zc_u8x16 zc_rt_u8x16_or(zc_u8x16 a, zc_u8x16 b) {
    zc_u8x16 r; r.v = vorrq_u8(a.v, b.v); return r;
}
static inline zc_u8x16 zc_rt_u8x16_add(zc_u8x16 a, zc_u8x16 b) {
    zc_u8x16 r; r.v = vaddq_u8(a.v, b.v); return r;
}
static inline zc_u8x16 zc_rt_u8x16_shr4(zc_u8x16 a) {
    zc_u8x16 r; r.v = vshrq_n_u8(a.v, 4); return r;
}
static inline uint8x16_t zc_rt_neon_tbl16(uint8x16_t lut, uint8x16_t idx) {
#if defined(__aarch64__) || defined(_M_ARM64)
    return vqtbl1q_u8(lut, idx);
#else
    uint8x8x2_t tbl;
    tbl.val[0] = vget_low_u8(lut);
    tbl.val[1] = vget_high_u8(lut);
    return vcombine_u8(vtbl2_u8(tbl, vget_low_u8(idx)),
                       vtbl2_u8(tbl, vget_high_u8(idx)));
#endif
}
static inline int32_t zc_rt_neon_hsum_s32(int32x4_t v) {
#if defined(__aarch64__) || defined(_M_ARM64)
    return vaddvq_s32(v);
#else
    int32x2_t s = vadd_s32(vget_low_s32(v), vget_high_s32(v));
    s = vpadd_s32(s, s);
    return vget_lane_s32(s, 0);
#endif
}
static inline uint32_t zc_rt_neon_hsum_u32(uint32x4_t v) {
#if defined(__aarch64__) || defined(_M_ARM64)
    return vaddvq_u32(v);
#else
    uint32x2_t s = vadd_u32(vget_low_u32(v), vget_high_u32(v));
    s = vpadd_u32(s, s);
    return vget_lane_u32(s, 0);
#endif
}
static inline float zc_rt_neon_hsum_f32(float32x4_t v) {
#if defined(__aarch64__) || defined(_M_ARM64)
    return vaddvq_f32(v);
#else
    float32x2_t s = vadd_f32(vget_low_f32(v), vget_high_f32(v));
    s = vpadd_f32(s, s);
    return vget_lane_f32(s, 0);
#endif
}
static inline float32x4_t zc_rt_neon_fma_f32(float32x4_t c, float32x4_t a, float32x4_t b) {
#if defined(__aarch64__) || defined(_M_ARM64) || defined(__ARM_FEATURE_FMA)
    return vfmaq_f32(c, a, b);
#else
    return vmlaq_f32(c, a, b);
#endif
}

static inline zc_u8x16 zc_rt_u8x16_tbl(zc_u8x16 lut, zc_u8x16 idx) {
    zc_u8x16 r; r.v = zc_rt_neon_tbl16(lut.v, idx.v); return r;
}
static inline zc_u8x16 zc_rt_u8x16_tbl_nibble(zc_u8x16 lut, zc_u8x16 idx) {
    zc_u8x16 r; r.v = zc_rt_neon_tbl16(lut.v, idx.v); return r;
}
static inline zc_u8x16 zc_rt_u8x16_select(zc_u8x16 mask, zc_u8x16 a, zc_u8x16 b) {
    zc_u8x16 r;
    uint8x16_t lm = vreinterpretq_u8_s8(vshrq_n_s8(vreinterpretq_s8_u8(mask.v), 7));
    r.v = vbslq_u8(lm, a.v, b.v);
    return r;
}

static inline zc_i32x4 zc_rt_i32x4_splat(int32_t x) {
    zc_i32x4 r; r.v = vdupq_n_s32(x); return r;
}
static inline zc_i32x4 zc_rt_i32x4_add(zc_i32x4 a, zc_i32x4 b) {
    zc_i32x4 r; r.v = vaddq_s32(a.v, b.v); return r;
}
static inline zc_i32x4 zc_rt_i32x4_sub(zc_i32x4 a, zc_i32x4 b) {
    zc_i32x4 r; r.v = vsubq_s32(a.v, b.v); return r;
}
static inline zc_i32x4 zc_rt_i32x4_mul(zc_i32x4 a, zc_i32x4 b) {
    zc_i32x4 r; r.v = vmulq_s32(a.v, b.v); return r;
}
static inline int32_t zc_rt_i32x4_hsum(zc_i32x4 a) {
    return zc_rt_neon_hsum_s32(a.v);
}

static inline zc_u32x4 zc_rt_u32x4_splat(uint32_t x) {
    zc_u32x4 r; r.v = vdupq_n_u32(x); return r;
}
static inline zc_u32x4 zc_rt_u32x4_add(zc_u32x4 a, zc_u32x4 b) {
    zc_u32x4 r; r.v = vaddq_u32(a.v, b.v); return r;
}
static inline zc_u32x4 zc_rt_u32x4_xor(zc_u32x4 a, zc_u32x4 b) {
    zc_u32x4 r; r.v = veorq_u32(a.v, b.v); return r;
}
static inline zc_u32x4 zc_rt_u32x4_and(zc_u32x4 a, zc_u32x4 b) {
    zc_u32x4 r; r.v = vandq_u32(a.v, b.v); return r;
}
static inline uint32_t zc_rt_u32x4_hsum(zc_u32x4 a) {
    return zc_rt_neon_hsum_u32(a.v);
}

static inline zc_f32x4 zc_rt_f32x4_splat(float x) {
    zc_f32x4 r; r.v = vdupq_n_f32(x); return r;
}
static inline zc_f32x4 zc_rt_f32x4_add(zc_f32x4 a, zc_f32x4 b) {
    zc_f32x4 r; r.v = vaddq_f32(a.v, b.v); return r;
}
static inline zc_f32x4 zc_rt_f32x4_sub(zc_f32x4 a, zc_f32x4 b) {
    zc_f32x4 r; r.v = vsubq_f32(a.v, b.v); return r;
}
static inline zc_f32x4 zc_rt_f32x4_mul(zc_f32x4 a, zc_f32x4 b) {
    zc_f32x4 r; r.v = vmulq_f32(a.v, b.v); return r;
}
static inline zc_f32x4 zc_rt_f32x4_fma(zc_f32x4 a, zc_f32x4 b, zc_f32x4 c) {
    /* NEON vfmaq_f32(acc, a, b) computes acc + a * b */
    zc_f32x4 r; r.v = zc_rt_neon_fma_f32(c.v, a.v, b.v); return r;
}
static inline float zc_rt_f32x4_hsum(zc_f32x4 a) {
    return zc_rt_neon_hsum_f32(a.v);
}
static inline zc_f32x4 zc_rt_f32x4_select(zc_u32x4 mask, zc_f32x4 a, zc_f32x4 b) {
    zc_f32x4 r;
    uint32x4_t lm = vreinterpretq_u32_s32(vshrq_n_s32(vreinterpretq_s32_u32(mask.v), 31));
    r.v = vbslq_f32(lm, a.v, b.v);
    return r;
}

#elif defined(ZC_RT_SIMD_SSE)

typedef struct { _Alignas(16) __m128i v; } zc_u8x16;
typedef struct { _Alignas(16) __m128i v; } zc_i32x4;
typedef struct { _Alignas(16) __m128i v; } zc_u32x4;
typedef struct { _Alignas(16) __m128  v; } zc_f32x4;

static inline zc_u8x16 zc_rt_u8x16_splat(uint8_t b) {
    zc_u8x16 r; r.v = _mm_set1_epi8((char)b); return r;
}
static inline zc_u8x16 zc_rt_u8x16_xor(zc_u8x16 a, zc_u8x16 b) {
    zc_u8x16 r; r.v = _mm_xor_si128(a.v, b.v); return r;
}
static inline zc_u8x16 zc_rt_u8x16_and(zc_u8x16 a, zc_u8x16 b) {
    zc_u8x16 r; r.v = _mm_and_si128(a.v, b.v); return r;
}
static inline zc_u8x16 zc_rt_u8x16_or(zc_u8x16 a, zc_u8x16 b) {
    zc_u8x16 r; r.v = _mm_or_si128(a.v, b.v); return r;
}
static inline zc_u8x16 zc_rt_u8x16_add(zc_u8x16 a, zc_u8x16 b) {
    zc_u8x16 r; r.v = _mm_add_epi8(a.v, b.v); return r;
}
static inline zc_u8x16 zc_rt_u8x16_shr4(zc_u8x16 a) {
    zc_u8x16 r;
    r.v = _mm_and_si128(_mm_srli_epi16(a.v, 4), _mm_set1_epi8(0x0F));
    return r;
}
static inline zc_u8x16 zc_rt_u8x16_tbl(zc_u8x16 lut, zc_u8x16 idx) {
#  if defined(__SSSE3__) || defined(__AVX2__)
    zc_u8x16 r;
    /* Saturating add 0x70: lanes in [0..15] -> [0x70..0x7F] (bit7=0, low nibble preserved);
     * lanes in [16..255] -> [0x80..0xFF] (bit7=1 -> pshufb zeroes lane). */
    __m128i clamped = _mm_adds_epu8(idx.v, _mm_set1_epi8((char)0x70));
    r.v = _mm_shuffle_epi8(lut.v, clamped);
    return r;
#  else
    uint8_t lb[16], ib[16], ob[16];
    memcpy(lb, &lut, 16u);
    memcpy(ib, &idx, 16u);
    for (unsigned k = 0u; k < 16u; ++k) {
        ob[k] = (ib[k] < 16u) ? lb[ib[k]] : 0u;
    }
    zc_u8x16 r;
    memcpy(&r, ob, 16u);
    return r;
#  endif
}
/* Precondition: every lane of idx is in [0..15] (statically guaranteed by codegen). */
static inline zc_u8x16 zc_rt_u8x16_tbl_nibble(zc_u8x16 lut, zc_u8x16 idx) {
#  if defined(__SSSE3__) || defined(__AVX2__)
    zc_u8x16 r;
    r.v = _mm_shuffle_epi8(lut.v, idx.v);
    return r;
#  else
    return zc_rt_u8x16_tbl(lut, idx);
#  endif
}
static inline zc_u8x16 zc_rt_u8x16_select(zc_u8x16 mask, zc_u8x16 a, zc_u8x16 b) {
    zc_u8x16 r;
#  if defined(__SSE4_1__) || defined(__AVX2__)
    r.v = _mm_blendv_epi8(b.v, a.v, mask.v);
#  else
    __m128i lm = _mm_cmpgt_epi8(_mm_setzero_si128(), mask.v);
    r.v = _mm_or_si128(_mm_and_si128(lm, a.v), _mm_andnot_si128(lm, b.v));
#  endif
    return r;
}

static inline zc_i32x4 zc_rt_i32x4_splat(int32_t x) {
    zc_i32x4 r; r.v = _mm_set1_epi32(x); return r;
}
static inline zc_i32x4 zc_rt_i32x4_add(zc_i32x4 a, zc_i32x4 b) {
    zc_i32x4 r; r.v = _mm_add_epi32(a.v, b.v); return r;
}
static inline zc_i32x4 zc_rt_i32x4_sub(zc_i32x4 a, zc_i32x4 b) {
    zc_i32x4 r; r.v = _mm_sub_epi32(a.v, b.v); return r;
}
static inline zc_i32x4 zc_rt_i32x4_mul(zc_i32x4 a, zc_i32x4 b) {
    zc_i32x4 r;
#  if defined(__SSE4_1__) || defined(__AVX2__)
    r.v = _mm_mullo_epi32(a.v, b.v);
#  else
    __m128i even = _mm_mul_epu32(a.v, b.v);
    __m128i odd  = _mm_mul_epu32(_mm_srli_si128(a.v, 4), _mm_srli_si128(b.v, 4));
    r.v = _mm_unpacklo_epi32(_mm_shuffle_epi32(even, _MM_SHUFFLE(0, 0, 2, 0)),
                             _mm_shuffle_epi32(odd,  _MM_SHUFFLE(0, 0, 2, 0)));
#  endif
    return r;
}
static inline int32_t zc_rt_i32x4_hsum(zc_i32x4 a) {
    __m128i s1 = _mm_add_epi32(a.v, _mm_shuffle_epi32(a.v, _MM_SHUFFLE(2, 3, 0, 1)));
    __m128i s2 = _mm_add_epi32(s1,  _mm_shuffle_epi32(s1,  _MM_SHUFFLE(1, 0, 3, 2)));
    return _mm_cvtsi128_si32(s2);
}

static inline zc_u32x4 zc_rt_u32x4_splat(uint32_t x) {
    zc_u32x4 r; r.v = _mm_set1_epi32((int32_t)x); return r;
}
static inline zc_u32x4 zc_rt_u32x4_add(zc_u32x4 a, zc_u32x4 b) {
    zc_u32x4 r; r.v = _mm_add_epi32(a.v, b.v); return r;
}
static inline zc_u32x4 zc_rt_u32x4_xor(zc_u32x4 a, zc_u32x4 b) {
    zc_u32x4 r; r.v = _mm_xor_si128(a.v, b.v); return r;
}
static inline zc_u32x4 zc_rt_u32x4_and(zc_u32x4 a, zc_u32x4 b) {
    zc_u32x4 r; r.v = _mm_and_si128(a.v, b.v); return r;
}
static inline uint32_t zc_rt_u32x4_hsum(zc_u32x4 a) {
    __m128i s1 = _mm_add_epi32(a.v, _mm_shuffle_epi32(a.v, _MM_SHUFFLE(2, 3, 0, 1)));
    __m128i s2 = _mm_add_epi32(s1,  _mm_shuffle_epi32(s1,  _MM_SHUFFLE(1, 0, 3, 2)));
    return (uint32_t)_mm_cvtsi128_si32(s2);
}

static inline zc_f32x4 zc_rt_f32x4_splat(float x) {
    zc_f32x4 r; r.v = _mm_set1_ps(x); return r;
}
static inline zc_f32x4 zc_rt_f32x4_add(zc_f32x4 a, zc_f32x4 b) {
    zc_f32x4 r; r.v = _mm_add_ps(a.v, b.v); return r;
}
static inline zc_f32x4 zc_rt_f32x4_sub(zc_f32x4 a, zc_f32x4 b) {
    zc_f32x4 r; r.v = _mm_sub_ps(a.v, b.v); return r;
}
static inline zc_f32x4 zc_rt_f32x4_mul(zc_f32x4 a, zc_f32x4 b) {
    zc_f32x4 r; r.v = _mm_mul_ps(a.v, b.v); return r;
}
static inline zc_f32x4 zc_rt_f32x4_fma(zc_f32x4 a, zc_f32x4 b, zc_f32x4 c) {
    zc_f32x4 r;
#  if defined(__FMA__)
    r.v = _mm_fmadd_ps(a.v, b.v, c.v);
#  else
    r.v = _mm_add_ps(_mm_mul_ps(a.v, b.v), c.v);
#  endif
    return r;
}
static inline float zc_rt_f32x4_hsum(zc_f32x4 a) {
    __m128 s1 = _mm_add_ps(a.v, _mm_shuffle_ps(a.v, a.v, _MM_SHUFFLE(2, 3, 0, 1)));
    __m128 s2 = _mm_add_ps(s1, _mm_movehl_ps(s1, s1));
    return _mm_cvtss_f32(s2);
}
static inline zc_f32x4 zc_rt_f32x4_select(zc_u32x4 mask, zc_f32x4 a, zc_f32x4 b) {
    zc_f32x4 r;
#  if defined(__SSE4_1__) || defined(__AVX2__)
    __m128 fm = _mm_castsi128_ps(mask.v);
    r.v = _mm_blendv_ps(b.v, a.v, fm);
#  else
    __m128 fm = _mm_castsi128_ps(_mm_srai_epi32(mask.v, 31));
    r.v = _mm_or_ps(_mm_and_ps(fm, a.v), _mm_andnot_ps(fm, b.v));
#  endif
    return r;
}

#else /* 100% Portable ISO C11 Scalar Fallback */

typedef struct { _Alignas(16) uint8_t  lanes[16]; } zc_u8x16;
typedef struct { _Alignas(16) int32_t  lanes[4];  } zc_i32x4;
typedef struct { _Alignas(16) uint32_t lanes[4];  } zc_u32x4;
typedef struct { _Alignas(16) float    lanes[4];  } zc_f32x4;

static inline zc_u8x16 zc_rt_u8x16_splat(uint8_t b) {
    zc_u8x16 r;
    for (unsigned k = 0u; k < 16u; ++k) r.lanes[k] = b;
    return r;
}
static inline zc_u8x16 zc_rt_u8x16_xor(zc_u8x16 a, zc_u8x16 b) {
    zc_u8x16 r;
    for (unsigned k = 0u; k < 16u; ++k) r.lanes[k] = (uint8_t)(a.lanes[k] ^ b.lanes[k]);
    return r;
}
static inline zc_u8x16 zc_rt_u8x16_and(zc_u8x16 a, zc_u8x16 b) {
    zc_u8x16 r;
    for (unsigned k = 0u; k < 16u; ++k) r.lanes[k] = (uint8_t)(a.lanes[k] & b.lanes[k]);
    return r;
}
static inline zc_u8x16 zc_rt_u8x16_or(zc_u8x16 a, zc_u8x16 b) {
    zc_u8x16 r;
    for (unsigned k = 0u; k < 16u; ++k) r.lanes[k] = (uint8_t)(a.lanes[k] | b.lanes[k]);
    return r;
}
static inline zc_u8x16 zc_rt_u8x16_add(zc_u8x16 a, zc_u8x16 b) {
    zc_u8x16 r;
    for (unsigned k = 0u; k < 16u; ++k) r.lanes[k] = (uint8_t)(a.lanes[k] + b.lanes[k]);
    return r;
}
static inline zc_u8x16 zc_rt_u8x16_shr4(zc_u8x16 a) {
    zc_u8x16 r;
    for (unsigned k = 0u; k < 16u; ++k) r.lanes[k] = (uint8_t)(a.lanes[k] >> 4u);
    return r;
}
static inline zc_u8x16 zc_rt_u8x16_tbl(zc_u8x16 lut, zc_u8x16 idx) {
    zc_u8x16 r;
    for (unsigned k = 0u; k < 16u; ++k) {
        r.lanes[k] = (idx.lanes[k] < 16u) ? lut.lanes[idx.lanes[k]] : 0u;
    }
    return r;
}
static inline zc_u8x16 zc_rt_u8x16_tbl_nibble(zc_u8x16 lut, zc_u8x16 idx) {
    return zc_rt_u8x16_tbl(lut, idx);
}
static inline zc_u8x16 zc_rt_u8x16_select(zc_u8x16 mask, zc_u8x16 a, zc_u8x16 b) {
    zc_u8x16 r;
    for (unsigned k = 0u; k < 16u; ++k) {
        uint8_t m = (uint8_t)(0u - (unsigned)(mask.lanes[k] >> 7u));
        r.lanes[k] = (uint8_t)((a.lanes[k] & m) | (b.lanes[k] & (uint8_t)(~m)));
    }
    return r;
}

static inline zc_i32x4 zc_rt_i32x4_splat(int32_t x) {
    zc_i32x4 r;
    for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = x;
    return r;
}
static inline zc_i32x4 zc_rt_i32x4_add(zc_i32x4 a, zc_i32x4 b) {
    zc_i32x4 r;
    for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (int32_t)((uint32_t)a.lanes[k] + (uint32_t)b.lanes[k]);
    return r;
}
static inline zc_i32x4 zc_rt_i32x4_sub(zc_i32x4 a, zc_i32x4 b) {
    zc_i32x4 r;
    for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (int32_t)((uint32_t)a.lanes[k] - (uint32_t)b.lanes[k]);
    return r;
}
static inline zc_i32x4 zc_rt_i32x4_mul(zc_i32x4 a, zc_i32x4 b) {
    zc_i32x4 r;
    for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (int32_t)((uint32_t)a.lanes[k] * (uint32_t)b.lanes[k]);
    return r;
}
static inline int32_t zc_rt_i32x4_hsum(zc_i32x4 a) {
    uint32_t s = ((uint32_t)a.lanes[0] + (uint32_t)a.lanes[1]) +
                 ((uint32_t)a.lanes[2] + (uint32_t)a.lanes[3]);
    return (int32_t)s;
}

static inline zc_u32x4 zc_rt_u32x4_splat(uint32_t x) {
    zc_u32x4 r;
    for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = x;
    return r;
}
static inline zc_u32x4 zc_rt_u32x4_add(zc_u32x4 a, zc_u32x4 b) {
    zc_u32x4 r;
    for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = a.lanes[k] + b.lanes[k];
    return r;
}
static inline zc_u32x4 zc_rt_u32x4_xor(zc_u32x4 a, zc_u32x4 b) {
    zc_u32x4 r;
    for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = a.lanes[k] ^ b.lanes[k];
    return r;
}
static inline zc_u32x4 zc_rt_u32x4_and(zc_u32x4 a, zc_u32x4 b) {
    zc_u32x4 r;
    for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = a.lanes[k] & b.lanes[k];
    return r;
}
static inline uint32_t zc_rt_u32x4_hsum(zc_u32x4 a) {
    return (a.lanes[0] + a.lanes[1]) + (a.lanes[2] + a.lanes[3]);
}

static inline zc_f32x4 zc_rt_f32x4_splat(float x) {
    zc_f32x4 r;
    for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = x;
    return r;
}
static inline zc_f32x4 zc_rt_f32x4_add(zc_f32x4 a, zc_f32x4 b) {
    zc_f32x4 r;
    for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = a.lanes[k] + b.lanes[k];
    return r;
}
static inline zc_f32x4 zc_rt_f32x4_sub(zc_f32x4 a, zc_f32x4 b) {
    zc_f32x4 r;
    for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = a.lanes[k] - b.lanes[k];
    return r;
}
static inline zc_f32x4 zc_rt_f32x4_mul(zc_f32x4 a, zc_f32x4 b) {
    zc_f32x4 r;
    for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = a.lanes[k] * b.lanes[k];
    return r;
}
static inline zc_f32x4 zc_rt_f32x4_fma(zc_f32x4 a, zc_f32x4 b, zc_f32x4 c) {
    zc_f32x4 r;
    for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = fmaf(a.lanes[k], b.lanes[k], c.lanes[k]);
    return r;
}
static inline float zc_rt_f32x4_hsum(zc_f32x4 a) {
    return (a.lanes[0] + a.lanes[1]) + (a.lanes[2] + a.lanes[3]);
}
static inline zc_f32x4 zc_rt_f32x4_select(zc_u32x4 mask, zc_f32x4 a, zc_f32x4 b) {
    zc_f32x4 r;
    for (unsigned k = 0u; k < 4u; ++k) {
        uint32_t ua = 0u, ub = 0u;
        memcpy(&ua, &a.lanes[k], 4u);
        memcpy(&ub, &b.lanes[k], 4u);
        uint32_t m = 0u - (mask.lanes[k] >> 31u);
        uint32_t ur = (ua & m) | (ub & ~m);
        memcpy(&r.lanes[k], &ur, 4u);
    }
    return r;
}

#endif

_Static_assert(sizeof(zc_u8x16) == 16u, "zc_u8x16 must be 16 bytes");
_Static_assert(sizeof(zc_i32x4) == 16u, "zc_i32x4 must be 16 bytes");
_Static_assert(sizeof(zc_u32x4) == 16u, "zc_u32x4 must be 16 bytes");
_Static_assert(sizeof(zc_f32x4) == 16u, "zc_f32x4 must be 16 bytes");

/* Strict-aliasing-safe, alignment-safe 16-byte SIMD load/store primitives (compile to LD1/LDR Q or MOVDQU) */

#if defined(ZC_RT_SIMD_NEON)

static inline zc_u8x16 zc_rt_u8x16_load_u(const void *p) {
    zc_u8x16 r;
    r.v = vld1q_u8((const uint8_t *)p);
    return r;
}
static inline void zc_rt_u8x16_store_u(void *p, zc_u8x16 v) {
    vst1q_u8((uint8_t *)p, v.v);
}

static inline zc_i32x4 zc_rt_i32x4_load_u(const void *p) {
    zc_i32x4 r;
    r.v = vreinterpretq_s32_u8(vld1q_u8((const uint8_t *)p));
    return r;
}
static inline void zc_rt_i32x4_store_u(void *p, zc_i32x4 v) {
    vst1q_u8((uint8_t *)p, vreinterpretq_u8_s32(v.v));
}

static inline zc_u32x4 zc_rt_u32x4_load_u(const void *p) {
    zc_u32x4 r;
    r.v = vreinterpretq_u32_u8(vld1q_u8((const uint8_t *)p));
    return r;
}
static inline void zc_rt_u32x4_store_u(void *p, zc_u32x4 v) {
    vst1q_u8((uint8_t *)p, vreinterpretq_u8_u32(v.v));
}

static inline zc_f32x4 zc_rt_f32x4_load_u(const void *p) {
    zc_f32x4 r;
    r.v = vreinterpretq_f32_u8(vld1q_u8((const uint8_t *)p));
    return r;
}
static inline void zc_rt_f32x4_store_u(void *p, zc_f32x4 v) {
    vst1q_u8((uint8_t *)p, vreinterpretq_u8_f32(v.v));
}

#else

static inline zc_u8x16 zc_rt_u8x16_load_u(const void *p) {
    zc_u8x16 r;
    memcpy(&r, p, 16u);
    return r;
}
static inline void zc_rt_u8x16_store_u(void *p, zc_u8x16 v) {
    memcpy(p, &v, 16u);
}

static inline zc_i32x4 zc_rt_i32x4_load_u(const void *p) {
    zc_i32x4 r;
    memcpy(&r, p, 16u);
    return r;
}
static inline void zc_rt_i32x4_store_u(void *p, zc_i32x4 v) {
    memcpy(p, &v, 16u);
}

static inline zc_u32x4 zc_rt_u32x4_load_u(const void *p) {
    zc_u32x4 r;
    memcpy(&r, p, 16u);
    return r;
}
static inline void zc_rt_u32x4_store_u(void *p, zc_u32x4 v) {
    memcpy(p, &v, 16u);
}

static inline zc_f32x4 zc_rt_f32x4_load_u(const void *p) {
    zc_f32x4 r;
    memcpy(&r, p, 16u);
    return r;
}
static inline void zc_rt_f32x4_store_u(void *p, zc_f32x4 v) {
    memcpy(p, &v, 16u);
}

#endif

/* =========================================================================
 * 9B. Portable First-Class 256-Bit SIMD Value Types (AVX2 / Dual-NEON / C11)
 * ========================================================================= */

/* The compiler proved that no iteration of the next loop depends on another. */
#if defined(__GNUC__) && !defined(__clang__)
#  define ZC_IVDEP _Pragma("GCC ivdep")
#else
#  define ZC_IVDEP
#endif

/* A short loop that stops on the byte it reads: four bytes a turn. */
#if defined(__clang__)
#  define ZC_UNROLL_SCAN _Pragma("unroll 4")
#elif defined(__GNUC__) && __GNUC__ >= 8
#  define ZC_UNROLL_SCAN _Pragma("GCC unroll 4")
#else
#  define ZC_UNROLL_SCAN
#endif

/* True when `acc` plus or minus `n` products `x*y` cannot leave int64 at any step (n <= 1024).
 * `bx` and `by` are the OR of `v ^ (v + v)` over each factor: no |v| exceeds the highest
 * power of two in it (1 when it is zero, so a missing factor is passed as 0).
 * Without 128-bit integers the caller takes its checked loop. */
static inline uint64_t zc_rt_mag_bound(uint64_t bits) {
    bits |= bits >> 1; bits |= bits >> 2; bits |= bits >> 4;
    bits |= bits >> 8; bits |= bits >> 16; bits |= bits >> 32;
    uint64_t top = bits - (bits >> 1);
    return top ? top : 1u;
}

static inline int zc_rt_i64_sum_fits(int64_t acc, uint64_t bx, uint64_t by, uint64_t n) {
#if defined(__SIZEOF_INT128__)
    __extension__ typedef unsigned __int128 zc_u128;
    zc_u128 term = (zc_u128)zc_rt_mag_bound(bx) * (zc_u128)zc_rt_mag_bound(by);
    uint64_t mag = (uint64_t)(acc ^ (acc >> 63)) + 1u;
    return term <= (zc_u128)INT64_MAX && term * n + mag <= (zc_u128)INT64_MAX;
#else
    (void)acc; (void)bx; (void)by; (void)n;
    return 0;
#endif
}

/* 64 trailing zeros for 0, so every input has an answer. */
static inline uint32_t zc_rt_u64_trailing_zeros(uint64_t x) {
    if (x == 0u) return 64u;
#if defined(__GNUC__) || defined(__clang__)
    return (uint32_t)__builtin_ctzll(x);
#else
    uint32_t n = 0u;
    while ((x & 1u) == 0u) { x >>= 1; ++n; }
    return n;
#endif
}
/* High half of the 128-bit product; the low half is `a *% b`. */
static inline uint64_t zc_rt_u64_mul_hi(uint64_t a, uint64_t b) {
#if defined(__SIZEOF_INT128__)
    __extension__ typedef unsigned __int128 zc_rt_u128;
    return (uint64_t)(((zc_rt_u128)a * b) >> 64);
#else
    uint64_t al = a & 0xFFFFFFFFu, ah = a >> 32, bl = b & 0xFFFFFFFFu, bh = b >> 32;
    uint64_t t = ah * bl + ((al * bl) >> 32);
    uint64_t u = al * bh + (t & 0xFFFFFFFFu);
    return ah * bh + (t >> 32) + (u >> 32);
#endif
}

#if defined(__AVX2__) && !defined(ZC_RT_FORCE_SCALAR_SIMD)
#  define ZC_RT_SIMD256_AVX2 1

typedef struct { _Alignas(32) __m256i v; } zc_u8x32;
typedef struct { _Alignas(32) __m256i v; } zc_i32x8;
typedef struct { _Alignas(32) __m256i v; } zc_u32x8;
typedef struct { _Alignas(32) __m256  v; } zc_f32x8;

static inline zc_u8x32 zc_rt_u8x32_splat(uint8_t b) {
    zc_u8x32 r; r.v = _mm256_set1_epi8((char)b); return r;
}
static inline zc_u8x32 zc_rt_u8x32_and(zc_u8x32 a, zc_u8x32 b) {
    zc_u8x32 r; r.v = _mm256_and_si256(a.v, b.v); return r;
}
static inline zc_u8x32 zc_rt_u8x32_or(zc_u8x32 a, zc_u8x32 b) {
    zc_u8x32 r; r.v = _mm256_or_si256(a.v, b.v); return r;
}
static inline zc_u8x32 zc_rt_u8x32_xor(zc_u8x32 a, zc_u8x32 b) {
    zc_u8x32 r; r.v = _mm256_xor_si256(a.v, b.v); return r;
}
static inline zc_u8x32 zc_rt_u8x32_add(zc_u8x32 a, zc_u8x32 b) {
    zc_u8x32 r; r.v = _mm256_add_epi8(a.v, b.v); return r;
}
static inline zc_u8x32 zc_rt_u8x32_shr4(zc_u8x32 a) {
    zc_u8x32 r;
    r.v = _mm256_and_si256(_mm256_srli_epi16(a.v, 4), _mm256_set1_epi8(0x0F));
    return r;
}
static inline zc_u8x32 zc_rt_u8x32_tbl(zc_u8x16 lut, zc_u8x32 idx) {
    zc_u8x32 r;
    __m256i lut256 = _mm256_broadcastsi128_si256(lut.v);
    /* Saturating add 0x70: lanes in [0..15] -> [0x70..0x7F] (bit7=0, low nibble preserved);
     * lanes in [16..255] -> [0x80..0xFF] (bit7=1 -> vpshufb zeroes lane). */
    __m256i clamped = _mm256_adds_epu8(idx.v, _mm256_set1_epi8((char)0x70));
    r.v = _mm256_shuffle_epi8(lut256, clamped);
    return r;
}
/* Precondition: every lane of idx is in [0..15] (statically guaranteed by codegen). */
static inline zc_u8x32 zc_rt_u8x32_tbl_nibble(zc_u8x16 lut, zc_u8x32 idx) {
    zc_u8x32 r;
    __m256i lut256 = _mm256_broadcastsi128_si256(lut.v);
    r.v = _mm256_shuffle_epi8(lut256, idx.v);
    return r;
}
static inline zc_u8x32 zc_rt_u8x32_tbl32(zc_u8x32 lut, zc_u8x32 idx) {
    zc_u8x32 r;
    __m256i clamped = _mm256_adds_epu8(idx.v, _mm256_set1_epi8((char)0x70));
    r.v = _mm256_shuffle_epi8(lut.v, clamped);
    return r;
}
/* Precondition: every lane of idx is in [0..15] (statically guaranteed by codegen). */
static inline zc_u8x32 zc_rt_u8x32_tbl32_nibble(zc_u8x32 lut, zc_u8x32 idx) {
    zc_u8x32 r;
    r.v = _mm256_shuffle_epi8(lut.v, idx.v);
    return r;
}

static inline zc_f32x8 zc_rt_f32x8_splat(float x) {
    zc_f32x8 r; r.v = _mm256_set1_ps(x); return r;
}
static inline zc_f32x8 zc_rt_f32x8_add(zc_f32x8 a, zc_f32x8 b) {
    zc_f32x8 r; r.v = _mm256_add_ps(a.v, b.v); return r;
}
static inline zc_f32x8 zc_rt_f32x8_sub(zc_f32x8 a, zc_f32x8 b) {
    zc_f32x8 r; r.v = _mm256_sub_ps(a.v, b.v); return r;
}
static inline zc_f32x8 zc_rt_f32x8_mul(zc_f32x8 a, zc_f32x8 b) {
    zc_f32x8 r; r.v = _mm256_mul_ps(a.v, b.v); return r;
}
static inline zc_f32x8 zc_rt_f32x8_fma(zc_f32x8 a, zc_f32x8 b, zc_f32x8 c) {
    zc_f32x8 r;
#  if defined(__FMA__)
    r.v = _mm256_fmadd_ps(a.v, b.v, c.v);
#  else
    r.v = _mm256_add_ps(_mm256_mul_ps(a.v, b.v), c.v);
#  endif
    return r;
}
static inline float zc_rt_f32x8_hsum(zc_f32x8 a) {
    __m128 lo = _mm256_castps256_ps128(a.v);
    __m128 hi = _mm256_extractf128_ps(a.v, 1);
    __m128 s0 = _mm_add_ps(lo, hi);
    __m128 s1 = _mm_add_ps(s0, _mm_shuffle_ps(s0, s0, _MM_SHUFFLE(2, 3, 0, 1)));
    __m128 s2 = _mm_add_ps(s1, _mm_movehl_ps(s1, s1));
    return _mm_cvtss_f32(s2);
}

static inline zc_i32x8 zc_rt_i32x8_splat(int32_t x) {
    zc_i32x8 r; r.v = _mm256_set1_epi32(x); return r;
}
static inline zc_i32x8 zc_rt_i32x8_add(zc_i32x8 a, zc_i32x8 b) {
    zc_i32x8 r; r.v = _mm256_add_epi32(a.v, b.v); return r;
}
static inline zc_i32x8 zc_rt_i32x8_sub(zc_i32x8 a, zc_i32x8 b) {
    zc_i32x8 r; r.v = _mm256_sub_epi32(a.v, b.v); return r;
}
static inline zc_i32x8 zc_rt_i32x8_mul(zc_i32x8 a, zc_i32x8 b) {
    zc_i32x8 r; r.v = _mm256_mullo_epi32(a.v, b.v); return r;
}
static inline int32_t zc_rt_i32x8_hsum(zc_i32x8 a) {
    __m128i lo = _mm256_castsi256_si128(a.v);
    __m128i hi = _mm256_extracti128_si256(a.v, 1);
    __m128i s0 = _mm_add_epi32(lo, hi);
    __m128i s1 = _mm_add_epi32(s0, _mm_shuffle_epi32(s0, _MM_SHUFFLE(2, 3, 0, 1)));
    __m128i s2 = _mm_add_epi32(s1, _mm_shuffle_epi32(s1, _MM_SHUFFLE(1, 0, 3, 2)));
    return _mm_cvtsi128_si32(s2);
}

static inline zc_u32x8 zc_rt_u32x8_splat(uint32_t x) {
    zc_u32x8 r; r.v = _mm256_set1_epi32((int32_t)x); return r;
}
static inline zc_u32x8 zc_rt_u32x8_add(zc_u32x8 a, zc_u32x8 b) {
    zc_u32x8 r; r.v = _mm256_add_epi32(a.v, b.v); return r;
}
static inline zc_u32x8 zc_rt_u32x8_and(zc_u32x8 a, zc_u32x8 b) {
    zc_u32x8 r; r.v = _mm256_and_si256(a.v, b.v); return r;
}
static inline zc_u32x8 zc_rt_u32x8_or(zc_u32x8 a, zc_u32x8 b) {
    zc_u32x8 r; r.v = _mm256_or_si256(a.v, b.v); return r;
}
static inline zc_u32x8 zc_rt_u32x8_xor(zc_u32x8 a, zc_u32x8 b) {
    zc_u32x8 r; r.v = _mm256_xor_si256(a.v, b.v); return r;
}
static inline uint32_t zc_rt_u32x8_hsum(zc_u32x8 a) {
    __m128i lo = _mm256_castsi256_si128(a.v);
    __m128i hi = _mm256_extracti128_si256(a.v, 1);
    __m128i s0 = _mm_add_epi32(lo, hi);
    __m128i s1 = _mm_add_epi32(s0, _mm_shuffle_epi32(s0, _MM_SHUFFLE(2, 3, 0, 1)));
    __m128i s2 = _mm_add_epi32(s1, _mm_shuffle_epi32(s1, _MM_SHUFFLE(1, 0, 3, 2)));
    return (uint32_t)_mm_cvtsi128_si32(s2);
}

#elif (defined(__ARM_NEON) || defined(__aarch64__) || defined(_M_ARM64)) && !defined(ZC_RT_FORCE_SCALAR_SIMD)
#  define ZC_RT_SIMD256_NEON 1

typedef struct { _Alignas(32) uint8x16_t  lo; uint8x16_t  hi; } zc_u8x32;
typedef struct { _Alignas(32) int32x4_t   lo; int32x4_t   hi; } zc_i32x8;
typedef struct { _Alignas(32) uint32x4_t  lo; uint32x4_t  hi; } zc_u32x8;
typedef struct { _Alignas(32) float32x4_t lo; float32x4_t hi; } zc_f32x8;

static inline zc_u8x32 zc_rt_u8x32_splat(uint8_t b) {
    zc_u8x32 r; r.lo = vdupq_n_u8(b); r.hi = vdupq_n_u8(b); return r;
}
static inline zc_u8x32 zc_rt_u8x32_and(zc_u8x32 a, zc_u8x32 b) {
    zc_u8x32 r; r.lo = vandq_u8(a.lo, b.lo); r.hi = vandq_u8(a.hi, b.hi); return r;
}
static inline zc_u8x32 zc_rt_u8x32_or(zc_u8x32 a, zc_u8x32 b) {
    zc_u8x32 r; r.lo = vorrq_u8(a.lo, b.lo); r.hi = vorrq_u8(a.hi, b.hi); return r;
}
static inline zc_u8x32 zc_rt_u8x32_xor(zc_u8x32 a, zc_u8x32 b) {
    zc_u8x32 r; r.lo = veorq_u8(a.lo, b.lo); r.hi = veorq_u8(a.hi, b.hi); return r;
}
static inline zc_u8x32 zc_rt_u8x32_add(zc_u8x32 a, zc_u8x32 b) {
    zc_u8x32 r; r.lo = vaddq_u8(a.lo, b.lo); r.hi = vaddq_u8(a.hi, b.hi); return r;
}
static inline zc_u8x32 zc_rt_u8x32_shr4(zc_u8x32 a) {
    zc_u8x32 r; r.lo = vshrq_n_u8(a.lo, 4); r.hi = vshrq_n_u8(a.hi, 4); return r;
}
static inline zc_u8x32 zc_rt_u8x32_tbl(zc_u8x16 lut, zc_u8x32 idx) {
    zc_u8x32 r;
    r.lo = zc_rt_neon_tbl16(lut.v, idx.lo);
    r.hi = zc_rt_neon_tbl16(lut.v, idx.hi);
    return r;
}
static inline zc_u8x32 zc_rt_u8x32_tbl_nibble(zc_u8x16 lut, zc_u8x32 idx) {
    return zc_rt_u8x32_tbl(lut, idx);
}
static inline zc_u8x32 zc_rt_u8x32_tbl32(zc_u8x32 lut, zc_u8x32 idx) {
    zc_u8x32 r;
    r.lo = zc_rt_neon_tbl16(lut.lo, idx.lo);
    r.hi = zc_rt_neon_tbl16(lut.hi, idx.hi);
    return r;
}
static inline zc_u8x32 zc_rt_u8x32_tbl32_nibble(zc_u8x32 lut, zc_u8x32 idx) {
    return zc_rt_u8x32_tbl32(lut, idx);
}

static inline zc_f32x8 zc_rt_f32x8_splat(float x) {
    zc_f32x8 r; r.lo = vdupq_n_f32(x); r.hi = vdupq_n_f32(x); return r;
}
static inline zc_f32x8 zc_rt_f32x8_add(zc_f32x8 a, zc_f32x8 b) {
    zc_f32x8 r; r.lo = vaddq_f32(a.lo, b.lo); r.hi = vaddq_f32(a.hi, b.hi); return r;
}
static inline zc_f32x8 zc_rt_f32x8_sub(zc_f32x8 a, zc_f32x8 b) {
    zc_f32x8 r; r.lo = vsubq_f32(a.lo, b.lo); r.hi = vsubq_f32(a.hi, b.hi); return r;
}
static inline zc_f32x8 zc_rt_f32x8_mul(zc_f32x8 a, zc_f32x8 b) {
    zc_f32x8 r; r.lo = vmulq_f32(a.lo, b.lo); r.hi = vmulq_f32(a.hi, b.hi); return r;
}
static inline zc_f32x8 zc_rt_f32x8_fma(zc_f32x8 a, zc_f32x8 b, zc_f32x8 c) {
    zc_f32x8 r;
    r.lo = zc_rt_neon_fma_f32(c.lo, a.lo, b.lo);
    r.hi = zc_rt_neon_fma_f32(c.hi, a.hi, b.hi);
    return r;
}
static inline float zc_rt_f32x8_hsum(zc_f32x8 a) {
    return zc_rt_neon_hsum_f32(vaddq_f32(a.lo, a.hi));
}

static inline zc_i32x8 zc_rt_i32x8_splat(int32_t x) {
    zc_i32x8 r; r.lo = vdupq_n_s32(x); r.hi = vdupq_n_s32(x); return r;
}
static inline zc_i32x8 zc_rt_i32x8_add(zc_i32x8 a, zc_i32x8 b) {
    zc_i32x8 r; r.lo = vaddq_s32(a.lo, b.lo); r.hi = vaddq_s32(a.hi, b.hi); return r;
}
static inline zc_i32x8 zc_rt_i32x8_sub(zc_i32x8 a, zc_i32x8 b) {
    zc_i32x8 r; r.lo = vsubq_s32(a.lo, b.lo); r.hi = vsubq_s32(a.hi, b.hi); return r;
}
static inline zc_i32x8 zc_rt_i32x8_mul(zc_i32x8 a, zc_i32x8 b) {
    zc_i32x8 r; r.lo = vmulq_s32(a.lo, b.lo); r.hi = vmulq_s32(a.hi, b.hi); return r;
}
static inline int32_t zc_rt_i32x8_hsum(zc_i32x8 a) {
    return zc_rt_neon_hsum_s32(vaddq_s32(a.lo, a.hi));
}

static inline zc_u32x8 zc_rt_u32x8_splat(uint32_t x) {
    zc_u32x8 r; r.lo = vdupq_n_u32(x); r.hi = vdupq_n_u32(x); return r;
}
static inline zc_u32x8 zc_rt_u32x8_add(zc_u32x8 a, zc_u32x8 b) {
    zc_u32x8 r; r.lo = vaddq_u32(a.lo, b.lo); r.hi = vaddq_u32(a.hi, b.hi); return r;
}
static inline zc_u32x8 zc_rt_u32x8_and(zc_u32x8 a, zc_u32x8 b) {
    zc_u32x8 r; r.lo = vandq_u32(a.lo, b.lo); r.hi = vandq_u32(a.hi, b.hi); return r;
}
static inline zc_u32x8 zc_rt_u32x8_or(zc_u32x8 a, zc_u32x8 b) {
    zc_u32x8 r; r.lo = vorrq_u32(a.lo, b.lo); r.hi = vorrq_u32(a.hi, b.hi); return r;
}
static inline zc_u32x8 zc_rt_u32x8_xor(zc_u32x8 a, zc_u32x8 b) {
    zc_u32x8 r; r.lo = veorq_u32(a.lo, b.lo); r.hi = veorq_u32(a.hi, b.hi); return r;
}
static inline uint32_t zc_rt_u32x8_hsum(zc_u32x8 a) {
    return zc_rt_neon_hsum_u32(vaddq_u32(a.lo, a.hi));
}

#elif defined(ZC_RT_SIMD_SSE) /* Dual-128-bit SSE2/SSSE3/SSE4.1 256-bit SIMD */
#  define ZC_RT_SIMD256_SSE 1

typedef struct { _Alignas(32) zc_u8x16 lo; zc_u8x16 hi; } zc_u8x32;
typedef struct { _Alignas(32) zc_i32x4 lo; zc_i32x4 hi; } zc_i32x8;
typedef struct { _Alignas(32) zc_u32x4 lo; zc_u32x4 hi; } zc_u32x8;
typedef struct { _Alignas(32) zc_f32x4 lo; zc_f32x4 hi; } zc_f32x8;

static inline zc_u8x32 zc_rt_u8x32_splat(uint8_t b) {
    zc_u8x32 r; r.lo = zc_rt_u8x16_splat(b); r.hi = r.lo; return r;
}
static inline zc_u8x32 zc_rt_u8x32_and(zc_u8x32 a, zc_u8x32 b) {
    zc_u8x32 r; r.lo = zc_rt_u8x16_and(a.lo, b.lo); r.hi = zc_rt_u8x16_and(a.hi, b.hi); return r;
}
static inline zc_u8x32 zc_rt_u8x32_or(zc_u8x32 a, zc_u8x32 b) {
    zc_u8x32 r; r.lo = zc_rt_u8x16_or(a.lo, b.lo); r.hi = zc_rt_u8x16_or(a.hi, b.hi); return r;
}
static inline zc_u8x32 zc_rt_u8x32_xor(zc_u8x32 a, zc_u8x32 b) {
    zc_u8x32 r; r.lo = zc_rt_u8x16_xor(a.lo, b.lo); r.hi = zc_rt_u8x16_xor(a.hi, b.hi); return r;
}
static inline zc_u8x32 zc_rt_u8x32_add(zc_u8x32 a, zc_u8x32 b) {
    zc_u8x32 r; r.lo = zc_rt_u8x16_add(a.lo, b.lo); r.hi = zc_rt_u8x16_add(a.hi, b.hi); return r;
}
static inline zc_u8x32 zc_rt_u8x32_shr4(zc_u8x32 a) {
    zc_u8x32 r; r.lo = zc_rt_u8x16_shr4(a.lo); r.hi = zc_rt_u8x16_shr4(a.hi); return r;
}
static inline zc_u8x32 zc_rt_u8x32_tbl(zc_u8x16 lut, zc_u8x32 idx) {
    zc_u8x32 r; r.lo = zc_rt_u8x16_tbl(lut, idx.lo); r.hi = zc_rt_u8x16_tbl(lut, idx.hi); return r;
}
static inline zc_u8x32 zc_rt_u8x32_tbl_nibble(zc_u8x16 lut, zc_u8x32 idx) {
    zc_u8x32 r; r.lo = zc_rt_u8x16_tbl_nibble(lut, idx.lo); r.hi = zc_rt_u8x16_tbl_nibble(lut, idx.hi); return r;
}
static inline zc_u8x32 zc_rt_u8x32_tbl32(zc_u8x32 lut, zc_u8x32 idx) {
    zc_u8x32 r; r.lo = zc_rt_u8x16_tbl(lut.lo, idx.lo); r.hi = zc_rt_u8x16_tbl(lut.hi, idx.hi); return r;
}
static inline zc_u8x32 zc_rt_u8x32_tbl32_nibble(zc_u8x32 lut, zc_u8x32 idx) {
    zc_u8x32 r; r.lo = zc_rt_u8x16_tbl_nibble(lut.lo, idx.lo); r.hi = zc_rt_u8x16_tbl_nibble(lut.hi, idx.hi); return r;
}
static inline zc_f32x8 zc_rt_f32x8_splat(float x) {
    zc_f32x8 r; r.lo = zc_rt_f32x4_splat(x); r.hi = r.lo; return r;
}
static inline zc_f32x8 zc_rt_f32x8_add(zc_f32x8 a, zc_f32x8 b) {
    zc_f32x8 r; r.lo = zc_rt_f32x4_add(a.lo, b.lo); r.hi = zc_rt_f32x4_add(a.hi, b.hi); return r;
}
static inline zc_f32x8 zc_rt_f32x8_sub(zc_f32x8 a, zc_f32x8 b) {
    zc_f32x8 r; r.lo = zc_rt_f32x4_sub(a.lo, b.lo); r.hi = zc_rt_f32x4_sub(a.hi, b.hi); return r;
}
static inline zc_f32x8 zc_rt_f32x8_mul(zc_f32x8 a, zc_f32x8 b) {
    zc_f32x8 r; r.lo = zc_rt_f32x4_mul(a.lo, b.lo); r.hi = zc_rt_f32x4_mul(a.hi, b.hi); return r;
}
static inline zc_f32x8 zc_rt_f32x8_fma(zc_f32x8 a, zc_f32x8 b, zc_f32x8 c) {
    zc_f32x8 r; r.lo = zc_rt_f32x4_fma(a.lo, b.lo, c.lo); r.hi = zc_rt_f32x4_fma(a.hi, b.hi, c.hi); return r;
}
static inline float zc_rt_f32x8_hsum(zc_f32x8 a) {
    return zc_rt_f32x4_hsum(zc_rt_f32x4_add(a.lo, a.hi));
}
static inline zc_i32x8 zc_rt_i32x8_splat(int32_t x) {
    zc_i32x8 r; r.lo = zc_rt_i32x4_splat(x); r.hi = r.lo; return r;
}
static inline zc_i32x8 zc_rt_i32x8_add(zc_i32x8 a, zc_i32x8 b) {
    zc_i32x8 r; r.lo = zc_rt_i32x4_add(a.lo, b.lo); r.hi = zc_rt_i32x4_add(a.hi, b.hi); return r;
}
static inline zc_i32x8 zc_rt_i32x8_sub(zc_i32x8 a, zc_i32x8 b) {
    zc_i32x8 r; r.lo = zc_rt_i32x4_sub(a.lo, b.lo); r.hi = zc_rt_i32x4_sub(a.hi, b.hi); return r;
}
static inline zc_i32x8 zc_rt_i32x8_mul(zc_i32x8 a, zc_i32x8 b) {
    zc_i32x8 r; r.lo = zc_rt_i32x4_mul(a.lo, b.lo); r.hi = zc_rt_i32x4_mul(a.hi, b.hi); return r;
}
static inline int32_t zc_rt_i32x8_hsum(zc_i32x8 a) {
    return zc_rt_i32x4_hsum(zc_rt_i32x4_add(a.lo, a.hi));
}
static inline zc_u32x8 zc_rt_u32x8_splat(uint32_t x) {
    zc_u32x8 r; r.lo = zc_rt_u32x4_splat(x); r.hi = r.lo; return r;
}
static inline zc_u32x8 zc_rt_u32x8_add(zc_u32x8 a, zc_u32x8 b) {
    zc_u32x8 r; r.lo = zc_rt_u32x4_add(a.lo, b.lo); r.hi = zc_rt_u32x4_add(a.hi, b.hi); return r;
}
static inline zc_u32x8 zc_rt_u32x8_and(zc_u32x8 a, zc_u32x8 b) {
    zc_u32x8 r; r.lo = zc_rt_u32x4_and(a.lo, b.lo); r.hi = zc_rt_u32x4_and(a.hi, b.hi); return r;
}
static inline zc_u32x8 zc_rt_u32x8_or(zc_u32x8 a, zc_u32x8 b) {
    zc_u32x8 r;
    r.lo.v = _mm_or_si128(a.lo.v, b.lo.v);
    r.hi.v = _mm_or_si128(a.hi.v, b.hi.v);
    return r;
}
static inline zc_u32x8 zc_rt_u32x8_xor(zc_u32x8 a, zc_u32x8 b) {
    zc_u32x8 r; r.lo = zc_rt_u32x4_xor(a.lo, b.lo); r.hi = zc_rt_u32x4_xor(a.hi, b.hi); return r;
}
static inline uint32_t zc_rt_u32x8_hsum(zc_u32x8 a) {
    return zc_rt_u32x4_hsum(zc_rt_u32x4_add(a.lo, a.hi));
}

#else /* 100% Portable ISO C11 256-Bit Scalar Fallback */
#  define ZC_RT_SIMD256_SCALAR 1

typedef struct { _Alignas(32) uint8_t  lanes[32]; } zc_u8x32;
typedef struct { _Alignas(32) int32_t  lanes[8];  } zc_i32x8;
typedef struct { _Alignas(32) uint32_t lanes[8];  } zc_u32x8;
typedef struct { _Alignas(32) float    lanes[8];  } zc_f32x8;

static inline zc_u8x32 zc_rt_u8x32_splat(uint8_t b) {
    zc_u8x32 r;
    for (unsigned k = 0u; k < 32u; ++k) r.lanes[k] = b;
    return r;
}
static inline zc_u8x32 zc_rt_u8x32_and(zc_u8x32 a, zc_u8x32 b) {
    zc_u8x32 r;
    for (unsigned k = 0u; k < 32u; ++k) r.lanes[k] = (uint8_t)(a.lanes[k] & b.lanes[k]);
    return r;
}
static inline zc_u8x32 zc_rt_u8x32_or(zc_u8x32 a, zc_u8x32 b) {
    zc_u8x32 r;
    for (unsigned k = 0u; k < 32u; ++k) r.lanes[k] = (uint8_t)(a.lanes[k] | b.lanes[k]);
    return r;
}
static inline zc_u8x32 zc_rt_u8x32_xor(zc_u8x32 a, zc_u8x32 b) {
    zc_u8x32 r;
    for (unsigned k = 0u; k < 32u; ++k) r.lanes[k] = (uint8_t)(a.lanes[k] ^ b.lanes[k]);
    return r;
}
static inline zc_u8x32 zc_rt_u8x32_add(zc_u8x32 a, zc_u8x32 b) {
    zc_u8x32 r;
    for (unsigned k = 0u; k < 32u; ++k) r.lanes[k] = (uint8_t)(a.lanes[k] + b.lanes[k]);
    return r;
}
static inline zc_u8x32 zc_rt_u8x32_shr4(zc_u8x32 a) {
    zc_u8x32 r;
    for (unsigned k = 0u; k < 32u; ++k) r.lanes[k] = (uint8_t)(a.lanes[k] >> 4u);
    return r;
}
static inline zc_u8x32 zc_rt_u8x32_tbl(zc_u8x16 lut, zc_u8x32 idx) {
    uint8_t lb[16];
    memcpy(lb, &lut, 16u);
    zc_u8x32 r;
    for (unsigned k = 0u; k < 32u; ++k) {
        r.lanes[k] = (idx.lanes[k] < 16u) ? lb[idx.lanes[k]] : 0u;
    }
    return r;
}
static inline zc_u8x32 zc_rt_u8x32_tbl_nibble(zc_u8x16 lut, zc_u8x32 idx) {
    return zc_rt_u8x32_tbl(lut, idx);
}
static inline zc_u8x32 zc_rt_u8x32_tbl32(zc_u8x32 lut, zc_u8x32 idx) {
    zc_u8x32 r;
    for (unsigned k = 0u; k < 16u; ++k) {
        r.lanes[k] = (idx.lanes[k] < 16u) ? lut.lanes[idx.lanes[k]] : 0u;
    }
    for (unsigned k = 0u; k < 16u; ++k) {
        r.lanes[16u + k] = (idx.lanes[16u + k] < 16u) ? lut.lanes[16u + idx.lanes[16u + k]] : 0u;
    }
    return r;
}
static inline zc_u8x32 zc_rt_u8x32_tbl32_nibble(zc_u8x32 lut, zc_u8x32 idx) {
    return zc_rt_u8x32_tbl32(lut, idx);
}

static inline zc_f32x8 zc_rt_f32x8_splat(float x) {
    zc_f32x8 r;
    for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = x;
    return r;
}
static inline zc_f32x8 zc_rt_f32x8_add(zc_f32x8 a, zc_f32x8 b) {
    zc_f32x8 r;
    for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = a.lanes[k] + b.lanes[k];
    return r;
}
static inline zc_f32x8 zc_rt_f32x8_sub(zc_f32x8 a, zc_f32x8 b) {
    zc_f32x8 r;
    for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = a.lanes[k] - b.lanes[k];
    return r;
}
static inline zc_f32x8 zc_rt_f32x8_mul(zc_f32x8 a, zc_f32x8 b) {
    zc_f32x8 r;
    for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = a.lanes[k] * b.lanes[k];
    return r;
}
static inline zc_f32x8 zc_rt_f32x8_fma(zc_f32x8 a, zc_f32x8 b, zc_f32x8 c) {
    zc_f32x8 r;
    for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = fmaf(a.lanes[k], b.lanes[k], c.lanes[k]);
    return r;
}
static inline float zc_rt_f32x8_hsum(zc_f32x8 a) {
    float s0 = a.lanes[0] + a.lanes[4];
    float s1 = a.lanes[1] + a.lanes[5];
    float s2 = a.lanes[2] + a.lanes[6];
    float s3 = a.lanes[3] + a.lanes[7];
    return (s0 + s1) + (s2 + s3);
}

static inline zc_i32x8 zc_rt_i32x8_splat(int32_t x) {
    zc_i32x8 r;
    for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = x;
    return r;
}
static inline zc_i32x8 zc_rt_i32x8_add(zc_i32x8 a, zc_i32x8 b) {
    zc_i32x8 r;
    for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = (int32_t)((uint32_t)a.lanes[k] + (uint32_t)b.lanes[k]);
    return r;
}
static inline zc_i32x8 zc_rt_i32x8_sub(zc_i32x8 a, zc_i32x8 b) {
    zc_i32x8 r;
    for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = (int32_t)((uint32_t)a.lanes[k] - (uint32_t)b.lanes[k]);
    return r;
}
static inline zc_i32x8 zc_rt_i32x8_mul(zc_i32x8 a, zc_i32x8 b) {
    zc_i32x8 r;
    for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = (int32_t)((uint32_t)a.lanes[k] * (uint32_t)b.lanes[k]);
    return r;
}
static inline int32_t zc_rt_i32x8_hsum(zc_i32x8 a) {
    uint32_t s = 0u;
    for (unsigned k = 0u; k < 8u; ++k) s += (uint32_t)a.lanes[k];
    return (int32_t)s;
}

static inline zc_u32x8 zc_rt_u32x8_splat(uint32_t x) {
    zc_u32x8 r;
    for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = x;
    return r;
}
static inline zc_u32x8 zc_rt_u32x8_add(zc_u32x8 a, zc_u32x8 b) {
    zc_u32x8 r;
    for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = a.lanes[k] + b.lanes[k];
    return r;
}
static inline zc_u32x8 zc_rt_u32x8_and(zc_u32x8 a, zc_u32x8 b) {
    zc_u32x8 r;
    for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = a.lanes[k] & b.lanes[k];
    return r;
}
static inline zc_u32x8 zc_rt_u32x8_or(zc_u32x8 a, zc_u32x8 b) {
    zc_u32x8 r;
    for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = a.lanes[k] | b.lanes[k];
    return r;
}
static inline zc_u32x8 zc_rt_u32x8_xor(zc_u32x8 a, zc_u32x8 b) {
    zc_u32x8 r;
    for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = a.lanes[k] ^ b.lanes[k];
    return r;
}
static inline uint32_t zc_rt_u32x8_hsum(zc_u32x8 a) {
    uint32_t s = 0u;
    for (unsigned k = 0u; k < 8u; ++k) s += a.lanes[k];
    return s;
}

#endif

_Static_assert(sizeof(zc_u8x32) == 32u, "zc_u8x32 must be 32 bytes");
_Static_assert(sizeof(zc_i32x8) == 32u, "zc_i32x8 must be 32 bytes");
_Static_assert(sizeof(zc_u32x8) == 32u, "zc_u32x8 must be 32 bytes");
_Static_assert(sizeof(zc_f32x8) == 32u, "zc_f32x8 must be 32 bytes");

/* Strict-aliasing-safe, alignment-safe 32-byte SIMD load/store primitives (compile to VMOVDQU/VMOVUPS or dual LD1) */

#if defined(ZC_RT_SIMD256_NEON)

static inline zc_u8x32 zc_rt_u8x32_load_u(const void *p) {
    const uint8_t *bp = (const uint8_t *)p;
    zc_u8x32 r;
    r.lo = vld1q_u8(bp);
    r.hi = vld1q_u8(bp + 16u);
    return r;
}
static inline void zc_rt_u8x32_store_u(void *p, zc_u8x32 v) {
    uint8_t *bp = (uint8_t *)p;
    vst1q_u8(bp, v.lo);
    vst1q_u8(bp + 16u, v.hi);
}

static inline zc_i32x8 zc_rt_i32x8_load_u(const void *p) {
    const uint8_t *bp = (const uint8_t *)p;
    zc_i32x8 r;
    r.lo = vreinterpretq_s32_u8(vld1q_u8(bp));
    r.hi = vreinterpretq_s32_u8(vld1q_u8(bp + 16u));
    return r;
}
static inline void zc_rt_i32x8_store_u(void *p, zc_i32x8 v) {
    uint8_t *bp = (uint8_t *)p;
    vst1q_u8(bp, vreinterpretq_u8_s32(v.lo));
    vst1q_u8(bp + 16u, vreinterpretq_u8_s32(v.hi));
}

static inline zc_u32x8 zc_rt_u32x8_load_u(const void *p) {
    const uint8_t *bp = (const uint8_t *)p;
    zc_u32x8 r;
    r.lo = vreinterpretq_u32_u8(vld1q_u8(bp));
    r.hi = vreinterpretq_u32_u8(vld1q_u8(bp + 16u));
    return r;
}
static inline void zc_rt_u32x8_store_u(void *p, zc_u32x8 v) {
    uint8_t *bp = (uint8_t *)p;
    vst1q_u8(bp, vreinterpretq_u8_u32(v.lo));
    vst1q_u8(bp + 16u, vreinterpretq_u8_u32(v.hi));
}

static inline zc_f32x8 zc_rt_f32x8_load_u(const void *p) {
    const uint8_t *bp = (const uint8_t *)p;
    zc_f32x8 r;
    r.lo = vreinterpretq_f32_u8(vld1q_u8(bp));
    r.hi = vreinterpretq_f32_u8(vld1q_u8(bp + 16u));
    return r;
}
static inline void zc_rt_f32x8_store_u(void *p, zc_f32x8 v) {
    uint8_t *bp = (uint8_t *)p;
    vst1q_u8(bp, vreinterpretq_u8_f32(v.lo));
    vst1q_u8(bp + 16u, vreinterpretq_u8_f32(v.hi));
}

#else

static inline zc_u8x32 zc_rt_u8x32_load_u(const void *p) {
    zc_u8x32 r;
    memcpy(&r, p, 32u);
    return r;
}
static inline void zc_rt_u8x32_store_u(void *p, zc_u8x32 v) {
    memcpy(p, &v, 32u);
}

static inline zc_i32x8 zc_rt_i32x8_load_u(const void *p) {
    zc_i32x8 r;
    memcpy(&r, p, 32u);
    return r;
}
static inline void zc_rt_i32x8_store_u(void *p, zc_i32x8 v) {
    memcpy(p, &v, 32u);
}

static inline zc_u32x8 zc_rt_u32x8_load_u(const void *p) {
    zc_u32x8 r;
    memcpy(&r, p, 32u);
    return r;
}
static inline void zc_rt_u32x8_store_u(void *p, zc_u32x8 v) {
    memcpy(p, &v, 32u);
}

static inline zc_f32x8 zc_rt_f32x8_load_u(const void *p) {
    zc_f32x8 r;
    memcpy(&r, p, 32u);
    return r;
}
static inline void zc_rt_f32x8_store_u(void *p, zc_f32x8 v) {
    memcpy(p, &v, 32u);
}

#endif

/* =========================================================================
 * 9C. Wave 2 Portable SIMD Algebra Expansion (#23)
 *     - New 128-bit types: zc_f64x2, zc_i64x2, zc_u64x2, zc_i16x8
 *     - New 256-bit types: zc_f64x4, zc_i64x4, zc_u64x4, zc_i16x16
 *     - Comparisons & predicates: *_cmpeq, *_cmplt, *_cmpgt, *_movemask
 *     - Math: *_min, *_max, *_abs, *_sqrt (floats)
 *     - Aligned loads/stores (*_load_aligned, *_store_aligned) & streaming
 *       stores (*_stream_store) across all 128-bit and 256-bit types
 *     - Backends: ARM64 NEON, x86-64 SSE2/AVX2, strict ISO C11 scalar
 * ========================================================================= */

#if defined(__GNUC__) || defined(__clang__)
#  define ZC_RT_ASSUME_ALIGNED(p, a) __builtin_assume_aligned((p), (a))
#else
#  define ZC_RT_ASSUME_ALIGNED(p, a) (p)
#endif

/* ----- 9C.1: 128-Bit Expanded Types, Predicates & Math ----- */

#if defined(ZC_RT_SIMD_NEON)

#if defined(__aarch64__) || defined(_M_ARM64)
typedef struct { _Alignas(16) float64x2_t v; } zc_f64x2;
#else
typedef struct { _Alignas(16) double lanes[2]; } zc_f64x2;
#endif
typedef struct { _Alignas(16) int64x2_t  v; } zc_i64x2;
typedef struct { _Alignas(16) uint64x2_t v; } zc_u64x2;
typedef struct { _Alignas(16) int16x8_t  v; } zc_i16x8;

/* Expanded u8x16 predicates & math (NEON) */
static inline zc_u8x16 zc_rt_u8x16_min(zc_u8x16 a, zc_u8x16 b) {
    zc_u8x16 r; r.v = vminq_u8(a.v, b.v); return r;
}
static inline zc_u8x16 zc_rt_u8x16_max(zc_u8x16 a, zc_u8x16 b) {
    zc_u8x16 r; r.v = vmaxq_u8(a.v, b.v); return r;
}
static inline zc_u8x16 zc_rt_u8x16_cmpeq(zc_u8x16 a, zc_u8x16 b) {
    zc_u8x16 r; r.v = vceqq_u8(a.v, b.v); return r;
}
static inline zc_u8x16 zc_rt_u8x16_cmplt(zc_u8x16 a, zc_u8x16 b) {
    zc_u8x16 r; r.v = vcltq_u8(a.v, b.v); return r;
}
static inline zc_u8x16 zc_rt_u8x16_cmpgt(zc_u8x16 a, zc_u8x16 b) {
    zc_u8x16 r; r.v = vcgtq_u8(a.v, b.v); return r;
}
static inline uint32_t zc_rt_u8x16_movemask(zc_u8x16 a) {
    static const uint8_t weights[16] = {
        1u, 2u, 4u, 8u, 16u, 32u, 64u, 128u,
        1u, 2u, 4u, 8u, 16u, 32u, 64u, 128u
    };
    uint8x16_t msb = vreinterpretq_u8_s8(vshrq_n_s8(vreinterpretq_s8_u8(a.v), 7));
    uint8x16_t w   = vandq_u8(msb, vld1q_u8(weights));
#if defined(__aarch64__) || defined(_M_ARM64)
    uint32_t lo = (uint32_t)vaddv_u8(vget_low_u8(w));
    uint32_t hi = (uint32_t)vaddv_u8(vget_high_u8(w));
    return lo | (hi << 8u);
#else
    uint8x8_t p0 = vpadd_u8(vget_low_u8(w), vget_high_u8(w));
    uint8x8_t p1 = vpadd_u8(p0, p0);
    uint8x8_t p2 = vpadd_u8(p1, p1);
    return (uint32_t)vget_lane_u8(p2, 0) | ((uint32_t)vget_lane_u8(p2, 1) << 8u);
#endif
}

/* Expanded i32x4 / u32x4 / f32x4 predicates & math (NEON) */
static inline zc_i32x4 zc_rt_i32x4_min(zc_i32x4 a, zc_i32x4 b) {
    zc_i32x4 r; r.v = vminq_s32(a.v, b.v); return r;
}
static inline zc_i32x4 zc_rt_i32x4_max(zc_i32x4 a, zc_i32x4 b) {
    zc_i32x4 r; r.v = vmaxq_s32(a.v, b.v); return r;
}
static inline zc_i32x4 zc_rt_i32x4_abs(zc_i32x4 a) {
    zc_i32x4 r; r.v = vabsq_s32(a.v); return r;
}
static inline zc_u32x4 zc_rt_i32x4_cmpeq(zc_i32x4 a, zc_i32x4 b) {
    zc_u32x4 r; r.v = vceqq_s32(a.v, b.v); return r;
}
static inline zc_u32x4 zc_rt_i32x4_cmplt(zc_i32x4 a, zc_i32x4 b) {
    zc_u32x4 r; r.v = vcltq_s32(a.v, b.v); return r;
}
static inline zc_u32x4 zc_rt_i32x4_cmpgt(zc_i32x4 a, zc_i32x4 b) {
    zc_u32x4 r; r.v = vcgtq_s32(a.v, b.v); return r;
}
static inline uint32_t zc_rt_neon_movemask_u32x4(uint32x4_t u) {
    static const uint32_t weights[4] = { 1u, 2u, 4u, 8u };
    uint32x4_t msb = vreinterpretq_u32_s32(vshrq_n_s32(vreinterpretq_s32_u32(u), 31));
    uint32x4_t w   = vandq_u32(msb, vld1q_u32(weights));
    return zc_rt_neon_hsum_u32(w);
}
static inline uint32_t zc_rt_i32x4_movemask(zc_i32x4 a) {
    return zc_rt_neon_movemask_u32x4(vreinterpretq_u32_s32(a.v));
}
static inline zc_i32x4 zc_rt_i32x4_select(zc_u32x4 mask, zc_i32x4 a, zc_i32x4 b) {
    zc_i32x4 r;
    uint32x4_t lm = vreinterpretq_u32_s32(vshrq_n_s32(vreinterpretq_s32_u32(mask.v), 31));
    r.v = vbslq_s32(lm, a.v, b.v);
    return r;
}

static inline zc_u32x4 zc_rt_u32x4_min(zc_u32x4 a, zc_u32x4 b) {
    zc_u32x4 r; r.v = vminq_u32(a.v, b.v); return r;
}
static inline zc_u32x4 zc_rt_u32x4_max(zc_u32x4 a, zc_u32x4 b) {
    zc_u32x4 r; r.v = vmaxq_u32(a.v, b.v); return r;
}
static inline zc_u32x4 zc_rt_u32x4_cmpeq(zc_u32x4 a, zc_u32x4 b) {
    zc_u32x4 r; r.v = vceqq_u32(a.v, b.v); return r;
}
static inline zc_u32x4 zc_rt_u32x4_cmplt(zc_u32x4 a, zc_u32x4 b) {
    zc_u32x4 r; r.v = vcltq_u32(a.v, b.v); return r;
}
static inline zc_u32x4 zc_rt_u32x4_cmpgt(zc_u32x4 a, zc_u32x4 b) {
    zc_u32x4 r; r.v = vcgtq_u32(a.v, b.v); return r;
}
static inline uint32_t zc_rt_u32x4_movemask(zc_u32x4 a) {
    return zc_rt_neon_movemask_u32x4(a.v);
}
static inline zc_u32x4 zc_rt_u32x4_select(zc_u32x4 mask, zc_u32x4 a, zc_u32x4 b) {
    zc_u32x4 r;
    uint32x4_t lm = vreinterpretq_u32_s32(vshrq_n_s32(vreinterpretq_s32_u32(mask.v), 31));
    r.v = vbslq_u32(lm, a.v, b.v);
    return r;
}

static inline zc_f32x4 zc_rt_f32x4_min(zc_f32x4 a, zc_f32x4 b) {
    zc_f32x4 r; r.v = vminq_f32(a.v, b.v); return r;
}
static inline zc_f32x4 zc_rt_f32x4_max(zc_f32x4 a, zc_f32x4 b) {
    zc_f32x4 r; r.v = vmaxq_f32(a.v, b.v); return r;
}
static inline zc_f32x4 zc_rt_f32x4_abs(zc_f32x4 a) {
    zc_f32x4 r; r.v = vabsq_f32(a.v); return r;
}
static inline zc_f32x4 zc_rt_f32x4_sqrt(zc_f32x4 a) {
    zc_f32x4 r;
#if defined(__aarch64__) || defined(_M_ARM64)
    r.v = vsqrtq_f32(a.v);
#else
    float f[4];
    memcpy(f, &a, 16u);
    for (unsigned k = 0u; k < 4u; ++k) f[k] = sqrtf(f[k]);
    memcpy(&r, f, 16u);
#endif
    return r;
}
static inline zc_u32x4 zc_rt_f32x4_cmpeq(zc_f32x4 a, zc_f32x4 b) {
    zc_u32x4 r; r.v = vceqq_f32(a.v, b.v); return r;
}
static inline zc_u32x4 zc_rt_f32x4_cmplt(zc_f32x4 a, zc_f32x4 b) {
    zc_u32x4 r; r.v = vcltq_f32(a.v, b.v); return r;
}
static inline zc_u32x4 zc_rt_f32x4_cmpgt(zc_f32x4 a, zc_f32x4 b) {
    zc_u32x4 r; r.v = vcgtq_f32(a.v, b.v); return r;
}
static inline uint32_t zc_rt_f32x4_movemask(zc_f32x4 a) {
    return zc_rt_neon_movemask_u32x4(vreinterpretq_u32_f32(a.v));
}

/* i16x8 (NEON) */
static inline zc_i16x8 zc_rt_i16x8_splat(int16_t x) {
    zc_i16x8 r; r.v = vdupq_n_s16(x); return r;
}
static inline zc_i16x8 zc_rt_i16x8_add(zc_i16x8 a, zc_i16x8 b) {
    zc_i16x8 r; r.v = vaddq_s16(a.v, b.v); return r;
}
static inline zc_i16x8 zc_rt_i16x8_sub(zc_i16x8 a, zc_i16x8 b) {
    zc_i16x8 r; r.v = vsubq_s16(a.v, b.v); return r;
}
static inline zc_i16x8 zc_rt_i16x8_mul(zc_i16x8 a, zc_i16x8 b) {
    zc_i16x8 r; r.v = vmulq_s16(a.v, b.v); return r;
}
static inline zc_i16x8 zc_rt_i16x8_and(zc_i16x8 a, zc_i16x8 b) {
    zc_i16x8 r; r.v = vandq_s16(a.v, b.v); return r;
}
static inline zc_i16x8 zc_rt_i16x8_or(zc_i16x8 a, zc_i16x8 b) {
    zc_i16x8 r; r.v = vorrq_s16(a.v, b.v); return r;
}
static inline zc_i16x8 zc_rt_i16x8_xor(zc_i16x8 a, zc_i16x8 b) {
    zc_i16x8 r; r.v = veorq_s16(a.v, b.v); return r;
}
static inline int16_t zc_rt_i16x8_hsum(zc_i16x8 a) {
#if defined(__aarch64__) || defined(_M_ARM64)
    return vaddvq_s16(a.v);
#else
    int16x4_t s = vadd_s16(vget_low_s16(a.v), vget_high_s16(a.v));
    s = vpadd_s16(s, s);
    s = vpadd_s16(s, s);
    return vget_lane_s16(s, 0);
#endif
}
static inline zc_i16x8 zc_rt_i16x8_min(zc_i16x8 a, zc_i16x8 b) {
    zc_i16x8 r; r.v = vminq_s16(a.v, b.v); return r;
}
static inline zc_i16x8 zc_rt_i16x8_max(zc_i16x8 a, zc_i16x8 b) {
    zc_i16x8 r; r.v = vmaxq_s16(a.v, b.v); return r;
}
static inline zc_i16x8 zc_rt_i16x8_abs(zc_i16x8 a) {
    zc_i16x8 r; r.v = vabsq_s16(a.v); return r;
}
static inline zc_i16x8 zc_rt_i16x8_cmpeq(zc_i16x8 a, zc_i16x8 b) {
    zc_i16x8 r; r.v = vreinterpretq_s16_u16(vceqq_s16(a.v, b.v)); return r;
}
static inline zc_i16x8 zc_rt_i16x8_cmplt(zc_i16x8 a, zc_i16x8 b) {
    zc_i16x8 r; r.v = vreinterpretq_s16_u16(vcltq_s16(a.v, b.v)); return r;
}
static inline zc_i16x8 zc_rt_i16x8_cmpgt(zc_i16x8 a, zc_i16x8 b) {
    zc_i16x8 r; r.v = vreinterpretq_s16_u16(vcgtq_s16(a.v, b.v)); return r;
}
static inline uint32_t zc_rt_i16x8_movemask(zc_i16x8 a) {
    static const uint16_t weights[8] = { 1u, 2u, 4u, 8u, 16u, 32u, 64u, 128u };
    uint16x8_t msb = vreinterpretq_u16_s16(vshrq_n_s16(a.v, 15));
    uint16x8_t w   = vandq_u16(msb, vld1q_u16(weights));
#if defined(__aarch64__) || defined(_M_ARM64)
    return (uint32_t)vaddvq_u16(w);
#else
    uint16x4_t s = vadd_u16(vget_low_u16(w), vget_high_u16(w));
    s = vpadd_u16(s, s);
    s = vpadd_u16(s, s);
    return (uint32_t)vget_lane_u16(s, 0);
#endif
}
static inline zc_i16x8 zc_rt_i16x8_select(zc_i16x8 mask, zc_i16x8 a, zc_i16x8 b) {
    zc_i16x8 r;
    uint16x8_t lm = vreinterpretq_u16_s16(vshrq_n_s16(mask.v, 15));
    r.v = vbslq_s16(lm, a.v, b.v);
    return r;
}

/* i64x2 & u64x2 (NEON) */
static inline zc_i64x2 zc_rt_i64x2_splat(int64_t x) {
    zc_i64x2 r; r.v = vdupq_n_s64(x); return r;
}
static inline zc_i64x2 zc_rt_i64x2_add(zc_i64x2 a, zc_i64x2 b) {
    zc_i64x2 r; r.v = vaddq_s64(a.v, b.v); return r;
}
static inline zc_i64x2 zc_rt_i64x2_sub(zc_i64x2 a, zc_i64x2 b) {
    zc_i64x2 r; r.v = vsubq_s64(a.v, b.v); return r;
}
static inline zc_i64x2 zc_rt_i64x2_mul(zc_i64x2 a, zc_i64x2 b) {
    uint64_t a0 = (uint64_t)vgetq_lane_s64(a.v, 0), a1 = (uint64_t)vgetq_lane_s64(a.v, 1);
    uint64_t b0 = (uint64_t)vgetq_lane_s64(b.v, 0), b1 = (uint64_t)vgetq_lane_s64(b.v, 1);
    int64_t lanes[2];
    lanes[0] = (int64_t)(a0 * b0);
    lanes[1] = (int64_t)(a1 * b1);
    zc_i64x2 r; r.v = vld1q_s64(lanes); return r;
}
static inline zc_i64x2 zc_rt_i64x2_and(zc_i64x2 a, zc_i64x2 b) {
    zc_i64x2 r; r.v = vandq_s64(a.v, b.v); return r;
}
static inline zc_i64x2 zc_rt_i64x2_or(zc_i64x2 a, zc_i64x2 b) {
    zc_i64x2 r; r.v = vorrq_s64(a.v, b.v); return r;
}
static inline zc_i64x2 zc_rt_i64x2_xor(zc_i64x2 a, zc_i64x2 b) {
    zc_i64x2 r; r.v = veorq_s64(a.v, b.v); return r;
}
static inline int64_t zc_rt_i64x2_hsum(zc_i64x2 a) {
#if defined(__aarch64__) || defined(_M_ARM64)
    return vaddvq_s64(a.v);
#else
    return (int64_t)((uint64_t)vgetq_lane_s64(a.v, 0) + (uint64_t)vgetq_lane_s64(a.v, 1));
#endif
}
static inline zc_u64x2 zc_rt_i64x2_cmpeq(zc_i64x2 a, zc_i64x2 b) {
    zc_u64x2 r;
#if defined(__aarch64__) || defined(_M_ARM64)
    r.v = vceqq_s64(a.v, b.v);
#else
    uint64_t m[2];
    m[0] = (vgetq_lane_s64(a.v, 0) == vgetq_lane_s64(b.v, 0)) ? UINT64_MAX : 0u;
    m[1] = (vgetq_lane_s64(a.v, 1) == vgetq_lane_s64(b.v, 1)) ? UINT64_MAX : 0u;
    r.v = vld1q_u64(m);
#endif
    return r;
}
static inline zc_u64x2 zc_rt_i64x2_cmplt(zc_i64x2 a, zc_i64x2 b) {
    zc_u64x2 r;
#if defined(__aarch64__) || defined(_M_ARM64)
    r.v = vcltq_s64(a.v, b.v);
#else
    uint64_t m[2];
    m[0] = (vgetq_lane_s64(a.v, 0) < vgetq_lane_s64(b.v, 0)) ? UINT64_MAX : 0u;
    m[1] = (vgetq_lane_s64(a.v, 1) < vgetq_lane_s64(b.v, 1)) ? UINT64_MAX : 0u;
    r.v = vld1q_u64(m);
#endif
    return r;
}
static inline zc_u64x2 zc_rt_i64x2_cmpgt(zc_i64x2 a, zc_i64x2 b) {
    zc_u64x2 r;
#if defined(__aarch64__) || defined(_M_ARM64)
    r.v = vcgtq_s64(a.v, b.v);
#else
    uint64_t m[2];
    m[0] = (vgetq_lane_s64(a.v, 0) > vgetq_lane_s64(b.v, 0)) ? UINT64_MAX : 0u;
    m[1] = (vgetq_lane_s64(a.v, 1) > vgetq_lane_s64(b.v, 1)) ? UINT64_MAX : 0u;
    r.v = vld1q_u64(m);
#endif
    return r;
}
static inline zc_i64x2 zc_rt_i64x2_min(zc_i64x2 a, zc_i64x2 b) {
    zc_i64x2 r; r.v = vbslq_s64(zc_rt_i64x2_cmplt(a, b).v, a.v, b.v); return r;
}
static inline zc_i64x2 zc_rt_i64x2_max(zc_i64x2 a, zc_i64x2 b) {
    zc_i64x2 r; r.v = vbslq_s64(zc_rt_i64x2_cmpgt(a, b).v, a.v, b.v); return r;
}
static inline zc_i64x2 zc_rt_i64x2_abs(zc_i64x2 a) {
    zc_i64x2 r;
#if defined(__aarch64__) || defined(_M_ARM64)
    r.v = vabsq_s64(a.v);
#else
    int64_t s0 = vgetq_lane_s64(a.v, 0), s1 = vgetq_lane_s64(a.v, 1);
    int64_t lanes[2];
    lanes[0] = (s0 < 0) ? (int64_t)(UINT64_C(0) - (uint64_t)s0) : s0;
    lanes[1] = (s1 < 0) ? (int64_t)(UINT64_C(0) - (uint64_t)s1) : s1;
    r.v = vld1q_s64(lanes);
#endif
    return r;
}
static inline uint32_t zc_rt_neon_movemask_u64x2(uint64x2_t u) {
    uint64_t b0 = vgetq_lane_u64(u, 0) >> 63u;
    uint64_t b1 = vgetq_lane_u64(u, 1) >> 63u;
    return (uint32_t)(b0 | (b1 << 1u));
}
static inline uint32_t zc_rt_i64x2_movemask(zc_i64x2 a) {
    return zc_rt_neon_movemask_u64x2(vreinterpretq_u64_s64(a.v));
}
static inline zc_i64x2 zc_rt_i64x2_select(zc_u64x2 mask, zc_i64x2 a, zc_i64x2 b) {
    zc_i64x2 r;
    uint64x2_t lm = vreinterpretq_u64_s64(vshrq_n_s64(vreinterpretq_s64_u64(mask.v), 63));
    r.v = vbslq_s64(lm, a.v, b.v);
    return r;
}

static inline zc_u64x2 zc_rt_u64x2_splat(uint64_t x) {
    zc_u64x2 r; r.v = vdupq_n_u64(x); return r;
}
static inline zc_u64x2 zc_rt_u64x2_add(zc_u64x2 a, zc_u64x2 b) {
    zc_u64x2 r; r.v = vaddq_u64(a.v, b.v); return r;
}
static inline zc_u64x2 zc_rt_u64x2_sub(zc_u64x2 a, zc_u64x2 b) {
    zc_u64x2 r; r.v = vsubq_u64(a.v, b.v); return r;
}
static inline zc_u64x2 zc_rt_u64x2_mul(zc_u64x2 a, zc_u64x2 b) {
    uint64_t lanes[2];
    lanes[0] = vgetq_lane_u64(a.v, 0) * vgetq_lane_u64(b.v, 0);
    lanes[1] = vgetq_lane_u64(a.v, 1) * vgetq_lane_u64(b.v, 1);
    zc_u64x2 r; r.v = vld1q_u64(lanes); return r;
}
static inline zc_u64x2 zc_rt_u64x2_and(zc_u64x2 a, zc_u64x2 b) {
    zc_u64x2 r; r.v = vandq_u64(a.v, b.v); return r;
}
static inline zc_u64x2 zc_rt_u64x2_or(zc_u64x2 a, zc_u64x2 b) {
    zc_u64x2 r; r.v = vorrq_u64(a.v, b.v); return r;
}
static inline zc_u64x2 zc_rt_u64x2_xor(zc_u64x2 a, zc_u64x2 b) {
    zc_u64x2 r; r.v = veorq_u64(a.v, b.v); return r;
}
static inline uint64_t zc_rt_u64x2_hsum(zc_u64x2 a) {
#if defined(__aarch64__) || defined(_M_ARM64)
    return vaddvq_u64(a.v);
#else
    return vgetq_lane_u64(a.v, 0) + vgetq_lane_u64(a.v, 1);
#endif
}
static inline zc_u64x2 zc_rt_u64x2_cmpeq(zc_u64x2 a, zc_u64x2 b) {
    zc_u64x2 r;
#if defined(__aarch64__) || defined(_M_ARM64)
    r.v = vceqq_u64(a.v, b.v);
#else
    uint64_t m[2];
    m[0] = (vgetq_lane_u64(a.v, 0) == vgetq_lane_u64(b.v, 0)) ? UINT64_MAX : 0u;
    m[1] = (vgetq_lane_u64(a.v, 1) == vgetq_lane_u64(b.v, 1)) ? UINT64_MAX : 0u;
    r.v = vld1q_u64(m);
#endif
    return r;
}
static inline zc_u64x2 zc_rt_u64x2_cmplt(zc_u64x2 a, zc_u64x2 b) {
    zc_u64x2 r;
#if defined(__aarch64__) || defined(_M_ARM64)
    r.v = vcltq_u64(a.v, b.v);
#else
    uint64_t m[2];
    m[0] = (vgetq_lane_u64(a.v, 0) < vgetq_lane_u64(b.v, 0)) ? UINT64_MAX : 0u;
    m[1] = (vgetq_lane_u64(a.v, 1) < vgetq_lane_u64(b.v, 1)) ? UINT64_MAX : 0u;
    r.v = vld1q_u64(m);
#endif
    return r;
}
static inline zc_u64x2 zc_rt_u64x2_cmpgt(zc_u64x2 a, zc_u64x2 b) {
    zc_u64x2 r;
#if defined(__aarch64__) || defined(_M_ARM64)
    r.v = vcgtq_u64(a.v, b.v);
#else
    uint64_t m[2];
    m[0] = (vgetq_lane_u64(a.v, 0) > vgetq_lane_u64(b.v, 0)) ? UINT64_MAX : 0u;
    m[1] = (vgetq_lane_u64(a.v, 1) > vgetq_lane_u64(b.v, 1)) ? UINT64_MAX : 0u;
    r.v = vld1q_u64(m);
#endif
    return r;
}
static inline zc_u64x2 zc_rt_u64x2_min(zc_u64x2 a, zc_u64x2 b) {
    zc_u64x2 r; r.v = vbslq_u64(zc_rt_u64x2_cmplt(a, b).v, a.v, b.v); return r;
}
static inline zc_u64x2 zc_rt_u64x2_max(zc_u64x2 a, zc_u64x2 b) {
    zc_u64x2 r; r.v = vbslq_u64(zc_rt_u64x2_cmpgt(a, b).v, a.v, b.v); return r;
}
static inline uint32_t zc_rt_u64x2_movemask(zc_u64x2 a) {
    return zc_rt_neon_movemask_u64x2(a.v);
}
static inline zc_u64x2 zc_rt_u64x2_select(zc_u64x2 mask, zc_u64x2 a, zc_u64x2 b) {
    zc_u64x2 r;
    uint64x2_t lm = vreinterpretq_u64_s64(vshrq_n_s64(vreinterpretq_s64_u64(mask.v), 63));
    r.v = vbslq_u64(lm, a.v, b.v);
    return r;
}

/* f64x2 (AArch64 NEON / ARMv7 scalar) */
#if defined(__aarch64__) || defined(_M_ARM64)
static inline zc_f64x2 zc_rt_f64x2_splat(double x) {
    zc_f64x2 r; r.v = vdupq_n_f64(x); return r;
}
static inline zc_f64x2 zc_rt_f64x2_add(zc_f64x2 a, zc_f64x2 b) {
    zc_f64x2 r; r.v = vaddq_f64(a.v, b.v); return r;
}
static inline zc_f64x2 zc_rt_f64x2_sub(zc_f64x2 a, zc_f64x2 b) {
    zc_f64x2 r; r.v = vsubq_f64(a.v, b.v); return r;
}
static inline zc_f64x2 zc_rt_f64x2_mul(zc_f64x2 a, zc_f64x2 b) {
    zc_f64x2 r; r.v = vmulq_f64(a.v, b.v); return r;
}
static inline zc_f64x2 zc_rt_f64x2_fma(zc_f64x2 a, zc_f64x2 b, zc_f64x2 c) {
    zc_f64x2 r; r.v = vfmaq_f64(c.v, a.v, b.v); return r;
}
static inline double zc_rt_f64x2_hsum(zc_f64x2 a) {
    return vaddvq_f64(a.v);
}
static inline zc_f64x2 zc_rt_f64x2_min(zc_f64x2 a, zc_f64x2 b) {
    zc_f64x2 r; r.v = vminq_f64(a.v, b.v); return r;
}
static inline zc_f64x2 zc_rt_f64x2_max(zc_f64x2 a, zc_f64x2 b) {
    zc_f64x2 r; r.v = vmaxq_f64(a.v, b.v); return r;
}
static inline zc_f64x2 zc_rt_f64x2_abs(zc_f64x2 a) {
    zc_f64x2 r; r.v = vabsq_f64(a.v); return r;
}
static inline zc_f64x2 zc_rt_f64x2_sqrt(zc_f64x2 a) {
    zc_f64x2 r; r.v = vsqrtq_f64(a.v); return r;
}
static inline zc_u64x2 zc_rt_f64x2_cmpeq(zc_f64x2 a, zc_f64x2 b) {
    zc_u64x2 r; r.v = vceqq_f64(a.v, b.v); return r;
}
static inline zc_u64x2 zc_rt_f64x2_cmplt(zc_f64x2 a, zc_f64x2 b) {
    zc_u64x2 r; r.v = vcltq_f64(a.v, b.v); return r;
}
static inline zc_u64x2 zc_rt_f64x2_cmpgt(zc_f64x2 a, zc_f64x2 b) {
    zc_u64x2 r; r.v = vcgtq_f64(a.v, b.v); return r;
}
static inline uint32_t zc_rt_f64x2_movemask(zc_f64x2 a) {
    return zc_rt_neon_movemask_u64x2(vreinterpretq_u64_f64(a.v));
}
static inline zc_f64x2 zc_rt_f64x2_select(zc_u64x2 mask, zc_f64x2 a, zc_f64x2 b) {
    zc_f64x2 r;
    uint64x2_t lm = vreinterpretq_u64_s64(vshrq_n_s64(vreinterpretq_s64_u64(mask.v), 63));
    r.v = vbslq_f64(lm, a.v, b.v);
    return r;
}
#else
static inline zc_f64x2 zc_rt_f64x2_splat(double x) {
    zc_f64x2 r; r.lanes[0] = x; r.lanes[1] = x; return r;
}
static inline zc_f64x2 zc_rt_f64x2_add(zc_f64x2 a, zc_f64x2 b) {
    zc_f64x2 r; r.lanes[0] = a.lanes[0] + b.lanes[0]; r.lanes[1] = a.lanes[1] + b.lanes[1]; return r;
}
static inline zc_f64x2 zc_rt_f64x2_sub(zc_f64x2 a, zc_f64x2 b) {
    zc_f64x2 r; r.lanes[0] = a.lanes[0] - b.lanes[0]; r.lanes[1] = a.lanes[1] - b.lanes[1]; return r;
}
static inline zc_f64x2 zc_rt_f64x2_mul(zc_f64x2 a, zc_f64x2 b) {
    zc_f64x2 r; r.lanes[0] = a.lanes[0] * b.lanes[0]; r.lanes[1] = a.lanes[1] * b.lanes[1]; return r;
}
static inline zc_f64x2 zc_rt_f64x2_fma(zc_f64x2 a, zc_f64x2 b, zc_f64x2 c) {
    zc_f64x2 r;
    r.lanes[0] = fma(a.lanes[0], b.lanes[0], c.lanes[0]);
    r.lanes[1] = fma(a.lanes[1], b.lanes[1], c.lanes[1]);
    return r;
}
static inline double zc_rt_f64x2_hsum(zc_f64x2 a) {
    return a.lanes[0] + a.lanes[1];
}
static inline zc_f64x2 zc_rt_f64x2_min(zc_f64x2 a, zc_f64x2 b) {
    zc_f64x2 r;
    r.lanes[0] = (a.lanes[0] < b.lanes[0]) ? a.lanes[0] : b.lanes[0];
    r.lanes[1] = (a.lanes[1] < b.lanes[1]) ? a.lanes[1] : b.lanes[1];
    return r;
}
static inline zc_f64x2 zc_rt_f64x2_max(zc_f64x2 a, zc_f64x2 b) {
    zc_f64x2 r;
    r.lanes[0] = (a.lanes[0] > b.lanes[0]) ? a.lanes[0] : b.lanes[0];
    r.lanes[1] = (a.lanes[1] > b.lanes[1]) ? a.lanes[1] : b.lanes[1];
    return r;
}
static inline zc_f64x2 zc_rt_f64x2_abs(zc_f64x2 a) {
    zc_f64x2 r; r.lanes[0] = fabs(a.lanes[0]); r.lanes[1] = fabs(a.lanes[1]); return r;
}
static inline zc_f64x2 zc_rt_f64x2_sqrt(zc_f64x2 a) {
    zc_f64x2 r; r.lanes[0] = sqrt(a.lanes[0]); r.lanes[1] = sqrt(a.lanes[1]); return r;
}
static inline zc_u64x2 zc_rt_f64x2_cmpeq(zc_f64x2 a, zc_f64x2 b) {
    uint64_t m[2];
    m[0] = (a.lanes[0] == b.lanes[0]) ? UINT64_MAX : 0u;
    m[1] = (a.lanes[1] == b.lanes[1]) ? UINT64_MAX : 0u;
    zc_u64x2 r; r.v = vld1q_u64(m); return r;
}
static inline zc_u64x2 zc_rt_f64x2_cmplt(zc_f64x2 a, zc_f64x2 b) {
    uint64_t m[2];
    m[0] = (a.lanes[0] < b.lanes[0]) ? UINT64_MAX : 0u;
    m[1] = (a.lanes[1] < b.lanes[1]) ? UINT64_MAX : 0u;
    zc_u64x2 r; r.v = vld1q_u64(m); return r;
}
static inline zc_u64x2 zc_rt_f64x2_cmpgt(zc_f64x2 a, zc_f64x2 b) {
    uint64_t m[2];
    m[0] = (a.lanes[0] > b.lanes[0]) ? UINT64_MAX : 0u;
    m[1] = (a.lanes[1] > b.lanes[1]) ? UINT64_MAX : 0u;
    zc_u64x2 r; r.v = vld1q_u64(m); return r;
}
static inline uint32_t zc_rt_f64x2_movemask(zc_f64x2 a) {
    uint64_t u0 = 0u, u1 = 0u;
    memcpy(&u0, &a.lanes[0], 8u);
    memcpy(&u1, &a.lanes[1], 8u);
    return (uint32_t)((u0 >> 63u) | ((u1 >> 63u) << 1u));
}
static inline zc_f64x2 zc_rt_f64x2_select(zc_u64x2 mask, zc_f64x2 a, zc_f64x2 b) {
    zc_f64x2 r;
    uint64_t m0 = vgetq_lane_u64(mask.v, 0) >> 63u;
    uint64_t m1 = vgetq_lane_u64(mask.v, 1) >> 63u;
    r.lanes[0] = m0 ? a.lanes[0] : b.lanes[0];
    r.lanes[1] = m1 ? a.lanes[1] : b.lanes[1];
    return r;
}
#endif

#elif defined(ZC_RT_SIMD_SSE)

typedef struct { _Alignas(16) __m128d v; } zc_f64x2;
typedef struct { _Alignas(16) __m128i v; } zc_i64x2;
typedef struct { _Alignas(16) __m128i v; } zc_u64x2;
typedef struct { _Alignas(16) __m128i v; } zc_i16x8;

/* Expanded u8x16 predicates & math (SSE2+) */
static inline zc_u8x16 zc_rt_u8x16_min(zc_u8x16 a, zc_u8x16 b) {
    zc_u8x16 r; r.v = _mm_min_epu8(a.v, b.v); return r;
}
static inline zc_u8x16 zc_rt_u8x16_max(zc_u8x16 a, zc_u8x16 b) {
    zc_u8x16 r; r.v = _mm_max_epu8(a.v, b.v); return r;
}
static inline zc_u8x16 zc_rt_u8x16_cmpeq(zc_u8x16 a, zc_u8x16 b) {
    zc_u8x16 r; r.v = _mm_cmpeq_epi8(a.v, b.v); return r;
}
static inline zc_u8x16 zc_rt_u8x16_cmplt(zc_u8x16 a, zc_u8x16 b) {
    __m128i bias = _mm_set1_epi8((char)0x80);
    zc_u8x16 r; r.v = _mm_cmplt_epi8(_mm_xor_si128(a.v, bias), _mm_xor_si128(b.v, bias)); return r;
}
static inline zc_u8x16 zc_rt_u8x16_cmpgt(zc_u8x16 a, zc_u8x16 b) {
    __m128i bias = _mm_set1_epi8((char)0x80);
    zc_u8x16 r; r.v = _mm_cmpgt_epi8(_mm_xor_si128(a.v, bias), _mm_xor_si128(b.v, bias)); return r;
}
static inline uint32_t zc_rt_u8x16_movemask(zc_u8x16 a) {
    return (uint32_t)_mm_movemask_epi8(a.v) & 0xFFFFu;
}

/* Expanded i32x4 / u32x4 / f32x4 predicates & math (SSE2+) */
static inline zc_i32x4 zc_rt_i32x4_min(zc_i32x4 a, zc_i32x4 b) {
    zc_i32x4 r;
#if defined(__SSE4_1__) || defined(__AVX2__)
    r.v = _mm_min_epi32(a.v, b.v);
#else
    __m128i m = _mm_cmplt_epi32(a.v, b.v);
    r.v = _mm_or_si128(_mm_and_si128(m, a.v), _mm_andnot_si128(m, b.v));
#endif
    return r;
}
static inline zc_i32x4 zc_rt_i32x4_max(zc_i32x4 a, zc_i32x4 b) {
    zc_i32x4 r;
#if defined(__SSE4_1__) || defined(__AVX2__)
    r.v = _mm_max_epi32(a.v, b.v);
#else
    __m128i m = _mm_cmpgt_epi32(a.v, b.v);
    r.v = _mm_or_si128(_mm_and_si128(m, a.v), _mm_andnot_si128(m, b.v));
#endif
    return r;
}
static inline zc_i32x4 zc_rt_i32x4_abs(zc_i32x4 a) {
    zc_i32x4 r;
#if defined(__SSSE3__) || defined(__AVX2__)
    r.v = _mm_abs_epi32(a.v);
#else
    __m128i s = _mm_srai_epi32(a.v, 31);
    r.v = _mm_sub_epi32(_mm_xor_si128(a.v, s), s);
#endif
    return r;
}
static inline zc_u32x4 zc_rt_i32x4_cmpeq(zc_i32x4 a, zc_i32x4 b) {
    zc_u32x4 r; r.v = _mm_cmpeq_epi32(a.v, b.v); return r;
}
static inline zc_u32x4 zc_rt_i32x4_cmplt(zc_i32x4 a, zc_i32x4 b) {
    zc_u32x4 r; r.v = _mm_cmplt_epi32(a.v, b.v); return r;
}
static inline zc_u32x4 zc_rt_i32x4_cmpgt(zc_i32x4 a, zc_i32x4 b) {
    zc_u32x4 r; r.v = _mm_cmpgt_epi32(a.v, b.v); return r;
}
static inline uint32_t zc_rt_i32x4_movemask(zc_i32x4 a) {
    return (uint32_t)_mm_movemask_ps(_mm_castsi128_ps(a.v)) & 0xFu;
}
static inline zc_i32x4 zc_rt_i32x4_select(zc_u32x4 mask, zc_i32x4 a, zc_i32x4 b) {
    zc_i32x4 r;
    __m128i lm = _mm_srai_epi32(mask.v, 31);
    r.v = _mm_or_si128(_mm_and_si128(lm, a.v), _mm_andnot_si128(lm, b.v));
    return r;
}

static inline zc_u32x4 zc_rt_u32x4_cmpeq(zc_u32x4 a, zc_u32x4 b) {
    zc_u32x4 r; r.v = _mm_cmpeq_epi32(a.v, b.v); return r;
}
static inline zc_u32x4 zc_rt_u32x4_cmplt(zc_u32x4 a, zc_u32x4 b) {
    __m128i bias = _mm_set1_epi32((int32_t)0x80000000u);
    zc_u32x4 r; r.v = _mm_cmplt_epi32(_mm_xor_si128(a.v, bias), _mm_xor_si128(b.v, bias)); return r;
}
static inline zc_u32x4 zc_rt_u32x4_cmpgt(zc_u32x4 a, zc_u32x4 b) {
    __m128i bias = _mm_set1_epi32((int32_t)0x80000000u);
    zc_u32x4 r; r.v = _mm_cmpgt_epi32(_mm_xor_si128(a.v, bias), _mm_xor_si128(b.v, bias)); return r;
}
static inline zc_u32x4 zc_rt_u32x4_min(zc_u32x4 a, zc_u32x4 b) {
    zc_u32x4 r;
#if defined(__SSE4_1__) || defined(__AVX2__)
    r.v = _mm_min_epu32(a.v, b.v);
#else
    __m128i m = zc_rt_u32x4_cmplt(a, b).v;
    r.v = _mm_or_si128(_mm_and_si128(m, a.v), _mm_andnot_si128(m, b.v));
#endif
    return r;
}
static inline zc_u32x4 zc_rt_u32x4_max(zc_u32x4 a, zc_u32x4 b) {
    zc_u32x4 r;
#if defined(__SSE4_1__) || defined(__AVX2__)
    r.v = _mm_max_epu32(a.v, b.v);
#else
    __m128i m = zc_rt_u32x4_cmpgt(a, b).v;
    r.v = _mm_or_si128(_mm_and_si128(m, a.v), _mm_andnot_si128(m, b.v));
#endif
    return r;
}
static inline uint32_t zc_rt_u32x4_movemask(zc_u32x4 a) {
    return (uint32_t)_mm_movemask_ps(_mm_castsi128_ps(a.v)) & 0xFu;
}
static inline zc_u32x4 zc_rt_u32x4_select(zc_u32x4 mask, zc_u32x4 a, zc_u32x4 b) {
    zc_u32x4 r;
    __m128i lm = _mm_srai_epi32(mask.v, 31);
    r.v = _mm_or_si128(_mm_and_si128(lm, a.v), _mm_andnot_si128(lm, b.v));
    return r;
}

static inline zc_f32x4 zc_rt_f32x4_min(zc_f32x4 a, zc_f32x4 b) {
    zc_f32x4 r; r.v = _mm_min_ps(a.v, b.v); return r;
}
static inline zc_f32x4 zc_rt_f32x4_max(zc_f32x4 a, zc_f32x4 b) {
    zc_f32x4 r; r.v = _mm_max_ps(a.v, b.v); return r;
}
static inline zc_f32x4 zc_rt_f32x4_abs(zc_f32x4 a) {
    zc_f32x4 r; r.v = _mm_andnot_ps(_mm_set1_ps(-0.0f), a.v); return r;
}
static inline zc_f32x4 zc_rt_f32x4_sqrt(zc_f32x4 a) {
    zc_f32x4 r; r.v = _mm_sqrt_ps(a.v); return r;
}
static inline zc_u32x4 zc_rt_f32x4_cmpeq(zc_f32x4 a, zc_f32x4 b) {
    zc_u32x4 r; r.v = _mm_castps_si128(_mm_cmpeq_ps(a.v, b.v)); return r;
}
static inline zc_u32x4 zc_rt_f32x4_cmplt(zc_f32x4 a, zc_f32x4 b) {
    zc_u32x4 r; r.v = _mm_castps_si128(_mm_cmplt_ps(a.v, b.v)); return r;
}
static inline zc_u32x4 zc_rt_f32x4_cmpgt(zc_f32x4 a, zc_f32x4 b) {
    zc_u32x4 r; r.v = _mm_castps_si128(_mm_cmpgt_ps(a.v, b.v)); return r;
}
static inline uint32_t zc_rt_f32x4_movemask(zc_f32x4 a) {
    return (uint32_t)_mm_movemask_ps(a.v) & 0xFu;
}

/* i16x8 (SSE2+) */
static inline zc_i16x8 zc_rt_i16x8_splat(int16_t x) {
    zc_i16x8 r; r.v = _mm_set1_epi16(x); return r;
}
static inline zc_i16x8 zc_rt_i16x8_add(zc_i16x8 a, zc_i16x8 b) {
    zc_i16x8 r; r.v = _mm_add_epi16(a.v, b.v); return r;
}
static inline zc_i16x8 zc_rt_i16x8_sub(zc_i16x8 a, zc_i16x8 b) {
    zc_i16x8 r; r.v = _mm_sub_epi16(a.v, b.v); return r;
}
static inline zc_i16x8 zc_rt_i16x8_mul(zc_i16x8 a, zc_i16x8 b) {
    zc_i16x8 r; r.v = _mm_mullo_epi16(a.v, b.v); return r;
}
static inline zc_i16x8 zc_rt_i16x8_and(zc_i16x8 a, zc_i16x8 b) {
    zc_i16x8 r; r.v = _mm_and_si128(a.v, b.v); return r;
}
static inline zc_i16x8 zc_rt_i16x8_or(zc_i16x8 a, zc_i16x8 b) {
    zc_i16x8 r; r.v = _mm_or_si128(a.v, b.v); return r;
}
static inline zc_i16x8 zc_rt_i16x8_xor(zc_i16x8 a, zc_i16x8 b) {
    zc_i16x8 r; r.v = _mm_xor_si128(a.v, b.v); return r;
}
static inline int16_t zc_rt_i16x8_hsum(zc_i16x8 a) {
    __m128i s1 = _mm_add_epi16(a.v, _mm_srli_si128(a.v, 8));
    __m128i s2 = _mm_add_epi16(s1, _mm_srli_si128(s1, 4));
    __m128i s3 = _mm_add_epi16(s2, _mm_srli_si128(s2, 2));
    return (int16_t)_mm_cvtsi128_si32(s3);
}
static inline zc_i16x8 zc_rt_i16x8_min(zc_i16x8 a, zc_i16x8 b) {
    zc_i16x8 r; r.v = _mm_min_epi16(a.v, b.v); return r;
}
static inline zc_i16x8 zc_rt_i16x8_max(zc_i16x8 a, zc_i16x8 b) {
    zc_i16x8 r; r.v = _mm_max_epi16(a.v, b.v); return r;
}
static inline zc_i16x8 zc_rt_i16x8_abs(zc_i16x8 a) {
    zc_i16x8 r;
#if defined(__SSSE3__) || defined(__AVX2__)
    r.v = _mm_abs_epi16(a.v);
#else
    __m128i s = _mm_srai_epi16(a.v, 15);
    r.v = _mm_sub_epi16(_mm_xor_si128(a.v, s), s);
#endif
    return r;
}
static inline zc_i16x8 zc_rt_i16x8_cmpeq(zc_i16x8 a, zc_i16x8 b) {
    zc_i16x8 r; r.v = _mm_cmpeq_epi16(a.v, b.v); return r;
}
static inline zc_i16x8 zc_rt_i16x8_cmplt(zc_i16x8 a, zc_i16x8 b) {
    zc_i16x8 r; r.v = _mm_cmplt_epi16(a.v, b.v); return r;
}
static inline zc_i16x8 zc_rt_i16x8_cmpgt(zc_i16x8 a, zc_i16x8 b) {
    zc_i16x8 r; r.v = _mm_cmpgt_epi16(a.v, b.v); return r;
}
static inline uint32_t zc_rt_i16x8_movemask(zc_i16x8 a) {
    __m128i s = _mm_srai_epi16(a.v, 15);
    __m128i p = _mm_packs_epi16(s, _mm_setzero_si128());
    return (uint32_t)_mm_movemask_epi8(p) & 0xFFu;
}
static inline zc_i16x8 zc_rt_i16x8_select(zc_i16x8 mask, zc_i16x8 a, zc_i16x8 b) {
    zc_i16x8 r;
    __m128i lm = _mm_srai_epi16(mask.v, 15);
    r.v = _mm_or_si128(_mm_and_si128(lm, a.v), _mm_andnot_si128(lm, b.v));
    return r;
}

/* i64x2 & u64x2 (SSE2+) */
static inline __m128i zc_rt_sse_mul_epi64(__m128i a, __m128i b) {
    __m128i a_hi = _mm_srli_epi64(a, 32);
    __m128i b_hi = _mm_srli_epi64(b, 32);
    __m128i lo   = _mm_mul_epu32(a, b);
    __m128i mid  = _mm_add_epi64(_mm_mul_epu32(a, b_hi), _mm_mul_epu32(a_hi, b));
    return _mm_add_epi64(lo, _mm_slli_epi64(mid, 32));
}
static inline zc_i64x2 zc_rt_i64x2_splat(int64_t x) {
    zc_i64x2 r; r.v = _mm_set1_epi64x(x); return r;
}
static inline zc_i64x2 zc_rt_i64x2_add(zc_i64x2 a, zc_i64x2 b) {
    zc_i64x2 r; r.v = _mm_add_epi64(a.v, b.v); return r;
}
static inline zc_i64x2 zc_rt_i64x2_sub(zc_i64x2 a, zc_i64x2 b) {
    zc_i64x2 r; r.v = _mm_sub_epi64(a.v, b.v); return r;
}
static inline zc_i64x2 zc_rt_i64x2_mul(zc_i64x2 a, zc_i64x2 b) {
    zc_i64x2 r; r.v = zc_rt_sse_mul_epi64(a.v, b.v); return r;
}
static inline zc_i64x2 zc_rt_i64x2_and(zc_i64x2 a, zc_i64x2 b) {
    zc_i64x2 r; r.v = _mm_and_si128(a.v, b.v); return r;
}
static inline zc_i64x2 zc_rt_i64x2_or(zc_i64x2 a, zc_i64x2 b) {
    zc_i64x2 r; r.v = _mm_or_si128(a.v, b.v); return r;
}
static inline zc_i64x2 zc_rt_i64x2_xor(zc_i64x2 a, zc_i64x2 b) {
    zc_i64x2 r; r.v = _mm_xor_si128(a.v, b.v); return r;
}
static inline int64_t zc_rt_i64x2_hsum(zc_i64x2 a) {
    int64_t lanes[2];
    memcpy(lanes, &a, 16u);
    return (int64_t)((uint64_t)lanes[0] + (uint64_t)lanes[1]);
}
static inline zc_u64x2 zc_rt_i64x2_cmpeq(zc_i64x2 a, zc_i64x2 b) {
    zc_u64x2 r;
#if defined(__SSE4_1__) || defined(__AVX2__)
    r.v = _mm_cmpeq_epi64(a.v, b.v);
#else
    __m128i eq32 = _mm_cmpeq_epi32(a.v, b.v);
    r.v = _mm_and_si128(eq32, _mm_shuffle_epi32(eq32, _MM_SHUFFLE(2, 3, 0, 1)));
#endif
    return r;
}
static inline zc_u64x2 zc_rt_i64x2_cmpgt(zc_i64x2 a, zc_i64x2 b) {
    zc_u64x2 r;
#if defined(__SSE4_2__) || defined(__AVX2__)
    r.v = _mm_cmpgt_epi64(a.v, b.v);
#else
    int64_t la[2], lb[2];
    uint64_t m[2];
    memcpy(la, &a, 16u);
    memcpy(lb, &b, 16u);
    m[0] = (la[0] > lb[0]) ? UINT64_MAX : 0u;
    m[1] = (la[1] > lb[1]) ? UINT64_MAX : 0u;
    memcpy(&r, m, 16u);
#endif
    return r;
}
static inline zc_u64x2 zc_rt_i64x2_cmplt(zc_i64x2 a, zc_i64x2 b) {
    return zc_rt_i64x2_cmpgt(b, a);
}
static inline zc_i64x2 zc_rt_i64x2_min(zc_i64x2 a, zc_i64x2 b) {
    __m128i m = zc_rt_i64x2_cmplt(a, b).v;
    zc_i64x2 r; r.v = _mm_or_si128(_mm_and_si128(m, a.v), _mm_andnot_si128(m, b.v)); return r;
}
static inline zc_i64x2 zc_rt_i64x2_max(zc_i64x2 a, zc_i64x2 b) {
    __m128i m = zc_rt_i64x2_cmpgt(a, b).v;
    zc_i64x2 r; r.v = _mm_or_si128(_mm_and_si128(m, a.v), _mm_andnot_si128(m, b.v)); return r;
}
static inline zc_i64x2 zc_rt_i64x2_abs(zc_i64x2 a) {
    __m128i s = _mm_shuffle_epi32(_mm_srai_epi32(a.v, 31), _MM_SHUFFLE(3, 3, 1, 1));
    zc_i64x2 r; r.v = _mm_sub_epi64(_mm_xor_si128(a.v, s), s); return r;
}
static inline uint32_t zc_rt_i64x2_movemask(zc_i64x2 a) {
    return (uint32_t)_mm_movemask_pd(_mm_castsi128_pd(a.v)) & 0x3u;
}
static inline zc_i64x2 zc_rt_i64x2_select(zc_u64x2 mask, zc_i64x2 a, zc_i64x2 b) {
    __m128i lm = _mm_shuffle_epi32(_mm_srai_epi32(mask.v, 31), _MM_SHUFFLE(3, 3, 1, 1));
    zc_i64x2 r; r.v = _mm_or_si128(_mm_and_si128(lm, a.v), _mm_andnot_si128(lm, b.v)); return r;
}

static inline zc_u64x2 zc_rt_u64x2_splat(uint64_t x) {
    zc_u64x2 r; r.v = _mm_set1_epi64x((int64_t)x); return r;
}
static inline zc_u64x2 zc_rt_u64x2_add(zc_u64x2 a, zc_u64x2 b) {
    zc_u64x2 r; r.v = _mm_add_epi64(a.v, b.v); return r;
}
static inline zc_u64x2 zc_rt_u64x2_sub(zc_u64x2 a, zc_u64x2 b) {
    zc_u64x2 r; r.v = _mm_sub_epi64(a.v, b.v); return r;
}
static inline zc_u64x2 zc_rt_u64x2_mul(zc_u64x2 a, zc_u64x2 b) {
    zc_u64x2 r; r.v = zc_rt_sse_mul_epi64(a.v, b.v); return r;
}
static inline zc_u64x2 zc_rt_u64x2_and(zc_u64x2 a, zc_u64x2 b) {
    zc_u64x2 r; r.v = _mm_and_si128(a.v, b.v); return r;
}
static inline zc_u64x2 zc_rt_u64x2_or(zc_u64x2 a, zc_u64x2 b) {
    zc_u64x2 r; r.v = _mm_or_si128(a.v, b.v); return r;
}
static inline zc_u64x2 zc_rt_u64x2_xor(zc_u64x2 a, zc_u64x2 b) {
    zc_u64x2 r; r.v = _mm_xor_si128(a.v, b.v); return r;
}
static inline uint64_t zc_rt_u64x2_hsum(zc_u64x2 a) {
    uint64_t lanes[2];
    memcpy(lanes, &a, 16u);
    return lanes[0] + lanes[1];
}
static inline zc_u64x2 zc_rt_u64x2_cmpeq(zc_u64x2 a, zc_u64x2 b) {
    zc_i64x2 ia, ib; ia.v = a.v; ib.v = b.v;
    return zc_rt_i64x2_cmpeq(ia, ib);
}
static inline zc_u64x2 zc_rt_u64x2_cmpgt(zc_u64x2 a, zc_u64x2 b) {
    __m128i bias = _mm_set1_epi64x((int64_t)UINT64_C(0x8000000000000000));
    zc_i64x2 ia, ib;
    ia.v = _mm_xor_si128(a.v, bias);
    ib.v = _mm_xor_si128(b.v, bias);
    return zc_rt_i64x2_cmpgt(ia, ib);
}
static inline zc_u64x2 zc_rt_u64x2_cmplt(zc_u64x2 a, zc_u64x2 b) {
    return zc_rt_u64x2_cmpgt(b, a);
}
static inline zc_u64x2 zc_rt_u64x2_min(zc_u64x2 a, zc_u64x2 b) {
    __m128i m = zc_rt_u64x2_cmplt(a, b).v;
    zc_u64x2 r; r.v = _mm_or_si128(_mm_and_si128(m, a.v), _mm_andnot_si128(m, b.v)); return r;
}
static inline zc_u64x2 zc_rt_u64x2_max(zc_u64x2 a, zc_u64x2 b) {
    __m128i m = zc_rt_u64x2_cmpgt(a, b).v;
    zc_u64x2 r; r.v = _mm_or_si128(_mm_and_si128(m, a.v), _mm_andnot_si128(m, b.v)); return r;
}
static inline uint32_t zc_rt_u64x2_movemask(zc_u64x2 a) {
    return (uint32_t)_mm_movemask_pd(_mm_castsi128_pd(a.v)) & 0x3u;
}
static inline zc_u64x2 zc_rt_u64x2_select(zc_u64x2 mask, zc_u64x2 a, zc_u64x2 b) {
    __m128i lm = _mm_shuffle_epi32(_mm_srai_epi32(mask.v, 31), _MM_SHUFFLE(3, 3, 1, 1));
    zc_u64x2 r; r.v = _mm_or_si128(_mm_and_si128(lm, a.v), _mm_andnot_si128(lm, b.v)); return r;
}

/* f64x2 (SSE2+) */
static inline zc_f64x2 zc_rt_f64x2_splat(double x) {
    zc_f64x2 r; r.v = _mm_set1_pd(x); return r;
}
static inline zc_f64x2 zc_rt_f64x2_add(zc_f64x2 a, zc_f64x2 b) {
    zc_f64x2 r; r.v = _mm_add_pd(a.v, b.v); return r;
}
static inline zc_f64x2 zc_rt_f64x2_sub(zc_f64x2 a, zc_f64x2 b) {
    zc_f64x2 r; r.v = _mm_sub_pd(a.v, b.v); return r;
}
static inline zc_f64x2 zc_rt_f64x2_mul(zc_f64x2 a, zc_f64x2 b) {
    zc_f64x2 r; r.v = _mm_mul_pd(a.v, b.v); return r;
}
static inline zc_f64x2 zc_rt_f64x2_fma(zc_f64x2 a, zc_f64x2 b, zc_f64x2 c) {
    zc_f64x2 r;
#if defined(__FMA__)
    r.v = _mm_fmadd_pd(a.v, b.v, c.v);
#else
    r.v = _mm_add_pd(_mm_mul_pd(a.v, b.v), c.v);
#endif
    return r;
}
static inline double zc_rt_f64x2_hsum(zc_f64x2 a) {
    __m128d hi = _mm_unpackhi_pd(a.v, a.v);
    return _mm_cvtsd_f64(_mm_add_sd(a.v, hi));
}
static inline zc_f64x2 zc_rt_f64x2_min(zc_f64x2 a, zc_f64x2 b) {
    zc_f64x2 r; r.v = _mm_min_pd(a.v, b.v); return r;
}
static inline zc_f64x2 zc_rt_f64x2_max(zc_f64x2 a, zc_f64x2 b) {
    zc_f64x2 r; r.v = _mm_max_pd(a.v, b.v); return r;
}
static inline zc_f64x2 zc_rt_f64x2_abs(zc_f64x2 a) {
    zc_f64x2 r; r.v = _mm_andnot_pd(_mm_set1_pd(-0.0), a.v); return r;
}
static inline zc_f64x2 zc_rt_f64x2_sqrt(zc_f64x2 a) {
    zc_f64x2 r; r.v = _mm_sqrt_pd(a.v); return r;
}
static inline zc_u64x2 zc_rt_f64x2_cmpeq(zc_f64x2 a, zc_f64x2 b) {
    zc_u64x2 r; r.v = _mm_castpd_si128(_mm_cmpeq_pd(a.v, b.v)); return r;
}
static inline zc_u64x2 zc_rt_f64x2_cmplt(zc_f64x2 a, zc_f64x2 b) {
    zc_u64x2 r; r.v = _mm_castpd_si128(_mm_cmplt_pd(a.v, b.v)); return r;
}
static inline zc_u64x2 zc_rt_f64x2_cmpgt(zc_f64x2 a, zc_f64x2 b) {
    zc_u64x2 r; r.v = _mm_castpd_si128(_mm_cmpgt_pd(a.v, b.v)); return r;
}
static inline uint32_t zc_rt_f64x2_movemask(zc_f64x2 a) {
    return (uint32_t)_mm_movemask_pd(a.v) & 0x3u;
}
static inline zc_f64x2 zc_rt_f64x2_select(zc_u64x2 mask, zc_f64x2 a, zc_f64x2 b) {
    zc_f64x2 r;
#if defined(__SSE4_1__) || defined(__AVX2__)
    r.v = _mm_blendv_pd(b.v, a.v, _mm_castsi128_pd(mask.v));
#else
    __m128d fm = _mm_castsi128_pd(_mm_shuffle_epi32(_mm_srai_epi32(mask.v, 31), _MM_SHUFFLE(3, 3, 1, 1)));
    r.v = _mm_or_pd(_mm_and_pd(fm, a.v), _mm_andnot_pd(fm, b.v));
#endif
    return r;
}

#else /* 100% Portable ISO C11 128-Bit Scalar Fallback */

typedef struct { _Alignas(16) double   lanes[2]; } zc_f64x2;
typedef struct { _Alignas(16) int64_t  lanes[2]; } zc_i64x2;
typedef struct { _Alignas(16) uint64_t lanes[2]; } zc_u64x2;
typedef struct { _Alignas(16) int16_t  lanes[8]; } zc_i16x8;

/* Expanded u8x16 predicates & math (Scalar) */
static inline zc_u8x16 zc_rt_u8x16_min(zc_u8x16 a, zc_u8x16 b) {
    zc_u8x16 r; for (unsigned k = 0u; k < 16u; ++k) r.lanes[k] = (a.lanes[k] < b.lanes[k]) ? a.lanes[k] : b.lanes[k]; return r;
}
static inline zc_u8x16 zc_rt_u8x16_max(zc_u8x16 a, zc_u8x16 b) {
    zc_u8x16 r; for (unsigned k = 0u; k < 16u; ++k) r.lanes[k] = (a.lanes[k] > b.lanes[k]) ? a.lanes[k] : b.lanes[k]; return r;
}
static inline zc_u8x16 zc_rt_u8x16_cmpeq(zc_u8x16 a, zc_u8x16 b) {
    zc_u8x16 r; for (unsigned k = 0u; k < 16u; ++k) r.lanes[k] = (a.lanes[k] == b.lanes[k]) ? 0xFFu : 0u; return r;
}
static inline zc_u8x16 zc_rt_u8x16_cmplt(zc_u8x16 a, zc_u8x16 b) {
    zc_u8x16 r; for (unsigned k = 0u; k < 16u; ++k) r.lanes[k] = (a.lanes[k] < b.lanes[k]) ? 0xFFu : 0u; return r;
}
static inline zc_u8x16 zc_rt_u8x16_cmpgt(zc_u8x16 a, zc_u8x16 b) {
    zc_u8x16 r; for (unsigned k = 0u; k < 16u; ++k) r.lanes[k] = (a.lanes[k] > b.lanes[k]) ? 0xFFu : 0u; return r;
}
static inline uint32_t zc_rt_u8x16_movemask(zc_u8x16 a) {
    uint32_t m = 0u;
    for (unsigned k = 0u; k < 16u; ++k) m |= ((uint32_t)(a.lanes[k] >> 7u)) << k;
    return m;
}

/* Expanded i32x4 / u32x4 / f32x4 predicates & math (Scalar) */
static inline zc_i32x4 zc_rt_i32x4_min(zc_i32x4 a, zc_i32x4 b) {
    zc_i32x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (a.lanes[k] < b.lanes[k]) ? a.lanes[k] : b.lanes[k]; return r;
}
static inline zc_i32x4 zc_rt_i32x4_max(zc_i32x4 a, zc_i32x4 b) {
    zc_i32x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (a.lanes[k] > b.lanes[k]) ? a.lanes[k] : b.lanes[k]; return r;
}
static inline zc_i32x4 zc_rt_i32x4_abs(zc_i32x4 a) {
    zc_i32x4 r;
    for (unsigned k = 0u; k < 4u; ++k) {
        r.lanes[k] = (a.lanes[k] < 0) ? (int32_t)(0u - (uint32_t)a.lanes[k]) : a.lanes[k];
    }
    return r;
}
static inline zc_u32x4 zc_rt_i32x4_cmpeq(zc_i32x4 a, zc_i32x4 b) {
    zc_u32x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (a.lanes[k] == b.lanes[k]) ? UINT32_MAX : 0u; return r;
}
static inline zc_u32x4 zc_rt_i32x4_cmplt(zc_i32x4 a, zc_i32x4 b) {
    zc_u32x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (a.lanes[k] < b.lanes[k]) ? UINT32_MAX : 0u; return r;
}
static inline zc_u32x4 zc_rt_i32x4_cmpgt(zc_i32x4 a, zc_i32x4 b) {
    zc_u32x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (a.lanes[k] > b.lanes[k]) ? UINT32_MAX : 0u; return r;
}
static inline uint32_t zc_rt_i32x4_movemask(zc_i32x4 a) {
    uint32_t m = 0u;
    for (unsigned k = 0u; k < 4u; ++k) m |= (((uint32_t)a.lanes[k]) >> 31u) << k;
    return m;
}
static inline zc_i32x4 zc_rt_i32x4_select(zc_u32x4 mask, zc_i32x4 a, zc_i32x4 b) {
    zc_i32x4 r;
    for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = ((mask.lanes[k] >> 31u) != 0u) ? a.lanes[k] : b.lanes[k];
    return r;
}

static inline zc_u32x4 zc_rt_u32x4_min(zc_u32x4 a, zc_u32x4 b) {
    zc_u32x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (a.lanes[k] < b.lanes[k]) ? a.lanes[k] : b.lanes[k]; return r;
}
static inline zc_u32x4 zc_rt_u32x4_max(zc_u32x4 a, zc_u32x4 b) {
    zc_u32x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (a.lanes[k] > b.lanes[k]) ? a.lanes[k] : b.lanes[k]; return r;
}
static inline zc_u32x4 zc_rt_u32x4_cmpeq(zc_u32x4 a, zc_u32x4 b) {
    zc_u32x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (a.lanes[k] == b.lanes[k]) ? UINT32_MAX : 0u; return r;
}
static inline zc_u32x4 zc_rt_u32x4_cmplt(zc_u32x4 a, zc_u32x4 b) {
    zc_u32x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (a.lanes[k] < b.lanes[k]) ? UINT32_MAX : 0u; return r;
}
static inline zc_u32x4 zc_rt_u32x4_cmpgt(zc_u32x4 a, zc_u32x4 b) {
    zc_u32x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (a.lanes[k] > b.lanes[k]) ? UINT32_MAX : 0u; return r;
}
static inline uint32_t zc_rt_u32x4_movemask(zc_u32x4 a) {
    uint32_t m = 0u;
    for (unsigned k = 0u; k < 4u; ++k) m |= (a.lanes[k] >> 31u) << k;
    return m;
}
static inline zc_u32x4 zc_rt_u32x4_select(zc_u32x4 mask, zc_u32x4 a, zc_u32x4 b) {
    zc_u32x4 r;
    for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = ((mask.lanes[k] >> 31u) != 0u) ? a.lanes[k] : b.lanes[k];
    return r;
}

static inline zc_f32x4 zc_rt_f32x4_min(zc_f32x4 a, zc_f32x4 b) {
    zc_f32x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (a.lanes[k] < b.lanes[k]) ? a.lanes[k] : b.lanes[k]; return r;
}
static inline zc_f32x4 zc_rt_f32x4_max(zc_f32x4 a, zc_f32x4 b) {
    zc_f32x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (a.lanes[k] > b.lanes[k]) ? a.lanes[k] : b.lanes[k]; return r;
}
static inline zc_f32x4 zc_rt_f32x4_abs(zc_f32x4 a) {
    zc_f32x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = fabsf(a.lanes[k]); return r;
}
static inline zc_f32x4 zc_rt_f32x4_sqrt(zc_f32x4 a) {
    zc_f32x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = sqrtf(a.lanes[k]); return r;
}
static inline zc_u32x4 zc_rt_f32x4_cmpeq(zc_f32x4 a, zc_f32x4 b) {
    zc_u32x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (a.lanes[k] == b.lanes[k]) ? UINT32_MAX : 0u; return r;
}
static inline zc_u32x4 zc_rt_f32x4_cmplt(zc_f32x4 a, zc_f32x4 b) {
    zc_u32x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (a.lanes[k] < b.lanes[k]) ? UINT32_MAX : 0u; return r;
}
static inline zc_u32x4 zc_rt_f32x4_cmpgt(zc_f32x4 a, zc_f32x4 b) {
    zc_u32x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (a.lanes[k] > b.lanes[k]) ? UINT32_MAX : 0u; return r;
}
static inline uint32_t zc_rt_f32x4_movemask(zc_f32x4 a) {
    uint32_t m = 0u;
    for (unsigned k = 0u; k < 4u; ++k) {
        uint32_t u = 0u;
        memcpy(&u, &a.lanes[k], 4u);
        m |= (u >> 31u) << k;
    }
    return m;
}

/* i16x8 (Scalar) */
static inline zc_i16x8 zc_rt_i16x8_splat(int16_t x) {
    zc_i16x8 r; for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = x; return r;
}
static inline zc_i16x8 zc_rt_i16x8_add(zc_i16x8 a, zc_i16x8 b) {
    zc_i16x8 r; for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = (int16_t)((uint16_t)a.lanes[k] + (uint16_t)b.lanes[k]); return r;
}
static inline zc_i16x8 zc_rt_i16x8_sub(zc_i16x8 a, zc_i16x8 b) {
    zc_i16x8 r; for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = (int16_t)((uint16_t)a.lanes[k] - (uint16_t)b.lanes[k]); return r;
}
static inline zc_i16x8 zc_rt_i16x8_mul(zc_i16x8 a, zc_i16x8 b) {
    zc_i16x8 r; for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = (int16_t)(uint16_t)((uint32_t)(uint16_t)a.lanes[k] * (uint32_t)(uint16_t)b.lanes[k]); return r;
}
static inline zc_i16x8 zc_rt_i16x8_and(zc_i16x8 a, zc_i16x8 b) {
    zc_i16x8 r; for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = (int16_t)((uint16_t)a.lanes[k] & (uint16_t)b.lanes[k]); return r;
}
static inline zc_i16x8 zc_rt_i16x8_or(zc_i16x8 a, zc_i16x8 b) {
    zc_i16x8 r; for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = (int16_t)((uint16_t)a.lanes[k] | (uint16_t)b.lanes[k]); return r;
}
static inline zc_i16x8 zc_rt_i16x8_xor(zc_i16x8 a, zc_i16x8 b) {
    zc_i16x8 r; for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = (int16_t)((uint16_t)a.lanes[k] ^ (uint16_t)b.lanes[k]); return r;
}
static inline int16_t zc_rt_i16x8_hsum(zc_i16x8 a) {
    uint16_t s = 0u;
    for (unsigned k = 0u; k < 8u; ++k) s = (uint16_t)(s + (uint16_t)a.lanes[k]);
    return (int16_t)s;
}
static inline zc_i16x8 zc_rt_i16x8_min(zc_i16x8 a, zc_i16x8 b) {
    zc_i16x8 r; for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = (a.lanes[k] < b.lanes[k]) ? a.lanes[k] : b.lanes[k]; return r;
}
static inline zc_i16x8 zc_rt_i16x8_max(zc_i16x8 a, zc_i16x8 b) {
    zc_i16x8 r; for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = (a.lanes[k] > b.lanes[k]) ? a.lanes[k] : b.lanes[k]; return r;
}
static inline zc_i16x8 zc_rt_i16x8_abs(zc_i16x8 a) {
    zc_i16x8 r;
    for (unsigned k = 0u; k < 8u; ++k) {
        r.lanes[k] = (a.lanes[k] < 0) ? (int16_t)(uint16_t)(0u - (uint16_t)a.lanes[k]) : a.lanes[k];
    }
    return r;
}
static inline zc_i16x8 zc_rt_i16x8_cmpeq(zc_i16x8 a, zc_i16x8 b) {
    zc_i16x8 r; for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = (a.lanes[k] == b.lanes[k]) ? (int16_t)-1 : (int16_t)0; return r;
}
static inline zc_i16x8 zc_rt_i16x8_cmplt(zc_i16x8 a, zc_i16x8 b) {
    zc_i16x8 r; for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = (a.lanes[k] < b.lanes[k]) ? (int16_t)-1 : (int16_t)0; return r;
}
static inline zc_i16x8 zc_rt_i16x8_cmpgt(zc_i16x8 a, zc_i16x8 b) {
    zc_i16x8 r; for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = (a.lanes[k] > b.lanes[k]) ? (int16_t)-1 : (int16_t)0; return r;
}
static inline uint32_t zc_rt_i16x8_movemask(zc_i16x8 a) {
    uint32_t m = 0u;
    for (unsigned k = 0u; k < 8u; ++k) m |= ((uint32_t)((uint16_t)a.lanes[k] >> 15u)) << k;
    return m;
}
static inline zc_i16x8 zc_rt_i16x8_select(zc_i16x8 mask, zc_i16x8 a, zc_i16x8 b) {
    zc_i16x8 r;
    for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = (((uint16_t)mask.lanes[k] >> 15u) != 0u) ? a.lanes[k] : b.lanes[k];
    return r;
}

/* i64x2 / u64x2 / f64x2 (Scalar) */
static inline zc_i64x2 zc_rt_i64x2_splat(int64_t x) {
    zc_i64x2 r; r.lanes[0] = x; r.lanes[1] = x; return r;
}
static inline zc_i64x2 zc_rt_i64x2_add(zc_i64x2 a, zc_i64x2 b) {
    zc_i64x2 r;
    r.lanes[0] = (int64_t)((uint64_t)a.lanes[0] + (uint64_t)b.lanes[0]);
    r.lanes[1] = (int64_t)((uint64_t)a.lanes[1] + (uint64_t)b.lanes[1]);
    return r;
}
static inline zc_i64x2 zc_rt_i64x2_sub(zc_i64x2 a, zc_i64x2 b) {
    zc_i64x2 r;
    r.lanes[0] = (int64_t)((uint64_t)a.lanes[0] - (uint64_t)b.lanes[0]);
    r.lanes[1] = (int64_t)((uint64_t)a.lanes[1] - (uint64_t)b.lanes[1]);
    return r;
}
static inline zc_i64x2 zc_rt_i64x2_mul(zc_i64x2 a, zc_i64x2 b) {
    zc_i64x2 r;
    r.lanes[0] = (int64_t)((uint64_t)a.lanes[0] * (uint64_t)b.lanes[0]);
    r.lanes[1] = (int64_t)((uint64_t)a.lanes[1] * (uint64_t)b.lanes[1]);
    return r;
}
static inline zc_i64x2 zc_rt_i64x2_and(zc_i64x2 a, zc_i64x2 b) {
    zc_i64x2 r;
    r.lanes[0] = (int64_t)((uint64_t)a.lanes[0] & (uint64_t)b.lanes[0]);
    r.lanes[1] = (int64_t)((uint64_t)a.lanes[1] & (uint64_t)b.lanes[1]);
    return r;
}
static inline zc_i64x2 zc_rt_i64x2_or(zc_i64x2 a, zc_i64x2 b) {
    zc_i64x2 r;
    r.lanes[0] = (int64_t)((uint64_t)a.lanes[0] | (uint64_t)b.lanes[0]);
    r.lanes[1] = (int64_t)((uint64_t)a.lanes[1] | (uint64_t)b.lanes[1]);
    return r;
}
static inline zc_i64x2 zc_rt_i64x2_xor(zc_i64x2 a, zc_i64x2 b) {
    zc_i64x2 r;
    r.lanes[0] = (int64_t)((uint64_t)a.lanes[0] ^ (uint64_t)b.lanes[0]);
    r.lanes[1] = (int64_t)((uint64_t)a.lanes[1] ^ (uint64_t)b.lanes[1]);
    return r;
}
static inline int64_t zc_rt_i64x2_hsum(zc_i64x2 a) {
    return (int64_t)((uint64_t)a.lanes[0] + (uint64_t)a.lanes[1]);
}
static inline zc_i64x2 zc_rt_i64x2_min(zc_i64x2 a, zc_i64x2 b) {
    zc_i64x2 r;
    r.lanes[0] = (a.lanes[0] < b.lanes[0]) ? a.lanes[0] : b.lanes[0];
    r.lanes[1] = (a.lanes[1] < b.lanes[1]) ? a.lanes[1] : b.lanes[1];
    return r;
}
static inline zc_i64x2 zc_rt_i64x2_max(zc_i64x2 a, zc_i64x2 b) {
    zc_i64x2 r;
    r.lanes[0] = (a.lanes[0] > b.lanes[0]) ? a.lanes[0] : b.lanes[0];
    r.lanes[1] = (a.lanes[1] > b.lanes[1]) ? a.lanes[1] : b.lanes[1];
    return r;
}
static inline zc_i64x2 zc_rt_i64x2_abs(zc_i64x2 a) {
    zc_i64x2 r;
    r.lanes[0] = (a.lanes[0] < 0) ? (int64_t)(UINT64_C(0) - (uint64_t)a.lanes[0]) : a.lanes[0];
    r.lanes[1] = (a.lanes[1] < 0) ? (int64_t)(UINT64_C(0) - (uint64_t)a.lanes[1]) : a.lanes[1];
    return r;
}
static inline zc_u64x2 zc_rt_i64x2_cmpeq(zc_i64x2 a, zc_i64x2 b) {
    zc_u64x2 r;
    r.lanes[0] = (a.lanes[0] == b.lanes[0]) ? UINT64_MAX : 0u;
    r.lanes[1] = (a.lanes[1] == b.lanes[1]) ? UINT64_MAX : 0u;
    return r;
}
static inline zc_u64x2 zc_rt_i64x2_cmplt(zc_i64x2 a, zc_i64x2 b) {
    zc_u64x2 r;
    r.lanes[0] = (a.lanes[0] < b.lanes[0]) ? UINT64_MAX : 0u;
    r.lanes[1] = (a.lanes[1] < b.lanes[1]) ? UINT64_MAX : 0u;
    return r;
}
static inline zc_u64x2 zc_rt_i64x2_cmpgt(zc_i64x2 a, zc_i64x2 b) {
    zc_u64x2 r;
    r.lanes[0] = (a.lanes[0] > b.lanes[0]) ? UINT64_MAX : 0u;
    r.lanes[1] = (a.lanes[1] > b.lanes[1]) ? UINT64_MAX : 0u;
    return r;
}
static inline uint32_t zc_rt_i64x2_movemask(zc_i64x2 a) {
    return (uint32_t)((((uint64_t)a.lanes[0]) >> 63u) | ((((uint64_t)a.lanes[1]) >> 63u) << 1u));
}
static inline zc_i64x2 zc_rt_i64x2_select(zc_u64x2 mask, zc_i64x2 a, zc_i64x2 b) {
    zc_i64x2 r;
    r.lanes[0] = ((mask.lanes[0] >> 63u) != 0u) ? a.lanes[0] : b.lanes[0];
    r.lanes[1] = ((mask.lanes[1] >> 63u) != 0u) ? a.lanes[1] : b.lanes[1];
    return r;
}

static inline zc_u64x2 zc_rt_u64x2_splat(uint64_t x) {
    zc_u64x2 r; r.lanes[0] = x; r.lanes[1] = x; return r;
}
static inline zc_u64x2 zc_rt_u64x2_add(zc_u64x2 a, zc_u64x2 b) {
    zc_u64x2 r; r.lanes[0] = a.lanes[0] + b.lanes[0]; r.lanes[1] = a.lanes[1] + b.lanes[1]; return r;
}
static inline zc_u64x2 zc_rt_u64x2_sub(zc_u64x2 a, zc_u64x2 b) {
    zc_u64x2 r; r.lanes[0] = a.lanes[0] - b.lanes[0]; r.lanes[1] = a.lanes[1] - b.lanes[1]; return r;
}
static inline zc_u64x2 zc_rt_u64x2_mul(zc_u64x2 a, zc_u64x2 b) {
    zc_u64x2 r; r.lanes[0] = a.lanes[0] * b.lanes[0]; r.lanes[1] = a.lanes[1] * b.lanes[1]; return r;
}
static inline zc_u64x2 zc_rt_u64x2_and(zc_u64x2 a, zc_u64x2 b) {
    zc_u64x2 r; r.lanes[0] = a.lanes[0] & b.lanes[0]; r.lanes[1] = a.lanes[1] & b.lanes[1]; return r;
}
static inline zc_u64x2 zc_rt_u64x2_or(zc_u64x2 a, zc_u64x2 b) {
    zc_u64x2 r; r.lanes[0] = a.lanes[0] | b.lanes[0]; r.lanes[1] = a.lanes[1] | b.lanes[1]; return r;
}
static inline zc_u64x2 zc_rt_u64x2_xor(zc_u64x2 a, zc_u64x2 b) {
    zc_u64x2 r; r.lanes[0] = a.lanes[0] ^ b.lanes[0]; r.lanes[1] = a.lanes[1] ^ b.lanes[1]; return r;
}
static inline uint64_t zc_rt_u64x2_hsum(zc_u64x2 a) {
    return a.lanes[0] + a.lanes[1];
}
static inline zc_u64x2 zc_rt_u64x2_min(zc_u64x2 a, zc_u64x2 b) {
    zc_u64x2 r;
    r.lanes[0] = (a.lanes[0] < b.lanes[0]) ? a.lanes[0] : b.lanes[0];
    r.lanes[1] = (a.lanes[1] < b.lanes[1]) ? a.lanes[1] : b.lanes[1];
    return r;
}
static inline zc_u64x2 zc_rt_u64x2_max(zc_u64x2 a, zc_u64x2 b) {
    zc_u64x2 r;
    r.lanes[0] = (a.lanes[0] > b.lanes[0]) ? a.lanes[0] : b.lanes[0];
    r.lanes[1] = (a.lanes[1] > b.lanes[1]) ? a.lanes[1] : b.lanes[1];
    return r;
}
static inline zc_u64x2 zc_rt_u64x2_cmpeq(zc_u64x2 a, zc_u64x2 b) {
    zc_u64x2 r;
    r.lanes[0] = (a.lanes[0] == b.lanes[0]) ? UINT64_MAX : 0u;
    r.lanes[1] = (a.lanes[1] == b.lanes[1]) ? UINT64_MAX : 0u;
    return r;
}
static inline zc_u64x2 zc_rt_u64x2_cmplt(zc_u64x2 a, zc_u64x2 b) {
    zc_u64x2 r;
    r.lanes[0] = (a.lanes[0] < b.lanes[0]) ? UINT64_MAX : 0u;
    r.lanes[1] = (a.lanes[1] < b.lanes[1]) ? UINT64_MAX : 0u;
    return r;
}
static inline zc_u64x2 zc_rt_u64x2_cmpgt(zc_u64x2 a, zc_u64x2 b) {
    zc_u64x2 r;
    r.lanes[0] = (a.lanes[0] > b.lanes[0]) ? UINT64_MAX : 0u;
    r.lanes[1] = (a.lanes[1] > b.lanes[1]) ? UINT64_MAX : 0u;
    return r;
}
static inline uint32_t zc_rt_u64x2_movemask(zc_u64x2 a) {
    return (uint32_t)((a.lanes[0] >> 63u) | ((a.lanes[1] >> 63u) << 1u));
}
static inline zc_u64x2 zc_rt_u64x2_select(zc_u64x2 mask, zc_u64x2 a, zc_u64x2 b) {
    zc_u64x2 r;
    r.lanes[0] = ((mask.lanes[0] >> 63u) != 0u) ? a.lanes[0] : b.lanes[0];
    r.lanes[1] = ((mask.lanes[1] >> 63u) != 0u) ? a.lanes[1] : b.lanes[1];
    return r;
}

static inline zc_f64x2 zc_rt_f64x2_splat(double x) {
    zc_f64x2 r; r.lanes[0] = x; r.lanes[1] = x; return r;
}
static inline zc_f64x2 zc_rt_f64x2_add(zc_f64x2 a, zc_f64x2 b) {
    zc_f64x2 r; r.lanes[0] = a.lanes[0] + b.lanes[0]; r.lanes[1] = a.lanes[1] + b.lanes[1]; return r;
}
static inline zc_f64x2 zc_rt_f64x2_sub(zc_f64x2 a, zc_f64x2 b) {
    zc_f64x2 r; r.lanes[0] = a.lanes[0] - b.lanes[0]; r.lanes[1] = a.lanes[1] - b.lanes[1]; return r;
}
static inline zc_f64x2 zc_rt_f64x2_mul(zc_f64x2 a, zc_f64x2 b) {
    zc_f64x2 r; r.lanes[0] = a.lanes[0] * b.lanes[0]; r.lanes[1] = a.lanes[1] * b.lanes[1]; return r;
}
static inline zc_f64x2 zc_rt_f64x2_fma(zc_f64x2 a, zc_f64x2 b, zc_f64x2 c) {
    zc_f64x2 r;
    r.lanes[0] = fma(a.lanes[0], b.lanes[0], c.lanes[0]);
    r.lanes[1] = fma(a.lanes[1], b.lanes[1], c.lanes[1]);
    return r;
}
static inline double zc_rt_f64x2_hsum(zc_f64x2 a) {
    return a.lanes[0] + a.lanes[1];
}
static inline zc_f64x2 zc_rt_f64x2_min(zc_f64x2 a, zc_f64x2 b) {
    zc_f64x2 r;
    r.lanes[0] = (a.lanes[0] < b.lanes[0]) ? a.lanes[0] : b.lanes[0];
    r.lanes[1] = (a.lanes[1] < b.lanes[1]) ? a.lanes[1] : b.lanes[1];
    return r;
}
static inline zc_f64x2 zc_rt_f64x2_max(zc_f64x2 a, zc_f64x2 b) {
    zc_f64x2 r;
    r.lanes[0] = (a.lanes[0] > b.lanes[0]) ? a.lanes[0] : b.lanes[0];
    r.lanes[1] = (a.lanes[1] > b.lanes[1]) ? a.lanes[1] : b.lanes[1];
    return r;
}
static inline zc_f64x2 zc_rt_f64x2_abs(zc_f64x2 a) {
    zc_f64x2 r; r.lanes[0] = fabs(a.lanes[0]); r.lanes[1] = fabs(a.lanes[1]); return r;
}
static inline zc_f64x2 zc_rt_f64x2_sqrt(zc_f64x2 a) {
    zc_f64x2 r; r.lanes[0] = sqrt(a.lanes[0]); r.lanes[1] = sqrt(a.lanes[1]); return r;
}
static inline zc_u64x2 zc_rt_f64x2_cmpeq(zc_f64x2 a, zc_f64x2 b) {
    zc_u64x2 r;
    r.lanes[0] = (a.lanes[0] == b.lanes[0]) ? UINT64_MAX : 0u;
    r.lanes[1] = (a.lanes[1] == b.lanes[1]) ? UINT64_MAX : 0u;
    return r;
}
static inline zc_u64x2 zc_rt_f64x2_cmplt(zc_f64x2 a, zc_f64x2 b) {
    zc_u64x2 r;
    r.lanes[0] = (a.lanes[0] < b.lanes[0]) ? UINT64_MAX : 0u;
    r.lanes[1] = (a.lanes[1] < b.lanes[1]) ? UINT64_MAX : 0u;
    return r;
}
static inline zc_u64x2 zc_rt_f64x2_cmpgt(zc_f64x2 a, zc_f64x2 b) {
    zc_u64x2 r;
    r.lanes[0] = (a.lanes[0] > b.lanes[0]) ? UINT64_MAX : 0u;
    r.lanes[1] = (a.lanes[1] > b.lanes[1]) ? UINT64_MAX : 0u;
    return r;
}
static inline uint32_t zc_rt_f64x2_movemask(zc_f64x2 a) {
    uint64_t u0 = 0u, u1 = 0u;
    memcpy(&u0, &a.lanes[0], 8u);
    memcpy(&u1, &a.lanes[1], 8u);
    return (uint32_t)((u0 >> 63u) | ((u1 >> 63u) << 1u));
}
static inline zc_f64x2 zc_rt_f64x2_select(zc_u64x2 mask, zc_f64x2 a, zc_f64x2 b) {
    zc_f64x2 r;
    r.lanes[0] = ((mask.lanes[0] >> 63u) != 0u) ? a.lanes[0] : b.lanes[0];
    r.lanes[1] = ((mask.lanes[1] >> 63u) != 0u) ? a.lanes[1] : b.lanes[1];
    return r;
}

#endif /* 128-bit expanded backends */

_Static_assert(sizeof(zc_f64x2) == 16u, "zc_f64x2 must be 16 bytes");
_Static_assert(sizeof(zc_i64x2) == 16u, "zc_i64x2 must be 16 bytes");
_Static_assert(sizeof(zc_u64x2) == 16u, "zc_u64x2 must be 16 bytes");
_Static_assert(sizeof(zc_i16x8) == 16u, "zc_i16x8 must be 16 bytes");

/* 128-bit unaligned load/store for new types */
static inline zc_f64x2 zc_rt_f64x2_load_u(const void *p) { zc_f64x2 r; memcpy(&r, p, 16u); return r; }
static inline void     zc_rt_f64x2_store_u(void *p, zc_f64x2 v) { memcpy(p, &v, 16u); }
static inline zc_i64x2 zc_rt_i64x2_load_u(const void *p) { zc_i64x2 r; memcpy(&r, p, 16u); return r; }
static inline void     zc_rt_i64x2_store_u(void *p, zc_i64x2 v) { memcpy(p, &v, 16u); }
static inline zc_u64x2 zc_rt_u64x2_load_u(const void *p) { zc_u64x2 r; memcpy(&r, p, 16u); return r; }
static inline void     zc_rt_u64x2_store_u(void *p, zc_u64x2 v) { memcpy(p, &v, 16u); }
static inline zc_i16x8 zc_rt_i16x8_load_u(const void *p) { zc_i16x8 r; memcpy(&r, p, 16u); return r; }
static inline void     zc_rt_i16x8_store_u(void *p, zc_i16x8 v) { memcpy(p, &v, 16u); }

/* 128-bit aligned load/store & non-temporal streaming store (all 8 types) */
#define ZC_RT_DEF_SIMD128_ALIGNED_IO(TNAME, PFX) \
    static inline TNAME zc_rt_##PFX##_load_aligned(const void *p) { \
        TNAME r; memcpy(&r, ZC_RT_ASSUME_ALIGNED(p, 16), 16u); return r; \
    } \
    static inline void zc_rt_##PFX##_store_aligned(void *p, TNAME v) { \
        memcpy(ZC_RT_ASSUME_ALIGNED(p, 16), &v, 16u); \
    }

ZC_RT_DEF_SIMD128_ALIGNED_IO(zc_u8x16, u8x16)
ZC_RT_DEF_SIMD128_ALIGNED_IO(zc_i16x8, i16x8)
ZC_RT_DEF_SIMD128_ALIGNED_IO(zc_i32x4, i32x4)
ZC_RT_DEF_SIMD128_ALIGNED_IO(zc_u32x4, u32x4)
ZC_RT_DEF_SIMD128_ALIGNED_IO(zc_f32x4, f32x4)
ZC_RT_DEF_SIMD128_ALIGNED_IO(zc_i64x2, i64x2)
ZC_RT_DEF_SIMD128_ALIGNED_IO(zc_u64x2, u64x2)
ZC_RT_DEF_SIMD128_ALIGNED_IO(zc_f64x2, f64x2)
#undef ZC_RT_DEF_SIMD128_ALIGNED_IO

#if defined(ZC_RT_SIMD_SSE)
static inline void zc_rt_u8x16_stream_store(void *p, zc_u8x16 v) { _mm_stream_si128((__m128i *)ZC_RT_ASSUME_ALIGNED(p, 16), v.v); }
static inline void zc_rt_i16x8_stream_store(void *p, zc_i16x8 v) { _mm_stream_si128((__m128i *)ZC_RT_ASSUME_ALIGNED(p, 16), v.v); }
static inline void zc_rt_i32x4_stream_store(void *p, zc_i32x4 v) { _mm_stream_si128((__m128i *)ZC_RT_ASSUME_ALIGNED(p, 16), v.v); }
static inline void zc_rt_u32x4_stream_store(void *p, zc_u32x4 v) { _mm_stream_si128((__m128i *)ZC_RT_ASSUME_ALIGNED(p, 16), v.v); }
static inline void zc_rt_f32x4_stream_store(void *p, zc_f32x4 v) { _mm_stream_ps((float *)ZC_RT_ASSUME_ALIGNED(p, 16), v.v); }
static inline void zc_rt_i64x2_stream_store(void *p, zc_i64x2 v) { _mm_stream_si128((__m128i *)ZC_RT_ASSUME_ALIGNED(p, 16), v.v); }
static inline void zc_rt_u64x2_stream_store(void *p, zc_u64x2 v) { _mm_stream_si128((__m128i *)ZC_RT_ASSUME_ALIGNED(p, 16), v.v); }
static inline void zc_rt_f64x2_stream_store(void *p, zc_f64x2 v) { _mm_stream_pd((double *)ZC_RT_ASSUME_ALIGNED(p, 16), v.v); }
#else
static inline void zc_rt_u8x16_stream_store(void *p, zc_u8x16 v) { zc_rt_u8x16_store_aligned(p, v); }
static inline void zc_rt_i16x8_stream_store(void *p, zc_i16x8 v) { zc_rt_i16x8_store_aligned(p, v); }
static inline void zc_rt_i32x4_stream_store(void *p, zc_i32x4 v) { zc_rt_i32x4_store_aligned(p, v); }
static inline void zc_rt_u32x4_stream_store(void *p, zc_u32x4 v) { zc_rt_u32x4_store_aligned(p, v); }
static inline void zc_rt_f32x4_stream_store(void *p, zc_f32x4 v) { zc_rt_f32x4_store_aligned(p, v); }
static inline void zc_rt_i64x2_stream_store(void *p, zc_i64x2 v) { zc_rt_i64x2_store_aligned(p, v); }
static inline void zc_rt_u64x2_stream_store(void *p, zc_u64x2 v) { zc_rt_u64x2_store_aligned(p, v); }
static inline void zc_rt_f64x2_stream_store(void *p, zc_f64x2 v) { zc_rt_f64x2_store_aligned(p, v); }
#endif

/* ----- 9C.2: 256-Bit Expanded Types, Predicates & Math ----- */

#if defined(ZC_RT_SIMD256_AVX2)

typedef struct { _Alignas(32) __m256d v; } zc_f64x4;
typedef struct { _Alignas(32) __m256i v; } zc_i64x4;
typedef struct { _Alignas(32) __m256i v; } zc_u64x4;
typedef struct { _Alignas(32) __m256i v; } zc_i16x16;

/* Expanded u8x32 / i32x8 / u32x8 / f32x8 predicates & math (AVX2) */
static inline zc_u8x32 zc_rt_u8x32_min(zc_u8x32 a, zc_u8x32 b) {
    zc_u8x32 r; r.v = _mm256_min_epu8(a.v, b.v); return r;
}
static inline zc_u8x32 zc_rt_u8x32_max(zc_u8x32 a, zc_u8x32 b) {
    zc_u8x32 r; r.v = _mm256_max_epu8(a.v, b.v); return r;
}
static inline zc_u8x32 zc_rt_u8x32_cmpeq(zc_u8x32 a, zc_u8x32 b) {
    zc_u8x32 r; r.v = _mm256_cmpeq_epi8(a.v, b.v); return r;
}
static inline zc_u8x32 zc_rt_u8x32_cmpgt(zc_u8x32 a, zc_u8x32 b) {
    __m256i bias = _mm256_set1_epi8((char)0x80);
    zc_u8x32 r; r.v = _mm256_cmpgt_epi8(_mm256_xor_si256(a.v, bias), _mm256_xor_si256(b.v, bias)); return r;
}
static inline zc_u8x32 zc_rt_u8x32_cmplt(zc_u8x32 a, zc_u8x32 b) {
    return zc_rt_u8x32_cmpgt(b, a);
}
static inline uint32_t zc_rt_u8x32_movemask(zc_u8x32 a) {
    return (uint32_t)_mm256_movemask_epi8(a.v);
}
static inline zc_u8x32 zc_rt_u8x32_select(zc_u8x32 mask, zc_u8x32 a, zc_u8x32 b) {
    zc_u8x32 r; r.v = _mm256_blendv_epi8(b.v, a.v, mask.v); return r;
}

static inline zc_i32x8 zc_rt_i32x8_min(zc_i32x8 a, zc_i32x8 b) {
    zc_i32x8 r; r.v = _mm256_min_epi32(a.v, b.v); return r;
}
static inline zc_i32x8 zc_rt_i32x8_max(zc_i32x8 a, zc_i32x8 b) {
    zc_i32x8 r; r.v = _mm256_max_epi32(a.v, b.v); return r;
}
static inline zc_i32x8 zc_rt_i32x8_abs(zc_i32x8 a) {
    zc_i32x8 r; r.v = _mm256_abs_epi32(a.v); return r;
}
static inline zc_u32x8 zc_rt_i32x8_cmpeq(zc_i32x8 a, zc_i32x8 b) {
    zc_u32x8 r; r.v = _mm256_cmpeq_epi32(a.v, b.v); return r;
}
static inline zc_u32x8 zc_rt_i32x8_cmpgt(zc_i32x8 a, zc_i32x8 b) {
    zc_u32x8 r; r.v = _mm256_cmpgt_epi32(a.v, b.v); return r;
}
static inline zc_u32x8 zc_rt_i32x8_cmplt(zc_i32x8 a, zc_i32x8 b) {
    zc_u32x8 r; r.v = _mm256_cmpgt_epi32(b.v, a.v); return r;
}
static inline uint32_t zc_rt_i32x8_movemask(zc_i32x8 a) {
    return (uint32_t)_mm256_movemask_ps(_mm256_castsi256_ps(a.v)) & 0xFFu;
}
static inline zc_i32x8 zc_rt_i32x8_select(zc_u32x8 mask, zc_i32x8 a, zc_i32x8 b) {
    zc_i32x8 r;
    r.v = _mm256_castps_si256(_mm256_blendv_ps(_mm256_castsi256_ps(b.v), _mm256_castsi256_ps(a.v), _mm256_castsi256_ps(mask.v)));
    return r;
}

static inline zc_u32x8 zc_rt_u32x8_min(zc_u32x8 a, zc_u32x8 b) {
    zc_u32x8 r; r.v = _mm256_min_epu32(a.v, b.v); return r;
}
static inline zc_u32x8 zc_rt_u32x8_max(zc_u32x8 a, zc_u32x8 b) {
    zc_u32x8 r; r.v = _mm256_max_epu32(a.v, b.v); return r;
}
static inline zc_u32x8 zc_rt_u32x8_cmpeq(zc_u32x8 a, zc_u32x8 b) {
    zc_u32x8 r; r.v = _mm256_cmpeq_epi32(a.v, b.v); return r;
}
static inline zc_u32x8 zc_rt_u32x8_cmpgt(zc_u32x8 a, zc_u32x8 b) {
    __m256i bias = _mm256_set1_epi32((int32_t)0x80000000u);
    zc_u32x8 r; r.v = _mm256_cmpgt_epi32(_mm256_xor_si256(a.v, bias), _mm256_xor_si256(b.v, bias)); return r;
}
static inline zc_u32x8 zc_rt_u32x8_cmplt(zc_u32x8 a, zc_u32x8 b) {
    return zc_rt_u32x8_cmpgt(b, a);
}
static inline uint32_t zc_rt_u32x8_movemask(zc_u32x8 a) {
    return (uint32_t)_mm256_movemask_ps(_mm256_castsi256_ps(a.v)) & 0xFFu;
}
static inline zc_u32x8 zc_rt_u32x8_select(zc_u32x8 mask, zc_u32x8 a, zc_u32x8 b) {
    zc_u32x8 r;
    r.v = _mm256_castps_si256(_mm256_blendv_ps(_mm256_castsi256_ps(b.v), _mm256_castsi256_ps(a.v), _mm256_castsi256_ps(mask.v)));
    return r;
}

static inline zc_f32x8 zc_rt_f32x8_min(zc_f32x8 a, zc_f32x8 b) {
    zc_f32x8 r; r.v = _mm256_min_ps(a.v, b.v); return r;
}
static inline zc_f32x8 zc_rt_f32x8_max(zc_f32x8 a, zc_f32x8 b) {
    zc_f32x8 r; r.v = _mm256_max_ps(a.v, b.v); return r;
}
static inline zc_f32x8 zc_rt_f32x8_abs(zc_f32x8 a) {
    zc_f32x8 r; r.v = _mm256_andnot_ps(_mm256_set1_ps(-0.0f), a.v); return r;
}
static inline zc_f32x8 zc_rt_f32x8_sqrt(zc_f32x8 a) {
    zc_f32x8 r; r.v = _mm256_sqrt_ps(a.v); return r;
}
static inline zc_u32x8 zc_rt_f32x8_cmpeq(zc_f32x8 a, zc_f32x8 b) {
    zc_u32x8 r; r.v = _mm256_castps_si256(_mm256_cmp_ps(a.v, b.v, _CMP_EQ_OQ)); return r;
}
static inline zc_u32x8 zc_rt_f32x8_cmplt(zc_f32x8 a, zc_f32x8 b) {
    zc_u32x8 r; r.v = _mm256_castps_si256(_mm256_cmp_ps(a.v, b.v, _CMP_LT_OQ)); return r;
}
static inline zc_u32x8 zc_rt_f32x8_cmpgt(zc_f32x8 a, zc_f32x8 b) {
    zc_u32x8 r; r.v = _mm256_castps_si256(_mm256_cmp_ps(a.v, b.v, _CMP_GT_OQ)); return r;
}
static inline uint32_t zc_rt_f32x8_movemask(zc_f32x8 a) {
    return (uint32_t)_mm256_movemask_ps(a.v) & 0xFFu;
}
static inline zc_f32x8 zc_rt_f32x8_select(zc_u32x8 mask, zc_f32x8 a, zc_f32x8 b) {
    zc_f32x8 r; r.v = _mm256_blendv_ps(b.v, a.v, _mm256_castsi256_ps(mask.v)); return r;
}

/* i16x16 (AVX2) */
static inline zc_i16x16 zc_rt_i16x16_splat(int16_t x) {
    zc_i16x16 r; r.v = _mm256_set1_epi16(x); return r;
}
static inline zc_i16x16 zc_rt_i16x16_add(zc_i16x16 a, zc_i16x16 b) {
    zc_i16x16 r; r.v = _mm256_add_epi16(a.v, b.v); return r;
}
static inline zc_i16x16 zc_rt_i16x16_sub(zc_i16x16 a, zc_i16x16 b) {
    zc_i16x16 r; r.v = _mm256_sub_epi16(a.v, b.v); return r;
}
static inline zc_i16x16 zc_rt_i16x16_mul(zc_i16x16 a, zc_i16x16 b) {
    zc_i16x16 r; r.v = _mm256_mullo_epi16(a.v, b.v); return r;
}
static inline zc_i16x16 zc_rt_i16x16_and(zc_i16x16 a, zc_i16x16 b) {
    zc_i16x16 r; r.v = _mm256_and_si256(a.v, b.v); return r;
}
static inline zc_i16x16 zc_rt_i16x16_or(zc_i16x16 a, zc_i16x16 b) {
    zc_i16x16 r; r.v = _mm256_or_si256(a.v, b.v); return r;
}
static inline zc_i16x16 zc_rt_i16x16_xor(zc_i16x16 a, zc_i16x16 b) {
    zc_i16x16 r; r.v = _mm256_xor_si256(a.v, b.v); return r;
}
static inline int16_t zc_rt_i16x16_hsum(zc_i16x16 a) {
    zc_i16x8 lo, hi;
    lo.v = _mm256_castsi256_si128(a.v);
    hi.v = _mm256_extracti128_si256(a.v, 1);
    return zc_rt_i16x8_hsum(zc_rt_i16x8_add(lo, hi));
}
static inline zc_i16x16 zc_rt_i16x16_min(zc_i16x16 a, zc_i16x16 b) {
    zc_i16x16 r; r.v = _mm256_min_epi16(a.v, b.v); return r;
}
static inline zc_i16x16 zc_rt_i16x16_max(zc_i16x16 a, zc_i16x16 b) {
    zc_i16x16 r; r.v = _mm256_max_epi16(a.v, b.v); return r;
}
static inline zc_i16x16 zc_rt_i16x16_abs(zc_i16x16 a) {
    zc_i16x16 r; r.v = _mm256_abs_epi16(a.v); return r;
}
static inline zc_i16x16 zc_rt_i16x16_cmpeq(zc_i16x16 a, zc_i16x16 b) {
    zc_i16x16 r; r.v = _mm256_cmpeq_epi16(a.v, b.v); return r;
}
static inline zc_i16x16 zc_rt_i16x16_cmpgt(zc_i16x16 a, zc_i16x16 b) {
    zc_i16x16 r; r.v = _mm256_cmpgt_epi16(a.v, b.v); return r;
}
static inline zc_i16x16 zc_rt_i16x16_cmplt(zc_i16x16 a, zc_i16x16 b) {
    zc_i16x16 r; r.v = _mm256_cmpgt_epi16(b.v, a.v); return r;
}
static inline uint32_t zc_rt_i16x16_movemask(zc_i16x16 a) {
    __m128i lo = _mm_srai_epi16(_mm256_castsi256_si128(a.v), 15);
    __m128i hi = _mm_srai_epi16(_mm256_extracti128_si256(a.v, 1), 15);
    return (uint32_t)_mm_movemask_epi8(_mm_packs_epi16(lo, hi)) & 0xFFFFu;
}
static inline zc_i16x16 zc_rt_i16x16_select(zc_i16x16 mask, zc_i16x16 a, zc_i16x16 b) {
    __m256i lm = _mm256_srai_epi16(mask.v, 15);
    zc_i16x16 r; r.v = _mm256_blendv_epi8(b.v, a.v, lm); return r;
}

/* i64x4 & u64x4 (AVX2) */
static inline __m256i zc_rt_avx2_mul_epi64(__m256i a, __m256i b) {
    __m256i a_hi = _mm256_srli_epi64(a, 32);
    __m256i b_hi = _mm256_srli_epi64(b, 32);
    __m256i lo   = _mm256_mul_epu32(a, b);
    __m256i mid  = _mm256_add_epi64(_mm256_mul_epu32(a, b_hi), _mm256_mul_epu32(a_hi, b));
    return _mm256_add_epi64(lo, _mm256_slli_epi64(mid, 32));
}
static inline zc_i64x4 zc_rt_i64x4_splat(int64_t x) {
    zc_i64x4 r; r.v = _mm256_set1_epi64x(x); return r;
}
static inline zc_i64x4 zc_rt_i64x4_add(zc_i64x4 a, zc_i64x4 b) {
    zc_i64x4 r; r.v = _mm256_add_epi64(a.v, b.v); return r;
}
static inline zc_i64x4 zc_rt_i64x4_sub(zc_i64x4 a, zc_i64x4 b) {
    zc_i64x4 r; r.v = _mm256_sub_epi64(a.v, b.v); return r;
}
static inline zc_i64x4 zc_rt_i64x4_mul(zc_i64x4 a, zc_i64x4 b) {
    zc_i64x4 r; r.v = zc_rt_avx2_mul_epi64(a.v, b.v); return r;
}
static inline zc_i64x4 zc_rt_i64x4_and(zc_i64x4 a, zc_i64x4 b) {
    zc_i64x4 r; r.v = _mm256_and_si256(a.v, b.v); return r;
}
static inline zc_i64x4 zc_rt_i64x4_or(zc_i64x4 a, zc_i64x4 b) {
    zc_i64x4 r; r.v = _mm256_or_si256(a.v, b.v); return r;
}
static inline zc_i64x4 zc_rt_i64x4_xor(zc_i64x4 a, zc_i64x4 b) {
    zc_i64x4 r; r.v = _mm256_xor_si256(a.v, b.v); return r;
}
static inline int64_t zc_rt_i64x4_hsum(zc_i64x4 a) {
    zc_i64x2 lo, hi;
    lo.v = _mm256_castsi256_si128(a.v);
    hi.v = _mm256_extracti128_si256(a.v, 1);
    return zc_rt_i64x2_hsum(zc_rt_i64x2_add(lo, hi));
}
static inline zc_u64x4 zc_rt_i64x4_cmpeq(zc_i64x4 a, zc_i64x4 b) {
    zc_u64x4 r; r.v = _mm256_cmpeq_epi64(a.v, b.v); return r;
}
static inline zc_u64x4 zc_rt_i64x4_cmpgt(zc_i64x4 a, zc_i64x4 b) {
    zc_u64x4 r; r.v = _mm256_cmpgt_epi64(a.v, b.v); return r;
}
static inline zc_u64x4 zc_rt_i64x4_cmplt(zc_i64x4 a, zc_i64x4 b) {
    zc_u64x4 r; r.v = _mm256_cmpgt_epi64(b.v, a.v); return r;
}
static inline zc_i64x4 zc_rt_i64x4_min(zc_i64x4 a, zc_i64x4 b) {
    __m256i m = _mm256_cmpgt_epi64(b.v, a.v);
    zc_i64x4 r; r.v = _mm256_blendv_epi8(b.v, a.v, m); return r;
}
static inline zc_i64x4 zc_rt_i64x4_max(zc_i64x4 a, zc_i64x4 b) {
    __m256i m = _mm256_cmpgt_epi64(a.v, b.v);
    zc_i64x4 r; r.v = _mm256_blendv_epi8(b.v, a.v, m); return r;
}
static inline zc_i64x4 zc_rt_i64x4_abs(zc_i64x4 a) {
    __m256i s = _mm256_cmpgt_epi64(_mm256_setzero_si256(), a.v);
    zc_i64x4 r; r.v = _mm256_sub_epi64(_mm256_xor_si256(a.v, s), s); return r;
}
static inline uint32_t zc_rt_i64x4_movemask(zc_i64x4 a) {
    return (uint32_t)_mm256_movemask_pd(_mm256_castsi256_pd(a.v)) & 0xFu;
}
static inline zc_i64x4 zc_rt_i64x4_select(zc_u64x4 mask, zc_i64x4 a, zc_i64x4 b) {
    zc_i64x4 r;
    r.v = _mm256_castpd_si256(_mm256_blendv_pd(_mm256_castsi256_pd(b.v), _mm256_castsi256_pd(a.v), _mm256_castsi256_pd(mask.v)));
    return r;
}

static inline zc_u64x4 zc_rt_u64x4_splat(uint64_t x) {
    zc_u64x4 r; r.v = _mm256_set1_epi64x((int64_t)x); return r;
}
static inline zc_u64x4 zc_rt_u64x4_add(zc_u64x4 a, zc_u64x4 b) {
    zc_u64x4 r; r.v = _mm256_add_epi64(a.v, b.v); return r;
}
static inline zc_u64x4 zc_rt_u64x4_sub(zc_u64x4 a, zc_u64x4 b) {
    zc_u64x4 r; r.v = _mm256_sub_epi64(a.v, b.v); return r;
}
static inline zc_u64x4 zc_rt_u64x4_mul(zc_u64x4 a, zc_u64x4 b) {
    zc_u64x4 r; r.v = zc_rt_avx2_mul_epi64(a.v, b.v); return r;
}
static inline zc_u64x4 zc_rt_u64x4_and(zc_u64x4 a, zc_u64x4 b) {
    zc_u64x4 r; r.v = _mm256_and_si256(a.v, b.v); return r;
}
static inline zc_u64x4 zc_rt_u64x4_or(zc_u64x4 a, zc_u64x4 b) {
    zc_u64x4 r; r.v = _mm256_or_si256(a.v, b.v); return r;
}
static inline zc_u64x4 zc_rt_u64x4_xor(zc_u64x4 a, zc_u64x4 b) {
    zc_u64x4 r; r.v = _mm256_xor_si256(a.v, b.v); return r;
}
static inline uint64_t zc_rt_u64x4_hsum(zc_u64x4 a) {
    zc_u64x2 lo, hi;
    lo.v = _mm256_castsi256_si128(a.v);
    hi.v = _mm256_extracti128_si256(a.v, 1);
    return zc_rt_u64x2_hsum(zc_rt_u64x2_add(lo, hi));
}
static inline zc_u64x4 zc_rt_u64x4_cmpeq(zc_u64x4 a, zc_u64x4 b) {
    zc_u64x4 r; r.v = _mm256_cmpeq_epi64(a.v, b.v); return r;
}
static inline zc_u64x4 zc_rt_u64x4_cmpgt(zc_u64x4 a, zc_u64x4 b) {
    __m256i bias = _mm256_set1_epi64x((int64_t)UINT64_C(0x8000000000000000));
    zc_u64x4 r; r.v = _mm256_cmpgt_epi64(_mm256_xor_si256(a.v, bias), _mm256_xor_si256(b.v, bias)); return r;
}
static inline zc_u64x4 zc_rt_u64x4_cmplt(zc_u64x4 a, zc_u64x4 b) {
    return zc_rt_u64x4_cmpgt(b, a);
}
static inline zc_u64x4 zc_rt_u64x4_min(zc_u64x4 a, zc_u64x4 b) {
    __m256i m = zc_rt_u64x4_cmplt(a, b).v;
    zc_u64x4 r; r.v = _mm256_blendv_epi8(b.v, a.v, m); return r;
}
static inline zc_u64x4 zc_rt_u64x4_max(zc_u64x4 a, zc_u64x4 b) {
    __m256i m = zc_rt_u64x4_cmpgt(a, b).v;
    zc_u64x4 r; r.v = _mm256_blendv_epi8(b.v, a.v, m); return r;
}
static inline uint32_t zc_rt_u64x4_movemask(zc_u64x4 a) {
    return (uint32_t)_mm256_movemask_pd(_mm256_castsi256_pd(a.v)) & 0xFu;
}
static inline zc_u64x4 zc_rt_u64x4_select(zc_u64x4 mask, zc_u64x4 a, zc_u64x4 b) {
    zc_u64x4 r;
    r.v = _mm256_castpd_si256(_mm256_blendv_pd(_mm256_castsi256_pd(b.v), _mm256_castsi256_pd(a.v), _mm256_castsi256_pd(mask.v)));
    return r;
}

/* f64x4 (AVX2) */
static inline zc_f64x4 zc_rt_f64x4_splat(double x) {
    zc_f64x4 r; r.v = _mm256_set1_pd(x); return r;
}
static inline zc_f64x4 zc_rt_f64x4_add(zc_f64x4 a, zc_f64x4 b) {
    zc_f64x4 r; r.v = _mm256_add_pd(a.v, b.v); return r;
}
static inline zc_f64x4 zc_rt_f64x4_sub(zc_f64x4 a, zc_f64x4 b) {
    zc_f64x4 r; r.v = _mm256_sub_pd(a.v, b.v); return r;
}
static inline zc_f64x4 zc_rt_f64x4_mul(zc_f64x4 a, zc_f64x4 b) {
    zc_f64x4 r; r.v = _mm256_mul_pd(a.v, b.v); return r;
}
static inline zc_f64x4 zc_rt_f64x4_fma(zc_f64x4 a, zc_f64x4 b, zc_f64x4 c) {
    zc_f64x4 r;
#if defined(__FMA__)
    r.v = _mm256_fmadd_pd(a.v, b.v, c.v);
#else
    r.v = _mm256_add_pd(_mm256_mul_pd(a.v, b.v), c.v);
#endif
    return r;
}
static inline double zc_rt_f64x4_hsum(zc_f64x4 a) {
    __m128d lo = _mm256_castpd256_pd128(a.v);
    __m128d hi = _mm256_extractf128_pd(a.v, 1);
    __m128d s0 = _mm_add_pd(lo, hi);
    return _mm_cvtsd_f64(_mm_add_sd(s0, _mm_unpackhi_pd(s0, s0)));
}
static inline zc_f64x4 zc_rt_f64x4_min(zc_f64x4 a, zc_f64x4 b) {
    zc_f64x4 r; r.v = _mm256_min_pd(a.v, b.v); return r;
}
static inline zc_f64x4 zc_rt_f64x4_max(zc_f64x4 a, zc_f64x4 b) {
    zc_f64x4 r; r.v = _mm256_max_pd(a.v, b.v); return r;
}
static inline zc_f64x4 zc_rt_f64x4_abs(zc_f64x4 a) {
    zc_f64x4 r; r.v = _mm256_andnot_pd(_mm256_set1_pd(-0.0), a.v); return r;
}
static inline zc_f64x4 zc_rt_f64x4_sqrt(zc_f64x4 a) {
    zc_f64x4 r; r.v = _mm256_sqrt_pd(a.v); return r;
}
static inline zc_u64x4 zc_rt_f64x4_cmpeq(zc_f64x4 a, zc_f64x4 b) {
    zc_u64x4 r; r.v = _mm256_castpd_si256(_mm256_cmp_pd(a.v, b.v, _CMP_EQ_OQ)); return r;
}
static inline zc_u64x4 zc_rt_f64x4_cmplt(zc_f64x4 a, zc_f64x4 b) {
    zc_u64x4 r; r.v = _mm256_castpd_si256(_mm256_cmp_pd(a.v, b.v, _CMP_LT_OQ)); return r;
}
static inline zc_u64x4 zc_rt_f64x4_cmpgt(zc_f64x4 a, zc_f64x4 b) {
    zc_u64x4 r; r.v = _mm256_castpd_si256(_mm256_cmp_pd(a.v, b.v, _CMP_GT_OQ)); return r;
}
static inline uint32_t zc_rt_f64x4_movemask(zc_f64x4 a) {
    return (uint32_t)_mm256_movemask_pd(a.v) & 0xFu;
}
static inline zc_f64x4 zc_rt_f64x4_select(zc_u64x4 mask, zc_f64x4 a, zc_f64x4 b) {
    zc_f64x4 r; r.v = _mm256_blendv_pd(b.v, a.v, _mm256_castsi256_pd(mask.v)); return r;
}

#elif defined(ZC_RT_SIMD256_NEON) || defined(ZC_RT_SIMD256_SSE) /* Dual-128-bit NEON / SSE */

typedef struct { _Alignas(32) zc_f64x2 lo; zc_f64x2 hi; } zc_f64x4;
typedef struct { _Alignas(32) zc_i64x2 lo; zc_i64x2 hi; } zc_i64x4;
typedef struct { _Alignas(32) zc_u64x2 lo; zc_u64x2 hi; } zc_u64x4;
typedef struct { _Alignas(32) zc_i16x8 lo; zc_i16x8 hi; } zc_i16x16;

#if defined(ZC_RT_SIMD256_NEON)
#  define ZC_RT_LO128(T128, x) ((T128){ (x).lo })
#  define ZC_RT_HI128(T128, x) ((T128){ (x).hi })
#  define ZC_RT_PACK256(T256, a128, b128) ((T256){ (a128).v, (b128).v })
#else
#  define ZC_RT_LO128(T128, x) ((x).lo)
#  define ZC_RT_HI128(T128, x) ((x).hi)
#  define ZC_RT_PACK256(T256, a128, b128) ((T256){ (a128), (b128) })
#endif

/* Expanded u8x32 / i32x8 / u32x8 / f32x8 predicates & math (Dual-128) */
static inline zc_u8x32 zc_rt_u8x32_min(zc_u8x32 a, zc_u8x32 b) {
    return ZC_RT_PACK256(zc_u8x32, zc_rt_u8x16_min(ZC_RT_LO128(zc_u8x16, a), ZC_RT_LO128(zc_u8x16, b)),
                                   zc_rt_u8x16_min(ZC_RT_HI128(zc_u8x16, a), ZC_RT_HI128(zc_u8x16, b)));
}
static inline zc_u8x32 zc_rt_u8x32_max(zc_u8x32 a, zc_u8x32 b) {
    return ZC_RT_PACK256(zc_u8x32, zc_rt_u8x16_max(ZC_RT_LO128(zc_u8x16, a), ZC_RT_LO128(zc_u8x16, b)),
                                   zc_rt_u8x16_max(ZC_RT_HI128(zc_u8x16, a), ZC_RT_HI128(zc_u8x16, b)));
}
static inline zc_u8x32 zc_rt_u8x32_cmpeq(zc_u8x32 a, zc_u8x32 b) {
    return ZC_RT_PACK256(zc_u8x32, zc_rt_u8x16_cmpeq(ZC_RT_LO128(zc_u8x16, a), ZC_RT_LO128(zc_u8x16, b)),
                                   zc_rt_u8x16_cmpeq(ZC_RT_HI128(zc_u8x16, a), ZC_RT_HI128(zc_u8x16, b)));
}
static inline zc_u8x32 zc_rt_u8x32_cmplt(zc_u8x32 a, zc_u8x32 b) {
    return ZC_RT_PACK256(zc_u8x32, zc_rt_u8x16_cmplt(ZC_RT_LO128(zc_u8x16, a), ZC_RT_LO128(zc_u8x16, b)),
                                   zc_rt_u8x16_cmplt(ZC_RT_HI128(zc_u8x16, a), ZC_RT_HI128(zc_u8x16, b)));
}
static inline zc_u8x32 zc_rt_u8x32_cmpgt(zc_u8x32 a, zc_u8x32 b) {
    return ZC_RT_PACK256(zc_u8x32, zc_rt_u8x16_cmpgt(ZC_RT_LO128(zc_u8x16, a), ZC_RT_LO128(zc_u8x16, b)),
                                   zc_rt_u8x16_cmpgt(ZC_RT_HI128(zc_u8x16, a), ZC_RT_HI128(zc_u8x16, b)));
}
#if defined(ZC_RT_SIMD256_NEON) && (defined(__aarch64__) || defined(_M_ARM64))
/* One fold of both halves: three pairwise adds and one move to a general register.
 * Two 16-lane movemasks cost four across-vector adds and four moves. */
static inline uint32_t zc_rt_u8x32_movemask(zc_u8x32 a) {
    static const uint8_t weights[16] = { 1u, 2u, 4u, 8u, 16u, 32u, 64u, 128u, 1u, 2u, 4u, 8u, 16u, 32u, 64u, 128u };
    uint8x16_t w = vld1q_u8(weights);
    uint8x16_t lo = vandq_u8(vreinterpretq_u8_s8(vshrq_n_s8(vreinterpretq_s8_u8(a.lo), 7)), w);
    uint8x16_t hi = vandq_u8(vreinterpretq_u8_s8(vshrq_n_s8(vreinterpretq_s8_u8(a.hi), 7)), w);
    uint8x16_t p = vpaddq_u8(lo, hi);
    p = vpaddq_u8(p, p);
    p = vpaddq_u8(p, p);
    return vgetq_lane_u32(vreinterpretq_u32_u8(p), 0);
}
#else
static inline uint32_t zc_rt_u8x32_movemask(zc_u8x32 a) {
    return zc_rt_u8x16_movemask(ZC_RT_LO128(zc_u8x16, a)) |
           (zc_rt_u8x16_movemask(ZC_RT_HI128(zc_u8x16, a)) << 16u);
}
#endif
static inline zc_u8x32 zc_rt_u8x32_select(zc_u8x32 mask, zc_u8x32 a, zc_u8x32 b) {
    return ZC_RT_PACK256(zc_u8x32,
                         zc_rt_u8x16_select(ZC_RT_LO128(zc_u8x16, mask), ZC_RT_LO128(zc_u8x16, a), ZC_RT_LO128(zc_u8x16, b)),
                         zc_rt_u8x16_select(ZC_RT_HI128(zc_u8x16, mask), ZC_RT_HI128(zc_u8x16, a), ZC_RT_HI128(zc_u8x16, b)));
}

static inline zc_i32x8 zc_rt_i32x8_min(zc_i32x8 a, zc_i32x8 b) {
    return ZC_RT_PACK256(zc_i32x8, zc_rt_i32x4_min(ZC_RT_LO128(zc_i32x4, a), ZC_RT_LO128(zc_i32x4, b)),
                                   zc_rt_i32x4_min(ZC_RT_HI128(zc_i32x4, a), ZC_RT_HI128(zc_i32x4, b)));
}
static inline zc_i32x8 zc_rt_i32x8_max(zc_i32x8 a, zc_i32x8 b) {
    return ZC_RT_PACK256(zc_i32x8, zc_rt_i32x4_max(ZC_RT_LO128(zc_i32x4, a), ZC_RT_LO128(zc_i32x4, b)),
                                   zc_rt_i32x4_max(ZC_RT_HI128(zc_i32x4, a), ZC_RT_HI128(zc_i32x4, b)));
}
static inline zc_i32x8 zc_rt_i32x8_abs(zc_i32x8 a) {
    return ZC_RT_PACK256(zc_i32x8, zc_rt_i32x4_abs(ZC_RT_LO128(zc_i32x4, a)),
                                   zc_rt_i32x4_abs(ZC_RT_HI128(zc_i32x4, a)));
}
static inline zc_u32x8 zc_rt_i32x8_cmpeq(zc_i32x8 a, zc_i32x8 b) {
    return ZC_RT_PACK256(zc_u32x8, zc_rt_i32x4_cmpeq(ZC_RT_LO128(zc_i32x4, a), ZC_RT_LO128(zc_i32x4, b)),
                                   zc_rt_i32x4_cmpeq(ZC_RT_HI128(zc_i32x4, a), ZC_RT_HI128(zc_i32x4, b)));
}
static inline zc_u32x8 zc_rt_i32x8_cmplt(zc_i32x8 a, zc_i32x8 b) {
    return ZC_RT_PACK256(zc_u32x8, zc_rt_i32x4_cmplt(ZC_RT_LO128(zc_i32x4, a), ZC_RT_LO128(zc_i32x4, b)),
                                   zc_rt_i32x4_cmplt(ZC_RT_HI128(zc_i32x4, a), ZC_RT_HI128(zc_i32x4, b)));
}
static inline zc_u32x8 zc_rt_i32x8_cmpgt(zc_i32x8 a, zc_i32x8 b) {
    return ZC_RT_PACK256(zc_u32x8, zc_rt_i32x4_cmpgt(ZC_RT_LO128(zc_i32x4, a), ZC_RT_LO128(zc_i32x4, b)),
                                   zc_rt_i32x4_cmpgt(ZC_RT_HI128(zc_i32x4, a), ZC_RT_HI128(zc_i32x4, b)));
}
static inline uint32_t zc_rt_i32x8_movemask(zc_i32x8 a) {
    return zc_rt_i32x4_movemask(ZC_RT_LO128(zc_i32x4, a)) |
           (zc_rt_i32x4_movemask(ZC_RT_HI128(zc_i32x4, a)) << 4u);
}
static inline zc_i32x8 zc_rt_i32x8_select(zc_u32x8 mask, zc_i32x8 a, zc_i32x8 b) {
    return ZC_RT_PACK256(zc_i32x8,
                         zc_rt_i32x4_select(ZC_RT_LO128(zc_u32x4, mask), ZC_RT_LO128(zc_i32x4, a), ZC_RT_LO128(zc_i32x4, b)),
                         zc_rt_i32x4_select(ZC_RT_HI128(zc_u32x4, mask), ZC_RT_HI128(zc_i32x4, a), ZC_RT_HI128(zc_i32x4, b)));
}

static inline zc_u32x8 zc_rt_u32x8_min(zc_u32x8 a, zc_u32x8 b) {
    return ZC_RT_PACK256(zc_u32x8, zc_rt_u32x4_min(ZC_RT_LO128(zc_u32x4, a), ZC_RT_LO128(zc_u32x4, b)),
                                   zc_rt_u32x4_min(ZC_RT_HI128(zc_u32x4, a), ZC_RT_HI128(zc_u32x4, b)));
}
static inline zc_u32x8 zc_rt_u32x8_max(zc_u32x8 a, zc_u32x8 b) {
    return ZC_RT_PACK256(zc_u32x8, zc_rt_u32x4_max(ZC_RT_LO128(zc_u32x4, a), ZC_RT_LO128(zc_u32x4, b)),
                                   zc_rt_u32x4_max(ZC_RT_HI128(zc_u32x4, a), ZC_RT_HI128(zc_u32x4, b)));
}
static inline zc_u32x8 zc_rt_u32x8_cmpeq(zc_u32x8 a, zc_u32x8 b) {
    return ZC_RT_PACK256(zc_u32x8, zc_rt_u32x4_cmpeq(ZC_RT_LO128(zc_u32x4, a), ZC_RT_LO128(zc_u32x4, b)),
                                   zc_rt_u32x4_cmpeq(ZC_RT_HI128(zc_u32x4, a), ZC_RT_HI128(zc_u32x4, b)));
}
static inline zc_u32x8 zc_rt_u32x8_cmplt(zc_u32x8 a, zc_u32x8 b) {
    return ZC_RT_PACK256(zc_u32x8, zc_rt_u32x4_cmplt(ZC_RT_LO128(zc_u32x4, a), ZC_RT_LO128(zc_u32x4, b)),
                                   zc_rt_u32x4_cmplt(ZC_RT_HI128(zc_u32x4, a), ZC_RT_HI128(zc_u32x4, b)));
}
static inline zc_u32x8 zc_rt_u32x8_cmpgt(zc_u32x8 a, zc_u32x8 b) {
    return ZC_RT_PACK256(zc_u32x8, zc_rt_u32x4_cmpgt(ZC_RT_LO128(zc_u32x4, a), ZC_RT_LO128(zc_u32x4, b)),
                                   zc_rt_u32x4_cmpgt(ZC_RT_HI128(zc_u32x4, a), ZC_RT_HI128(zc_u32x4, b)));
}
static inline uint32_t zc_rt_u32x8_movemask(zc_u32x8 a) {
    return zc_rt_u32x4_movemask(ZC_RT_LO128(zc_u32x4, a)) |
           (zc_rt_u32x4_movemask(ZC_RT_HI128(zc_u32x4, a)) << 4u);
}
static inline zc_u32x8 zc_rt_u32x8_select(zc_u32x8 mask, zc_u32x8 a, zc_u32x8 b) {
    return ZC_RT_PACK256(zc_u32x8,
                         zc_rt_u32x4_select(ZC_RT_LO128(zc_u32x4, mask), ZC_RT_LO128(zc_u32x4, a), ZC_RT_LO128(zc_u32x4, b)),
                         zc_rt_u32x4_select(ZC_RT_HI128(zc_u32x4, mask), ZC_RT_HI128(zc_u32x4, a), ZC_RT_HI128(zc_u32x4, b)));
}

static inline zc_f32x8 zc_rt_f32x8_min(zc_f32x8 a, zc_f32x8 b) {
    return ZC_RT_PACK256(zc_f32x8, zc_rt_f32x4_min(ZC_RT_LO128(zc_f32x4, a), ZC_RT_LO128(zc_f32x4, b)),
                                   zc_rt_f32x4_min(ZC_RT_HI128(zc_f32x4, a), ZC_RT_HI128(zc_f32x4, b)));
}
static inline zc_f32x8 zc_rt_f32x8_max(zc_f32x8 a, zc_f32x8 b) {
    return ZC_RT_PACK256(zc_f32x8, zc_rt_f32x4_max(ZC_RT_LO128(zc_f32x4, a), ZC_RT_LO128(zc_f32x4, b)),
                                   zc_rt_f32x4_max(ZC_RT_HI128(zc_f32x4, a), ZC_RT_HI128(zc_f32x4, b)));
}
static inline zc_f32x8 zc_rt_f32x8_abs(zc_f32x8 a) {
    return ZC_RT_PACK256(zc_f32x8, zc_rt_f32x4_abs(ZC_RT_LO128(zc_f32x4, a)),
                                   zc_rt_f32x4_abs(ZC_RT_HI128(zc_f32x4, a)));
}
static inline zc_f32x8 zc_rt_f32x8_sqrt(zc_f32x8 a) {
    return ZC_RT_PACK256(zc_f32x8, zc_rt_f32x4_sqrt(ZC_RT_LO128(zc_f32x4, a)),
                                   zc_rt_f32x4_sqrt(ZC_RT_HI128(zc_f32x4, a)));
}
static inline zc_u32x8 zc_rt_f32x8_cmpeq(zc_f32x8 a, zc_f32x8 b) {
    return ZC_RT_PACK256(zc_u32x8, zc_rt_f32x4_cmpeq(ZC_RT_LO128(zc_f32x4, a), ZC_RT_LO128(zc_f32x4, b)),
                                   zc_rt_f32x4_cmpeq(ZC_RT_HI128(zc_f32x4, a), ZC_RT_HI128(zc_f32x4, b)));
}
static inline zc_u32x8 zc_rt_f32x8_cmplt(zc_f32x8 a, zc_f32x8 b) {
    return ZC_RT_PACK256(zc_u32x8, zc_rt_f32x4_cmplt(ZC_RT_LO128(zc_f32x4, a), ZC_RT_LO128(zc_f32x4, b)),
                                   zc_rt_f32x4_cmplt(ZC_RT_HI128(zc_f32x4, a), ZC_RT_HI128(zc_f32x4, b)));
}
static inline zc_u32x8 zc_rt_f32x8_cmpgt(zc_f32x8 a, zc_f32x8 b) {
    return ZC_RT_PACK256(zc_u32x8, zc_rt_f32x4_cmpgt(ZC_RT_LO128(zc_f32x4, a), ZC_RT_LO128(zc_f32x4, b)),
                                   zc_rt_f32x4_cmpgt(ZC_RT_HI128(zc_f32x4, a), ZC_RT_HI128(zc_f32x4, b)));
}
static inline uint32_t zc_rt_f32x8_movemask(zc_f32x8 a) {
    return zc_rt_f32x4_movemask(ZC_RT_LO128(zc_f32x4, a)) |
           (zc_rt_f32x4_movemask(ZC_RT_HI128(zc_f32x4, a)) << 4u);
}
static inline zc_f32x8 zc_rt_f32x8_select(zc_u32x8 mask, zc_f32x8 a, zc_f32x8 b) {
    return ZC_RT_PACK256(zc_f32x8,
                         zc_rt_f32x4_select(ZC_RT_LO128(zc_u32x4, mask), ZC_RT_LO128(zc_f32x4, a), ZC_RT_LO128(zc_f32x4, b)),
                         zc_rt_f32x4_select(ZC_RT_HI128(zc_u32x4, mask), ZC_RT_HI128(zc_f32x4, a), ZC_RT_HI128(zc_f32x4, b)));
}

#undef ZC_RT_LO128
#undef ZC_RT_HI128
#undef ZC_RT_PACK256

/* i16x16 (Dual-128) */
static inline zc_i16x16 zc_rt_i16x16_splat(int16_t x) { zc_i16x16 r; r.lo = zc_rt_i16x8_splat(x); r.hi = r.lo; return r; }
static inline zc_i16x16 zc_rt_i16x16_add(zc_i16x16 a, zc_i16x16 b) { zc_i16x16 r; r.lo = zc_rt_i16x8_add(a.lo, b.lo); r.hi = zc_rt_i16x8_add(a.hi, b.hi); return r; }
static inline zc_i16x16 zc_rt_i16x16_sub(zc_i16x16 a, zc_i16x16 b) { zc_i16x16 r; r.lo = zc_rt_i16x8_sub(a.lo, b.lo); r.hi = zc_rt_i16x8_sub(a.hi, b.hi); return r; }
static inline zc_i16x16 zc_rt_i16x16_mul(zc_i16x16 a, zc_i16x16 b) { zc_i16x16 r; r.lo = zc_rt_i16x8_mul(a.lo, b.lo); r.hi = zc_rt_i16x8_mul(a.hi, b.hi); return r; }
static inline zc_i16x16 zc_rt_i16x16_and(zc_i16x16 a, zc_i16x16 b) { zc_i16x16 r; r.lo = zc_rt_i16x8_and(a.lo, b.lo); r.hi = zc_rt_i16x8_and(a.hi, b.hi); return r; }
static inline zc_i16x16 zc_rt_i16x16_or(zc_i16x16 a, zc_i16x16 b)  { zc_i16x16 r; r.lo = zc_rt_i16x8_or(a.lo, b.lo);  r.hi = zc_rt_i16x8_or(a.hi, b.hi);  return r; }
static inline zc_i16x16 zc_rt_i16x16_xor(zc_i16x16 a, zc_i16x16 b) { zc_i16x16 r; r.lo = zc_rt_i16x8_xor(a.lo, b.lo); r.hi = zc_rt_i16x8_xor(a.hi, b.hi); return r; }
static inline int16_t   zc_rt_i16x16_hsum(zc_i16x16 a) { return zc_rt_i16x8_hsum(zc_rt_i16x8_add(a.lo, a.hi)); }
static inline zc_i16x16 zc_rt_i16x16_min(zc_i16x16 a, zc_i16x16 b) { zc_i16x16 r; r.lo = zc_rt_i16x8_min(a.lo, b.lo); r.hi = zc_rt_i16x8_min(a.hi, b.hi); return r; }
static inline zc_i16x16 zc_rt_i16x16_max(zc_i16x16 a, zc_i16x16 b) { zc_i16x16 r; r.lo = zc_rt_i16x8_max(a.lo, b.lo); r.hi = zc_rt_i16x8_max(a.hi, b.hi); return r; }
static inline zc_i16x16 zc_rt_i16x16_abs(zc_i16x16 a) { zc_i16x16 r; r.lo = zc_rt_i16x8_abs(a.lo); r.hi = zc_rt_i16x8_abs(a.hi); return r; }
static inline zc_i16x16 zc_rt_i16x16_cmpeq(zc_i16x16 a, zc_i16x16 b) { zc_i16x16 r; r.lo = zc_rt_i16x8_cmpeq(a.lo, b.lo); r.hi = zc_rt_i16x8_cmpeq(a.hi, b.hi); return r; }
static inline zc_i16x16 zc_rt_i16x16_cmplt(zc_i16x16 a, zc_i16x16 b) { zc_i16x16 r; r.lo = zc_rt_i16x8_cmplt(a.lo, b.lo); r.hi = zc_rt_i16x8_cmplt(a.hi, b.hi); return r; }
static inline zc_i16x16 zc_rt_i16x16_cmpgt(zc_i16x16 a, zc_i16x16 b) { zc_i16x16 r; r.lo = zc_rt_i16x8_cmpgt(a.lo, b.lo); r.hi = zc_rt_i16x8_cmpgt(a.hi, b.hi); return r; }
static inline uint32_t  zc_rt_i16x16_movemask(zc_i16x16 a) { return zc_rt_i16x8_movemask(a.lo) | (zc_rt_i16x8_movemask(a.hi) << 8u); }
static inline zc_i16x16 zc_rt_i16x16_select(zc_i16x16 mask, zc_i16x16 a, zc_i16x16 b) { zc_i16x16 r; r.lo = zc_rt_i16x8_select(mask.lo, a.lo, b.lo); r.hi = zc_rt_i16x8_select(mask.hi, a.hi, b.hi); return r; }

/* i64x4 (Dual-128) */
static inline zc_i64x4 zc_rt_i64x4_splat(int64_t x) { zc_i64x4 r; r.lo = zc_rt_i64x2_splat(x); r.hi = r.lo; return r; }
static inline zc_i64x4 zc_rt_i64x4_add(zc_i64x4 a, zc_i64x4 b) { zc_i64x4 r; r.lo = zc_rt_i64x2_add(a.lo, b.lo); r.hi = zc_rt_i64x2_add(a.hi, b.hi); return r; }
static inline zc_i64x4 zc_rt_i64x4_sub(zc_i64x4 a, zc_i64x4 b) { zc_i64x4 r; r.lo = zc_rt_i64x2_sub(a.lo, b.lo); r.hi = zc_rt_i64x2_sub(a.hi, b.hi); return r; }
static inline zc_i64x4 zc_rt_i64x4_mul(zc_i64x4 a, zc_i64x4 b) { zc_i64x4 r; r.lo = zc_rt_i64x2_mul(a.lo, b.lo); r.hi = zc_rt_i64x2_mul(a.hi, b.hi); return r; }
static inline zc_i64x4 zc_rt_i64x4_and(zc_i64x4 a, zc_i64x4 b) { zc_i64x4 r; r.lo = zc_rt_i64x2_and(a.lo, b.lo); r.hi = zc_rt_i64x2_and(a.hi, b.hi); return r; }
static inline zc_i64x4 zc_rt_i64x4_or(zc_i64x4 a, zc_i64x4 b)  { zc_i64x4 r; r.lo = zc_rt_i64x2_or(a.lo, b.lo);  r.hi = zc_rt_i64x2_or(a.hi, b.hi);  return r; }
static inline zc_i64x4 zc_rt_i64x4_xor(zc_i64x4 a, zc_i64x4 b) { zc_i64x4 r; r.lo = zc_rt_i64x2_xor(a.lo, b.lo); r.hi = zc_rt_i64x2_xor(a.hi, b.hi); return r; }
static inline int64_t  zc_rt_i64x4_hsum(zc_i64x4 a) { return zc_rt_i64x2_hsum(zc_rt_i64x2_add(a.lo, a.hi)); }
static inline zc_i64x4 zc_rt_i64x4_min(zc_i64x4 a, zc_i64x4 b) { zc_i64x4 r; r.lo = zc_rt_i64x2_min(a.lo, b.lo); r.hi = zc_rt_i64x2_min(a.hi, b.hi); return r; }
static inline zc_i64x4 zc_rt_i64x4_max(zc_i64x4 a, zc_i64x4 b) { zc_i64x4 r; r.lo = zc_rt_i64x2_max(a.lo, b.lo); r.hi = zc_rt_i64x2_max(a.hi, b.hi); return r; }
static inline zc_i64x4 zc_rt_i64x4_abs(zc_i64x4 a) { zc_i64x4 r; r.lo = zc_rt_i64x2_abs(a.lo); r.hi = zc_rt_i64x2_abs(a.hi); return r; }
static inline zc_u64x4 zc_rt_i64x4_cmpeq(zc_i64x4 a, zc_i64x4 b) { zc_u64x4 r; r.lo = zc_rt_i64x2_cmpeq(a.lo, b.lo); r.hi = zc_rt_i64x2_cmpeq(a.hi, b.hi); return r; }
static inline zc_u64x4 zc_rt_i64x4_cmplt(zc_i64x4 a, zc_i64x4 b) { zc_u64x4 r; r.lo = zc_rt_i64x2_cmplt(a.lo, b.lo); r.hi = zc_rt_i64x2_cmplt(a.hi, b.hi); return r; }
static inline zc_u64x4 zc_rt_i64x4_cmpgt(zc_i64x4 a, zc_i64x4 b) { zc_u64x4 r; r.lo = zc_rt_i64x2_cmpgt(a.lo, b.lo); r.hi = zc_rt_i64x2_cmpgt(a.hi, b.hi); return r; }
static inline uint32_t zc_rt_i64x4_movemask(zc_i64x4 a) { return zc_rt_i64x2_movemask(a.lo) | (zc_rt_i64x2_movemask(a.hi) << 2u); }
static inline zc_i64x4 zc_rt_i64x4_select(zc_u64x4 mask, zc_i64x4 a, zc_i64x4 b) { zc_i64x4 r; r.lo = zc_rt_i64x2_select(mask.lo, a.lo, b.lo); r.hi = zc_rt_i64x2_select(mask.hi, a.hi, b.hi); return r; }

/* u64x4 (Dual-128) */
static inline zc_u64x4 zc_rt_u64x4_splat(uint64_t x) { zc_u64x4 r; r.lo = zc_rt_u64x2_splat(x); r.hi = r.lo; return r; }
static inline zc_u64x4 zc_rt_u64x4_add(zc_u64x4 a, zc_u64x4 b) { zc_u64x4 r; r.lo = zc_rt_u64x2_add(a.lo, b.lo); r.hi = zc_rt_u64x2_add(a.hi, b.hi); return r; }
static inline zc_u64x4 zc_rt_u64x4_sub(zc_u64x4 a, zc_u64x4 b) { zc_u64x4 r; r.lo = zc_rt_u64x2_sub(a.lo, b.lo); r.hi = zc_rt_u64x2_sub(a.hi, b.hi); return r; }
static inline zc_u64x4 zc_rt_u64x4_mul(zc_u64x4 a, zc_u64x4 b) { zc_u64x4 r; r.lo = zc_rt_u64x2_mul(a.lo, b.lo); r.hi = zc_rt_u64x2_mul(a.hi, b.hi); return r; }
static inline zc_u64x4 zc_rt_u64x4_and(zc_u64x4 a, zc_u64x4 b) { zc_u64x4 r; r.lo = zc_rt_u64x2_and(a.lo, b.lo); r.hi = zc_rt_u64x2_and(a.hi, b.hi); return r; }
static inline zc_u64x4 zc_rt_u64x4_or(zc_u64x4 a, zc_u64x4 b)  { zc_u64x4 r; r.lo = zc_rt_u64x2_or(a.lo, b.lo);  r.hi = zc_rt_u64x2_or(a.hi, b.hi);  return r; }
static inline zc_u64x4 zc_rt_u64x4_xor(zc_u64x4 a, zc_u64x4 b) { zc_u64x4 r; r.lo = zc_rt_u64x2_xor(a.lo, b.lo); r.hi = zc_rt_u64x2_xor(a.hi, b.hi); return r; }
static inline uint64_t zc_rt_u64x4_hsum(zc_u64x4 a) { return zc_rt_u64x2_hsum(zc_rt_u64x2_add(a.lo, a.hi)); }
static inline zc_u64x4 zc_rt_u64x4_min(zc_u64x4 a, zc_u64x4 b) { zc_u64x4 r; r.lo = zc_rt_u64x2_min(a.lo, b.lo); r.hi = zc_rt_u64x2_min(a.hi, b.hi); return r; }
static inline zc_u64x4 zc_rt_u64x4_max(zc_u64x4 a, zc_u64x4 b) { zc_u64x4 r; r.lo = zc_rt_u64x2_max(a.lo, b.lo); r.hi = zc_rt_u64x2_max(a.hi, b.hi); return r; }
static inline zc_u64x4 zc_rt_u64x4_cmpeq(zc_u64x4 a, zc_u64x4 b) { zc_u64x4 r; r.lo = zc_rt_u64x2_cmpeq(a.lo, b.lo); r.hi = zc_rt_u64x2_cmpeq(a.hi, b.hi); return r; }
static inline zc_u64x4 zc_rt_u64x4_cmplt(zc_u64x4 a, zc_u64x4 b) { zc_u64x4 r; r.lo = zc_rt_u64x2_cmplt(a.lo, b.lo); r.hi = zc_rt_u64x2_cmplt(a.hi, b.hi); return r; }
static inline zc_u64x4 zc_rt_u64x4_cmpgt(zc_u64x4 a, zc_u64x4 b) { zc_u64x4 r; r.lo = zc_rt_u64x2_cmpgt(a.lo, b.lo); r.hi = zc_rt_u64x2_cmpgt(a.hi, b.hi); return r; }
static inline uint32_t zc_rt_u64x4_movemask(zc_u64x4 a) { return zc_rt_u64x2_movemask(a.lo) | (zc_rt_u64x2_movemask(a.hi) << 2u); }
static inline zc_u64x4 zc_rt_u64x4_select(zc_u64x4 mask, zc_u64x4 a, zc_u64x4 b) { zc_u64x4 r; r.lo = zc_rt_u64x2_select(mask.lo, a.lo, b.lo); r.hi = zc_rt_u64x2_select(mask.hi, a.hi, b.hi); return r; }

/* f64x4 (Dual-128) */
static inline zc_f64x4 zc_rt_f64x4_splat(double x) { zc_f64x4 r; r.lo = zc_rt_f64x2_splat(x); r.hi = r.lo; return r; }
static inline zc_f64x4 zc_rt_f64x4_add(zc_f64x4 a, zc_f64x4 b) { zc_f64x4 r; r.lo = zc_rt_f64x2_add(a.lo, b.lo); r.hi = zc_rt_f64x2_add(a.hi, b.hi); return r; }
static inline zc_f64x4 zc_rt_f64x4_sub(zc_f64x4 a, zc_f64x4 b) { zc_f64x4 r; r.lo = zc_rt_f64x2_sub(a.lo, b.lo); r.hi = zc_rt_f64x2_sub(a.hi, b.hi); return r; }
static inline zc_f64x4 zc_rt_f64x4_mul(zc_f64x4 a, zc_f64x4 b) { zc_f64x4 r; r.lo = zc_rt_f64x2_mul(a.lo, b.lo); r.hi = zc_rt_f64x2_mul(a.hi, b.hi); return r; }
static inline zc_f64x4 zc_rt_f64x4_fma(zc_f64x4 a, zc_f64x4 b, zc_f64x4 c) { zc_f64x4 r; r.lo = zc_rt_f64x2_fma(a.lo, b.lo, c.lo); r.hi = zc_rt_f64x2_fma(a.hi, b.hi, c.hi); return r; }
static inline double   zc_rt_f64x4_hsum(zc_f64x4 a) { return zc_rt_f64x2_hsum(zc_rt_f64x2_add(a.lo, a.hi)); }
static inline zc_f64x4 zc_rt_f64x4_min(zc_f64x4 a, zc_f64x4 b) { zc_f64x4 r; r.lo = zc_rt_f64x2_min(a.lo, b.lo); r.hi = zc_rt_f64x2_min(a.hi, b.hi); return r; }
static inline zc_f64x4 zc_rt_f64x4_max(zc_f64x4 a, zc_f64x4 b) { zc_f64x4 r; r.lo = zc_rt_f64x2_max(a.lo, b.lo); r.hi = zc_rt_f64x2_max(a.hi, b.hi); return r; }
static inline zc_f64x4 zc_rt_f64x4_abs(zc_f64x4 a) { zc_f64x4 r; r.lo = zc_rt_f64x2_abs(a.lo); r.hi = zc_rt_f64x2_abs(a.hi); return r; }
static inline zc_f64x4 zc_rt_f64x4_sqrt(zc_f64x4 a) { zc_f64x4 r; r.lo = zc_rt_f64x2_sqrt(a.lo); r.hi = zc_rt_f64x2_sqrt(a.hi); return r; }
static inline zc_u64x4 zc_rt_f64x4_cmpeq(zc_f64x4 a, zc_f64x4 b) { zc_u64x4 r; r.lo = zc_rt_f64x2_cmpeq(a.lo, b.lo); r.hi = zc_rt_f64x2_cmpeq(a.hi, b.hi); return r; }
static inline zc_u64x4 zc_rt_f64x4_cmplt(zc_f64x4 a, zc_f64x4 b) { zc_u64x4 r; r.lo = zc_rt_f64x2_cmplt(a.lo, b.lo); r.hi = zc_rt_f64x2_cmplt(a.hi, b.hi); return r; }
static inline zc_u64x4 zc_rt_f64x4_cmpgt(zc_f64x4 a, zc_f64x4 b) { zc_u64x4 r; r.lo = zc_rt_f64x2_cmpgt(a.lo, b.lo); r.hi = zc_rt_f64x2_cmpgt(a.hi, b.hi); return r; }
static inline uint32_t zc_rt_f64x4_movemask(zc_f64x4 a) { return zc_rt_f64x2_movemask(a.lo) | (zc_rt_f64x2_movemask(a.hi) << 2u); }
static inline zc_f64x4 zc_rt_f64x4_select(zc_u64x4 mask, zc_f64x4 a, zc_f64x4 b) { zc_f64x4 r; r.lo = zc_rt_f64x2_select(mask.lo, a.lo, b.lo); r.hi = zc_rt_f64x2_select(mask.hi, a.hi, b.hi); return r; }

#else /* 100% Portable ISO C11 256-Bit Scalar Fallback */

typedef struct { _Alignas(32) double   lanes[4];  } zc_f64x4;
typedef struct { _Alignas(32) int64_t  lanes[4];  } zc_i64x4;
typedef struct { _Alignas(32) uint64_t lanes[4];  } zc_u64x4;
typedef struct { _Alignas(32) int16_t  lanes[16]; } zc_i16x16;

/* Expanded u8x32 / i32x8 / u32x8 / f32x8 predicates & math (Scalar) */
static inline zc_u8x32 zc_rt_u8x32_min(zc_u8x32 a, zc_u8x32 b) { zc_u8x32 r; for (unsigned k = 0u; k < 32u; ++k) r.lanes[k] = (a.lanes[k] < b.lanes[k]) ? a.lanes[k] : b.lanes[k]; return r; }
static inline zc_u8x32 zc_rt_u8x32_max(zc_u8x32 a, zc_u8x32 b) { zc_u8x32 r; for (unsigned k = 0u; k < 32u; ++k) r.lanes[k] = (a.lanes[k] > b.lanes[k]) ? a.lanes[k] : b.lanes[k]; return r; }
static inline zc_u8x32 zc_rt_u8x32_cmpeq(zc_u8x32 a, zc_u8x32 b) { zc_u8x32 r; for (unsigned k = 0u; k < 32u; ++k) r.lanes[k] = (a.lanes[k] == b.lanes[k]) ? 0xFFu : 0u; return r; }
static inline zc_u8x32 zc_rt_u8x32_cmplt(zc_u8x32 a, zc_u8x32 b) { zc_u8x32 r; for (unsigned k = 0u; k < 32u; ++k) r.lanes[k] = (a.lanes[k] < b.lanes[k]) ? 0xFFu : 0u; return r; }
static inline zc_u8x32 zc_rt_u8x32_cmpgt(zc_u8x32 a, zc_u8x32 b) { zc_u8x32 r; for (unsigned k = 0u; k < 32u; ++k) r.lanes[k] = (a.lanes[k] > b.lanes[k]) ? 0xFFu : 0u; return r; }
static inline uint32_t zc_rt_u8x32_movemask(zc_u8x32 a) {
    uint32_t m = 0u;
    for (unsigned k = 0u; k < 32u; ++k) m |= ((uint32_t)(a.lanes[k] >> 7u)) << k;
    return m;
}
static inline zc_u8x32 zc_rt_u8x32_select(zc_u8x32 mask, zc_u8x32 a, zc_u8x32 b) {
    zc_u8x32 r;
    for (unsigned k = 0u; k < 32u; ++k) r.lanes[k] = ((mask.lanes[k] >> 7u) != 0u) ? a.lanes[k] : b.lanes[k];
    return r;
}

static inline zc_i32x8 zc_rt_i32x8_min(zc_i32x8 a, zc_i32x8 b) { zc_i32x8 r; for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = (a.lanes[k] < b.lanes[k]) ? a.lanes[k] : b.lanes[k]; return r; }
static inline zc_i32x8 zc_rt_i32x8_max(zc_i32x8 a, zc_i32x8 b) { zc_i32x8 r; for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = (a.lanes[k] > b.lanes[k]) ? a.lanes[k] : b.lanes[k]; return r; }
static inline zc_i32x8 zc_rt_i32x8_abs(zc_i32x8 a) {
    zc_i32x8 r;
    for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = (a.lanes[k] < 0) ? (int32_t)(0u - (uint32_t)a.lanes[k]) : a.lanes[k];
    return r;
}
static inline zc_u32x8 zc_rt_i32x8_cmpeq(zc_i32x8 a, zc_i32x8 b) { zc_u32x8 r; for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = (a.lanes[k] == b.lanes[k]) ? UINT32_MAX : 0u; return r; }
static inline zc_u32x8 zc_rt_i32x8_cmplt(zc_i32x8 a, zc_i32x8 b) { zc_u32x8 r; for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = (a.lanes[k] < b.lanes[k]) ? UINT32_MAX : 0u; return r; }
static inline zc_u32x8 zc_rt_i32x8_cmpgt(zc_i32x8 a, zc_i32x8 b) { zc_u32x8 r; for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = (a.lanes[k] > b.lanes[k]) ? UINT32_MAX : 0u; return r; }
static inline uint32_t zc_rt_i32x8_movemask(zc_i32x8 a) {
    uint32_t m = 0u;
    for (unsigned k = 0u; k < 8u; ++k) m |= (((uint32_t)a.lanes[k]) >> 31u) << k;
    return m;
}
static inline zc_i32x8 zc_rt_i32x8_select(zc_u32x8 mask, zc_i32x8 a, zc_i32x8 b) {
    zc_i32x8 r;
    for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = ((mask.lanes[k] >> 31u) != 0u) ? a.lanes[k] : b.lanes[k];
    return r;
}

static inline zc_u32x8 zc_rt_u32x8_min(zc_u32x8 a, zc_u32x8 b) { zc_u32x8 r; for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = (a.lanes[k] < b.lanes[k]) ? a.lanes[k] : b.lanes[k]; return r; }
static inline zc_u32x8 zc_rt_u32x8_max(zc_u32x8 a, zc_u32x8 b) { zc_u32x8 r; for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = (a.lanes[k] > b.lanes[k]) ? a.lanes[k] : b.lanes[k]; return r; }
static inline zc_u32x8 zc_rt_u32x8_cmpeq(zc_u32x8 a, zc_u32x8 b) { zc_u32x8 r; for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = (a.lanes[k] == b.lanes[k]) ? UINT32_MAX : 0u; return r; }
static inline zc_u32x8 zc_rt_u32x8_cmplt(zc_u32x8 a, zc_u32x8 b) { zc_u32x8 r; for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = (a.lanes[k] < b.lanes[k]) ? UINT32_MAX : 0u; return r; }
static inline zc_u32x8 zc_rt_u32x8_cmpgt(zc_u32x8 a, zc_u32x8 b) { zc_u32x8 r; for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = (a.lanes[k] > b.lanes[k]) ? UINT32_MAX : 0u; return r; }
static inline uint32_t zc_rt_u32x8_movemask(zc_u32x8 a) {
    uint32_t m = 0u;
    for (unsigned k = 0u; k < 8u; ++k) m |= (a.lanes[k] >> 31u) << k;
    return m;
}
static inline zc_u32x8 zc_rt_u32x8_select(zc_u32x8 mask, zc_u32x8 a, zc_u32x8 b) {
    zc_u32x8 r;
    for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = ((mask.lanes[k] >> 31u) != 0u) ? a.lanes[k] : b.lanes[k];
    return r;
}

static inline zc_f32x8 zc_rt_f32x8_min(zc_f32x8 a, zc_f32x8 b) { zc_f32x8 r; for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = (a.lanes[k] < b.lanes[k]) ? a.lanes[k] : b.lanes[k]; return r; }
static inline zc_f32x8 zc_rt_f32x8_max(zc_f32x8 a, zc_f32x8 b) { zc_f32x8 r; for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = (a.lanes[k] > b.lanes[k]) ? a.lanes[k] : b.lanes[k]; return r; }
static inline zc_f32x8 zc_rt_f32x8_abs(zc_f32x8 a) { zc_f32x8 r; for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = fabsf(a.lanes[k]); return r; }
static inline zc_f32x8 zc_rt_f32x8_sqrt(zc_f32x8 a) { zc_f32x8 r; for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = sqrtf(a.lanes[k]); return r; }
static inline zc_u32x8 zc_rt_f32x8_cmpeq(zc_f32x8 a, zc_f32x8 b) { zc_u32x8 r; for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = (a.lanes[k] == b.lanes[k]) ? UINT32_MAX : 0u; return r; }
static inline zc_u32x8 zc_rt_f32x8_cmplt(zc_f32x8 a, zc_f32x8 b) { zc_u32x8 r; for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = (a.lanes[k] < b.lanes[k]) ? UINT32_MAX : 0u; return r; }
static inline zc_u32x8 zc_rt_f32x8_cmpgt(zc_f32x8 a, zc_f32x8 b) { zc_u32x8 r; for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = (a.lanes[k] > b.lanes[k]) ? UINT32_MAX : 0u; return r; }
static inline uint32_t zc_rt_f32x8_movemask(zc_f32x8 a) {
    uint32_t m = 0u;
    for (unsigned k = 0u; k < 8u; ++k) {
        uint32_t u = 0u;
        memcpy(&u, &a.lanes[k], 4u);
        m |= (u >> 31u) << k;
    }
    return m;
}
static inline zc_f32x8 zc_rt_f32x8_select(zc_u32x8 mask, zc_f32x8 a, zc_f32x8 b) {
    zc_f32x8 r;
    for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = ((mask.lanes[k] >> 31u) != 0u) ? a.lanes[k] : b.lanes[k];
    return r;
}

/* i16x16 (Scalar) */
static inline zc_i16x16 zc_rt_i16x16_splat(int16_t x) { zc_i16x16 r; for (unsigned k = 0u; k < 16u; ++k) r.lanes[k] = x; return r; }
static inline zc_i16x16 zc_rt_i16x16_add(zc_i16x16 a, zc_i16x16 b) { zc_i16x16 r; for (unsigned k = 0u; k < 16u; ++k) r.lanes[k] = (int16_t)((uint16_t)a.lanes[k] + (uint16_t)b.lanes[k]); return r; }
static inline zc_i16x16 zc_rt_i16x16_sub(zc_i16x16 a, zc_i16x16 b) { zc_i16x16 r; for (unsigned k = 0u; k < 16u; ++k) r.lanes[k] = (int16_t)((uint16_t)a.lanes[k] - (uint16_t)b.lanes[k]); return r; }
static inline zc_i16x16 zc_rt_i16x16_mul(zc_i16x16 a, zc_i16x16 b) { zc_i16x16 r; for (unsigned k = 0u; k < 16u; ++k) r.lanes[k] = (int16_t)(uint16_t)((uint32_t)(uint16_t)a.lanes[k] * (uint32_t)(uint16_t)b.lanes[k]); return r; }
static inline zc_i16x16 zc_rt_i16x16_and(zc_i16x16 a, zc_i16x16 b) { zc_i16x16 r; for (unsigned k = 0u; k < 16u; ++k) r.lanes[k] = (int16_t)((uint16_t)a.lanes[k] & (uint16_t)b.lanes[k]); return r; }
static inline zc_i16x16 zc_rt_i16x16_or(zc_i16x16 a, zc_i16x16 b)  { zc_i16x16 r; for (unsigned k = 0u; k < 16u; ++k) r.lanes[k] = (int16_t)((uint16_t)a.lanes[k] | (uint16_t)b.lanes[k]); return r; }
static inline zc_i16x16 zc_rt_i16x16_xor(zc_i16x16 a, zc_i16x16 b) { zc_i16x16 r; for (unsigned k = 0u; k < 16u; ++k) r.lanes[k] = (int16_t)((uint16_t)a.lanes[k] ^ (uint16_t)b.lanes[k]); return r; }
static inline int16_t   zc_rt_i16x16_hsum(zc_i16x16 a) { uint16_t s = 0u; for (unsigned k = 0u; k < 16u; ++k) s = (uint16_t)(s + (uint16_t)a.lanes[k]); return (int16_t)s; }
static inline zc_i16x16 zc_rt_i16x16_min(zc_i16x16 a, zc_i16x16 b) { zc_i16x16 r; for (unsigned k = 0u; k < 16u; ++k) r.lanes[k] = (a.lanes[k] < b.lanes[k]) ? a.lanes[k] : b.lanes[k]; return r; }
static inline zc_i16x16 zc_rt_i16x16_max(zc_i16x16 a, zc_i16x16 b) { zc_i16x16 r; for (unsigned k = 0u; k < 16u; ++k) r.lanes[k] = (a.lanes[k] > b.lanes[k]) ? a.lanes[k] : b.lanes[k]; return r; }
static inline zc_i16x16 zc_rt_i16x16_abs(zc_i16x16 a) {
    zc_i16x16 r;
    for (unsigned k = 0u; k < 16u; ++k) r.lanes[k] = (a.lanes[k] < 0) ? (int16_t)(uint16_t)(0u - (uint16_t)a.lanes[k]) : a.lanes[k];
    return r;
}
static inline zc_i16x16 zc_rt_i16x16_cmpeq(zc_i16x16 a, zc_i16x16 b) { zc_i16x16 r; for (unsigned k = 0u; k < 16u; ++k) r.lanes[k] = (a.lanes[k] == b.lanes[k]) ? (int16_t)-1 : (int16_t)0; return r; }
static inline zc_i16x16 zc_rt_i16x16_cmplt(zc_i16x16 a, zc_i16x16 b) { zc_i16x16 r; for (unsigned k = 0u; k < 16u; ++k) r.lanes[k] = (a.lanes[k] < b.lanes[k]) ? (int16_t)-1 : (int16_t)0; return r; }
static inline zc_i16x16 zc_rt_i16x16_cmpgt(zc_i16x16 a, zc_i16x16 b) { zc_i16x16 r; for (unsigned k = 0u; k < 16u; ++k) r.lanes[k] = (a.lanes[k] > b.lanes[k]) ? (int16_t)-1 : (int16_t)0; return r; }
static inline uint32_t  zc_rt_i16x16_movemask(zc_i16x16 a) {
    uint32_t m = 0u;
    for (unsigned k = 0u; k < 16u; ++k) m |= ((uint32_t)((uint16_t)a.lanes[k] >> 15u)) << k;
    return m;
}
static inline zc_i16x16 zc_rt_i16x16_select(zc_i16x16 mask, zc_i16x16 a, zc_i16x16 b) {
    zc_i16x16 r;
    for (unsigned k = 0u; k < 16u; ++k) r.lanes[k] = (((uint16_t)mask.lanes[k] >> 15u) != 0u) ? a.lanes[k] : b.lanes[k];
    return r;
}

/* i64x4 / u64x4 / f64x4 (Scalar) */
static inline zc_i64x4 zc_rt_i64x4_splat(int64_t x) { zc_i64x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = x; return r; }
static inline zc_i64x4 zc_rt_i64x4_add(zc_i64x4 a, zc_i64x4 b) { zc_i64x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (int64_t)((uint64_t)a.lanes[k] + (uint64_t)b.lanes[k]); return r; }
static inline zc_i64x4 zc_rt_i64x4_sub(zc_i64x4 a, zc_i64x4 b) { zc_i64x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (int64_t)((uint64_t)a.lanes[k] - (uint64_t)b.lanes[k]); return r; }
static inline zc_i64x4 zc_rt_i64x4_mul(zc_i64x4 a, zc_i64x4 b) { zc_i64x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (int64_t)((uint64_t)a.lanes[k] * (uint64_t)b.lanes[k]); return r; }
static inline zc_i64x4 zc_rt_i64x4_and(zc_i64x4 a, zc_i64x4 b) { zc_i64x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (int64_t)((uint64_t)a.lanes[k] & (uint64_t)b.lanes[k]); return r; }
static inline zc_i64x4 zc_rt_i64x4_or(zc_i64x4 a, zc_i64x4 b)  { zc_i64x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (int64_t)((uint64_t)a.lanes[k] | (uint64_t)b.lanes[k]); return r; }
static inline zc_i64x4 zc_rt_i64x4_xor(zc_i64x4 a, zc_i64x4 b) { zc_i64x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (int64_t)((uint64_t)a.lanes[k] ^ (uint64_t)b.lanes[k]); return r; }
static inline int64_t  zc_rt_i64x4_hsum(zc_i64x4 a) { uint64_t s = 0u; for (unsigned k = 0u; k < 4u; ++k) s += (uint64_t)a.lanes[k]; return (int64_t)s; }
static inline zc_i64x4 zc_rt_i64x4_min(zc_i64x4 a, zc_i64x4 b) { zc_i64x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (a.lanes[k] < b.lanes[k]) ? a.lanes[k] : b.lanes[k]; return r; }
static inline zc_i64x4 zc_rt_i64x4_max(zc_i64x4 a, zc_i64x4 b) { zc_i64x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (a.lanes[k] > b.lanes[k]) ? a.lanes[k] : b.lanes[k]; return r; }
static inline zc_i64x4 zc_rt_i64x4_abs(zc_i64x4 a) {
    zc_i64x4 r;
    for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (a.lanes[k] < 0) ? (int64_t)(UINT64_C(0) - (uint64_t)a.lanes[k]) : a.lanes[k];
    return r;
}
static inline zc_u64x4 zc_rt_i64x4_cmpeq(zc_i64x4 a, zc_i64x4 b) { zc_u64x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (a.lanes[k] == b.lanes[k]) ? UINT64_MAX : 0u; return r; }
static inline zc_u64x4 zc_rt_i64x4_cmplt(zc_i64x4 a, zc_i64x4 b) { zc_u64x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (a.lanes[k] < b.lanes[k]) ? UINT64_MAX : 0u; return r; }
static inline zc_u64x4 zc_rt_i64x4_cmpgt(zc_i64x4 a, zc_i64x4 b) { zc_u64x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (a.lanes[k] > b.lanes[k]) ? UINT64_MAX : 0u; return r; }
static inline uint32_t zc_rt_i64x4_movemask(zc_i64x4 a) {
    uint32_t m = 0u;
    for (unsigned k = 0u; k < 4u; ++k) m |= (uint32_t)((((uint64_t)a.lanes[k]) >> 63u) << k);
    return m;
}
static inline zc_i64x4 zc_rt_i64x4_select(zc_u64x4 mask, zc_i64x4 a, zc_i64x4 b) {
    zc_i64x4 r;
    for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = ((mask.lanes[k] >> 63u) != 0u) ? a.lanes[k] : b.lanes[k];
    return r;
}

static inline zc_u64x4 zc_rt_u64x4_splat(uint64_t x) { zc_u64x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = x; return r; }
static inline zc_u64x4 zc_rt_u64x4_add(zc_u64x4 a, zc_u64x4 b) { zc_u64x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = a.lanes[k] + b.lanes[k]; return r; }
static inline zc_u64x4 zc_rt_u64x4_sub(zc_u64x4 a, zc_u64x4 b) { zc_u64x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = a.lanes[k] - b.lanes[k]; return r; }
static inline zc_u64x4 zc_rt_u64x4_mul(zc_u64x4 a, zc_u64x4 b) { zc_u64x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = a.lanes[k] * b.lanes[k]; return r; }
static inline zc_u64x4 zc_rt_u64x4_and(zc_u64x4 a, zc_u64x4 b) { zc_u64x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = a.lanes[k] & b.lanes[k]; return r; }
static inline zc_u64x4 zc_rt_u64x4_or(zc_u64x4 a, zc_u64x4 b)  { zc_u64x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = a.lanes[k] | b.lanes[k]; return r; }
static inline zc_u64x4 zc_rt_u64x4_xor(zc_u64x4 a, zc_u64x4 b) { zc_u64x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = a.lanes[k] ^ b.lanes[k]; return r; }
static inline uint64_t zc_rt_u64x4_hsum(zc_u64x4 a) { uint64_t s = 0u; for (unsigned k = 0u; k < 4u; ++k) s += a.lanes[k]; return s; }
static inline zc_u64x4 zc_rt_u64x4_min(zc_u64x4 a, zc_u64x4 b) { zc_u64x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (a.lanes[k] < b.lanes[k]) ? a.lanes[k] : b.lanes[k]; return r; }
static inline zc_u64x4 zc_rt_u64x4_max(zc_u64x4 a, zc_u64x4 b) { zc_u64x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (a.lanes[k] > b.lanes[k]) ? a.lanes[k] : b.lanes[k]; return r; }
static inline zc_u64x4 zc_rt_u64x4_cmpeq(zc_u64x4 a, zc_u64x4 b) { zc_u64x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (a.lanes[k] == b.lanes[k]) ? UINT64_MAX : 0u; return r; }
static inline zc_u64x4 zc_rt_u64x4_cmplt(zc_u64x4 a, zc_u64x4 b) { zc_u64x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (a.lanes[k] < b.lanes[k]) ? UINT64_MAX : 0u; return r; }
static inline zc_u64x4 zc_rt_u64x4_cmpgt(zc_u64x4 a, zc_u64x4 b) { zc_u64x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (a.lanes[k] > b.lanes[k]) ? UINT64_MAX : 0u; return r; }
static inline uint32_t zc_rt_u64x4_movemask(zc_u64x4 a) {
    uint32_t m = 0u;
    for (unsigned k = 0u; k < 4u; ++k) m |= (uint32_t)((a.lanes[k] >> 63u) << k);
    return m;
}
static inline zc_u64x4 zc_rt_u64x4_select(zc_u64x4 mask, zc_u64x4 a, zc_u64x4 b) {
    zc_u64x4 r;
    for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = ((mask.lanes[k] >> 63u) != 0u) ? a.lanes[k] : b.lanes[k];
    return r;
}

static inline zc_f64x4 zc_rt_f64x4_splat(double x) { zc_f64x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = x; return r; }
static inline zc_f64x4 zc_rt_f64x4_add(zc_f64x4 a, zc_f64x4 b) { zc_f64x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = a.lanes[k] + b.lanes[k]; return r; }
static inline zc_f64x4 zc_rt_f64x4_sub(zc_f64x4 a, zc_f64x4 b) { zc_f64x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = a.lanes[k] - b.lanes[k]; return r; }
static inline zc_f64x4 zc_rt_f64x4_mul(zc_f64x4 a, zc_f64x4 b) { zc_f64x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = a.lanes[k] * b.lanes[k]; return r; }
static inline zc_f64x4 zc_rt_f64x4_fma(zc_f64x4 a, zc_f64x4 b, zc_f64x4 c) { zc_f64x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = fma(a.lanes[k], b.lanes[k], c.lanes[k]); return r; }
static inline double   zc_rt_f64x4_hsum(zc_f64x4 a) { return (a.lanes[0] + a.lanes[2]) + (a.lanes[1] + a.lanes[3]); }
static inline zc_f64x4 zc_rt_f64x4_min(zc_f64x4 a, zc_f64x4 b) { zc_f64x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (a.lanes[k] < b.lanes[k]) ? a.lanes[k] : b.lanes[k]; return r; }
static inline zc_f64x4 zc_rt_f64x4_max(zc_f64x4 a, zc_f64x4 b) { zc_f64x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (a.lanes[k] > b.lanes[k]) ? a.lanes[k] : b.lanes[k]; return r; }
static inline zc_f64x4 zc_rt_f64x4_abs(zc_f64x4 a) { zc_f64x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = fabs(a.lanes[k]); return r; }
static inline zc_f64x4 zc_rt_f64x4_sqrt(zc_f64x4 a) { zc_f64x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = sqrt(a.lanes[k]); return r; }
static inline zc_u64x4 zc_rt_f64x4_cmpeq(zc_f64x4 a, zc_f64x4 b) { zc_u64x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (a.lanes[k] == b.lanes[k]) ? UINT64_MAX : 0u; return r; }
static inline zc_u64x4 zc_rt_f64x4_cmplt(zc_f64x4 a, zc_f64x4 b) { zc_u64x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (a.lanes[k] < b.lanes[k]) ? UINT64_MAX : 0u; return r; }
static inline zc_u64x4 zc_rt_f64x4_cmpgt(zc_f64x4 a, zc_f64x4 b) { zc_u64x4 r; for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = (a.lanes[k] > b.lanes[k]) ? UINT64_MAX : 0u; return r; }
static inline uint32_t zc_rt_f64x4_movemask(zc_f64x4 a) {
    uint32_t m = 0u;
    for (unsigned k = 0u; k < 4u; ++k) {
        uint64_t u = 0u;
        memcpy(&u, &a.lanes[k], 8u);
        m |= (uint32_t)((u >> 63u) << k);
    }
    return m;
}
static inline zc_f64x4 zc_rt_f64x4_select(zc_u64x4 mask, zc_f64x4 a, zc_f64x4 b) {
    zc_f64x4 r;
    for (unsigned k = 0u; k < 4u; ++k) r.lanes[k] = ((mask.lanes[k] >> 63u) != 0u) ? a.lanes[k] : b.lanes[k];
    return r;
}

#endif /* 256-bit expanded backends */

_Static_assert(sizeof(zc_f64x4) == 32u, "zc_f64x4 must be 32 bytes");
_Static_assert(sizeof(zc_i64x4) == 32u, "zc_i64x4 must be 32 bytes");
_Static_assert(sizeof(zc_u64x4) == 32u, "zc_u64x4 must be 32 bytes");
_Static_assert(sizeof(zc_i16x16) == 32u, "zc_i16x16 must be 32 bytes");

/* 256-bit unaligned load/store for new types */
static inline zc_f64x4  zc_rt_f64x4_load_u(const void *p)  { zc_f64x4 r;  memcpy(&r, p, 32u); return r; }
static inline void      zc_rt_f64x4_store_u(void *p, zc_f64x4 v)  { memcpy(p, &v, 32u); }
static inline zc_i64x4  zc_rt_i64x4_load_u(const void *p)  { zc_i64x4 r;  memcpy(&r, p, 32u); return r; }
static inline void      zc_rt_i64x4_store_u(void *p, zc_i64x4 v)  { memcpy(p, &v, 32u); }
static inline zc_u64x4  zc_rt_u64x4_load_u(const void *p)  { zc_u64x4 r;  memcpy(&r, p, 32u); return r; }
static inline void      zc_rt_u64x4_store_u(void *p, zc_u64x4 v)  { memcpy(p, &v, 32u); }
static inline zc_i16x16 zc_rt_i16x16_load_u(const void *p) { zc_i16x16 r; memcpy(&r, p, 32u); return r; }
static inline void      zc_rt_i16x16_store_u(void *p, zc_i16x16 v) { memcpy(p, &v, 32u); }

/* 256-bit aligned load/store & non-temporal streaming store (all 8 types) */
#define ZC_RT_DEF_SIMD256_ALIGNED_IO(TNAME, PFX) \
    static inline TNAME zc_rt_##PFX##_load_aligned(const void *p) { \
        TNAME r; memcpy(&r, ZC_RT_ASSUME_ALIGNED(p, 32), 32u); return r; \
    } \
    static inline void zc_rt_##PFX##_store_aligned(void *p, TNAME v) { \
        memcpy(ZC_RT_ASSUME_ALIGNED(p, 32), &v, 32u); \
    }

ZC_RT_DEF_SIMD256_ALIGNED_IO(zc_u8x32,  u8x32)
ZC_RT_DEF_SIMD256_ALIGNED_IO(zc_i16x16, i16x16)
ZC_RT_DEF_SIMD256_ALIGNED_IO(zc_i32x8,  i32x8)
ZC_RT_DEF_SIMD256_ALIGNED_IO(zc_u32x8,  u32x8)
ZC_RT_DEF_SIMD256_ALIGNED_IO(zc_f32x8,  f32x8)
ZC_RT_DEF_SIMD256_ALIGNED_IO(zc_i64x4,  i64x4)
ZC_RT_DEF_SIMD256_ALIGNED_IO(zc_u64x4,  u64x4)
ZC_RT_DEF_SIMD256_ALIGNED_IO(zc_f64x4,  f64x4)
#undef ZC_RT_DEF_SIMD256_ALIGNED_IO

#if defined(ZC_RT_SIMD256_AVX2)
static inline void zc_rt_u8x32_stream_store(void *p, zc_u8x32 v)   { _mm256_stream_si256((__m256i *)ZC_RT_ASSUME_ALIGNED(p, 32), v.v); }
static inline void zc_rt_i16x16_stream_store(void *p, zc_i16x16 v) { _mm256_stream_si256((__m256i *)ZC_RT_ASSUME_ALIGNED(p, 32), v.v); }
static inline void zc_rt_i32x8_stream_store(void *p, zc_i32x8 v)   { _mm256_stream_si256((__m256i *)ZC_RT_ASSUME_ALIGNED(p, 32), v.v); }
static inline void zc_rt_u32x8_stream_store(void *p, zc_u32x8 v)   { _mm256_stream_si256((__m256i *)ZC_RT_ASSUME_ALIGNED(p, 32), v.v); }
static inline void zc_rt_f32x8_stream_store(void *p, zc_f32x8 v)   { _mm256_stream_ps((float *)ZC_RT_ASSUME_ALIGNED(p, 32), v.v); }
static inline void zc_rt_i64x4_stream_store(void *p, zc_i64x4 v)   { _mm256_stream_si256((__m256i *)ZC_RT_ASSUME_ALIGNED(p, 32), v.v); }
static inline void zc_rt_u64x4_stream_store(void *p, zc_u64x4 v)   { _mm256_stream_si256((__m256i *)ZC_RT_ASSUME_ALIGNED(p, 32), v.v); }
static inline void zc_rt_f64x4_stream_store(void *p, zc_f64x4 v)   { _mm256_stream_pd((double *)ZC_RT_ASSUME_ALIGNED(p, 32), v.v); }
#elif defined(ZC_RT_SIMD256_SSE)
static inline void zc_rt_u8x32_stream_store(void *p, zc_u8x32 v)   { uint8_t *bp = (uint8_t *)ZC_RT_ASSUME_ALIGNED(p, 32); zc_rt_u8x16_stream_store(bp, v.lo); zc_rt_u8x16_stream_store(bp + 16u, v.hi); }
static inline void zc_rt_i16x16_stream_store(void *p, zc_i16x16 v) { uint8_t *bp = (uint8_t *)ZC_RT_ASSUME_ALIGNED(p, 32); zc_rt_i16x8_stream_store(bp, v.lo); zc_rt_i16x8_stream_store(bp + 16u, v.hi); }
static inline void zc_rt_i32x8_stream_store(void *p, zc_i32x8 v)   { uint8_t *bp = (uint8_t *)ZC_RT_ASSUME_ALIGNED(p, 32); zc_rt_i32x4_stream_store(bp, v.lo); zc_rt_i32x4_stream_store(bp + 16u, v.hi); }
static inline void zc_rt_u32x8_stream_store(void *p, zc_u32x8 v)   { uint8_t *bp = (uint8_t *)ZC_RT_ASSUME_ALIGNED(p, 32); zc_rt_u32x4_stream_store(bp, v.lo); zc_rt_u32x4_stream_store(bp + 16u, v.hi); }
static inline void zc_rt_f32x8_stream_store(void *p, zc_f32x8 v)   { uint8_t *bp = (uint8_t *)ZC_RT_ASSUME_ALIGNED(p, 32); zc_rt_f32x4_stream_store(bp, v.lo); zc_rt_f32x4_stream_store(bp + 16u, v.hi); }
static inline void zc_rt_i64x4_stream_store(void *p, zc_i64x4 v)   { uint8_t *bp = (uint8_t *)ZC_RT_ASSUME_ALIGNED(p, 32); zc_rt_i64x2_stream_store(bp, v.lo); zc_rt_i64x2_stream_store(bp + 16u, v.hi); }
static inline void zc_rt_u64x4_stream_store(void *p, zc_u64x4 v)   { uint8_t *bp = (uint8_t *)ZC_RT_ASSUME_ALIGNED(p, 32); zc_rt_u64x2_stream_store(bp, v.lo); zc_rt_u64x2_stream_store(bp + 16u, v.hi); }
static inline void zc_rt_f64x4_stream_store(void *p, zc_f64x4 v)   { uint8_t *bp = (uint8_t *)ZC_RT_ASSUME_ALIGNED(p, 32); zc_rt_f64x2_stream_store(bp, v.lo); zc_rt_f64x2_stream_store(bp + 16u, v.hi); }
#else
static inline void zc_rt_u8x32_stream_store(void *p, zc_u8x32 v)   { zc_rt_u8x32_store_aligned(p, v); }
static inline void zc_rt_i16x16_stream_store(void *p, zc_i16x16 v) { zc_rt_i16x16_store_aligned(p, v); }
static inline void zc_rt_i32x8_stream_store(void *p, zc_i32x8 v)   { zc_rt_i32x8_store_aligned(p, v); }
static inline void zc_rt_u32x8_stream_store(void *p, zc_u32x8 v)   { zc_rt_u32x8_store_aligned(p, v); }
static inline void zc_rt_f32x8_stream_store(void *p, zc_f32x8 v)   { zc_rt_f32x8_store_aligned(p, v); }
static inline void zc_rt_i64x4_stream_store(void *p, zc_i64x4 v)   { zc_rt_i64x4_store_aligned(p, v); }
static inline void zc_rt_u64x4_stream_store(void *p, zc_u64x4 v)   { zc_rt_u64x4_store_aligned(p, v); }
static inline void zc_rt_f64x4_stream_store(void *p, zc_f64x4 v)   { zc_rt_f64x4_store_aligned(p, v); }
#endif

/* =========================================================================
 * 10. Zero-Copy Endian-Safe Wire I/O & Multi-Element Slice Helpers
 * ========================================================================= */

static inline uint16_t zc_rt_read_u16_le_u(const uint8_t *p) {
#if ZC_RT_LITTLE_ENDIAN
    uint16_t v = 0u;
    memcpy(&v, p, 2u);
    return v;
#else
    return (uint16_t)((uint16_t)p[0] | ((uint16_t)p[1] << 8u));
#endif
}

static inline uint32_t zc_rt_read_u32_le_u(const uint8_t *p) {
#if ZC_RT_LITTLE_ENDIAN
    uint32_t v = 0u;
    memcpy(&v, p, 4u);
    return v;
#else
    return (uint32_t)p[0] |
           ((uint32_t)p[1] << 8u) |
           ((uint32_t)p[2] << 16u) |
           ((uint32_t)p[3] << 24u);
#endif
}

static inline int64_t zc_rt_read_i64_le_u(const uint8_t *p) {
#if ZC_RT_LITTLE_ENDIAN
    int64_t v = 0;
    memcpy(&v, p, 8u);
    return v;
#else
    uint64_t u = (uint64_t)p[0] |
                 ((uint64_t)p[1] << 8u) |
                 ((uint64_t)p[2] << 16u) |
                 ((uint64_t)p[3] << 24u) |
                 ((uint64_t)p[4] << 32u) |
                 ((uint64_t)p[5] << 40u) |
                 ((uint64_t)p[6] << 48u) |
                 ((uint64_t)p[7] << 56u);
    int64_t v = 0;
    memcpy(&v, &u, 8u);
    return v;
#endif
}

static inline void zc_rt_write_u16_le_u(uint8_t *p, uint16_t v) {
#if ZC_RT_LITTLE_ENDIAN
    memcpy(p, &v, 2u);
#else
    p[0] = (uint8_t)(v & 0xffu);
    p[1] = (uint8_t)((v >> 8u) & 0xffu);
#endif
}

static inline void zc_rt_write_u32_le_u(uint8_t *p, uint32_t v) {
#if ZC_RT_LITTLE_ENDIAN
    memcpy(p, &v, 4u);
#else
    p[0] = (uint8_t)(v & 0xffu);
    p[1] = (uint8_t)((v >> 8u) & 0xffu);
    p[2] = (uint8_t)((v >> 16u) & 0xffu);
    p[3] = (uint8_t)((v >> 24u) & 0xffu);
#endif
}

static inline void zc_rt_write_i64_le_u(uint8_t *p, int64_t v) {
#if ZC_RT_LITTLE_ENDIAN
    memcpy(p, &v, 8u);
#else
    uint64_t u = 0u;
    memcpy(&u, &v, 8u);
    p[0] = (uint8_t)(u & 0xffu);
    p[1] = (uint8_t)((u >> 8u) & 0xffu);
    p[2] = (uint8_t)((u >> 16u) & 0xffu);
    p[3] = (uint8_t)((u >> 24u) & 0xffu);
    p[4] = (uint8_t)((u >> 32u) & 0xffu);
    p[5] = (uint8_t)((u >> 40u) & 0xffu);
    p[6] = (uint8_t)((u >> 48u) & 0xffu);
    p[7] = (uint8_t)((u >> 56u) & 0xffu);
#endif
}

static inline uint64_t zc_rt_read_u64_le_u(const uint8_t *p) {
#if ZC_RT_LITTLE_ENDIAN
    uint64_t v = 0u;
    memcpy(&v, p, 8u);
    return v;
#else
    return (uint64_t)p[0] |
           ((uint64_t)p[1] << 8u) |
           ((uint64_t)p[2] << 16u) |
           ((uint64_t)p[3] << 24u) |
           ((uint64_t)p[4] << 32u) |
           ((uint64_t)p[5] << 40u) |
           ((uint64_t)p[6] << 48u) |
           ((uint64_t)p[7] << 56u);
#endif
}

static inline void zc_rt_write_u64_le_u(uint8_t *p, uint64_t v) {
#if ZC_RT_LITTLE_ENDIAN
    memcpy(p, &v, 8u);
#else
    p[0] = (uint8_t)(v & 0xffu);
    p[1] = (uint8_t)((v >> 8u) & 0xffu);
    p[2] = (uint8_t)((v >> 16u) & 0xffu);
    p[3] = (uint8_t)((v >> 24u) & 0xffu);
    p[4] = (uint8_t)((v >> 32u) & 0xffu);
    p[5] = (uint8_t)((v >> 40u) & 0xffu);
    p[6] = (uint8_t)((v >> 48u) & 0xffu);
    p[7] = (uint8_t)((v >> 56u) & 0xffu);
#endif
}

static inline uint16_t zc_rt_bswap16(uint16_t v) {
#if defined(__GNUC__) || defined(__clang__)
    return __builtin_bswap16(v);
#elif defined(_MSC_VER)
    return _byteswap_ushort(v);
#else
    return (uint16_t)((v >> 8u) | (v << 8u));
#endif
}

static inline uint32_t zc_rt_bswap32(uint32_t v) {
#if defined(__GNUC__) || defined(__clang__)
    return __builtin_bswap32(v);
#elif defined(_MSC_VER)
    return (uint32_t)_byteswap_ulong((unsigned long)v);
#else
    return ((v & 0x000000FFu) << 24u) |
           ((v & 0x0000FF00u) << 8u)  |
           ((v & 0x00FF0000u) >> 8u)  |
           ((v & 0xFF000000u) >> 24u);
#endif
}

static inline uint64_t zc_rt_bswap64(uint64_t v) {
#if defined(__GNUC__) || defined(__clang__)
    return __builtin_bswap64(v);
#elif defined(_MSC_VER)
    return (uint64_t)_byteswap_uint64((unsigned __int64)v);
#else
    return ((v & 0x00000000000000FFULL) << 56u) |
           ((v & 0x000000000000FF00ULL) << 40u) |
           ((v & 0x0000000000FF0000ULL) << 24u) |
           ((v & 0x00000000FF000000ULL) << 8u)  |
           ((v & 0x000000FF00000000ULL) >> 8u)  |
           ((v & 0x0000FF0000000000ULL) >> 24u) |
           ((v & 0x00FF000000000000ULL) >> 40u) |
           ((v & 0xFF00000000000000ULL) >> 56u);
#endif
}

static inline uint16_t zc_rt_read_u16_be_u(const uint8_t *p) {
#if ZC_RT_LITTLE_ENDIAN
    uint16_t v = 0u;
    memcpy(&v, p, 2u);
    return zc_rt_bswap16(v);
#else
    return (uint16_t)(((uint16_t)p[0] << 8u) | (uint16_t)p[1]);
#endif
}

static inline void zc_rt_write_u16_be_u(uint8_t *p, uint16_t v) {
#if ZC_RT_LITTLE_ENDIAN
    uint16_t sw = zc_rt_bswap16(v);
    memcpy(p, &sw, 2u);
#else
    p[0] = (uint8_t)((v >> 8u) & 0xffu);
    p[1] = (uint8_t)(v & 0xffu);
#endif
}

static inline uint32_t zc_rt_read_u32_be_u(const uint8_t *p) {
#if ZC_RT_LITTLE_ENDIAN
    uint32_t v = 0u;
    memcpy(&v, p, 4u);
    return zc_rt_bswap32(v);
#else
    return ((uint32_t)p[0] << 24u) |
           ((uint32_t)p[1] << 16u) |
           ((uint32_t)p[2] << 8u)  |
           (uint32_t)p[3];
#endif
}

static inline void zc_rt_write_u32_be_u(uint8_t *p, uint32_t v) {
#if ZC_RT_LITTLE_ENDIAN
    uint32_t sw = zc_rt_bswap32(v);
    memcpy(p, &sw, 4u);
#else
    p[0] = (uint8_t)((v >> 24u) & 0xffu);
    p[1] = (uint8_t)((v >> 16u) & 0xffu);
    p[2] = (uint8_t)((v >> 8u) & 0xffu);
    p[3] = (uint8_t)(v & 0xffu);
#endif
}

static inline uint64_t zc_rt_read_u64_be_u(const uint8_t *p) {
#if ZC_RT_LITTLE_ENDIAN
    uint64_t v = 0u;
    memcpy(&v, p, 8u);
    return zc_rt_bswap64(v);
#else
    return ((uint64_t)p[0] << 56u) |
           ((uint64_t)p[1] << 48u) |
           ((uint64_t)p[2] << 40u) |
           ((uint64_t)p[3] << 32u) |
           ((uint64_t)p[4] << 24u) |
           ((uint64_t)p[5] << 16u) |
           ((uint64_t)p[6] << 8u)  |
           (uint64_t)p[7];
#endif
}

static inline void zc_rt_write_u64_be_u(uint8_t *p, uint64_t v) {
#if ZC_RT_LITTLE_ENDIAN
    uint64_t sw = zc_rt_bswap64(v);
    memcpy(p, &sw, 8u);
#else
    p[0] = (uint8_t)((v >> 56u) & 0xffu);
    p[1] = (uint8_t)((v >> 48u) & 0xffu);
    p[2] = (uint8_t)((v >> 40u) & 0xffu);
    p[3] = (uint8_t)((v >> 32u) & 0xffu);
    p[4] = (uint8_t)((v >> 24u) & 0xffu);
    p[5] = (uint8_t)((v >> 16u) & 0xffu);
    p[6] = (uint8_t)((v >> 8u) & 0xffu);
    p[7] = (uint8_t)(v & 0xffu);
#endif
}

static inline int64_t zc_rt_read_i64_be_u(const uint8_t *p) {
    uint64_t u = zc_rt_read_u64_be_u(p);
    int64_t v = 0;
    memcpy(&v, &u, 8u);
    return v;
}

static inline void zc_rt_write_i64_be_u(uint8_t *p, int64_t v) {
    uint64_t u = 0u;
    memcpy(&u, &v, 8u);
    zc_rt_write_u64_be_u(p, u);
}

/* Checked multi-element slice read/write for Ring / Any arrays (supports wrap-around ring buffers) */

static inline void zc_rt_ring_read_elems(
    const ZcRtRingArray *arr,
    uint64_t off,
    uint64_t count,
    uint8_t *out_bytes
) {
    if (!arr || !out_bytes || !arr->rb.buf || arr->rb.elem_size == 0u || arr->rb.cap == 0u) {
        zc_rt_trap("ring_read_elems invalid arg", off, count);
    }
    zc_rt_check_slice(off, count, (uint64_t)arr->rb.len, "ring slice read OOB");
    if (count == 0u) {
        return;
    }
    uint32_t start = zc_ring_slot_add(arr->rb.head, (uint32_t)off, arr->rb.cap);
    uint32_t first = arr->rb.cap - start;
    uint32_t n = (uint32_t)count;
    size_t esz = (size_t)arr->rb.elem_size;
    if (first >= n) {
        memcpy(out_bytes, arr->rb.buf + (size_t)start * esz, (size_t)n * esz);
    } else {
        size_t b1 = (size_t)first * esz;
        size_t b2 = (size_t)(n - first) * esz;
        memcpy(out_bytes, arr->rb.buf + (size_t)start * esz, b1);
        memcpy(out_bytes + b1, arr->rb.buf, b2);
    }
}

static inline void zc_rt_ring_write_elems(
    ZcRtRingArray *arr,
    uint64_t off,
    uint64_t count,
    const uint8_t *in_bytes
) {
    if (!arr || !in_bytes || !arr->rb.buf || arr->rb.elem_size == 0u || arr->rb.cap == 0u) {
        zc_rt_trap("ring_write_elems invalid arg", off, count);
    }
    zc_rt_check_slice(off, count, (uint64_t)arr->rb.len, "ring slice write OOB");
    if (count == 0u) {
        return;
    }
    uint32_t start = zc_ring_slot_add(arr->rb.head, (uint32_t)off, arr->rb.cap);
    uint32_t first = arr->rb.cap - start;
    uint32_t n = (uint32_t)count;
    size_t esz = (size_t)arr->rb.elem_size;
    if (first >= n) {
        memcpy(arr->rb.buf + (size_t)start * esz, in_bytes, (size_t)n * esz);
    } else {
        size_t b1 = (size_t)first * esz;
        size_t b2 = (size_t)(n - first) * esz;
        memcpy(arr->rb.buf + (size_t)start * esz, in_bytes, b1);
        memcpy(arr->rb.buf, in_bytes + b1, b2);
    }
}

static inline void zc_rt_any_read_elems(
    const ZcRtAnyArray *arr,
    uint64_t off,
    uint64_t count,
    uint8_t *out_bytes
) {
    if (!arr || !out_bytes) {
        zc_rt_trap("any_read_elems invalid arg", off, count);
    }
    ZcRtConstContigView v = zc_rt_any_view_ro(arr);
    if (ZC_RT_LIKELY(v.valid)) {
        zc_rt_check_slice(off, count, (uint64_t)v.len, "any slice read OOB");
        memcpy(out_bytes, v.data + (size_t)off * (size_t)v.elem_size, (size_t)count * (size_t)v.elem_size);
        return;
    }
    if (arr->kind == ZC_RT_ARR_RING) {
        zc_rt_ring_read_elems(&arr->u.ring, off, count, out_bytes);
        return;
    }
    zc_rt_trap("any_read_elems invalid/stale array", off, count);
}

static inline void zc_rt_any_write_elems(
    ZcRtAnyArray *arr,
    uint64_t off,
    uint64_t count,
    const uint8_t *in_bytes
) {
    if (!arr || !in_bytes) {
        zc_rt_trap("any_write_elems invalid arg", off, count);
    }
    ZcRtContigView v = zc_rt_any_view_rw(arr);
    if (ZC_RT_LIKELY(v.valid)) {
        zc_rt_check_slice(off, count, (uint64_t)v.len, "any slice write OOB");
        memcpy(v.data + (size_t)off * (size_t)v.elem_size, in_bytes, (size_t)count * (size_t)v.elem_size);
        return;
    }
    if (arr->kind == ZC_RT_ARR_RING) {
        zc_rt_ring_write_elems(&arr->u.ring, off, count, in_bytes);
        return;
    }
    zc_rt_trap("any_write_elems invalid/stale array", off, count);
}

/* =========================================================================
 * ZC 1.0: Arbitrary-Width Integers, Packed Bitfields, Exact Mixed Comparisons,
 * Branchless Select / Saturating Arithmetic (Strict ISO C11, Zero UB)
 * ========================================================================= */

static inline uint64_t zc_rt_mask_u64(uint64_t v, unsigned bits) {
    if (bits >= 64u) {
        return v;
    }
    if (bits == 0u) {
        return 0ULL;
    }
    return v & ((1ULL << bits) - 1ULL);
}

static inline int64_t zc_rt_sext_i64(uint64_t v, unsigned bits) {
    if (bits == 0u) {
        return 0;
    }
    if (bits >= 64u) {
        return (int64_t)v;
    }
    uint64_t sign_bit = UINT64_C(1) << (bits - 1u);
    uint64_t mask = (sign_bit << 1u) - UINT64_C(1);
    uint64_t u = ((v & mask) ^ sign_bit) - sign_bit;
    return (int64_t)u;
}

/* Word-level strict-aliasing-safe little-endian bitfield extract/insert.
 * Touches ONLY the exact ceil((shift + bit_width) / 8) bytes (<= 9 bytes) so it
 * never reads or writes past the end of a packed struct buffer. */
static inline uint64_t zc_rt_bits_load_le_n(const uint8_t *p, uint32_t n) {
#if ZC_RT_LITTLE_ENDIAN
    if (n == 1u) {
        return (uint64_t)p[0];
    }
    if (n == 2u) {
        uint16_t v = 0u;
        memcpy(&v, p, 2u);
        return (uint64_t)v;
    }
    if (n == 4u) {
        uint32_t v = 0u;
        memcpy(&v, p, 4u);
        return (uint64_t)v;
    }
    if (n == 8u) {
        uint64_t v = 0u;
        memcpy(&v, p, 8u);
        return v;
    }
#endif
    uint64_t acc = 0ULL;
    for (uint32_t i = 0u; i < n; ++i) {
        acc |= ((uint64_t)p[i]) << (i * 8u);
    }
    return acc;
}

static inline void zc_rt_bits_store_le_n(uint8_t *p, uint32_t n, uint64_t val) {
#if ZC_RT_LITTLE_ENDIAN
    if (n == 1u) {
        p[0] = (uint8_t)val;
        return;
    }
    if (n == 2u) {
        uint16_t v = (uint16_t)val;
        memcpy(p, &v, 2u);
        return;
    }
    if (n == 4u) {
        uint32_t v = (uint32_t)val;
        memcpy(p, &v, 4u);
        return;
    }
    if (n == 8u) {
        memcpy(p, &val, 8u);
        return;
    }
#endif
    for (uint32_t i = 0u; i < n; ++i) {
        p[i] = (uint8_t)(val >> (i * 8u));
    }
}

static inline uint64_t zc_rt_bits_get_u64(const uint8_t *bytes, uint32_t bit_off, uint32_t bit_width) {
    if (bit_width == 0u) {
        return 0ULL;
    }
    uint32_t byte_off = bit_off >> 3u;
    uint32_t shift = bit_off & 7u;
    uint32_t n_bytes = (shift + bit_width + 7u) >> 3u;
    uint64_t val_mask = (bit_width >= 64u) ? UINT64_MAX : ((UINT64_C(1) << bit_width) - UINT64_C(1));
    if (ZC_RT_LIKELY(n_bytes <= 8u)) {
        uint64_t raw = zc_rt_bits_load_le_n(bytes + byte_off, n_bytes);
        return (raw >> shift) & val_mask;
    }
    /* 9-byte span (shift > 0 and shift + bit_width > 64) */
    uint64_t lo = zc_rt_bits_load_le_n(bytes + byte_off, 8u);
    uint64_t hi = (uint64_t)bytes[byte_off + 8u];
    return ((lo >> shift) | (hi << (64u - shift))) & val_mask;
}

static inline void zc_rt_bits_set_u64(uint8_t *bytes, uint32_t bit_off, uint32_t bit_width, uint64_t val) {
    if (bit_width == 0u) {
        return;
    }
    uint32_t byte_off = bit_off >> 3u;
    uint32_t shift = bit_off & 7u;
    uint32_t n_bytes = (shift + bit_width + 7u) >> 3u;
    uint64_t val_mask = (bit_width >= 64u) ? UINT64_MAX : ((UINT64_C(1) << bit_width) - UINT64_C(1));
    uint64_t v = val & val_mask;
    if (ZC_RT_LIKELY(n_bytes <= 8u)) {
        uint64_t raw = zc_rt_bits_load_le_n(bytes + byte_off, n_bytes);
        uint64_t shifted_mask = val_mask << shift;
        raw = (raw & ~shifted_mask) | (v << shift);
        zc_rt_bits_store_le_n(bytes + byte_off, n_bytes, raw);
        return;
    }
    /* 9-byte span */
    uint32_t lo_bits = 64u - shift;
    uint32_t hi_bits = bit_width - lo_bits;
    uint64_t lo = zc_rt_bits_load_le_n(bytes + byte_off, 8u);
    uint64_t lo_mask = (~UINT64_C(0)) << shift;
    lo = (lo & ~lo_mask) | (v << shift);
    zc_rt_bits_store_le_n(bytes + byte_off, 8u, lo);
    uint8_t hi_mask = (uint8_t)((1u << hi_bits) - 1u);
    bytes[byte_off + 8u] = (uint8_t)((bytes[byte_off + 8u] & (uint8_t)(~hi_mask)) |
                                     ((uint8_t)(v >> lo_bits) & hi_mask));
}

static inline void zc_rt_bits_copy(
    uint8_t *dst,
    uint32_t dst_bit_off,
    const uint8_t *src,
    uint32_t src_bit_off,
    uint32_t n_bits
) {
    uint32_t done = 0u;
    while (done < n_bits) {
        uint32_t chunk = n_bits - done;
        if (chunk > 64u) {
            chunk = 64u;
        }
        uint64_t raw = zc_rt_bits_get_u64(src, src_bit_off + done, chunk);
        zc_rt_bits_set_u64(dst, dst_bit_off + done, chunk, raw);
        done += chunk;
    }
}

/* Mathematically exact mixed signed (int64_t) vs unsigned (uint64_t) comparisons */
static inline bool zc_rt_cmp_eq_su(int64_t s, uint64_t u) {
    return (s >= 0) && ((uint64_t)s == u);
}
static inline bool zc_rt_cmp_ne_su(int64_t s, uint64_t u) {
    return (s < 0) || ((uint64_t)s != u);
}
static inline bool zc_rt_cmp_lt_su(int64_t s, uint64_t u) {
    return (s < 0) || ((uint64_t)s < u);
}
static inline bool zc_rt_cmp_le_su(int64_t s, uint64_t u) {
    return (s < 0) || ((uint64_t)s <= u);
}
static inline bool zc_rt_cmp_gt_su(int64_t s, uint64_t u) {
    return (s >= 0) && ((uint64_t)s > u);
}
static inline bool zc_rt_cmp_ge_su(int64_t s, uint64_t u) {
    return (s >= 0) && ((uint64_t)s >= u);
}

static inline bool zc_rt_cmp_eq_us(uint64_t u, int64_t s) { return zc_rt_cmp_eq_su(s, u); }
static inline bool zc_rt_cmp_ne_us(uint64_t u, int64_t s) { return zc_rt_cmp_ne_su(s, u); }
static inline bool zc_rt_cmp_lt_us(uint64_t u, int64_t s) { return zc_rt_cmp_gt_su(s, u); }
static inline bool zc_rt_cmp_le_us(uint64_t u, int64_t s) { return zc_rt_cmp_ge_su(s, u); }
static inline bool zc_rt_cmp_gt_us(uint64_t u, int64_t s) { return zc_rt_cmp_lt_su(s, u); }
static inline bool zc_rt_cmp_ge_us(uint64_t u, int64_t s) { return zc_rt_cmp_le_su(s, u); }

/* Branchless saturating arithmetic (zero signed overflow UB) */
static inline uint64_t zc_rt_sat_add_u64(uint64_t a, uint64_t b) {
    uint64_t s = a + b;
    return (s < a) ? UINT64_MAX : s;
}
static inline uint64_t zc_rt_sat_sub_u64(uint64_t a, uint64_t b) {
    return (a > b) ? (a - b) : 0ULL;
}
static inline uint64_t zc_rt_sat_add_uW(uint64_t a, uint64_t b, unsigned bits) {
    if (bits >= 64u) {
        return zc_rt_sat_add_u64(a, b);
    }
    uint64_t max_v = (1ULL << bits) - 1ULL;
    uint64_t s = a + b;
    return (s > max_v) ? max_v : s;
}
static inline uint64_t zc_rt_sat_sub_uW(uint64_t a, uint64_t b) {
    return (a > b) ? (a - b) : 0ULL;
}
static inline int64_t zc_rt_sat_add_i64(int64_t a, int64_t b) {
    uint64_t ua = 0ULL, ub = 0ULL;
    memcpy(&ua, &a, 8u);
    memcpy(&ub, &b, 8u);
    uint64_t us = ua + ub;
    int64_t s = 0;
    memcpy(&s, &us, 8u);
    bool ovf = ((((~(ua ^ ub)) & (ua ^ us)) >> 63u) != 0ULL);
    int64_t sat = (a < 0) ? INT64_MIN : INT64_MAX;
    return ovf ? sat : s;
}
static inline int64_t zc_rt_sat_sub_i64(int64_t a, int64_t b) {
    uint64_t ua = 0ULL, ub = 0ULL;
    memcpy(&ua, &a, 8u);
    memcpy(&ub, &b, 8u);
    uint64_t ud = ua - ub;
    int64_t d = 0;
    memcpy(&d, &ud, 8u);
    bool ovf = ((((ua ^ ub) & (ua ^ ud)) >> 63u) != 0ULL);
    int64_t sat = (a < 0) ? INT64_MIN : INT64_MAX;
    return ovf ? sat : d;
}
static inline int64_t zc_rt_sat_add_iW(int64_t a, int64_t b, unsigned bits) {
    if (bits >= 64u) {
        return zc_rt_sat_add_i64(a, b);
    }
    int64_t max_v = (int64_t)((1ULL << (bits - 1u)) - 1ULL);
    int64_t min_v = -max_v - 1;
    int64_t s = a + b;
    s = (s > max_v) ? max_v : s;
    return (s < min_v) ? min_v : s;
}
static inline int64_t zc_rt_sat_sub_iW(int64_t a, int64_t b, unsigned bits) {
    if (bits >= 64u) {
        return zc_rt_sat_sub_i64(a, b);
    }
    int64_t max_v = (int64_t)((1ULL << (bits - 1u)) - 1ULL);
    int64_t min_v = -max_v - 1;
    int64_t d = a - b;
    d = (d > max_v) ? max_v : d;
    return (d < min_v) ? min_v : d;
}

/* Branchless scalar select helpers (compiles to cmov / csel at -O3) */
static inline bool     zc_rt_select_bool(bool c, bool a, bool b)         { return c ? a : b; }
static inline uint8_t  zc_rt_select_u8(bool c, uint8_t a, uint8_t b)     { return c ? a : b; }
static inline uint16_t zc_rt_select_u16(bool c, uint16_t a, uint16_t b)  { return c ? a : b; }
static inline uint32_t zc_rt_select_u32(bool c, uint32_t a, uint32_t b)  { return c ? a : b; }
static inline uint64_t zc_rt_select_u64(bool c, uint64_t a, uint64_t b)  { return c ? a : b; }
static inline int8_t   zc_rt_select_i8(bool c, int8_t a, int8_t b)       { return c ? a : b; }
static inline int16_t  zc_rt_select_i16(bool c, int16_t a, int16_t b)    { return c ? a : b; }
static inline int32_t  zc_rt_select_i32(bool c, int32_t a, int32_t b)    { return c ? a : b; }
static inline int64_t  zc_rt_select_i64(bool c, int64_t a, int64_t b)    { return c ? a : b; }
static inline float    zc_rt_select_f32(bool c, float a, float b)        { return c ? a : b; }
static inline double   zc_rt_select_f64(bool c, double a, double b)      { return c ? a : b; }

/* Branchless UB-safe signed absolute value */
static inline int64_t zc_rt_abs_i64(int64_t x) {
    uint64_t ux = 0ULL;
    memcpy(&ux, &x, 8u);
    uint64_t neg = (uint64_t)(0ULL - ux);
    uint64_t ur = (x < 0) ? neg : ux;
    int64_t r = 0;
    memcpy(&r, &ur, 8u);
    return r;
}

/* =========================================================================
 * 11. Brique 11: Verified Granlund-Montgomery Magic-Div SIMD Runtime Shims
 * ========================================================================= */

static inline zc_u32x4 zc_rt_u32x4_div_const(zc_u32x4 v, uint32_t d) {
    if (ZC_RT_UNLIKELY(d == 0u)) {
        zc_rt_trap("u32x4_div_const division by zero", 0u, 0u);
    }
    ZcU32x4 xv;
    memcpy(xv.v, &v, sizeof(xv.v));
    ZcU32x4 rv = zc_magic_u32_div_4(xv, zc_magic_u32_init(d));
    zc_u32x4 out;
    memcpy(&out, rv.v, sizeof(rv.v));
    return out;
}

static inline zc_u32x4 zc_rt_u32x4_mod_const(zc_u32x4 v, uint32_t d) {
    if (ZC_RT_UNLIKELY(d == 0u)) {
        zc_rt_trap("u32x4_mod_const division by zero", 0u, 0u);
    }
    ZcU32x4 xv;
    memcpy(xv.v, &v, sizeof(xv.v));
    ZcU32x4 rv = zc_magic_u32_mod_4(xv, zc_magic_u32_init(d));
    zc_u32x4 out;
    memcpy(&out, rv.v, sizeof(rv.v));
    return out;
}

static inline zc_u32x8 zc_rt_u32x8_div_const(zc_u32x8 v, uint32_t d) {
    if (ZC_RT_UNLIKELY(d == 0u)) {
        zc_rt_trap("u32x8_div_const division by zero", 0u, 0u);
    }
    ZcU32x8 xv;
    memcpy(xv.v, &v, sizeof(xv.v));
    ZcU32x8 rv = zc_magic_u32_div_8(xv, zc_magic_u32_init(d));
    zc_u32x8 out;
    memcpy(&out, rv.v, sizeof(rv.v));
    return out;
}

static inline zc_u32x8 zc_rt_u32x8_mod_const(zc_u32x8 v, uint32_t d) {
    if (ZC_RT_UNLIKELY(d == 0u)) {
        zc_rt_trap("u32x8_mod_const division by zero", 0u, 0u);
    }
    ZcU32x8 xv;
    memcpy(xv.v, &v, sizeof(xv.v));
    ZcU32x8 rv = zc_magic_u32_mod_8(xv, zc_magic_u32_init(d));
    zc_u32x8 out;
    memcpy(&out, rv.v, sizeof(rv.v));
    return out;
}

static inline void zc_rt_magic_div_u32_typed(
    uint32_t *dst,
    uint32_t dst_len,
    const uint32_t *src,
    uint32_t src_len,
    uint32_t d
) {
    if (ZC_RT_UNLIKELY(d == 0u)) {
        zc_rt_trap("magic_div_u32_buf division by zero", 0u, 0u);
    }
    if (ZC_RT_UNLIKELY(dst_len < src_len)) {
        zc_rt_trap("magic_div_u32_buf dst smaller than src", (uint64_t)dst_len, (uint64_t)src_len);
    }
    if (src_len == 0u) {
        return;
    }
    zc_magic_u32_div_buf(src, dst, (size_t)src_len, zc_magic_u32_init(d));
}

static inline void zc_rt_magic_mod_u32_typed(
    uint32_t *dst,
    uint32_t dst_len,
    const uint32_t *src,
    uint32_t src_len,
    uint32_t d
) {
    if (ZC_RT_UNLIKELY(d == 0u)) {
        zc_rt_trap("magic_mod_u32_buf division by zero", 0u, 0u);
    }
    if (ZC_RT_UNLIKELY(dst_len < src_len)) {
        zc_rt_trap("magic_mod_u32_buf dst smaller than src", (uint64_t)dst_len, (uint64_t)src_len);
    }
    if (src_len == 0u) {
        return;
    }
    zc_magic_u32_mod_buf(src, dst, (size_t)src_len, zc_magic_u32_init(d));
}

/* Strict-aliasing-safe tiled adapter for uint8_t-backed slices/views (zero raw casts, zero heap) */
static inline void zc_rt_magic_div_u32_bytes(
    uint8_t *dst_bytes,
    uint32_t dst_len,
    const uint8_t *src_bytes,
    uint32_t src_len,
    uint32_t d
) {
    if (ZC_RT_UNLIKELY(d == 0u)) {
        zc_rt_trap("magic_div_u32_buf division by zero", 0u, 0u);
    }
    if (ZC_RT_UNLIKELY(dst_len < src_len)) {
        zc_rt_trap("magic_div_u32_buf dst smaller than src", (uint64_t)dst_len, (uint64_t)src_len);
    }
    if (src_len == 0u) {
        return;
    }
    ZcMagicU32 m = zc_magic_u32_init(d);
    _Alignas(32) uint32_t tile[64];
    size_t n = (size_t)src_len;
    size_t n_bytes = n * sizeof(uint32_t);
    uintptr_t dst_addr = (uintptr_t)dst_bytes;
    uintptr_t src_addr = (uintptr_t)src_bytes;
    if (dst_addr > src_addr && (dst_addr - src_addr) < (uintptr_t)n_bytes) {
        /* Forward-shifted overlap: tile from back to front so unread elements are never overwritten */
        size_t rem = n;
        while (rem > 0u) {
            size_t chunk = (rem > 64u) ? 64u : rem;
            size_t start = rem - chunk;
            memcpy(tile, src_bytes + start * sizeof(uint32_t), chunk * sizeof(uint32_t));
            zc_magic_u32_div_buf(tile, tile, chunk, m);
            memcpy(dst_bytes + start * sizeof(uint32_t), tile, chunk * sizeof(uint32_t));
            rem = start;
        }
    } else {
        size_t i = 0u;
        while (i < n) {
            size_t chunk = (n - i > 64u) ? 64u : (n - i);
            memcpy(tile, src_bytes + i * sizeof(uint32_t), chunk * sizeof(uint32_t));
            zc_magic_u32_div_buf(tile, tile, chunk, m);
            memcpy(dst_bytes + i * sizeof(uint32_t), tile, chunk * sizeof(uint32_t));
            i += chunk;
        }
    }
}

static inline void zc_rt_magic_mod_u32_bytes(
    uint8_t *dst_bytes,
    uint32_t dst_len,
    const uint8_t *src_bytes,
    uint32_t src_len,
    uint32_t d
) {
    if (ZC_RT_UNLIKELY(d == 0u)) {
        zc_rt_trap("magic_mod_u32_buf division by zero", 0u, 0u);
    }
    if (ZC_RT_UNLIKELY(dst_len < src_len)) {
        zc_rt_trap("magic_mod_u32_buf dst smaller than src", (uint64_t)dst_len, (uint64_t)src_len);
    }
    if (src_len == 0u) {
        return;
    }
    ZcMagicU32 m = zc_magic_u32_init(d);
    _Alignas(32) uint32_t tile[64];
    size_t n = (size_t)src_len;
    size_t n_bytes = n * sizeof(uint32_t);
    uintptr_t dst_addr = (uintptr_t)dst_bytes;
    uintptr_t src_addr = (uintptr_t)src_bytes;
    if (dst_addr > src_addr && (dst_addr - src_addr) < (uintptr_t)n_bytes) {
        /* Forward-shifted overlap: tile from back to front so unread elements are never overwritten */
        size_t rem = n;
        while (rem > 0u) {
            size_t chunk = (rem > 64u) ? 64u : rem;
            size_t start = rem - chunk;
            memcpy(tile, src_bytes + start * sizeof(uint32_t), chunk * sizeof(uint32_t));
            zc_magic_u32_mod_buf(tile, tile, chunk, m);
            memcpy(dst_bytes + start * sizeof(uint32_t), tile, chunk * sizeof(uint32_t));
            rem = start;
        }
    } else {
        size_t i = 0u;
        while (i < n) {
            size_t chunk = (n - i > 64u) ? 64u : (n - i);
            memcpy(tile, src_bytes + i * sizeof(uint32_t), chunk * sizeof(uint32_t));
            zc_magic_u32_mod_buf(tile, tile, chunk, m);
            memcpy(dst_bytes + i * sizeof(uint32_t), tile, chunk * sizeof(uint32_t));
            i += chunk;
        }
    }
}

/* Typed f32x8 load/store for SoA conflict-free auto-SIMD FMA loops */
static inline zc_f32x8 zc_rt_f32x8_load_f32(const float *p) {
#if defined(ZC_RT_SIMD256_NEON)
    zc_f32x8 r;
    r.lo = vld1q_f32(p);
    r.hi = vld1q_f32(p + 4u);
    return r;
#elif defined(ZC_RT_SIMD256_AVX2)
    zc_f32x8 r;
    r.v = _mm256_loadu_ps(p);
    return r;
#elif defined(ZC_RT_SIMD256_SSE)
    zc_f32x8 r;
    r.lo.v = _mm_loadu_ps(p);
    r.hi.v = _mm_loadu_ps(p + 4u);
    return r;
#else
    zc_f32x8 r;
    memcpy(r.lanes, p, 8u * sizeof(float));
    return r;
#endif
}

static inline void zc_rt_f32x8_store_f32(float *p, zc_f32x8 v) {
#if defined(ZC_RT_SIMD256_NEON)
    vst1q_f32(p, v.lo);
    vst1q_f32(p + 4u, v.hi);
#elif defined(ZC_RT_SIMD256_AVX2)
    _mm256_storeu_ps(p, v.v);
#elif defined(ZC_RT_SIMD256_SSE)
    _mm_storeu_ps(p, v.lo.v);
    _mm_storeu_ps(p + 4u, v.hi.v);
#else
    memcpy(p, v.lanes, 8u * sizeof(float));
#endif
}

static inline zc_f32x8 zc_rt_f32x8_neg(zc_f32x8 a) {
#if defined(ZC_RT_SIMD256_NEON)
    zc_f32x8 r;
    r.lo = vnegq_f32(a.lo);
    r.hi = vnegq_f32(a.hi);
    return r;
#elif defined(ZC_RT_SIMD256_AVX2)
    zc_f32x8 r;
    r.v = _mm256_xor_ps(a.v, _mm256_set1_ps(-0.0f));
    return r;
#elif defined(ZC_RT_SIMD256_SSE)
    zc_f32x8 r;
    __m128 sign = _mm_set1_ps(-0.0f);
    r.lo.v = _mm_xor_ps(a.lo.v, sign);
    r.hi.v = _mm_xor_ps(a.hi.v, sign);
    return r;
#else
    zc_f32x8 r;
    for (unsigned k = 0u; k < 8u; ++k) r.lanes[k] = -a.lanes[k];
    return r;
#endif
}

#ifdef __cplusplus
}
#endif

#endif /* ZCLANG_RT_H */
