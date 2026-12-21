/*
 * zc_mmu_arena.h - Hardware MMU Guard-Page 4 GiB Sandbox Arena
 *                  for zero-check, strict-aliasing-safe 32-bit offsets.
 *
 * Platform VM HAL (POSIX mmap/mprotect/sigaction or Win32 VirtualAlloc/VEH)
 * + ISO C11 libc memcpy/memset/memcmp/strlen helpers:
 *   - ZERO dynamic C heap allocation (no malloc/calloc/realloc/free)
 *   - ZERO floating-point arithmetic (IEEE-754 f32/f64 loads/stores are exact memcpy bitcasts)
 *   - Strict-aliasing safe under -O3 -Wall -Wextra -Werror -Wpedantic
 *     and UBSan (uses memcpy for 16/32/64-bit integer and f32/f64 loads/stores)
 *   - Dynamic OS page-size check (<= 65536 B; covers 4 KiB x86-64,
 *     16 KiB Apple Silicon, and 64 KiB ARM64/Win32 granularity)
 *
 * Virtual layout (4 GiB + 128 KiB reservation, PROT_NONE / PAGE_NOACCESS):
 *   [-0x10000, 0x00000): 64 KiB  PROT_NONE  underflow guard (0 ns HW trap)
 *   [0x00000, 0x10000) : 64 KiB  PROT_NONE  NULL-guard (0 ns HW trap)
 *   [0x10000, 0x40000) : 192 KiB RW         static globals + flat stack
 *   [0x40000, 0x50000) : 64 KiB  PROT_NONE  stack/heap guard (0 ns HW trap)
 *   [0x50000, 0x100000): 704 KiB RW         flat heap
 *   [0x100000, 4G+64K) : ~4 GiB  PROT_NONE  tail OOB & overflow guard
 */

#ifndef ZC_MMU_ARENA_H
#define ZC_MMU_ARENA_H

#if !defined(_WIN32)
#  if !defined(_DEFAULT_SOURCE) && !defined(_GNU_SOURCE)
#    define _DEFAULT_SOURCE
#  endif
#  if !defined(_POSIX_C_SOURCE)
#    define _POSIX_C_SOURCE 200809L
#  endif
#endif

#include <stddef.h>
#include <stdint.h>
#include <string.h>
#if defined(__AVX2__) && (defined(__GNUC__) || defined(__clang__) || defined(_MSC_VER))
#  include <immintrin.h>
#  define ZC_MMU_HAS_AVX2 1
#elif defined(__SSE2__) && (defined(__GNUC__) || defined(__clang__) || defined(_MSC_VER))
#  include <emmintrin.h>
#  define ZC_MMU_HAS_SSE2 1
#elif defined(__ARM_NEON) && (defined(__GNUC__) || defined(__clang__))
#  include <arm_neon.h>
#  define ZC_MMU_HAS_NEON 1
#endif
#if defined(_MSC_VER) && !defined(__clang__)
#  include <intrin.h>
#  define ZC_MMU_SIGNAL_FENCE() _ReadWriteBarrier()
#else
#  include <stdatomic.h>
#  define ZC_MMU_SIGNAL_FENCE() atomic_signal_fence(memory_order_seq_cst)
#endif

#if defined(_WIN32)
#  ifndef WIN32_LEAN_AND_MEAN
#    define WIN32_LEAN_AND_MEAN
#  endif
#  include <windows.h>
#else
#  include <signal.h>
#  include <sys/mman.h>
#  include <unistd.h>
#  if defined(MAP_ANONYMOUS)
#    define ZC_MMU_MAP_ANON MAP_ANONYMOUS
#  elif defined(MAP_ANON)
#    define ZC_MMU_MAP_ANON MAP_ANON
#  else
#    error "zc_mmu_arena.h: MAP_ANONYMOUS / MAP_ANON unavailable"
#  endif
#  if defined(MAP_NORESERVE)
#    define ZC_MMU_MAP_NORESERVE MAP_NORESERVE
#  else
#    define ZC_MMU_MAP_NORESERVE 0
#  endif
#endif

#ifndef ZC_RESTRICT
#  if defined(__STDC_VERSION__) && __STDC_VERSION__ >= 199901L && !defined(__cplusplus)
#    define ZC_RESTRICT restrict
#  elif defined(__GNUC__) || defined(__clang__) || defined(_MSC_VER)
#    define ZC_RESTRICT __restrict
#  else
#    define ZC_RESTRICT
#  endif
#endif

#ifndef ZC_MMU_MAYBE_UNUSED
#  if defined(__GNUC__) || defined(__clang__)
#    define ZC_MMU_MAYBE_UNUSED __attribute__((unused))
#  else
#    define ZC_MMU_MAYBE_UNUSED
#  endif
#endif

#ifndef ZC_MMU_COLD_NORETURN
#  if defined(__GNUC__) || defined(__clang__)
#    define ZC_MMU_COLD_NORETURN __attribute__((cold, noinline, noreturn))
#  elif defined(_MSC_VER)
#    define ZC_MMU_COLD_NORETURN __declspec(noinline) __declspec(noreturn)
#  else
#    define ZC_MMU_COLD_NORETURN
#  endif
#endif

/* No `cold` here: called unconditionally at main entry, which makes GCC IPA mark hot callees unlikely (-Os). */
#ifndef ZC_MMU_COLD_NOINLINE
#  if defined(__GNUC__) || defined(__clang__)
#    define ZC_MMU_COLD_NOINLINE __attribute__((noinline))
#  elif defined(_MSC_VER)
#    define ZC_MMU_COLD_NOINLINE __declspec(noinline)
#  else
#    define ZC_MMU_COLD_NOINLINE
#  endif
#endif

#ifndef ZC_MMU_SLOW_NOINLINE
#  if defined(__GNUC__) || defined(__clang__)
#    define ZC_MMU_SLOW_NOINLINE __attribute__((cold, noinline))
#  elif defined(_MSC_VER)
#    define ZC_MMU_SLOW_NOINLINE __declspec(noinline)
#  else
#    define ZC_MMU_SLOW_NOINLINE
#  endif
#endif

#ifndef ZC_MMU_LIKELY
#  if defined(__GNUC__) || defined(__clang__)
#    define ZC_MMU_LIKELY(x) __builtin_expect(!!(x), 1)
#  else
#    define ZC_MMU_LIKELY(x) (x)
#  endif
#endif

#ifndef ZC_MMU_UNLIKELY
#  if defined(__GNUC__) || defined(__clang__)
#    define ZC_MMU_UNLIKELY(x) __builtin_expect(!!(x), 0)
#  else
#    define ZC_MMU_UNLIKELY(x) (x)
#  endif
#endif

#define ZC_MMU_UNDERFLOW_GUARD ((size_t)65536u)                /* 64 KiB below base */
#define ZC_MMU_RESERVE_SIZE    ((size_t)UINT64_C(4295032832))  /* 4 GiB + 64 KiB */
#define ZC_MMU_TOTAL_RESERVE   (ZC_MMU_UNDERFLOW_GUARD + ZC_MMU_RESERVE_SIZE)
#define ZC_MMU_STACK_BASE      ((size_t)65536u)                /* 0x00010000 */
#define ZC_MMU_STACK_SIZE      ((size_t)196608u)               /* 192 KiB -> 0x40000 */
#define ZC_MMU_HEAP_BASE       ((size_t)327680u)               /* 0x00050000 */
#define ZC_MMU_HEAP_SIZE       ((size_t)720896u)               /* 704 KiB -> 0x100000 */
#define ZC_MMU_META_RESERVE    ((size_t)UINT64_C(536870912))   /* 512 MiB out-of-line metadata */
#if defined(__STDC_VERSION__) && __STDC_VERSION__ >= 201112L && !defined(__cplusplus)
_Static_assert(ZC_MMU_META_RESERVE == UINT64_C(0x20000000), "meta reserve bitmask");
#endif

#ifdef __cplusplus
extern "C" {
#endif

#if (defined(_MSC_VER) && !defined(__clang__)) || defined(__cplusplus)
#  define ZC_MMU_ATOMIC_PTR volatile uintptr_t
#  define ZC_MMU_PTR_LOAD(p) (*(p))
#  define ZC_MMU_PTR_STORE(p, v) (*(p) = (v))
#else
#  define ZC_MMU_ATOMIC_PTR _Atomic uintptr_t
#  define ZC_MMU_PTR_LOAD(p) atomic_load_explicit((p), memory_order_relaxed)
#  define ZC_MMU_PTR_STORE(p, v) atomic_store_explicit((p), (v), memory_order_release)
#endif

static ZC_MMU_MAYBE_UNUSED uint8_t *zc_mmu_arena_base_ptr = NULL;
static ZC_MMU_MAYBE_UNUSED uint8_t *zc_mmu_meta_ptr = NULL;
static ZC_MMU_MAYBE_UNUSED uint32_t g_zc_mmu_heap_base = 0u;
static ZC_MMU_MAYBE_UNUSED ZC_MMU_ATOMIC_PTR g_zc_mmu_lo = 0u;
static ZC_MMU_MAYBE_UNUSED ZC_MMU_ATOMIC_PTR g_zc_mmu_hi = 0u;
static ZC_MMU_MAYBE_UNUSED ZC_MMU_ATOMIC_PTR g_zc_mmu_meta_lo = 0u;
static ZC_MMU_MAYBE_UNUSED ZC_MMU_ATOMIC_PTR g_zc_mmu_meta_hi = 0u;

#if defined(_WIN32)
static ZC_MMU_MAYBE_UNUSED int g_zc_mmu_veh_installed = 0;

static ZC_MMU_SLOW_NOINLINE LONG CALLBACK zc_mmu_veh_handler(PEXCEPTION_POINTERS ep) {
    if (ep != NULL && ep->ExceptionRecord != NULL &&
        ep->ExceptionRecord->ExceptionCode == EXCEPTION_ACCESS_VIOLATION &&
        ep->ExceptionRecord->NumberParameters >= 2) {
        uintptr_t addr = (uintptr_t)ep->ExceptionRecord->ExceptionInformation[1];
        uintptr_t lo = ZC_MMU_PTR_LOAD(&g_zc_mmu_lo);
        uintptr_t hi = ZC_MMU_PTR_LOAD(&g_zc_mmu_hi);
        uintptr_t mlo = ZC_MMU_PTR_LOAD(&g_zc_mmu_meta_lo);
        uintptr_t mhi = ZC_MMU_PTR_LOAD(&g_zc_mmu_meta_hi);
        if ((lo != 0u && addr >= lo && addr < hi) || (mlo != 0u && addr >= mlo && addr < mhi)) {
            static const char msg[] = "zclang runtime trap: mmu guard fault\n";
            DWORD written = 0u;
            HANDLE herr = GetStdHandle(STD_ERROR_HANDLE);
            if (herr != NULL && herr != INVALID_HANDLE_VALUE) {
                (void)WriteFile(herr, msg, (DWORD)(sizeof(msg) - 1u), &written, NULL);
            }
            ExitProcess(139u);
        }
    }
    return EXCEPTION_CONTINUE_SEARCH;
}
#else
static ZC_MMU_MAYBE_UNUSED int g_zc_mmu_sig_installed = 0;

static ZC_MMU_SLOW_NOINLINE void zc_mmu_sig_handler(int sig, siginfo_t *si, void *ucontext) {
    (void)ucontext;
    uintptr_t addr = si ? (uintptr_t)si->si_addr : 0u;
    uintptr_t lo = ZC_MMU_PTR_LOAD(&g_zc_mmu_lo);
    uintptr_t hi = ZC_MMU_PTR_LOAD(&g_zc_mmu_hi);
    uintptr_t mlo = ZC_MMU_PTR_LOAD(&g_zc_mmu_meta_lo);
    uintptr_t mhi = ZC_MMU_PTR_LOAD(&g_zc_mmu_meta_hi);
    if ((lo != 0u && addr >= lo && addr < hi) || (mlo != 0u && addr >= mlo && addr < mhi)) {
        static const char msg[] = "zclang runtime trap: mmu guard fault\n";
        ssize_t w = write(STDERR_FILENO, msg, sizeof(msg) - 1u);
        if (w < 0) {
        }
        _exit(139);
    }
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = SIG_DFL;
    sigemptyset(&sa.sa_mask);
    sigaction(sig, &sa, NULL);
    raise(sig);
}
#endif

static ZC_MMU_MAYBE_UNUSED ZC_MMU_COLD_NORETURN void zc_mmu_arena_fail(const char *msg) {
#if defined(_WIN32)
    if (msg != NULL) {
        DWORD len = (DWORD)strlen(msg);
        DWORD written = 0u;
        HANDLE herr = GetStdHandle(STD_ERROR_HANDLE);
        if (herr != NULL && herr != INVALID_HANDLE_VALUE) {
            (void)WriteFile(herr, msg, len, &written, NULL);
        }
    }
    ExitProcess(134u);
#else
    if (msg != NULL) {
        ssize_t w = write(STDERR_FILENO, msg, strlen(msg));
        if (w < 0) {
        }
    }
    _exit(134);
#endif
}

static ZC_MMU_MAYBE_UNUSED ZC_MMU_COLD_NORETURN void zc_mmu_trap(void) {
    zc_mmu_arena_fail("zclang runtime trap: flat runtime guard fault\n");
}

static ZC_MMU_MAYBE_UNUSED ZC_MMU_COLD_NOINLINE void zc_mmu_arena_close(void) {
    if (zc_mmu_arena_base_ptr == NULL && zc_mmu_meta_ptr == NULL) {
        return;
    }
    uint8_t *base = zc_mmu_arena_base_ptr;
    uint8_t *meta = zc_mmu_meta_ptr;
    uint8_t *raw = base ? (base - ZC_MMU_UNDERFLOW_GUARD) : NULL;
    ZC_MMU_SIGNAL_FENCE();
    zc_mmu_arena_base_ptr = NULL;
    zc_mmu_meta_ptr = NULL;
    g_zc_mmu_heap_base = 0u;
    ZC_MMU_PTR_STORE(&g_zc_mmu_lo, 0u);
    ZC_MMU_PTR_STORE(&g_zc_mmu_hi, 0u);
    ZC_MMU_PTR_STORE(&g_zc_mmu_meta_lo, 0u);
    ZC_MMU_PTR_STORE(&g_zc_mmu_meta_hi, 0u);
    ZC_MMU_SIGNAL_FENCE();
#if defined(_WIN32)
    if (meta != NULL) { (void)VirtualFree(meta, 0u, MEM_RELEASE); }
    if (raw != NULL) { (void)VirtualFree(raw, 0u, MEM_RELEASE); }
#else
    if (meta != NULL) { (void)munmap(meta, ZC_MMU_META_RESERVE); }
    if (raw != NULL) { (void)munmap(raw, ZC_MMU_TOTAL_RESERVE); }
#endif
}

static ZC_MMU_MAYBE_UNUSED ZC_MMU_COLD_NOINLINE void zc_mmu_arena_init_sized(uint32_t stack_bytes, uint32_t heap_bytes) {
    if (zc_mmu_arena_base_ptr != NULL || zc_mmu_meta_ptr != NULL) {
        zc_mmu_arena_close();
    }
    if (stack_bytes < 65536u || (heap_bytes != 0u && heap_bytes < 65536u) ||
        (stack_bytes & 0xFFFFu) != 0u || (heap_bytes & 0xFFFFu) != 0u ||
        (size_t)heap_bytes > ZC_MMU_META_RESERVE) {
        zc_mmu_arena_fail("zclang runtime trap: invalid mmu arena section sizes\n");
    }
    uint64_t heap_base64 = (uint64_t)ZC_MMU_STACK_BASE + (uint64_t)stack_bytes + (uint64_t)65536u;
    if (heap_base64 + (uint64_t)heap_bytes > UINT64_C(0xFFFF0000)) {
        zc_mmu_arena_fail("zclang runtime trap: mmu arena exceeds 4 GiB reservation\n");
    }
    size_t heap_base = (size_t)heap_base64;
#if defined(_WIN32)
    SYSTEM_INFO si;
    GetSystemInfo(&si);
    size_t pgsz = (size_t)si.dwPageSize;
    if (pgsz == 0u || pgsz > ZC_MMU_STACK_BASE || (ZC_MMU_STACK_BASE % pgsz) != 0u) {
        zc_mmu_arena_fail("zclang runtime trap: unsupported page size for mmu arena\n");
    }
    if (!g_zc_mmu_veh_installed) {
        (void)AddVectoredExceptionHandler(1u, zc_mmu_veh_handler);
        g_zc_mmu_veh_installed = 1;
    }
    void *p = VirtualAlloc(NULL, ZC_MMU_TOTAL_RESERVE, MEM_RESERVE, PAGE_NOACCESS);
    if (p == NULL) {
        zc_mmu_arena_fail("zclang runtime trap: mmu VirtualAlloc reserve failed\n");
    }
    void *mp = NULL;
    if (heap_bytes > 0u) {
        mp = VirtualAlloc(NULL, ZC_MMU_META_RESERVE, MEM_RESERVE, PAGE_NOACCESS);
        if (mp == NULL) {
            (void)VirtualFree(p, 0u, MEM_RELEASE);
            zc_mmu_arena_fail("zclang runtime trap: mmu metadata VirtualAlloc reserve failed\n");
        }
    }
    uint8_t *raw = (uint8_t *)p;
    uint8_t *base = raw + ZC_MMU_UNDERFLOW_GUARD;
    uint8_t *meta = (uint8_t *)mp;
    if (VirtualAlloc(base + ZC_MMU_STACK_BASE, (size_t)stack_bytes, MEM_COMMIT, PAGE_READWRITE) == NULL ||
        (heap_bytes > 0u &&
         (VirtualAlloc(base + heap_base, (size_t)heap_bytes, MEM_COMMIT, PAGE_READWRITE) == NULL ||
          VirtualAlloc(meta, (size_t)heap_bytes, MEM_COMMIT, PAGE_READWRITE) == NULL))) {
        if (meta != NULL) { (void)VirtualFree(meta, 0u, MEM_RELEASE); }
        (void)VirtualFree(raw, 0u, MEM_RELEASE);
        zc_mmu_arena_fail("zclang runtime trap: mmu VirtualAlloc commit failed\n");
    }
    g_zc_mmu_heap_base = (uint32_t)heap_base;
    ZC_MMU_PTR_STORE(&g_zc_mmu_lo, (uintptr_t)raw);
    ZC_MMU_PTR_STORE(&g_zc_mmu_hi, (uintptr_t)raw + ZC_MMU_TOTAL_RESERVE);
    ZC_MMU_PTR_STORE(&g_zc_mmu_meta_lo, meta ? (uintptr_t)meta : 0u);
    ZC_MMU_PTR_STORE(&g_zc_mmu_meta_hi, meta ? ((uintptr_t)meta + ZC_MMU_META_RESERVE) : 0u);
    zc_mmu_arena_base_ptr = base;
    zc_mmu_meta_ptr = meta;
    ZC_MMU_SIGNAL_FENCE();
#else
    long raw_pgsz = sysconf(_SC_PAGESIZE);
    if (raw_pgsz <= 0) {
        zc_mmu_arena_fail("zclang runtime trap: sysconf(_SC_PAGESIZE) failed\n");
    }
    size_t pgsz = (size_t)raw_pgsz;
    if (pgsz > ZC_MMU_STACK_BASE || (ZC_MMU_STACK_BASE % pgsz) != 0u) {
        zc_mmu_arena_fail("zclang runtime trap: unsupported page size for mmu arena\n");
    }
    if (!g_zc_mmu_sig_installed) {
        struct sigaction sa;
        memset(&sa, 0, sizeof(sa));
        sa.sa_sigaction = zc_mmu_sig_handler;
        sa.sa_flags = SA_SIGINFO;
        sigemptyset(&sa.sa_mask);
        (void)sigaction(SIGSEGV, &sa, NULL);
        (void)sigaction(SIGBUS, &sa, NULL);
        g_zc_mmu_sig_installed = 1;
    }
    void *p = mmap(
        NULL,
        ZC_MMU_TOTAL_RESERVE,
        PROT_NONE,
        MAP_PRIVATE | ZC_MMU_MAP_ANON | ZC_MMU_MAP_NORESERVE,
        -1,
        0
    );
    if (p == MAP_FAILED) {
        zc_mmu_arena_fail("zclang runtime trap: mmu mmap reserve failed\n");
    }
    void *mp = NULL;
    if (heap_bytes > 0u) {
        mp = mmap(
            NULL,
            ZC_MMU_META_RESERVE,
            PROT_NONE,
            MAP_PRIVATE | ZC_MMU_MAP_ANON | ZC_MMU_MAP_NORESERVE,
            -1,
            0
        );
        if (mp == MAP_FAILED) {
            (void)munmap(p, ZC_MMU_TOTAL_RESERVE);
            zc_mmu_arena_fail("zclang runtime trap: mmu metadata mmap reserve failed\n");
        }
    }
    uint8_t *raw = (uint8_t *)p;
    uint8_t *base = raw + ZC_MMU_UNDERFLOW_GUARD;
    uint8_t *meta = (uint8_t *)mp;
    if (mprotect(base + ZC_MMU_STACK_BASE, (size_t)stack_bytes, PROT_READ | PROT_WRITE) != 0 ||
        (heap_bytes > 0u &&
         (mprotect(base + heap_base, (size_t)heap_bytes, PROT_READ | PROT_WRITE) != 0 ||
          mprotect(meta, (size_t)heap_bytes, PROT_READ | PROT_WRITE) != 0))) {
        if (meta != NULL) { (void)munmap(meta, ZC_MMU_META_RESERVE); }
        (void)munmap(raw, ZC_MMU_TOTAL_RESERVE);
        zc_mmu_arena_fail("zclang runtime trap: mmu mprotect commit failed\n");
    }
    g_zc_mmu_heap_base = (uint32_t)heap_base;
    ZC_MMU_PTR_STORE(&g_zc_mmu_lo, (uintptr_t)raw);
    ZC_MMU_PTR_STORE(&g_zc_mmu_hi, (uintptr_t)raw + ZC_MMU_TOTAL_RESERVE);
    ZC_MMU_PTR_STORE(&g_zc_mmu_meta_lo, meta ? (uintptr_t)meta : 0u);
    ZC_MMU_PTR_STORE(&g_zc_mmu_meta_hi, meta ? ((uintptr_t)meta + ZC_MMU_META_RESERVE) : 0u);
    zc_mmu_arena_base_ptr = base;
    zc_mmu_meta_ptr = meta;
    ZC_MMU_SIGNAL_FENCE();
#endif
}

static ZC_MMU_MAYBE_UNUSED ZC_MMU_COLD_NOINLINE void zc_mmu_arena_init(void) {
    zc_mmu_arena_init_sized((uint32_t)ZC_MMU_STACK_SIZE, (uint32_t)ZC_MMU_HEAP_SIZE);
}

static ZC_MMU_MAYBE_UNUSED ZC_MMU_COLD_NOINLINE uint32_t zc_mmu_arena_grow_heap(uint32_t cur_end, uint32_t new_end) {
    if (zc_mmu_arena_base_ptr == NULL || zc_mmu_meta_ptr == NULL ||
        new_end <= cur_end || cur_end < g_zc_mmu_heap_base ||
        (cur_end & 0xFFFFu) != 0u || (new_end & 0xFFFFu) != 0u ||
        (uint64_t)new_end > UINT64_C(0xFFFF0000) ||
        (size_t)(new_end - g_zc_mmu_heap_base) > ZC_MMU_META_RESERVE) {
        return 0u;
    }
    size_t mcur = (size_t)(cur_end - g_zc_mmu_heap_base);
    size_t delta = (size_t)(new_end - cur_end);
#if defined(_WIN32)
    return (VirtualAlloc(zc_mmu_arena_base_ptr + (size_t)cur_end, delta, MEM_COMMIT, PAGE_READWRITE) != NULL &&
            VirtualAlloc(zc_mmu_meta_ptr + mcur, delta, MEM_COMMIT, PAGE_READWRITE) != NULL)
               ? 1u
               : 0u;
#else
    return (mprotect(zc_mmu_arena_base_ptr + (size_t)cur_end, delta, PROT_READ | PROT_WRITE) == 0 &&
            mprotect(zc_mmu_meta_ptr + mcur, delta, PROT_READ | PROT_WRITE) == 0)
               ? 1u
               : 0u;
#endif
}

/* Zero-branch Data Plane accessors (u32 offset bounded to [0, 4 GiB - 1]). */

#ifndef ZC_MMU_ALWAYS_INLINE
#  if defined(__GNUC__) || defined(__clang__)
#    define ZC_MMU_ALWAYS_INLINE static inline __attribute__((always_inline))
#  elif defined(_MSC_VER)
#    define ZC_MMU_ALWAYS_INLINE static __forceinline
#  else
#    define ZC_MMU_ALWAYS_INLINE static inline
#  endif
#endif

ZC_MMU_ALWAYS_INLINE uint8_t zc_mmu_ld_u8(const uint8_t * ZC_RESTRICT b, uint32_t off) {
    return b[(uint64_t)off];
}

ZC_MMU_ALWAYS_INLINE uint16_t zc_mmu_ld_u16(const uint8_t * ZC_RESTRICT b, uint32_t off) {
    uint16_t v;
    memcpy(&v, b + (uint64_t)off, sizeof(v));
    return v;
}

ZC_MMU_ALWAYS_INLINE uint32_t zc_mmu_ld_u32(const uint8_t * ZC_RESTRICT b, uint32_t off) {
    uint32_t v;
    memcpy(&v, b + (uint64_t)off, sizeof(v));
    return v;
}

ZC_MMU_ALWAYS_INLINE uint64_t zc_mmu_ld_u64(const uint8_t * ZC_RESTRICT b, uint32_t off) {
    uint64_t v;
    memcpy(&v, b + (uint64_t)off, sizeof(v));
    return v;
}

ZC_MMU_ALWAYS_INLINE void zc_mmu_st_u8(uint8_t * ZC_RESTRICT b, uint32_t off, uint8_t v) {
    b[(uint64_t)off] = v;
}

ZC_MMU_ALWAYS_INLINE void zc_mmu_st_u16(uint8_t * ZC_RESTRICT b, uint32_t off, uint16_t v) {
    memcpy(b + (uint64_t)off, &v, sizeof(v));
}

ZC_MMU_ALWAYS_INLINE void zc_mmu_st_u32(uint8_t * ZC_RESTRICT b, uint32_t off, uint32_t v) {
    memcpy(b + (uint64_t)off, &v, sizeof(v));
}

ZC_MMU_ALWAYS_INLINE void zc_mmu_st_u64(uint8_t * ZC_RESTRICT b, uint32_t off, uint64_t v) {
    memcpy(b + (uint64_t)off, &v, sizeof(v));
}

ZC_MMU_ALWAYS_INLINE uint8_t zc_mmu_ld_u8_off(const uint8_t * ZC_RESTRICT b, uint32_t off, int32_t disp) {
    return b[(ptrdiff_t)(uint64_t)off + (ptrdiff_t)disp];
}

ZC_MMU_ALWAYS_INLINE uint16_t zc_mmu_ld_u16_off(const uint8_t * ZC_RESTRICT b, uint32_t off, int32_t disp) {
    uint16_t v;
    memcpy(&v, b + ((ptrdiff_t)(uint64_t)off + (ptrdiff_t)disp), sizeof(v));
    return v;
}

ZC_MMU_ALWAYS_INLINE uint32_t zc_mmu_ld_u32_off(const uint8_t * ZC_RESTRICT b, uint32_t off, int32_t disp) {
    uint32_t v;
    memcpy(&v, b + ((ptrdiff_t)(uint64_t)off + (ptrdiff_t)disp), sizeof(v));
    return v;
}

ZC_MMU_ALWAYS_INLINE uint64_t zc_mmu_ld_u64_off(const uint8_t * ZC_RESTRICT b, uint32_t off, int32_t disp) {
    uint64_t v;
    memcpy(&v, b + ((ptrdiff_t)(uint64_t)off + (ptrdiff_t)disp), sizeof(v));
    return v;
}

ZC_MMU_ALWAYS_INLINE void zc_mmu_st_u8_off(uint8_t * ZC_RESTRICT b, uint32_t off, int32_t disp, uint8_t v) {
    b[(ptrdiff_t)(uint64_t)off + (ptrdiff_t)disp] = v;
}

ZC_MMU_ALWAYS_INLINE void zc_mmu_st_u16_off(uint8_t * ZC_RESTRICT b, uint32_t off, int32_t disp, uint16_t v) {
    memcpy(b + ((ptrdiff_t)(uint64_t)off + (ptrdiff_t)disp), &v, sizeof(v));
}

ZC_MMU_ALWAYS_INLINE void zc_mmu_st_u32_off(uint8_t * ZC_RESTRICT b, uint32_t off, int32_t disp, uint32_t v) {
    memcpy(b + ((ptrdiff_t)(uint64_t)off + (ptrdiff_t)disp), &v, sizeof(v));
}

ZC_MMU_ALWAYS_INLINE void zc_mmu_st_u64_off(uint8_t * ZC_RESTRICT b, uint32_t off, int32_t disp, uint64_t v) {
    memcpy(b + ((ptrdiff_t)(uint64_t)off + (ptrdiff_t)disp), &v, sizeof(v));
}

ZC_MMU_ALWAYS_INLINE float zc_mmu_ld_f32(const uint8_t * ZC_RESTRICT b, uint32_t off) {
    float v;
    memcpy(&v, b + (uint64_t)off, sizeof(v));
    return v;
}

ZC_MMU_ALWAYS_INLINE double zc_mmu_ld_f64(const uint8_t * ZC_RESTRICT b, uint32_t off) {
    double v;
    memcpy(&v, b + (uint64_t)off, sizeof(v));
    return v;
}

ZC_MMU_ALWAYS_INLINE void zc_mmu_st_f32(uint8_t * ZC_RESTRICT b, uint32_t off, float v) {
    memcpy(b + (uint64_t)off, &v, sizeof(v));
}

ZC_MMU_ALWAYS_INLINE void zc_mmu_st_f64(uint8_t * ZC_RESTRICT b, uint32_t off, double v) {
    memcpy(b + (uint64_t)off, &v, sizeof(v));
}

ZC_MMU_ALWAYS_INLINE float zc_mmu_ld_f32_off(const uint8_t * ZC_RESTRICT b, uint32_t off, int32_t disp) {
    float v;
    memcpy(&v, b + ((ptrdiff_t)(uint64_t)off + (ptrdiff_t)disp), sizeof(v));
    return v;
}

ZC_MMU_ALWAYS_INLINE double zc_mmu_ld_f64_off(const uint8_t * ZC_RESTRICT b, uint32_t off, int32_t disp) {
    double v;
    memcpy(&v, b + ((ptrdiff_t)(uint64_t)off + (ptrdiff_t)disp), sizeof(v));
    return v;
}

ZC_MMU_ALWAYS_INLINE void zc_mmu_st_f32_off(uint8_t * ZC_RESTRICT b, uint32_t off, int32_t disp, float v) {
    memcpy(b + ((ptrdiff_t)(uint64_t)off + (ptrdiff_t)disp), &v, sizeof(v));
}

ZC_MMU_ALWAYS_INLINE void zc_mmu_st_f64_off(uint8_t * ZC_RESTRICT b, uint32_t off, int32_t disp, double v) {
    memcpy(b + ((ptrdiff_t)(uint64_t)off + (ptrdiff_t)disp), &v, sizeof(v));
}

ZC_MMU_ALWAYS_INLINE uint16_t zc_mmu_ld_u16_ptr(const uint8_t *p) {
    uint16_t v;
    memcpy(&v, p, sizeof(v));
    return v;
}

ZC_MMU_ALWAYS_INLINE uint32_t zc_mmu_ld_u32_ptr(const uint8_t *p) {
    uint32_t v;
    memcpy(&v, p, sizeof(v));
    return v;
}

ZC_MMU_ALWAYS_INLINE uint64_t zc_mmu_ld_u64_ptr(const uint8_t *p) {
    uint64_t v;
    memcpy(&v, p, sizeof(v));
    return v;
}

ZC_MMU_ALWAYS_INLINE float zc_mmu_ld_f32_ptr(const uint8_t *p) {
    float v;
    memcpy(&v, p, sizeof(v));
    return v;
}

ZC_MMU_ALWAYS_INLINE double zc_mmu_ld_f64_ptr(const uint8_t *p) {
    double v;
    memcpy(&v, p, sizeof(v));
    return v;
}

ZC_MMU_ALWAYS_INLINE void zc_mmu_st_u16_ptr(uint8_t *p, uint16_t v) {
    memcpy(p, &v, sizeof(v));
}

ZC_MMU_ALWAYS_INLINE void zc_mmu_st_u32_ptr(uint8_t *p, uint32_t v) {
    memcpy(p, &v, sizeof(v));
}

ZC_MMU_ALWAYS_INLINE void zc_mmu_st_u64_ptr(uint8_t *p, uint64_t v) {
    memcpy(p, &v, sizeof(v));
}

ZC_MMU_ALWAYS_INLINE void zc_mmu_st_f32_ptr(uint8_t *p, float v) {
    memcpy(p, &v, sizeof(v));
}

ZC_MMU_ALWAYS_INLINE void zc_mmu_st_f64_ptr(uint8_t *p, double v) {
    memcpy(p, &v, sizeof(v));
}

static ZC_MMU_MAYBE_UNUSED ZC_MMU_COLD_NOINLINE void zc_mmu_memset_large(uint8_t *p, uint8_t val, size_t n) {
    memset(p, (int)val, n);
}

ZC_MMU_ALWAYS_INLINE void zc_mmu_memcpy(uint8_t * ZC_RESTRICT b, uint32_t dst, uint32_t src, uint64_t n) {
    if (n == 0u) {
        return;
    }
    if (ZC_MMU_UNLIKELY(n > (uint64_t)ZC_MMU_RESERVE_SIZE - (uint64_t)dst ||
        n > (uint64_t)ZC_MMU_RESERVE_SIZE - (uint64_t)src)) {
        zc_mmu_trap();
    }
#if defined(__GNUC__) || defined(__clang__)
    if (__builtin_constant_p(n)) {
        const uint8_t *s = b + (uint64_t)src;
        uint8_t *d = b + (uint64_t)dst;
        if (n == 8u) {
            uint64_t t0;
            memcpy(&t0, s, 8u);
            memcpy(d, &t0, 8u);
            return;
        }
        if (n == 16u) {
            uint64_t t0, t1;
            memcpy(&t0, s, 8u);
            memcpy(&t1, s + 8u, 8u);
            memcpy(d, &t0, 8u);
            memcpy(d + 8u, &t1, 8u);
            return;
        }
        if (n == 12u) {
            uint64_t t0;
            uint32_t t1;
            memcpy(&t0, s, 8u);
            memcpy(&t1, s + 8u, 4u);
            memcpy(d, &t0, 8u);
            memcpy(d + 8u, &t1, 4u);
            return;
        }
        if (n == 24u) {
            uint64_t t0, t1, t2;
            memcpy(&t0, s, 8u);
            memcpy(&t1, s + 8u, 8u);
            memcpy(&t2, s + 16u, 8u);
            memcpy(d, &t0, 8u);
            memcpy(d + 8u, &t1, 8u);
            memcpy(d + 16u, &t2, 8u);
            return;
        }
        if (n == 32u) {
            uint64_t t0, t1, t2, t3;
            memcpy(&t0, s, 8u);
            memcpy(&t1, s + 8u, 8u);
            memcpy(&t2, s + 16u, 8u);
            memcpy(&t3, s + 24u, 8u);
            memcpy(d, &t0, 8u);
            memcpy(d + 8u, &t1, 8u);
            memcpy(d + 16u, &t2, 8u);
            memcpy(d + 24u, &t3, 8u);
            return;
        }
        if (n == 4u) {
            uint32_t t0;
            memcpy(&t0, s, 4u);
            memcpy(d, &t0, 4u);
            return;
        }
        if (n == 2u) {
            uint16_t t0;
            memcpy(&t0, s, 2u);
            memcpy(d, &t0, 2u);
            return;
        }
        if (n == 1u) {
            d[0] = s[0];
            return;
        }
    }
#endif
    if (dst == src) {
        return;
    }
    if (ZC_MMU_LIKELY((uint64_t)dst + n <= (uint64_t)src || (uint64_t)src + n <= (uint64_t)dst)) {
        uint8_t *d = b + (uint64_t)dst;
        const uint8_t *s = b + (uint64_t)src;
        if (n <= 16u) {
            if (n >= 8u) { memcpy(d, s, 8u); memcpy(d + n - 8u, s + n - 8u, 8u); }
            else if (n >= 4u) { memcpy(d, s, 4u); memcpy(d + n - 4u, s + n - 4u, 4u); }
            else if (n >= 2u) { memcpy(d, s, 2u); d[n - 1u] = s[n - 1u]; }
            else { d[0] = s[0]; }
            return;
        }
        if (n <= 32u) {
            memcpy(d, s, 16u);
            memcpy(d + n - 16u, s + n - 16u, 16u);
            return;
        }
        memcpy(d, s, (size_t)n);
    } else {
        memmove(b + (uint64_t)dst, b + (uint64_t)src, (size_t)n);
    }
}

static ZC_MMU_MAYBE_UNUSED ZC_MMU_COLD_NOINLINE void zc_mmu_bytecopy_overlap(uint8_t *d, const uint8_t *s, size_t total) {
    if (d > s) {
        size_t off = (size_t)(d - s);
        if (off == 1u) {
            memset(d, s[0], total);
            return;
        }
        if (off < 16u && total >= 32u) {
            for (size_t k = 0u; k < off; k++) {
                d[k] = s[k];
            }
            size_t period = off;
            while (period < 16u) {
                memcpy(d + period, d, period);
                period <<= 1;
            }
            size_t i = period;
            for (; i + 16u <= total; i += 16u) {
                memcpy(d + i, d + i - period, 16u);
            }
            for (; i < total; i++) {
                d[i] = d[i - period];
            }
            return;
        }
        if (off >= 16u) {
            size_t i = 0u;
            for (; i + 16u <= total; i += 16u) {
                memcpy(d + i, s + i, 16u);
            }
            for (; i < total; i++) {
                d[i] = s[i];
            }
            return;
        }
    }
    for (size_t i = 0u; i < total; i++) {
        d[i] = s[i];
    }
}

ZC_MMU_ALWAYS_INLINE void zc_mmu_bytecopy(uint8_t * ZC_RESTRICT b, uint32_t dst, uint32_t src, uint64_t n) {
    if (n == 0u) {
        return;
    }
    if (ZC_MMU_UNLIKELY(n > UINT64_C(0xFFFFFFFF) ||
        n > (uint64_t)ZC_MMU_RESERVE_SIZE - (uint64_t)dst ||
        n > (uint64_t)ZC_MMU_RESERVE_SIZE - (uint64_t)src)) {
        zc_mmu_trap();
    }
    if (dst == src) {
        return;
    }
    uint8_t *d = b + (uint64_t)dst;
    const uint8_t *s = b + (uint64_t)src;
    size_t total = (size_t)n;
    if (ZC_MMU_LIKELY((uint64_t)dst + n <= (uint64_t)src || (uint64_t)src + n <= (uint64_t)dst)) {
        if (total <= 16u) {
            if (total >= 8u) { memcpy(d, s, 8u); memcpy(d + total - 8u, s + total - 8u, 8u); }
            else if (total >= 4u) { memcpy(d, s, 4u); memcpy(d + total - 4u, s + total - 4u, 4u); }
            else if (total >= 2u) { memcpy(d, s, 2u); d[total - 1u] = s[total - 1u]; }
            else { d[0] = s[0]; }
            return;
        }
        if (total <= 32u) {
            memcpy(d, s, 16u);
            memcpy(d + total - 16u, s + total - 16u, 16u);
            return;
        }
        memcpy(d, s, total);
    } else {
        zc_mmu_bytecopy_overlap(d, s, total);
    }
}

ZC_MMU_ALWAYS_INLINE void zc_mmu_memmove(uint8_t * ZC_RESTRICT b, uint32_t dst, uint32_t src, uint64_t n) {
    if (n == 0u) {
        return;
    }
    if (ZC_MMU_UNLIKELY(n > (uint64_t)ZC_MMU_RESERVE_SIZE - (uint64_t)dst ||
        n > (uint64_t)ZC_MMU_RESERVE_SIZE - (uint64_t)src)) {
        zc_mmu_trap();
    }
    if (dst == src) {
        return;
    }
    memmove(b + (uint64_t)dst, b + (uint64_t)src, (size_t)n);
}

ZC_MMU_ALWAYS_INLINE void zc_mmu_memset(uint8_t * ZC_RESTRICT b, uint32_t dst, uint8_t val, uint64_t n) {
    if (n == 0u) {
        return;
    }
    if (ZC_MMU_UNLIKELY(n > (uint64_t)ZC_MMU_RESERVE_SIZE - (uint64_t)dst)) {
        zc_mmu_trap();
    }
    uint8_t *p = b + (uint64_t)dst;
#if defined(__GNUC__) || defined(__clang__)
#  if defined(ZC_MMU_HAS_AVX2)
    if (__builtin_constant_p(n) && val == 0u && n >= 32u && n <= 256u) {
        __m256i z = _mm256_setzero_si256();
        memcpy(p, &z, 32u);
        if (n >= 64u)  { memcpy(p + 32u,  &z, 32u); }
        if (n >= 96u)  { memcpy(p + 64u,  &z, 32u); }
        if (n >= 128u) { memcpy(p + 96u,  &z, 32u); }
        if (n >= 160u) { memcpy(p + 128u, &z, 32u); }
        if (n >= 192u) { memcpy(p + 160u, &z, 32u); }
        if (n >= 224u) { memcpy(p + 192u, &z, 32u); }
        if (n == 256u) { memcpy(p + 224u, &z, 32u); }
        if ((n & 31u) != 0u) { memcpy(p + (n - 32u), &z, 32u); }
        return;
    }
#  endif
    if (__builtin_constant_p(n) && (n <= 32u || (val == 0u && n <= 128u))) {
        memset(p, (int)val, (size_t)n);
        return;
    }
#endif
    if (val == 0u) {
#if defined(__GNUC__) || defined(__clang__)
        if (!__builtin_constant_p(n)) {
            if (n == 32u) { memset(p, 0, 32u); return; }
            if (n == 16u) { memset(p, 0, 16u); return; }
            if (n == 48u) { memset(p, 0, 48u); return; }
            if (n == 64u) { memset(p, 0, 64u); return; }
            if (n == 96u) { memset(p, 0, 96u); return; }
            if (n == 128u) { memset(p, 0, 128u); return; }
        }
#else
        if (n == 32u) { memset(p, 0, 32u); return; }
        if (n == 16u) { memset(p, 0, 16u); return; }
        if (n == 48u) { memset(p, 0, 48u); return; }
        if (n == 64u) { memset(p, 0, 64u); return; }
        if (n == 96u) { memset(p, 0, 96u); return; }
        if (n == 128u) { memset(p, 0, 128u); return; }
#endif
    }
    zc_mmu_memset_large(p, val, (size_t)n);
}

ZC_MMU_ALWAYS_INLINE int32_t zc_mmu_memcmp(const uint8_t * ZC_RESTRICT b, uint32_t a, uint32_t c, uint64_t n) {
    if (n == 0u) {
        return 0;
    }
    if (ZC_MMU_UNLIKELY(n > (uint64_t)ZC_MMU_RESERVE_SIZE - (uint64_t)a ||
        n > (uint64_t)ZC_MMU_RESERVE_SIZE - (uint64_t)c)) {
        zc_mmu_trap();
    }
    return (int32_t)memcmp(b + (uint64_t)a, b + (uint64_t)c, (size_t)n);
}

ZC_MMU_ALWAYS_INLINE uint32_t zc_mmu_match_u8(const uint8_t * ZC_RESTRICT m, uint32_t a, uint32_t b, uint32_t lim) {
    if (a >= lim) {
        return 0u;
    }
    uint32_t rem = lim - a;
    uint32_t i = 0u;
#if (defined(__GNUC__) || defined(__clang__)) && defined(__BYTE_ORDER__) && (__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__)
    uint32_t rem_a = 65536u - (a & 65535u);
    uint32_t rem_b = 65536u - (b & 65535u);
    uint32_t max_w = rem < rem_a ? rem : rem_a;
    if (rem_b < max_w) {
        max_w = rem_b;
    }
    uint32_t wend = max_w & ~7u;
    const uint8_t *pa = m + (uint64_t)a;
    const uint8_t *pb = m + (uint64_t)b;
    while (i < wend) {
        uint64_t w1, w2;
        memcpy(&w1, pa + i, 8u);
        memcpy(&w2, pb + i, 8u);
        uint64_t diff = w1 ^ w2;
        if (diff != 0u) {
            return i + (uint32_t)(__builtin_ctzll(diff) >> 3);
        }
        i += 8u;
    }
#endif
    while (i < rem && m[(uint64_t)a + (uint64_t)i] == m[(uint64_t)b + (uint64_t)i]) {
        i++;
    }
    return i;
}

ZC_MMU_ALWAYS_INLINE uint32_t zc_mmu_meta_ld_u32(uint32_t off) {
    const uint8_t *mp = zc_mmu_meta_ptr;
    if (ZC_MMU_UNLIKELY(mp == NULL || (off & 0xE0000003u) != 0u)) {
        zc_mmu_trap();
    }
    uint32_t v;
    memcpy(&v, mp + (uint64_t)off, sizeof(v));
    return v;
}

ZC_MMU_ALWAYS_INLINE void zc_mmu_meta_st_u32(uint32_t off, uint32_t val) {
    uint8_t *mp = zc_mmu_meta_ptr;
    if (ZC_MMU_UNLIKELY(mp == NULL || (off & 0xE0000003u) != 0u)) {
        zc_mmu_trap();
    }
    memcpy(mp + (uint64_t)off, &val, sizeof(val));
}

static ZC_MMU_MAYBE_UNUSED ZC_MMU_COLD_NOINLINE uint32_t zc_mmu_check_zero_slow(const uint8_t *p, uint64_t n) {
    if (n == 0u) {
        return 1u;
    }
#if defined(ZC_MMU_HAS_AVX2)
    if (n >= 32u) {
        __m256i acc0 = _mm256_setzero_si256();
        __m256i acc1 = _mm256_setzero_si256();
        uint64_t i = 0u;
        for (; i + 128u <= n; i += 128u) {
            __m256i v0, v1, v2, v3;
            memcpy(&v0, p + i, 32u);
            memcpy(&v1, p + i + 32u, 32u);
            memcpy(&v2, p + i + 64u, 32u);
            memcpy(&v3, p + i + 96u, 32u);
            acc0 = _mm256_or_si256(acc0, _mm256_or_si256(v0, v1));
            acc1 = _mm256_or_si256(acc1, _mm256_or_si256(v2, v3));
        }
        for (; i + 32u <= n; i += 32u) {
            __m256i v0;
            memcpy(&v0, p + i, 32u);
            acc0 = _mm256_or_si256(acc0, v0);
        }
        if (i < n) {
            __m256i vt;
            memcpy(&vt, p + (n - 32u), 32u);
            acc0 = _mm256_or_si256(acc0, vt);
        }
        __m256i acc = _mm256_or_si256(acc0, acc1);
        return _mm256_testz_si256(acc, acc) ? 1u : 0u;
    }
    if (n >= 16u) {
        __m128i v0, v1;
        memcpy(&v0, p, 16u);
        memcpy(&v1, p + (n - 16u), 16u);
        __m128i acc = _mm_or_si128(v0, v1);
        return _mm_testz_si128(acc, acc) ? 1u : 0u;
    }
#elif defined(ZC_MMU_HAS_SSE2)
    if (n >= 16u) {
        __m128i acc0 = _mm_setzero_si128();
        __m128i acc1 = _mm_setzero_si128();
        uint64_t i = 0u;
        for (; i + 64u <= n; i += 64u) {
            __m128i v0, v1, v2, v3;
            memcpy(&v0, p + i, 16u);
            memcpy(&v1, p + i + 16u, 16u);
            memcpy(&v2, p + i + 32u, 16u);
            memcpy(&v3, p + i + 48u, 16u);
            acc0 = _mm_or_si128(acc0, _mm_or_si128(v0, v1));
            acc1 = _mm_or_si128(acc1, _mm_or_si128(v2, v3));
        }
        for (; i + 16u <= n; i += 16u) {
            __m128i v0;
            memcpy(&v0, p + i, 16u);
            acc0 = _mm_or_si128(acc0, v0);
        }
        if (i < n) {
            __m128i vt;
            memcpy(&vt, p + (n - 16u), 16u);
            acc0 = _mm_or_si128(acc0, vt);
        }
        __m128i acc = _mm_or_si128(acc0, acc1);
        return _mm_movemask_epi8(_mm_cmpeq_epi8(acc, _mm_setzero_si128())) == 0xFFFF ? 1u : 0u;
    }
#elif defined(ZC_MMU_HAS_NEON)
    if (n >= 16u) {
        uint8x16_t acc0 = vdupq_n_u8(0);
        uint8x16_t acc1 = vdupq_n_u8(0);
        uint64_t i = 0u;
        for (; i + 64u <= n; i += 64u) {
            uint8x16_t v0, v1, v2, v3;
            memcpy(&v0, p + i, 16u);
            memcpy(&v1, p + i + 16u, 16u);
            memcpy(&v2, p + i + 32u, 16u);
            memcpy(&v3, p + i + 48u, 16u);
            acc0 = vorrq_u8(acc0, vorrq_u8(v0, v1));
            acc1 = vorrq_u8(acc1, vorrq_u8(v2, v3));
        }
        for (; i + 16u <= n; i += 16u) {
            uint8x16_t v0;
            memcpy(&v0, p + i, 16u);
            acc0 = vorrq_u8(acc0, v0);
        }
        if (i < n) {
            uint8x16_t vt;
            memcpy(&vt, p + (n - 16u), 16u);
            acc0 = vorrq_u8(acc0, vt);
        }
        uint64x2_t acc64 = vreinterpretq_u64_u8(vorrq_u8(acc0, acc1));
        return (vgetq_lane_u64(acc64, 0) | vgetq_lane_u64(acc64, 1)) == 0u ? 1u : 0u;
    }
#else
    if (n >= 32u) {
        uint64_t acc0 = 0u, acc1 = 0u;
        uint64_t i = 0u;
        for (; i + 32u <= n; i += 32u) {
            uint64_t w0, w1, w2, w3;
            memcpy(&w0, p + i, 8u);
            memcpy(&w1, p + i + 8u, 8u);
            memcpy(&w2, p + i + 16u, 8u);
            memcpy(&w3, p + i + 24u, 8u);
            acc0 |= (w0 | w1);
            acc1 |= (w2 | w3);
        }
        if (i < n) {
            uint64_t w0, w1, w2, w3;
            const uint8_t *t = p + (n - 32u);
            memcpy(&w0, t, 8u);
            memcpy(&w1, t + 8u, 8u);
            memcpy(&w2, t + 16u, 8u);
            memcpy(&w3, t + 24u, 8u);
            acc0 |= (w0 | w1);
            acc1 |= (w2 | w3);
        }
        return (acc0 | acc1) == 0u ? 1u : 0u;
    }
    if (n >= 16u) {
        uint64_t w0, w1, w2, w3;
        const uint8_t *t = p + (n - 16u);
        memcpy(&w0, p, 8u);
        memcpy(&w1, p + 8u, 8u);
        memcpy(&w2, t, 8u);
        memcpy(&w3, t + 8u, 8u);
        return ((w0 | w1) | (w2 | w3)) == 0u ? 1u : 0u;
    }
#endif
    if (n >= 8u) {
        uint64_t w0, w1;
        memcpy(&w0, p, 8u);
        memcpy(&w1, p + (n - 8u), 8u);
        return (w0 | w1) == 0u ? 1u : 0u;
    }
    if (n >= 4u) {
        uint32_t w0, w1;
        memcpy(&w0, p, 4u);
        memcpy(&w1, p + (n - 4u), 4u);
        return (w0 | w1) == 0u ? 1u : 0u;
    }
    return ((uint32_t)p[0] | (uint32_t)p[n >> 1] | (uint32_t)p[n - 1u]) == 0u ? 1u : 0u;
}

ZC_MMU_ALWAYS_INLINE uint32_t zc_mmu_check_zero(const uint8_t * ZC_RESTRICT b, uint32_t off, uint64_t n) {
    if (n == 0u) {
        return 1u;
    }
    if (ZC_MMU_UNLIKELY(n > (uint64_t)ZC_MMU_RESERVE_SIZE - (uint64_t)off)) {
        zc_mmu_trap();
    }
    const uint8_t *p = b + (uint64_t)off;
#if defined(ZC_MMU_HAS_AVX2)
    if (n == 32u) {
        __m256i v0;
        memcpy(&v0, p, 32u);
        return _mm256_testz_si256(v0, v0) ? 1u : 0u;
    }
    if (n == 48u) {
        __m256i v0, v1;
        memcpy(&v0, p, 32u);
        memcpy(&v1, p + 16u, 32u);
        __m256i acc = _mm256_or_si256(v0, v1);
        return _mm256_testz_si256(acc, acc) ? 1u : 0u;
    }
    if (n == 16u) {
        uint64_t w0, w1;
        memcpy(&w0, p + 0u, 8u);
        memcpy(&w1, p + 8u, 8u);
        return (w0 | w1) == 0u ? 1u : 0u;
    }
    if (n == 64u) {
        __m256i v0, v1;
        memcpy(&v0, p, 32u);
        memcpy(&v1, p + 32u, 32u);
        __m256i acc = _mm256_or_si256(v0, v1);
        return _mm256_testz_si256(acc, acc) ? 1u : 0u;
    }
    if (n == 96u) {
        __m256i v0, v1, v2;
        memcpy(&v0, p, 32u);
        memcpy(&v1, p + 32u, 32u);
        memcpy(&v2, p + 64u, 32u);
        __m256i acc = _mm256_or_si256(_mm256_or_si256(v0, v1), v2);
        return _mm256_testz_si256(acc, acc) ? 1u : 0u;
    }
    if (n == 128u) {
        __m256i v0, v1, v2, v3;
        memcpy(&v0, p, 32u);
        memcpy(&v1, p + 32u, 32u);
        memcpy(&v2, p + 64u, 32u);
        memcpy(&v3, p + 96u, 32u);
        __m256i acc = _mm256_or_si256(_mm256_or_si256(v0, v1), _mm256_or_si256(v2, v3));
        return _mm256_testz_si256(acc, acc) ? 1u : 0u;
    }
    return zc_mmu_check_zero_slow(p, n);
#else
#if defined(__GNUC__) || defined(__clang__)
    if (__builtin_constant_p(n) && (n == 16u || n == 32u || n == 48u || n == 64u)) {
        uint64_t w0 = 0u, w1 = 0u, w2 = 0u, w3 = 0u, w4 = 0u, w5 = 0u, w6 = 0u, w7 = 0u;
        memcpy(&w0, p + 0u, 8u);
        memcpy(&w1, p + 8u, 8u);
        if (n >= 32u) { memcpy(&w2, p + 16u, 8u); memcpy(&w3, p + 24u, 8u); }
        if (n >= 48u) { memcpy(&w4, p + 32u, 8u); memcpy(&w5, p + 40u, 8u); }
        if (n == 64u) { memcpy(&w6, p + 48u, 8u); memcpy(&w7, p + 56u, 8u); }
        return ((w0 | w1) | (w2 | w3) | (w4 | w5) | (w6 | w7)) == 0u ? 1u : 0u;
    }
#endif
    if (n == 32u) {
        uint64_t w0, w1, w2, w3;
        memcpy(&w0, p + 0u, 8u);
        memcpy(&w1, p + 8u, 8u);
        memcpy(&w2, p + 16u, 8u);
        memcpy(&w3, p + 24u, 8u);
        return ((w0 | w1) | (w2 | w3)) == 0u ? 1u : 0u;
    }
    if (n == 48u) {
        uint64_t w0, w1, w2, w3, w4, w5;
        memcpy(&w0, p + 0u, 8u);
        memcpy(&w1, p + 8u, 8u);
        memcpy(&w2, p + 16u, 8u);
        memcpy(&w3, p + 24u, 8u);
        memcpy(&w4, p + 32u, 8u);
        memcpy(&w5, p + 40u, 8u);
        return ((w0 | w1) | (w2 | w3) | (w4 | w5)) == 0u ? 1u : 0u;
    }
    if (n == 16u) {
        uint64_t w0, w1;
        memcpy(&w0, p + 0u, 8u);
        memcpy(&w1, p + 8u, 8u);
        return (w0 | w1) == 0u ? 1u : 0u;
    }
    if (n == 64u) {
        uint64_t w0, w1, w2, w3, w4, w5, w6, w7;
        memcpy(&w0, p + 0u, 8u);
        memcpy(&w1, p + 8u, 8u);
        memcpy(&w2, p + 16u, 8u);
        memcpy(&w3, p + 24u, 8u);
        memcpy(&w4, p + 32u, 8u);
        memcpy(&w5, p + 40u, 8u);
        memcpy(&w6, p + 48u, 8u);
        memcpy(&w7, p + 56u, 8u);
        return ((w0 | w1) | (w2 | w3) | (w4 | w5) | (w6 | w7)) == 0u ? 1u : 0u;
    }
    return zc_mmu_check_zero_slow(p, n);
#endif
}

#ifdef __cplusplus
}
#endif

#endif /* ZC_MMU_ARENA_H */
