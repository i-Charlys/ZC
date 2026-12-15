/*
 * zc_boot_arena.h - Single-Boot OS-Reserved Static Arena (TigerBeetle Model)
 *
 * Strictly ISO C11 header-only implementation:
 *   - ZERO stdlib heap allocation (never includes <stdlib.h>)
 *   - Reserves virtual memory ONCE at process startup via OS primitives:
 *       * POSIX: mmap(NULL, rounded, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0)
 *       * Win32: VirtualAlloc(NULL, rounded, MEM_RESERVE|MEM_COMMIT, PAGE_READWRITE)
 *   - Deterministic monotonic bump-carving during boot with guaranteed >= 128-byte
 *     alignment (eliminating false sharing on 64B x86 and 128B Apple Silicon/ARM
 *     cache lines), ready to back ZcRegionStack, ZcBipolarStack,
 *     ZcMultiBipolarArena, or ZcIoBatchRing.
 *   - zc_boot_arena_seal() permanently freezes the arena at the end of startup
 *     so any hot-path allocation attempt deterministically returns NULL.
 *   - zc_boot_arena_release() cleanly returns memory to the OS via munmap / VirtualFree.
 *
 * NOTE on POSIX under strict `-std=c11`: include this header before system
 * headers (or compile with `_DEFAULT_SOURCE` / `_GNU_SOURCE`) so `<sys/mman.h>`
 * exposes `MAP_ANONYMOUS`.
 */

#ifndef ZCVID_BOOT_ARENA_H
#define ZCVID_BOOT_ARENA_H

#if !defined(_WIN32)
#  if !defined(_DEFAULT_SOURCE) && !defined(_GNU_SOURCE)
#    define _DEFAULT_SOURCE
#  endif
#endif

#ifdef __cplusplus
#  include <cstddef>
#  include <cstdint>
#  include <cstring>
#  define ZC_BOOT_STATIC_ASSERT(c, m) static_assert(c, m)
#else
#  include <stdbool.h>
#  include <stddef.h>
#  include <stdint.h>
#  include <string.h>
#  define ZC_BOOT_STATIC_ASSERT(c, m) _Static_assert(c, m)
#endif

#if defined(_WIN32)
#  ifndef WIN32_LEAN_AND_MEAN
#    define WIN32_LEAN_AND_MEAN
#  endif
#  include <windows.h>
#else
#  include <sys/mman.h>
#  include <unistd.h>
#  if defined(MAP_ANONYMOUS)
#    define ZC_BOOT_ARENA_MAP_ANON MAP_ANONYMOUS
#  elif defined(MAP_ANON)
#    define ZC_BOOT_ARENA_MAP_ANON MAP_ANON
#  elif defined(__linux__)
#    include <linux/mman.h>
#    define ZC_BOOT_ARENA_MAP_ANON MAP_ANONYMOUS
#  else
#    error "zc_boot_arena.h: MAP_ANONYMOUS / MAP_ANON unavailable; define _DEFAULT_SOURCE before system headers"
#  endif
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * 1. Constants, Status Codes & Arena Descriptor
 * ========================================================================= */

#define ZC_BOOT_ARENA_DEFAULT_ALIGN      ((size_t)128u)
#define ZC_BOOT_ARENA_FALLBACK_PAGE_SIZE ((size_t)4096u)

ZC_BOOT_STATIC_ASSERT((ZC_BOOT_ARENA_DEFAULT_ALIGN & (ZC_BOOT_ARENA_DEFAULT_ALIGN - 1u)) == 0u,
                      "ZC_BOOT_ARENA_DEFAULT_ALIGN must be a power of two");
ZC_BOOT_STATIC_ASSERT(ZC_BOOT_ARENA_DEFAULT_ALIGN == 128u,
                      "ZC_BOOT_ARENA_DEFAULT_ALIGN must be 128 bytes");

typedef enum ZcBootArenaStatus {
    ZC_BOOT_ARENA_OK              =  0,
    ZC_BOOT_ARENA_ERR_INVALID_ARG = -1,
    ZC_BOOT_ARENA_ERR_OVERFLOW    = -2,
    ZC_BOOT_ARENA_ERR_OS_ALLOC    = -3,
    ZC_BOOT_ARENA_ERR_OS_FREE     = -4,
    ZC_BOOT_ARENA_ERR_SEALED      = -5,
    ZC_BOOT_ARENA_ERR_OOM         = -6
} ZcBootArenaStatus;

typedef struct ZcBootArena {
    uint8_t *base;            /* Page-aligned OS reservation base (NULL if unreserved/released) */
    size_t   reserved_bytes;  /* Actual OS mapping size (rounded up to OS page_size) */
    size_t   requested_bytes; /* Original caller-requested size */
    size_t   used_bytes;      /* Monotonic boot bump cursor in [0, reserved_bytes] */
    size_t   page_size;       /* Detected OS page size (power of two, >= 4096) */
    uint32_t carve_count;     /* Number of successful boot carves */
    bool     sealed;          /* True after zc_boot_arena_seal(): hot-path carves return NULL */
} ZcBootArena;

/* =========================================================================
 * 2. Overflow-Safe Alignment & OS Page-Size Helpers
 * ========================================================================= */

static inline bool zc_boot_arena_is_pow2(size_t x) {
    return (x != 0u) && ((x & (x - 1u)) == 0u);
}

static inline bool zc_boot_arena_align_up(size_t val, size_t align, size_t *out) {
    if (!zc_boot_arena_is_pow2(align) || out == NULL) {
        return false;
    }
    size_t mask = align - 1u;
    if (val > SIZE_MAX - mask) {
        return false;
    }
    *out = (val + mask) & ~mask;
    return true;
}

static inline size_t zc_boot_arena_os_page_size(void) {
#if defined(_WIN32)
    SYSTEM_INFO si;
    GetSystemInfo(&si);
    size_t ps = (size_t)si.dwPageSize;
    if (ps < ZC_BOOT_ARENA_DEFAULT_ALIGN || !zc_boot_arena_is_pow2(ps)) {
        return ZC_BOOT_ARENA_FALLBACK_PAGE_SIZE;
    }
    return ps;
#else
#  if defined(_SC_PAGESIZE)
    long ps = sysconf(_SC_PAGESIZE);
#  elif defined(_SC_PAGE_SIZE)
    long ps = sysconf(_SC_PAGE_SIZE);
#  else
    long ps = (long)ZC_BOOT_ARENA_FALLBACK_PAGE_SIZE;
#  endif
    if (ps <= 0) {
        return ZC_BOOT_ARENA_FALLBACK_PAGE_SIZE;
    }
    size_t ups = (size_t)ps;
    if (ups < ZC_BOOT_ARENA_DEFAULT_ALIGN || !zc_boot_arena_is_pow2(ups)) {
        return ZC_BOOT_ARENA_FALLBACK_PAGE_SIZE;
    }
    return ups;
#endif
}

/* =========================================================================
 * 3. Single-Boot Lifecycle API: reserve -> carve* -> seal -> release
 * ========================================================================= */

/**
 * Reserve a single contiguous, zero-filled, page-aligned OS virtual memory
 * block of at least `total_bytes` (rounded up to the OS page size).
 *
 * Always initializes `*a` before reservation (safe on uninitialized structs).
 * Fails deterministically on NULL `a`, `total_bytes == 0`, size rounding
 * overflow, or OS reservation failure.
 */
static inline ZcBootArenaStatus zc_boot_arena_reserve(ZcBootArena *a, size_t total_bytes) {
    if (a == NULL) {
        return ZC_BOOT_ARENA_ERR_INVALID_ARG;
    }
    memset(a, 0, sizeof(*a));
    if (total_bytes == 0u) {
        return ZC_BOOT_ARENA_ERR_INVALID_ARG;
    }

    size_t page_size = zc_boot_arena_os_page_size();
    size_t rounded = 0u;
    if (!zc_boot_arena_align_up(total_bytes, page_size, &rounded) || rounded == 0u) {
        return ZC_BOOT_ARENA_ERR_OVERFLOW;
    }

#if defined(_WIN32)
    void *mem = VirtualAlloc(NULL, rounded, MEM_RESERVE | MEM_COMMIT, PAGE_READWRITE);
    if (mem == NULL) {
        return ZC_BOOT_ARENA_ERR_OS_ALLOC;
    }
#else
    void *mem = mmap(NULL, rounded, PROT_READ | PROT_WRITE,
                     MAP_PRIVATE | ZC_BOOT_ARENA_MAP_ANON, -1, 0);
    if (mem == MAP_FAILED || mem == NULL) {
        return ZC_BOOT_ARENA_ERR_OS_ALLOC;
    }
#endif

    a->base            = (uint8_t *)mem;
    a->reserved_bytes  = rounded;
    a->requested_bytes = total_bytes;
    a->used_bytes      = 0u;
    a->page_size       = page_size;
    a->carve_count     = 0u;
    a->sealed          = false;
    return ZC_BOOT_ARENA_OK;
}

/**
 * Deterministically bump-carve a disjoint sub-slice of `bytes` bytes during boot
 * honoring the caller's exact power-of-two alignment (compact single-threaded mode).
 *
 * Alignment policy:
 *   - `align == 0` uses `ZC_BOOT_ARENA_DEFAULT_ALIGN` (128 bytes).
 *   - Non-power-of-two `align` is rejected (`NULL`) without mutating `*a`.
 *   - Power-of-two `align` (including `1, 2, 4, 8, 16, 32, 64` as well as
 *     `>= 128`) is honored verbatim without promoting `< 128` to 128 bytes.
 *     Use ONLY for single-threaded / thread-local data where cross-core false
 *     sharing cannot occur; use `zc_boot_arena_carve()` for shared/concurrent
 *     allocations requiring >= 128B cache-line isolation.
 *
 * Returns `NULL` deterministically if `a == NULL`, `a->base == NULL`,
 * `a->sealed == true`, `bytes == 0`, invalid `align`, or insufficient space.
 */
static inline void *zc_boot_arena_carve_aligned(ZcBootArena *a, size_t bytes, size_t align) {
    if (a == NULL || a->base == NULL || a->sealed || bytes == 0u ||
        a->used_bytes > a->reserved_bytes) {
        return NULL;
    }

    size_t eff_align = ZC_BOOT_ARENA_DEFAULT_ALIGN;
    if (align != 0u) {
        if (!zc_boot_arena_is_pow2(align)) {
            return NULL;
        }
        eff_align = align;
    }

    size_t remaining = a->reserved_bytes - a->used_bytes;
    uintptr_t cur_addr = (uintptr_t)a->base + (uintptr_t)a->used_bytes;
    uintptr_t mask = (uintptr_t)(eff_align - 1u);
    uintptr_t pad_u = ((uintptr_t)0u - cur_addr) & mask;

    if (pad_u > (uintptr_t)remaining) {
        return NULL;
    }
    size_t pad = (size_t)pad_u;
    if (bytes > remaining - pad) {
        return NULL;
    }

    size_t start = a->used_bytes + pad;
    uint8_t *ptr = a->base + start;
    a->used_bytes = start + bytes;
    a->carve_count += 1u;
    return (void *)ptr;
}

/**
 * Deterministically bump-carve a disjoint sub-slice of `bytes` bytes during boot.
 *
 * Alignment policy:
 *   - `align == 0` uses `ZC_BOOT_ARENA_DEFAULT_ALIGN` (128 bytes).
 *   - Non-power-of-two `align` is rejected (`NULL`).
 *   - Power-of-two `align < 128` is promoted to 128 bytes (guarantees >= 128B
 *     cache-line alignment for every carved slice, eliminating false sharing).
 *   - Power-of-two `align > 128` aligns the returned pointer's actual address
 *     to `align` bytes (even if `align > page_size`).
 *
 * Returns `NULL` deterministically if:
 *   - `a == NULL` or `a->base == NULL` (unreserved or already released),
 *   - `a->sealed == true` (hot-path allocation strictly forbidden!),
 *   - `bytes == 0`,
 *   - `align != 0 && !zc_boot_arena_is_pow2(align)`,
 *   - insufficient remaining space (overflow-safe check).
 */
static inline void *zc_boot_arena_carve(ZcBootArena *a, size_t bytes, size_t align) {
    size_t eff_align = ZC_BOOT_ARENA_DEFAULT_ALIGN;
    if (align != 0u) {
        if (!zc_boot_arena_is_pow2(align)) {
            return NULL;
        }
        if (align > eff_align) {
            eff_align = align;
        }
    }
    return zc_boot_arena_carve_aligned(a, bytes, eff_align);
}

/**
 * Freeze the arena at the end of boot (TigerBeetle boot-only allocation discipline).
 * After sealing, every call to `zc_boot_arena_carve` deterministically returns NULL.
 */
static inline ZcBootArenaStatus zc_boot_arena_seal(ZcBootArena *a) {
    if (a == NULL || a->base == NULL) {
        return ZC_BOOT_ARENA_ERR_INVALID_ARG;
    }
    a->sealed = true;
    return ZC_BOOT_ARENA_OK;
}

/**
 * Release the OS virtual memory reservation on shutdown and reset `*a` to empty.
 * Idempotent on an already-released / zero-initialized `ZcBootArena`.
 */
static inline ZcBootArenaStatus zc_boot_arena_release(ZcBootArena *a) {
    if (a == NULL) {
        return ZC_BOOT_ARENA_ERR_INVALID_ARG;
    }
    if (a->base == NULL) {
        memset(a, 0, sizeof(*a));
        return ZC_BOOT_ARENA_OK;
    }

    void  *mem  = (void *)a->base;
    size_t size = a->reserved_bytes;
    memset(a, 0, sizeof(*a));

#if defined(_WIN32)
    (void)size;
    if (!VirtualFree(mem, 0, MEM_RELEASE)) {
        return ZC_BOOT_ARENA_ERR_OS_FREE;
    }
#else
    if (munmap(mem, size) != 0) {
        return ZC_BOOT_ARENA_ERR_OS_FREE;
    }
#endif
    return ZC_BOOT_ARENA_OK;
}

/* =========================================================================
 * 4. Read-Only Introspection Helpers
 * ========================================================================= */

static inline bool zc_boot_arena_is_reserved(const ZcBootArena *a) {
    return (a != NULL) && (a->base != NULL);
}

static inline bool zc_boot_arena_is_sealed(const ZcBootArena *a) {
    return (a != NULL) && a->sealed;
}

static inline size_t zc_boot_arena_capacity(const ZcBootArena *a) {
    return (a != NULL && a->base != NULL) ? a->reserved_bytes : 0u;
}

static inline size_t zc_boot_arena_used(const ZcBootArena *a) {
    return (a != NULL && a->base != NULL) ? a->used_bytes : 0u;
}

static inline size_t zc_boot_arena_remaining(const ZcBootArena *a) {
    return (a != NULL && a->base != NULL && a->used_bytes <= a->reserved_bytes)
               ? (a->reserved_bytes - a->used_bytes)
               : 0u;
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_BOOT_ARENA_H */
