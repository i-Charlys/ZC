/*
 * zc_vmem.h - ZC 4.0 MMU 64-bit Virtual-Reservation Memory Engine
 *                & Pointerless Flat/Succinct Structures
 *
 * Strictly ISO C11 header-only implementation:
 *   - ZERO dynamic C heap allocation (never includes <stdlib.h>, zero heap allocator calls)
 *   - ZERO floating-point types or operations
 *   - Strict-aliasing safe under -O3 -Wpedantic -Werror and UBSan/ASan
 *     (all typed element accesses inside byte-addressed regions use memcpy)
 *   - Cross-platform OS virtual memory:
 *       * POSIX: mmap(PROT_NONE, MAP_PRIVATE|MAP_ANONYMOUS[|MAP_NORESERVE])
 *                + mprotect(PROT_READ|PROT_WRITE)
 *                + optional madvise(MADV_HUGEPAGE) on Linux
 *                + munmap
 *       * Win32: VirtualAlloc(MEM_RESERVE, PAGE_NOACCESS)
 *                + VirtualAlloc(MEM_COMMIT, PAGE_READWRITE)
 *                + VirtualFree(MEM_RELEASE)
 *
 * Primitives provided:
 *   1. ZcVmemRegion  : 64-bit virtual-reservation slab with monotone page commit
 *   2. ZcVmemVec     : Pointer-stable zero-copy dynamic array & UTF-8 text (ZcVmemText)
 *   3. ZcFlatTape    : Pointerless succinct 16B-node AST/JSON tape + 64-bit popcount rank
 *   4. ZcSwissMap    : Pointerless flat open-addressing 16B-group Swiss hash map
 *   5. ZcCsrGraph    : Pointerless CSR graph + branchless tropical (min, +) relaxation
 *
 * Verified by pure Lean 4.36.0 Core proofs in lean4/ZcVmemMonotone.lean.
 *
 * NOTE on POSIX under strict `-std=c11`: include this header before system
 * headers (or compile with `_DEFAULT_SOURCE` / `_GNU_SOURCE`) so `<sys/mman.h>`
 * exposes `MAP_ANONYMOUS` and `<unistd.h>` exposes `sysconf`.
 */

#ifndef ZCVID_VMEM_H
#define ZCVID_VMEM_H

#if !defined(_WIN32)
#  if !defined(_DEFAULT_SOURCE) && !defined(_GNU_SOURCE)
#    define _DEFAULT_SOURCE
#  endif
#endif

#if defined(__GNUC__) || defined(__clang__)
#  define ZC_VMEM_FORCE_INLINE static __attribute__((always_inline)) inline
#elif defined(_MSC_VER)
#  define ZC_VMEM_FORCE_INLINE static __forceinline
#else
#  define ZC_VMEM_FORCE_INLINE static inline
#endif

#ifdef __cplusplus
#  include <cstddef>
#  include <cstdint>
#  include <cstring>
#  define ZC_VMEM_STATIC_ASSERT(c, m) static_assert(c, m)
#  define ZC_VMEM_RESTRICT
#else
#  include <stdbool.h>
#  include <stddef.h>
#  include <stdint.h>
#  include <string.h>
#  define ZC_VMEM_STATIC_ASSERT(c, m) _Static_assert(c, m)
#  define ZC_VMEM_RESTRICT restrict
#endif

#if defined(_WIN32)
#  ifndef WIN32_LEAN_AND_MEAN
#    define WIN32_LEAN_AND_MEAN
#  endif
#  include <windows.h>
#  if defined(_MSC_VER)
#    include <intrin.h>
#  endif
#else
#  include <sys/mman.h>
#  include <unistd.h>
#  if defined(MAP_ANONYMOUS)
#    define ZC_VMEM_MAP_ANON MAP_ANONYMOUS
#  elif defined(MAP_ANON)
#    define ZC_VMEM_MAP_ANON MAP_ANON
#  elif defined(__linux__)
#    include <linux/mman.h>
#    define ZC_VMEM_MAP_ANON MAP_ANONYMOUS
#  else
#    error "zc_vmem.h: MAP_ANONYMOUS / MAP_ANON unavailable; define _DEFAULT_SOURCE before system headers"
#  endif
#endif

#if !defined(ZC_VMEM_FORCE_SCALAR) && (defined(__ARM_NEON) || defined(__aarch64__) || defined(_M_ARM64))
#  include <arm_neon.h>
#  define ZC_VMEM_SIMD_NEON 1
#elif !defined(ZC_VMEM_FORCE_SCALAR) && (defined(__SSE2__) || defined(__x86_64__) || defined(_M_X64))
#  include <emmintrin.h>
#  define ZC_VMEM_SIMD_SSE2 1
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * 0. Status Codes, Integer Math & Hardware Bit Helpers
 * ========================================================================= */

#define ZC_VMEM_FALLBACK_PAGE_SIZE ((size_t)4096u)

/* Hardware PMD hugepage size: page_size * (page_size / 8)
 *   - 4 KiB pages  ->  2 MiB PMD hugepage (x86_64 / ARM64-4k)
 *   - 16 KiB pages -> 32 MiB PMD hugepage (Apple Silicon ARM64-16k)
 * Hinting MADV_HUGEPAGE below 1 full PMD hugepage triggers synchronous defrag
 * overhead without being able to back a hugepage. */
static inline size_t zc_vmem_pmd_hugepage_size(size_t page_size) {
    return page_size * (page_size / sizeof(uint64_t));
}

typedef enum ZcVmemStatus {
    ZC_VMEM_OK              =  0,
    ZC_VMEM_ERR_INVALID_ARG = -1,
    ZC_VMEM_ERR_OVERFLOW    = -2,
    ZC_VMEM_ERR_OS_RESERVE  = -3,
    ZC_VMEM_ERR_OS_COMMIT   = -4,
    ZC_VMEM_ERR_OS_RELEASE  = -5,
    ZC_VMEM_ERR_OOM         = -6,
    ZC_VMEM_ERR_BOUNDS      = -7,
    ZC_VMEM_ERR_NOT_FOUND   = -8,
    ZC_VMEM_ERR_STATE       = -9
} ZcVmemStatus;

/* Overflow-safe ceilAlign(need, page) = ((need + page - 1) / page) * page.
 * Matches ZcvidVmemMonotone.ceilAlign (Theorem 2: vmem_commit_page_round_sufficient). */
static inline bool zc_vmem_ceil_align(size_t need, size_t page, size_t *out) {
    if (page == 0u || out == NULL) {
        return false;
    }
    if (need == 0u) {
        *out = 0u;
        return true;
    }
    size_t add = page - 1u;
    if (need > SIZE_MAX - add) {
        return false;
    }
    if ((page & add) == 0u) {
        *out = (need + add) & ~add;
    } else {
        *out = ((need + add) / page) * page;
    }
    return true;
}

static inline bool zc_vmem_mul_overflow(size_t a, size_t b, size_t *out) {
    if (out == NULL) {
        return true;
    }
    if (a != 0u && b > SIZE_MAX / a) {
        return true;
    }
    *out = a * b;
    return false;
}

static inline size_t zc_vmem_os_page_size(void) {
#if defined(_WIN32)
    SYSTEM_INFO si;
    GetSystemInfo(&si);
    if (si.dwPageSize >= ZC_VMEM_FALLBACK_PAGE_SIZE) {
        return (size_t)si.dwPageSize;
    }
    return ZC_VMEM_FALLBACK_PAGE_SIZE;
#else
    long ps = sysconf(_SC_PAGESIZE);
    if (ps >= (long)ZC_VMEM_FALLBACK_PAGE_SIZE) {
        return (size_t)ps;
    }
    return ZC_VMEM_FALLBACK_PAGE_SIZE;
#endif
}

static inline uint32_t zc_vmem_popcount64(uint64_t x) {
#if defined(__GNUC__) || defined(__clang__)
    return (uint32_t)__builtin_popcountll((unsigned long long)x);
#elif defined(_MSC_VER) && defined(_M_X64)
    return (uint32_t)__popcnt64(x);
#else
    x = x - ((x >> 1u) & UINT64_C(0x5555555555555555));
    x = (x & UINT64_C(0x3333333333333333)) + ((x >> 2u) & UINT64_C(0x3333333333333333));
    x = (x + (x >> 4u)) & UINT64_C(0x0F0F0F0F0F0F0F0F);
    return (uint32_t)((x * UINT64_C(0x0101010101010101)) >> 56u);
#endif
}

static inline uint64_t zc_vmem_hash64(uint64_t x) {
    x += UINT64_C(0x9E3779B97F4A7C15);
    x = (x ^ (x >> 30u)) * UINT64_C(0xBF58476D1CE4E5B9);
    x = (x ^ (x >> 27u)) * UINT64_C(0x94D049BB133111EB);
    return x ^ (x >> 31u);
}

/* =========================================================================
 * 1. ZcVmemRegion: MMU 64-bit Virtual-Reservation Slab
 * ========================================================================= */

typedef struct ZcVmemRegion {
    uint8_t *ZC_VMEM_RESTRICT base; /* Page-aligned virtual base (NEVER moves!) */
    size_t   reserved_bytes;        /* Total reserved virtual range (multiple of page_size) */
    size_t   committed_bytes;       /* Monotonically committed prefix [0, committed_bytes) */
    size_t   used_bytes;            /* Logical cursor for O(1) reset */
    size_t   page_size;             /* Real OS page size (e.g. 16 KiB on Asahi ARM64, 4 KiB on x86) */
    size_t   commit_granularity;    /* Commit chunk multiple (>= page_size) */
    uint64_t commit_calls;          /* Number of OS commit transitions */
    uint64_t decommit_calls;        /* Number of OS decommit transitions */
    bool     thp_hinted;            /* Advisory Linux MADV_HUGEPAGE issued, see zc_vmem_hint_filled */
} ZcVmemRegion;

static inline uint8_t *zc_vmem_os_reserve_raw(size_t rounded_reserve) {
#if defined(_WIN32)
    void *ptr = VirtualAlloc(NULL, rounded_reserve, MEM_RESERVE, PAGE_NOACCESS);
    return (uint8_t *)ptr;
#else
    int flags = MAP_PRIVATE | ZC_VMEM_MAP_ANON;
#  ifdef MAP_NORESERVE
    flags |= MAP_NORESERVE;
#  endif
    void *ptr = mmap(NULL, rounded_reserve, PROT_NONE, flags, -1, 0);
    return (ptr == MAP_FAILED) ? NULL : (uint8_t *)ptr;
#endif
}

static inline bool zc_vmem_os_commit_raw(uint8_t *commit_addr, size_t delta) {
#if defined(_WIN32)
    return VirtualAlloc(commit_addr, delta, MEM_COMMIT, PAGE_READWRITE) != NULL;
#else
    return mprotect(commit_addr, delta, PROT_READ | PROT_WRITE) == 0;
#endif
}

static inline ZcVmemRegion zc_vmem_make_region_raw(size_t reserve_bytes,
                                                   size_t commit_granularity,
                                                   int *out_err) {
    ZcVmemRegion r;
    memset(&r, 0, sizeof(r));
    if (reserve_bytes == 0u) {
        *out_err = (int)ZC_VMEM_ERR_INVALID_ARG;
        return r;
    }
    size_t page = zc_vmem_os_page_size();
    size_t rounded_reserve = 0u;
    if (!zc_vmem_ceil_align(reserve_bytes, page, &rounded_reserve) || rounded_reserve == 0u) {
        *out_err = (int)ZC_VMEM_ERR_OVERFLOW;
        return r;
    }
    size_t gran = page;
    if (commit_granularity > 0u) {
        if (!zc_vmem_ceil_align(commit_granularity, page, &gran) || gran == 0u) {
            *out_err = (int)ZC_VMEM_ERR_OVERFLOW;
            return r;
        }
    }
    uint8_t *ptr = zc_vmem_os_reserve_raw(rounded_reserve);
    if (ptr == NULL) {
        *out_err = (int)ZC_VMEM_ERR_OS_RESERVE;
        return r;
    }
    r.base               = ptr;
    r.reserved_bytes     = rounded_reserve;
    r.committed_bytes    = 0u;
    r.used_bytes         = 0u;
    r.page_size          = page;
    r.commit_granularity = gran;
    r.commit_calls       = 0u;
    r.decommit_calls     = 0u;
    r.thp_hinted         = false;
    *out_err             = (int)ZC_VMEM_OK;
    return r;
}

ZC_VMEM_FORCE_INLINE ZcVmemStatus zc_vmem_reserve(ZcVmemRegion *r,
                                                  size_t reserve_bytes,
                                                  size_t commit_granularity) {
    if (r == NULL) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }
    int err = (int)ZC_VMEM_OK;
    *r = zc_vmem_make_region_raw(reserve_bytes, commit_granularity, &err);
    return (ZcVmemStatus)err;
}

static inline ZcVmemStatus zc_vmem_ensure_committed(ZcVmemRegion *r, size_t need_bytes) {
    if (r == NULL || r->base == NULL) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }
    if (need_bytes <= r->committed_bytes) {
        return ZC_VMEM_OK;
    }
    if (need_bytes > r->reserved_bytes) {
        return ZC_VMEM_ERR_OOM;
    }

    size_t target = 0u;
    if (!zc_vmem_ceil_align(need_bytes, r->commit_granularity, &target) ||
        target > r->reserved_bytes) {
        /* reserved_bytes is already an exact multiple of page_size and >= need_bytes */
        target = r->reserved_bytes;
    }
    if (target <= r->committed_bytes) {
        return ZC_VMEM_OK;
    }

    uint8_t *commit_addr = r->base + r->committed_bytes;
    size_t   delta       = target - r->committed_bytes;

    if (!zc_vmem_os_commit_raw(commit_addr, delta)) {
        return ZC_VMEM_ERR_OS_COMMIT;
    }
    r->committed_bytes = target;
    r->commit_calls   += 1u;
    return ZC_VMEM_OK;
}

/* Huge pages are only asked for bytes that get written: under a region written
 * here and there, one byte would hold a whole huge page. A caller that fills
 * all it committed says so with this, before writing. */
static inline void zc_vmem_hint_filled(ZcVmemRegion *r) {
#if !defined(_WIN32) && defined(__linux__) && defined(MADV_HUGEPAGE)
    if (r != NULL && r->base != NULL &&
        r->committed_bytes >= zc_vmem_pmd_hugepage_size(r->page_size)) {
        (void)madvise(r->base, r->committed_bytes, MADV_HUGEPAGE);
        r->thp_hinted = true;
    }
#else
    (void)r;
#endif
}

/* How many huge pages a region written front to back fills before asking for
 * them: at 16, the partly used one adds at most a sixteenth. */
#ifndef ZC_VMEM_HUGE_AFTER
#define ZC_VMEM_HUGE_AFTER 16u
#endif

/* zc_vmem_ensure_committed for a region written front to back, [0, need_bytes)
 * all in use. From ZC_VMEM_HUGE_AFTER huge pages on, it commits up to a huge
 * page boundary and asks for huge pages, so at most one of them is partly used. */
static inline ZcVmemStatus zc_vmem_grow_filled(ZcVmemRegion *r, size_t need_bytes) {
#if !defined(_WIN32) && defined(__linux__) && defined(MADV_HUGEPAGE)
    if (r != NULL && r->base != NULL && need_bytes > r->committed_bytes &&
        need_bytes <= r->reserved_bytes) {
        size_t huge = zc_vmem_pmd_hugepage_size(r->page_size);
        size_t want = 0u;
        if (need_bytes >= (size_t)ZC_VMEM_HUGE_AFTER * huge &&
            zc_vmem_ceil_align(need_bytes, r->commit_granularity, &want) &&
            want <= r->reserved_bytes) {
            size_t past = (size_t)(((uintptr_t)r->base + want) % huge);
            size_t end  = want + (past != 0u ? huge - past : 0u);
            size_t gran = r->commit_granularity;
            if (end > r->reserved_bytes) {
                end = r->reserved_bytes;
            }
            r->commit_granularity = r->page_size;
            ZcVmemStatus st = zc_vmem_ensure_committed(r, end);
            r->commit_granularity = gran;
            if (st == ZC_VMEM_OK) {
                zc_vmem_hint_filled(r);
            }
            return st;
        }
    }
#endif
    return zc_vmem_ensure_committed(r, need_bytes);
}

static inline void zc_vmem_reset(ZcVmemRegion *r) {
    if (r != NULL) {
        r->used_bytes = 0u;
    }
}

/* Return physical pages in [ceilAlign(keep_bytes, page_size), committed_bytes)
 * back to the OS while keeping the 64-bit virtual address reservation intact.
 * Preserves [0, keep_bytes) bit-exact at the exact same virtual address. */
static inline ZcVmemStatus zc_vmem_decommit(ZcVmemRegion *r, size_t keep_bytes) {
    if (r == NULL || r->base == NULL) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }
    if (keep_bytes >= r->committed_bytes) {
        return ZC_VMEM_OK;
    }

    size_t keep_aligned = 0u;
    if (!zc_vmem_ceil_align(keep_bytes, r->page_size, &keep_aligned)) {
        return ZC_VMEM_ERR_OVERFLOW;
    }
    if (keep_aligned >= r->committed_bytes) {
        return ZC_VMEM_OK;
    }

    uint8_t *decommit_addr = r->base + keep_aligned;
    size_t   decommit_len  = r->committed_bytes - keep_aligned;

#if defined(_WIN32)
    if (!VirtualFree(decommit_addr, decommit_len, MEM_DECOMMIT)) {
        return ZC_VMEM_ERR_OS_RELEASE;
    }
#else
#  if defined(MADV_DONTNEED)
    if (madvise(decommit_addr, decommit_len, MADV_DONTNEED) != 0) {
        return ZC_VMEM_ERR_OS_RELEASE;
    }
#  endif
    if (mprotect(decommit_addr, decommit_len, PROT_NONE) != 0) {
        return ZC_VMEM_ERR_OS_RELEASE;
    }
#endif

    r->committed_bytes = keep_aligned;
    if (r->used_bytes > keep_aligned) {
        r->used_bytes = keep_aligned;
    }
    r->decommit_calls += 1u;
    return ZC_VMEM_OK;
}

static inline bool zc_vmem_os_release_raw(uint8_t *base, size_t reserved_bytes) {
#if defined(_WIN32)
    (void)reserved_bytes;
    return VirtualFree(base, 0, MEM_RELEASE) != 0;
#else
    return munmap(base, reserved_bytes) == 0;
#endif
}

ZC_VMEM_FORCE_INLINE ZcVmemStatus zc_vmem_release(ZcVmemRegion *r) {
    if (r == NULL) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }
    if (r->base == NULL) {
        return ZC_VMEM_OK;
    }

    ZcVmemStatus st = zc_vmem_os_release_raw(r->base, r->reserved_bytes)
                          ? ZC_VMEM_OK
                          : ZC_VMEM_ERR_OS_RELEASE;
    r->base               = NULL;
    r->reserved_bytes     = 0u;
    r->committed_bytes    = 0u;
    r->used_bytes         = 0u;
    r->page_size          = 0u;
    r->commit_granularity = 0u;
    r->commit_calls       = 0u;
    r->decommit_calls     = 0u;
    r->thp_hinted         = false;
    return st;
}

/* =========================================================================
 * 2. ZcVmemVec / ZcVmemText: Pointer-Stable Zero-Copy Dynamic Array & Text
 * ========================================================================= */

typedef struct ZcVmemVec {
    ZcVmemRegion region;
    size_t       len_bytes;
} ZcVmemVec;

typedef ZcVmemVec ZcVmemText;

ZC_VMEM_FORCE_INLINE ZcVmemStatus zc_vvec_init(ZcVmemVec *v,
                                               size_t reserve_bytes,
                                               size_t commit_granularity) {
    if (v == NULL) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }
    v->len_bytes = 0u;
    return zc_vmem_reserve(&v->region, reserve_bytes, commit_granularity);
}

static inline uint8_t *zc_vvec_data(const ZcVmemVec *v) {
    return (v != NULL) ? v->region.base : NULL;
}

static inline size_t zc_vvec_len_bytes(const ZcVmemVec *v) {
    return (v != NULL) ? v->len_bytes : 0u;
}

static inline size_t zc_vvec_len_u64(const ZcVmemVec *v) {
    return (v != NULL) ? (v->len_bytes / sizeof(uint64_t)) : 0u;
}

static inline ZcVmemStatus zc_vvec_push_bytes(ZcVmemVec *v,
                                              const void *src,
                                              size_t nbytes) {
    if (v == NULL || v->region.base == NULL) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }
    if (nbytes == 0u) {
        return ZC_VMEM_OK;
    }
    if (src == NULL) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }
    if (nbytes > SIZE_MAX - v->len_bytes) {
        return ZC_VMEM_ERR_OVERFLOW;
    }
    size_t next_len = v->len_bytes + nbytes;
    ZcVmemStatus st = zc_vmem_grow_filled(&v->region, next_len);
    if (st != ZC_VMEM_OK) {
        return st;
    }
    memcpy(v->region.base + v->len_bytes, src, nbytes);
    v->len_bytes         = next_len;
    v->region.used_bytes = next_len;
    return ZC_VMEM_OK;
}

static inline ZcVmemStatus zc_vvec_push_u64(ZcVmemVec *ZC_VMEM_RESTRICT v, uint64_t val) {
    if (v == NULL || v->region.base == NULL) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }
    size_t cur_len = v->len_bytes;
    if (cur_len > SIZE_MAX - sizeof(uint64_t)) {
        return ZC_VMEM_ERR_OVERFLOW;
    }
    size_t next_len = cur_len + sizeof(uint64_t);
    if (next_len > v->region.committed_bytes) {
        ZcVmemStatus st = zc_vmem_grow_filled(&v->region, next_len);
        if (st != ZC_VMEM_OK) {
            return st;
        }
    }
    memcpy(v->region.base + cur_len, &val, sizeof(uint64_t));
    v->len_bytes = next_len;
    return ZC_VMEM_OK;
}

static inline ZcVmemStatus zc_vvec_try_at_u64(const ZcVmemVec *v,
                                              size_t idx,
                                              uint64_t *out) {
    if (v == NULL || v->region.base == NULL || out == NULL) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }
    size_t byte_off = 0u;
    if (zc_vmem_mul_overflow(idx, sizeof(uint64_t), &byte_off) ||
        byte_off > SIZE_MAX - sizeof(uint64_t) ||
        byte_off + sizeof(uint64_t) > v->len_bytes) {
        return ZC_VMEM_ERR_BOUNDS;
    }
    memcpy(out, v->region.base + byte_off, sizeof(uint64_t));
    return ZC_VMEM_OK;
}

static inline uint64_t zc_vvec_at_u64(const ZcVmemVec *v, size_t idx) {
    uint64_t val = 0u;
    (void)zc_vvec_try_at_u64(v, idx, &val);
    return val;
}

static inline ZcVmemStatus zc_vvec_append_str_len(ZcVmemText *t,
                                                  const char *s,
                                                  size_t len) {
    if (len == 0u) {
        return (t != NULL && t->region.base != NULL) ? ZC_VMEM_OK : ZC_VMEM_ERR_INVALID_ARG;
    }
    return zc_vvec_push_bytes(t, s, len);
}

static inline ZcVmemStatus zc_vvec_append_str(ZcVmemText *t, const char *s) {
    if (s == NULL) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }
    return zc_vvec_append_str_len(t, s, strlen(s));
}

static inline void zc_vvec_reset(ZcVmemVec *v) {
    if (v != NULL) {
        v->len_bytes = 0u;
        zc_vmem_reset(&v->region);
    }
}

ZC_VMEM_FORCE_INLINE ZcVmemStatus zc_vvec_destroy(ZcVmemVec *v) {
    if (v == NULL) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }
    v->len_bytes = 0u;
    return zc_vmem_release(&v->region);
}

/* =========================================================================
 * 3. ZcFlatTape: Pointerless Succinct 16B-Node Tree / JSON / AST Tape
 * ========================================================================= */

typedef enum ZcTapeKind {
    ZC_TAPE_OBJECT_OPEN  = 1,
    ZC_TAPE_OBJECT_CLOSE = 2,
    ZC_TAPE_ARRAY_OPEN   = 3,
    ZC_TAPE_ARRAY_CLOSE  = 4,
    ZC_TAPE_I64          = 5,
    ZC_TAPE_U64          = 6,
    ZC_TAPE_STR          = 7,
    ZC_TAPE_BOOL         = 8,
    ZC_TAPE_NULL         = 9
} ZcTapeKind;

typedef struct ZcTapeNode {
    uint8_t  kind;
    uint8_t  flags;
    uint16_t aux;
    uint32_t jump_or_len; /* *_OPEN: close_idx + 1 (O(1) skip). STR: byte length. */
    uint64_t payload;     /* I64/U64/BOOL: value. STR: str_pool offset. *_CLOSE: open_idx. */
} ZcTapeNode;

ZC_VMEM_STATIC_ASSERT(sizeof(ZcTapeNode) == 16u, "ZcTapeNode must be exactly 16 bytes");

typedef struct ZcFlatTape {
    ZcVmemRegion nodes;      /* Flat array of ZcTapeNode (16 B each, 0 pointers!) */
    ZcVmemRegion open_mask;  /* Flat array of uint64_t bitmask words (1 bit/node) */
    ZcVmemVec    str_pool;   /* Flat UTF-8 string bytes */
    uint32_t     node_count; /* Number of nodes currently pushed */
} ZcFlatTape;

static inline bool zc_tape_is_open_kind(uint8_t kind) {
    return (kind == (uint8_t)ZC_TAPE_OBJECT_OPEN) || (kind == (uint8_t)ZC_TAPE_ARRAY_OPEN);
}

static inline ZcVmemStatus zc_tape_init(ZcFlatTape *t,
                                        size_t max_nodes_reserve,
                                        size_t str_pool_reserve_bytes,
                                        size_t commit_granularity) {
    if (t == NULL || max_nodes_reserve == 0u || str_pool_reserve_bytes == 0u) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }
    memset(t, 0, sizeof(*t));

    size_t nodes_bytes = 0u;
    if (zc_vmem_mul_overflow(max_nodes_reserve, sizeof(ZcTapeNode), &nodes_bytes)) {
        return ZC_VMEM_ERR_OVERFLOW;
    }
    size_t mask_words = (max_nodes_reserve + 63u) / 64u;
    size_t mask_bytes = 0u;
    if (zc_vmem_mul_overflow(mask_words, sizeof(uint64_t), &mask_bytes)) {
        return ZC_VMEM_ERR_OVERFLOW;
    }

    ZcVmemStatus st = zc_vmem_reserve(&t->nodes, nodes_bytes, commit_granularity);
    if (st != ZC_VMEM_OK) {
        return st;
    }
    st = zc_vmem_reserve(&t->open_mask, mask_bytes, commit_granularity);
    if (st != ZC_VMEM_OK) {
        (void)zc_vmem_release(&t->nodes);
        return st;
    }
    st = zc_vvec_init(&t->str_pool, str_pool_reserve_bytes, commit_granularity);
    if (st != ZC_VMEM_OK) {
        (void)zc_vmem_release(&t->open_mask);
        (void)zc_vmem_release(&t->nodes);
        return st;
    }
    t->node_count = 0u;
    return ZC_VMEM_OK;
}

static inline ZcVmemStatus zc_tape_push_raw_node(ZcFlatTape *t,
                                                 const ZcTapeNode *node,
                                                 bool is_open_container,
                                                 uint32_t *out_idx) {
    if (t == NULL || node == NULL || t->nodes.base == NULL) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }
    if (t->node_count == UINT32_MAX) {
        return ZC_VMEM_ERR_OVERFLOW;
    }
    uint32_t idx = t->node_count;
    size_t node_off = (size_t)idx * sizeof(ZcTapeNode);
    size_t need_nodes = node_off + sizeof(ZcTapeNode);
    ZcVmemStatus st = zc_vmem_grow_filled(&t->nodes, need_nodes);
    if (st != ZC_VMEM_OK) {
        return st;
    }

    size_t word_idx = (size_t)(idx >> 6u);
    size_t bit_idx  = (size_t)(idx & 63u);
    size_t word_off = word_idx * sizeof(uint64_t);
    size_t need_mask = word_off + sizeof(uint64_t);
    st = zc_vmem_grow_filled(&t->open_mask, need_mask);
    if (st != ZC_VMEM_OK) {
        return st;
    }

    uint64_t word = 0u;
    memcpy(&word, t->open_mask.base + word_off, sizeof(uint64_t));
    uint64_t bit = UINT64_C(1) << bit_idx;
    if (is_open_container) {
        word |= bit;
    } else {
        word &= ~bit;
    }
    memcpy(t->open_mask.base + word_off, &word, sizeof(uint64_t));
    memcpy(t->nodes.base + node_off, node, sizeof(ZcTapeNode));

    t->node_count = idx + 1u;
    t->nodes.used_bytes = need_nodes;
    t->open_mask.used_bytes = need_mask;
    if (out_idx != NULL) {
        *out_idx = idx;
    }
    return ZC_VMEM_OK;
}

static inline ZcVmemStatus zc_tape_begin_container(ZcFlatTape *t,
                                                   uint8_t kind,
                                                   uint32_t *out_open_idx) {
    if (t == NULL || !zc_tape_is_open_kind(kind)) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }
    ZcTapeNode n;
    n.kind        = kind;
    n.flags       = 0u;
    n.aux         = 0u;
    n.jump_or_len = t->node_count + 1u; /* Patched on zc_tape_end_container */
    n.payload     = 0u;
    return zc_tape_push_raw_node(t, &n, true, out_open_idx);
}

static inline ZcVmemStatus zc_tape_push_i64(ZcFlatTape *t,
                                            int64_t val,
                                            uint32_t *out_idx) {
    if (t == NULL) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }
    ZcTapeNode n;
    n.kind        = (uint8_t)ZC_TAPE_I64;
    n.flags       = 0u;
    n.aux         = 0u;
    n.jump_or_len = 0u;
    n.payload     = (uint64_t)val;
    return zc_tape_push_raw_node(t, &n, false, out_idx);
}

static inline ZcVmemStatus zc_tape_push_str(ZcFlatTape *t,
                                            const char *s,
                                            size_t len,
                                            uint32_t *out_idx) {
    if (t == NULL || (len > 0u && s == NULL)) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }
    if (len > (size_t)UINT32_MAX) {
        return ZC_VMEM_ERR_OVERFLOW;
    }
    uint64_t pool_off = (uint64_t)t->str_pool.len_bytes;
    ZcVmemStatus st = zc_vvec_append_str_len(&t->str_pool, s, len);
    if (st != ZC_VMEM_OK) {
        return st;
    }
    ZcTapeNode n;
    n.kind        = (uint8_t)ZC_TAPE_STR;
    n.flags       = 0u;
    n.aux         = 0u;
    n.jump_or_len = (uint32_t)len;
    n.payload     = pool_off;
    return zc_tape_push_raw_node(t, &n, false, out_idx);
}

static inline ZcVmemStatus zc_tape_end_container(ZcFlatTape *t,
                                                 uint32_t open_idx,
                                                 uint32_t *out_close_idx) {
    if (t == NULL || t->nodes.base == NULL || open_idx >= t->node_count) {
        return ZC_VMEM_ERR_BOUNDS;
    }
    size_t open_off = (size_t)open_idx * sizeof(ZcTapeNode);
    ZcTapeNode open_node;
    memcpy(&open_node, t->nodes.base + open_off, sizeof(ZcTapeNode));
    if (!zc_tape_is_open_kind(open_node.kind)) {
        return ZC_VMEM_ERR_STATE;
    }

    uint8_t close_kind = (open_node.kind == (uint8_t)ZC_TAPE_OBJECT_OPEN)
                             ? (uint8_t)ZC_TAPE_OBJECT_CLOSE
                             : (uint8_t)ZC_TAPE_ARRAY_CLOSE;
    ZcTapeNode close_node;
    close_node.kind        = close_kind;
    close_node.flags       = 0u;
    close_node.aux         = 0u;
    close_node.jump_or_len = 0u;
    close_node.payload     = (uint64_t)open_idx;

    uint32_t close_idx = 0u;
    ZcVmemStatus st = zc_tape_push_raw_node(t, &close_node, false, &close_idx);
    if (st != ZC_VMEM_OK) {
        return st;
    }

    /* Patch exact O(1) skip target: close_idx + 1 <= t->node_count.
     * Matches Lean Theorem 3 (tape_subtree_skip_inbounds). */
    open_node.jump_or_len = close_idx + 1u;
    memcpy(t->nodes.base + open_off, &open_node, sizeof(ZcTapeNode));

    if (out_close_idx != NULL) {
        *out_close_idx = close_idx;
    }
    return ZC_VMEM_OK;
}

static inline ZcVmemStatus zc_tape_get_node(const ZcFlatTape *t,
                                            uint32_t idx,
                                            ZcTapeNode *out) {
    if (t == NULL || t->nodes.base == NULL || out == NULL) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }
    if (idx >= t->node_count) {
        return ZC_VMEM_ERR_BOUNDS;
    }
    memcpy(out, t->nodes.base + (size_t)idx * sizeof(ZcTapeNode), sizeof(ZcTapeNode));
    return ZC_VMEM_OK;
}

static inline ZcVmemStatus zc_tape_get_str(const ZcFlatTape *t,
                                           uint32_t idx,
                                           const uint8_t **out_ptr,
                                           uint32_t *out_len) {
    if (t == NULL || out_ptr == NULL || out_len == NULL) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }
    ZcTapeNode n;
    ZcVmemStatus st = zc_tape_get_node(t, idx, &n);
    if (st != ZC_VMEM_OK) {
        return st;
    }
    if (n.kind != (uint8_t)ZC_TAPE_STR) {
        return ZC_VMEM_ERR_STATE;
    }
    if (n.payload > (uint64_t)t->str_pool.len_bytes ||
        (uint64_t)n.jump_or_len > (uint64_t)t->str_pool.len_bytes - n.payload) {
        return ZC_VMEM_ERR_BOUNDS;
    }
    *out_ptr = t->str_pool.region.base + (size_t)n.payload;
    *out_len = n.jump_or_len;
    return ZC_VMEM_OK;
}

/* O(1) subtree skip: advances directly to jump_or_len for containers, or idx + 1 for leaves. */
static inline uint32_t zc_tape_skip_subtree(const ZcFlatTape *t, uint32_t idx) {
    if (t == NULL || t->nodes.base == NULL || idx >= t->node_count) {
        return (t != NULL) ? t->node_count : 0u;
    }
    ZcTapeNode n;
    memcpy(&n, t->nodes.base + (size_t)idx * sizeof(ZcTapeNode), sizeof(ZcTapeNode));
    if (zc_tape_is_open_kind(n.kind) && n.jump_or_len > idx && n.jump_or_len <= t->node_count) {
        return n.jump_or_len;
    }
    return idx + 1u;
}

/* Hardware-popcount prefix rank: count of container openings in [0, idx). */
static inline uint32_t zc_tape_count_containers_prefix(const ZcFlatTape *t, uint32_t idx) {
    if (t == NULL || t->open_mask.base == NULL || t->node_count == 0u) {
        return 0u;
    }
    uint32_t n = (idx <= t->node_count) ? idx : t->node_count;
    size_t full_words = (size_t)(n >> 6u);
    uint32_t rem_bits = n & 63u;
    uint32_t total = 0u;

    for (size_t w = 0u; w < full_words; ++w) {
        uint64_t word = 0u;
        memcpy(&word, t->open_mask.base + w * sizeof(uint64_t), sizeof(uint64_t));
        total += zc_vmem_popcount64(word);
    }
    if (rem_bits > 0u) {
        uint64_t word = 0u;
        memcpy(&word, t->open_mask.base + full_words * sizeof(uint64_t), sizeof(uint64_t));
        uint64_t mask = (UINT64_C(1) << rem_bits) - UINT64_C(1);
        total += zc_vmem_popcount64(word & mask);
    }
    return total;
}

static inline ZcVmemStatus zc_tape_destroy(ZcFlatTape *t) {
    if (t == NULL) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }
    ZcVmemStatus s1 = zc_vmem_release(&t->nodes);
    ZcVmemStatus s2 = zc_vmem_release(&t->open_mask);
    ZcVmemStatus s3 = zc_vvec_destroy(&t->str_pool);
    t->node_count = 0u;
    if (s1 != ZC_VMEM_OK) {
        return s1;
    }
    if (s2 != ZC_VMEM_OK) {
        return s2;
    }
    return s3;
}

/* =========================================================================
 * 4. ZcSwissMap: Pointerless Flat Open-Addressing 16B-Group Hash Map
 * ========================================================================= */

#define ZC_SWISS_GROUP_WIDTH ((size_t)16u)
#define ZC_SWISS_CTRL_EMPTY  ((uint8_t)0x80u)
#define ZC_SWISS_CTRL_DEL    ((uint8_t)0xFEu)

typedef struct ZcSwissSlot {
    uint64_t key;
    uint64_t val;
} ZcSwissSlot;

ZC_VMEM_STATIC_ASSERT(sizeof(ZcSwissSlot) == 16u, "ZcSwissSlot must be 16 bytes");

typedef struct ZcSwissMap {
    ZcVmemRegion ctrl;              /* Flat control bytes: 0x80 EMPTY, 0xFE DEL, 0x00..0x7F H2 */
    ZcVmemRegion slots;             /* Flat ZcSwissSlot array (0 per-entry pointers!) */
    size_t       capacity;          /* Always power of two >= 16 */
    size_t       len;               /* Live entries */
    size_t       tombstones;        /* Deleted slots available for reuse */
    uint64_t     reused_tombstones; /* Count of puts that directly reused a DELETED slot */
    uint64_t     rehash_count;      /* Number of zero-malloc region rehashes */
} ZcSwissMap;

static inline size_t zc_smap_next_pow2_min16(size_t n) {
    size_t cap = ZC_SWISS_GROUP_WIDTH;
    while (cap < n) {
        if (cap > (SIZE_MAX >> 1u)) {
            return 0u;
        }
        cap <<= 1u;
    }
    return cap;
}

static inline ZcVmemStatus zc_smap_alloc_backing(ZcVmemRegion *ctrl_out,
                                                 ZcVmemRegion *slots_out,
                                                 size_t cap) {
    size_t slots_bytes = 0u;
    if (zc_vmem_mul_overflow(cap, sizeof(ZcSwissSlot), &slots_bytes)) {
        return ZC_VMEM_ERR_OVERFLOW;
    }
    ZcVmemStatus st = zc_vmem_reserve(ctrl_out, cap, 0u);
    if (st != ZC_VMEM_OK) {
        return st;
    }
    st = zc_vmem_ensure_committed(ctrl_out, cap);
    if (st != ZC_VMEM_OK) {
        (void)zc_vmem_release(ctrl_out);
        return st;
    }
    st = zc_vmem_reserve(slots_out, slots_bytes, 0u);
    if (st != ZC_VMEM_OK) {
        (void)zc_vmem_release(ctrl_out);
        return st;
    }
    st = zc_vmem_ensure_committed(slots_out, slots_bytes);
    if (st != ZC_VMEM_OK) {
        (void)zc_vmem_release(slots_out);
        (void)zc_vmem_release(ctrl_out);
        return st;
    }
    /* a map is sized for the entries it will hold, and hashed keys land on every page */
    zc_vmem_hint_filled(ctrl_out);
    zc_vmem_hint_filled(slots_out);
    memset(ctrl_out->base, (int)ZC_SWISS_CTRL_EMPTY, cap);
    return ZC_VMEM_OK;
}

static inline ZcVmemStatus zc_smap_init(ZcSwissMap *m, size_t initial_capacity) {
    if (m == NULL) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }
    memset(m, 0, sizeof(*m));
    /* Ensure caller's target capacity fits comfortably below 7/8 load */
    size_t target = (initial_capacity > 0u) ? initial_capacity : ZC_SWISS_GROUP_WIDTH;
    size_t cap = zc_smap_next_pow2_min16(target);
    if (cap == 0u) {
        return ZC_VMEM_ERR_OVERFLOW;
    }
    ZcVmemStatus st = zc_smap_alloc_backing(&m->ctrl, &m->slots, cap);
    if (st != ZC_VMEM_OK) {
        return st;
    }
    m->capacity = cap;
    return ZC_VMEM_OK;
}

/* Hardware-accelerated 16-lane SwissTable control-byte group matcher.
 * Returns a 16-bit mask with bit k == 1 iff cg[k] == tag. */
ZC_VMEM_FORCE_INLINE uint32_t zc_smap_ctz16(uint32_t mask) {
#if defined(__GNUC__) || defined(__clang__)
    return (uint32_t)__builtin_ctz(mask);
#elif defined(_MSC_VER)
    unsigned long idx = 0u;
    (void)_BitScanForward(&idx, (unsigned long)mask);
    return (uint32_t)idx;
#else
    uint32_t idx = 0u;
    while ((mask & 1u) == 0u) {
        mask >>= 1u;
        idx += 1u;
    }
    return idx;
#endif
}

ZC_VMEM_FORCE_INLINE uint32_t zc_smap_match_byte16(const uint8_t *cg, uint8_t tag) {
#if defined(ZC_VMEM_SIMD_SSE2)
    __m128i grp = _mm_loadu_si128((const __m128i *)cg);
    __m128i cmp = _mm_cmpeq_epi8(grp, _mm_set1_epi8((char)tag));
    return (uint32_t)_mm_movemask_epi8(cmp);
#elif defined(ZC_VMEM_SIMD_NEON)
    static const uint8_t kBitWeights[16] = {
        1u, 2u, 4u, 8u, 16u, 32u, 64u, 128u,
        1u, 2u, 4u, 8u, 16u, 32u, 64u, 128u
    };
    uint8x16_t grp = vld1q_u8(cg);
    uint8x16_t eq  = vceqq_u8(grp, vdupq_n_u8(tag));
    uint8x16_t bits = vandq_u8(eq, vld1q_u8(kBitWeights));
#  if defined(__aarch64__) || defined(_M_ARM64)
    uint8_t lo = vaddv_u8(vget_low_u8(bits));
    uint8_t hi = vaddv_u8(vget_high_u8(bits));
    return (uint32_t)lo | ((uint32_t)hi << 8u);
#  else
    uint8x8_t lo8 = vpadd_u8(vget_low_u8(bits), vget_high_u8(bits));
    uint8x8_t lo4 = vpadd_u8(lo8, lo8);
    uint8x8_t lo2 = vpadd_u8(lo4, lo4);
    uint16_t res = 0u;
    vst1_lane_u16(&res, vreinterpret_u16_u8(lo2), 0);
    return (uint32_t)res;
#  endif
#else
    uint32_t mask = 0u;
    for (uint32_t lane = 0u; lane < ZC_SWISS_GROUP_WIDTH; ++lane) {
        if (cg[lane] == tag) {
            mask |= (UINT32_C(1) << lane);
        }
    }
    return mask;
#endif
}

static inline void zc_smap_insert_no_rehash(ZcSwissMap *m, uint64_t key, uint64_t val) {
    uint64_t h  = zc_vmem_hash64(key);
    uint8_t  h2 = (uint8_t)(h & UINT64_C(0x7F));
    size_t   num_groups = m->capacity / ZC_SWISS_GROUP_WIDTH;
    size_t   group_mask = num_groups - 1u;
    size_t   g          = (size_t)((h >> 7u) & (uint64_t)group_mask);

    bool   has_deleted   = false;
    size_t first_deleted = 0u;

    for (size_t step = 0u; step < num_groups; ++step) {
        size_t base_slot = g * ZC_SWISS_GROUP_WIDTH;
        const uint8_t *cg = m->ctrl.base + base_slot;

        uint32_t h2_mask = zc_smap_match_byte16(cg, h2);
        while (h2_mask != 0u) {
            uint32_t lane = zc_smap_ctz16(h2_mask);
            h2_mask &= (h2_mask - 1u);
            size_t idx = base_slot + (size_t)lane;
            ZcSwissSlot s;
            memcpy(&s, m->slots.base + idx * sizeof(ZcSwissSlot), sizeof(ZcSwissSlot));
            if (s.key == key) {
                s.val = val;
                memcpy(m->slots.base + idx * sizeof(ZcSwissSlot), &s, sizeof(ZcSwissSlot));
                return;
            }
        }

        if (!has_deleted) {
            uint32_t del_mask = zc_smap_match_byte16(cg, ZC_SWISS_CTRL_DEL);
            if (del_mask != 0u) {
                has_deleted   = true;
                first_deleted = base_slot + (size_t)zc_smap_ctz16(del_mask);
            }
        }

        uint32_t empty_mask = zc_smap_match_byte16(cg, ZC_SWISS_CTRL_EMPTY);
        if (empty_mask != 0u) {
            size_t first_empty = base_slot + (size_t)zc_smap_ctz16(empty_mask);
            size_t target = has_deleted ? first_deleted : first_empty;
            if (has_deleted) {
                m->tombstones        -= 1u;
                m->reused_tombstones += 1u;
            }
            m->ctrl.base[target] = h2;
            ZcSwissSlot s;
            s.key = key;
            s.val = val;
            memcpy(m->slots.base + target * sizeof(ZcSwissSlot), &s, sizeof(ZcSwissSlot));
            m->len += 1u;
            return;
        }

        g = (g + step + 1u) & group_mask;
    }
}

static inline ZcVmemStatus zc_smap_rehash(ZcSwissMap *m, size_t new_cap) {
    ZcVmemRegion new_ctrl;
    ZcVmemRegion new_slots;
    memset(&new_ctrl, 0, sizeof(new_ctrl));
    memset(&new_slots, 0, sizeof(new_slots));

    ZcVmemStatus st = zc_smap_alloc_backing(&new_ctrl, &new_slots, new_cap);
    if (st != ZC_VMEM_OK) {
        return st;
    }

    ZcSwissMap tmp;
    memset(&tmp, 0, sizeof(tmp));
    tmp.ctrl              = new_ctrl;
    tmp.slots             = new_slots;
    tmp.capacity          = new_cap;
    tmp.reused_tombstones = m->reused_tombstones;
    tmp.rehash_count      = m->rehash_count + 1u;

    for (size_t i = 0u; i < m->capacity; ++i) {
        uint8_t c = m->ctrl.base[i];
        if ((c & UINT8_C(0x80)) == 0u) {
            ZcSwissSlot s;
            memcpy(&s, m->slots.base + i * sizeof(ZcSwissSlot), sizeof(ZcSwissSlot));
            zc_smap_insert_no_rehash(&tmp, s.key, s.val);
        }
    }

    (void)zc_vmem_release(&m->ctrl);
    (void)zc_vmem_release(&m->slots);
    *m = tmp;
    return ZC_VMEM_OK;
}

static inline ZcVmemStatus zc_smap_put(ZcSwissMap *m, uint64_t key, uint64_t val) {
    if (m == NULL || m->ctrl.base == NULL || m->slots.base == NULL || m->capacity == 0u) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }
    /* Keep (len + tombstones + 1) <= 7/8 * capacity so at least one EMPTY slot always exists */
    if ((m->len + m->tombstones + 1u) * 8u > m->capacity * 7u) {
        size_t new_cap = m->capacity;
        if (m->len * 2u >= m->capacity) {
            if (m->capacity > (SIZE_MAX >> 1u)) {
                return ZC_VMEM_ERR_OVERFLOW;
            }
            new_cap = m->capacity * 2u;
        }
        ZcVmemStatus st = zc_smap_rehash(m, new_cap);
        if (st != ZC_VMEM_OK) {
            return st;
        }
    }
    zc_smap_insert_no_rehash(m, key, val);
    return ZC_VMEM_OK;
}

static inline ZcVmemStatus zc_smap_get(const ZcSwissMap *m,
                                       uint64_t key,
                                       uint64_t *out_val) {
    if (m == NULL || m->ctrl.base == NULL || m->slots.base == NULL || m->capacity == 0u) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }
    uint64_t h  = zc_vmem_hash64(key);
    uint8_t  h2 = (uint8_t)(h & UINT64_C(0x7F));
    size_t   num_groups = m->capacity / ZC_SWISS_GROUP_WIDTH;
    size_t   group_mask = num_groups - 1u;
    size_t   g          = (size_t)((h >> 7u) & (uint64_t)group_mask);

    for (size_t step = 0u; step < num_groups; ++step) {
        size_t base_slot = g * ZC_SWISS_GROUP_WIDTH;
        const uint8_t *cg = m->ctrl.base + base_slot;

        uint32_t h2_mask = zc_smap_match_byte16(cg, h2);
        while (h2_mask != 0u) {
            uint32_t lane = zc_smap_ctz16(h2_mask);
            h2_mask &= (h2_mask - 1u);
            size_t idx = base_slot + (size_t)lane;
            ZcSwissSlot s;
            memcpy(&s, m->slots.base + idx * sizeof(ZcSwissSlot), sizeof(ZcSwissSlot));
            if (s.key == key) {
                if (out_val != NULL) {
                    *out_val = s.val;
                }
                return ZC_VMEM_OK;
            }
        }
        if (zc_smap_match_byte16(cg, ZC_SWISS_CTRL_EMPTY) != 0u) {
            return ZC_VMEM_ERR_NOT_FOUND;
        }
        g = (g + step + 1u) & group_mask;
    }
    return ZC_VMEM_ERR_NOT_FOUND;
}

static inline ZcVmemStatus zc_smap_del(ZcSwissMap *m, uint64_t key) {
    if (m == NULL || m->ctrl.base == NULL || m->slots.base == NULL || m->capacity == 0u) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }
    uint64_t h  = zc_vmem_hash64(key);
    uint8_t  h2 = (uint8_t)(h & UINT64_C(0x7F));
    size_t   num_groups = m->capacity / ZC_SWISS_GROUP_WIDTH;
    size_t   group_mask = num_groups - 1u;
    size_t   g          = (size_t)((h >> 7u) & (uint64_t)group_mask);

    for (size_t step = 0u; step < num_groups; ++step) {
        size_t base_slot = g * ZC_SWISS_GROUP_WIDTH;
        uint8_t *cg = m->ctrl.base + base_slot;

        uint32_t h2_mask = zc_smap_match_byte16(cg, h2);
        while (h2_mask != 0u) {
            uint32_t lane = zc_smap_ctz16(h2_mask);
            h2_mask &= (h2_mask - 1u);
            size_t idx = base_slot + (size_t)lane;
            ZcSwissSlot s;
            memcpy(&s, m->slots.base + idx * sizeof(ZcSwissSlot), sizeof(ZcSwissSlot));
            if (s.key == key) {
                cg[lane]       = ZC_SWISS_CTRL_DEL;
                m->len        -= 1u;
                m->tombstones += 1u;
                return ZC_VMEM_OK;
            }
        }
        if (zc_smap_match_byte16(cg, ZC_SWISS_CTRL_EMPTY) != 0u) {
            return ZC_VMEM_ERR_NOT_FOUND;
        }
        g = (g + step + 1u) & group_mask;
    }
    return ZC_VMEM_ERR_NOT_FOUND;
}

static inline size_t zc_smap_len(const ZcSwissMap *m) {
    return (m != NULL) ? m->len : 0u;
}

static inline ZcVmemStatus zc_smap_destroy(ZcSwissMap *m) {
    if (m == NULL) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }
    ZcVmemStatus s1 = zc_vmem_release(&m->ctrl);
    ZcVmemStatus s2 = zc_vmem_release(&m->slots);
    memset(m, 0, sizeof(*m));
    return (s1 != ZC_VMEM_OK) ? s1 : s2;
}

/* =========================================================================
 * 5. ZcCsrGraph: Pointerless CSR Graph + Branchless Tropical (min, +)
 * ========================================================================= */

#define ZC_CSR_INF ((int64_t)(INT64_MAX / 4))

typedef struct ZcCsrGraph {
    ZcVmemRegion row_offsets;  /* (num_verts + 1) * sizeof(uint32_t) */
    ZcVmemRegion col_targets;  /* num_edges * sizeof(uint32_t) */
    ZcVmemRegion edge_weights; /* num_edges * sizeof(int64_t) */
    uint32_t     num_verts;
    uint32_t     num_edges;
    uint32_t     built_verts;  /* Monotone construction progress in [0, num_verts] */
} ZcCsrGraph;

static inline ZcVmemStatus zc_csr_init(ZcCsrGraph *g,
                                       uint32_t num_verts,
                                       size_t max_edges_reserve,
                                       size_t commit_granularity) {
    if (g == NULL || num_verts == 0u || max_edges_reserve == 0u) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }
    memset(g, 0, sizeof(*g));

    size_t row_bytes = 0u;
    size_t col_bytes = 0u;
    size_t wgt_bytes = 0u;
    if (zc_vmem_mul_overflow((size_t)num_verts + 1u, sizeof(uint32_t), &row_bytes) ||
        zc_vmem_mul_overflow(max_edges_reserve, sizeof(uint32_t), &col_bytes) ||
        zc_vmem_mul_overflow(max_edges_reserve, sizeof(int64_t), &wgt_bytes)) {
        return ZC_VMEM_ERR_OVERFLOW;
    }

    ZcVmemStatus st = zc_vmem_reserve(&g->row_offsets, row_bytes, commit_granularity);
    if (st != ZC_VMEM_OK) {
        return st;
    }
    st = zc_vmem_ensure_committed(&g->row_offsets, row_bytes);
    if (st != ZC_VMEM_OK) {
        (void)zc_vmem_release(&g->row_offsets);
        return st;
    }
    zc_vmem_hint_filled(&g->row_offsets); /* one entry per vertex, all written */
    st = zc_vmem_reserve(&g->col_targets, col_bytes, commit_granularity);
    if (st != ZC_VMEM_OK) {
        (void)zc_vmem_release(&g->row_offsets);
        return st;
    }
    st = zc_vmem_reserve(&g->edge_weights, wgt_bytes, commit_granularity);
    if (st != ZC_VMEM_OK) {
        (void)zc_vmem_release(&g->col_targets);
        (void)zc_vmem_release(&g->row_offsets);
        return st;
    }

    uint32_t zero = 0u;
    memcpy(g->row_offsets.base, &zero, sizeof(uint32_t));
    g->num_verts   = num_verts;
    g->num_edges   = 0u;
    g->built_verts = 0u;
    return ZC_VMEM_OK;
}

static inline ZcVmemStatus zc_csr_push_edge(ZcCsrGraph *g,
                                            uint32_t target,
                                            int64_t weight) {
    if (g == NULL || g->col_targets.base == NULL || g->edge_weights.base == NULL) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }
    if (g->built_verts >= g->num_verts) {
        return ZC_VMEM_ERR_STATE;
    }
    if (target >= g->num_verts) {
        return ZC_VMEM_ERR_BOUNDS;
    }
    if (g->num_edges == UINT32_MAX) {
        return ZC_VMEM_ERR_OVERFLOW;
    }

    uint32_t e = g->num_edges;
    size_t col_off  = (size_t)e * sizeof(uint32_t);
    size_t wgt_off  = (size_t)e * sizeof(int64_t);
    size_t need_col = col_off + sizeof(uint32_t);
    size_t need_wgt = wgt_off + sizeof(int64_t);

    ZcVmemStatus st = zc_vmem_grow_filled(&g->col_targets, need_col);
    if (st != ZC_VMEM_OK) {
        return st;
    }
    st = zc_vmem_grow_filled(&g->edge_weights, need_wgt);
    if (st != ZC_VMEM_OK) {
        return st;
    }

    memcpy(g->col_targets.base + col_off, &target, sizeof(uint32_t));
    memcpy(g->edge_weights.base + wgt_off, &weight, sizeof(int64_t));
    g->num_edges               = e + 1u;
    g->col_targets.used_bytes  = need_col;
    g->edge_weights.used_bytes = need_wgt;
    return ZC_VMEM_OK;
}

static inline ZcVmemStatus zc_csr_finish_vertex(ZcCsrGraph *g) {
    if (g == NULL || g->row_offsets.base == NULL) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }
    if (g->built_verts >= g->num_verts) {
        return ZC_VMEM_ERR_STATE;
    }
    g->built_verts += 1u;
    size_t off = (size_t)g->built_verts * sizeof(uint32_t);
    memcpy(g->row_offsets.base + off, &g->num_edges, sizeof(uint32_t));
    g->row_offsets.used_bytes = off + sizeof(uint32_t);
    return ZC_VMEM_OK;
}

static inline uint32_t zc_csr_row_begin(const ZcCsrGraph *g, uint32_t u) {
    if (g == NULL || g->row_offsets.base == NULL || u >= g->num_verts) {
        return 0u;
    }
    uint32_t v = 0u;
    memcpy(&v, g->row_offsets.base + (size_t)u * sizeof(uint32_t), sizeof(uint32_t));
    return v;
}

static inline uint32_t zc_csr_row_end(const ZcCsrGraph *g, uint32_t u) {
    if (g == NULL || g->row_offsets.base == NULL || u >= g->num_verts) {
        return 0u;
    }
    uint32_t v = 0u;
    memcpy(&v, g->row_offsets.base + (size_t)(u + 1u) * sizeof(uint32_t), sizeof(uint32_t));
    return v;
}

static inline uint32_t zc_csr_edge_target(const ZcCsrGraph *g, uint32_t e) {
    if (g == NULL || g->col_targets.base == NULL || e >= g->num_edges) {
        return 0u;
    }
    uint32_t t = 0u;
    memcpy(&t, g->col_targets.base + (size_t)e * sizeof(uint32_t), sizeof(uint32_t));
    return t;
}

static inline int64_t zc_csr_edge_weight(const ZcCsrGraph *g, uint32_t e) {
    if (g == NULL || g->edge_weights.base == NULL || e >= g->num_edges) {
        return ZC_CSR_INF;
    }
    int64_t w = ZC_CSR_INF;
    memcpy(&w, g->edge_weights.base + (size_t)e * sizeof(int64_t), sizeof(int64_t));
    return w;
}

/* Pure branchless tropical (min, +) relaxation step over CSR edges.
 * Supports both out-of-place (dist_in != dist_out) and in-place (dist_in == dist_out).
 * Edge slice bounds e < g->num_edges are guaranteed by Lean Theorem 4 (csr_edge_slice_bounded). */
static inline ZcVmemStatus zc_csr_tropical_relax_step(const ZcCsrGraph *g,
                                                      const int64_t *dist_in,
                                                      int64_t *dist_out,
                                                      bool *out_changed) {
    if (g == NULL || dist_in == NULL || dist_out == NULL) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }
    if (g->built_verts != g->num_verts) {
        return ZC_VMEM_ERR_STATE;
    }
    if (dist_out != dist_in) {
        memcpy(dist_out, dist_in, (size_t)g->num_verts * sizeof(int64_t));
    }

    uint64_t changed_acc = 0u;
    for (uint32_t u = 0u; u < g->num_verts; ++u) {
        int64_t  du   = dist_in[u];
        uint32_t rbeg = zc_csr_row_begin(g, u);
        uint32_t rend = zc_csr_row_end(g, u);
        if (rend > g->num_edges) {
            return ZC_VMEM_ERR_BOUNDS;
        }
        uint64_t u_du       = (uint64_t)du;
        uint64_t reach_mask = (uint64_t)0u - (uint64_t)(du < ZC_CSR_INF);

        for (uint32_t e = rbeg; e < rend; ++e) {
            uint32_t v = 0u;
            int64_t  w = 0;
            memcpy(&v, g->col_targets.base + (size_t)e * sizeof(uint32_t), sizeof(uint32_t));
            memcpy(&w, g->edge_weights.base + (size_t)e * sizeof(int64_t), sizeof(int64_t));

            uint64_t u_sum  = u_du + (uint64_t)w;
            uint64_t u_cand = (reach_mask & u_sum) | (~reach_mask & (uint64_t)ZC_CSR_INF);
            int64_t  cand   = (int64_t)u_cand;

            int64_t  cur         = dist_out[v];
            uint64_t better      = (uint64_t)(cand < cur);
            uint64_t better_mask = (uint64_t)0u - better;
            uint64_t next_u      = (better_mask & (uint64_t)cand) | (~better_mask & (uint64_t)cur);
            dist_out[v]          = (int64_t)next_u;
            changed_acc         |= better;
        }
    }

    if (out_changed != NULL) {
        *out_changed = (changed_acc != 0u);
    }
    return ZC_VMEM_OK;
}

static inline ZcVmemStatus zc_csr_destroy(ZcCsrGraph *g) {
    if (g == NULL) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }
    ZcVmemStatus s1 = zc_vmem_release(&g->row_offsets);
    ZcVmemStatus s2 = zc_vmem_release(&g->col_targets);
    ZcVmemStatus s3 = zc_vmem_release(&g->edge_weights);
    memset(g, 0, sizeof(*g));
    if (s1 != ZC_VMEM_OK) {
        return s1;
    }
    if (s2 != ZC_VMEM_OK) {
        return s2;
    }
    return s3;
}

#if defined(__GNUC__) || defined(__clang__)
#  define ZC_VMEM_FORCE_INLINE static __attribute__((always_inline)) inline
#elif defined(_MSC_VER)
#  define ZC_VMEM_FORCE_INLINE static __forceinline
#else
#  define ZC_VMEM_FORCE_INLINE static inline
#endif

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_VMEM_H */
