/*
 * zc_mirror_ring.h - Multi-OS MMU-Mirrored Virtual Circular Buffer
 *
 * Strictly ISO C11 header-only implementation:
 *   - ZERO dynamic C heap allocation (0 malloc/calloc/realloc/free, 0 <stdlib.h>)
 *   - ZERO floating-point types or operations
 *   - Dynamic OS page/allocation granularity (sysconf(_SC_PAGESIZE) / GetSystemInfo)
 *     — never hardcodes 4096 (safe on 16 KiB ARM64/Apple Silicon & 64 KiB Windows)
 *   - Control Plane (cold init/destroy): maps [0..cap) and [cap..2*cap) to the
 *     exact same physical RAM, plus a trailing PROT_NONE security guard page on Linux.
 *   - Data Plane (hot path): strictly 0 syscalls, 0 malloc, 0 wrap-around branches;
 *     every push/pop/SIMD load across the ring seam is a single contiguous access.
 *
 * Backends:
 *   - Linux   : mmap(PROT_NONE) + memfd_create (via syscall) + 2x mmap(MAP_SHARED|MAP_FIXED)
 *               + trailing PROT_NONE security guard page (never hit on hot path)
 *   - macOS   : vm_allocate(2*cap) + vm_remap(VM_FLAGS_FIXED|VM_FLAGS_OVERWRITE)
 *   - Windows : CreateFileMappingA + VirtualAlloc/VirtualFree + 2x MapViewOfFileEx
 */

#ifndef ZC_MIRROR_RING_H
#define ZC_MIRROR_RING_H

#if !defined(_WIN32)
#  if !defined(_DEFAULT_SOURCE) && !defined(_GNU_SOURCE)
#    define _DEFAULT_SOURCE
#  endif
#endif

#ifdef __cplusplus
#  include <cstddef>
#  include <cstdint>
#  include <cstring>
#else
#  include <stddef.h>
#  include <stdint.h>
#  include <string.h>
#endif

#if defined(_WIN32)
#  ifndef WIN32_LEAN_AND_MEAN
#    define WIN32_LEAN_AND_MEAN
#  endif
#  include <windows.h>
#elif defined(__APPLE__)
#  include <mach/mach.h>
#  include <mach/vm_map.h>
#  include <unistd.h>
#else
#  include <sys/mman.h>
#  include <sys/syscall.h>
#  include <unistd.h>
#  if !defined(MAP_ANONYMOUS) && defined(MAP_ANON)
#    define MAP_ANONYMOUS MAP_ANON
#  endif
#endif

#ifdef __cplusplus
extern "C" {
#endif

#define ZC_MRING_OK         0
#define ZC_MRING_ERR_ARG    (-1)
#define ZC_MRING_ERR_MMAP   (-2)
#define ZC_MRING_ERR_FULL   (-3)
#define ZC_MRING_ERR_EMPTY  (-4)
#define ZC_MRING_ERR_BOUNDS (-5)

typedef struct ZcMirrorRing {
    uint8_t  *base;           /* Virtual base of contiguous [0 .. 2*cap) mirrored view */
    size_t    cap;            /* Power-of-2 capacity, multiple of OS granularity */
    size_t    mask;           /* cap - 1 */
    size_t    page_sz;        /* OS page / allocation granularity queried dynamically */
    size_t    map_total;      /* Total reserved bytes (2*cap + optional guard page) */
    uint64_t  head;           /* Monotone consumer byte cursor */
    uint64_t  tail;           /* Monotone producer byte cursor */
    uint8_t   has_guard_page; /* 1 when trailing PROT_NONE guard page is present */
    void     *win_mapping;    /* Win32 HANDLE on _WIN32, NULL elsewhere */
} ZcMirrorRing;

/* ============================================================================
 * Control Plane (Cold Setup / Teardown)
 * ============================================================================ */

static inline size_t zc_mirror_ring_granularity(void) {
#if defined(_WIN32)
    SYSTEM_INFO si;
    GetSystemInfo(&si);
    return (si.dwAllocationGranularity > 0u) ? (size_t)si.dwAllocationGranularity : 65536u;
#else
    long p = sysconf(_SC_PAGESIZE);
    return (p > 0) ? (size_t)p : 4096u;
#endif
}

static inline size_t zc_mirror_ring_round_pow2(size_t min_cap, size_t gran) {
    if (gran == 0u) {
        gran = 4096u;
    }
    size_t target = (min_cap > gran) ? min_cap : gran;
    /* Round up to smallest power of two >= target with overflow guard. */
    size_t cap = 1u;
    while (cap < target) {
        if (cap > (SIZE_MAX >> 1u)) {
            return 0u;
        }
        cap <<= 1u;
    }
    /* Ensure cap is an exact multiple of granularity (handles non-pow2 gran defensively). */
    if ((cap % gran) != 0u) {
        size_t rem = cap % gran;
        size_t add = gran - rem;
        if (cap > SIZE_MAX - add) {
            return 0u;
        }
        return 0u; /* Require pow2 multiple of gran */
    }
    return cap;
}

static inline int zc_mirror_ring_init(ZcMirrorRing *r, size_t min_capacity_bytes) {
    if (!r) {
        return ZC_MRING_ERR_ARG;
    }
    memset(r, 0, sizeof(*r));

    size_t gran = zc_mirror_ring_granularity();
    size_t cap = zc_mirror_ring_round_pow2(min_capacity_bytes, gran);
    if (cap == 0u || cap > (SIZE_MAX / 4u)) {
        return ZC_MRING_ERR_ARG;
    }

#if defined(_WIN32)
    size_t total = cap * 2u;
    DWORD cap_hi = (DWORD)((uint64_t)cap >> 32u);
    DWORD cap_lo = (DWORD)((uint64_t)cap & 0xFFFFFFFFu);
    HANDLE hmap = CreateFileMappingA(INVALID_HANDLE_VALUE, NULL, PAGE_READWRITE, cap_hi, cap_lo, NULL);
    if (!hmap) {
        return ZC_MRING_ERR_MMAP;
    }
    uint8_t *view0 = NULL;
    uint8_t *view1 = NULL;
    for (int attempt = 0; attempt < 16; ++attempt) {
        void *placeholder = VirtualAlloc(NULL, total, MEM_RESERVE, PAGE_NOACCESS);
        if (!placeholder) {
            break;
        }
        if (!VirtualFree(placeholder, 0, MEM_RELEASE)) {
            break;
        }
        view0 = (uint8_t *)MapViewOfFileEx(hmap, FILE_MAP_ALL_ACCESS, 0, 0, cap, placeholder);
        if (view0) {
            view1 = (uint8_t *)MapViewOfFileEx(hmap, FILE_MAP_ALL_ACCESS, 0, 0, cap, view0 + cap);
            if (view1) {
                break;
            }
            UnmapViewOfFile(view0);
            view0 = NULL;
        }
    }
    if (!view0 || !view1) {
        CloseHandle(hmap);
        return ZC_MRING_ERR_MMAP;
    }
    r->base = view0;
    r->cap = cap;
    r->mask = cap - 1u;
    r->page_sz = gran;
    r->map_total = total;
    r->has_guard_page = 0u;
    r->win_mapping = (void *)hmap;
    return ZC_MRING_OK;

#elif defined(__APPLE__)
    size_t total = cap * 2u;
    vm_address_t addr = 0;
    kern_return_t kr = vm_allocate(mach_task_self(), &addr, (vm_size_t)total, VM_FLAGS_ANYWHERE);
    if (kr != KERN_SUCCESS) {
        return ZC_MRING_ERR_MMAP;
    }
    vm_address_t alias = addr + (vm_address_t)cap;
    vm_prot_t cur_prot = VM_PROT_NONE;
    vm_prot_t max_prot = VM_PROT_NONE;
    kr = vm_remap(mach_task_self(),
                  &alias,
                  (vm_size_t)cap,
                  0,
                  VM_FLAGS_FIXED | VM_FLAGS_OVERWRITE,
                  mach_task_self(),
                  addr,
                  FALSE,
                  &cur_prot,
                  &max_prot,
                  VM_INHERIT_COPY);
    if (kr != KERN_SUCCESS) {
        (void)vm_deallocate(mach_task_self(), addr, (vm_size_t)total);
        return ZC_MRING_ERR_MMAP;
    }
    r->base = (uint8_t *)addr;
    r->cap = cap;
    r->mask = cap - 1u;
    r->page_sz = gran;
    r->map_total = total;
    r->has_guard_page = 0u;
    r->win_mapping = NULL;
    return ZC_MRING_OK;

#elif defined(__linux__) && defined(__NR_memfd_create)
    size_t total = cap * 2u + gran; /* trailing PROT_NONE security guard page */
    uint8_t *base = (uint8_t *)mmap(NULL, total, PROT_NONE,
                                    MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) {
        return ZC_MRING_ERR_MMAP;
    }
    int fd = (int)syscall(__NR_memfd_create, "zc_mirror_ring", 1u /* MFD_CLOEXEC */);
    if (fd < 0) {
        (void)munmap(base, total);
        return ZC_MRING_ERR_MMAP;
    }
    if (ftruncate(fd, (off_t)cap) != 0) {
        (void)close(fd);
        (void)munmap(base, total);
        return ZC_MRING_ERR_MMAP;
    }
    void *m0 = mmap(base, cap, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_FIXED, fd, 0);
    void *m1 = (m0 != MAP_FAILED)
        ? mmap(base + cap, cap, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_FIXED, fd, 0)
        : MAP_FAILED;
    (void)close(fd);
    if (m0 == MAP_FAILED || m1 == MAP_FAILED) {
        (void)munmap(base, total);
        return ZC_MRING_ERR_MMAP;
    }
    r->base = base;
    r->cap = cap;
    r->mask = cap - 1u;
    r->page_sz = gran;
    r->map_total = total;
    r->has_guard_page = 1u;
    r->win_mapping = NULL;
    return ZC_MRING_OK;

#else
    (void)cap;
    (void)gran;
    return ZC_MRING_ERR_MMAP;
#endif
}

static inline void zc_mirror_ring_destroy(ZcMirrorRing *r) {
    if (!r) {
        return;
    }
#if defined(_WIN32)
    if (r->base) {
        (void)UnmapViewOfFile(r->base + r->cap);
        (void)UnmapViewOfFile(r->base);
    }
    if (r->win_mapping) {
        (void)CloseHandle((HANDLE)r->win_mapping);
    }
#elif defined(__APPLE__)
    if (r->base && r->map_total > 0u) {
        (void)vm_deallocate(mach_task_self(), (vm_address_t)r->base, (vm_size_t)r->map_total);
    }
#else
    if (r->base && r->map_total > 0u) {
        (void)munmap(r->base, r->map_total);
    }
#endif
    memset(r, 0, sizeof(*r));
}

/* ============================================================================
 * Data Plane (Hot Path: 0 Syscalls, 0 Malloc, 0 Wrap-Around Branches)
 * ============================================================================ */

static inline size_t zc_mirror_ring_used(const ZcMirrorRing *r) {
    return (size_t)(r->tail - r->head);
}

static inline size_t zc_mirror_ring_free(const ZcMirrorRing *r) {
    return r->cap - (size_t)(r->tail - r->head);
}

static inline uint8_t *zc_mirror_ring_write_ptr(ZcMirrorRing *r) {
    return r->base + (size_t)(r->tail & r->mask);
}

static inline const uint8_t *zc_mirror_ring_read_ptr(const ZcMirrorRing *r) {
    return r->base + (size_t)(r->head & r->mask);
}

static inline int zc_mirror_ring_commit_write(ZcMirrorRing *r, size_t n) {
    if (!r || n > zc_mirror_ring_free(r)) {
        return ZC_MRING_ERR_FULL;
    }
    r->tail += (uint64_t)n;
    return ZC_MRING_OK;
}

static inline int zc_mirror_ring_commit_read(ZcMirrorRing *r, size_t n) {
    if (!r || n > zc_mirror_ring_used(r)) {
        return ZC_MRING_ERR_EMPTY;
    }
    r->head += (uint64_t)n;
    return ZC_MRING_OK;
}

static inline int zc_mirror_ring_push(ZcMirrorRing *r, const void *src, size_t n) {
    if (!r || (!src && n > 0u)) {
        return ZC_MRING_ERR_ARG;
    }
    if (n > zc_mirror_ring_free(r)) {
        return ZC_MRING_ERR_FULL;
    }
    if (n > 0u) {
        memcpy(zc_mirror_ring_write_ptr(r), src, n);
        r->tail += (uint64_t)n;
    }
    return ZC_MRING_OK;
}

static inline int zc_mirror_ring_pop(ZcMirrorRing *r, void *dst, size_t n) {
    if (!r || (!dst && n > 0u)) {
        return ZC_MRING_ERR_ARG;
    }
    if (n > zc_mirror_ring_used(r)) {
        return ZC_MRING_ERR_EMPTY;
    }
    if (n > 0u) {
        memcpy(dst, zc_mirror_ring_read_ptr(r), n);
        r->head += (uint64_t)n;
    }
    return ZC_MRING_OK;
}

static inline int zc_mirror_ring_peek_u32_le(const ZcMirrorRing *r, size_t rel_off, uint32_t *out) {
    if (!r || !out) {
        return ZC_MRING_ERR_ARG;
    }
    size_t used = zc_mirror_ring_used(r);
    if (rel_off > used || (used - rel_off) < 4u) {
        return ZC_MRING_ERR_BOUNDS;
    }
    const uint8_t *p = zc_mirror_ring_read_ptr(r) + rel_off;
    uint32_t v = (uint32_t)p[0]
               | ((uint32_t)p[1] << 8u)
               | ((uint32_t)p[2] << 16u)
               | ((uint32_t)p[3] << 24u);
    *out = v;
    return ZC_MRING_OK;
}

static inline int zc_mirror_ring_peek_u64_le(const ZcMirrorRing *r, size_t rel_off, uint64_t *out) {
    if (!r || !out) {
        return ZC_MRING_ERR_ARG;
    }
    size_t used = zc_mirror_ring_used(r);
    if (rel_off > used || (used - rel_off) < 8u) {
        return ZC_MRING_ERR_BOUNDS;
    }
    const uint8_t *p = zc_mirror_ring_read_ptr(r) + rel_off;
    uint64_t v = (uint64_t)p[0]
               | ((uint64_t)p[1] << 8u)
               | ((uint64_t)p[2] << 16u)
               | ((uint64_t)p[3] << 24u)
               | ((uint64_t)p[4] << 32u)
               | ((uint64_t)p[5] << 40u)
               | ((uint64_t)p[6] << 48u)
               | ((uint64_t)p[7] << 56u);
    *out = v;
    return ZC_MRING_OK;
}

#ifdef __cplusplus
}
#endif

#endif /* ZC_MIRROR_RING_H */
