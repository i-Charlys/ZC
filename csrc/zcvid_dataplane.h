/*
 * zcvid_dataplane.h - ZC 3.0 True Zero-Syscall Data Plane
 *
 * Strictly ISO C11 header-only implementation:
 *   - ZERO stdlib heap allocation (never calls malloc/calloc/realloc/free;
 *     never includes <stdlib.h>).
 *   - ZERO external library dependencies (no libxdp / libbpf).
 *   - Strict Control Plane vs Data Plane separation:
 *       * Control Plane (cold, startup / teardown only):
 *           open / fstat / ftruncate / mmap / msync / munmap
 *           (Win32: CreateFileA / CreateFileMappingA / MapViewOfFile / VirtualAlloc)
 *           socket(AF_XDP, SOCK_RAW, 0) / setsockopt(SOL_XDP, ...) / bind
 *       * Data Plane (hot loop):
 *           STRICTLY 0 SYSCALLS, 0 sk_buff allocations, 0 kernel payload copies.
 *           Only C11 <stdatomic.h> acquire/release cursor updates on
 *           cache-line-aligned (_Alignas(64)) rings + direct loads/stores into
 *           pre-mapped UMEM / mmap regions.
 *
 * Components:
 *   Part 1: ZcMappedFile   - Cross-platform persistent mmap file mapping (POSIX + Win32)
 *   Part 2: ZcUmemChannel  - Portable 4-ring (Fill/Comp/TX/RX) lock-free SPSC UMEM
 *                            data plane (threads, fork() cross-process MAP_SHARED,
 *                            or caller-supplied ZcBootArena slab), binary-compatible
 *                            with Linux AF_XDP `struct xdp_desc`, with strict frame
 *                            conservation & `-EBUSY` close guard.
 *   Part 3: ZcAfXdp        - Real Linux AF_XDP zero-copy NIC backend using raw kernel
 *                            `<linux/if_xdp.h>` + socket/setsockopt/getsockopt/mmap/bind
 *                            and XDP_USE_NEED_WAKEUP lazy TX kick.
 *
 * Honest Engineering Notes on `ZcMappedFile` (`mmap`):
 *   - On RAM-resident (warm page-cache) pages, reads and writes via `ZcMappedFile`
 *     execute with 0 syscalls directly through CPU MMU/TLB virtual address translation.
 *   - On cold disk pages not yet resident in the OS page cache, memory accesses
 *     trigger synchronous major OS page faults that stall the calling thread while
 *     the kernel fetches pages from storage.
 *   - External truncation of the backing file by another process while mapped can
 *     raise SIGBUS (POSIX) or EXCEPTION_IN_PAGE_ERROR (Win32) upon access.
 *   - For non-blocking asynchronous cold disk I/O (or O_DIRECT bypassing page cache),
 *     `io_uring` (`zcvid_io_uring.h`) remains the appropriate mechanism.
 *
 * NOTE on POSIX under strict `-std=c11`: include this header before system headers
 * (or compile with `-D_GNU_SOURCE` / `-D_DEFAULT_SOURCE`) so POSIX/Linux extensions
 * such as `MAP_ANONYMOUS`, `ftruncate`, and `if_nametoindex` are visible.
 */

#ifndef ZCVID_DATAPLANE_H
#define ZCVID_DATAPLANE_H

#if defined(__linux__) && !defined(_GNU_SOURCE)
#  define _GNU_SOURCE
#elif !defined(_WIN32) && !defined(_DEFAULT_SOURCE) && !defined(_GNU_SOURCE)
#  define _DEFAULT_SOURCE
#endif

#include <errno.h>
#include <stdalign.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if defined(_WIN32)
#  ifndef WIN32_LEAN_AND_MEAN
#    define WIN32_LEAN_AND_MEAN
#  endif
#  include <windows.h>
#  ifndef EOVERFLOW
#    define EOVERFLOW 75
#  endif
#  ifndef EMSGSIZE
#    define EMSGSIZE 90
#  endif
#  ifndef ENOSYS
#    define ENOSYS 38
#  endif
#  ifndef ENODEV
#    define ENODEV 19
#  endif
#else
#  include <fcntl.h>
#  include <sched.h>
#  include <sys/mman.h>
#  include <sys/stat.h>
#  include <sys/types.h>
#  include <unistd.h>
#  if defined(MAP_ANONYMOUS)
#    define ZC_DP_MAP_ANON MAP_ANONYMOUS
#  elif defined(MAP_ANON)
#    define ZC_DP_MAP_ANON MAP_ANON
#  elif defined(__linux__)
#    include <linux/mman.h>
#    define ZC_DP_MAP_ANON MAP_ANONYMOUS
#  else
#    error "zcvid_dataplane.h: MAP_ANONYMOUS/MAP_ANON unavailable; compile with -D_GNU_SOURCE or -D_DEFAULT_SOURCE"
#  endif
#endif

/* Compile-time detection of Linux AF_XDP kernel ABI (<linux/if_xdp.h>). */
#if defined(__linux__) && !defined(ZC_AF_XDP_DISABLE) && defined(__has_include)
#  if __has_include(<linux/if_xdp.h>)
#    include <linux/if_xdp.h>
#    include <net/if.h>
#    include <sys/socket.h>
#    ifndef AF_XDP
#      define AF_XDP 44
#    endif
#    ifndef SOL_XDP
#      define SOL_XDP 283
#    endif
#    define ZC_DP_HAVE_AF_XDP 1
#  else
#    define ZC_DP_HAVE_AF_XDP 0
#  endif
#else
#  define ZC_DP_HAVE_AF_XDP 0
#endif

#define ZC_DP_ALIGNAS(n)          _Alignas(n)
#define ZC_DP_ALIGNOF(t)          _Alignof(t)
#define ZC_DP_STATIC_ASSERT(c, m) _Static_assert(c, m)

#define ZC_DP_CACHELINE_BYTES     ((size_t)64u)
#if defined(__aarch64__) || defined(_M_ARM64)
#  define ZC_DP_L1_CACHELINE_BYTES ((uint32_t)128u)
#else
#  define ZC_DP_L1_CACHELINE_BYTES ((uint32_t)64u)
#endif
#define ZC_DP_FALLBACK_PAGE_SIZE  ((size_t)4096u)

/* =========================================================================
 * 0. Internal Overflow-Safe Helpers & Shared Binary-Compatible Descriptor
 * ========================================================================= */

/**
 * Portable UMEM packet descriptor, binary-layout-identical to Linux
 * `struct xdp_desc` ({ __u64 addr; __u32 len; __u32 options; }).
 */
typedef struct ZcUmemDesc {
    uint64_t addr;
    uint32_t len;
    uint32_t options;
} ZcUmemDesc;

ZC_DP_STATIC_ASSERT(sizeof(ZcUmemDesc) == 16u, "ZcUmemDesc must be 16 bytes");
ZC_DP_STATIC_ASSERT(sizeof(_Atomic uint32_t) == sizeof(uint32_t),
                    "_Atomic uint32_t must match 4-byte ring ABI");
ZC_DP_STATIC_ASSERT(ZC_DP_ALIGNOF(_Atomic uint32_t) == ZC_DP_ALIGNOF(uint32_t),
                    "_Atomic uint32_t alignment must match uint32_t");

#if ZC_DP_HAVE_AF_XDP
ZC_DP_STATIC_ASSERT(sizeof(ZcUmemDesc) == sizeof(struct xdp_desc),
                    "ZcUmemDesc size must match Linux struct xdp_desc");
ZC_DP_STATIC_ASSERT(offsetof(ZcUmemDesc, addr) == offsetof(struct xdp_desc, addr),
                    "ZcUmemDesc.addr offset must match struct xdp_desc.addr");
ZC_DP_STATIC_ASSERT(offsetof(ZcUmemDesc, len) == offsetof(struct xdp_desc, len),
                    "ZcUmemDesc.len offset must match struct xdp_desc.len");
ZC_DP_STATIC_ASSERT(offsetof(ZcUmemDesc, options) == offsetof(struct xdp_desc, options),
                    "ZcUmemDesc.options offset must match struct xdp_desc.options");
#endif

static inline bool zc_dp_is_pow2_size(size_t x) {
    return (x != 0u) && ((x & (x - 1u)) == 0u);
}

static inline bool zc_dp_is_pow2_u32(uint32_t x) {
    return (x != 0u) && ((x & (x - 1u)) == 0u);
}

static inline uint32_t zc_dp_ctz_pow2_u32(uint32_t x) {
    if (x == 0u) {
        return 0u;
    }
#if defined(__GNUC__) || defined(__clang__)
    return (uint32_t)__builtin_ctz(x);
#else
    uint32_t s = 0u;
    while (x > 1u) {
        x >>= 1u;
        s++;
    }
    return s;
#endif
}

/* Self-contained Granlund-Montgomery exact uint32 magic-division init
 * (mirrors Lean-4-certified `ZcvidMagicDivSimd.magicInit`, 0 heap/deps). */
static inline uint32_t zc_dp_floor_log2_u32(uint32_t d) {
    uint32_t l = 0u;
    if (d >= 0x10000u) { d >>= 16u; l += 16u; }
    if (d >= 0x100u)   { d >>= 8u;  l += 8u;  }
    if (d >= 0x10u)    { d >>= 4u;  l += 4u;  }
    if (d >= 0x4u)     { d >>= 2u;  l += 2u;  }
    if (d >= 0x2u)     { l += 1u; }
    return l;
}

static inline void zc_dp_magic_u32_init(
    uint32_t  d,
    uint32_t *out_mult,
    uint32_t *out_shift,
    uint32_t *out_add
) {
    if (d <= 1u) {
        *out_mult  = 0u;
        *out_shift = 0u;
        *out_add   = 0u;
        return;
    }
    uint32_t l = zc_dp_floor_log2_u32(d);
    if ((d & (d - 1u)) == 0u) {
        *out_mult  = 0x80000000u;
        *out_shift = l - 1u;
        *out_add   = 0u;
        return;
    }
    uint64_t b_lo    = UINT64_C(1) << (32u + l);
    uint64_t b_lo_m1 = b_lo - UINT64_C(1);
    uint64_t m_lo    = (b_lo_m1 / (uint64_t)d) + UINT64_C(1);
    uint64_t e_lo    = (uint64_t)(d - 1u) - (b_lo_m1 % (uint64_t)d);
    if (e_lo * UINT64_C(0xFFFFFFFF) < b_lo) {
        *out_mult  = (uint32_t)m_lo;
        *out_shift = l;
        *out_add   = 0u;
        return;
    }
    uint32_t s       = l + 1u;
    uint64_t b_hi_m1 = (s == 32u) ? UINT64_MAX : ((UINT64_C(1) << (32u + s)) - UINT64_C(1));
    uint64_t m_hi    = (b_hi_m1 / (uint64_t)d) + UINT64_C(1);
    *out_mult  = (uint32_t)(m_hi - (UINT64_C(1) << 32u));
    *out_shift = s;
    *out_add   = 1u;
}

static inline bool zc_dp_align_up(size_t val, size_t align, size_t *out) {
    if (!zc_dp_is_pow2_size(align) || out == NULL) {
        return false;
    }
    size_t mask = align - 1u;
    if (val > SIZE_MAX - mask) {
        return false;
    }
    *out = (val + mask) & ~mask;
    return true;
}

static inline bool zc_dp_mul_size(size_t a, size_t b, size_t *out) {
    if (out == NULL) {
        return false;
    }
    if (a != 0u && b > SIZE_MAX / a) {
        return false;
    }
    *out = a * b;
    return true;
}

static inline bool zc_dp_add_size(size_t a, size_t b, size_t *out) {
    if (out == NULL || a > SIZE_MAX - b) {
        return false;
    }
    *out = a + b;
    return true;
}

static inline size_t zc_dp_os_page_size(void) {
#if defined(_WIN32)
    SYSTEM_INFO si;
    GetSystemInfo(&si);
    size_t ps = (size_t)si.dwPageSize;
    if (ps < ZC_DP_CACHELINE_BYTES || !zc_dp_is_pow2_size(ps)) {
        return ZC_DP_FALLBACK_PAGE_SIZE;
    }
    return ps;
#else
#  if defined(_SC_PAGESIZE)
    long ps = sysconf(_SC_PAGESIZE);
#  elif defined(_SC_PAGE_SIZE)
    long ps = sysconf(_SC_PAGE_SIZE);
#  else
    long ps = (long)ZC_DP_FALLBACK_PAGE_SIZE;
#  endif
    if (ps <= 0) {
        return ZC_DP_FALLBACK_PAGE_SIZE;
    }
    size_t ups = (size_t)ps;
    if (ups < ZC_DP_CACHELINE_BYTES || !zc_dp_is_pow2_size(ups)) {
        return ZC_DP_FALLBACK_PAGE_SIZE;
    }
    return ups;
#endif
}

static inline int zc_dp_neg_errno(int fallback) {
    int e = errno;
    return -(e != 0 ? e : fallback);
}

#if defined(_WIN32)
static inline int zc_dp_win32_err_to_neg_errno(DWORD err) {
    switch (err) {
        case ERROR_FILE_NOT_FOUND:
        case ERROR_PATH_NOT_FOUND:
            return -ENOENT;
        case ERROR_ACCESS_DENIED:
        case ERROR_SHARING_VIOLATION:
            return -EACCES;
        case ERROR_INVALID_PARAMETER:
        case ERROR_INVALID_NAME:
            return -EINVAL;
        case ERROR_NOT_ENOUGH_MEMORY:
        case ERROR_OUTOFMEMORY:
            return -ENOMEM;
        case ERROR_DISK_FULL:
            return -ENOSPC;
        default:
            return -EIO;
    }
}
#endif

/* =========================================================================
 * 0b. Portable Hardware-Wall Primitives (Mur #1 / Mur #3, 0 malloc)
 * ========================================================================= */

/** Portable spin-wait hint (prevents pipeline speculation storms & power burn). */
static inline void zc_dp_cpu_pause(void) {
#if defined(__aarch64__) && (defined(__GNUC__) || defined(__clang__))
    __asm__ __volatile__("yield" ::: "memory");
#elif (defined(__x86_64__) || defined(__i386__)) && (defined(__GNUC__) || defined(__clang__))
    __asm__ __volatile__("pause" ::: "memory");
#elif defined(_WIN32)
    YieldProcessor();
#else
    atomic_thread_fence(memory_order_seq_cst);
#endif
}

/** Portable L1 read-prefetch hint (temporal locality level 3). */
static inline void zc_dp_prefetch_r(const void *ptr) {
#if defined(__GNUC__) || defined(__clang__)
    __builtin_prefetch(ptr, 0, 3);
#else
    (void)ptr;
#endif
}

/** Best-effort Transparent Huge Pages advisory (TLB-miss reduction, Mur #1). */
static inline int zc_dp_advise_hugepages(void *ptr, size_t len) {
    if (ptr == NULL || len == 0u) {
        return -EINVAL;
    }
#if defined(__linux__) && defined(MADV_HUGEPAGE)
    if (madvise(ptr, len, MADV_HUGEPAGE) != 0) {
        return zc_dp_neg_errno(ENOSYS);
    }
    return 0;
#else
    (void)ptr;
    (void)len;
    return -ENOSYS;
#endif
}

/** Best-effort memory pinning into physical RAM (never fails hard in containers). */
static inline int zc_dp_mlock_region(const void *ptr, size_t len) {
    if (ptr == NULL || len == 0u) {
        return -EINVAL;
    }
#if defined(_WIN32)
    if (!VirtualLock((LPVOID)(uintptr_t)ptr, len)) {
        return zc_dp_win32_err_to_neg_errno(GetLastError());
    }
    return 0;
#else
    if (mlock(ptr, len) != 0) {
        return zc_dp_neg_errno(EPERM);
    }
    return 0;
#endif
}

/** Best-effort core affinity pinning for the calling thread (Mur #3). */
static inline int zc_dp_pin_current_thread(uint32_t core_id) {
#if defined(_WIN32)
    if (core_id >= (uint32_t)(sizeof(DWORD_PTR) * 8u)) {
        return -EINVAL;
    }
    DWORD_PTR mask = ((DWORD_PTR)1u) << core_id;
    if (SetThreadAffinityMask(GetCurrentThread(), mask) == 0) {
        return zc_dp_win32_err_to_neg_errno(GetLastError());
    }
    return 0;
#elif defined(__linux__) && defined(CPU_ZERO) && defined(CPU_SET)
    if (core_id >= (uint32_t)CPU_SETSIZE) {
        return -EINVAL;
    }
    cpu_set_t set;
    CPU_ZERO(&set);
    CPU_SET((int)core_id, &set);
    if (sched_setaffinity(0, sizeof(set), &set) != 0) {
        return zc_dp_neg_errno(EPERM);
    }
    return 0;
#else
    (void)core_id;
    return -ENOSYS;
#endif
}

/* =========================================================================
 * PART 1: Persistent `mmap` File Mapping (`ZcMappedFile`)
 * ========================================================================= */

typedef struct ZcMappedFile {
    uint8_t *base;              /* Mapped virtual address (NULL when closed) */
    size_t   len;               /* Exact mapped byte length */
    bool     writable;          /* True when opened with zc_mmap_open_rw */
#if defined(_WIN32)
    HANDLE   file_handle;
    HANDLE   map_handle;
#else
    int      fd;                /* Backing file descriptor (-1 when closed) */
#endif
    uint64_t hot_path_syscalls; /* Strictly 0 on all data-plane reads/writes */
} ZcMappedFile;

static inline void zc_mmap_reset_fields(ZcMappedFile *mf) {
    memset(mf, 0, sizeof(*mf));
#if defined(_WIN32)
    mf->file_handle = INVALID_HANDLE_VALUE;
    mf->map_handle  = NULL;
#else
    mf->fd = -1;
#endif
}

/**
 * Control Plane: open an existing non-empty regular file read-only and map it
 * persistently into virtual memory. Returns 0 on success or -errno on failure.
 */
static inline int zc_mmap_open_ro(ZcMappedFile *mf, const char *path) {
    if (mf == NULL) {
        return -EINVAL;
    }
    zc_mmap_reset_fields(mf);
    if (path == NULL || path[0] == '\0') {
        return -EINVAL;
    }

#if defined(_WIN32)
    HANDLE fh = CreateFileA(
        path,
        GENERIC_READ,
        FILE_SHARE_READ | FILE_SHARE_WRITE,
        NULL,
        OPEN_EXISTING,
        FILE_ATTRIBUTE_NORMAL,
        NULL
    );
    if (fh == INVALID_HANDLE_VALUE) {
        return zc_dp_win32_err_to_neg_errno(GetLastError());
    }

    LARGE_INTEGER fsz;
    if (!GetFileSizeEx(fh, &fsz)) {
        DWORD e = GetLastError();
        CloseHandle(fh);
        return zc_dp_win32_err_to_neg_errno(e);
    }
    if (fsz.QuadPart <= 0) {
        CloseHandle(fh);
        return -EINVAL;
    }
    if ((uint64_t)fsz.QuadPart > (uint64_t)SIZE_MAX) {
        CloseHandle(fh);
        return -EOVERFLOW;
    }
    size_t len = (size_t)fsz.QuadPart;

    HANDLE mh = CreateFileMappingA(fh, NULL, PAGE_READONLY, 0, 0, NULL);
    if (mh == NULL) {
        DWORD e = GetLastError();
        CloseHandle(fh);
        return zc_dp_win32_err_to_neg_errno(e);
    }

    void *view = MapViewOfFile(mh, FILE_MAP_READ, 0, 0, len);
    if (view == NULL) {
        DWORD e = GetLastError();
        CloseHandle(mh);
        CloseHandle(fh);
        return zc_dp_win32_err_to_neg_errno(e);
    }

    mf->base              = (uint8_t *)view;
    mf->len               = len;
    mf->writable          = false;
    mf->file_handle       = fh;
    mf->map_handle        = mh;
    mf->hot_path_syscalls = 0u;
    return 0;
#else
    int fd;
    do {
        fd = open(path, O_RDONLY);
    } while (fd < 0 && errno == EINTR);
    if (fd < 0) {
        return zc_dp_neg_errno(ENOENT);
    }

    struct stat st;
    if (fstat(fd, &st) != 0) {
        int err = zc_dp_neg_errno(EIO);
        (void)close(fd);
        return err;
    }
    if (!S_ISREG(st.st_mode) || st.st_size <= 0) {
        (void)close(fd);
        return -EINVAL;
    }
    if ((uint64_t)st.st_size > (uint64_t)SIZE_MAX) {
        (void)close(fd);
        return -EOVERFLOW;
    }
    size_t len = (size_t)st.st_size;

    void *ptr = mmap(NULL, len, PROT_READ, MAP_SHARED, fd, (off_t)0);
    if (ptr == MAP_FAILED) {
        int err = zc_dp_neg_errno(ENOMEM);
        (void)close(fd);
        return err;
    }

    mf->base              = (uint8_t *)ptr;
    mf->len               = len;
    mf->writable          = false;
    mf->fd                = fd;
    mf->hot_path_syscalls = 0u;
    return 0;
#endif
}

/**
 * Control Plane: open or create a file, size it to `size_bytes`, and map it
 * read-write (`PROT_READ | PROT_WRITE`, `MAP_SHARED`). Returns 0 or -errno.
 */
static inline int zc_mmap_open_rw(ZcMappedFile *mf, const char *path, size_t size_bytes) {
    if (mf == NULL) {
        return -EINVAL;
    }
    zc_mmap_reset_fields(mf);
    if (path == NULL || path[0] == '\0' || size_bytes == 0u) {
        return -EINVAL;
    }

#if defined(_WIN32)
    if ((uint64_t)size_bytes > (uint64_t)INT64_MAX) {
        return -EOVERFLOW;
    }
    HANDLE fh = CreateFileA(
        path,
        GENERIC_READ | GENERIC_WRITE,
        FILE_SHARE_READ | FILE_SHARE_WRITE,
        NULL,
        OPEN_ALWAYS,
        FILE_ATTRIBUTE_NORMAL,
        NULL
    );
    if (fh == INVALID_HANDLE_VALUE) {
        return zc_dp_win32_err_to_neg_errno(GetLastError());
    }

    LARGE_INTEGER target;
    target.QuadPart = (LONGLONG)size_bytes;
    if (!SetFilePointerEx(fh, target, NULL, FILE_BEGIN) || !SetEndOfFile(fh)) {
        DWORD e = GetLastError();
        CloseHandle(fh);
        return zc_dp_win32_err_to_neg_errno(e);
    }

    DWORD hi = (DWORD)(((uint64_t)size_bytes) >> 32u);
    DWORD lo = (DWORD)(((uint64_t)size_bytes) & UINT64_C(0xFFFFFFFF));
    HANDLE mh = CreateFileMappingA(fh, NULL, PAGE_READWRITE, hi, lo, NULL);
    if (mh == NULL) {
        DWORD e = GetLastError();
        CloseHandle(fh);
        return zc_dp_win32_err_to_neg_errno(e);
    }

    void *view = MapViewOfFile(mh, FILE_MAP_ALL_ACCESS, 0, 0, size_bytes);
    if (view == NULL) {
        DWORD e = GetLastError();
        CloseHandle(mh);
        CloseHandle(fh);
        return zc_dp_win32_err_to_neg_errno(e);
    }

    mf->base              = (uint8_t *)view;
    mf->len               = size_bytes;
    mf->writable          = true;
    mf->file_handle       = fh;
    mf->map_handle        = mh;
    mf->hot_path_syscalls = 0u;
    return 0;
#else
    if ((uint64_t)size_bytes > (uint64_t)INT64_MAX) {
        return -EOVERFLOW;
    }
    int fd;
    do {
        fd = open(path, O_RDWR | O_CREAT, (mode_t)0600);
    } while (fd < 0 && errno == EINTR);
    if (fd < 0) {
        return zc_dp_neg_errno(EIO);
    }

    int tr;
    do {
        tr = ftruncate(fd, (off_t)size_bytes);
    } while (tr < 0 && errno == EINTR);
    if (tr != 0) {
        int err = zc_dp_neg_errno(EIO);
        (void)close(fd);
        return err;
    }

    void *ptr = mmap(NULL, size_bytes, PROT_READ | PROT_WRITE, MAP_SHARED, fd, (off_t)0);
    if (ptr == MAP_FAILED) {
        int err = zc_dp_neg_errno(ENOMEM);
        (void)close(fd);
        return err;
    }

    mf->base              = (uint8_t *)ptr;
    mf->len               = size_bytes;
    mf->writable          = true;
    mf->fd                = fd;
    mf->hot_path_syscalls = 0u;
    return 0;
#endif
}

/** Data Plane (0 syscalls on warm RAM pages): read-only mapped base pointer. */
static inline const uint8_t *zc_mmap_data_const(const ZcMappedFile *mf) {
    return (mf != NULL) ? (const uint8_t *)mf->base : NULL;
}

/** Data Plane (0 syscalls on warm RAM pages): mutable base pointer (NULL if RO). */
static inline uint8_t *zc_mmap_data_mut(ZcMappedFile *mf) {
    return (mf != NULL && mf->writable) ? mf->base : NULL;
}

/** Data Plane (0 syscalls): exact mapped file length in bytes. */
static inline size_t zc_mmap_len(const ZcMappedFile *mf) {
    return (mf != NULL && mf->base != NULL) ? mf->len : 0u;
}

/** Data Plane (0 syscalls on warm RAM pages): bounds-checked read slice. */
static inline int zc_mmap_read_slice(
    const ZcMappedFile *mf,
    size_t              offset,
    void               *dst,
    size_t              count
) {
    if (mf == NULL || mf->base == NULL) {
        return -EINVAL;
    }
    if (count > 0u && dst == NULL) {
        return -EINVAL;
    }
    if (offset > mf->len || count > mf->len - offset) {
        return -ERANGE;
    }
    if (count > 0u) {
        memcpy(dst, mf->base + offset, count);
    }
    return 0;
}

/** Data Plane (0 syscalls on warm RAM pages): bounds-checked write slice. */
static inline int zc_mmap_write_slice(
    ZcMappedFile *mf,
    size_t        offset,
    const void   *src,
    size_t        count
) {
    if (mf == NULL || mf->base == NULL) {
        return -EINVAL;
    }
    if (!mf->writable) {
        return -EACCES;
    }
    if (count > 0u && src == NULL) {
        return -EINVAL;
    }
    if (offset > mf->len || count > mf->len - offset) {
        return -ERANGE;
    }
    if (count > 0u) {
        memcpy(mf->base + offset, src, count);
    }
    return 0;
}

/** Control Plane: flush dirty pages to backing storage. */
static inline int zc_mmap_sync(ZcMappedFile *mf) {
    if (mf == NULL || mf->base == NULL) {
        return -EINVAL;
    }
    if (!mf->writable) {
        return 0;
    }
#if defined(_WIN32)
    if (!FlushViewOfFile((LPCVOID)mf->base, mf->len)) {
        return zc_dp_win32_err_to_neg_errno(GetLastError());
    }
    if (mf->file_handle != INVALID_HANDLE_VALUE && !FlushFileBuffers(mf->file_handle)) {
        return zc_dp_win32_err_to_neg_errno(GetLastError());
    }
    return 0;
#else
    if (msync((void *)mf->base, mf->len, MS_SYNC) != 0) {
        return zc_dp_neg_errno(EIO);
    }
    return 0;
#endif
}

/** Control Plane: unmap and close backing descriptor. Strictly idempotent. */
static inline int zc_mmap_close(ZcMappedFile *mf) {
    if (mf == NULL) {
        return -EINVAL;
    }
    if (mf->base == NULL) {
        zc_mmap_reset_fields(mf);
        return 0;
    }
    int rc = 0;
#if defined(_WIN32)
    if (mf->base != NULL) {
        if (!UnmapViewOfFile((LPCVOID)mf->base)) {
            rc = zc_dp_win32_err_to_neg_errno(GetLastError());
        }
    }
    if (mf->map_handle != NULL) {
        if (!CloseHandle(mf->map_handle) && rc == 0) {
            rc = zc_dp_win32_err_to_neg_errno(GetLastError());
        }
    }
    if (mf->file_handle != INVALID_HANDLE_VALUE && mf->file_handle != NULL) {
        if (!CloseHandle(mf->file_handle) && rc == 0) {
            rc = zc_dp_win32_err_to_neg_errno(GetLastError());
        }
    }
    zc_mmap_reset_fields(mf);
    return rc;
#else
    if (mf->len > 0u) {
        if (munmap((void *)mf->base, mf->len) != 0) {
            rc = zc_dp_neg_errno(EIO);
        }
    }
    if (mf->fd >= 0) {
        if (close(mf->fd) != 0 && rc == 0) {
            rc = zc_dp_neg_errno(EIO);
        }
    }
    zc_mmap_reset_fields(mf);
    return rc;
#endif
}

/* =========================================================================
 * PART 2: Portable Zero-Syscall UMEM 4-Ring Data Plane (`ZcUmemChannel`)
 * ========================================================================= */

#define ZC_UMEM_MIN_FRAMES      ((uint32_t)2u)
#define ZC_UMEM_MAX_FRAMES      ((uint32_t)65536u)
#define ZC_UMEM_MIN_FRAME_SIZE  ((uint32_t)64u)
#define ZC_UMEM_MAX_FRAME_SIZE  ((uint32_t)1048576u)

typedef enum ZcUmemFrameState {
    ZC_UMEM_FRAME_FREE        = 0u, /* Owned by TX free stack */
    ZC_UMEM_FRAME_TX_ACQUIRED = 1u, /* Checked out via zc_umem_tx_acquire */
    ZC_UMEM_FRAME_TX_QUEUED   = 2u, /* Published in TX ring, waiting for RX */
    ZC_UMEM_FRAME_RX_OWNED    = 3u, /* Polled by RX, waiting for zc_umem_rx_release */
    ZC_UMEM_FRAME_COMP_QUEUED = 4u  /* Published in Completion ring, waiting for reclaim */
} ZcUmemFrameState;

/**
 * Cache-line-separated lock-free SPSC ring cursors (eliminates false sharing
 * between producer core and consumer core on both x86-64 and ARM64).
 */
typedef struct ZcUmemRingCursors {
    ZC_DP_ALIGNAS(64) _Atomic uint32_t prod;
    ZC_DP_ALIGNAS(64) _Atomic uint32_t cons;
} ZcUmemRingCursors;

ZC_DP_STATIC_ASSERT(offsetof(ZcUmemRingCursors, cons) >= 64u,
                    "Ring producer and consumer cursors must occupy distinct cache lines");

/**
 * Shared control block residing at offset 0 of the single `MAP_SHARED` region
 * (or caller-supplied `ZcBootArena` slab) so threads AND `fork()`ed processes
 * share the exact same 4 rings, ownership counters, and UMEM frames with 0 syscalls.
 */
typedef struct ZcUmemSharedRegion {
    /* Exact 4-ring AF_XDP cursor layout: Fill, Completion, TX, RX */
    ZcUmemRingCursors fill;
    ZcUmemRingCursors comp;
    ZcUmemRingCursors tx;
    ZcUmemRingCursors rx;

    /* Ownership / conservation counters on dedicated cache lines */
    ZC_DP_ALIGNAS(64) _Atomic uint32_t tx_checked_out;
    _Atomic uint32_t                   tx_in_flight;
    _Atomic uint64_t                   tx_packets;
    uint32_t                           tx_free_top; /* Exclusively TX-owned */

    ZC_DP_ALIGNAS(64) _Atomic uint32_t rx_in_flight;
    _Atomic uint64_t                   rx_packets;

    /* Immutable geometry & byte offsets inside this shared region */
    ZC_DP_ALIGNAS(64) uint32_t frame_count;
    uint32_t                   frame_size;
    uint32_t                   frame_stride;
    uint32_t                   frame_shift;
    uint32_t                   frame_stride_shift;
    uint32_t                   frame_stride_is_pow2;
    uint32_t                   stride_magic_d;
    uint32_t                   stride_magic_mult;
    uint32_t                   stride_magic_shift;
    uint32_t                   stride_magic_add;
    uint32_t                   ring_mask;
    size_t                     off_fill_ring;
    size_t                     off_comp_ring;
    size_t                     off_tx_ring;
    size_t                     off_rx_ring;
    size_t                     off_tx_free_stack;
    size_t                     off_frame_states;
    size_t                     off_umem;
    size_t                     total_bytes;
} ZcUmemSharedRegion;

typedef struct ZcUmemChannel {
    ZcUmemSharedRegion *shm;
    uint8_t            *umem;
    size_t              map_bytes;
    uint32_t            frame_count;
    uint32_t            frame_size;
    uint32_t            frame_stride;
    uint32_t            ring_mask;
    bool                owns_mapping;
    uint64_t            hot_path_syscalls; /* Strictly 0 */

    /* TX-owned local cached remote indices (isolated cache line, zero false sharing) */
    ZC_DP_ALIGNAS(64) uint32_t cached_cons;      /* Cached shm->tx.cons */
    uint32_t                   cached_comp_prod; /* Cached shm->comp.prod */

    /* RX-owned local cached remote index (isolated cache line, zero false sharing) */
    ZC_DP_ALIGNAS(64) uint32_t cached_prod;      /* Cached shm->tx.prod */
} ZcUmemChannel;

ZC_DP_STATIC_ASSERT(offsetof(ZcUmemChannel, cached_prod) >=
                    offsetof(ZcUmemChannel, cached_cons) + 64u,
                    "TX cached_cons and RX cached_prod must occupy distinct cache lines");

typedef struct ZcUmemLayout {
    size_t off_fill_ring;
    size_t off_comp_ring;
    size_t off_tx_ring;
    size_t off_rx_ring;
    size_t off_tx_free_stack;
    size_t off_frame_states;
    size_t off_umem;
    size_t total_bytes;
} ZcUmemLayout;

/**
 * Brique 8 Coprime UMEM Stride (mirrors `lean4/ZcvidAlgebraicLayout.lean`):
 * Given a frame size, returns the minimal cache-line-aligned stride >= frame_size
 * spanning an odd number of hardware L1 cache lines (128 B on AArch64, 64 B on
 * x86-64/other). For any power-of-2 frame_size >= 2 * line (e.g. 2048 B), this
 * returns `frame_size + cacheline` (2176 B on AArch64, 2112 B on x86-64), so
 * `gcd(stride / line, 2^k) == 1`, guaranteeing a conflict-free bijection over
 * every power-of-2 L1 cache-set count.
 */
static inline uint32_t zc_umem_coprime_frame_stride(uint32_t frame_size) {
    const uint32_t line = ZC_DP_L1_CACHELINE_BYTES;
    if (frame_size == 0u || frame_size > UINT32_MAX - line) {
        return 0u;
    }
    uint32_t lines = 1u + ((frame_size - 1u) / line);
    if ((lines & 1u) == 0u) {
        lines += 1u;
    }
    if (lines > UINT32_MAX / line) {
        return 0u;
    }
    return lines * line;
}

static inline uint64_t zc_umem_idx_to_addr(const ZcUmemSharedRegion *shm, uint32_t idx) {
    if (shm->frame_stride_is_pow2 != 0u) {
        return ((uint64_t)idx) << shm->frame_stride_shift;
    }
    return (uint64_t)idx * (uint64_t)shm->frame_stride;
}

static inline uint32_t zc_umem_addr_to_idx(const ZcUmemSharedRegion *shm, uint64_t addr) {
    if (shm->frame_stride_is_pow2 != 0u) {
        return (uint32_t)(addr >> shm->frame_stride_shift);
    }
    /* Exact O(1) Granlund-Montgomery shift/mul (frame_stride is always a multiple of 64 B):
     * floor(addr / (64 * d)) == floor(floor(addr / 64) / d) for all addr >= 0, d >= 1. */
    uint64_t cl = addr >> 6u;
    if (cl <= (uint64_t)UINT32_MAX && shm->stride_magic_d > 1u) {
        uint32_t x  = (uint32_t)cl;
        uint32_t q0 = (uint32_t)(((uint64_t)x * (uint64_t)shm->stride_magic_mult) >> 32u);
        if (shm->stride_magic_add != 0u) {
            uint32_t t = q0 + ((x - q0) >> 1u);
            return t >> (shm->stride_magic_shift - 1u);
        }
        return q0 >> shm->stride_magic_shift;
    }
    if (shm->stride_magic_d == 1u && cl <= (uint64_t)UINT32_MAX) {
        return (uint32_t)cl;
    }
    return (uint32_t)(addr / (uint64_t)shm->frame_stride);
}

static inline bool zc_umem_compute_layout_strided(
    uint32_t      frame_count,
    uint32_t      frame_size,
    uint32_t      frame_stride,
    ZcUmemLayout *out
) {
    if (out == NULL ||
        !zc_dp_is_pow2_u32(frame_count) ||
        frame_count < ZC_UMEM_MIN_FRAMES ||
        frame_count > ZC_UMEM_MAX_FRAMES ||
        !zc_dp_is_pow2_u32(frame_size) ||
        frame_size < ZC_UMEM_MIN_FRAME_SIZE ||
        frame_size > ZC_UMEM_MAX_FRAME_SIZE ||
        frame_stride < frame_size ||
        (frame_stride % (uint32_t)ZC_DP_CACHELINE_BYTES) != 0u) {
        return false;
    }

    size_t cur = 0u;
    size_t sz  = 0u;
    size_t n   = (size_t)frame_count;

    if (!zc_dp_align_up(sizeof(ZcUmemSharedRegion), ZC_DP_CACHELINE_BYTES, &cur)) {
        return false;
    }

    /* Fill ring: uint64_t[N] */
    out->off_fill_ring = cur;
    if (!zc_dp_mul_size(n, sizeof(uint64_t), &sz) ||
        !zc_dp_add_size(cur, sz, &cur) ||
        !zc_dp_align_up(cur, ZC_DP_CACHELINE_BYTES, &cur)) {
        return false;
    }

    /* Completion ring: uint64_t[N] */
    out->off_comp_ring = cur;
    if (!zc_dp_mul_size(n, sizeof(uint64_t), &sz) ||
        !zc_dp_add_size(cur, sz, &cur) ||
        !zc_dp_align_up(cur, ZC_DP_CACHELINE_BYTES, &cur)) {
        return false;
    }

    /* TX ring: ZcUmemDesc[N] */
    out->off_tx_ring = cur;
    if (!zc_dp_mul_size(n, sizeof(ZcUmemDesc), &sz) ||
        !zc_dp_add_size(cur, sz, &cur) ||
        !zc_dp_align_up(cur, ZC_DP_CACHELINE_BYTES, &cur)) {
        return false;
    }

    /* RX ring: ZcUmemDesc[N] */
    out->off_rx_ring = cur;
    if (!zc_dp_mul_size(n, sizeof(ZcUmemDesc), &sz) ||
        !zc_dp_add_size(cur, sz, &cur) ||
        !zc_dp_align_up(cur, ZC_DP_CACHELINE_BYTES, &cur)) {
        return false;
    }

    /* TX-owned free frame stack: uint32_t[N] */
    out->off_tx_free_stack = cur;
    if (!zc_dp_mul_size(n, sizeof(uint32_t), &sz) ||
        !zc_dp_add_size(cur, sz, &cur) ||
        !zc_dp_align_up(cur, ZC_DP_CACHELINE_BYTES, &cur)) {
        return false;
    }

    /* Per-frame ownership states: _Atomic uint8_t[N] */
    out->off_frame_states = cur;
    if (!zc_dp_mul_size(n, sizeof(_Atomic uint8_t), &sz) ||
        !zc_dp_add_size(cur, sz, &cur)) {
        return false;
    }

    /* Align UMEM frame slab to max(64, frame_size capped at 4096) */
    size_t umem_align = ((size_t)frame_size < (size_t)4096u) ? (size_t)frame_size : (size_t)4096u;
    if (umem_align < ZC_DP_CACHELINE_BYTES) {
        umem_align = ZC_DP_CACHELINE_BYTES;
    }
    if (!zc_dp_align_up(cur, umem_align, &cur)) {
        return false;
    }

    out->off_umem = cur;
    if (!zc_dp_mul_size(n, (size_t)frame_stride, &sz) ||
        !zc_dp_add_size(cur, sz, &cur) ||
        !zc_dp_align_up(cur, ZC_DP_CACHELINE_BYTES, &cur)) {
        return false;
    }

    out->total_bytes = cur;
    return true;
}

static inline bool zc_umem_compute_layout(
    uint32_t      frame_count,
    uint32_t      frame_size,
    ZcUmemLayout *out
) {
    return zc_umem_compute_layout_strided(frame_count, frame_size, frame_size, out);
}

/** Returns exact slab size (bytes) required for `zc_umem_channel_init_from_slab`. */
static inline size_t zc_umem_channel_required_bytes(uint32_t frame_count, uint32_t frame_size) {
    ZcUmemLayout lay;
    if (!zc_umem_compute_layout(frame_count, frame_size, &lay)) {
        return 0u;
    }
    return lay.total_bytes;
}

/* Strict-aliasing-safe ring slot accessors */
static inline void zc_umem_write_desc(
    ZcUmemSharedRegion *shm,
    size_t              ring_off,
    uint32_t            slot,
    const ZcUmemDesc   *d
) {
    uint8_t *base = (uint8_t *)shm + ring_off;
    memcpy(base + (size_t)slot * sizeof(ZcUmemDesc), d, sizeof(*d));
}

static inline void zc_umem_read_desc(
    const ZcUmemSharedRegion *shm,
    size_t                    ring_off,
    uint32_t                  slot,
    ZcUmemDesc               *out_d
) {
    const uint8_t *base = (const uint8_t *)shm + ring_off;
    memcpy(out_d, base + (size_t)slot * sizeof(ZcUmemDesc), sizeof(*out_d));
}

static inline void zc_umem_write_u64(
    ZcUmemSharedRegion *shm,
    size_t              ring_off,
    uint32_t            slot,
    uint64_t            val
) {
    uint8_t *base = (uint8_t *)shm + ring_off;
    memcpy(base + (size_t)slot * sizeof(uint64_t), &val, sizeof(val));
}

static inline uint64_t zc_umem_read_u64(
    const ZcUmemSharedRegion *shm,
    size_t                    ring_off,
    uint32_t                  slot
) {
    const uint8_t *base = (const uint8_t *)shm + ring_off;
    uint64_t val = 0u;
    memcpy(&val, base + (size_t)slot * sizeof(uint64_t), sizeof(val));
    return val;
}

static inline void zc_umem_free_stack_push(ZcUmemSharedRegion *shm, uint32_t frame_idx) {
    uint8_t *base = (uint8_t *)shm + shm->off_tx_free_stack;
    uint32_t pos = shm->tx_free_top;
    memcpy(base + (size_t)pos * sizeof(uint32_t), &frame_idx, sizeof(frame_idx));
    shm->tx_free_top = pos + 1u;
}

static inline uint32_t zc_umem_free_stack_pop(ZcUmemSharedRegion *shm) {
    uint8_t *base = (uint8_t *)shm + shm->off_tx_free_stack;
    uint32_t pos = shm->tx_free_top - 1u;
    uint32_t idx = 0u;
    memcpy(&idx, base + (size_t)pos * sizeof(uint32_t), sizeof(idx));
    shm->tx_free_top = pos;
    return idx;
}

static inline _Atomic uint8_t *zc_umem_frame_state_ptr(ZcUmemSharedRegion *shm, uint32_t idx) {
    return (_Atomic uint8_t *)(void *)((uint8_t *)shm + shm->off_frame_states + (size_t)idx);
}

static inline void zc_umem_init_shared_region(
    ZcUmemSharedRegion *shm,
    const ZcUmemLayout *lay,
    uint32_t            frame_count,
    uint32_t            frame_size,
    uint32_t            frame_stride
) {
    memset(shm, 0, lay->total_bytes);

    atomic_init(&shm->fill.prod, 0u);
    atomic_init(&shm->fill.cons, 0u);
    atomic_init(&shm->comp.prod, 0u);
    atomic_init(&shm->comp.cons, 0u);
    atomic_init(&shm->tx.prod, 0u);
    atomic_init(&shm->tx.cons, 0u);
    atomic_init(&shm->rx.prod, 0u);
    atomic_init(&shm->rx.cons, 0u);

    atomic_init(&shm->tx_checked_out, 0u);
    atomic_init(&shm->tx_in_flight, 0u);
    atomic_init(&shm->tx_packets, 0u);
    atomic_init(&shm->rx_in_flight, 0u);
    atomic_init(&shm->rx_packets, 0u);

    shm->frame_count          = frame_count;
    shm->frame_size           = frame_size;
    shm->frame_stride         = frame_stride;
    shm->frame_shift          = zc_dp_ctz_pow2_u32(frame_size);
    if (zc_dp_is_pow2_u32(frame_stride)) {
        shm->frame_stride_is_pow2 = 1u;
        shm->frame_stride_shift   = zc_dp_ctz_pow2_u32(frame_stride);
        shm->stride_magic_d       = 0u;
        shm->stride_magic_mult    = 0u;
        shm->stride_magic_shift   = 0u;
        shm->stride_magic_add     = 0u;
    } else {
        uint32_t stride_cl = frame_stride >> 6u;
        shm->frame_stride_is_pow2 = 0u;
        shm->frame_stride_shift   = 0u;
        shm->stride_magic_d       = stride_cl;
        zc_dp_magic_u32_init(stride_cl,
                             &shm->stride_magic_mult,
                             &shm->stride_magic_shift,
                             &shm->stride_magic_add);
    }
    shm->ring_mask            = frame_count - 1u;
    shm->off_fill_ring     = lay->off_fill_ring;
    shm->off_comp_ring     = lay->off_comp_ring;
    shm->off_tx_ring       = lay->off_tx_ring;
    shm->off_rx_ring       = lay->off_rx_ring;
    shm->off_tx_free_stack = lay->off_tx_free_stack;
    shm->off_frame_states  = lay->off_frame_states;
    shm->off_umem          = lay->off_umem;
    shm->total_bytes       = lay->total_bytes;
    shm->tx_free_top       = 0u;

    /* Populate initial free frame pool [0 .. frame_count - 1] (LIFO pops 0 first). */
    for (uint32_t k = 0u; k < frame_count; ++k) {
        uint32_t idx = (frame_count - 1u) - k;
        atomic_init(zc_umem_frame_state_ptr(shm, idx), (uint8_t)ZC_UMEM_FRAME_FREE);
        zc_umem_free_stack_push(shm, idx);
    }
}

/**
 * Control Plane: initialize a `ZcUmemChannel` inside a caller-supplied 64-byte-
 * aligned slab (e.g., carved from `ZcBootArena`). Issues 0 syscalls and 0 mallocs.
 */
static inline int zc_umem_channel_init_from_slab(
    ZcUmemChannel *ch,
    void          *slab,
    size_t         slab_bytes,
    uint32_t       frame_count,
    uint32_t       frame_size
) {
    if (ch == NULL) {
        return -EINVAL;
    }
    memset(ch, 0, sizeof(*ch));
    if (slab == NULL || (((uintptr_t)slab) & (ZC_DP_CACHELINE_BYTES - 1u)) != 0u) {
        return -EINVAL;
    }

    ZcUmemLayout lay;
    if (!zc_umem_compute_layout(frame_count, frame_size, &lay)) {
        return -EINVAL;
    }
    if (slab_bytes < lay.total_bytes) {
        return -ENOMEM;
    }

    ZcUmemSharedRegion *shm = (ZcUmemSharedRegion *)slab;
    zc_umem_init_shared_region(shm, &lay, frame_count, frame_size, frame_size);

    ch->shm               = shm;
    ch->umem              = (uint8_t *)slab + lay.off_umem;
    ch->map_bytes         = 0u;
    ch->frame_count       = frame_count;
    ch->frame_size        = frame_size;
    ch->frame_stride      = frame_size;
    ch->ring_mask         = frame_count - 1u;
    ch->owns_mapping      = false;
    ch->hot_path_syscalls = 0u;
    ch->cached_cons       = 0u;
    ch->cached_comp_prod  = 0u;
    ch->cached_prod       = 0u;
    return 0;
}

static inline int zc_umem_channel_open_strided(
    ZcUmemChannel *ch,
    uint32_t       frame_count,
    uint32_t       frame_size,
    uint32_t       frame_stride,
    bool           advise_hugepages
) {
    if (ch == NULL) {
        return -EINVAL;
    }
    memset(ch, 0, sizeof(*ch));

    ZcUmemLayout lay;
    if (!zc_umem_compute_layout_strided(frame_count, frame_size, frame_stride, &lay)) {
        return -EINVAL;
    }

    size_t page_size = zc_dp_os_page_size();
    size_t map_bytes = 0u;
    if (!zc_dp_align_up(lay.total_bytes, page_size, &map_bytes) || map_bytes == 0u) {
        return -EOVERFLOW;
    }

#if defined(_WIN32)
    void *mem = VirtualAlloc(NULL, map_bytes, MEM_RESERVE | MEM_COMMIT, PAGE_READWRITE);
    if (mem == NULL) {
        return -ENOMEM;
    }
#else
    void *mem = mmap(NULL, map_bytes, PROT_READ | PROT_WRITE,
                     MAP_SHARED | ZC_DP_MAP_ANON, -1, (off_t)0);
    if (mem == MAP_FAILED) {
        return zc_dp_neg_errno(ENOMEM);
    }
#endif

    if (advise_hugepages) {
        (void)zc_dp_advise_hugepages(mem, map_bytes);
    }

    ZcUmemSharedRegion *shm = (ZcUmemSharedRegion *)mem;
    zc_umem_init_shared_region(shm, &lay, frame_count, frame_size, frame_stride);

    ch->shm               = shm;
    ch->umem              = (uint8_t *)mem + lay.off_umem;
    ch->map_bytes         = map_bytes;
    ch->frame_count       = frame_count;
    ch->frame_size        = frame_size;
    ch->frame_stride      = frame_stride;
    ch->ring_mask         = frame_count - 1u;
    ch->owns_mapping      = true;
    ch->hot_path_syscalls = 0u;
    ch->cached_cons       = 0u;
    ch->cached_comp_prod  = 0u;
    ch->cached_prod       = 0u;
    return 0;
}

/**
 * Control Plane: open a `ZcUmemChannel` backed by a single page-aligned OS
 * shared mapping (`MAP_SHARED | MAP_ANONYMOUS` on POSIX, works across threads
 * AND `fork()`ed processes; `VirtualAlloc` on Win32). Zero malloc.
 */
static inline int zc_umem_channel_open(
    ZcUmemChannel *ch,
    uint32_t       frame_count,
    uint32_t       frame_size
) {
    return zc_umem_channel_open_strided(ch, frame_count, frame_size, frame_size, false);
}

/** Backwards-compatible alias for `zc_umem_channel_open` (`frame_stride = frame_size`). */
static inline int zc_umem_channel_init(
    ZcUmemChannel *ch,
    uint32_t       frame_count,
    uint32_t       frame_size
) {
    return zc_umem_channel_open(ch, frame_count, frame_size);
}

/**
 * Control Plane: open a `ZcUmemChannel` using Brique 8 coprime cache-line stride
 * (`frame_stride = zc_umem_coprime_frame_stride(frame_size)`) and best-effort
 * `MADV_HUGEPAGE` advisory for zero L1 set conflict aliasing and minimal TLB misses.
 */
static inline int zc_umem_channel_init_coprime(
    ZcUmemChannel *ch,
    uint32_t       frame_count,
    uint32_t       frame_size
) {
    uint32_t stride = zc_umem_coprime_frame_stride(frame_size);
    if (stride == 0u) {
        if (ch != NULL) {
            memset(ch, 0, sizeof(*ch));
        }
        return -EINVAL;
    }
    return zc_umem_channel_open_strided(ch, frame_count, frame_size, stride, true);
}

/** Introspection (0 syscalls): frames submitted by TX and not yet reclaimed. */
static inline uint32_t zc_umem_tx_in_flight(const ZcUmemChannel *ch) {
    if (ch == NULL || ch->shm == NULL) {
        return 0u;
    }
    return atomic_load_explicit(&ch->shm->tx_in_flight, memory_order_acquire);
}

/** Introspection (0 syscalls): frames polled by RX and not yet released. */
static inline uint32_t zc_umem_rx_in_flight(const ZcUmemChannel *ch) {
    if (ch == NULL || ch->shm == NULL) {
        return 0u;
    }
    return atomic_load_explicit(&ch->shm->rx_in_flight, memory_order_acquire);
}

/** Introspection (0 syscalls): total frames checked out or in flight. */
static inline uint32_t zc_umem_total_in_flight(const ZcUmemChannel *ch) {
    if (ch == NULL || ch->shm == NULL) {
        return 0u;
    }
    uint32_t co = atomic_load_explicit(&ch->shm->tx_checked_out, memory_order_acquire);
    uint32_t tx = atomic_load_explicit(&ch->shm->tx_in_flight, memory_order_acquire);
    uint32_t rx = atomic_load_explicit(&ch->shm->rx_in_flight, memory_order_acquire);
    return (tx >= rx) ? (co + tx) : (co + rx);
}

/**
 * Data Plane (0 syscalls): poll the Completion ring (`memory_order_acquire`)
 * and return completed TX frames back to the TX free pool. Returns count reclaimed.
 */
static inline uint32_t zc_umem_tx_reclaim(ZcUmemChannel *ch) {
    if (ch == NULL || ch->shm == NULL) {
        return 0u;
    }
    ZcUmemSharedRegion *shm = ch->shm;
    uint32_t comp_cons = atomic_load_explicit(&shm->comp.cons, memory_order_relaxed);
    uint32_t avail     = (uint32_t)(ch->cached_comp_prod - comp_cons);
    if (avail == 0u) {
        ch->cached_comp_prod = atomic_load_explicit(&shm->comp.prod, memory_order_acquire);
        avail = (uint32_t)(ch->cached_comp_prod - comp_cons);
        if (avail == 0u) {
            return 0u;
        }
    }
    if (avail > shm->frame_count) {
        avail = shm->frame_count;
    }

    uint32_t reclaimed = 0u;
    for (uint32_t k = 0u; k < avail; ++k) {
        uint64_t addr = zc_umem_read_u64(shm, shm->off_comp_ring, (comp_cons + k) & shm->ring_mask);
        uint32_t idx  = zc_umem_addr_to_idx(shm, addr);
        if (idx < shm->frame_count &&
            addr == zc_umem_idx_to_addr(shm, idx) &&
            shm->tx_free_top < shm->frame_count) {
            atomic_store_explicit(zc_umem_frame_state_ptr(shm, idx),
                                  (uint8_t)ZC_UMEM_FRAME_FREE, memory_order_relaxed);
            zc_umem_free_stack_push(shm, idx);
            reclaimed++;
        }
    }

    atomic_store_explicit(&shm->comp.cons, comp_cons + avail, memory_order_release);
    if (reclaimed > 0u) {
        uint32_t prev = atomic_load_explicit(&shm->tx_in_flight, memory_order_relaxed);
        uint32_t next = (prev >= reclaimed) ? (prev - reclaimed) : 0u;
        atomic_store_explicit(&shm->tx_in_flight, next, memory_order_release);
    }
    return reclaimed;
}

/**
 * Data Plane (0 syscalls, 0 copies): acquire a free UMEM frame for direct
 * zero-copy TX payload writes. Returns 0 or -EAGAIN if all frames are in flight.
 */
static inline int zc_umem_tx_acquire(
    ZcUmemChannel *ch,
    uint32_t      *out_frame_idx,
    uint8_t      **out_ptr
) {
    if (ch == NULL || ch->shm == NULL || out_frame_idx == NULL || out_ptr == NULL) {
        return -EINVAL;
    }
    ZcUmemSharedRegion *shm = ch->shm;
    if (shm->tx_free_top == 0u) {
        (void)zc_umem_tx_reclaim(ch);
        if (shm->tx_free_top == 0u) {
            return -EAGAIN;
        }
    }

    uint32_t idx = zc_umem_free_stack_pop(shm);
    atomic_store_explicit(zc_umem_frame_state_ptr(shm, idx),
                          (uint8_t)ZC_UMEM_FRAME_TX_ACQUIRED, memory_order_relaxed);
    uint32_t co = atomic_load_explicit(&shm->tx_checked_out, memory_order_relaxed);
    atomic_store_explicit(&shm->tx_checked_out, co + 1u, memory_order_release);

    *out_frame_idx = idx;
    *out_ptr       = ch->umem + (size_t)zc_umem_idx_to_addr(shm, idx);
    return 0;
}

/**
 * Data Plane (0 syscalls, 0 copies): publish an acquired TX frame into the TX
 * ring with `memory_order_release`. Rejects unacquired or oversized frames.
 */
static inline int zc_umem_tx_submit(ZcUmemChannel *ch, uint32_t frame_idx, uint32_t len) {
    if (ch == NULL || ch->shm == NULL) {
        return -EINVAL;
    }
    ZcUmemSharedRegion *shm = ch->shm;
    if (frame_idx >= shm->frame_count) {
        return -EINVAL;
    }
    if (len > shm->frame_size) {
        return -EMSGSIZE;
    }
    uint8_t st = atomic_load_explicit(zc_umem_frame_state_ptr(shm, frame_idx), memory_order_relaxed);
    if (st != (uint8_t)ZC_UMEM_FRAME_TX_ACQUIRED) {
        return -EINVAL;
    }

    uint32_t tx_prod = atomic_load_explicit(&shm->tx.prod, memory_order_relaxed);
    if ((uint32_t)(tx_prod - ch->cached_cons) >= shm->frame_count) {
        ch->cached_cons = atomic_load_explicit(&shm->tx.cons, memory_order_acquire);
        if ((uint32_t)(tx_prod - ch->cached_cons) >= shm->frame_count) {
            return -EAGAIN;
        }
    }

    ZcUmemDesc desc;
    desc.addr    = zc_umem_idx_to_addr(shm, frame_idx);
    desc.len     = len;
    desc.options = 0u;
    zc_umem_write_desc(shm, shm->off_tx_ring, tx_prod & shm->ring_mask, &desc);

    atomic_store_explicit(zc_umem_frame_state_ptr(shm, frame_idx),
                          (uint8_t)ZC_UMEM_FRAME_TX_QUEUED, memory_order_relaxed);
    uint32_t co = atomic_load_explicit(&shm->tx_checked_out, memory_order_relaxed);
    if (co > 0u) {
        atomic_store_explicit(&shm->tx_checked_out, co - 1u, memory_order_relaxed);
    }
    uint32_t inf = atomic_load_explicit(&shm->tx_in_flight, memory_order_relaxed);
    atomic_store_explicit(&shm->tx_in_flight, inf + 1u, memory_order_relaxed);
    uint64_t pkts = atomic_load_explicit(&shm->tx_packets, memory_order_relaxed);
    atomic_store_explicit(&shm->tx_packets, pkts + 1u, memory_order_relaxed);

    atomic_store_explicit(&shm->tx.prod, tx_prod + 1u, memory_order_release);
    return 0;
}

/**
 * Data Plane (0 syscalls, 0 copies): RX side polls the TX ring with
 * `memory_order_acquire` and returns a direct zero-copy pointer into UMEM.
 * Returns 0 on success or -EAGAIN when empty.
 */
static inline int zc_umem_rx_poll(
    ZcUmemChannel  *ch,
    uint32_t       *out_frame_idx,
    const uint8_t **out_ptr,
    uint32_t       *out_len
) {
    if (ch == NULL || ch->shm == NULL ||
        out_frame_idx == NULL || out_ptr == NULL || out_len == NULL) {
        return -EINVAL;
    }
    ZcUmemSharedRegion *shm = ch->shm;
    uint32_t tx_cons = atomic_load_explicit(&shm->tx.cons, memory_order_relaxed);
    if (ch->cached_prod == tx_cons) {
        ch->cached_prod = atomic_load_explicit(&shm->tx.prod, memory_order_acquire);
        if (ch->cached_prod == tx_cons) {
            return -EAGAIN;
        }
    }

    ZcUmemDesc desc;
    zc_umem_read_desc(shm, shm->off_tx_ring, tx_cons & shm->ring_mask, &desc);
    uint32_t idx = zc_umem_addr_to_idx(shm, desc.addr);
    if (idx >= shm->frame_count || desc.addr != zc_umem_idx_to_addr(shm, idx) || desc.len > shm->frame_size) {
        return -EIO;
    }

    atomic_store_explicit(zc_umem_frame_state_ptr(shm, idx),
                          (uint8_t)ZC_UMEM_FRAME_RX_OWNED, memory_order_relaxed);
    uint32_t rinf = atomic_load_explicit(&shm->rx_in_flight, memory_order_relaxed);
    atomic_store_explicit(&shm->rx_in_flight, rinf + 1u, memory_order_release);
    uint64_t rpkts = atomic_load_explicit(&shm->rx_packets, memory_order_relaxed);
    atomic_store_explicit(&shm->rx_packets, rpkts + 1u, memory_order_relaxed);

    atomic_store_explicit(&shm->tx.cons, tx_cons + 1u, memory_order_release);

    *out_frame_idx = idx;
    *out_ptr       = (const uint8_t *)(ch->umem + (size_t)desc.addr);
    *out_len       = desc.len;
    return 0;
}

/**
 * Data Plane (0 syscalls, 0 copies): RX side returns a consumed frame back to
 * the Completion ring with `memory_order_release` for TX reuse.
 */
static inline int zc_umem_rx_release(ZcUmemChannel *ch, uint32_t frame_idx) {
    if (ch == NULL || ch->shm == NULL) {
        return -EINVAL;
    }
    ZcUmemSharedRegion *shm = ch->shm;
    if (frame_idx >= shm->frame_count) {
        return -EINVAL;
    }
    uint8_t st = atomic_load_explicit(zc_umem_frame_state_ptr(shm, frame_idx), memory_order_relaxed);
    if (st != (uint8_t)ZC_UMEM_FRAME_RX_OWNED) {
        return -EINVAL;
    }

    uint32_t comp_prod = atomic_load_explicit(&shm->comp.prod, memory_order_relaxed);
    uint64_t addr      = zc_umem_idx_to_addr(shm, frame_idx);
    zc_umem_write_u64(shm, shm->off_comp_ring, comp_prod & shm->ring_mask, addr);

    atomic_store_explicit(zc_umem_frame_state_ptr(shm, frame_idx),
                          (uint8_t)ZC_UMEM_FRAME_COMP_QUEUED, memory_order_relaxed);
    uint32_t rinf = atomic_load_explicit(&shm->rx_in_flight, memory_order_relaxed);
    if (rinf > 0u) {
        atomic_store_explicit(&shm->rx_in_flight, rinf - 1u, memory_order_release);
    }

    atomic_store_explicit(&shm->comp.prod, comp_prod + 1u, memory_order_release);
    return 0;
}

/**
 * Data Plane (0 syscalls, 0 copies): batch-acquire up to `count` free frames
 * for direct zero-copy payload construction. Returns frames acquired (>= 0) or -errno.
 */
static inline int zc_umem_tx_acquire_batch(
    ZcUmemChannel *ch,
    uint32_t      *out_indices,
    uint8_t      **out_ptrs,
    uint32_t       count
) {
    if (ch == NULL || ch->shm == NULL) {
        return -EINVAL;
    }
    if (count == 0u) {
        return 0;
    }
    if (out_indices == NULL || out_ptrs == NULL) {
        return -EINVAL;
    }
    ZcUmemSharedRegion *shm = ch->shm;
    if (shm->tx_free_top < count) {
        (void)zc_umem_tx_reclaim(ch);
    }
    uint32_t n = (shm->tx_free_top < count) ? shm->tx_free_top : count;
    if (n == 0u) {
        return 0;
    }
    for (uint32_t k = 0u; k < n; ++k) {
        uint32_t idx = zc_umem_free_stack_pop(shm);
        atomic_store_explicit(zc_umem_frame_state_ptr(shm, idx),
                              (uint8_t)ZC_UMEM_FRAME_TX_ACQUIRED, memory_order_relaxed);
        out_indices[k] = idx;
        out_ptrs[k]    = ch->umem + (size_t)zc_umem_idx_to_addr(shm, idx);
    }
    uint32_t co = atomic_load_explicit(&shm->tx_checked_out, memory_order_relaxed);
    atomic_store_explicit(&shm->tx_checked_out, co + n, memory_order_release);
    return (int)n;
}

/**
 * Data Plane (0 syscalls, 0 copies): batch-submit `count` acquired frames with
 * a SINGLE `memory_order_release` publish on `TX.prod`.
 */
static inline int zc_umem_tx_submit_batch(
    ZcUmemChannel  *ch,
    const uint32_t *frame_indices,
    const uint32_t *lens,
    uint32_t        count
) {
    if (ch == NULL || ch->shm == NULL) {
        return -EINVAL;
    }
    if (count == 0u) {
        return 0;
    }
    if (frame_indices == NULL || lens == NULL) {
        return -EINVAL;
    }
    ZcUmemSharedRegion *shm = ch->shm;
    uint32_t tx_prod = atomic_load_explicit(&shm->tx.prod, memory_order_relaxed);
    uint32_t free_sp = shm->frame_count - (uint32_t)(tx_prod - ch->cached_cons);
    if (count > free_sp) {
        ch->cached_cons = atomic_load_explicit(&shm->tx.cons, memory_order_acquire);
        free_sp = shm->frame_count - (uint32_t)(tx_prod - ch->cached_cons);
        if (count > free_sp) {
            return -EAGAIN;
        }
    }

    for (uint32_t k = 0u; k < count; ++k) {
        uint32_t idx = frame_indices[k];
        if (idx >= shm->frame_count || lens[k] > shm->frame_size) {
            return -EINVAL;
        }
        uint8_t st = atomic_load_explicit(zc_umem_frame_state_ptr(shm, idx), memory_order_relaxed);
        if (st != (uint8_t)ZC_UMEM_FRAME_TX_ACQUIRED) {
            return -EINVAL;
        }
    }

    for (uint32_t k = 0u; k < count; ++k) {
        uint32_t idx = frame_indices[k];
        ZcUmemDesc desc;
        desc.addr    = zc_umem_idx_to_addr(shm, idx);
        desc.len     = lens[k];
        desc.options = 0u;
        zc_umem_write_desc(shm, shm->off_tx_ring, (tx_prod + k) & shm->ring_mask, &desc);
        atomic_store_explicit(zc_umem_frame_state_ptr(shm, idx),
                              (uint8_t)ZC_UMEM_FRAME_TX_QUEUED, memory_order_relaxed);
    }

    uint32_t co = atomic_load_explicit(&shm->tx_checked_out, memory_order_relaxed);
    atomic_store_explicit(&shm->tx_checked_out, (co >= count) ? (co - count) : 0u, memory_order_relaxed);
    uint32_t inf = atomic_load_explicit(&shm->tx_in_flight, memory_order_relaxed);
    atomic_store_explicit(&shm->tx_in_flight, inf + count, memory_order_relaxed);
    uint64_t pkts = atomic_load_explicit(&shm->tx_packets, memory_order_relaxed);
    atomic_store_explicit(&shm->tx_packets, pkts + (uint64_t)count, memory_order_relaxed);

    atomic_store_explicit(&shm->tx.prod, tx_prod + count, memory_order_release);
    return (int)count;
}

/**
 * Data Plane (0 syscalls, 0 copies): batch-poll up to `max_count` zero-copy
 * frames from TX ring with a SINGLE `memory_order_acquire` load.
 */
static inline int zc_umem_rx_poll_batch(
    ZcUmemChannel  *ch,
    uint32_t       *out_indices,
    const uint8_t **out_ptrs,
    uint32_t       *out_lens,
    uint32_t        max_count
) {
    if (ch == NULL || ch->shm == NULL) {
        return -EINVAL;
    }
    if (max_count == 0u) {
        return 0;
    }
    if (out_indices == NULL || out_ptrs == NULL || out_lens == NULL) {
        return -EINVAL;
    }
    ZcUmemSharedRegion *shm = ch->shm;
    uint32_t tx_cons = atomic_load_explicit(&shm->tx.cons, memory_order_relaxed);
    uint32_t avail   = (uint32_t)(ch->cached_prod - tx_cons);
    if (avail < max_count) {
        ch->cached_prod = atomic_load_explicit(&shm->tx.prod, memory_order_acquire);
        avail = (uint32_t)(ch->cached_prod - tx_cons);
    }
    uint32_t n       = (avail < max_count) ? avail : max_count;
    if (n == 0u) {
        return 0;
    }

    for (uint32_t k = 0u; k < n; ++k) {
        ZcUmemDesc desc;
        zc_umem_read_desc(shm, shm->off_tx_ring, (tx_cons + k) & shm->ring_mask, &desc);
        uint32_t idx = zc_umem_addr_to_idx(shm, desc.addr);
        if (idx >= shm->frame_count || desc.addr != zc_umem_idx_to_addr(shm, idx) || desc.len > shm->frame_size) {
            return -EIO;
        }
        out_indices[k] = idx;
        out_ptrs[k]    = (const uint8_t *)(ch->umem + (size_t)desc.addr);
        out_lens[k]    = desc.len;
    }
    for (uint32_t k = 0u; k < n; ++k) {
        atomic_store_explicit(zc_umem_frame_state_ptr(shm, out_indices[k]),
                              (uint8_t)ZC_UMEM_FRAME_RX_OWNED, memory_order_relaxed);
    }

    uint32_t rinf = atomic_load_explicit(&shm->rx_in_flight, memory_order_relaxed);
    atomic_store_explicit(&shm->rx_in_flight, rinf + n, memory_order_release);
    uint64_t rpkts = atomic_load_explicit(&shm->rx_packets, memory_order_relaxed);
    atomic_store_explicit(&shm->rx_packets, rpkts + (uint64_t)n, memory_order_relaxed);
    atomic_store_explicit(&shm->tx.cons, tx_cons + n, memory_order_release);
    return (int)n;
}

/**
 * Data Plane (0 syscalls, 0 copies): batch-release `count` RX-owned frames into
 * the Completion ring with a SINGLE `memory_order_release` store.
 */
static inline int zc_umem_rx_release_batch(
    ZcUmemChannel  *ch,
    const uint32_t *frame_indices,
    uint32_t        count
) {
    if (ch == NULL || ch->shm == NULL) {
        return -EINVAL;
    }
    if (count == 0u) {
        return 0;
    }
    if (frame_indices == NULL) {
        return -EINVAL;
    }
    ZcUmemSharedRegion *shm = ch->shm;
    uint32_t comp_prod = atomic_load_explicit(&shm->comp.prod, memory_order_relaxed);

    for (uint32_t k = 0u; k < count; ++k) {
        uint32_t idx = frame_indices[k];
        if (idx >= shm->frame_count) {
            return -EINVAL;
        }
        uint8_t st = atomic_load_explicit(zc_umem_frame_state_ptr(shm, idx), memory_order_relaxed);
        if (st != (uint8_t)ZC_UMEM_FRAME_RX_OWNED) {
            return -EINVAL;
        }
    }

    for (uint32_t k = 0u; k < count; ++k) {
        uint32_t idx  = frame_indices[k];
        uint64_t addr = zc_umem_idx_to_addr(shm, idx);
        zc_umem_write_u64(shm, shm->off_comp_ring, (comp_prod + k) & shm->ring_mask, addr);
        atomic_store_explicit(zc_umem_frame_state_ptr(shm, idx),
                              (uint8_t)ZC_UMEM_FRAME_COMP_QUEUED, memory_order_relaxed);
    }

    uint32_t rinf = atomic_load_explicit(&shm->rx_in_flight, memory_order_relaxed);
    atomic_store_explicit(&shm->rx_in_flight, (rinf >= count) ? (rinf - count) : 0u, memory_order_release);
    atomic_store_explicit(&shm->comp.prod, comp_prod + count, memory_order_release);
    return (int)count;
}

/**
 * Convenience Batch TX (0 syscalls): acquires up to `count` frames, copies
 * `pkt_len`-byte packets from `flat_buf`, and publishes the entire batch with a
 * SINGLE `memory_order_release` store on `TX.prod`. Returns packets sent (>= 0) or -errno.
 */
static inline int zc_umem_send_batch(
    ZcUmemChannel *ch,
    const uint8_t *flat_buf,
    uint32_t       pkt_len,
    uint32_t       count
) {
    if (ch == NULL || ch->shm == NULL) {
        return -EINVAL;
    }
    if (count == 0u) {
        return 0;
    }
    if (pkt_len > ch->frame_size) {
        return -EMSGSIZE;
    }
    if (pkt_len > 0u && flat_buf == NULL) {
        return -EINVAL;
    }

    ZcUmemSharedRegion *shm = ch->shm;
    if (shm->tx_free_top < count) {
        (void)zc_umem_tx_reclaim(ch);
    }
    uint32_t to_send = (shm->tx_free_top < count) ? shm->tx_free_top : count;
    if (to_send == 0u) {
        return 0;
    }

    uint32_t tx_prod = atomic_load_explicit(&shm->tx.prod, memory_order_relaxed);
    for (uint32_t k = 0u; k < to_send; ++k) {
        uint32_t idx  = zc_umem_free_stack_pop(shm);
        uint64_t addr = zc_umem_idx_to_addr(shm, idx);
        if (pkt_len > 0u) {
            memcpy(ch->umem + (size_t)addr,
                   flat_buf + (size_t)k * (size_t)pkt_len,
                   (size_t)pkt_len);
        }
        ZcUmemDesc desc;
        desc.addr    = addr;
        desc.len     = pkt_len;
        desc.options = 0u;
        zc_umem_write_desc(shm, shm->off_tx_ring, (tx_prod + k) & shm->ring_mask, &desc);
        atomic_store_explicit(zc_umem_frame_state_ptr(shm, idx),
                              (uint8_t)ZC_UMEM_FRAME_TX_QUEUED, memory_order_relaxed);
    }

    uint32_t inf = atomic_load_explicit(&shm->tx_in_flight, memory_order_relaxed);
    atomic_store_explicit(&shm->tx_in_flight, inf + to_send, memory_order_relaxed);
    uint64_t pkts = atomic_load_explicit(&shm->tx_packets, memory_order_relaxed);
    atomic_store_explicit(&shm->tx_packets, pkts + (uint64_t)to_send, memory_order_relaxed);

    atomic_store_explicit(&shm->tx.prod, tx_prod + to_send, memory_order_release);
    return (int)to_send;
}

/**
 * Convenience Batch RX (0 syscalls): polls up to `max_count` packets, copies
 * payloads into `flat_buf + k * pkt_stride` (if `flat_buf != NULL`), and
 * releases all consumed frames into the Completion ring with a SINGLE
 * `memory_order_release` store on `comp.prod`. Returns packets received (>= 0) or -errno.
 */
static inline int zc_umem_recv_batch(
    ZcUmemChannel *ch,
    uint8_t       *flat_buf,
    uint32_t       pkt_stride,
    uint32_t       max_count
) {
    if (ch == NULL || ch->shm == NULL) {
        return -EINVAL;
    }
    if (max_count == 0u) {
        return 0;
    }
    if (flat_buf != NULL && pkt_stride == 0u) {
        return -EINVAL;
    }

    ZcUmemSharedRegion *shm = ch->shm;
    uint32_t tx_cons = atomic_load_explicit(&shm->tx.cons, memory_order_relaxed);
    uint32_t avail   = (uint32_t)(ch->cached_prod - tx_cons);
    if (avail < max_count) {
        ch->cached_prod = atomic_load_explicit(&shm->tx.prod, memory_order_acquire);
        avail = (uint32_t)(ch->cached_prod - tx_cons);
    }
    uint32_t to_recv = (avail < max_count) ? avail : max_count;
    if (to_recv == 0u) {
        return 0;
    }

    uint32_t comp_prod = atomic_load_explicit(&shm->comp.prod, memory_order_relaxed);
    for (uint32_t k = 0u; k < to_recv; ++k) {
        ZcUmemDesc desc;
        zc_umem_read_desc(shm, shm->off_tx_ring, (tx_cons + k) & shm->ring_mask, &desc);
        uint32_t idx = zc_umem_addr_to_idx(shm, desc.addr);
        if (idx >= shm->frame_count || desc.addr != zc_umem_idx_to_addr(shm, idx)) {
            return -EIO;
        }
        if (flat_buf != NULL) {
            uint32_t copy_len = (desc.len <= pkt_stride) ? desc.len : pkt_stride;
            if (copy_len > 0u) {
                memcpy(flat_buf + (size_t)k * (size_t)pkt_stride,
                       ch->umem + (size_t)desc.addr,
                       (size_t)copy_len);
            }
        }
        zc_umem_write_u64(shm, shm->off_comp_ring, (comp_prod + k) & shm->ring_mask, desc.addr);
        atomic_store_explicit(zc_umem_frame_state_ptr(shm, idx),
                              (uint8_t)ZC_UMEM_FRAME_COMP_QUEUED, memory_order_relaxed);
    }

    uint64_t rpkts = atomic_load_explicit(&shm->rx_packets, memory_order_relaxed);
    atomic_store_explicit(&shm->rx_packets, rpkts + (uint64_t)to_recv, memory_order_relaxed);
    atomic_store_explicit(&shm->tx.cons, tx_cons + to_recv, memory_order_release);
    atomic_store_explicit(&shm->comp.prod, comp_prod + to_recv, memory_order_release);
    return (int)to_recv;
}

/**
 * Control Plane: close and unmap a `ZcUmemChannel`.
 *
 * Safety invariant (mirrors Lean `ZcvidStructuredIoRing`):
 *   MUST return `-EBUSY` if any frame is still checked out (`tx_checked_out > 0`),
 *   queued in TX/Completion (`tx_in_flight > 0`), or held by RX (`rx_in_flight > 0`).
 *   Only unmaps memory once `in_flight == 0`. Idempotent once closed.
 */
static inline int zc_umem_channel_close(ZcUmemChannel *ch) {
    if (ch == NULL) {
        return -EINVAL;
    }
    if (ch->shm == NULL) {
        return 0;
    }
    ZcUmemSharedRegion *shm = ch->shm;
    uint32_t co   = atomic_load_explicit(&shm->tx_checked_out, memory_order_acquire);
    uint32_t tinf = atomic_load_explicit(&shm->tx_in_flight, memory_order_acquire);
    uint32_t rinf = atomic_load_explicit(&shm->rx_in_flight, memory_order_acquire);
    if (co != 0u || tinf != 0u || rinf != 0u) {
        return -EBUSY;
    }

    void  *base = (void *)ch->shm;
    size_t sz   = ch->map_bytes;
    bool   owns = ch->owns_mapping;
    memset(ch, 0, sizeof(*ch));

    if (owns && base != NULL && sz > 0u) {
#if defined(_WIN32)
        if (!VirtualFree(base, 0, MEM_RELEASE)) {
            return -EIO;
        }
#else
        if (munmap(base, sz) != 0) {
            return zc_dp_neg_errno(EIO);
        }
#endif
    }
    return 0;
}

/* =========================================================================
 * PART 3: Real Linux `AF_XDP` Zero-Copy NIC Backend (`ZcAfXdp`)
 * ========================================================================= */

/**
 * Probes whether `socket(AF_XDP, SOCK_RAW, 0)` is permitted in the current
 * environment and closes the probe socket immediately if allowed.
 */
static inline bool zc_af_xdp_probe(int *out_errno) {
#if ZC_DP_HAVE_AF_XDP
    int fd = socket(AF_XDP, SOCK_RAW, 0);
    if (fd >= 0) {
        (void)close(fd);
        if (out_errno != NULL) {
            *out_errno = 0;
        }
        return true;
    }
    int err = errno;
    if (out_errno != NULL) {
        *out_errno = (err != 0) ? err : EPERM;
    }
    return false;
#else
    if (out_errno != NULL) {
        *out_errno = ENOSYS;
    }
    return false;
#endif
}

#if ZC_DP_HAVE_AF_XDP

typedef struct ZcAfXdpRing {
    void     *map_base;
    size_t    map_size;
    uint32_t  size;
    uint32_t  mask;
    uint32_t  cached_prod;
    uint32_t  cached_cons;
    uint64_t  off_producer;
    uint64_t  off_consumer;
    uint64_t  off_desc;
    uint64_t  off_flags;
} ZcAfXdpRing;

typedef struct ZcAfXdp {
    int          fd;
    uint32_t     ifindex;
    uint32_t     queue_id;
    uint32_t     frame_count;
    uint32_t     frame_size;
    uint8_t     *umem;
    size_t       umem_size;
    ZcAfXdpRing  fill;
    ZcAfXdpRing  comp;
    ZcAfXdpRing  rx;
    ZcAfXdpRing  tx;
    uint32_t     fill_in_flight;
    uint32_t     tx_in_flight;
    uint64_t     hot_path_syscalls; /* Strictly 0 unless XDP_RING_NEED_WAKEUP kick */
    uint64_t     tx_kicks;
    bool         open;
} ZcAfXdp;

static inline _Atomic uint32_t *zc_af_xdp_atomic_u32(void *base, uint64_t byte_off) {
    return (_Atomic uint32_t *)(void *)((uint8_t *)base + (size_t)byte_off);
}

static inline bool zc_af_xdp_ring_offsets_valid(
    const struct xdp_ring_offset *ro,
    size_t                        map_size,
    uint32_t                      entries,
    size_t                        desc_size
) {
    if ((ro->producer & 3u) != 0u || (ro->consumer & 3u) != 0u || (ro->flags & 3u) != 0u) {
        return false;
    }
    if ((size_t)ro->producer + sizeof(uint32_t) > map_size ||
        (size_t)ro->consumer + sizeof(uint32_t) > map_size ||
        (size_t)ro->flags + sizeof(uint32_t) > map_size) {
        return false;
    }
    size_t desc_bytes = 0u;
    size_t desc_end   = 0u;
    if (!zc_dp_mul_size((size_t)entries, desc_size, &desc_bytes) ||
        !zc_dp_add_size((size_t)ro->desc, desc_bytes, &desc_end) ||
        desc_end > map_size) {
        return false;
    }
    return true;
}

static inline void zc_af_xdp_unwind(ZcAfXdp *xsk) {
    if (xsk->comp.map_base != NULL && xsk->comp.map_base != MAP_FAILED && xsk->comp.map_size > 0u) {
        (void)munmap(xsk->comp.map_base, xsk->comp.map_size);
    }
    if (xsk->fill.map_base != NULL && xsk->fill.map_base != MAP_FAILED && xsk->fill.map_size > 0u) {
        (void)munmap(xsk->fill.map_base, xsk->fill.map_size);
    }
    if (xsk->tx.map_base != NULL && xsk->tx.map_base != MAP_FAILED && xsk->tx.map_size > 0u) {
        (void)munmap(xsk->tx.map_base, xsk->tx.map_size);
    }
    if (xsk->rx.map_base != NULL && xsk->rx.map_base != MAP_FAILED && xsk->rx.map_size > 0u) {
        (void)munmap(xsk->rx.map_base, xsk->rx.map_size);
    }
    if (xsk->umem != NULL && (void *)xsk->umem != MAP_FAILED && xsk->umem_size > 0u) {
        (void)munmap((void *)xsk->umem, xsk->umem_size);
    }
    if (xsk->fd >= 0) {
        (void)close(xsk->fd);
    }
    memset(xsk, 0, sizeof(*xsk));
    xsk->fd = -1;
}

static inline int zc_af_xdp_map_ring(
    int                           fd,
    const struct xdp_ring_offset *ro,
    uint32_t                      entries,
    size_t                        desc_size,
    off_t                         pgoff,
    ZcAfXdpRing                  *out
) {
    size_t desc_bytes = 0u;
    size_t map_size   = 0u;
    if (!zc_dp_mul_size((size_t)entries, desc_size, &desc_bytes) ||
        !zc_dp_add_size((size_t)ro->desc, desc_bytes, &map_size)) {
        return -EOVERFLOW;
    }

    int mflags = MAP_SHARED;
#ifdef MAP_POPULATE
    mflags |= MAP_POPULATE;
#endif
    void *base = mmap(NULL, map_size, PROT_READ | PROT_WRITE, mflags, fd, pgoff);
    if (base == MAP_FAILED) {
        return zc_dp_neg_errno(ENOMEM);
    }
    if (!zc_af_xdp_ring_offsets_valid(ro, map_size, entries, desc_size)) {
        (void)munmap(base, map_size);
        return -EIO;
    }

    out->map_base     = base;
    out->map_size     = map_size;
    out->size         = entries;
    out->mask         = entries - 1u;
    out->off_producer = ro->producer;
    out->off_consumer = ro->consumer;
    out->off_desc     = ro->desc;
    out->off_flags    = ro->flags;
    out->cached_prod  = atomic_load_explicit(zc_af_xdp_atomic_u32(base, ro->producer), memory_order_relaxed);
    out->cached_cons  = atomic_load_explicit(zc_af_xdp_atomic_u32(base, ro->consumer), memory_order_relaxed);
    return 0;
}

/**
 * Control Plane (boot-time only): open, configure, map all 4 kernel rings +
 * page-aligned UMEM, and bind a real Linux AF_XDP socket with XDP_USE_NEED_WAKEUP.
 * Unwinds cleanly without leaking fds or mappings on any error in steps 1..8.
 */
static inline int zc_af_xdp_open(
    ZcAfXdp    *xsk,
    const char *ifname,
    uint32_t    queue_id,
    uint32_t    frame_count,
    uint32_t    frame_size,
    uint32_t    bind_flags
) {
    if (xsk == NULL) {
        return -EINVAL;
    }
    memset(xsk, 0, sizeof(*xsk));
    xsk->fd = -1;

    if (ifname == NULL || ifname[0] == '\0' ||
        !zc_dp_is_pow2_u32(frame_count) || frame_count < 2u ||
        !zc_dp_is_pow2_u32(frame_size) || frame_size < 2048u) {
        return -EINVAL;
    }

    size_t raw_umem_bytes = 0u;
    size_t umem_bytes     = 0u;
    if (!zc_dp_mul_size((size_t)frame_count, (size_t)frame_size, &raw_umem_bytes) ||
        !zc_dp_align_up(raw_umem_bytes, zc_dp_os_page_size(), &umem_bytes)) {
        return -EOVERFLOW;
    }

    /* Step 1: resolve network interface index */
    errno = 0;
    unsigned int ifindex = if_nametoindex(ifname);
    if (ifindex == 0u) {
        int e = errno;
        if (e == 0 || e == ENXIO || e == ENODEV) {
            return -ENODEV;
        }
        return -e;
    }

    /* Step 2: create AF_XDP raw socket */
    int fd = socket(AF_XDP, SOCK_RAW, 0);
    if (fd < 0) {
        return zc_dp_neg_errno(EPERM);
    }
    xsk->fd          = fd;
    xsk->ifindex     = (uint32_t)ifindex;
    xsk->queue_id    = queue_id;
    xsk->frame_count = frame_count;
    xsk->frame_size  = frame_size;

    /* Step 3: mmap page-aligned UMEM region (zero malloc) */
    void *umem = mmap(NULL, umem_bytes, PROT_READ | PROT_WRITE,
                      MAP_PRIVATE | ZC_DP_MAP_ANON, -1, (off_t)0);
    if (umem == MAP_FAILED) {
        int err = zc_dp_neg_errno(ENOMEM);
        zc_af_xdp_unwind(xsk);
        return err;
    }
    xsk->umem      = (uint8_t *)umem;
    xsk->umem_size = umem_bytes;

    /* Step 4: register UMEM with kernel */
    struct xdp_umem_reg mr;
    memset(&mr, 0, sizeof(mr));
    mr.addr       = (uint64_t)(uintptr_t)umem;
    mr.len        = (uint64_t)umem_bytes;
    mr.chunk_size = frame_size;
    mr.headroom   = 0u;
    mr.flags      = 0u;
    if (setsockopt(fd, SOL_XDP, XDP_UMEM_REG, &mr, (socklen_t)sizeof(mr)) != 0) {
        int err = zc_dp_neg_errno(EINVAL);
        zc_af_xdp_unwind(xsk);
        return err;
    }

    /* Step 5: configure all 4 kernel ring sizes */
    uint32_t ring_sz = frame_count;
    if (setsockopt(fd, SOL_XDP, XDP_UMEM_FILL_RING, &ring_sz, (socklen_t)sizeof(ring_sz)) != 0 ||
        setsockopt(fd, SOL_XDP, XDP_UMEM_COMPLETION_RING, &ring_sz, (socklen_t)sizeof(ring_sz)) != 0 ||
        setsockopt(fd, SOL_XDP, XDP_RX_RING, &ring_sz, (socklen_t)sizeof(ring_sz)) != 0 ||
        setsockopt(fd, SOL_XDP, XDP_TX_RING, &ring_sz, (socklen_t)sizeof(ring_sz)) != 0) {
        int err = zc_dp_neg_errno(EINVAL);
        zc_af_xdp_unwind(xsk);
        return err;
    }

    /* Step 6: query kernel ring mmap offsets */
    struct xdp_mmap_offsets off;
    memset(&off, 0, sizeof(off));
    socklen_t off_len = (socklen_t)sizeof(off);
    if (getsockopt(fd, SOL_XDP, XDP_MMAP_OFFSETS, &off, &off_len) != 0 ||
        (size_t)off_len < sizeof(off)) {
        int err = zc_dp_neg_errno(EIO);
        zc_af_xdp_unwind(xsk);
        return err;
    }

    /* Step 7: mmap all 4 rings (RX, TX, Fill, Completion) */
    int rc;
    rc = zc_af_xdp_map_ring(fd, &off.rx, frame_count, sizeof(struct xdp_desc),
                            (off_t)XDP_PGOFF_RX_RING, &xsk->rx);
    if (rc != 0) {
        zc_af_xdp_unwind(xsk);
        return rc;
    }
    rc = zc_af_xdp_map_ring(fd, &off.tx, frame_count, sizeof(struct xdp_desc),
                            (off_t)XDP_PGOFF_TX_RING, &xsk->tx);
    if (rc != 0) {
        zc_af_xdp_unwind(xsk);
        return rc;
    }
    rc = zc_af_xdp_map_ring(fd, &off.fr, frame_count, sizeof(uint64_t),
                            (off_t)XDP_UMEM_PGOFF_FILL_RING, &xsk->fill);
    if (rc != 0) {
        zc_af_xdp_unwind(xsk);
        return rc;
    }
    rc = zc_af_xdp_map_ring(fd, &off.cr, frame_count, sizeof(uint64_t),
                            (off_t)XDP_UMEM_PGOFF_COMPLETION_RING, &xsk->comp);
    if (rc != 0) {
        zc_af_xdp_unwind(xsk);
        return rc;
    }

    /* Step 8: bind socket to (ifindex, queue_id) with XDP_USE_NEED_WAKEUP */
    struct sockaddr_xdp sxdp;
    memset(&sxdp, 0, sizeof(sxdp));
    sxdp.sxdp_family   = AF_XDP;
    sxdp.sxdp_flags    = (uint16_t)(bind_flags | (uint32_t)XDP_USE_NEED_WAKEUP);
    sxdp.sxdp_ifindex  = (uint32_t)ifindex;
    sxdp.sxdp_queue_id = queue_id;
    if (bind(fd, (const struct sockaddr *)&sxdp, (socklen_t)sizeof(sxdp)) != 0) {
        int err = zc_dp_neg_errno(EPERM);
        zc_af_xdp_unwind(xsk);
        return err;
    }

    xsk->fill_in_flight    = 0u;
    xsk->tx_in_flight      = 0u;
    xsk->hot_path_syscalls = 0u;
    xsk->tx_kicks          = 0u;
    xsk->open              = true;
    return 0;
}

/** Data Plane (0 syscalls): submit UMEM frame addresses to the Fill ring. */
static inline int zc_af_xdp_fill_submit(
    ZcAfXdp        *xsk,
    const uint64_t *addrs,
    uint32_t        count
) {
    if (xsk == NULL || !xsk->open) {
        return -EINVAL;
    }
    if (count == 0u) {
        return 0;
    }
    if (addrs == NULL) {
        return -EINVAL;
    }
    ZcAfXdpRing *r = &xsk->fill;
    uint32_t free_sp = r->size - (uint32_t)(r->cached_prod - r->cached_cons);
    if (free_sp < count) {
        r->cached_cons = atomic_load_explicit(
            zc_af_xdp_atomic_u32(r->map_base, r->off_consumer), memory_order_acquire);
        free_sp = r->size - (uint32_t)(r->cached_prod - r->cached_cons);
    }
    uint32_t n = (free_sp < count) ? free_sp : count;
    if (n == 0u) {
        return 0;
    }

    uint8_t *desc_base = (uint8_t *)r->map_base + (size_t)r->off_desc;
    for (uint32_t k = 0u; k < n; ++k) {
        uint32_t slot = (r->cached_prod + k) & r->mask;
        memcpy(desc_base + (size_t)slot * sizeof(uint64_t), &addrs[k], sizeof(uint64_t));
    }
    r->cached_prod += n;
    xsk->fill_in_flight += n;
    atomic_store_explicit(zc_af_xdp_atomic_u32(r->map_base, r->off_producer),
                          r->cached_prod, memory_order_release);
    return (int)n;
}

/** Data Plane (0 syscalls): poll received packet descriptors from RX ring. */
static inline int zc_af_xdp_rx_poll(
    ZcAfXdp    *xsk,
    ZcUmemDesc *out_descs,
    uint32_t    max_count
) {
    if (xsk == NULL || !xsk->open) {
        return -EINVAL;
    }
    if (max_count == 0u) {
        return 0;
    }
    if (out_descs == NULL) {
        return -EINVAL;
    }
    ZcAfXdpRing *r = &xsk->rx;
    uint32_t avail = (uint32_t)(r->cached_prod - r->cached_cons);
    if (avail == 0u) {
        r->cached_prod = atomic_load_explicit(
            zc_af_xdp_atomic_u32(r->map_base, r->off_producer), memory_order_acquire);
        avail = (uint32_t)(r->cached_prod - r->cached_cons);
    }
    uint32_t n = (avail < max_count) ? avail : max_count;
    if (n == 0u) {
        return 0;
    }

    const uint8_t *desc_base = (const uint8_t *)r->map_base + (size_t)r->off_desc;
    for (uint32_t k = 0u; k < n; ++k) {
        uint32_t slot = (r->cached_cons + k) & r->mask;
        memcpy(&out_descs[k], desc_base + (size_t)slot * sizeof(ZcUmemDesc), sizeof(ZcUmemDesc));
    }
    r->cached_cons += n;
    xsk->fill_in_flight = (xsk->fill_in_flight >= n) ? (xsk->fill_in_flight - n) : 0u;
    atomic_store_explicit(zc_af_xdp_atomic_u32(r->map_base, r->off_consumer),
                          r->cached_cons, memory_order_release);
    return (int)n;
}

/** Data Plane (0 syscalls): submit TX packet descriptors to TX ring. */
static inline int zc_af_xdp_tx_submit(
    ZcAfXdp          *xsk,
    const ZcUmemDesc *descs,
    uint32_t          count
) {
    if (xsk == NULL || !xsk->open) {
        return -EINVAL;
    }
    if (count == 0u) {
        return 0;
    }
    if (descs == NULL) {
        return -EINVAL;
    }
    ZcAfXdpRing *r = &xsk->tx;
    uint32_t free_sp = r->size - (uint32_t)(r->cached_prod - r->cached_cons);
    if (free_sp < count) {
        r->cached_cons = atomic_load_explicit(
            zc_af_xdp_atomic_u32(r->map_base, r->off_consumer), memory_order_acquire);
        free_sp = r->size - (uint32_t)(r->cached_prod - r->cached_cons);
    }
    uint32_t n = (free_sp < count) ? free_sp : count;
    if (n == 0u) {
        return 0;
    }

    uint8_t *desc_base = (uint8_t *)r->map_base + (size_t)r->off_desc;
    for (uint32_t k = 0u; k < n; ++k) {
        uint32_t slot = (r->cached_prod + k) & r->mask;
        memcpy(desc_base + (size_t)slot * sizeof(ZcUmemDesc), &descs[k], sizeof(ZcUmemDesc));
    }
    r->cached_prod += n;
    xsk->tx_in_flight += n;
    atomic_store_explicit(zc_af_xdp_atomic_u32(r->map_base, r->off_producer),
                          r->cached_prod, memory_order_release);
    return (int)n;
}

/** Data Plane (0 syscalls): reap completed TX UMEM addresses from Completion ring. */
static inline int zc_af_xdp_comp_poll(
    ZcAfXdp  *xsk,
    uint64_t *out_addrs,
    uint32_t  max_count
) {
    if (xsk == NULL || !xsk->open) {
        return -EINVAL;
    }
    if (max_count == 0u) {
        return 0;
    }
    if (out_addrs == NULL) {
        return -EINVAL;
    }
    ZcAfXdpRing *r = &xsk->comp;
    uint32_t avail = (uint32_t)(r->cached_prod - r->cached_cons);
    if (avail == 0u) {
        r->cached_prod = atomic_load_explicit(
            zc_af_xdp_atomic_u32(r->map_base, r->off_producer), memory_order_acquire);
        avail = (uint32_t)(r->cached_prod - r->cached_cons);
    }
    uint32_t n = (avail < max_count) ? avail : max_count;
    if (n == 0u) {
        return 0;
    }

    const uint8_t *desc_base = (const uint8_t *)r->map_base + (size_t)r->off_desc;
    for (uint32_t k = 0u; k < n; ++k) {
        uint32_t slot = (r->cached_cons + k) & r->mask;
        memcpy(&out_addrs[k], desc_base + (size_t)slot * sizeof(uint64_t), sizeof(uint64_t));
    }
    r->cached_cons += n;
    xsk->tx_in_flight = (xsk->tx_in_flight >= n) ? (xsk->tx_in_flight - n) : 0u;
    atomic_store_explicit(zc_af_xdp_atomic_u32(r->map_base, r->off_consumer),
                          r->cached_cons, memory_order_release);
    return (int)n;
}

/** Data Plane (0 syscalls): check whether NIC driver requested TX wakeup. */
static inline bool zc_af_xdp_needs_wakeup(const ZcAfXdp *xsk) {
    if (xsk == NULL || !xsk->open || xsk->tx.map_base == NULL) {
        return false;
    }
    uint32_t flags = atomic_load_explicit(
        zc_af_xdp_atomic_u32(xsk->tx.map_base, xsk->tx.off_flags),
        memory_order_acquire
    );
    return (flags & (uint32_t)XDP_RING_NEED_WAKEUP) != 0u;
}

/**
 * Data Plane: lazy TX wakeup. Issues 0 syscalls when NIC driver is already
 * polling; calls `sendto(fd, NULL, 0, MSG_DONTWAIT, NULL, 0)` ONLY when
 * `(*tx.flags) & XDP_RING_NEED_WAKEUP` is set.
 */
static inline int zc_af_xdp_kick_tx(ZcAfXdp *xsk) {
    if (xsk == NULL || !xsk->open) {
        return -EINVAL;
    }
    if (!zc_af_xdp_needs_wakeup(xsk)) {
        return 0;
    }
    ssize_t r;
    do {
        r = sendto(xsk->fd, NULL, 0u, MSG_DONTWAIT, NULL, (socklen_t)0);
    } while (r < 0 && errno == EINTR);
    xsk->hot_path_syscalls++;
    xsk->tx_kicks++;
    if (r < 0 && errno != EAGAIN && errno != EWOULDBLOCK && errno != EBUSY && errno != ENOBUFS) {
        return zc_dp_neg_errno(EIO);
    }
    return 0;
}

/**
 * Control Plane: close an AF_XDP socket and unmap all rings + UMEM.
 * Refuses `-EBUSY` if `tx_in_flight > 0` or `fill_in_flight > 0`.
 */
static inline int zc_af_xdp_close(ZcAfXdp *xsk) {
    if (xsk == NULL) {
        return -EINVAL;
    }
    if (!xsk->open) {
        memset(xsk, 0, sizeof(*xsk));
        xsk->fd = -1;
        return 0;
    }
    if (xsk->tx_in_flight > 0u || xsk->fill_in_flight > 0u) {
        return -EBUSY;
    }
    zc_af_xdp_unwind(xsk);
    return 0;
}

#endif /* ZC_DP_HAVE_AF_XDP */

#endif /* ZCVID_DATAPLANE_H */
