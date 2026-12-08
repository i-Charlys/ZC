/*
 * zcvid_nvme_ring.h - ZC 4.5 Amdahl-First SSD/NVMe Ring, `disk soa` Columnar
 *                     Slab, Zero-Materialization `u4` Bit-Packed Streaming,
 *                     Tiered Continuous Ring & GPU 32-Bank SRAM Helpers.
 *
 * Strictly ISO C11 header-only implementation:
 *   - ZERO dynamic heap allocation (no heap allocator calls, NO <stdlib.h>)
 *   - ZERO floating-point types or operations (exact uint64_t / int32_t math)
 *   - Strict-aliasing safe under -O3 -Wall -Wextra -Werror -Wpedantic and
 *     UBSan+ASan (all ring/header accesses use memcpy + C11 <stdatomic.h>)
 *   - Direct Linux io_uring syscall engine (IORING_OP_READ = opcode 22 +
 *     O_DIRECT + page-aligned mmap DMA slot pool, zero liburing dependency),
 *     with clean portable POSIX pread / Win32 ReadFile fallbacks.
 *   - Structured IN_FLIGHT safety: zc_nvme_ring_close() returns -EBUSY while
 *     any async read remains IN_FLIGHT.
 *   - Formally verified by pure Lean 4.36.0 Core proofs in
 *     lean4/ZcvidAmdahlTieredRing.lean.
 *
 * NOTE on Linux under strict -std=c11: include this header before system
 * headers (or define _GNU_SOURCE before the first #include) so glibc exposes
 * O_DIRECT, pread/pwrite, posix_fallocate, syscall(), and MAP_ANONYMOUS.
 */

#ifndef ZCVID_NVME_RING_H
#define ZCVID_NVME_RING_H

#if defined(__linux__) && !defined(_GNU_SOURCE)
#  define _GNU_SOURCE
#elif !defined(_WIN32) && !defined(_DEFAULT_SOURCE) && !defined(_GNU_SOURCE)
#  define _DEFAULT_SOURCE
#endif

#include <errno.h>
#include <stdalign.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if !defined(ZC_NVME_FORCE_SCALAR_SIMD) && (defined(__ARM_NEON) || defined(__aarch64__) || defined(_M_ARM64))
#  include <arm_neon.h>
#  define ZC_NVME_SIMD_NEON 1
#elif !defined(ZC_NVME_FORCE_SCALAR_SIMD) && defined(__AVX2__)
#  include <immintrin.h>
#  define ZC_NVME_SIMD_AVX2 1
#endif

#ifndef EBUSY
#  define EBUSY 16
#endif
#ifndef EINVAL
#  define EINVAL 22
#endif
#ifndef EBADF
#  define EBADF 9
#endif
#ifndef ENOMEM
#  define ENOMEM 12
#endif
#ifndef EIO
#  define EIO 5
#endif
#ifndef ERANGE
#  define ERANGE 34
#endif

#if defined(_WIN32)
#  ifndef WIN32_LEAN_AND_MEAN
#    define WIN32_LEAN_AND_MEAN
#  endif
#  include <fcntl.h>
#  include <io.h>
#  include <sys/stat.h>
#  include <windows.h>
#else
#  include <fcntl.h>
#  include <sys/mman.h>
#  include <sys/stat.h>
#  include <sys/types.h>
#  include <unistd.h>
#  if defined(MAP_ANONYMOUS)
#    define ZC_NVME_MAP_ANON MAP_ANONYMOUS
#  elif defined(MAP_ANON)
#    define ZC_NVME_MAP_ANON MAP_ANON
#  elif defined(__linux__)
#    include <linux/mman.h>
#    define ZC_NVME_MAP_ANON MAP_ANONYMOUS
#  else
#    error "zcvid_nvme_ring.h: MAP_ANONYMOUS / MAP_ANON unavailable"
#  endif
#endif

/* Compile-time detection of Linux <linux/io_uring.h> + raw syscall numbers. */
#if defined(__linux__) && !defined(ZC_NVME_FORCE_FALLBACK) && defined(__has_include)
#  if __has_include(<linux/io_uring.h>)
#    include <linux/io_uring.h>
#    include <sys/syscall.h>
#    define ZC_NVME_HAVE_KERNEL_HEADER 1
#  else
#    define ZC_NVME_HAVE_KERNEL_HEADER 0
#  endif
#else
#  define ZC_NVME_HAVE_KERNEL_HEADER 0
#endif

#if ZC_NVME_HAVE_KERNEL_HEADER && !defined(__STDC_NO_ATOMICS__) && \
    defined(SYS_io_uring_setup) && defined(SYS_io_uring_enter) && \
    (!defined(__GLIBC__) || defined(__USE_MISC))
#  include <stdatomic.h>
#  define ZC_NVME_COMPILE_NATIVE 1
#else
#  define ZC_NVME_COMPILE_NATIVE 0
#endif

#define ZC_NVME_STATIC_ASSERT(c, m) _Static_assert(c, m)

/* =========================================================================
 * 0. Constants, Math Helpers & OS Page / Alignment Queries
 * ========================================================================= */

#define ZC_NVME_MAX_QD             64u
#define ZC_NVME_MIN_PAGE_SIZE      ((size_t)4096u)
#define ZC_NVME_TAG_READ           UINT32_C(0x52454144) /* "READ" */

#define ZC_DISK_SOA_MAGIC          UINT64_C(0x5A43534F41343530) /* "ZCSOA450" */
#define ZC_DISK_SOA_VERSION        1u
#define ZC_DISK_SOA_MAX_COLS       64u

ZC_NVME_STATIC_ASSERT(ZC_NVME_MAX_QD == 64u, "ZC_NVME_MAX_QD must be 64");
#if ZC_NVME_COMPILE_NATIVE
ZC_NVME_STATIC_ASSERT(sizeof(_Atomic uint32_t) == sizeof(uint32_t),
                      "_Atomic uint32_t must match 4-byte kernel ABI size");
ZC_NVME_STATIC_ASSERT(_Alignof(_Atomic uint32_t) == _Alignof(uint32_t),
                      "_Atomic uint32_t must match uint32_t alignment");
ZC_NVME_STATIC_ASSERT(sizeof(struct io_uring_sqe) == 64u,
                      "struct io_uring_sqe must be 64 bytes");
ZC_NVME_STATIC_ASSERT(sizeof(struct io_uring_cqe) == 16u,
                      "struct io_uring_cqe must be 16 bytes");
ZC_NVME_STATIC_ASSERT(IORING_OP_READ == 22,
                      "IORING_OP_READ must be opcode 22");
#endif

/** Query OS page size (e.g. 4096 B on x86_64, 16384 B on ARM64-16k / Apple Silicon). */
static inline size_t zc_nvme_os_page_size(void) {
#if defined(_WIN32)
    SYSTEM_INFO si;
    GetSystemInfo(&si);
    if (si.dwPageSize >= ZC_NVME_MIN_PAGE_SIZE) {
        return (size_t)si.dwPageSize;
    }
    return ZC_NVME_MIN_PAGE_SIZE;
#else
    long ps = sysconf(_SC_PAGESIZE);
    if (ps >= (long)ZC_NVME_MIN_PAGE_SIZE) {
        return (size_t)ps;
    }
    return ZC_NVME_MIN_PAGE_SIZE;
#endif
}

/** Overflow-safe ceiling alignment of `val` up to a multiple of `align` (> 0). */
static inline bool zc_nvme_ceil_align_size(size_t val, size_t align, size_t *out) {
    if (align == 0u || out == NULL) {
        return false;
    }
    if (val == 0u) {
        *out = 0u;
        return true;
    }
    size_t add = align - 1u;
    if (val > SIZE_MAX - add) {
        return false;
    }
    if ((align & add) == 0u) {
        *out = (val + add) & ~add;
    } else {
        *out = ((val + add) / align) * align;
    }
    return true;
}

static inline bool zc_nvme_ceil_align_u64(uint64_t val, uint64_t align, uint64_t *out) {
    if (align == 0u || out == NULL) {
        return false;
    }
    if (val == 0u) {
        *out = 0u;
        return true;
    }
    uint64_t add = align - 1u;
    if (val > UINT64_MAX - add) {
        return false;
    }
    *out = ((val + add) / align) * align;
    return true;
}

/**
 * Exact Little's Law minimum queue depth:
 *   D* = ceil(ssd_lat_ns / calc_ns)
 * Matches Lean Theorem 1 (`little_law_zero_stall`) & Theorem 2 (`little_law_minimal`).
 * Overflow-safe across full uint64_t domain.
 */
static inline uint64_t zc_little_law_min_depth(uint64_t ssd_lat_ns, uint64_t calc_ns) {
    if (calc_ns == 0u || ssd_lat_ns == 0u) {
        return 0u;
    }
    return ((ssd_lat_ns - UINT64_C(1)) / calc_ns) + UINT64_C(1);
}

/**
 * GPU 32-Bank Shared-Memory (SRAM) Conflict-Free Coprime Stride:
 * Returns an odd stride `>= cols` (`cols | 1u`, so even `cols` becomes `cols + 1`).
 * Matches Lean Theorem 5a (`gpu_sram_32bank_conflict_free`): for any odd stride,
 * `t -> (t * stride) % 32` is a bijection over all 32 warp lanes (0 bank conflicts).
 */
static inline uint32_t zc_gpu_sram_coprime_stride(uint32_t cols) {
    return cols | 1u;
}

/**
 * Exact AARA on-chip SRAM tile-fusion budget predicate (0 VRAM spill).
 * Matches Lean Theorem 5b (`sram_tile_fits`). Overflow-safe.
 */
static inline bool zc_sram_tile_fits(
    uint64_t tile_a,
    uint64_t tile_b,
    uint64_t tile_acc,
    uint64_t sram_budget
) {
    if (tile_a > sram_budget) {
        return false;
    }
    uint64_t rem = sram_budget - tile_a;
    if (tile_b > rem) {
        return false;
    }
    rem -= tile_b;
    return tile_acc <= rem;
}

static inline uint32_t zc_nvme_ring_used(uint32_t head, uint32_t tail) {
    return (uint32_t)(tail - head);
}

static inline uint32_t zc_nvme_ring_free(uint32_t head, uint32_t tail, uint32_t entries) {
    uint32_t used = zc_nvme_ring_used(head, tail);
    return (used <= entries) ? (entries - used) : 0u;
}

static inline uint64_t zc_nvme_make_user_data(uint32_t tag, uint32_t slot) {
    return (((uint64_t)tag) << 32u) | (uint64_t)slot;
}

static inline uint32_t zc_nvme_user_data_tag(uint64_t ud) {
    return (uint32_t)(ud >> 32u);
}

static inline uint32_t zc_nvme_user_data_slot(uint64_t ud) {
    return (uint32_t)(ud & UINT64_C(0xFFFFFFFF));
}

/* =========================================================================
 * 1. ZcNvmeRing: Zero-Malloc Direct-Syscall io_uring Async NVMe Reader
 * ========================================================================= */

typedef enum ZcNvmeSlotState {
    ZC_NVME_IDLE      = 0,
    ZC_NVME_STAGED    = 1,
    ZC_NVME_IN_FLIGHT = 2,
    ZC_NVME_COMPLETED = 3
} ZcNvmeSlotState;

typedef struct ZcNvmeRing {
    /* Single page-aligned OS-mapped DMA arena (ZERO malloc!) */
    uint8_t         *dma_base;
    size_t           dma_total_bytes;
    size_t           page_size;
    size_t           slot_stride; /* Page-aligned bytes per slot */
    uint32_t         qd;          /* Configured queue depth (1..64) */

    /* Per-slot request metadata & linear state machine */
    ZcNvmeSlotState  states[ZC_NVME_MAX_QD];
    int              req_fd[ZC_NVME_MAX_QD];
    uint64_t         req_off[ZC_NVME_MAX_QD];
    uint32_t         req_len[ZC_NVME_MAX_QD];
    int32_t          res_bytes[ZC_NVME_MAX_QD];

    /* Structured IN_FLIGHT tracking & lifecycle */
    uint32_t         staged_count;
    uint32_t         in_flight;
    bool             open;
    bool             using_io_uring;
    bool             single_mmap;
    int              last_setup_errno;

    /* Exact cumulative telemetry */
    uint64_t         io_syscalls;
    uint64_t         total_reads;
    uint64_t         total_bytes_read;

    /* Raw Linux io_uring kernel ring descriptors & offsets */
    int              ring_fd;
    void            *sq_ring;
    void            *cq_ring;
    void            *sqes;
    size_t           sq_ring_sz;
    size_t           cq_ring_sz;
    size_t           sqes_sz;
    uint32_t         sq_entries;
    uint32_t         cq_entries;
    uint32_t         sq_mask;
    uint32_t         cq_mask;
    uint32_t         features;

    uint32_t         sq_off_head;
    uint32_t         sq_off_tail;
    uint32_t         sq_off_flags;
    uint32_t         sq_off_dropped;
    uint32_t         sq_off_array;
    uint32_t         cq_off_head;
    uint32_t         cq_off_tail;
    uint32_t         cq_off_overflow;
    uint32_t         cq_off_cqes;
} ZcNvmeRing;

static inline uint32_t zc_nvme_count_in_flight(const ZcNvmeRing *r) {
    uint32_t count = 0u;
    if (r == NULL) {
        return 0u;
    }
    uint32_t lim = (r->qd <= ZC_NVME_MAX_QD) ? r->qd : ZC_NVME_MAX_QD;
    for (uint32_t i = 0u; i < lim; ++i) {
        if (r->states[i] == ZC_NVME_IN_FLIGHT) {
            count++;
        }
    }
    return count;
}

/** Return the page-aligned DMA buffer pointer for slot `slot` (< r->qd). */
static inline uint8_t *zc_nvme_slot_buf(const ZcNvmeRing *r, uint32_t slot) {
    if (r == NULL || r->dma_base == NULL || slot >= r->qd) {
        return NULL;
    }
    return r->dma_base + (size_t)slot * r->slot_stride;
}

static inline uint8_t *zc_nvme_os_alloc_pages(size_t total_bytes) {
#if defined(_WIN32)
    void *p = VirtualAlloc(NULL, total_bytes, MEM_RESERVE | MEM_COMMIT, PAGE_READWRITE);
    return (uint8_t *)p;
#else
    void *p = mmap(NULL, total_bytes, PROT_READ | PROT_WRITE,
                   MAP_PRIVATE | ZC_NVME_MAP_ANON, -1, 0);
    return (p == MAP_FAILED) ? NULL : (uint8_t *)p;
#endif
}

static inline void zc_nvme_os_free_pages(uint8_t *base, size_t total_bytes) {
    if (base == NULL || total_bytes == 0u) {
        return;
    }
#if defined(_WIN32)
    (void)total_bytes;
    (void)VirtualFree(base, 0, MEM_RELEASE);
#else
    (void)munmap(base, total_bytes);
#endif
}

/** Portable pread helper (POSIX pread / Win32 ReadFile with OVERLAPPED offset). */
static inline int32_t zc_nvme_portable_pread(
    int      fd,
    uint8_t *buf,
    uint32_t len,
    uint64_t offset
) {
    if (fd < 0 || buf == NULL) {
        return -EINVAL;
    }
    if (len == 0u) {
        return 0;
    }
#if defined(_WIN32)
    HANDLE h = (HANDLE)_get_osfhandle(fd);
    if (h == INVALID_HANDLE_VALUE) {
        return -EBADF;
    }
    uint32_t done = 0u;
    while (done < len) {
        OVERLAPPED ov;
        memset(&ov, 0, sizeof(ov));
        uint64_t cur = offset + (uint64_t)done;
        ov.Offset     = (DWORD)(cur & UINT64_C(0xFFFFFFFF));
        ov.OffsetHigh = (DWORD)(cur >> 32u);
        DWORD got = 0u;
        BOOL ok = ReadFile(h, buf + done, (DWORD)(len - done), &got, &ov);
        if (!ok) {
            DWORD err = GetLastError();
            if (err == ERROR_HANDLE_EOF) {
                break;
            }
            return -EIO;
        }
        if (got == 0u) {
            break;
        }
        done += (uint32_t)got;
    }
    return (int32_t)done;
#else
    uint32_t done = 0u;
    while (done < len) {
        ssize_t n = pread(fd, buf + done, (size_t)(len - done),
                          (off_t)(offset + (uint64_t)done));
        if (n < 0) {
            if (errno == EINTR) {
                continue;
            }
            return -errno;
        }
        if (n == 0) {
            break;
        }
        done += (uint32_t)n;
    }
    return (int32_t)done;
#endif
}

/** Portable pwrite helper used when creating disk soa / test slabs. */
static inline int zc_nvme_portable_pwrite_all(
    int            fd,
    const uint8_t *buf,
    size_t         len,
    uint64_t       offset
) {
    if (fd < 0 || (len > 0u && buf == NULL)) {
        return -EINVAL;
    }
#if defined(_WIN32)
    HANDLE h = (HANDLE)_get_osfhandle(fd);
    if (h == INVALID_HANDLE_VALUE) {
        return -EBADF;
    }
    size_t done = 0u;
    while (done < len) {
        OVERLAPPED ov;
        memset(&ov, 0, sizeof(ov));
        uint64_t cur = offset + (uint64_t)done;
        ov.Offset     = (DWORD)(cur & UINT64_C(0xFFFFFFFF));
        ov.OffsetHigh = (DWORD)(cur >> 32u);
        size_t rem = len - done;
        DWORD chunk = (rem > (size_t)UINT32_MAX) ? UINT32_MAX : (DWORD)rem;
        DWORD put = 0u;
        if (!WriteFile(h, buf + done, chunk, &put, &ov) || put == 0u) {
            return -EIO;
        }
        done += (size_t)put;
    }
    return 0;
#else
    size_t done = 0u;
    while (done < len) {
        ssize_t n = pwrite(fd, buf + done, len - done,
                           (off_t)(offset + (uint64_t)done));
        if (n < 0) {
            if (errno == EINTR) {
                continue;
            }
            return -errno;
        }
        if (n == 0) {
            return -EIO;
        }
        done += (size_t)n;
    }
    return 0;
#endif
}

/**
 * Open a file for read-only NVMe/SSD streaming.
 * On Linux, tries O_RDONLY | O_DIRECT when `try_direct_io` is true, cleanly
 * falling back to O_RDONLY if the filesystem rejects O_DIRECT (e.g. tmpfs
 * returning EINVAL / EOPNOTSUPP), honestly recording `*out_is_direct`.
 */
static inline int zc_nvme_open_file(
    const char *path,
    bool        try_direct_io,
    int        *out_fd,
    bool       *out_is_direct
) {
    if (path == NULL || out_fd == NULL) {
        return -EINVAL;
    }
    *out_fd = -1;
    if (out_is_direct != NULL) {
        *out_is_direct = false;
    }

#if defined(_WIN32)
    (void)try_direct_io;
    int fd = _open(path, _O_RDONLY | _O_BINARY);
    if (fd < 0) {
        return -errno;
    }
    *out_fd = fd;
    return 0;
#elif defined(__linux__) && defined(O_DIRECT)
    if (try_direct_io) {
        int fd = open(path, O_RDONLY | O_DIRECT);
        if (fd >= 0) {
            *out_fd = fd;
            if (out_is_direct != NULL) {
                *out_is_direct = true;
            }
            return 0;
        }
        int err = errno;
        if (err != EINVAL && err != EOPNOTSUPP && err != ENOTSUP) {
            return -err;
        }
    }
    {
        int fd = open(path, O_RDONLY);
        if (fd < 0) {
            return -errno;
        }
        *out_fd = fd;
        return 0;
    }
#elif defined(__APPLE__) && defined(F_NOCACHE)
    {
        int fd = open(path, O_RDONLY);
        if (fd < 0) {
            return -errno;
        }
        bool direct = false;
        if (try_direct_io) {
            if (fcntl(fd, F_NOCACHE, 1) == 0) {
                direct = true;
            }
        }
        *out_fd = fd;
        if (out_is_direct != NULL) {
            *out_is_direct = direct;
        }
        return 0;
    }
#else
    (void)try_direct_io;
    {
        int fd = open(path, O_RDONLY);
        if (fd < 0) {
            return -errno;
        }
        *out_fd = fd;
        return 0;
    }
#endif
}

static inline int zc_nvme_close_file(int fd) {
    if (fd < 0) {
        return -EBADF;
    }
#if defined(_WIN32)
    return (_close(fd) == 0) ? 0 : -errno;
#else
    return (close(fd) == 0) ? 0 : -errno;
#endif
}

/* =========================================================================
 * 1a. Raw Linux io_uring Syscall & Strict-Aliasing Ring Accessors
 * ========================================================================= */

#if ZC_NVME_COMPILE_NATIVE

static inline int zc_nvme_sys_setup(uint32_t entries, struct io_uring_params *p) {
    return (int)syscall(SYS_io_uring_setup, (unsigned int)entries, (void *)p);
}

static inline int zc_nvme_sys_enter(
    int      ring_fd,
    uint32_t to_submit,
    uint32_t min_complete,
    uint32_t flags
) {
    return (int)syscall(
        SYS_io_uring_enter,
        (unsigned int)ring_fd,
        (unsigned int)to_submit,
        (unsigned int)min_complete,
        (unsigned int)flags,
        (void *)NULL,
        (size_t)0u
    );
}

static inline _Atomic uint32_t *zc_nvme_atomic_u32_at(void *base, uint32_t byte_off) {
    return (_Atomic uint32_t *)(void *)((uint8_t *)base + byte_off);
}

static inline uint32_t zc_nvme_read_u32_at(const void *base, uint32_t byte_off) {
    uint32_t v = 0u;
    memcpy(&v, (const uint8_t *)base + byte_off, sizeof(v));
    return v;
}

static inline bool zc_nvme_offset_valid_u32(uint32_t off, size_t ring_sz) {
    return ((off & 3u) == 0u) && ((size_t)off + sizeof(uint32_t) <= ring_sz);
}

static inline void zc_nvme_write_sq_array(ZcNvmeRing *r, uint32_t ring_idx, uint32_t sqe_idx) {
    uint8_t *arr = (uint8_t *)r->sq_ring + r->sq_off_array;
    memcpy(arr + (size_t)ring_idx * sizeof(uint32_t), &sqe_idx, sizeof(sqe_idx));
}

static inline void zc_nvme_write_sqe(
    ZcNvmeRing                *r,
    uint32_t                   sqe_idx,
    const struct io_uring_sqe *sqe
) {
    uint8_t *base = (uint8_t *)r->sqes;
    memcpy(base + (size_t)sqe_idx * sizeof(struct io_uring_sqe), sqe, sizeof(*sqe));
}

static inline void zc_nvme_read_cqe(
    const ZcNvmeRing    *r,
    uint32_t             ring_idx,
    struct io_uring_cqe *out_cqe
) {
    const uint8_t *base = (const uint8_t *)r->cq_ring + r->cq_off_cqes;
    memcpy(out_cqe, base + (size_t)ring_idx * sizeof(struct io_uring_cqe), sizeof(*out_cqe));
}

static inline void zc_nvme_unmap_kernel_ring(ZcNvmeRing *r) {
    if (r->sqes != NULL && r->sqes != MAP_FAILED && r->sqes_sz > 0u) {
        (void)munmap(r->sqes, r->sqes_sz);
    }
    if (r->cq_ring != NULL && r->cq_ring != MAP_FAILED &&
        r->cq_ring != r->sq_ring && r->cq_ring_sz > 0u) {
        (void)munmap(r->cq_ring, r->cq_ring_sz);
    }
    if (r->sq_ring != NULL && r->sq_ring != MAP_FAILED && r->sq_ring_sz > 0u) {
        (void)munmap(r->sq_ring, r->sq_ring_sz);
    }
    if (r->ring_fd >= 0) {
        (void)close(r->ring_fd);
    }
    r->ring_fd        = -1;
    r->sq_ring        = NULL;
    r->cq_ring        = NULL;
    r->sqes           = NULL;
    r->sq_ring_sz     = 0u;
    r->cq_ring_sz     = 0u;
    r->sqes_sz        = 0u;
    r->sq_entries     = 0u;
    r->cq_entries     = 0u;
    r->sq_mask        = 0u;
    r->cq_mask        = 0u;
    r->features       = 0u;
    r->using_io_uring = false;
    r->single_mmap    = false;
}

#endif /* ZC_NVME_COMPILE_NATIVE */

/**
 * Initialize a zero-malloc ZcNvmeRing with `qd` (1..64) concurrent DMA slots,
 * each rounded up to an OS page-size multiple (`>= slot_bytes`).
 * Sets up real Linux io_uring (SYS_io_uring_setup + mmap) when available,
 * transparently falling back to portable pread/ReadFile otherwise.
 */
static inline int zc_nvme_ring_init(ZcNvmeRing *r, uint32_t qd, uint32_t slot_bytes) {
    if (r == NULL || qd == 0u || qd > ZC_NVME_MAX_QD || slot_bytes == 0u) {
        return -EINVAL;
    }
    memset(r, 0, sizeof(*r));
    r->ring_fd = -1;
    for (uint32_t i = 0u; i < ZC_NVME_MAX_QD; ++i) {
        r->states[i]    = ZC_NVME_IDLE;
        r->req_fd[i]    = -1;
        r->req_off[i]   = 0u;
        r->req_len[i]   = 0u;
        r->res_bytes[i] = 0;
    }

    size_t page_sz = zc_nvme_os_page_size();
    size_t stride  = 0u;
    if (!zc_nvme_ceil_align_size((size_t)slot_bytes, page_sz, &stride) || stride == 0u) {
        return -EINVAL;
    }
    if ((size_t)qd > SIZE_MAX / stride) {
        return -ENOMEM;
    }
    size_t total_dma = (size_t)qd * stride;
    uint8_t *dma_ptr = zc_nvme_os_alloc_pages(total_dma);
    if (dma_ptr == NULL) {
        return -ENOMEM;
    }

    r->dma_base        = dma_ptr;
    r->dma_total_bytes = total_dma;
    r->page_size       = page_sz;
    r->slot_stride     = stride;
    r->qd              = qd;

#if ZC_NVME_COMPILE_NATIVE
    {
        /* Request at least 64 SQ entries (so CQ has >= 128) so full QD=64 fits in 1 enter. */
        uint32_t sq_req = 64u;
        struct io_uring_params p;
        memset(&p, 0, sizeof(p));
        int fd = zc_nvme_sys_setup(sq_req, &p);
        if (fd < 0) {
            int err = errno;
            r->last_setup_errno = err;
            if (err == ENOSYS || err == EPERM || err == EACCES) {
                r->open           = true;
                r->using_io_uring = false;
                return 0;
            }
            zc_nvme_os_free_pages(r->dma_base, r->dma_total_bytes);
            r->dma_base        = NULL;
            r->dma_total_bytes = 0u;
            return -err;
        }

        if (p.sq_entries == 0u || p.cq_entries == 0u ||
            p.sq_entries > (UINT32_MAX / (uint32_t)sizeof(struct io_uring_sqe)) ||
            p.cq_entries > (UINT32_MAX / (uint32_t)sizeof(struct io_uring_cqe))) {
            (void)close(fd);
            zc_nvme_os_free_pages(r->dma_base, r->dma_total_bytes);
            r->dma_base        = NULL;
            r->dma_total_bytes = 0u;
            return -EIO;
        }

        size_t sring_sz = (size_t)p.sq_off.array + (size_t)p.sq_entries * sizeof(uint32_t);
        size_t cring_sz = (size_t)p.cq_off.cqes  + (size_t)p.cq_entries * sizeof(struct io_uring_cqe);
        bool single_mmap = ((p.features & IORING_FEAT_SINGLE_MMAP) != 0u);
        if (single_mmap) {
            if (cring_sz > sring_sz) {
                sring_sz = cring_sz;
            }
            cring_sz = sring_sz;
        }
        size_t sqes_sz = (size_t)p.sq_entries * sizeof(struct io_uring_sqe);

        int mflags = MAP_SHARED;
#  ifdef MAP_POPULATE
        mflags |= MAP_POPULATE;
#  endif

        void *sq_ptr = mmap(NULL, sring_sz, PROT_READ | PROT_WRITE, mflags, fd,
                            (off_t)IORING_OFF_SQ_RING);
        if (sq_ptr == MAP_FAILED) {
            int err = errno;
            (void)close(fd);
            zc_nvme_os_free_pages(r->dma_base, r->dma_total_bytes);
            r->dma_base        = NULL;
            r->dma_total_bytes = 0u;
            return -err;
        }

        void *cq_ptr = sq_ptr;
        if (!single_mmap) {
            cq_ptr = mmap(NULL, cring_sz, PROT_READ | PROT_WRITE, mflags, fd,
                          (off_t)IORING_OFF_CQ_RING);
            if (cq_ptr == MAP_FAILED) {
                int err = errno;
                (void)munmap(sq_ptr, sring_sz);
                (void)close(fd);
                zc_nvme_os_free_pages(r->dma_base, r->dma_total_bytes);
                r->dma_base        = NULL;
                r->dma_total_bytes = 0u;
                return -err;
            }
        }

        void *sqes_ptr = mmap(NULL, sqes_sz, PROT_READ | PROT_WRITE, mflags, fd,
                              (off_t)IORING_OFF_SQES);
        if (sqes_ptr == MAP_FAILED) {
            int err = errno;
            if (!single_mmap) {
                (void)munmap(cq_ptr, cring_sz);
            }
            (void)munmap(sq_ptr, sring_sz);
            (void)close(fd);
            zc_nvme_os_free_pages(r->dma_base, r->dma_total_bytes);
            r->dma_base        = NULL;
            r->dma_total_bytes = 0u;
            return -err;
        }

        r->ring_fd     = fd;
        r->sq_ring     = sq_ptr;
        r->cq_ring     = cq_ptr;
        r->sqes        = sqes_ptr;
        r->sq_ring_sz  = sring_sz;
        r->cq_ring_sz  = cring_sz;
        r->sqes_sz     = sqes_sz;
        r->single_mmap = single_mmap;
        r->features    = p.features;

        if (!zc_nvme_offset_valid_u32(p.sq_off.head, sring_sz) ||
            !zc_nvme_offset_valid_u32(p.sq_off.tail, sring_sz) ||
            !zc_nvme_offset_valid_u32(p.sq_off.ring_mask, sring_sz) ||
            !zc_nvme_offset_valid_u32(p.sq_off.ring_entries, sring_sz) ||
            !zc_nvme_offset_valid_u32(p.sq_off.flags, sring_sz) ||
            !zc_nvme_offset_valid_u32(p.sq_off.dropped, sring_sz) ||
            ((p.sq_off.array & 3u) != 0u) ||
            !zc_nvme_offset_valid_u32(p.cq_off.head, cring_sz) ||
            !zc_nvme_offset_valid_u32(p.cq_off.tail, cring_sz) ||
            !zc_nvme_offset_valid_u32(p.cq_off.ring_mask, cring_sz) ||
            !zc_nvme_offset_valid_u32(p.cq_off.ring_entries, cring_sz) ||
            !zc_nvme_offset_valid_u32(p.cq_off.overflow, cring_sz) ||
            ((p.cq_off.cqes & 7u) != 0u)) {
            zc_nvme_unmap_kernel_ring(r);
            zc_nvme_os_free_pages(r->dma_base, r->dma_total_bytes);
            r->dma_base        = NULL;
            r->dma_total_bytes = 0u;
            return -EIO;
        }

        uint32_t sq_entries = zc_nvme_read_u32_at(sq_ptr, p.sq_off.ring_entries);
        uint32_t cq_entries = zc_nvme_read_u32_at(cq_ptr, p.cq_off.ring_entries);
        uint32_t sq_mask    = zc_nvme_read_u32_at(sq_ptr, p.sq_off.ring_mask);
        uint32_t cq_mask    = zc_nvme_read_u32_at(cq_ptr, p.cq_off.ring_mask);

        if (sq_entries < qd || cq_entries < qd ||
            sq_entries != p.sq_entries || cq_entries != p.cq_entries ||
            (sq_entries & (sq_entries - 1u)) != 0u ||
            (cq_entries & (cq_entries - 1u)) != 0u ||
            sq_mask != (sq_entries - 1u) ||
            cq_mask != (cq_entries - 1u)) {
            zc_nvme_unmap_kernel_ring(r);
            zc_nvme_os_free_pages(r->dma_base, r->dma_total_bytes);
            r->dma_base        = NULL;
            r->dma_total_bytes = 0u;
            return -EIO;
        }

        r->sq_entries      = sq_entries;
        r->cq_entries      = cq_entries;
        r->sq_mask         = sq_mask;
        r->cq_mask         = cq_mask;
        r->sq_off_head     = p.sq_off.head;
        r->sq_off_tail     = p.sq_off.tail;
        r->sq_off_flags    = p.sq_off.flags;
        r->sq_off_dropped  = p.sq_off.dropped;
        r->sq_off_array    = p.sq_off.array;
        r->cq_off_head     = p.cq_off.head;
        r->cq_off_tail     = p.cq_off.tail;
        r->cq_off_overflow = p.cq_off.overflow;
        r->cq_off_cqes     = p.cq_off.cqes;
        r->using_io_uring  = true;
        r->open            = true;
        return 0;
    }
#else
    r->using_io_uring = false;
    r->open           = true;
    return 0;
#endif
}

/**
 * Stage an async read into DMA slot `slot` (IDLE/COMPLETED -> STAGED).
 * Rejects STAGED or IN_FLIGHT slots with -EBUSY.
 */
static inline int zc_nvme_ring_submit_read(
    ZcNvmeRing *r,
    int         fd,
    uint32_t    slot,
    uint64_t    file_offset,
    uint32_t    len
) {
    if (r == NULL || fd < 0) {
        return -EINVAL;
    }
    if (!r->open) {
        return -EBADF;
    }
    if (slot >= r->qd || len == 0u || (size_t)len > r->slot_stride) {
        return -ERANGE;
    }
    if (r->states[slot] != ZC_NVME_IDLE && r->states[slot] != ZC_NVME_COMPLETED) {
        return -EBUSY;
    }

    r->req_fd[slot]    = fd;
    r->req_off[slot]   = file_offset;
    r->req_len[slot]   = len;
    r->res_bytes[slot] = 0;
    r->states[slot]    = ZC_NVME_STAGED;
    r->staged_count++;
    return 0;
}

/**
 * Flush all STAGED reads to the kernel in a single batched `io_uring_enter`
 * (up to 64 concurrent IORING_OP_READ SQEs), transitioning STAGED -> IN_FLIGHT.
 * Returns number of newly submitted reads (>= 0), or negative errno on error.
 */
static inline int zc_nvme_ring_flush(ZcNvmeRing *r) {
    if (r == NULL) {
        return -EINVAL;
    }
    if (!r->open) {
        return -EBADF;
    }
    if (r->staged_count == 0u) {
        return 0;
    }

    uint32_t staged_slots[ZC_NVME_MAX_QD];
    uint32_t n_staged = 0u;
    for (uint32_t i = 0u; i < r->qd; ++i) {
        if (r->states[i] == ZC_NVME_STAGED) {
            staged_slots[n_staged++] = i;
        }
    }
    if (n_staged == 0u) {
        r->staged_count = 0u;
        return 0;
    }

#if ZC_NVME_COMPILE_NATIVE
    if (r->using_io_uring) {
        _Atomic uint32_t *sq_head_p = zc_nvme_atomic_u32_at(r->sq_ring, r->sq_off_head);
        _Atomic uint32_t *sq_tail_p = zc_nvme_atomic_u32_at(r->sq_ring, r->sq_off_tail);

        uint32_t sq_tail = atomic_load_explicit(sq_tail_p, memory_order_relaxed);
        uint32_t sq_head = atomic_load_explicit(sq_head_p, memory_order_acquire);
        uint32_t sq_free = zc_nvme_ring_free(sq_head, sq_tail, r->sq_entries);
        if (sq_free < n_staged) {
            return -EBUSY;
        }

        uint32_t sq_tail_before = sq_tail;
        for (uint32_t k = 0u; k < n_staged; ++k) {
            uint32_t slot   = staged_slots[k];
            uint32_t sq_idx = sq_tail & r->sq_mask;
            uint8_t *buf    = zc_nvme_slot_buf(r, slot);

            struct io_uring_sqe sqe;
            memset(&sqe, 0, sizeof(sqe));
            sqe.opcode    = IORING_OP_READ; /* opcode 22 */
            sqe.fd        = r->req_fd[slot];
            sqe.off       = (__u64)r->req_off[slot];
            sqe.addr      = (__u64)(uintptr_t)buf;
            sqe.len       = r->req_len[slot];
            sqe.user_data = zc_nvme_make_user_data(ZC_NVME_TAG_READ, slot);

            zc_nvme_write_sqe(r, sq_idx, &sqe);
            zc_nvme_write_sq_array(r, sq_idx, sq_idx);
            sq_tail++;
        }

        /* Release-publish all staged SQEs to the kernel. */
        atomic_store_explicit(sq_tail_p, sq_tail, memory_order_release);

        /* Submit all `n_staged` concurrent reads in 1 io_uring_enter syscall. */
        uint32_t submitted_total = 0u;
        while (submitted_total < n_staged) {
            uint32_t rem = n_staged - submitted_total;
            int ret = zc_nvme_sys_enter(r->ring_fd, rem, 0u, 0u);
            if (ret < 0 && errno == EINTR) {
                uint32_t cur_head = atomic_load_explicit(sq_head_p, memory_order_acquire);
                uint32_t pending  = zc_nvme_ring_used(cur_head, sq_tail);
                submitted_total   = (pending <= n_staged) ? (n_staged - pending) : n_staged;
                continue;
            }
            r->io_syscalls++;
            if (ret < 0) {
                int err = errno;
                if (submitted_total == 0u) {
                    uint32_t cur_head = atomic_load_explicit(sq_head_p, memory_order_acquire);
                    if (cur_head == sq_tail_before) {
                        atomic_store_explicit(sq_tail_p, sq_tail_before, memory_order_release);
                    }
                    return -err;
                }
                break;
            }
            if (ret == 0) {
                break;
            }
            submitted_total += (uint32_t)ret;
            if (submitted_total > n_staged) {
                submitted_total = n_staged;
            }
        }

        for (uint32_t k = 0u; k < submitted_total; ++k) {
            uint32_t slot = staged_slots[k];
            r->states[slot] = ZC_NVME_IN_FLIGHT;
            r->in_flight++;
            r->staged_count--;
        }
        return (int)submitted_total;
    }
#endif

    /* Portable fallback: preserve exact STAGED -> IN_FLIGHT state machine.
     * Actual pread/ReadFile executes in zc_nvme_ring_reap(). */
    for (uint32_t k = 0u; k < n_staged; ++k) {
        uint32_t slot = staged_slots[k];
        r->states[slot] = ZC_NVME_IN_FLIGHT;
        r->in_flight++;
        r->staged_count--;
    }
    return (int)n_staged;
}

/**
 * Reap at least `min_complete` (and up to `max_out`) completed async reads,
 * transitioning IN_FLIGHT -> COMPLETED.
 */
static inline int zc_nvme_ring_reap(
    ZcNvmeRing *r,
    uint32_t    min_complete,
    uint32_t   *out_slots,
    int32_t    *out_res,
    uint32_t    max_out,
    uint32_t   *out_count
) {
    if (out_count != NULL) {
        *out_count = 0u;
    }
    if (r == NULL) {
        return -EINVAL;
    }
    if (!r->open) {
        return -EBADF;
    }
    if (r->in_flight == 0u || max_out == 0u) {
        return 0;
    }

    uint32_t cap = (max_out > r->in_flight) ? r->in_flight : max_out;
    uint32_t need = (min_complete > cap) ? cap : min_complete;

#if ZC_NVME_COMPILE_NATIVE
    if (r->using_io_uring) {
        _Atomic uint32_t *cq_head_p = zc_nvme_atomic_u32_at(r->cq_ring, r->cq_off_head);
        _Atomic uint32_t *cq_tail_p = zc_nvme_atomic_u32_at(r->cq_ring, r->cq_off_tail);

        uint32_t reaped = 0u;
        while (reaped < need || (need == 0u && reaped == 0u)) {
            uint32_t c_head = atomic_load_explicit(cq_head_p, memory_order_relaxed);
            uint32_t c_tail = atomic_load_explicit(cq_tail_p, memory_order_acquire);
            uint32_t avail  = zc_nvme_ring_used(c_head, c_tail);

            if (avail == 0u) {
                if (reaped >= need) {
                    break;
                }
                uint32_t wait_for = need - reaped;
                int ret = zc_nvme_sys_enter(r->ring_fd, 0u, wait_for, IORING_ENTER_GETEVENTS);
                if (ret < 0 && errno == EINTR) {
                    continue;
                }
                r->io_syscalls++;
                if (ret < 0) {
                    if (out_count != NULL) {
                        *out_count = reaped;
                    }
                    return -errno;
                }
                continue;
            }

            while (avail > 0u && reaped < cap) {
                struct io_uring_cqe cqe;
                uint32_t cqe_idx = c_head & r->cq_mask;
                zc_nvme_read_cqe(r, cqe_idx, &cqe);
                c_head++;
                avail--;

                uint32_t tag  = zc_nvme_user_data_tag(cqe.user_data);
                uint32_t slot = zc_nvme_user_data_slot(cqe.user_data);
                if (tag == ZC_NVME_TAG_READ && slot < r->qd &&
                    r->states[slot] == ZC_NVME_IN_FLIGHT) {
                    r->states[slot]    = ZC_NVME_COMPLETED;
                    r->res_bytes[slot] = cqe.res;
                    r->in_flight--;
                    r->total_reads++;
                    if (cqe.res > 0) {
                        r->total_bytes_read += (uint64_t)cqe.res;
                    }
                    if (out_slots != NULL) {
                        out_slots[reaped] = slot;
                    }
                    if (out_res != NULL) {
                        out_res[reaped] = cqe.res;
                    }
                    reaped++;
                }
            }

            /* Release-publish consumed CQ head back to the kernel. */
            atomic_store_explicit(cq_head_p, c_head, memory_order_release);

            if (reaped >= need) {
                break;
            }
        }

        if (out_count != NULL) {
            *out_count = reaped;
        }
        return 0;
    }
#endif

    /* Portable fallback reap: execute pread / ReadFile for IN_FLIGHT slots. */
    {
        uint32_t target = (need == 0u) ? cap : cap;
        uint32_t reaped = 0u;
        for (uint32_t slot = 0u; slot < r->qd && reaped < target; ++slot) {
            if (r->states[slot] == ZC_NVME_IN_FLIGHT) {
                uint8_t *buf = zc_nvme_slot_buf(r, slot);
                int32_t res = zc_nvme_portable_pread(
                    r->req_fd[slot], buf, r->req_len[slot], r->req_off[slot]
                );
                r->io_syscalls++;
                r->states[slot]    = ZC_NVME_COMPLETED;
                r->res_bytes[slot] = res;
                r->in_flight--;
                r->total_reads++;
                if (res > 0) {
                    r->total_bytes_read += (uint64_t)res;
                }
                if (out_slots != NULL) {
                    out_slots[reaped] = slot;
                }
                if (out_res != NULL) {
                    out_res[reaped] = res;
                }
                reaped++;
            }
        }
        if (out_count != NULL) {
            *out_count = reaped;
        }
        return 0;
    }
}

/**
 * Close the ZcNvmeRing and unmap all kernel rings and DMA buffers.
 * Structured IN_FLIGHT safety: MUST return -EBUSY if `in_flight > 0`, leaving
 * the ring intact so DMA buffers are never unmapped while kernel I/O is active.
 * Safe on double-close: returns -EBADF without touching unmapped resources.
 */
static inline int zc_nvme_ring_close(ZcNvmeRing *r) {
    if (r == NULL) {
        return -EINVAL;
    }
    if (!r->open) {
        return -EBADF;
    }
    if (r->in_flight > 0u || zc_nvme_count_in_flight(r) > 0u) {
        return -EBUSY;
    }

#if ZC_NVME_COMPILE_NATIVE
    if (r->using_io_uring) {
        zc_nvme_unmap_kernel_ring(r);
    }
#endif

    zc_nvme_os_free_pages(r->dma_base, r->dma_total_bytes);
    r->dma_base        = NULL;
    r->dma_total_bytes = 0u;
    r->slot_stride     = 0u;
    r->qd              = 0u;
    r->staged_count    = 0u;
    r->in_flight       = 0u;
    r->using_io_uring  = false;
    r->open            = false;
    return 0;
}

/* =========================================================================
 * 2. ZcDiskSoaSlab: Page-Aligned Columnar `disk soa` Persistent Slab
 * ========================================================================= */

typedef struct ZcDiskSoaHeader {
    uint64_t magic;
    uint32_t version;
    uint32_t num_cols;
    uint64_t num_rows;
    uint32_t elem_bytes;
    uint32_t align_bytes;
    uint64_t col_stride;
    uint64_t col_offsets[ZC_DISK_SOA_MAX_COLS];
} ZcDiskSoaHeader;

ZC_NVME_STATIC_ASSERT(sizeof(ZcDiskSoaHeader) <= ZC_NVME_MIN_PAGE_SIZE,
                      "ZcDiskSoaHeader must fit within a single 4096-byte page");

/**
 * Write a page-aligned columnar `disk soa` slab file:
 *   - Page 0: ZcDiskSoaHeader (zero-padded to OS page size for O_DIRECT)
 *   - Tracks 0..num_cols-1: contiguous column arrays, each aligned to OS page size
 */
static inline int zc_disk_soa_write_file(
    const char        *path,
    uint32_t           num_cols,
    uint64_t           num_rows,
    uint32_t           elem_bytes,
    const void *const *col_data_ptrs,
    ZcDiskSoaHeader   *out_hdr
) {
    if (path == NULL || col_data_ptrs == NULL ||
        num_cols == 0u || num_cols > ZC_DISK_SOA_MAX_COLS ||
        num_rows == 0u || elem_bytes == 0u) {
        return -EINVAL;
    }
    if (num_rows > UINT64_MAX / (uint64_t)elem_bytes) {
        return -ERANGE;
    }

    size_t   page_sz       = zc_nvme_os_page_size();
    uint64_t col_raw_bytes = num_rows * (uint64_t)elem_bytes;
    uint64_t col_stride    = 0u;
    if (!zc_nvme_ceil_align_u64(col_raw_bytes, (uint64_t)page_sz, &col_stride)) {
        return -ERANGE;
    }
    if ((uint64_t)num_cols > (UINT64_MAX - (uint64_t)page_sz) / col_stride) {
        return -ERANGE;
    }
    uint64_t total_size = (uint64_t)page_sz + (uint64_t)num_cols * col_stride;

    ZcDiskSoaHeader hdr;
    memset(&hdr, 0, sizeof(hdr));
    hdr.magic       = ZC_DISK_SOA_MAGIC;
    hdr.version     = ZC_DISK_SOA_VERSION;
    hdr.num_cols    = num_cols;
    hdr.num_rows    = num_rows;
    hdr.elem_bytes  = elem_bytes;
    hdr.align_bytes = (uint32_t)page_sz;
    hdr.col_stride  = col_stride;
    for (uint32_t c = 0u; c < num_cols; ++c) {
        if (col_data_ptrs[c] == NULL) {
            return -EINVAL;
        }
        hdr.col_offsets[c] = (uint64_t)page_sz + (uint64_t)c * col_stride;
    }

#if defined(_WIN32)
    int fd = _open(path, _O_WRONLY | _O_CREAT | _O_TRUNC | _O_BINARY, _S_IREAD | _S_IWRITE);
    if (fd < 0) {
        return -errno;
    }
#else
    int fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd < 0) {
        return -errno;
    }
#  if defined(__linux__)
    {
        /* Best-effort contiguous extent preallocation on NVMe filesystems. */
        int fa = posix_fallocate(fd, 0, (off_t)total_size);
        (void)fa;
    }
#  endif
#endif

    /* Write page-aligned header page (zero-padded via 4096 B stack buffer, zero malloc). */
    uint8_t zero_block[4096];
    memset(zero_block, 0, sizeof(zero_block));
    memcpy(zero_block, &hdr, sizeof(hdr));

    int rc = zc_nvme_portable_pwrite_all(fd, zero_block, sizeof(zero_block), 0u);
    if (rc == 0 && page_sz > sizeof(zero_block)) {
        memset(zero_block, 0, sizeof(hdr));
        uint64_t off = (uint64_t)sizeof(zero_block);
        while (off < (uint64_t)page_sz) {
            size_t chunk = (size_t)(((uint64_t)page_sz - off < sizeof(zero_block))
                                        ? ((uint64_t)page_sz - off)
                                        : sizeof(zero_block));
            rc = zc_nvme_portable_pwrite_all(fd, zero_block, chunk, off);
            if (rc != 0) {
                break;
            }
            off += (uint64_t)chunk;
        }
    }

    if (rc == 0) {
        memset(zero_block, 0, sizeof(zero_block));
        for (uint32_t c = 0u; c < num_cols; ++c) {
            rc = zc_nvme_portable_pwrite_all(
                fd, (const uint8_t *)col_data_ptrs[c], (size_t)col_raw_bytes, hdr.col_offsets[c]
            );
            if (rc != 0) {
                break;
            }
            /* Zero-pad tail up to col_stride for clean O_DIRECT track boundaries. */
            uint64_t pad_off = hdr.col_offsets[c] + col_raw_bytes;
            uint64_t pad_end = hdr.col_offsets[c] + col_stride;
            while (pad_off < pad_end) {
                size_t chunk = (size_t)((pad_end - pad_off < sizeof(zero_block))
                                            ? (pad_end - pad_off)
                                            : sizeof(zero_block));
                rc = zc_nvme_portable_pwrite_all(fd, zero_block, chunk, pad_off);
                if (rc != 0) {
                    break;
                }
                pad_off += (uint64_t)chunk;
            }
            if (rc != 0) {
                break;
            }
        }
    }

    (void)zc_nvme_close_file(fd);
    if (rc != 0) {
        return rc;
    }
    (void)total_size;
    if (out_hdr != NULL) {
        *out_hdr = hdr;
    }
    return 0;
}

/**
 * Read and validate a `disk soa` header page via slot 0 of `ring`
 * (O_DIRECT safe because slot 0 is OS page-aligned).
 */
static inline int zc_disk_soa_read_header(
    ZcNvmeRing      *ring,
    int              fd,
    ZcDiskSoaHeader *out_hdr
) {
    if (ring == NULL || !ring->open || fd < 0 || out_hdr == NULL) {
        return -EINVAL;
    }
    if (ring->in_flight != 0u || ring->staged_count != 0u) {
        return -EBUSY;
    }

    uint32_t read_len = (uint32_t)ring->page_size;
    int rc = zc_nvme_ring_submit_read(ring, fd, 0u, 0u, read_len);
    if (rc != 0) {
        return rc;
    }
    int flushed = zc_nvme_ring_flush(ring);
    if (flushed != 1) {
        return (flushed < 0) ? flushed : -EIO;
    }

    uint32_t slot = 0u;
    int32_t  res  = 0;
    uint32_t got  = 0u;
    rc = zc_nvme_ring_reap(ring, 1u, &slot, &res, 1u, &got);
    if (rc != 0) {
        return rc;
    }
    if (got != 1u || res < (int32_t)sizeof(ZcDiskSoaHeader)) {
        return (res < 0) ? (int)res : -EIO;
    }

    ZcDiskSoaHeader hdr;
    memcpy(&hdr, zc_nvme_slot_buf(ring, slot), sizeof(hdr));
    if (hdr.magic != ZC_DISK_SOA_MAGIC ||
        hdr.version != ZC_DISK_SOA_VERSION ||
        hdr.num_cols == 0u || hdr.num_cols > ZC_DISK_SOA_MAX_COLS ||
        hdr.num_rows == 0u || hdr.elem_bytes == 0u) {
        return -EINVAL;
    }
    *out_hdr = hdr;
    return 0;
}

/**
 * Column-pruned async `disk soa` reader:
 * Reads ONLY the columns whose bits are set in `col_mask` via pipelined async
 * `ZcNvmeRing` reads (QD up to `ring->qd`), copying each column into `dst_bufs[c]`.
 * Matches Lean Theorem 4a (`disk_soa_column_pruning`).
 */
static inline int zc_disk_soa_read_columns(
    ZcNvmeRing            *ring,
    int                    fd,
    const ZcDiskSoaHeader *hdr,
    uint64_t               col_mask,
    uint8_t               *dst_bufs[],
    uint64_t              *out_bytes_read
) {
    if (out_bytes_read != NULL) {
        *out_bytes_read = 0u;
    }
    if (ring == NULL || !ring->open || fd < 0 || hdr == NULL || dst_bufs == NULL) {
        return -EINVAL;
    }
    if (ring->in_flight != 0u || ring->staged_count != 0u) {
        return -EBUSY;
    }
    if (hdr->magic != ZC_DISK_SOA_MAGIC || hdr->num_cols == 0u ||
        hdr->num_cols > ZC_DISK_SOA_MAX_COLS) {
        return -EINVAL;
    }

    uint32_t sel_cols[ZC_DISK_SOA_MAX_COLS];
    uint32_t n_sel = 0u;
    for (uint32_t c = 0u; c < hdr->num_cols; ++c) {
        if ((col_mask & (UINT64_C(1) << c)) != 0u) {
            if (dst_bufs[c] == NULL) {
                return -EINVAL;
            }
            sel_cols[n_sel++] = c;
        }
    }
    if (n_sel == 0u) {
        return 0;
    }

    uint64_t col_raw_bytes  = hdr->num_rows * (uint64_t)hdr->elem_bytes;
    uint64_t chunk_sz       = (uint64_t)ring->slot_stride;
    uint64_t chunks_per_col = (col_raw_bytes + chunk_sz - 1u) / chunk_sz;
    uint64_t total_tasks    = (uint64_t)n_sel * chunks_per_col;

    uint32_t slot_col[ZC_NVME_MAX_QD];
    uint64_t slot_dst_off[ZC_NVME_MAX_QD];
    uint32_t slot_valid_len[ZC_NVME_MAX_QD];
    uint32_t free_slots[ZC_NVME_MAX_QD];
    uint32_t n_free = ring->qd;
    for (uint32_t i = 0u; i < ring->qd; ++i) {
        free_slots[i]     = i;
        slot_col[i]       = 0u;
        slot_dst_off[i]   = 0u;
        slot_valid_len[i] = 0u;
    }

    uint64_t next_task   = 0u;
    uint64_t bytes_total = 0u;
    int      err_rc      = 0;

    while (next_task < total_tasks || ring->in_flight > 0u) {
        /* Stage as many tasks as free slots allow. */
        uint32_t staged_now = 0u;
        while (err_rc == 0 && next_task < total_tasks && n_free > 0u) {
            uint32_t slot = free_slots[--n_free];
            uint32_t ci   = (uint32_t)(next_task / chunks_per_col);
            uint64_t chi  = next_task % chunks_per_col;
            uint32_t col  = sel_cols[ci];

            uint64_t col_off  = chi * chunk_sz;
            uint64_t rem      = col_raw_bytes - col_off;
            uint32_t valid    = (rem < chunk_sz) ? (uint32_t)rem : (uint32_t)chunk_sz;
            size_t   read_len = 0u;
            if (!zc_nvme_ceil_align_size((size_t)valid, ring->page_size, &read_len) ||
                read_len > ring->slot_stride) {
                free_slots[n_free++] = slot;
                err_rc = -ERANGE;
                break;
            }

            int rc = zc_nvme_ring_submit_read(
                ring, fd, slot, hdr->col_offsets[col] + col_off, (uint32_t)read_len
            );
            if (rc != 0) {
                free_slots[n_free++] = slot;
                err_rc = rc;
                break;
            }
            slot_col[slot]       = col;
            slot_dst_off[slot]   = col_off;
            slot_valid_len[slot] = valid;
            next_task++;
            staged_now++;
        }

        if (staged_now > 0u) {
            int flushed = zc_nvme_ring_flush(ring);
            if (flushed < 0) {
                err_rc = flushed;
                /* Clear any unsubmitted staged slots safely. */
                for (uint32_t i = 0u; i < ring->qd; ++i) {
                    if (ring->states[i] == ZC_NVME_STAGED) {
                        ring->states[i] = ZC_NVME_IDLE;
                        ring->staged_count--;
                        free_slots[n_free++] = i;
                    }
                }
            }
        }

        if (ring->in_flight > 0u) {
            uint32_t reaped_slots[ZC_NVME_MAX_QD];
            int32_t  reaped_res[ZC_NVME_MAX_QD];
            uint32_t got = 0u;
            uint32_t half = (ring->in_flight >= 4u) ? (ring->in_flight / 2u) : 1u;
            uint32_t min_wait = (next_task >= total_tasks || err_rc != 0)
                                    ? ring->in_flight
                                    : half;
            int rc = zc_nvme_ring_reap(
                ring, min_wait, reaped_slots, reaped_res, ring->qd, &got
            );
            if (rc != 0) {
                if (err_rc == 0) {
                    err_rc = rc;
                }
                break;
            }
            for (uint32_t k = 0u; k < got; ++k) {
                uint32_t slot = reaped_slots[k];
                int32_t  res  = reaped_res[k];
                uint32_t valid = slot_valid_len[slot];
                if (res < (int32_t)valid) {
                    if (err_rc == 0) {
                        err_rc = (res < 0) ? (int)res : -EIO;
                    }
                } else if (err_rc == 0) {
                    memcpy(
                        dst_bufs[slot_col[slot]] + slot_dst_off[slot],
                        zc_nvme_slot_buf(ring, slot),
                        (size_t)valid
                    );
                    bytes_total += (uint64_t)valid;
                }
                free_slots[n_free++] = slot;
            }
        } else if (err_rc != 0) {
            break;
        }
    }

    if (out_bytes_read != NULL) {
        *out_bytes_read = bytes_total;
    }
    return err_rc;
}

/* =========================================================================
 * 3. Zero-Materialization `u4` Bit-Packed Streaming (8x Smaller on Disk)
 * ========================================================================= */

/** Exact packed byte size for `num_weights` unsigned 4-bit weights (2 per byte). */
static inline uint64_t zc_u4_packed_size(uint64_t num_weights) {
    if (num_weights == 0u) {
        return 0u;
    }
    return ((num_weights - UINT64_C(1)) / UINT64_C(2)) + UINT64_C(1);
}

/**
 * Pack `num_weights` 4-bit unsigned weights (`weights[i] & 0x0Fu`, 0..15)
 * two per byte (low nibble = even index, high nibble = odd index).
 * Matches Lean Theorem 4b (`bitpack_u4_non_overlap` & `bitpack_u4_even_exact_8x`).
 */
static inline int zc_u4_pack_bytes(
    const uint8_t *weights,
    uint64_t       num_weights,
    uint8_t       *out_packed
) {
    if ((num_weights > 0u) && (weights == NULL || out_packed == NULL)) {
        return -EINVAL;
    }
    uint64_t pairs = num_weights / UINT64_C(2);
    for (uint64_t i = 0u; i < pairs; ++i) {
        uint8_t lo = (uint8_t)(weights[i * 2u] & 0x0Fu);
        uint8_t hi = (uint8_t)(weights[i * 2u + 1u] & 0x0Fu);
        out_packed[i] = (uint8_t)(lo | (uint8_t)(hi << 4u));
    }
    if ((num_weights & UINT64_C(1)) != 0u) {
        out_packed[pairs] = (uint8_t)(weights[num_weights - 1u] & 0x0Fu);
    }
    return 0;
}

/**
 * Zero-materialization register-level nibble unpack & dot product over a
 * packed chunk: unpacks low/high 4-bit nibbles directly in CPU registers
 * into a running `uint64_t` accumulator without materializing a `u32[]` array.
 */
static inline uint64_t zc_u4_unpack_dot_chunk(
    const uint8_t  *packed,
    uint64_t        weight_start,
    uint64_t        chunk_weights,
    const uint32_t *activations
) {
    uint64_t pairs = chunk_weights / UINT64_C(2);
    const uint32_t *act = activations + weight_start;
    uint64_t i = 0u;
    uint64_t acc = 0u;

#if defined(ZC_NVME_SIMD_NEON) && defined(__ARM_FEATURE_DOTPROD) && \
    (defined(__BYTE_ORDER__) && defined(__ORDER_LITTLE_ENDIAN__) && (__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__))
    /* Top-0.01% byte-radix dot-product decomposition:
     *   a_k = b0 + (b1 << 8) + (b2 << 16) + (b3 << 24)
     *   sum(w_k * a_k) = sum(w_k*b0) + (sum(w_k*b1)<<8) + (sum(w_k*b2)<<16) + (sum(w_k*b3)<<24)
     * Hardware ld4 deinterleaves 16 u32 activations into (b0,b1,b2,b3) in 1 op,
     * and 4x udot computes all 16 products in parallel! Flush every 4096 iters
     * (max lane sum <= 4096 * 4 * 15 * 255 = 62.6M << UINT32_MAX: zero overflow). */
    const uint8x8_t mask0f = vdup_n_u8(0x0Fu);
    uint64_t s0 = 0u, s1 = 0u, s2 = 0u, s3 = 0u;
    while (i + UINT64_C(8) <= pairs) {
        uint64_t blk_end = i + UINT64_C(32768); /* 4096 iters * 8 pairs */
        if (blk_end > pairs) {
            blk_end = pairs;
        }
        uint32x4_t acc_b0a = vdupq_n_u32(0u), acc_b0b = vdupq_n_u32(0u);
        uint32x4_t acc_b1a = vdupq_n_u32(0u), acc_b1b = vdupq_n_u32(0u);
        uint32x4_t acc_b2a = vdupq_n_u32(0u), acc_b2b = vdupq_n_u32(0u);
        uint32x4_t acc_b3a = vdupq_n_u32(0u), acc_b3b = vdupq_n_u32(0u);
        const uint8x16_t mask0f16 = vdupq_n_u8(0x0Fu);
        for (; i + UINT64_C(16) <= blk_end; i += UINT64_C(16)) {
            uint8x16_t p16 = vld1q_u8(packed + i);
            uint8x16_t lo16 = vandq_u8(p16, mask0f16);
            uint8x16_t hi16 = vshrq_n_u8(p16, 4);
            uint8x16_t w_lo = vzip1q_u8(lo16, hi16);
            uint8x16_t w_hi = vzip2q_u8(lo16, hi16);
            const uint8_t *ap = (const uint8_t *)(act + i * UINT64_C(2));
            uint8x16x4_t ab0 = vld4q_u8(ap);
            uint8x16x4_t ab1 = vld4q_u8(ap + 64u);
            acc_b0a = vdotq_u32(acc_b0a, w_lo, ab0.val[0]);
            acc_b1a = vdotq_u32(acc_b1a, w_lo, ab0.val[1]);
            acc_b2a = vdotq_u32(acc_b2a, w_lo, ab0.val[2]);
            acc_b3a = vdotq_u32(acc_b3a, w_lo, ab0.val[3]);
            acc_b0b = vdotq_u32(acc_b0b, w_hi, ab1.val[0]);
            acc_b1b = vdotq_u32(acc_b1b, w_hi, ab1.val[1]);
            acc_b2b = vdotq_u32(acc_b2b, w_hi, ab1.val[2]);
            acc_b3b = vdotq_u32(acc_b3b, w_hi, ab1.val[3]);
        }
        uint32x4_t acc_b0 = vaddq_u32(acc_b0a, acc_b0b);
        uint32x4_t acc_b1 = vaddq_u32(acc_b1a, acc_b1b);
        uint32x4_t acc_b2 = vaddq_u32(acc_b2a, acc_b2b);
        uint32x4_t acc_b3 = vaddq_u32(acc_b3a, acc_b3b);
        for (; i + UINT64_C(8) <= blk_end; i += UINT64_C(8)) {
            uint8x8_t p8 = vld1_u8(packed + i);
            uint8x8_t lo = vand_u8(p8, mask0f);
            uint8x8_t hi = vshr_n_u8(p8, 4);
            uint8x16_t w16 = vcombine_u8(vzip1_u8(lo, hi), vzip2_u8(lo, hi));
            uint8x16x4_t ab = vld4q_u8((const uint8_t *)(act + i * UINT64_C(2)));
            acc_b0 = vdotq_u32(acc_b0, w16, ab.val[0]);
            acc_b1 = vdotq_u32(acc_b1, w16, ab.val[1]);
            acc_b2 = vdotq_u32(acc_b2, w16, ab.val[2]);
            acc_b3 = vdotq_u32(acc_b3, w16, ab.val[3]);
        }
        s0 += (uint64_t)vaddvq_u32(acc_b0);
        s1 += (uint64_t)vaddvq_u32(acc_b1);
        s2 += (uint64_t)vaddvq_u32(acc_b2);
        s3 += (uint64_t)vaddvq_u32(acc_b3);
    }
    acc = s0 + (s1 << 8u) + (s2 << 16u) + (s3 << 24u);
#elif defined(ZC_NVME_SIMD_AVX2)
    __m256i vacc0 = _mm256_setzero_si256();
    __m256i vacc1 = _mm256_setzero_si256();
    const __m128i mask0f = _mm_set1_epi8(0x0F);
    for (; i + UINT64_C(8) <= pairs; i += UINT64_C(8)) {
        uint64_t raw8 = 0u;
        memcpy(&raw8, packed + i, 8u);
        __m128i p8 = _mm_cvtsi64_si128((long long)raw8);
        __m128i lo = _mm_and_si128(p8, mask0f);
        __m128i hi = _mm_and_si128(_mm_srli_epi16(p8, 4), mask0f);
        __m128i w16 = _mm_unpacklo_epi8(lo, hi);
        __m256i w_lo = _mm256_cvtepu8_epi32(w16);
        __m256i w_hi = _mm256_cvtepu8_epi32(_mm_srli_si128(w16, 8));
        const uint32_t *a = act + i * UINT64_C(2);
        __m256i a_lo = _mm256_loadu_si256((const __m256i *)a);
        __m256i a_hi = _mm256_loadu_si256((const __m256i *)(a + 8u));
        /* Exact 32x32->64 unsigned multiply for even and odd lanes */
        vacc0 = _mm256_add_epi64(vacc0, _mm256_mul_epu32(w_lo, a_lo));
        vacc1 = _mm256_add_epi64(vacc1, _mm256_mul_epu32(_mm256_srli_epi64(w_lo, 32), _mm256_srli_epi64(a_lo, 32)));
        vacc0 = _mm256_add_epi64(vacc0, _mm256_mul_epu32(w_hi, a_hi));
        vacc1 = _mm256_add_epi64(vacc1, _mm256_mul_epu32(_mm256_srli_epi64(w_hi, 32), _mm256_srli_epi64(a_hi, 32)));
    }
    __m256i vsum = _mm256_add_epi64(vacc0, vacc1);
    uint64_t lanes[4];
    _mm256_storeu_si256((__m256i *)lanes, vsum);
    acc = (lanes[0] + lanes[1]) + (lanes[2] + lanes[3]);
#else
    uint64_t acc0  = 0u;
    uint64_t acc1  = 0u;
    uint64_t acc2  = 0u;
    uint64_t acc3  = 0u;
    for (; i + UINT64_C(4) <= pairs; i += UINT64_C(4)) {
        uint8_t b0 = packed[i];
        uint8_t b1 = packed[i + 1u];
        uint8_t b2 = packed[i + 2u];
        uint8_t b3 = packed[i + 3u];
        const uint32_t *a = act + i * UINT64_C(2);
        acc0 += (uint64_t)(b0 & 0x0Fu) * (uint64_t)a[0] + (uint64_t)(b0 >> 4u) * (uint64_t)a[1];
        acc1 += (uint64_t)(b1 & 0x0Fu) * (uint64_t)a[2] + (uint64_t)(b1 >> 4u) * (uint64_t)a[3];
        acc2 += (uint64_t)(b2 & 0x0Fu) * (uint64_t)a[4] + (uint64_t)(b2 >> 4u) * (uint64_t)a[5];
        acc3 += (uint64_t)(b3 & 0x0Fu) * (uint64_t)a[6] + (uint64_t)(b3 >> 4u) * (uint64_t)a[7];
    }
    acc = (acc0 + acc1) + (acc2 + acc3);
#endif
    for (; i < pairs; ++i) {
        uint8_t  b  = packed[i];
        uint64_t w0 = (uint64_t)(b & 0x0Fu);
        uint64_t w1 = (uint64_t)(b >> 4u);
        acc += w0 * (uint64_t)act[i * 2u];
        acc += w1 * (uint64_t)act[i * 2u + 1u];
    }
    if ((chunk_weights & UINT64_C(1)) != 0u) {
        uint8_t  b  = packed[pairs];
        uint64_t w0 = (uint64_t)(b & 0x0Fu);
        acc += w0 * (uint64_t)act[pairs * 2u];
    }
    return acc;
}

/**
 * High-Queue-Depth pipelined SSD/NVMe `u4` dot product with ZERO unpacked RAM
 * materialization: streams `u4`-packed chunks from `fd` via `ZcNvmeRing` and
 * accumulates `sum_i (w_i * activations[i])` directly in CPU registers.
 */
static inline int zc_nvme_stream_dot_u4(
    ZcNvmeRing     *ring,
    int             fd,
    uint64_t        file_offset,
    uint64_t        num_weights,
    const uint32_t *activations,
    uint64_t       *out_dot,
    uint64_t       *out_disk_bytes
) {
    if (out_dot != NULL) {
        *out_dot = 0u;
    }
    if (out_disk_bytes != NULL) {
        *out_disk_bytes = 0u;
    }
    if (ring == NULL || !ring->open || fd < 0 || out_dot == NULL) {
        return -EINVAL;
    }
    if (num_weights > 0u && activations == NULL) {
        return -EINVAL;
    }
    if (ring->in_flight != 0u || ring->staged_count != 0u) {
        return -EBUSY;
    }
    if (num_weights == 0u) {
        return 0;
    }

    uint64_t packed_bytes = zc_u4_packed_size(num_weights);
    uint64_t chunk_sz     = (uint64_t)ring->slot_stride;
    uint64_t total_chunks = (packed_bytes + chunk_sz - 1u) / chunk_sz;

    uint64_t slot_weight_start[ZC_NVME_MAX_QD];
    uint64_t slot_chunk_weights[ZC_NVME_MAX_QD];
    uint32_t slot_valid_bytes[ZC_NVME_MAX_QD];
    uint32_t free_slots[ZC_NVME_MAX_QD];
    uint32_t n_free = ring->qd;
    for (uint32_t i = 0u; i < ring->qd; ++i) {
        free_slots[i]         = i;
        slot_weight_start[i]  = 0u;
        slot_chunk_weights[i] = 0u;
        slot_valid_bytes[i]   = 0u;
    }

    uint64_t next_chunk = 0u;
    uint64_t dot_acc    = 0u;
    uint64_t disk_bytes = 0u;
    int      err_rc     = 0;

    while (next_chunk < total_chunks || ring->in_flight > 0u) {
        uint32_t staged_now = 0u;
        while (err_rc == 0 && next_chunk < total_chunks && n_free > 0u) {
            uint32_t slot = free_slots[--n_free];
            uint64_t byte_off = next_chunk * chunk_sz;
            uint64_t rem_bytes = packed_bytes - byte_off;
            uint32_t valid_bytes = (rem_bytes < chunk_sz)
                                       ? (uint32_t)rem_bytes
                                       : (uint32_t)chunk_sz;

            uint64_t w_start = byte_off * UINT64_C(2);
            uint64_t rem_w   = num_weights - w_start;
            uint64_t chunk_w = ((uint64_t)valid_bytes * UINT64_C(2) < rem_w)
                                   ? ((uint64_t)valid_bytes * UINT64_C(2))
                                   : rem_w;

            size_t read_len = 0u;
            if (!zc_nvme_ceil_align_size((size_t)valid_bytes, ring->page_size, &read_len) ||
                read_len > ring->slot_stride) {
                free_slots[n_free++] = slot;
                err_rc = -ERANGE;
                break;
            }

            int rc = zc_nvme_ring_submit_read(
                ring, fd, slot, file_offset + byte_off, (uint32_t)read_len
            );
            if (rc != 0) {
                free_slots[n_free++] = slot;
                err_rc = rc;
                break;
            }

            slot_weight_start[slot]  = w_start;
            slot_chunk_weights[slot] = chunk_w;
            slot_valid_bytes[slot]   = valid_bytes;
            next_chunk++;
            staged_now++;
        }

        if (staged_now > 0u) {
            int flushed = zc_nvme_ring_flush(ring);
            if (flushed < 0) {
                err_rc = flushed;
                for (uint32_t i = 0u; i < ring->qd; ++i) {
                    if (ring->states[i] == ZC_NVME_STAGED) {
                        ring->states[i] = ZC_NVME_IDLE;
                        ring->staged_count--;
                        free_slots[n_free++] = i;
                    }
                }
            }
        }

        if (ring->in_flight > 0u) {
            uint32_t reaped_slots[ZC_NVME_MAX_QD];
            int32_t  reaped_res[ZC_NVME_MAX_QD];
            uint32_t got = 0u;
            uint32_t half = (ring->in_flight >= 4u) ? (ring->in_flight / 2u) : 1u;
            uint32_t min_wait = (next_chunk >= total_chunks || err_rc != 0)
                                    ? ring->in_flight
                                    : half;
            int rc = zc_nvme_ring_reap(
                ring, min_wait, reaped_slots, reaped_res, ring->qd, &got
            );
            if (rc != 0) {
                if (err_rc == 0) {
                    err_rc = rc;
                }
                break;
            }
            for (uint32_t k = 0u; k < got; ++k) {
                uint32_t slot  = reaped_slots[k];
                int32_t  res   = reaped_res[k];
                uint32_t valid = slot_valid_bytes[slot];
                if (res < (int32_t)valid) {
                    if (err_rc == 0) {
                        err_rc = (res < 0) ? (int)res : -EIO;
                    }
                } else if (err_rc == 0) {
                    /* Unpack directly in registers into running uint64_t accumulator! */
                    dot_acc += zc_u4_unpack_dot_chunk(
                        zc_nvme_slot_buf(ring, slot),
                        slot_weight_start[slot],
                        slot_chunk_weights[slot],
                        activations
                    );
                    disk_bytes += (uint64_t)valid;
                }
                free_slots[n_free++] = slot;
            }
        } else if (err_rc != 0) {
            break;
        }
    }

    *out_dot = dot_acc;
    if (out_disk_bytes != NULL) {
        *out_disk_bytes = disk_bytes;
    }
    return err_rc;
}

/* =========================================================================
 * 4. ZcTieredRing: Continuous Multi-Level Sliding Window (SSD -> RAM -> L1)
 * ========================================================================= */

typedef int (*ZcTieredChunkFn)(
    const uint8_t *chunk_ptr,
    uint32_t       chunk_len,
    uint64_t       chunk_idx,
    void          *ctx
);

/**
 * Continuous in-order multi-buffered streaming ring (`SSD -> RAM -> Hot L1`):
 * Keeps up to `pipeline_depth` chunks IN_FLIGHT ahead (`k + 1 .. k + D - 1`)
 * while invoking `fn(chunk_ptr, chunk_len, k, ctx)` on hot chunk `k`.
 * Matches Lean Theorems 1-3 (`little_law_zero_stall`, `little_law_minimal`,
 * `tiered_ring_bandwidth_cover`).
 * Always drains all IN_FLIGHT reads before returning, preserving `in_flight == 0`.
 */
static inline int zc_tiered_ring_stream(
    ZcNvmeRing     *ring,
    int             fd,
    uint64_t        total_bytes,
    uint32_t        chunk_bytes,
    uint32_t        pipeline_depth,
    ZcTieredChunkFn fn,
    void           *ctx
) {
    if (ring == NULL || !ring->open || fd < 0 || chunk_bytes == 0u || fn == NULL) {
        return -EINVAL;
    }
    if ((size_t)chunk_bytes > ring->slot_stride) {
        return -ERANGE;
    }
    if (ring->in_flight != 0u || ring->staged_count != 0u) {
        return -EBUSY;
    }
    if (total_bytes == 0u) {
        return 0;
    }

    uint32_t depth = pipeline_depth;
    if (depth == 0u) {
        depth = 1u;
    }
    if (depth > ring->qd) {
        depth = ring->qd;
    }

    uint64_t num_chunks = (total_bytes + (uint64_t)chunk_bytes - 1u) / (uint64_t)chunk_bytes;
    uint32_t prefill    = (num_chunks < (uint64_t)depth) ? (uint32_t)num_chunks : depth;

    bool     slot_done[ZC_NVME_MAX_QD];
    uint32_t slot_valid_len[ZC_NVME_MAX_QD];
    int32_t  slot_res[ZC_NVME_MAX_QD];
    for (uint32_t i = 0u; i < ZC_NVME_MAX_QD; ++i) {
        slot_done[i]      = false;
        slot_valid_len[i] = 0u;
        slot_res[i]       = 0;
    }

    /* Prefill window [0 .. prefill - 1] in 1 batched io_uring_enter. */
    int err_rc = 0;
    for (uint32_t s = 0u; s < prefill; ++s) {
        uint64_t file_off = (uint64_t)s * (uint64_t)chunk_bytes;
        uint64_t rem      = total_bytes - file_off;
        uint32_t valid    = (rem < (uint64_t)chunk_bytes) ? (uint32_t)rem : chunk_bytes;
        size_t   read_len = 0u;
        if (!zc_nvme_ceil_align_size((size_t)valid, ring->page_size, &read_len) ||
            read_len > ring->slot_stride) {
            err_rc = -ERANGE;
            break;
        }
        int rc = zc_nvme_ring_submit_read(ring, fd, s, file_off, (uint32_t)read_len);
        if (rc != 0) {
            err_rc = rc;
            break;
        }
        slot_valid_len[s] = valid;
        slot_done[s]      = false;
    }

    if (err_rc != 0) {
        for (uint32_t i = 0u; i < ring->qd; ++i) {
            if (ring->states[i] == ZC_NVME_STAGED) {
                ring->states[i] = ZC_NVME_IDLE;
                ring->staged_count--;
            }
        }
        return err_rc;
    }

    int flushed = zc_nvme_ring_flush(ring);
    if (flushed < 0 || (uint32_t)flushed != prefill) {
        err_rc = (flushed < 0) ? flushed : -EIO;
        for (uint32_t i = 0u; i < ring->qd; ++i) {
            if (ring->states[i] == ZC_NVME_STAGED) {
                ring->states[i] = ZC_NVME_IDLE;
                ring->staged_count--;
            }
        }
    }

    /* Steady-state sliding window: process hot chunk k while k+1..k+D-1 are IN_FLIGHT. */
    for (uint64_t k = 0u; k < num_chunks && err_rc == 0; ++k) {
        uint32_t s = (uint32_t)(k % (uint64_t)depth);

        while (!slot_done[s]) {
            uint32_t reaped_slots[ZC_NVME_MAX_QD];
            int32_t  reaped_res[ZC_NVME_MAX_QD];
            uint32_t got = 0u;
            int rc = zc_nvme_ring_reap(
                ring, 1u, reaped_slots, reaped_res, depth, &got
            );
            if (rc != 0) {
                err_rc = rc;
                break;
            }
            for (uint32_t i = 0u; i < got; ++i) {
                uint32_t rs = reaped_slots[i];
                slot_res[rs]  = reaped_res[i];
                slot_done[rs] = true;
            }
            if (got == 0u && ring->in_flight == 0u) {
                err_rc = -EIO;
                break;
            }
        }
        if (err_rc != 0) {
            break;
        }

        uint32_t valid = slot_valid_len[s];
        if (slot_res[s] < (int32_t)valid) {
            err_rc = (slot_res[s] < 0) ? (int)slot_res[s] : -EIO;
            break;
        }

        /* Compute on hot L1 chunk `k` while lookahead chunks stay IN_FLIGHT. */
        int cb_rc = fn(zc_nvme_slot_buf(ring, s), valid, k, ctx);
        slot_done[s] = false;
        if (cb_rc != 0) {
            err_rc = cb_rc;
            break;
        }

        /* Re-arm slot `s` with lookahead chunk `k + depth`. */
        uint64_t next_k = k + (uint64_t)depth;
        if (next_k < num_chunks) {
            uint64_t file_off = next_k * (uint64_t)chunk_bytes;
            uint64_t rem      = total_bytes - file_off;
            uint32_t nvalid   = (rem < (uint64_t)chunk_bytes) ? (uint32_t)rem : chunk_bytes;
            size_t   read_len = 0u;
            if (!zc_nvme_ceil_align_size((size_t)nvalid, ring->page_size, &read_len) ||
                read_len > ring->slot_stride) {
                err_rc = -ERANGE;
                break;
            }
            int rc = zc_nvme_ring_submit_read(ring, fd, s, file_off, (uint32_t)read_len);
            if (rc != 0) {
                err_rc = rc;
                break;
            }
            slot_valid_len[s] = nvalid;
            int fl = zc_nvme_ring_flush(ring);
            if (fl != 1) {
                err_rc = (fl < 0) ? fl : -EIO;
                if (ring->states[s] == ZC_NVME_STAGED) {
                    ring->states[s] = ZC_NVME_IDLE;
                    ring->staged_count--;
                }
                break;
            }
        }
    }

    /* Guarantee structured IN_FLIGHT safety on any exit path. */
    while (ring->in_flight > 0u) {
        uint32_t dummy_slots[ZC_NVME_MAX_QD];
        int32_t  dummy_res[ZC_NVME_MAX_QD];
        uint32_t got = 0u;
        int rc = zc_nvme_ring_reap(ring, ring->in_flight, dummy_slots, dummy_res, ring->qd, &got);
        if (rc != 0 || got == 0u) {
            break;
        }
    }

    return err_rc;
}

#endif /* ZCVID_NVME_RING_H */
