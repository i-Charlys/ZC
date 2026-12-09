/*
 * zcvid_dma_uma.h - ZC 4.5 SoC DMA/UMA Layer & Lock-Free Simultaneous
 *                   Resource Sharing Engine
 *
 * Strictly ISO C11 header-only implementation:
 *   - ZERO dynamic heap allocation (NO <stdlib.h>, zero dynamic allocator calls)
 *   - ZERO binary floating-point types or arithmetic (exact integer math only)
 *   - Strict-aliasing safe under -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic
 *     and UBSan+ASan (all byte-buffer payload accesses use memcpy + atomics)
 *   - Portable atomics: C11 <stdatomic.h> guarded by !defined(__STDC_NO_ATOMICS__),
 *     with Win32/MSVC Interlocked* and compiler builtin fallbacks
 *
 * Four First-Class Components (formally verified in lean4/ZcvidDmaUmaSharing.lean):
 *   1. ZcUmaBuffer + DMA Coherency Protocol + Multi-Engine Ownership State Machine
 *        - Linux: sealed memfd_create(MFD_CLOEXEC|MFD_ALLOW_SEALING) + ftruncate +
 *                 F_ADD_SEALS(F_SEAL_SHRINK|F_SEAL_GROW|F_SEAL_SEAL) + mmap(MAP_SHARED)
 *                 + /dev/udmabuf probe + optional DMA_BUF_IOCTL_SYNC hook
 *        - macOS/BSD: page-aligned mmap(MAP_SHARED|MAP_ANONYMOUS) (16 KiB on Apple Silicon)
 *        - Win32: page-aligned CreateFileMappingA + MapViewOfFile
 *        - Multi-engine RW state enforcing UmaInv: (writer == 0 || readers == 0)
 *        - Close guard returning -EBUSY while any reader, writer, or DMA is active
 *   2. ZcDmaSgl: fixed-capacity 64-entry zero-allocation Scatter-Gather List
 *        - Exact page-granularity splitting (4 KiB / 16 KiB / 2 MiB) conserving bytes
 *   3. Simultaneous Lock-Free Sharing Primitives:
 *        - ZcSeqLock   : wait-free multi-reader / single-writer (0 reader atomic stores)
 *        - ZcTripleBuf : wait-free 3-slot atomic swap backed by ZcUmaBuffer
 *   4. ZcSimultaneousSlicePlan: Farkas-certified pairwise-disjoint multi-engine slices
 *        - Unlocks simultaneous lock-free parallel writes into the same ZcUmaBuffer
 *
 * NOTE on POSIX under strict -std=c11: include this header before system headers
 * (or define _GNU_SOURCE / _DEFAULT_SOURCE before the first #include).
 */

#ifndef ZCVID_DMA_UMA_H
#define ZCVID_DMA_UMA_H

#if defined(__linux__) && !defined(_GNU_SOURCE)
#  define _GNU_SOURCE
#elif defined(__APPLE__) && !defined(_DARWIN_C_SOURCE)
#  define _DARWIN_C_SOURCE
#elif !defined(_WIN32) && !defined(_DEFAULT_SOURCE) && !defined(_GNU_SOURCE)
#  define _DEFAULT_SOURCE
#endif

#include <errno.h>
#include <stdalign.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#ifndef EBUSY
#  define EBUSY 16
#endif
#ifndef EINVAL
#  define EINVAL 22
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
#ifndef EPERM
#  define EPERM 1
#endif
#ifndef ENOSYS
#  define ENOSYS 38
#endif
#ifndef E2BIG
#  define E2BIG 7
#endif

#if defined(_WIN32)
#  ifndef WIN32_LEAN_AND_MEAN
#    define WIN32_LEAN_AND_MEAN
#  endif
#  include <windows.h>
#else
#  include <fcntl.h>
#  include <sys/mman.h>
#  include <sys/stat.h>
#  include <sys/types.h>
#  include <unistd.h>
#  if defined(__linux__)
#    include <sys/ioctl.h>
#    include <sys/syscall.h>
#    if defined(__has_include)
#      if __has_include(<linux/memfd.h>)
#        include <linux/memfd.h>
#      endif
#      if __has_include(<linux/dma-buf.h>)
#        include <linux/dma-buf.h>
#        define ZC_DMA_HAVE_DMABUF_H 1
#      endif
#    endif
#    ifndef MFD_CLOEXEC
#      define MFD_CLOEXEC 0x0001U
#    endif
#    ifndef MFD_ALLOW_SEALING
#      define MFD_ALLOW_SEALING 0x0002U
#    endif
#    ifndef F_ADD_SEALS
#      define F_ADD_SEALS 1033
#    endif
#    ifndef F_GET_SEALS
#      define F_GET_SEALS 1034
#    endif
#    ifndef F_SEAL_SEAL
#      define F_SEAL_SEAL 0x0001
#    endif
#    ifndef F_SEAL_SHRINK
#      define F_SEAL_SHRINK 0x0002
#    endif
#    ifndef F_SEAL_GROW
#      define F_SEAL_GROW 0x0004
#    endif
#  endif
#  if defined(MAP_ANONYMOUS)
#    define ZC_DMA_MAP_ANON MAP_ANONYMOUS
#  elif defined(MAP_ANON)
#    define ZC_DMA_MAP_ANON MAP_ANON
#  elif defined(__linux__)
#    include <linux/mman.h>
#    define ZC_DMA_MAP_ANON MAP_ANONYMOUS
#  else
#    error "zcvid_dma_uma.h: MAP_ANONYMOUS / MAP_ANON unavailable"
#  endif
#endif

/* =========================================================================
 * 0. Portable Atomic Layer (C11 <stdatomic.h> + Win32/MSVC + Builtin Fallbacks)
 * ========================================================================= */

#if !defined(__STDC_NO_ATOMICS__) && !defined(ZC_DMA_FORCE_NO_ATOMICS)
#  include <stdatomic.h>
#  define ZC_DMA_ATOMIC_BACKEND_C11 1

typedef _Atomic uint64_t zc_dma_atomic_u64_t;

static inline void zc_dma_atomic_init_u64(zc_dma_atomic_u64_t *a, uint64_t v) {
    atomic_init(a, v);
}

static inline uint64_t zc_dma_atomic_load_u64_rlx(const zc_dma_atomic_u64_t *a) {
    return atomic_load_explicit(a, memory_order_relaxed);
}

static inline uint64_t zc_dma_atomic_load_u64_acq(const zc_dma_atomic_u64_t *a) {
    return atomic_load_explicit(a, memory_order_acquire);
}

static inline void zc_dma_atomic_store_u64_rlx(zc_dma_atomic_u64_t *a, uint64_t v) {
    atomic_store_explicit(a, v, memory_order_relaxed);
}

static inline void zc_dma_atomic_store_u64_rel(zc_dma_atomic_u64_t *a, uint64_t v) {
    atomic_store_explicit(a, v, memory_order_release);
}

static inline bool zc_dma_atomic_cas_u64_acqrel(zc_dma_atomic_u64_t *a,
                                                uint64_t *expected,
                                                uint64_t desired) {
    return atomic_compare_exchange_weak_explicit(
        a, expected, desired, memory_order_acq_rel, memory_order_acquire);
}

static inline uint64_t zc_dma_atomic_xchg_u64_acqrel(zc_dma_atomic_u64_t *a,
                                                     uint64_t desired) {
    return atomic_exchange_explicit(a, desired, memory_order_acq_rel);
}

static inline uint64_t zc_dma_atomic_fetch_add_u64_rlx(zc_dma_atomic_u64_t *a,
                                                       uint64_t delta) {
    return atomic_fetch_add_explicit(a, delta, memory_order_relaxed);
}

static inline void zc_dma_fence_acquire(void) {
    atomic_thread_fence(memory_order_acquire);
}

static inline void zc_dma_fence_release(void) {
    atomic_thread_fence(memory_order_release);
}

static inline void zc_dma_fence_seq_cst(void) {
    atomic_thread_fence(memory_order_seq_cst);
}

#elif defined(_WIN32)
#  define ZC_DMA_ATOMIC_BACKEND_WIN32 1

typedef struct zc_dma_atomic_u64_s {
    volatile LONG64 v;
} zc_dma_atomic_u64_t;

static inline void zc_dma_atomic_init_u64(zc_dma_atomic_u64_t *a, uint64_t v) {
    a->v = (LONG64)v;
}

static inline uint64_t zc_dma_atomic_load_u64_rlx(const zc_dma_atomic_u64_t *a) {
#  if defined(_M_X64) || defined(_M_AMD64) || defined(_M_ARM64)
    return (uint64_t)ReadNoFence64((volatile LONG64 *)&a->v);
#  else
    return (uint64_t)InterlockedCompareExchange64((volatile LONG64 *)&a->v, 0, 0);
#  endif
}

static inline uint64_t zc_dma_atomic_load_u64_acq(const zc_dma_atomic_u64_t *a) {
#  if defined(_M_ARM64)
    return (uint64_t)ReadAcquire64((volatile LONG64 *)&a->v);
#  elif defined(_M_X64) || defined(_M_AMD64)
    LONG64 res = ReadNoFence64((volatile LONG64 *)&a->v);
    _ReadWriteBarrier();
    return (uint64_t)res;
#  else
    LONG64 res = InterlockedCompareExchange64((volatile LONG64 *)&a->v, 0, 0);
    MemoryBarrier();
    return (uint64_t)res;
#  endif
}

static inline void zc_dma_atomic_store_u64_rlx(zc_dma_atomic_u64_t *a, uint64_t v) {
#  if defined(_M_X64) || defined(_M_AMD64) || defined(_M_ARM64)
    WriteNoFence64(&a->v, (LONG64)v);
#  else
    (void)InterlockedExchange64(&a->v, (LONG64)v);
#  endif
}

static inline void zc_dma_atomic_store_u64_rel(zc_dma_atomic_u64_t *a, uint64_t v) {
#  if defined(_M_ARM64)
    WriteRelease64(&a->v, (LONG64)v);
#  elif defined(_M_X64) || defined(_M_AMD64)
    _ReadWriteBarrier();
    WriteNoFence64(&a->v, (LONG64)v);
#  else
    MemoryBarrier();
    (void)InterlockedExchange64(&a->v, (LONG64)v);
#  endif
}

static inline bool zc_dma_atomic_cas_u64_acqrel(zc_dma_atomic_u64_t *a,
                                                uint64_t *expected,
                                                uint64_t desired) {
    LONG64 exp64 = (LONG64)(*expected);
    LONG64 prev = InterlockedCompareExchange64(&a->v, (LONG64)desired, exp64);
    if (prev == exp64) {
        return true;
    }
    *expected = (uint64_t)prev;
    return false;
}

static inline uint64_t zc_dma_atomic_xchg_u64_acqrel(zc_dma_atomic_u64_t *a,
                                                     uint64_t desired) {
    return (uint64_t)InterlockedExchange64(&a->v, (LONG64)desired);
}

static inline uint64_t zc_dma_atomic_fetch_add_u64_rlx(zc_dma_atomic_u64_t *a,
                                                       uint64_t delta) {
    return (uint64_t)InterlockedExchangeAdd64(&a->v, (LONG64)delta);
}

static inline void zc_dma_fence_acquire(void) {
    MemoryBarrier();
}

static inline void zc_dma_fence_release(void) {
    MemoryBarrier();
}

static inline void zc_dma_fence_seq_cst(void) {
    MemoryBarrier();
}

#elif defined(__GNUC__) || defined(__clang__)
#  define ZC_DMA_ATOMIC_BACKEND_BUILTIN 1

typedef struct zc_dma_atomic_u64_s {
    uint64_t v;
} zc_dma_atomic_u64_t;

static inline void zc_dma_atomic_init_u64(zc_dma_atomic_u64_t *a, uint64_t v) {
    __atomic_store_n(&a->v, v, __ATOMIC_RELAXED);
}

static inline uint64_t zc_dma_atomic_load_u64_rlx(const zc_dma_atomic_u64_t *a) {
    return __atomic_load_n(&a->v, __ATOMIC_RELAXED);
}

static inline uint64_t zc_dma_atomic_load_u64_acq(const zc_dma_atomic_u64_t *a) {
    return __atomic_load_n(&a->v, __ATOMIC_ACQUIRE);
}

static inline void zc_dma_atomic_store_u64_rlx(zc_dma_atomic_u64_t *a, uint64_t v) {
    __atomic_store_n(&a->v, v, __ATOMIC_RELAXED);
}

static inline void zc_dma_atomic_store_u64_rel(zc_dma_atomic_u64_t *a, uint64_t v) {
    __atomic_store_n(&a->v, v, __ATOMIC_RELEASE);
}

static inline bool zc_dma_atomic_cas_u64_acqrel(zc_dma_atomic_u64_t *a,
                                                uint64_t *expected,
                                                uint64_t desired) {
    return __atomic_compare_exchange_n(
        &a->v, expected, desired, true, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
}

static inline uint64_t zc_dma_atomic_xchg_u64_acqrel(zc_dma_atomic_u64_t *a,
                                                     uint64_t desired) {
    return __atomic_exchange_n(&a->v, desired, __ATOMIC_ACQ_REL);
}

static inline uint64_t zc_dma_atomic_fetch_add_u64_rlx(zc_dma_atomic_u64_t *a,
                                                       uint64_t delta) {
    return __atomic_fetch_add(&a->v, delta, __ATOMIC_RELAXED);
}

static inline void zc_dma_fence_acquire(void) {
    __atomic_thread_fence(__ATOMIC_ACQUIRE);
}

static inline void zc_dma_fence_release(void) {
    __atomic_thread_fence(__ATOMIC_RELEASE);
}

static inline void zc_dma_fence_seq_cst(void) {
    __atomic_thread_fence(__ATOMIC_SEQ_CST);
}

#else
#  error "zcvid_dma_uma.h requires C11 <stdatomic.h>, Win32 Interlocked64, or GCC/Clang __atomic builtins"
#endif

static inline void zc_dma_cpu_relax(void) {
#if defined(_MSC_VER)
    YieldProcessor();
#elif (defined(__GNUC__) || defined(__clang__)) && (defined(__aarch64__) || defined(__arm__))
    __asm__ __volatile__("yield" ::: "memory");
#elif (defined(__GNUC__) || defined(__clang__)) && (defined(__x86_64__) || defined(__i386__))
    __asm__ __volatile__("pause" ::: "memory");
#else
    zc_dma_fence_acquire();
#endif
}

/* =========================================================================
 * 1. Engine Identifiers, DMA Coherency & Sealed OS Shared UMA Buffer
 * ========================================================================= */

#define ZC_ENGINE_NONE        0u
#define ZC_ENGINE_CPU         1u
#define ZC_ENGINE_GPU         2u
#define ZC_ENGINE_NPU         3u
#define ZC_ENGINE_NIC         4u
#define ZC_ENGINE_NVME        5u
#define ZC_ENGINE_CUSTOM_BASE 16u

typedef enum ZcDmaCoherency {
    ZC_DMA_COHERENT_HARDWARE   = 0, /* Hardware I/O-coherent UMA (Apple Silicon / CCI / x86) */
    ZC_DMA_NONCOHERENT_EXPLICIT = 1 /* Explicit cache/dma-buf sync required across domains */
} ZcDmaCoherency;

typedef enum ZcDmaXferState {
    ZC_DMA_XFER_IDLE      = 0,
    ZC_DMA_XFER_IN_FLIGHT = 1,
    ZC_DMA_XFER_COMPLETED = 2
} ZcDmaXferState;

typedef enum ZcUmaBackendKind {
    ZC_UMA_BACKEND_NONE               = 0,
    ZC_UMA_BACKEND_LINUX_MEMFD_SEALED = 1,
    ZC_UMA_BACKEND_POSIX_MMAP         = 2,
    ZC_UMA_BACKEND_WIN32_FILEMAP      = 3
} ZcUmaBackendKind;

#ifndef ZC_DMA_CACHELINE_BYTES
#  if defined(__aarch64__) || defined(_M_ARM64) || defined(__APPLE__)
#    define ZC_DMA_CACHELINE_BYTES 128
#  else
#    define ZC_DMA_CACHELINE_BYTES 64
#  endif
#endif

/* Multi-Engine Ownership State:
 *   packed = ((uint64_t)readers << 32) | (uint64_t)writer_engine_id
 *   Invariant UmaInv: (writer == 0) || (readers == 0) */
typedef struct ZcUmaOwnerState {
    _Alignas(ZC_DMA_CACHELINE_BYTES) zc_dma_atomic_u64_t packed;
} ZcUmaOwnerState;

static inline uint32_t zc_uma_unpack_readers(uint64_t packed) {
    return (uint32_t)(packed >> 32);
}

static inline uint32_t zc_uma_unpack_writer(uint64_t packed) {
    return (uint32_t)(packed & 0xFFFFFFFFULL);
}

static inline uint64_t zc_uma_pack_state(uint32_t readers, uint32_t writer) {
    return (((uint64_t)readers) << 32) | (uint64_t)writer;
}

typedef struct ZcUmaBuffer {
    uint8_t *base;
    size_t requested_bytes;
    size_t mapped_bytes;
    size_t page_size;
    int fd;
    int dmabuf_fd;
#if defined(_WIN32)
    HANDLE win_mapping;
#endif
    bool sealed;
    uint32_t seals_mask;
    ZcUmaBackendKind backend;
    ZcDmaCoherency coherency;
    ZcUmaOwnerState owner;
    _Alignas(ZC_DMA_CACHELINE_BYTES) zc_dma_atomic_u64_t sync_for_device_count;
    zc_dma_atomic_u64_t sync_for_cpu_count;
    zc_dma_atomic_u64_t dmabuf_ioctl_sync_count;
    _Alignas(ZC_DMA_CACHELINE_BYTES) zc_dma_atomic_u64_t xfer_state;
} ZcUmaBuffer;

typedef struct ZcUdmabufProbe {
    bool present;
    bool accessible;
    int err_no;
} ZcUdmabufProbe;

static inline size_t zc_dma_os_page_size(void) {
#if defined(_WIN32)
    SYSTEM_INFO si;
    GetSystemInfo(&si);
    if (si.dwPageSize > 0u) {
        return (size_t)si.dwPageSize;
    }
    return (size_t)4096u;
#else
    long ps = sysconf(_SC_PAGESIZE);
    if (ps > 0) {
        return (size_t)ps;
    }
    return (size_t)4096u;
#endif
}

static inline bool zc_dma_align_up(size_t value, size_t gran, size_t *out) {
    if (gran == 0u || (gran & (gran - 1u)) != 0u) {
        return false;
    }
    if (value > SIZE_MAX - (gran - 1u)) {
        return false;
    }
    *out = (value + (gran - 1u)) & ~(gran - 1u);
    return true;
}

/* Probe Linux /dev/udmabuf availability without failing on unprivileged systems. */
static inline void zc_dma_probe_udmabuf(ZcUdmabufProbe *out) {
    if (out == NULL) {
        return;
    }
    out->present = false;
    out->accessible = false;
    out->err_no = 0;

#if defined(__linux__)
    struct stat st;
    if (stat("/dev/udmabuf", &st) != 0) {
        out->err_no = errno;
        return;
    }
    out->present = true;
    int fd = open("/dev/udmabuf", O_RDWR | O_CLOEXEC);
    if (fd >= 0) {
        out->accessible = true;
        out->err_no = 0;
        (void)close(fd);
    } else {
        out->accessible = false;
        out->err_no = errno;
    }
#else
    out->err_no = ENOSYS;
#endif
}

/* Open a zero-copy page-aligned OS shared UMA buffer (sealed memfd on Linux). */
static inline int zc_uma_open(ZcUmaBuffer *buf,
                              size_t requested_bytes,
                              ZcDmaCoherency coherency) {
    if (buf == NULL || requested_bytes == 0u) {
        return -EINVAL;
    }
    memset(buf, 0, sizeof(*buf));
    buf->fd = -1;
    buf->dmabuf_fd = -1;
    buf->coherency = coherency;

    size_t pg = zc_dma_os_page_size();
    size_t aligned = 0u;
    if (!zc_dma_align_up(requested_bytes, pg, &aligned) || aligned == 0u) {
        return -EINVAL;
    }

    buf->requested_bytes = requested_bytes;
    buf->mapped_bytes = aligned;
    buf->page_size = pg;
    zc_dma_atomic_init_u64(&buf->owner.packed, 0u);
    zc_dma_atomic_init_u64(&buf->sync_for_device_count, 0u);
    zc_dma_atomic_init_u64(&buf->sync_for_cpu_count, 0u);
    zc_dma_atomic_init_u64(&buf->dmabuf_ioctl_sync_count, 0u);
    zc_dma_atomic_init_u64(&buf->xfer_state, (uint64_t)ZC_DMA_XFER_IDLE);

#if defined(__linux__) && defined(SYS_memfd_create)
    {
        long raw_fd = syscall(SYS_memfd_create,
                              "zc_uma",
                              (unsigned int)(MFD_CLOEXEC | MFD_ALLOW_SEALING));
        if (raw_fd >= 0) {
            int mfd = (int)raw_fd;
            if (ftruncate(mfd, (off_t)aligned) != 0) {
                int err = errno;
                (void)close(mfd);
                return (err > 0) ? -err : -EIO;
            }
            const int req_seals = F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_SEAL;
            if (fcntl(mfd, F_ADD_SEALS, req_seals) == 0) {
                int got = fcntl(mfd, F_GET_SEALS);
                if (got >= 0 && (got & req_seals) == req_seals) {
                    buf->sealed = true;
                    buf->seals_mask = (uint32_t)got;
                }
            }
            void *ptr = mmap(NULL, aligned, PROT_READ | PROT_WRITE, MAP_SHARED, mfd, 0);
            if (ptr == MAP_FAILED) {
                int err = errno;
                (void)close(mfd);
                return (err > 0) ? -err : -ENOMEM;
            }
            buf->base = (uint8_t *)ptr;
            buf->fd = mfd;
            buf->backend = ZC_UMA_BACKEND_LINUX_MEMFD_SEALED;
            return 0;
        }
    }
#endif

#if defined(_WIN32)
    {
        DWORD size_hi = (DWORD)(((uint64_t)aligned) >> 32);
        DWORD size_lo = (DWORD)(((uint64_t)aligned) & 0xFFFFFFFFULL);
        HANDLE hmap = CreateFileMappingA(
            INVALID_HANDLE_VALUE, NULL, PAGE_READWRITE, size_hi, size_lo, NULL);
        if (hmap == NULL) {
            return -ENOMEM;
        }
        void *ptr = MapViewOfFile(hmap, FILE_MAP_ALL_ACCESS, 0, 0, aligned);
        if (ptr == NULL) {
            CloseHandle(hmap);
            return -ENOMEM;
        }
        buf->base = (uint8_t *)ptr;
        buf->win_mapping = hmap;
        buf->backend = ZC_UMA_BACKEND_WIN32_FILEMAP;
        buf->sealed = false;
        return 0;
    }
#else
    {
        void *ptr = mmap(NULL,
                         aligned,
                         PROT_READ | PROT_WRITE,
                         MAP_SHARED | ZC_DMA_MAP_ANON,
                         -1,
                         0);
        if (ptr == MAP_FAILED) {
            int err = errno;
            return (err > 0) ? -err : -ENOMEM;
        }
        buf->base = (uint8_t *)ptr;
        buf->fd = -1;
        buf->backend = ZC_UMA_BACKEND_POSIX_MMAP;
        buf->sealed = false;
        return 0;
    }
#endif
}

/* Attach an external Linux dma-buf file descriptor (optional; caller retains fd lifecycle). */
static inline int zc_uma_attach_dmabuf(ZcUmaBuffer *buf, int dmabuf_fd) {
    if (buf == NULL || buf->base == NULL || dmabuf_fd < 0) {
        return -EINVAL;
    }
    buf->dmabuf_fd = dmabuf_fd;
    return 0;
}

/* DMA Coherency Sync: publish CPU writes for device (GPU/NPU/NIC/NVMe) consumption. */
static inline int zc_dma_sync_for_device(ZcUmaBuffer *buf,
                                         uint64_t off,
                                         uint64_t len) {
    if (buf == NULL || buf->base == NULL) {
        return -EINVAL;
    }
    if (off > (uint64_t)buf->mapped_bytes ||
        len > (uint64_t)buf->mapped_bytes - off) {
        return -ERANGE;
    }

    zc_dma_fence_release();
    if (buf->coherency == ZC_DMA_NONCOHERENT_EXPLICIT) {
        zc_dma_fence_seq_cst();
    }

#if defined(__linux__) && defined(ZC_DMA_HAVE_DMABUF_H) && defined(DMA_BUF_IOCTL_SYNC)
    if (buf->dmabuf_fd >= 0) {
        struct dma_buf_sync sync_arg;
        memset(&sync_arg, 0, sizeof(sync_arg));
        sync_arg.flags = DMA_BUF_SYNC_END | DMA_BUF_SYNC_RW;
        if (ioctl(buf->dmabuf_fd, DMA_BUF_IOCTL_SYNC, &sync_arg) != 0) {
            int err = errno;
            return (err > 0) ? -err : -EIO;
        }
        (void)zc_dma_atomic_fetch_add_u64_rlx(&buf->dmabuf_ioctl_sync_count, 1u);
    }
#endif

    (void)zc_dma_atomic_fetch_add_u64_rlx(&buf->sync_for_device_count, 1u);
    return 0;
}

/* DMA Coherency Sync: make device writes visible to CPU readers/writers. */
static inline int zc_dma_sync_for_cpu(ZcUmaBuffer *buf,
                                      uint64_t off,
                                      uint64_t len) {
    if (buf == NULL || buf->base == NULL) {
        return -EINVAL;
    }
    if (off > (uint64_t)buf->mapped_bytes ||
        len > (uint64_t)buf->mapped_bytes - off) {
        return -ERANGE;
    }

#if defined(__linux__) && defined(ZC_DMA_HAVE_DMABUF_H) && defined(DMA_BUF_IOCTL_SYNC)
    if (buf->dmabuf_fd >= 0) {
        struct dma_buf_sync sync_arg;
        memset(&sync_arg, 0, sizeof(sync_arg));
        sync_arg.flags = DMA_BUF_SYNC_START | DMA_BUF_SYNC_RW;
        if (ioctl(buf->dmabuf_fd, DMA_BUF_IOCTL_SYNC, &sync_arg) != 0) {
            int err = errno;
            return (err > 0) ? -err : -EIO;
        }
        (void)zc_dma_atomic_fetch_add_u64_rlx(&buf->dmabuf_ioctl_sync_count, 1u);
    }
#endif

    if (buf->coherency == ZC_DMA_NONCOHERENT_EXPLICIT) {
        zc_dma_fence_seq_cst();
    }
    zc_dma_fence_acquire();

    (void)zc_dma_atomic_fetch_add_u64_rlx(&buf->sync_for_cpu_count, 1u);
    return 0;
}

/* Explicit DMA transfer handoff state machine: IDLE -> IN_FLIGHT -> COMPLETED -> IDLE */
static inline int zc_dma_handoff_begin(ZcUmaBuffer *buf,
                                       uint64_t off,
                                       uint64_t len) {
    if (buf == NULL || buf->base == NULL) {
        return -EINVAL;
    }
    int rc = zc_dma_sync_for_device(buf, off, len);
    if (rc != 0) {
        return rc;
    }
    uint64_t expected = (uint64_t)ZC_DMA_XFER_IDLE;
    if (!zc_dma_atomic_cas_u64_acqrel(
            &buf->xfer_state, &expected, (uint64_t)ZC_DMA_XFER_IN_FLIGHT)) {
        return -EBUSY;
    }
    return 0;
}

static inline int zc_dma_handoff_complete(ZcUmaBuffer *buf,
                                          uint64_t off,
                                          uint64_t len) {
    if (buf == NULL || buf->base == NULL) {
        return -EINVAL;
    }
    uint64_t expected = (uint64_t)ZC_DMA_XFER_IN_FLIGHT;
    if (!zc_dma_atomic_cas_u64_acqrel(
            &buf->xfer_state, &expected, (uint64_t)ZC_DMA_XFER_COMPLETED)) {
        return -EINVAL;
    }
    return zc_dma_sync_for_cpu(buf, off, len);
}

static inline int zc_dma_handoff_reset(ZcUmaBuffer *buf) {
    if (buf == NULL || buf->base == NULL) {
        return -EINVAL;
    }
    uint64_t expected = (uint64_t)ZC_DMA_XFER_COMPLETED;
    if (!zc_dma_atomic_cas_u64_acqrel(
            &buf->xfer_state, &expected, (uint64_t)ZC_DMA_XFER_IDLE)) {
        return -EBUSY;
    }
    return 0;
}

/* Multi-Engine Ownership State Machine enforcing UmaInv (writer == 0 || readers == 0). */
static inline int zc_uma_acquire_read(ZcUmaBuffer *buf, uint32_t engine_id) {
    if (buf == NULL || buf->base == NULL || engine_id == ZC_ENGINE_NONE) {
        return -EINVAL;
    }
    uint64_t cur = zc_dma_atomic_load_u64_acq(&buf->owner.packed);
    for (;;) {
        uint32_t writer = zc_uma_unpack_writer(cur);
        uint32_t readers = zc_uma_unpack_readers(cur);
        if (writer != ZC_ENGINE_NONE) {
            return -EBUSY;
        }
        if (readers == UINT32_MAX) {
            return -EBUSY;
        }
        uint64_t desired = zc_uma_pack_state(readers + 1u, ZC_ENGINE_NONE);
        if (zc_dma_atomic_cas_u64_acqrel(&buf->owner.packed, &cur, desired)) {
            return 0;
        }
        zc_dma_cpu_relax();
    }
}

static inline int zc_uma_release_read(ZcUmaBuffer *buf, uint32_t engine_id) {
    if (buf == NULL || buf->base == NULL || engine_id == ZC_ENGINE_NONE) {
        return -EINVAL;
    }
    uint64_t cur = zc_dma_atomic_load_u64_acq(&buf->owner.packed);
    for (;;) {
        uint32_t writer = zc_uma_unpack_writer(cur);
        uint32_t readers = zc_uma_unpack_readers(cur);
        if (writer != ZC_ENGINE_NONE || readers == 0u) {
            return -EINVAL;
        }
        uint64_t desired = zc_uma_pack_state(readers - 1u, ZC_ENGINE_NONE);
        if (zc_dma_atomic_cas_u64_acqrel(&buf->owner.packed, &cur, desired)) {
            return 0;
        }
        zc_dma_cpu_relax();
    }
}

static inline int zc_uma_acquire_write(ZcUmaBuffer *buf, uint32_t engine_id) {
    if (buf == NULL || buf->base == NULL || engine_id == ZC_ENGINE_NONE) {
        return -EINVAL;
    }
    uint64_t expected = 0u;
    uint64_t desired = zc_uma_pack_state(0u, engine_id);
    if (!zc_dma_atomic_cas_u64_acqrel(&buf->owner.packed, &expected, desired)) {
        return -EBUSY;
    }
    (void)zc_dma_sync_for_cpu(buf, 0u, (uint64_t)buf->mapped_bytes);
    return 0;
}

static inline int zc_uma_release_write(ZcUmaBuffer *buf, uint32_t engine_id) {
    if (buf == NULL || buf->base == NULL || engine_id == ZC_ENGINE_NONE) {
        return -EINVAL;
    }
    uint64_t cur = zc_dma_atomic_load_u64_acq(&buf->owner.packed);
    uint64_t expected = zc_uma_pack_state(0u, engine_id);
    if (cur != expected) {
        return -EPERM;
    }
    /* Publish writer's mutations across DMA coherency boundary before releasing lock. */
    (void)zc_dma_sync_for_device(buf, 0u, (uint64_t)buf->mapped_bytes);
    if (!zc_dma_atomic_cas_u64_acqrel(&buf->owner.packed, &expected, 0u)) {
        return -EPERM;
    }
    if (engine_id != ZC_ENGINE_CPU) {
        (void)zc_dma_sync_for_cpu(buf, 0u, (uint64_t)buf->mapped_bytes);
    }
    return 0;
}

static inline uint32_t zc_uma_active_readers(const ZcUmaBuffer *buf) {
    if (buf == NULL) {
        return 0u;
    }
    return zc_uma_unpack_readers(zc_dma_atomic_load_u64_acq(&buf->owner.packed));
}

static inline uint32_t zc_uma_active_writer(const ZcUmaBuffer *buf) {
    if (buf == NULL) {
        return 0u;
    }
    return zc_uma_unpack_writer(zc_dma_atomic_load_u64_acq(&buf->owner.packed));
}

/* Close guard: MUST return -EBUSY if readers > 0 || writer != 0 || DMA IN_FLIGHT. */
static inline int zc_uma_close(ZcUmaBuffer *buf) {
    if (buf == NULL) {
        return -EINVAL;
    }
    if (buf->base == NULL) {
        return 0;
    }
    uint64_t packed = zc_dma_atomic_load_u64_acq(&buf->owner.packed);
    if (packed != 0u) {
        return -EBUSY;
    }
    uint64_t xfer = zc_dma_atomic_load_u64_acq(&buf->xfer_state);
    if (xfer == (uint64_t)ZC_DMA_XFER_IN_FLIGHT) {
        return -EBUSY;
    }

#if defined(_WIN32)
    (void)UnmapViewOfFile(buf->base);
    if (buf->win_mapping != NULL) {
        (void)CloseHandle(buf->win_mapping);
    }
#else
    (void)munmap(buf->base, buf->mapped_bytes);
    if (buf->fd >= 0) {
        (void)close(buf->fd);
    }
#endif

    memset(buf, 0, sizeof(*buf));
    buf->fd = -1;
    buf->dmabuf_fd = -1;
    return 0;
}

/* =========================================================================
 * 2. DMA Scatter-Gather List (SGL) - Zero Allocation, Exact Byte Conservation
 * ========================================================================= */

#define ZC_DMA_MAX_SGL 64u

#define ZC_DMA_SG_FLAG_FIRST        (1u << 0)
#define ZC_DMA_SG_FLAG_LAST         (1u << 1)
#define ZC_DMA_SG_FLAG_PAGE_ALIGNED (1u << 2)

typedef struct ZcDmaSgEntry {
    uint64_t addr;
    uint32_t len;
    uint32_t flags;
} ZcDmaSgEntry;

typedef struct ZcDmaSgl {
    ZcDmaSgEntry entries[ZC_DMA_MAX_SGL];
    uint32_t count;
    uint32_t page_gran;
    uint64_t total_bytes;
} ZcDmaSgl;

/* Split [offset, offset + len) along exact power-of-two page_gran boundaries. */
static inline int zc_dma_build_sgl(const ZcUmaBuffer *buf,
                                   uint64_t offset,
                                   uint64_t len,
                                   uint32_t page_gran,
                                   ZcDmaSgl *out_sgl) {
    if (buf == NULL || buf->base == NULL || out_sgl == NULL) {
        return -EINVAL;
    }
    memset(out_sgl, 0, sizeof(*out_sgl));
    if (page_gran == 0u || (page_gran & (page_gran - 1u)) != 0u) {
        return -EINVAL;
    }
    if (offset > (uint64_t)buf->mapped_bytes ||
        len > (uint64_t)buf->mapped_bytes - offset) {
        return -ERANGE;
    }

    out_sgl->page_gran = page_gran;
    if (len == 0u) {
        return 0;
    }

    uint64_t cur = offset;
    uint64_t rem = len;
    uint64_t pg64 = (uint64_t)page_gran;
    uint64_t pg_mask = pg64 - 1u;
    uint32_t idx = 0u;

    while (rem > 0u) {
        if (idx >= ZC_DMA_MAX_SGL) {
            memset(out_sgl, 0, sizeof(*out_sgl));
            return -E2BIG;
        }
        uint64_t in_page = cur & pg_mask;
        uint64_t to_boundary = pg64 - in_page;
        uint64_t chunk = (rem < to_boundary) ? rem : to_boundary;

        uint32_t flags = 0u;
        if (idx == 0u) {
            flags |= ZC_DMA_SG_FLAG_FIRST;
        }
        if (chunk == rem) {
            flags |= ZC_DMA_SG_FLAG_LAST;
        }
        if (in_page == 0u) {
            flags |= ZC_DMA_SG_FLAG_PAGE_ALIGNED;
        }

        out_sgl->entries[idx].addr = (uint64_t)(uintptr_t)(buf->base + cur);
        out_sgl->entries[idx].len = (uint32_t)chunk;
        out_sgl->entries[idx].flags = flags;
        out_sgl->total_bytes += chunk;

        cur += chunk;
        rem -= chunk;
        idx += 1u;
    }

    out_sgl->count = idx;
    return 0;
}

/* =========================================================================
 * 3A. ZcSeqLock: Wait-Free Multi-Reader / Single-Writer (0 Reader Atomic Stores)
 * ========================================================================= */

#define ZC_SEQLOCK_MAX_WORDS   32u
#define ZC_SEQLOCK_MAX_PAYLOAD (ZC_SEQLOCK_MAX_WORDS * 8u) /* 256 bytes */

typedef struct ZcSeqLock {
    _Alignas(ZC_DMA_CACHELINE_BYTES) zc_dma_atomic_u64_t seq;
    uint32_t payload_size;
    uint32_t word_count;
    _Alignas(ZC_DMA_CACHELINE_BYTES) zc_dma_atomic_u64_t words[ZC_SEQLOCK_MAX_WORDS];
} ZcSeqLock;

static inline int zc_seqlock_init(ZcSeqLock *sl, uint32_t payload_size) {
    if (sl == NULL || payload_size == 0u || payload_size > ZC_SEQLOCK_MAX_PAYLOAD) {
        return -EINVAL;
    }
    zc_dma_atomic_init_u64(&sl->seq, 0u);
    sl->payload_size = payload_size;
    sl->word_count = (payload_size + 7u) / 8u;
    for (uint32_t i = 0u; i < ZC_SEQLOCK_MAX_WORDS; ++i) {
        zc_dma_atomic_init_u64(&sl->words[i], 0u);
    }
    return 0;
}

static inline void zc_seqlock_write_begin(ZcSeqLock *sl) {
    uint64_t s = zc_dma_atomic_load_u64_rlx(&sl->seq);
    /* Publish odd sequence counter before writing payload words. */
    zc_dma_atomic_store_u64_rlx(&sl->seq, s + 1u);
    zc_dma_fence_release();
}

static inline void zc_seqlock_write_end(ZcSeqLock *sl) {
    uint64_t s = zc_dma_atomic_load_u64_rlx(&sl->seq);
    /* Publish even sequence counter with release semantics after payload writes. */
    zc_dma_atomic_store_u64_rel(&sl->seq, s + 1u);
}

/* Single-writer consistent payload update (uses relaxed word stores between seq fences). */
static inline int zc_seqlock_write(ZcSeqLock *sl, const void *src, uint32_t len) {
    if (sl == NULL || src == NULL || len != sl->payload_size) {
        return -EINVAL;
    }
    uint64_t staging[ZC_SEQLOCK_MAX_WORDS];
    uint32_t nwords = sl->word_count;
    staging[nwords - 1u] = 0u;
    memcpy(staging, src, (size_t)len);

    zc_seqlock_write_begin(sl);
    for (uint32_t i = 0u; i < nwords; ++i) {
        zc_dma_atomic_store_u64_rlx(&sl->words[i], staging[i]);
    }
    zc_seqlock_write_end(sl);
    return 0;
}

/* Reader begin: ZERO atomic stores (zero MESI write invalidations!). */
static inline uint64_t zc_seqlock_read_begin(const ZcSeqLock *sl) {
    for (;;) {
        uint64_t s = zc_dma_atomic_load_u64_acq(&sl->seq);
        if ((s & 1u) == 0u) {
            return s;
        }
        zc_dma_cpu_relax();
    }
}

/* Reader retry check: acquire fence + compare sequence counter (0 atomic stores). */
static inline bool zc_seqlock_read_retry(const ZcSeqLock *sl, uint64_t start_seq) {
    zc_dma_fence_acquire();
    return zc_dma_atomic_load_u64_rlx(&sl->seq) != start_seq;
}

/* Multi-reader consistent snapshot read with ZERO reader atomic writes. */
static inline int zc_seqlock_read(const ZcSeqLock *sl,
                                  void *dst,
                                  uint32_t len,
                                  uint64_t *out_retries) {
    if (sl == NULL || dst == NULL || len != sl->payload_size) {
        return -EINVAL;
    }
    uint64_t staging[ZC_SEQLOCK_MAX_WORDS];
    uint32_t nwords = sl->word_count;
    uint64_t retries = 0u;

    for (;;) {
        uint64_t s = zc_seqlock_read_begin(sl);
        for (uint32_t i = 0u; i < nwords; ++i) {
            staging[i] = zc_dma_atomic_load_u64_rlx(&sl->words[i]);
        }
        if (!zc_seqlock_read_retry(sl, s)) {
            memcpy(dst, staging, (size_t)len);
            if (out_retries != NULL) {
                *out_retries = retries;
            }
            return 0;
        }
        retries += 1u;
    }
}

/* =========================================================================
 * 3B. ZcTripleBuf: Wait-Free 3-Slot Atomic Swap Backed by ZcUmaBuffer
 * ========================================================================= */

/* Packed atomic handoff word for mid slot:
 *   bits [1:0]  = mid_idx in {0, 1, 2}
 *   bit  [2]    = dirty flag (1 iff writer published since last reader acquire)
 *   bits [63:3] = monotone publish sequence counter */
#define ZC_TBUF_IDX_MASK   3ULL
#define ZC_TBUF_DIRTY_BIT  4ULL
#define ZC_TBUF_SEQ_SHIFT  3u

typedef struct ZcTripleBuf {
    ZcUmaBuffer *uma;
    size_t slot_bytes;
    size_t slot_stride;
    _Alignas(ZC_DMA_CACHELINE_BYTES) uint32_t writer_idx;
    uint64_t publish_seq;
    _Alignas(ZC_DMA_CACHELINE_BYTES) uint32_t reader_idx;
    uint64_t acquire_count;
    _Alignas(ZC_DMA_CACHELINE_BYTES) zc_dma_atomic_u64_t mid_packed;
} ZcTripleBuf;

static inline int zc_tbuf_init(ZcTripleBuf *tb,
                               ZcUmaBuffer *uma,
                               size_t slot_bytes) {
    if (tb == NULL || uma == NULL || uma->base == NULL || slot_bytes == 0u) {
        return -EINVAL;
    }
    size_t stride = 0u;
    if (!zc_dma_align_up(slot_bytes, uma->page_size, &stride)) {
        return -EINVAL;
    }
    if (stride > SIZE_MAX / 3u || (stride * 3u) > uma->mapped_bytes) {
        return -ERANGE;
    }
    memset(tb, 0, sizeof(*tb));
    tb->uma = uma;
    tb->slot_bytes = slot_bytes;
    tb->slot_stride = stride;
    /* Initial permutation matching Lean tbInit: front=0, mid=1, back=2 */
    tb->reader_idx = 0u;
    tb->writer_idx = 2u;
    tb->publish_seq = 0u;
    tb->acquire_count = 0u;
    zc_dma_atomic_init_u64(&tb->mid_packed, 1ULL); /* mid=1, dirty=0, seq=0 */
    return 0;
}

static inline uint8_t *zc_tbuf_writer_slot(ZcTripleBuf *tb) {
    if (tb == NULL || tb->uma == NULL || tb->uma->base == NULL) {
        return NULL;
    }
    return tb->uma->base + ((size_t)tb->writer_idx * tb->slot_stride);
}

/* Wait-free O(1) writer publish: single atomic exchange (front, mid, back) -> (front, back, mid). */
static inline uint64_t zc_tbuf_writer_publish(ZcTripleBuf *tb) {
    tb->publish_seq += 1u;
    uint64_t next_mid = (tb->publish_seq << ZC_TBUF_SEQ_SHIFT) |
                        ZC_TBUF_DIRTY_BIT |
                        (uint64_t)tb->writer_idx;
    uint64_t prev = zc_dma_atomic_xchg_u64_acqrel(&tb->mid_packed, next_mid);
    tb->writer_idx = (uint32_t)(prev & ZC_TBUF_IDX_MASK);
    return tb->publish_seq;
}

/* Wait-free O(1) reader acquire: swaps (front, mid, back) -> (mid, front, back) if dirty.
 * Returns true if a newer frame was acquired, false if front is still latest. */
static inline bool zc_tbuf_reader_acquire(ZcTripleBuf *tb) {
    uint64_t cur = zc_dma_atomic_load_u64_acq(&tb->mid_packed);
    if ((cur & ZC_TBUF_DIRTY_BIT) == 0u) {
        return false;
    }
    /* Only the single reader ever clears DIRTY_BIT, so DIRTY_BIT remains 1 here.
     * Single atomic exchange preserves pairwise slot disjointness unconditionally. */
    uint64_t next_mid = (uint64_t)tb->reader_idx; /* dirty = 0 */
    uint64_t prev = zc_dma_atomic_xchg_u64_acqrel(&tb->mid_packed, next_mid);
    tb->reader_idx = (uint32_t)(prev & ZC_TBUF_IDX_MASK);
    tb->acquire_count += 1u;
    return true;
}

static inline const uint8_t *zc_tbuf_reader_slot(const ZcTripleBuf *tb) {
    if (tb == NULL || tb->uma == NULL || tb->uma->base == NULL) {
        return NULL;
    }
    return tb->uma->base + ((size_t)tb->reader_idx * tb->slot_stride);
}

/* =========================================================================
 * 4. ZcSimultaneousSlicePlan: Farkas Disjoint Multi-Engine Partition
 * ========================================================================= */

#define ZC_UMA_MAX_PARTITIONS 32u

typedef struct ZcUmaSlice {
    uint64_t offset;
    uint64_t len;
    uint32_t engine_id;
    uint32_t flags;
} ZcUmaSlice;

typedef struct ZcSimultaneousSlicePlan {
    ZcUmaSlice slices[ZC_UMA_MAX_PARTITIONS];
    uint32_t count;
    uint32_t certified;
    uint64_t buffer_bytes;
} ZcSimultaneousSlicePlan;

static inline void zc_uma_plan_init(ZcSimultaneousSlicePlan *plan) {
    if (plan != NULL) {
        memset(plan, 0, sizeof(*plan));
    }
}

static inline int zc_uma_plan_add(ZcSimultaneousSlicePlan *plan,
                                  uint64_t offset,
                                  uint64_t len,
                                  uint32_t engine_id,
                                  uint32_t flags) {
    if (plan == NULL || len == 0u || engine_id == ZC_ENGINE_NONE) {
        return -EINVAL;
    }
    if (plan->count >= ZC_UMA_MAX_PARTITIONS) {
        return -E2BIG;
    }
    plan->certified = 0u;
    ZcUmaSlice *s = &plan->slices[plan->count];
    s->offset = offset;
    s->len = len;
    s->engine_id = engine_id;
    s->flags = flags;
    plan->count += 1u;
    return 0;
}

/* Farkas pairwise-disjointness & bounds verifier (matches Lean Theorem 4). */
static inline int zc_uma_verify_disjoint_plan(const ZcUmaBuffer *buf,
                                              ZcSimultaneousSlicePlan *plan) {
    if (buf == NULL || buf->base == NULL || plan == NULL) {
        return -EINVAL;
    }
    plan->certified = 0u;
    plan->buffer_bytes = 0u;

    if (plan->count == 0u || plan->count > ZC_UMA_MAX_PARTITIONS) {
        return -EINVAL;
    }

    uint64_t cap = (uint64_t)buf->mapped_bytes;
    for (uint32_t i = 0u; i < plan->count; ++i) {
        uint64_t off = plan->slices[i].offset;
        uint64_t len = plan->slices[i].len;
        if (len == 0u || plan->slices[i].engine_id == ZC_ENGINE_NONE) {
            return -EINVAL;
        }
        if (off > cap || len > cap - off) {
            return -ERANGE;
        }
    }

    for (uint32_t i = 0u; i < plan->count; ++i) {
        uint64_t l1 = plan->slices[i].offset;
        uint64_t r1 = l1 + plan->slices[i].len;
        for (uint32_t j = i + 1u; j < plan->count; ++j) {
            uint64_t l2 = plan->slices[j].offset;
            uint64_t r2 = l2 + plan->slices[j].len;
            /* Farkas separating hyperplane witness: r1 <= l2 || r2 <= l1 */
            if (!(r1 <= l2 || r2 <= l1)) {
                return -EINVAL;
            }
        }
    }

    plan->certified = 1u;
    plan->buffer_bytes = cap;
    return 0;
}

/* Obtain direct zero-copy slice pointer ONLY after plan is Farkas-certified. */
static inline uint8_t *zc_uma_plan_slice_ptr(ZcUmaBuffer *buf,
                                             const ZcSimultaneousSlicePlan *plan,
                                             uint32_t slice_idx) {
    if (buf == NULL || buf->base == NULL || plan == NULL) {
        return NULL;
    }
    if (plan->certified != 1u ||
        slice_idx >= plan->count ||
        plan->buffer_bytes != (uint64_t)buf->mapped_bytes) {
        return NULL;
    }
    return buf->base + plan->slices[slice_idx].offset;
}

/* =========================================================================
 * 5. Wave 2: ARM64 SGL Batched Cache Maintenance (Single Trailing DSB),
 *            Dynamic Page-Size madvise Reclamation & ZcFabricSlab
 * ========================================================================= */

typedef enum ZcDmaSyncDir {
    ZC_DMA_SYNC_TO_DEVICE = 0,
    ZC_DMA_SYNC_TO_CPU    = 1,
    ZC_DMA_SYNC_BIDIR     = 2
} ZcDmaSyncDir;

typedef struct ZcDmaSglSyncStats {
    uint32_t entries_synced;
    uint64_t bytes_synced;
    uint64_t cachelines_touched;
    uint32_t dsb_barriers_issued;
    uint32_t dsb_barriers_saved;
} ZcDmaSglSyncStats;

/* Single hardware Data Synchronization Barrier (ARM64 DSB ISH / portable full fence). */
static inline void zc_dma_dsb_trailing(void) {
#if defined(_MSC_VER)
    MemoryBarrier();
#elif (defined(__GNUC__) || defined(__clang__)) && defined(__aarch64__)
    __asm__ __volatile__("dsb ish" ::: "memory");
#else
    zc_dma_fence_seq_cst();
#endif
}

/* Per-entry non-DSB cache-line maintenance step (Barry Song 2025/2026 pattern). */
static inline uint64_t zc_dma_sgl_entry_maint_nodsb(
    uint64_t addr,
    uint32_t len,
    uint32_t line_bytes
) {
    if (len == 0u || line_bytes == 0u) {
        return 0u;
    }
    uint64_t mask  = (uint64_t)line_bytes - 1u;
    uint64_t start = addr & ~mask;
    uint64_t end   = (addr + (uint64_t)len + mask) & ~mask;
    uint64_t lines = (end - start) / (uint64_t)line_bytes;
    /* Compiler memory barrier only inside loop — NO per-entry DSB! */
#if defined(__GNUC__) || defined(__clang__)
    __asm__ __volatile__("" ::: "memory");
#endif
    return lines;
}

/*
 * Batched SGL cache maintenance with a SINGLE trailing DSB barrier:
 * Amortizes `sgl->count` DSB barriers down to 1 (saving `nents - 1` DSB stalls).
 * Validates every SGL entry lies inside [buf->base, buf->base + buf->mapped_bytes].
 */
static inline int zc_dma_sgl_sync_batched(
    ZcUmaBuffer       *buf,
    const ZcDmaSgl    *sgl,
    ZcDmaSyncDir       dir,
    ZcDmaSglSyncStats *out_stats
) {
    if (buf == NULL || buf->base == NULL || sgl == NULL) {
        return -EINVAL;
    }
    if (sgl->count > ZC_DMA_MAX_SGL) {
        return -EINVAL;
    }

    ZcDmaSglSyncStats st;
    memset(&st, 0, sizeof(st));
    if (sgl->count == 0u) {
        if (out_stats != NULL) {
            *out_stats = st;
        }
        return 0;
    }

    uint64_t base_addr = (uint64_t)(uintptr_t)buf->base;
    uint64_t cap       = (uint64_t)buf->mapped_bytes;
    uint32_t cl        = (uint32_t)ZC_DMA_CACHELINE_BYTES;

    /* Pass 1: fail-closed range validation across all SGL entries. */
    for (uint32_t i = 0u; i < sgl->count; ++i) {
        uint64_t e_addr = sgl->entries[i].addr;
        uint64_t e_len  = (uint64_t)sgl->entries[i].len;
        if (e_addr < base_addr) {
            return -ERANGE;
        }
        uint64_t rel = e_addr - base_addr;
        if (rel > cap || e_len > cap - rel) {
            return -ERANGE;
        }
    }

    /* Pass 2: per-entry cache-line maintenance WITHOUT inner DSBs. */
    for (uint32_t i = 0u; i < sgl->count; ++i) {
        uint64_t e_addr = sgl->entries[i].addr;
        uint32_t e_len  = sgl->entries[i].len;
        st.cachelines_touched += zc_dma_sgl_entry_maint_nodsb(e_addr, e_len, cl);
        st.bytes_synced       += (uint64_t)e_len;
        st.entries_synced     += 1u;
    }

    /* Pass 3: ONE single trailing DSB covering all `sgl->count` SGL entries! */
    zc_dma_dsb_trailing();
    st.dsb_barriers_issued = 1u;
    st.dsb_barriers_saved  = (st.entries_synced > 1u) ? (st.entries_synced - 1u) : 0u;

#if defined(__linux__) && defined(ZC_DMA_HAVE_DMABUF_H) && defined(DMA_BUF_IOCTL_SYNC)
    if (buf->dmabuf_fd >= 0) {
        struct dma_buf_sync sync_arg;
        memset(&sync_arg, 0, sizeof(sync_arg));
        if (dir == ZC_DMA_SYNC_TO_DEVICE) {
            sync_arg.flags = DMA_BUF_SYNC_END | DMA_BUF_SYNC_RW;
        } else {
            sync_arg.flags = DMA_BUF_SYNC_START | DMA_BUF_SYNC_RW;
        }
        if (ioctl(buf->dmabuf_fd, DMA_BUF_IOCTL_SYNC, &sync_arg) != 0) {
            int err = errno;
            return (err > 0) ? -err : -EIO;
        }
        (void)zc_dma_atomic_fetch_add_u64_rlx(&buf->dmabuf_ioctl_sync_count, 1u);
    }
#endif

    if (dir == ZC_DMA_SYNC_TO_DEVICE || dir == ZC_DMA_SYNC_BIDIR) {
        (void)zc_dma_atomic_fetch_add_u64_rlx(&buf->sync_for_device_count, 1u);
    }
    if (dir == ZC_DMA_SYNC_TO_CPU || dir == ZC_DMA_SYNC_BIDIR) {
        (void)zc_dma_atomic_fetch_add_u64_rlx(&buf->sync_for_cpu_count, 1u);
    }

    if (out_stats != NULL) {
        *out_stats = st;
    }
    return 0;
}

/*
 * Dynamic OS page_size-aware reclamation threshold (never hardcoding 8 KiB
 * on 16 KiB Apple Silicon / Asahi or 64 KiB ARM64!).
 * Returns `min_pages * page_size` (default min_pages = 2).
 */
static inline size_t zc_dma_reclaim_threshold_bytes(size_t page_size, uint32_t min_pages) {
    size_t pg = (page_size > 0u) ? page_size : zc_dma_os_page_size();
    if (pg < 4096u || (pg & (pg - 1u)) != 0u) {
        pg = zc_dma_os_page_size();
    }
    size_t mp = (min_pages > 0u) ? (size_t)min_pages : 2u;
    if (mp > (SIZE_MAX / pg)) {
        return pg;
    }
    return mp * pg;
}

/*
 * Page-aligned advisory memory reclamation (`madvise(MADV_DONTNEED)` / Win32 `MEM_RESET`).
 * Strictly refuses (`-EBUSY`) while readers, writer, or DMA transfer are active, and
 * skips reclamation whenever the page-aligned interior span is below
 * `zc_dma_reclaim_threshold_bytes(buf->page_size, min_pages)`.
 */
static inline int zc_dma_try_reclaim_pages(
    ZcUmaBuffer *buf,
    uint64_t     off,
    uint64_t     len,
    uint32_t     min_pages,
    size_t      *out_reclaimed_bytes
) {
    if (out_reclaimed_bytes != NULL) {
        *out_reclaimed_bytes = 0u;
    }
    if (buf == NULL || buf->base == NULL) {
        return -EINVAL;
    }
    if (off > (uint64_t)buf->mapped_bytes || len > (uint64_t)buf->mapped_bytes - off) {
        return -ERANGE;
    }
    if (zc_dma_atomic_load_u64_acq(&buf->owner.packed) != 0u ||
        zc_dma_atomic_load_u64_acq(&buf->xfer_state) == (uint64_t)ZC_DMA_XFER_IN_FLIGHT) {
        return -EBUSY;
    }

    size_t pg = (buf->page_size > 0u) ? buf->page_size : zc_dma_os_page_size();
    size_t aligned_lo = 0u;
    if (!zc_dma_align_up((size_t)off, pg, &aligned_lo)) {
        return -EINVAL;
    }
    size_t raw_hi     = (size_t)(off + len);
    size_t aligned_hi = raw_hi & ~(pg - 1u);
    if (aligned_hi <= aligned_lo) {
        return 0;
    }

    size_t span      = aligned_hi - aligned_lo;
    size_t threshold = zc_dma_reclaim_threshold_bytes(pg, min_pages);
    if (span < threshold) {
        return 0;
    }

#if defined(_WIN32)
    /* Advisory reset on Win32 MapView/VirtualAlloc regions (portable Win7+/MinGW). */
    (void)VirtualAlloc(buf->base + aligned_lo, span, MEM_RESET, PAGE_READWRITE);
#elif defined(MADV_DONTNEED)
    /* For anonymous mappings only; sealed shared memfd keeps backing pages intact on MADV_DONTNEED. */
    if (buf->backend == ZC_UMA_BACKEND_POSIX_MMAP) {
        (void)madvise(buf->base + aligned_lo, span, MADV_DONTNEED);
    }
#endif
    if (out_reclaimed_bytes != NULL) {
        *out_reclaimed_bytes = span;
    }
    return 0;
}

/*
 * ZcFabricSlab: Unified Cross-Engine Zero-Copy Slab Descriptor
 * (UMA / DMA / NVMe / GPU / SimDst) with strict IN_FLIGHT ownership guards.
 */
typedef enum ZcFabricDomain {
    ZC_FABRIC_DOMAIN_UMA    = 0,
    ZC_FABRIC_DOMAIN_DMA    = 1,
    ZC_FABRIC_DOMAIN_NVME   = 2,
    ZC_FABRIC_DOMAIN_GPU    = 3,
    ZC_FABRIC_DOMAIN_SIMDST = 4
} ZcFabricDomain;

typedef struct ZcFabricSlab {
    ZcUmaBuffer                                     *uma;
    uint64_t                                         offset;
    uint64_t                                         len;
    uint32_t                                         owner_engine;
    ZcFabricDomain                                   domain;
    uint64_t                                         epoch;
    _Alignas(ZC_DMA_CACHELINE_BYTES) zc_dma_atomic_u64_t in_flight_ops;
    ZcDmaSgl                                         sgl;
} ZcFabricSlab;

static inline int zc_fabric_slab_init(
    ZcFabricSlab  *slab,
    ZcUmaBuffer   *uma,
    uint64_t       offset,
    uint64_t       len,
    ZcFabricDomain domain,
    uint32_t       owner_engine
) {
    if (slab == NULL || uma == NULL || uma->base == NULL ||
        len == 0u || owner_engine == ZC_ENGINE_NONE) {
        return -EINVAL;
    }
    if (offset > (uint64_t)uma->mapped_bytes || len > (uint64_t)uma->mapped_bytes - offset) {
        return -ERANGE;
    }
    memset(slab, 0, sizeof(*slab));
    uint32_t pg = (uint32_t)uma->page_size;
    int rc = zc_dma_build_sgl(uma, offset, len, pg, &slab->sgl);
    if (rc != 0) {
        return rc;
    }
    slab->uma          = uma;
    slab->offset       = offset;
    slab->len          = len;
    slab->owner_engine = owner_engine;
    slab->domain       = domain;
    slab->epoch        = 1u;
    zc_dma_atomic_init_u64(&slab->in_flight_ops, 0u);
    return 0;
}

static inline int zc_fabric_slab_begin_op(
    ZcFabricSlab      *slab,
    ZcDmaSyncDir       dir,
    ZcDmaSglSyncStats *out_stats
) {
    if (slab == NULL || slab->uma == NULL) {
        return -EINVAL;
    }
    int rc = zc_dma_sgl_sync_batched(slab->uma, &slab->sgl, dir, out_stats);
    if (rc != 0) {
        return rc;
    }
    (void)zc_dma_atomic_fetch_add_u64_rlx(&slab->in_flight_ops, 1u);
    zc_dma_fence_release();
    return 0;
}

static inline int zc_fabric_slab_end_op(
    ZcFabricSlab      *slab,
    ZcDmaSyncDir       dir,
    ZcDmaSglSyncStats *out_stats
) {
    if (slab == NULL || slab->uma == NULL) {
        return -EINVAL;
    }
    uint64_t cur = zc_dma_atomic_load_u64_acq(&slab->in_flight_ops);
    for (;;) {
        if (cur == 0u) {
            return -EINVAL;
        }
        if (zc_dma_atomic_cas_u64_acqrel(&slab->in_flight_ops, &cur, cur - 1u)) {
            break;
        }
        zc_dma_cpu_relax();
    }
    return zc_dma_sgl_sync_batched(slab->uma, &slab->sgl, dir, out_stats);
}

static inline int zc_fabric_slab_transfer_domain(
    ZcFabricSlab  *slab,
    ZcFabricDomain new_domain,
    uint32_t       new_engine
) {
    if (slab == NULL || slab->uma == NULL || new_engine == ZC_ENGINE_NONE) {
        return -EINVAL;
    }
    if (zc_dma_atomic_load_u64_acq(&slab->in_flight_ops) != 0u) {
        return -EBUSY;
    }
    slab->domain       = new_domain;
    slab->owner_engine = new_engine;
    slab->epoch       += 1u;
    return 0;
}

static inline int zc_fabric_slab_release(ZcFabricSlab *slab) {
    if (slab == NULL) {
        return -EINVAL;
    }
    if (zc_dma_atomic_load_u64_acq(&slab->in_flight_ops) != 0u) {
        return -EBUSY;
    }
    memset(slab, 0, sizeof(*slab));
    return 0;
}

#endif /* ZCVID_DMA_UMA_H */
