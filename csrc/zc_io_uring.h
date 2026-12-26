/*
 * zc_io_uring.h - Real Linux io_uring Direct-Syscall Zero-Malloc UDP Batching
 *
 * Strictly ISO C11 header-only implementation:
 *   - ZERO external liburing dependency: uses <linux/io_uring.h> + raw
 *     syscall(SYS_io_uring_setup) + syscall(SYS_io_uring_enter) + mmap/munmap
 *     directly, with compile-time & runtime fallback to sendmmsg/recvmmsg or
 *     portable POSIX/Winsock2 sendto/recvfrom.
 *   - ZERO heap allocation (no dynamic allocator calls anywhere): all packet
 *     buffers, struct iovec, struct msghdr, struct sockaddr_storage, and slot
 *     metadata live inside fixed-size _Alignas(64) ZcIoUring.
 *   - Exact C11 <stdatomic.h> acquire/release memory ordering on kernel-shared
 *     SQ/CQ ring head/tail/flags (safe on weakly-ordered architectures such as
 *     aarch64 as well as x86_64) + strict-aliasing-safe memcpy SQE/CQE access.
 *   - Mirrors `lean4/ZcStructuredIoRing.lean` 1-to-1:
 *       * Linear slot state machine: IDLE -> STAGED -> IN_FLIGHT -> COMPLETED
 *       * Invariant: u->in_flight == count(u->states[i] == ZC_URING_IN_FLIGHT)
 *       * Userspace write/reclaim guard: only IDLE or COMPLETED slots writable
 *       * Structured close guard: refuses close (`ZC_URING_ERR_IN_FLIGHT`) if
 *         `in_flight != 0` (`reachable_closed_implies_safe`).
 *
 * NOTE on Linux: include this header before system headers (or define
 * _GNU_SOURCE before the first #include) so glibc exposes syscall(),
 * sendmmsg/recvmmsg, and MAP_POPULATE.
 */

#ifndef ZCVID_IO_URING_H
#define ZCVID_IO_URING_H

#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#elif defined(__APPLE__) && !defined(_DARWIN_C_SOURCE)
#define _DARWIN_C_SOURCE
#endif

#include <stdalign.h>
#if !defined(_MSC_VER) && !defined(__STDC_NO_ATOMICS__)
#include <stdatomic.h>
#endif
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <winsock2.h>
#include <ws2tcpip.h>
#ifndef ZC_URING_WIN32_MSGHDR_DEFINED
#define ZC_URING_WIN32_MSGHDR_DEFINED 1
struct iovec {
    void  *iov_base;
    size_t iov_len;
};
struct msghdr {
    void         *msg_name;
    socklen_t     msg_namelen;
    struct iovec *msg_iov;
    size_t        msg_iovlen;
    void         *msg_control;
    size_t        msg_controllen;
    int           msg_flags;
};
#endif
#else
#include <errno.h>
#include <netinet/in.h>
#include <sys/socket.h>
#include <sys/types.h>
#include <sys/uio.h>
#include <unistd.h>
#endif

/* Compile-time detection of Linux <linux/io_uring.h> + raw syscall numbers. */
#if defined(__linux__) && !defined(ZC_URING_FORCE_FALLBACK) && defined(__has_include)
#if __has_include(<linux/io_uring.h>)
#include <linux/io_uring.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#define ZC_URING_HAVE_KERNEL_HEADER 1
#else
#define ZC_URING_HAVE_KERNEL_HEADER 0
#endif
#else
#define ZC_URING_HAVE_KERNEL_HEADER 0
#endif

#if ZC_URING_HAVE_KERNEL_HEADER && \
    defined(SYS_io_uring_setup) && defined(SYS_io_uring_enter) && \
    (!defined(__GLIBC__) || defined(__USE_MISC))
#define ZC_URING_COMPILE_NATIVE 1
#else
#define ZC_URING_COMPILE_NATIVE 0
#endif

#if ZC_URING_COMPILE_NATIVE && defined(SYS_io_uring_register)
#define ZC_URING_HAVE_REGISTER 1
#else
#define ZC_URING_HAVE_REGISTER 0
#endif

#if ZC_URING_HAVE_REGISTER && defined(IOSQE_FIXED_FILE)
#define ZC_URING_HAVE_FIXED_FILES 1
#else
#define ZC_URING_HAVE_FIXED_FILES 0
#endif

/* Fallback vectorized sendmmsg/recvmmsg availability on Linux. */
#if defined(__linux__) && !defined(ZC_URING_FORCE_POSIX_FALLBACK) && \
    (!defined(__GLIBC__) || defined(__USE_GNU))
#define ZC_URING_HAVE_MMSG 1
#else
#define ZC_URING_HAVE_MMSG 0
#endif

#define ZC_URING_ALIGNAS(n)          _Alignas(n)
#define ZC_URING_ALIGNOF(t)          _Alignof(t)
#define ZC_URING_STATIC_ASSERT(c, m) _Static_assert(c, m)

/* =========================================================================
 * 1. Capacity Constants, Slot States & Status Codes
 * ========================================================================= */

#define ZC_URING_MAX_BATCH     64u
#define ZC_URING_MAX_PKT_BYTES 1500u
#define ZC_URING_MAX_REG_FILES 16u

/* User-data operation tags (high 32 bits of sqe->user_data). */
#define ZC_URING_TAG_TX        1u
#define ZC_URING_TAG_RX        2u

/* Bounded spin count before waking/waiting on an active SQPOLL ring. */
#define ZC_URING_SQPOLL_SPIN_LIMIT 200000u

/* Wave 2 setup flags for zc_uring_init_ex() (with graceful kernel fallback). */
#define ZC_URING_FLAG_SQPOLL         (1u << 0)
#define ZC_URING_FLAG_DEFER_TASKRUN  (1u << 1)

/* Portable IORING_OP_SEND_ZC & 2-CQE notification flags (Linux 6.0+ ABI). */
#if ZC_URING_COMPILE_NATIVE && defined(IORING_OP_SEND_ZC)
#define ZC_URING_OP_SEND_ZC          IORING_OP_SEND_ZC
#else
#define ZC_URING_OP_SEND_ZC          47u
#endif

#if ZC_URING_COMPILE_NATIVE && defined(IORING_CQE_F_MORE)
#define ZC_URING_CQE_F_MORE          IORING_CQE_F_MORE
#else
#define ZC_URING_CQE_F_MORE          (1u << 1)
#endif

#if ZC_URING_COMPILE_NATIVE && defined(IORING_CQE_F_NOTIF)
#define ZC_URING_CQE_F_NOTIF         IORING_CQE_F_NOTIF
#else
#define ZC_URING_CQE_F_NOTIF         (1u << 3)
#endif

#if ZC_URING_COMPILE_NATIVE && defined(IORING_SETUP_DEFER_TASKRUN) && defined(IORING_SETUP_SINGLE_ISSUER)
#define ZC_URING_HAVE_DEFER_TASKRUN  1
#else
#define ZC_URING_HAVE_DEFER_TASKRUN  0
#endif

typedef enum ZcUringSlotState {
    ZC_URING_IDLE      = 0,
    ZC_URING_STAGED    = 1,
    ZC_URING_IN_FLIGHT = 2,
    ZC_URING_COMPLETED = 3
} ZcUringSlotState;

typedef enum ZcUringStatus {
    ZC_URING_OK                 =  0,
    ZC_URING_ERR_INVALID_ARG    = -1,
    ZC_URING_ERR_CLOSED         = -2,
    ZC_URING_ERR_OOB_SLOT       = -3,
    ZC_URING_ERR_PKT_TOO_LARGE  = -4,
    ZC_URING_ERR_SLOT_IN_FLIGHT = -5,
    ZC_URING_ERR_SLOT_STAGED    = -6,
    ZC_URING_ERR_IN_FLIGHT      = -7,
    ZC_URING_ERR_SYSCALL        = -8,
    ZC_URING_ERR_MMAP           = -9
} ZcUringStatus;

/* =========================================================================
 * 2. Fixed-Capacity Zero-Malloc io_uring Structure
 * ========================================================================= */

typedef struct ZcIoUring {
    /* Embedded fixed-capacity zero-malloc TX/RX slot pool (64-byte aligned) */
    ZC_URING_ALIGNAS(64) uint8_t pkts[ZC_URING_MAX_BATCH][ZC_URING_MAX_PKT_BYTES];
    struct iovec                 iovs[ZC_URING_MAX_BATCH];
    struct msghdr                msgs[ZC_URING_MAX_BATCH];
    struct sockaddr_storage      addrs[ZC_URING_MAX_BATCH];
    socklen_t                    addr_lens[ZC_URING_MAX_BATCH];
    uint32_t                     pkt_lens[ZC_URING_MAX_BATCH];
    ZcUringSlotState             states[ZC_URING_MAX_BATCH];

    /* Linear state-machine counters & lifecycle flags (ZcvidStructuredIoRing) */
    uint32_t                     in_flight;
    bool                         open;
    bool                         using_io_uring;
    bool                         sqpoll_active;
    bool                         defer_taskrun_active;
    bool                         single_mmap;
    int                          last_setup_errno;

    /* Exact bitmasks tracking real kernel-submitted async TX slots (bits 0..63) */
    uint64_t                     async_tx_inflight_mask;
    uint64_t                     async_tx_early_ok_mask;
    uint64_t                     async_tx_early_err_mask;

    /* Exact cumulative telemetry counters */
    uint64_t                     tx_syscalls;
    uint64_t                     tx_packets;
    uint64_t                     rx_syscalls;
    uint64_t                     rx_packets;

    /* Raw Linux io_uring kernel ring descriptors & offsets */
    int                          ring_fd;
    void                        *sq_ring;
    void                        *cq_ring;
    void                        *sqes;
    size_t                       sq_ring_sz;
    size_t                       cq_ring_sz;
    size_t                       sqes_sz;
    uint32_t                     sq_entries;
    uint32_t                     cq_entries;
    uint32_t                     sq_mask;
    uint32_t                     cq_mask;
    uint32_t                     features;

    uint32_t                     sq_off_head;
    uint32_t                     sq_off_tail;
    uint32_t                     sq_off_flags;
    uint32_t                     sq_off_dropped;
    uint32_t                     sq_off_array;
    uint32_t                     cq_off_head;
    uint32_t                     cq_off_tail;
    uint32_t                     cq_off_overflow;
    uint32_t                     cq_off_cqes;

    /* Control-plane fixed buffer & fixed file registration state (0 malloc) */
    bool                         buffers_registered;
    int                          buffers_reg_errno;
    bool                         files_registered;
    int                          files_reg_errno;
    uint32_t                     reg_files_count;
    int                          reg_files[ZC_URING_MAX_REG_FILES];

#if ZC_URING_HAVE_MMSG
    /* Zero-malloc fallback vectorized headers for sendmmsg/recvmmsg */
    struct mmsghdr               fb_msgs[ZC_URING_MAX_BATCH];
#endif
} ZcIoUring;

ZC_URING_STATIC_ASSERT(ZC_URING_ALIGNOF(ZcIoUring) >= 64u,
                       "ZcIoUring must maintain at least 64-byte alignment");
ZC_URING_STATIC_ASSERT(ZC_URING_MAX_BATCH == 64u,
                       "ZC_URING_MAX_BATCH must be 64");
ZC_URING_STATIC_ASSERT(ZC_URING_MAX_PKT_BYTES == 1500u,
                       "ZC_URING_MAX_PKT_BYTES must be 1500");
#if !defined(_MSC_VER) && !defined(__STDC_NO_ATOMICS__)
ZC_URING_STATIC_ASSERT(sizeof(_Atomic uint32_t) == sizeof(uint32_t),
                       "_Atomic uint32_t must match 4-byte kernel ABI size");
ZC_URING_STATIC_ASSERT(ZC_URING_ALIGNOF(_Atomic uint32_t) == ZC_URING_ALIGNOF(uint32_t),
                       "_Atomic uint32_t must match uint32_t alignment");
#endif
#if ZC_URING_COMPILE_NATIVE
ZC_URING_STATIC_ASSERT(sizeof(struct io_uring_sqe) == 64u,
                       "struct io_uring_sqe must be 64 bytes");
ZC_URING_STATIC_ASSERT(sizeof(struct io_uring_cqe) == 16u,
                       "struct io_uring_cqe must be 16 bytes");
#endif

/* =========================================================================
 * 3. Pure Power-of-Two Ring Wraparound & State-Machine Helpers
 * ========================================================================= */

/** Exact unsigned 32-bit wraparound occupancy (tail - head) mod 2^32. */
static inline uint32_t zc_uring_ring_used(uint32_t head, uint32_t tail) {
    return (uint32_t)(tail - head);
}

/** Exact unsigned 32-bit wraparound free capacity for power-of-two ring. */
static inline uint32_t zc_uring_ring_free(uint32_t head, uint32_t tail, uint32_t entries) {
    uint32_t used = zc_uring_ring_used(head, tail);
    return (used <= entries) ? (entries - used) : 0u;
}

/** Exact power-of-two ring slot index (seq & mask), safe across UINT32_MAX wrap. */
static inline uint32_t zc_uring_ring_index(uint32_t seq, uint32_t mask) {
    return seq & mask;
}

/** Pack (op_tag, slot) into 64-bit io_uring user_data. */
static inline uint64_t zc_uring_make_user_data(uint32_t tag, uint32_t slot) {
    return (((uint64_t)tag) << 32u) | (uint64_t)slot;
}

/** Extract slot index from 64-bit io_uring user_data. */
static inline uint32_t zc_uring_user_data_slot(uint64_t ud) {
    return (uint32_t)(ud & UINT64_C(0xFFFFFFFF));
}

/** Extract operation tag from 64-bit io_uring user_data. */
static inline uint32_t zc_uring_user_data_tag(uint64_t ud) {
    return (uint32_t)(ud >> 32u);
}

/** Exact scan counting ZC_URING_IN_FLIGHT slots (mirrors Lean countInFlight). */
static inline uint32_t zc_uring_count_in_flight(const ZcIoUring *u) {
    uint32_t count = 0u;
    if (u == NULL) {
        return 0u;
    }
    for (uint32_t i = 0u; i < ZC_URING_MAX_BATCH; ++i) {
        if (u->states[i] == ZC_URING_IN_FLIGHT) {
            count++;
        }
    }
    return count;
}

/** Exact scan counting ZC_URING_STAGED slots (mirrors Lean countStaged). */
static inline uint32_t zc_uring_count_staged(const ZcIoUring *u) {
    uint32_t count = 0u;
    if (u == NULL) {
        return 0u;
    }
    for (uint32_t i = 0u; i < ZC_URING_MAX_BATCH; ++i) {
        if (u->states[i] == ZC_URING_STAGED) {
            count++;
        }
    }
    return count;
}

/** Userspace write/reclaim guard matching Lean `UserspaceWritable`. */
static inline bool zc_uring_slot_userspace_writable(ZcUringSlotState st) {
    return (st == ZC_URING_IDLE) || (st == ZC_URING_COMPLETED);
}

/** Pure ISO C11 popcount for 64-bit slot masks. */
static inline uint32_t zc_uring_popcount_u64(uint64_t x) {
    uint32_t c = 0u;
    while (x != 0u) {
        x &= (x - UINT64_C(1));
        c++;
    }
    return c;
}

/* =========================================================================
 * 4. Raw Linux io_uring Syscall & Atomic Ring Accessors
 * ========================================================================= */

#if ZC_URING_COMPILE_NATIVE

static inline int zc_uring_sys_setup(uint32_t entries, struct io_uring_params *p) {
    return (int)syscall(SYS_io_uring_setup, (unsigned int)entries, (void *)p);
}

static inline int zc_uring_sys_enter(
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

#if ZC_URING_HAVE_REGISTER
static inline int zc_uring_sys_register(
    int          ring_fd,
    unsigned int opcode,
    const void  *arg,
    unsigned int nr_args
) {
    return (int)syscall(
        SYS_io_uring_register,
        (unsigned int)ring_fd,
        opcode,
        (const void *)arg,
        nr_args
    );
}
#endif

static inline _Atomic uint32_t *zc_uring_atomic_u32_at(void *base, uint32_t byte_off) {
    return (_Atomic uint32_t *)(void *)((uint8_t *)base + byte_off);
}

static inline uint32_t zc_uring_read_u32_at(const void *base, uint32_t byte_off) {
    uint32_t v = 0u;
    memcpy(&v, (const uint8_t *)base + byte_off, sizeof(v));
    return v;
}

static inline void zc_uring_write_sq_array(ZcIoUring *u, uint32_t ring_idx, uint32_t sqe_idx) {
    uint8_t *arr_base = (uint8_t *)u->sq_ring + u->sq_off_array;
    memcpy(arr_base + (size_t)ring_idx * sizeof(uint32_t), &sqe_idx, sizeof(sqe_idx));
}

static inline void zc_uring_write_sqe(
    ZcIoUring                 *u,
    uint32_t                   sqe_idx,
    const struct io_uring_sqe *sqe
) {
    uint8_t *sqe_base = (uint8_t *)u->sqes;
    memcpy(sqe_base + (size_t)sqe_idx * sizeof(struct io_uring_sqe), sqe, sizeof(*sqe));
}

static inline void zc_uring_read_cqe(
    const ZcIoUring     *u,
    uint32_t             ring_idx,
    struct io_uring_cqe *out_cqe
) {
    const uint8_t *cqe_base = (const uint8_t *)u->cq_ring + u->cq_off_cqes;
    memcpy(out_cqe, cqe_base + (size_t)ring_idx * sizeof(struct io_uring_cqe), sizeof(*out_cqe));
}

static inline bool zc_uring_offset_valid_u32(uint32_t off, size_t ring_sz) {
    return ((off & 3u) == 0u) && ((size_t)off + sizeof(uint32_t) <= ring_sz);
}

static inline void zc_uring_unmap_kernel_resources(ZcIoUring *u) {
#if ZC_URING_HAVE_REGISTER
    if (u->ring_fd >= 0) {
        if (u->files_registered) {
            (void)zc_uring_sys_register(u->ring_fd, IORING_UNREGISTER_FILES, NULL, 0u);
        }
        if (u->buffers_registered) {
            (void)zc_uring_sys_register(u->ring_fd, IORING_UNREGISTER_BUFFERS, NULL, 0u);
        }
    }
#endif
    if (u->sqes != NULL && u->sqes != MAP_FAILED && u->sqes_sz > 0u) {
        (void)munmap(u->sqes, u->sqes_sz);
    }
    if (u->cq_ring != NULL && u->cq_ring != MAP_FAILED &&
        u->cq_ring != u->sq_ring && u->cq_ring_sz > 0u) {
        (void)munmap(u->cq_ring, u->cq_ring_sz);
    }
    if (u->sq_ring != NULL && u->sq_ring != MAP_FAILED && u->sq_ring_sz > 0u) {
        (void)munmap(u->sq_ring, u->sq_ring_sz);
    }
    if (u->ring_fd >= 0) {
        (void)close(u->ring_fd);
    }
    u->ring_fd            = -1;
    u->sq_ring            = NULL;
    u->cq_ring            = NULL;
    u->sqes               = NULL;
    u->sq_ring_sz         = 0u;
    u->cq_ring_sz         = 0u;
    u->sqes_sz            = 0u;
    u->sq_entries         = 0u;
    u->cq_entries         = 0u;
    u->sq_mask            = 0u;
    u->cq_mask            = 0u;
    u->features           = 0u;
    u->using_io_uring       = false;
    u->sqpoll_active        = false;
    u->defer_taskrun_active = false;
    u->single_mmap          = false;
    u->buffers_registered = false;
    u->buffers_reg_errno  = 0;
    u->files_registered   = false;
    u->files_reg_errno    = 0;
    u->reg_files_count    = 0u;
    for (uint32_t i = 0u; i < ZC_URING_MAX_REG_FILES; ++i) {
        u->reg_files[i] = -1;
    }
}

#endif /* ZC_URING_COMPILE_NATIVE */

/* =========================================================================
 * 5. Lifecycle & Linear State-Machine API
 * ========================================================================= */

/**
 * Initialize a zero-malloc ZcIoUring.
 *   - Attempts raw SYS_io_uring_setup + mmap on Linux.
 *   - If `try_sqpoll` is true, tries IORING_SETUP_SQPOLL first and transparently
 *     falls back to standard io_uring on EPERM/EACCES/EINVAL (or missing
 *     IORING_FEAT_SQPOLL_NONFIXED).
 *   - If io_uring is disabled/unavailable (ENOSYS/EPERM/EACCES, non-Linux, or
 *     ZC_URING_FORCE_FALLBACK), transparently initializes in fallback mode
 *     (`u->using_io_uring == false`, `u->open == true`).
 */
static inline ZcUringStatus zc_uring_init(ZcIoUring *u, uint32_t entries, bool try_sqpoll) {
    if (u == NULL || entries == 0u) {
        return ZC_URING_ERR_INVALID_ARG;
    }

    for (uint32_t i = 0u; i < ZC_URING_MAX_BATCH; ++i) {
        u->addr_lens[i] = 0;
        u->pkt_lens[i]  = 0u;
        u->states[i]    = ZC_URING_IDLE;
    }
    u->in_flight               = 0u;
    u->open                    = false;
    u->using_io_uring          = false;
    u->sqpoll_active           = false;
    u->defer_taskrun_active    = false;
    u->single_mmap             = false;
    u->last_setup_errno        = 0;
    u->async_tx_inflight_mask  = 0u;
    u->async_tx_early_ok_mask  = 0u;
    u->async_tx_early_err_mask = 0u;
    u->tx_syscalls      = 0u;
    u->tx_packets       = 0u;
    u->rx_syscalls      = 0u;
    u->rx_packets       = 0u;
    u->ring_fd          = -1;
    u->sq_ring          = NULL;
    u->cq_ring          = NULL;
    u->sqes             = NULL;
    u->sq_ring_sz       = 0u;
    u->cq_ring_sz       = 0u;
    u->sqes_sz          = 0u;
    u->sq_entries       = 0u;
    u->cq_entries       = 0u;
    u->sq_mask          = 0u;
    u->cq_mask          = 0u;
    u->features         = 0u;
    u->sq_off_head      = 0u;
    u->sq_off_tail      = 0u;
    u->sq_off_flags     = 0u;
    u->sq_off_dropped   = 0u;
    u->sq_off_array     = 0u;
    u->cq_off_head      = 0u;
    u->cq_off_tail      = 0u;
    u->cq_off_overflow    = 0u;
    u->cq_off_cqes        = 0u;
    u->buffers_registered = false;
    u->buffers_reg_errno  = 0;
    u->files_registered   = false;
    u->files_reg_errno    = 0;
    u->reg_files_count    = 0u;
    for (uint32_t i = 0u; i < ZC_URING_MAX_REG_FILES; ++i) {
        u->reg_files[i] = -1;
    }

#if ZC_URING_COMPILE_NATIVE
    struct io_uring_params p;
    int fd = -1;
    bool sqpoll_enabled = false;

    if (try_sqpoll) {
        memset(&p, 0, sizeof(p));
        p.flags          = IORING_SETUP_SQPOLL;
        p.sq_thread_idle = 1000u; /* 1000 ms kernel poll thread idle window */
        fd = zc_uring_sys_setup(entries, &p);
        if (fd >= 0) {
#ifdef IORING_FEAT_SQPOLL_NONFIXED
            if ((p.features & IORING_FEAT_SQPOLL_NONFIXED) != 0u) {
                sqpoll_enabled = true;
            } else {
                (void)close(fd);
                fd = -1;
            }
#else
            (void)close(fd);
            fd = -1;
#endif
        } else {
            int err = errno;
            u->last_setup_errno = err;
            /* Transparently retry standard io_uring when SQPOLL is denied/unsupported. */
            if (err != EPERM && err != EACCES && err != EINVAL && err != ENOSYS) {
                /* Still retry without SQPOLL before giving up. */
            }
        }
    }

    if (fd < 0) {
        memset(&p, 0, sizeof(p));
        fd = zc_uring_sys_setup(entries, &p);
        if (fd < 0) {
            int err = errno;
            u->last_setup_errno = err;
            if (err == ENOSYS || err == EPERM || err == EACCES || err == ENOMEM) {
                /* Graceful runtime fallback to sendmmsg/recvmmsg / POSIX (e.g. seccomp or RLIMIT_MEMLOCK). */
                u->open           = true;
                u->using_io_uring = false;
                return ZC_URING_OK;
            }
            return ZC_URING_ERR_SYSCALL;
        }
        u->last_setup_errno = 0;
    }

    if (p.sq_entries == 0u || p.cq_entries == 0u ||
        p.sq_entries > (UINT32_MAX / (uint32_t)sizeof(struct io_uring_sqe)) ||
        p.cq_entries > (UINT32_MAX / (uint32_t)sizeof(struct io_uring_cqe))) {
        (void)close(fd);
        return ZC_URING_ERR_MMAP;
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

    int map_flags = MAP_SHARED;
#ifdef MAP_POPULATE
    map_flags |= MAP_POPULATE;
#endif

    void *sq_ptr = mmap(NULL, sring_sz, PROT_READ | PROT_WRITE, map_flags, fd,
                        (off_t)IORING_OFF_SQ_RING);
    if (sq_ptr == MAP_FAILED) {
        u->last_setup_errno = errno;
        (void)close(fd);
        return ZC_URING_ERR_MMAP;
    }

    void *cq_ptr = sq_ptr;
    if (!single_mmap) {
        cq_ptr = mmap(NULL, cring_sz, PROT_READ | PROT_WRITE, map_flags, fd,
                      (off_t)IORING_OFF_CQ_RING);
        if (cq_ptr == MAP_FAILED) {
            u->last_setup_errno = errno;
            (void)munmap(sq_ptr, sring_sz);
            (void)close(fd);
            return ZC_URING_ERR_MMAP;
        }
    }

    void *sqes_ptr = mmap(NULL, sqes_sz, PROT_READ | PROT_WRITE, map_flags, fd,
                          (off_t)IORING_OFF_SQES);
    if (sqes_ptr == MAP_FAILED) {
        u->last_setup_errno = errno;
        if (!single_mmap) {
            (void)munmap(cq_ptr, cring_sz);
        }
        (void)munmap(sq_ptr, sring_sz);
        (void)close(fd);
        return ZC_URING_ERR_MMAP;
    }

    u->ring_fd     = fd;
    u->sq_ring     = sq_ptr;
    u->cq_ring     = cq_ptr;
    u->sqes        = sqes_ptr;
    u->sq_ring_sz  = sring_sz;
    u->cq_ring_sz  = cring_sz;
    u->sqes_sz     = sqes_sz;
    u->single_mmap = single_mmap;
    u->features    = p.features;

    /* Validate alignment & bounds of kernel-reported ring offsets before use. */
    if (!zc_uring_offset_valid_u32(p.sq_off.head, sring_sz) ||
        !zc_uring_offset_valid_u32(p.sq_off.tail, sring_sz) ||
        !zc_uring_offset_valid_u32(p.sq_off.ring_mask, sring_sz) ||
        !zc_uring_offset_valid_u32(p.sq_off.ring_entries, sring_sz) ||
        !zc_uring_offset_valid_u32(p.sq_off.flags, sring_sz) ||
        !zc_uring_offset_valid_u32(p.sq_off.dropped, sring_sz) ||
        ((p.sq_off.array & 3u) != 0u) ||
        !zc_uring_offset_valid_u32(p.cq_off.head, cring_sz) ||
        !zc_uring_offset_valid_u32(p.cq_off.tail, cring_sz) ||
        !zc_uring_offset_valid_u32(p.cq_off.ring_mask, cring_sz) ||
        !zc_uring_offset_valid_u32(p.cq_off.ring_entries, cring_sz) ||
        !zc_uring_offset_valid_u32(p.cq_off.overflow, cring_sz) ||
        ((p.cq_off.cqes & 7u) != 0u)) {
        zc_uring_unmap_kernel_resources(u);
        return ZC_URING_ERR_MMAP;
    }

    uint32_t sq_entries = zc_uring_read_u32_at(sq_ptr, p.sq_off.ring_entries);
    uint32_t cq_entries = zc_uring_read_u32_at(cq_ptr, p.cq_off.ring_entries);
    uint32_t sq_mask    = zc_uring_read_u32_at(sq_ptr, p.sq_off.ring_mask);
    uint32_t cq_mask    = zc_uring_read_u32_at(cq_ptr, p.cq_off.ring_mask);

    if (sq_entries == 0u || cq_entries == 0u ||
        sq_entries != p.sq_entries || cq_entries != p.cq_entries ||
        (sq_entries & (sq_entries - 1u)) != 0u ||
        (cq_entries & (cq_entries - 1u)) != 0u ||
        sq_mask != (sq_entries - 1u) ||
        cq_mask != (cq_entries - 1u) ||
        (size_t)p.sq_off.array + (size_t)sq_entries * sizeof(uint32_t) > sring_sz ||
        (size_t)p.cq_off.cqes + (size_t)cq_entries * sizeof(struct io_uring_cqe) > cring_sz) {
        zc_uring_unmap_kernel_resources(u);
        return ZC_URING_ERR_MMAP;
    }

    u->sq_entries      = sq_entries;
    u->cq_entries      = cq_entries;
    u->sq_mask         = sq_mask;
    u->cq_mask         = cq_mask;
    u->sq_off_head     = p.sq_off.head;
    u->sq_off_tail     = p.sq_off.tail;
    u->sq_off_flags    = p.sq_off.flags;
    u->sq_off_dropped  = p.sq_off.dropped;
    u->sq_off_array    = p.sq_off.array;
    u->cq_off_head     = p.cq_off.head;
    u->cq_off_tail     = p.cq_off.tail;
    u->cq_off_overflow = p.cq_off.overflow;
    u->cq_off_cqes     = p.cq_off.cqes;
    u->using_io_uring  = true;
    u->sqpoll_active   = sqpoll_enabled;
    u->open            = true;

    /* Control Plane best-effort fixed-buffer registration (IORING_REGISTER_BUFFERS).
     * Register `u->pkts` as ONE contiguous iovec (96 KiB = ~6-7 16 KiB pages instead
     * of 64 per-slot iovecs) to avoid exhausting RLIMIT_MEMLOCK on 16 KiB ARM64 pages.
     * Transparently falls back to unregistered buffers if ENOMEM / RLIMIT_MEMLOCK
     * or kernel policy denies buffer pinning. */
#if ZC_URING_HAVE_REGISTER
    {
        struct iovec reg_iov;
        reg_iov.iov_base = (void *)u->pkts;
        reg_iov.iov_len  = sizeof(u->pkts);
        int rrc;
        do {
            rrc = zc_uring_sys_register(u->ring_fd, IORING_REGISTER_BUFFERS,
                                        &reg_iov, 1u);
        } while (rrc < 0 && errno == EINTR);
        if (rrc == 0) {
            u->buffers_registered = true;
            u->buffers_reg_errno  = 0;
        } else {
            u->buffers_registered = false;
            u->buffers_reg_errno  = errno;
        }
    }
#endif
    return ZC_URING_OK;
#else
    (void)try_sqpoll;
    u->open           = true;
    u->using_io_uring = false;
    u->sqpoll_active  = false;
    return ZC_URING_OK;
#endif
}

/**
 * Control Plane: explicitly register `u->pkts[0..63]` with `IORING_REGISTER_BUFFERS`.
 * Transparently falls back (`u->buffers_registered == false`, returns `ZC_URING_OK`)
 * if running in fallback mode or if kernel/RLIMIT_MEMLOCK rejects registration.
 */
static inline ZcUringStatus zc_uring_register_buffers(ZcIoUring *u) {
    if (u == NULL) {
        return ZC_URING_ERR_INVALID_ARG;
    }
    if (!u->open) {
        return ZC_URING_ERR_CLOSED;
    }
    if (u->in_flight != 0u || u->async_tx_inflight_mask != 0u) {
        return ZC_URING_ERR_IN_FLIGHT;
    }
    if (u->buffers_registered) {
        return ZC_URING_OK;
    }
#if ZC_URING_HAVE_REGISTER
    if (!u->using_io_uring || u->ring_fd < 0) {
        return ZC_URING_OK;
    }
    struct iovec reg_iov;
    reg_iov.iov_base = (void *)u->pkts;
    reg_iov.iov_len  = sizeof(u->pkts);
    int rrc;
    do {
        rrc = zc_uring_sys_register(u->ring_fd, IORING_REGISTER_BUFFERS,
                                    &reg_iov, 1u);
    } while (rrc < 0 && errno == EINTR);
    if (rrc == 0) {
        u->buffers_registered = true;
        u->buffers_reg_errno  = 0;
    } else {
        u->buffers_registered = false;
        u->buffers_reg_errno  = errno;
    }
#endif
    return ZC_URING_OK;
}

/** Control Plane: unregister fixed buffers if currently registered (refuses if in_flight != 0). */
static inline ZcUringStatus zc_uring_unregister_buffers(ZcIoUring *u) {
    if (u == NULL) {
        return ZC_URING_ERR_INVALID_ARG;
    }
    if (!u->open) {
        return ZC_URING_ERR_CLOSED;
    }
    if (u->in_flight != 0u || u->async_tx_inflight_mask != 0u) {
        return ZC_URING_ERR_IN_FLIGHT;
    }
#if ZC_URING_HAVE_REGISTER
    if (u->using_io_uring && u->ring_fd >= 0 && u->buffers_registered) {
        int rrc;
        do {
            rrc = zc_uring_sys_register(u->ring_fd, IORING_UNREGISTER_BUFFERS, NULL, 0u);
        } while (rrc < 0 && errno == EINTR);
        u->buffers_registered = false;
        u->buffers_reg_errno  = (rrc == 0) ? 0 : errno;
    }
#endif
    return ZC_URING_OK;
}

/**
 * Control Plane: register up to `ZC_URING_MAX_REG_FILES` socket fds via
 * `IORING_REGISTER_FILES` so hot-path TX/RX SQEs automatically use `IOSQE_FIXED_FILE`
 * (zero per-packet kernel fd-table refcount overhead). Transparently falls back to
 * unregistered fds (`u->files_registered == false`, returns `ZC_URING_OK`) if the
 * kernel, RLIMIT_MEMLOCK, or fallback mode rejects registration.
 */
static inline ZcUringStatus zc_uring_register_files(
    ZcIoUring *u,
    const int *fds,
    uint32_t   count
) {
    if (u == NULL || fds == NULL || count == 0u || count > ZC_URING_MAX_REG_FILES) {
        return ZC_URING_ERR_INVALID_ARG;
    }
    if (!u->open) {
        return ZC_URING_ERR_CLOSED;
    }
    if (u->in_flight != 0u || u->async_tx_inflight_mask != 0u) {
        return ZC_URING_ERR_IN_FLIGHT;
    }
    for (uint32_t i = 0u; i < count; ++i) {
        if (fds[i] < 0) {
            return ZC_URING_ERR_INVALID_ARG;
        }
    }
#if ZC_URING_HAVE_FIXED_FILES
    if (!u->using_io_uring || u->ring_fd < 0) {
        return ZC_URING_OK;
    }
    if (u->files_registered) {
        (void)zc_uring_sys_register(u->ring_fd, IORING_UNREGISTER_FILES, NULL, 0u);
        u->files_registered = false;
        u->reg_files_count  = 0u;
    }
    int rrc;
    do {
        rrc = zc_uring_sys_register(u->ring_fd, IORING_REGISTER_FILES,
                                    fds, (unsigned int)count);
    } while (rrc < 0 && errno == EINTR);
    if (rrc == 0) {
        u->files_registered = true;
        u->files_reg_errno  = 0;
        u->reg_files_count  = count;
        for (uint32_t i = 0u; i < count; ++i) {
            u->reg_files[i] = fds[i];
        }
        for (uint32_t i = count; i < ZC_URING_MAX_REG_FILES; ++i) {
            u->reg_files[i] = -1;
        }
    } else {
        u->files_registered = false;
        u->files_reg_errno  = errno;
        u->reg_files_count  = 0u;
        for (uint32_t i = 0u; i < ZC_URING_MAX_REG_FILES; ++i) {
            u->reg_files[i] = -1;
        }
    }
#else
    (void)fds;
    (void)count;
#endif
    return ZC_URING_OK;
}

/** Control Plane: unregister fixed files if currently registered (refuses if in_flight != 0). */
static inline ZcUringStatus zc_uring_unregister_files(ZcIoUring *u) {
    if (u == NULL) {
        return ZC_URING_ERR_INVALID_ARG;
    }
    if (!u->open) {
        return ZC_URING_ERR_CLOSED;
    }
    if (u->in_flight != 0u || u->async_tx_inflight_mask != 0u) {
        return ZC_URING_ERR_IN_FLIGHT;
    }
#if ZC_URING_HAVE_FIXED_FILES
    if (u->using_io_uring && u->ring_fd >= 0 && u->files_registered) {
        int rrc;
        do {
            rrc = zc_uring_sys_register(u->ring_fd, IORING_UNREGISTER_FILES, NULL, 0u);
        } while (rrc < 0 && errno == EINTR);
        u->files_registered = false;
        u->files_reg_errno  = (rrc == 0) ? 0 : errno;
        u->reg_files_count  = 0u;
        for (uint32_t i = 0u; i < ZC_URING_MAX_REG_FILES; ++i) {
            u->reg_files[i] = -1;
        }
    }
#endif
    return ZC_URING_OK;
}

/** Data Plane (0 syscalls): resolve registered fixed-file table index for `sock_fd`, or -1. */
static inline int zc_uring_find_registered_file(const ZcIoUring *u, int sock_fd) {
    if (u == NULL || !u->files_registered || sock_fd < 0) {
        return -1;
    }
    uint32_t n = u->reg_files_count;
    if (n > ZC_URING_MAX_REG_FILES) {
        n = ZC_URING_MAX_REG_FILES;
    }
    for (uint32_t i = 0u; i < n; ++i) {
        if (u->reg_files[i] == sock_fd) {
            return (int)i;
        }
    }
    return -1;
}

/** Query whether `IORING_REGISTER_BUFFERS` is active on `u`. */
static inline bool zc_uring_buffers_registered(const ZcIoUring *u) {
    return (u != NULL) && u->open && u->buffers_registered;
}

/** Query whether `IORING_REGISTER_FILES` is active on `u`. */
static inline bool zc_uring_files_registered(const ZcIoUring *u) {
    return (u != NULL) && u->open && u->files_registered;
}

/**
 * Stage a TX packet payload + destination address into `slot`.
 * Rejects IN_FLIGHT (`ZC_URING_ERR_SLOT_IN_FLIGHT`) and STAGED
 * (`ZC_URING_ERR_SLOT_STAGED`) slots (`no_userspace_write_while_inflight`).
 */
static inline ZcUringStatus zc_uring_stage_tx(
    ZcIoUring             *u,
    uint32_t               slot,
    const uint8_t         *data,
    uint32_t               len,
    const struct sockaddr *dest,
    socklen_t              addr_len
) {
    if (u == NULL) {
        return ZC_URING_ERR_INVALID_ARG;
    }
    if (!u->open) {
        return ZC_URING_ERR_CLOSED;
    }
    if (slot >= ZC_URING_MAX_BATCH) {
        return ZC_URING_ERR_OOB_SLOT;
    }
    if (len > ZC_URING_MAX_PKT_BYTES) {
        return ZC_URING_ERR_PKT_TOO_LARGE;
    }
    if (len > 0u && data == NULL) {
        return ZC_URING_ERR_INVALID_ARG;
    }
    if (dest == NULL) {
        if (addr_len != 0) {
            return ZC_URING_ERR_INVALID_ARG;
        }
    } else if (addr_len <= 0 || (size_t)addr_len > sizeof(u->addrs[slot])) {
        return ZC_URING_ERR_INVALID_ARG;
    }

    if (u->states[slot] == ZC_URING_IN_FLIGHT) {
        return ZC_URING_ERR_SLOT_IN_FLIGHT;
    }
    if (u->states[slot] == ZC_URING_STAGED) {
        return ZC_URING_ERR_SLOT_STAGED;
    }
    if (!zc_uring_slot_userspace_writable(u->states[slot])) {
        return ZC_URING_ERR_INVALID_ARG;
    }

    if (len > 0u) {
        memcpy(u->pkts[slot], data, (size_t)len);
    }
    if (dest != NULL) {
        memset(&u->addrs[slot], 0, sizeof(u->addrs[slot]));
        memcpy(&u->addrs[slot], dest, (size_t)addr_len);
        u->addr_lens[slot] = addr_len;
    } else {
        u->addr_lens[slot] = 0;
    }
    u->pkt_lens[slot] = len;
    u->states[slot]   = ZC_URING_STAGED;
    return ZC_URING_OK;
}

/**
 * Low-level linear transition STAGED -> IN_FLIGHT (mirrors Lean `submitBatch`).
 * Useful for explicit state-machine testing and custom submission pipelines.
 */
static inline ZcUringStatus zc_uring_mark_staged_in_flight(
    ZcIoUring *u,
    uint32_t  *out_slots,
    uint32_t  *out_count
) {
    uint32_t count = 0u;
    if (u == NULL) {
        return ZC_URING_ERR_INVALID_ARG;
    }
    if (!u->open) {
        return ZC_URING_ERR_CLOSED;
    }
    for (uint32_t i = 0u; i < ZC_URING_MAX_BATCH; ++i) {
        if (u->states[i] == ZC_URING_STAGED) {
            u->states[i] = ZC_URING_IN_FLIGHT;
            u->in_flight++;
            if (out_slots != NULL) {
                out_slots[count] = i;
            }
            count++;
        }
    }
    if (out_count != NULL) {
        *out_count = count;
    }
    return ZC_URING_OK;
}

/** Low-level transition IN_FLIGHT -> COMPLETED for one slot (mirrors Lean `completeOne`). */
static inline ZcUringStatus zc_uring_complete_slot(ZcIoUring *u, uint32_t slot) {
    if (u == NULL) {
        return ZC_URING_ERR_INVALID_ARG;
    }
    if (!u->open) {
        return ZC_URING_ERR_CLOSED;
    }
    if (slot >= ZC_URING_MAX_BATCH) {
        return ZC_URING_ERR_OOB_SLOT;
    }
    if ((u->async_tx_inflight_mask & (UINT64_C(1) << slot)) != 0u) {
        return ZC_URING_ERR_SLOT_IN_FLIGHT;
    }
    if (u->states[slot] != ZC_URING_IN_FLIGHT || u->in_flight == 0u) {
        return ZC_URING_ERR_INVALID_ARG;
    }
    u->states[slot] = ZC_URING_COMPLETED;
    u->in_flight--;
    return ZC_URING_OK;
}

/** Low-level transition all IN_FLIGHT -> COMPLETED (mirrors Lean `completeAll`). */
static inline ZcUringStatus zc_uring_complete_all(ZcIoUring *u) {
    if (u == NULL) {
        return ZC_URING_ERR_INVALID_ARG;
    }
    if (!u->open) {
        return ZC_URING_ERR_CLOSED;
    }
    if (u->async_tx_inflight_mask != 0u) {
        return ZC_URING_ERR_IN_FLIGHT;
    }
    for (uint32_t i = 0u; i < ZC_URING_MAX_BATCH; ++i) {
        if (u->states[i] == ZC_URING_IN_FLIGHT) {
            u->states[i] = ZC_URING_COMPLETED;
        }
    }
    u->in_flight = 0u;
    return ZC_URING_OK;
}

/** Reclaim a single COMPLETED or IDLE slot back to IDLE (rejects IN_FLIGHT/STAGED). */
static inline ZcUringStatus zc_uring_reclaim_slot(ZcIoUring *u, uint32_t slot) {
    if (u == NULL) {
        return ZC_URING_ERR_INVALID_ARG;
    }
    if (!u->open) {
        return ZC_URING_ERR_CLOSED;
    }
    if (slot >= ZC_URING_MAX_BATCH) {
        return ZC_URING_ERR_OOB_SLOT;
    }
    if (u->states[slot] == ZC_URING_IN_FLIGHT) {
        return ZC_URING_ERR_SLOT_IN_FLIGHT;
    }
    if (u->states[slot] == ZC_URING_STAGED) {
        return ZC_URING_ERR_SLOT_STAGED;
    }
    if (!zc_uring_slot_userspace_writable(u->states[slot])) {
        return ZC_URING_ERR_INVALID_ARG;
    }
    u->states[slot]    = ZC_URING_IDLE;
    u->pkt_lens[slot]  = 0u;
    u->addr_lens[slot] = 0;
    return ZC_URING_OK;
}

/** Reclaim all COMPLETED slots back to IDLE, leaving STAGED & IN_FLIGHT untouched. */
static inline ZcUringStatus zc_uring_reclaim_all_completed(ZcIoUring *u) {
    if (u == NULL) {
        return ZC_URING_ERR_INVALID_ARG;
    }
    if (!u->open) {
        return ZC_URING_ERR_CLOSED;
    }
    for (uint32_t i = 0u; i < ZC_URING_MAX_BATCH; ++i) {
        if (u->states[i] == ZC_URING_COMPLETED) {
            u->states[i]    = ZC_URING_IDLE;
            u->pkt_lens[i]  = 0u;
            u->addr_lens[i] = 0;
        }
    }
    return ZC_URING_OK;
}

/**
 * Close the structured io_uring region.
 * REFUSES close (`ZC_URING_ERR_IN_FLIGHT`) if `in_flight != 0`
 * (enforcing `reachable_closed_implies_safe`).
 * Safe on double-close: returns `ZC_URING_ERR_CLOSED` without touching
 * already-unmapped memory or closed file descriptors.
 */
static inline ZcUringStatus zc_uring_close(ZcIoUring *u) {
    if (u == NULL) {
        return ZC_URING_ERR_INVALID_ARG;
    }
    if (!u->open) {
        return ZC_URING_ERR_CLOSED;
    }
    if (u->in_flight != 0u || u->async_tx_inflight_mask != 0u ||
        zc_uring_count_in_flight(u) != 0u) {
        return ZC_URING_ERR_IN_FLIGHT;
    }
#if ZC_URING_COMPILE_NATIVE
    if (u->using_io_uring) {
        zc_uring_unmap_kernel_resources(u);
    }
#endif
    u->open                    = false;
    u->using_io_uring          = false;
    u->sqpoll_active           = false;
    u->buffers_registered      = false;
    u->buffers_reg_errno       = 0;
    u->files_registered        = false;
    u->files_reg_errno         = 0;
    u->reg_files_count         = 0u;
    for (uint32_t i = 0u; i < ZC_URING_MAX_REG_FILES; ++i) {
        u->reg_files[i] = -1;
    }
    u->async_tx_inflight_mask  = 0u;
    u->async_tx_early_ok_mask  = 0u;
    u->async_tx_early_err_mask = 0u;
    u->ring_fd                 = -1;
    u->sq_ring                 = NULL;
    u->cq_ring                 = NULL;
    u->sqes                    = NULL;
    return ZC_URING_OK;
}

/** Control Plane convenience: initialize ring and best-effort register `fds[0..num_fds-1]`. */
static inline ZcUringStatus zc_uring_init_with_files(
    ZcIoUring *u,
    uint32_t   entries,
    bool       try_sqpoll,
    const int *fds,
    uint32_t   num_fds
) {
    ZcUringStatus st = zc_uring_init(u, entries, try_sqpoll);
    if (st != ZC_URING_OK) {
        return st;
    }
    if (fds != NULL && num_fds > 0u) {
        st = zc_uring_register_files(u, fds, num_fds);
        if (st != ZC_URING_OK) {
            (void)zc_uring_close(u);
            return st;
        }
    }
    return ZC_URING_OK;
}

/* =========================================================================
 * 6. Internal Native io_uring Enter / SQPOLL Wait Helper
 * ========================================================================= */

#if ZC_URING_COMPILE_NATIVE

/**
 * Wait until at least `min_events` total unread CQEs are available in the CQ
 * ring (`cq_tail - cq_head >= min_events`). Correctly passes
 * `IORING_ENTER_SQ_WAKEUP` whenever an active SQPOLL thread needs wakeup so
 * reap loops can never deadlock if the kernel poll thread idled.
 */
static inline int zc_uring_wait_cqes(
    ZcIoUring *u,
    uint32_t   min_events,
    uint64_t  *io_syscalls
) {
    _Atomic uint32_t *sq_flags_p = zc_uring_atomic_u32_at(u->sq_ring, u->sq_off_flags);
    _Atomic uint32_t *cq_head_p  = zc_uring_atomic_u32_at(u->cq_ring, u->cq_off_head);
    _Atomic uint32_t *cq_tail_p  = zc_uring_atomic_u32_at(u->cq_ring, u->cq_off_tail);

    for (;;) {
        uint32_t c_head = atomic_load_explicit(cq_head_p, memory_order_relaxed);
        uint32_t c_tail = atomic_load_explicit(cq_tail_p, memory_order_acquire);
        if (zc_uring_ring_used(c_head, c_tail) >= min_events) {
            return 0;
        }
        uint32_t enter_flags = IORING_ENTER_GETEVENTS;
        if (u->sqpoll_active) {
            atomic_thread_fence(memory_order_seq_cst);
            if ((atomic_load_explicit(sq_flags_p, memory_order_relaxed) &
                 IORING_SQ_NEED_WAKEUP) != 0u) {
                enter_flags |= IORING_ENTER_SQ_WAKEUP;
            }
        }
        int ret = zc_uring_sys_enter(u->ring_fd, 0u, min_events, enter_flags);
        if (ret < 0 && errno == EINTR) {
            continue;
        }
        (*io_syscalls)++;
        return ret;
    }
}

/**
 * Safely reap an interleaved async TX CQE encountered while draining a
 * synchronous TX or RX batch on the same ring. Preserves `in_flight` and
 * records the early completion so a later `zc_uring_wait_tx_completions`
 * never hangs waiting for an already-consumed CQE.
 */
static inline void zc_uring_reap_async_tx_cqe(
    ZcIoUring *u,
    uint32_t   slot,
    int32_t    res
) {
    uint64_t bit = UINT64_C(1) << slot;
    u->async_tx_inflight_mask &= ~bit;
    if (u->states[slot] == ZC_URING_IN_FLIGHT) {
        if (res >= 0) {
            u->states[slot] = ZC_URING_COMPLETED;
            u->in_flight--;
            u->tx_packets++;
            u->async_tx_early_ok_mask |= bit;
        } else {
            u->states[slot] = ZC_URING_STAGED;
            u->in_flight--;
            u->async_tx_early_err_mask |= bit;
        }
    }
}

/**
 * Submit `n_pushed` already-published SQEs and wait until at least `min_complete`
 * CQEs are visible in the CQ ring.
 *   - Standard io_uring: executes 1 single `io_uring_enter(..., IORING_ENTER_GETEVENTS)`.
 *   - Active SQPOLL: issues seq_cst fence + checks IORING_SQ_NEED_WAKEUP; if awake,
 *     spins for completions with 0 syscalls, falling back to `io_uring_enter` if
 *     SQPOLL sleeps or spin budget expires.
 */
static inline int zc_uring_enter_and_wait(
    ZcIoUring *u,
    uint32_t   sq_tail_published,
    uint32_t   n_pushed,
    uint32_t   min_complete,
    uint64_t  *io_syscalls
) {
    _Atomic uint32_t *sq_head_p  = zc_uring_atomic_u32_at(u->sq_ring, u->sq_off_head);
    _Atomic uint32_t *sq_flags_p = zc_uring_atomic_u32_at(u->sq_ring, u->sq_off_flags);
    _Atomic uint32_t *cq_head_p  = zc_uring_atomic_u32_at(u->cq_ring, u->cq_off_head);
    _Atomic uint32_t *cq_tail_p  = zc_uring_atomic_u32_at(u->cq_ring, u->cq_off_tail);

    if (u->sqpoll_active) {
        /* Required store-load barrier between sq_tail release and sq_flags load. */
        atomic_thread_fence(memory_order_seq_cst);
        uint32_t flags = atomic_load_explicit(sq_flags_p, memory_order_relaxed);
        if ((flags & IORING_SQ_NEED_WAKEUP) == 0u) {
            uint32_t c_head = atomic_load_explicit(cq_head_p, memory_order_relaxed);
            for (uint32_t spin = 0u; spin < ZC_URING_SQPOLL_SPIN_LIMIT; ++spin) {
                uint32_t c_tail = atomic_load_explicit(cq_tail_p, memory_order_acquire);
                if (zc_uring_ring_used(c_head, c_tail) >= min_complete) {
                    return (int)n_pushed; /* 0 syscalls! */
                }
                if ((atomic_load_explicit(sq_flags_p, memory_order_relaxed) &
                     IORING_SQ_NEED_WAKEUP) != 0u) {
                    break;
                }
            }
        }
        /* Wake kernel SQPOLL thread and/or wait for all `min_complete` total CQEs. */
        int ret = zc_uring_wait_cqes(u, min_complete, io_syscalls);
        return (ret < 0) ? ret : (int)n_pushed;
    }

    /* Standard io_uring path: 1 single io_uring_enter(to_submit, min_complete, GETEVENTS)
     * in the normal case, with partial-submit & EINTR retry safety. */
    uint32_t submitted_total = 0u;
    while (submitted_total < n_pushed) {
        uint32_t rem = n_pushed - submitted_total;
        uint32_t cur_min = (rem <= min_complete) ? rem : min_complete;
        int ret = zc_uring_sys_enter(u->ring_fd, rem, cur_min, IORING_ENTER_GETEVENTS);
        if (ret < 0 && errno == EINTR) {
            uint32_t cur_head = atomic_load_explicit(sq_head_p, memory_order_acquire);
            uint32_t pending  = zc_uring_ring_used(cur_head, sq_tail_published);
            submitted_total   = (pending <= n_pushed) ? (n_pushed - pending) : n_pushed;
            continue;
        }
        (*io_syscalls)++;
        if (ret < 0) {
            return (submitted_total > 0u) ? (int)submitted_total : ret;
        }
        if (ret == 0) {
            break;
        }
        submitted_total += (uint32_t)ret;
        if (submitted_total > n_pushed) {
            submitted_total = n_pushed;
        }
    }
    return (int)submitted_total;
}

#endif /* ZC_URING_COMPILE_NATIVE */

/* =========================================================================
 * 7. Batched UDP TX & RX Operations (Real Linux io_uring + Fallback)
 * ========================================================================= */

/**
 * Submit all currently STAGED slots as a batched UDP TX operation.
 *   - Native Linux io_uring: pushes all STAGED slots as IORING_OP_SENDMSG SQEs,
 *     advances SQ tail with memory_order_release, issues 1 io_uring_enter
 *     (or 0 syscalls if SQPOLL is awake), drains all CQEs with
 *     memory_order_acquire, transitions IN_FLIGHT -> COMPLETED.
 *   - Fallback mode: uses Linux sendmmsg (1 syscall) or POSIX/Winsock2 sendto.
 */
static inline ZcUringStatus zc_uring_submit_tx_batch(
    ZcIoUring *u,
    int        sock_fd,
    uint32_t  *out_sent,
    uint64_t  *out_syscalls
) {
    uint32_t staged_slots[ZC_URING_MAX_BATCH];
    uint32_t n_staged      = 0u;
    uint32_t sent_total    = 0u;
    uint64_t syscalls_used = 0u;
    ZcUringStatus status   = ZC_URING_OK;

    if (out_sent != NULL) {
        *out_sent = 0u;
    }
    if (out_syscalls != NULL) {
        *out_syscalls = 0u;
    }
    if (u == NULL || sock_fd < 0) {
        return ZC_URING_ERR_INVALID_ARG;
    }
    if (!u->open) {
        return ZC_URING_ERR_CLOSED;
    }

    status = zc_uring_mark_staged_in_flight(u, staged_slots, &n_staged);
    if (status != ZC_URING_OK || n_staged == 0u) {
        return status;
    }

    /* Populate per-slot iovec & msghdr pointing strictly into u's own buffers. */
    for (uint32_t k = 0u; k < n_staged; ++k) {
        uint32_t slot = staged_slots[k];
        u->iovs[slot].iov_base = u->pkts[slot];
        u->iovs[slot].iov_len  = (size_t)u->pkt_lens[slot];
        u->msgs[slot].msg_name       = (u->addr_lens[slot] > 0) ? (void *)&u->addrs[slot] : NULL;
        u->msgs[slot].msg_namelen    = u->addr_lens[slot];
        u->msgs[slot].msg_iov        = &u->iovs[slot];
        u->msgs[slot].msg_iovlen     = 1u;
        u->msgs[slot].msg_control    = NULL;
        u->msgs[slot].msg_controllen = 0u;
        u->msgs[slot].msg_flags      = 0;
    }

#if ZC_URING_COMPILE_NATIVE
    if (u->using_io_uring) {
        _Atomic uint32_t *sq_head_p = zc_uring_atomic_u32_at(u->sq_ring, u->sq_off_head);
        _Atomic uint32_t *sq_tail_p = zc_uring_atomic_u32_at(u->sq_ring, u->sq_off_tail);
        _Atomic uint32_t *cq_head_p = zc_uring_atomic_u32_at(u->cq_ring, u->cq_off_head);
        _Atomic uint32_t *cq_tail_p = zc_uring_atomic_u32_at(u->cq_ring, u->cq_off_tail);

        uint32_t offset        = 0u;
        uint32_t submitted_end = 0u;
        while (offset < n_staged) {
            uint32_t sq_tail = atomic_load_explicit(sq_tail_p, memory_order_relaxed);
            uint32_t sq_head = atomic_load_explicit(sq_head_p, memory_order_acquire);
            uint32_t sq_free = zc_uring_ring_free(sq_head, sq_tail, u->sq_entries);
            if (sq_free == 0u) {
                /* Wait for kernel to consume pending SQEs if ring was full. */
                int wr = zc_uring_wait_cqes(u, 1u, &syscalls_used);
                if (wr < 0) {
                    status = ZC_URING_ERR_SYSCALL;
                    break;
                }
                continue;
            }

            uint32_t chunk = n_staged - offset;
            if (chunk > sq_free) {
                chunk = sq_free;
            }
            uint32_t sq_tail_before = sq_tail;

            int fixed_fd_idx = zc_uring_find_registered_file(u, sock_fd);
            for (uint32_t k = 0u; k < chunk; ++k) {
                uint32_t slot   = staged_slots[offset + k];
                uint32_t sq_idx = zc_uring_ring_index(sq_tail, u->sq_mask);

                struct io_uring_sqe *sqe =
                    (struct io_uring_sqe *)((uint8_t *)u->sqes + (size_t)sq_idx * sizeof(struct io_uring_sqe));
                memset(sqe, 0, sizeof(*sqe));
                sqe->opcode    = IORING_OP_SENDMSG;
#if ZC_URING_HAVE_FIXED_FILES
                if (fixed_fd_idx >= 0) {
                    sqe->flags |= IOSQE_FIXED_FILE;
                    sqe->fd     = fixed_fd_idx;
                } else {
                    sqe->fd     = sock_fd;
                }
#else
                (void)fixed_fd_idx;
                sqe->fd        = sock_fd;
#endif
                sqe->addr      = (__u64)(uintptr_t)&u->msgs[slot];
                sqe->len       = 1u;
                sqe->msg_flags = 0u;
                sqe->user_data = zc_uring_make_user_data(ZC_URING_TAG_TX, slot);

                zc_uring_write_sq_array(u, sq_idx, sq_idx);
                sq_tail++;
            }

            /* Release-publish all `chunk` SQEs to the kernel. */
            atomic_store_explicit(sq_tail_p, sq_tail, memory_order_release);

            int submitted = zc_uring_enter_and_wait(u, sq_tail, chunk, chunk, &syscalls_used);
            if (submitted <= 0) {
                if (!u->sqpoll_active) {
                    uint32_t cur_head = atomic_load_explicit(sq_head_p, memory_order_acquire);
                    if (cur_head == sq_tail_before) {
                        atomic_store_explicit(sq_tail_p, sq_tail_before, memory_order_release);
                    }
                }
                status = ZC_URING_ERR_SYSCALL;
                break;
            }
            uint32_t sub_u = (uint32_t)submitted;
            if (sub_u > chunk) {
                sub_u = chunk;
            }
            if (sub_u < chunk) {
                status = ZC_URING_ERR_SYSCALL;
            }

            uint64_t chunk_mask = 0u;
            for (uint32_t k = 0u; k < sub_u; ++k) {
                chunk_mask |= (UINT64_C(1) << staged_slots[offset + k]);
            }
            uint32_t chunk_rem = sub_u;
            submitted_end      = offset + sub_u;

            /* Reap EVERY CQE belonging to this chunk (strict tag + bitmask match). */
            while (chunk_rem > 0u) {
                uint32_t c_head = atomic_load_explicit(cq_head_p, memory_order_relaxed);
                uint32_t c_tail = atomic_load_explicit(cq_tail_p, memory_order_acquire);
                uint32_t avail  = zc_uring_ring_used(c_head, c_tail);

                if (avail == 0u) {
                    int wr = zc_uring_wait_cqes(u, chunk_rem, &syscalls_used);
                    if (wr < 0) {
                        status = ZC_URING_ERR_SYSCALL;
                        break;
                    }
                    continue;
                }

                while (avail > 0u && chunk_rem > 0u) {
                    struct io_uring_cqe cqe;
                    uint32_t cqe_idx = zc_uring_ring_index(c_head, u->cq_mask);
                    zc_uring_read_cqe(u, cqe_idx, &cqe);
                    c_head++;
                    avail--;

                    uint32_t tag  = zc_uring_user_data_tag(cqe.user_data);
                    uint32_t slot = zc_uring_user_data_slot(cqe.user_data);
                    if (tag == ZC_URING_TAG_TX && slot < ZC_URING_MAX_BATCH) {
                        uint64_t bit = UINT64_C(1) << slot;
                        if ((chunk_mask & bit) != 0u) {
                            chunk_mask &= ~bit;
                            chunk_rem--;
                            if (u->states[slot] == ZC_URING_IN_FLIGHT) {
                                if (cqe.res >= 0) {
                                    u->states[slot] = ZC_URING_COMPLETED;
                                    u->in_flight--;
                                    sent_total++;
                                } else {
                                    u->states[slot] = ZC_URING_STAGED;
                                    u->in_flight--;
                                    status = ZC_URING_ERR_SYSCALL;
                                }
                            }
                        } else if ((u->async_tx_inflight_mask & bit) != 0u) {
                            zc_uring_reap_async_tx_cqe(u, slot, cqe.res);
                        }
                    }
                }
                /* Release-publish consumed CQ head back to the kernel. */
                atomic_store_explicit(cq_head_p, c_head, memory_order_release);
            }

            offset += sub_u;
            if (status != ZC_URING_OK) {
                break;
            }
        }

        /* Safely roll back ONLY unsubmitted slots (k >= submitted_end). Never roll
         * back a kernel-submitted slot whose CQE has not been reaped! */
        for (uint32_t k = submitted_end; k < n_staged; ++k) {
            uint32_t slot = staged_slots[k];
            if (u->states[slot] == ZC_URING_IN_FLIGHT) {
                u->states[slot] = ZC_URING_STAGED;
                u->in_flight--;
            }
        }

        u->tx_syscalls += syscalls_used;
        u->tx_packets  += sent_total;
        if (out_sent != NULL) {
            *out_sent = sent_total;
        }
        if (out_syscalls != NULL) {
            *out_syscalls = syscalls_used;
        }
        return (sent_total == n_staged && status == ZC_URING_OK)
                   ? ZC_URING_OK
                   : ZC_URING_ERR_SYSCALL;
    }
#endif /* ZC_URING_COMPILE_NATIVE */

    /* Graceful fallback path: Linux sendmmsg() or portable POSIX/Winsock2 sendto(). */
#if ZC_URING_HAVE_MMSG
    for (uint32_t k = 0u; k < n_staged; ++k) {
        uint32_t slot = staged_slots[k];
        memset(&u->fb_msgs[k], 0, sizeof(u->fb_msgs[k]));
        u->fb_msgs[k].msg_hdr = u->msgs[slot];
    }
    while (sent_total < n_staged) {
        int r = sendmmsg(sock_fd, &u->fb_msgs[sent_total],
                         (unsigned int)(n_staged - sent_total), 0);
        if (r < 0) {
            if (errno == EINTR) {
                continue;
            }
            syscalls_used++;
            status = ZC_URING_ERR_SYSCALL;
            break;
        }
        syscalls_used++;
        if (r == 0) {
            status = ZC_URING_ERR_SYSCALL;
            break;
        }
        uint32_t sent_now = (uint32_t)r;
        if (sent_now > n_staged - sent_total) {
            sent_now = n_staged - sent_total;
        }
        for (uint32_t j = 0u; j < sent_now; ++j) {
            uint32_t slot = staged_slots[sent_total + j];
            u->states[slot] = ZC_URING_COMPLETED;
            u->in_flight--;
        }
        sent_total += sent_now;
    }
#else
    for (uint32_t k = 0u; k < n_staged; ++k) {
        uint32_t slot = staged_slots[k];
        const struct sockaddr *sa_ptr =
            (u->addr_lens[slot] > 0) ? (const struct sockaddr *)&u->addrs[slot] : NULL;
        socklen_t sa_len = u->addr_lens[slot];
#ifdef _WIN32
        int r = sendto((SOCKET)sock_fd,
                       (const char *)u->pkts[slot],
                       (int)u->pkt_lens[slot],
                       0,
                       sa_ptr,
                       (int)sa_len);
#else
        ssize_t r;
        do {
            r = sendto(sock_fd,
                       u->pkts[slot],
                       (size_t)u->pkt_lens[slot],
                       0,
                       sa_ptr,
                       sa_len);
        } while (r < 0 && errno == EINTR);
#endif
        syscalls_used++;
        if (r < 0) {
            status = ZC_URING_ERR_SYSCALL;
            break;
        }
        u->states[slot] = ZC_URING_COMPLETED;
        u->in_flight--;
        sent_total++;
    }
#endif

    for (uint32_t k = 0u; k < n_staged; ++k) {
        uint32_t slot = staged_slots[k];
        if (u->states[slot] == ZC_URING_IN_FLIGHT) {
            u->states[slot] = ZC_URING_STAGED;
            u->in_flight--;
        }
    }

    u->tx_syscalls += syscalls_used;
    u->tx_packets  += sent_total;
    if (out_sent != NULL) {
        *out_sent = sent_total;
    }
    if (out_syscalls != NULL) {
        *out_syscalls = syscalls_used;
    }
    return (sent_total == n_staged && status == ZC_URING_OK)
               ? ZC_URING_OK
               : ZC_URING_ERR_SYSCALL;
}

/**
 * Receive up to `max_pkts` (<= 64) UDP datagrams into free userspace-writable
 * (`IDLE` or `COMPLETED`) slots without touching any `STAGED` or `IN_FLIGHT` slots.
 *   - Native Linux io_uring: submits up to `max_pkts` IORING_OP_RECVMSG SQEs
 *     with MSG_DONTWAIT in 1 single io_uring_enter syscall (or 0 if SQPOLL awake),
 *     drains all CQEs, populates `out_slots` and `out_lens`, transitions
 *     received slots -> COMPLETED and -EAGAIN slots -> IDLE.
 *   - Fallback mode: uses Linux recvmmsg(..., MSG_DONTWAIT, NULL) or POSIX/Winsock2 recvfrom.
 */
static inline ZcUringStatus zc_uring_recv_batch_ex(
    ZcIoUring *u,
    int        sock_fd,
    uint32_t   max_pkts,
    uint32_t  *out_slots,
    uint32_t  *out_lens,
    uint32_t  *out_recvd,
    uint64_t  *out_syscalls,
    bool       plain_recv
) {
    uint32_t chosen_slots[ZC_URING_MAX_BATCH];
    uint32_t n_chosen      = 0u;
    uint32_t recvd         = 0u;
    uint64_t syscalls_used = 0u;
    bool     saw_in_flight = false;
    bool     saw_staged    = false;
    ZcUringStatus status   = ZC_URING_OK;

    if (out_recvd != NULL) {
        *out_recvd = 0u;
    }
    if (out_syscalls != NULL) {
        *out_syscalls = 0u;
    }
    if (u == NULL || sock_fd < 0 || max_pkts == 0u || max_pkts > ZC_URING_MAX_BATCH) {
        return ZC_URING_ERR_INVALID_ARG;
    }
    if (!u->open) {
        return ZC_URING_ERR_CLOSED;
    }

    /* Select up to max_pkts userspace-writable (IDLE or COMPLETED) slots. */
    for (uint32_t i = 0u; i < ZC_URING_MAX_BATCH && n_chosen < max_pkts; ++i) {
        if (zc_uring_slot_userspace_writable(u->states[i])) {
            chosen_slots[n_chosen++] = i;
        } else if (u->states[i] == ZC_URING_IN_FLIGHT) {
            saw_in_flight = true;
        } else if (u->states[i] == ZC_URING_STAGED) {
            saw_staged = true;
        }
    }
    if (n_chosen == 0u) {
        if (saw_in_flight) {
            return ZC_URING_ERR_SLOT_IN_FLIGHT;
        }
        if (saw_staged) {
            return ZC_URING_ERR_SLOT_STAGED;
        }
        return ZC_URING_ERR_INVALID_ARG;
    }

    /* Hand chosen writable slots to kernel (IN_FLIGHT). */
#if defined(IORING_OP_RECV)
    const bool use_plain = plain_recv;
#else
    (void)plain_recv;
    const bool use_plain = false;
#endif
    for (uint32_t k = 0u; k < n_chosen; ++k) {
        uint32_t slot = chosen_slots[k];
        u->states[slot] = ZC_URING_IN_FLIGHT;
        u->in_flight++;
        if (!use_plain) {
            u->iovs[slot].iov_base = u->pkts[slot];
            u->iovs[slot].iov_len  = ZC_URING_MAX_PKT_BYTES;
            u->msgs[slot].msg_name       = &u->addrs[slot];
            u->msgs[slot].msg_namelen    = (socklen_t)sizeof(u->addrs[slot]);
            u->msgs[slot].msg_iov        = &u->iovs[slot];
            u->msgs[slot].msg_iovlen     = 1u;
            u->msgs[slot].msg_control    = NULL;
            u->msgs[slot].msg_controllen = 0u;
            u->msgs[slot].msg_flags      = 0;
        }
    }

#if ZC_URING_COMPILE_NATIVE
    if (u->using_io_uring) {
        _Atomic uint32_t *sq_head_p = zc_uring_atomic_u32_at(u->sq_ring, u->sq_off_head);
        _Atomic uint32_t *sq_tail_p = zc_uring_atomic_u32_at(u->sq_ring, u->sq_off_tail);
        _Atomic uint32_t *cq_head_p = zc_uring_atomic_u32_at(u->cq_ring, u->cq_off_head);
        _Atomic uint32_t *cq_tail_p = zc_uring_atomic_u32_at(u->cq_ring, u->cq_off_tail);

        uint32_t offset        = 0u;
        uint32_t submitted_end = 0u;
        bool     saw_eagain    = false;

        while (offset < n_chosen && !saw_eagain) {
            uint32_t sq_tail = atomic_load_explicit(sq_tail_p, memory_order_relaxed);
            uint32_t sq_head = atomic_load_explicit(sq_head_p, memory_order_acquire);
            uint32_t sq_free = zc_uring_ring_free(sq_head, sq_tail, u->sq_entries);
            if (sq_free == 0u) {
                int wr = zc_uring_wait_cqes(u, 1u, &syscalls_used);
                if (wr < 0) {
                    status = ZC_URING_ERR_SYSCALL;
                    break;
                }
                continue;
            }

            uint32_t chunk = n_chosen - offset;
            if (chunk > sq_free) {
                chunk = sq_free;
            }
            uint32_t sq_tail_before = sq_tail;

            int fixed_fd_idx = zc_uring_find_registered_file(u, sock_fd);
            for (uint32_t k = 0u; k < chunk; ++k) {
                uint32_t slot   = chosen_slots[offset + k];
                uint32_t sq_idx = zc_uring_ring_index(sq_tail, u->sq_mask);

                struct io_uring_sqe *sqe =
                    (struct io_uring_sqe *)((uint8_t *)u->sqes + (size_t)sq_idx * sizeof(struct io_uring_sqe));
                memset(sqe, 0, sizeof(*sqe));
#if ZC_URING_HAVE_FIXED_FILES
                if (fixed_fd_idx >= 0) {
                    sqe->flags |= IOSQE_FIXED_FILE;
                    sqe->fd     = fixed_fd_idx;
                } else {
                    sqe->fd     = sock_fd;
                }
#else
                (void)fixed_fd_idx;
                sqe->fd        = sock_fd;
#endif
#if defined(IORING_OP_RECV)
                if (use_plain) {
                    sqe->opcode    = IORING_OP_RECV;
                    sqe->addr      = (__u64)(uintptr_t)u->pkts[slot];
                    sqe->len       = ZC_URING_MAX_PKT_BYTES;
                } else
#endif
                {
                    sqe->opcode    = IORING_OP_RECVMSG;
                    sqe->addr      = (__u64)(uintptr_t)&u->msgs[slot];
                    sqe->len       = 1u;
                }
                sqe->msg_flags = MSG_DONTWAIT;
                sqe->user_data = zc_uring_make_user_data(ZC_URING_TAG_RX, slot);

                zc_uring_write_sq_array(u, sq_idx, sq_idx);
                sq_tail++;
            }

            /* Release-publish all `chunk` RECVMSG SQEs to kernel. */
            atomic_store_explicit(sq_tail_p, sq_tail, memory_order_release);

            int submitted = zc_uring_enter_and_wait(u, sq_tail, chunk, chunk, &syscalls_used);
            if (submitted <= 0) {
                if (!u->sqpoll_active) {
                    uint32_t cur_head = atomic_load_explicit(sq_head_p, memory_order_acquire);
                    if (cur_head == sq_tail_before) {
                        atomic_store_explicit(sq_tail_p, sq_tail_before, memory_order_release);
                    }
                }
                status = ZC_URING_ERR_SYSCALL;
                break;
            }
            uint32_t sub_u = (uint32_t)submitted;
            if (sub_u > chunk) {
                sub_u = chunk;
            }
            if (sub_u < chunk) {
                status = ZC_URING_ERR_SYSCALL;
            }

            uint64_t chunk_mask = 0u;
            for (uint32_t k = 0u; k < sub_u; ++k) {
                chunk_mask |= (UINT64_C(1) << chosen_slots[offset + k]);
            }
            uint32_t chunk_rem = sub_u;
            submitted_end      = offset + sub_u;

            /* Reap EVERY RX CQE belonging to this chunk (strict tag + bitmask match). */
            while (chunk_rem > 0u) {
                uint32_t c_head = atomic_load_explicit(cq_head_p, memory_order_relaxed);
                uint32_t c_tail = atomic_load_explicit(cq_tail_p, memory_order_acquire);
                uint32_t avail  = zc_uring_ring_used(c_head, c_tail);

                if (avail == 0u) {
                    int wr = zc_uring_wait_cqes(u, chunk_rem, &syscalls_used);
                    if (wr < 0) {
                        status = ZC_URING_ERR_SYSCALL;
                        break;
                    }
                    continue;
                }

                while (avail > 0u && chunk_rem > 0u) {
                    struct io_uring_cqe cqe;
                    uint32_t cqe_idx = zc_uring_ring_index(c_head, u->cq_mask);
                    zc_uring_read_cqe(u, cqe_idx, &cqe);
                    c_head++;
                    avail--;

                    uint32_t tag  = zc_uring_user_data_tag(cqe.user_data);
                    uint32_t slot = zc_uring_user_data_slot(cqe.user_data);
                    if (slot >= ZC_URING_MAX_BATCH) {
                        continue;
                    }
                    uint64_t bit = UINT64_C(1) << slot;
                    if (tag == ZC_URING_TAG_RX && (chunk_mask & bit) != 0u) {
                        chunk_mask &= ~bit;
                        chunk_rem--;
                        if (u->states[slot] == ZC_URING_IN_FLIGHT) {
                            if (cqe.res >= 0) {
                                uint32_t plen = ((uint32_t)cqe.res > ZC_URING_MAX_PKT_BYTES)
                                                    ? ZC_URING_MAX_PKT_BYTES
                                                    : (uint32_t)cqe.res;
                                u->pkt_lens[slot]  = plen;
                                u->addr_lens[slot] = u->msgs[slot].msg_namelen;
                                u->states[slot]    = ZC_URING_COMPLETED;
                                u->in_flight--;
                                if (out_slots != NULL) {
                                    out_slots[recvd] = slot;
                                }
                                if (out_lens != NULL) {
                                    out_lens[recvd] = plen;
                                }
                                recvd++;
                            } else {
                                u->pkt_lens[slot]  = 0u;
                                u->addr_lens[slot] = 0;
                                u->states[slot]    = ZC_URING_IDLE;
                                u->in_flight--;
                                if (cqe.res == -EAGAIN || cqe.res == -EWOULDBLOCK) {
                                    saw_eagain = true;
                                } else {
                                    status = ZC_URING_ERR_SYSCALL;
                                }
                            }
                        }
                    } else if (tag == ZC_URING_TAG_TX &&
                               (u->async_tx_inflight_mask & bit) != 0u) {
                        zc_uring_reap_async_tx_cqe(u, slot, cqe.res);
                    }
                }
                atomic_store_explicit(cq_head_p, c_head, memory_order_release);
            }

            offset += sub_u;
            if (status != ZC_URING_OK) {
                break;
            }
        }

        /* Safely return ONLY unsubmitted chosen slots (k >= submitted_end) to IDLE.
         * Never roll back a kernel-submitted slot whose CQE has not been reaped! */
        for (uint32_t k = submitted_end; k < n_chosen; ++k) {
            uint32_t slot = chosen_slots[k];
            if (u->states[slot] == ZC_URING_IN_FLIGHT) {
                u->pkt_lens[slot]  = 0u;
                u->addr_lens[slot] = 0;
                u->states[slot]    = ZC_URING_IDLE;
                u->in_flight--;
            }
        }

        u->rx_syscalls += syscalls_used;
        u->rx_packets  += recvd;
        if (out_recvd != NULL) {
            *out_recvd = recvd;
        }
        if (out_syscalls != NULL) {
            *out_syscalls = syscalls_used;
        }
        return status;
    }
#endif /* ZC_URING_COMPILE_NATIVE */

    /* Graceful fallback path: Linux recvmmsg() or portable POSIX/Winsock2 recvfrom(). */
#if ZC_URING_HAVE_MMSG
    for (uint32_t k = 0u; k < n_chosen; ++k) {
        uint32_t slot = chosen_slots[k];
        memset(&u->fb_msgs[k], 0, sizeof(u->fb_msgs[k]));
        u->fb_msgs[k].msg_hdr = u->msgs[slot];
    }

    int r;
    do {
        r = recvmmsg(sock_fd, u->fb_msgs, (unsigned int)n_chosen, MSG_DONTWAIT, NULL);
    } while (r < 0 && errno == EINTR);
    syscalls_used = 1u;

    if (r > 0) {
        recvd = (uint32_t)r;
        if (recvd > n_chosen) {
            recvd = n_chosen;
        }
        for (uint32_t k = 0u; k < recvd; ++k) {
            uint32_t slot = chosen_slots[k];
            uint32_t mlen = (uint32_t)u->fb_msgs[k].msg_len;
            uint32_t plen = (mlen > ZC_URING_MAX_PKT_BYTES) ? ZC_URING_MAX_PKT_BYTES : mlen;
            u->pkt_lens[slot]  = plen;
            u->addr_lens[slot] = u->fb_msgs[k].msg_hdr.msg_namelen;
            u->states[slot]    = ZC_URING_COMPLETED;
            u->in_flight--;
            if (out_slots != NULL) {
                out_slots[k] = slot;
            }
            if (out_lens != NULL) {
                out_lens[k] = plen;
            }
        }
    } else if (r < 0 && errno != EAGAIN && errno != EWOULDBLOCK) {
        status = ZC_URING_ERR_SYSCALL;
    }
#else
    for (uint32_t k = 0u; k < n_chosen; ++k) {
        uint32_t slot = chosen_slots[k];
        socklen_t from_len = (socklen_t)sizeof(u->addrs[slot]);
#ifdef _WIN32
        fd_set rfds;
        struct timeval tv;
        FD_ZERO(&rfds);
        FD_SET((SOCKET)sock_fd, &rfds);
        tv.tv_sec  = 0;
        tv.tv_usec = 0;
        int ready = select(0, &rfds, NULL, NULL, &tv);
        if (ready == 0) {
            if (k == 0u) {
                syscalls_used++;
            }
            break;
        }
        if (ready < 0) {
            syscalls_used++;
            status = ZC_URING_ERR_SYSCALL;
            break;
        }
        int r = recvfrom((SOCKET)sock_fd,
                         (char *)u->pkts[slot],
                         (int)ZC_URING_MAX_PKT_BYTES,
                         0,
                         (struct sockaddr *)&u->addrs[slot],
                         &from_len);
        syscalls_used++;
        if (r < 0) {
            if (WSAGetLastError() != WSAEWOULDBLOCK) {
                status = ZC_URING_ERR_SYSCALL;
            }
            break;
        }
#else
        ssize_t r;
        do {
            r = recvfrom(sock_fd,
                         u->pkts[slot],
                         ZC_URING_MAX_PKT_BYTES,
                         MSG_DONTWAIT,
                         (struct sockaddr *)&u->addrs[slot],
                         &from_len);
        } while (r < 0 && errno == EINTR);
        syscalls_used++;
        if (r < 0) {
            if (errno != EAGAIN && errno != EWOULDBLOCK) {
                status = ZC_URING_ERR_SYSCALL;
            }
            break;
        }
#endif
        uint32_t plen = ((size_t)r > ZC_URING_MAX_PKT_BYTES)
                            ? ZC_URING_MAX_PKT_BYTES
                            : (uint32_t)r;
        u->pkt_lens[slot]  = plen;
        u->addr_lens[slot] = from_len;
        u->states[slot]    = ZC_URING_COMPLETED;
        u->in_flight--;
        if (out_slots != NULL) {
            out_slots[recvd] = slot;
        }
        if (out_lens != NULL) {
            out_lens[recvd] = plen;
        }
        recvd++;
    }
#endif

    /* Return unused chosen slots from IN_FLIGHT -> IDLE so in_flight stays exact. */
    for (uint32_t k = 0u; k < n_chosen; ++k) {
        uint32_t slot = chosen_slots[k];
        if (u->states[slot] == ZC_URING_IN_FLIGHT) {
            u->pkt_lens[slot]  = 0u;
            u->addr_lens[slot] = 0;
            u->states[slot]    = ZC_URING_IDLE;
            u->in_flight--;
        }
    }

    u->rx_syscalls += syscalls_used;
    u->rx_packets  += recvd;
    if (out_recvd != NULL) {
        *out_recvd = recvd;
    }
    if (out_syscalls != NULL) {
        *out_syscalls = syscalls_used;
    }
    return status;
}

static inline ZcUringStatus zc_uring_recv_batch(
    ZcIoUring *u,
    int        sock_fd,
    uint32_t   max_pkts,
    uint32_t  *out_slots,
    uint32_t  *out_lens,
    uint32_t  *out_recvd,
    uint64_t  *out_syscalls
) {
    return zc_uring_recv_batch_ex(u, sock_fd, max_pkts, out_slots, out_lens, out_recvd, out_syscalls, false);
}

static inline ZcUringStatus zc_uring_recv_batch_plain(
    ZcIoUring *u,
    int        sock_fd,
    uint32_t   max_pkts,
    uint32_t  *out_slots,
    uint32_t  *out_lens,
    uint32_t  *out_recvd,
    uint64_t  *out_syscalls
) {
    return zc_uring_recv_batch_ex(u, sock_fd, max_pkts, out_slots, out_lens, out_recvd, out_syscalls, true);
}

/* =========================================================================
 * 8. Real Async Split Submit / Reap Helpers (Native io_uring)
 * ========================================================================= */

#if ZC_URING_COMPILE_NATIVE

/**
 * Submit all STAGED slots as real asynchronous IORING_OP_SENDMSG SQEs WITHOUT
 * waiting for completions (leaves submitted slots genuinely IN_FLIGHT until
 * `zc_uring_wait_tx_completions` reaps their CQEs).
 */
static inline ZcUringStatus zc_uring_submit_tx_async(
    ZcIoUring *u,
    int        sock_fd,
    uint32_t  *out_submitted,
    uint64_t  *out_syscalls
) {
    uint32_t staged_slots[ZC_URING_MAX_BATCH];
    uint32_t n_staged      = 0u;
    uint64_t syscalls_used = 0u;

    if (out_submitted != NULL) {
        *out_submitted = 0u;
    }
    if (out_syscalls != NULL) {
        *out_syscalls = 0u;
    }
    if (u == NULL || sock_fd < 0 || !u->using_io_uring) {
        return ZC_URING_ERR_INVALID_ARG;
    }
    if (!u->open) {
        return ZC_URING_ERR_CLOSED;
    }

    _Atomic uint32_t *sq_head_p = zc_uring_atomic_u32_at(u->sq_ring, u->sq_off_head);
    _Atomic uint32_t *sq_tail_p = zc_uring_atomic_u32_at(u->sq_ring, u->sq_off_tail);
    uint32_t sq_tail = atomic_load_explicit(sq_tail_p, memory_order_relaxed);
    uint32_t sq_head = atomic_load_explicit(sq_head_p, memory_order_acquire);
    uint32_t sq_free = zc_uring_ring_free(sq_head, sq_tail, u->sq_entries);

    uint32_t staged_avail = zc_uring_count_staged(u);
    if (staged_avail == 0u) {
        return ZC_URING_OK;
    }
    if (staged_avail > sq_free) {
        return ZC_URING_ERR_SYSCALL;
    }

    ZcUringStatus st = zc_uring_mark_staged_in_flight(u, staged_slots, &n_staged);
    if (st != ZC_URING_OK) {
        return st;
    }

    uint32_t sq_tail_before = sq_tail;
    int fixed_fd_idx = zc_uring_find_registered_file(u, sock_fd);
    for (uint32_t k = 0u; k < n_staged; ++k) {
        uint32_t slot   = staged_slots[k];
        uint32_t sq_idx = zc_uring_ring_index(sq_tail, u->sq_mask);

        u->iovs[slot].iov_base = u->pkts[slot];
        u->iovs[slot].iov_len  = (size_t)u->pkt_lens[slot];
        memset(&u->msgs[slot], 0, sizeof(u->msgs[slot]));
        u->msgs[slot].msg_name    = (u->addr_lens[slot] > 0) ? (void *)&u->addrs[slot] : NULL;
        u->msgs[slot].msg_namelen = u->addr_lens[slot];
        u->msgs[slot].msg_iov     = &u->iovs[slot];
        u->msgs[slot].msg_iovlen  = 1u;

        struct io_uring_sqe sqe;
        memset(&sqe, 0, sizeof(sqe));
        sqe.opcode    = IORING_OP_SENDMSG;
#if ZC_URING_HAVE_FIXED_FILES
        if (fixed_fd_idx >= 0) {
            sqe.flags |= IOSQE_FIXED_FILE;
            sqe.fd     = fixed_fd_idx;
        } else {
            sqe.fd     = sock_fd;
        }
#else
        (void)fixed_fd_idx;
        sqe.fd        = sock_fd;
#endif
        sqe.addr      = (__u64)(uintptr_t)&u->msgs[slot];
        sqe.len       = 1u;
        sqe.msg_flags = 0u;
        sqe.user_data = zc_uring_make_user_data(ZC_URING_TAG_TX, slot);

        zc_uring_write_sqe(u, sq_idx, &sqe);
        zc_uring_write_sq_array(u, sq_idx, sq_idx);
        sq_tail++;
    }

    atomic_store_explicit(sq_tail_p, sq_tail, memory_order_release);

    uint32_t submitted_total = 0u;
    ZcUringStatus ret_status = ZC_URING_OK;

    if (!u->sqpoll_active) {
        while (submitted_total < n_staged) {
            uint32_t rem = n_staged - submitted_total;
            int ret = zc_uring_sys_enter(u->ring_fd, rem, 0u, 0u);
            if (ret < 0 && errno == EINTR) {
                uint32_t cur_head = atomic_load_explicit(sq_head_p, memory_order_acquire);
                uint32_t pending  = zc_uring_ring_used(cur_head, sq_tail);
                submitted_total   = (pending <= n_staged) ? (n_staged - pending) : n_staged;
                continue;
            }
            syscalls_used++;
            if (ret <= 0) {
                ret_status = ZC_URING_ERR_SYSCALL;
                break;
            }
            submitted_total += (uint32_t)ret;
            if (submitted_total > n_staged) {
                submitted_total = n_staged;
            }
        }
        if (submitted_total == 0u) {
            uint32_t cur_head = atomic_load_explicit(sq_head_p, memory_order_acquire);
            if (cur_head == sq_tail_before) {
                atomic_store_explicit(sq_tail_p, sq_tail_before, memory_order_release);
            }
        }
    } else {
        submitted_total = n_staged;
        atomic_thread_fence(memory_order_seq_cst);
        _Atomic uint32_t *sq_flags_p = zc_uring_atomic_u32_at(u->sq_ring, u->sq_off_flags);
        if ((atomic_load_explicit(sq_flags_p, memory_order_relaxed) &
             IORING_SQ_NEED_WAKEUP) != 0u) {
            int ret;
            do {
                ret = zc_uring_sys_enter(u->ring_fd, 0u, 0u, IORING_ENTER_SQ_WAKEUP);
            } while (ret < 0 && errno == EINTR);
            syscalls_used++;
            if (ret < 0) {
                ret_status = ZC_URING_ERR_SYSCALL;
            }
        }
    }

    for (uint32_t k = 0u; k < submitted_total; ++k) {
        uint64_t bit = UINT64_C(1) << staged_slots[k];
        u->async_tx_inflight_mask  |= bit;
        u->async_tx_early_ok_mask  &= ~bit;
        u->async_tx_early_err_mask &= ~bit;
    }
    for (uint32_t k = submitted_total; k < n_staged; ++k) {
        uint32_t slot = staged_slots[k];
        if (u->states[slot] == ZC_URING_IN_FLIGHT) {
            u->states[slot] = ZC_URING_STAGED;
            u->in_flight--;
        }
    }

    u->tx_syscalls += syscalls_used;
    if (out_submitted != NULL) {
        *out_submitted = submitted_total;
    }
    if (out_syscalls != NULL) {
        *out_syscalls = syscalls_used;
    }
    return ret_status;
}

/**
 * Reap `expected` asynchronous TX CQEs previously submitted with
 * `zc_uring_submit_tx_async`, transitioning IN_FLIGHT -> COMPLETED.
 * Returns `ZC_URING_ERR_INVALID_ARG` if `expected` exceeds the number of
 * unclaimed async TX submissions (preventing infinite deadlock).
 */
static inline ZcUringStatus zc_uring_wait_tx_completions(
    ZcIoUring *u,
    uint32_t   expected,
    uint32_t  *out_completed,
    uint64_t  *out_syscalls
) {
    uint32_t reaped        = 0u;
    uint32_t completed     = 0u;
    uint64_t syscalls_used = 0u;
    ZcUringStatus status   = ZC_URING_OK;

    if (out_completed != NULL) {
        *out_completed = 0u;
    }
    if (out_syscalls != NULL) {
        *out_syscalls = 0u;
    }
    if (u == NULL || !u->using_io_uring) {
        return ZC_URING_ERR_INVALID_ARG;
    }
    if (!u->open) {
        return ZC_URING_ERR_CLOSED;
    }
    if (expected == 0u) {
        return ZC_URING_OK;
    }

    uint32_t avail_total = zc_uring_popcount_u64(u->async_tx_inflight_mask) +
                           zc_uring_popcount_u64(u->async_tx_early_ok_mask) +
                           zc_uring_popcount_u64(u->async_tx_early_err_mask);
    if (expected > avail_total) {
        return ZC_URING_ERR_INVALID_ARG;
    }

    /* Claim any async TX completions already reaped by interleaved sync calls. */
    while (reaped < expected && u->async_tx_early_ok_mask != 0u) {
        u->async_tx_early_ok_mask &= (u->async_tx_early_ok_mask - UINT64_C(1));
        completed++;
        reaped++;
    }
    while (reaped < expected && u->async_tx_early_err_mask != 0u) {
        u->async_tx_early_err_mask &= (u->async_tx_early_err_mask - UINT64_C(1));
        status = ZC_URING_ERR_SYSCALL;
        reaped++;
    }

    _Atomic uint32_t *cq_head_p = zc_uring_atomic_u32_at(u->cq_ring, u->cq_off_head);
    _Atomic uint32_t *cq_tail_p = zc_uring_atomic_u32_at(u->cq_ring, u->cq_off_tail);

    while (reaped < expected) {
        uint32_t c_head = atomic_load_explicit(cq_head_p, memory_order_relaxed);
        uint32_t c_tail = atomic_load_explicit(cq_tail_p, memory_order_acquire);
        uint32_t avail  = zc_uring_ring_used(c_head, c_tail);

        if (avail == 0u) {
            int wr = zc_uring_wait_cqes(u, expected - reaped, &syscalls_used);
            if (wr < 0) {
                status = ZC_URING_ERR_SYSCALL;
                break;
            }
            continue;
        }

        while (avail > 0u && reaped < expected) {
            struct io_uring_cqe cqe;
            uint32_t cqe_idx = zc_uring_ring_index(c_head, u->cq_mask);
            zc_uring_read_cqe(u, cqe_idx, &cqe);
            c_head++;
            avail--;

            uint32_t tag  = zc_uring_user_data_tag(cqe.user_data);
            uint32_t slot = zc_uring_user_data_slot(cqe.user_data);
            if (tag == ZC_URING_TAG_TX && slot < ZC_URING_MAX_BATCH) {
                uint64_t bit = UINT64_C(1) << slot;
                if ((u->async_tx_inflight_mask & bit) != 0u) {
                    u->async_tx_inflight_mask &= ~bit;
                    reaped++;
                    if (u->states[slot] == ZC_URING_IN_FLIGHT) {
                        if (cqe.res >= 0) {
                            u->states[slot] = ZC_URING_COMPLETED;
                            u->in_flight--;
                            u->tx_packets++;
                            completed++;
                        } else {
                            u->states[slot] = ZC_URING_STAGED;
                            u->in_flight--;
                            status = ZC_URING_ERR_SYSCALL;
                        }
                    }
                }
            }
        }
        atomic_store_explicit(cq_head_p, c_head, memory_order_release);
    }

    u->tx_syscalls += syscalls_used;
    if (out_completed != NULL) {
        *out_completed = completed;
    }
    if (out_syscalls != NULL) {
        *out_syscalls = syscalls_used;
    }
    return status;
}

#endif /* ZC_URING_COMPILE_NATIVE */

/* =========================================================================
 * 9. Wave 2: IORING_SETUP_DEFER_TASKRUN, SEND_ZC 2-CQE Lifecycle Tracker &
 *            Fixed Pre-Registered Buffer Pool (Conviva Zero-Alloc Pattern)
 * ========================================================================= */

/**
 * Extended zero-malloc ring initializer supporting `ZC_URING_FLAG_SQPOLL` and
 * `ZC_URING_FLAG_DEFER_TASKRUN` (`IORING_SETUP_SINGLE_ISSUER | IORING_SETUP_DEFER_TASKRUN`).
 * Transparently falls back to standard `zc_uring_init` when the kernel rejects
 * `DEFER_TASKRUN` or on non-Linux/fallback targets.
 */
static inline ZcUringStatus zc_uring_init_ex(
    ZcIoUring *u,
    uint32_t   entries,
    uint32_t   flags
) {
    bool try_sqpoll = ((flags & ZC_URING_FLAG_SQPOLL) != 0u);
    bool try_defer  = ((flags & ZC_URING_FLAG_DEFER_TASKRUN) != 0u);
    if (u == NULL || entries == 0u) {
        return ZC_URING_ERR_INVALID_ARG;
    }

#if ZC_URING_COMPILE_NATIVE && ZC_URING_HAVE_DEFER_TASKRUN
    if (try_defer && !try_sqpoll) {
        ZcUringStatus base_st = zc_uring_init(u, entries, false);
        if (base_st != ZC_URING_OK || !u->using_io_uring) {
            return base_st;
        }
        /* Probe kernel support for SINGLE_ISSUER | DEFER_TASKRUN via a lightweight ring. */
        struct io_uring_params dp;
        memset(&dp, 0, sizeof(dp));
        dp.flags = IORING_SETUP_SINGLE_ISSUER | IORING_SETUP_DEFER_TASKRUN;
        int dfd = zc_uring_sys_setup(entries, &dp);
        if (dfd >= 0) {
            /* Replace default ring with the DEFER_TASKRUN ring cleanly. */
            zc_uring_unmap_kernel_resources(u);
            size_t sring_sz = (size_t)dp.sq_off.array + (size_t)dp.sq_entries * sizeof(uint32_t);
            size_t cring_sz = (size_t)dp.cq_off.cqes  + (size_t)dp.cq_entries * sizeof(struct io_uring_cqe);
            bool single_mmap = ((dp.features & IORING_FEAT_SINGLE_MMAP) != 0u);
            if (single_mmap) {
                if (cring_sz > sring_sz) {
                    sring_sz = cring_sz;
                }
                cring_sz = sring_sz;
            }
            size_t sqes_sz = (size_t)dp.sq_entries * sizeof(struct io_uring_sqe);
            int map_flags = MAP_SHARED;
#ifdef MAP_POPULATE
            map_flags |= MAP_POPULATE;
#endif
            void *sq_ptr = mmap(NULL, sring_sz, PROT_READ | PROT_WRITE, map_flags, dfd,
                                (off_t)IORING_OFF_SQ_RING);
            void *cq_ptr = single_mmap ? sq_ptr : mmap(NULL, cring_sz, PROT_READ | PROT_WRITE, map_flags, dfd,
                                                       (off_t)IORING_OFF_CQ_RING);
            void *sqes_ptr = mmap(NULL, sqes_sz, PROT_READ | PROT_WRITE, map_flags, dfd,
                                  (off_t)IORING_OFF_SQES);
            if (sq_ptr != MAP_FAILED && cq_ptr != MAP_FAILED && sqes_ptr != MAP_FAILED) {
                u->ring_fd              = dfd;
                u->sq_ring              = sq_ptr;
                u->cq_ring              = cq_ptr;
                u->sqes                 = sqes_ptr;
                u->sq_ring_sz           = sring_sz;
                u->cq_ring_sz           = cring_sz;
                u->sqes_sz              = sqes_sz;
                u->single_mmap          = single_mmap;
                u->features             = dp.features;
                u->sq_entries           = zc_uring_read_u32_at(sq_ptr, dp.sq_off.ring_entries);
                u->cq_entries           = zc_uring_read_u32_at(cq_ptr, dp.cq_off.ring_entries);
                u->sq_mask              = zc_uring_read_u32_at(sq_ptr, dp.sq_off.ring_mask);
                u->cq_mask              = zc_uring_read_u32_at(cq_ptr, dp.cq_off.ring_mask);
                u->sq_off_head          = dp.sq_off.head;
                u->sq_off_tail          = dp.sq_off.tail;
                u->sq_off_flags         = dp.sq_off.flags;
                u->sq_off_dropped       = dp.sq_off.dropped;
                u->sq_off_array         = dp.sq_off.array;
                u->cq_off_head          = dp.cq_off.head;
                u->cq_off_tail          = dp.cq_off.tail;
                u->cq_off_overflow      = dp.cq_off.overflow;
                u->cq_off_cqes          = dp.cq_off.cqes;
                u->using_io_uring       = true;
                u->sqpoll_active        = false;
                u->defer_taskrun_active = true;
                u->open                 = true;
                (void)zc_uring_register_buffers(u);
                return ZC_URING_OK;
            }
            if (sqes_ptr != MAP_FAILED) (void)munmap(sqes_ptr, sqes_sz);
            if (!single_mmap && cq_ptr != MAP_FAILED) (void)munmap(cq_ptr, cring_sz);
            if (sq_ptr != MAP_FAILED) (void)munmap(sq_ptr, sring_sz);
            (void)close(dfd);
            return zc_uring_init(u, entries, false);
        }
        return ZC_URING_OK;
    }
#else
    (void)try_defer;
#endif
    return zc_uring_init(u, entries, try_sqpoll);
}

/*
 * IORING_OP_SEND_ZC 2-CQE Lifecycle State Machine (certified in ZcHwFabricV2Cert.lean):
 *   IDLE -> SUBMITTED -> (CQE1 with F_MORE) -> AWAIT_NOTIF -> (CQE2 with F_NOTIF) -> COMPLETE -> IDLE
 *   IDLE -> SUBMITTED -> (CQE1 without F_MORE) -> COMPLETE -> IDLE
 *
 * CRITICAL INVARIANT:
 *   A buffer in SUBMITTED or AWAIT_NOTIF is strictly IN_FLIGHT (NIC DMA may still read it!).
 *   Userspace MUST NOT overwrite, release, or close the buffer until COMPLETE.
 */
typedef enum ZcSendZcState {
    ZC_SENDZC_IDLE        = 0,
    ZC_SENDZC_SUBMITTED   = 1,
    ZC_SENDZC_AWAIT_NOTIF = 2,
    ZC_SENDZC_COMPLETE    = 3
} ZcSendZcState;

typedef struct ZcSendZcSlot {
    ZcSendZcState state;
    uint32_t      buf_idx;
    uint32_t      byte_len;
    int32_t       tx_res;
    bool          cqe1_seen;
    bool          notif_seen;
    uint64_t      submit_seq;
} ZcSendZcSlot;

static inline void zc_sendzc_slot_init(ZcSendZcSlot *s, uint32_t buf_idx) {
    if (s == NULL) {
        return;
    }
    s->state      = ZC_SENDZC_IDLE;
    s->buf_idx    = buf_idx;
    s->byte_len   = 0u;
    s->tx_res     = 0;
    s->cqe1_seen  = false;
    s->notif_seen = false;
    s->submit_seq = 0u;
}

static inline bool zc_sendzc_slot_is_in_flight(const ZcSendZcSlot *s) {
    if (s == NULL) {
        return false;
    }
    return (s->state == ZC_SENDZC_SUBMITTED) || (s->state == ZC_SENDZC_AWAIT_NOTIF);
}

static inline bool zc_sendzc_slot_reusable(const ZcSendZcSlot *s) {
    if (s == NULL) {
        return false;
    }
    return (s->state == ZC_SENDZC_IDLE) || (s->state == ZC_SENDZC_COMPLETE);
}

static inline ZcUringStatus zc_sendzc_slot_submit(
    ZcSendZcSlot *s,
    uint32_t      byte_len,
    uint64_t      submit_seq
) {
    if (s == NULL || byte_len == 0u || byte_len > ZC_URING_MAX_PKT_BYTES) {
        return ZC_URING_ERR_INVALID_ARG;
    }
    if (!zc_sendzc_slot_reusable(s)) {
        return ZC_URING_ERR_SLOT_IN_FLIGHT;
    }
    s->state      = ZC_SENDZC_SUBMITTED;
    s->byte_len   = byte_len;
    s->tx_res     = 0;
    s->cqe1_seen  = false;
    s->notif_seen = false;
    s->submit_seq = submit_seq;
    return ZC_URING_OK;
}

/**
 * Process a CQE belonging to a SEND_ZC slot:
 *   - CQE1 (in SUBMITTED): if `IORING_CQE_F_MORE` is set, transitions to `AWAIT_NOTIF`
 *     (buffer remains IN_FLIGHT!). Otherwise transitions directly to `COMPLETE`.
 *   - CQE2 (in AWAIT_NOTIF): requires `IORING_CQE_F_NOTIF`; transitions to `COMPLETE`.
 */
static inline ZcUringStatus zc_sendzc_slot_on_cqe(
    ZcSendZcSlot *s,
    int32_t       cqe_res,
    uint32_t      cqe_flags
) {
    if (s == NULL) {
        return ZC_URING_ERR_INVALID_ARG;
    }
    if (s->state == ZC_SENDZC_SUBMITTED) {
        if ((cqe_flags & ZC_URING_CQE_F_NOTIF) != 0u) {
            return ZC_URING_ERR_INVALID_ARG;
        }
        s->tx_res    = cqe_res;
        s->cqe1_seen = true;
        if ((cqe_flags & ZC_URING_CQE_F_MORE) != 0u) {
            s->state = ZC_SENDZC_AWAIT_NOTIF;
        } else {
            s->state = ZC_SENDZC_COMPLETE;
        }
        return ZC_URING_OK;
    }
    if (s->state == ZC_SENDZC_AWAIT_NOTIF) {
        if ((cqe_flags & ZC_URING_CQE_F_NOTIF) == 0u) {
            return ZC_URING_ERR_INVALID_ARG;
        }
        s->notif_seen = true;
        s->state      = ZC_SENDZC_COMPLETE;
        return ZC_URING_OK;
    }
    return ZC_URING_ERR_INVALID_ARG;
}

/** Reclaim a SEND_ZC slot back to IDLE (refuses with ERR_SLOT_IN_FLIGHT across CQE1!). */
static inline ZcUringStatus zc_sendzc_slot_reclaim(ZcSendZcSlot *s) {
    if (s == NULL) {
        return ZC_URING_ERR_INVALID_ARG;
    }
    if (zc_sendzc_slot_is_in_flight(s)) {
        return ZC_URING_ERR_SLOT_IN_FLIGHT;
    }
    s->state    = ZC_SENDZC_IDLE;
    s->byte_len = 0u;
    return ZC_URING_OK;
}

/*
 * Fixed Pre-Registered Buffer Pool (Conviva Zero-Alloc Pattern):
 *   Pre-allocates 64 x 1500B cacheline-aligned buffers inline (0 per-read/send malloc),
 *   tracks leased & IN_FLIGHT bitmasks, and pairs every buffer with a `ZcSendZcSlot`
 *   so no buffer can be prematurely recycled before CQE2 (`IORING_CQE_F_NOTIF`).
 */
typedef struct ZcUringFixedBufPool {
    ZC_URING_ALIGNAS(64) uint8_t bufs[ZC_URING_MAX_BATCH][ZC_URING_MAX_PKT_BYTES];
    ZcSendZcSlot                 slots[ZC_URING_MAX_BATCH];
    uint64_t                     leased_mask;
    uint64_t                     inflight_mask;
    uint32_t                     in_flight_count;
    uint64_t                     next_seq;
    uint64_t                     total_leases;
    uint64_t                     premature_reuse_blocks;
    bool                         registered;
} ZcUringFixedBufPool;

static inline void zc_uring_pool_init(ZcUringFixedBufPool *pool) {
    if (pool == NULL) {
        return;
    }
    memset(pool, 0, sizeof(*pool));
    for (uint32_t i = 0u; i < ZC_URING_MAX_BATCH; ++i) {
        zc_sendzc_slot_init(&pool->slots[i], i);
    }
}

static inline ZcUringStatus zc_uring_pool_acquire(
    ZcUringFixedBufPool *pool,
    uint32_t            *out_idx,
    uint8_t            **out_ptr
) {
    if (pool == NULL || out_idx == NULL || out_ptr == NULL) {
        return ZC_URING_ERR_INVALID_ARG;
    }
    uint64_t busy = pool->leased_mask | pool->inflight_mask;
    for (uint32_t i = 0u; i < ZC_URING_MAX_BATCH; ++i) {
        uint64_t bit = UINT64_C(1) << i;
        if ((busy & bit) == 0u && zc_sendzc_slot_reusable(&pool->slots[i])) {
            pool->leased_mask |= bit;
            pool->total_leases += 1u;
            *out_idx = i;
            *out_ptr = pool->bufs[i];
            return ZC_URING_OK;
        }
    }
    return ZC_URING_ERR_SLOT_IN_FLIGHT;
}

static inline ZcUringStatus zc_uring_pool_submit_send_zc(
    ZcUringFixedBufPool *pool,
    uint32_t             idx,
    uint32_t             byte_len
) {
    if (pool == NULL || idx >= ZC_URING_MAX_BATCH) {
        return ZC_URING_ERR_OOB_SLOT;
    }
    uint64_t bit = UINT64_C(1) << idx;
    if ((pool->leased_mask & bit) == 0u) {
        return ZC_URING_ERR_INVALID_ARG;
    }
    pool->next_seq += 1u;
    ZcUringStatus st = zc_sendzc_slot_submit(&pool->slots[idx], byte_len, pool->next_seq);
    if (st != ZC_URING_OK) {
        pool->premature_reuse_blocks += 1u;
        return st;
    }
    pool->inflight_mask |= bit;
    pool->in_flight_count += 1u;
    return ZC_URING_OK;
}

static inline ZcUringStatus zc_uring_pool_on_cqe(
    ZcUringFixedBufPool *pool,
    uint32_t             idx,
    int32_t              cqe_res,
    uint32_t             cqe_flags
) {
    if (pool == NULL || idx >= ZC_URING_MAX_BATCH) {
        return ZC_URING_ERR_OOB_SLOT;
    }
    bool was_in_flight = zc_sendzc_slot_is_in_flight(&pool->slots[idx]);
    ZcUringStatus st = zc_sendzc_slot_on_cqe(&pool->slots[idx], cqe_res, cqe_flags);
    if (st != ZC_URING_OK) {
        return st;
    }
    bool now_in_flight = zc_sendzc_slot_is_in_flight(&pool->slots[idx]);
    if (was_in_flight && !now_in_flight) {
        uint64_t bit = UINT64_C(1) << idx;
        pool->inflight_mask &= ~bit;
        if (pool->in_flight_count > 0u) {
            pool->in_flight_count -= 1u;
        }
    }
    return ZC_URING_OK;
}

/**
 * Release a fixed buffer back to the pool. Strictly refuses (`ZC_URING_ERR_SLOT_IN_FLIGHT`)
 * if the slot is still SUBMITTED or AWAIT_NOTIF (preventing premature DMA buffer overwrite!).
 */
static inline ZcUringStatus zc_uring_pool_release(
    ZcUringFixedBufPool *pool,
    uint32_t             idx
) {
    if (pool == NULL || idx >= ZC_URING_MAX_BATCH) {
        return ZC_URING_ERR_OOB_SLOT;
    }
    if (zc_sendzc_slot_is_in_flight(&pool->slots[idx])) {
        pool->premature_reuse_blocks += 1u;
        return ZC_URING_ERR_SLOT_IN_FLIGHT;
    }
    ZcUringStatus st = zc_sendzc_slot_reclaim(&pool->slots[idx]);
    if (st != ZC_URING_OK) {
        return st;
    }
    uint64_t bit = UINT64_C(1) << idx;
    pool->leased_mask &= ~bit;
    return ZC_URING_OK;
}

static inline bool zc_uring_pool_can_close(const ZcUringFixedBufPool *pool) {
    if (pool == NULL) {
        return true;
    }
    return (pool->in_flight_count == 0u) && (pool->inflight_mask == 0u);
}

static inline bool zc_uring_pool_verify_invariant(const ZcUringFixedBufPool *pool) {
    if (pool == NULL) {
        return false;
    }
    uint32_t cnt = 0u;
    for (uint32_t i = 0u; i < ZC_URING_MAX_BATCH; ++i) {
        uint64_t bit = UINT64_C(1) << i;
        bool slot_inf = zc_sendzc_slot_is_in_flight(&pool->slots[i]);
        bool mask_inf = ((pool->inflight_mask & bit) != 0u);
        if (slot_inf != mask_inf) {
            return false;
        }
        if (slot_inf) {
            cnt += 1u;
        }
    }
    return (cnt == pool->in_flight_count) && (cnt == zc_uring_popcount_u64(pool->inflight_mask));
}

#endif /* ZCVID_IO_URING_H */
