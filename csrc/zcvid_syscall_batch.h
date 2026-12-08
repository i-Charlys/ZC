/*
 * zcvid_syscall_batch.h - Batched Vectorized UDP (sendmmsg / recvmmsg) &
 * Structured Zero-Heap-Allocation Submission/Completion I/O Ring
 *
 * Strictly ISO C11 header-only implementation:
 *   - ZERO dynamic heap allocation (no stdlib allocator calls anywhere)
 *   - ZERO raw pointer punning inside uint8_t[] buffers (memcpy only)
 *   - Mirrors `lean4/ZcvidStructuredIoRing.lean` 1-to-1:
 *       * Linear slot state machine: IDLE -> STAGED -> IN_FLIGHT -> COMPLETED
 *       * Invariant: ring->in_flight == count(slot_state[i] == ZC_IO_IN_FLIGHT)
 *       * Userspace write/reclaim guard: only IDLE or COMPLETED slots writable
 *       * Structured close guard: refuses close if in_flight != 0
 *   - Real Linux sendmmsg() / recvmmsg() vectorized syscalls with portable
 *     POSIX / Winsock2 fallback.
 *
 * NOTE on Linux: include this header before system headers (or define
 * _GNU_SOURCE before the first #include) so glibc exposes sendmmsg/recvmmsg
 * and syscall(SYS_io_uring_setup).
 */

#ifndef ZCVID_SYSCALL_BATCH_H
#define ZCVID_SYSCALL_BATCH_H

#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif

#ifdef __cplusplus
#include <cstddef>
#include <cstdint>
#include <cstring>
#else
#include <stdalign.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>
#endif

#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <winsock2.h>
#include <ws2tcpip.h>
typedef SOCKET zc_io_sock_t;
#define ZC_IO_SOCK_INVALID INVALID_SOCKET
#else
#include <errno.h>
#include <netinet/in.h>
#include <sys/socket.h>
#include <sys/types.h>
#include <unistd.h>
#if defined(__linux__)
#include <sys/syscall.h>
#endif
typedef int zc_io_sock_t;
#define ZC_IO_SOCK_INVALID (-1)
#endif

/* Feature-gate Linux sendmmsg/recvmmsg and SYS_io_uring_setup safely so that
 * even if a caller included system headers before this header without defining
 * _GNU_SOURCE, compilation still succeeds via the portable POSIX fallback. */
#if defined(__linux__) && !defined(ZC_IO_FORCE_POSIX_FALLBACK) && \
    (!defined(__GLIBC__) || defined(__USE_GNU))
#define ZC_IO_HAVE_MMSG 1
#else
#define ZC_IO_HAVE_MMSG 0
#endif

#if defined(__linux__) && defined(SYS_io_uring_setup) && \
    (!defined(__GLIBC__) || defined(__USE_MISC))
#define ZC_IO_HAVE_IO_URING_PROBE 1
#else
#define ZC_IO_HAVE_IO_URING_PROBE 0
#endif

#ifdef __cplusplus
#define ZC_IO_ALIGNAS(n)          alignas(n)
#define ZC_IO_ALIGNOF(t)          alignof(t)
#define ZC_IO_STATIC_ASSERT(c, m) static_assert(c, m)
#else
#define ZC_IO_ALIGNAS(n)          _Alignas(n)
#define ZC_IO_ALIGNOF(t)          _Alignof(t)
#define ZC_IO_STATIC_ASSERT(c, m) _Static_assert(c, m)
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * 1. Capacity Constants, Slot States & Status Codes
 * ========================================================================= */

#define ZC_IO_MAX_BATCH     64u
#define ZC_IO_MAX_PKT_BYTES 1500u

typedef enum ZcIoSlotState {
    ZC_IO_IDLE      = 0,
    ZC_IO_STAGED    = 1,
    ZC_IO_IN_FLIGHT = 2,
    ZC_IO_COMPLETED = 3
} ZcIoSlotState;

typedef enum ZcIoStatus {
    ZC_IO_OK                 =  0,
    ZC_IO_ERR_INVALID_ARG    = -1,
    ZC_IO_ERR_CLOSED         = -2,
    ZC_IO_ERR_OOB_SLOT       = -3,
    ZC_IO_ERR_PKT_TOO_LARGE  = -4,
    ZC_IO_ERR_SLOT_IN_FLIGHT = -5,
    ZC_IO_ERR_SLOT_STAGED    = -6,
    ZC_IO_ERR_IN_FLIGHT_OPEN = -7,
    ZC_IO_ERR_SYSCALL        = -8
} ZcIoStatus;

typedef enum ZcIoUringProbeStatus {
    ZC_IO_URING_AVAILABLE            = 0,
    ZC_IO_URING_UNSUPPORTED_PLATFORM = 1,
    ZC_IO_URING_ENOSYS               = 2,
    ZC_IO_URING_DISABLED             = 3,
    ZC_IO_URING_OTHER_ERR            = 4
} ZcIoUringProbeStatus;

/* =========================================================================
 * 2. Fixed-Capacity Stack/Static Structured I/O Ring
 * ========================================================================= */

typedef struct ZcIoBatchRing {
    ZC_IO_ALIGNAS(64) uint8_t pkts[ZC_IO_MAX_BATCH][ZC_IO_MAX_PKT_BYTES];
    uint16_t                  pkt_lens[ZC_IO_MAX_BATCH];
    ZcIoSlotState             slot_state[ZC_IO_MAX_BATCH];
    uint32_t                  in_flight;
    bool                      region_open;
    uint64_t                  tx_syscalls;
    uint64_t                  tx_packets;
    uint64_t                  rx_syscalls;
    uint64_t                  rx_packets;
#if ZC_IO_HAVE_MMSG
    struct iovec              iovs[ZC_IO_MAX_BATCH];
    struct mmsghdr            msgs[ZC_IO_MAX_BATCH];
#endif
} ZcIoBatchRing;

ZC_IO_STATIC_ASSERT(ZC_IO_ALIGNOF(ZcIoBatchRing) >= 64u,
                    "ZcIoBatchRing must maintain at least 64-byte alignment");
ZC_IO_STATIC_ASSERT(ZC_IO_MAX_BATCH == 64u,
                    "ZC_IO_MAX_BATCH must be 64");
ZC_IO_STATIC_ASSERT(ZC_IO_MAX_PKT_BYTES == 1500u,
                    "ZC_IO_MAX_PKT_BYTES must be 1500");

/* =========================================================================
 * 3. Exact Integer Cost & Invariant Helpers (Mirroring Lean 4)
 * ========================================================================= */

/** Exact overflow-safe ceiling division matching Lean `ceilDiv total B`. */
static inline uint64_t zc_io_ceil_div_u64(uint64_t total, uint64_t batch_cap) {
    if (batch_cap == 0u || total == 0u) {
        return 0u;
    }
    return 1u + (total - 1u) / batch_cap;
}

/** Exact scan counting `ZC_IO_IN_FLIGHT` slots (mirrors Lean `countInFlight`). */
static inline uint32_t zc_io_ring_count_in_flight(const ZcIoBatchRing *ring) {
    uint32_t count = 0u;
    if (ring == NULL) {
        return 0u;
    }
    for (uint32_t i = 0u; i < ZC_IO_MAX_BATCH; ++i) {
        if (ring->slot_state[i] == ZC_IO_IN_FLIGHT) {
            count++;
        }
    }
    return count;
}

/** Exact scan counting `ZC_IO_STAGED` slots (mirrors Lean `countStaged`). */
static inline uint32_t zc_io_ring_count_staged(const ZcIoBatchRing *ring) {
    uint32_t count = 0u;
    if (ring == NULL) {
        return 0u;
    }
    for (uint32_t i = 0u; i < ZC_IO_MAX_BATCH; ++i) {
        if (ring->slot_state[i] == ZC_IO_STAGED) {
            count++;
        }
    }
    return count;
}

/** Userspace write/reclaim guard matching Lean `UserspaceWritable`. */
static inline bool zc_io_slot_userspace_writable(ZcIoSlotState st) {
    return (st == ZC_IO_IDLE) || (st == ZC_IO_COMPLETED);
}

/* =========================================================================
 * 4. Linear Ring Lifecycle & State-Machine API
 * ========================================================================= */

/** Initialize a fixed-capacity I/O ring bound to the current lexical region. */
static inline ZcIoStatus zc_io_ring_init(ZcIoBatchRing *ring) {
    if (ring == NULL) {
        return ZC_IO_ERR_INVALID_ARG;
    }
    for (uint32_t i = 0u; i < ZC_IO_MAX_BATCH; ++i) {
        ring->pkt_lens[i]   = 0u;
        ring->slot_state[i] = ZC_IO_IDLE;
    }
    ring->in_flight   = 0u;
    ring->region_open = true;
    ring->tx_syscalls = 0u;
    ring->tx_packets  = 0u;
    ring->rx_syscalls = 0u;
    ring->rx_packets  = 0u;
    return ZC_IO_OK;
}

/** Stage a TX packet payload into `slot` (rejects IN_FLIGHT and STAGED slots). */
static inline ZcIoStatus zc_io_ring_stage_tx(
    ZcIoBatchRing *ring,
    uint32_t       slot,
    const uint8_t *data,
    size_t         len
) {
    if (ring == NULL) {
        return ZC_IO_ERR_INVALID_ARG;
    }
    if (!ring->region_open) {
        return ZC_IO_ERR_CLOSED;
    }
    if (slot >= ZC_IO_MAX_BATCH) {
        return ZC_IO_ERR_OOB_SLOT;
    }
    if (len > ZC_IO_MAX_PKT_BYTES) {
        return ZC_IO_ERR_PKT_TOO_LARGE;
    }
    if (len > 0u && data == NULL) {
        return ZC_IO_ERR_INVALID_ARG;
    }
    if (ring->slot_state[slot] == ZC_IO_IN_FLIGHT) {
        return ZC_IO_ERR_SLOT_IN_FLIGHT;
    }
    if (ring->slot_state[slot] == ZC_IO_STAGED) {
        return ZC_IO_ERR_SLOT_STAGED;
    }
    if (!zc_io_slot_userspace_writable(ring->slot_state[slot])) {
        return ZC_IO_ERR_INVALID_ARG;
    }
    if (len > 0u) {
        memcpy(ring->pkts[slot], data, len);
    }
    ring->pkt_lens[slot]   = (uint16_t)len;
    ring->slot_state[slot] = ZC_IO_STAGED;
    return ZC_IO_OK;
}

/** Transition all STAGED slots -> IN_FLIGHT (mirrors Lean `LegalStep.submitBatch`). */
static inline ZcIoStatus zc_io_ring_begin_submit_staged(
    ZcIoBatchRing *ring,
    uint32_t      *out_slots,
    uint32_t      *out_count
) {
    uint32_t count = 0u;
    if (ring == NULL) {
        return ZC_IO_ERR_INVALID_ARG;
    }
    if (!ring->region_open) {
        return ZC_IO_ERR_CLOSED;
    }
    for (uint32_t i = 0u; i < ZC_IO_MAX_BATCH; ++i) {
        if (ring->slot_state[i] == ZC_IO_STAGED) {
            ring->slot_state[i] = ZC_IO_IN_FLIGHT;
            ring->in_flight++;
            if (out_slots != NULL) {
                out_slots[count] = i;
            }
            count++;
        }
    }
    if (out_count != NULL) {
        *out_count = count;
    }
    return ZC_IO_OK;
}

/** Complete a single IN_FLIGHT slot -> COMPLETED (mirrors Lean `LegalStep.completeOne`). */
static inline ZcIoStatus zc_io_ring_complete_one(
    ZcIoBatchRing *ring,
    uint32_t       slot
) {
    if (ring == NULL) {
        return ZC_IO_ERR_INVALID_ARG;
    }
    if (!ring->region_open) {
        return ZC_IO_ERR_CLOSED;
    }
    if (slot >= ZC_IO_MAX_BATCH) {
        return ZC_IO_ERR_OOB_SLOT;
    }
    if (ring->slot_state[slot] != ZC_IO_IN_FLIGHT || ring->in_flight == 0u) {
        return ZC_IO_ERR_INVALID_ARG;
    }
    ring->slot_state[slot] = ZC_IO_COMPLETED;
    ring->in_flight--;
    return ZC_IO_OK;
}

/** Drain all IN_FLIGHT slots -> COMPLETED (mirrors Lean `LegalStep.completeAll`). */
static inline ZcIoStatus zc_io_ring_complete_all(ZcIoBatchRing *ring) {
    if (ring == NULL) {
        return ZC_IO_ERR_INVALID_ARG;
    }
    if (!ring->region_open) {
        return ZC_IO_ERR_CLOSED;
    }
    for (uint32_t i = 0u; i < ZC_IO_MAX_BATCH; ++i) {
        if (ring->slot_state[i] == ZC_IO_IN_FLIGHT) {
            ring->slot_state[i] = ZC_IO_COMPLETED;
        }
    }
    ring->in_flight = 0u;
    return ZC_IO_OK;
}

/** Reclaim a COMPLETED (or IDLE) slot back to IDLE (mirrors Lean `LegalStep.reclaim`). */
static inline ZcIoStatus zc_io_ring_reclaim_slot(
    ZcIoBatchRing *ring,
    uint32_t       slot
) {
    if (ring == NULL) {
        return ZC_IO_ERR_INVALID_ARG;
    }
    if (!ring->region_open) {
        return ZC_IO_ERR_CLOSED;
    }
    if (slot >= ZC_IO_MAX_BATCH) {
        return ZC_IO_ERR_OOB_SLOT;
    }
    if (ring->slot_state[slot] == ZC_IO_IN_FLIGHT) {
        return ZC_IO_ERR_SLOT_IN_FLIGHT;
    }
    if (ring->slot_state[slot] == ZC_IO_STAGED) {
        return ZC_IO_ERR_SLOT_STAGED;
    }
    if (!zc_io_slot_userspace_writable(ring->slot_state[slot])) {
        return ZC_IO_ERR_INVALID_ARG;
    }
    ring->slot_state[slot] = ZC_IO_IDLE;
    ring->pkt_lens[slot]   = 0u;
    return ZC_IO_OK;
}

/** Close structured lexical I/O region; REFUSES close if any slot is IN_FLIGHT. */
static inline ZcIoStatus zc_io_ring_close(ZcIoBatchRing *ring) {
    if (ring == NULL) {
        return ZC_IO_ERR_INVALID_ARG;
    }
    if (!ring->region_open) {
        return ZC_IO_ERR_CLOSED;
    }
    if (ring->in_flight != 0u || zc_io_ring_count_in_flight(ring) != 0u) {
        return ZC_IO_ERR_IN_FLIGHT_OPEN;
    }
    ring->region_open = false;
    return ZC_IO_OK;
}

/* =========================================================================
 * 5. Real OS Vectorized UDP Syscalls (Linux sendmmsg / recvmmsg + Fallback)
 * ========================================================================= */

/**
 * Submit all currently STAGED slots as a vectorized UDP TX batch.
 * Transitions STAGED -> IN_FLIGHT -> COMPLETED and records exact OS syscalls.
 * On Linux, issues sendmmsg() (up to 64 packets in 1 syscall); on non-Linux
 * POSIX / Winsock2, falls back to sendto().
 */
static inline ZcIoStatus zc_io_ring_submit_tx_batch(
    ZcIoBatchRing         *ring,
    zc_io_sock_t           sock_fd,
    const struct sockaddr *dest_addr,
    socklen_t              addr_len,
    uint32_t              *out_sent,
    uint32_t              *out_syscalls
) {
    uint32_t staged_slots[ZC_IO_MAX_BATCH];
    uint32_t n_staged      = 0u;
    uint32_t sent_total    = 0u;
    uint32_t syscalls_used = 0u;
    struct sockaddr_storage dest_copy;

    if (out_sent != NULL) {
        *out_sent = 0u;
    }
    if (out_syscalls != NULL) {
        *out_syscalls = 0u;
    }
    if (ring == NULL || sock_fd == ZC_IO_SOCK_INVALID) {
        return ZC_IO_ERR_INVALID_ARG;
    }
    if (!ring->region_open) {
        return ZC_IO_ERR_CLOSED;
    }
    if (dest_addr == NULL) {
        if (addr_len != 0) {
            return ZC_IO_ERR_INVALID_ARG;
        }
    } else if (addr_len <= 0 || (size_t)addr_len > sizeof(dest_copy)) {
        return ZC_IO_ERR_INVALID_ARG;
    }

    ZcIoStatus st = zc_io_ring_begin_submit_staged(ring, staged_slots, &n_staged);
    if (st != ZC_IO_OK) {
        return st;
    }
    if (n_staged == 0u) {
        return ZC_IO_OK;
    }

    if (dest_addr != NULL) {
        memset(&dest_copy, 0, sizeof(dest_copy));
        memcpy(&dest_copy, dest_addr, (size_t)addr_len);
    }

#if ZC_IO_HAVE_MMSG
    for (uint32_t k = 0u; k < n_staged; ++k) {
        uint32_t slot = staged_slots[k];
        ring->iovs[k].iov_base = ring->pkts[slot];
        ring->iovs[k].iov_len  = ring->pkt_lens[slot];
        memset(&ring->msgs[k], 0, sizeof(ring->msgs[k]));
        ring->msgs[k].msg_hdr.msg_name    = (dest_addr != NULL) ? (void *)&dest_copy : NULL;
        ring->msgs[k].msg_hdr.msg_namelen = (dest_addr != NULL) ? addr_len : 0;
        ring->msgs[k].msg_hdr.msg_iov     = &ring->iovs[k];
        ring->msgs[k].msg_hdr.msg_iovlen  = 1u;
    }

    while (sent_total < n_staged) {
        int r = sendmmsg(sock_fd, &ring->msgs[sent_total],
                         (unsigned int)(n_staged - sent_total), 0);
        if (r < 0) {
            if (errno == EINTR) {
                continue;
            }
            syscalls_used++;
            break;
        }
        syscalls_used++;
        if (r == 0) {
            break;
        }
        uint32_t sent_now = (uint32_t)r;
        if (sent_now > n_staged - sent_total) {
            sent_now = n_staged - sent_total;
        }
        for (uint32_t j = 0u; j < sent_now; ++j) {
            uint32_t slot = staged_slots[sent_total + j];
            ring->slot_state[slot] = ZC_IO_COMPLETED;
            ring->in_flight--;
        }
        sent_total += sent_now;
    }
#else
    const struct sockaddr *sa_ptr =
        (dest_addr != NULL) ? (const struct sockaddr *)&dest_copy : NULL;
    socklen_t sa_len = (dest_addr != NULL) ? addr_len : 0;
    for (uint32_t k = 0u; k < n_staged; ++k) {
        uint32_t slot = staged_slots[k];
#ifdef _WIN32
        int r = sendto(sock_fd,
                       (const char *)ring->pkts[slot],
                       (int)ring->pkt_lens[slot],
                       0,
                       sa_ptr,
                       (int)sa_len);
#else
        ssize_t r;
        do {
            r = sendto(sock_fd,
                       ring->pkts[slot],
                       (size_t)ring->pkt_lens[slot],
                       0,
                       sa_ptr,
                       sa_len);
        } while (r < 0 && errno == EINTR);
#endif
        syscalls_used++;
        if (r < 0) {
            break;
        }
        ring->slot_state[slot] = ZC_IO_COMPLETED;
        ring->in_flight--;
        sent_total++;
    }
#endif

    /* Roll back any unsent slots from IN_FLIGHT -> STAGED so in_flight stays exact. */
    for (uint32_t k = sent_total; k < n_staged; ++k) {
        uint32_t slot = staged_slots[k];
        if (ring->slot_state[slot] == ZC_IO_IN_FLIGHT) {
            ring->slot_state[slot] = ZC_IO_STAGED;
            ring->in_flight--;
        }
    }

    ring->tx_syscalls += syscalls_used;
    ring->tx_packets  += sent_total;
    if (out_sent != NULL) {
        *out_sent = sent_total;
    }
    if (out_syscalls != NULL) {
        *out_syscalls = syscalls_used;
    }
    return (sent_total == n_staged) ? ZC_IO_OK : ZC_IO_ERR_SYSCALL;
}

/**
 * Receive up to `max_pkts` (<= 64) UDP datagrams into any available
 * userspace-writable (`IDLE` or `COMPLETED`) slots of `ring` using a
 * non-blocking vectorized recvmmsg(..., MSG_DONTWAIT, NULL) call on Linux
 * (or portable recvfrom fallback on non-Linux / Winsock2).
 *
 * Scans slot indices in ascending order `0 .. ZC_IO_MAX_BATCH - 1`:
 *   - When slots `0 .. max_pkts - 1` are all writable, selects `0 .. max_pkts - 1`
 *     so packet `k` lands directly in `ring->pkts[k]`.
 *   - When low slots are occupied by `STAGED` or `IN_FLIGHT` TX packets on the
 *     same ring, skips them cleanly and selects higher writable slots without
 *     colliding with or mutating non-writable slots.
 *   - If zero writable slots exist in the ring, returns `ZC_IO_ERR_SLOT_IN_FLIGHT`
 *     (if any slot is `IN_FLIGHT`) or `ZC_IO_ERR_SLOT_STAGED` (if all are `STAGED`).
 *
 * If `out_slots != NULL`, records `out_slots[k]` = chosen ring slot index for
 * each received packet `k in [0, recvd)`.
 * Received slots transition IDLE/COMPLETED -> IN_FLIGHT -> COMPLETED; unused
 * chosen slots transition back to IDLE so `in_flight` returns to its exact pre-call value.
 */
static inline ZcIoStatus zc_io_ring_recv_batch_ex(
    ZcIoBatchRing *ring,
    zc_io_sock_t   sock_fd,
    uint32_t       max_pkts,
    uint32_t      *out_slots,
    uint16_t      *out_lens,
    uint32_t      *out_recvd,
    uint32_t      *out_syscalls
) {
    uint32_t chosen_slots[ZC_IO_MAX_BATCH];
    uint32_t n_chosen      = 0u;
    uint32_t recvd         = 0u;
    uint32_t syscalls_used = 0u;
    bool     saw_in_flight = false;
    bool     saw_staged    = false;
    ZcIoStatus status      = ZC_IO_OK;

    if (out_recvd != NULL) {
        *out_recvd = 0u;
    }
    if (out_syscalls != NULL) {
        *out_syscalls = 0u;
    }
    if (ring == NULL || sock_fd == ZC_IO_SOCK_INVALID ||
        max_pkts == 0u || max_pkts > ZC_IO_MAX_BATCH) {
        return ZC_IO_ERR_INVALID_ARG;
    }
    if (!ring->region_open) {
        return ZC_IO_ERR_CLOSED;
    }

    /* Scan for up to max_pkts userspace-writable (IDLE or COMPLETED) slots. */
    for (uint32_t i = 0u; i < ZC_IO_MAX_BATCH && n_chosen < max_pkts; ++i) {
        if (zc_io_slot_userspace_writable(ring->slot_state[i])) {
            chosen_slots[n_chosen++] = i;
        } else if (ring->slot_state[i] == ZC_IO_IN_FLIGHT) {
            saw_in_flight = true;
        } else if (ring->slot_state[i] == ZC_IO_STAGED) {
            saw_staged = true;
        }
    }
    if (n_chosen == 0u) {
        if (saw_in_flight) {
            return ZC_IO_ERR_SLOT_IN_FLIGHT;
        }
        if (saw_staged) {
            return ZC_IO_ERR_SLOT_STAGED;
        }
        return ZC_IO_ERR_INVALID_ARG;
    }

    /* Hand chosen writable slots to kernel (IN_FLIGHT). */
    for (uint32_t k = 0u; k < n_chosen; ++k) {
        uint32_t slot = chosen_slots[k];
        ring->slot_state[slot] = ZC_IO_IN_FLIGHT;
        ring->in_flight++;
    }

#if ZC_IO_HAVE_MMSG
    for (uint32_t k = 0u; k < n_chosen; ++k) {
        uint32_t slot = chosen_slots[k];
        ring->iovs[k].iov_base = ring->pkts[slot];
        ring->iovs[k].iov_len  = ZC_IO_MAX_PKT_BYTES;
        memset(&ring->msgs[k], 0, sizeof(ring->msgs[k]));
        ring->msgs[k].msg_hdr.msg_iov    = &ring->iovs[k];
        ring->msgs[k].msg_hdr.msg_iovlen = 1u;
    }

    int r;
    do {
        r = recvmmsg(sock_fd, ring->msgs, (unsigned int)n_chosen, MSG_DONTWAIT, NULL);
    } while (r < 0 && errno == EINTR);
    syscalls_used = 1u;

    if (r > 0) {
        recvd = (uint32_t)r;
        if (recvd > n_chosen) {
            recvd = n_chosen;
        }
        for (uint32_t k = 0u; k < recvd; ++k) {
            uint32_t slot = chosen_slots[k];
            unsigned int mlen = ring->msgs[k].msg_len;
            uint16_t plen = (mlen > ZC_IO_MAX_PKT_BYTES)
                                ? (uint16_t)ZC_IO_MAX_PKT_BYTES
                                : (uint16_t)mlen;
            ring->pkt_lens[slot]   = plen;
            ring->slot_state[slot] = ZC_IO_COMPLETED;
            ring->in_flight--;
            if (out_slots != NULL) {
                out_slots[k] = slot;
            }
            if (out_lens != NULL) {
                out_lens[k] = plen;
            }
        }
    } else if (r < 0 && errno != EAGAIN && errno != EWOULDBLOCK) {
        status = ZC_IO_ERR_SYSCALL;
    }
#else
    for (uint32_t k = 0u; k < n_chosen; ++k) {
        uint32_t slot = chosen_slots[k];
#ifdef _WIN32
        /* Winsock2 lacks MSG_DONTWAIT: poll readability with a zero timeout
         * so draining a blocking UDP socket never deadlocks. */
        fd_set rfds;
        struct timeval tv;
        FD_ZERO(&rfds);
        FD_SET(sock_fd, &rfds);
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
            status = ZC_IO_ERR_SYSCALL;
            break;
        }
        int r = recvfrom(sock_fd,
                         (char *)ring->pkts[slot],
                         (int)ZC_IO_MAX_PKT_BYTES,
                         0,
                         NULL,
                         NULL);
        syscalls_used++;
        if (r < 0) {
            int werr = WSAGetLastError();
            if (werr != WSAEWOULDBLOCK) {
                status = ZC_IO_ERR_SYSCALL;
            }
            break;
        }
#else
        ssize_t r;
        do {
            r = recvfrom(sock_fd,
                         ring->pkts[slot],
                         ZC_IO_MAX_PKT_BYTES,
                         MSG_DONTWAIT,
                         NULL,
                         NULL);
        } while (r < 0 && errno == EINTR);
        syscalls_used++;
        if (r < 0) {
            if (errno != EAGAIN && errno != EWOULDBLOCK) {
                status = ZC_IO_ERR_SYSCALL;
            }
            break;
        }
#endif
        uint16_t plen = ((size_t)r > ZC_IO_MAX_PKT_BYTES)
                            ? (uint16_t)ZC_IO_MAX_PKT_BYTES
                            : (uint16_t)r;
        ring->pkt_lens[slot]   = plen;
        ring->slot_state[slot] = ZC_IO_COMPLETED;
        ring->in_flight--;
        if (out_slots != NULL) {
            out_slots[k] = slot;
        }
        if (out_lens != NULL) {
            out_lens[k] = plen;
        }
        recvd++;
    }
#endif

    /* Return unused chosen slots from IN_FLIGHT -> IDLE so in_flight stays exact. */
    for (uint32_t k = recvd; k < n_chosen; ++k) {
        uint32_t slot = chosen_slots[k];
        if (ring->slot_state[slot] == ZC_IO_IN_FLIGHT) {
            ring->pkt_lens[slot]   = 0u;
            ring->slot_state[slot] = ZC_IO_IDLE;
            ring->in_flight--;
        }
    }

    ring->rx_syscalls += syscalls_used;
    ring->rx_packets  += recvd;
    if (out_recvd != NULL) {
        *out_recvd = recvd;
    }
    if (out_syscalls != NULL) {
        *out_syscalls = syscalls_used;
    }
    return status;
}

/**
 * Interleaved single-ring RX helper: selects any available userspace-writable
 * (`IDLE` or `COMPLETED`) slots and reports their indices in `out_slots[0..*out_recvd-1]`.
 */
static inline ZcIoStatus zc_io_ring_recv_batch_any_slots(
    ZcIoBatchRing *ring,
    zc_io_sock_t   sock_fd,
    uint32_t       max_pkts,
    uint32_t      *out_slots,
    uint16_t      *out_lens,
    uint32_t      *out_recvd
) {
    return zc_io_ring_recv_batch_ex(
        ring, sock_fd, max_pkts, out_slots, out_lens, out_recvd, NULL);
}

/**
 * Receive up to `max_pkts` (<= 64) UDP datagrams using any available
 * userspace-writable slots (selecting `0 .. max_pkts - 1` whenever those low
 * slots are writable, preserving 100% compatibility with callers reading
 * `ring->pkts[0 .. recvd - 1]`).
 */
static inline ZcIoStatus zc_io_ring_recv_batch(
    ZcIoBatchRing *ring,
    zc_io_sock_t   sock_fd,
    uint32_t       max_pkts,
    uint16_t      *out_lens,
    uint32_t      *out_recvd,
    uint32_t      *out_syscalls
) {
    return zc_io_ring_recv_batch_ex(
        ring, sock_fd, max_pkts, NULL, out_lens, out_recvd, out_syscalls);
}

/* =========================================================================
 * 6. Clean Optional Linux SYS_io_uring_setup Availability Probe
 * ========================================================================= */

/**
 * Probe whether Linux io_uring (SYS_io_uring_setup) is enabled on this kernel.
 * Never fails the caller if sandboxed or disabled; immediately closes any
 * created probe descriptor so zero kernel resources leak.
 */
static inline ZcIoUringProbeStatus zc_io_probe_io_uring(int *out_errno) {
    if (out_errno != NULL) {
        *out_errno = 0;
    }
#if ZC_IO_HAVE_IO_URING_PROBE
    /* struct io_uring_params is 120 bytes in Linux ABI; 128 zeroed bytes suffices. */
    ZC_IO_ALIGNAS(8) uint8_t params[128];
    memset(params, 0, sizeof(params));
    long fd = syscall(SYS_io_uring_setup, (unsigned long)1u, (void *)params);
    if (fd >= 0) {
        (void)close((int)fd);
        return ZC_IO_URING_AVAILABLE;
    }
    int err = errno;
    if (out_errno != NULL) {
        *out_errno = err;
    }
    if (err == ENOSYS) {
        return ZC_IO_URING_ENOSYS;
    }
    if (err == EPERM || err == EACCES) {
        return ZC_IO_URING_DISABLED;
    }
    return ZC_IO_URING_OTHER_ERR;
#else
    return ZC_IO_URING_UNSUPPORTED_PLATFORM;
#endif
}

static inline const char *zc_io_uring_probe_str(ZcIoUringProbeStatus st) {
    switch (st) {
        case ZC_IO_URING_AVAILABLE:            return "AVAILABLE";
        case ZC_IO_URING_UNSUPPORTED_PLATFORM: return "UNSUPPORTED_PLATFORM";
        case ZC_IO_URING_ENOSYS:               return "ENOSYS";
        case ZC_IO_URING_DISABLED:             return "DISABLED_BY_POLICY";
        case ZC_IO_URING_OTHER_ERR:            return "UNAVAILABLE_ERR";
    }
    return "UNKNOWN";
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_SYSCALL_BATCH_H */
