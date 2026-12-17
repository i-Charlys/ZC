/*
 * zc_net_batch.h - Portable Zero-Malloc Batched UDP & Multi-Socket Poller
 *
 * Strictly ISO C11 header-only runtime:
 *   - ZERO heap allocation (`malloc`/`calloc`/`free` never called): all packet
 *     payloads, iovecs, msghdrs, and sockaddr_storage live inside fixed
 *     _Alignas(64) structs.
 *   - Multi-OS Data Plane:
 *       * Linux:       sendmmsg / recvmmsg (1 syscall per batch) + epoll_wait
 *       * macOS / BSD: sendmsg / recvmsg batching + kqueue / kevent (O(ready))
 *       * Windows:     WSASendTo / WSARecvFrom + WSAPoll
 */

#ifndef ZC_NET_BATCH_H
#define ZC_NET_BATCH_H

#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#elif defined(__APPLE__) && !defined(_DARWIN_C_SOURCE)
#define _DARWIN_C_SOURCE
#endif

#include <stdalign.h>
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
typedef SOCKET zc_net_fd_t;
#define ZC_NET_INVALID_FD INVALID_SOCKET
#else
#include <errno.h>
#include <netinet/in.h>
#include <sys/socket.h>
#include <sys/types.h>
#include <sys/uio.h>
#include <unistd.h>
typedef int zc_net_fd_t;
#define ZC_NET_INVALID_FD (-1)
#if defined(__linux__)
#include <sys/epoll.h>
#elif defined(__APPLE__) || defined(__FreeBSD__) || defined(__OpenBSD__) || defined(__NetBSD__)
#include <sys/event.h>
#include <sys/time.h>
#else
#include <poll.h>
#endif
#endif

#ifdef __cplusplus
extern "C" {
#endif

#ifndef ZC_NET_BATCH_CAP
#define ZC_NET_BATCH_CAP 64u
#endif

#ifndef ZC_NET_PKT_MTU
#define ZC_NET_PKT_MTU 1536u
#endif

#ifndef ZC_NET_POLLER_MAX_EVENTS
#define ZC_NET_POLLER_MAX_EVENTS 64u
#endif

#if defined(__linux__) && (defined(_GNU_SOURCE) || !defined(__GLIBC__))
#define ZC_NET_HAVE_MMSG 1
#else
#define ZC_NET_HAVE_MMSG 0
#endif

typedef struct {
    _Alignas(64) uint8_t tx_buf[ZC_NET_BATCH_CAP][ZC_NET_PKT_MTU];
    _Alignas(64) uint8_t rx_buf[ZC_NET_BATCH_CAP][ZC_NET_PKT_MTU];
    struct sockaddr_storage tx_addrs[ZC_NET_BATCH_CAP];
    struct sockaddr_storage rx_addrs[ZC_NET_BATCH_CAP];
    socklen_t tx_addr_lens[ZC_NET_BATCH_CAP];
    socklen_t rx_addr_lens[ZC_NET_BATCH_CAP];
    uint16_t tx_lens[ZC_NET_BATCH_CAP];
    uint16_t rx_lens[ZC_NET_BATCH_CAP];
#ifndef _WIN32
    struct iovec tx_iov[ZC_NET_BATCH_CAP];
    struct iovec rx_iov[ZC_NET_BATCH_CAP];
#if ZC_NET_HAVE_MMSG
    struct mmsghdr tx_msgs[ZC_NET_BATCH_CAP];
    struct mmsghdr rx_msgs[ZC_NET_BATCH_CAP];
#else
    struct msghdr tx_msgs[ZC_NET_BATCH_CAP];
    struct msghdr rx_msgs[ZC_NET_BATCH_CAP];
#endif
#endif
    zc_net_fd_t fd;
    uint32_t tx_count;
    uint32_t rx_count;
} ZcNetBatch;

static inline void zc_net_batch_init(ZcNetBatch *b, zc_net_fd_t fd) {
    if (!b) return;
    memset(b, 0, sizeof(*b));
    b->fd = fd;
}

static inline int zc_net_batch_stage_tx(ZcNetBatch *b,
                                        const void *data,
                                        uint16_t len,
                                        const struct sockaddr *addr,
                                        socklen_t addr_len) {
    if (!b || !data || len > ZC_NET_PKT_MTU) return -1;
    if (b->tx_count >= ZC_NET_BATCH_CAP) return -1;
    uint32_t idx = b->tx_count;
    if (len > 0u) memcpy(b->tx_buf[idx], data, len);
    b->tx_lens[idx] = len;
    if (addr && addr_len > 0 && (size_t)addr_len <= sizeof(struct sockaddr_storage)) {
        memcpy(&b->tx_addrs[idx], addr, (size_t)addr_len);
        b->tx_addr_lens[idx] = addr_len;
    } else {
        b->tx_addr_lens[idx] = 0;
    }
    b->tx_count = idx + 1u;
    return (int)idx;
}

static inline int zc_net_batch_flush_tx(ZcNetBatch *b) {
    if (!b || b->fd == ZC_NET_INVALID_FD) return -1;
    uint32_t n = b->tx_count;
    if (n == 0u) return 0;

    uint32_t sent = 0u;
#ifdef _WIN32
    for (uint32_t i = 0u; i < n; ++i) {
        WSABUF wbuf;
        wbuf.buf = (CHAR *)b->tx_buf[i];
        wbuf.len = (ULONG)b->tx_lens[i];
        DWORD bytes_sent = 0;
        const struct sockaddr *sa = (b->tx_addr_lens[i] > 0)
            ? (const struct sockaddr *)&b->tx_addrs[i]
            : NULL;
        int rc = WSASendTo(b->fd, &wbuf, 1, &bytes_sent, 0,
                           sa, (int)b->tx_addr_lens[i], NULL, NULL);
        if (rc != 0) {
            if (sent == 0u) return -1;
            break;
        }
        sent++;
    }
#elif ZC_NET_HAVE_MMSG
    for (uint32_t i = 0u; i < n; ++i) {
        b->tx_iov[i].iov_base = b->tx_buf[i];
        b->tx_iov[i].iov_len  = b->tx_lens[i];
        memset(&b->tx_msgs[i], 0, sizeof(b->tx_msgs[i]));
        b->tx_msgs[i].msg_hdr.msg_iov = &b->tx_iov[i];
        b->tx_msgs[i].msg_hdr.msg_iovlen = 1;
        if (b->tx_addr_lens[i] > 0) {
            b->tx_msgs[i].msg_hdr.msg_name = &b->tx_addrs[i];
            b->tx_msgs[i].msg_hdr.msg_namelen = b->tx_addr_lens[i];
        }
    }
    while (sent < n) {
        int r = sendmmsg(b->fd, &b->tx_msgs[sent], n - sent, 0);
        if (r <= 0) {
            if (r < 0 && errno == EINTR) continue;
            if (sent == 0u) return -1;
            break;
        }
        sent += (uint32_t)r;
    }
#else
    for (uint32_t i = 0u; i < n; ++i) {
        b->tx_iov[i].iov_base = b->tx_buf[i];
        b->tx_iov[i].iov_len  = b->tx_lens[i];
        memset(&b->tx_msgs[i], 0, sizeof(b->tx_msgs[i]));
        b->tx_msgs[i].msg_iov = &b->tx_iov[i];
        b->tx_msgs[i].msg_iovlen = 1;
        if (b->tx_addr_lens[i] > 0) {
            b->tx_msgs[i].msg_name = &b->tx_addrs[i];
            b->tx_msgs[i].msg_namelen = b->tx_addr_lens[i];
        }
        ssize_t r = sendmsg(b->fd, &b->tx_msgs[i], 0);
        if (r < 0) {
            if (errno == EINTR) { --i; continue; }
            if (sent == 0u) return -1;
            break;
        }
        sent++;
    }
#endif
    b->tx_count = 0u;
    return (int)sent;
}

static inline int zc_net_batch_recv(ZcNetBatch *b, uint32_t max_pkts) {
    if (!b || b->fd == ZC_NET_INVALID_FD) return -1;
    if (max_pkts == 0u) {
        b->rx_count = 0u;
        return 0;
    }
    if (max_pkts > ZC_NET_BATCH_CAP) max_pkts = ZC_NET_BATCH_CAP;

    uint32_t got = 0u;
#ifdef _WIN32
    for (uint32_t i = 0u; i < max_pkts; ++i) {
        WSABUF wbuf;
        wbuf.buf = (CHAR *)b->rx_buf[i];
        wbuf.len = (ULONG)ZC_NET_PKT_MTU;
        DWORD flags = 0;
        DWORD bytes_recvd = 0;
        INT from_len = (INT)sizeof(struct sockaddr_storage);
        int rc = WSARecvFrom(b->fd, &wbuf, 1, &bytes_recvd, &flags,
                             (struct sockaddr *)&b->rx_addrs[i], &from_len, NULL, NULL);
        if (rc != 0) break;
        b->rx_addr_lens[i] = (socklen_t)from_len;
        b->rx_lens[i] = (uint16_t)bytes_recvd;
        got++;
    }
#elif ZC_NET_HAVE_MMSG
    for (uint32_t i = 0u; i < max_pkts; ++i) {
        b->rx_iov[i].iov_base = b->rx_buf[i];
        b->rx_iov[i].iov_len  = ZC_NET_PKT_MTU;
        memset(&b->rx_msgs[i], 0, sizeof(b->rx_msgs[i]));
        b->rx_msgs[i].msg_hdr.msg_iov = &b->rx_iov[i];
        b->rx_msgs[i].msg_hdr.msg_iovlen = 1;
        b->rx_msgs[i].msg_hdr.msg_name = &b->rx_addrs[i];
        b->rx_msgs[i].msg_hdr.msg_namelen = (socklen_t)sizeof(struct sockaddr_storage);
    }
    int r = recvmmsg(b->fd, b->rx_msgs, max_pkts, MSG_DONTWAIT, NULL);
    if (r > 0) {
        got = (uint32_t)r;
        for (uint32_t i = 0u; i < got; ++i) {
            b->rx_lens[i] = (uint16_t)b->rx_msgs[i].msg_len;
            b->rx_addr_lens[i] = b->rx_msgs[i].msg_hdr.msg_namelen;
        }
    }
#else
    for (uint32_t i = 0u; i < max_pkts; ++i) {
        b->rx_iov[i].iov_base = b->rx_buf[i];
        b->rx_iov[i].iov_len  = ZC_NET_PKT_MTU;
        memset(&b->rx_msgs[i], 0, sizeof(b->rx_msgs[i]));
        b->rx_msgs[i].msg_iov = &b->rx_iov[i];
        b->rx_msgs[i].msg_iovlen = 1;
        b->rx_msgs[i].msg_name = &b->rx_addrs[i];
        b->rx_msgs[i].msg_namelen = (socklen_t)sizeof(struct sockaddr_storage);
        ssize_t r = recvmsg(b->fd, &b->rx_msgs[i], MSG_DONTWAIT);
        if (r < 0) break;
        b->rx_lens[i] = (uint16_t)r;
        b->rx_addr_lens[i] = b->rx_msgs[i].msg_namelen;
        got++;
    }
#endif
    b->rx_count = got;
    return (int)got;
}

/* --------------------------------------------------------------------------
 * O(ready) Multi-Socket Poller (epoll on Linux, kqueue on macOS/BSD, WSAPoll on Win32)
 * -------------------------------------------------------------------------- */

typedef struct {
    zc_net_fd_t fd;
    uint32_t user_tag;
} ZcNetReadyEvent;

typedef struct {
#if defined(_WIN32)
    WSAPOLLFD fds[512];
    uint32_t tags[512];
    uint32_t count;
#elif defined(__linux__)
    int epfd;
    struct epoll_event evs[ZC_NET_POLLER_MAX_EVENTS];
#elif defined(__APPLE__) || defined(__FreeBSD__) || defined(__OpenBSD__) || defined(__NetBSD__)
    int kqfd;
    struct kevent evs[ZC_NET_POLLER_MAX_EVENTS];
#else
    struct pollfd fds[512];
    uint32_t tags[512];
    uint32_t count;
#endif
} ZcNetPoller;

static inline bool zc_net_poller_init(ZcNetPoller *p) {
    if (!p) return false;
    memset(p, 0, sizeof(*p));
#if defined(__linux__)
    p->epfd = epoll_create1(EPOLL_CLOEXEC);
    return p->epfd >= 0;
#elif defined(__APPLE__) || defined(__FreeBSD__) || defined(__OpenBSD__) || defined(__NetBSD__)
    p->kqfd = kqueue();
    return p->kqfd >= 0;
#else
    return true;
#endif
}

static inline void zc_net_poller_destroy(ZcNetPoller *p) {
    if (!p) return;
#if defined(__linux__)
    if (p->epfd >= 0) { close(p->epfd); p->epfd = -1; }
#elif defined(__APPLE__) || defined(__FreeBSD__) || defined(__OpenBSD__) || defined(__NetBSD__)
    if (p->kqfd >= 0) { close(p->kqfd); p->kqfd = -1; }
#endif
}

static inline bool zc_net_poller_add_rx(ZcNetPoller *p, zc_net_fd_t fd, uint32_t tag) {
    if (!p || fd == ZC_NET_INVALID_FD) return false;
#if defined(__linux__)
    struct epoll_event ev;
    memset(&ev, 0, sizeof(ev));
    ev.events = EPOLLIN;
    ev.data.u64 = ((uint64_t)(uint32_t)fd) | ((uint64_t)tag << 32);
    return epoll_ctl(p->epfd, EPOLL_CTL_ADD, fd, &ev) == 0;
#elif defined(__APPLE__) || defined(__FreeBSD__) || defined(__OpenBSD__) || defined(__NetBSD__)
    struct kevent kev;
    EV_SET(&kev, (uintptr_t)fd, EVFILT_READ, EV_ADD | EV_ENABLE, 0, 0, (void *)(uintptr_t)tag);
    return kevent(p->kqfd, &kev, 1, NULL, 0, NULL) == 0;
#else
    if (p->count >= 512u) return false;
    p->fds[p->count].fd = fd;
    p->fds[p->count].events = POLLIN;
    p->fds[p->count].revents = 0;
    p->tags[p->count] = tag;
    p->count++;
    return true;
#endif
}

static inline int zc_net_poller_wait(ZcNetPoller *p,
                                     ZcNetReadyEvent *out_events,
                                     uint32_t max_events,
                                     int timeout_ms) {
    if (!p || !out_events || max_events == 0u) return -1;
    if (max_events > ZC_NET_POLLER_MAX_EVENTS) max_events = ZC_NET_POLLER_MAX_EVENTS;
#if defined(__linux__)
    int n = epoll_wait(p->epfd, p->evs, (int)max_events, timeout_ms);
    if (n <= 0) return n;
    for (int i = 0; i < n; ++i) {
        uint64_t v = p->evs[i].data.u64;
        out_events[i].fd = (zc_net_fd_t)(uint32_t)(v & 0xFFFFFFFFULL);
        out_events[i].user_tag = (uint32_t)(v >> 32);
    }
    return n;
#elif defined(__APPLE__) || defined(__FreeBSD__) || defined(__OpenBSD__) || defined(__NetBSD__)
    struct timespec ts;
    struct timespec *pts = NULL;
    if (timeout_ms >= 0) {
        ts.tv_sec = timeout_ms / 1000;
        ts.tv_nsec = (long)(timeout_ms % 1000) * 1000000L;
        pts = &ts;
    }
    int n = kevent(p->kqfd, NULL, 0, p->evs, (int)max_events, pts);
    if (n <= 0) return n;
    for (int i = 0; i < n; ++i) {
        out_events[i].fd = (zc_net_fd_t)p->evs[i].ident;
        out_events[i].user_tag = (uint32_t)(uintptr_t)p->evs[i].udata;
    }
    return n;
#elif defined(_WIN32)
    if (p->count == 0u) return 0;
    int n = WSAPoll(p->fds, (ULONG)p->count, timeout_ms);
    if (n <= 0) return n;
    uint32_t out_n = 0u;
    for (uint32_t i = 0u; i < p->count && out_n < max_events; ++i) {
        if (p->fds[i].revents & POLLIN) {
            out_events[out_n].fd = p->fds[i].fd;
            out_events[out_n].user_tag = p->tags[i];
            out_n++;
        }
    }
    return (int)out_n;
#else
    if (p->count == 0u) return 0;
    int n = poll(p->fds, (nfds_t)p->count, timeout_ms);
    if (n <= 0) return n;
    uint32_t out_n = 0u;
    for (uint32_t i = 0u; i < p->count && out_n < max_events; ++i) {
        if (p->fds[i].revents & POLLIN) {
            out_events[out_n].fd = p->fds[i].fd;
            out_events[out_n].user_tag = p->tags[i];
            out_n++;
        }
    }
    return (int)out_n;
#endif
}

#ifdef __cplusplus
}
#endif

#endif /* ZC_NET_BATCH_H */
