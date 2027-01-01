/* zc_task.h — the one blocking call behind `#[task]`.
 * Monotonic milliseconds and, on POSIX, descriptors that wake rows. Each waiting
 * row is known by a key; the ready keys are handed back, so nothing looks at the
 * rows that are still waiting. Linux uses epoll, other systems poll. Zero heap. */
#ifndef ZC_TASK_H
#define ZC_TASK_H

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#if defined(_WIN32)
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>

static inline int64_t zc_task_now_ms(void) { return (int64_t)GetTickCount64(); }
static inline void zc_task_clear(int64_t set) { (void)set; }
static inline void zc_task_await(int64_t set, int64_t fd, int64_t key) {
    (void)set; (void)fd; (void)key;
    fputs("zc: waiting on a descriptor needs POSIX\n", stderr);
    abort();
}
static inline int64_t zc_task_next(int64_t set) { (void)set; return -1; }
static inline void zc_task_idle(int64_t set, int64_t until_ms) {
    (void)set;
    for (int64_t left = until_ms - zc_task_now_ms(); left > 0; left = until_ms - zc_task_now_ms())
        Sleep(left > 1000000 ? 1000000u : (DWORD)left);
}
static inline void zc_task_idle_many(uint64_t sets, int64_t until_ms) { (void)sets; zc_task_idle(0, until_ms); }

#else
#include <errno.h>
#include <poll.h>
#include <time.h>
#include <unistd.h>
#if defined(__linux__)
#include <pthread.h>
#include <sys/epoll.h>
#endif

#define ZC_TASK_MAX_SETS 16     /* task functions that await descriptors */
#define ZC_TASK_MAX_FD 65536    /* descriptor numbers */
#define ZC_TASK_MAX_WAITERS 65536
#define ZC_TASK_SWEEP_MS 100    /* how late a descriptor closed or reused under a waiter is noticed */

static struct { int64_t key; int32_t next; } zc_task_waiter[ZC_TASK_MAX_WAITERS + 1]; /* 0: none */
static int32_t zc_task_free, zc_task_used;

static struct zc_task_set {
    int epoll_plus1;               /* 0: not opened yet */
    int32_t ready, waiting, top_fd; /* woken keys; how many wait; highest descriptor + 1 */
    int64_t swept_ms;
    int32_t head[ZC_TASK_MAX_FD];  /* waiters of each descriptor */
} zc_task_sets[ZC_TASK_MAX_SETS];

static inline int64_t zc_task_now_ms(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (int64_t)t.tv_sec * 1000 + t.tv_nsec / 1000000;
}

static inline void zc_task_die(const char *why) {
    fprintf(stderr, "zc: %s\n", why);
    abort();
}

/* Every row waiting on `fd` is ready. */
static inline void zc_task_wake_fd(struct zc_task_set *s, int fd) {
    for (int32_t w = s->head[fd]; w != 0;) {
        int32_t next = zc_task_waiter[w].next;
        zc_task_waiter[w].next = s->ready;
        s->ready = w;
        s->waiting--;
        w = next;
    }
    s->head[fd] = 0;
}

/* The next woken key, or -1. */
static inline int64_t zc_task_next(int64_t set) {
    struct zc_task_set *s = &zc_task_sets[set];
    int32_t w = s->ready;
    if (w == 0) return -1;
    s->ready = zc_task_waiter[w].next;
    zc_task_waiter[w].next = zc_task_free;
    zc_task_free = w;
    return zc_task_waiter[w].key;
}

#if defined(__linux__)
/* One report per arming. The number may name a new file since the last time. */
static inline void zc_task_arm(struct zc_task_set *s, int fd) {
    int ep = s->epoll_plus1 - 1;
    struct epoll_event e = { .events = EPOLLIN | EPOLLONESHOT, .data.fd = fd };
    if (epoll_ctl(ep, EPOLL_CTL_MOD, fd, &e) == 0) return;
    if (errno == ENOENT && epoll_ctl(ep, EPOLL_CTL_ADD, fd, &e) == 0) return;
    if (errno != EPERM && errno != EBADF) zc_task_die("epoll_ctl failed");
    zc_task_wake_fd(s, fd); /* a regular file or a closed number: poll says ready */
}

static inline void zc_task_open(struct zc_task_set *s) {
    int made = epoll_create1(EPOLL_CLOEXEC);
    if (made < 0) zc_task_die("epoll_create1 failed");
    s->epoll_plus1 = made + 1;
}

/* A forked child would share the parent's interest list: give it its own. */
static void zc_task_child(void) {
    for (int i = 0; i < ZC_TASK_MAX_SETS; i++) {
        struct zc_task_set *s = &zc_task_sets[i];
        if (s->epoll_plus1 == 0) continue;
        close(s->epoll_plus1 - 1);
        zc_task_open(s);
        for (int fd = 0; fd < s->top_fd; fd++)
            if (s->head[fd] != 0) zc_task_arm(s, fd);
    }
}
#endif

/* Forget every waiter of this set (the caller then registers its rows anew). */
static inline void zc_task_clear(int64_t set) {
    if (set < 0 || set >= ZC_TASK_MAX_SETS) zc_task_die("too many task functions await descriptors");
    struct zc_task_set *s = &zc_task_sets[set];
    for (int fd = 0; fd < s->top_fd; fd++) zc_task_wake_fd(s, fd);
    while (zc_task_next(set) >= 0) { }
    s->top_fd = 0;
    if (s->epoll_plus1 != 0) close(s->epoll_plus1 - 1);
    s->epoll_plus1 = 0;
}

/* The row behind `key` waits for `fd`: data, end of file or a broken stream, as
 * poll(POLLIN) reports them. A regular file or a bad number is ready at once. */
static inline void zc_task_await(int64_t set, int64_t fd, int64_t key) {
    struct zc_task_set *s = &zc_task_sets[set];
    if (fd >= ZC_TASK_MAX_FD) zc_task_die("descriptor number too large to await");
    int32_t w = zc_task_free;
    if (w != 0) zc_task_free = zc_task_waiter[w].next;
    else if (zc_task_used < ZC_TASK_MAX_WAITERS) w = ++zc_task_used;
    else zc_task_die("too many rows await descriptors at once");
    zc_task_waiter[w].key = key;
    if (fd < 0) { /* never becomes ready, as with poll */
        zc_task_waiter[w].next = zc_task_free;
        zc_task_free = w;
        return;
    }
    zc_task_waiter[w].next = s->head[fd];
    s->head[fd] = w;
    s->waiting++;
    if (fd >= s->top_fd) s->top_fd = (int32_t)fd + 1;
#if defined(__linux__)
    static int forks_handled;
    if (!forks_handled) {
        if (pthread_atfork(NULL, NULL, zc_task_child) != 0) zc_task_die("pthread_atfork failed");
        forks_handled = 1;
    }
    if (s->epoll_plus1 == 0) zc_task_open(s);
    zc_task_arm(s, (int)fd);
#endif
}

/* Wake the rows of each listed descriptor that poll calls ready. poll has the
 * last word: a row never wakes on a number that has nothing for it, even after a
 * close and reuse of that number. One call for the whole list. */
static inline void zc_task_confirm(struct zc_task_set *s, struct pollfd *fds, nfds_t count, int wait) {
    int n = poll(fds, count, wait);
    if (n < 0 && errno != EINTR) zc_task_die("waiting failed");
    for (nfds_t i = 0; n > 0 && i < count; i++)
        if (fds[i].revents != 0) zc_task_wake_fd(s, fds[i].fd);
}

/* Every descriptor still waited on: finds the closed and the reused ones. */
static inline void zc_task_poll(struct zc_task_set *s, int wait) {
    static struct pollfd fds[ZC_TASK_MAX_FD];
    nfds_t count = 0;
    for (int fd = 0; fd < s->top_fd; fd++)
        if (s->head[fd] != 0) fds[count++] = (struct pollfd){ fd, POLLIN, 0 };
    zc_task_confirm(s, fds, count, wait);
}

/* Block until `until_ms` (INT64_MAX: no deadline) or until a row is woken. */
static inline void zc_task_idle(int64_t set, int64_t until_ms) {
    struct zc_task_set *s = &zc_task_sets[set];
    while (s->ready == 0) {
        int wait = -1;
        if (until_ms != INT64_MAX) {
            int64_t left = until_ms - zc_task_now_ms();
            wait = left <= 0 ? 0 : left > 1000000 ? 1000000 : (int)left;
        }
        /* Closing a descriptor removes it from epoll without a report. */
        if (s->waiting != 0 && (wait < 0 || wait > ZC_TASK_SWEEP_MS)) wait = ZC_TASK_SWEEP_MS;
#if defined(__linux__)
        struct epoll_event got[256];
        int n = s->epoll_plus1 != 0 ? epoll_wait(s->epoll_plus1 - 1, got, 256, wait) : poll(NULL, 0, wait);
        if (n < 0 && errno != EINTR) zc_task_die("waiting failed");
        if (s->epoll_plus1 != 0 && n > 0) { /* epoll says where to look, poll decides */
            struct pollfd hit[256];
            for (int i = 0; i < n; i++) hit[i] = (struct pollfd){ got[i].data.fd, POLLIN, 0 };
            zc_task_confirm(s, hit, (nfds_t)n, 0);
        }
        /* By time, not by silence: other descriptors may never stop reporting. */
        if (s->waiting != 0 && zc_task_now_ms() - s->swept_ms >= ZC_TASK_SWEEP_MS) {
            s->swept_ms = zc_task_now_ms();
            zc_task_poll(s, 0);
        }
#else
        zc_task_poll(s, wait);
#endif
        if (until_ms != INT64_MAX && zc_task_now_ms() >= until_ms) return;
    }
}

/* `zc_task_idle` for several groups at once (one bit of `sets` each): block until
 * a row of one of them is woken or `until_ms`. Used by `run_until_idle`. */
static inline void zc_task_idle_many(uint64_t sets, int64_t until_ms) {
    for (;;) {
        int64_t now = zc_task_now_ms();
        int wait = -1, count = 0, waiting = 0;
        if (until_ms != INT64_MAX)
            wait = until_ms <= now ? 0 : until_ms - now > 1000000 ? 1000000 : (int)(until_ms - now);
        struct pollfd ep[ZC_TASK_MAX_SETS];
        for (int i = 0; i < ZC_TASK_MAX_SETS; i++) {
            struct zc_task_set *s = &zc_task_sets[i];
            if ((sets >> i & 1u) == 0) continue;
            if (s->ready != 0) return;
            if (s->waiting != 0) waiting = 1;
#if defined(__linux__)
            if (s->epoll_plus1 != 0) ep[count++] = (struct pollfd){ s->epoll_plus1 - 1, POLLIN, 0 };
#endif
        }
#if defined(__linux__)
        /* Closing a descriptor removes it from epoll without a report. */
        if (waiting && (wait < 0 || wait > ZC_TASK_SWEEP_MS)) wait = ZC_TASK_SWEEP_MS;
#else
        /* shortcut: wakes within 10 ms; poll all descriptors at once when a
           non-Linux server needs better. */
        if (waiting && (wait < 0 || wait > 10)) wait = 10;
#endif
        if (poll(ep, (nfds_t)count, wait) < 0 && errno != EINTR) zc_task_die("waiting failed");
        for (int i = 0; i < ZC_TASK_MAX_SETS; i++)
            if ((sets >> i & 1u) != 0 && zc_task_sets[i].waiting != 0) zc_task_idle(i, zc_task_now_ms());
        for (int i = 0; i < ZC_TASK_MAX_SETS; i++)
            if ((sets >> i & 1u) != 0 && zc_task_sets[i].ready != 0) return;
        if (until_ms != INT64_MAX && zc_task_now_ms() >= until_ms) return;
    }
}
#endif

#endif /* ZC_TASK_H */
