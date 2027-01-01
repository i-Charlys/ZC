/* zc_task.h — the one blocking call behind `#[task]`.
 * Monotonic milliseconds, and (POSIX only) descriptors to wake on. Zero heap. */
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
static inline void zc_task_clear(void) { }
static inline void zc_task_watch(int64_t fd) { (void)fd; abort(); } /* POSIX only */
static inline int64_t zc_task_ready(int64_t fd) { (void)fd; return 0; }
static inline void zc_task_idle(int64_t until_ms) {
    for (int64_t left = until_ms - zc_task_now_ms(); left > 0; left = until_ms - zc_task_now_ms())
        Sleep(left > 1000000 ? 1000000u : (DWORD)left);
}

#else
#include <errno.h>
#include <poll.h>
#include <time.h>

#define ZC_TASK_MAX_FDS 4096

static struct pollfd zc_task_fds[ZC_TASK_MAX_FDS];
static nfds_t zc_task_nfds;

static inline int64_t zc_task_now_ms(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (int64_t)t.tv_sec * 1000 + t.tv_nsec / 1000000;
}

static inline void zc_task_clear(void) { zc_task_nfds = 0; }

static inline void zc_task_watch(int64_t fd) {
    if (zc_task_nfds >= ZC_TASK_MAX_FDS) {
        fputs("zc: too many descriptors awaited at once\n", stderr);
        abort();
    }
    zc_task_fds[zc_task_nfds++] = (struct pollfd){ (int)fd, POLLIN, 0 };
}

/* Block until `until_ms` (INT64_MAX: no deadline) or until a watched descriptor
 * has data, is at end of file, or is broken. */
static inline void zc_task_idle(int64_t until_ms) {
    for (;;) {
        int wait = -1;
        if (until_ms != INT64_MAX) {
            int64_t left = until_ms - zc_task_now_ms();
            wait = left <= 0 ? 0 : left > 1000000 ? 1000000 : (int)left;
        }
        int n = poll(zc_task_fds, zc_task_nfds, wait);
        if (n > 0 || (n == 0 && (until_ms == INT64_MAX || zc_task_now_ms() >= until_ms))) return;
        if (n < 0 && errno != EINTR) {
            perror("zc: poll");
            abort();
        }
    }
}

static inline int64_t zc_task_ready(int64_t fd) {
    for (nfds_t i = 0; i < zc_task_nfds; i++)
        if (zc_task_fds[i].fd == (int)fd) return zc_task_fds[i].revents != 0;
    return 0;
}
#endif

#endif /* ZC_TASK_H */
