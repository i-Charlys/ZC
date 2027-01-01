/* The kernel side shared by both versions: real processes, real pipes.
 * Child i sleeps, writes 100 + i to its pipe and exits with code i.
 * Child 3 writes nothing and is killed by SIGKILL. Linux only (pidfd). */
#ifndef ZW_POSIX_KIDS_H
#define ZW_POSIX_KIDS_H

#include <errno.h>
#include <poll.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#define ZW_KIDS 8

static int64_t zw_pid_of[ZW_KIDS];

static inline void zw_msleep(int64_t ms) {
    struct timespec t = { ms / 1000, (ms % 1000) * 1000000 };
    while (nanosleep(&t, &t) != 0 && errno == EINTR) { }
}

/* Start child `i` and return the read end of its pipe. */
static inline int64_t zw_spawn(int64_t i) {
    int fd[2];
    if (pipe(fd) != 0) { perror("pipe"); exit(1); }
    fflush(stdout);
    pid_t pid = fork();
    if (pid < 0) { perror("fork"); exit(1); }
    if (pid == 0) {
        close(fd[0]);
        zw_msleep(20 * (ZW_KIDS - i));
        if (i == 3) raise(SIGKILL);
        int32_t v = (int32_t)(100 + i);
        if (write(fd[1], &v, sizeof v) != sizeof v) _exit(99);
        _exit((int)i);
    }
    close(fd[1]);
    zw_pid_of[i] = pid;
    return fd[0];
}

/* Print what read() gave: the value, or end of file. */
static inline void zw_read_event(int64_t i, int64_t fd) {
    int32_t v = 0;
    ssize_t n = read((int)fd, &v, sizeof v);
    if (n == (ssize_t)sizeof v) printf("%d read %d\n", (int)i, v);
    else if (n == 0) printf("%d read eof\n", (int)i);
    else printf("%d read errno %d\n", (int)i, errno);
    close((int)fd);
}

/* waitpid() for child `i`, then once more to see ECHILD. */
static inline void zw_wait_event(int64_t i) {
    int st = 0;
    pid_t r = waitpid((pid_t)zw_pid_of[i], &st, 0);
    if (r != (pid_t)zw_pid_of[i]) printf("%d wait errno %d\n", (int)i, errno);
    else if (WIFEXITED(st)) printf("%d exit %d\n", (int)i, WEXITSTATUS(st));
    else printf("%d signal %d\n", (int)i, WTERMSIG(st));
    r = waitpid((pid_t)zw_pid_of[i], &st, 0);
    printf("%d again %s\n", (int)i, r < 0 && errno == ECHILD ? "ECHILD" : "WRONG");
}

static inline void zw_done_event(int64_t i) { printf("%d done\n", (int)i); }

/* --- the single wait point of the row version --- */

static struct pollfd zw_set[2 * ZW_KIDS];
static int zw_nset;

static inline int64_t zw_pidfd(int64_t i) {
    long fd = syscall(SYS_pidfd_open, (pid_t)zw_pid_of[i], 0);
    if (fd < 0) { perror("pidfd_open"); exit(1); }
    return fd;
}

static inline int64_t zw_now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (int64_t)t.tv_sec * 1000 + t.tv_nsec / 1000000;
}

static inline void zw_clear(void) { zw_nset = 0; }

static inline void zw_watch(int64_t fd) {
    zw_set[zw_nset++] = (struct pollfd){ (int)fd, POLLIN, 0 };
}

static inline void zw_block(int64_t timeout_ms) {
    while (poll(zw_set, (nfds_t)zw_nset, (int)timeout_ms) < 0 && errno == EINTR) { }
}

static inline int64_t zw_ready(int64_t fd) {
    for (int k = 0; k < zw_nset; k++)
        if (zw_set[k].fd == (int)fd) return (zw_set[k].revents & (POLLIN | POLLHUP)) != 0;
    return 0;
}

static inline void zw_close(int64_t fd) { close((int)fd); }

#endif
