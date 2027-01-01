/* Upper bound for "separate processes, shared memory instead of the pipe".
 * Producer and consumer stay two processes on their own cores; only the
 * transport changes. The ring is NOT a POSIX pipe: no EOF if the writer dies, no
 * SIGPIPE, no poll, no PIPE_BUF, no descriptor to inherit. Linux only.
 *
 * usage: ring_bound pipe|ring BYTES_PER_WRITE TOTAL_MIB */
#define _GNU_SOURCE
#include <linux/futex.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#define CAP 65536u

typedef struct Ring {
    _Alignas(64) _Atomic uint32_t head; /* bytes taken, wraps */
    _Alignas(64) _Atomic uint32_t tail; /* bytes put, wraps */
    _Alignas(64) _Atomic uint32_t reader_sleeps, writer_sleeps, closed;
    _Alignas(64) unsigned char data[CAP];
} Ring;

/* Wait a little on the core before asking the kernel: waking a sleeper costs
 * microseconds, far more than a small write. */
static int spin_while(_Atomic uint32_t *at, uint32_t seen) {
    for (int i = 0; i < 20000; i++) {
        if (atomic_load_explicit(at, memory_order_acquire) != seen) return 1;
#ifdef __x86_64__
        __builtin_ia32_pause();
#endif
    }
    return 0;
}

/* Bounded: a close that lands between the check and the wait moves no counter. */
static void futex_wait(_Atomic uint32_t *at, uint32_t seen) {
    struct timespec limit = { 0, 10000000 };
    syscall(SYS_futex, at, FUTEX_WAIT, seen, &limit, NULL, 0);
}
static void futex_wake(_Atomic uint32_t *at) { syscall(SYS_futex, at, FUTEX_WAKE, 1, NULL, NULL, 0); }

static void ring_write(Ring *r, const unsigned char *p, size_t n) {
    while (n) {
        uint32_t tail = atomic_load(&r->tail), head = atomic_load(&r->head);
        uint32_t room = CAP - (tail - head);
        if (!room) {
            if (spin_while(&r->head, head)) continue;
            atomic_store(&r->writer_sleeps, 1);
            futex_wait(&r->head, head); /* returns at once if head moved */
            continue;
        }
        uint32_t take = n < room ? (uint32_t)n : room, at = tail % CAP;
        uint32_t first = CAP - at < take ? CAP - at : take;
        memcpy(r->data + at, p, first);
        memcpy(r->data, p + first, take - first);
        atomic_store(&r->tail, tail + take);
        if (atomic_exchange(&r->reader_sleeps, 0)) futex_wake(&r->tail);
        p += take;
        n -= take;
    }
}

static size_t ring_read(Ring *r, unsigned char *p, size_t n) {
    for (;;) {
        uint32_t head = atomic_load(&r->head), tail = atomic_load(&r->tail);
        uint32_t have = tail - head;
        if (!have) {
            if (atomic_load(&r->closed) && atomic_load(&r->tail) == head) return 0;
            if (spin_while(&r->tail, tail)) continue;
            atomic_store(&r->reader_sleeps, 1);
            if (!atomic_load(&r->closed)) futex_wait(&r->tail, tail);
            continue;
        }
        uint32_t take = n < have ? (uint32_t)n : have, at = head % CAP;
        uint32_t first = CAP - at < take ? CAP - at : take;
        memcpy(p, r->data + at, first);
        memcpy(p + first, r->data, take - first);
        atomic_store(&r->head, head + take);
        if (atomic_exchange(&r->writer_sleeps, 0)) futex_wake(&r->head);
        return take;
    }
}

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec + (double)t.tv_nsec * 1e-9;
}

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    int ring = !strcmp(argv[1], "ring");
    size_t chunk = (size_t)atol(argv[2]), total = (size_t)atol(argv[3]) << 20;
    static unsigned char buf[CAP];
    if (chunk == 0 || chunk > CAP) return 2;
    Ring *r = mmap(NULL, sizeof *r, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    int fd[2];
    if (r == MAP_FAILED || pipe(fd) != 0) return 2;
    double start = now();
    pid_t pid = fork();
    if (pid < 0) return 2;
    if (pid == 0) {
        close(fd[0]);
        for (size_t sent = 0; sent < total; sent += chunk) {
            memset(buf, (int)(sent / chunk), chunk);
            if (ring) ring_write(r, buf, chunk);
            else if (write(fd[1], buf, chunk) != (ssize_t)chunk) _exit(1);
        }
        atomic_store(&r->closed, 1);
        futex_wake(&r->tail);
        _exit(0);
    }
    close(fd[1]);
    uint64_t sum = 0, got = 0;
    for (;;) {
        ssize_t n = ring ? (ssize_t)ring_read(r, buf, sizeof buf) : read(fd[0], buf, sizeof buf);
        if (n <= 0) break;
        for (ssize_t i = 0; i < n; i++) sum += buf[i];
        got += (uint64_t)n;
    }
    int st = 0;
    waitpid(pid, &st, 0);
    printf("%.3f %llu %llu\n", now() - start, (unsigned long long)got, (unsigned long long)sum);
    return st != 0;
}
