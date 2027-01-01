/* N rows each wait on a descriptor of their own (an eventfd). Linux only.
 * How does the program learn which rows have something?
 *
 *   poll  : ask about all N every time (what `#[task]` does today)
 *   epoll : the kernel hands back the ready ones, then one read each
 *   uring : one read per row stays posted, user_data = row number, so the
 *           completion queue is the list of ready rows, data included
 *
 * gcc -O2 -pthread kernel_wait.c -o kernel_wait && ./kernel_wait
 */
#define _GNU_SOURCE
#include <linux/io_uring.h>
#include <poll.h>
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/eventfd.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>

#define SAMPLE 16

static int n, *fd;
static _Atomic uint8_t *busy;
static uint64_t *row_value, *row_sum, events, interval;
static uint32_t *lat;
static uint64_t nlat, done, started, cpu0;
static _Atomic int go; /* the writer starts once the waiter is set up */

static uint64_t ns(clockid_t c) {
    struct timespec t;
    clock_gettime(c, &t);
    return (uint64_t)t.tv_sec * 1000000000u + (uint64_t)t.tv_nsec;
}
static uint64_t now(void) { return ns(CLOCK_MONOTONIC); }

static void die(const char *what) {
    perror(what);
    exit(1);
}

static void pin(int cpu) {
    cpu_set_t s;
    CPU_ZERO(&s);
    CPU_SET(cpu, &s);
    sched_setaffinity(0, sizeof s, &s);
}

static void *writer(void *arg) {
    (void)arg;
    pin(0);
    while (!atomic_load(&go)) sched_yield();
    uint64_t rng = 0x9E3779B97F4A7C15u, next = now();
    for (uint64_t m = 0; m < events; m++) {
        if (interval) {
            next += interval;
            while (now() < next) { }
        }
        uint32_t i;
        do {
            rng ^= rng << 13, rng ^= rng >> 7, rng ^= rng << 17;
            i = (uint32_t)(((rng >> 32) * (uint64_t)n) >> 32);
        } while (atomic_load_explicit(&busy[i], memory_order_acquire));
        atomic_store_explicit(&busy[i], 1, memory_order_relaxed);
        uint64_t v = m % SAMPLE == 0 ? now() : 1;
        if (write(fd[i], &v, 8) != 8) die("write");
    }
    return NULL;
}

static inline void process(uint32_t i, uint64_t v) {
    row_sum[i] += v;
    if (v > 1) lat[nlat++] = (uint32_t)(now() - v);
    done++;
    atomic_store_explicit(&busy[i], 0, memory_order_release);
}

static void ready(void) {
    cpu0 = ns(CLOCK_THREAD_CPUTIME_ID);
    started = now();
    atomic_store(&go, 1);
}

static void wait_poll(void) {
    struct pollfd *p = calloc((size_t)n, sizeof *p);
    for (int i = 0; i < n; i++) p[i] = (struct pollfd){ fd[i], POLLIN, 0 };
    ready();
    while (done < events) {
        int ready = poll(p, (nfds_t)n, -1);
        for (int i = 0; ready > 0; i++) {
            if (!p[i].revents) continue;
            uint64_t v;
            if (read(fd[i], &v, 8) != 8) die("read");
            process((uint32_t)i, v);
            ready--;
        }
    }
}

static void wait_epoll(void) {
    int ep = epoll_create1(0);
    for (int i = 0; i < n; i++) {
        struct epoll_event e = { .events = EPOLLIN, .data.u32 = (uint32_t)i };
        if (epoll_ctl(ep, EPOLL_CTL_ADD, fd[i], &e)) die("epoll_ctl");
    }
    struct epoll_event got[1024];
    ready();
    while (done < events) {
        int k = epoll_wait(ep, got, 1024, -1);
        for (int j = 0; j < k; j++) {
            uint64_t v;
            if (read(fd[got[j].data.u32], &v, 8) != 8) die("read");
            process(got[j].data.u32, v);
        }
    }
}

static void wait_uring(void) {
    struct io_uring_params p = { .flags = IORING_SETUP_CQSIZE | IORING_SETUP_SINGLE_ISSUER | IORING_SETUP_DEFER_TASKRUN,
                                 .cq_entries = 65536 };
    int ring = (int)syscall(SYS_io_uring_setup, 4096, &p);
    if (ring < 0) die("io_uring_setup");
    size_t sq_len = p.sq_off.array + p.sq_entries * 4, cq_len = p.cq_off.cqes + p.cq_entries * sizeof(struct io_uring_cqe);
    uint8_t *sq = mmap(NULL, sq_len, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_POPULATE, ring, IORING_OFF_SQ_RING);
    uint8_t *cq = mmap(NULL, cq_len, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_POPULATE, ring, IORING_OFF_CQ_RING);
    struct io_uring_sqe *sqes = mmap(NULL, p.sq_entries * sizeof *sqes, PROT_READ | PROT_WRITE,
                                     MAP_SHARED | MAP_POPULATE, ring, IORING_OFF_SQES);
    if (sq == MAP_FAILED || cq == MAP_FAILED || sqes == MAP_FAILED) die("mmap");
    _Atomic uint32_t *sq_tail = (void *)(sq + p.sq_off.tail), *cq_head = (void *)(cq + p.cq_off.head),
                     *cq_tail = (void *)(cq + p.cq_off.tail);
    uint32_t *array = (void *)(sq + p.sq_off.array);
    struct io_uring_cqe *cqes = (void *)(cq + p.cq_off.cqes);
    for (uint32_t i = 0; i < p.sq_entries; i++) array[i] = i;
    uint32_t tail = 0, staged = 0;
#define POST(row)                                                                                        \
    do {                                                                                                 \
        if (staged == p.sq_entries) ENTER(0);                                                            \
        struct io_uring_sqe *e = &sqes[tail & (p.sq_entries - 1)];                                       \
        memset(e, 0, sizeof *e);                                                                         \
        e->opcode = IORING_OP_READ, e->fd = fd[row], e->addr = (uintptr_t)&row_value[row], e->len = 8;   \
        e->user_data = (row);                                                                            \
        tail++, staged++;                                                                                \
    } while (0)
#define ENTER(wait)                                                                                      \
    do {                                                                                                 \
        atomic_store_explicit(sq_tail, tail, memory_order_release);                                      \
        if (syscall(SYS_io_uring_enter, ring, staged, (wait), IORING_ENTER_GETEVENTS, NULL, 0) < 0) die("enter"); \
        staged = 0;                                                                                      \
    } while (0)
    for (int i = 0; i < n; i++) POST((uint32_t)i);
    ENTER(0);
    uint32_t head = 0;
    ready();
    while (done < events) {
        uint32_t end = atomic_load_explicit(cq_tail, memory_order_acquire);
        if (head == end) {
            ENTER(1);
            continue;
        }
        while (head != end) {
            struct io_uring_cqe *c = &cqes[head++ & (p.cq_entries - 1)];
            if (c->res != 8) { fprintf(stderr, "read: %d\n", c->res); exit(1); }
            uint32_t row = (uint32_t)c->user_data;
            uint64_t v = row_value[row];
            POST(row); /* wait again before the writer is told */
            process(row, v);
        }
        atomic_store_explicit(cq_head, head, memory_order_release);
    }
    close(ring);
}

static int cmp_u32(const void *a, const void *b) {
    uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b;
    return (x > y) - (x < y);
}

static void run(const char *name, void (*waiter)(void)) {
    nlat = done = 0;
    for (int i = 0; i < n; i++) atomic_store(&busy[i], 0), row_sum[i] = 0;
    pthread_t th;
    atomic_store(&go, 0);
    pthread_create(&th, NULL, writer, NULL);
    pin(1);
    waiter();
    uint64_t cpu = ns(CLOCK_THREAD_CPUTIME_ID) - cpu0, wall = now() - started;
    pthread_join(th, NULL);
    qsort(lat, nlat, sizeof *lat, cmp_u32);
    printf("  %-6s %7.0f ms  reader CPU %6.0f ns/event  median %7.1f us  p99 %8.1f us\n", name, wall / 1e6,
           (double)cpu / (double)events, lat[nlat / 2] / 1e3, lat[nlat * 99 / 100] / 1e3);
    fflush(stdout);
}

int main(void) {
    struct rlimit r;
    if (getrlimit(RLIMIT_NOFILE, &r)) die("getrlimit");
    r.rlim_cur = r.rlim_max; /* as many descriptors as we are allowed */
    if (setrlimit(RLIMIT_NOFILE, &r)) die("setrlimit");
    static const int rows[] = { 100, 16000 };
    static const uint64_t gaps[] = { 0, 2000, 20000 };
    for (size_t a = 0; a < sizeof rows / sizeof *rows; a++) {
        n = rows[a];
        fd = malloc((size_t)n * sizeof *fd);
        busy = calloc((size_t)n, 1);
        row_value = calloc((size_t)n, 8);
        row_sum = calloc((size_t)n, 8);
        for (int i = 0; i < n; i++)
            if ((fd[i] = eventfd(0, 0)) < 0) die("eventfd");
        for (size_t g = 0; g < sizeof gaps / sizeof *gaps; g++) {
            interval = gaps[g];
            events = interval == 0 ? 400000 : 600000000u / interval;
            lat = realloc(lat, (events / SAMPLE + 2) * sizeof *lat);
            printf("%d rows, %llu events, %s%.0f us apart\n", n, (unsigned long long)events,
                   interval ? "" : "full speed, ", interval / 1e3);
            run("poll", wait_poll);
            run("epoll", wait_epoll);
            run("uring", wait_uring);
        }
        for (int i = 0; i < n; i++) close(fd[i]);
        free(fd);
    }
    return 0;
}
