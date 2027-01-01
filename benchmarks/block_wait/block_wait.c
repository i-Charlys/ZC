/* Waiting for a whole block instead of one row. Linux only.
 *
 *   futex : the reader checks a counter once per block and sleeps on it
 *   fault : the reader just reads the block; a missing page puts it to sleep
 *           (userfaultfd) and the writer's UFFDIO_COPY fills it and wakes it
 *   rows  : no block: every row is published alone and the reader takes all
 *           that is there (a batched view)
 *
 * gcc -O2 -pthread block_wait.c -o block_wait && ./block_wait
 */
#define _GNU_SOURCE
#include <fcntl.h>
#include <linux/futex.h>
#include <linux/userfaultfd.h>
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>

enum mech { FUTEX, FAULT, ROWS };
static const char *NAME[] = { "futex", "fault", "rows" };

#define SLOTS 64 /* blocks in the ring */
#define MAXLAT 400000

struct run {
    /* set by main */
    enum mech mech;
    size_t rows_per_block, block_bytes;
    uint64_t blocks, total_rows;
    int lockstep;          /* writer waits until the reader sleeps */
    uint64_t interval_ns;  /* 0: as fast as possible, else one row per interval */
    uint64_t deadline_ns;  /* publish a partial block after this long */
    /* shared */
    uint64_t *view;        /* what the reader reads */
    uint64_t *staging;     /* fault: where the writer builds a block */
    int uffd;
    _Atomic uint32_t published, sleeping; /* blocks, or rows for ROWS */
    _Atomic uint64_t consumed, reader_at;
    uint32_t count[SLOTS];
    _Atomic uint64_t sent_rows;
    _Atomic int done;
    /* results */
    uint64_t reader_cpu_ns, writer_publish_ns, wakes, sum, got;
    uint32_t *lat;
    uint64_t nlat;
};

static uint64_t ns(clockid_t c) {
    struct timespec t;
    clock_gettime(c, &t);
    return (uint64_t)t.tv_sec * 1000000000u + (uint64_t)t.tv_nsec;
}
static uint64_t now(void) { return ns(CLOCK_MONOTONIC); }

static void pin(int cpu) {
    cpu_set_t s;
    CPU_ZERO(&s);
    CPU_SET(cpu, &s);
    sched_setaffinity(0, sizeof s, &s);
}

static void futex(_Atomic uint32_t *a, int op, uint32_t v) {
    syscall(SYS_futex, a, op, v, NULL, NULL, 0);
}

static void wait_published(struct run *r, uint32_t past) {
    while (atomic_load(&r->published) == past) {
        atomic_store(&r->sleeping, 1);
        if (atomic_load(&r->published) == past) futex(&r->published, FUTEX_WAIT_PRIVATE, past);
        atomic_store(&r->sleeping, 0);
    }
}

static void take(struct run *r, const uint64_t *rows, uint32_t n) {
    uint64_t t = r->interval_ns ? now() : 0;
    for (uint32_t i = 0; i < n; i++) {
        r->sum += rows[i];
        if (r->interval_ns && r->nlat < MAXLAT) r->lat[r->nlat++] = (uint32_t)(t - rows[i]);
    }
    r->got += n;
    r->wakes++;
}

static void *reader(void *arg) {
    struct run *r = arg;
    pin(1);
    uint64_t cpu = ns(CLOCK_THREAD_CPUTIME_ID);
    size_t stride = r->block_bytes / 8;
    if (r->mech == ROWS) {
        uint32_t cap = (uint32_t)(SLOTS * stride), tail = 0;
        while (r->got < r->total_rows) {
            atomic_store(&r->reader_at, tail + 1);
            wait_published(r, tail);
            uint32_t head = atomic_load(&r->published);
            uint32_t from = tail % cap, n = head - tail;
            if (n > cap - from) n = cap - from;
            take(r, r->view + from, n);
            tail += n;
            atomic_store(&r->consumed, tail);
        }
    } else {
        for (uint64_t k = 0; r->got < r->total_rows; k++) {
            uint64_t *block = r->view + (k % SLOTS) * stride;
            atomic_store(&r->reader_at, k + 1);
            if (r->mech == FUTEX) wait_published(r, (uint32_t)k);
            else (void)*(volatile uint64_t *)block; /* sleeps here if absent */
            /* The kernel orders the writer's count before the woken reader. */
            take(r, block, r->count[k % SLOTS]);
            if (r->mech == FAULT) madvise(block, r->block_bytes, MADV_DONTNEED); /* absent again */
            atomic_store(&r->consumed, k + 1);
        }
    }
    r->reader_cpu_ns = ns(CLOCK_THREAD_CPUTIME_ID) - cpu;
    return NULL;
}

static void publish_block(struct run *r, uint64_t k, uint32_t n) {
    r->count[k % SLOTS] = n;
    if (r->mech == FUTEX) {
        atomic_store(&r->published, (uint32_t)(k + 1));
        if (atomic_load(&r->sleeping)) futex(&r->published, FUTEX_WAKE_PRIVATE, 1);
    } else {
        atomic_thread_fence(memory_order_seq_cst);
        struct uffdio_copy c = { .dst = (uintptr_t)(r->view + (k % SLOTS) * (r->block_bytes / 8)),
                                 .src = (uintptr_t)r->staging, .len = r->block_bytes };
        if (ioctl(r->uffd, UFFDIO_COPY, &c) != 0) { perror("UFFDIO_COPY"); exit(1); }
    }
}

static void pause_ns(uint64_t d) {
    for (uint64_t end = now() + d; now() < end;) { }
}

static void writer(struct run *r) {
    pin(0);
    size_t stride = r->block_bytes / 8;
    uint32_t cap = (uint32_t)(SLOTS * stride);
    uint64_t k = 0, sent = 0, next_row = now(), first = 0;
    uint32_t fill = 0;
    while (sent < r->total_rows) {
        uint64_t *out = r->mech == FAULT ? r->staging
                      : r->mech == FUTEX ? r->view + (k % SLOTS) * stride : NULL;
        if (r->lockstep) { /* let the reader fall asleep first */
            while (atomic_load(&r->reader_at) != (r->mech == ROWS ? sent + 1 : k + 1)) { }
            pause_ns(20000);
        }
        if (r->mech == ROWS) {
            while (sent + (r->lockstep ? r->rows_per_block : 1) - atomic_load(&r->consumed) > cap) sched_yield();
        } else {
            while (fill == 0 && k - atomic_load(&r->consumed) >= SLOTS) sched_yield();
        }
        if (r->interval_ns) {
            /* Wait for the next row, publishing a partial block at its deadline. */
            next_row += r->interval_ns;
            for (;;) {
                uint64_t t = now();
                if (fill && t - first >= r->deadline_ns) {
                    publish_block(r, k++, fill);
                    fill = 0;
                    out = r->mech == FAULT ? r->staging : r->view + (k % SLOTS) * stride;
                }
                if (t >= next_row) break;
            }
        }
        uint32_t batch = r->lockstep ? (uint32_t)r->rows_per_block : 1;
        if (r->mech == ROWS) {
            for (uint32_t i = 0; i < batch; i++) r->view[(sent + i) % cap] = r->interval_ns ? now() : sent + i;
            sent += batch;
            uint64_t t = r->lockstep ? now() : 0;
            atomic_store(&r->published, (uint32_t)sent);
            if (atomic_load(&r->sleeping)) futex(&r->published, FUTEX_WAKE_PRIVATE, 1);
            if (r->lockstep) r->writer_publish_ns += now() - t;
        } else {
            if (fill == 0) first = now();
            for (uint32_t i = 0; i < batch; i++) out[fill++] = r->interval_ns ? now() : sent + i;
            sent += batch;
            if (fill == r->rows_per_block || sent >= r->total_rows) {
                uint64_t t = r->lockstep ? now() : 0;
                publish_block(r, k++, fill);
                if (r->lockstep) r->writer_publish_ns += now() - t;
                fill = 0;
            }
        }
    }
}

static int cmp_u32(const void *a, const void *b) {
    uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b;
    return (x > y) - (x < y);
}

/* Runs one case and returns the wall time in ns. */
static uint64_t go(struct run *r) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    r->block_bytes = (r->rows_per_block * 8 + page - 1) / page * page;
    size_t len = r->block_bytes * SLOTS;
    r->view = mmap(NULL, len, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    r->staging = mmap(NULL, r->block_bytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    madvise(r->view, len, MADV_NOHUGEPAGE);
    memset(r->staging, 0, r->block_bytes);
    r->lat = malloc(MAXLAT * sizeof *r->lat);
    if (r->mech == FAULT) {
        r->uffd = (int)syscall(SYS_userfaultfd, O_CLOEXEC | UFFD_USER_MODE_ONLY);
        struct uffdio_api api = { .api = UFFD_API };
        struct uffdio_register reg = { .range = { (uintptr_t)r->view, len }, .mode = UFFDIO_REGISTER_MODE_MISSING };
        if (r->uffd < 0 || ioctl(r->uffd, UFFDIO_API, &api) || ioctl(r->uffd, UFFDIO_REGISTER, &reg)) {
            perror("userfaultfd");
            exit(1);
        }
    } else {
        memset(r->view, 0, len);
    }
    pthread_t th;
    uint64_t t = now();
    pthread_create(&th, NULL, reader, r);
    writer(r);
    pthread_join(th, NULL);
    t = now() - t;
    if (r->got != r->total_rows) { fprintf(stderr, "lost rows\n"); exit(1); }
    /* Without timestamps, every row must have arrived exactly once. */
    if (!r->interval_ns && r->sum != r->total_rows * (r->total_rows - 1) / 2) { fprintf(stderr, "bad sum\n"); exit(1); }
    if (r->mech == FAULT) close(r->uffd);
    munmap(r->view, len);
    munmap(r->staging, r->block_bytes);
    return t;
}

static void sleeping_reader(void) {
    static const size_t R[] = { 1, 7, 64, 512, 2048, 8192 };
    printf("\n1. The reader is asleep each time: CPU per row (reader + publish), ns\n");
    printf("%8s %8s %10s %10s\n", "rows", "block", "futex", "fault");
    for (size_t i = 0; i < sizeof R / sizeof *R; i++) {
        double v[2];
        size_t bytes = 0;
        for (int m = FUTEX; m <= FAULT; m++) {
            double best = 1e18;
            for (int rep = 0; rep < 3; rep++) {
                struct run r = { .mech = m, .rows_per_block = R[i], .total_rows = 3000 * R[i], .lockstep = 1 };
                go(&r);
                double c = (double)(r.reader_cpu_ns + r.writer_publish_ns) / (double)r.total_rows;
                if (c < best) best = c;
                bytes = r.block_bytes;
                free(r.lat);
            }
            v[m] = best;
        }
        printf("%8zu %5zu KiB %10.1f %10.1f\n", R[i], bytes / 1024, v[0], v[1]);
    }
}

static void stream(void) {
    static const size_t R[] = { 7, 64, 512, 2048, 8192 };
    printf("\n2. Writer at full speed: wall time per row, ns\n");
    printf("%8s %10s %10s %10s\n", "rows", "rows", "futex", "fault");
    for (size_t i = 0; i < sizeof R / sizeof *R; i++) {
        double v[3];
        for (int m = FUTEX; m <= ROWS; m++) {
            double best = 1e18;
            for (int rep = 0; rep < 3; rep++) {
                struct run r = { .mech = m, .rows_per_block = R[i], .total_rows = 4u << 20 };
                double c = (double)go(&r) / (double)r.total_rows;
                if (c < best) best = c;
                free(r.lat);
            }
            v[m] = best;
        }
        printf("%8zu %10.1f %10.1f %10.1f\n", R[i], v[ROWS], v[FUTEX], v[FAULT]);
    }
}

static void latency(void) {
    static const uint64_t gap[] = { 1000, 10000, 100000 };
    static const struct { enum mech m; uint64_t deadline; } P[] = {
        { ROWS, 0 }, { FUTEX, 100000 }, { FAULT, 100000 }, { FUTEX, 1000000 }, { FAULT, 1000000 },
    };
    printf("\n3. One row every interval, blocks of 512 published when full or at the deadline\n");
    printf("%9s %6s %9s %11s %9s %9s %11s\n", "interval", "how", "deadline", "rows/wake", "median", "p99", "reader CPU");
    for (size_t g = 0; g < sizeof gap / sizeof *gap; g++) {
        for (size_t p = 0; p < sizeof P / sizeof *P; p++) {
            struct run r = { .mech = P[p].m, .rows_per_block = 512, .interval_ns = gap[g],
                             .deadline_ns = P[p].deadline, .total_rows = 500000000u / gap[g] };
            if (r.total_rows > MAXLAT) r.total_rows = MAXLAT;
            go(&r);
            qsort(r.lat, r.nlat, sizeof *r.lat, cmp_u32);
            printf("%6llu us %6s %6llu us %11.1f %6.1f us %6.1f us %8.0f ns\n",
                   (unsigned long long)gap[g] / 1000, NAME[r.mech], (unsigned long long)r.deadline_ns / 1000,
                   (double)r.got / (double)r.wakes, r.lat[r.nlat / 2] / 1e3, r.lat[r.nlat * 99 / 100] / 1e3,
                   (double)r.reader_cpu_ns / (double)r.got);
            free(r.lat);
        }
    }
}

int main(void) {
    printf("page %ld bytes, %ld CPUs\n", sysconf(_SC_PAGESIZE), sysconf(_SC_NPROCESSORS_ONLN));
    sleeping_reader();
    stream();
    latency();
    return 0;
}
