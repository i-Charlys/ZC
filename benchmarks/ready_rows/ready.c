/* N tasks wait; another core tells which ones have something to do. Linux only.
 *
 *   queue  : ids in a ring, one state machine step per id (an event loop)
 *   view   : the same ring, then ZC's current min view (csrc/zc_dbsp.h)
 *   bitmap : one "arrived" bit per task, ready = arrived AND waiting, taken all
 *            at once, asleep only when nothing is set
 *   bitmap-proc : bitmap, with the writer in another process
 *
 * ready VARIANT TASKS INTERVAL_NS EVENTS
 * prints: wall_ns_per_event reader_cpu_ns_per_event median_ns p99_ns rss_kib
 */
#define _GNU_SOURCE
#include <linux/futex.h>
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#include "../../csrc/zc_dbsp.h"

#define SAMPLE 64 /* one event in SAMPLE carries a timestamp */

struct task { uint64_t count, acc, pad[6]; };

static uint32_t tasks, ring_mask;
static uint64_t events, interval;
static int proc;
/* shared with the writer */
static _Atomic uint8_t *busy;
static uint64_t *sent;
static uint32_t *ring;
static _Atomic uint64_t *arrived, *summary;
static struct ctl {
    _Alignas(64) _Atomic uint32_t head;
    _Alignas(64) _Atomic uint32_t bell;
    _Alignas(64) _Atomic uint32_t sleeping;
    _Alignas(64) _Atomic uint64_t start;
} *ctl;
/* the reader's own */
static struct task *state;
static uint32_t *lat;
static uint64_t nlat, done;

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

static void *shared(size_t n) {
    void *p = mmap(NULL, n, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) { perror("mmap"); exit(1); }
    return p;
}

static void futex(_Atomic uint32_t *a, int op, uint32_t v) {
    syscall(SYS_futex, a, proc ? op : op | FUTEX_PRIVATE_FLAG, v, NULL, NULL, 0);
}

static inline void process(uint32_t i) {
    struct task *t = &state[i];
    t->count++;
    t->acc = (t->acc ^ i) * 0x100000001b3u + t->count;
    if (sent[i]) lat[nlat++] = (uint32_t)(now() - sent[i]);
    done++;
    atomic_store_explicit(&busy[i], 0, memory_order_release);
}

enum variant { QUEUE, VIEW, BITMAP };
static enum variant variant;

static void writer(void) {
    pin(0);
    uint64_t rng = 0x9E3779B97F4A7C15u, next = now();
    uint32_t head = 0;
    atomic_store(&ctl->start, next);
    for (uint64_t m = 0; m < events; m++) {
        if (interval) {
            next += interval;
            while (now() < next) { }
        }
        uint32_t i;
        do {
            rng ^= rng << 13, rng ^= rng >> 7, rng ^= rng << 17;
            i = (uint32_t)(((rng >> 32) * tasks) >> 32);
        } while (atomic_load_explicit(&busy[i], memory_order_acquire));
        atomic_store_explicit(&busy[i], 1, memory_order_relaxed);
        sent[i] = m % SAMPLE == 0 ? now() : 0;
        if (variant == BITMAP) {
            uint32_t w = i / 64;
            uint64_t s = 1ull << (w % 64);
            atomic_fetch_or(&arrived[w], 1ull << (i % 64));
            if (!(atomic_load(&summary[w / 64]) & s)) atomic_fetch_or(&summary[w / 64], s);
            if (atomic_load(&ctl->sleeping)) {
                atomic_fetch_add(&ctl->bell, 1);
                futex(&ctl->bell, FUTEX_WAKE, 1);
            }
        } else {
            ring[head & ring_mask] = i;
            atomic_store(&ctl->head, ++head);
            if (atomic_load(&ctl->sleeping)) futex(&ctl->head, FUTEX_WAKE, 1);
        }
    }
}

static void read_queue(ZcDbspMinMax *view, uint32_t *due) {
    uint32_t tail = 0;
    while (done < events) {
        uint32_t head = atomic_load_explicit(&ctl->head, memory_order_acquire);
        if (head == tail) {
            atomic_store(&ctl->sleeping, 1);
            if (atomic_load(&ctl->head) == tail) futex(&ctl->head, FUTEX_WAIT, tail);
            atomic_store(&ctl->sleeping, 0);
            continue;
        }
        if (!view) {
            while (tail != head) process(ring[tail++ & ring_mask]);
            continue;
        }
        /* What a ZC phase does today: update the view, then visit what is due. */
        int64_t t = (int64_t)now();
        while (tail != head) {
            zc_dbsp_minmax_apply_delta(view, ring[tail & ring_mask], t, 1);
            tail++;
        }
        uint32_t n = zc_dbsp_minmax_keys_upto(view, t, due, tasks);
        for (uint32_t k = 0; k < n; k++) {
            process(due[k]);
            zc_dbsp_minmax_apply_delta(view, due[k], t, -1);
        }
    }
}

static void read_bitmap(uint64_t *waiting, uint32_t words) {
    uint32_t sums = (words + 63) / 64;
    while (done < events) {
        uint64_t before = done;
        for (uint32_t s = 0; s < sums; s++) {
            if (!atomic_load_explicit(&summary[s], memory_order_relaxed)) continue;
            for (uint64_t u = atomic_exchange(&summary[s], 0); u; u &= u - 1) {
                uint32_t w = s * 64 + (uint32_t)__builtin_ctzll(u);
                for (uint64_t ready = atomic_exchange(&arrived[w], 0) & waiting[w]; ready; ready &= ready - 1)
                    process(w * 64 + (uint32_t)__builtin_ctzll(ready));
            }
        }
        if (done != before) continue;
        uint32_t seen = atomic_load(&ctl->bell);
        atomic_store(&ctl->sleeping, 1);
        uint32_t s = 0;
        while (s < sums && !atomic_load(&summary[s])) s++;
        if (s == sums) futex(&ctl->bell, FUTEX_WAIT, seen);
        atomic_store(&ctl->sleeping, 0);
    }
}

static void *writer_thread(void *arg) {
    (void)arg;
    writer();
    return NULL;
}

static int cmp_u32(const void *a, const void *b) {
    uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b;
    return (x > y) - (x < y);
}

int main(int argc, char **argv) {
    if (argc != 5) { fprintf(stderr, "usage: ready VARIANT TASKS INTERVAL_NS EVENTS\n"); return 2; }
    proc = strcmp(argv[1], "bitmap-proc") == 0;
    variant = strncmp(argv[1], "bitmap", 6) == 0 ? BITMAP : strcmp(argv[1], "view") == 0 ? VIEW : QUEUE;
    tasks = (uint32_t)atoll(argv[2]);
    interval = (uint64_t)atoll(argv[3]);
    events = (uint64_t)atoll(argv[4]);
    uint32_t cap = 1;
    while (cap < tasks) cap *= 2;
    ring_mask = cap - 1;
    uint32_t words = (tasks + 63) / 64;

    busy = shared(tasks);
    sent = shared(tasks * sizeof *sent);
    ctl = shared(sizeof *ctl);
    ring = shared(cap * sizeof *ring);
    arrived = shared(words * 8);
    summary = shared((words + 63) / 64 * 8);
    state = malloc(tasks * sizeof *state);
    memset(state, 0, tasks * sizeof *state);
    lat = malloc((events / SAMPLE + 2) * sizeof *lat);
    uint64_t *waiting = malloc(words * 8);
    memset(waiting, 0xff, words * 8);
    ZcDbspMinMax view;
    uint32_t *due = NULL;
    if (variant == VIEW) {
        size_t bytes = zc_dbsp_minmax_required_bytes(cap);
        if (zc_dbsp_minmax_init(&view, cap, malloc(bytes), bytes) != ZC_DBSP_OK) return 1;
        due = malloc(cap * sizeof *due);
    }

    pthread_t th;
    pid_t child = 0;
    if (proc) {
        child = fork();
        if (child == 0) { writer(); _exit(0); }
    } else {
        pthread_create(&th, NULL, writer_thread, NULL);
    }
    pin(1);
    uint64_t cpu = ns(CLOCK_THREAD_CPUTIME_ID);
    if (variant == BITMAP) read_bitmap(waiting, words);
    else read_queue(variant == VIEW ? &view : NULL, due);
    uint64_t wall = now() - atomic_load(&ctl->start);
    cpu = ns(CLOCK_THREAD_CPUTIME_ID) - cpu;
    if (proc) waitpid(child, NULL, 0);
    else pthread_join(th, NULL);

    uint64_t total = 0;
    for (uint32_t i = 0; i < tasks; i++) total += state[i].count;
    if (total != events) { fprintf(stderr, "lost events: %llu of %llu\n", (unsigned long long)total, (unsigned long long)events); return 1; }
    qsort(lat, nlat, sizeof *lat, cmp_u32);
    struct rusage u;
    getrusage(RUSAGE_SELF, &u);
    printf("%.1f %.1f %u %u %ld\n", (double)wall / (double)events, (double)cpu / (double)events,
           lat[nlat / 2], lat[nlat * 99 / 100], u.ru_maxrss);
    return 0;
}
