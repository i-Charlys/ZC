/* The hand-written part shared by walls.zc and walls.c: the producer on another
 * core, the ring it fills, and the timing. Linux only.
 *
 * Arguments come from the environment: W_SOURCES, W_EACH (values per source),
 * W_INTERVAL (ns between values, 0 = full speed).
 */
#ifndef WALLS_H
#define WALLS_H
#ifndef _DEFAULT_SOURCE
#define _DEFAULT_SOURCE
#endif
#include <linux/futex.h>
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/resource.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>

#define W_RING 65536u
#define W_SAMPLE 64
#define W_GATHER 256u

typedef struct { uint32_t src, val; uint64_t t; } w_msg;

static w_msg w_ring[W_RING];
static _Alignas(64) _Atomic uint32_t w_head, w_tail, w_sleeping;
static uint32_t w_sources, w_each, *w_order, *w_lat;
static uint64_t w_interval, w_total, w_start, w_nlat, w_batches, w_sleeps;
static uint32_t w_from, w_to; /* the batch the reader holds */
static pthread_t w_thread;

static inline uint64_t w_now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000u + (uint64_t)t.tv_nsec;
}

static uint32_t w_spin, w_batch, w_quiet;

static inline void w_relax(void) {
#if defined(__x86_64__)
    __builtin_ia32_pause();
#elif defined(__aarch64__)
    __asm__ volatile("yield");
#endif
}

static void w_pin(int cpu) { /* cpu < 64 */
    unsigned long mask = 1UL << cpu;
    syscall(SYS_sched_setaffinity, 0, sizeof mask, &mask);
}

static long w_env(const char *name, long fallback) {
    const char *v = getenv(name);
    return v ? atol(v) : fallback;
}

/* Every source sends `each` values; the whole lot is shuffled (same seed and
 * same values in the Go and Rust programs). */
static uint32_t w_value(uint32_t src, uint32_t k) { return (src * 2654435761u + k * 40503u) % 1000u; }

static void *w_producer(void *arg) {
    (void)arg;
    w_pin(0);
    uint32_t head = 0, tail = 0;
    uint64_t next = w_now();
    w_start = next;
    for (uint64_t m = 0; m < w_total; m++) {
        if (w_interval) {
            next += w_interval;
            while (w_now() < next) { }
        }
        while (head - tail >= W_RING) {
            tail = atomic_load_explicit(&w_tail, memory_order_acquire);
            if (head - tail >= W_RING) sched_yield();
        }
        uint32_t id = w_order[m], src = id / w_each, k = id % w_each;
        w_ring[head % W_RING] = (w_msg){ src, w_value(src, k), m % W_SAMPLE == 0 ? w_now() : 0 };
        atomic_store(&w_head, ++head);
        if (atomic_load(&w_sleeping)) syscall(SYS_futex, &w_head, FUTEX_WAKE_PRIVATE, 1, NULL, NULL, 0);
    }
    return NULL;
}

static inline void w_open(void) {
    w_sources = (uint32_t)w_env("W_SOURCES", 10000);
    w_each = (uint32_t)w_env("W_EACH", 400);
    w_interval = (uint64_t)w_env("W_INTERVAL", 0);
    w_spin = (uint32_t)w_env("W_SPIN", 1000);
    w_batch = (uint32_t)w_env("W_BATCH", 1); /* values worth waiting (a moment) for */
    w_quiet = (uint32_t)w_env("W_QUIET", 0); /* or: keep waiting while more keep coming */
    w_total = (uint64_t)w_sources * w_each;
    w_order = malloc(w_total * sizeof *w_order);
    w_lat = malloc((w_total / W_SAMPLE + 2) * sizeof *w_lat);
    for (uint64_t i = 0; i < w_total; i++) w_order[i] = (uint32_t)i;
    uint64_t rng = 0x9E3779B97F4A7C15u;
    for (uint64_t i = w_total - 1; i > 0; i--) {
        rng ^= rng << 13, rng ^= rng >> 7, rng ^= rng << 17;
        uint64_t j = rng % (i + 1);
        uint32_t t = w_order[i];
        w_order[i] = w_order[j], w_order[j] = t;
    }
    pthread_create(&w_thread, NULL, w_producer, NULL);
    w_pin(1);
}

/* The one blocking call: gives back the last batch, then returns how many values
 * are there now, asleep only if there are none. */
static inline int64_t w_take(void) {
    w_from = w_to;
    atomic_store_explicit(&w_tail, w_from, memory_order_release);
    for (uint32_t tries = 0;; tries++) {
        uint32_t head = atomic_load_explicit(&w_head, memory_order_acquire);
        if (head - w_from < w_batch && tries < w_spin) { /* let a batch build up */ /* Go and Tokio also spin before sleeping */
            w_relax();
            continue;
        }
        if (head != w_from) {
            /* Gather while values keep arriving; a pause in the flow ends the batch,
             * so a lone value is not held back. */
            while (w_quiet && head - w_from < W_GATHER) {
                for (uint32_t q = 0; q < w_quiet; q++) w_relax();
                uint32_t again = atomic_load_explicit(&w_head, memory_order_acquire);
                if (again == head) break;
                head = again;
            }
            w_to = head;
            w_batches++;
            return (int64_t)(head - w_from);
        }
        w_sleeps++;
        atomic_store(&w_sleeping, 1);
        if (atomic_load(&w_head) == w_from) syscall(SYS_futex, &w_head, FUTEX_WAIT_PRIVATE, w_from, NULL, NULL, 0);
        atomic_store(&w_sleeping, 0);
        tries = 0;
    }
}

static inline int64_t w_src(int64_t i) { return w_ring[(w_from + (uint32_t)i) % W_RING].src; }
static inline int64_t w_val(int64_t i) { return w_ring[(w_from + (uint32_t)i) % W_RING].val; }
static inline void w_seen(int64_t i) {
    uint64_t t = w_ring[(w_from + (uint32_t)i) % W_RING].t;
    if (t) w_lat[w_nlat++] = (uint32_t)(w_now() - t);
}
static inline int64_t w_expected(void) { return (int64_t)w_total; }
static inline int64_t w_count(void) { return w_env("W_SOURCES", 10000); }
static inline int64_t w_per_source(void) { return w_env("W_EACH", 400); }

static int w_cmp(const void *a, const void *b) {
    uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b;
    return (x > y) - (x < y);
}

/* checksum total_ms median_ns p99_ns rss_kib batches sleeps */
static inline void w_report(int64_t checksum) {
    uint64_t wall = w_now() - w_start;
    pthread_join(w_thread, NULL);
    qsort(w_lat, w_nlat, sizeof *w_lat, w_cmp);
    struct rusage u;
    getrusage(RUSAGE_SELF, &u);
    printf("%lld %.2f %u %u %ld %llu %llu\n", (long long)checksum, wall / 1e6, w_lat[w_nlat / 2], w_lat[w_nlat * 99 / 100],
           u.ru_maxrss, (unsigned long long)w_batches, (unsigned long long)w_sleeps);
}

#endif /* WALLS_H */
