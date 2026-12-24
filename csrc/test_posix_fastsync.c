#define _POSIX_C_SOURCE 200809L

#include "zc_posix_fastsync.h"

#include <assert.h>
#include <errno.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <time.h>
#include <unistd.h>

#define BENCH_ITERS 500000
#define MT_THREADS 4
#define MT_ITERS_PER_THREAD 50000

static uint64_t now_ns(void) {
    struct timespec ts;
    int rc = clock_gettime(CLOCK_MONOTONIC, &ts);
    assert(rc == 0);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

/* -------------------------------------------------------------------------- */
/* Unit tests: ZcPosixFastMutex                                               */
/* -------------------------------------------------------------------------- */

static void test_mutex_elided(void) {
    ZcPosixFastMutex m;
    assert(zc_fm_init(NULL, true) == EINVAL);
    assert(zc_fm_lock(NULL) == EINVAL);
    assert(zc_fm_trylock(NULL) == EINVAL);
    assert(zc_fm_unlock(NULL) == EINVAL);
    assert(zc_fm_destroy(NULL) == EINVAL);

    assert(zc_fm_init(&m, true) == 0);
    assert(zc_fm_unlock(&m) == EPERM);

    assert(zc_fm_lock(&m) == 0);
    assert(zc_fm_lock(&m) == EDEADLK);
    assert(zc_fm_trylock(&m) == EBUSY);
    assert(zc_fm_destroy(&m) == EBUSY);

    assert(zc_fm_unlock(&m) == 0);
    assert(zc_fm_unlock(&m) == EPERM);

    assert(zc_fm_trylock(&m) == 0);
    assert(zc_fm_trylock(&m) == EBUSY);
    assert(zc_fm_unlock(&m) == 0);

    assert(zc_fm_destroy(&m) == 0);
    assert(zc_fm_lock(&m) == EINVAL);
    assert(zc_fm_trylock(&m) == EINVAL);
    assert(zc_fm_unlock(&m) == EINVAL);
    assert(zc_fm_destroy(&m) == EINVAL);
}

static void test_mutex_atomic(void) {
    ZcPosixFastMutex m;
    assert(zc_fm_init(&m, false) == 0);
    assert(zc_fm_unlock(&m) == EPERM);

    assert(zc_fm_lock(&m) == 0);
    assert(zc_fm_lock(&m) == EDEADLK);
    assert(zc_fm_trylock(&m) == EBUSY);
    assert(zc_fm_destroy(&m) == EBUSY);

    assert(zc_fm_unlock(&m) == 0);
    assert(zc_fm_unlock(&m) == EPERM);

    assert(zc_fm_trylock(&m) == 0);
    assert(zc_fm_lock(&m) == EDEADLK);
    assert(zc_fm_trylock(&m) == EBUSY);
    assert(zc_fm_unlock(&m) == 0);

    assert(zc_fm_destroy(&m) == 0);
    assert(zc_fm_lock(&m) == EINVAL);
    assert(zc_fm_trylock(&m) == EINVAL);
    assert(zc_fm_unlock(&m) == EINVAL);
    assert(zc_fm_destroy(&m) == EINVAL);
}

typedef struct MtCtx {
    ZcPosixFastMutex *mtx;
    uint64_t counter;
} MtCtx;

static void *mt_worker(void *arg) {
    MtCtx *ctx = (MtCtx *)arg;
    for (int i = 0; i < MT_ITERS_PER_THREAD; ++i) {
        int rc = zc_fm_lock(ctx->mtx);
        assert(rc == 0);
        ctx->counter += 1ULL;
        rc = zc_fm_unlock(ctx->mtx);
        assert(rc == 0);
    }
    return NULL;
}

static void test_mutex_concurrent(void) {
    ZcPosixFastMutex m;
    MtCtx ctx;
    pthread_t threads[MT_THREADS];

    assert(zc_fm_init(&m, false) == 0);
    ctx.mtx = &m;
    ctx.counter = 0ULL;

    for (int i = 0; i < MT_THREADS; ++i) {
        int rc = pthread_create(&threads[i], NULL, mt_worker, &ctx);
        assert(rc == 0);
    }
    for (int i = 0; i < MT_THREADS; ++i) {
        int rc = pthread_join(threads[i], NULL);
        assert(rc == 0);
    }

    assert(ctx.counter == (uint64_t)MT_THREADS * (uint64_t)MT_ITERS_PER_THREAD);
    assert(zc_fm_destroy(&m) == 0);
}

/* -------------------------------------------------------------------------- */
/* Unit tests: ZcPosixFastSem                                                 */
/* -------------------------------------------------------------------------- */

static void test_sem(void) {
    ZcPosixFastSem s;
    int32_t val = -1;

    assert(zc_fsem_init(NULL, 0, 4) == EINVAL);
    assert(zc_fsem_init(&s, -1, 4) == EINVAL);
    assert(zc_fsem_init(&s, 5, 4) == EINVAL);
    assert(zc_fsem_init(&s, 0, 0) == EINVAL);
    assert(zc_fsem_init(&s, 0, -2) == EINVAL);
    assert(zc_fsem_trywait(NULL) == EINVAL);
    assert(zc_fsem_post(NULL) == EINVAL);
    assert(zc_fsem_getvalue(NULL, &val) == EINVAL);
    assert(zc_fsem_destroy(NULL) == EINVAL);

    assert(zc_fsem_init(&s, 1, 3) == 0);
    assert(zc_fsem_getvalue(&s, NULL) == EINVAL);
    assert(zc_fsem_getvalue(&s, &val) == 0 && val == 1);

    assert(zc_fsem_trywait(&s) == 0);
    assert(zc_fsem_getvalue(&s, &val) == 0 && val == 0);
    assert(zc_fsem_trywait(&s) == EAGAIN);

    assert(zc_fsem_post(&s) == 0);
    assert(zc_fsem_post(&s) == 0);
    assert(zc_fsem_post(&s) == 0);
    assert(zc_fsem_getvalue(&s, &val) == 0 && val == 3);
    assert(zc_fsem_post(&s) == EOVERFLOW);
    assert(zc_fsem_getvalue(&s, &val) == 0 && val == 3);

    assert(zc_fsem_destroy(&s) == 0);
    assert(zc_fsem_trywait(&s) == EINVAL);
    assert(zc_fsem_post(&s) == EINVAL);
    assert(zc_fsem_getvalue(&s, &val) == EINVAL);
    assert(zc_fsem_destroy(&s) == EINVAL);
}

/* -------------------------------------------------------------------------- */
/* Unit tests: ZcPosixFastIdCache                                             */
/* -------------------------------------------------------------------------- */

static void test_id_cache(void) {
    ZcPosixFastIdCache c;
    assert(zc_fic_init(NULL, 1u, 2u, 3u) == EINVAL);
    assert(zc_fic_invalidate_epoch(NULL, 1u, 2u, 3u) == EINVAL);
    assert(zc_fic_getpid(NULL) == 0u);
    assert(zc_fic_getuid(NULL) == 0u);
    assert(zc_fic_getgid(NULL) == 0u);

    uint32_t pid0 = (uint32_t)getpid();
    uint32_t uid0 = (uint32_t)getuid();
    uint32_t gid0 = (uint32_t)getgid();

    assert(zc_fic_init(&c, pid0, uid0, gid0) == 0);
    assert(zc_fic_getpid(&c) == pid0);
    assert(zc_fic_getuid(&c) == uid0);
    assert(zc_fic_getgid(&c) == gid0);
    assert(atomic_load_explicit(&c.epoch, memory_order_acquire) == 0u);

    /* Simulate fork() changing pid */
    assert(zc_fic_invalidate_epoch(&c, pid0 + 42u, uid0, gid0) == 0);
    assert(zc_fic_getpid(&c) == pid0 + 42u);
    assert(zc_fic_getuid(&c) == uid0);
    assert(zc_fic_getgid(&c) == gid0);
    assert(atomic_load_explicit(&c.epoch, memory_order_acquire) == 2u);

    /* Simulate setuid()/setgid() */
    assert(zc_fic_invalidate_epoch(&c, pid0 + 42u, 1001u, 1002u) == 0);
    assert(zc_fic_getpid(&c) == pid0 + 42u);
    assert(zc_fic_getuid(&c) == 1001u);
    assert(zc_fic_getgid(&c) == 1002u);
    assert(atomic_load_explicit(&c.epoch, memory_order_acquire) == 4u);
}

/* -------------------------------------------------------------------------- */
/* Benchmarks                                                                 */
/* -------------------------------------------------------------------------- */

static void bench_mutex_and_id(void) {
    volatile uint64_t sink = 0ULL;

    /* 1. pthread_mutex_lock/unlock vs elided ZcPosixFastMutex */
    pthread_mutex_t pm;
    assert(pthread_mutex_init(&pm, NULL) == 0);
    uint64_t t0 = now_ns();
    for (int i = 0; i < BENCH_ITERS; ++i) {
        int rc = pthread_mutex_lock(&pm);
        assert(rc == 0);
        sink += 1ULL;
        rc = pthread_mutex_unlock(&pm);
        assert(rc == 0);
    }
    uint64_t t1 = now_ns();
    assert(pthread_mutex_destroy(&pm) == 0);

    ZcPosixFastMutex fm;
    assert(zc_fm_init(&fm, true) == 0);
    uint64_t t2 = now_ns();
    for (int i = 0; i < BENCH_ITERS; ++i) {
        int rc = zc_fm_lock(&fm);
        assert(rc == 0);
        sink += 1ULL;
        rc = zc_fm_unlock(&fm);
        assert(rc == 0);
    }
    uint64_t t3 = now_ns();
    assert(zc_fm_destroy(&fm) == 0);

    uint64_t pm_ns = t1 - t0;
    uint64_t fm_ns = t3 - t2;

    /* 2. getpid() vs ZcPosixFastIdCache */
    uint64_t t4 = now_ns();
    for (int i = 0; i < BENCH_ITERS; ++i) {
        sink += (uint64_t)getpid();
    }
    uint64_t t5 = now_ns();

    ZcPosixFastIdCache cache;
    assert(zc_fic_init(&cache, (uint32_t)getpid(), (uint32_t)getuid(), (uint32_t)getgid()) == 0);
    uint64_t t6 = now_ns();
    for (int i = 0; i < BENCH_ITERS; ++i) {
        sink += (uint64_t)zc_fic_getpid(&cache);
    }
    uint64_t t7 = now_ns();

    uint64_t gp_ns = t5 - t4;
    uint64_t ic_ns = t7 - t6;

    printf("BENCH mutex (%d cycles): pthread=%llu ns, elided_fast=%llu ns, speedup=%llu.%02llux\n",
           BENCH_ITERS,
           (unsigned long long)pm_ns,
           (unsigned long long)fm_ns,
           (unsigned long long)(fm_ns ? (pm_ns / fm_ns) : 0ULL),
           (unsigned long long)(fm_ns ? ((pm_ns * 100ULL / fm_ns) % 100ULL) : 0ULL));
    printf("BENCH getpid (%d calls): getpid=%llu ns, fast_cache=%llu ns, speedup=%llu.%02llux\n",
           BENCH_ITERS,
           (unsigned long long)gp_ns,
           (unsigned long long)ic_ns,
           (unsigned long long)(ic_ns ? (gp_ns / ic_ns) : 0ULL),
           (unsigned long long)(ic_ns ? ((gp_ns * 100ULL / ic_ns) % 100ULL) : 0ULL));
    printf("BENCH sink=%llu\n", (unsigned long long)sink);
}

int main(void) {
    test_mutex_elided();
    test_mutex_atomic();
    test_mutex_concurrent();
    test_sem();
    test_id_cache();
    printf("PASS: test_posix_fastsync unit tests (mutex elided/atomic/concurrent, sem, id_cache)\n");
    bench_mutex_and_id();
    return 0;
}
