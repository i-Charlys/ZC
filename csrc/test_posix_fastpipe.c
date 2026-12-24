#define _POSIX_C_SOURCE 200809L

#include <assert.h>
#include <errno.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

#include "zc_posix_fastpipe.h"

static uint64_t now_ns(void) {
    struct timespec ts;
    int rc = clock_gettime(CLOCK_MONOTONIC, &ts);
    assert(rc == 0);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static uint64_t fnv1a_update(uint64_t h, const uint8_t *data, size_t n) {
    size_t i;
    for (i = 0; i < n; ++i) {
        h ^= (uint64_t)data[i];
        h *= 1099511628211ULL;
    }
    return h;
}

static void test_invalid_args_and_capacity(void) {
    ZcPosixFastPipe fp;
    uint8_t ring[64];
    uint8_t buf[16];

    errno = 0;
    assert(zc_fp_init(NULL, 64u, true) == -1 && errno == EINVAL);
    errno = 0;
    assert(zc_fp_init(&fp, 0u, true) == -1 && errno == EINVAL);
    errno = 0;
    assert(zc_fp_init(&fp, 3u, true) == -1 && errno == EINVAL);
    errno = 0;
    assert(zc_fp_init(&fp, 12u, true) == -1 && errno == EINVAL);
    errno = 0;
    assert(zc_fp_init(&fp, 65u, true) == -1 && errno == EINVAL);
    assert(zc_fp_init(&fp, 64u, true) == 0);

    errno = 0;
    assert(zc_fp_read(NULL, ring, buf, 4u) == -1 && errno == EINVAL);
    errno = 0;
    assert(zc_fp_read(&fp, NULL, buf, 4u) == -1 && errno == EINVAL);
    errno = 0;
    assert(zc_fp_read(&fp, ring, NULL, 4u) == -1 && errno == EINVAL);
    errno = 0;
    assert(zc_fp_write(NULL, ring, buf, 4u) == -1 && errno == EINVAL);
    errno = 0;
    assert(zc_fp_write(&fp, NULL, buf, 4u) == -1 && errno == EINVAL);
    errno = 0;
    assert(zc_fp_write(&fp, ring, NULL, 4u) == -1 && errno == EINVAL);
    errno = 0;
    assert(zc_fp_close_read(NULL) == -1 && errno == EINVAL);
    errno = 0;
    assert(zc_fp_close_write(NULL) == -1 && errno == EINVAL);
    assert(zc_fp_read(&fp, ring, buf, 0u) == 0);
    assert(zc_fp_write(&fp, ring, buf, 0u) == 0);
    printf("[PASS] test_invalid_args_and_capacity\n");
}

static void test_stream_wraparound_partial_and_nonblock(void) {
    ZcPosixFastPipe fp;
    uint8_t ring[16];
    uint8_t out[32];
    const uint8_t msg1[] = "0123456789ab";
    const uint8_t msg2[] = "ABCDEFGHIJ";
    const uint8_t msg3[] = "zzzzzzzzzzzz";
    ptrdiff_t n;

    assert(zc_fp_init(&fp, 16u, true) == 0);

    /* Non-blocking empty read -> EAGAIN */
    errno = 0;
    assert(zc_fp_read(&fp, ring, out, 4u) == -1 && errno == EAGAIN);

    /* Write 12 bytes, read 10 bytes -> leaves 2 bytes near end of ring */
    assert(zc_fp_write(&fp, ring, msg1, 12u) == 12);
    assert(zc_fp_read(&fp, ring, out, 10u) == 10);
    assert(memcmp(out, msg1, 10u) == 0);

    /* Write 10 bytes wrapping across boundary (off=12, first=4, second=6) */
    assert(zc_fp_write(&fp, ring, msg2, 10u) == 10);

    /* Partial write: 12 used of 16, only 4 bytes free */
    n = zc_fp_write(&fp, ring, msg3, 12u);
    assert(n == 4);

    /* Ring is now full: non-blocking write -> EAGAIN */
    errno = 0;
    assert(zc_fp_write(&fp, ring, msg3, 1u) == -1 && errno == EAGAIN);

    /* Read all 16 bytes across wraparound */
    memset(out, 0, sizeof(out));
    assert(zc_fp_read(&fp, ring, out, 32u) == 16);
    assert(memcmp(out, "abABCDEFGHIJzzzz", 16u) == 0);

    /* Empty again -> EAGAIN */
    errno = 0;
    assert(zc_fp_read(&fp, ring, out, 1u) == -1 && errno == EAGAIN);
    printf("[PASS] test_stream_wraparound_partial_and_nonblock\n");
}

static void test_eof_epipe_ebadf(void) {
    ZcPosixFastPipe fp;
    uint8_t ring[32];
    uint8_t out[32];
    const uint8_t payload[] = "hello-fastpipe";

    /* EOF after writer close (drains remaining bytes first) */
    assert(zc_fp_init(&fp, 32u, false) == 0);
    assert(zc_fp_write(&fp, ring, payload, sizeof(payload)) == (ptrdiff_t)sizeof(payload));
    assert(zc_fp_close_write(&fp) == 0);
    errno = 0;
    assert(zc_fp_close_write(&fp) == -1 && errno == EBADF);
    errno = 0;
    assert(zc_fp_write(&fp, ring, payload, 1u) == -1 && errno == EBADF);

    memset(out, 0, sizeof(out));
    assert(zc_fp_read(&fp, ring, out, sizeof(out)) == (ptrdiff_t)sizeof(payload));
    assert(memcmp(out, payload, sizeof(payload)) == 0);
    assert(zc_fp_read(&fp, ring, out, sizeof(out)) == 0); /* EOF */

    /* Double-close read & read on closed read-end -> EBADF */
    assert(zc_fp_close_read(&fp) == 0);
    errno = 0;
    assert(zc_fp_close_read(&fp) == -1 && errno == EBADF);
    errno = 0;
    assert(zc_fp_read(&fp, ring, out, 1u) == -1 && errno == EBADF);

    /* EPIPE after reader close */
    assert(zc_fp_init(&fp, 32u, false) == 0);
    assert(zc_fp_close_read(&fp) == 0);
    errno = 0;
    assert(zc_fp_write(&fp, ring, payload, 4u) == -1 && errno == EPIPE);
    printf("[PASS] test_eof_epipe_ebadf\n");
}

typedef struct StreamCtx {
    ZcPosixFastPipe fp;
    uint8_t ring[4096];
    size_t total_bytes;
    uint64_t tx_hash;
    uint64_t rx_hash;
} StreamCtx;

static void *stream_producer(void *arg) {
    StreamCtx *ctx = (StreamCtx *)arg;
    uint8_t chunk[257];
    size_t sent = 0;
    uint64_t h = 14695981039346656037ULL;
    uint32_t state = 0x12345678u;

    while (sent < ctx->total_bytes) {
        size_t want = (size_t)(state % 251u) + 1u;
        size_t i;
        size_t off = 0;
        if (want > ctx->total_bytes - sent) {
            want = ctx->total_bytes - sent;
        }
        for (i = 0; i < want; ++i) {
            state = state * 1664525u + 1013904223u;
            chunk[i] = (uint8_t)(state >> 24);
        }
        h = fnv1a_update(h, chunk, want);
        while (off < want) {
            ptrdiff_t n = zc_fp_write(&ctx->fp, ctx->ring, chunk + off, want - off);
            assert(n > 0);
            off += (size_t)n;
        }
        sent += want;
    }
    assert(zc_fp_close_write(&ctx->fp) == 0);
    ctx->tx_hash = h;
    return NULL;
}

static void *stream_consumer(void *arg) {
    StreamCtx *ctx = (StreamCtx *)arg;
    uint8_t buf[389];
    size_t got = 0;
    uint64_t h = 14695981039346656037ULL;

    for (;;) {
        ptrdiff_t n = zc_fp_read(&ctx->fp, ctx->ring, buf, sizeof(buf));
        if (n == 0) {
            break;
        }
        assert(n > 0);
        h = fnv1a_update(h, buf, (size_t)n);
        got += (size_t)n;
    }
    assert(got == ctx->total_bytes);
    assert(zc_fp_close_read(&ctx->fp) == 0);
    ctx->rx_hash = h;
    return NULL;
}

static void test_concurrent_pthread_stream(void) {
    StreamCtx *ctx = (StreamCtx *)calloc(1u, sizeof(StreamCtx));
    pthread_t prod, cons;
    assert(ctx != NULL);
    ctx->total_bytes = 2u * 1024u * 1024u;
    assert(zc_fp_init(&ctx->fp, (uint32_t)sizeof(ctx->ring), false) == 0);

    assert(pthread_create(&prod, NULL, stream_producer, ctx) == 0);
    assert(pthread_create(&cons, NULL, stream_consumer, ctx) == 0);
    assert(pthread_join(prod, NULL) == 0);
    assert(pthread_join(cons, NULL) == 0);
    assert(ctx->tx_hash == ctx->rx_hash);
    printf("[PASS] test_concurrent_pthread_stream (2 MiB, fnv1a=0x%016" PRIx64 ")\n", ctx->rx_hash);
    free(ctx);
}

#define BENCH_ITERS 100000u

typedef struct PosixBenchCtx {
    int p2c[2];
    int c2p[2];
} PosixBenchCtx;

static void *posix_pong_thread(void *arg) {
    PosixBenchCtx *ctx = (PosixBenchCtx *)arg;
    uint32_t i;
    uint64_t v = 0;
    for (i = 0; i < BENCH_ITERS; ++i) {
        ssize_t r = read(ctx->p2c[0], &v, sizeof(v));
        assert(r == (ssize_t)sizeof(v));
        v += 1u;
        r = write(ctx->c2p[1], &v, sizeof(v));
        assert(r == (ssize_t)sizeof(v));
    }
    return NULL;
}

typedef struct FastBenchCtx {
    ZcPosixFastPipe p2c;
    ZcPosixFastPipe c2p;
    _Alignas(64) uint8_t p2c_ring[1024];
    _Alignas(64) uint8_t c2p_ring[1024];
} FastBenchCtx;

static void *fast_pong_thread(void *arg) {
    FastBenchCtx *ctx = (FastBenchCtx *)arg;
    uint32_t i;
    uint64_t v = 0;
    for (i = 0; i < BENCH_ITERS; ++i) {
        ptrdiff_t r = zc_fp_read(&ctx->p2c, ctx->p2c_ring, &v, sizeof(v));
        assert(r == (ptrdiff_t)sizeof(v));
        v += 1u;
        r = zc_fp_write(&ctx->c2p, ctx->c2p_ring, &v, sizeof(v));
        assert(r == (ptrdiff_t)sizeof(v));
    }
    return NULL;
}

static void bench_ping_pong(void) {
    PosixBenchCtx pctx;
    FastBenchCtx fctx;
    pthread_t th;
    uint64_t t0, t1, posix_ns, fast_ns, v = 0;
    uint32_t i;

    assert(pipe(pctx.p2c) == 0);
    assert(pipe(pctx.c2p) == 0);
    assert(pthread_create(&th, NULL, posix_pong_thread, &pctx) == 0);
    t0 = now_ns();
    for (i = 0; i < BENCH_ITERS; ++i) {
        ssize_t w = write(pctx.p2c[1], &v, sizeof(v));
        assert(w == (ssize_t)sizeof(v));
        w = read(pctx.c2p[0], &v, sizeof(v));
        assert(w == (ssize_t)sizeof(v));
    }
    t1 = now_ns();
    assert(pthread_join(th, NULL) == 0);
    assert(v == (uint64_t)BENCH_ITERS);
    close(pctx.p2c[0]);
    close(pctx.p2c[1]);
    close(pctx.c2p[0]);
    close(pctx.c2p[1]);
    posix_ns = t1 - t0;

    memset(&fctx, 0, sizeof(fctx));
    assert(zc_fp_init(&fctx.p2c, (uint32_t)sizeof(fctx.p2c_ring), false) == 0);
    assert(zc_fp_init(&fctx.c2p, (uint32_t)sizeof(fctx.c2p_ring), false) == 0);
    v = 0;
    assert(pthread_create(&th, NULL, fast_pong_thread, &fctx) == 0);
    t0 = now_ns();
    for (i = 0; i < BENCH_ITERS; ++i) {
        ptrdiff_t w = zc_fp_write(&fctx.p2c, fctx.p2c_ring, &v, sizeof(v));
        assert(w == (ptrdiff_t)sizeof(v));
        w = zc_fp_read(&fctx.c2p, fctx.c2p_ring, &v, sizeof(v));
        assert(w == (ptrdiff_t)sizeof(v));
    }
    t1 = now_ns();
    assert(pthread_join(th, NULL) == 0);
    assert(v == (uint64_t)BENCH_ITERS);
    fast_ns = t1 - t0;

    {
        uint64_t posix_rt_ns = posix_ns / BENCH_ITERS;
        uint64_t fast_rt_ns = fast_ns / BENCH_ITERS;
        uint64_t ratio_x100 = (fast_ns > 0u) ? ((posix_ns * 100u) / fast_ns) : 0u;
        printf(
            "[BENCH] %u x 8B ping-pong: POSIX pipe() = %" PRIu64 " ns/rt, "
            "ZcPosixFastPipe = %" PRIu64 " ns/rt, speedup = %" PRIu64 ".%02" PRIu64 "x\n",
            (unsigned)BENCH_ITERS,
            posix_rt_ns,
            fast_rt_ns,
            ratio_x100 / 100u,
            ratio_x100 % 100u
        );
    }
}

int main(void) {
    test_invalid_args_and_capacity();
    test_stream_wraparound_partial_and_nonblock();
    test_eof_epipe_ebadf();
    test_concurrent_pthread_stream();
    bench_ping_pong();
    printf("[ALL PASS] test_posix_fastpipe\n");
    return 0;
}
