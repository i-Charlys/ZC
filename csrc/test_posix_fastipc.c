#define _POSIX_C_SOURCE 200809L
#define _DEFAULT_SOURCE

#include <assert.h>
#include <errno.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <time.h>
#include <unistd.h>

#include "zc_posix_fastipc.h"

static uint64_t now_ns(void) {
    struct timespec ts;
    int rc = clock_gettime(CLOCK_MONOTONIC, &ts);
    assert(rc == 0);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

/* =========================================================================
 * Unit tests: ZcPosixFastSockPair
 * ========================================================================= */

static void test_fsp_invalid_args(void) {
    ZcPosixFastSockPair sp;
    _Alignas(64) uint8_t b0[64];
    _Alignas(64) uint8_t b1[64];
    uint8_t msg[8] = {1, 2, 3, 4, 5, 6, 7, 8};

    errno = 0;
    assert(zc_fsp_init(NULL, b0, b1, 64, true) == -1 && errno == EINVAL);
    errno = 0;
    assert(zc_fsp_init(&sp, NULL, b1, 64, true) == -1 && errno == EINVAL);
    errno = 0;
    assert(zc_fsp_init(&sp, b0, NULL, 64, true) == -1 && errno == EINVAL);
    errno = 0;
    assert(zc_fsp_init(&sp, b0, b1, 0, true) == -1 && errno == EINVAL);
    errno = 0;
    assert(zc_fsp_init(&sp, b0, b1, 63, true) == -1 && errno == EINVAL);
    errno = 0;
    assert(zc_fsp_init(&sp, b0, b1, (size_t)UINT32_MAX + 1u, true) == -1 && errno == EINVAL);

    assert(zc_fsp_init(&sp, b0, b1, 64, true) == 0);
    errno = 0;
    assert(zc_fsp_send(&sp, 2, msg, sizeof(msg)) == -1 && errno == EINVAL);
    errno = 0;
    assert(zc_fsp_recv(&sp, -1, msg, sizeof(msg)) == -1 && errno == EINVAL);
    errno = 0;
    assert(zc_fsp_close(&sp, 2) == -1 && errno == EINVAL);
    errno = 0;
    assert(zc_fsp_send(&sp, 0, NULL, 4) == -1 && errno == EINVAL);
    errno = 0;
    assert(zc_fsp_recv(&sp, 1, NULL, 4) == -1 && errno == EINVAL);
    assert(zc_fsp_send(&sp, 0, NULL, 0) == 0);
    assert(zc_fsp_recv(&sp, 1, NULL, 0) == 0);
}

static void test_fsp_duplex_and_wraparound(void) {
    ZcPosixFastSockPair sp;
    _Alignas(64) uint8_t b0[32];
    _Alignas(64) uint8_t b1[32];
    uint8_t tx[20];
    uint8_t rx[20];
    size_t round;

    assert(zc_fsp_init(&sp, b0, b1, 32, true) == 0);

    for (round = 0; round < 100; round++) {
        size_t i;
        for (i = 0; i < sizeof(tx); i++) {
            tx[i] = (uint8_t)((round * 7u + i) & 0xffu);
        }
        assert(zc_fsp_send(&sp, 0, tx, sizeof(tx)) == (ptrdiff_t)sizeof(tx));
        assert(zc_fsp_send(&sp, 1, tx, sizeof(tx)) == (ptrdiff_t)sizeof(tx));

        memset(rx, 0, sizeof(rx));
        assert(zc_fsp_recv(&sp, 1, rx, sizeof(rx)) == (ptrdiff_t)sizeof(rx));
        assert(memcmp(tx, rx, sizeof(tx)) == 0);

        memset(rx, 0, sizeof(rx));
        assert(zc_fsp_recv(&sp, 0, rx, sizeof(rx)) == (ptrdiff_t)sizeof(rx));
        assert(memcmp(tx, rx, sizeof(tx)) == 0);
    }

    assert(zc_fsp_close(&sp, 0) == 0);
    assert(zc_fsp_close(&sp, 1) == 0);
}

static void test_fsp_errors_eof_epipe_ebadf_eagain(void) {
    ZcPosixFastSockPair sp;
    _Alignas(64) uint8_t b0[16];
    _Alignas(64) uint8_t b1[16];
    uint8_t data[16];
    uint8_t out[16];

    memset(data, 0xAB, sizeof(data));
    assert(zc_fsp_init(&sp, b0, b1, 16, true) == 0);

    /* Empty non-blocking recv -> EAGAIN */
    errno = 0;
    assert(zc_fsp_recv(&sp, 0, out, 4) == -1 && errno == EAGAIN);
    errno = 0;
    assert(zc_fsp_recv(&sp, 1, out, 4) == -1 && errno == EAGAIN);

    /* Fill end 0 -> 1 completely, then next send -> EAGAIN */
    assert(zc_fsp_send(&sp, 0, data, 16) == 16);
    errno = 0;
    assert(zc_fsp_send(&sp, 0, data, 1) == -1 && errno == EAGAIN);

    /* Close end 0: end 1 can still drain queued bytes, then gets EOF=0 */
    assert(zc_fsp_close(&sp, 0) == 0);
    /* Double close -> EBADF */
    errno = 0;
    assert(zc_fsp_close(&sp, 0) == -1 && errno == EBADF);
    /* Closed end 0 send/recv -> EBADF */
    errno = 0;
    assert(zc_fsp_send(&sp, 0, data, 1) == -1 && errno == EBADF);
    errno = 0;
    assert(zc_fsp_recv(&sp, 0, out, 1) == -1 && errno == EBADF);
    /* Peer send to closed end 0 -> EPIPE */
    errno = 0;
    assert(zc_fsp_send(&sp, 1, data, 1) == -1 && errno == EPIPE);

    /* Drain final bytes on end 1 */
    memset(out, 0, sizeof(out));
    assert(zc_fsp_recv(&sp, 1, out, 16) == 16);
    assert(memcmp(data, out, 16) == 0);
    /* Next recv on end 1 -> EOF (0) */
    assert(zc_fsp_recv(&sp, 1, out, 16) == 0);

    assert(zc_fsp_close(&sp, 1) == 0);
    errno = 0;
    assert(zc_fsp_close(&sp, 1) == -1 && errno == EBADF);
}

typedef struct PingPongCtx {
    ZcPosixFastSockPairBuf *spb;
    uint32_t iters;
} PingPongCtx;

static void *pingpong_worker(void *arg) {
    PingPongCtx *ctx = (PingPongCtx *)arg;
    uint32_t i;
    for (i = 0; i < ctx->iters; i++) {
        uint64_t v = 0u;
        ptrdiff_t r = zc_fsp_recv(&ctx->spb->sp, 1, &v, sizeof(v));
        assert(r == (ptrdiff_t)sizeof(v));
        assert(v == (uint64_t)i);
        v += 1000000ULL;
        r = zc_fsp_send(&ctx->spb->sp, 1, &v, sizeof(v));
        assert(r == (ptrdiff_t)sizeof(v));
    }
    return NULL;
}

static void test_fsp_concurrent_pingpong(void) {
    static ZcPosixFastSockPairBuf spb;
    pthread_t th;
    PingPongCtx ctx;
    uint32_t i;

    assert(zc_fsp_buf_init(&spb, false) == 0);
    ctx.spb = &spb;
    ctx.iters = 50000u;

    assert(pthread_create(&th, NULL, pingpong_worker, &ctx) == 0);
    for (i = 0; i < ctx.iters; i++) {
        uint64_t v = (uint64_t)i;
        uint64_t echo = 0u;
        assert(zc_fsp_send(&spb.sp, 0, &v, sizeof(v)) == (ptrdiff_t)sizeof(v));
        assert(zc_fsp_recv(&spb.sp, 0, &echo, sizeof(echo)) == (ptrdiff_t)sizeof(echo));
        assert(echo == (uint64_t)i + 1000000ULL);
    }
    assert(pthread_join(th, NULL) == 0);
    assert(zc_fsp_close(&spb.sp, 0) == 0);
    assert(zc_fsp_close(&spb.sp, 1) == 0);
}

/* =========================================================================
 * Unit tests: ZcPosixFastAnonMmap
 * ========================================================================= */

static void test_fam_unit(void) {
    _Alignas(64) uint8_t backing[4096];
    ZcPosixFastAnonMmap arena;
    void *p1 = NULL;
    void *p2 = NULL;
    void *p3 = NULL;
    uint8_t *b;
    size_t i;

    /* Invalid init */
    errno = 0;
    assert(zc_fam_init(NULL, backing, sizeof(backing)) == -1 && errno == EINVAL);
    errno = 0;
    assert(zc_fam_init(&arena, NULL, sizeof(backing)) == -1 && errno == EINVAL);
    errno = 0;
    assert(zc_fam_init(&arena, backing, 32) == -1 && errno == EINVAL);
    errno = 0;
    assert(zc_fam_init(&arena, backing + 1, 1024) == -1 && errno == EINVAL);
    errno = 0;
    assert(zc_fam_init(&arena, backing, 100) == -1 && errno == EINVAL);

    /* Fill backing with sentinel so zero-fill guarantee is actually tested */
    memset(backing, 0xCC, sizeof(backing));
    assert(zc_fam_init(&arena, backing, sizeof(backing)) == 0);

    /* EINVAL & overflow */
    errno = 0;
    assert(zc_fam_mmap(&arena, 0, &p1) == -1 && errno == EINVAL);
    errno = 0;
    assert(zc_fam_mmap(&arena, 64, NULL) == -1 && errno == EINVAL);
    errno = 0;
    assert(zc_fam_mmap(&arena, SIZE_MAX, &p1) == -1 && errno == ENOMEM);
    errno = 0;
    assert(zc_fam_mmap(&arena, sizeof(backing) + 1u, &p1) == -1 && errno == ENOMEM);

    /* Alignment + zero-fill */
    assert(zc_fam_mmap(&arena, 13, &p1) == 0);
    assert(p1 != NULL);
    assert((((uintptr_t)p1) & 63u) == 0u);
    b = (uint8_t *)p1;
    for (i = 0; i < 64; i++) {
        assert(b[i] == 0u);
    }
    memset(p1, 0x55, 64);

    /* LIFO rewind + re-zero on realloc */
    assert(zc_fam_munmap(&arena, p1, 13) == 0);
    assert(arena.offset == 0u);
    assert(arena.live_bytes == 0u);

    assert(zc_fam_mmap(&arena, 1024, &p1) == 0);
    assert(zc_fam_mmap(&arena, 1024, &p2) == 0);
    assert(zc_fam_mmap(&arena, 2048, &p3) == 0);
    assert(arena.offset == 4096u);

    /* Exhausted -> ENOMEM */
    errno = 0;
    assert(zc_fam_mmap(&arena, 1, &p3) == -1 && errno == ENOMEM);

    /* Out-of-order munmap records free slot & reuses with zero-fill */
    memset(p2, 0x77, 1024);
    assert(zc_fam_munmap(&arena, p2, 1024) == 0);
    assert(arena.free_count == 1u);
    assert(zc_fam_mmap(&arena, 512, &p2) == 0);
    b = (uint8_t *)p2;
    for (i = 0; i < 512; i++) {
        assert(b[i] == 0u);
    }

    /* Invalid munmap cases */
    errno = 0;
    assert(zc_fam_munmap(&arena, NULL, 64) == -1 && errno == EINVAL);
    errno = 0;
    assert(zc_fam_munmap(&arena, p1, 0) == -1 && errno == EINVAL);
    errno = 0;
    assert(zc_fam_munmap(&arena, backing + 1, 64) == -1 && errno == EINVAL);
    errno = 0;
    assert(zc_fam_munmap(&arena, backing, SIZE_MAX) == -1 && errno == EINVAL);
    errno = 0;
    assert(zc_fam_munmap(&arena, p1, 8192) == -1 && errno == EINVAL);

    zc_fam_reset(&arena);
    assert(arena.offset == 0u);
    assert(arena.live_bytes == 0u);
    assert(arena.free_count == 0u);
}

/* =========================================================================
 * Live A/B Benchmarks
 * ========================================================================= */

static void bench_socketpair_vs_fast(void) {
    enum { ITERS = 50000 };
    int sv[2];
    uint64_t t0, t1, sock_ns, fast_ns;
    int i;
    static ZcPosixFastSockPairBuf spb;

    /* Kernel socketpair(AF_UNIX, SOCK_STREAM) */
    assert(socketpair(AF_UNIX, SOCK_STREAM, 0, sv) == 0);
    t0 = now_ns();
    for (i = 0; i < ITERS; i++) {
        uint64_t msg = (uint64_t)i;
        uint64_t rx = 0u;
        ssize_t w = write(sv[0], &msg, sizeof(msg));
        ssize_t r = read(sv[1], &rx, sizeof(rx));
        assert(w == (ssize_t)sizeof(msg) && r == (ssize_t)sizeof(rx) && rx == msg);
        w = write(sv[1], &rx, sizeof(rx));
        r = read(sv[0], &msg, sizeof(msg));
        assert(w == (ssize_t)sizeof(rx) && r == (ssize_t)sizeof(msg) && msg == (uint64_t)i);
    }
    t1 = now_ns();
    sock_ns = t1 - t0;
    close(sv[0]);
    close(sv[1]);

    /* ZcPosixFastSockPair */
    assert(zc_fsp_buf_init(&spb, true) == 0);
    t0 = now_ns();
    for (i = 0; i < ITERS; i++) {
        uint64_t msg = (uint64_t)i;
        uint64_t rx = 0u;
        ptrdiff_t w = zc_fsp_send(&spb.sp, 0, &msg, sizeof(msg));
        ptrdiff_t r = zc_fsp_recv(&spb.sp, 1, &rx, sizeof(rx));
        assert(w == (ptrdiff_t)sizeof(msg) && r == (ptrdiff_t)sizeof(rx) && rx == msg);
        w = zc_fsp_send(&spb.sp, 1, &rx, sizeof(rx));
        r = zc_fsp_recv(&spb.sp, 0, &msg, sizeof(msg));
        assert(w == (ptrdiff_t)sizeof(rx) && r == (ptrdiff_t)sizeof(msg) && msg == (uint64_t)i);
    }
    t1 = now_ns();
    fast_ns = t1 - t0;
    assert(zc_fsp_close(&spb.sp, 0) == 0);
    assert(zc_fsp_close(&spb.sp, 1) == 0);

    printf("BENCH socketpair (%d x 8B RT): kernel=%llu ns (%.1f ns/RT) fast=%llu ns (%.1f ns/RT) speedup=%.2fx\n",
           ITERS,
           (unsigned long long)sock_ns,
           (double)sock_ns / (double)ITERS,
           (unsigned long long)fast_ns,
           (double)fast_ns / (double)ITERS,
           (double)sock_ns / (double)(fast_ns ? fast_ns : 1ULL));
}

static void bench_anon_mmap_vs_fast(void) {
    enum { ITERS = 10000, SZ = 65536 };
    static _Alignas(64) uint8_t backing[SZ];
    ZcPosixFastAnonMmap arena;
    uint64_t t0, t1, mmap_ns, fast_ns;
    int i;
    volatile uint8_t sink = 0u;

    /* Kernel mmap(64 KiB, ANON) + touch + munmap */
    t0 = now_ns();
    for (i = 0; i < ITERS; i++) {
        void *p = mmap(NULL, SZ, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        uint8_t *b = (uint8_t *)p;
        assert(p != MAP_FAILED);
        b[0] = (uint8_t)(i & 0xff);
        b[SZ - 1] = b[0];
        sink ^= b[SZ - 1];
        assert(munmap(p, SZ) == 0);
    }
    t1 = now_ns();
    mmap_ns = t1 - t0;

    /* ZcPosixFastAnonMmap */
    assert(zc_fam_init(&arena, backing, sizeof(backing)) == 0);
    t0 = now_ns();
    for (i = 0; i < ITERS; i++) {
        void *p = NULL;
        uint8_t *b;
        assert(zc_fam_mmap(&arena, SZ, &p) == 0);
        b = (uint8_t *)p;
        b[0] = (uint8_t)(i & 0xff);
        b[SZ - 1] = b[0];
        sink ^= b[SZ - 1];
        assert(zc_fam_munmap(&arena, p, SZ) == 0);
    }
    t1 = now_ns();
    fast_ns = t1 - t0;
    (void)sink;

    printf("BENCH anon_mmap  (%d x 64KiB): kernel=%llu ns (%.1f ns/op) fast=%llu ns (%.1f ns/op) speedup=%.2fx\n",
           ITERS,
           (unsigned long long)mmap_ns,
           (double)mmap_ns / (double)ITERS,
           (unsigned long long)fast_ns,
           (double)fast_ns / (double)ITERS,
           (double)mmap_ns / (double)(fast_ns ? fast_ns : 1ULL));
}

int main(void) {
    test_fsp_invalid_args();
    test_fsp_duplex_and_wraparound();
    test_fsp_errors_eof_epipe_ebadf_eagain();
    test_fsp_concurrent_pingpong();
    test_fam_unit();
    printf("ALL UNIT TESTS PASSED\n");

    bench_socketpair_vs_fast();
    bench_anon_mmap_vs_fast();
    return 0;
}
