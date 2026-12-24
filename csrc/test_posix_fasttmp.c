#define _POSIX_C_SOURCE 200809L

#include "zc_posix_fasttmp.h"

#include <assert.h>
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

static uint64_t monotonic_ns(void) {
    struct timespec ts;
    int rc = clock_gettime(CLOCK_MONOTONIC, &ts);
    assert(rc == 0);
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
}

static void test_init_and_roundtrip(void) {
    ZcPosixFastTmpFile f;
    uint8_t backing[1024];

    errno = 0;
    assert(zc_ftf_init(NULL, backing, sizeof(backing)) == -1);
    assert(errno == EINVAL);

    errno = 0;
    assert(zc_ftf_init(&f, NULL, sizeof(backing)) == -1);
    assert(errno == EINVAL);

    assert(zc_ftf_init(&f, backing, sizeof(backing)) == 0);
    assert(zc_ftf_size(&f) == 0u);

    const char msg[] = "zc-posix-fasttmp-roundtrip-payload";
    size_t len = sizeof(msg) - 1u;
    assert(zc_ftf_write(&f, msg, len) == (ptrdiff_t)len);
    assert(zc_ftf_size(&f) == len);
    assert(zc_ftf_lseek(&f, 0, SEEK_CUR) == (int64_t)len);

    char out[64];
    memset(out, 0xAA, sizeof(out));
    /* At EOF, read returns 0. */
    assert(zc_ftf_read(&f, out, sizeof(out)) == 0);

    assert(zc_ftf_lseek(&f, 0, SEEK_SET) == 0);
    assert(zc_ftf_read(&f, out, sizeof(out)) == (ptrdiff_t)len);
    assert(memcmp(out, msg, len) == 0);
    assert(zc_ftf_read(&f, out, 1u) == 0);

    /* Convenience 64 KiB embedded buffer. */
    ZcPosixFastTmpFileBuf fb;
    assert(zc_ftf_buf_init(&fb) == 0);
    assert(fb.file.cap == ZC_FTF_DEFAULT_CAP);
    assert(zc_ftf_write(&fb.file, msg, len) == (ptrdiff_t)len);
    assert(zc_ftf_lseek(&fb.file, -(int64_t)len, SEEK_END) == 0);
    memset(out, 0, sizeof(out));
    assert(zc_ftf_read(&fb.file, out, len) == (ptrdiff_t)len);
    assert(memcmp(out, msg, len) == 0);
    assert(zc_ftf_close(&fb.file) == 0);
    assert(zc_ftf_close(&f) == 0);
}

static void test_sparse_hole_and_ftruncate(void) {
    ZcPosixFastTmpFile f;
    uint8_t backing[256];
    memset(backing, 0xFF, sizeof(backing));
    assert(zc_ftf_init(&f, backing, sizeof(backing)) == 0);

    const uint8_t head[4] = {1u, 2u, 3u, 4u};
    const uint8_t tail[4] = {9u, 8u, 7u, 6u};

    assert(zc_ftf_write(&f, head, sizeof(head)) == 4);
    assert(zc_ftf_lseek(&f, 20, SEEK_SET) == 20);
    /* Writing past EOF must not grow size until write happens. */
    assert(zc_ftf_size(&f) == 4u);
    assert(zc_ftf_write(&f, tail, sizeof(tail)) == 4);
    assert(zc_ftf_size(&f) == 24u);

    uint8_t check[64];
    memset(check, 0x55, sizeof(check));
    assert(zc_ftf_lseek(&f, 0, SEEK_SET) == 0);
    assert(zc_ftf_read(&f, check, 24u) == 24);
    assert(memcmp(check, head, 4u) == 0);
    for (size_t i = 4u; i < 20u; ++i) {
        assert(check[i] == 0u);
    }
    assert(memcmp(check + 20u, tail, 4u) == 0);

    /* ftruncate grow zero-extends and leaves pos untouched. */
    assert(zc_ftf_lseek(&f, 5, SEEK_SET) == 5);
    assert(zc_ftf_ftruncate(&f, 40u) == 0);
    assert(zc_ftf_size(&f) == 40u);
    assert(zc_ftf_lseek(&f, 0, SEEK_CUR) == 5);
    memset(check, 0x77, sizeof(check));
    assert(zc_ftf_pread(&f, check, 16u, 24) == 16);
    for (size_t i = 0u; i < 16u; ++i) {
        assert(check[i] == 0u);
    }

    /* ftruncate shrink leaves pos untouched (even past new EOF). */
    assert(zc_ftf_lseek(&f, 30, SEEK_SET) == 30);
    assert(zc_ftf_ftruncate(&f, 10u) == 0);
    assert(zc_ftf_size(&f) == 10u);
    assert(zc_ftf_lseek(&f, 0, SEEK_CUR) == 30);
    assert(zc_ftf_read(&f, check, 8u) == 0);

    /* ftruncate > cap fails with ENOSPC and preserves size. */
    errno = 0;
    assert(zc_ftf_ftruncate(&f, sizeof(backing) + 1u) == -1);
    assert(errno == ENOSPC);
    assert(zc_ftf_size(&f) == 10u);

    assert(zc_ftf_close(&f) == 0);
}

static void test_pread_pwrite_preserve_pos(void) {
    ZcPosixFastTmpFile f;
    uint8_t backing[128];
    assert(zc_ftf_init(&f, backing, sizeof(backing)) == 0);

    const char init_data[] = "abcdef";
    assert(zc_ftf_write(&f, init_data, 6u) == 6);
    assert(zc_ftf_lseek(&f, 2, SEEK_SET) == 2);

    const char patch[] = "XYZ";
    assert(zc_ftf_pwrite(&f, patch, 3u, 10) == 3);
    assert(zc_ftf_lseek(&f, 0, SEEK_CUR) == 2);
    assert(zc_ftf_size(&f) == 13u);

    uint8_t tmp[16];
    memset(tmp, 0xEE, sizeof(tmp));
    assert(zc_ftf_pread(&f, tmp, 13u, 0) == 13);
    assert(zc_ftf_lseek(&f, 0, SEEK_CUR) == 2);
    assert(memcmp(tmp, "abcdef", 6u) == 0);
    for (size_t i = 6u; i < 10u; ++i) {
        assert(tmp[i] == 0u);
    }
    assert(memcmp(tmp + 10u, "XYZ", 3u) == 0);

    /* pread past EOF returns 0 without moving pos. */
    assert(zc_ftf_pread(&f, tmp, 4u, 100) == 0);
    assert(zc_ftf_lseek(&f, 0, SEEK_CUR) == 2);

    /* Negative offset rejected. */
    errno = 0;
    assert(zc_ftf_pread(&f, tmp, 1u, -1) == -1);
    assert(errno == EINVAL);
    errno = 0;
    assert(zc_ftf_pwrite(&f, patch, 1u, -1) == -1);
    assert(errno == EINVAL);

    assert(zc_ftf_close(&f) == 0);
}

static void test_errors_enospc_ebadf_overflow(void) {
    ZcPosixFastTmpFile f;
    uint8_t backing[16];
    assert(zc_ftf_init(&f, backing, sizeof(backing)) == 0);

    uint8_t data[32];
    memset(data, 0x42, sizeof(data));

    /* ENOSPC on write & pwrite */
    errno = 0;
    assert(zc_ftf_write(&f, data, 17u) == -1);
    assert(errno == ENOSPC);
    errno = 0;
    assert(zc_ftf_pwrite(&f, data, 5u, 12) == -1);
    assert(errno == ENOSPC);

    /* Overflow rejection on write (pos + len wraps uint64_t / size_t) */
    assert(zc_ftf_lseek(&f, 8, SEEK_SET) == 8);
    errno = 0;
    assert(zc_ftf_write(&f, data, SIZE_MAX) == -1);
    assert(errno == EINVAL || errno == ENOSPC);

    errno = 0;
    assert(zc_ftf_pwrite(&f, data, 8u, INT64_MAX) == -1);
    assert(errno == ENOSPC);

    /* Negative lseek rejected with EINVAL */
    errno = 0;
    assert(zc_ftf_lseek(&f, -1, SEEK_SET) == -1);
    assert(errno == EINVAL);
    errno = 0;
    assert(zc_ftf_lseek(&f, -9, SEEK_CUR) == -1);
    assert(errno == EINVAL);
    errno = 0;
    assert(zc_ftf_lseek(&f, INT64_MIN, SEEK_CUR) == -1);
    assert(errno == EINVAL);

    /* lseek overflow rejected with EOVERFLOW */
    errno = 0;
    assert(zc_ftf_lseek(&f, INT64_MAX, SEEK_CUR) == -1);
    assert(errno == EOVERFLOW);

    /* Invalid whence rejected */
    errno = 0;
    assert(zc_ftf_lseek(&f, 0, 99) == -1);
    assert(errno == EINVAL);

    /* Close & EBADF on every op + double close */
    assert(zc_ftf_close(&f) == 0);
    errno = 0;
    assert(zc_ftf_close(&f) == -1);
    assert(errno == EBADF);
    errno = 0;
    assert(zc_ftf_write(&f, data, 1u) == -1);
    assert(errno == EBADF);
    errno = 0;
    assert(zc_ftf_read(&f, data, 1u) == -1);
    assert(errno == EBADF);
    errno = 0;
    assert(zc_ftf_pwrite(&f, data, 1u, 0) == -1);
    assert(errno == EBADF);
    errno = 0;
    assert(zc_ftf_pread(&f, data, 1u, 0) == -1);
    assert(errno == EBADF);
    errno = 0;
    assert(zc_ftf_lseek(&f, 0, SEEK_SET) == -1);
    assert(errno == EBADF);
    errno = 0;
    assert(zc_ftf_ftruncate(&f, 0u) == -1);
    assert(errno == EBADF);
}

static void bench_ab(void) {
    enum { ITERS = 5000, PAYLOAD = 256 };
    uint8_t src[PAYLOAD];
    uint8_t dst[PAYLOAD];
    uint8_t backing[4096];
    for (size_t i = 0u; i < PAYLOAD; ++i) {
        src[i] = (uint8_t)(i & 0xFFu);
    }

    uint64_t t0 = monotonic_ns();
    uint64_t posix_sum = 0u;
    for (int i = 0; i < ITERS; ++i) {
        char tmpl[] = "/tmp/zc_ftf_bench_XXXXXX";
        int fd = mkstemp(tmpl);
        assert(fd >= 0);
        ssize_t wn = write(fd, src, PAYLOAD);
        assert(wn == PAYLOAD);
        off_t sk = lseek(fd, 0, SEEK_SET);
        assert(sk == 0);
        ssize_t rn = read(fd, dst, PAYLOAD);
        assert(rn == PAYLOAD);
        posix_sum += dst[i & (PAYLOAD - 1)];
        assert(close(fd) == 0);
        assert(unlink(tmpl) == 0);
    }
    uint64_t t1 = monotonic_ns();

    uint64_t t2 = monotonic_ns();
    uint64_t ftf_sum = 0u;
    for (int i = 0; i < ITERS; ++i) {
        ZcPosixFastTmpFile f;
        assert(zc_ftf_init(&f, backing, sizeof(backing)) == 0);
        ptrdiff_t wn = zc_ftf_write(&f, src, PAYLOAD);
        assert(wn == PAYLOAD);
        int64_t sk = zc_ftf_lseek(&f, 0, SEEK_SET);
        assert(sk == 0);
        ptrdiff_t rn = zc_ftf_read(&f, dst, PAYLOAD);
        assert(rn == PAYLOAD);
        ftf_sum += dst[i & (PAYLOAD - 1)];
        assert(zc_ftf_close(&f) == 0);
    }
    uint64_t t3 = monotonic_ns();

    assert(posix_sum == ftf_sum);
    uint64_t posix_ns = t1 - t0;
    uint64_t ftf_ns = t3 - t2;
    uint64_t posix_per_op = posix_ns / (uint64_t)ITERS;
    uint64_t ftf_per_op = ftf_ns / (uint64_t)ITERS;
    uint64_t speedup_x = (ftf_ns > 0u) ? (posix_ns / ftf_ns) : 0u;

    printf("bench_ab (%d iters x %dB): posix_mkstemp=%llu ns/op (%llu ns total) "
           "fasttmp=%llu ns/op (%llu ns total) speedup~%llux checksum=%llu\n",
           ITERS, PAYLOAD,
           (unsigned long long)posix_per_op,
           (unsigned long long)posix_ns,
           (unsigned long long)ftf_per_op,
           (unsigned long long)ftf_ns,
           (unsigned long long)speedup_x,
           (unsigned long long)ftf_sum);
}

int main(void) {
    test_init_and_roundtrip();
    test_sparse_hole_and_ftruncate();
    test_pread_pwrite_preserve_pos();
    test_errors_enospc_ebadf_overflow();
    printf("PASS: test_posix_fasttmp unit tests\n");
    bench_ab();
    return 0;
}
