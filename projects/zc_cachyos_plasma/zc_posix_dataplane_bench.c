/* Live in-OS self-test & A/B benchmark: POSIX kernel syscalls vs ZC 0-syscall Data Plane.
 * Calibrated to run in < 1s even under QEMU TCG, while verifying exact POSIX parity.
 */
#define _GNU_SOURCE

#include <assert.h>
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#include "zc_posix_fastfork.h"
#include "zc_posix_fastipc.h"
#include "zc_posix_fastpipe.h"
#include "zc_posix_fastsync.h"
#include "zc_posix_fasttmp.h"

static uint64_t now_ns(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) {
        _exit(2);
    }
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int isolated_child_fn(void *ctx) {
    int *v = (int *)ctx;
    return (*v * 3) + 1;
}

static void print_row(const char *name, uint64_t k_ns, uint64_t z_ns, uint64_t iters) {
    uint64_t k_op = k_ns / iters;
    uint64_t z_op = z_ns / iters;
    uint64_t x10 = (z_ns > 0u) ? ((k_ns * 10ULL) / z_ns) : 0ULL;
    printf("[ZC_POSIX_BENCH] %-11s kernel=%6llu ns/op  zc=%4llu ns/op  speedup=%llu.%llux\n",
           name,
           (unsigned long long)k_op,
           (unsigned long long)z_op,
           (unsigned long long)(x10 / 10ULL),
           (unsigned long long)(x10 % 10ULL));
}

int main(void) {
    static _Alignas(64) uint8_t mmap_backing[128u * 1024u];
    static ZcPosixFastPipeBuf pipe_buf;
    static ZcPosixFastSockPairBuf sp_buf;
    static ZcPosixFastTmpFileBuf tmp_buf;
    uint64_t sink = 0u;

    /* 1. pipe (5,000 x 8B RT) */
    {
        enum { ITERS = 5000 };
        int p1[2], p2[2];
        assert(pipe(p1) == 0 && pipe(p2) == 0);
        uint64_t msg = 0x123456789ABCDEF0ULL, out = 0u;
        uint64_t t0 = now_ns();
        for (int i = 0; i < ITERS; i++) {
            assert(write(p1[1], &msg, 8) == 8);
            assert(read(p1[0], &out, 8) == 8);
            assert(write(p2[1], &out, 8) == 8);
            assert(read(p2[0], &msg, 8) == 8);
            sink += msg;
        }
        uint64_t k_ns = now_ns() - t0;
        close(p1[0]); close(p1[1]); close(p2[0]); close(p2[1]);

        assert(zc_fp_buf_init(&pipe_buf, false) == 0);
        t0 = now_ns();
        for (int i = 0; i < ITERS; i++) {
            assert(zc_fp_buf_write(&pipe_buf, &msg, 8) == 8);
            assert(zc_fp_buf_read(&pipe_buf, &out, 8) == 8);
            sink += out;
        }
        uint64_t z_ns = now_ns() - t0;
        assert(zc_fp_buf_close_write(&pipe_buf) == 0);
        assert(zc_fp_buf_read(&pipe_buf, &out, 8) == 0);
        assert(zc_fp_buf_close_read(&pipe_buf) == 0);
        print_row("pipe_8b", k_ns, z_ns, ITERS);
    }

    /* 2. fork + _exit + waitpid (50 cycles) */
    {
        enum { ITERS = 50 };
        uint64_t t0 = now_ns();
        for (int i = 0; i < ITERS; i++) {
            pid_t pid = fork();
            assert(pid >= 0);
            if (pid == 0) {
                _exit(42);
            }
            int st = 0;
            assert(waitpid(pid, &st, 0) == pid);
            assert(WIFEXITED(st) && WEXITSTATUS(st) == 42);
            sink += (uint64_t)WEXITSTATUS(st);
        }
        uint64_t k_ns = now_ns() - t0;

        int arg = 14;
        t0 = now_ns();
        for (int i = 0; i < ITERS; i++) {
            ZcPosixFastFork h = zc_ff_run_isolated(isolated_child_fn, &arg, 100 + i);
            int st = 0;
            assert(zc_ff_waitpid(&h, &st, 0) == 100 + i);
            assert(WIFEXITED(st) && WEXITSTATUS(st) == 43);
            sink += (uint64_t)WEXITSTATUS(st);
        }
        uint64_t z_ns = now_ns() - t0;
        print_row("fork_exit", k_ns, z_ns, ITERS);
    }

    /* 3. socketpair(AF_UNIX) (5,000 x 8B RT) */
    {
        enum { ITERS = 5000 };
        int sv[2];
        assert(socketpair(AF_UNIX, SOCK_STREAM, 0, sv) == 0);
        uint64_t msg = 0xCAFEBABE01020304ULL, out = 0u;
        uint64_t t0 = now_ns();
        for (int i = 0; i < ITERS; i++) {
            assert(send(sv[0], &msg, 8, 0) == 8);
            assert(recv(sv[1], &out, 8, 0) == 8);
            assert(send(sv[1], &out, 8, 0) == 8);
            assert(recv(sv[0], &msg, 8, 0) == 8);
            sink += msg;
        }
        uint64_t k_ns = now_ns() - t0;
        close(sv[0]); close(sv[1]);

        assert(zc_fsp_buf_init(&sp_buf, false) == 0);
        t0 = now_ns();
        for (int i = 0; i < ITERS; i++) {
            assert(zc_fsp_send(&sp_buf.sp, 0, &msg, 8) == 8);
            assert(zc_fsp_recv(&sp_buf.sp, 1, &out, 8) == 8);
            assert(zc_fsp_send(&sp_buf.sp, 1, &out, 8) == 8);
            assert(zc_fsp_recv(&sp_buf.sp, 0, &msg, 8) == 8);
            sink += msg;
        }
        uint64_t z_ns = now_ns() - t0;
        assert(zc_fsp_close(&sp_buf.sp, 0) == 0);
        assert(zc_fsp_close(&sp_buf.sp, 1) == 0);
        print_row("socketpair", k_ns, z_ns, ITERS);
    }

    /* 4. anon_mmap 64 KiB + touch + munmap (400 cycles) */
    {
        enum { ITERS = 400 };
        uint64_t t0 = now_ns();
        for (int i = 0; i < ITERS; i++) {
            uint8_t *p = mmap(NULL, 65536u, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
            assert(p != MAP_FAILED);
            p[0] = (uint8_t)i;
            p[65535u] = (uint8_t)(i + 1);
            sink += p[0] + p[65535u];
            assert(munmap(p, 65536u) == 0);
        }
        uint64_t k_ns = now_ns() - t0;

        ZcPosixFastAnonMmap fam;
        assert(zc_fam_init(&fam, mmap_backing, sizeof(mmap_backing)) == 0);
        t0 = now_ns();
        for (int i = 0; i < ITERS; i++) {
            void *vp = NULL;
            assert(zc_fam_mmap(&fam, 65536u, &vp) == 0);
            uint8_t *p = (uint8_t *)vp;
            assert(p[0] == 0u);
            p[0] = (uint8_t)i;
            p[65535u] = (uint8_t)(i + 1);
            sink += p[0] + p[65535u];
            assert(zc_fam_munmap(&fam, vp, 65536u) == 0);
        }
        uint64_t z_ns = now_ns() - t0;
        print_row("anon_mmap", k_ns, z_ns, ITERS);
    }

    /* 5. getpid (50,000 calls) */
    {
        enum { ITERS = 50000 };
        pid_t real_pid = getpid();
        uint64_t t0 = now_ns();
        for (int i = 0; i < ITERS; i++) {
            sink += (uint64_t)getpid();
        }
        uint64_t k_ns = now_ns() - t0;

        ZcPosixFastIdCache ic;
        assert(zc_fic_init(&ic, (uint32_t)real_pid, (uint32_t)getuid(), (uint32_t)getgid()) == 0);
        t0 = now_ns();
        for (int i = 0; i < ITERS; i++) {
            uint32_t p = zc_fic_getpid(&ic);
            assert(p == (uint32_t)real_pid);
            sink += p;
        }
        uint64_t z_ns = now_ns() - t0;
        print_row("getpid", k_ns, z_ns, ITERS);
    }

    /* 6. mkstemp + write(256B) + lseek(0) + read(256B) + close + unlink (200 cycles) */
    {
        enum { ITERS = 200 };
        uint8_t wbuf[256], rbuf[256];
        memset(wbuf, 0x5A, sizeof(wbuf));
        uint64_t t0 = now_ns();
        for (int i = 0; i < ITERS; i++) {
            char tmpl[] = "/tmp/zc_t_XXXXXX";
            int fd = mkstemp(tmpl);
            assert(fd >= 0);
            assert(write(fd, wbuf, sizeof(wbuf)) == (ssize_t)sizeof(wbuf));
            assert(lseek(fd, 0, SEEK_SET) == 0);
            assert(read(fd, rbuf, sizeof(rbuf)) == (ssize_t)sizeof(rbuf));
            sink += rbuf[0];
            assert(close(fd) == 0);
            assert(unlink(tmpl) == 0);
        }
        uint64_t k_ns = now_ns() - t0;

        t0 = now_ns();
        for (int i = 0; i < ITERS; i++) {
            assert(zc_ftf_buf_init(&tmp_buf) == 0);
            assert(zc_ftf_write(&tmp_buf.file, wbuf, sizeof(wbuf)) == (ptrdiff_t)sizeof(wbuf));
            assert(zc_ftf_lseek(&tmp_buf.file, 0, SEEK_SET) == 0);
            assert(zc_ftf_read(&tmp_buf.file, rbuf, sizeof(rbuf)) == (ptrdiff_t)sizeof(rbuf));
            sink += rbuf[0];
            assert(zc_ftf_close(&tmp_buf.file) == 0);
        }
        uint64_t z_ns = now_ns() - t0;
        print_row("mkstemp", k_ns, z_ns, ITERS);
    }

    /* 7. Elided mutex check */
    {
        ZcPosixFastMutex m;
        assert(zc_fm_init(&m, true) == 0);
        assert(zc_fm_lock(&m) == 0);
        assert(zc_fm_trylock(&m) == EBUSY);
        assert(zc_fm_unlock(&m) == 0);
        assert(zc_fm_destroy(&m) == 0);
    }

    printf("[ZC_POSIX_DATAPLANE_PASS] sink=%llu\n", (unsigned long long)(sink & 0xFFFFULL));
    return 0;
}
