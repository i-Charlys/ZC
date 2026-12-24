#define _POSIX_C_SOURCE 200809L

#include <assert.h>
#include <errno.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#include "zc_posix_fastfork.h"

static uint64_t now_ns(void) {
    struct timespec ts;
    int rc = clock_gettime(CLOCK_MONOTONIC, &ts);
    assert(rc == 0);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int child_return_ctx_code(void *ctx) {
    const int *code = (const int *)ctx;
    return *code;
}

static int child_exit_zero(void *ctx) {
    (void)ctx;
    return 0;
}

static void test_exit_codes_and_wait_status(void) {
    static const int raw_codes[] = {0, 1, 42, 255, 256, -1};
    static const int expected_codes[] = {0, 1, 42, 255, 0, 255};
    size_t i;

    for (i = 0u; i < sizeof(raw_codes) / sizeof(raw_codes[0]); ++i) {
        int code = raw_codes[i];
        int exp = expected_codes[i];
        int fake_pid = (int32_t)(1000 + (int)i);
        ZcPosixFastFork h = zc_ff_run_isolated(child_return_ctx_code, &code, fake_pid);
        int status = -1;
        int32_t wpid;

        assert(h.valid == 1u);
        assert(h.waited == 0u);
        assert(h.exit_code == exp);

        wpid = zc_ff_waitpid(&h, &status, 0);
        assert(wpid == fake_pid);
        assert(h.waited == 1u);
        assert(WIFEXITED(status));
        assert(WEXITSTATUS(status) == exp);
        assert(status == zc_ff_make_status(code));
    }

    /* NULL status_out is permitted by POSIX waitpid semantics */
    {
        ZcPosixFastFork h = zc_ff_run_isolated(child_exit_zero, NULL, 77);
        assert(h.valid == 1u);
        assert(zc_ff_waitpid(&h, NULL, 0) == 77);
        assert(h.waited == 1u);
    }

    printf("[PASS] test_exit_codes_and_wait_status\n");
}

static void test_error_semantics(void) {
    ZcPosixFastFork invalid;
    ZcPosixFastFork h;
    int status = 0;

    /* NULL callback -> valid=0, errno=EINVAL */
    errno = 0;
    invalid = zc_ff_run_isolated(NULL, NULL, 123);
    assert(errno == EINVAL);
    assert(invalid.valid == 0u);

    /* Wait on invalid handle -> -1, errno=ECHILD */
    errno = 0;
    assert(zc_ff_waitpid(&invalid, &status, 0) == -1);
    assert(errno == ECHILD);

    /* Wait on NULL handle -> -1, errno=ECHILD */
    errno = 0;
    assert(zc_ff_waitpid(NULL, &status, 0) == -1);
    assert(errno == ECHILD);

    /* Unsupported options -> -1, errno=EINVAL (does not consume handle) */
    h = zc_ff_run_isolated(child_exit_zero, NULL, 42);
    assert(h.valid == 1u);
    errno = 0;
    assert(zc_ff_waitpid(&h, &status, WNOHANG) == -1);
    assert(errno == EINVAL);
    assert(h.waited == 0u);

    errno = 0;
    assert(zc_ff_waitpid(&h, &status, -1) == -1);
    assert(errno == EINVAL);
    assert(h.waited == 0u);

    /* First wait succeeds, second wait -> -1, errno=ECHILD */
    assert(zc_ff_waitpid(&h, &status, 0) == 42);
    assert(WIFEXITED(status));
    assert(WEXITSTATUS(status) == 0);

    errno = 0;
    assert(zc_ff_waitpid(&h, &status, 0) == -1);
    assert(errno == ECHILD);

    printf("[PASS] test_error_semantics\n");
}

#define BENCH_CYCLES 1000u

static void bench_fork_vs_fastfork(void) {
    uint64_t t0, t1, posix_ns, fast_ns;
    volatile int sink = 0;
    uint32_t i;

    /* POSIX fork() + _exit(0) + waitpid() */
    t0 = now_ns();
    for (i = 0u; i < BENCH_CYCLES; ++i) {
        pid_t pid = fork();
        assert(pid >= 0);
        if (pid == 0) {
            _exit(0);
        }
        {
            int status = -1;
            pid_t w = waitpid(pid, &status, 0);
            assert(w == pid);
            assert(WIFEXITED(status) && WEXITSTATUS(status) == 0);
            sink += status;
        }
    }
    t1 = now_ns();
    posix_ns = t1 - t0;

    /* ZcPosixFastFork */
    t0 = now_ns();
    for (i = 0u; i < BENCH_CYCLES; ++i) {
        ZcPosixFastFork h = zc_ff_run_isolated(child_exit_zero, NULL, (int32_t)(i + 1u));
        int status = -1;
        int32_t w = zc_ff_waitpid(&h, &status, 0);
        assert(w == (int32_t)(i + 1u));
        assert(WIFEXITED(status) && WEXITSTATUS(status) == 0);
        sink += status;
    }
    t1 = now_ns();
    fast_ns = t1 - t0;

    {
        uint64_t posix_per_ns = posix_ns / BENCH_CYCLES;
        uint64_t fast_per_ns = fast_ns / BENCH_CYCLES;
        uint64_t ratio_x100 = (fast_ns > 0u) ? ((posix_ns * 100u) / fast_ns) : 0u;
        (void)sink;
        printf(
            "[BENCH] %u cycles: POSIX fork()+_exit(0)+waitpid() = %" PRIu64 " ns/cycle, "
            "ZcPosixFastFork = %" PRIu64 " ns/cycle, speedup = %" PRIu64 ".%02" PRIu64 "x\n",
            (unsigned)BENCH_CYCLES,
            posix_per_ns,
            fast_per_ns,
            ratio_x100 / 100u,
            ratio_x100 % 100u
        );
    }
}

int main(void) {
    test_exit_codes_and_wait_status();
    test_error_semantics();
    bench_fork_vs_fastfork();
    printf("[ALL PASS] test_posix_fastfork\n");
    return 0;
}
