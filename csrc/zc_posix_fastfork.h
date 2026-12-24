#ifndef ZC_POSIX_FASTFORK_H
#define ZC_POSIX_FASTFORK_H

/*
 * ZcPosixFastFork — 0-syscall in-process isolated execution with POSIX
 * fork() + _exit() + waitpid() status semantics.
 *
 * Pure ISO C11:
 *   - Only <stdint.h>, <stdbool.h>, <errno.h>, <stddef.h>.
 *   - Zero malloc, zero floats, zero syscalls on the hot path.
 *   - Zero raw internal pointers inside ZcPosixFastFork.
 *
 * Semantics:
 *   - zc_ff_make_status(exit_code):
 *       Encodes exact POSIX wait status: ((exit_code & 0xFF) << 8),
 *       matching WIFEXITED(status) == 1 and WEXITSTATUS(status) == (exit_code & 0xFF).
 *   - zc_ff_run_isolated(fn, ctx, fake_pid):
 *       Validates fn != NULL, executes fn(ctx) in-process, stores exit_code & 0xFF,
 *       fake_pid, waited = 0, valid = 1. On NULL callback, sets errno = EINVAL and
 *       returns a handle with valid = 0.
 *   - zc_ff_waitpid(h, status_out, options):
 *       Rejects unsupported options (!= 0) with -1 and errno = EINVAL.
 *       Rejects NULL / invalid / already-waited handle with -1 and errno = ECHILD.
 *       On first wait, marks waited = 1, writes zc_ff_make_status(exit_code) to
 *       *status_out when status_out != NULL, and returns h->fake_pid.
 */

#include <errno.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct ZcPosixFastFork {
    int32_t exit_code;
    int32_t fake_pid;
    uint8_t waited;
    uint8_t valid;
} ZcPosixFastFork;

static inline int zc_ff_make_status(int exit_code) {
    return (int)(((uint32_t)exit_code & 0xFFu) << 8);
}

static inline ZcPosixFastFork zc_ff_run_isolated(
    int (*fn)(void *),
    void *ctx,
    int32_t fake_pid
) {
    ZcPosixFastFork h;
    int rc;

    h.exit_code = 0;
    h.fake_pid = 0;
    h.waited = 0u;
    h.valid = 0u;

    if (fn == NULL) {
        errno = EINVAL;
        return h;
    }

    rc = fn(ctx);
    h.exit_code = (int32_t)((uint32_t)rc & 0xFFu);
    h.fake_pid = fake_pid;
    h.waited = 0u;
    h.valid = 1u;
    return h;
}

static inline int32_t zc_ff_waitpid(
    ZcPosixFastFork *h,
    int *status_out,
    int options
) {
    if (options != 0) {
        errno = EINVAL;
        return -1;
    }
    if (h == NULL || h->valid == 0u || h->waited != 0u) {
        errno = ECHILD;
        return -1;
    }

    h->waited = 1u;
    if (status_out != NULL) {
        *status_out = zc_ff_make_status((int)h->exit_code);
    }
    return h->fake_pid;
}

#ifdef __cplusplus
}
#endif

#endif /* ZC_POSIX_FASTFORK_H */
