#ifndef ZC_POSIX_FASTPIPE_H
#define ZC_POSIX_FASTPIPE_H

/*
 * ZcPosixFastPipe — 0-syscall atomic SPSC ring buffer with POSIX pipe() semantics.
 *
 * Pure ISO C11:
 *   - Zero malloc, zero syscalls on the hot path.
 *   - Zero raw internal pointers inside packed state (caller supplies ring bytes
 *     or embeds ZcPosixFastPipeBuf).
 *   - Strict-aliasing safe (all payload transfers use memcpy).
 *   - Acquire/release ordering on monotonic uint64_t head/tail and uint32_t closed_flags.
 *
 * Error semantics:
 *   - zc_fp_read:
 *       >0  exact byte count read
 *        0  EOF (writer closed and ring drained)
 *       -1  errno = EBADF  (read end already closed)
 *           errno = EAGAIN (non-blocking, ring empty, writer still open)
 *           errno = EINVAL (invalid arguments)
 *   - zc_fp_write:
 *       >=0 exact byte count written
 *       -1  errno = EBADF  (write end already closed)
 *           errno = EPIPE  (read end closed)
 *           errno = EAGAIN (non-blocking, ring full, reader still open)
 *           errno = EINVAL (invalid arguments)
 *   - zc_fp_close_read / zc_fp_close_write:
 *        0  success
 *       -1  errno = EBADF  (double close)
 *           errno = EINVAL (NULL pipe)
 */

#include <errno.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

#define ZC_FP_CLOSED_READ  1u
#define ZC_FP_CLOSED_WRITE 2u
#define ZC_FP_DEFAULT_CAP  65536u /* 64 KiB, matches default Linux pipe capacity */

/* Portable CPU relax hint (pure C11 fallback when compiler lacks builtins). */
static inline void zc_fp_cpu_relax(void) {
#if defined(__x86_64__) || defined(_M_X64) || defined(__i386__) || defined(_M_IX86)
#  if defined(__GNUC__) || defined(__clang__)
    __builtin_ia32_pause();
#  endif
#elif defined(__aarch64__) || defined(__arm__)
#  if defined(__GNUC__) || defined(__clang__)
    __asm__ __volatile__("yield" ::: "memory");
#  endif
#else
    atomic_signal_fence(memory_order_acq_rel);
#endif
}

static inline bool zc_fp_is_pow2(uint32_t x) {
    return (x != 0u) && ((x & (x - 1u)) == 0u);
}

/* Pointerless ring control block: safe to place in stack, static, or shared memory. */
typedef struct ZcPosixFastPipe {
    _Alignas(64) _Atomic uint64_t head;         /* consumer read cursor (monotonic) */
    _Alignas(64) _Atomic uint64_t tail;         /* producer write cursor (monotonic) */
    _Alignas(64) _Atomic uint32_t closed_flags; /* ZC_FP_CLOSED_READ | ZC_FP_CLOSED_WRITE */
    uint32_t capacity;                          /* power of 2 byte capacity */
    uint32_t mask;                              /* capacity - 1 */
    uint32_t nonblock;                          /* 0 = blocking, 1 = non-blocking */
    uint32_t _pad;
} ZcPosixFastPipe;

/* Self-contained default-capacity fastpipe (convenience for lowered local pipe(fds)). */
typedef struct ZcPosixFastPipeBuf {
    ZcPosixFastPipe pipe;
    _Alignas(64) uint8_t buf[ZC_FP_DEFAULT_CAP];
} ZcPosixFastPipeBuf;

static inline int zc_fp_init(ZcPosixFastPipe *fp, uint32_t capacity, bool nonblock) {
    if (!fp || !zc_fp_is_pow2(capacity)) {
        errno = EINVAL;
        return -1;
    }
    atomic_init(&fp->head, 0u);
    atomic_init(&fp->tail, 0u);
    atomic_init(&fp->closed_flags, 0u);
    fp->capacity = capacity;
    fp->mask = capacity - 1u;
    fp->nonblock = nonblock ? 1u : 0u;
    fp->_pad = 0u;
    return 0;
}

static inline int zc_fp_close_read(ZcPosixFastPipe *fp) {
    uint32_t prev;
    if (!fp) {
        errno = EINVAL;
        return -1;
    }
    prev = atomic_fetch_or_explicit(&fp->closed_flags, ZC_FP_CLOSED_READ, memory_order_release);
    if ((prev & ZC_FP_CLOSED_READ) != 0u) {
        errno = EBADF;
        return -1;
    }
    return 0;
}

static inline int zc_fp_close_write(ZcPosixFastPipe *fp) {
    uint32_t prev;
    if (!fp) {
        errno = EINVAL;
        return -1;
    }
    prev = atomic_fetch_or_explicit(&fp->closed_flags, ZC_FP_CLOSED_WRITE, memory_order_release);
    if ((prev & ZC_FP_CLOSED_WRITE) != 0u) {
        errno = EBADF;
        return -1;
    }
    return 0;
}

static inline ptrdiff_t zc_fp_read(
    ZcPosixFastPipe *fp,
    const uint8_t *ring,
    void *dst,
    size_t count
) {
    uint32_t flags;
    if (!fp || !ring || (count > 0u && !dst)) {
        errno = EINVAL;
        return -1;
    }
    flags = atomic_load_explicit(&fp->closed_flags, memory_order_acquire);
    if ((flags & ZC_FP_CLOSED_READ) != 0u) {
        errno = EBADF;
        return -1;
    }
    if (count == 0u) {
        return 0;
    }

    for (;;) {
        uint64_t head = atomic_load_explicit(&fp->head, memory_order_relaxed);
        uint64_t tail = atomic_load_explicit(&fp->tail, memory_order_acquire);
        uint64_t avail = tail - head;
        if (avail == 0u) {
            /*
             * Observe closed_flags BEFORE re-reading tail with acquire ordering
             * so we never return EOF while final bytes published prior to close
             * remain unread in the ring.
             */
            flags = atomic_load_explicit(&fp->closed_flags, memory_order_acquire);
            tail = atomic_load_explicit(&fp->tail, memory_order_acquire);
            if (tail > head) {
                avail = tail - head;
            } else {
                if ((flags & ZC_FP_CLOSED_WRITE) != 0u) {
                    return 0; /* EOF */
                }
                if (fp->nonblock != 0u) {
                    errno = EAGAIN;
                    return -1;
                }
                zc_fp_cpu_relax();
                continue;
            }
        }

        {
            size_t to_read = (count < (size_t)avail) ? count : (size_t)avail;
            uint32_t off = (uint32_t)(head & (uint64_t)fp->mask);
            size_t first = (size_t)(fp->capacity - off);
            uint8_t *out = (uint8_t *)dst;
            if (first > to_read) {
                first = to_read;
            }
            memcpy(out, ring + off, first);
            if (to_read > first) {
                memcpy(out + first, ring, to_read - first);
            }
            atomic_store_explicit(&fp->head, head + (uint64_t)to_read, memory_order_release);
            return (ptrdiff_t)to_read;
        }
    }
}

static inline ptrdiff_t zc_fp_write(
    ZcPosixFastPipe *fp,
    uint8_t *ring,
    const void *src,
    size_t count
) {
    uint32_t flags;
    if (!fp || !ring || (count > 0u && !src)) {
        errno = EINVAL;
        return -1;
    }
    flags = atomic_load_explicit(&fp->closed_flags, memory_order_acquire);
    if ((flags & ZC_FP_CLOSED_WRITE) != 0u) {
        errno = EBADF;
        return -1;
    }
    if ((flags & ZC_FP_CLOSED_READ) != 0u) {
#ifdef ZC_FP_RAISE_SIGPIPE
        raise(SIGPIPE);
#endif
        errno = EPIPE;
        return -1;
    }
    if (count == 0u) {
        return 0;
    }

    for (;;) {
        uint64_t tail = atomic_load_explicit(&fp->tail, memory_order_relaxed);
        uint64_t head = atomic_load_explicit(&fp->head, memory_order_acquire);
        uint64_t used = tail - head;
        uint64_t space = (uint64_t)fp->capacity - used;
        if (space == 0u) {
            flags = atomic_load_explicit(&fp->closed_flags, memory_order_acquire);
            if ((flags & ZC_FP_CLOSED_READ) != 0u) {
#ifdef ZC_FP_RAISE_SIGPIPE
                raise(SIGPIPE);
#endif
                errno = EPIPE;
                return -1;
            }
            if (fp->nonblock != 0u) {
                errno = EAGAIN;
                return -1;
            }
            zc_fp_cpu_relax();
            continue;
        }

        {
            size_t to_write = (count < (size_t)space) ? count : (size_t)space;
            uint32_t off = (uint32_t)(tail & (uint64_t)fp->mask);
            size_t first = (size_t)(fp->capacity - off);
            const uint8_t *in = (const uint8_t *)src;
            if (first > to_write) {
                first = to_write;
            }
            memcpy(ring + off, in, first);
            if (to_write > first) {
                memcpy(ring, in + first, to_write - first);
            }
            atomic_store_explicit(&fp->tail, tail + (uint64_t)to_write, memory_order_release);
            return (ptrdiff_t)to_write;
        }
    }
}

/* Convenience wrappers for ZcPosixFastPipeBuf. */
static inline int zc_fp_buf_init(ZcPosixFastPipeBuf *fpb, bool nonblock) {
    if (!fpb) {
        errno = EINVAL;
        return -1;
    }
    return zc_fp_init(&fpb->pipe, ZC_FP_DEFAULT_CAP, nonblock);
}

static inline ptrdiff_t zc_fp_buf_read(ZcPosixFastPipeBuf *fpb, void *dst, size_t count) {
    if (!fpb) {
        errno = EINVAL;
        return -1;
    }
    return zc_fp_read(&fpb->pipe, fpb->buf, dst, count);
}

static inline ptrdiff_t zc_fp_buf_write(ZcPosixFastPipeBuf *fpb, const void *src, size_t count) {
    if (!fpb) {
        errno = EINVAL;
        return -1;
    }
    return zc_fp_write(&fpb->pipe, fpb->buf, src, count);
}

static inline int zc_fp_buf_close_read(ZcPosixFastPipeBuf *fpb) {
    if (!fpb) {
        errno = EINVAL;
        return -1;
    }
    return zc_fp_close_read(&fpb->pipe);
}

static inline int zc_fp_buf_close_write(ZcPosixFastPipeBuf *fpb) {
    if (!fpb) {
        errno = EINVAL;
        return -1;
    }
    return zc_fp_close_write(&fpb->pipe);
}

#ifdef __cplusplus
}
#endif

#endif /* ZC_POSIX_FASTPIPE_H */
