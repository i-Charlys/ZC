#ifndef ZC_POSIX_FASTSYNC_H
#define ZC_POSIX_FASTSYNC_H

/*
 * ZcPosixFastSync — Pure ISO C11 low-overhead POSIX synchronization & ID cache.
 *
 * Components:
 *   1. ZcPosixFastMutex:
 *        - Elided single-thread mode (elided = true, 0 atomic RMWs)
 *        - Atomic acquire/release lock-free spin/try mode (elided = false)
 *        - Exact POSIX return codes: 0, EBUSY, EDEADLK, EPERM, EINVAL
 *   2. ZcPosixFastSem:
 *        - Counting semaphore with exact 0 / EAGAIN / EOVERFLOW / EINVAL
 *   3. ZcPosixFastIdCache:
 *        - Epoch-invalidated zero-syscall cache for pid/uid/gid
 *
 * Constraints:
 *   - Pure ISO C11 (<stdatomic.h>, <errno.h>, <stdint.h>, <stdbool.h>, <stddef.h>)
 *   - Zero malloc, zero floats, zero raw internal pointers, strict-aliasing safe
 *   - Clean under -Wall -Wextra -Wpedantic -Werror and UBSan
 */

#include <errno.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#if defined(__x86_64__) || defined(_M_X64) || defined(__i386__)
#  if defined(__GNUC__) || defined(__clang__)
#    define ZC_FM_SPIN_PAUSE() __builtin_ia32_pause()
#  else
#    define ZC_FM_SPIN_PAUSE() ((void)0)
#  endif
#elif defined(__aarch64__) || defined(_M_ARM64)
#  if defined(__GNUC__) || defined(__clang__)
#    define ZC_FM_SPIN_PAUSE() __asm__ __volatile__("yield" ::: "memory")
#  else
#    define ZC_FM_SPIN_PAUSE() ((void)0)
#  endif
#else
#  define ZC_FM_SPIN_PAUSE() ((void)0)
#endif

/* -------------------------------------------------------------------------- */
/* 1. ZcPosixFastMutex                                                        */
/* -------------------------------------------------------------------------- */

typedef struct ZcPosixFastMutex {
    _Atomic uint32_t state;
    _Atomic uint64_t owner;
    uint32_t elided_state;
    _Atomic uint8_t initialized;
    uint8_t elided;
} ZcPosixFastMutex;

static inline uint64_t zc_fm_current_tid(void) {
    static _Atomic uint64_t zc_fm_next_tid = 1u;
    static _Thread_local uint64_t zc_fm_my_tid = 0u;
    uint64_t tid = zc_fm_my_tid;
    if (tid == 0u) {
        tid = atomic_fetch_add_explicit(&zc_fm_next_tid, 1u, memory_order_relaxed);
        if (tid == 0u) {
            tid = atomic_fetch_add_explicit(&zc_fm_next_tid, 1u, memory_order_relaxed);
        }
        zc_fm_my_tid = tid;
    }
    return tid;
}

static inline int zc_fm_init(ZcPosixFastMutex *m, bool elided) {
    if (m == NULL) {
        return EINVAL;
    }
    atomic_init(&m->state, 0u);
    atomic_init(&m->owner, 0u);
    m->elided_state = 0u;
    m->elided = elided ? 1u : 0u;
    atomic_init(&m->initialized, 1u);
    return 0;
}

static inline int zc_fm_lock(ZcPosixFastMutex *m) {
    if (m == NULL || atomic_load_explicit(&m->initialized, memory_order_acquire) == 0u) {
        return EINVAL;
    }
    if (m->elided != 0u) {
        if (m->elided_state != 0u) {
            return EDEADLK;
        }
        m->elided_state = 1u;
        return 0;
    }

    const uint64_t self = zc_fm_current_tid();
    if (atomic_load_explicit(&m->state, memory_order_relaxed) != 0u &&
        atomic_load_explicit(&m->owner, memory_order_acquire) == self) {
        return EDEADLK;
    }

    for (;;) {
        uint32_t expected = 0u;
        if (atomic_compare_exchange_weak_explicit(
                &m->state, &expected, 1u,
                memory_order_acquire, memory_order_relaxed)) {
            atomic_store_explicit(&m->owner, self, memory_order_release);
            return 0;
        }
        if (atomic_load_explicit(&m->owner, memory_order_acquire) == self) {
            return EDEADLK;
        }
        if (atomic_load_explicit(&m->initialized, memory_order_acquire) == 0u) {
            return EINVAL;
        }
        ZC_FM_SPIN_PAUSE();
    }
}

static inline int zc_fm_trylock(ZcPosixFastMutex *m) {
    if (m == NULL || atomic_load_explicit(&m->initialized, memory_order_acquire) == 0u) {
        return EINVAL;
    }
    if (m->elided != 0u) {
        if (m->elided_state != 0u) {
            return EBUSY;
        }
        m->elided_state = 1u;
        return 0;
    }

    const uint64_t self = zc_fm_current_tid();
    uint32_t expected = 0u;
    if (atomic_compare_exchange_strong_explicit(
            &m->state, &expected, 1u,
            memory_order_acquire, memory_order_relaxed)) {
        atomic_store_explicit(&m->owner, self, memory_order_release);
        return 0;
    }
    return EBUSY;
}

static inline int zc_fm_unlock(ZcPosixFastMutex *m) {
    if (m == NULL || atomic_load_explicit(&m->initialized, memory_order_acquire) == 0u) {
        return EINVAL;
    }
    if (m->elided != 0u) {
        if (m->elided_state == 0u) {
            return EPERM;
        }
        m->elided_state = 0u;
        return 0;
    }

    const uint64_t self = zc_fm_current_tid();
    if (atomic_load_explicit(&m->state, memory_order_acquire) == 0u ||
        atomic_load_explicit(&m->owner, memory_order_acquire) != self) {
        return EPERM;
    }
    atomic_store_explicit(&m->owner, 0u, memory_order_release);
    atomic_store_explicit(&m->state, 0u, memory_order_release);
    return 0;
}

static inline int zc_fm_destroy(ZcPosixFastMutex *m) {
    if (m == NULL || atomic_load_explicit(&m->initialized, memory_order_acquire) == 0u) {
        return EINVAL;
    }
    if (m->elided != 0u) {
        if (m->elided_state != 0u) {
            return EBUSY;
        }
    } else {
        if (atomic_load_explicit(&m->state, memory_order_acquire) != 0u) {
            return EBUSY;
        }
    }
    atomic_store_explicit(&m->initialized, 0u, memory_order_release);
    atomic_store_explicit(&m->owner, 0u, memory_order_release);
    atomic_store_explicit(&m->state, 0u, memory_order_release);
    m->elided_state = 0u;
    return 0;
}

/* -------------------------------------------------------------------------- */
/* 2. ZcPosixFastSem                                                          */
/* -------------------------------------------------------------------------- */

typedef struct ZcPosixFastSem {
    _Atomic uint32_t count;
    uint32_t max_val;
    _Atomic uint8_t initialized;
} ZcPosixFastSem;

static inline int zc_fsem_init(ZcPosixFastSem *s, int32_t initial, int32_t max_val) {
    if (s == NULL || max_val <= 0 || initial < 0 || initial > max_val) {
        return EINVAL;
    }
    atomic_init(&s->count, (uint32_t)initial);
    s->max_val = (uint32_t)max_val;
    atomic_init(&s->initialized, 1u);
    return 0;
}

static inline int zc_fsem_trywait(ZcPosixFastSem *s) {
    if (s == NULL || atomic_load_explicit(&s->initialized, memory_order_acquire) == 0u) {
        return EINVAL;
    }
    uint32_t cur = atomic_load_explicit(&s->count, memory_order_acquire);
    for (;;) {
        if (cur == 0u) {
            return EAGAIN;
        }
        if (atomic_compare_exchange_weak_explicit(
                &s->count, &cur, cur - 1u,
                memory_order_acq_rel, memory_order_acquire)) {
            return 0;
        }
    }
}

static inline int zc_fsem_post(ZcPosixFastSem *s) {
    if (s == NULL || atomic_load_explicit(&s->initialized, memory_order_acquire) == 0u) {
        return EINVAL;
    }
    uint32_t cur = atomic_load_explicit(&s->count, memory_order_acquire);
    for (;;) {
        if (cur >= s->max_val) {
            return EOVERFLOW;
        }
        if (atomic_compare_exchange_weak_explicit(
                &s->count, &cur, cur + 1u,
                memory_order_acq_rel, memory_order_acquire)) {
            return 0;
        }
    }
}

static inline int zc_fsem_getvalue(const ZcPosixFastSem *s, int32_t *val) {
    if (s == NULL || val == NULL ||
        atomic_load_explicit(&s->initialized, memory_order_acquire) == 0u) {
        return EINVAL;
    }
    *val = (int32_t)atomic_load_explicit(&s->count, memory_order_acquire);
    return 0;
}

static inline int zc_fsem_destroy(ZcPosixFastSem *s) {
    if (s == NULL || atomic_load_explicit(&s->initialized, memory_order_acquire) == 0u) {
        return EINVAL;
    }
    atomic_store_explicit(&s->initialized, 0u, memory_order_release);
    atomic_store_explicit(&s->count, 0u, memory_order_release);
    s->max_val = 0u;
    return 0;
}

/* -------------------------------------------------------------------------- */
/* 3. ZcPosixFastIdCache                                                      */
/* -------------------------------------------------------------------------- */

typedef struct ZcPosixFastIdCache {
    _Atomic uint64_t epoch;
    _Atomic uint32_t pid;
    _Atomic uint32_t uid;
    _Atomic uint32_t gid;
} ZcPosixFastIdCache;

static inline int zc_fic_init(
    ZcPosixFastIdCache *c,
    uint32_t pid,
    uint32_t uid,
    uint32_t gid
) {
    if (c == NULL) {
        return EINVAL;
    }
    atomic_init(&c->epoch, 0u);
    atomic_init(&c->pid, pid);
    atomic_init(&c->uid, uid);
    atomic_init(&c->gid, gid);
    return 0;
}

static inline uint32_t zc_fic_getpid(const ZcPosixFastIdCache *c) {
    if (c == NULL) {
        return 0u;
    }
    return atomic_load_explicit(&c->pid, memory_order_acquire);
}

static inline uint32_t zc_fic_getuid(const ZcPosixFastIdCache *c) {
    if (c == NULL) {
        return 0u;
    }
    return atomic_load_explicit(&c->uid, memory_order_acquire);
}

static inline uint32_t zc_fic_getgid(const ZcPosixFastIdCache *c) {
    if (c == NULL) {
        return 0u;
    }
    return atomic_load_explicit(&c->gid, memory_order_acquire);
}

static inline int zc_fic_invalidate_epoch(
    ZcPosixFastIdCache *c,
    uint32_t new_pid,
    uint32_t new_uid,
    uint32_t new_gid
) {
    if (c == NULL) {
        return EINVAL;
    }
    uint64_t ep = atomic_load_explicit(&c->epoch, memory_order_relaxed);
    atomic_store_explicit(&c->epoch, ep + 1u, memory_order_release);
    atomic_store_explicit(&c->pid, new_pid, memory_order_release);
    atomic_store_explicit(&c->uid, new_uid, memory_order_release);
    atomic_store_explicit(&c->gid, new_gid, memory_order_release);
    atomic_store_explicit(&c->epoch, ep + 2u, memory_order_release);
    return 0;
}

#ifdef __cplusplus
}
#endif

#endif /* ZC_POSIX_FASTSYNC_H */
