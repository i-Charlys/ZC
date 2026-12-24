#ifndef ZC_POSIX_FASTIPC_H
#define ZC_POSIX_FASTIPC_H

/*
 * ZcPosixFastSockPair & ZcPosixFastAnonMmap — 0-syscall pure ISO C11 fast paths.
 *
 * 1. ZcPosixFastSockPair:
 *    Full-duplex lock-free atomic SPSC pair for non-escaping
 *    socketpair(AF_UNIX, SOCK_STREAM|SOCK_DGRAM, 0, sv).
 *    Built from two directional ZcPosixFastPipe rings (ab: 0->1, ba: 1->0).
 *
 * 2. ZcPosixFastAnonMmap:
 *    Arena-backed 64-byte-aligned zero-filled allocator for non-escaping
 *    mmap(NULL, len, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0)
 *    and munmap(ptr, len). Stores offsets only inside its free-slot table.
 *
 * Pure ISO C11:
 *   - Zero malloc, zero floats, zero syscalls on the hot path.
 *   - Strict-aliasing safe (all payload copies via memcpy / memset).
 *   - Clean under -std=c11 -Wall -Wextra -Wpedantic -Werror.
 */

#include <errno.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#include "zc_posix_fastpipe.h"

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * 1. ZcPosixFastSockPair
 * ========================================================================= */

#define ZC_FSP_DEFAULT_CAP 65536u /* 64 KiB per direction */

typedef struct ZcPosixFastSockPair {
    ZcPosixFastPipe ab;         /* end 0 -> end 1 */
    ZcPosixFastPipe ba;         /* end 1 -> end 0 */
    uint8_t *buf_ab;            /* caller-supplied ring bytes for ab */
    uint8_t *buf_ba;            /* caller-supplied ring bytes for ba */
    _Atomic uint32_t closed;    /* bit 0: end 0 closed, bit 1: end 1 closed */
    uint32_t _pad;
} ZcPosixFastSockPair;

typedef struct ZcPosixFastSockPairBuf {
    ZcPosixFastSockPair sp;
    _Alignas(64) uint8_t buf_ab[ZC_FSP_DEFAULT_CAP];
    _Alignas(64) uint8_t buf_ba[ZC_FSP_DEFAULT_CAP];
} ZcPosixFastSockPairBuf;

static inline int zc_fsp_init(
    ZcPosixFastSockPair *sp,
    uint8_t *buf_ab,
    uint8_t *buf_ba,
    size_t cap_pow2,
    bool nonblock
) {
    if (!sp || !buf_ab || !buf_ba || cap_pow2 == 0u || cap_pow2 > (size_t)UINT32_MAX) {
        errno = EINVAL;
        return -1;
    }
    if (!zc_fp_is_pow2((uint32_t)cap_pow2)) {
        errno = EINVAL;
        return -1;
    }
    if (zc_fp_init(&sp->ab, (uint32_t)cap_pow2, nonblock) != 0) {
        return -1;
    }
    if (zc_fp_init(&sp->ba, (uint32_t)cap_pow2, nonblock) != 0) {
        return -1;
    }
    sp->buf_ab = buf_ab;
    sp->buf_ba = buf_ba;
    atomic_init(&sp->closed, 0u);
    sp->_pad = 0u;
    return 0;
}

static inline int zc_fsp_buf_init(ZcPosixFastSockPairBuf *spb, bool nonblock) {
    if (!spb) {
        errno = EINVAL;
        return -1;
    }
    return zc_fsp_init(&spb->sp, spb->buf_ab, spb->buf_ba, ZC_FSP_DEFAULT_CAP, nonblock);
}

static inline ptrdiff_t zc_fsp_send(
    ZcPosixFastSockPair *sp,
    int end_idx,
    const void *buf,
    size_t len
) {
    if (!sp || (end_idx != 0 && end_idx != 1)) {
        errno = EINVAL;
        return -1;
    }
    if (end_idx == 0) {
        return zc_fp_write(&sp->ab, sp->buf_ab, buf, len);
    }
    return zc_fp_write(&sp->ba, sp->buf_ba, buf, len);
}

static inline ptrdiff_t zc_fsp_recv(
    ZcPosixFastSockPair *sp,
    int end_idx,
    void *buf,
    size_t len
) {
    if (!sp || (end_idx != 0 && end_idx != 1)) {
        errno = EINVAL;
        return -1;
    }
    if (end_idx == 0) {
        return zc_fp_read(&sp->ba, sp->buf_ba, buf, len);
    }
    return zc_fp_read(&sp->ab, sp->buf_ab, buf, len);
}

static inline int zc_fsp_close(ZcPosixFastSockPair *sp, int end_idx) {
    uint32_t bit;
    uint32_t prev;
    if (!sp || (end_idx != 0 && end_idx != 1)) {
        errno = EINVAL;
        return -1;
    }
    bit = (end_idx == 0) ? 1u : 2u;
    prev = atomic_fetch_or_explicit(&sp->closed, bit, memory_order_acq_rel);
    if ((prev & bit) != 0u) {
        errno = EBADF;
        return -1;
    }
    if (end_idx == 0) {
        (void)zc_fp_close_write(&sp->ab);
        (void)zc_fp_close_read(&sp->ba);
    } else {
        (void)zc_fp_close_write(&sp->ba);
        (void)zc_fp_close_read(&sp->ab);
    }
    return 0;
}

/* =========================================================================
 * 2. ZcPosixFastAnonMmap
 * ========================================================================= */

#define ZC_FAM_ALIGN          64u
#define ZC_FAM_MAX_FREE_SLOTS 32u

typedef struct ZcFamFreeSlot {
    size_t off;
    size_t len;
    uint8_t in_use;
    uint8_t _pad[7];
} ZcFamFreeSlot;

typedef struct ZcPosixFastAnonMmap {
    uint8_t *backing;
    size_t cap;
    size_t offset;
    size_t live_bytes;
    size_t free_count;
    uint32_t alloc_count;
    uint32_t free_slot_overflow;
    ZcFamFreeSlot free_slots[ZC_FAM_MAX_FREE_SLOTS];
} ZcPosixFastAnonMmap;

static inline bool zc_fam_align_up_u64(uint64_t val, uint64_t *out) {
    const uint64_t mask = (uint64_t)(ZC_FAM_ALIGN - 1u);
    if (val > UINT64_MAX - mask) {
        return false;
    }
    *out = (val + mask) & ~mask;
    return true;
}

static inline int zc_fam_init(ZcPosixFastAnonMmap *a, uint8_t *backing, size_t cap) {
    if (!a || !backing || cap < (size_t)ZC_FAM_ALIGN) {
        errno = EINVAL;
        return -1;
    }
    if ((((uintptr_t)backing) & ((uintptr_t)(ZC_FAM_ALIGN - 1u))) != 0u) {
        errno = EINVAL;
        return -1;
    }
    if ((cap & (size_t)(ZC_FAM_ALIGN - 1u)) != 0u) {
        errno = EINVAL;
        return -1;
    }
    a->backing = backing;
    a->cap = cap;
    a->offset = 0u;
    a->live_bytes = 0u;
    a->free_count = 0u;
    a->alloc_count = 0u;
    a->free_slot_overflow = 0u;
    memset(a->free_slots, 0, sizeof(a->free_slots));
    return 0;
}

static inline int zc_fam_mmap(ZcPosixFastAnonMmap *a, size_t len, void **out_ptr) {
    uint64_t aligned_u64 = 0u;
    size_t aligned;
    size_t i;

    if (!a || !a->backing || !out_ptr || len == 0u) {
        errno = EINVAL;
        return -1;
    }
    if (!zc_fam_align_up_u64((uint64_t)len, &aligned_u64) ||
        aligned_u64 > (uint64_t)SIZE_MAX ||
        aligned_u64 > (uint64_t)a->cap) {
        errno = ENOMEM;
        return -1;
    }
    aligned = (size_t)aligned_u64;

    /* First-fit check in offset-only free-slot table. */
    if (a->free_count > 0u) {
        for (i = 0u; i < ZC_FAM_MAX_FREE_SLOTS; i++) {
            ZcFamFreeSlot *s = &a->free_slots[i];
            if (s->in_use != 0u && s->len >= aligned) {
                size_t off = s->off;
                if (s->len == aligned) {
                    s->off = 0u;
                    s->len = 0u;
                    s->in_use = 0u;
                    a->free_count--;
                } else {
                    s->off += aligned;
                    s->len -= aligned;
                }
                memset(a->backing + off, 0, aligned);
                a->live_bytes += aligned;
                a->alloc_count++;
                *out_ptr = (void *)(a->backing + off);
                return 0;
            }
        }
    }

    /* Bump allocate from monotonic top offset. */
    if (aligned > a->cap - a->offset) {
        errno = ENOMEM;
        return -1;
    }
    {
        size_t off = a->offset;
        a->offset += aligned;
        memset(a->backing + off, 0, aligned);
        a->live_bytes += aligned;
        a->alloc_count++;
        *out_ptr = (void *)(a->backing + off);
        return 0;
    }
}

static inline int zc_fam_munmap(ZcPosixFastAnonMmap *a, void *ptr, size_t len) {
    uintptr_t base;
    uintptr_t p;
    uint64_t aligned_u64 = 0u;
    size_t off;
    size_t aligned;
    size_t i;

    if (!a || !a->backing || !ptr || len == 0u) {
        errno = EINVAL;
        return -1;
    }
    base = (uintptr_t)a->backing;
    p = (uintptr_t)ptr;
    if (p < base || (p - base) > a->cap) {
        errno = EINVAL;
        return -1;
    }
    off = (size_t)(p - base);
    if ((off & (size_t)(ZC_FAM_ALIGN - 1u)) != 0u) {
        errno = EINVAL;
        return -1;
    }
    if (!zc_fam_align_up_u64((uint64_t)len, &aligned_u64) ||
        aligned_u64 > (uint64_t)SIZE_MAX ||
        aligned_u64 > (uint64_t)(a->cap - off)) {
        errno = EINVAL;
        return -1;
    }
    aligned = (size_t)aligned_u64;
    if (off > a->offset || aligned > a->offset - off || aligned > a->live_bytes) {
        errno = EINVAL;
        return -1;
    }

    a->live_bytes -= aligned;

    /* LIFO top rewind + coalesce any newly exposed trailing free slots. */
    if (off + aligned == a->offset) {
        bool rewound = true;
        a->offset = off;
        while (rewound && a->free_count > 0u) {
            rewound = false;
            for (i = 0u; i < ZC_FAM_MAX_FREE_SLOTS; i++) {
                ZcFamFreeSlot *s = &a->free_slots[i];
                if (s->in_use != 0u && s->off + s->len == a->offset) {
                    a->offset = s->off;
                    s->off = 0u;
                    s->len = 0u;
                    s->in_use = 0u;
                    a->free_count--;
                    rewound = true;
                }
            }
        }
        return 0;
    }

    /* Try to coalesce with an adjacent free slot. */
    for (i = 0u; i < ZC_FAM_MAX_FREE_SLOTS; i++) {
        ZcFamFreeSlot *s = &a->free_slots[i];
        if (s->in_use == 0u) {
            continue;
        }
        if (s->off + s->len == off) {
            s->len += aligned;
            return 0;
        }
        if (off + aligned == s->off) {
            s->off = off;
            s->len += aligned;
            return 0;
        }
    }

    /* Otherwise record into an unused free slot. */
    for (i = 0u; i < ZC_FAM_MAX_FREE_SLOTS; i++) {
        ZcFamFreeSlot *s = &a->free_slots[i];
        if (s->in_use == 0u) {
            s->off = off;
            s->len = aligned;
            s->in_use = 1u;
            a->free_count++;
            return 0;
        }
    }

    /* Free-slot table full; bytes remain reserved until zc_fam_reset(). */
    a->free_slot_overflow++;
    return 0;
}

static inline void zc_fam_reset(ZcPosixFastAnonMmap *a) {
    if (!a) {
        return;
    }
    a->offset = 0u;
    a->live_bytes = 0u;
    a->free_count = 0u;
    a->alloc_count = 0u;
    a->free_slot_overflow = 0u;
    memset(a->free_slots, 0, sizeof(a->free_slots));
}

#ifdef __cplusplus
}
#endif

#endif /* ZC_POSIX_FASTIPC_H */
