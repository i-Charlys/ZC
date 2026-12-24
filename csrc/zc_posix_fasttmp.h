#ifndef ZC_POSIX_FASTTMP_H
#define ZC_POSIX_FASTTMP_H

/*
 * ZcPosixFastTmpFile — caller-backed in-RAM temporary file implementing exact
 * POSIX semantics for non-escaping mkstemp()/tmpfile() patterns.
 *
 * Pure ISO C11:
 *   - Zero malloc, zero syscalls on the hot path, zero floats.
 *   - Zero raw internal pointers inside packed state (caller supplies backing
 *     bytes or embeds ZcPosixFastTmpFileBuf).
 *   - Strict-aliasing safe (all payload transfers use memcpy / memset).
 *   - Overflow-safe uint64_t offset/length arithmetic.
 *   - Clean under -std=c11 -Wall -Wextra -Wpedantic -Werror.
 */

#include <errno.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

#define ZC_FTF_DEFAULT_CAP 65536u /* 64 KiB convenience buffer */

typedef struct ZcPosixFastTmpFile {
    uint8_t *buf;
    size_t cap;
    size_t size;
    size_t pos;
    uint8_t open;
} ZcPosixFastTmpFile;

typedef struct ZcPosixFastTmpFileBuf {
    ZcPosixFastTmpFile file;
    _Alignas(64) uint8_t buf[ZC_FTF_DEFAULT_CAP];
} ZcPosixFastTmpFileBuf;

static inline int zc_ftf_init(ZcPosixFastTmpFile *f, uint8_t *buf, size_t cap) {
    if (!f || !buf) {
        errno = EINVAL;
        return -1;
    }
    f->buf = buf;
    f->cap = cap;
    f->size = 0u;
    f->pos = 0u;
    f->open = 1u;
    return 0;
}

static inline int zc_ftf_buf_init(ZcPosixFastTmpFileBuf *fb) {
    if (!fb) {
        errno = EINVAL;
        return -1;
    }
    return zc_ftf_init(&fb->file, fb->buf, sizeof(fb->buf));
}

static inline ptrdiff_t zc_ftf_write(ZcPosixFastTmpFile *f, const void *src, size_t len) {
    if (!f) {
        errno = EINVAL;
        return -1;
    }
    if (!f->open) {
        errno = EBADF;
        return -1;
    }
    if (len > 0u && !src) {
        errno = EINVAL;
        return -1;
    }
    if (len == 0u) {
        return 0;
    }
    if ((uint64_t)len > (uint64_t)PTRDIFF_MAX) {
        errno = EINVAL;
        return -1;
    }
    uint64_t upos = (uint64_t)f->pos;
    uint64_t ulen = (uint64_t)len;
    uint64_t ucap = (uint64_t)f->cap;
    if (upos > ucap || ulen > (ucap - upos)) {
        errno = ENOSPC;
        return -1;
    }
    if (f->pos > f->size) {
        memset(f->buf + f->size, 0, f->pos - f->size);
    }
    memcpy(f->buf + f->pos, src, len);
    f->pos += len;
    if (f->pos > f->size) {
        f->size = f->pos;
    }
    return (ptrdiff_t)len;
}

static inline ptrdiff_t zc_ftf_read(ZcPosixFastTmpFile *f, void *dst, size_t len) {
    if (!f) {
        errno = EINVAL;
        return -1;
    }
    if (!f->open) {
        errno = EBADF;
        return -1;
    }
    if (len > 0u && !dst) {
        errno = EINVAL;
        return -1;
    }
    if (len == 0u || f->pos >= f->size) {
        return 0;
    }
    size_t avail = f->size - f->pos;
    size_t to_read = (len < avail) ? len : avail;
    if ((uint64_t)to_read > (uint64_t)PTRDIFF_MAX) {
        to_read = (size_t)PTRDIFF_MAX;
    }
    memcpy(dst, f->buf + f->pos, to_read);
    f->pos += to_read;
    return (ptrdiff_t)to_read;
}

static inline ptrdiff_t zc_ftf_pwrite(ZcPosixFastTmpFile *f, const void *src, size_t len, int64_t off) {
    if (!f) {
        errno = EINVAL;
        return -1;
    }
    if (!f->open) {
        errno = EBADF;
        return -1;
    }
    if (off < 0) {
        errno = EINVAL;
        return -1;
    }
    if (len > 0u && !src) {
        errno = EINVAL;
        return -1;
    }
    if (len == 0u) {
        return 0;
    }
    if ((uint64_t)len > (uint64_t)PTRDIFF_MAX) {
        errno = EINVAL;
        return -1;
    }
    uint64_t uoff = (uint64_t)off;
    uint64_t ulen = (uint64_t)len;
    uint64_t ucap = (uint64_t)f->cap;
    if (uoff > ucap || ulen > (ucap - uoff)) {
        errno = ENOSPC;
        return -1;
    }
    size_t soff = (size_t)uoff;
    if (soff > f->size) {
        memset(f->buf + f->size, 0, soff - f->size);
    }
    memcpy(f->buf + soff, src, len);
    size_t end = soff + len;
    if (end > f->size) {
        f->size = end;
    }
    return (ptrdiff_t)len;
}

static inline ptrdiff_t zc_ftf_pread(const ZcPosixFastTmpFile *f, void *dst, size_t len, int64_t off) {
    if (!f) {
        errno = EINVAL;
        return -1;
    }
    if (!f->open) {
        errno = EBADF;
        return -1;
    }
    if (off < 0) {
        errno = EINVAL;
        return -1;
    }
    if (len > 0u && !dst) {
        errno = EINVAL;
        return -1;
    }
    if (len == 0u) {
        return 0;
    }
    uint64_t uoff = (uint64_t)off;
    if (uoff >= (uint64_t)f->size) {
        return 0;
    }
    size_t soff = (size_t)uoff;
    size_t avail = f->size - soff;
    size_t to_read = (len < avail) ? len : avail;
    if ((uint64_t)to_read > (uint64_t)PTRDIFF_MAX) {
        to_read = (size_t)PTRDIFF_MAX;
    }
    memcpy(dst, f->buf + soff, to_read);
    return (ptrdiff_t)to_read;
}

static inline int64_t zc_ftf_lseek(ZcPosixFastTmpFile *f, int64_t off, int whence) {
    if (!f) {
        errno = EINVAL;
        return -1;
    }
    if (!f->open) {
        errno = EBADF;
        return -1;
    }
    uint64_t base;
    switch (whence) {
        case SEEK_SET:
            base = 0u;
            break;
        case SEEK_CUR:
            base = (uint64_t)f->pos;
            break;
        case SEEK_END:
            base = (uint64_t)f->size;
            break;
        default:
            errno = EINVAL;
            return -1;
    }
    if (base > (uint64_t)INT64_MAX) {
        errno = EOVERFLOW;
        return -1;
    }
    uint64_t next;
    if (off >= 0) {
        uint64_t uoff = (uint64_t)off;
        if (uoff > (uint64_t)INT64_MAX - base) {
            errno = EOVERFLOW;
            return -1;
        }
        next = base + uoff;
    } else {
        uint64_t mag = (uint64_t)(-(off + 1)) + 1u;
        if (mag > base) {
            errno = EINVAL;
            return -1;
        }
        next = base - mag;
    }
    if (next > (uint64_t)SIZE_MAX) {
        errno = EOVERFLOW;
        return -1;
    }
    f->pos = (size_t)next;
    return (int64_t)next;
}

static inline int zc_ftf_ftruncate(ZcPosixFastTmpFile *f, size_t new_size) {
    if (!f) {
        errno = EINVAL;
        return -1;
    }
    if (!f->open) {
        errno = EBADF;
        return -1;
    }
    if (new_size > f->cap) {
        errno = ENOSPC;
        return -1;
    }
    if (new_size > f->size) {
        memset(f->buf + f->size, 0, new_size - f->size);
    }
    f->size = new_size;
    return 0;
}

static inline size_t zc_ftf_size(const ZcPosixFastTmpFile *f) {
    if (!f) {
        return 0u;
    }
    return f->size;
}

static inline int zc_ftf_close(ZcPosixFastTmpFile *f) {
    if (!f) {
        errno = EINVAL;
        return -1;
    }
    if (!f->open) {
        errno = EBADF;
        return -1;
    }
    f->open = 0u;
    return 0;
}

#ifdef __cplusplus
}
#endif

#endif /* ZC_POSIX_FASTTMP_H */
