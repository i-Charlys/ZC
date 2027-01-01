/*
 * zc_span.c — lists on reserved virtual memory, behind std/span. Zero heap.
 *
 * A span's address range is reserved once and never moves, so appending to one list can
 * never move it or any other, and a slice taken earlier stays good. Three ways to get one:
 *   empty      pages appear as they are written;
 *   file       the file is the start of the list (private: the file on disk is not changed);
 *   computed   a block is produced by a rule the first time it is read (page protection).
 * Closing returns the memory but keeps the address: a late use faults, it never reads
 * somebody else's data.
 *
 * shortcut: Linux only (memfd, SIGSEGV on protection). Add macOS when something needs it.
 */
#ifndef __linux__
#error "std/span needs Linux"
#endif
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <errno.h>
#include <fcntl.h>
#include <sched.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

#define ZC_SPAN_MAX UINT32_MAX /* a ZC slice holds a 32-bit length */
#define ZC_SPAN_RULES 1024     /* computed spans open at once */

typedef void (*zc_span_rule_fn)(uint8_t *out, uint32_t n, uint64_t at, const uint8_t *src, uint32_t src_len);

typedef struct {
    uint8_t *view, *fill; /* fill: writable alias of a computed span */
    uint64_t len, room, block, map;
    _Atomic uint8_t *state; /* per block: 0 empty, 1 being computed, 2 ready */
    zc_span_rule_fn rule;
    const uint8_t *src;
    uint32_t src_len;
    uint32_t slot;
} ZcSpan;

static ZcSpan *_Atomic zc_span_lazy_list[ZC_SPAN_RULES];
static struct sigaction zc_span_old;
static atomic_int zc_span_armed;

static uint64_t zc_span_round(uint64_t n, uint64_t to) { return (n + to - 1) / to * to; }

static void *zc_span_map(uint64_t n, int prot, int flags, int fd) {
    void *p = mmap(NULL, n, prot, flags | MAP_NORESERVE, fd, 0);
    return p == MAP_FAILED ? NULL : p;
}

static ZcSpan *zc_span_header(void) {
    return zc_span_map(sizeof(ZcSpan), PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1);
}

static void zc_span_drop(ZcSpan *s, int32_t *err) {
    *err = errno ? errno : EINVAL;
    if (s) munmap(s, sizeof(*s));
}

void *zc_span_new(uint64_t room, int32_t *err) {
    ZcSpan *s = zc_span_header();
    errno = room == 0 || room > ZC_SPAN_MAX ? EINVAL : 0;
    if (!s || errno) {
        zc_span_drop(s, err);
        return NULL;
    }
    s->room = room;
    s->map = zc_span_round(room, (uint64_t)sysconf(_SC_PAGESIZE));
    s->view = zc_span_map(s->map, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1);
    if (!s->view) {
        zc_span_drop(s, err);
        return NULL;
    }
    return s;
}

/* The file, then room for `extra` more bytes. shortcut: a file cut by somebody else while
 * mapped faults (SIGBUS); copy it first if that can happen. */
void *zc_span_file(const char *path, uint64_t extra, int32_t *err) {
    struct stat st;
    int fd = open(path, O_RDONLY | O_CLOEXEC);
    if (fd < 0 || fstat(fd, &st) != 0 || !S_ISREG(st.st_mode)) {
        *err = fd < 0 ? errno : EINVAL;
        if (fd >= 0) close(fd);
        return NULL;
    }
    uint64_t size = (uint64_t)st.st_size;
    ZcSpan *s = NULL;
    errno = EFBIG;
    if (size <= ZC_SPAN_MAX && extra <= ZC_SPAN_MAX - size)
        s = zc_span_new(size + extra ? size + extra : 1, err);
    else
        *err = EFBIG;
    if (s && size &&
        mmap(s->view, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_FIXED, fd, 0) == MAP_FAILED) {
        *err = errno;
        munmap(s->view, s->map);
        munmap(s, sizeof(*s));
        s = NULL;
    }
    close(fd);
    if (s) s->len = size;
    return s;
}

static void zc_span_fault(int sig, siginfo_t *info, void *context) {
    static _Thread_local const uint8_t *again;
    const uint8_t *at = info->si_addr;
    int saved = errno;
    for (unsigned i = 0; i < ZC_SPAN_RULES; i++) {
        ZcSpan *s = atomic_load_explicit(&zc_span_lazy_list[i], memory_order_acquire);
        if (!s || at < s->view || at >= s->view + s->map) continue;
        uint64_t b = (uint64_t)(at - s->view) / s->block, from = b * s->block;
        uint8_t empty = 0;
        if (atomic_compare_exchange_strong(&s->state[b], &empty, 1)) {
            uint64_t n = s->len - from < s->block ? s->len - from : s->block;
            s->rule(s->fill + from, (uint32_t)n, from, s->src, s->src_len);
            uint64_t span = s->map - from < s->block ? s->map - from : s->block;
            if (mprotect(s->view + from, span, PROT_READ) != 0) abort(); /* out of mappings */
            atomic_store_explicit(&s->state[b], 2, memory_order_release);
        } else if (empty == 2 && again == at) {
            break; /* ready and still faulting: a write to a computed list */
        } else {
            again = empty == 2 ? at : NULL;
            while (atomic_load_explicit(&s->state[b], memory_order_acquire) != 2) sched_yield();
        }
        errno = saved;
        return;
    }
    /* Not ours: hand it back, the access runs again and faults the usual way. */
    (void)sig;
    (void)context;
    sigaction(SIGSEGV, &zc_span_old, NULL);
    errno = saved;
}

/* `len` bytes produced block by block by `rule` on first read. `src` must outlive the span.
 * shortcut: a system call handed a block nobody read yet gets EFAULT; see zc_span_ready. */
void *zc_span_lazy(uint64_t len, zc_span_rule_fn rule, const uint8_t *src, uint32_t src_len) {
    ZcSpan *s = zc_span_header();
    uint64_t page = (uint64_t)sysconf(_SC_PAGESIZE);
    if (!s || len == 0 || len > ZC_SPAN_MAX) goto fail;
    s->len = s->room = len;
    s->map = zc_span_round(len, page);
    /* at most 4096 blocks, so one list stays far below the kernel's 65530 mappings */
    s->block = zc_span_round(len / 4096 + 1, 65536);
    s->rule = rule;
    s->src = src;
    s->src_len = src_len;
    int fd = memfd_create("zc_span", MFD_CLOEXEC);
    if (fd < 0 || ftruncate(fd, (off_t)s->map) != 0) {
        if (fd >= 0) close(fd);
        goto fail;
    }
    s->view = zc_span_map(s->map, PROT_NONE, MAP_SHARED, fd);
    s->fill = zc_span_map(s->map, PROT_READ | PROT_WRITE, MAP_SHARED, fd);
    close(fd);
    s->state = zc_span_map(s->map / s->block + 1, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1);
    if (!s->view || !s->fill || !s->state) goto fail;
    int expected = 0;
    if (atomic_compare_exchange_strong(&zc_span_armed, &expected, 1)) {
        struct sigaction sa;
        memset(&sa, 0, sizeof(sa));
        sa.sa_sigaction = zc_span_fault;
        sa.sa_flags = SA_SIGINFO | SA_NODEFER; /* a rule may read another computed list */
        sigemptyset(&sa.sa_mask);
        if (sigaction(SIGSEGV, &sa, &zc_span_old) != 0) abort();
    } else {
        struct sigaction now; /* put it back if a foreign fault made us step aside */
        if (sigaction(SIGSEGV, NULL, &now) == 0 && now.sa_sigaction != zc_span_fault) {
            now.sa_sigaction = zc_span_fault;
            now.sa_flags = SA_SIGINFO | SA_NODEFER;
            sigaction(SIGSEGV, &now, NULL);
        }
    }
    for (unsigned i = 0; i < ZC_SPAN_RULES; i++) {
        ZcSpan *none = NULL;
        s->slot = i;
        if (atomic_compare_exchange_strong(&zc_span_lazy_list[i], &none, s)) return s;
    }
fail:
    if (s) {
        if (s->view) munmap(s->view, s->map);
        if (s->fill) munmap(s->fill, s->map);
        if (s->state) munmap((void *)s->state, s->map / s->block + 1);
        munmap(s, sizeof(*s));
    }
    return NULL;
}

bool zc_span_ok(void *h) { return h != NULL; }

uint64_t zc_span_len(void *h) { return h ? ((ZcSpan *)h)->len : 0; }

uint8_t *zc_span_data(void *h) { return h ? ((ZcSpan *)h)->view : NULL; }

/* Compute every block now, before the bytes go to a system call. */
void zc_span_ready(void *h) {
    ZcSpan *s = h;
    if (!s || !s->rule) return;
    for (uint64_t at = 0; at < s->len; at += s->block) (void)*(volatile const uint8_t *)(s->view + at);
}

bool zc_span_push(void *h, const uint8_t *data, uint64_t n) {
    ZcSpan *s = h;
    if (!s || s->rule || n > s->room - s->len) return false;
    if (n) memmove(s->view + s->len, data, n);
    s->len += n;
    return true;
}

bool zc_span_widen(void *h, uint64_t n) {
    ZcSpan *s = h;
    if (!s || s->rule || n < s->len || n > s->room) return false;
    s->len = n; /* never written past len, so the pages are still zero */
    return true;
}

void zc_span_close(void *h) {
    ZcSpan *s = h;
    if (!s || !s->view) return;
    if (s->rule) {
        atomic_store(&zc_span_lazy_list[s->slot], NULL);
        munmap(s->fill, s->map);
        munmap((void *)s->state, s->map / s->block + 1);
    }
    /* keep the address, give back the memory */
    if (mmap(s->view, s->map, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE | MAP_FIXED, -1, 0) == MAP_FAILED)
        abort();
    memset(s, 0, sizeof(*s));
}
