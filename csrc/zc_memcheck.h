/*
 * zc_memcheck.h — ZC Embedded Valgrind-Style Shadow-Memory Runtime (Pure C11)
 *
 * Portable across Linux (x86-64 / ARM64), macOS (ARM64), and Windows (MSVC/MinGW).
 * Zero external dependencies. Tracks per-allocation:
 *   - Redzones (32B left + 32B right poisoned with 0xFD) -> Heap overflow/underflow
 *   - Shadow V-bits (1 byte per user byte: 0x00=uninit, 0xFF=init) -> Uninitialized reads
 *   - Quarantine state (ALIVE / FREED, poisoned 0xDD) -> Use-after-free & Double-free
 *   - Exact ZC source origin (alloc_file:alloc_line, free_file:free_line)
 *   - Automatic atexit() Valgrind-style ERROR SUMMARY + LEAK SUMMARY (human & JSON for --diag=ai)
 */
#ifndef ZC_MEMCHECK_H
#define ZC_MEMCHECK_H

#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

#define ZC_MC_REDZONE_BYTES 32u
#define ZC_MC_POISON_REDZONE 0xFDu
#define ZC_MC_POISON_UNINIT  0xCDu
#define ZC_MC_POISON_FREED   0xDDu
#define ZC_MC_MAX_RECORDS    65536u

typedef enum {
    ZC_MC_STATE_EMPTY = 0,
    ZC_MC_STATE_ALIVE = 1,
    ZC_MC_STATE_FREED = 2
} ZcMcState;

typedef struct {
    uint8_t *raw_ptr;
    uint8_t *user_ptr;
    uint8_t *vbits;
    size_t   size;
    ZcMcState state;
    const char *alloc_file;
    int      alloc_line;
    const char *free_file;
    int      free_line;
} ZcMcRecord;

typedef struct {
    ZcMcRecord records[ZC_MC_MAX_RECORDS];
    size_t count;
    int    atexit_registered;
    int    json_mode;
    int    exit_on_error;
    size_t err_overflow;
    size_t err_uaf;
    size_t err_double_free;
    size_t err_invalid_free;
    size_t err_uninit;
    size_t err_redzone;
    size_t total_allocs;
    size_t total_frees;
    size_t total_bytes_alloc;
} ZcMcEngine;

static ZcMcEngine g_zc_mc;

static void zc_mc_report_summary(void);

static inline void zc_mc_init_once(void) {
    if (!g_zc_mc.atexit_registered) {
        g_zc_mc.atexit_registered = 1;
        const char *jm = getenv("ZC_MEMCHECK_JSON");
        g_zc_mc.json_mode = (jm != NULL && jm[0] == '1') ? 1 : 0;
        const char *ex = getenv("ZC_MEMCHECK_EXIT_ON_ERR");
        g_zc_mc.exit_on_error = (ex != NULL && ex[0] == '1') ? 1 : 0;
        atexit(zc_mc_report_summary);
    }
}

#if defined(__GNUC__) || defined(__clang__)
__attribute__((constructor))
static void zc_mc_auto_init(void) {
    zc_mc_init_once();
}
#endif

static inline int zc_mc_check_redzone_intact(const ZcMcRecord *rec) {
    if (!rec || !rec->raw_ptr) return 1;
    const uint8_t *left = rec->raw_ptr;
    const uint8_t *right = rec->user_ptr + rec->size;
    for (size_t i = 0; i < ZC_MC_REDZONE_BYTES; ++i) {
        if (left[i] != ZC_MC_POISON_REDZONE || right[i] != ZC_MC_POISON_REDZONE) {
            return 0;
        }
    }
    return 1;
}

static inline ZcMcRecord *zc_mc_find_exact(const void *ptr) {
    const uint8_t *p = (const uint8_t *)ptr;
    for (size_t i = g_zc_mc.count; i > 0; --i) {
        if (g_zc_mc.records[i - 1].user_ptr == p) {
            return &g_zc_mc.records[i - 1];
        }
    }
    return NULL;
}

static inline ZcMcRecord *zc_mc_find_containing(const void *ptr, size_t len, int *out_oob) {
    const uintptr_t addr = (uintptr_t)ptr;
    *out_oob = 0;
    for (size_t i = g_zc_mc.count; i > 0; --i) {
        ZcMcRecord *rec = &g_zc_mc.records[i - 1];
        if (!rec->raw_ptr) continue;
        uintptr_t lo = (uintptr_t)rec->user_ptr;
        uintptr_t hi = lo + rec->size;
        uintptr_t rlo = (uintptr_t)rec->raw_ptr;
        uintptr_t rhi = hi + ZC_MC_REDZONE_BYTES;
        if (addr >= lo && addr < hi) {
            if (addr + len > hi) {
                *out_oob = 1;
            }
            return rec;
        }
        if (addr >= rlo && addr < rhi) {
            *out_oob = 1;
            return rec;
        }
    }
    return NULL;
}

static inline void *zc_mc_alloc_impl(size_t size, int zero_init, const char *file, int line) {
    zc_mc_init_once();
    size_t eff_size = (size == 0) ? 1u : size;
    size_t total = ZC_MC_REDZONE_BYTES + eff_size + ZC_MC_REDZONE_BYTES;
    uint8_t *raw = (uint8_t *)(malloc)(total);
    if (!raw) return NULL;
    uint8_t *vbits = (uint8_t *)(malloc)(eff_size);
    if (!vbits) {
        (free)(raw);
        return NULL;
    }

    memset(raw, ZC_MC_POISON_REDZONE, ZC_MC_REDZONE_BYTES);
    uint8_t *user = raw + ZC_MC_REDZONE_BYTES;
    memset(user + eff_size, ZC_MC_POISON_REDZONE, ZC_MC_REDZONE_BYTES);
    if (zero_init) {
        memset(user, 0x00, eff_size);
        memset(vbits, 0xFF, eff_size);
    } else {
        memset(user, ZC_MC_POISON_UNINIT, eff_size);
        memset(vbits, 0x00, eff_size);
    }

    if (g_zc_mc.count < ZC_MC_MAX_RECORDS) {
        ZcMcRecord *rec = &g_zc_mc.records[g_zc_mc.count++];
        rec->raw_ptr = raw;
        rec->user_ptr = user;
        rec->vbits = vbits;
        rec->size = eff_size;
        rec->state = ZC_MC_STATE_ALIVE;
        rec->alloc_file = file ? file : "<unknown>";
        rec->alloc_line = line;
        rec->free_file = NULL;
        rec->free_line = 0;
    }
    g_zc_mc.total_allocs++;
    g_zc_mc.total_bytes_alloc += eff_size;
    return (void *)user;
}

static inline void *zc_mc_malloc(size_t size, const char *file, int line) {
    return zc_mc_alloc_impl(size, 0, file, line);
}

static inline void *zc_mc_calloc(size_t nmemb, size_t size, const char *file, int line) {
    return zc_mc_alloc_impl(nmemb * size, 1, file, line);
}

static inline void zc_mc_free(void *ptr, const char *file, int line) {
    zc_mc_init_once();
    if (!ptr) return;
    ZcMcRecord *rec = zc_mc_find_exact(ptr);
    if (!rec) {
        g_zc_mc.err_invalid_free++;
        fprintf(stderr,
            "==ZC-MEMCHECK== [INVALID_FREE] free of untracked/invalid pointer %p at %s:%d\n",
            ptr, file ? file : "<unknown>", line);
        return;
    }
    if (rec->state == ZC_MC_STATE_FREED) {
        g_zc_mc.err_double_free++;
        fprintf(stderr,
            "==ZC-MEMCHECK== [DOUBLE_FREE] pointer %p (%zu B) at %s:%d\n"
            "  first freed at %s:%d\n"
            "  allocated at %s:%d\n",
            ptr, rec->size, file ? file : "<unknown>", line,
            rec->free_file ? rec->free_file : "<unknown>", rec->free_line,
            rec->alloc_file, rec->alloc_line);
        return;
    }
    if (!zc_mc_check_redzone_intact(rec)) {
        g_zc_mc.err_redzone++;
        fprintf(stderr,
            "==ZC-MEMCHECK== [HEAP_OVERFLOW] redzone corrupted on free of %p (%zu B) at %s:%d\n"
            "  allocated at %s:%d\n",
            ptr, rec->size, file ? file : "<unknown>", line,
            rec->alloc_file, rec->alloc_line);
    }
    memset(rec->user_ptr, ZC_MC_POISON_FREED, rec->size);
    memset(rec->vbits, 0x00, rec->size);
    rec->state = ZC_MC_STATE_FREED;
    rec->free_file = file ? file : "<unknown>";
    rec->free_line = line;
    g_zc_mc.total_frees++;
}

static inline void *zc_mc_realloc(void *ptr, size_t new_size, const char *file, int line) {
    zc_mc_init_once();
    if (!ptr) return zc_mc_malloc(new_size, file, line);
    if (new_size == 0) {
        zc_mc_free(ptr, file, line);
        return NULL;
    }
    ZcMcRecord *old_rec = zc_mc_find_exact(ptr);
    if (!old_rec || old_rec->state != ZC_MC_STATE_ALIVE) {
        g_zc_mc.err_uaf++;
        fprintf(stderr,
            "==ZC-MEMCHECK== [USE_AFTER_FREE] realloc on freed/invalid pointer %p at %s:%d\n",
            ptr, file ? file : "<unknown>", line);
        return NULL;
    }
    void *np = zc_mc_malloc(new_size, file, line);
    if (!np) return NULL;
    size_t copy_n = (old_rec->size < new_size) ? old_rec->size : new_size;
    memcpy(np, old_rec->user_ptr, copy_n);
    ZcMcRecord *new_rec = zc_mc_find_exact(np);
    if (new_rec) {
        memcpy(new_rec->vbits, old_rec->vbits, copy_n);
    }
    zc_mc_free(ptr, file, line);
    return np;
}

static inline void zc_mc_check_read(const void *ptr, size_t len, const char *file, int line) {
    zc_mc_init_once();
    if (!ptr || len == 0) return;
    int oob = 0;
    ZcMcRecord *rec = zc_mc_find_containing(ptr, len, &oob);
    if (!rec) return;
    if (rec->state == ZC_MC_STATE_FREED) {
        g_zc_mc.err_uaf++;
        fprintf(stderr,
            "==ZC-MEMCHECK== [USE_AFTER_FREE] invalid read of size %zu at %s:%d\n"
            "  freed at %s:%d\n"
            "  allocated at %s:%d\n",
            len, file ? file : "<unknown>", line,
            rec->free_file ? rec->free_file : "<unknown>", rec->free_line,
            rec->alloc_file, rec->alloc_line);
        return;
    }
    if (oob) {
        g_zc_mc.err_overflow++;
        fprintf(stderr,
            "==ZC-MEMCHECK== [HEAP_OVERFLOW] out-of-bounds read of size %zu at %s:%d\n"
            "  block of %zu B allocated at %s:%d\n",
            len, file ? file : "<unknown>", line,
            rec->size, rec->alloc_file, rec->alloc_line);
        return;
    }
    size_t off = (size_t)((const uint8_t *)ptr - rec->user_ptr);
    for (size_t i = 0; i < len; ++i) {
        if (rec->vbits[off + i] == 0x00u) {
            g_zc_mc.err_uninit++;
            fprintf(stderr,
                "==ZC-MEMCHECK== [UNINIT_READ] read of uninitialised byte at offset +%zu (size %zu) at %s:%d\n"
                "  Uninitialised value was created by heap allocation at %s:%d\n",
                off + i, len, file ? file : "<unknown>", line,
                rec->alloc_file, rec->alloc_line);
            break;
        }
    }
}

static inline void zc_mc_check_write(void *ptr, size_t len, const char *file, int line) {
    zc_mc_init_once();
    if (!ptr || len == 0) return;
    int oob = 0;
    ZcMcRecord *rec = zc_mc_find_containing(ptr, len, &oob);
    if (!rec) return;
    if (rec->state == ZC_MC_STATE_FREED) {
        g_zc_mc.err_uaf++;
        fprintf(stderr,
            "==ZC-MEMCHECK== [USE_AFTER_FREE] invalid write of size %zu at %s:%d\n"
            "  freed at %s:%d\n"
            "  allocated at %s:%d\n",
            len, file ? file : "<unknown>", line,
            rec->free_file ? rec->free_file : "<unknown>", rec->free_line,
            rec->alloc_file, rec->alloc_line);
        return;
    }
    if (oob) {
        g_zc_mc.err_overflow++;
        fprintf(stderr,
            "==ZC-MEMCHECK== [HEAP_OVERFLOW] out-of-bounds write of size %zu at %s:%d\n"
            "  block of %zu B allocated at %s:%d\n",
            len, file ? file : "<unknown>", line,
            rec->size, rec->alloc_file, rec->alloc_line);
        return;
    }
    size_t off = (size_t)((uint8_t *)ptr - rec->user_ptr);
    memset(rec->vbits + off, 0xFF, len);
}

static void zc_mc_report_summary(void) {
    size_t leaked_blocks = 0;
    size_t leaked_bytes = 0;
    for (size_t i = 0; i < g_zc_mc.count; ++i) {
        ZcMcRecord *rec = &g_zc_mc.records[i];
        if (rec->state == ZC_MC_STATE_ALIVE) {
            if (!zc_mc_check_redzone_intact(rec)) {
                g_zc_mc.err_redzone++;
                if (!g_zc_mc.json_mode) {
                    fprintf(stderr,
                        "==ZC-MEMCHECK== [HEAP_OVERFLOW] redzone corrupted in live block (%zu B) allocated at %s:%d\n",
                        rec->size, rec->alloc_file, rec->alloc_line);
                }
            }
            leaked_blocks++;
            leaked_bytes += rec->size;
            if (!g_zc_mc.json_mode) {
                fprintf(stderr,
                    "==ZC-MEMCHECK== [LEAK] %zu byte(s) definitely lost — allocated at %s:%d\n",
                    rec->size, rec->alloc_file, rec->alloc_line);
            }
        }
        /* Free underlying quarantine buffers cleanly */
        if (rec->vbits) { (free)(rec->vbits); rec->vbits = NULL; }
        if (rec->raw_ptr) { (free)(rec->raw_ptr); rec->raw_ptr = NULL; }
    }
    size_t total_errors =
        g_zc_mc.err_overflow + g_zc_mc.err_uaf + g_zc_mc.err_double_free +
        g_zc_mc.err_invalid_free + g_zc_mc.err_uninit + g_zc_mc.err_redzone;

    if (g_zc_mc.json_mode) {
        fprintf(stderr,
            "{\"memcheck\":{\"errors\":%zu,\"overflow\":%zu,\"uaf\":%zu,\"double_free\":%zu,"
            "\"invalid_free\":%zu,\"uninit_read\":%zu,\"redzone\":%zu,"
            "\"leaked_blocks\":%zu,\"leaked_bytes\":%zu,\"total_allocs\":%zu,\"total_frees\":%zu}}\n",
            total_errors, g_zc_mc.err_overflow, g_zc_mc.err_uaf, g_zc_mc.err_double_free,
            g_zc_mc.err_invalid_free, g_zc_mc.err_uninit, g_zc_mc.err_redzone,
            leaked_blocks, leaked_bytes, g_zc_mc.total_allocs, g_zc_mc.total_frees);
    } else {
        fprintf(stderr,
            "==ZC-MEMCHECK== HEAP SUMMARY: %zu allocs, %zu frees, %zu bytes allocated\n"
            "==ZC-MEMCHECK== LEAK SUMMARY: definitely lost: %zu bytes in %zu block(s)\n"
            "==ZC-MEMCHECK== ERROR SUMMARY: %zu error(s) "
            "(overflow=%zu, redzone=%zu, uaf=%zu, double_free=%zu, invalid_free=%zu, uninit_read=%zu)\n",
            g_zc_mc.total_allocs, g_zc_mc.total_frees, g_zc_mc.total_bytes_alloc,
            leaked_bytes, leaked_blocks, total_errors,
            g_zc_mc.err_overflow, g_zc_mc.err_redzone, g_zc_mc.err_uaf,
            g_zc_mc.err_double_free, g_zc_mc.err_invalid_free, g_zc_mc.err_uninit);
    }
    if (g_zc_mc.exit_on_error && (total_errors > 0 || leaked_blocks > 0)) {
        _Exit(66);
    }
}

#if defined(ZC_MEMCHECK) && ZC_MEMCHECK
#define malloc(sz)        zc_mc_malloc((sz), __FILE__, __LINE__)
#define calloc(nm, sz)    zc_mc_calloc((nm), (sz), __FILE__, __LINE__)
#define realloc(p, sz)    zc_mc_realloc((p), (sz), __FILE__, __LINE__)
#define free(p)           zc_mc_free((p), __FILE__, __LINE__)
#endif

#ifdef __cplusplus
}
#endif

#endif /* ZC_MEMCHECK_H */
