/* zc_living_fiber.h — Pillars 3 & 4 of the 0.01% Sovereign Stack (ISO C11)
 *
 * Abolishes the 10-layer Tower of Babel (Disk -> Page Cache -> Parse -> Dyn Obj
 * -> Socket -> SQL -> JSON -> DOM -> GPU). ONE persistent `mmap(MAP_SHARED)` file
 * aligned to the dynamic OS page size (`sysconf(_SC_PAGESIZE)` — 16 KiB on ARM64
 * Apple Silicon/Asahi, 4 KiB on x86-64) simultaneously serves as:
 *   - Persisted disk file (0 ns parse on reopen, 0 serialization!)
 *   - Pointerless RAM fiber (`i64` & `f64` contiguous tag-free strata)
 *   - Live DBSP incremental state (`dbsp_sum_i64`, `dbsp_generation` updated O(1))
 *   - Direct compute & Anomaly Rune UI backing buffer
 */
#ifndef ZC_LIVING_FIBER_H
#define ZC_LIVING_FIBER_H

#if !defined(_WIN32) && !defined(_GNU_SOURCE)
#  define _GNU_SOURCE
#endif

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#include "zc_sovereign_mmu.h"

#if defined(_WIN32)
#  ifndef WIN32_LEAN_AND_MEAN
#    define WIN32_LEAN_AND_MEAN
#  endif
#  include <windows.h>
#else
#  include <fcntl.h>
#  include <sys/mman.h>
#  include <sys/stat.h>
#  include <unistd.h>
#endif

#ifdef __cplusplus
extern "C" {
#endif

#define ZC_LIVING_MAGIC   UINT32_C(0x464C435A) /* "ZCLF" little-endian */
#define ZC_LIVING_VERSION UINT32_C(1)

typedef struct ZcLivingHeader {
    uint32_t magic;
    uint32_t version;
    uint64_t page_size;
    uint64_t off_i64;         /* relative byte offset to contiguous i64 stratum */
    uint64_t cap_i64;
    uint64_t len_i64;
    uint64_t off_f64;         /* relative byte offset to contiguous f64 stratum */
    uint64_t cap_f64;
    uint64_t len_f64;
    uint64_t dbsp_generation;
    int64_t  dbsp_sum_i64;    /* O(1) incremental DBSP fiber sum */
    int64_t  last_capsule_out;
    uint64_t mmu_guard_faults;
    uint64_t dualmap_emits;
    uint32_t capsule_validator_ok;
    uint32_t region_id;
} ZcLivingHeader;

typedef struct ZcLivingFiber {
    uint8_t *base;
    size_t   mapped_bytes;
    int      fd;
    uint32_t region_id;
    bool     pinned_region_id;
#if defined(_WIN32)
    HANDLE   h_file;
    HANDLE   h_map;
#endif
    bool     active;
} ZcLivingFiber;

static inline void zc_living_read_hdr(const ZcLivingFiber *lf, ZcLivingHeader *out) {
    memcpy(out, lf->base, sizeof(*out));
}

static inline void zc_living_write_hdr(ZcLivingFiber *lf, const ZcLivingHeader *h) {
    memcpy(lf->base, h, sizeof(*h));
}

static inline bool zc_living_open_internal(
    ZcLivingFiber *lf,
    const char *path,
    uint64_t cap_i64,
    uint64_t cap_f64,
    bool pin_region,
    uint32_t requested_region_id
) {
    memset(lf, 0, sizeof(*lf));
    lf->fd = -1;
    size_t ps = zc_sov_page_size();
    size_t hdr_aligned = zc_sov_align_up_page(sizeof(ZcLivingHeader), ps);
    size_t i64_bytes = zc_sov_align_up_page((size_t)cap_i64 * sizeof(int64_t), ps);
    size_t f64_bytes = zc_sov_align_up_page((size_t)cap_f64 * sizeof(double), ps);
    size_t total_bytes = hdr_aligned + i64_bytes + f64_bytes;

#if defined(_WIN32)
    (void)pin_region;
    (void)requested_region_id;
    HANDLE hf = CreateFileA(path, GENERIC_READ | GENERIC_WRITE,
                            FILE_SHARE_READ | FILE_SHARE_WRITE,
                            NULL, OPEN_ALWAYS, FILE_ATTRIBUTE_NORMAL, NULL);
    if (hf == INVALID_HANDLE_VALUE) return false;
    LARGE_INTEGER fsz;
    fsz.QuadPart = (LONGLONG)total_bytes;
    if (!SetFilePointerEx(hf, fsz, NULL, FILE_BEGIN) || !SetEndOfFile(hf)) {
        CloseHandle(hf);
        return false;
    }
    HANDLE hm = CreateFileMappingA(hf, NULL, PAGE_READWRITE, 0, (DWORD)total_bytes, NULL);
    if (!hm) {
        CloseHandle(hf);
        return false;
    }
    void *p = MapViewOfFile(hm, FILE_MAP_ALL_ACCESS, 0, 0, total_bytes);
    if (!p) {
        CloseHandle(hm);
        CloseHandle(hf);
        return false;
    }
    lf->h_file = hf;
    lf->h_map = hm;
    lf->base = (uint8_t *)p;
    lf->mapped_bytes = total_bytes;
    lf->region_id = zc_ptr_region_id(p);
    lf->pinned_region_id = false;
    lf->active = true;
#else
    int fd = open(path, O_RDWR | O_CREAT, 0644);
    if (fd < 0) return false;
    struct stat st;
    if (fstat(fd, &st) != 0) {
        close(fd);
        return false;
    }
    if ((size_t)st.st_size < total_bytes) {
        if (ftruncate(fd, (off_t)total_bytes) != 0) {
            close(fd);
            return false;
        }
    } else if ((size_t)st.st_size > total_bytes) {
        total_bytes = (size_t)st.st_size;
    }
    void *p = NULL;
    uint32_t actual_rid = 0u;
    bool pinned = false;
    if (pin_region) {
        p = zc_sov_mmap_in_region(
            fd, total_bytes, PROT_READ | PROT_WRITE, MAP_SHARED,
            requested_region_id, &actual_rid, &pinned
        );
        if (!p) {
            close(fd);
            return false;
        }
    } else {
        p = mmap(NULL, total_bytes, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
        if (p == MAP_FAILED) {
            close(fd);
            return false;
        }
        actual_rid = zc_ptr_region_id(p);
    }
    lf->fd = fd;
    lf->base = (uint8_t *)p;
    lf->mapped_bytes = total_bytes;
    lf->region_id = actual_rid;
    lf->pinned_region_id = pinned;
    lf->active = true;
#endif

    ZcLivingHeader h;
    zc_living_read_hdr(lf, &h);
    if (h.magic != ZC_LIVING_MAGIC || h.version != ZC_LIVING_VERSION) {
        memset(&h, 0, sizeof(h));
        h.magic = ZC_LIVING_MAGIC;
        h.version = ZC_LIVING_VERSION;
        h.page_size = (uint64_t)ps;
        h.off_i64 = (uint64_t)hdr_aligned;
        h.cap_i64 = (uint64_t)(i64_bytes / sizeof(int64_t));
        h.off_f64 = (uint64_t)(hdr_aligned + i64_bytes);
        h.cap_f64 = (uint64_t)(f64_bytes / sizeof(double));
        h.region_id = lf->region_id;
        zc_living_write_hdr(lf, &h);
    }
    return true;
}

static inline bool zc_living_open(
    ZcLivingFiber *lf,
    const char *path,
    uint64_t cap_i64,
    uint64_t cap_f64
) {
    return zc_living_open_internal(lf, path, cap_i64, cap_f64, false, 0u);
}

static inline bool zc_living_open_region(
    ZcLivingFiber *lf,
    const char *path,
    uint64_t cap_i64,
    uint64_t cap_f64,
    uint32_t requested_region_id
) {
    return zc_living_open_internal(lf, path, cap_i64, cap_f64, true, requested_region_id);
}

static inline bool zc_living_disjoint_1cycle(const ZcLivingFiber *a, const ZcLivingFiber *b) {
    if (!a || !b || !a->active || !b->active) return false;
    return zc_alias_disjoint_region_1cycle_checked(
        a->base, a->mapped_bytes, b->base, b->mapped_bytes
    );
}

static inline bool zc_living_i64_view(
    ZcLivingFiber *lf,
    int64_t **ptr_out,
    size_t *len_out
) {
    if (!lf || !lf->active || !ptr_out || !len_out) return false;
    ZcLivingHeader h;
    zc_living_read_hdr(lf, &h);
    if ((size_t)h.off_i64 > lf->mapped_bytes) return false;
    *ptr_out = (int64_t *)(void *)(lf->base + (size_t)h.off_i64);
    *len_out = (size_t)h.cap_i64;
    return true;
}

static inline void zc_living_close(ZcLivingFiber *lf) {
    if (!lf || !lf->active) return;
#if defined(_WIN32)
    FlushViewOfFile(lf->base, 0);
    UnmapViewOfFile(lf->base);
    CloseHandle(lf->h_map);
    CloseHandle(lf->h_file);
#else
    msync(lf->base, lf->mapped_bytes, MS_SYNC);
    munmap(lf->base, lf->mapped_bytes);
    if (lf->fd >= 0) close(lf->fd);
#endif
    memset(lf, 0, sizeof(*lf));
    lf->fd = -1;
}

/* Hot-path O(1) push & DBSP delta update — ZERO JSON, ZERO malloc, ZERO syscalls! */
static inline bool zc_living_push_i64(ZcLivingFiber *lf, int64_t val) {
    if (!lf || !lf->active) return false;
    ZcLivingHeader h;
    zc_living_read_hdr(lf, &h);
    if (h.len_i64 >= h.cap_i64) return false;
    size_t off = (size_t)h.off_i64 + ((size_t)h.len_i64 * sizeof(int64_t));
    memcpy(lf->base + off, &val, sizeof(val));
    h.len_i64 += 1u;
    uint64_t us = 0u, uv = 0u;
    memcpy(&us, &h.dbsp_sum_i64, sizeof(us));
    memcpy(&uv, &val, sizeof(uv));
    us += uv;
    memcpy(&h.dbsp_sum_i64, &us, sizeof(h.dbsp_sum_i64));
    h.dbsp_generation += 1u;
    zc_living_write_hdr(lf, &h);
    return true;
}

static inline bool zc_living_update_i64_delta(ZcLivingFiber *lf, uint64_t idx, int64_t new_val) {
    if (!lf || !lf->active) return false;
    ZcLivingHeader h;
    zc_living_read_hdr(lf, &h);
    if (idx >= h.len_i64) return false;
    size_t off = (size_t)h.off_i64 + ((size_t)idx * sizeof(int64_t));
    int64_t old_val = 0;
    memcpy(&old_val, lf->base + off, sizeof(old_val));
    memcpy(lf->base + off, &new_val, sizeof(new_val));
    uint64_t us = 0u, uo = 0u, un = 0u;
    memcpy(&us, &h.dbsp_sum_i64, sizeof(us));
    memcpy(&uo, &old_val, sizeof(uo));
    memcpy(&un, &new_val, sizeof(un));
    us = us + (un - uo);
    memcpy(&h.dbsp_sum_i64, &us, sizeof(h.dbsp_sum_i64));
    h.dbsp_generation += 1u;
    zc_living_write_hdr(lf, &h);
    return true;
}

static inline bool zc_living_push_f64(ZcLivingFiber *lf, double val) {
    if (!lf || !lf->active) return false;
    ZcLivingHeader h;
    zc_living_read_hdr(lf, &h);
    if (h.len_f64 >= h.cap_f64) return false;
    size_t off = (size_t)h.off_f64 + ((size_t)h.len_f64 * sizeof(double));
    memcpy(lf->base + off, &val, sizeof(val));
    h.len_f64 += 1u;
    h.dbsp_generation += 1u;
    zc_living_write_hdr(lf, &h);
    return true;
}

static inline int64_t zc_living_scan_sum_i64(const ZcLivingFiber *lf) {
    if (!lf || !lf->active) return 0;
    ZcLivingHeader h;
    zc_living_read_hdr(lf, &h);
    uint64_t acc = 0u;
    for (uint64_t i = 0u; i < h.len_i64; ++i) {
        size_t off = (size_t)h.off_i64 + ((size_t)i * sizeof(int64_t));
        int64_t v = 0;
        uint64_t uv = 0u;
        memcpy(&v, lf->base + off, sizeof(v));
        memcpy(&uv, &v, sizeof(uv));
        acc += uv;
    }
    int64_t out = 0;
    memcpy(&out, &acc, sizeof(out));
    return out;
}

#ifdef __cplusplus
}
#endif

#endif /* ZC_LIVING_FIBER_H */
