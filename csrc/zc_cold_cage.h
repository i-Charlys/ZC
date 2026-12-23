/* zc_cold_cage.h — Cold-Driver MMU Cage, IOMMU/DMA Boundary & Hot Promotion (ISO C11)
 *
 * Implements the 0.01% two-speed execution model:
 *   - 99% COLD (untranslated drivers, legacy .so, plugins): 0 lines translated, 0 WASM.
 *     Runs natively inside a hardware MMU guard cage (`[GUARD][RO][GUARD][RW][GUARD]`,
 *     page-aligned >= 16 KiB dynamically via `zc_sov_page_size()`) paired with an
 *     overflow-safe, `RegionID`-checked software IOMMU DMA window table (`ZcIommuTable`).
 *   - 1% HOT (scheduler, slab, data plane, compute loops): promoted via
 *     `zc_cold_promote_hot_capsule` straight into a Lean 4-validated Dual-Map RW->RX
 *     native function (`ZcCapsule v3`).
 *
 * Honesty note: In userland POSIX this isolates CPU accesses via real hardware MMU
 * page faults (`SIGSEGV`) and validates DMA descriptors in `ZcIommuTable`; blocking
 * physical PCIe bus-master DMA in Ring 0 additionally requires hardware IOMMU/SMMU setup.
 */
#ifndef ZC_COLD_CAGE_H
#define ZC_COLD_CAGE_H

#include "zc_silicon_cage.h"
#include "zc_capsule_v3_native.h"

#ifdef __cplusplus
extern "C" {
#endif

#define ZC_IOMMU_MAX_WINDOWS 16u
#define ZC_IOMMU_PERM_READ   1u
#define ZC_IOMMU_PERM_WRITE  2u

typedef struct ZcIommuWindow {
    uint64_t base;
    uint64_t cap;
    uint32_t region_id;
    uint32_t perm_mask;
    bool     active;
} ZcIommuWindow;

typedef struct ZcIommuTable {
    ZcIommuWindow windows[ZC_IOMMU_MAX_WINDOWS];
    uint32_t      count;
} ZcIommuTable;

static inline void zc_iommu_init(ZcIommuTable *tbl) {
    memset(tbl, 0, sizeof(*tbl));
}

/* Registers a DMA window strictly enforcing the Lean 4 `iommu_dma_in_cage_2pow36` precondition:
 * `[ptr, ptr + bytes)` must fit entirely inside one 64-bit `RegionID` slice. */
static inline int zc_iommu_register_window(
    ZcIommuTable *tbl,
    const void *ptr,
    size_t bytes,
    uint32_t perm_mask
) {
    if (!tbl || !ptr || bytes == 0u) return -1;
    if (tbl->count >= ZC_IOMMU_MAX_WINDOWS) return -2;
    if (!zc_range_fits_region_slice(ptr, bytes)) return -3;
    uint32_t idx = tbl->count++;
    ZcIommuWindow *w = &tbl->windows[idx];
    w->base = (uint64_t)(uintptr_t)ptr;
    w->cap = (uint64_t)bytes;
    w->region_id = zc_ptr_region_id(ptr);
    w->perm_mask = perm_mask;
    w->active = true;
    return (int)idx;
}

/* Overflow-safe DMA containment + RegionID + permission validator (returns 0 on allow). */
static inline int zc_iommu_validate_dma(
    const ZcIommuTable *tbl,
    int window_idx,
    uint64_t iova,
    uint64_t len,
    bool is_write
) {
    if (!tbl || window_idx < 0 || (uint32_t)window_idx >= tbl->count) return -1;
    const ZcIommuWindow *w = &tbl->windows[window_idx];
    if (!w->active) return -2;
    uint32_t need = is_write ? ZC_IOMMU_PERM_WRITE : ZC_IOMMU_PERM_READ;
    if ((w->perm_mask & need) == 0u) return -3;
    if (iova < w->base) return -4;
    if (len > w->cap) return -5;
    uint64_t off = iova - w->base;
    if (off > w->cap - len) return -6;
    if ((uint32_t)(iova >> ZC_REGION_SHIFT) != w->region_id) return -7;
    return 0;
}

typedef struct ZcColdPluginCage {
    uint8_t      *full_map;
    uint8_t      *ro_page;
    uint8_t      *rw_page;
    size_t        slot_bytes;
    size_t        total_bytes;
    ZcIommuTable  iommu;
    int           rw_win_idx;
    bool          active;
} ZcColdPluginCage;

static inline int zc_cold_cage_init(ZcColdPluginCage *cage) {
    if (!cage) return -1;
    memset(cage, 0, sizeof(*cage));
    cage->rw_win_idx = -1;
#if defined(_WIN32)
    return -1;
#else
    size_t ps = zc_sov_page_size();
    /* Align guard slots >= 16 KiB so mprotect never straddles host pages on 16K ARM64 or 4K x86-64 */
    size_t slot = (ps < 16384u) ? 16384u : ps;
    size_t total = slot * 5u; /* [GUARD][RO][GUARD][RW][GUARD] */
    void *raw = mmap(NULL, total, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (raw == MAP_FAILED) return -1;
    uint8_t *ro_pg = (uint8_t *)raw + slot;
    uint8_t *rw_pg = (uint8_t *)raw + (slot * 3u);
    if (mprotect(ro_pg, slot, PROT_READ | PROT_WRITE) != 0 ||
        mprotect(rw_pg, slot, PROT_READ | PROT_WRITE) != 0) {
        munmap(raw, total);
        return -1;
    }
    cage->full_map = (uint8_t *)raw;
    cage->ro_page = ro_pg;
    cage->rw_page = rw_pg;
    cage->slot_bytes = slot;
    cage->total_bytes = total;
    zc_iommu_init(&cage->iommu);
    cage->rw_win_idx = zc_iommu_register_window(
        &cage->iommu, rw_pg, slot, ZC_IOMMU_PERM_READ | ZC_IOMMU_PERM_WRITE
    );
    if (cage->rw_win_idx < 0) {
        munmap(raw, total);
        memset(cage, 0, sizeof(*cage));
        cage->rw_win_idx = -1;
        return -2;
    }
    cage->active = true;
    return 0;
#endif
}

static inline void zc_cold_cage_close(ZcColdPluginCage *cage) {
#if !defined(_WIN32)
    if (cage && cage->active && cage->full_map) {
        munmap(cage->full_map, cage->total_bytes);
    }
#endif
    if (cage) {
        memset(cage, 0, sizeof(*cage));
        cage->rw_win_idx = -1;
    }
}

#if !defined(_WIN32)
static inline int zc_cold_run_in_cage(
    ZcColdPluginCage *cage,
    ZcSiliconCandidateFn fn,
    const uint8_t *seed,
    size_t seed_len,
    uintptr_t *fault_addr_out
) {
    if (!cage || !cage->active || !fn) return ZC_QUAL_ERR_SETUP;
    if (mprotect(cage->ro_page, cage->slot_bytes, PROT_READ | PROT_WRITE) != 0) {
        return ZC_QUAL_ERR_SETUP;
    }
    memset(cage->ro_page, 0, cage->slot_bytes);
    memset(cage->rw_page, 0, cage->slot_bytes);
    if (seed && seed_len > 0u) {
        size_t cp = seed_len < cage->slot_bytes ? seed_len : cage->slot_bytes;
        memcpy(cage->ro_page, seed, cp);
    }
    if (mprotect(cage->ro_page, cage->slot_bytes, PROT_READ) != 0) {
        return ZC_QUAL_ERR_SETUP;
    }

    struct sigaction sa, old_segv, old_bus;
    memset(&sa, 0, sizeof(sa));
    sa.sa_sigaction = zc_qual_sigsegv_handler;
    sa.sa_flags = SA_SIGINFO | SA_NODEFER;
    sigemptyset(&sa.sa_mask);
    sigaction(SIGSEGV, &sa, &old_segv);
    sigaction(SIGBUS, &sa, &old_bus);

    volatile int rc = ZC_QUAL_OK;
    g_zc_qual_fault_addr = 0u;
    if (sigsetjmp(g_zc_qual_jmp, 1) == 0) {
        g_zc_qual_active = 1;
        fn(cage->ro_page, cage->rw_page, cage->slot_bytes);
        g_zc_qual_active = 0;
    } else {
        rc = ZC_QUAL_TRAP_VIOLATION;
        if (fault_addr_out) *fault_addr_out = (uintptr_t)g_zc_qual_fault_addr;
    }

    sigaction(SIGSEGV, &old_segv, NULL);
    sigaction(SIGBUS, &old_bus, NULL);
    return rc;
}
#endif

static inline int zc_cold_promote_hot_capsule(
    ZcDualCodeArena *dual_arena,
    const uint8_t *buf,
    size_t len,
    uint32_t granted_caps,
    uint32_t granted_silicon_effects,
    ZcCap3NativeFn *fn_out,
    size_t *code_bytes_out
) {
    return zc_cap3_compile_native(
        buf, len, granted_caps, granted_silicon_effects, dual_arena, fn_out, code_bytes_out
    );
}

#ifdef __cplusplus
}
#endif

#endif /* ZC_COLD_CAGE_H */
