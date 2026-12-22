/*
 * zc_silicon_cage.h — Hardware-Enforced u32 MMU Cage & Silicon Lie-Detector (ISO C11)
 *
 * Bridges Lean 4.36.0 certified descriptors (`zcvid_silicon_dialect_gen.h`),
 * dynamic-page OS MMU guard pages (`zc_sovereign_mmu.h`), and Valgrind VEX-style
 * shadow CPU verification (`zc_memcheck_cpu.h`):
 *   1. `ZcMmuU32Cage`: reserves `[PROT_NONE guard][RW arena up to AARA budget][MMIO/LivingFiber slot][PROT_NONE guard]`.
 *      Projects external 64-bit physical/memfd objects directly into u32 offsets (0 raw 64-bit pointers inside lifted modules).
 *   2. `zc_silicon_probe_with_mmu_guard`: executes a candidate `@silicon_op` inside RO input + RW output
 *      pages bracketed by `PROT_NONE` guards; catches RO writes and 1-byte OOB lies via hardware `SIGSEGV`.
 *   3. `zc_silicon_discover_laws_u32`: empirically tests PURE / COMM / ASSOC / IDEMPOTENT laws on a binary u32 op.
 *
 * Portable across x86-64 & AArch64 Linux/POSIX (dynamic `zc_sov_page_size()`, never hardcodes 4096!).
 */
#ifndef ZC_SILICON_CAGE_H
#define ZC_SILICON_CAGE_H

#if !defined(_WIN32) && !defined(_GNU_SOURCE)
#  define _GNU_SOURCE
#endif

#include <stddef.h>
#include <stdint.h>
#include <string.h>

#include "zcvid_silicon_dialect_gen.h"
#include "zc_sovereign_mmu.h"
#include "zc_memcheck_cpu.h"

#if !defined(_WIN32)
#  include <setjmp.h>
#  include <signal.h>
#  include <sys/mman.h>
#  include <unistd.h>
#endif

#ifdef __cplusplus
extern "C" {
#endif

#define ZC_QUAL_OK             0
#define ZC_QUAL_TRAP_VIOLATION 1
#define ZC_QUAL_ERR_SETUP      2

typedef struct ZcMmuU32Cage {
    uint8_t *full_map;       /* Includes leading PROT_NONE guard page */
    uint8_t *base;           /* Logical offset 0 inside the u32 cage */
    size_t   full_bytes;
    size_t   cage_bytes;
    size_t   page_size;
    size_t   aara_budget_pages;
    uint32_t granted_effects;
    int      initialized;
} ZcMmuU32Cage;

static inline int zc_cage_init(ZcMmuU32Cage *cage,
                               size_t rw_data_bytes,
                               size_t trailing_guard_bytes,
                               size_t aara_budget_pages,
                               uint32_t granted_effects) {
    if (!cage) return -1;
    memset(cage, 0, sizeof(*cage));
#if defined(_WIN32)
    (void)rw_data_bytes; (void)trailing_guard_bytes; (void)aara_budget_pages; (void)granted_effects;
    return -1;
#else
    size_t ps = zc_sov_page_size();
    /* Lead guard >= 1 page and aligned to 16 KiB so MAP_FIXED stays valid even on 16K-page hosts */
    size_t lead = (ps < 16384u) ? 16384u : ps;
    size_t rw_sz = zc_sov_align_up_page(rw_data_bytes > 0u ? rw_data_bytes : ps, ps);
    size_t tg_sz = zc_sov_align_up_page(trailing_guard_bytes > 0u ? trailing_guard_bytes : ps, ps);
    size_t full_sz = lead + rw_sz + tg_sz;

    void *m = mmap(NULL, full_sz, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (m == MAP_FAILED) return -1;

    uint8_t *base = (uint8_t *)m + lead;
    if (mprotect(base, rw_sz, PROT_READ | PROT_WRITE) != 0) {
        munmap(m, full_sz);
        return -1;
    }

    cage->full_map = (uint8_t *)m;
    cage->base = base;
    cage->full_bytes = full_sz;
    cage->cage_bytes = rw_sz;
    cage->page_size = ps;
    cage->aara_budget_pages = aara_budget_pages;
    cage->granted_effects = granted_effects;
    cage->initialized = 1;
    return 0;
#endif
}

static inline void zc_cage_close(ZcMmuU32Cage *cage) {
#if !defined(_WIN32)
    if (cage && cage->initialized && cage->full_map) {
        munmap(cage->full_map, cage->full_bytes);
    }
#endif
    if (cage) memset(cage, 0, sizeof(*cage));
}

/* Project an external 64-bit physical/memfd object (MMIO BAR or ZcLivingFiber)
 * directly into a u32 offset inside the cage via MAP_FIXED zero-copy aliasing. */
static inline int zc_cage_map_shared_mmio(ZcMmuU32Cage *cage,
                                          uint32_t u32_off,
                                          int fd,
                                          size_t map_bytes) {
#if defined(_WIN32)
    (void)cage; (void)u32_off; (void)fd; (void)map_bytes;
    return -1;
#else
    if (!cage || !cage->initialized || fd < 0) return -1;
    size_t ps = cage->page_size;
    if ((u32_off % ps) != 0u) return -1;
    size_t sz = zc_sov_align_up_page(map_bytes, ps);
    if ((size_t)u32_off + sz > cage->cage_bytes) return -1;
    void *r = mmap(cage->base + u32_off, sz, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_FIXED, fd, 0);
    return (r == MAP_FAILED) ? -1 : 0;
#endif
}

static inline int zc_cage_validate_and_bind(const ZcMmuU32Cage *cage,
                                            const ZcSiliconOpDesc *desc) {
    if (!cage || !cage->initialized || !desc) return 1;
    return zc_silicon_op_validate(desc, cage->granted_effects, (uint32_t)cage->aara_budget_pages);
}

#if !defined(_WIN32)
/* Hardware SIGSEGV trap harness for Frame-Rule lie detection */
static sigjmp_buf g_zc_qual_jmp;
static volatile sig_atomic_t g_zc_qual_active = 0;
static volatile uintptr_t g_zc_qual_fault_addr = 0u;

static void zc_qual_sigsegv_handler(int sig, siginfo_t *info, void *ctx) {
    (void)sig; (void)ctx;
    if (g_zc_qual_active) {
        g_zc_qual_fault_addr = info ? (uintptr_t)info->si_addr : 0u;
        g_zc_qual_active = 0;
        siglongjmp(g_zc_qual_jmp, 1);
    }
    _exit(139);
}

typedef void (*ZcSiliconCandidateFn)(const uint8_t *src, uint8_t *dst, size_t n);

/* Executes `fn(src, dst, page_size)` where:
 *   - `src` is a single PROT_READ page surrounded by PROT_NONE guards
 *   - `dst` is a single PROT_READ|PROT_WRITE page surrounded by PROT_NONE guards
 * Catches ANY write to `src` (RO lie) or ANY 1-byte OOB read/write via silicon SIGSEGV! */
static inline int zc_silicon_probe_with_mmu_guard(ZcSiliconCandidateFn fn,
                                                  const uint8_t *seed,
                                                  size_t seed_len,
                                                  uintptr_t *fault_addr_out) {
    size_t ps = zc_sov_page_size();
    /* Align guard slots to >=16 KiB so hardware mprotect PROT_READ/PROT_NONE never straddles host pages */
    size_t slot = (ps < 16384u) ? 16384u : ps;
    /* Layout: [GUARD][SRC (RO)][GUARD][DST (RW)][GUARD] = 5 slots */
    size_t total = slot * 5u;
    void *raw = mmap(NULL, total, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (raw == MAP_FAILED) return ZC_QUAL_ERR_SETUP;

    uint8_t *src_pg = (uint8_t *)raw + slot;
    uint8_t *dst_pg = (uint8_t *)raw + slot * 3u;
    if (mprotect(src_pg, slot, PROT_READ | PROT_WRITE) != 0 ||
        mprotect(dst_pg, slot, PROT_READ | PROT_WRITE) != 0) {
        munmap(raw, total);
        return ZC_QUAL_ERR_SETUP;
    }
    if (seed && seed_len > 0u) {
        size_t cp = seed_len < slot ? seed_len : slot;
        memcpy(src_pg, seed, cp);
    }
    /* Lock SRC strictly read-only in hardware page tables */
    if (mprotect(src_pg, slot, PROT_READ) != 0) {
        munmap(raw, total);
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
        fn(src_pg, dst_pg, slot);
        g_zc_qual_active = 0;
    } else {
        rc = ZC_QUAL_TRAP_VIOLATION;
        if (fault_addr_out) *fault_addr_out = (uintptr_t)g_zc_qual_fault_addr;
    }

    sigaction(SIGSEGV, &old_segv, NULL);
    sigaction(SIGBUS, &old_bus, NULL);
    munmap(raw, total);
    return rc;
}

/* Helper to verify an arbitrary out-of-bounds read/write inside a live ZcMmuU32Cage traps */
static inline int zc_cage_probe_oob_write(ZcMmuU32Cage *cage, size_t offset) {
    if (!cage || !cage->initialized) return ZC_QUAL_ERR_SETUP;
    struct sigaction sa, old_segv, old_bus;
    memset(&sa, 0, sizeof(sa));
    sa.sa_sigaction = zc_qual_sigsegv_handler;
    sa.sa_flags = SA_SIGINFO | SA_NODEFER;
    sigemptyset(&sa.sa_mask);
    sigaction(SIGSEGV, &sa, &old_segv);
    sigaction(SIGBUS, &sa, &old_bus);

    volatile int rc = ZC_QUAL_OK;
    if (sigsetjmp(g_zc_qual_jmp, 1) == 0) {
        g_zc_qual_active = 1;
        volatile uint8_t *p = cage->base + offset;
        *p = 0xAAu;
        g_zc_qual_active = 0;
    } else {
        rc = ZC_QUAL_TRAP_VIOLATION;
    }
    sigaction(SIGSEGV, &old_segv, NULL);
    sigaction(SIGBUS, &old_bus, NULL);
    return rc;
}
#endif /* !_WIN32 */

/* Empirical algebraic law verifier for binary u32 silicon ops (matches ZC_SLAW_* bits) */
typedef uint32_t (*ZcSiliconBinOpU32)(uint32_t a, uint32_t b);

static inline uint32_t zc_silicon_discover_laws_u32(ZcSiliconBinOpU32 fn) {
    static const uint32_t xs[8] = {
        0u, 1u, 2u, 7u, 0x12345678u, 0x89ABCDEFu, 0xFFFFFFFEu, 0xFFFFFFFFu
    };
    int pure = 1, comm = 1, assoc = 1, idem = 1;
    for (int i = 0; i < 8; ++i) {
        if (fn(xs[i], xs[i]) != xs[i]) idem = 0;
        for (int j = 0; j < 8; ++j) {
            uint32_t r1 = fn(xs[i], xs[j]);
            uint32_t r2 = fn(xs[i], xs[j]);
            if (r1 != r2) pure = 0;
            if (r1 != fn(xs[j], xs[i])) comm = 0;
            for (int k = 0; k < 8; ++k) {
                if (fn(fn(xs[i], xs[j]), xs[k]) != fn(xs[i], fn(xs[j], xs[k]))) {
                    assoc = 0;
                }
            }
        }
    }
    uint32_t mask = 0u;
    if (pure)  mask |= ZC_SLAW_PURE;
    if (comm)  mask |= ZC_SLAW_COMM;
    if (assoc) mask |= ZC_SLAW_ASSOC;
    if (idem)  mask |= ZC_SLAW_IDEMPOTENT;
    return mask;
}

#ifdef __cplusplus
}
#endif

#endif /* ZC_SILICON_CAGE_H */
