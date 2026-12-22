/* zc_sovereign_mmu.h — Pillar 1 of the 0.01% Sovereign Stack (ISO C11)
 *
 * Commands the MMU & TLB directly instead of fighting them with software checks:
 *   1. `ZcMmuGuardRegion` : Reserves virtual space with PROT_NONE (0 bytes RAM).
 *      Hot-path reads/writes contain ZERO bounds/tag/materialization branches;
 *      the silicon Data Abort (SIGSEGV / SA_SIGINFO on POSIX) lazily promotes
 *      each OS page (dynamic `sysconf(_SC_PAGESIZE)` — 16 KiB on Apple Silicon /
 *      Asahi, 4 KiB on x86-64) strictly up to `max_budget_pages` (AARA RAM cap).
 *   2. `ZcDualCodeArena`  : Simultaneous RW + RX dual-mapping of one physical
 *      `memfd` backing object (ZERO W+X window, ZERO `mprotect` syscall on emit!).
 *      Emitting verified native machine code is literally: memcpy into RW view
 *      + `__builtin___clear_cache` on RX view (ARM64 DC CVAU/IC IVAU/ISB).
 */
#ifndef ZC_SOVEREIGN_MMU_H
#define ZC_SOVEREIGN_MMU_H

#if !defined(_WIN32) && !defined(_GNU_SOURCE)
#  define _GNU_SOURCE
#endif

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if defined(_WIN32)
#  ifndef WIN32_LEAN_AND_MEAN
#    define WIN32_LEAN_AND_MEAN
#  endif
#  include <windows.h>
#else
#  include <fcntl.h>
#  include <signal.h>
#  include <sys/mman.h>
#  include <unistd.h>
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* --------------------------------------------------------------------------
 * Dynamic OS Page Size (NEVER hardcode 4096!)
 * -------------------------------------------------------------------------- */
static inline size_t zc_sov_page_size(void) {
#if defined(_WIN32)
    SYSTEM_INFO si;
    GetSystemInfo(&si);
    return si.dwPageSize > 0 ? (size_t)si.dwPageSize : (size_t)4096;
#else
    long ps = sysconf(_SC_PAGESIZE);
    return (ps > 0) ? (size_t)ps : (size_t)4096;
#endif
}

static inline size_t zc_sov_align_up_page(size_t n, size_t ps) {
    if (ps == 0u) return n;
    size_t r = n % ps;
    return r == 0u ? n : (n + (ps - r));
}

/* --------------------------------------------------------------------------
 * 1. MMU Zero-Instruction Guard Region (PROT_NONE -> trap-promoted RW)
 * -------------------------------------------------------------------------- */
#define ZC_MMU_GUARD_MAX_REGIONS 16

typedef struct ZcMmuGuardRegion {
    uint8_t *base;
    size_t   reserved_bytes;
    size_t   page_size;
    size_t   max_budget_pages;
    volatile size_t committed_pages;
    volatile uint64_t fault_count;
    int      slot_idx;
    bool     active;
} ZcMmuGuardRegion;

#if !defined(_WIN32)
typedef struct ZcMmuGuardSlot {
    uintptr_t base_addr;
    size_t    reserved_bytes;
    size_t    page_size;
    size_t    max_budget_pages;
    ZcMmuGuardRegion *owner;
    volatile sig_atomic_t active;
} ZcMmuGuardSlot;

static ZcMmuGuardSlot g_zc_guard_slots[ZC_MMU_GUARD_MAX_REGIONS];
static struct sigaction g_zc_guard_prev_sa;
static int g_zc_guard_handler_installed = 0;

static void zc_mmu_guard_sigsegv(int sig, siginfo_t *si, void *ucontext) {
    (void)ucontext;
    if (sig == SIGSEGV && si && si->si_addr) {
        uintptr_t addr = (uintptr_t)si->si_addr;
        for (int i = 0; i < ZC_MMU_GUARD_MAX_REGIONS; ++i) {
            ZcMmuGuardSlot *sl = &g_zc_guard_slots[i];
            if (!sl->active || !sl->owner) continue;
            if (addr >= sl->base_addr && addr < sl->base_addr + sl->reserved_bytes) {
                ZcMmuGuardRegion *r = sl->owner;
                if (r->committed_pages < sl->max_budget_pages) {
                    uintptr_t page_start = addr - (addr % sl->page_size);
                    if (mprotect((void *)page_start, sl->page_size, PROT_READ | PROT_WRITE) == 0) {
                        r->committed_pages += 1u;
                        r->fault_count += 1u;
                        return; /* Resume faulting instruction cleanly! */
                    }
                }
                break; /* Budget exceeded or mprotect failed -> crash loudly */
            }
        }
    }
    /* Chain to previous handler or default */
    if (g_zc_guard_prev_sa.sa_flags & SA_SIGINFO) {
        if (g_zc_guard_prev_sa.sa_sigaction) {
            g_zc_guard_prev_sa.sa_sigaction(sig, si, ucontext);
            return;
        }
    } else if (g_zc_guard_prev_sa.sa_handler != SIG_DFL &&
               g_zc_guard_prev_sa.sa_handler != SIG_IGN &&
               g_zc_guard_prev_sa.sa_handler != NULL) {
        g_zc_guard_prev_sa.sa_handler(sig);
        return;
    }
    struct sigaction dfl;
    memset(&dfl, 0, sizeof(dfl));
    dfl.sa_handler = SIG_DFL;
    sigaction(SIGSEGV, &dfl, NULL);
    raise(SIGSEGV);
}
#endif /* !_WIN32 */

static inline bool zc_mmu_guard_install_handler(void) {
#if defined(_WIN32)
    return true;
#else
    if (g_zc_guard_handler_installed) return true;
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_sigaction = zc_mmu_guard_sigsegv;
    sa.sa_flags = SA_SIGINFO;
    sigemptyset(&sa.sa_mask);
    if (sigaction(SIGSEGV, &sa, &g_zc_guard_prev_sa) != 0) return false;
    g_zc_guard_handler_installed = 1;
    return true;
#endif
}

static inline void zc_mmu_guard_uninstall_handler(void) {
#if !defined(_WIN32)
    if (!g_zc_guard_handler_installed) return;
    sigaction(SIGSEGV, &g_zc_guard_prev_sa, NULL);
    g_zc_guard_handler_installed = 0;
#endif
}

static inline bool zc_mmu_guard_init(ZcMmuGuardRegion *r, size_t min_bytes, size_t max_budget_pages) {
    memset(r, 0, sizeof(*r));
    r->slot_idx = -1;
    size_t ps = zc_sov_page_size();
    size_t res_bytes = zc_sov_align_up_page(min_bytes > 0u ? min_bytes : ps, ps);
    if (max_budget_pages == 0u) max_budget_pages = res_bytes / ps;
#if defined(_WIN32)
    void *p = VirtualAlloc(NULL, res_bytes, MEM_RESERVE | MEM_COMMIT, PAGE_READWRITE);
    if (!p) return false;
    r->base = (uint8_t *)p;
    r->reserved_bytes = res_bytes;
    r->page_size = ps;
    r->max_budget_pages = max_budget_pages;
    r->active = true;
    return true;
#else
    if (!zc_mmu_guard_install_handler()) return false;
    int slot = -1;
    for (int i = 0; i < ZC_MMU_GUARD_MAX_REGIONS; ++i) {
        if (!g_zc_guard_slots[i].active) {
            slot = i;
            break;
        }
    }
    if (slot < 0) return false;
    void *p = mmap(NULL, res_bytes, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) return false;
    r->base = (uint8_t *)p;
    r->reserved_bytes = res_bytes;
    r->page_size = ps;
    r->max_budget_pages = max_budget_pages;
    r->slot_idx = slot;
    r->active = true;
    g_zc_guard_slots[slot].base_addr = (uintptr_t)p;
    g_zc_guard_slots[slot].reserved_bytes = res_bytes;
    g_zc_guard_slots[slot].page_size = ps;
    g_zc_guard_slots[slot].max_budget_pages = max_budget_pages;
    g_zc_guard_slots[slot].owner = r;
    g_zc_guard_slots[slot].active = 1;
    return true;
#endif
}

static inline void zc_mmu_guard_free(ZcMmuGuardRegion *r) {
    if (!r || !r->active) return;
#if defined(_WIN32)
    VirtualFree(r->base, 0, MEM_RELEASE);
#else
    if (r->slot_idx >= 0 && r->slot_idx < ZC_MMU_GUARD_MAX_REGIONS) {
        g_zc_guard_slots[r->slot_idx].active = 0;
        g_zc_guard_slots[r->slot_idx].owner = NULL;
    }
    munmap(r->base, r->reserved_bytes);
#endif
    memset(r, 0, sizeof(*r));
    r->slot_idx = -1;
}

/* --------------------------------------------------------------------------
 * 2. Dual-Mapped RW + RX Code Arena (0 W+X window, 0 mprotect on emit!)
 * -------------------------------------------------------------------------- */
typedef struct ZcDualCodeArena {
    int      fd;
    uint8_t *rw_base;
    uint8_t *rx_base;
    size_t   size;
    size_t   page_size;
    size_t   cursor;
    uint64_t emit_count;
    bool     active;
} ZcDualCodeArena;

static inline bool zc_dual_arena_init(ZcDualCodeArena *a, size_t min_bytes) {
    memset(a, 0, sizeof(*a));
    a->fd = -1;
    size_t ps = zc_sov_page_size();
    size_t sz = zc_sov_align_up_page(min_bytes > 0u ? min_bytes : ps, ps);
#if defined(_WIN32)
    (void)sz; (void)ps;
    return false;
#elif defined(__linux__)
    int fd = memfd_create("zc_sovereign_rx", MFD_CLOEXEC);
    if (fd < 0) return false;
    if (ftruncate(fd, (off_t)sz) != 0) {
        close(fd);
        return false;
    }
    void *rw = mmap(NULL, sz, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
    if (rw == MAP_FAILED) {
        close(fd);
        return false;
    }
    void *rx = mmap(NULL, sz, PROT_READ | PROT_EXEC, MAP_SHARED, fd, 0);
    if (rx == MAP_FAILED) {
        munmap(rw, sz);
        close(fd);
        return false;
    }
    a->fd = fd;
    a->rw_base = (uint8_t *)rw;
    a->rx_base = (uint8_t *)rx;
    a->size = sz;
    a->page_size = ps;
    a->cursor = 0u;
    a->emit_count = 0u;
    a->active = true;
    return true;
#else
    (void)sz; (void)ps;
    return false;
#endif
}

static inline void zc_dual_arena_free(ZcDualCodeArena *a) {
    if (!a || !a->active) return;
#if !defined(_WIN32)
    if (a->rx_base) munmap(a->rx_base, a->size);
    if (a->rw_base) munmap(a->rw_base, a->size);
    if (a->fd >= 0) close(a->fd);
#endif
    memset(a, 0, sizeof(*a));
    a->fd = -1;
}

static inline void zc_dual_emit_flush(ZcDualCodeArena *a, size_t off, size_t len) {
#if (defined(__GNUC__) || defined(__clang__)) && !defined(_WIN32)
    char *begin = (char *)(a->rx_base + off);
    __builtin___clear_cache(begin, begin + len);
#else
    (void)a; (void)off; (void)len;
#endif
}

/* Native machine-code emitters (AArch64 primary + x86-64 fallback) */
static inline void zc_dual_wr_u32(uint8_t *dst, uint32_t insn) {
    dst[0] = (uint8_t)(insn & 0xFFu);
    dst[1] = (uint8_t)((insn >> 8u) & 0xFFu);
    dst[2] = (uint8_t)((insn >> 16u) & 0xFFu);
    dst[3] = (uint8_t)((insn >> 24u) & 0xFFu);
}

#if defined(__aarch64__)
static inline size_t zc_arm64_emit_u32(uint8_t *buf, size_t pos, size_t cap, uint32_t insn) {
    if (pos + 4u > cap) return (size_t)-1;
    zc_dual_wr_u32(buf + pos, insn);
    return pos + 4u;
}
static inline uint32_t zc_arm64_movz(uint32_t rd, uint16_t imm16, uint32_t hw) {
    return 0xD2800000u | ((hw & 3u) << 21u) | ((uint32_t)imm16 << 5u) | (rd & 31u);
}
static inline uint32_t zc_arm64_movk(uint32_t rd, uint16_t imm16, uint32_t hw) {
    return 0xF2800000u | ((hw & 3u) << 21u) | ((uint32_t)imm16 << 5u) | (rd & 31u);
}
static inline uint32_t zc_arm64_add(uint32_t rd, uint32_t rn, uint32_t rm) {
    return 0x8B000000u | ((rm & 31u) << 16u) | ((rn & 31u) << 5u) | (rd & 31u);
}
static inline uint32_t zc_arm64_sub(uint32_t rd, uint32_t rn, uint32_t rm) {
    return 0xCB000000u | ((rm & 31u) << 16u) | ((rn & 31u) << 5u) | (rd & 31u);
}
static inline uint32_t zc_arm64_mul(uint32_t rd, uint32_t rn, uint32_t rm) {
    return 0x9B007C00u | ((rm & 31u) << 16u) | ((rn & 31u) << 5u) | (rd & 31u);
}
static inline uint32_t zc_arm64_mov_reg(uint32_t rd, uint32_t rm) {
    return 0xAA0003E0u | ((rm & 31u) << 16u) | (rd & 31u);
}
static inline uint32_t zc_arm64_ret(void) {
    return 0xD65F03C0u;
}
#endif

#ifdef __cplusplus
}
#endif

#endif /* ZC_SOVEREIGN_MMU_H */
