/* zc_sovereign_mmu.h — Pillar 1 of the 0.01% Sovereign Stack (ISO C11)
 *
 * Commands the MMU & TLB directly across Linux (AArch64 / x86-64), macOS, and Windows:
 *   1. `ZcMmuGuardRegion` : Reserves virtual space with PROT_NONE / PAGE_NOACCESS.
 *      POSIX SA_SIGINFO SIGSEGV handler or Win32 Vectored Exception Handler promotes
 *      each OS page (dynamic page size — 16 KiB Apple Silicon/Asahi, 4 KiB x86-64)
 *      strictly up to `max_budget_pages` (AARA RAM cap enforced in silicon).
 *   2. `ZcDualCodeArena`  : Simultaneous RW + RX dual-mapping of one physical backing
 *      object (`memfd_create` on Linux, `shm_open` on macOS/BSD, `CreateFileMappingA`
 *      on Windows). ZERO W+X window, ZERO mprotect syscall on emit!
 *   3. Native machine-code encoders for BOTH AArch64 and x86-64 (System V & Win64 ABI).
 */
#ifndef ZC_SOVEREIGN_MMU_H
#define ZC_SOVEREIGN_MMU_H

#if !defined(_WIN32) && !defined(_GNU_SOURCE)
#  define _GNU_SOURCE
#endif

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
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
 * 1. MMU Zero-Instruction Guard Region (PROT_NONE / PAGE_NOACCESS)
 * -------------------------------------------------------------------------- */
#define ZC_MMU_GUARD_MAX_REGIONS 16

typedef struct ZcMmuGuardRegion {
    uint8_t *base;
    size_t   reserved_bytes;
    size_t   page_size;
    size_t   max_budget_pages;
    volatile size_t   committed_pages;
    volatile uint64_t fault_count;
    int      slot_idx;
    bool     active;
} ZcMmuGuardRegion;

typedef struct ZcMmuGuardSlot {
    uintptr_t base_addr;
    size_t    reserved_bytes;
    size_t    page_size;
    size_t    max_budget_pages;
    ZcMmuGuardRegion *owner;
    volatile int active;
} ZcMmuGuardSlot;

static ZcMmuGuardSlot g_zc_guard_slots[ZC_MMU_GUARD_MAX_REGIONS];

#if defined(_WIN32)
static PVOID g_zc_guard_veh_handle = NULL;

static LONG CALLBACK zc_mmu_guard_veh(PEXCEPTION_POINTERS ep) {
    if (ep && ep->ExceptionRecord &&
        ep->ExceptionRecord->ExceptionCode == EXCEPTION_ACCESS_VIOLATION &&
        ep->ExceptionRecord->NumberParameters >= 2) {
        uintptr_t addr = (uintptr_t)ep->ExceptionRecord->ExceptionInformation[1];
        for (int i = 0; i < ZC_MMU_GUARD_MAX_REGIONS; ++i) {
            ZcMmuGuardSlot *sl = &g_zc_guard_slots[i];
            if (!sl->active || !sl->owner) continue;
            if (addr >= sl->base_addr && addr < sl->base_addr + sl->reserved_bytes) {
                ZcMmuGuardRegion *r = sl->owner;
                if (r->committed_pages < sl->max_budget_pages) {
                    uintptr_t page_start = addr - (addr % sl->page_size);
                    if (VirtualAlloc((LPVOID)page_start, sl->page_size, MEM_COMMIT, PAGE_READWRITE) != NULL) {
                        r->committed_pages += 1u;
                        r->fault_count += 1u;
                        return EXCEPTION_CONTINUE_EXECUTION;
                    }
                }
                break;
            }
        }
    }
    return EXCEPTION_CONTINUE_SEARCH;
}

static inline bool zc_mmu_guard_install_handler(void) {
    if (g_zc_guard_veh_handle != NULL) return true;
    g_zc_guard_veh_handle = AddVectoredExceptionHandler(1u, zc_mmu_guard_veh);
    return g_zc_guard_veh_handle != NULL;
}

static inline void zc_mmu_guard_uninstall_handler(void) {
    if (g_zc_guard_veh_handle != NULL) {
        RemoveVectoredExceptionHandler(g_zc_guard_veh_handle);
        g_zc_guard_veh_handle = NULL;
    }
}
#else /* POSIX */
static struct sigaction g_zc_guard_prev_sa;
static int g_zc_guard_handler_installed = 0;

static void zc_mmu_guard_sigsegv(int sig, siginfo_t *si, void *ucontext) {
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
                        return;
                    }
                }
                break;
            }
        }
    }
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

static inline bool zc_mmu_guard_install_handler(void) {
    if (g_zc_guard_handler_installed) return true;
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_sigaction = zc_mmu_guard_sigsegv;
    sa.sa_flags = SA_SIGINFO;
    sigemptyset(&sa.sa_mask);
    if (sigaction(SIGSEGV, &sa, &g_zc_guard_prev_sa) != 0) return false;
    g_zc_guard_handler_installed = 1;
    return true;
}

static inline void zc_mmu_guard_uninstall_handler(void) {
    if (!g_zc_guard_handler_installed) return;
    sigaction(SIGSEGV, &g_zc_guard_prev_sa, NULL);
    g_zc_guard_handler_installed = 0;
}
#endif

static inline bool zc_mmu_guard_init(ZcMmuGuardRegion *r, size_t min_bytes, size_t max_budget_pages) {
    memset(r, 0, sizeof(*r));
    r->slot_idx = -1;
    size_t ps = zc_sov_page_size();
    size_t res_bytes = zc_sov_align_up_page(min_bytes > 0u ? min_bytes : ps, ps);
    if (max_budget_pages == 0u) max_budget_pages = res_bytes / ps;
    if (!zc_mmu_guard_install_handler()) return false;
    int slot = -1;
    for (int i = 0; i < ZC_MMU_GUARD_MAX_REGIONS; ++i) {
        if (!g_zc_guard_slots[i].active) {
            slot = i;
            break;
        }
    }
    if (slot < 0) return false;
#if defined(_WIN32)
    void *p = VirtualAlloc(NULL, res_bytes, MEM_RESERVE, PAGE_NOACCESS);
    if (!p) return false;
#else
    void *p = mmap(NULL, res_bytes, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) return false;
#endif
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
}

static inline void zc_mmu_guard_free(ZcMmuGuardRegion *r) {
    if (!r || !r->active) return;
    if (r->slot_idx >= 0 && r->slot_idx < ZC_MMU_GUARD_MAX_REGIONS) {
        g_zc_guard_slots[r->slot_idx].active = 0;
        g_zc_guard_slots[r->slot_idx].owner = NULL;
    }
#if defined(_WIN32)
    VirtualFree(r->base, 0, MEM_RELEASE);
#else
    munmap(r->base, r->reserved_bytes);
#endif
    memset(r, 0, sizeof(*r));
    r->slot_idx = -1;
}

/* --------------------------------------------------------------------------
 * 2. Dual-Mapped RW + RX Code Arena (Linux memfd / macOS shm_open / Win32 Mapping)
 * -------------------------------------------------------------------------- */
typedef struct ZcDualCodeArena {
    int      fd;
#if defined(_WIN32)
    HANDLE   h_map;
#endif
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
    HANDLE hm = CreateFileMappingA(INVALID_HANDLE_VALUE, NULL, PAGE_EXECUTE_READWRITE,
                                   0u, (DWORD)sz, NULL);
    if (!hm) return false;
    void *rw = MapViewOfFile(hm, FILE_MAP_READ | FILE_MAP_WRITE, 0u, 0u, sz);
    if (!rw) {
        CloseHandle(hm);
        return false;
    }
    void *rx = MapViewOfFile(hm, FILE_MAP_READ | FILE_MAP_EXECUTE, 0u, 0u, sz);
    if (!rx) {
        UnmapViewOfFile(rw);
        CloseHandle(hm);
        return false;
    }
    a->h_map = hm;
    a->rw_base = (uint8_t *)rw;
    a->rx_base = (uint8_t *)rx;
    a->size = sz;
    a->page_size = ps;
    a->active = true;
    return true;
#else
    int fd = -1;
#  if defined(__linux__)
    fd = memfd_create("zc_sovereign_rx", MFD_CLOEXEC);
#  endif
    if (fd < 0) {
        char name[64];
        snprintf(name, sizeof(name), "/zc_sov_%lu_%p", (unsigned long)getpid(), (void *)a);
        fd = shm_open(name, O_RDWR | O_CREAT | O_EXCL, 0600);
        if (fd >= 0) (void)shm_unlink(name);
    }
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
    a->active = true;
    return true;
#endif
}

static inline void zc_dual_arena_free(ZcDualCodeArena *a) {
    if (!a || !a->active) return;
#if defined(_WIN32)
    if (a->rx_base) UnmapViewOfFile(a->rx_base);
    if (a->rw_base) UnmapViewOfFile(a->rw_base);
    if (a->h_map) CloseHandle(a->h_map);
#else
    if (a->rx_base) munmap(a->rx_base, a->size);
    if (a->rw_base) munmap(a->rw_base, a->size);
    if (a->fd >= 0) close(a->fd);
#endif
    memset(a, 0, sizeof(*a));
    a->fd = -1;
}

static inline void zc_dual_emit_flush(ZcDualCodeArena *a, size_t off, size_t len) {
#if defined(_WIN32)
    FlushInstructionCache(GetCurrentProcess(), a->rx_base + off, len);
#elif (defined(__GNUC__) || defined(__clang__))
    char *begin = (char *)(a->rx_base + off);
    __builtin___clear_cache(begin, begin + len);
#else
    (void)a; (void)off; (void)len;
#endif
}

static inline void zc_dual_wr_u32(uint8_t *dst, uint32_t insn) {
    dst[0] = (uint8_t)(insn & 0xFFu);
    dst[1] = (uint8_t)((insn >> 8u) & 0xFFu);
    dst[2] = (uint8_t)((insn >> 16u) & 0xFFu);
    dst[3] = (uint8_t)((insn >> 24u) & 0xFFu);
}

static inline size_t zc_emit_bytes(uint8_t *buf, size_t pos, size_t cap, const uint8_t *src, size_t n) {
    if (pos == (size_t)-1 || pos + n > cap) return (size_t)-1;
    memcpy(buf + pos, src, n);
    return pos + n;
}

static inline size_t zc_emit_u32_le(uint8_t *buf, size_t pos, size_t cap, uint32_t v) {
    if (pos == (size_t)-1 || pos + 4u > cap) return (size_t)-1;
    zc_dual_wr_u32(buf + pos, v);
    return pos + 4u;
}

static inline size_t zc_emit_u64_le(uint8_t *buf, size_t pos, size_t cap, uint64_t v) {
    pos = zc_emit_u32_le(buf, pos, cap, (uint32_t)(v & UINT64_C(0xFFFFFFFF)));
    return zc_emit_u32_le(buf, pos, cap, (uint32_t)(v >> 32u));
}

#if defined(__aarch64__)
static inline size_t zc_arm64_emit_u32(uint8_t *buf, size_t pos, size_t cap, uint32_t insn) {
    return zc_emit_u32_le(buf, pos, cap, insn);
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

#if defined(__x86_64__) || defined(_M_X64)
static inline uint32_t zc_x64_slot_disp(uint16_t idx) {
    int32_t d = -8 * ((int32_t)idx + 1);
    uint32_t u = 0u;
    memcpy(&u, &d, sizeof(u));
    return u;
}
static inline size_t zc_x64_prologue(uint8_t *buf, size_t pos, size_t cap, uint16_t node_count) {
    static const uint8_t hdr[] = { 0x55u, 0x48u, 0x89u, 0xE5u, 0x48u, 0x81u, 0xECu };
    uint32_t frame = ((((uint32_t)node_count * 8u) + 15u) & ~15u);
    if (frame == 0u) frame = 16u;
    pos = zc_emit_bytes(buf, pos, cap, hdr, sizeof(hdr));
    pos = zc_emit_u32_le(buf, pos, cap, frame);
#  if defined(_WIN32)
    static const uint8_t args[] = { 0x49u, 0x89u, 0xCAu, 0x49u, 0x89u, 0xD3u }; /* r10=rcx, r11=rdx */
#  else
    static const uint8_t args[] = { 0x49u, 0x89u, 0xFAu, 0x49u, 0x89u, 0xF3u }; /* r10=rdi, r11=rsi */
#  endif
    return zc_emit_bytes(buf, pos, cap, args, sizeof(args));
}
static inline size_t zc_x64_epilogue(uint8_t *buf, size_t pos, size_t cap, uint16_t root_idx) {
    static const uint8_t ld[] = { 0x48u, 0x8Bu, 0x85u };
    static const uint8_t end[] = { 0x48u, 0x89u, 0xECu, 0x5Du, 0xC3u };
    pos = zc_emit_bytes(buf, pos, cap, ld, sizeof(ld));
    pos = zc_emit_u32_le(buf, pos, cap, zc_x64_slot_disp(root_idx));
    return zc_emit_bytes(buf, pos, cap, end, sizeof(end));
}
static inline size_t zc_x64_store_slot(uint8_t *buf, size_t pos, size_t cap, uint16_t idx) {
    static const uint8_t st[] = { 0x48u, 0x89u, 0x85u };
    pos = zc_emit_bytes(buf, pos, cap, st, sizeof(st));
    return zc_emit_u32_le(buf, pos, cap, zc_x64_slot_disp(idx));
}
static inline size_t zc_x64_load_slot(uint8_t *buf, size_t pos, size_t cap, uint16_t idx) {
    static const uint8_t ld[] = { 0x48u, 0x8Bu, 0x85u };
    pos = zc_emit_bytes(buf, pos, cap, ld, sizeof(ld));
    return zc_emit_u32_le(buf, pos, cap, zc_x64_slot_disp(idx));
}
#endif

/* --------------------------------------------------------------------------
 * 3. 64-bit RegionID Virtual Address Partitioning & 3-Tier Aliasing Oracle
 *
 * Partitions 64-bit virtual address space into 64 GiB disjoint slices:
 *   RegionID(p) = ((uint64_t)(uintptr_t)p) >> 36
 * Realistic silicon aliasing hierarchy (NO page-fault CoW speculation traps!):
 *   Tier 0: Static proof (Farkas / Rust MIR exclusivity) -> 0 cycles
 *   Tier 1: RegionID mismatch (a >> 36) != (b >> 36)     -> 1 cycle out-of-loop
 *   Tier 2: Interval non-overlap (end_a <= b || end_b <= a) -> 2 cycles (same-page safe)
 *   Tier 3: MAY_ALIAS (conservative sequential fallback; MMU/MTE stays a safety cage)
 * -------------------------------------------------------------------------- */
#define ZC_REGION_SHIFT       36u
#define ZC_REGION_SLICE_BYTES (UINT64_C(1) << ZC_REGION_SHIFT)
#define ZC_REGION_SLICE_MASK  (ZC_REGION_SLICE_BYTES - UINT64_C(1))

#if defined(__linux__) && !defined(MAP_FIXED_NOREPLACE)
#  define ZC_MAP_FIXED_NOREPLACE 0x100000
#elif defined(MAP_FIXED_NOREPLACE)
#  define ZC_MAP_FIXED_NOREPLACE MAP_FIXED_NOREPLACE
#endif

typedef enum ZcAliasProof {
    ZC_ALIAS_MAY_ALIAS        = 0,
    ZC_ALIAS_STATIC_EXCLUSIVE = 1,
    ZC_ALIAS_REGION_ID_1CYCLE = 2,
    ZC_ALIAS_INTERVAL_2CYCLE  = 3
} ZcAliasProof;

static inline uint32_t zc_ptr_region_id(const void *p) {
    return (uint32_t)(((uint64_t)(uintptr_t)p) >> ZC_REGION_SHIFT);
}

static inline bool zc_range_fits_region_slice(const void *p, size_t len) {
    uint64_t off = ((uint64_t)(uintptr_t)p) & ZC_REGION_SLICE_MASK;
    return (uint64_t)len <= (ZC_REGION_SLICE_BYTES - off);
}

static inline bool zc_alias_disjoint_region_1cycle(const void *a, const void *b) {
    return zc_ptr_region_id(a) != zc_ptr_region_id(b);
}

static inline bool zc_alias_disjoint_region_1cycle_checked(
    const void *a,
    size_t len_a,
    const void *b,
    size_t len_b
) {
    if (!a || !b) return false;
    return zc_alias_disjoint_region_1cycle(a, b) &&
           zc_range_fits_region_slice(a, len_a) &&
           zc_range_fits_region_slice(b, len_b);
}

static inline bool zc_alias_disjoint_interval_2cycle(
    const void *a,
    size_t len_a,
    const void *b,
    size_t len_b
) {
    uint64_t pa = (uint64_t)(uintptr_t)a;
    uint64_t pb = (uint64_t)(uintptr_t)b;
    uint64_t la = (uint64_t)len_a;
    uint64_t lb = (uint64_t)len_b;
    if (UINT64_MAX - pa < la || UINT64_MAX - pb < lb) return false;
    return (pa + la <= pb) || (pb + lb <= pa);
}

static inline ZcAliasProof zc_alias_check_hierarchy(
    bool static_exclusive,
    const void *a,
    size_t len_a,
    const void *b,
    size_t len_b
) {
    if (static_exclusive) return ZC_ALIAS_STATIC_EXCLUSIVE;
    if (len_a == 0u || len_b == 0u) return ZC_ALIAS_INTERVAL_2CYCLE;
    if (zc_alias_disjoint_region_1cycle_checked(a, len_a, b, len_b)) {
        return ZC_ALIAS_REGION_ID_1CYCLE;
    }
    if (zc_alias_disjoint_interval_2cycle(a, len_a, b, len_b)) {
        return ZC_ALIAS_INTERVAL_2CYCLE;
    }
    return ZC_ALIAS_MAY_ALIAS;
}

typedef struct ZcRegionSlice {
    uint8_t *base;
    size_t   mapped_bytes;
    size_t   page_size;
    uint32_t region_id;
    bool     pinned_region_id;
    bool     active;
} ZcRegionSlice;

static inline void *zc_sov_mmap_in_region(
    int fd,
    size_t bytes,
    int prot,
    int flags,
    uint32_t requested_region_id,
    uint32_t *actual_region_id_out,
    bool *pinned_out
) {
    if (pinned_out) *pinned_out = false;
#if defined(_WIN32)
    (void)fd; (void)bytes; (void)prot; (void)flags; (void)requested_region_id;
    if (actual_region_id_out) *actual_region_id_out = 0u;
    return NULL;
#else
    size_t ps = zc_sov_page_size();
    size_t sz = zc_sov_align_up_page(bytes > 0u ? bytes : ps, ps);
    if ((uint64_t)sz > ZC_REGION_SLICE_BYTES) return NULL;
#  if defined(__linux__) && defined(ZC_MAP_FIXED_NOREPLACE) && (UINTPTR_MAX >= UINT64_C(0xFFFFFFFFFFFFFFFF))
    uint32_t start_id = (requested_region_id >= 16u) ? requested_region_id : 16u;
    for (uint32_t step = 0u; step < 240u; ++step) {
        uint32_t cand = start_id + step;
        if (cand < 16u || cand >= 2048u) continue;
        uintptr_t hint = (uintptr_t)((uint64_t)cand << ZC_REGION_SHIFT);
        void *p = mmap((void *)hint, sz, prot, flags | ZC_MAP_FIXED_NOREPLACE, fd, 0);
        if (p != MAP_FAILED) {
            if (zc_ptr_region_id(p) == cand && zc_range_fits_region_slice(p, sz)) {
                if (actual_region_id_out) *actual_region_id_out = cand;
                if (pinned_out) *pinned_out = true;
                return p;
            }
            munmap(p, sz);
        }
    }
#  else
    (void)requested_region_id;
#  endif
    /* Graceful fallback on non-Linux POSIX or constrained guest VA (e.g. QEMU user-mode) */
    void *p = mmap(NULL, sz, prot, flags, fd, 0);
    if (p == MAP_FAILED) return NULL;
    if (actual_region_id_out) *actual_region_id_out = zc_ptr_region_id(p);
    return p;
#endif
}

static inline bool zc_region_slice_alloc(
    ZcRegionSlice *s,
    size_t min_bytes,
    uint32_t requested_region_id
) {
    memset(s, 0, sizeof(*s));
    size_t ps = zc_sov_page_size();
    size_t sz = zc_sov_align_up_page(min_bytes > 0u ? min_bytes : ps, ps);
#if defined(_WIN32)
    (void)requested_region_id;
    void *p = VirtualAlloc(NULL, sz, MEM_RESERVE | MEM_COMMIT, PAGE_READWRITE);
    if (!p) return false;
    s->base = (uint8_t *)p;
    s->mapped_bytes = sz;
    s->page_size = ps;
    s->region_id = zc_ptr_region_id(p);
    s->pinned_region_id = false;
    s->active = true;
    return true;
#else
    uint32_t actual = 0u;
    bool pinned = false;
    void *p = zc_sov_mmap_in_region(
        -1, sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS,
        requested_region_id, &actual, &pinned
    );
    if (!p) return false;
    s->base = (uint8_t *)p;
    s->mapped_bytes = sz;
    s->page_size = ps;
    s->region_id = actual;
    s->pinned_region_id = pinned;
    s->active = true;
    return true;
#endif
}

static inline void zc_region_slice_free(ZcRegionSlice *s) {
    if (!s || !s->active) return;
#if defined(_WIN32)
    VirtualFree(s->base, 0, MEM_RELEASE);
#else
    munmap(s->base, s->mapped_bytes);
#endif
    memset(s, 0, sizeof(*s));
}

/* --------------------------------------------------------------------------
 * 4. Userland 1-Store Card-Table (512-byte cards)
 *
 * Profile distinction (0.01% hardware honesty):
 *   - Userland POSIX: 1-store software card-table (`card[off >> 9] = 1`) avoids
 *     2-10 us global TLB shootdown IPIs triggered by mprotect/userfaultfd(WP).
 *   - Sovereign kernel mode: Intel PML / ARMv8.1 DBM batch dirty bits eliminate
 *     even this single store without cross-core TLB shootdowns.
 * -------------------------------------------------------------------------- */
#define ZC_CARD_SHIFT 9u
#define ZC_CARD_BYTES ((size_t)1u << ZC_CARD_SHIFT)

typedef struct ZcCardTable {
    uint8_t *cards;
    size_t   num_cards;
    size_t   tracked_bytes;
} ZcCardTable;

static inline void zc_card_table_init(
    ZcCardTable *ct,
    uint8_t *backing,
    size_t backing_cards,
    size_t tracked_bytes
) {
    size_t needed = (tracked_bytes + ZC_CARD_BYTES - 1u) >> ZC_CARD_SHIFT;
    ct->cards = backing;
    ct->num_cards = (needed < backing_cards) ? needed : backing_cards;
    ct->tracked_bytes = tracked_bytes;
    if (ct->cards && ct->num_cards > 0u) {
        memset(ct->cards, 0, ct->num_cards);
    }
}

static inline void zc_card_mark_dirty(ZcCardTable *ct, size_t byte_off) {
    if (!ct || !ct->cards) return;
    size_t idx = byte_off >> ZC_CARD_SHIFT;
    if (idx < ct->num_cards) {
        ct->cards[idx] = 1u;
    }
}

static inline bool zc_card_is_dirty(const ZcCardTable *ct, size_t byte_off) {
    if (!ct || !ct->cards) return false;
    size_t idx = byte_off >> ZC_CARD_SHIFT;
    return (idx < ct->num_cards) ? (ct->cards[idx] != 0u) : false;
}

static inline void zc_card_clear_all(ZcCardTable *ct) {
    if (!ct || !ct->cards || ct->num_cards == 0u) return;
    memset(ct->cards, 0, ct->num_cards);
}

#ifdef __cplusplus
}
#endif

#endif /* ZC_SOVEREIGN_MMU_H */
