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

#ifdef __cplusplus
}
#endif

#endif /* ZC_SOVEREIGN_MMU_H */
