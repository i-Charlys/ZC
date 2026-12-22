/* Freestanding ARM64 bare-metal kernel entry (PL011 UART @ 0x09000000).
 * Now runs ALL 7 subsystems directly on bare-metal QEMU ARM64:
 *   1-5: Lifted C/C++ OS subsystems (slab, sched, vfs/pipe, lz4, chacha20)
 *   6:   Real AArch64 EL1 Stage-1 Hardware MMU (TTBR0_EL1) Dual-Mapping
 *        (VA 0x80000000 = RW / PXN=1, VA 0xC0000000 = RO / PXN=0) executing
 *        a Lean 4-validated ZcCapsule compiled straight to ARM64 machine code!
 *   7:   Freestanding ZcLivingFiber (0 syscalls, 0 malloc, O(1) DBSP delta sum)
 */
#include <stddef.h>
#include <stdint.h>

#include "zcvid_capsule_validator_gen.h"

#define UART0_DR ((volatile uint32_t *)0x09000000UL)

extern int slab_selftest(void);
extern int sched_selftest(void);
extern int vfs_selftest(void);
extern int zclz4_selftest(void);
extern int crypto_selftest(void);
extern uint32_t chacha_block_checksum(uint32_t key0, uint32_t counter);

/* Minimal freestanding memcpy/memset (for Lean-generated validator & headers) */
void *memcpy(void *dst, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    for (size_t i = 0u; i < n; ++i) d[i] = s[i];
    return dst;
}

void *memset(void *dst, int c, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    for (size_t i = 0u; i < n; ++i) d[i] = (uint8_t)c;
    return dst;
}

static void uart_putc(char c) { *UART0_DR = (uint32_t)(unsigned char)c; }

static void uart_puts(const char *s) {
    while (*s) {
        if (*s == '\n') uart_putc('\r');
        uart_putc(*s++);
    }
}

static void uart_put_hex32(uint32_t v) {
    static const char hex[] = "0123456789ABCDEF";
    uart_puts("0x");
    for (int i = 28; i >= 0; i -= 4) uart_putc(hex[(v >> i) & 0xFU]);
}

static void uart_put_dec(uint32_t v) {
    char buf[16];
    int n = 0;
    if (v == 0U) { uart_putc('0'); return; }
    while (v > 0U && n < 15) {
        buf[n++] = (char)('0' + (v % 10U));
        v /= 10U;
    }
    while (n > 0) uart_putc(buf[--n]);
}

/* --------------------------------------------------------------------------
 * Subsystem 6: EL1 Hardware MMU Stage-1 Dual-Mapping + Lean 4 ZcCapsule
 * -------------------------------------------------------------------------- */
_Alignas(4096) static uint64_t g_el1_l1_table[512];
_Alignas(4096) static uint8_t  g_dual_code_page[4096];

static void el1_mmu_enable_dualmap(void) {
    /* Clear Level-1 table (512 x 1 GiB entries, 4 KiB granule, T0SZ=32 -> 4 GiB VA) */
    for (int i = 0; i < 512; ++i) g_el1_l1_table[i] = 0ULL;

    /* Attr0 = Device-nGnRnE (0x00), Attr1 = Normal WB-WA (0xFF) */
    uint64_t mair = 0x000000000000FF00ULL;
    /* TCR: T0SZ=32, IRGN0=WB(1), ORGN0=WB(1), SH0=Inner(3), TG0=4K(0), IPS=36b(1) */
    uint64_t tcr  = (1ULL << 32) | (3ULL << 12) | (1ULL << 10) | (1ULL << 8) | 32ULL;

    /* l1[0]: VA 0x0000_0000 -> PA 0x0000_0000 (Device-nGnRnE, PL011 UART) */
    g_el1_l1_table[0] = 0x00000000ULL | (1ULL << 54) | (1ULL << 53) | (1ULL << 10) | (0ULL << 2) | 1ULL;
    /* l1[1]: VA 0x4000_0000 -> PA 0x4000_0000 (Normal WB Kernel RAM RWX) */
    g_el1_l1_table[1] = 0x40000000ULL | (1ULL << 54) | (1ULL << 10) | (3ULL << 8) | (0ULL << 6) | (1ULL << 2) | 1ULL;
    /* l1[2]: VA 0x8000_0000 -> PA 0x4000_0000 (EL1 Hardware RW alias: AP=00, PXN=1 non-exec!) */
    g_el1_l1_table[2] = 0x40000000ULL | (1ULL << 54) | (1ULL << 53) | (1ULL << 10) | (3ULL << 8) | (0ULL << 6) | (1ULL << 2) | 1ULL;
    /* l1[3]: VA 0xC000_0000 -> PA 0x4000_0000 (EL1 Hardware RX alias: AP=10 RO, PXN=0 exec!) */
    g_el1_l1_table[3] = 0x40000000ULL | (1ULL << 54) | (1ULL << 10) | (3ULL << 8) | (2ULL << 6) | (1ULL << 2) | 1ULL;

    uint64_t ttbr0 = (uint64_t)(uintptr_t)g_el1_l1_table;
    __asm__ volatile(
        "dsb sy\n"
        "msr mair_el1, %0\n"
        "msr tcr_el1, %1\n"
        "msr ttbr0_el1, %2\n"
        "isb\n"
        "tlbi vmalle1\n"
        "dsb sy\n"
        "isb\n"
        "mrs x9, sctlr_el1\n"
        "orr x9, x9, #(1 << 0)\n"   /* M: MMU enable */
        "orr x9, x9, #(1 << 2)\n"   /* C: D-cache enable */
        "orr x9, x9, #(1 << 12)\n"  /* I: I-cache enable */
        "bic x9, x9, #(1 << 19)\n"  /* WXN = 0 */
        "msr sctlr_el1, x9\n"
        "isb\n"
        :
        : "r"(mair), "r"(tcr), "r"(ttbr0)
        : "x9", "memory"
    );
}

static inline void bm_wr_u32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8u) & 0xFFu);
    p[2] = (uint8_t)((v >> 16u) & 0xFFu);
    p[3] = (uint8_t)((v >> 24u) & 0xFFu);
}

static inline uint32_t bm_movz(uint32_t rd, uint16_t imm16) {
    return 0xD2800000u | ((uint32_t)imm16 << 5u) | (rd & 31u);
}
static inline uint32_t bm_add(uint32_t rd, uint32_t rn, uint32_t rm) {
    return 0x8B000000u | ((rm & 31u) << 16u) | ((rn & 31u) << 5u) | (rd & 31u);
}
static inline uint32_t bm_sub(uint32_t rd, uint32_t rn, uint32_t rm) {
    return 0xCB000000u | ((rm & 31u) << 16u) | ((rn & 31u) << 5u) | (rd & 31u);
}
static inline uint32_t bm_mul(uint32_t rd, uint32_t rn, uint32_t rm) {
    return 0x9B007C00u | ((rm & 31u) << 16u) | ((rn & 31u) << 5u) | (rd & 31u);
}
static inline uint32_t bm_mov(uint32_t rd, uint32_t rm) {
    return 0xAA0003E0u | ((rm & 31u) << 16u) | (rd & 31u);
}

typedef int64_t (*bm_cap_fn)(int64_t x, int64_t y);

static int bm_el1_dualmap_capsule_selftest(int64_t *out_val) {
    /* Build sealed ZcCapsule v2: f(x) = (3*x + 7)*(x - 2) */
    uint8_t cap[ZCVID_CAPSULE_HDR_BYTES + 8u * ZCVID_CAPSULE_NODE_BYTES];
    memset(cap, 0, sizeof(cap));
    zcvid_cap_wr_u32(cap + 0u, ZCVID_CAPSULE_MAGIC);
    zcvid_cap_wr_u16(cap + 4u, ZCVID_CAPSULE_VERSION);
    zcvid_cap_wr_u16(cap + 6u, 8u);
    zcvid_cap_wr_u16(cap + 8u, 7u);
    zcvid_cap_wr_u32(cap + 12u, ZCVID_CAP_LAW_ASSOC | ZCVID_CAP_LAW_PURE);
    zcvid_cap_wr_u32(cap + 16u, ZCVID_CAP_PERM_ARITH | ZCVID_CAP_PERM_DUALMAP_RX);
    zcvid_cap_wr_u32(cap + 20u, 256u);
    zcvid_cap_wr_u64(cap + 32u, 64u);

    const uint8_t ops[8]  = { ZCVID_CAP_OP_ARG_X, ZCVID_CAP_OP_CONST_I64, ZCVID_CAP_OP_MUL,
                              ZCVID_CAP_OP_CONST_I64, ZCVID_CAP_OP_ADD, ZCVID_CAP_OP_CONST_I64,
                              ZCVID_CAP_OP_SUB, ZCVID_CAP_OP_MUL };
    const uint16_t lhs[8] = { 0, 0, 1, 0, 2, 0, 0, 4 };
    const uint16_t rhs[8] = { 0, 0, 0, 0, 3, 0, 5, 6 };
    const int64_t imm[8]  = { 0, 3, 0, 7, 0, 2, 0, 0 };
    for (uint16_t i = 0u; i < 8u; ++i) {
        uint8_t *p = cap + ZCVID_CAPSULE_HDR_BYTES + (size_t)i * ZCVID_CAPSULE_NODE_BYTES;
        p[0] = ops[i];
        zcvid_cap_wr_u16(p + 2u, lhs[i]);
        zcvid_cap_wr_u16(p + 4u, rhs[i]);
        zcvid_cap_wr_i64(p + 8u, imm[i]);
    }
    uint64_t seal = zcvid_capsule_fnv1a64(cap, sizeof(cap));
    zcvid_cap_wr_u64(cap + ZCVID_CAPSULE_SEAL_OFF, seal);

    ZcvidCapsuleHeader h;
    if (zcvid_capsule_validate(cap, sizeof(cap),
                               ZCVID_CAP_PERM_ARITH | ZCVID_CAP_PERM_DUALMAP_RX, &h) != 0) {
        return 0;
    }

    /* Emit ARM64 machine code into EL1 HARDWARE RW ALIAS (VA = PA + 0x40000000, PXN=1) */
    uint8_t *rw_alias = (uint8_t *)((uintptr_t)g_dual_code_page + 0x40000000UL);
    uint8_t *rx_alias = (uint8_t *)((uintptr_t)g_dual_code_page + 0x80000000UL);
    size_t pos = 0u;
    for (uint16_t i = 0u; i < h.node_count; ++i) {
        ZcvidCapsuleNode n;
        zcvid_cap_decode_node(cap, i, &n);
        uint32_t rd = 2u + (uint32_t)i;
        uint32_t insn = 0u;
        if (n.op == ZCVID_CAP_OP_ARG_X) insn = bm_mov(rd, 0u);
        else if (n.op == ZCVID_CAP_OP_CONST_I64) insn = bm_movz(rd, (uint16_t)(n.imm & 0xFFFF));
        else if (n.op == ZCVID_CAP_OP_ADD) insn = bm_add(rd, 2u + n.lhs, 2u + n.rhs);
        else if (n.op == ZCVID_CAP_OP_SUB) insn = bm_sub(rd, 2u + n.lhs, 2u + n.rhs);
        else if (n.op == ZCVID_CAP_OP_MUL) insn = bm_mul(rd, 2u + n.lhs, 2u + n.rhs);
        else return 0;
        bm_wr_u32(rw_alias + pos, insn);
        pos += 4u;
    }
    bm_wr_u32(rw_alias + pos, bm_mov(0u, 2u + h.root_idx)); pos += 4u;
    bm_wr_u32(rw_alias + pos, 0xD65F03C0u); pos += 4u; /* RET */

    /* Clean D-cache to PoU & invalidate I-cache for RX alias (0 syscalls!) */
    for (uintptr_t a = (uintptr_t)rw_alias; a < (uintptr_t)rw_alias + pos + 64u; a += 64u) {
        __asm__ volatile("dc cvau, %0" :: "r"(a) : "memory");
    }
    __asm__ volatile("dsb ish\nic iallu\ndsb ish\nisb\n" ::: "memory");

    /* Execute strictly from EL1 HARDWARE RX ALIAS (VA = PA + 0x80000000, AP=RO, PXN=0) */
    bm_cap_fn fn = (bm_cap_fn)0;
    const void *rx_ptr = (const void *)rx_alias;
    memcpy(&fn, &rx_ptr, sizeof(fn));
    int64_t r = fn(10, 0); /* (3*10 + 7)*(10 - 2) = 296 */
    if (out_val) *out_val = r;
    return r == 296;
}

/* --------------------------------------------------------------------------
 * Subsystem 7: Freestanding ZcLivingFiber (0 syscalls, 0 malloc, O(1) DBSP)
 * -------------------------------------------------------------------------- */
static int64_t g_bm_fiber[64];
static uint32_t g_bm_fiber_len = 0u;
static int64_t g_bm_dbsp_sum = 0;

static void bm_fiber_push(int64_t v) {
    g_bm_fiber[g_bm_fiber_len++] = v;
    g_bm_dbsp_sum += v;
}
static void bm_fiber_delta(uint32_t idx, int64_t new_v) {
    int64_t old_v = g_bm_fiber[idx];
    g_bm_fiber[idx] = new_v;
    g_bm_dbsp_sum += (new_v - old_v);
}
static int bm_living_fiber_selftest(int64_t *out_sum) {
    g_bm_fiber_len = 0u;
    g_bm_dbsp_sum = 0;
    bm_fiber_push(10);
    bm_fiber_push(20);
    bm_fiber_push(30);
    bm_fiber_push(42);
    bm_fiber_delta(1u, 100); /* 20 -> 100 => sum 102 + 80 = 182 */
    int64_t scan = 0;
    for (uint32_t i = 0u; i < g_bm_fiber_len; ++i) scan += g_bm_fiber[i];
    if (out_sum) *out_sum = g_bm_dbsp_sum;
    return (g_bm_dbsp_sum == 182) && (scan == g_bm_dbsp_sum);
}

void kmain(void) {
    int ok = 0;
    int lz4_ratio;
    uint32_t tag;
    int64_t cap_val = 0;
    int64_t dbsp_val = 0;

    el1_mmu_enable_dualmap();

    uart_puts("========================================\n");
    uart_puts("  ZC-OS 1.0 ARM64 Bare-Metal (QEMU virt)\n");
    uart_puts("  EL1 Hardware MMU Dual-Map + Lean Caps\n");
    uart_puts("========================================\n");

    if (slab_selftest()) { uart_puts("[PASS] zc_slab_c    (dynamic 16KiB pages)\n"); ++ok; }
    else { uart_puts("[FAIL] zc_slab_c\n"); }

    if (sched_selftest()) { uart_puts("[PASS] zc_sched_cpp (priority round-robin)\n"); ++ok; }
    else { uart_puts("[FAIL] zc_sched_cpp\n"); }

    if (vfs_selftest()) { uart_puts("[PASS] zc_vfs_c     (inodes + IPC pipe)\n"); ++ok; }
    else { uart_puts("[FAIL] zc_vfs_c\n"); }

    lz4_ratio = zclz4_selftest();
    if (lz4_ratio > 0 && lz4_ratio < 50) {
        uart_puts("[PASS] zc_lz4_c     (ratio=");
        uart_put_dec((uint32_t)lz4_ratio);
        uart_puts("%)\n");
        ++ok;
    } else { uart_puts("[FAIL] zc_lz4_c\n"); }

    tag = chacha_block_checksum(0x5A434F53U, 1U);
    if (crypto_selftest()) {
        uart_puts("[PASS] zc_chacha_c  (tag=");
        uart_put_hex32(tag);
        uart_puts(")\n");
        ++ok;
    } else { uart_puts("[FAIL] zc_chacha_c\n"); }

    if (bm_el1_dualmap_capsule_selftest(&cap_val)) {
        uart_puts("[PASS] zc_el1_dualmap_capsule (TTBR0 RW/PXN->RX/RO, f(10)=");
        uart_put_dec((uint32_t)cap_val);
        uart_puts(")\n");
        ++ok;
    } else { uart_puts("[FAIL] zc_el1_dualmap_capsule\n"); }

    if (bm_living_fiber_selftest(&dbsp_val)) {
        uart_puts("[PASS] zc_bare_living_fiber   (0-syscall DBSP sum=");
        uart_put_dec((uint32_t)dbsp_val);
        uart_puts(")\n");
        ++ok;
    } else { uart_puts("[FAIL] zc_bare_living_fiber\n"); }

    uart_puts("Subsystems passed: ");
    uart_put_dec((uint32_t)ok);
    uart_puts("/7\n");
    if (ok == 7) uart_puts("[ZCOS_BOOT_OK]\n");
    else uart_puts("[ZCOS_BOOT_FAIL]\n");
}
