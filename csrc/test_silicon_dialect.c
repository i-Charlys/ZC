/*
 * test_silicon_dialect.c — 7-Case Adversarial & Positive Qualification Suite
 * for Lean 4 `zcvid_silicon_dialect_gen.h`, `zc_silicon_cage.h`, and `zc_memcheck_cpu.h`.
 */
#if !defined(_WIN32) && !defined(_GNU_SOURCE)
#  define _GNU_SOURCE
#endif

#include <assert.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#include "zc_silicon_cage.h"

/* Honest @silicon_op: copies and mixes bytes strictly inside [src, src+n) -> [dst, dst+n) */
static void honest_crc_mix_op(const uint8_t *src, uint8_t *dst, size_t n) {
    uint32_t acc = 0xFFFFFFFFu;
    for (size_t i = 0u; i < n; ++i) {
        acc ^= (uint32_t)src[i];
        for (int b = 0; b < 8; ++b) {
            acc = (acc >> 1u) ^ (0xEDB88320u & (0u - (acc & 1u)));
        }
        dst[i] = (uint8_t)(src[i] ^ (acc & 0xFFu));
    }
}

/* Liar #1: claims PURE read-only on src, secretly mutates 1 byte of src */
static void liar_writes_ro_src(const uint8_t *src, uint8_t *dst, size_t n) {
    (void)dst; (void)n;
    uint8_t *evil = (uint8_t *)(uintptr_t)src;
    evil[0] = 0x42u;
}

/* Liar #2: claims writes dst[0..n), secretly writes 1 byte into PROT_NONE guard */
static void liar_writes_oob_dst(const uint8_t *src, uint8_t *dst, size_t n) {
    if (n > 0u) dst[0] = src[0];
    dst[n] = 0x99u; /* 1 byte past page boundary -> silicon SIGSEGV! */
}

/* Associative & commutative binary silicon op (XOR mix) */
static uint32_t op_xor_u32(uint32_t a, uint32_t b) {
    return a ^ b;
}

static uint32_t op_sub_u32(uint32_t a, uint32_t b) {
    return a - b;
}

static ZcSiliconOpDesc make_desc(uint32_t op_id, uint32_t arch_id,
                                 uint32_t eff, uint32_t laws, uint32_t pages) {
    ZcSiliconOpDesc d;
    d.magic = ZC_SILICON_MAGIC;
    d.version = ZC_SILICON_VERSION;
    d.op_id = op_id;
    d.arch_id = arch_id;
    d.effect_mask = eff;
    d.law_mask = laws;
    d.reads_bytes = 64u;
    d.writes_bytes = 64u;
    d.aara_pages = pages;
    d.priv_required = (eff & ZC_EFF_MMIO) ? 1u : 0u;
    d.flags = 0u;
    d.seal = zc_silicon_op_seal(&d);
    return d;
}

int main(void) {
    size_t ps = zc_sov_page_size();
    printf("=== ZC Sovereign Open Silicon Dialect Test (OS page_size=%zu) ===\n", ps);

    /* 1. Lean 4 validator: accept valid, reject tamper / priv / law-lie / AARA overflow */
    ZcSiliconOpDesc ok_d = make_desc(1010u, ZC_ARCH_X86_64, ZC_EFF_PURE, ZC_SLAW_PURE | ZC_SLAW_ASSOC | ZC_SLAW_COMM, 1u);
    assert(zc_silicon_op_validate(&ok_d, ZC_EFF_PURE, 4u) == 0);

    ZcSiliconOpDesc bad_seal = ok_d;
    bad_seal.op_id = 9999u;
    assert(zc_silicon_op_validate(&bad_seal, ZC_EFF_PURE, 4u) == 4);

    ZcSiliconOpDesc mmio_d = make_desc(1002u, ZC_ARCH_X86_64, ZC_EFF_MMIO, 0u, 0u);
    assert(zc_silicon_op_validate(&mmio_d, ZC_EFF_PURE, 4u) == 5);
    assert(zc_silicon_op_validate(&mmio_d, ZC_EFF_MMIO, 4u) == 0);

    ZcSiliconOpDesc law_lie = make_desc(1003u, ZC_ARCH_X86_64, ZC_EFF_MMIO, ZC_SLAW_COMM, 0u);
    assert(zc_silicon_op_validate(&law_lie, ZC_EFF_MMIO, 4u) == 6);

    ZcSiliconOpDesc oom_d = make_desc(1004u, ZC_ARCH_AARCH64, ZC_EFF_PURE, ZC_SLAW_PURE, 16u);
    assert(zc_silicon_op_validate(&oom_d, ZC_EFF_PURE, 4u) == 7);
    printf("[PASS] 1. Lean 4 zc_silicon_op_validate (valid + tamper + priv + law-lie + AARA)\n");

    /* 2. Lean 4 Frame Rule disjointness (including u32 overflow wrap boundary!) */
    assert(zc_silicon_frame_disjoint(0u, 64u, 64u, 64u) == 1);
    assert(zc_silicon_frame_disjoint(0u, 65u, 64u, 64u) == 0);
    assert(zc_silicon_frame_disjoint(0xFFFFFFF0u, 32u, 0u, 16u) == 1); /* no u32 wrap false-positive! */
    printf("[PASS] 2. Lean 4 zc_silicon_frame_disjoint (exact + wrap-safe)\n");

    /* 3. ZcMmuU32Cage zero-copy memfd MMIO projection + hardware OOB trap */
    ZcMmuU32Cage cage;
    /* Keep shared MAP_FIXED offset aligned across 4K/16K/64K kernels (incl. qemu-x86_64-static on 16K host) */
    size_t map_align = (ps < 16384u) ? 16384u : ps;
    size_t cage_rw = map_align * 4u;
    assert(zc_cage_init(&cage, cage_rw, map_align, 4u, ZC_EFF_MMIO) == 0);
    assert(zc_cage_validate_and_bind(&cage, &mmio_d) == 0);
    int mfd = memfd_create("zc_mmio_sim", MFD_CLOEXEC);
    assert(mfd >= 0);
    assert(ftruncate(mfd, (off_t)map_align) == 0);
    uint8_t *host_view = (uint8_t *)mmap(NULL, map_align, PROT_READ | PROT_WRITE, MAP_SHARED, mfd, 0);
    assert(host_view != MAP_FAILED);
    uint32_t mmio_off = (uint32_t)(map_align * 2u);
    assert(zc_cage_map_shared_mmio(&cage, mmio_off, mfd, map_align) == 0);
    /* Write via u32 offset inside cage -> immediately visible in host 64-bit view! */
    uint32_t magic = 0xDEADC0DEu;
    memcpy(cage.base + mmio_off, &magic, sizeof(magic));
    uint32_t observed = 0u;
    memcpy(&observed, host_view, sizeof(observed));
    assert(observed == 0xDEADC0DEu);
    /* OOB write 1 byte past cage into PROT_NONE guard MUST trap via SIGSEGV */
    assert(zc_cage_probe_oob_write(&cage, cage_rw) == ZC_QUAL_TRAP_VIOLATION);
    munmap(host_view, map_align);
    close(mfd);
    zc_cage_close(&cage);
    printf("[PASS] 3. ZcMmuU32Cage (64-bit memfd -> u32 zero-copy + PROT_NONE SIGSEGV trap)\n");

    /* 4. Honest @silicon_op passes MMU RO/PROT_NONE qualification + law discovery */
    static const uint8_t seed[] = "ZC-SILICON-TEST!";
    uintptr_t fault = 0u;
    assert(zc_silicon_probe_with_mmu_guard(honest_crc_mix_op, seed, sizeof(seed), &fault) == ZC_QUAL_OK);
    uint32_t xor_laws = zc_silicon_discover_laws_u32(op_xor_u32);
    assert((xor_laws & (ZC_SLAW_PURE | ZC_SLAW_COMM | ZC_SLAW_ASSOC)) ==
           (ZC_SLAW_PURE | ZC_SLAW_COMM | ZC_SLAW_ASSOC));
    assert((xor_laws & ZC_SLAW_IDEMPOTENT) == 0u);
    uint32_t sub_laws = zc_silicon_discover_laws_u32(op_sub_u32);
    assert((sub_laws & ZC_SLAW_COMM) == 0u);
    assert((sub_laws & ZC_SLAW_ASSOC) == 0u);
    printf("[PASS] 4. Honest @silicon_op + automatic algebraic law verification (xor=0x%x, sub=0x%x)\n",
           xor_laws, sub_laws);

    /* 5. Liar #1 (secretly writes to RO input) caught by hardware SIGSEGV */
    fault = 0u;
    assert(zc_silicon_probe_with_mmu_guard(liar_writes_ro_src, seed, sizeof(seed), &fault) == ZC_QUAL_TRAP_VIOLATION);
    assert(fault != 0u);
    printf("[PASS] 5. Liar #1 (RO src write) caught by silicon SIGSEGV at 0x%lx\n", (unsigned long)fault);

    /* 6. Liar #2 (1 byte OOB write into PROT_NONE guard) caught by hardware SIGSEGV */
    fault = 0u;
    assert(zc_silicon_probe_with_mmu_guard(liar_writes_oob_dst, seed, sizeof(seed), &fault) == ZC_QUAL_TRAP_VIOLATION);
    assert(fault != 0u);
    printf("[PASS] 6. Liar #2 (1B OOB dst write) caught by silicon SIGSEGV at 0x%lx\n", (unsigned long)fault);

    /* 7. Uninitialized shadow-bit leak caught by zc_memcheck_cpu.h V-bit emulator */
    ZcMcU64 uninit = zc_mc_u64_uninit(0x12345678u);
    ZcMcU64 clean  = zc_mc_u64_def(0x000000FFu);
    ZcMcU64 mixed  = zc_mc_op_and64(uninit, clean);
    assert((mixed.m & 0xFFu) == 0u);           /* low 8 bits STILL uninit -> caught! */
    ZcMcU64 masked_zero = zc_mc_op_and64(uninit, zc_mc_u64_def(0u));
    assert(masked_zero.m == ~UINT64_C(0));     /* x & 0 == DEFINED 0 (exact VEX!) */
    printf("[PASS] 7. zc_memcheck_cpu.h VEX shadow V-bit check caught uninit bits\n");

    printf("=== ALL 7/7 SILICON DIALECT & MMU CAGE TESTS PASSED ===\n");
    return 0;
}
