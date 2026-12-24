/* test_zword_store.c — Unit tests & O(log N) lookup benchmark for zc_zword_store.h */
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 199309L
#endif

#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

#include "zc_zword_store.h"

static uint32_t align8(uint32_t x) {
    return (x + 7u) & ~7u;
}

/* Helper to build a small valid store in caller-provided static storage */
static size_t build_sample_store(uint8_t *buf, size_t cap) {
    static const char strtab[] = "main\0helper\0leaf\0";
    const uint32_t funcs_off  = ZC_ZW_HEADER_SIZE;
    const uint32_t provs_off  = align8(funcs_off + 3u * ZC_ZW_FUNC_SIZE);
    const uint32_t xrefs_off  = align8(provs_off + 4u * ZC_ZW_PROV_SIZE);
    const uint32_t strtab_off = align8(xrefs_off + 5u * ZC_ZW_XREF_SIZE);
    const uint32_t strtab_sz  = (uint32_t)sizeof(strtab);
    const uint32_t total_sz   = align8(strtab_off + strtab_sz);

    ZcZwHeader hdr;
    ZcZwFuncRec fns[3];
    ZcZwProvenance prs[4];
    ZcZwXref xrs[5];

    assert(total_sz <= cap);
    memset(buf, 0, total_sz);

    memset(&hdr, 0, sizeof(hdr));
    hdr.magic       = ZC_ZW_MAGIC;
    hdr.version     = ZC_ZW_VERSION;
    hdr.arch        = ZC_ZW_ARCH_X86_64;
    hdr.flags       = ZC_ZW_FLAG_PIE;
    hdr.total_size  = total_sz;
    hdr.func_count  = 3u;
    hdr.prov_count  = 4u;
    hdr.xref_count  = 5u;
    hdr.funcs_off   = funcs_off;
    hdr.provs_off   = provs_off;
    hdr.xrefs_off   = xrefs_off;
    hdr.strtab_off  = strtab_off;
    hdr.strtab_size = strtab_sz;

    /* main: [0x1000, 0x1080) */
    fns[0].vaddr       = UINT64_C(0x1000);
    fns[0].size_bytes  = 0x80u;
    fns[0].name_off    = 0u;
    fns[0].name_len    = 4u;
    fns[0].status      = ZC_ZW_FUNC_COMPLETE;
    fns[0].effect_mask = (uint16_t)(ZC_ZW_EFF_READS_MEM | ZC_ZW_EFF_WRITES_MEM);
    fns[0].sig_hash64  = UINT64_C(0x1111111111111111);

    /* helper: [0x2000, 0x2040) */
    fns[1].vaddr       = UINT64_C(0x2000);
    fns[1].size_bytes  = 0x40u;
    fns[1].name_off    = 5u;
    fns[1].name_len    = 6u;
    fns[1].status      = ZC_ZW_FUNC_PARTIAL;
    fns[1].effect_mask = ZC_ZW_EFF_READS_MEM;
    fns[1].sig_hash64  = UINT64_C(0x2222222222222222);

    /* leaf: [0x3000, 0x3020) */
    fns[2].vaddr       = UINT64_C(0x3000);
    fns[2].size_bytes  = 0x20u;
    fns[2].name_off    = 12u;
    fns[2].name_len    = 4u;
    fns[2].status      = ZC_ZW_FUNC_COMPLETE;
    fns[2].effect_mask = ZC_ZW_EFF_PURE;
    fns[2].sig_hash64  = UINT64_C(0x3333333333333333);

    /* Provenance records */
    prs[0].vaddr      = UINT64_C(0x1000);
    prs[0].file_off   = UINT64_C(0x400);
    prs[0].byte_len   = 0x80u;
    prs[0].insn_count = 30u;
    prs[0].evidence   = ZC_ZW_EVID_DIRECT_READ;

    prs[1].vaddr      = UINT64_C(0x2000);
    prs[1].file_off   = UINT64_C(0x500);
    prs[1].byte_len   = 0x20u;
    prs[1].insn_count = 8u;
    prs[1].evidence   = ZC_ZW_EVID_DIRECT_READ;

    prs[2].vaddr      = UINT64_C(0x2020);
    prs[2].file_off   = UINT64_C(0x520);
    prs[2].byte_len   = 0x20u;
    prs[2].insn_count = 7u;
    prs[2].evidence   = ZC_ZW_EVID_INFERRED;

    prs[3].vaddr      = UINT64_C(0x3000);
    prs[3].file_off   = UINT64_C(0x600);
    prs[3].byte_len   = 0x20u;
    prs[3].insn_count = 6u;
    prs[3].evidence   = ZC_ZW_EVID_INFERRED;

    /* Xref records:
     *   main(0x1010) -> helper(0x2000) CALL
     *   main(0x1020) -> leaf(0x3000)   CALL
     *   helper(0x2010) -> leaf(0x3000) CALL
     *   helper(0x2018) -> 0x9000       STRING_REF (not a call)
     *   main(0x1030) -> 0x8000         DATA_REF   (not a call)
     */
    xrs[0].from_vaddr = UINT64_C(0x1010);
    xrs[0].to_vaddr   = UINT64_C(0x2000);
    xrs[0].kind       = ZC_ZW_XREF_CALL;
    xrs[0].reserved   = 0u;

    xrs[1].from_vaddr = UINT64_C(0x1020);
    xrs[1].to_vaddr   = UINT64_C(0x3000);
    xrs[1].kind       = ZC_ZW_XREF_CALL;
    xrs[1].reserved   = 0u;

    xrs[2].from_vaddr = UINT64_C(0x2010);
    xrs[2].to_vaddr   = UINT64_C(0x3000);
    xrs[2].kind       = ZC_ZW_XREF_CALL;
    xrs[2].reserved   = 0u;

    xrs[3].from_vaddr = UINT64_C(0x2018);
    xrs[3].to_vaddr   = UINT64_C(0x9000);
    xrs[3].kind       = ZC_ZW_XREF_STRING_REF;
    xrs[3].reserved   = 0u;

    xrs[4].from_vaddr = UINT64_C(0x1030);
    xrs[4].to_vaddr   = UINT64_C(0x8000);
    xrs[4].kind       = ZC_ZW_XREF_DATA_REF;
    xrs[4].reserved   = 0u;

    memcpy(buf, &hdr, sizeof(hdr));
    memcpy(buf + funcs_off, fns, sizeof(fns));
    memcpy(buf + provs_off, prs, sizeof(prs));
    memcpy(buf + xrefs_off, xrs, sizeof(xrs));
    memcpy(buf + strtab_off, strtab, sizeof(strtab));

    assert(zc_zw_finalize_crc(buf, total_sz) == 1);
    return total_sz;
}

static void test_valid_and_queries(void) {
    static uint8_t buf[1024];
    size_t len = build_sample_store(buf, sizeof(buf));
    ZcZwView view;
    ZcZwFuncRec rec;
    ZcZwOneCallResult res;
    const uint8_t *name = NULL;
    uint32_t name_len = 0u;

    assert(zc_zw_validate(buf, len, &view) == ZC_ZW_OK);

    /* Hit / miss / boundary lookups */
    assert(zc_zw_find_by_vaddr(&view, UINT64_C(0x1000), &rec) == 1);
    assert(rec.status == ZC_ZW_FUNC_COMPLETE);
    assert(zc_zw_get_name_slice(&view, &rec, &name, &name_len) == 1);
    assert(name_len == 4u && memcmp(name, "main", 4u) == 0);

    assert(zc_zw_find_by_vaddr(&view, UINT64_C(0x2000), &rec) == 1);
    assert(zc_zw_get_name_slice(&view, &rec, &name, &name_len) == 1);
    assert(name_len == 6u && memcmp(name, "helper", 6u) == 0);

    assert(zc_zw_find_by_vaddr(&view, UINT64_C(0x3000), &rec) == 1);
    assert(zc_zw_get_name_slice(&view, &rec, &name, &name_len) == 1);
    assert(name_len == 4u && memcmp(name, "leaf", 4u) == 0);

    assert(zc_zw_find_by_vaddr(&view, UINT64_C(0x0FFF), &rec) == 0);
    assert(zc_zw_find_by_vaddr(&view, UINT64_C(0x1001), &rec) == 0);
    assert(zc_zw_find_by_vaddr(&view, UINT64_C(0x3001), &rec) == 0);
    assert(zc_zw_find_by_vaddr(&view, UINT64_C(0xFFFFFFFFFFFFFFFF), &rec) == 0);

    /* One-call queries */
    assert(zc_zw_query_onecall(&view, UINT64_C(0x1000), &res) == 1);
    assert(res.caller_count == 0u);
    assert(res.callee_count == 2u);
    assert(res.direct_read_prov_count == 1u);
    assert(res.inferred_prov_count == 0u);

    assert(zc_zw_query_onecall(&view, UINT64_C(0x2000), &res) == 1);
    assert(res.caller_count == 1u);
    assert(res.callee_count == 1u);
    assert(res.direct_read_prov_count == 1u);
    assert(res.inferred_prov_count == 1u);

    assert(zc_zw_query_onecall(&view, UINT64_C(0x3000), &res) == 1);
    assert(res.caller_count == 2u);
    assert(res.callee_count == 0u);
    assert(res.direct_read_prov_count == 0u);
    assert(res.inferred_prov_count == 1u);

    assert(zc_zw_query_onecall(&view, UINT64_C(0x4000), &res) == 0);
}

static void test_empty_store(void) {
    uint8_t buf[ZC_ZW_HEADER_SIZE];
    ZcZwHeader hdr;
    ZcZwView view;
    ZcZwFuncRec rec;

    memset(&hdr, 0, sizeof(hdr));
    hdr.magic      = ZC_ZW_MAGIC;
    hdr.version    = ZC_ZW_VERSION;
    hdr.arch       = ZC_ZW_ARCH_AARCH64;
    hdr.total_size = ZC_ZW_HEADER_SIZE;
    memcpy(buf, &hdr, sizeof(hdr));
    assert(zc_zw_finalize_crc(buf, sizeof(buf)) == 1);

    assert(zc_zw_validate(buf, sizeof(buf), &view) == ZC_ZW_OK);
    assert(zc_zw_find_by_vaddr(&view, UINT64_C(0x1000), &rec) == 0);

    /* Non-zero offset for empty section must be rejected */
    hdr.funcs_off = ZC_ZW_HEADER_SIZE;
    memcpy(buf, &hdr, sizeof(hdr));
    assert(zc_zw_finalize_crc(buf, sizeof(buf)) == 1);
    assert(zc_zw_validate(buf, sizeof(buf), &view) == ZC_ZW_ERR_SECTION_EMPTY_OFF);
}

static void test_rejections(void) {
    static uint8_t base[1024];
    static uint8_t mut[1024];
    size_t len = build_sample_store(base, sizeof(base));
    ZcZwView view;
    ZcZwHeader hdr;
    ZcZwFuncRec fn;
    ZcZwProvenance pr;
    ZcZwXref xr;

    /* 1. Corrupted CRC */
    memcpy(mut, base, len);
    mut[len - 1u] ^= 0xFFu;
    assert(zc_zw_validate(mut, len, &view) == ZC_ZW_ERR_BAD_CRC);

    /* 2. Overlapping sections (provs_off overlaps funcs) */
    memcpy(mut, base, len);
    memcpy(&hdr, mut, sizeof(hdr));
    hdr.provs_off = hdr.funcs_off + 32u;
    memcpy(mut, &hdr, sizeof(hdr));
    assert(zc_zw_finalize_crc(mut, len) == 1);
    assert(zc_zw_validate(mut, len, &view) == ZC_ZW_ERR_SECTION_OVERLAP);

    /* 3. Unsorted vaddr */
    memcpy(mut, base, len);
    memcpy(&hdr, mut, sizeof(hdr));
    memcpy(&fn, mut + hdr.funcs_off + ZC_ZW_FUNC_SIZE, sizeof(fn));
    fn.vaddr = UINT64_C(0x1000); /* duplicate of fns[0] */
    memcpy(mut + hdr.funcs_off + ZC_ZW_FUNC_SIZE, &fn, sizeof(fn));
    assert(zc_zw_finalize_crc(mut, len) == 1);
    assert(zc_zw_validate(mut, len, &view) == ZC_ZW_ERR_UNSORTED_VADDR);

    /* 4. Missing NUL-termination in strtab */
    memcpy(mut, base, len);
    memcpy(&hdr, mut, sizeof(hdr));
    mut[hdr.strtab_off + 4u] = 'X';
    assert(zc_zw_finalize_crc(mut, len) == 1);
    assert(zc_zw_validate(mut, len, &view) == ZC_ZW_ERR_BAD_NAME_NUL);

    /* 5. Unknown header flags */
    memcpy(mut, base, len);
    memcpy(&hdr, mut, sizeof(hdr));
    hdr.flags |= UINT32_C(1u << 7);
    memcpy(mut, &hdr, sizeof(hdr));
    assert(zc_zw_finalize_crc(mut, len) == 1);
    assert(zc_zw_validate(mut, len, &view) == ZC_ZW_ERR_BAD_FLAGS);

    /* 6. Unknown arch enum */
    memcpy(mut, base, len);
    memcpy(&hdr, mut, sizeof(hdr));
    hdr.arch = 99u;
    memcpy(mut, &hdr, sizeof(hdr));
    assert(zc_zw_finalize_crc(mut, len) == 1);
    assert(zc_zw_validate(mut, len, &view) == ZC_ZW_ERR_BAD_ARCH);

    /* 7. Unknown func status enum */
    memcpy(mut, base, len);
    memcpy(&hdr, mut, sizeof(hdr));
    memcpy(&fn, mut + hdr.funcs_off, sizeof(fn));
    fn.status = 42u;
    memcpy(mut + hdr.funcs_off, &fn, sizeof(fn));
    assert(zc_zw_finalize_crc(mut, len) == 1);
    assert(zc_zw_validate(mut, len, &view) == ZC_ZW_ERR_BAD_FUNC_ENUM);

    /* 8. Unknown func effect mask bit */
    memcpy(mut, base, len);
    memcpy(&hdr, mut, sizeof(hdr));
    memcpy(&fn, mut + hdr.funcs_off, sizeof(fn));
    fn.effect_mask = (uint16_t)(1u << 12);
    memcpy(mut + hdr.funcs_off, &fn, sizeof(fn));
    assert(zc_zw_finalize_crc(mut, len) == 1);
    assert(zc_zw_validate(mut, len, &view) == ZC_ZW_ERR_BAD_FUNC_ENUM);

    /* 9. Unknown provenance evidence enum */
    memcpy(mut, base, len);
    memcpy(&hdr, mut, sizeof(hdr));
    memcpy(&pr, mut + hdr.provs_off, sizeof(pr));
    pr.evidence = 9u;
    memcpy(mut + hdr.provs_off, &pr, sizeof(pr));
    assert(zc_zw_finalize_crc(mut, len) == 1);
    assert(zc_zw_validate(mut, len, &view) == ZC_ZW_ERR_BAD_PROV_ENUM);

    /* 10. Unknown xref kind enum */
    memcpy(mut, base, len);
    memcpy(&hdr, mut, sizeof(hdr));
    memcpy(&xr, mut + hdr.xrefs_off, sizeof(xr));
    xr.kind = 99u;
    memcpy(mut + hdr.xrefs_off, &xr, sizeof(xr));
    assert(zc_zw_finalize_crc(mut, len) == 1);
    assert(zc_zw_validate(mut, len, &view) == ZC_ZW_ERR_BAD_XREF_ENUM);
}

#define BENCH_NFUNCS   10000u
#define BENCH_NLOOKUPS 100000u
#define BENCH_STR_SZ   16u
#define BENCH_BUF_SIZE (ZC_ZW_HEADER_SIZE + BENCH_NFUNCS * ZC_ZW_FUNC_SIZE + \
                        BENCH_NFUNCS * BENCH_STR_SZ + 64u)

static uint8_t g_bench_buf[BENCH_BUF_SIZE];

static void run_benchmark(void) {
    const uint32_t funcs_off  = ZC_ZW_HEADER_SIZE;
    const uint32_t strtab_off = align8(funcs_off + BENCH_NFUNCS * ZC_ZW_FUNC_SIZE);
    const uint32_t strtab_sz  = BENCH_NFUNCS * BENCH_STR_SZ;
    const uint32_t total_sz   = align8(strtab_off + strtab_sz);
    ZcZwHeader hdr;
    ZcZwView view;
    uint32_t i;
    uint32_t rng = UINT32_C(0x12345678);
    uint64_t sink = UINT64_C(0);
    struct timespec t0, t1;
    uint64_t ns;
    uint64_t ns_per_lookup_x100;

    assert(total_sz <= sizeof(g_bench_buf));
    memset(g_bench_buf, 0, total_sz);

    memset(&hdr, 0, sizeof(hdr));
    hdr.magic       = ZC_ZW_MAGIC;
    hdr.version     = ZC_ZW_VERSION;
    hdr.arch        = ZC_ZW_ARCH_X86_64;
    hdr.total_size  = total_sz;
    hdr.func_count  = BENCH_NFUNCS;
    hdr.funcs_off   = funcs_off;
    hdr.strtab_off  = strtab_off;
    hdr.strtab_size = strtab_sz;
    memcpy(g_bench_buf, &hdr, sizeof(hdr));

    for (i = 0u; i < BENCH_NFUNCS; ++i) {
        ZcZwFuncRec fn;
        char name_buf[BENCH_STR_SZ];
        int n;
        memset(name_buf, 0, sizeof(name_buf));
        n = snprintf(name_buf, sizeof(name_buf), "fn_%05u", i);
        assert(n > 0 && (uint32_t)n < BENCH_STR_SZ);
        memcpy(g_bench_buf + strtab_off + i * BENCH_STR_SZ, name_buf, BENCH_STR_SZ);

        fn.vaddr       = UINT64_C(0x400000) + (uint64_t)i * UINT64_C(0x40);
        fn.size_bytes  = 0x40u;
        fn.name_off    = i * BENCH_STR_SZ;
        fn.name_len    = (uint32_t)n;
        fn.status      = ZC_ZW_FUNC_COMPLETE;
        fn.effect_mask = ZC_ZW_EFF_PURE;
        fn.sig_hash64  = UINT64_C(0x9E3779B97F4A7C15) * (uint64_t)(i + 1u);
        memcpy(g_bench_buf + funcs_off + i * ZC_ZW_FUNC_SIZE, &fn, sizeof(fn));
    }

    assert(zc_zw_finalize_crc(g_bench_buf, total_sz) == 1);
    assert(zc_zw_validate(g_bench_buf, total_sz, &view) == ZC_ZW_OK);

    assert(clock_gettime(CLOCK_MONOTONIC, &t0) == 0);
    for (i = 0u; i < BENCH_NLOOKUPS; ++i) {
        uint32_t idx;
        uint64_t target;
        ZcZwFuncRec rec;
        rng ^= rng << 13u;
        rng ^= rng >> 17u;
        rng ^= rng << 5u;
        idx = rng % BENCH_NFUNCS;
        target = UINT64_C(0x400000) + (uint64_t)idx * UINT64_C(0x40);
        if (zc_zw_find_by_vaddr(&view, target, &rec)) {
            sink ^= rec.sig_hash64;
        } else {
            assert(0 && "expected hit in benchmark");
        }
    }
    assert(clock_gettime(CLOCK_MONOTONIC, &t1) == 0);

    ns = (uint64_t)(t1.tv_sec - t0.tv_sec) * UINT64_C(1000000000) +
         (uint64_t)(t1.tv_nsec - t0.tv_nsec);
    ns_per_lookup_x100 = (ns * UINT64_C(100)) / (uint64_t)BENCH_NLOOKUPS;
    printf("[BENCH] funcs=%u lookups=%u total_ns=%llu ns_per_lookup=%llu.%02llu sink=0x%016llx\n",
           BENCH_NFUNCS,
           BENCH_NLOOKUPS,
           (unsigned long long)ns,
           (unsigned long long)(ns_per_lookup_x100 / UINT64_C(100)),
           (unsigned long long)(ns_per_lookup_x100 % UINT64_C(100)),
           (unsigned long long)sink);
}

int main(void) {
    test_valid_and_queries();
    test_empty_store();
    test_rejections();
    printf("[PASS] zc_zword_store unit tests passed (valid, empty, lookups, one-call, 10 rejection paths)\n");
    run_benchmark();
    return 0;
}
