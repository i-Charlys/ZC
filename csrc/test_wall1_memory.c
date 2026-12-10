/*
 * ZC 5.1 — Wall 1 Runtime Verification & Honest Benchmark Suite
 *          (`csrc/test_wall1_memory.c`)
 *
 * Tests & benchmarks:
 *   1. Multi-OS NUMA/CPU Topology Discovery + Pinning + Parallel First-Touch
 *   2. Fixed-Capacity (CAP=256) Chase-Lev Work-Stealing Deque (single + concurrent)
 *   3. 2-Level Bit-Exact NUMA Monoid Reduction across P = 1, 2, 4, 8 (and 16)
 *   4. Chase-Lev Work-Stealing Irregular `par for` vs Static Chunks (parity + speedup)
 *   5. AMAC (K=16) vs Scalar `ZcSwissMap` Lookups (16K & 256K; parity + speedup)
 *   6. AMAC (K=16) vs Scalar `ZcCsrGraph` Relaxation + Gather (16K & 256K; parity + speedup)
 *   7. 2D Morton Z-Order Bijection, Dilated Neighbors, Tiled & Morton-Hybrid 2D Stencil/Transpose
 *
 * Strictly ISO C11, multi-OS portable (Linux, macOS, Windows MSVC/MinGW),
 * zero C heap allocations (uses stack + `ZcVmemRegion` virtual memory).
 */

#if defined(__linux__) && !defined(_GNU_SOURCE)
#  define _GNU_SOURCE
#elif defined(__APPLE__) && !defined(_DARWIN_C_SOURCE)
#  define _DARWIN_C_SOURCE
#elif !defined(_WIN32) && !defined(_DEFAULT_SOURCE) && !defined(_GNU_SOURCE)
#  define _DEFAULT_SOURCE
#endif

#include "zcvid_numa_pool.h"
#include "zcvid_amac.h"
#include "zcvid_morton_tile.h"

#include <inttypes.h>
#include <stdio.h>
#include <time.h>

#define ZC_WALL1_ASSERT(cond, msg)                                             \
    do {                                                                       \
        if (!(cond)) {                                                         \
            fprintf(stderr, "FAIL [%s:%d]: %s\n", __FILE__, __LINE__, (msg));  \
            return 1;                                                          \
        }                                                                      \
    } while (0)

static uint64_t wall1_now_ns(void) {
#if defined(_WIN32)
    LARGE_INTEGER freq, cnt;
    QueryPerformanceFrequency(&freq);
    QueryPerformanceCounter(&cnt);
    return (uint64_t)((cnt.QuadPart * UINT64_C(1000000000)) / (uint64_t)freq.QuadPart);
#else
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) {
        return 0u;
    }
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
#endif
}

static uint64_t wall1_splitmix64(uint64_t *state) {
    uint64_t z = (*state += UINT64_C(0x9E3779B97F4A7C15));
    z = (z ^ (z >> 30u)) * UINT64_C(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27u)) * UINT64_C(0x94D049BB133111EB);
    return z ^ (z >> 31u);
}

/* ============================================================================
 * Test 1: NUMA/CPU Topology Discovery, Cacheline Alignment & First-Touch
 * ============================================================================ */

static int test_topology_and_first_touch(void) {
    ZcCpuTopology topo;
    zc_numa_discover_topology(&topo);

    ZC_WALL1_ASSERT(topo.logical_cpus >= 1u, "logical_cpus >= 1");
    ZC_WALL1_ASSERT(topo.effective_cpus >= 1u && topo.effective_cpus <= ZC_NUMA_MAX_THREADS,
                    "effective_cpus in [1, ZC_NUMA_MAX_THREADS]");
    ZC_WALL1_ASSERT(topo.numa_nodes >= 1u && topo.numa_nodes <= ZC_NUMA_MAX_NODES,
                    "numa_nodes in [1, ZC_NUMA_MAX_NODES]");
    ZC_WALL1_ASSERT(zc_numa_mask_count(topo.cpu_mask) >= 1u, "cpu_mask has >= 1 CPU");
    ZC_WALL1_ASSERT(sizeof(ZcNumaPool) < 16384u, "ZcNumaPool has zero 512-thread .bss bloat");
    ZC_WALL1_ASSERT(sizeof(ZcCpuTopology) < 8192u, "ZcCpuTopology stays compact (< 8 KiB)");
    ZC_WALL1_ASSERT(topo.cacheline_bytes >= 32u && topo.cacheline_bytes <= 256u,
                    "cacheline_bytes valid");
    ZC_WALL1_ASSERT(topo.page_size_bytes >= 4096u, "page_size_bytes >= 4096");
    ZC_WALL1_ASSERT((topo.page_size_bytes & (topo.page_size_bytes - 1u)) == 0u,
                    "page_size_bytes power of 2");
#if defined(__aarch64__) || defined(_M_ARM64) || defined(__APPLE__)
    ZC_WALL1_ASSERT(ZC_NUMA_CACHELINE == 128, "ARM64/Apple 128B cacheline align");
#else
    ZC_WALL1_ASSERT(ZC_NUMA_CACHELINE == 64, "x86 64B cacheline align");
#endif

    uint32_t cur_cpu = 0u, cur_node = 0u;
    zc_numa_current_cpu_and_node(&cur_cpu, &cur_node);
    (void)cur_cpu;
    (void)cur_node;

    /* Parallel NUMA first-touch over a 2 MiB VmemRegion */
    ZcVmemRegion reg;
    memset(&reg, 0, sizeof(reg));
    size_t bytes = (size_t)(2u * 1024u * 1024u);
    ZC_WALL1_ASSERT(zc_vmem_reserve(&reg, bytes, 0u) == ZC_VMEM_OK, "vmem reserve 2M");
    ZC_WALL1_ASSERT(zc_vmem_ensure_committed(&reg, bytes) == ZC_VMEM_OK, "vmem commit 2M");
    zc_numa_first_touch_par(reg.base, bytes, topo.effective_cpus);
    for (size_t off = 0u; off < bytes; off += (size_t)topo.page_size_bytes) {
        ZC_WALL1_ASSERT(reg.base[off] == 0u, "first-touch zero page byte");
    }
    ZC_WALL1_ASSERT(zc_vmem_release(&reg) == ZC_VMEM_OK, "vmem release 2M");

    printf("[PASS] Test 1: Topology (logical=%u, eff=%u, nodes=%u, p_cores=%u, cl=%uB, align=%uB, page=%uB)\n",
           topo.logical_cpus, topo.effective_cpus, topo.numa_nodes, topo.physical_p_cores,
           topo.cacheline_bytes, (unsigned)ZC_NUMA_CACHELINE, topo.page_size_bytes);
    return 0;
}

/* ============================================================================
 * Test 2: Chase-Lev Fixed-Capacity Deque (Sequential + Overflow + Steal)
 * ============================================================================ */

static int test_chase_lev_deque(void) {
    ZcChaseLevDeque dq;
    zc_deque_init(&dq);

    /* Fill up to exact CAP = 256 */
    for (int64_t i = 0; i < (int64_t)ZC_NUMA_DEQUE_CAP; ++i) {
        ZcWorkTask t = { i, i + 1 };
        ZC_WALL1_ASSERT(zc_deque_push(&dq, t), "push within CAP=256");
    }
    /* 257th push MUST gracefully return false without overwriting ring */
    ZcWorkTask extra = { 9999, 10000 };
    ZC_WALL1_ASSERT(!zc_deque_push(&dq, extra), "overflow returns false");
    ZC_WALL1_ASSERT(zc_deque_approx_size(&dq) == (int64_t)ZC_NUMA_DEQUE_CAP, "size == 256");

    /* FIFO steal from top: 0..63 */
    for (int64_t i = 0; i < 64; ++i) {
        ZcWorkTask got = { -1, -1 };
        ZC_WALL1_ASSERT(zc_deque_steal(&dq, &got) == 1, "steal FIFO");
        ZC_WALL1_ASSERT(got.lo == i && got.hi == i + 1, "steal exact order");
    }
    /* LIFO pop from bottom: 255 down to 64 */
    for (int64_t i = (int64_t)ZC_NUMA_DEQUE_CAP - 1; i >= 64; --i) {
        ZcWorkTask got = { -1, -1 };
        ZC_WALL1_ASSERT(zc_deque_pop(&dq, &got), "pop LIFO");
        ZC_WALL1_ASSERT(got.lo == i && got.hi == i + 1, "pop exact order");
    }
    ZcWorkTask empty_t = { 0, 0 };
    ZC_WALL1_ASSERT(!zc_deque_pop(&dq, &empty_t), "pop on empty == false");
    ZC_WALL1_ASSERT(zc_deque_steal(&dq, &empty_t) == 0, "steal on empty == 0");

    /* Wrap-around stress over 2000 cycles (proves modulo CAP wrap safety) */
    for (int64_t cycle = 0; cycle < 2000; ++cycle) {
        ZcWorkTask a = { cycle * 2, cycle * 2 + 1 };
        ZcWorkTask b = { cycle * 2 + 1, cycle * 2 + 2 };
        ZC_WALL1_ASSERT(zc_deque_push(&dq, a), "wrap push a");
        ZC_WALL1_ASSERT(zc_deque_push(&dq, b), "wrap push b");
        ZcWorkTask s = { 0, 0 }, p = { 0, 0 };
        ZC_WALL1_ASSERT(zc_deque_steal(&dq, &s) == 1 && s.lo == a.lo, "wrap steal a");
        ZC_WALL1_ASSERT(zc_deque_pop(&dq, &p) && p.lo == b.lo, "wrap pop b");
    }

    printf("[PASS] Test 2: Chase-Lev fixed-cap (CAP=%u) LIFO/FIFO/overflow/wrap verified\n",
           (unsigned)ZC_NUMA_DEQUE_CAP);
    return 0;
}

/* ============================================================================
 * Test 3: 2-Level Bit-Exact NUMA Monoid Reduction across P = 1, 2, 4, 8, 16
 * ============================================================================ */

typedef struct {
    const int64_t *arr;
    uint32_t       op;
} RedI64TestCtx;

static int64_t red_i64_chunk(int64_t lo, int64_t hi, uint32_t wid, void *ctx) {
    (void)wid;
    const RedI64TestCtx *c = (const RedI64TestCtx *)ctx;
    int64_t acc = zc_numa_monoid_ident_i64(c->op);
    for (int64_t i = lo; i < hi; ++i) {
        acc = zc_numa_monoid_combine_i64(c->op, acc, c->arr[i]);
    }
    return acc;
}

typedef struct {
    const uint64_t *arr;
    uint32_t        op;
} RedU64TestCtx;

static uint64_t red_u64_chunk(int64_t lo, int64_t hi, uint32_t wid, void *ctx) {
    (void)wid;
    const RedU64TestCtx *c = (const RedU64TestCtx *)ctx;
    uint64_t acc = zc_numa_monoid_ident_u64(c->op);
    for (int64_t i = lo; i < hi; ++i) {
        acc = zc_numa_monoid_combine_u64(c->op, acc, c->arr[i]);
    }
    return acc;
}

static int test_numa_bit_exact_reduction(void) {
    const int64_t N = 131077; /* prime length to stress uneven chunk splits! */
    ZcVmemRegion ri, ru;
    memset(&ri, 0, sizeof(ri));
    memset(&ru, 0, sizeof(ru));
    size_t bi = (size_t)N * sizeof(int64_t);
    size_t bu = (size_t)N * sizeof(uint64_t);
    ZC_WALL1_ASSERT(zc_vmem_reserve(&ri, bi, 0u) == ZC_VMEM_OK &&
                    zc_vmem_ensure_committed(&ri, bi) == ZC_VMEM_OK, "ri alloc");
    ZC_WALL1_ASSERT(zc_vmem_reserve(&ru, bu, 0u) == ZC_VMEM_OK &&
                    zc_vmem_ensure_committed(&ru, bu) == ZC_VMEM_OK, "ru alloc");

    int64_t  *ai = (int64_t *)ri.base;
    uint64_t *au = (uint64_t *)ru.base;
    uint64_t rng = UINT64_C(0x123456789ABCDEF0);
    for (int64_t i = 0; i < N; ++i) {
        uint64_t v = wall1_splitmix64(&rng);
        /* Keep odd factors for MUL so product stays non-trivial mod 2^64 */
        au[i] = v | UINT64_C(1);
        int64_t sv = 0;
        uint64_t uv = (v & UINT64_C(0xFFFFFFFF)) - UINT64_C(0x80000000);
        memcpy(&sv, &uv, sizeof(sv));
        ai[i] = sv | 1;
    }

    static const uint32_t ops[5] = {
        ZC_NUMA_REDUCE_ADD, ZC_NUMA_REDUCE_MUL,
        ZC_NUMA_REDUCE_MIN, ZC_NUMA_REDUCE_MAX, ZC_NUMA_REDUCE_XOR
    };
    static const uint32_t p_vals[5] = { 1u, 2u, 4u, 8u, 16u };

    for (size_t oi = 0u; oi < 5u; ++oi) {
        uint32_t op = ops[oi];
        RedI64TestCtx ci = { ai, op };
        RedU64TestCtx cu = { au, op };
        int64_t  ref_i = red_i64_chunk(0, N, 0u, &ci);
        uint64_t ref_u = red_u64_chunk(0, N, 0u, &cu);

        for (size_t pi = 0u; pi < 5u; ++pi) {
            uint32_t p = p_vals[pi];
            int64_t  got_i = zc_numa_par_reduce_i64(0, N, 64, p, op, red_i64_chunk, &ci);
            uint64_t got_u = zc_numa_par_reduce_u64(0, N, 64, p, op, red_u64_chunk, &cu);
            ZC_WALL1_ASSERT(got_i == ref_i, "bit-exact i64 NUMA reduction");
            ZC_WALL1_ASSERT(got_u == ref_u, "bit-exact u64 NUMA reduction");
        }
    }

    ZC_WALL1_ASSERT(zc_vmem_release(&ri) == ZC_VMEM_OK, "ri release");
    ZC_WALL1_ASSERT(zc_vmem_release(&ru) == ZC_VMEM_OK, "ru release");
    printf("[PASS] Test 3: 2-level bit-exact NUMA reduction (ADD/MUL/MIN/MAX/XOR) identical across P=1,2,4,8,16\n");
    return 0;
}

/* ============================================================================
 * Test 4: Chase-Lev Work-Stealing Irregular `par for` vs Static Chunks
 * ============================================================================ */

typedef struct {
    uint64_t *out;
    uint32_t  heavy_iters;
    int64_t   n;
} IrregularCtx;

static void irregular_worker(
    int64_t lo, int64_t hi, uint32_t wid, uint32_t node, void *ctx
) {
    (void)wid;
    (void)node;
    IrregularCtx *ic = (IrregularCtx *)ctx;
    int64_t heavy_start = (ic->n * 3) / 4; /* Last 25% holds 96% of total work! */
    for (int64_t i = lo; i < hi; ++i) {
        uint32_t reps = (i >= heavy_start) ? ic->heavy_iters : 4u;
        uint64_t x = (uint64_t)i * UINT64_C(6364136223846793005) + UINT64_C(1442695040888963407);
        for (uint32_t r = 0u; r < reps; ++r) {
            x ^= x >> 12u;
            x ^= x << 25u;
            x ^= x >> 27u;
            x *= UINT64_C(2685821657736338717);
        }
        ic->out[i] = x;
    }
}

static int test_irregular_steal_vs_static(void) {
#ifdef ZC_WALL1_FAST_SAN
    const int64_t N = 4096;
    const uint32_t HEAVY = 128u;
    const int REPS = 2;
#else
    const int64_t N = 16384;
    const uint32_t HEAVY = 2000u;
    const int REPS = 5;
#endif
    ZcCpuTopology topo;
    zc_numa_discover_topology(&topo);
    uint32_t threads = (topo.effective_cpus > 8u) ? 8u : topo.effective_cpus;

    ZcVmemRegion r_st, r_ws;
    memset(&r_st, 0, sizeof(r_st));
    memset(&r_ws, 0, sizeof(r_ws));
    size_t bytes = (size_t)N * sizeof(uint64_t);
    ZC_WALL1_ASSERT(zc_vmem_reserve(&r_st, bytes, 0u) == ZC_VMEM_OK &&
                    zc_vmem_ensure_committed(&r_st, bytes) == ZC_VMEM_OK, "r_st");
    ZC_WALL1_ASSERT(zc_vmem_reserve(&r_ws, bytes, 0u) == ZC_VMEM_OK &&
                    zc_vmem_ensure_committed(&r_ws, bytes) == ZC_VMEM_OK, "r_ws");

    uint64_t *out_st = (uint64_t *)r_st.base;
    uint64_t *out_ws = (uint64_t *)r_ws.base;
    IrregularCtx c_st = { out_st, HEAVY, N };
    IrregularCtx c_ws = { out_ws, HEAVY, N };

    /* Warmup */
    zc_numa_par_for(0, N, 32, threads, ZC_NUMA_SCHED_NUMA, irregular_worker, &c_st);
    zc_numa_par_for(0, N, 32, threads, ZC_NUMA_SCHED_STEAL, irregular_worker, &c_ws);
    for (int64_t i = 0; i < N; ++i) {
        ZC_WALL1_ASSERT(out_st[i] == out_ws[i], "steal vs static bit-exact output");
    }

    uint64_t t0 = wall1_now_ns();
    for (int r = 0; r < REPS; ++r) {
        zc_numa_par_for(0, N, 32, threads, ZC_NUMA_SCHED_NUMA, irregular_worker, &c_st);
    }
    uint64_t dt_static = wall1_now_ns() - t0;

    uint64_t t1 = wall1_now_ns();
    for (int r = 0; r < REPS; ++r) {
        zc_numa_par_for(0, N, 32, threads, ZC_NUMA_SCHED_STEAL, irregular_worker, &c_ws);
    }
    uint64_t dt_steal = wall1_now_ns() - t1;

    uint64_t sp_x100 = (dt_steal > 0u) ? ((dt_static * UINT64_C(100)) / dt_steal) : UINT64_C(100);
    printf("[PASS] Test 4: Irregular par for (N=%" PRId64 ", P=%u) static=%" PRIu64 " us vs steal=%" PRIu64 " us (%" PRIu64 ".%02" PRIu64 "x)\n",
           N, threads, dt_static / 1000u, dt_steal / 1000u, sp_x100 / 100u, sp_x100 % 100u);
    printf("BENCH|irregular_par_for_P%u|static_us=%" PRIu64 "|steal_us=%" PRIu64 "|speedup=%" PRIu64 ".%02" PRIu64 "x\n",
           threads, dt_static / 1000u, dt_steal / 1000u, sp_x100 / 100u, sp_x100 % 100u);

    ZC_WALL1_ASSERT(zc_vmem_release(&r_st) == ZC_VMEM_OK, "r_st rel");
    ZC_WALL1_ASSERT(zc_vmem_release(&r_ws) == ZC_VMEM_OK, "r_ws rel");
    return 0;
}

/* ============================================================================
 * Test 5: AMAC (K=16) vs Scalar `ZcSwissMap` Lookup (16K & 256K)
 * ============================================================================ */

static int bench_smap_size(size_t entries, size_t queries, const char *tag) {
    ZcSwissMap m;
    ZC_WALL1_ASSERT(zc_smap_init(&m, entries * 2u) == ZC_VMEM_OK, "smap init");

    uint64_t rng = UINT64_C(0xCAFEBABE00000001) ^ (uint64_t)entries;
    for (size_t i = 0u; i < entries; ++i) {
        uint64_t k = (uint64_t)i * UINT64_C(2654435761) + UINT64_C(17);
        uint64_t v = k ^ UINT64_C(0x55AA55AA11223344);
        ZC_WALL1_ASSERT(zc_smap_put(&m, k, v) == ZC_VMEM_OK, "smap put");
    }
    /* Delete 10% to exercise tombstone probing paths in AMAC FSM */
    for (size_t i = 0u; i < entries / 10u; ++i) {
        uint64_t k = (uint64_t)(i * 10u) * UINT64_C(2654435761) + UINT64_C(17);
        ZC_WALL1_ASSERT(zc_smap_del(&m, k) == ZC_VMEM_OK, "smap del");
    }

    ZcVmemRegion rk, rv1, rv2, rf1, rf2;
    memset(&rk, 0, sizeof(rk));
    memset(&rv1, 0, sizeof(rv1));
    memset(&rv2, 0, sizeof(rv2));
    memset(&rf1, 0, sizeof(rf1));
    memset(&rf2, 0, sizeof(rf2));

    size_t bk = queries * sizeof(uint64_t);
    size_t bf = queries * sizeof(uint8_t);
    ZC_WALL1_ASSERT(zc_vmem_reserve(&rk, bk, 0u) == ZC_VMEM_OK && zc_vmem_ensure_committed(&rk, bk) == ZC_VMEM_OK, "rk");
    ZC_WALL1_ASSERT(zc_vmem_reserve(&rv1, bk, 0u) == ZC_VMEM_OK && zc_vmem_ensure_committed(&rv1, bk) == ZC_VMEM_OK, "rv1");
    ZC_WALL1_ASSERT(zc_vmem_reserve(&rv2, bk, 0u) == ZC_VMEM_OK && zc_vmem_ensure_committed(&rv2, bk) == ZC_VMEM_OK, "rv2");
    ZC_WALL1_ASSERT(zc_vmem_reserve(&rf1, bf, 0u) == ZC_VMEM_OK && zc_vmem_ensure_committed(&rf1, bf) == ZC_VMEM_OK, "rf1");
    ZC_WALL1_ASSERT(zc_vmem_reserve(&rf2, bf, 0u) == ZC_VMEM_OK && zc_vmem_ensure_committed(&rf2, bf) == ZC_VMEM_OK, "rf2");

    uint64_t *keys   = (uint64_t *)rk.base;
    uint64_t *v_sc   = (uint64_t *)rv1.base;
    uint64_t *v_amac = (uint64_t *)rv2.base;
    uint8_t  *f_sc   = rf1.base;
    uint8_t  *f_amac = rf2.base;

    /* Mix 75% present/tombstone random keys + 25% completely absent keys */
    for (size_t i = 0u; i < queries; ++i) {
        uint64_t r = wall1_splitmix64(&rng);
        if ((r & 3u) == 0u) {
            keys[i] = r | UINT64_C(0x8000000000000000);
        } else {
            size_t idx = (size_t)(r % (uint64_t)entries);
            keys[i] = (uint64_t)idx * UINT64_C(2654435761) + UINT64_C(17);
        }
    }

    /* Scalar reference */
    uint64_t t0 = wall1_now_ns();
    for (size_t i = 0u; i < queries; ++i) {
        uint64_t v = 0u;
        if (zc_smap_get(&m, keys[i], &v) == ZC_VMEM_OK) {
            v_sc[i] = v;
            f_sc[i] = 1u;
        } else {
            v_sc[i] = 0u;
            f_sc[i] = 0u;
        }
    }
    uint64_t dt_scalar = wall1_now_ns() - t0;

    /* Force AMAC K=16 to verify FSM correctness & measure latency hiding */
    uint64_t t1 = wall1_now_ns();
    ZC_WALL1_ASSERT(zc_smap_get_batch_amac_k(&m, keys, v_amac, f_amac, queries, ZC_AMAC_K, true) == ZC_VMEM_OK,
                    "smap amac");
    uint64_t dt_amac = wall1_now_ns() - t1;

    for (size_t i = 0u; i < queries; ++i) {
        ZC_WALL1_ASSERT(f_sc[i] == f_amac[i], "smap AMAC found parity");
        ZC_WALL1_ASSERT(v_sc[i] == v_amac[i], "smap AMAC value parity");
    }

    /* Also verify default auto-bypass API + small edge cases (0, 1, 5 keys) */
    uint64_t edge_v[5] = { 0 };
    uint8_t  edge_f[5] = { 0 };
    ZC_WALL1_ASSERT(zc_smap_get_batch_amac(&m, keys, edge_v, edge_f, 0u) == ZC_VMEM_OK, "edge 0");
    ZC_WALL1_ASSERT(zc_smap_get_batch_amac(&m, keys, edge_v, edge_f, 5u) == ZC_VMEM_OK, "edge 5");
    for (size_t i = 0u; i < 5u; ++i) {
        ZC_WALL1_ASSERT(edge_f[i] == f_sc[i] && edge_v[i] == v_sc[i], "edge 5 parity");
    }

    uint64_t sp_x100 = (dt_amac > 0u) ? ((dt_scalar * UINT64_C(100)) / dt_amac) : UINT64_C(100);
    printf("[PASS] Test 5 (%s): ZcSwissMap (%zu entries, %zu queries) scalar=%" PRIu64 " us vs AMAC(K=16)=%" PRIu64 " us (%" PRIu64 ".%02" PRIu64 "x)\n",
           tag, entries, queries, dt_scalar / 1000u, dt_amac / 1000u, sp_x100 / 100u, sp_x100 % 100u);
    printf("BENCH|smap_%s|scalar_us=%" PRIu64 "|amac_us=%" PRIu64 "|speedup=%" PRIu64 ".%02" PRIu64 "x\n",
           tag, dt_scalar / 1000u, dt_amac / 1000u, sp_x100 / 100u, sp_x100 % 100u);

    ZC_WALL1_ASSERT(zc_vmem_release(&rk) == ZC_VMEM_OK, "rk rel");
    ZC_WALL1_ASSERT(zc_vmem_release(&rv1) == ZC_VMEM_OK, "rv1 rel");
    ZC_WALL1_ASSERT(zc_vmem_release(&rv2) == ZC_VMEM_OK, "rv2 rel");
    ZC_WALL1_ASSERT(zc_vmem_release(&rf1) == ZC_VMEM_OK, "rf1 rel");
    ZC_WALL1_ASSERT(zc_vmem_release(&rf2) == ZC_VMEM_OK, "rf2 rel");
    ZC_WALL1_ASSERT(zc_smap_destroy(&m) == ZC_VMEM_OK, "smap destroy");
    return 0;
}

static int test_amac_smap(void) {
#ifdef ZC_WALL1_FAST_SAN
    if (bench_smap_size(16384u, 32768u, "16K") != 0) return 1;
    if (bench_smap_size(65536u, 32768u, "64K_san") != 0) return 1;
#else
    if (bench_smap_size(16384u, 262144u, "16K") != 0) return 1;
    if (bench_smap_size(262144u, 524288u, "256K") != 0) return 1;
    if (bench_smap_size(4194304u, 1048576u, "4M_DRAM") != 0) return 1;
#endif
    return 0;
}

/* ============================================================================
 * Test 6: AMAC (K=16) vs Scalar `ZcCsrGraph` Tropical Relax + Indirect Gather
 * ============================================================================ */

static int bench_csr_size(uint32_t num_v, uint32_t deg, const char *tag) {
    size_t max_e = (size_t)num_v * (size_t)deg;
    ZcCsrGraph g;
    ZC_WALL1_ASSERT(zc_csr_init(&g, num_v, max_e, 0u) == ZC_VMEM_OK, "csr init");

    uint64_t rng = UINT64_C(0xDEADBEEF10203040) ^ (uint64_t)num_v;
    for (uint32_t u = 0u; u < num_v; ++u) {
        for (uint32_t k = 0u; k < deg; ++k) {
            uint64_t r = wall1_splitmix64(&rng);
            uint32_t v = (uint32_t)(r % (uint64_t)num_v);
            int64_t  w = (int64_t)((r >> 32u) % 500u) + 1;
            ZC_WALL1_ASSERT(zc_csr_push_edge(&g, v, w) == ZC_VMEM_OK, "csr push");
        }
        ZC_WALL1_ASSERT(zc_csr_finish_vertex(&g) == ZC_VMEM_OK, "csr finish");
    }

    ZcVmemRegion rd_in, rd_sc, rd_am, rd_fr, r_act;
    memset(&rd_in, 0, sizeof(rd_in));
    memset(&rd_sc, 0, sizeof(rd_sc));
    memset(&rd_am, 0, sizeof(rd_am));
    memset(&rd_fr, 0, sizeof(rd_fr));
    memset(&r_act, 0, sizeof(r_act));

    size_t bv = (size_t)num_v * sizeof(int64_t);
    size_t ba = (size_t)num_v * sizeof(uint32_t);
    ZC_WALL1_ASSERT(zc_vmem_reserve(&rd_in, bv, 0u) == ZC_VMEM_OK && zc_vmem_ensure_committed(&rd_in, bv) == ZC_VMEM_OK, "rd_in");
    ZC_WALL1_ASSERT(zc_vmem_reserve(&rd_sc, bv, 0u) == ZC_VMEM_OK && zc_vmem_ensure_committed(&rd_sc, bv) == ZC_VMEM_OK, "rd_sc");
    ZC_WALL1_ASSERT(zc_vmem_reserve(&rd_am, bv, 0u) == ZC_VMEM_OK && zc_vmem_ensure_committed(&rd_am, bv) == ZC_VMEM_OK, "rd_am");
    ZC_WALL1_ASSERT(zc_vmem_reserve(&rd_fr, bv, 0u) == ZC_VMEM_OK && zc_vmem_ensure_committed(&rd_fr, bv) == ZC_VMEM_OK, "rd_fr");
    ZC_WALL1_ASSERT(zc_vmem_reserve(&r_act, ba, 0u) == ZC_VMEM_OK && zc_vmem_ensure_committed(&r_act, ba) == ZC_VMEM_OK, "r_act");

    int64_t  *d_in = (int64_t *)rd_in.base;
    int64_t  *d_sc = (int64_t *)rd_sc.base;
    int64_t  *d_am = (int64_t *)rd_am.base;
    int64_t  *d_fr = (int64_t *)rd_fr.base;
    uint32_t *act  = (uint32_t *)r_act.base;

    for (uint32_t u = 0u; u < num_v; ++u) {
        d_in[u] = (int64_t)(1000u + (u % 7919u));
        act[u]  = u;
    }
    memcpy(d_fr, d_in, bv);

    bool ch_sc = false, ch_am = false, ch_fr = false;
    uint64_t t0 = wall1_now_ns();
    ZC_WALL1_ASSERT(zc_csr_tropical_relax_step(&g, d_in, d_sc, &ch_sc) == ZC_VMEM_OK, "csr scalar");
    uint64_t dt_scalar = wall1_now_ns() - t0;

    uint64_t t1 = wall1_now_ns();
    ZC_WALL1_ASSERT(zc_csr_relax_batch_amac(&g, d_in, d_am, &ch_am) == ZC_VMEM_OK, "csr amac");
    uint64_t dt_amac = wall1_now_ns() - t1;

    ZC_WALL1_ASSERT(zc_csr_relax_frontier_amac(&g, act, num_v, d_in, d_fr, &ch_fr) == ZC_VMEM_OK, "csr frontier");
    ZC_WALL1_ASSERT(ch_sc == ch_am && ch_sc == ch_fr, "csr changed flag parity");
    for (uint32_t u = 0u; u < num_v; ++u) {
        ZC_WALL1_ASSERT(d_sc[u] == d_am[u], "csr batch AMAC bit-exact parity");
        ZC_WALL1_ASSERT(d_sc[u] == d_fr[u], "csr frontier AMAC bit-exact parity");
    }

    uint64_t sp_x100 = (dt_amac > 0u) ? ((dt_scalar * UINT64_C(100)) / dt_amac) : UINT64_C(100);
    printf("[PASS] Test 6 (%s): ZcCsrGraph (%uV/%uE) scalar=%" PRIu64 " us vs AMAC(K=16)=%" PRIu64 " us (%" PRIu64 ".%02" PRIu64 "x)\n",
           tag, num_v, g.num_edges, dt_scalar / 1000u, dt_amac / 1000u, sp_x100 / 100u, sp_x100 % 100u);
    printf("BENCH|csr_%s|scalar_us=%" PRIu64 "|amac_us=%" PRIu64 "|speedup=%" PRIu64 ".%02" PRIu64 "x\n",
           tag, dt_scalar / 1000u, dt_amac / 1000u, sp_x100 / 100u, sp_x100 % 100u);

    ZC_WALL1_ASSERT(zc_vmem_release(&rd_in) == ZC_VMEM_OK, "rd_in rel");
    ZC_WALL1_ASSERT(zc_vmem_release(&rd_sc) == ZC_VMEM_OK, "rd_sc rel");
    ZC_WALL1_ASSERT(zc_vmem_release(&rd_am) == ZC_VMEM_OK, "rd_am rel");
    ZC_WALL1_ASSERT(zc_vmem_release(&rd_fr) == ZC_VMEM_OK, "rd_fr rel");
    ZC_WALL1_ASSERT(zc_vmem_release(&r_act) == ZC_VMEM_OK, "r_act rel");
    ZC_WALL1_ASSERT(zc_csr_destroy(&g) == ZC_VMEM_OK, "csr destroy");
    return 0;
}

static int test_amac_csr_and_gather(void) {
#ifdef ZC_WALL1_FAST_SAN
    if (bench_csr_size(16384u, 4u, "16K") != 0) return 1;
#else
    if (bench_csr_size(16384u, 8u, "16K") != 0) return 1;
    if (bench_csr_size(262144u, 8u, "256K") != 0) return 1;
    if (bench_csr_size(1048576u, 8u, "1M_DRAM") != 0) return 1;
#endif

    /* Indirect gather AMAC verification (u64, i64, u32) */
    uint64_t tbl_u64[256];
    int64_t  tbl_i64[256];
    uint32_t tbl_u32[256];
    uint32_t idxs[128];
    uint64_t out_u64[128];
    int64_t  out_i64[128];
    uint32_t out_u32[128];
    for (uint32_t i = 0u; i < 256u; ++i) {
        tbl_u64[i] = (uint64_t)i * UINT64_C(1000003) + 7u;
        tbl_i64[i] = -(int64_t)i * 31 + 19;
        tbl_u32[i] = i * 97u + 3u;
    }
    for (uint32_t i = 0u; i < 128u; ++i) {
        idxs[i] = (i * 73u + 11u) & 255u;
    }
    ZC_WALL1_ASSERT(zc_vmem_gather_amac_u64(tbl_u64, 256u, idxs, out_u64, 128u) == ZC_VMEM_OK, "gather u64");
    ZC_WALL1_ASSERT(zc_vmem_gather_amac_i64(tbl_i64, 256u, idxs, out_i64, 128u) == ZC_VMEM_OK, "gather i64");
    ZC_WALL1_ASSERT(zc_vmem_gather_amac_u32(tbl_u32, 256u, idxs, out_u32, 128u) == ZC_VMEM_OK, "gather u32");
    for (uint32_t i = 0u; i < 128u; ++i) {
        ZC_WALL1_ASSERT(out_u64[i] == tbl_u64[idxs[i]], "gather u64 eq");
        ZC_WALL1_ASSERT(out_i64[i] == tbl_i64[idxs[i]], "gather i64 eq");
        ZC_WALL1_ASSERT(out_u32[i] == tbl_u32[idxs[i]], "gather u32 eq");
    }
    /* Out-of-bounds index returns ZC_VMEM_ERR_BOUNDS */
    uint32_t bad_idx[1] = { 256u };
    ZC_WALL1_ASSERT(zc_vmem_gather_amac_u64(tbl_u64, 256u, bad_idx, out_u64, 1u) == ZC_VMEM_ERR_BOUNDS,
                    "gather oob");
    return 0;
}

/* ============================================================================
 * Test 7: 2D Morton Bijection, Dilated Arithmetic & Tiled 2D Stencil/Transpose
 * ============================================================================ */

static void naive_transpose_u64(
    const uint64_t *src, uint64_t *dst, uint32_t rows, uint32_t cols
) {
    for (uint32_t i = 0u; i < rows; ++i) {
        for (uint32_t j = 0u; j < cols; ++j) {
            dst[(size_t)j * (size_t)rows + (size_t)i] = src[(size_t)i * (size_t)cols + (size_t)j];
        }
    }
}

static void naive_stencil5_i64(
    const int64_t *src, int64_t *dst, uint32_t rows, uint32_t cols
) {
    memcpy(dst, src, (size_t)rows * (size_t)cols * sizeof(int64_t));
    for (uint32_t i = 1u; i + 1u < rows; ++i) {
        for (uint32_t j = 1u; j + 1u < cols; ++j) {
            size_t c = (size_t)i * (size_t)cols + (size_t)j;
            dst[c] = zc_tile2d_stencil5_kernel(
                src[c], src[c - cols], src[c + cols], src[c - 1u], src[c + 1u]);
        }
    }
}

static int test_morton_and_tiling(void) {
    /* 1. Exhaustive 128x128 Morton bijection + dilated inc/dec check */
    for (uint16_t y = 0u; y < 128u; ++y) {
        for (uint16_t x = 0u; x < 128u; ++x) {
            uint32_t m = zc_morton2d_encode(x, y);
            uint16_t dx = 0u, dy = 0u;
            zc_morton2d_decode(m, &dx, &dy);
            ZC_WALL1_ASSERT(dx == x && dy == y, "morton 16-bit decode(encode)");
            ZC_WALL1_ASSERT(zc_morton2d_inc_x(m) == zc_morton2d_encode((uint16_t)(x + 1u), y),
                            "morton inc_x");
            ZC_WALL1_ASSERT(zc_morton2d_inc_y(m) == zc_morton2d_encode(x, (uint16_t)(y + 1u)),
                            "morton inc_y");
            if (x > 0u) {
                ZC_WALL1_ASSERT(zc_morton2d_dec_x(m) == zc_morton2d_encode((uint16_t)(x - 1u), y),
                                "morton dec_x");
            }
            if (y > 0u) {
                ZC_WALL1_ASSERT(zc_morton2d_dec_y(m) == zc_morton2d_encode(x, (uint16_t)(y - 1u)),
                                "morton dec_y");
            }
        }
    }
    /* Boundary 16-bit & 32-bit -> 64-bit checks */
    uint16_t bx = 0u, by = 0u;
    uint32_t m_max = zc_morton2d_encode(0xFFFFu, 0xFFFFu);
    ZC_WALL1_ASSERT(m_max == UINT32_C(0xFFFFFFFF), "morton u16 max");
    zc_morton2d_decode(m_max, &bx, &by);
    ZC_WALL1_ASSERT(bx == 0xFFFFu && by == 0xFFFFu, "morton u16 max decode");

    uint64_t m64 = zc_morton2d_encode64(UINT32_C(0x12345678), UINT32_C(0x9ABCDEF0));
    uint32_t x64 = 0u, y64 = 0u;
    zc_morton2d_decode64(m64, &x64, &y64);
    ZC_WALL1_ASSERT(x64 == UINT32_C(0x12345678) && y64 == UINT32_C(0x9ABCDEF0), "morton64 roundtrip");
    ZC_WALL1_ASSERT(zc_morton2d_inc_x64(m64) == zc_morton2d_encode64(UINT32_C(0x12345679), UINT32_C(0x9ABCDEF0)),
                    "morton64 inc_x");
    ZC_WALL1_ASSERT(zc_morton2d_inc_y64(m64) == zc_morton2d_encode64(UINT32_C(0x12345678), UINT32_C(0x9ABCDEF1)),
                    "morton64 inc_y");

    /* 2. Non-multiple remainder parity test (137 x 149) for transpose & stencil */
    {
        const uint32_t R = 137u, C = 149u;
        ZcVmemRegion rs, rd1, rd2, rms, rmd;
        memset(&rs, 0, sizeof(rs));
        memset(&rd1, 0, sizeof(rd1));
        memset(&rd2, 0, sizeof(rd2));
        memset(&rms, 0, sizeof(rms));
        memset(&rmd, 0, sizeof(rmd));
        size_t nb = (size_t)R * (size_t)C * sizeof(int64_t);
        ZcMortonGrid2D mg;
        ZC_WALL1_ASSERT(zc_morton_grid_init(&mg, R, C, 3u), "morton grid init");
        size_t mb = zc_morton_grid_required_elems(&mg) * sizeof(int64_t);

        ZC_WALL1_ASSERT(zc_vmem_reserve(&rs, nb, 0u) == ZC_VMEM_OK && zc_vmem_ensure_committed(&rs, nb) == ZC_VMEM_OK, "rs");
        ZC_WALL1_ASSERT(zc_vmem_reserve(&rd1, nb, 0u) == ZC_VMEM_OK && zc_vmem_ensure_committed(&rd1, nb) == ZC_VMEM_OK, "rd1");
        ZC_WALL1_ASSERT(zc_vmem_reserve(&rd2, nb, 0u) == ZC_VMEM_OK && zc_vmem_ensure_committed(&rd2, nb) == ZC_VMEM_OK, "rd2");
        ZC_WALL1_ASSERT(zc_vmem_reserve(&rms, mb, 0u) == ZC_VMEM_OK && zc_vmem_ensure_committed(&rms, mb) == ZC_VMEM_OK, "rms");
        ZC_WALL1_ASSERT(zc_vmem_reserve(&rmd, mb, 0u) == ZC_VMEM_OK && zc_vmem_ensure_committed(&rmd, mb) == ZC_VMEM_OK, "rmd");

        int64_t *src = (int64_t *)rs.base;
        int64_t *d1  = (int64_t *)rd1.base;
        int64_t *d2  = (int64_t *)rd2.base;
        int64_t *ms  = (int64_t *)rms.base;
        int64_t *md  = (int64_t *)rmd.base;
        for (uint32_t i = 0u; i < R; ++i) {
            for (uint32_t j = 0u; j < C; ++j) {
                int64_t val = (int64_t)((i * 131u + j * 977u) % 65536u) - 32768;
                src[(size_t)i * C + j] = val;
                ms[zc_morton_grid_index(&mg, i, j)] = val;
            }
        }
        naive_stencil5_i64(src, d1, R, C);
        zc_tile2d_stencil5_i64(src, d2, R, C, 0u);
        zc_morton_stencil5_i64(&mg, ms, md);
        for (uint32_t i = 0u; i < R; ++i) {
            for (uint32_t j = 0u; j < C; ++j) {
                int64_t ref = d1[(size_t)i * C + j];
                ZC_WALL1_ASSERT(d2[(size_t)i * C + j] == ref, "tiled stencil odd dims parity");
                ZC_WALL1_ASSERT(md[zc_morton_grid_index(&mg, i, j)] == ref, "morton stencil odd dims parity");
            }
        }
        ZC_WALL1_ASSERT(zc_vmem_release(&rs) == ZC_VMEM_OK && zc_vmem_release(&rd1) == ZC_VMEM_OK &&
                        zc_vmem_release(&rd2) == ZC_VMEM_OK && zc_vmem_release(&rms) == ZC_VMEM_OK &&
                        zc_vmem_release(&rmd) == ZC_VMEM_OK, "odd rel");
    }

    /* 3. Large 2D Transpose & 5-Point Stencil Benchmark (power-of-two conflict-miss stress!) */
#ifdef ZC_WALL1_FAST_SAN
    const uint32_t DIM = 512u;
#else
    const uint32_t DIM = 2048u; /* 2048 x 2048 x 8B = 32 MiB > L3! */
#endif
    ZcVmemRegion ra, rb1, rb2, rma, rmb;
    memset(&ra, 0, sizeof(ra));
    memset(&rb1, 0, sizeof(rb1));
    memset(&rb2, 0, sizeof(rb2));
    memset(&rma, 0, sizeof(rma));
    memset(&rmb, 0, sizeof(rmb));

    size_t mat_bytes = (size_t)DIM * (size_t)DIM * sizeof(uint64_t);
    ZcMortonGrid2D mg;
    ZC_WALL1_ASSERT(zc_morton_grid_init(&mg, DIM, DIM, 4u), "mg 16x16");
    size_t morton_bytes = zc_morton_grid_required_elems(&mg) * sizeof(int64_t);

    ZC_WALL1_ASSERT(zc_vmem_reserve(&ra, mat_bytes, 0u) == ZC_VMEM_OK && zc_vmem_ensure_committed(&ra, mat_bytes) == ZC_VMEM_OK, "ra");
    ZC_WALL1_ASSERT(zc_vmem_reserve(&rb1, mat_bytes, 0u) == ZC_VMEM_OK && zc_vmem_ensure_committed(&rb1, mat_bytes) == ZC_VMEM_OK, "rb1");
    ZC_WALL1_ASSERT(zc_vmem_reserve(&rb2, mat_bytes, 0u) == ZC_VMEM_OK && zc_vmem_ensure_committed(&rb2, mat_bytes) == ZC_VMEM_OK, "rb2");
    ZC_WALL1_ASSERT(zc_vmem_reserve(&rma, morton_bytes, 0u) == ZC_VMEM_OK && zc_vmem_ensure_committed(&rma, morton_bytes) == ZC_VMEM_OK, "rma");
    ZC_WALL1_ASSERT(zc_vmem_reserve(&rmb, morton_bytes, 0u) == ZC_VMEM_OK && zc_vmem_ensure_committed(&rmb, morton_bytes) == ZC_VMEM_OK, "rmb");

    uint64_t *ua  = (uint64_t *)ra.base;
    uint64_t *ub1 = (uint64_t *)rb1.base;
    uint64_t *ub2 = (uint64_t *)rb2.base;
    int64_t  *ma  = (int64_t *)rma.base;
    int64_t  *mb  = (int64_t *)rmb.base;
    for (uint32_t i = 0u; i < DIM; ++i) {
        for (uint32_t j = 0u; j < DIM; ++j) {
            uint64_t v = ((uint64_t)i << 16u) ^ (uint64_t)j;
            ua[(size_t)i * DIM + j] = v;
            ma[zc_morton_grid_index(&mg, i, j)] = (int64_t)v;
        }
    }

    uint64_t t0 = wall1_now_ns();
    naive_transpose_u64(ua, ub1, DIM, DIM);
    uint64_t dt_tr_naive = wall1_now_ns() - t0;

    uint64_t t1 = wall1_now_ns();
    zc_tile2d_transpose_u64(ua, ub2, DIM, DIM, 0u);
    uint64_t dt_tr_tiled = wall1_now_ns() - t1;

    ZC_WALL1_ASSERT(memcmp(ub1, ub2, mat_bytes) == 0, "transpose parity");

    uint64_t t2 = wall1_now_ns();
    naive_stencil5_i64((const int64_t *)ua, (int64_t *)ub1, DIM, DIM);
    uint64_t dt_st_naive = wall1_now_ns() - t2;

    uint64_t t3 = wall1_now_ns();
    zc_tile2d_stencil5_i64((const int64_t *)ua, (int64_t *)ub2, DIM, DIM, 0u);
    uint64_t dt_st_tiled = wall1_now_ns() - t3;

    uint64_t t4 = wall1_now_ns();
    zc_morton_stencil5_i64(&mg, ma, mb);
    uint64_t dt_st_morton = wall1_now_ns() - t4;

    ZC_WALL1_ASSERT(memcmp(ub1, ub2, mat_bytes) == 0, "stencil tiled parity");
    const int64_t *ref_st = (const int64_t *)ub1;
    for (uint32_t i = 0u; i < DIM; i += 7u) {
        for (uint32_t j = 0u; j < DIM; j += 11u) {
            ZC_WALL1_ASSERT(mb[zc_morton_grid_index(&mg, i, j)] == ref_st[(size_t)i * DIM + j],
                            "stencil morton parity sample");
        }
    }

    uint64_t tr_sp = (dt_tr_tiled > 0u) ? ((dt_tr_naive * UINT64_C(100)) / dt_tr_tiled) : UINT64_C(100);
    uint64_t st_sp = (dt_st_tiled > 0u) ? ((dt_st_naive * UINT64_C(100)) / dt_st_tiled) : UINT64_C(100);
    uint64_t mt_sp = (dt_st_morton > 0u) ? ((dt_st_naive * UINT64_C(100)) / dt_st_morton) : UINT64_C(100);

    printf("[PASS] Test 7: 2D Transpose (%ux%u u64) naive=%" PRIu64 " us vs tiled=%" PRIu64 " us (%" PRIu64 ".%02" PRIu64 "x)\n",
           DIM, DIM, dt_tr_naive / 1000u, dt_tr_tiled / 1000u, tr_sp / 100u, tr_sp % 100u);
    printf("BENCH|transpose_%ux%u|naive_us=%" PRIu64 "|tiled_us=%" PRIu64 "|speedup=%" PRIu64 ".%02" PRIu64 "x\n",
           DIM, DIM, dt_tr_naive / 1000u, dt_tr_tiled / 1000u, tr_sp / 100u, tr_sp % 100u);
    printf("[PASS] Test 7: 2D Stencil5 (%ux%u i64) naive=%" PRIu64 " us vs tiled=%" PRIu64 " us (%" PRIu64 ".%02" PRIu64 "x) vs morton=%" PRIu64 " us (%" PRIu64 ".%02" PRIu64 "x)\n",
           DIM, DIM, dt_st_naive / 1000u, dt_st_tiled / 1000u, st_sp / 100u, st_sp % 100u,
           dt_st_morton / 1000u, mt_sp / 100u, mt_sp % 100u);
    printf("BENCH|stencil5_%ux%u|naive_us=%" PRIu64 "|tiled_us=%" PRIu64 "|morton_us=%" PRIu64 "|tiled_sp=%" PRIu64 ".%02" PRIu64 "x|morton_sp=%" PRIu64 ".%02" PRIu64 "x\n",
           DIM, DIM, dt_st_naive / 1000u, dt_st_tiled / 1000u, dt_st_morton / 1000u,
           st_sp / 100u, st_sp % 100u, mt_sp / 100u, mt_sp % 100u);

    ZC_WALL1_ASSERT(zc_vmem_release(&ra) == ZC_VMEM_OK && zc_vmem_release(&rb1) == ZC_VMEM_OK &&
                    zc_vmem_release(&rb2) == ZC_VMEM_OK && zc_vmem_release(&rma) == ZC_VMEM_OK &&
                    zc_vmem_release(&rmb) == ZC_VMEM_OK, "mat rel");
    return 0;
}

/* ============================================================================
 * Test 8: 512-CPU Multi-Word Bitset, 32-Node & 16-Node Synthetic Topology,
 *         2-Level Partition Coverage & Bit-Exact Reduction across 512 Workers
 * ============================================================================ */

static int verify_synthetic_topology_and_reduce(
    const ZcCpuTopology *topo,
    uint32_t expected_cpus,
    uint32_t expected_nodes,
    const char *label
) {
    ZC_WALL1_ASSERT(topo->numa_nodes == expected_nodes, "synthetic numa_nodes match");
    ZC_WALL1_ASSERT(zc_numa_mask_count(topo->cpu_mask) == expected_cpus,
                    "synthetic total cpu_mask popcount");

    /* Verify pairwise disjointness of per-node masks and complete CPU coverage */
    uint64_t union_mask[ZC_NUMA_MASK_WORDS];
    zc_numa_mask_zero(union_mask);
    uint32_t sum_node_counts = 0u;
    for (uint32_t n = 0u; n < expected_nodes; ++n) {
        ZC_WALL1_ASSERT(topo->node_cpu_count[n] == zc_numa_mask_count(topo->node_cpu_mask[n]),
                        "node_cpu_count matches node_cpu_mask popcount");
        ZC_WALL1_ASSERT(topo->node_cpu_count[n] > 0u, "non-empty synthetic node");
        sum_node_counts += topo->node_cpu_count[n];
        for (uint32_t w = 0u; w < ZC_NUMA_MASK_WORDS; ++w) {
            ZC_WALL1_ASSERT((union_mask[w] & topo->node_cpu_mask[n][w]) == UINT64_C(0),
                            "node masks pairwise disjoint");
            union_mask[w] |= topo->node_cpu_mask[n][w];
        }
    }
    ZC_WALL1_ASSERT(sum_node_counts == expected_cpus, "sum(node_cpu_count) == expected_cpus");
    for (uint32_t w = 0u; w < ZC_NUMA_MASK_WORDS; ++w) {
        ZC_WALL1_ASSERT(union_mask[w] == topo->cpu_mask[w], "union(node_masks) == cpu_mask");
    }

    for (uint32_t c = 0u; c < expected_cpus; ++c) {
        ZC_WALL1_ASSERT(zc_numa_mask_test(topo->cpu_mask, c), "cpu bit set in global mask");
        uint32_t nid = (uint32_t)topo->cpu_to_node[c];
        ZC_WALL1_ASSERT(nid < expected_nodes, "cpu_to_node in range");
        ZC_WALL1_ASSERT(zc_numa_mask_test(topo->node_cpu_mask[nid], c),
                        "cpu bit set in mapped node mask");
        uint32_t nth_cpu = 0u;
        ZC_WALL1_ASSERT(zc_numa_mask_nth_cpu(topo->cpu_mask, c, &nth_cpu) && nth_cpu == c,
                        "nth_cpu bijection across all mask words");
    }

    /* Initialize a standalone pool via OS virtual memory (or tiny static fallback) */
    ZcNumaPool sim_pool;
    memset(&sim_pool, 0, sizeof(sim_pool));
    ZC_WALL1_ASSERT(zc_numa_pool_init_vm(&sim_pool, expected_cpus, topo),
                    "sim_pool init_vm succeeded");
#if !defined(ZC_NUMA_DISABLE_VMEM)
    ZC_WALL1_ASSERT(sim_pool.vm_base != NULL && sim_pool.vm_bytes > 0u,
                    "sim_pool backed by OS virtual memory");
    ZC_WALL1_ASSERT(sim_pool.using_static_fallback == 0u, "sim_pool not static fallback");
    ZC_WALL1_ASSERT(sim_pool.capacity == expected_cpus, "sim_pool capacity == expected_cpus");
#else
    ZC_WALL1_ASSERT(sim_pool.vm_base == NULL && sim_pool.using_static_fallback == 1u,
                    "sim_pool uses tiny static fallback when VMEM disabled");
    ZC_WALL1_ASSERT(sim_pool.capacity <= ZC_NUMA_STATIC_FALLBACK_THREADS,
                    "static fallback cap <= 16");
#endif

    uint32_t eff_p = sim_pool.capacity;
    /* Verify every worker slot maps to a distinct valid OS CPU in the topology */
    uint64_t assigned_mask[ZC_NUMA_MASK_WORDS];
    zc_numa_mask_zero(assigned_mask);
    for (uint32_t w = 0u; w < eff_p; ++w) {
        uint32_t cpu = sim_pool.slots[w].os_cpu_id;
        ZC_WALL1_ASSERT(zc_numa_mask_test(topo->cpu_mask, cpu), "slot os_cpu_id valid");
        ZC_WALL1_ASSERT(!zc_numa_mask_test(assigned_mask, cpu), "slot os_cpu_id distinct");
        zc_numa_mask_set(assigned_mask, cpu);
    }

    /* 2-level NUMA partition coverage + bit-exact reduction over prime N = 131077 */
    const int64_t N = 131077;
    uint32_t active_nodes = zc_numa_setup_node_groups(&sim_pool, eff_p);
#if !defined(ZC_NUMA_DISABLE_VMEM)
    uint32_t exp_active = (expected_nodes < eff_p) ? expected_nodes : eff_p;
#else
    /* In static fallback (cap<=16), all 16 workers may reside on real NUMA node 0;
     * verify active_nodes equals the true count of occupied NUMA nodes across 0..eff_p-1! */
    uint32_t exp_active = 0u;
    for (uint32_t w = 0u; w < eff_p; ++w) {
        if (sim_pool.slots[w].numa_node + 1u > exp_active) {
            exp_active = sim_pool.slots[w].numa_node + 1u;
        }
    }
#endif
    ZC_WALL1_ASSERT(active_nodes == exp_active, "active_nodes matches real occupied NUMA nodes");

    zc_numa_assign_two_level_chunks(
        &sim_pool, 0, N, eff_p, active_nodes, NULL, NULL, ZC_NUMA_SCHED_NUMA);

    /* Verify 0 gaps and 0 overlaps across all eff_p workers and active_nodes */
    int64_t cursor = 0;
    uint32_t total_workers = 0u;
    for (uint32_t n = 0u; n < active_nodes; ++n) {
        uint32_t w_lo = sim_pool.node_barriers[n].first_worker;
        uint32_t cnt  = sim_pool.node_barriers[n].worker_count;
        ZC_WALL1_ASSERT(w_lo == total_workers, "contiguous node worker ranges");
        ZC_WALL1_ASSERT(cnt > 0u, "non-empty node group");
        for (uint32_t j = 0u; j < cnt; ++j) {
            uint32_t wid = w_lo + j;
            ZC_WALL1_ASSERT(sim_pool.slots[wid].numa_node == n, "slot numa_node matches");
            ZC_WALL1_ASSERT(sim_pool.slots[wid].chunk_lo == cursor, "0-gap chunk start");
            ZC_WALL1_ASSERT(sim_pool.slots[wid].chunk_hi >= sim_pool.slots[wid].chunk_lo,
                            "monotonic chunk");
            cursor = sim_pool.slots[wid].chunk_hi;
        }
        total_workers += cnt;
    }
    ZC_WALL1_ASSERT(total_workers == eff_p, "all workers accounted for");
    ZC_WALL1_ASSERT(cursor == N, "exact full [0, N) coverage");

    /* Bit-exact 2-level hierarchical reduction across all eff_p (up to 512) workers! */
    ZcVmemRegion ri, ru;
    memset(&ri, 0, sizeof(ri));
    memset(&ru, 0, sizeof(ru));
    size_t bi = (size_t)N * sizeof(int64_t);
    size_t bu = (size_t)N * sizeof(uint64_t);
    ZC_WALL1_ASSERT(zc_vmem_reserve(&ri, bi, 0u) == ZC_VMEM_OK &&
                    zc_vmem_ensure_committed(&ri, bi) == ZC_VMEM_OK, "sim ri");
    ZC_WALL1_ASSERT(zc_vmem_reserve(&ru, bu, 0u) == ZC_VMEM_OK &&
                    zc_vmem_ensure_committed(&ru, bu) == ZC_VMEM_OK, "sim ru");
    int64_t  *ai = (int64_t *)ri.base;
    uint64_t *au = (uint64_t *)ru.base;
    uint64_t rng = UINT64_C(0x51200000DEADBEEF) ^ (uint64_t)expected_nodes;
    for (int64_t i = 0; i < N; ++i) {
        uint64_t v = wall1_splitmix64(&rng);
        au[i] = v | UINT64_C(1);
        int64_t sv = 0;
        uint64_t uv = (v & UINT64_C(0xFFFFFFFF)) - UINT64_C(0x80000000);
        memcpy(&sv, &uv, sizeof(sv));
        ai[i] = sv | 1;
    }

    static const uint32_t ops[5] = {
        ZC_NUMA_REDUCE_ADD, ZC_NUMA_REDUCE_MUL,
        ZC_NUMA_REDUCE_MIN, ZC_NUMA_REDUCE_MAX, ZC_NUMA_REDUCE_XOR
    };
    for (size_t oi = 0u; oi < 5u; ++oi) {
        uint32_t op = ops[oi];
        RedI64TestCtx ci = { ai, op };
        RedU64TestCtx cu = { au, op };
        int64_t  ref_i = red_i64_chunk(0, N, 0u, &ci);
        uint64_t ref_u = red_u64_chunk(0, N, 0u, &cu);

        for (uint32_t wid = 0u; wid < eff_p; ++wid) {
            sim_pool.slots[wid].red_i64 = red_i64_chunk(
                sim_pool.slots[wid].chunk_lo, sim_pool.slots[wid].chunk_hi, wid, &ci);
            sim_pool.slots[wid].red_u64 = red_u64_chunk(
                sim_pool.slots[wid].chunk_lo, sim_pool.slots[wid].chunk_hi, wid, &cu);
        }
        int64_t  got_i = zc_numa_fold_reduce_i64(&sim_pool, active_nodes, op);
        uint64_t got_u = zc_numa_fold_reduce_u64(&sim_pool, active_nodes, op);
        ZC_WALL1_ASSERT(got_i == ref_i, "synthetic 2-level i64 reduction bit-exact");
        ZC_WALL1_ASSERT(got_u == ref_u, "synthetic 2-level u64 reduction bit-exact");
    }

    ZC_WALL1_ASSERT(zc_vmem_release(&ri) == ZC_VMEM_OK, "sim ri rel");
    ZC_WALL1_ASSERT(zc_vmem_release(&ru) == ZC_VMEM_OK, "sim ru rel");

    size_t vm_bytes_used = sim_pool.vm_bytes;
    zc_numa_pool_destroy(&sim_pool);
    ZC_WALL1_ASSERT(sim_pool.vm_base == NULL && sim_pool.capacity == 0u &&
                    sim_pool.topo_ready == 0u, "sim_pool clean destroy");

    printf("[PASS] Test 8 (%s): %u CPUs / %u nodes (eff_p=%u, active_nodes=%u, vm=%zu KiB) bitset + 2-level partition + bit-exact reduce verified\n",
           label, expected_cpus, expected_nodes, eff_p, active_nodes, vm_bytes_used / 1024u);
    return 0;
}

static int test_512_cpu_scalability_and_bitset(void) {
    /* Ensure global pool releases any static fallback claim before standalone sim_pool tests */
    zc_numa_pool_shutdown();

    /* 1. Multi-word bitset edge & shift-UB boundary verification across all words */
    uint64_t m[ZC_NUMA_MASK_WORDS];
    zc_numa_mask_zero(m);
    ZC_WALL1_ASSERT(zc_numa_mask_count(m) == 0u, "zero mask count == 0");

    for (uint32_t w = 0u; w < ZC_NUMA_MASK_WORDS; ++w) {
        uint32_t lo_bit = w * 64u;
        uint32_t hi_bit = w * 64u + 63u;
        zc_numa_mask_set(m, lo_bit);
        zc_numa_mask_set(m, hi_bit);
        ZC_WALL1_ASSERT(zc_numa_mask_test(m, lo_bit), "word lo bit set");
        ZC_WALL1_ASSERT(zc_numa_mask_test(m, hi_bit), "word hi bit set");
    }
    ZC_WALL1_ASSERT(zc_numa_mask_count(m) == ZC_NUMA_MASK_WORDS * 2u, "2 bits per word");
    /* Out-of-bounds bits must be safely ignored with 0 shift UB */
    zc_numa_mask_set(m, ZC_NUMA_MASK_BITS);
    zc_numa_mask_set(m, ZC_NUMA_MASK_BITS + 999u);
    ZC_WALL1_ASSERT(!zc_numa_mask_test(m, ZC_NUMA_MASK_BITS), "oob test false");
    ZC_WALL1_ASSERT(zc_numa_mask_count(m) == ZC_NUMA_MASK_WORDS * 2u, "oob set ignored");

    for (uint32_t w = 0u; w < ZC_NUMA_MASK_WORDS; ++w) {
        uint32_t c0 = 0u, c1 = 0u;
        ZC_WALL1_ASSERT(zc_numa_mask_nth_cpu(m, w * 2u, &c0) && c0 == w * 64u, "nth lo");
        ZC_WALL1_ASSERT(zc_numa_mask_nth_cpu(m, w * 2u + 1u, &c1) && c1 == w * 64u + 63u, "nth hi");
    }
    for (uint32_t w = 0u; w < ZC_NUMA_MASK_WORDS; ++w) {
        zc_numa_mask_clear(m, w * 64u);
        zc_numa_mask_clear(m, w * 64u + 63u);
    }
    ZC_WALL1_ASSERT(zc_numa_mask_count(m) == 0u, "cleared mask count == 0");

    /* 2. Synthetic max-scale topology: ZC_NUMA_MAX_THREADS CPUs across ZC_NUMA_MAX_NODES nodes
     *    (default: 512 CPUs across 32 nodes, 16 CPUs per node) */
    {
        ZcCpuTopology topo_max;
        memset(&topo_max, 0, sizeof(topo_max));
        uint32_t n_nodes = ZC_NUMA_MAX_NODES;
        uint32_t n_cpus  = ZC_NUMA_MAX_THREADS;
        topo_max.logical_cpus    = n_cpus;
        topo_max.effective_cpus  = n_cpus;
        topo_max.numa_nodes      = n_nodes;
        topo_max.cacheline_bytes = (uint32_t)ZC_NUMA_CACHELINE;
        topo_max.page_size_bytes = zc_numa_query_page_size();

        for (uint32_t n = 0u; n < n_nodes; ++n) {
            uint32_t c_lo = (uint32_t)(((uint64_t)n * (uint64_t)n_cpus) / (uint64_t)n_nodes);
            uint32_t c_hi = (uint32_t)(((uint64_t)(n + 1u) * (uint64_t)n_cpus) / (uint64_t)n_nodes);
            char buf[64];
            int len = snprintf(buf, sizeof(buf), "%u-%u\n", c_lo, c_hi - 1u);
            ZC_WALL1_ASSERT(len > 0, "snprintf cpulist");
            uint32_t added = zc_numa_parse_cpulist(buf, (size_t)len, n, &topo_max);
            ZC_WALL1_ASSERT(added == (c_hi - c_lo), "parse_cpulist count");
        }
        if (verify_synthetic_topology_and_reduce(&topo_max, n_cpus, n_nodes, "max_nodes") != 0) {
            return 1;
        }
    }

    /* 3. Synthetic 512-CPU / 16-node SMT-interleaved topology (e.g. "0-15,256-271") */
#if (ZC_NUMA_MAX_THREADS >= 512u) && (ZC_NUMA_MAX_NODES >= 16u)
    {
        ZcCpuTopology topo_16;
        memset(&topo_16, 0, sizeof(topo_16));
        topo_16.logical_cpus    = 512u;
        topo_16.effective_cpus  = 512u;
        topo_16.numa_nodes      = 16u;
        topo_16.cacheline_bytes = (uint32_t)ZC_NUMA_CACHELINE;
        topo_16.page_size_bytes = zc_numa_query_page_size();

        for (uint32_t n = 0u; n < 16u; ++n) {
            uint32_t lo_a = n * 16u;
            uint32_t hi_a = lo_a + 15u;
            uint32_t lo_b = 256u + n * 16u;
            uint32_t hi_b = lo_b + 15u;
            char buf[64];
            int len = snprintf(buf, sizeof(buf), "%u-%u,%u-%u\n", lo_a, hi_a, lo_b, hi_b);
            ZC_WALL1_ASSERT(len > 0, "snprintf smt cpulist");
            uint32_t added = zc_numa_parse_cpulist(buf, (size_t)len, n, &topo_16);
            ZC_WALL1_ASSERT(added == 32u, "smt node has 32 CPUs");
        }
        if (verify_synthetic_topology_and_reduce(&topo_16, 512u, 16u, "512CPU_16node_SMT") != 0) {
            return 1;
        }
    }
#endif

    return 0;
}

/* ============================================================================
 * Test 9: VM Pool Control-Plane Init, Reuse Across Varying P, & Clean Destructor
 * ============================================================================ */

typedef struct {
    uint64_t *dst;
    uint64_t  salt;
} PoolLifecycleCtx;

static void pool_lifecycle_worker(
    int64_t lo, int64_t hi, uint32_t wid, uint32_t node, void *ctx
) {
    (void)wid;
    (void)node;
    PoolLifecycleCtx *lc = (PoolLifecycleCtx *)ctx;
    for (int64_t i = lo; i < hi; ++i) {
        lc->dst[i] = ((uint64_t)i * UINT64_C(6364136223846793005)) ^ lc->salt;
    }
}

static int test_vm_pool_lifecycle_and_reuse(void) {
    /* Start from a freshly shut-down global pool */
    zc_numa_pool_shutdown();
    ZC_WALL1_ASSERT(g_zc_numa_pool.vm_base == NULL && g_zc_numa_pool.spawned == 0u &&
                    g_zc_numa_pool.capacity == 0u && g_zc_numa_pool.topo_ready == 0u,
                    "clean pre-init state after shutdown");

    const int64_t N = 16384;
    ZcVmemRegion r_out;
    memset(&r_out, 0, sizeof(r_out));
    size_t bytes = (size_t)N * sizeof(uint64_t);
    ZC_WALL1_ASSERT(zc_vmem_reserve(&r_out, bytes, 0u) == ZC_VMEM_OK &&
                    zc_vmem_ensure_committed(&r_out, bytes) == ZC_VMEM_OK, "r_out alloc");
    uint64_t *dst = (uint64_t *)r_out.base;

    static const uint32_t p_schedule[7] = { 1u, 2u, 3u, 4u, 7u, 8u, 16u };
    void *first_vm_base = NULL;
    size_t first_vm_bytes = 0u;

    for (size_t idx = 0u; idx < 7u; ++idx) {
        uint32_t p = p_schedule[idx];
        uint64_t salt = UINT64_C(0xA1B2C3D400000000) + (uint64_t)p;
        PoolLifecycleCtx lc = { dst, salt };
        uint32_t mode = ((idx & 1u) == 0u) ? ZC_NUMA_SCHED_NUMA : ZC_NUMA_SCHED_STEAL;
        zc_numa_par_for(0, N, 64, p, mode, pool_lifecycle_worker, &lc);

        for (int64_t i = 0; i < N; ++i) {
            uint64_t expect = ((uint64_t)i * UINT64_C(6364136223846793005)) ^ salt;
            ZC_WALL1_ASSERT(dst[i] == expect, "pool reuse output exact");
        }

        if (idx == 0u) {
            first_vm_base  = g_zc_numa_pool.vm_base;
            first_vm_bytes = g_zc_numa_pool.vm_bytes;
#if !defined(ZC_NUMA_DISABLE_VMEM)
            ZC_WALL1_ASSERT(first_vm_base != NULL && first_vm_bytes > 0u,
                            "global pool allocated once via OS VM");
            ZC_WALL1_ASSERT(g_zc_numa_pool.using_static_fallback == 0u,
                            "global pool not using static fallback");
            ZC_WALL1_ASSERT(g_zc_numa_pool.capacity == g_zc_numa_pool.topo.effective_cpus,
                            "global pool sized to actual_threads = effective_cpus");
#else
            ZC_WALL1_ASSERT(first_vm_base == NULL && g_zc_numa_pool.using_static_fallback == 1u,
                            "global pool uses static fallback when VMEM disabled");
            ZC_WALL1_ASSERT(g_zc_numa_pool.capacity <= ZC_NUMA_STATIC_FALLBACK_THREADS,
                            "global static fallback capacity <= 16");
#endif
        } else {
            /* Zero per-loop reallocation: VM base & size remain identical across varying P */
            ZC_WALL1_ASSERT(g_zc_numa_pool.vm_base == first_vm_base &&
                            g_zc_numa_pool.vm_bytes == first_vm_bytes,
                            "zero per-loop VM reallocation across varying P");
        }
    }

    /* Explicitly destroy and re-initialize to prove zero leaks & clean re-entry */
    zc_numa_pool_shutdown();
    ZC_WALL1_ASSERT(g_zc_numa_pool.vm_base == NULL && g_zc_numa_pool.spawned == 0u &&
                    g_zc_numa_pool.capacity == 0u && g_zc_numa_pool.topo_ready == 0u,
                    "explicit shutdown releases VM and joins threads");

    /* Re-run after shutdown; final exit destructor cleans up automatically under ASan/LSan */
    RedU64TestCtx cu = { dst, ZC_NUMA_REDUCE_XOR };
    uint64_t ref_xor = red_u64_chunk(0, N, 0u, &cu);
    uint64_t got_xor = zc_numa_par_reduce_u64(0, N, 64, 4u, ZC_NUMA_REDUCE_XOR, red_u64_chunk, &cu);
    ZC_WALL1_ASSERT(got_xor == ref_xor, "re-init after shutdown reduction exact");

    ZC_WALL1_ASSERT(zc_vmem_release(&r_out) == ZC_VMEM_OK, "r_out rel");
    printf("[PASS] Test 9: VM pool lifecycle (sizeof(ZcNumaPool)=%zuB, vm=%zu KiB, cap=%u, reuse P=1..16 + shutdown/re-init verified)\n",
           sizeof(ZcNumaPool), first_vm_bytes / 1024u, g_zc_numa_pool.capacity);
    return 0;
}

/* ============================================================================
 * Test 10: Adaptive Spin-Yield-Suspend Backoff & CNA Socket-Local MCS Lock
 * ============================================================================ */

typedef struct CnaTestCtx {
    ZcNumaCnaLock lock;
    uint64_t      shared_counter;
    uint64_t      active_holders;
    uint32_t      iters_per_worker;
    uint32_t      violation_flag;
} CnaTestCtx;

static void cna_lock_worker(
    int64_t chunk_lo,
    int64_t chunk_hi,
    uint32_t worker_id,
    uint32_t numa_node,
    void *ctx
) {
    (void)numa_node;
    CnaTestCtx *c = (CnaTestCtx *)ctx;
    uint32_t fake_socket = worker_id & 1u; /* Exercise 2-socket CNA queue shuffling */
    for (int64_t slot = chunk_lo; slot < chunk_hi; ++slot) {
        for (uint32_t i = 0u; i < c->iters_per_worker; ++i) {
            ZcNumaCnaNode node;
            zc_numa_cna_lock(&c->lock, &node, fake_socket);
            c->active_holders += 1u;
            if (c->active_holders != 1u) {
                c->violation_flag = 1u;
            }
            c->shared_counter += 1u;
            /* Brief work inside critical section to encourage realistic queueing */
            if ((i & 7u) == 0u) {
                zc_numa_cpu_relax();
            }
            c->active_holders -= 1u;
            zc_numa_cna_unlock(&c->lock, &node);
        }
    }
}

typedef struct CnaOsThreadArg {
    CnaTestCtx *ctx;
    uint32_t    tid;
} CnaOsThreadArg;

static void cna_os_stress_body(CnaTestCtx *c, uint32_t tid) {
    uint32_t fake_socket = tid % 3u; /* Exercise 3-socket CNA shuffling & anti-starvation */
    for (uint32_t i = 0u; i < c->iters_per_worker; ++i) {
        ZcNumaCnaNode node;
        if ((i & 15u) == 0u) {
            if (!zc_numa_cna_trylock(&c->lock, &node, fake_socket)) {
                zc_numa_cna_lock(&c->lock, &node, fake_socket);
            }
        } else {
            zc_numa_cna_lock(&c->lock, &node, fake_socket);
        }
        c->active_holders += 1u;
        if (c->active_holders != 1u) {
            c->violation_flag = 1u;
        }
        c->shared_counter += 1u;
        if ((i & 7u) == 0u) {
            zc_numa_cpu_relax();
        }
        c->active_holders -= 1u;
        zc_numa_cna_unlock(&c->lock, &node);
    }
}

#if defined(_WIN32)
static DWORD WINAPI cna_os_thread_entry(LPVOID arg) {
    CnaOsThreadArg *a = (CnaOsThreadArg *)arg;
    cna_os_stress_body(a->ctx, a->tid);
    return 0;
}
#else
static void *cna_os_thread_entry(void *arg) {
    CnaOsThreadArg *a = (CnaOsThreadArg *)arg;
    cna_os_stress_body(a->ctx, a->tid);
    return NULL;
}
#endif

static int test_spin_yield_suspend_and_cna_lock(void) {
    /* 10a. Spin -> Yield -> Suspend 3-tier adaptive backoff transitions */
    ZcNumaBackoff bo;
    zc_numa_backoff_init(&bo, 4u, 7u);
    for (uint32_t i = 0u; i < 4u; ++i) {
        ZC_WALL1_ASSERT(zc_numa_backoff_wait(&bo) == ZC_NUMA_BACKOFF_SPIN, "tier 0 spin");
    }
    for (uint32_t i = 0u; i < 3u; ++i) {
        ZC_WALL1_ASSERT(zc_numa_backoff_wait(&bo) == ZC_NUMA_BACKOFF_YIELD, "tier 1 yield");
    }
    ZC_WALL1_ASSERT(zc_numa_backoff_wait(&bo) == ZC_NUMA_BACKOFF_SUSPEND, "tier 2 suspend");
    ZC_WALL1_ASSERT(bo.spin_steps == 4u && bo.yield_steps == 3u && bo.suspend_steps == 1u,
                    "backoff exact tier counts");
    zc_numa_backoff_reset(&bo);
    ZC_WALL1_ASSERT(bo.iter == 0u, "backoff reset");
    ZC_WALL1_ASSERT(zc_numa_backoff_wait(&bo) == ZC_NUMA_BACKOFF_SPIN, "backoff spin after reset");

    /* 10b. CNA trylock & single-threaded lock/unlock */
    ZcNumaCnaLock lock;
    zc_numa_cna_init(&lock, 8u);
    ZcNumaCnaNode n0, n1;
    ZC_WALL1_ASSERT(zc_numa_cna_trylock(&lock, &n0, 0u), "trylock succeeds when free");
    ZC_WALL1_ASSERT(!zc_numa_cna_trylock(&lock, &n1, 1u), "trylock fails when held");
    zc_numa_cna_unlock(&lock, &n0);
    ZC_WALL1_ASSERT(zc_numa_cna_trylock(&lock, &n1, 1u), "trylock succeeds after unlock");
    zc_numa_cna_unlock(&lock, &n1);

    /* 10c. Multi-thread concurrent CNA mutual exclusion + 2-socket shuffling via NUMA pool */
    CnaTestCtx cctx;
    memset(&cctx, 0, sizeof(cctx));
    zc_numa_cna_init(&cctx.lock, 16u);
    cctx.iters_per_worker = 1500u;

    const uint32_t workers = 8u;
    zc_numa_par_for_static(0, (int64_t)workers, 1, workers, cna_lock_worker, &cctx);

    uint64_t expected_total = (uint64_t)workers * (uint64_t)cctx.iters_per_worker;
    ZC_WALL1_ASSERT(cctx.violation_flag == 0u, "CNA mutual exclusion violated");
    ZC_WALL1_ASSERT(cctx.active_holders == 0u, "CNA active_holders == 0");
    ZC_WALL1_ASSERT(cctx.shared_counter == expected_total, "CNA shared counter exact");

    int64_t loc_h = zc_numa_i64_load_rlx(&cctx.lock.local_handoffs);
    int64_t rem_h = zc_numa_i64_load_rlx(&cctx.lock.remote_handoffs);
    int64_t fls_h = zc_numa_i64_load_rlx(&cctx.lock.flush_handoffs);

    /* 10d. Direct 8-thread OS oversubscription stress (3-socket + mixed trylock + tight flush) */
    CnaTestCtx octx;
    memset(&octx, 0, sizeof(octx));
    zc_numa_cna_init(&octx.lock, 4u);
    octx.iters_per_worker = 1000u;

    CnaOsThreadArg args[8];
    ZcNumaOsThread tids[8];
    uint32_t spawned = 0u;
    for (uint32_t t = 0u; t < 8u; ++t) {
        args[t].ctx = &octx;
        args[t].tid = t;
#if defined(_WIN32)
        tids[t] = CreateThread(NULL, 0, cna_os_thread_entry, &args[t], 0, NULL);
        ZC_WALL1_ASSERT(tids[t] != NULL, "CNA OS thread CreateThread");
#else
        ZC_WALL1_ASSERT(pthread_create(&tids[t], NULL, cna_os_thread_entry, &args[t]) == 0,
                        "CNA OS thread pthread_create");
#endif
        spawned += 1u;
    }
    for (uint32_t t = 0u; t < spawned; ++t) {
#if defined(_WIN32)
        (void)WaitForSingleObject(tids[t], INFINITE);
        (void)CloseHandle(tids[t]);
#else
        (void)pthread_join(tids[t], NULL);
#endif
    }

    uint64_t expected_os = (uint64_t)spawned * (uint64_t)octx.iters_per_worker;
    ZC_WALL1_ASSERT(octx.violation_flag == 0u, "CNA OS-thread mutual exclusion violated");
    ZC_WALL1_ASSERT(octx.active_holders == 0u, "CNA OS-thread active_holders == 0");
    ZC_WALL1_ASSERT(octx.shared_counter == expected_os, "CNA OS-thread shared counter exact");

    int64_t oloc_h = zc_numa_i64_load_rlx(&octx.lock.local_handoffs);
    int64_t orem_h = zc_numa_i64_load_rlx(&octx.lock.remote_handoffs);
    int64_t ofls_h = zc_numa_i64_load_rlx(&octx.lock.flush_handoffs);

    printf("[PASS] Test 10: Spin-Yield-Suspend backoff & CNA lock "
           "(pool_ops=%" PRIu64 " [loc=%" PRId64 ", rem=%" PRId64 ", fls=%" PRId64 "], "
           "os8_ops=%" PRIu64 " [loc=%" PRId64 ", rem=%" PRId64 ", fls=%" PRId64 "])\n",
           cctx.shared_counter, loc_h, rem_h, fls_h,
           octx.shared_counter, oloc_h, orem_h, ofls_h);
    return 0;
}

int main(void) {
    if (test_topology_and_first_touch() != 0) return 1;
    if (test_chase_lev_deque() != 0) return 1;
    if (test_numa_bit_exact_reduction() != 0) return 1;
    if (test_irregular_steal_vs_static() != 0) return 1;
    if (test_amac_smap() != 0) return 1;
    if (test_amac_csr_and_gather() != 0) return 1;
    if (test_morton_and_tiling() != 0) return 1;
    if (test_512_cpu_scalability_and_bitset() != 0) return 1;
    if (test_vm_pool_lifecycle_and_reuse() != 0) return 1;
    if (test_spin_yield_suspend_and_cna_lock() != 0) return 1;
    printf("[ALL PASS] Wall 1 C11 runtime tests & benchmarks complete.\n");
    return 0;
}
