/*
 * test_gpu_runtime.c — Strict ISO C11 + UBSan/ASan Verification Suite
 *                      for `csrc/zcvid_gpu_runtime.h` (ZC Wall 2)
 *
 * Tests:
 *   1. Device discovery, dynamic OS page size, and native Metal/OpenCL probe
 *   2. 1D & 2D weighted heterogeneous sharding + ZcSimultaneousSlicePlan
 *   3. Stencil halo footprint validation (in-bounds pass & OOB -ERANGE reject)
 *      + multi-device CPU+GPU stencil execution parity
 *   4. ZcDevBuf / ZcShardedBuf UMA zero-copy vs discrete PCIe + IN_FLIGHT -EBUSY
 *   5. 3-stage wait-free async DMA pipeline (`ZcGpuDmaPipeline`) disjoint slots
 *      + exact stage handoff + SGL byte conservation
 *   6. Bit-exact IEEE-754 & integer reductions across
 *      1CPU == 4CPU == 1GPU == 4GPU == CPU+2GPU == CPU+4GPU (f32, f64, i64)
 *      and explicit dyadic frontier merge associativity `(F0*F1)*F2 == F0*(F1*F2)`
 */

#include "zcvid_gpu_runtime.h"

#include <assert.h>
#include <stdio.h>
#include <string.h>

static uint32_t f32_bits(float v) {
    uint32_t u = 0u;
    memcpy(&u, &v, sizeof(u));
    return u;
}

static uint64_t f64_bits(double v) {
    uint64_t u = 0u;
    memcpy(&u, &v, sizeof(u));
    return u;
}

/* =========================================================================
 * Test 1: Discovery, Dynamic Page Size & Native Metal/OpenCL Probes
 * ========================================================================= */
static void test_discovery_and_probes(void) {
    ZcGpuTopology topo;
    assert(zc_gpu_discover(&topo) == 0);
    assert(topo.os_page_size >= 4096u);
    assert((topo.os_page_size & (topo.os_page_size - 1u)) == 0u);
    assert(topo.os_page_size == zc_dma_os_page_size());
    assert(topo.device_count >= 2u);
    assert(topo.gpu_count >= 1u);
    assert(topo.cpu_device_idx == 0u);
    assert(topo.devices[0].is_cpu == true);
    assert(topo.devices[0].page_size == topo.os_page_size);

    /* Ensure default singleton topology is valid and matches page size */
    const ZcGpuTopology *def_topo = zc_gpu_default_topology();
    assert(def_topo != NULL);
    assert(def_topo->os_page_size == topo.os_page_size);
    assert(def_topo->device_count >= 2u);

    /* Direct probes must complete cleanly without crashing on headless hosts */
    ZcGpuTopology probe_topo;
    memset(&probe_topo, 0, sizeof(probe_topo));
    probe_topo.os_page_size = zc_dma_os_page_size();
    int rc_cl = zc_gpu_probe_opencl(&probe_topo);
    int rc_mtl = zc_gpu_probe_metal(&probe_topo);
    assert(probe_topo.opencl_probed == true);
    assert(probe_topo.metal_probed == true);
    assert(rc_cl == 0 || rc_cl == -ENOSYS);
    assert(rc_mtl == 0 || rc_mtl == -ENOSYS);

    printf("[PASS] test_discovery_and_probes (page_size=%zu, devs=%u, gpus=%u, native=%d)\n",
           topo.os_page_size, topo.device_count, topo.gpu_count,
           topo.native_driver_loaded ? 1 : 0);
}

/* =========================================================================
 * Test 2: 1D & 2D Weighted Sharding + ZcSimultaneousSlicePlan
 * ========================================================================= */
static void test_sharding_1d_and_2d(void) {
    ZcGpuTopology topo;
    const uint32_t gpu_w[3] = {3u, 5u, 2u};
    assert(zc_gpu_topology_init_simulated(&topo, 3u, gpu_w, 1u, ZC_GPU_MEM_UMA_COHERENT) == 0);
    assert(topo.device_count == 4u);
    assert(topo.gpu_count == 3u);

    /* 1D sharding over [10, 1013) with halo=2 inside [0, 1024) */
    ZcGpuShardPlan plan1d;
    assert(zc_gpu_plan_shards_1d(&topo, ZC_GPU_EXEC_ALL, 0u,
                                 10, 1013, 2, 0, 1024, sizeof(float), &plan1d) == 0);
    assert(plan1d.certified == 1u);
    assert(plan1d.shard_count == 4u);

    /* Verify exact cover & strict disjointness across all 4 heterogeneous devices */
    int64_t prev_hi = 10;
    for (uint32_t k = 0u; k < plan1d.shard_count; ++k) {
        const ZcGpuShardRange *s = &plan1d.shards[k];
        assert(s->lo == prev_hi);
        assert(s->lo < s->hi);
        assert(s->read_lo == s->lo - 2);
        assert(s->read_hi == s->hi + 2);
        assert(s->read_lo >= 0 && s->read_hi <= 1024);
        prev_hi = s->hi;
    }
    assert(prev_hi == 1013);

    /* Verify simultaneous UMA write slices pass Farkas ZcSimultaneousSlicePlan */
    ZcUmaBuffer uma;
    ZcSimultaneousSlicePlan sp1d;
    assert(zc_uma_open(&uma, 1024u * sizeof(float), ZC_DMA_COHERENT_HARDWARE) == 0);
    assert(zc_gpu_validate_uma_slices(&uma, &plan1d, &sp1d) == 0);
    assert(sp1d.certified == 1u);
    assert(zc_uma_close(&uma) == 0);

    /* 2D row-band sharding: 129 rows x 64 cols, halo_rows = 2 */
    ZcGpuShardPlan plan2d;
    assert(zc_gpu_plan_shards_2d(&topo, ZC_GPU_EXEC_ALL, 0u,
                                 129, 64, 2, sizeof(float), &plan2d) == 0);
    assert(plan2d.certified == 1u);
    assert(plan2d.shard_count == 4u);

    int64_t prev_row = 2;
    for (uint32_t k = 0u; k < plan2d.shard_count; ++k) {
        const ZcGpuShardRange *s = &plan2d.shards[k];
        assert(s->lo == prev_row);
        assert(s->lo <= s->hi);
        assert(s->write_lo == s->lo * 64);
        assert(s->write_hi == s->hi * 64);
        assert(s->read_lo == (s->lo - 2) * 64);
        assert(s->read_hi == (s->hi + 2) * 64);
        assert(s->read_lo >= 0 && s->read_hi <= 129 * 64);
        prev_row = s->hi;
    }
    assert(prev_row == 127);

    ZcUmaBuffer uma2d;
    ZcSimultaneousSlicePlan sp2d;
    assert(zc_uma_open(&uma2d, 129u * 64u * sizeof(float), ZC_DMA_COHERENT_HARDWARE) == 0);
    assert(zc_gpu_validate_uma_slices(&uma2d, &plan2d, &sp2d) == 0);
    assert(sp2d.certified == 1u);
    assert(zc_uma_close(&uma2d) == 0);

    printf("[PASS] test_sharding_1d_and_2d\n");
}

/* =========================================================================
 * Test 3: Halo Bounds Rejection & Multi-Device Stencil Execution
 * ========================================================================= */
typedef struct StencilCtx {
    const float *in;
    float *out;
} StencilCtx;

static void stencil1d_kernel(int64_t lo, int64_t hi, uint32_t device_id, void *uctx) {
    (void)device_id;
    StencilCtx *sc = (StencilCtx *)uctx;
    for (int64_t i = lo; i < hi; ++i) {
        sc->out[i] = 0.25f * sc->in[i - 1] + 0.5f * sc->in[i] + 0.25f * sc->in[i + 1];
    }
}

static void test_halo_bounds_and_stencil(void) {
    ZcGpuTopology topo;
    const uint32_t gpu_w[2] = {2u, 3u};
    assert(zc_gpu_topology_init_simulated(&topo, 2u, gpu_w, 1u, ZC_GPU_MEM_DISCRETE_PCIE) == 0);

    /* Halo=2 on [1, 999) inside [0, 1000) MUST fail with -ERANGE (reads -1 and 1000!) */
    ZcGpuShardPlan bad_plan;
    assert(zc_gpu_plan_shards_1d(&topo, ZC_GPU_EXEC_ALL, 0u,
                                 1, 999, 2, 0, 1000, sizeof(float), &bad_plan) == -ERANGE);
    assert(bad_plan.certified == 0u);

    /* Halo=1 on [1, 999) inside [0, 1000) MUST succeed */
    ZcGpuShardPlan ok_plan;
    assert(zc_gpu_plan_shards_1d(&topo, ZC_GPU_EXEC_ALL, 0u,
                                 1, 999, 1, 0, 1000, sizeof(float), &ok_plan) == 0);
    assert(ok_plan.certified == 1u);

    static float in_buf[1000];
    static float out_multi[1000];
    static float out_seq[1000];
    for (int i = 0; i < 1000; ++i) {
        in_buf[i] = (float)((i * 37) % 113) * 0.125f - 3.5f;
        out_multi[i] = 0.0f;
        out_seq[i] = 0.0f;
    }

    StencilCtx sctx = {in_buf, out_multi};
    assert(zc_gpu_dispatch_for(&topo, ZC_GPU_EXEC_ALL, 0u, 1, 999, 1,
                               stencil1d_kernel, &sctx) == 0);

    for (int i = 1; i < 999; ++i) {
        out_seq[i] = 0.25f * in_buf[i - 1] + 0.5f * in_buf[i] + 0.25f * in_buf[i + 1];
        assert(f32_bits(out_multi[i]) == f32_bits(out_seq[i]));
    }
    assert(f32_bits(out_multi[0]) == f32_bits(0.0f));
    assert(f32_bits(out_multi[999]) == f32_bits(0.0f));

    printf("[PASS] test_halo_bounds_and_stencil\n");
}

/* =========================================================================
 * Test 4: ZcDevBuf / ZcShardedBuf UMA Zero-Copy & IN_FLIGHT -EBUSY Guard
 * ========================================================================= */
static void test_devbuf_in_flight_and_uma(void) {
    ZcGpuTopology topo_uma;
    const uint32_t w1[1] = {1u};
    assert(zc_gpu_topology_init_simulated(&topo_uma, 1u, w1, 1u, ZC_GPU_MEM_UMA_COHERENT) == 0);

    ZcDevBuf db_uma;
    assert(zc_dev_buf_open(&db_uma, &topo_uma.devices[1], 8192u, sizeof(float)) == 0);
    assert(db_uma.zero_copy == true);
    assert(db_uma.page_size == zc_dma_os_page_size());
    assert((db_uma.uma.mapped_bytes % db_uma.page_size) == 0u);

    /* UMA zero-copy self-alias H2D transfers 0 bytes */
    assert(zc_dev_buf_h2d(&db_uma, 0u, db_uma.uma.base, 4096u) == 0);
    assert(db_uma.h2d_bytes == 0u);

    /* IN_FLIGHT guard: double begin, H2D, and close MUST all return -EBUSY */
    assert(zc_dev_buf_begin_dma(&db_uma, 0u, 4096u) == 0);
    assert(zc_dev_buf_begin_dma(&db_uma, 0u, 4096u) == -EBUSY);
    assert(zc_dev_buf_h2d(&db_uma, 0u, db_uma.uma.base, 4096u) == -EBUSY);
    assert(zc_dev_buf_close(&db_uma) == -EBUSY);

    /* Complete DMA -> close succeeds */
    assert(zc_dev_buf_end_dma(&db_uma, 0u, 4096u) == 0);
    assert(zc_dev_buf_close(&db_uma) == 0);

    /* Discrete PCIe path: tracks explicit H2D/D2H bytes & round-trips payload */
    ZcGpuTopology topo_pcie;
    const uint32_t w4[4] = {1u, 2u, 2u, 1u};
    assert(zc_gpu_topology_init_simulated(&topo_pcie, 4u, w4, 1u, ZC_GPU_MEM_DISCRETE_PCIE) == 0);

    ZcDevBuf db_pcie;
    assert(zc_dev_buf_open(&db_pcie, &topo_pcie.devices[1], 4096u, sizeof(uint32_t)) == 0);
    assert(db_pcie.zero_copy == false);
    uint32_t host_in[256];
    uint32_t host_out[256];
    for (uint32_t i = 0u; i < 256u; ++i) {
        host_in[i] = 0xCAFE0000u ^ (i * 2654435761u);
        host_out[i] = 0u;
    }
    assert(zc_dev_buf_h2d(&db_pcie, 0u, host_in, sizeof(host_in)) == 0);
    assert(db_pcie.h2d_bytes == sizeof(host_in));
    assert(zc_dev_buf_d2h(&db_pcie, 0u, host_out, sizeof(host_out)) == 0);
    assert(db_pcie.d2h_bytes == sizeof(host_out));
    assert(memcmp(host_in, host_out, sizeof(host_in)) == 0);
    assert(zc_dev_buf_close(&db_pcie) == 0);

    /* ZcShardedBuf across 4 GPUs with IN_FLIGHT close guard on shard 2 */
    ZcGpuShardPlan plan;
    assert(zc_gpu_plan_shards_1d(&topo_pcie, ZC_GPU_EXEC_GPUS, 0u,
                                 0, 2048, 0, 0, 2048, sizeof(float), &plan) == 0);
    ZcShardedBuf sb;
    assert(zc_sharded_buf_open(&sb, &topo_pcie, &plan, sizeof(float)) == 0);
    assert(sb.active_count == 4u);
    assert(zc_dev_buf_begin_dma(&sb.bufs[2], 0u, 256u) == 0);
    assert(zc_sharded_buf_close(&sb) == -EBUSY);
    assert(zc_dev_buf_end_dma(&sb.bufs[2], 0u, 256u) == 0);
    assert(zc_sharded_buf_close(&sb) == 0);

    printf("[PASS] test_devbuf_in_flight_and_uma\n");
}

/* =========================================================================
 * Test 5: 3-Stage Async DMA Overlap Pipeline Disjoint Slots & SGL Conservation
 * ========================================================================= */
static void test_three_stage_dma_pipeline(void) {
    ZcGpuDmaPipeline pipe;
    const size_t tile_bytes = 16384u;
    const uint32_t total_tiles = 10u;
    assert(zc_gpu_dma_pipe_open(&pipe, tile_bytes, total_tiles) == 0);

    uint32_t prev_h2d = 0u;
    uint32_t prev_cmp = 0u;

    for (uint32_t tick = 0u; tick < total_tiles + 2u; ++tick) {
        uint32_t s_h2d = 99u, s_cmp = 99u, s_d2h = 99u;
        assert(zc_gpu_dma_pipe_step(&pipe, &s_h2d, &s_cmp, &s_d2h) == 0);

        /* Lean Theorem `triple_stage_dma_no_hazard` */
        assert(s_h2d < 3u && s_cmp < 3u && s_d2h < 3u);
        assert(s_h2d != s_cmp);
        assert(s_h2d != s_d2h);
        assert(s_cmp != s_d2h);

        /* Lean Theorem `triple_stage_dma_handoff` */
        if (tick > 0u) {
            assert(s_cmp == prev_h2d);
            assert(s_d2h == prev_cmp);
        }

        /* Exact SGL byte conservation */
        assert(pipe.last_sgl.total_bytes == (uint64_t)tile_bytes);
        assert(pipe.last_sgl.count >= 1u);

        /* Verify independent non-overlapping stage slot writes */
        uint8_t *p_h2d = zc_gpu_dma_pipe_slot_ptr(&pipe, s_h2d);
        uint8_t *p_cmp = zc_gpu_dma_pipe_slot_ptr(&pipe, s_cmp);
        uint8_t *p_d2h = zc_gpu_dma_pipe_slot_ptr(&pipe, s_d2h);
        assert(p_h2d != NULL && p_cmp != NULL && p_d2h != NULL);
        assert(p_h2d != p_cmp && p_h2d != p_d2h && p_cmp != p_d2h);

        /* Stage H2D writes tile index marker; Compute transforms it; D2H reads it */
        uint32_t marker = 0x1000u + tick;
        memcpy(p_h2d, &marker, sizeof(marker));
        if (tick >= 1u) {
            uint32_t got = 0u;
            memcpy(&got, p_cmp, sizeof(got));
            assert(got == (0x1000u + (tick - 1u)));
            got ^= 0x5A5A5A5Au;
            memcpy(p_cmp, &got, sizeof(got));
        }
        if (tick >= 2u) {
            uint32_t done_val = 0u;
            memcpy(&done_val, p_d2h, sizeof(done_val));
            assert(done_val == ((0x1000u + (tick - 2u)) ^ 0x5A5A5A5Au));
        }

        prev_h2d = s_h2d;
        prev_cmp = s_cmp;
    }
    assert(pipe.tiles_completed == total_tiles);
    assert(zc_gpu_dma_pipe_close(&pipe) == 0);

    printf("[PASS] test_three_stage_dma_pipeline\n");
}

/* =========================================================================
 * Test 6: Bit-Exact Cross-Device Reductions:
 *         1CPU == 4CPU == 1GPU == 4GPU == CPU+2GPU == CPU+4GPU (f32/f64/i64)
 * ========================================================================= */
typedef struct RedDataCtx {
    const float *af32;
    const double *af64;
    const int64_t *ai64;
} RedDataCtx;

static float eval_f32_fn(int64_t idx, void *uctx) {
    const RedDataCtx *c = (const RedDataCtx *)uctx;
    return c->af32[idx];
}

static double eval_f64_fn(int64_t idx, void *uctx) {
    const RedDataCtx *c = (const RedDataCtx *)uctx;
    return c->af64[idx];
}

static int64_t eval_i64_fn(int64_t idx, void *uctx) {
    const RedDataCtx *c = (const RedDataCtx *)uctx;
    return c->ai64[idx];
}

static void test_bit_exact_heterogeneous_reductions(void) {
    enum { MAX_N = 10007 };
    static float data_f32[MAX_N];
    static double data_f64[MAX_N];
    static int64_t data_i64[MAX_N];

    /* Adversarial non-associative IEEE-754 inputs: wide dynamic range & cancellations */
    for (int i = 0; i < MAX_N; ++i) {
        int m = i % 7;
        float v32 = 0.0f;
        double v64 = 0.0;
        if (m == 0) {
            v32 = 16777216.0f + (float)(i % 19) * 0.25f;
            v64 = 1e15 + (double)(i % 31) * 0.125;
        } else if (m == 1) {
            v32 = -16777216.0f + (float)(i % 13) * 0.0625f;
            v64 = -1e15 + (double)(i % 29) * 0.03125;
        } else if (m == 2) {
            v32 = 0.0009765625f * (float)((i % 97) - 48);
            v64 = 1e-7 * (double)((i % 101) - 50);
        } else if (m == 3) {
            v32 = 3.1415927f * (float)((i & 1) ? 1 : -1) / (float)(1 + (i % 17));
            v64 = 3.14159265358979323846 * (double)((i & 1) ? 1 : -1) / (double)(1 + (i % 23));
        } else if (m == 4) {
            v32 = 1024.0f / (float)(3 + (i % 11));
            v64 = 1024.0 / (double)(3 + (i % 11));
        } else if (m == 5) {
            v32 = -0.33333334f * (float)(i % 41);
            v64 = -0.3333333333333333 * (double)(i % 41);
        } else {
            v32 = 0.0001220703125f * (float)(i + 1);
            v64 = 1e-9 * (double)(i + 1);
        }
        data_f32[i] = v32;
        data_f64[i] = v64;
        data_i64[i] = ((int64_t)(i * 1315423911LL) ^ (int64_t)0x55AA33CC1122ULL) % 1000003LL;
    }

    RedDataCtx dctx = {data_f32, data_f64, data_i64};

    /* Build all 6 topologies: 1CPU, 4CPU, 1GPU, 4GPU (skewed weights), CPU+2GPU, CPU+4GPU */
    ZcGpuTopology t_1cpu, t_4cpu, t_1gpu, t_4gpu, t_cpu2gpu, t_cpu4gpu;
    const uint32_t w1[1] = {1u};
    const uint32_t w4_skew[4] = {1u, 7u, 3u, 5u};
    const uint32_t w2_het[2] = {5u, 3u};
    const uint32_t w4_het[4] = {2u, 3u, 5u, 7u};

    assert(zc_gpu_topology_init_simulated(&t_1cpu, 1u, w1, 1u, ZC_GPU_MEM_UMA_COHERENT) == 0);
    t_1cpu.devices[0].compute_units = 1u;

    assert(zc_gpu_topology_init_simulated(&t_4cpu, 1u, w1, 1u, ZC_GPU_MEM_UMA_COHERENT) == 0);
    t_4cpu.devices[0].compute_units = 4u;

    assert(zc_gpu_topology_init_simulated(&t_1gpu, 1u, w1, 1u, ZC_GPU_MEM_DISCRETE_PCIE) == 0);
    assert(zc_gpu_topology_init_simulated(&t_4gpu, 4u, w4_skew, 1u, ZC_GPU_MEM_DISCRETE_PCIE) == 0);
    assert(zc_gpu_topology_init_simulated(&t_cpu2gpu, 2u, w2_het, 2u, ZC_GPU_MEM_UMA_COHERENT) == 0);
    assert(zc_gpu_topology_init_simulated(&t_cpu4gpu, 4u, w4_het, 1u, ZC_GPU_MEM_DISCRETE_PCIE) == 0);

    const int64_t lengths[] = {0, 1, 7, 255, 256, 257, 1000, 4099, MAX_N};
    const size_t n_lengths = sizeof(lengths) / sizeof(lengths[0]);

    for (size_t li = 0u; li < n_lengths; ++li) {
        int64_t n = lengths[li];

        /* f32 ADD, MIN, MAX — exact IEEE-754 bit parity */
        const ZcGpuRedOp fp_ops[] = {ZC_GPU_RED_ADD, ZC_GPU_RED_MIN, ZC_GPU_RED_MAX};
        for (size_t oi = 0u; oi < 3u; ++oi) {
            ZcGpuRedOp op = fp_ops[oi];
            float r1c = 0.0f, r4c = 0.0f, r1g = 0.0f, r4g = 0.0f, rc2g = 0.0f, rc4g = 0.0f;
            assert(zc_gpu_reduce_f32(&t_1cpu, ZC_GPU_EXEC_CPU, 0u, 0, n, op, eval_f32_fn, &dctx, &r1c) == 0);
            assert(zc_gpu_reduce_f32(&t_4cpu, ZC_GPU_EXEC_CPU, 0u, 0, n, op, eval_f32_fn, &dctx, &r4c) == 0);
            assert(zc_gpu_reduce_f32(&t_1gpu, ZC_GPU_EXEC_GPU, 0u, 0, n, op, eval_f32_fn, &dctx, &r1g) == 0);
            assert(zc_gpu_reduce_f32(&t_4gpu, ZC_GPU_EXEC_GPUS, 0u, 0, n, op, eval_f32_fn, &dctx, &r4g) == 0);
            assert(zc_gpu_reduce_f32(&t_cpu2gpu, ZC_GPU_EXEC_ALL, 0u, 0, n, op, eval_f32_fn, &dctx, &rc2g) == 0);
            assert(zc_gpu_reduce_f32(&t_cpu4gpu, ZC_GPU_EXEC_ALL, 0u, 0, n, op, eval_f32_fn, &dctx, &rc4g) == 0);

            assert(f32_bits(r1c) == f32_bits(r4c));
            assert(f32_bits(r1c) == f32_bits(r1g));
            assert(f32_bits(r1c) == f32_bits(r4g));
            assert(f32_bits(r1c) == f32_bits(rc2g));
            assert(f32_bits(r1c) == f32_bits(rc4g));

            /* f64 exact IEEE-754 bit parity */
            double d1c = 0.0, d4c = 0.0, d1g = 0.0, d4g = 0.0, dc2g = 0.0, dc4g = 0.0;
            assert(zc_gpu_reduce_f64(&t_1cpu, ZC_GPU_EXEC_CPU, 0u, 0, n, op, eval_f64_fn, &dctx, &d1c) == 0);
            assert(zc_gpu_reduce_f64(&t_4cpu, ZC_GPU_EXEC_CPU, 0u, 0, n, op, eval_f64_fn, &dctx, &d4c) == 0);
            assert(zc_gpu_reduce_f64(&t_1gpu, ZC_GPU_EXEC_GPU, 0u, 0, n, op, eval_f64_fn, &dctx, &d1g) == 0);
            assert(zc_gpu_reduce_f64(&t_4gpu, ZC_GPU_EXEC_GPUS, 0u, 0, n, op, eval_f64_fn, &dctx, &d4g) == 0);
            assert(zc_gpu_reduce_f64(&t_cpu2gpu, ZC_GPU_EXEC_ALL, 0u, 0, n, op, eval_f64_fn, &dctx, &dc2g) == 0);
            assert(zc_gpu_reduce_f64(&t_cpu4gpu, ZC_GPU_EXEC_ALL, 0u, 0, n, op, eval_f64_fn, &dctx, &dc4g) == 0);

            assert(f64_bits(d1c) == f64_bits(d4c));
            assert(f64_bits(d1c) == f64_bits(d1g));
            assert(f64_bits(d1c) == f64_bits(d4g));
            assert(f64_bits(d1c) == f64_bits(dc2g));
            assert(f64_bits(d1c) == f64_bits(dc4g));
        }

        /* i64 ADD, MUL, XOR, MIN, MAX — exact integer parity */
        const ZcGpuRedOp i_ops[] = {
            ZC_GPU_RED_ADD, ZC_GPU_RED_MUL, ZC_GPU_RED_XOR, ZC_GPU_RED_MIN, ZC_GPU_RED_MAX
        };
        for (size_t oi = 0u; oi < 5u; ++oi) {
            ZcGpuRedOp op = i_ops[oi];
            int64_t i1c = 0, i4c = 0, i1g = 0, i4g = 0, ic2g = 0, ic4g = 0;
            assert(zc_gpu_reduce_i64(&t_1cpu, ZC_GPU_EXEC_CPU, 0u, 0, n, op, eval_i64_fn, &dctx, &i1c) == 0);
            assert(zc_gpu_reduce_i64(&t_4cpu, ZC_GPU_EXEC_CPU, 0u, 0, n, op, eval_i64_fn, &dctx, &i4c) == 0);
            assert(zc_gpu_reduce_i64(&t_1gpu, ZC_GPU_EXEC_GPU, 0u, 0, n, op, eval_i64_fn, &dctx, &i1g) == 0);
            assert(zc_gpu_reduce_i64(&t_4gpu, ZC_GPU_EXEC_GPUS, 0u, 0, n, op, eval_i64_fn, &dctx, &i4g) == 0);
            assert(zc_gpu_reduce_i64(&t_cpu2gpu, ZC_GPU_EXEC_ALL, 0u, 0, n, op, eval_i64_fn, &dctx, &ic2g) == 0);
            assert(zc_gpu_reduce_i64(&t_cpu4gpu, ZC_GPU_EXEC_ALL, 0u, 0, n, op, eval_i64_fn, &dctx, &ic4g) == 0);

            assert(i1c == i4c);
            assert(i1c == i1g);
            assert(i1c == i4g);
            assert(i1c == ic2g);
            assert(i1c == ic4g);
        }
    }

    /* Direct associativity check: (F0 * F1) * F2 == F0 * (F1 * F2) == Seq on non-associative f32 */
    ZcGpuDyadicFrontierF32 f0, f1, f2, fseq, f01, fl, f12, fr;
    zc_gpu_dyadic_init_f32(&f0);
    zc_gpu_dyadic_init_f32(&f1);
    zc_gpu_dyadic_init_f32(&f2);
    zc_gpu_dyadic_init_f32(&fseq);
    for (uint64_t b = 0u; b < 37u; ++b) {
        float v = data_f32[b * 13u];
        zc_gpu_dyadic_push_f32(&fseq, ZC_GPU_RED_ADD, v, 0u, b + 1u);
        if (b < 11u) {
            zc_gpu_dyadic_push_f32(&f0, ZC_GPU_RED_ADD, v, 0u, b + 1u);
        } else if (b < 24u) {
            zc_gpu_dyadic_push_f32(&f1, ZC_GPU_RED_ADD, v, 0u, b + 1u);
        } else {
            zc_gpu_dyadic_push_f32(&f2, ZC_GPU_RED_ADD, v, 0u, b + 1u);
        }
    }
    zc_gpu_dyadic_merge_f32(&f01, ZC_GPU_RED_ADD, &f0, &f1);
    zc_gpu_dyadic_merge_f32(&fl, ZC_GPU_RED_ADD, &f01, &f2);
    zc_gpu_dyadic_merge_f32(&f12, ZC_GPU_RED_ADD, &f1, &f2);
    zc_gpu_dyadic_merge_f32(&fr, ZC_GPU_RED_ADD, &f0, &f12);

    assert(fl.len == fseq.len && fr.len == fseq.len);
    for (uint32_t i = 0u; i < fseq.len; ++i) {
        assert(fl.h[i] == fseq.h[i] && fr.h[i] == fseq.h[i]);
        assert(fl.end_idx[i] == fseq.end_idx[i] && fr.end_idx[i] == fseq.end_idx[i]);
        assert(f32_bits(fl.val[i]) == f32_bits(fseq.val[i]));
        assert(f32_bits(fr.val[i]) == f32_bits(fseq.val[i]));
    }
    assert(f32_bits(zc_gpu_dyadic_finalize_f32(&fl, ZC_GPU_RED_ADD)) ==
           f32_bits(zc_gpu_dyadic_finalize_f32(&fseq, ZC_GPU_RED_ADD)));
    assert(f32_bits(zc_gpu_dyadic_finalize_f32(&fr, ZC_GPU_RED_ADD)) ==
           f32_bits(zc_gpu_dyadic_finalize_f32(&fseq, ZC_GPU_RED_ADD)));

    /* Auto-topology convenience wrappers check */
    float auto_f32 = zc_gpu_reduce_f32_auto(ZC_GPU_EXEC_ALL, 0u, 0, 1000, ZC_GPU_RED_ADD, eval_f32_fn, &dctx);
    float ref_f32 = 0.0f;
    assert(zc_gpu_reduce_f32(&t_1cpu, ZC_GPU_EXEC_CPU, 0u, 0, 1000, ZC_GPU_RED_ADD, eval_f32_fn, &dctx, &ref_f32) == 0);
    assert(f32_bits(auto_f32) == f32_bits(ref_f32));

    printf("[PASS] test_bit_exact_heterogeneous_reductions (1CPU == 4CPU == 1GPU == 4GPU == CPU+2GPU == CPU+4GPU)\n");
}

/* =========================================================================
 * Test 7: Wave 2 ExBLAS TwoSum FPE, ReproBLAS 6-Word Accumulator & SimDst #0
 * ========================================================================= */
typedef struct ReproDataCtx {
    const double *vals;
    size_t        len;
} ReproDataCtx;

static double eval_repro_fwd(int64_t idx, void *uctx) {
    const ReproDataCtx *c = (const ReproDataCtx *)uctx;
    return c->vals[(size_t)idx];
}

static double eval_repro_rev(int64_t idx, void *uctx) {
    const ReproDataCtx *c = (const ReproDataCtx *)uctx;
    return c->vals[c->len - 1u - (size_t)idx];
}

static void test_exblas_reproblas_and_sim_dst(void) {
    /* 7a. ExBLAS Knuth TwoSum EFT exact error capture */
    double err = 0.0;
    double s = zc_f64_two_sum(1e16, 1.0, &err);
    assert(s == 1e16);
    assert(err == 1.0);

    ZcExBlasFpe6 fpe;
    zc_exblas_fpe6_init(&fpe);
    zc_exblas_fpe6_add(&fpe, 1e16);
    zc_exblas_fpe6_add(&fpe, 1.0);
    zc_exblas_fpe6_add(&fpe, -1e16);
    zc_exblas_fpe6_add(&fpe, 0.25);
    assert(f64_bits(zc_exblas_fpe6_sum(&fpe)) == f64_bits(1.25));

    /* 7b. Catastrophic cancellation + arbitrary permutation & tree invariance */
    static const double tricky[12] = {
        1e100, 1.0, -1e100, 1e-16, 1e16, -1e16, 0.125, -0.0625,
        1e-100, 3.5, -1e-100, 0.4375
    };
    /* Exact mathematical sum: 1.0 + 1e-16 + 0.125 - 0.0625 + 3.5 + 0.4375 = 5.0 + 1e-16 */
    ZcReproAccF64 acc_fwd, acc_rev, acc_a, acc_b, acc_c, acc_ab, acc_bc, acc_l, acc_r;
    zc_repro_acc_init(&acc_fwd);
    zc_repro_acc_init(&acc_rev);
    zc_repro_acc_init(&acc_a);
    zc_repro_acc_init(&acc_b);
    zc_repro_acc_init(&acc_c);

    for (size_t i = 0u; i < 12u; ++i) {
        zc_repro_acc_add(&acc_fwd, tricky[i]);
        zc_repro_acc_add(&acc_rev, tricky[11u - i]);
        if (i < 4u) {
            zc_repro_acc_add(&acc_a, tricky[i]);
        } else if (i < 8u) {
            zc_repro_acc_add(&acc_b, tricky[i]);
        } else {
            zc_repro_acc_add(&acc_c, tricky[i]);
        }
    }
    zc_repro_acc_merge(&acc_ab, &acc_a, &acc_b);
    zc_repro_acc_merge(&acc_l, &acc_ab, &acc_c);
    zc_repro_acc_merge(&acc_bc, &acc_b, &acc_c);
    zc_repro_acc_merge(&acc_r, &acc_a, &acc_bc);

    double res_fwd = zc_repro_acc_finalize(&acc_fwd);
    double res_rev = zc_repro_acc_finalize(&acc_rev);
    double res_l   = zc_repro_acc_finalize(&acc_l);
    double res_r   = zc_repro_acc_finalize(&acc_r);
    double exact_expect = 5.0 + 1e-16;
    assert(f64_bits(res_fwd) == f64_bits(exact_expect));
    assert(f64_bits(res_rev) == f64_bits(res_fwd));
    assert(f64_bits(res_l)   == f64_bits(res_fwd));
    assert(f64_bits(res_r)   == f64_bits(res_fwd));

    /* 7c. Topology-independent parallel reduction across 1CPU, 4GPU, uneven CPU+3GPU, and reversed input */
    static double ill_cond[2048];
    for (size_t i = 0u; i < 2048u; ++i) {
        if ((i & 3u) == 0u) {
            ill_cond[i] = 1e15 + (double)(i % 97u) * 0.0625;
        } else if ((i & 3u) == 1u) {
            ill_cond[i] = -1e15;
        } else if ((i & 3u) == 2u) {
            ill_cond[i] = ((double)((i * 73u) % 251u) - 125.0) * 1e-6;
        } else {
            ill_cond[i] = ((i & 4u) ? 1.0 : -1.0) * 1e-12 * (double)(i + 1u);
        }
    }
    ReproDataCtx rctx = { ill_cond, 2048u };

    ZcGpuTopology t1, t4, thet;
    const uint32_t w1[1] = {1u};
    const uint32_t w4[4] = {1u, 1u, 1u, 1u};
    const uint32_t whet[3] = {7u, 2u, 5u};
    assert(zc_gpu_topology_init_simulated(&t1, 1u, w1, 1u, ZC_GPU_MEM_UMA_COHERENT) == 0);
    assert(zc_gpu_topology_init_simulated(&t4, 4u, w4, 1u, ZC_GPU_MEM_UMA_COHERENT) == 0);
    assert(zc_gpu_topology_init_simulated(&thet, 3u, whet, 3u, ZC_GPU_MEM_DISCRETE_PCIE) == 0);

    double s_1 = 0.0, s_4 = 0.0, s_het = 0.0, s_rev = 0.0;
    assert(zc_gpu_reduce_f64_repro(&t1, ZC_GPU_EXEC_CPU, 0u, 0, 2048, eval_repro_fwd, &rctx, &s_1) == 0);
    assert(zc_gpu_reduce_f64_repro(&t4, ZC_GPU_EXEC_GPUS, 0u, 0, 2048, eval_repro_fwd, &rctx, &s_4) == 0);
    assert(zc_gpu_reduce_f64_repro(&thet, ZC_GPU_EXEC_ALL, 0u, 0, 2048, eval_repro_fwd, &rctx, &s_het) == 0);
    assert(zc_gpu_reduce_f64_repro(&thet, ZC_GPU_EXEC_ALL, 0u, 0, 2048, eval_repro_rev, &rctx, &s_rev) == 0);
    assert(f64_bits(s_1) == f64_bits(s_4));
    assert(f64_bits(s_1) == f64_bits(s_het));
    assert(f64_bits(s_1) == f64_bits(s_rev));

    /* 7d. ZcSimDst Backend #0 deterministic replay parity */
    ZcGpuTopology sim_topo;
    const uint32_t sw[2] = {3u, 5u};
    assert(zc_gpu_topology_init_sim_dst(&sim_topo, 2u, sw, 1u) == 0);
    assert(sim_topo.devices[0].backend == ZC_GPU_BACKEND_SIM_DST);
    assert(sim_topo.devices[1].backend == ZC_GPU_BACKEND_SIM_DST);
    assert(ZC_GPU_BACKEND_SIM_DST == 0);

    static float sim_in[256], sim_out_a[256], sim_out_b[256];
    for (int i = 0; i < 256; ++i) {
        sim_in[i] = (float)(i - 128) * 0.25f;
        sim_out_a[i] = 0.0f;
        sim_out_b[i] = 0.0f;
    }
    ZcGpuSimDstHook hook_a, hook_b;
    zc_gpu_sim_dst_init(&hook_a, UINT64_C(0x5EED123456789ABC), false);
    zc_gpu_sim_dst_init(&hook_b, UINT64_C(0x5EED123456789ABC), true);

    StencilCtx sc_a = { sim_in, sim_out_a };
    StencilCtx sc_b = { sim_in, sim_out_b };
    assert(zc_gpu_sim_dst_dispatch_for(&sim_topo, &hook_a, ZC_GPU_EXEC_ALL, 0u,
                                       1, 255, 1, stencil1d_kernel, &sc_a) == 0);
    assert(zc_gpu_sim_dst_dispatch_for(&sim_topo, &hook_b, ZC_GPU_EXEC_ALL, 0u,
                                       1, 255, 1, stencil1d_kernel, &sc_b) == 0);
    assert(hook_a.trace_digest == hook_b.trace_digest);
    assert(hook_a.virtual_clock_ns == hook_b.virtual_clock_ns);
    assert(hook_a.step_count == 3u && hook_b.step_count == 3u);
    assert(memcmp(sim_out_a, sim_out_b, sizeof(sim_out_a)) == 0);

    printf("[PASS] test_exblas_reproblas_and_sim_dst (repro_sum=%.17g, sim_dst_digest=0x%016llx)\n",
           s_1, (unsigned long long)hook_a.trace_digest);
}

int main(void) {
    test_discovery_and_probes();
    test_sharding_1d_and_2d();
    test_halo_bounds_and_stencil();
    test_devbuf_in_flight_and_uma();
    test_three_stage_dma_pipeline();
    test_bit_exact_heterogeneous_reductions();
    test_exblas_reproblas_and_sim_dst();
    printf("ALL ZC WALL 2 GPU RUNTIME TESTS PASSED.\n");
    return 0;
}
