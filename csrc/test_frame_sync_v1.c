#include <assert.h>
#include <stdio.h>
#include <stdint.h>
#include <string.h>

#include "zc_frame_sync_v1.h"

static void run_synthetic_frame(zc_fs_ctx_t *ctx,
                                uint64_t frame_id,
                                uint64_t start_ns,
                                uint64_t sim_dur_ns,
                                uint64_t sub_dur_ns,
                                uint64_t gpu_queue_ns,
                                uint64_t gpu_dur_ns,
                                uint64_t reproj_dur_ns,
                                uint64_t wake_err_ns,
                                uint32_t present_missed) {
    uint64_t planned_wake = start_ns;
    uint64_t wake_actual = planned_wake + wake_err_ns;
    uint64_t sim_start = wake_actual;
    uint64_t sim_end = sim_start + sim_dur_ns;
    uint64_t sub_start = sim_end;
    uint64_t sub_end = sub_start + sub_dur_ns;
    uint64_t gpu_start = sub_end + gpu_queue_ns;
    uint64_t gpu_end = gpu_start + gpu_dur_ns;
    uint64_t reproj_start = gpu_end;
    uint64_t reproj_end = reproj_start + reproj_dur_ns;
    uint64_t pres_req = sub_end;
    uint64_t pres_act = reproj_end + 100u * ZC_FS_NS_PER_US;

    assert(zc_fs_begin_frame(ctx, frame_id, start_ns, wake_actual, planned_wake) == ZC_FS_OK);
    assert(zc_fs_mark_sim(ctx, frame_id, sim_start, sim_end) == ZC_FS_OK);
    assert(zc_fs_mark_submit(ctx, frame_id, sub_start, sub_end) == ZC_FS_OK);
    assert(zc_fs_mark_gpu_times(ctx, frame_id, gpu_start, gpu_end, reproj_start, reproj_end) == ZC_FS_OK);
    assert(zc_fs_mark_present(ctx, frame_id, pres_req, pres_act, present_missed) == ZC_FS_OK);
    assert(zc_fs_retire_frame(ctx, frame_id) == ZC_FS_OK);
}

static void test_wait_calculation_and_clamps(void) {
    zc_fs_ctx_t ctx;
    zc_fs_config_t cfg;
    zc_fs_default_config(&cfg);
    cfg.safety_margin_ns = 500u * ZC_FS_NS_PER_US;
    cfg.spin_threshold_ns = 250u * ZC_FS_NS_PER_US;
    cfg.max_wait_ns = 20u * ZC_FS_NS_PER_MS;
    assert(zc_fs_init(&ctx, &cfg, 1920u, 1080u) == ZC_FS_OK);

    /* Prime GPU-bound frame: CPU=2ms, GPU=12ms, queue=4ms */
    uint64_t t = 100u * ZC_FS_NS_PER_MS;
    for (uint64_t i = 1u; i <= 4u; ++i) {
        run_synthetic_frame(&ctx, i, t,
                            1u * ZC_FS_NS_PER_MS, 1u * ZC_FS_NS_PER_MS,
                            4u * ZC_FS_NS_PER_MS, 12u * ZC_FS_NS_PER_MS,
                            0u, 0u, 0u);
        t += 12u * ZC_FS_NS_PER_MS;
    }

    /* Normal wait: passive + bounded active spin */
    zc_fs_wait_plan_t plan;
    uint64_t now_early = ctx.last_gpu_predicted_end_ns - 10u * ZC_FS_NS_PER_MS;
    assert(zc_fs_compute_wait(&ctx, now_early, &plan) == ZC_FS_OK);
    assert(plan.bound == ZC_FS_BOUND_GPU);
    assert(plan.total_wait_ns > 0u);
    assert(plan.active_spin_ns == cfg.spin_threshold_ns);
    assert(plan.passive_sleep_ns + plan.active_spin_ns == plan.total_wait_ns);
    assert(plan.clamped_zero == 0u);
    assert(plan.clamped_max == 0u);

    /* Negative / late protection: clamp to zero immediately */
    uint64_t now_late = ctx.last_gpu_predicted_end_ns + 2u * ZC_FS_NS_PER_MS;
    assert(zc_fs_compute_wait(&ctx, now_late, &plan) == ZC_FS_OK);
    assert(plan.total_wait_ns == 0u);
    assert(plan.passive_sleep_ns == 0u);
    assert(plan.active_spin_ns == 0u);
    assert(plan.clamped_zero == 1u);

    /* Excessive wait protection: clamp to max_wait_ns */
    uint64_t now_very_early = ctx.last_gpu_predicted_end_ns - 100u * ZC_FS_NS_PER_MS;
    assert(zc_fs_compute_wait(&ctx, now_very_early, &plan) == ZC_FS_OK);
    assert(plan.total_wait_ns == cfg.max_wait_ns);
    assert(plan.clamped_max == 1u);
    assert(plan.passive_sleep_ns + plan.active_spin_ns == cfg.max_wait_ns);
}

static void test_gpu_vs_cpu_bound_and_aggressive(void) {
    zc_fs_ctx_t ctx;
    zc_fs_config_t cfg;
    zc_fs_default_config(&cfg);
    cfg.ema_shift = 1u;
    assert(zc_fs_init(&ctx, &cfg, 1920u, 1080u) == ZC_FS_OK);

    /* GPU-bound: CPU=2ms, GPU=10ms */
    uint64_t t = 50u * ZC_FS_NS_PER_MS;
    for (uint64_t i = 1u; i <= 6u; ++i) {
        run_synthetic_frame(&ctx, i, t,
                            1u * ZC_FS_NS_PER_MS, 1u * ZC_FS_NS_PER_MS,
                            3u * ZC_FS_NS_PER_MS, 10u * ZC_FS_NS_PER_MS,
                            0u, 100u * ZC_FS_NS_PER_US, 0u);
        t += 10u * ZC_FS_NS_PER_MS;
    }

    zc_fs_wait_plan_t std_plan, agg_plan;
    uint64_t query_now = ctx.last_gpu_predicted_end_ns - 9u * ZC_FS_NS_PER_MS;
    assert(zc_fs_compute_wait(&ctx, query_now, &std_plan) == ZC_FS_OK);
    assert(std_plan.bound == ZC_FS_BOUND_GPU);
    assert(std_plan.mode == ZC_FS_MODE_STANDARD);
    assert(std_plan.total_wait_ns > 0u);

    /* Aggressive mode uses smaller safety margin => longer wait (later wake) */
    zc_fs_set_aggressive(&ctx, 1u);
    assert(zc_fs_compute_wait(&ctx, query_now, &agg_plan) == ZC_FS_OK);
    assert(agg_plan.mode == ZC_FS_MODE_AGGRESSIVE);
    assert(agg_plan.total_wait_ns > std_plan.total_wait_ns);
    zc_fs_set_aggressive(&ctx, 0u);

    /* Transition to CPU-bound: CPU=14ms, GPU=3ms */
    for (uint64_t i = 7u; i <= 20u; ++i) {
        run_synthetic_frame(&ctx, i, t,
                            10u * ZC_FS_NS_PER_MS, 4u * ZC_FS_NS_PER_MS,
                            0u, 3u * ZC_FS_NS_PER_MS,
                            0u, 0u, 0u);
        t += 14u * ZC_FS_NS_PER_MS;
    }

    zc_fs_wait_plan_t cpu_plan;
    assert(zc_fs_compute_wait(&ctx, ctx.last_submit_end_ns, &cpu_plan) == ZC_FS_OK);
    assert(cpu_plan.bound == ZC_FS_BOUND_CPU);
    assert(cpu_plan.total_wait_ns == 0u);
    assert(cpu_plan.clamped_zero == 1u);
}

static void test_rolling_average_and_telemetry(void) {
    zc_fs_ctx_t ctx;
    assert(zc_fs_init(&ctx, NULL, 1280u, 720u) == ZC_FS_OK);

    uint64_t t = 10u * ZC_FS_NS_PER_MS;
    for (uint64_t i = 1u; i <= 8u; ++i) {
        run_synthetic_frame(&ctx, i, t,
                            1u * ZC_FS_NS_PER_MS, 1u * ZC_FS_NS_PER_MS,
                            2u * ZC_FS_NS_PER_MS, 8u * ZC_FS_NS_PER_MS,
                            500u * ZC_FS_NS_PER_US, 100u * ZC_FS_NS_PER_US, 0u);
        t += 10u * ZC_FS_NS_PER_MS;
    }

    zc_fs_telemetry_t tel;
    zc_fs_get_telemetry(&ctx, &tel);
    assert(tel.frames_completed == 8u);
    assert(tel.avg_sim_ns == 1u * ZC_FS_NS_PER_MS);
    assert(tel.avg_submit_ns == 1u * ZC_FS_NS_PER_MS);
    assert(tel.avg_cpu_prep_ns == 2u * ZC_FS_NS_PER_MS);
    assert(tel.avg_gpu_queue_ns == 2u * ZC_FS_NS_PER_MS);
    assert(tel.avg_gpu_exec_ns == 8u * ZC_FS_NS_PER_MS);
    assert(tel.avg_reproj_gpu_ns == 500u * ZC_FS_NS_PER_US);
    assert(tel.avg_wake_error_ns == 100u * ZC_FS_NS_PER_US);
    assert(tel.in_flight_count == 0u);
    assert(tel.dropped_frames == 0u);
}

static void test_vsync_vrr_and_explicit_cap(void) {
    zc_fs_ctx_t ctx;
    zc_fs_config_t cfg;
    zc_fs_default_config(&cfg);
    cfg.sync_mode = ZC_FS_SYNC_VSYNC;
    cfg.display_refresh_period_ns = 16666667u; /* 60 Hz */
    assert(zc_fs_init(&ctx, &cfg, 1920u, 1080u) == ZC_FS_OK);

    /* Prime light workload: CPU=2ms, GPU=5ms */
    uint64_t t = 100u * ZC_FS_NS_PER_MS;
    for (uint64_t i = 1u; i <= 4u; ++i) {
        run_synthetic_frame(&ctx, i, t,
                            1u * ZC_FS_NS_PER_MS, 1u * ZC_FS_NS_PER_MS,
                            0u, 5u * ZC_FS_NS_PER_MS, 0u, 0u, 0u);
        t += 16666667u;
    }

    zc_fs_wait_plan_t plan;
    assert(zc_fs_compute_wait(&ctx, ctx.last_present_actual_ns + 1u * ZC_FS_NS_PER_MS, &plan) == ZC_FS_OK);
    assert(plan.bound == ZC_FS_BOUND_PRESENT);
    assert(plan.effective_target_period_ns == cfg.display_refresh_period_ns);
    assert(plan.total_wait_ns > 0u);

    /* Switch to VRR + V-Sync: auto cap slightly below max Hz (e.g. 144Hz = 6944444ns) */
    zc_fs_notify_display_mode_change(&ctx, ZC_FS_SYNC_VRR_VSYNC, 6944444u, 20000000u);
    zc_fs_telemetry_t tel;
    zc_fs_get_telemetry(&ctx, &tel);
    assert(tel.recalib_frames_remaining == cfg.recalib_warmup_frames);
    assert(tel.vrr_effective_cap_period_ns > 6944444u);

    /* During recalibration warmup, wait is forced to 0 */
    assert(zc_fs_compute_wait(&ctx, t, &plan) == ZC_FS_OK);
    assert(plan.total_wait_ns == 0u);
    assert(plan.clamped_zero == 1u);

    /* Complete warmup frames (light 3ms GPU workload fits well inside 144Hz VRR cap) */
    for (uint64_t i = 5u; i <= 5u + cfg.recalib_warmup_frames; ++i) {
        run_synthetic_frame(&ctx, i, t,
                            1u * ZC_FS_NS_PER_MS, 1u * ZC_FS_NS_PER_MS,
                            0u, 3u * ZC_FS_NS_PER_MS, 0u, 0u, 0u);
        t += 7500000u;
    }
    assert(zc_fs_compute_wait(&ctx, ctx.last_present_actual_ns + 500u * ZC_FS_NS_PER_US, &plan) == ZC_FS_OK);
    assert(plan.mode == ZC_FS_MODE_CAPPED);
    assert(plan.effective_target_period_ns > 6944444u);
    assert(plan.total_wait_ns > 0u);

    /* Explicit FPS cap: 30 FPS (33.33ms) */
    ctx.cfg.sync_mode = ZC_FS_SYNC_NONE;
    ctx.cfg.explicit_cap_period_ns = 33333333u;
    assert(zc_fs_compute_wait(&ctx, ctx.last_present_actual_ns + 1u * ZC_FS_NS_PER_MS, &plan) == ZC_FS_OK);
    assert(plan.mode == ZC_FS_MODE_CAPPED);
    assert(plan.bound == ZC_FS_BOUND_PRESENT);
    assert(plan.effective_target_period_ns == 33333333u);
    assert(plan.total_wait_ns > 20u * ZC_FS_NS_PER_MS);
}

static void test_dropped_frames_preserve_history(void) {
    zc_fs_ctx_t ctx;
    zc_fs_config_t cfg;
    zc_fs_default_config(&cfg);
    cfg.display_refresh_period_ns = 16666667u;
    assert(zc_fs_init(&ctx, &cfg, 1920u, 1080u) == ZC_FS_OK);

    uint64_t t = 50u * ZC_FS_NS_PER_MS;
    for (uint64_t i = 1u; i <= 4u; ++i) {
        run_synthetic_frame(&ctx, i, t,
                            1u * ZC_FS_NS_PER_MS, 1u * ZC_FS_NS_PER_MS,
                            1u * ZC_FS_NS_PER_MS, 8u * ZC_FS_NS_PER_MS, 0u, 0u, 0u);
        t += 10u * ZC_FS_NS_PER_MS;
    }

    uint64_t prev_avg_cpu = 0u;
    zc_fs_telemetry_t tel;
    zc_fs_get_telemetry(&ctx, &tel);
    prev_avg_cpu = tel.avg_cpu_prep_ns;
    assert(prev_avg_cpu == 2u * ZC_FS_NS_PER_MS);

    /* Missed present frame */
    run_synthetic_frame(&ctx, 5u, t,
                        1u * ZC_FS_NS_PER_MS, 1u * ZC_FS_NS_PER_MS,
                        1u * ZC_FS_NS_PER_MS, 8u * ZC_FS_NS_PER_MS, 0u, 0u, 1u);

    /* Immediately next wait is suppressed to catch up */
    zc_fs_wait_plan_t plan;
    assert(zc_fs_compute_wait(&ctx, t, &plan) == ZC_FS_OK);
    assert(plan.total_wait_ns == 0u);
    assert(plan.clamped_zero == 1u);

    /* Rolling history was NOT violently wiped */
    zc_fs_get_telemetry(&ctx, &tel);
    assert(tel.dropped_frames >= 1u);
    assert(tel.avg_cpu_prep_ns == 2u * ZC_FS_NS_PER_MS);
    assert(tel.avg_gpu_exec_ns == 8u * ZC_FS_NS_PER_MS);
}

static void test_resolution_change_resets_gpu_only(void) {
    zc_fs_ctx_t ctx;
    assert(zc_fs_init(&ctx, NULL, 1280u, 720u) == ZC_FS_OK);

    uint64_t t = 50u * ZC_FS_NS_PER_MS;
    for (uint64_t i = 1u; i <= 4u; ++i) {
        run_synthetic_frame(&ctx, i, t,
                            1u * ZC_FS_NS_PER_MS, 1u * ZC_FS_NS_PER_MS,
                            2u * ZC_FS_NS_PER_MS, 10u * ZC_FS_NS_PER_MS, 0u, 0u, 0u);
        t += 12u * ZC_FS_NS_PER_MS;
    }

    zc_fs_notify_resolution_change(&ctx, 3840u, 2160u);
    zc_fs_telemetry_t tel;
    zc_fs_get_telemetry(&ctx, &tel);
    assert(tel.resolution_resets == 1u);
    assert(tel.ema_gpu_exec_ns == 0u);
    assert(tel.avg_gpu_exec_ns == 0u);
    assert(tel.avg_cpu_prep_ns == 2u * ZC_FS_NS_PER_MS);
    assert(tel.recalib_frames_remaining > 0u);
}

static void test_clock_drift_and_aberrant_timestamps(void) {
    zc_fs_ctx_t ctx;
    zc_fs_config_t cfg;
    zc_fs_default_config(&cfg);
    cfg.max_clock_drift_ns = 200u * ZC_FS_NS_PER_US;
    cfg.max_inflight_fallback = 2u;
    assert(zc_fs_init(&ctx, &cfg, 1920u, 1080u) == ZC_FS_OK);

    /* Prime baseline */
    run_synthetic_frame(&ctx, 1u, 10u * ZC_FS_NS_PER_MS,
                        1u * ZC_FS_NS_PER_MS, 1u * ZC_FS_NS_PER_MS,
                        1u * ZC_FS_NS_PER_MS, 10u * ZC_FS_NS_PER_MS, 0u, 0u, 0u);

    /* Reject backward timestamp */
    assert(zc_fs_begin_frame(&ctx, 2u, 20u * ZC_FS_NS_PER_MS, 20u * ZC_FS_NS_PER_MS, 20u * ZC_FS_NS_PER_MS) == ZC_FS_OK);
    assert(zc_fs_mark_sim(&ctx, 2u, 25u * ZC_FS_NS_PER_MS, 20u * ZC_FS_NS_PER_MS) == ZC_FS_ERR_BAD_TIME);
    assert(zc_fs_mark_gpu_times(&ctx, 2u, 30u * ZC_FS_NS_PER_MS, 25u * ZC_FS_NS_PER_MS, 0u, 0u) == ZC_FS_ERR_BAD_TIME);

    /* Non-monotonic frame_id rejected */
    assert(zc_fs_begin_frame(&ctx, 2u, 21u * ZC_FS_NS_PER_MS, 21u * ZC_FS_NS_PER_MS, 21u * ZC_FS_NS_PER_MS) == ZC_FS_ERR_BAD_FRAME_ID);

    /* Trigger excessive clock drift => CPU fallback */
    zc_fs_update_clock_sync(&ctx, 5000, 500u * ZC_FS_NS_PER_US, 1u);
    zc_fs_telemetry_t tel;
    zc_fs_get_telemetry(&ctx, &tel);
    assert(tel.clock_fallback_active == 1u);
    assert(tel.clock_fallback_events == 1u);
    assert(tel.rejected_samples == 3u);

    /* Add another in-flight frame to reach fallback limit (2) */
    assert(zc_fs_begin_frame(&ctx, 3u, 22u * ZC_FS_NS_PER_MS, 22u * ZC_FS_NS_PER_MS, 22u * ZC_FS_NS_PER_MS) == ZC_FS_OK);
    zc_fs_wait_plan_t plan;
    assert(zc_fs_compute_wait(&ctx, 22u * ZC_FS_NS_PER_MS, &plan) == ZC_FS_OK);
    assert(plan.used_cpu_fallback == 1u);
    assert(plan.total_wait_ns > 0u);
}

static void test_v2_budget_coupling_and_hot_disable(void) {
    zc_fs_ctx_t ctx;
    assert(zc_fs_init(&ctx, NULL, 1920u, 1080u) == ZC_FS_OK);

    uint64_t t = 50u * ZC_FS_NS_PER_MS;
    for (uint64_t i = 1u; i <= 4u; ++i) {
        run_synthetic_frame(&ctx, i, t,
                            1u * ZC_FS_NS_PER_MS, 1u * ZC_FS_NS_PER_MS,
                            1u * ZC_FS_NS_PER_MS, 10u * ZC_FS_NS_PER_MS, 0u, 0u, 0u);
        t += 12u * ZC_FS_NS_PER_MS;
    }

    zc_fs_wait_plan_t without_v2, with_v2, bypassed;
    uint64_t now = ctx.last_gpu_predicted_end_ns - 8u * ZC_FS_NS_PER_MS;
    assert(zc_fs_compute_wait(&ctx, now, &without_v2) == ZC_FS_OK);

    /* Coupling v2 budget: 1ms extra CPU prep shifts start earlier */
    zc_fs_v2_budget_t b = { 1u, 1u * ZC_FS_NS_PER_MS, 1u * ZC_FS_NS_PER_MS };
    zc_fs_set_v2_budget(&ctx, &b);
    assert(zc_fs_compute_wait(&ctx, now, &with_v2) == ZC_FS_OK);
    assert(with_v2.total_wait_ns < without_v2.total_wait_ns);

    /* Hot disable */
    zc_fs_set_enabled(&ctx, 0u);
    assert(zc_fs_compute_wait(&ctx, now, &bypassed) == ZC_FS_OK);
    assert(bypassed.mode == ZC_FS_MODE_BYPASS);
    assert(bypassed.total_wait_ns == 0u);

    zc_fs_telemetry_t tel;
    zc_fs_get_telemetry(&ctx, &tel);
    assert(tel.bypass_count == 1u);
    assert(tel.mode_transitions >= 1u);

    /* Hot re-enable */
    zc_fs_set_enabled(&ctx, 1u);
    assert(zc_fs_compute_wait(&ctx, now, &with_v2) == ZC_FS_OK);
    assert(with_v2.mode == ZC_FS_MODE_STANDARD);
}

int main(void) {
    test_wait_calculation_and_clamps();
    test_gpu_vs_cpu_bound_and_aggressive();
    test_rolling_average_and_telemetry();
    test_vsync_vrr_and_explicit_cap();
    test_dropped_frames_preserve_history();
    test_resolution_change_resets_gpu_only();
    test_clock_drift_and_aberrant_timestamps();
    test_v2_budget_coupling_and_hot_disable();
    printf("PASS: test_frame_sync_v1 (8/8 suites)\n");
    return 0;
}
