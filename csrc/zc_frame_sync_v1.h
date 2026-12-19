#ifndef ZC_FRAME_SYNC_V1_H
#define ZC_FRAME_SYNC_V1_H

/*
 * Module v1: Render Queue Regulation & Frame Synchronization
 *
 * Cleanroom ISO C11 implementation derived solely from the validated
 * functional specification.
 * - Zero dynamic allocation (static bounded ring buffers only)
 * - Zero floating-point arithmetic (pure integer timestamps & ratios)
 * - Strictly decoupled from Module v2 (optional budget coupling via struct)
 */

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define ZC_FS_HISTORY_CAPACITY   32u
#define ZC_FS_INFLIGHT_CAPACITY  16u
#define ZC_FS_NS_PER_US          UINT64_C(1000)
#define ZC_FS_NS_PER_MS          UINT64_C(1000000)
#define ZC_FS_NS_PER_SEC         UINT64_C(1000000000)

typedef enum zc_fs_mode {
    ZC_FS_MODE_BYPASS     = 0,
    ZC_FS_MODE_STANDARD   = 1,
    ZC_FS_MODE_AGGRESSIVE = 2,
    ZC_FS_MODE_CAPPED     = 3
} zc_fs_mode_t;

typedef enum zc_fs_display_sync {
    ZC_FS_SYNC_NONE      = 0,
    ZC_FS_SYNC_VSYNC     = 1,
    ZC_FS_SYNC_VRR_VSYNC = 2
} zc_fs_display_sync_t;

typedef enum zc_fs_bound {
    ZC_FS_BOUND_UNKNOWN = 0,
    ZC_FS_BOUND_CPU     = 1,
    ZC_FS_BOUND_GPU     = 2,
    ZC_FS_BOUND_PRESENT = 3
} zc_fs_bound_t;

typedef enum zc_fs_status {
    ZC_FS_OK               = 0,
    ZC_FS_ERR_NULL         = 1,
    ZC_FS_ERR_BAD_FRAME_ID = 2,
    ZC_FS_ERR_BAD_TIME     = 3,
    ZC_FS_ERR_NOT_FOUND    = 4,
    ZC_FS_ERR_FULL         = 5
} zc_fs_status_t;

/*
 * Optional timing budget supplied by Module v2 (late reprojection).
 * No dependency on Module v2 headers or types.
 */
typedef struct zc_fs_v2_budget {
    uint32_t active;
    uint64_t cpu_prep_ns;
    uint64_t gpu_exec_ns;
} zc_fs_v2_budget_t;

/*
 * Configuration parameters (all integer, nanoseconds or permille).
 */
typedef struct zc_fs_config {
    uint32_t enabled;
    uint32_t aggressive_mode;
    zc_fs_display_sync_t sync_mode;

    uint64_t display_refresh_period_ns;   /* e.g. 16666667 for 60 Hz, 6944444 for 144 Hz */
    uint64_t vrr_min_refresh_period_ns;   /* lower-freq bound of VRR window (0 = auto) */
    uint32_t vrr_headroom_permille;       /* auto cap margin below max Hz (e.g. 30 = 3%) */
    uint64_t explicit_cap_period_ns;      /* 0 = disabled */

    uint64_t safety_margin_ns;            /* base guard margin for standard mode */
    uint64_t aggressive_margin_ns;        /* tighter guard margin for aggressive mode */
    uint64_t spin_threshold_ns;           /* max final active spin interval */
    uint64_t max_wait_ns;                 /* upper safety clamp for wait duration */
    uint64_t max_sample_duration_ns;      /* sanity ceiling for aberrant timestamps */
    uint64_t max_clock_drift_ns;          /* threshold triggering CPU fallback */

    uint32_t dropped_frame_factor_permille; /* e.g. 1500 = 1.5x target period */
    uint32_t recalib_warmup_frames;       /* frames to re-prime after mode/res change */
    uint32_t max_inflight_fallback;       /* max frames in flight in CPU fallback mode */
    uint32_t ema_shift;                   /* EMA smoothing factor (1/2^shift) */
} zc_fs_config_t;

/*
 * Wait plan returned prior to input sampling of the next frame.
 */
typedef struct zc_fs_wait_plan {
    uint64_t total_wait_ns;
    uint64_t passive_sleep_ns;
    uint64_t active_spin_ns;
    uint64_t target_start_ns;
    uint64_t effective_target_period_ns;
    zc_fs_mode_t mode;
    zc_fs_bound_t bound;
    uint32_t clamped_zero;
    uint32_t clamped_max;
    uint32_t used_cpu_fallback;
} zc_fs_wait_plan_t;

/*
 * Per-frame phase timestamps (monotone clock in nanoseconds).
 */
typedef struct zc_fs_frame_markers {
    uint64_t frame_id;
    uint32_t active;
    uint32_t present_missed;
    uint32_t gpu_timestamps_ready;
    uint32_t retired;

    uint64_t sleep_start_ns;
    uint64_t sleep_end_ns;
    uint64_t planned_wake_ns;

    uint64_t sim_start_ns;
    uint64_t sim_end_ns;

    uint64_t submit_start_ns;
    uint64_t submit_end_ns;

    uint64_t gpu_start_ns;       /* in CPU clock domain after calibration */
    uint64_t gpu_end_ns;         /* in CPU clock domain after calibration */

    uint64_t late_pose_sample_ns;
    uint64_t reproj_start_ns;
    uint64_t reproj_end_ns;

    uint64_t present_request_ns;
    uint64_t present_actual_ns;
} zc_fs_frame_markers_t;

/*
 * Rolling history sample storing validated phase durations.
 */
typedef struct zc_fs_history_sample {
    uint64_t sim_ns;
    uint64_t submit_ns;
    uint64_t cpu_prep_ns;
    uint64_t gpu_queue_wait_ns;
    uint64_t gpu_exec_ns;
    uint64_t reproj_gpu_ns;
    uint64_t wake_error_ns;
    uint64_t total_latency_ns;
} zc_fs_history_sample_t;

/*
 * Observable telemetry snapshot.
 */
typedef struct zc_fs_telemetry {
    uint64_t last_wait_ns;
    uint64_t last_passive_sleep_ns;
    uint64_t last_active_spin_ns;

    uint64_t avg_sim_ns;
    uint64_t avg_submit_ns;
    uint64_t avg_cpu_prep_ns;
    uint64_t avg_gpu_queue_ns;
    uint64_t avg_gpu_exec_ns;
    uint64_t avg_reproj_gpu_ns;
    uint64_t avg_wake_error_ns;
    uint64_t avg_total_latency_ns;

    uint64_t ema_cpu_prep_ns;
    uint64_t ema_gpu_exec_ns;
    uint64_t ema_gpu_queue_ns;

    uint64_t vrr_effective_cap_period_ns;
    uint64_t effective_target_period_ns;

    uint32_t estimated_queue_depth;
    uint32_t in_flight_count;
    uint32_t recalib_frames_remaining;
    uint32_t clock_fallback_active;

    zc_fs_mode_t active_mode;
    zc_fs_bound_t bound_state;

    uint64_t frames_completed;
    uint64_t dropped_frames;
    uint64_t rejected_samples;
    uint64_t mode_transitions;
    uint64_t resolution_resets;
    uint64_t clock_fallback_events;
    uint64_t bypass_count;
} zc_fs_telemetry_t;

typedef struct zc_fs_ctx {
    zc_fs_config_t cfg;
    zc_fs_v2_budget_t v2_budget;

    uint32_t width;
    uint32_t height;

    int64_t gpu_to_cpu_offset_ns;
    uint64_t last_clock_drift_ns;
    uint32_t clock_sync_valid;

    uint64_t last_frame_id;
    uint64_t last_gpu_predicted_end_ns;
    uint64_t last_present_actual_ns;
    uint64_t last_submit_end_ns;
    uint64_t last_wait_ns;
    uint64_t last_passive_sleep_ns;
    uint64_t last_active_spin_ns;

    uint32_t force_zero_wait_next;
    uint32_t recalib_frames_remaining;
    uint32_t in_flight_count;

    uint32_t hist_head;
    uint32_t hist_count;
    zc_fs_history_sample_t history[ZC_FS_HISTORY_CAPACITY];

    uint64_t ema_cpu_prep_ns;
    uint64_t ema_gpu_exec_ns;
    uint64_t ema_gpu_queue_ns;
    uint64_t ema_wake_error_ns;
    uint64_t ema_reproj_gpu_ns;
    uint32_t ema_initialized;

    uint32_t gpu_hist_valid;
    uint32_t present_phase_valid;

    zc_fs_mode_t active_mode;
    zc_fs_bound_t bound_state;

    zc_fs_frame_markers_t inflight[ZC_FS_INFLIGHT_CAPACITY];

    uint64_t frames_completed;
    uint64_t dropped_frames;
    uint64_t rejected_samples;
    uint64_t mode_transitions;
    uint64_t resolution_resets;
    uint64_t clock_fallback_events;
    uint64_t bypass_count;
} zc_fs_ctx_t;

/* -------------------------------------------------------------------------- */
/* Internal helpers                                                           */
/* -------------------------------------------------------------------------- */

static inline uint64_t zc_fs__u64_sat_sub(uint64_t a, uint64_t b) {
    return (a > b) ? (a - b) : 0u;
}

static inline uint64_t zc_fs__ema_update(uint64_t cur, uint64_t sample, uint32_t shift) {
    if (shift == 0u) {
        return sample;
    }
    if (sample >= cur) {
        return cur + ((sample - cur) >> shift);
    }
    return cur - ((cur - sample) >> shift);
}

static inline zc_fs_frame_markers_t *zc_fs__find_inflight(zc_fs_ctx_t *ctx, uint64_t frame_id) {
    for (uint32_t i = 0u; i < ZC_FS_INFLIGHT_CAPACITY; ++i) {
        if (ctx->inflight[i].active && ctx->inflight[i].frame_id == frame_id) {
            return &ctx->inflight[i];
        }
    }
    return NULL;
}

static inline zc_fs_frame_markers_t *zc_fs__alloc_inflight(zc_fs_ctx_t *ctx) {
    for (uint32_t i = 0u; i < ZC_FS_INFLIGHT_CAPACITY; ++i) {
        if (!ctx->inflight[i].active) {
            return &ctx->inflight[i];
        }
    }
    return NULL;
}

static inline void zc_fs__zero_bytes(void *ptr, size_t n) {
    uint8_t *p = (uint8_t *)ptr;
    for (size_t i = 0u; i < n; ++i) {
        p[i] = 0u;
    }
}

static inline uint64_t zc_fs__compute_vrr_cap_period(const zc_fs_config_t *cfg) {
    if (cfg->display_refresh_period_ns == 0u) {
        return 0u;
    }
    /* Keep rate slightly below max refresh rate: period *= (1000 + headroom) / 1000 */
    uint64_t headroom = (uint64_t)cfg->vrr_headroom_permille;
    if (headroom == 0u) {
        headroom = 30u;
    }
    return cfg->display_refresh_period_ns + (cfg->display_refresh_period_ns * headroom) / 1000u;
}

static inline uint64_t zc_fs__compute_effective_margin(const zc_fs_ctx_t *ctx) {
    uint64_t base = ctx->cfg.aggressive_mode ? ctx->cfg.aggressive_margin_ns
                                             : ctx->cfg.safety_margin_ns;
    /* Adaptively absorb measured wake jitter without exceeding max_wait_ns / 2 */
    uint64_t jitter_pad = ctx->ema_wake_error_ns;
    uint64_t total = base + jitter_pad;
    uint64_t cap = ctx->cfg.max_wait_ns / 2u;
    if (cap > 0u && total > cap) {
        total = cap;
    }
    return total;
}

/* -------------------------------------------------------------------------- */
/* Public API                                                                 */
/* -------------------------------------------------------------------------- */

static inline void zc_fs_default_config(zc_fs_config_t *cfg) {
    if (!cfg) {
        return;
    }
    zc_fs__zero_bytes(cfg, sizeof(*cfg));
    cfg->enabled = 1u;
    cfg->aggressive_mode = 0u;
    cfg->sync_mode = ZC_FS_SYNC_NONE;
    cfg->display_refresh_period_ns = 16666667u; /* ~60 Hz */
    cfg->vrr_min_refresh_period_ns = 25000000u; /* ~40 Hz */
    cfg->vrr_headroom_permille = 30u;           /* ~3% below max Hz */
    cfg->explicit_cap_period_ns = 0u;
    cfg->safety_margin_ns = 500u * ZC_FS_NS_PER_US;
    cfg->aggressive_margin_ns = 150u * ZC_FS_NS_PER_US;
    cfg->spin_threshold_ns = 250u * ZC_FS_NS_PER_US;
    cfg->max_wait_ns = 50u * ZC_FS_NS_PER_MS;
    cfg->max_sample_duration_ns = 500u * ZC_FS_NS_PER_MS;
    cfg->max_clock_drift_ns = 500u * ZC_FS_NS_PER_US;
    cfg->dropped_frame_factor_permille = 1500u;
    cfg->recalib_warmup_frames = 4u;
    cfg->max_inflight_fallback = 2u;
    cfg->ema_shift = 2u;
}

static inline zc_fs_status_t zc_fs_init(zc_fs_ctx_t *ctx,
                                        const zc_fs_config_t *cfg,
                                        uint32_t width,
                                        uint32_t height) {
    if (!ctx) {
        return ZC_FS_ERR_NULL;
    }
    zc_fs__zero_bytes(ctx, sizeof(*ctx));
    if (cfg) {
        ctx->cfg = *cfg;
    } else {
        zc_fs_default_config(&ctx->cfg);
    }
    ctx->width = width;
    ctx->height = height;
    ctx->clock_sync_valid = 1u;
    ctx->gpu_hist_valid = 1u;
    ctx->present_phase_valid = 1u;
    ctx->active_mode = ctx->cfg.enabled
                           ? (ctx->cfg.aggressive_mode ? ZC_FS_MODE_AGGRESSIVE : ZC_FS_MODE_STANDARD)
                           : ZC_FS_MODE_BYPASS;
    ctx->bound_state = ZC_FS_BOUND_UNKNOWN;
    return ZC_FS_OK;
}

static inline void zc_fs_set_enabled(zc_fs_ctx_t *ctx, uint32_t enabled) {
    if (!ctx) {
        return;
    }
    uint32_t norm = enabled ? 1u : 0u;
    if (ctx->cfg.enabled != norm) {
        ctx->cfg.enabled = norm;
        ctx->mode_transitions++;
        ctx->active_mode = norm
                               ? (ctx->cfg.aggressive_mode ? ZC_FS_MODE_AGGRESSIVE : ZC_FS_MODE_STANDARD)
                               : ZC_FS_MODE_BYPASS;
    }
}

static inline void zc_fs_set_aggressive(zc_fs_ctx_t *ctx, uint32_t aggressive) {
    if (!ctx) {
        return;
    }
    uint32_t norm = aggressive ? 1u : 0u;
    if (ctx->cfg.aggressive_mode != norm) {
        ctx->cfg.aggressive_mode = norm;
        ctx->mode_transitions++;
    }
}

static inline void zc_fs_set_v2_budget(zc_fs_ctx_t *ctx, const zc_fs_v2_budget_t *budget) {
    if (!ctx) {
        return;
    }
    if (budget) {
        ctx->v2_budget = *budget;
    } else {
        zc_fs__zero_bytes(&ctx->v2_budget, sizeof(ctx->v2_budget));
    }
}

static inline void zc_fs_notify_display_mode_change(zc_fs_ctx_t *ctx,
                                                    zc_fs_display_sync_t sync_mode,
                                                    uint64_t refresh_period_ns,
                                                    uint64_t vrr_min_refresh_period_ns) {
    if (!ctx) {
        return;
    }
    ctx->cfg.sync_mode = sync_mode;
    ctx->cfg.display_refresh_period_ns = refresh_period_ns;
    ctx->cfg.vrr_min_refresh_period_ns = vrr_min_refresh_period_ns;
    ctx->last_present_actual_ns = 0u;
    ctx->present_phase_valid = 0u;
    ctx->recalib_frames_remaining = ctx->cfg.recalib_warmup_frames;
    ctx->mode_transitions++;
}

static inline void zc_fs_notify_resolution_change(zc_fs_ctx_t *ctx,
                                                  uint32_t new_width,
                                                  uint32_t new_height) {
    if (!ctx) {
        return;
    }
    ctx->width = new_width;
    ctx->height = new_height;
    ctx->ema_gpu_exec_ns = 0u;
    ctx->ema_gpu_queue_ns = 0u;
    ctx->last_gpu_predicted_end_ns = 0u;
    ctx->gpu_hist_valid = 0u;
    /* Clear GPU durations inside rolling history while preserving CPU/wake metrics */
    for (uint32_t i = 0u; i < ctx->hist_count; ++i) {
        ctx->history[i].gpu_exec_ns = 0u;
        ctx->history[i].gpu_queue_wait_ns = 0u;
    }
    ctx->recalib_frames_remaining = ctx->cfg.recalib_warmup_frames;
    ctx->resolution_resets++;
}

static inline void zc_fs_update_clock_sync(zc_fs_ctx_t *ctx,
                                           int64_t gpu_to_cpu_offset_ns,
                                           uint64_t measured_drift_ns,
                                           uint32_t calibration_ok) {
    if (!ctx) {
        return;
    }
    ctx->gpu_to_cpu_offset_ns = gpu_to_cpu_offset_ns;
    ctx->last_clock_drift_ns = measured_drift_ns;
    if (!calibration_ok || measured_drift_ns > ctx->cfg.max_clock_drift_ns) {
        if (ctx->clock_sync_valid) {
            ctx->clock_fallback_events++;
        }
        ctx->clock_sync_valid = 0u;
    } else {
        ctx->clock_sync_valid = 1u;
    }
}

static inline uint64_t zc_fs_gpu_to_cpu_ns(const zc_fs_ctx_t *ctx, uint64_t gpu_ts_ns) {
    if (!ctx) {
        return gpu_ts_ns;
    }
    int64_t offset = ctx->gpu_to_cpu_offset_ns;
    if (offset >= 0) {
        return gpu_ts_ns + (uint64_t)offset;
    }
    uint64_t mag = (uint64_t)(-(offset + 1)) + 1u;
    return (gpu_ts_ns > mag) ? (gpu_ts_ns - mag) : 0u;
}

static inline zc_fs_status_t zc_fs_compute_wait(zc_fs_ctx_t *ctx,
                                                uint64_t now_ns,
                                                zc_fs_wait_plan_t *out_plan) {
    if (!ctx || !out_plan) {
        return ZC_FS_ERR_NULL;
    }
    zc_fs__zero_bytes(out_plan, sizeof(*out_plan));

    /* Hot-bypass check */
    if (!ctx->cfg.enabled) {
        ctx->active_mode = ZC_FS_MODE_BYPASS;
        ctx->bypass_count++;
        ctx->last_wait_ns = 0u;
        ctx->last_passive_sleep_ns = 0u;
        ctx->last_active_spin_ns = 0u;
        out_plan->mode = ZC_FS_MODE_BYPASS;
        out_plan->bound = ctx->bound_state;
        out_plan->target_start_ns = now_ns;
        return ZC_FS_OK;
    }

    uint64_t v2_cpu = ctx->v2_budget.active ? ctx->v2_budget.cpu_prep_ns : 0u;
    uint64_t v2_gpu = ctx->v2_budget.active ? ctx->v2_budget.gpu_exec_ns : 0u;
    uint64_t est_cpu_prep = ctx->ema_cpu_prep_ns + v2_cpu;
    uint64_t est_gpu_total = (ctx->gpu_hist_valid ? ctx->ema_gpu_exec_ns : 0u) + v2_gpu;
    uint64_t margin = zc_fs__compute_effective_margin(ctx);

    /* Determine effective target period from explicit cap / VRR / V-Sync / CPU / GPU */
    uint64_t cap_period = ctx->cfg.explicit_cap_period_ns;
    uint32_t cap_active = (cap_period > 0u) ? 1u : 0u;

    if (ctx->cfg.sync_mode == ZC_FS_SYNC_VRR_VSYNC) {
        uint64_t vrr_cap = zc_fs__compute_vrr_cap_period(&ctx->cfg);
        if (vrr_cap > cap_period) {
            cap_period = vrr_cap;
            cap_active = 1u;
        }
    }

    uint64_t target_period = est_gpu_total;
    zc_fs_bound_t bound = ZC_FS_BOUND_GPU;

    if (est_cpu_prep > target_period) {
        target_period = est_cpu_prep;
        bound = ZC_FS_BOUND_CPU;
    }
    if (cap_active && cap_period > target_period) {
        target_period = cap_period;
        bound = ZC_FS_BOUND_PRESENT;
    }
    if (ctx->cfg.sync_mode == ZC_FS_SYNC_VSYNC && ctx->cfg.display_refresh_period_ns > 0u) {
        uint64_t r = ctx->cfg.display_refresh_period_ns;
        uint64_t work = (est_gpu_total > est_cpu_prep) ? est_gpu_total : est_cpu_prep;
        uint64_t mult = (work == 0u) ? 1u : ((work + r - 1u) / r);
        uint64_t vsync_period = mult * r;
        if (vsync_period >= target_period) {
            target_period = vsync_period;
            bound = ZC_FS_BOUND_PRESENT;
        }
    }

    ctx->bound_state = bound;
    if (cap_active && bound == ZC_FS_BOUND_PRESENT) {
        ctx->active_mode = ZC_FS_MODE_CAPPED;
    } else if (ctx->cfg.aggressive_mode) {
        ctx->active_mode = ZC_FS_MODE_AGGRESSIVE;
    } else {
        ctx->active_mode = ZC_FS_MODE_STANDARD;
    }

    out_plan->mode = ctx->active_mode;
    out_plan->bound = bound;
    out_plan->effective_target_period_ns = target_period;
    out_plan->target_start_ns = now_ns;

    /* Immediate zero wait after a dropped/missed frame */
    if (ctx->force_zero_wait_next) {
        ctx->force_zero_wait_next = 0u;
        out_plan->clamped_zero = 1u;
        ctx->last_wait_ns = 0u;
        ctx->last_passive_sleep_ns = 0u;
        ctx->last_active_spin_ns = 0u;
        return ZC_FS_OK;
    }

    /* Warmup / recalibration window after display mode or resolution change */
    if (ctx->recalib_frames_remaining > 0u) {
        out_plan->clamped_zero = 1u;
        ctx->last_wait_ns = 0u;
        ctx->last_passive_sleep_ns = 0u;
        ctx->last_active_spin_ns = 0u;
        return ZC_FS_OK;
    }

    /* Clock-drift fallback mode: regulate using CPU timing & in-flight count only */
    if (!ctx->clock_sync_valid) {
        out_plan->used_cpu_fallback = 1u;
        if (bound == ZC_FS_BOUND_CPU || ctx->in_flight_count < ctx->cfg.max_inflight_fallback) {
            if (cap_active && ctx->last_submit_end_ns > 0u) {
                uint64_t next_submit = ctx->last_submit_end_ns + target_period;
                uint64_t target_start = zc_fs__u64_sat_sub(next_submit, est_cpu_prep + margin);
                if (target_start > now_ns) {
                    uint64_t wait_ns = target_start - now_ns;
                    if (ctx->cfg.max_wait_ns > 0u && wait_ns > ctx->cfg.max_wait_ns) {
                        wait_ns = ctx->cfg.max_wait_ns;
                        out_plan->clamped_max = 1u;
                    }
                    out_plan->target_start_ns = target_start;
                    out_plan->total_wait_ns = wait_ns;
                } else {
                    out_plan->clamped_zero = 1u;
                }
            } else {
                out_plan->clamped_zero = 1u;
            }
        } else {
            /* Back-pressure when in-flight queue hits CPU fallback limit */
            uint64_t fallback_wait = zc_fs__u64_sat_sub(target_period, est_cpu_prep + margin);
            if (ctx->cfg.max_wait_ns > 0u && fallback_wait > ctx->cfg.max_wait_ns) {
                fallback_wait = ctx->cfg.max_wait_ns;
                out_plan->clamped_max = 1u;
            }
            out_plan->total_wait_ns = fallback_wait;
            out_plan->target_start_ns = now_ns + fallback_wait;
            if (fallback_wait == 0u) {
                out_plan->clamped_zero = 1u;
            }
        }
    } else if (bound == ZC_FS_BOUND_CPU) {
        /* CPU-bound: never inject extra sleep */
        out_plan->clamped_zero = 1u;
        out_plan->total_wait_ns = 0u;
    } else {
        uint64_t target_submit_ns = now_ns + est_cpu_prep;

        /* Predicted end of currently running GPU work */
        uint64_t gpu_target = ctx->last_gpu_predicted_end_ns;
        if (gpu_target == 0u && ctx->last_submit_end_ns > 0u) {
            gpu_target = ctx->last_submit_end_ns + est_gpu_total;
        }

        if (bound == ZC_FS_BOUND_GPU) {
            if (gpu_target > 0u) {
                target_submit_ns = gpu_target;
            }
        } else if (bound == ZC_FS_BOUND_PRESENT) {
            uint64_t present_base = ctx->last_present_actual_ns;
            if (present_base == 0u) {
                present_base = ctx->last_submit_end_ns;
            }
            uint64_t in_lfc = 0u;
            if (ctx->cfg.sync_mode == ZC_FS_SYNC_VRR_VSYNC &&
                ctx->cfg.vrr_min_refresh_period_ns > 0u &&
                target_period > ctx->cfg.vrr_min_refresh_period_ns) {
                in_lfc = 1u;
            }

            if (present_base > 0u && !in_lfc) {
                uint64_t next_deadline = present_base + target_period;
                /* Advance deadline forward if we already passed it (strict V-Sync alignment) */
                while (next_deadline < now_ns + est_cpu_prep + est_gpu_total) {
                    next_deadline += (ctx->cfg.sync_mode == ZC_FS_SYNC_VSYNC &&
                                      ctx->cfg.display_refresh_period_ns > 0u)
                                         ? ctx->cfg.display_refresh_period_ns
                                         : target_period;
                }
                uint64_t ideal_submit = zc_fs__u64_sat_sub(next_deadline, est_gpu_total);
                target_submit_ns = ideal_submit;
            } else if (gpu_target > 0u) {
                /* Under VRR LFC or without presentation anchor: pace smoothly against GPU */
                target_submit_ns = gpu_target;
            }
        }

        uint64_t target_start = zc_fs__u64_sat_sub(target_submit_ns, est_cpu_prep + margin);
        out_plan->target_start_ns = target_start;

        if (target_start <= now_ns) {
            out_plan->total_wait_ns = 0u;
            out_plan->clamped_zero = 1u;
        } else {
            uint64_t wait_ns = target_start - now_ns;
            if (ctx->cfg.max_wait_ns > 0u && wait_ns > ctx->cfg.max_wait_ns) {
                wait_ns = ctx->cfg.max_wait_ns;
                out_plan->clamped_max = 1u;
            }
            out_plan->total_wait_ns = wait_ns;
        }
    }

    /* Split total wait into passive sleep + bounded active spin fraction */
    if (out_plan->total_wait_ns > ctx->cfg.spin_threshold_ns) {
        out_plan->active_spin_ns = ctx->cfg.spin_threshold_ns;
        out_plan->passive_sleep_ns = out_plan->total_wait_ns - out_plan->active_spin_ns;
    } else {
        out_plan->active_spin_ns = out_plan->total_wait_ns;
        out_plan->passive_sleep_ns = 0u;
    }

    ctx->last_wait_ns = out_plan->total_wait_ns;
    ctx->last_passive_sleep_ns = out_plan->passive_sleep_ns;
    ctx->last_active_spin_ns = out_plan->active_spin_ns;
    return ZC_FS_OK;
}

static inline zc_fs_status_t zc_fs_begin_frame(zc_fs_ctx_t *ctx,
                                               uint64_t frame_id,
                                               uint64_t sleep_start_ns,
                                               uint64_t sleep_end_ns,
                                               uint64_t planned_wake_ns) {
    if (!ctx) {
        return ZC_FS_ERR_NULL;
    }
    if (frame_id == 0u || (ctx->last_frame_id > 0u && frame_id <= ctx->last_frame_id)) {
        ctx->rejected_samples++;
        return ZC_FS_ERR_BAD_FRAME_ID;
    }
    zc_fs_frame_markers_t *slot = zc_fs__alloc_inflight(ctx);
    if (!slot) {
        return ZC_FS_ERR_FULL;
    }
    zc_fs__zero_bytes(slot, sizeof(*slot));
    slot->frame_id = frame_id;
    slot->active = 1u;
    slot->sleep_start_ns = sleep_start_ns;
    slot->sleep_end_ns = sleep_end_ns;
    slot->planned_wake_ns = planned_wake_ns;

    ctx->last_frame_id = frame_id;
    ctx->in_flight_count++;
    return ZC_FS_OK;
}

static inline zc_fs_status_t zc_fs_mark_sim(zc_fs_ctx_t *ctx,
                                            uint64_t frame_id,
                                            uint64_t sim_start_ns,
                                            uint64_t sim_end_ns) {
    if (!ctx) {
        return ZC_FS_ERR_NULL;
    }
    zc_fs_frame_markers_t *slot = zc_fs__find_inflight(ctx, frame_id);
    if (!slot) {
        return ZC_FS_ERR_NOT_FOUND;
    }
    if (sim_end_ns < sim_start_ns ||
        (sim_end_ns - sim_start_ns) > ctx->cfg.max_sample_duration_ns) {
        ctx->rejected_samples++;
        return ZC_FS_ERR_BAD_TIME;
    }
    slot->sim_start_ns = sim_start_ns;
    slot->sim_end_ns = sim_end_ns;
    return ZC_FS_OK;
}

static inline zc_fs_status_t zc_fs_mark_submit(zc_fs_ctx_t *ctx,
                                               uint64_t frame_id,
                                               uint64_t submit_start_ns,
                                               uint64_t submit_end_ns) {
    if (!ctx) {
        return ZC_FS_ERR_NULL;
    }
    zc_fs_frame_markers_t *slot = zc_fs__find_inflight(ctx, frame_id);
    if (!slot) {
        return ZC_FS_ERR_NOT_FOUND;
    }
    if (submit_end_ns < submit_start_ns ||
        (submit_end_ns - submit_start_ns) > ctx->cfg.max_sample_duration_ns) {
        ctx->rejected_samples++;
        return ZC_FS_ERR_BAD_TIME;
    }
    slot->submit_start_ns = submit_start_ns;
    slot->submit_end_ns = submit_end_ns;
    ctx->last_submit_end_ns = submit_end_ns;
    return ZC_FS_OK;
}

static inline zc_fs_status_t zc_fs_mark_present(zc_fs_ctx_t *ctx,
                                                uint64_t frame_id,
                                                uint64_t present_request_ns,
                                                uint64_t present_actual_ns,
                                                uint32_t present_missed) {
    if (!ctx) {
        return ZC_FS_ERR_NULL;
    }
    zc_fs_frame_markers_t *slot = zc_fs__find_inflight(ctx, frame_id);
    if (!slot) {
        return ZC_FS_ERR_NOT_FOUND;
    }
    if (present_actual_ns > 0u && present_actual_ns < present_request_ns) {
        ctx->rejected_samples++;
        return ZC_FS_ERR_BAD_TIME;
    }
    slot->present_request_ns = present_request_ns;
    slot->present_actual_ns = present_actual_ns;
    slot->present_missed = present_missed ? 1u : 0u;
    if (present_actual_ns > 0u) {
        ctx->last_present_actual_ns = present_actual_ns;
        ctx->present_phase_valid = 1u;
    }
    if (present_missed) {
        ctx->dropped_frames++;
        ctx->force_zero_wait_next = 1u;
    }
    return ZC_FS_OK;
}

static inline zc_fs_status_t zc_fs_mark_gpu_times(zc_fs_ctx_t *ctx,
                                                  uint64_t frame_id,
                                                  uint64_t raw_gpu_start_ns,
                                                  uint64_t raw_gpu_end_ns,
                                                  uint64_t raw_reproj_start_ns,
                                                  uint64_t raw_reproj_end_ns) {
    if (!ctx) {
        return ZC_FS_ERR_NULL;
    }
    zc_fs_frame_markers_t *slot = zc_fs__find_inflight(ctx, frame_id);
    if (!slot) {
        return ZC_FS_ERR_NOT_FOUND;
    }
    if (raw_gpu_end_ns < raw_gpu_start_ns ||
        (raw_gpu_end_ns - raw_gpu_start_ns) > ctx->cfg.max_sample_duration_ns) {
        ctx->rejected_samples++;
        return ZC_FS_ERR_BAD_TIME;
    }
    if (raw_reproj_end_ns < raw_reproj_start_ns) {
        ctx->rejected_samples++;
        return ZC_FS_ERR_BAD_TIME;
    }
    slot->gpu_start_ns = zc_fs_gpu_to_cpu_ns(ctx, raw_gpu_start_ns);
    slot->gpu_end_ns = zc_fs_gpu_to_cpu_ns(ctx, raw_gpu_end_ns);
    slot->reproj_start_ns = zc_fs_gpu_to_cpu_ns(ctx, raw_reproj_start_ns);
    slot->reproj_end_ns = zc_fs_gpu_to_cpu_ns(ctx, raw_reproj_end_ns);
    slot->gpu_timestamps_ready = 1u;
    return ZC_FS_OK;
}

/*
 * Retire a completed frame asynchronously and update rolling/EMA estimators.
 */
static inline zc_fs_status_t zc_fs_retire_frame(zc_fs_ctx_t *ctx, uint64_t frame_id) {
    if (!ctx) {
        return ZC_FS_ERR_NULL;
    }
    zc_fs_frame_markers_t *slot = zc_fs__find_inflight(ctx, frame_id);
    if (!slot) {
        return ZC_FS_ERR_NOT_FOUND;
    }

    zc_fs_history_sample_t sample;
    zc_fs__zero_bytes(&sample, sizeof(sample));

    if (slot->sim_end_ns >= slot->sim_start_ns) {
        sample.sim_ns = slot->sim_end_ns - slot->sim_start_ns;
    }
    if (slot->submit_end_ns >= slot->submit_start_ns) {
        sample.submit_ns = slot->submit_end_ns - slot->submit_start_ns;
    }
    sample.cpu_prep_ns = sample.sim_ns + sample.submit_ns;

    if (slot->planned_wake_ns > 0u && slot->sleep_end_ns > slot->planned_wake_ns) {
        uint64_t we = slot->sleep_end_ns - slot->planned_wake_ns;
        if (we <= ctx->cfg.max_sample_duration_ns) {
            sample.wake_error_ns = we;
        }
    }

    if (slot->gpu_timestamps_ready && ctx->clock_sync_valid) {
        sample.gpu_exec_ns = zc_fs__u64_sat_sub(slot->gpu_end_ns, slot->gpu_start_ns);
        sample.reproj_gpu_ns = zc_fs__u64_sat_sub(slot->reproj_end_ns, slot->reproj_start_ns);
        if (slot->submit_end_ns > 0u && slot->gpu_start_ns >= slot->submit_end_ns) {
            uint64_t qwait = slot->gpu_start_ns - slot->submit_end_ns;
            if (qwait <= ctx->cfg.max_sample_duration_ns) {
                sample.gpu_queue_wait_ns = qwait;
            }
        }
        uint64_t end_ref = (slot->present_actual_ns > 0u) ? slot->present_actual_ns : slot->gpu_end_ns;
        if (slot->sim_start_ns > 0u && end_ref >= slot->sim_start_ns) {
            sample.total_latency_ns = end_ref - slot->sim_start_ns;
        }
        ctx->last_gpu_predicted_end_ns = slot->gpu_end_ns + sample.reproj_gpu_ns;
        ctx->gpu_hist_valid = 1u;
    } else if (slot->sim_start_ns > 0u && slot->present_actual_ns >= slot->sim_start_ns) {
        sample.total_latency_ns = slot->present_actual_ns - slot->sim_start_ns;
    }

    /* Detect severe frame budget overrun without clearing historical averages */
    uint64_t ref_period = ctx->cfg.display_refresh_period_ns;
    if (ctx->cfg.explicit_cap_period_ns > ref_period) {
        ref_period = ctx->cfg.explicit_cap_period_ns;
    }
    if (ref_period > 0u && !slot->present_missed && ctx->cfg.dropped_frame_factor_permille > 0u) {
        uint64_t crit = (ref_period * (uint64_t)ctx->cfg.dropped_frame_factor_permille) / 1000u;
        uint64_t measured = (sample.gpu_exec_ns > sample.cpu_prep_ns)
                                ? sample.gpu_exec_ns
                                : sample.cpu_prep_ns;
        if (measured > crit) {
            ctx->dropped_frames++;
            ctx->force_zero_wait_next = 1u;
        }
    }

    /* Record in fixed ring buffer */
    ctx->history[ctx->hist_head] = sample;
    ctx->hist_head = (ctx->hist_head + 1u) % ZC_FS_HISTORY_CAPACITY;
    if (ctx->hist_count < ZC_FS_HISTORY_CAPACITY) {
        ctx->hist_count++;
    }

    /* Update smoothed EMA estimators */
    if (!ctx->ema_initialized) {
        ctx->ema_cpu_prep_ns = sample.cpu_prep_ns;
        ctx->ema_gpu_exec_ns = sample.gpu_exec_ns;
        ctx->ema_gpu_queue_ns = sample.gpu_queue_wait_ns;
        ctx->ema_wake_error_ns = sample.wake_error_ns;
        ctx->ema_reproj_gpu_ns = sample.reproj_gpu_ns;
        ctx->ema_initialized = 1u;
    } else {
        uint32_t sh = ctx->cfg.ema_shift;
        ctx->ema_cpu_prep_ns = zc_fs__ema_update(ctx->ema_cpu_prep_ns, sample.cpu_prep_ns, sh);
        if (slot->gpu_timestamps_ready && ctx->clock_sync_valid) {
            ctx->ema_gpu_exec_ns = zc_fs__ema_update(ctx->ema_gpu_exec_ns, sample.gpu_exec_ns, sh);
            ctx->ema_gpu_queue_ns = zc_fs__ema_update(ctx->ema_gpu_queue_ns, sample.gpu_queue_wait_ns, sh);
            ctx->ema_reproj_gpu_ns = zc_fs__ema_update(ctx->ema_reproj_gpu_ns, sample.reproj_gpu_ns, sh);
        }
        ctx->ema_wake_error_ns = zc_fs__ema_update(ctx->ema_wake_error_ns, sample.wake_error_ns, sh);
    }

    if (ctx->recalib_frames_remaining > 0u) {
        ctx->recalib_frames_remaining--;
    }

    slot->active = 0u;
    slot->retired = 1u;
    if (ctx->in_flight_count > 0u) {
        ctx->in_flight_count--;
    }
    ctx->frames_completed++;
    return ZC_FS_OK;
}

static inline void zc_fs_get_telemetry(const zc_fs_ctx_t *ctx, zc_fs_telemetry_t *out) {
    if (!ctx || !out) {
        return;
    }
    zc_fs__zero_bytes(out, sizeof(*out));

    uint64_t sum_sim = 0u, sum_sub = 0u, sum_cpu = 0u;
    uint64_t sum_gq = 0u, sum_ge = 0u, sum_rg = 0u;
    uint64_t sum_we = 0u, sum_lat = 0u;
    uint32_t gpu_samples = 0u;

    for (uint32_t i = 0u; i < ctx->hist_count; ++i) {
        const zc_fs_history_sample_t *s = &ctx->history[i];
        sum_sim += s->sim_ns;
        sum_sub += s->submit_ns;
        sum_cpu += s->cpu_prep_ns;
        sum_we += s->wake_error_ns;
        sum_lat += s->total_latency_ns;
        if (s->gpu_exec_ns > 0u || s->gpu_queue_wait_ns > 0u) {
            sum_gq += s->gpu_queue_wait_ns;
            sum_ge += s->gpu_exec_ns;
            sum_rg += s->reproj_gpu_ns;
            gpu_samples++;
        }
    }

    if (ctx->hist_count > 0u) {
        uint64_t n = (uint64_t)ctx->hist_count;
        out->avg_sim_ns = sum_sim / n;
        out->avg_submit_ns = sum_sub / n;
        out->avg_cpu_prep_ns = sum_cpu / n;
        out->avg_wake_error_ns = sum_we / n;
        out->avg_total_latency_ns = sum_lat / n;
    }
    if (gpu_samples > 0u) {
        uint64_t gn = (uint64_t)gpu_samples;
        out->avg_gpu_queue_ns = sum_gq / gn;
        out->avg_gpu_exec_ns = sum_ge / gn;
        out->avg_reproj_gpu_ns = sum_rg / gn;
    }

    out->last_wait_ns = ctx->last_wait_ns;
    out->last_passive_sleep_ns = ctx->last_passive_sleep_ns;
    out->last_active_spin_ns = ctx->last_active_spin_ns;

    out->ema_cpu_prep_ns = ctx->ema_cpu_prep_ns;
    out->ema_gpu_exec_ns = ctx->ema_gpu_exec_ns;
    out->ema_gpu_queue_ns = ctx->ema_gpu_queue_ns;

    out->vrr_effective_cap_period_ns = (ctx->cfg.sync_mode == ZC_FS_SYNC_VRR_VSYNC)
                                           ? zc_fs__compute_vrr_cap_period(&ctx->cfg)
                                           : 0u;
    out->in_flight_count = ctx->in_flight_count;
    out->estimated_queue_depth = ctx->in_flight_count;
    out->recalib_frames_remaining = ctx->recalib_frames_remaining;
    out->clock_fallback_active = ctx->clock_sync_valid ? 0u : 1u;

    out->active_mode = ctx->active_mode;
    out->bound_state = ctx->bound_state;

    out->frames_completed = ctx->frames_completed;
    out->dropped_frames = ctx->dropped_frames;
    out->rejected_samples = ctx->rejected_samples;
    out->mode_transitions = ctx->mode_transitions;
    out->resolution_resets = ctx->resolution_resets;
    out->clock_fallback_events = ctx->clock_fallback_events;
    out->bypass_count = ctx->bypass_count;
}

#ifdef __cplusplus
}
#endif

#endif /* ZC_FRAME_SYNC_V1_H */
