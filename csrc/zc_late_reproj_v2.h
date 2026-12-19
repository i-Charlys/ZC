#ifndef ZC_LATE_REPROJ_V2_H
#define ZC_LATE_REPROJ_V2_H

/*
 * Module v2: Late Pre-Present Image Reprojection
 *
 * Cleanroom ISO C11 implementation derived solely from the validated
 * functional specification.
 * - Zero dynamic allocation (caller-provided static workspace buffers)
 * - Zero floating-point arithmetic (pure Q16.16 fixed-point + integer math)
 * - Strictly decoupled from Module v1
 */

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* -------------------------------------------------------------------------- */
/* Fixed-point Q16.16 types and math primitives                               */
/* -------------------------------------------------------------------------- */

typedef int32_t zc_q16_t;

#define ZC_Q16_SHIFT             16
#define ZC_Q16_ONE               ((zc_q16_t)65536)
#define ZC_Q16_HALF              ((zc_q16_t)32768)
#define ZC_Q16_FROM_INT(x)       ((zc_q16_t)((int32_t)(x) * ZC_Q16_ONE))
#define ZC_Q16_TO_INT(x)         ((int32_t)((x) / ZC_Q16_ONE))
#define ZC_LR_DEPTH_INF_SENTINEL ((zc_q16_t)0x7FFFFFFF)
#define ZC_LR_DEPTH_INVALID_SENT ((zc_q16_t)(-1))

static inline zc_q16_t zc_q16_mul(zc_q16_t a, zc_q16_t b) {
    return (zc_q16_t)(((int64_t)a * (int64_t)b) >> ZC_Q16_SHIFT);
}

static inline zc_q16_t zc_q16_div(zc_q16_t a, zc_q16_t b) {
    if (b == 0) {
        return (a >= 0) ? 0x7FFFFFFF : -0x7FFFFFFF;
    }
    int64_t num = (int64_t)a * (int64_t)ZC_Q16_ONE;
    return (zc_q16_t)(num / (int64_t)b);
}

static inline zc_q16_t zc_q16_abs(zc_q16_t x) {
    if (x == (zc_q16_t)0x80000000) {
        return 0x7FFFFFFF;
    }
    return (x < 0) ? -x : x;
}

static inline zc_q16_t zc_q16_clamp(zc_q16_t x, zc_q16_t lo, zc_q16_t hi) {
    if (x < lo) {
        return lo;
    }
    if (x > hi) {
        return hi;
    }
    return x;
}

/* Exact integer square root for unsigned 64-bit input */
static inline uint64_t zc_lr__isqrt64(uint64_t n) {
    uint64_t op = n;
    uint64_t res = 0u;
    uint64_t one = UINT64_C(1) << 62;
    while (one > op) {
        one >>= 2;
    }
    while (one != 0u) {
        if (op >= res + one) {
            op -= res + one;
            res += one << 1;
        }
        res >>= 1;
        one >>= 2;
    }
    return res;
}

/* Q16.16 quarter-wave sine lookup table for integer degrees 0..90 */
static const int32_t zc_lr__sin_lut_q16[91] = {
        0,  1144,  2287,  3430,  4572,  5712,  6850,  7987,  9121, 10252,
    11380, 12505, 13626, 14742, 15855, 16962, 18064, 19161, 20252, 21336,
    22415, 23486, 24550, 25607, 26656, 27697, 28729, 29753, 30767, 31772,
    32768, 33754, 34729, 35693, 36647, 37590, 38521, 39441, 40348, 41243,
    42126, 42995, 43852, 44695, 45525, 46341, 47143, 47930, 48703, 49461,
    50203, 50931, 51643, 52339, 53020, 53684, 54332, 54963, 55578, 56175,
    56756, 57319, 57865, 58393, 58903, 59396, 59870, 60326, 60764, 61183,
    61584, 61966, 62328, 62672, 62997, 63303, 63589, 63856, 64104, 64332,
    64540, 64729, 64898, 65048, 65177, 65287, 65376, 65446, 65496, 65526,
    65536
};

static inline zc_q16_t zc_q16_sin_deg(zc_q16_t deg_q16) {
    /* Normalize into [0, 360) degrees in Q16.16 */
    int64_t period = (int64_t)360 * ZC_Q16_ONE;
    int64_t a = (int64_t)deg_q16 % period;
    if (a < 0) {
        a += period;
    }

    int32_t sign = 1;
    int64_t q90 = (int64_t)90 * ZC_Q16_ONE;
    int64_t q180 = (int64_t)180 * ZC_Q16_ONE;
    int64_t q270 = (int64_t)270 * ZC_Q16_ONE;

    if (a <= q90) {
        /* quadrant I */
    } else if (a <= q180) {
        a = q180 - a;
    } else if (a <= q270) {
        a = a - q180;
        sign = -1;
    } else {
        a = period - a;
        sign = -1;
    }

    int32_t idx = (int32_t)(a >> ZC_Q16_SHIFT);
    int32_t frac = (int32_t)(a & (ZC_Q16_ONE - 1));
    if (idx >= 90) {
        return sign * ZC_Q16_ONE;
    }
    int32_t v0 = zc_lr__sin_lut_q16[idx];
    int32_t v1 = zc_lr__sin_lut_q16[idx + 1];
    int64_t interp = (int64_t)v0 + (((int64_t)(v1 - v0) * (int64_t)frac) >> ZC_Q16_SHIFT);
    return (zc_q16_t)(sign * interp);
}

static inline zc_q16_t zc_q16_cos_deg(zc_q16_t deg_q16) {
    return zc_q16_sin_deg(deg_q16 + ZC_Q16_FROM_INT(90));
}

static inline zc_q16_t zc_q16_tan_deg(zc_q16_t deg_q16) {
    zc_q16_t c = zc_q16_cos_deg(deg_q16);
    zc_q16_t s = zc_q16_sin_deg(deg_q16);
    return zc_q16_div(s, c);
}

/* -------------------------------------------------------------------------- */
/* Types and conventions                                                      */
/* -------------------------------------------------------------------------- */

typedef enum zc_lr_status {
    ZC_LR_OK            = 0,
    ZC_LR_ERR_NULL      = 1,
    ZC_LR_ERR_BAD_DIM   = 2,
    ZC_LR_ERR_WORKSPACE = 3
} zc_lr_status_t;

typedef enum zc_lr_depth_convention {
    ZC_LR_DEPTH_NORMAL   = 0, /* linear distance in Q16.16 meters (larger = farther) */
    ZC_LR_DEPTH_REVERSED = 1  /* inverse/reversed Q16 (1.0 = near, 0 = far/infinite) */
} zc_lr_depth_convention_t;

typedef enum zc_lr_handedness {
    ZC_LR_LEFT_HANDED  = 0,
    ZC_LR_RIGHT_HANDED = 1
} zc_lr_handedness_t;

typedef enum zc_lr_origin {
    ZC_LR_ORIGIN_TOP_LEFT    = 0,
    ZC_LR_ORIGIN_BOTTOM_LEFT = 1
} zc_lr_origin_t;

typedef enum zc_lr_mode {
    ZC_LR_MODE_BYPASS_DISABLED = 0,
    ZC_LR_MODE_BYPASS_CUT      = 1,
    ZC_LR_MODE_BYPASS_STALE    = 2,
    ZC_LR_MODE_BYPASS_RESIZE   = 3,
    ZC_LR_MODE_FALLBACK_ROT    = 4,
    ZC_LR_MODE_ROT_ONLY        = 5,
    ZC_LR_MODE_FULL_6DOF       = 6
} zc_lr_mode_t;

typedef enum zc_lr_hole_type {
    ZC_LR_HOLE_NONE         = 0,
    ZC_LR_HOLE_MICRO_GAP    = 1,
    ZC_LR_HOLE_DISOCCLUSION = 2,
    ZC_LR_HOLE_OUT_OF_BOUND = 3
} zc_lr_hole_type_t;

typedef struct zc_lr_rgba8 {
    uint8_t r;
    uint8_t g;
    uint8_t b;
    uint8_t a;
} zc_lr_rgba8_t;

typedef struct zc_lr_motion {
    zc_q16_t dx;          /* sub-pixel horizontal motion (Q16.16 pixels) */
    zc_q16_t dy;          /* sub-pixel vertical motion (Q16.16 pixels) */
    uint8_t is_dynamic;   /* 1 if pixel belongs to a dynamic object */
    uint8_t is_translucent; /* 1 if translucent/non-rigid -> conservative handling */
    uint8_t flags;
    uint8_t reserved;
} zc_lr_motion_t;

typedef struct zc_lr_vec3 {
    zc_q16_t x;
    zc_q16_t y;
    zc_q16_t z;
} zc_lr_vec3_t;

typedef struct zc_lr_mat3 {
    zc_q16_t m[3][3];
} zc_lr_mat3_t;

typedef struct zc_lr_projection {
    zc_lr_depth_convention_t depth_convention;
    zc_lr_handedness_t handedness;
    zc_lr_origin_t origin;
    zc_q16_t near_plane_q16;
    zc_q16_t far_plane_q16;
} zc_lr_projection_t;

typedef struct zc_lr_pose {
    zc_lr_vec3_t pos_q16;      /* camera world position in Q16.16 meters */
    zc_q16_t yaw_deg_q16;      /* rotation around Y in Q16.16 degrees */
    zc_q16_t pitch_deg_q16;    /* rotation around X in Q16.16 degrees */
    zc_q16_t roll_deg_q16;     /* rotation around Z in Q16.16 degrees */
    zc_q16_t fov_h_deg_q16;    /* horizontal FOV in Q16.16 degrees */
    zc_q16_t fov_v_deg_q16;    /* vertical FOV in Q16.16 degrees */
    zc_q16_t jitter_x_q16;     /* sub-pixel projection jitter X */
    zc_q16_t jitter_y_q16;     /* sub-pixel projection jitter Y */
    uint32_t camera_cut_flag;  /* explicit discontinuity signal */
    uint64_t frame_id;
    uint64_t timestamp_ns;
} zc_lr_pose_t;

typedef struct zc_lr_config {
    uint32_t enabled;
    uint32_t enable_6dof;
    uint32_t enable_motion_extrap;
    uint32_t inpaint_max_passes;
    uint32_t min_valid_depth_permille; /* below this => rotational fallback */
    uint32_t border_darken_permille;   /* aesthetic fallback for wide OOB bands */
    zc_q16_t bg_depth_tol_q16;         /* background similarity tolerance (meters Q16) */
    zc_q16_t micro_gap_depth_tol_q16;  /* tolerance to classify 1px micro-gap */
    zc_q16_t max_rot_deg_q16;          /* cut bypass rotation threshold */
    zc_q16_t max_trans_m_q16;          /* cut bypass translation threshold */
    zc_q16_t damp_trans_start_m_q16;   /* moderate translation damping start */
    zc_q16_t min_trans_m_q16;          /* below this => treat as pure rotation */
    zc_q16_t max_motion_extrap_q16;    /* clamp dynamic motion extrapolation (px) */
    uint64_t max_frame_age_ns;         /* stale frame bypass threshold (0 = off) */
} zc_lr_config_t;

typedef struct zc_lr_buffers {
    uint32_t src_width;
    uint32_t src_height;
    const zc_lr_rgba8_t *scene_color;  /* required */

    uint32_t depth_width;
    uint32_t depth_height;
    const zc_q16_t *depth;             /* optional (NULL => rot-only fallback) */
    uint32_t depth_invalid_flag;       /* 1 if depth explicitly corrupted/invalid */

    uint32_t motion_width;
    uint32_t motion_height;
    const zc_lr_motion_t *motion;      /* optional */

    uint32_t hud_width;
    uint32_t hud_height;
    const zc_lr_rgba8_t *hud_layer;    /* optional RGBA8 overlay (composited last) */

    uint32_t out_width;
    uint32_t out_height;
    zc_lr_rgba8_t *out_color;          /* required */
} zc_lr_buffers_t;

/*
 * Caller-owned static temporary buffers (zero heap allocation).
 * Each array must hold at least (width * height) elements.
 */
typedef struct zc_lr_workspace {
    uint32_t capacity_pixels;
    zc_lr_rgba8_t *color_a;
    zc_lr_rgba8_t *color_b;
    zc_q16_t *depth_a;
    zc_q16_t *depth_b;
    uint8_t *valid_a;
    uint8_t *valid_b;
    uint8_t *hole_mask;
} zc_lr_workspace_t;

typedef struct zc_lr_telemetry {
    zc_lr_mode_t applied_mode;
    zc_q16_t applied_rot_deg_q16;
    zc_q16_t applied_trans_dist_q16;

    uint32_t total_pixels;
    uint32_t valid_reprojected_pixels;
    uint32_t micro_gap_pixels;
    uint32_t disocclusion_pixels;
    uint32_t border_hole_pixels;
    uint32_t filled_pixels;
    uint32_t filled_permille;

    uint32_t hud_composited_pixels;
    uint32_t dynamic_pixels;
    uint32_t translucent_pixels;
    uint32_t infinite_pixels;
    uint32_t invalid_depth_pixels;

    uint64_t frames_processed;
    uint64_t cut_bypass_count;
    uint64_t stale_bypass_count;
    uint64_t resize_bypass_count;
    uint64_t depth_fallback_count;
    uint64_t disabled_bypass_count;
} zc_lr_telemetry_t;

typedef struct zc_lr_ctx {
    zc_lr_config_t cfg;
    zc_lr_projection_t proj;
    uint32_t width;
    uint32_t height;
    zc_lr_telemetry_t tel;
} zc_lr_ctx_t;

/* -------------------------------------------------------------------------- */
/* Linear algebra helpers (Q16.16)                                            */
/* -------------------------------------------------------------------------- */

static inline zc_lr_vec3_t zc_lr__mat3_mul_vec3(const zc_lr_mat3_t *m, zc_lr_vec3_t v) {
    zc_lr_vec3_t r;
    r.x = (zc_q16_t)((((int64_t)m->m[0][0] * v.x) + ((int64_t)m->m[0][1] * v.y) + ((int64_t)m->m[0][2] * v.z)) >> ZC_Q16_SHIFT);
    r.y = (zc_q16_t)((((int64_t)m->m[1][0] * v.x) + ((int64_t)m->m[1][1] * v.y) + ((int64_t)m->m[1][2] * v.z)) >> ZC_Q16_SHIFT);
    r.z = (zc_q16_t)((((int64_t)m->m[2][0] * v.x) + ((int64_t)m->m[2][1] * v.y) + ((int64_t)m->m[2][2] * v.z)) >> ZC_Q16_SHIFT);
    return r;
}

static inline zc_lr_mat3_t zc_lr__mat3_transpose(const zc_lr_mat3_t *a) {
    zc_lr_mat3_t t;
    for (int r = 0; r < 3; ++r) {
        for (int c = 0; c < 3; ++c) {
            t.m[r][c] = a->m[c][r];
        }
    }
    return t;
}

static inline zc_lr_mat3_t zc_lr__mat3_mul(const zc_lr_mat3_t *a, const zc_lr_mat3_t *b) {
    zc_lr_mat3_t out;
    for (int r = 0; r < 3; ++r) {
        for (int c = 0; c < 3; ++c) {
            int64_t sum = 0;
            for (int k = 0; k < 3; ++k) {
                sum += (int64_t)a->m[r][k] * (int64_t)b->m[k][c];
            }
            out.m[r][c] = (zc_q16_t)(sum >> ZC_Q16_SHIFT);
        }
    }
    return out;
}

/* R = R_y(yaw) * R_x(pitch) * R_z(roll) */
static inline zc_lr_mat3_t zc_lr__mat3_from_euler_deg(zc_q16_t yaw_deg,
                                                      zc_q16_t pitch_deg,
                                                      zc_q16_t roll_deg) {
    zc_q16_t cy = zc_q16_cos_deg(yaw_deg);
    zc_q16_t sy = zc_q16_sin_deg(yaw_deg);
    zc_q16_t cp = zc_q16_cos_deg(pitch_deg);
    zc_q16_t sp = zc_q16_sin_deg(pitch_deg);
    zc_q16_t cr = zc_q16_cos_deg(roll_deg);
    zc_q16_t sr = zc_q16_sin_deg(roll_deg);

    zc_lr_mat3_t ry = {{
        {  cy,         0,  sy },
        {   0, ZC_Q16_ONE,  0 },
        { -sy,         0,  cy }
    }};
    zc_lr_mat3_t rx = {{
        { ZC_Q16_ONE,  0,   0 },
        {          0, cp, -sp },
        {          0, sp,  cp }
    }};
    zc_lr_mat3_t rz = {{
        { cr, -sr,          0 },
        { sr,  cr,          0 },
        {  0,   0, ZC_Q16_ONE }
    }};

    zc_lr_mat3_t ryx = zc_lr__mat3_mul(&ry, &rx);
    return zc_lr__mat3_mul(&ryx, &rz);
}

static inline zc_q16_t zc_lr__vec3_len(zc_lr_vec3_t v) {
    uint64_t x = (uint64_t)zc_q16_abs(v.x);
    uint64_t y = (uint64_t)zc_q16_abs(v.y);
    uint64_t z = (uint64_t)zc_q16_abs(v.z);
    uint64_t sq = x * x + y * y + z * z;
    return (zc_q16_t)zc_lr__isqrt64(sq);
}

/* -------------------------------------------------------------------------- */
/* Internal helpers                                                           */
/* -------------------------------------------------------------------------- */

static inline void zc_lr__zero_bytes(void *ptr, size_t n) {
    uint8_t *p = (uint8_t *)ptr;
    for (size_t i = 0u; i < n; ++i) {
        p[i] = 0u;
    }
}

static inline uint32_t zc_lr__depth_decode(zc_q16_t raw,
                                           const zc_lr_projection_t *proj,
                                           zc_q16_t *out_linear_q16,
                                           uint8_t *out_is_infinite) {
    *out_is_infinite = 0u;
    *out_linear_q16 = 0;

    if (proj->depth_convention == ZC_LR_DEPTH_NORMAL) {
        if (raw == ZC_LR_DEPTH_INVALID_SENT || raw <= 0) {
            return 0u;
        }
        if (raw == ZC_LR_DEPTH_INF_SENTINEL || raw >= proj->far_plane_q16) {
            *out_is_infinite = 1u;
            *out_linear_q16 = ZC_LR_DEPTH_INF_SENTINEL;
            return 1u;
        }
        if (raw < proj->near_plane_q16) {
            return 0u;
        }
        *out_linear_q16 = raw;
        return 1u;
    }

    /* ZC_LR_DEPTH_REVERSED: raw in (0, ZC_Q16_ONE], 0 = infinite/far */
    if (raw < 0 || raw > ZC_Q16_ONE) {
        return 0u;
    }
    if (raw == 0) {
        *out_is_infinite = 1u;
        *out_linear_q16 = ZC_LR_DEPTH_INF_SENTINEL;
        return 1u;
    }
    zc_q16_t lin = zc_q16_div(proj->near_plane_q16, raw);
    if (lin >= proj->far_plane_q16 || lin <= 0) {
        *out_is_infinite = 1u;
        *out_linear_q16 = ZC_LR_DEPTH_INF_SENTINEL;
        return 1u;
    }
    *out_linear_q16 = lin;
    return 1u;
}

static inline void zc_lr__composite_hud(zc_lr_rgba8_t *out_color,
                                        const zc_lr_rgba8_t *hud_layer,
                                        uint32_t total_pixels,
                                        uint32_t *out_composited_count) {
    uint32_t count = 0u;
    if (!hud_layer) {
        *out_composited_count = 0u;
        return;
    }
    for (uint32_t i = 0u; i < total_pixels; ++i) {
        zc_lr_rgba8_t h = hud_layer[i];
        if (h.a == 0u) {
            continue;
        }
        if (h.a == 255u) {
            /* Exact pixel-for-pixel preservation for opaque HUD/reticle */
            out_color[i] = h;
        } else {
            uint32_t a = (uint32_t)h.a;
            uint32_t inv = 255u - a;
            zc_lr_rgba8_t bg = out_color[i];
            out_color[i].r = (uint8_t)(((uint32_t)h.r * a + (uint32_t)bg.r * inv + 127u) / 255u);
            out_color[i].g = (uint8_t)(((uint32_t)h.g * a + (uint32_t)bg.g * inv + 127u) / 255u);
            out_color[i].b = (uint8_t)(((uint32_t)h.b * a + (uint32_t)bg.b * inv + 127u) / 255u);
            out_color[i].a = 255u;
        }
        count++;
    }
    *out_composited_count = count;
}

static inline void zc_lr__copy_with_hud(zc_lr_ctx_t *ctx,
                                        const zc_lr_buffers_t *bufs,
                                        uint32_t total_pixels) {
    for (uint32_t i = 0u; i < total_pixels; ++i) {
        ctx->tel.valid_reprojected_pixels++;
        bufs->out_color[i] = bufs->scene_color[i];
    }
    zc_lr__composite_hud(bufs->out_color, bufs->hud_layer, total_pixels, &ctx->tel.hud_composited_pixels);
}

static inline void zc_lr__compute_intrinsics(uint32_t w,
                                             uint32_t h,
                                             const zc_lr_pose_t *pose,
                                             zc_q16_t *fx,
                                             zc_q16_t *fy,
                                             zc_q16_t *cx,
                                             zc_q16_t *cy) {
    zc_q16_t tan_h = zc_q16_tan_deg(pose->fov_h_deg_q16 / 2);
    zc_q16_t tan_v = zc_q16_tan_deg(pose->fov_v_deg_q16 / 2);
    if (tan_h <= 0) {
        tan_h = ZC_Q16_ONE;
    }
    if (tan_v <= 0) {
        tan_v = ZC_Q16_ONE;
    }
    *fx = zc_q16_div(ZC_Q16_FROM_INT((int32_t)w) / 2, tan_h);
    *fy = zc_q16_div(ZC_Q16_FROM_INT((int32_t)h) / 2, tan_v);
    *cx = ZC_Q16_FROM_INT((int32_t)(w - 1u)) / 2 + pose->jitter_x_q16;
    *cy = ZC_Q16_FROM_INT((int32_t)(h - 1u)) / 2 + pose->jitter_y_q16;
}

static inline uint32_t zc_lr__border_darken(uint8_t c, uint32_t permille) {
    return ((uint32_t)c * permille) / 1000u;
}

/*
 * Inverse rotational-only reprojection (dense inside FOV, zero internal cracks).
 */
static inline void zc_lr__reproject_rot_only(zc_lr_ctx_t *ctx,
                                             const zc_lr_buffers_t *bufs,
                                             const zc_lr_workspace_t *ws,
                                             const zc_lr_pose_t *rendered_pose,
                                             const zc_lr_pose_t *late_pose,
                                             const zc_lr_mat3_t *r_rel_inv) {
    uint32_t w = ctx->width;
    uint32_t h = ctx->height;
    uint32_t total = w * h;

    zc_q16_t fx_r, fy_r, cx_r, cy_r;
    zc_q16_t fx_l, fy_l, cx_l, cy_l;
    zc_lr__compute_intrinsics(w, h, rendered_pose, &fx_r, &fy_r, &cx_r, &cy_r);
    zc_lr__compute_intrinsics(w, h, late_pose, &fx_l, &fy_l, &cx_l, &cy_l);

    int32_t y_sign = (ctx->proj.origin == ZC_LR_ORIGIN_BOTTOM_LEFT) ? -1 : 1;
    int32_t z_sign = (ctx->proj.handedness == ZC_LR_RIGHT_HANDED) ? -1 : 1;

    for (uint32_t ty = 0u; ty < h; ++ty) {
        for (uint32_t tx = 0u; tx < w; ++tx) {
            uint32_t idx = ty * w + tx;
            zc_q16_t px = ZC_Q16_FROM_INT((int32_t)tx) - cx_l;
            zc_q16_t py = (ZC_Q16_FROM_INT((int32_t)ty) - cy_l) * y_sign;

            zc_lr_vec3_t ray_l;
            ray_l.x = zc_q16_div(px, fx_l);
            ray_l.y = zc_q16_div(py, fy_l);
            ray_l.z = ZC_Q16_ONE * z_sign;

            zc_lr_vec3_t ray_r = zc_lr__mat3_mul_vec3(r_rel_inv, ray_l);
            zc_q16_t rz = ray_r.z * z_sign;
            if (rz <= 0) {
                ws->valid_a[idx] = 0u;
                ws->hole_mask[idx] = (uint8_t)ZC_LR_HOLE_OUT_OF_BOUND;
                ctx->tel.border_hole_pixels++;
                continue;
            }

            zc_q16_t sx_q16 = cx_r + zc_q16_mul(fx_r, zc_q16_div(ray_r.x, rz));
            zc_q16_t sy_q16 = cy_r + zc_q16_mul(fy_r, zc_q16_div(ray_r.y, rz)) * y_sign;

            int32_t sx = (sx_q16 + ZC_Q16_HALF) >> ZC_Q16_SHIFT;
            int32_t sy = (sy_q16 + ZC_Q16_HALF) >> ZC_Q16_SHIFT;

            if (sx < 0 || sy < 0 || sx >= (int32_t)w || sy >= (int32_t)h) {
                ws->valid_a[idx] = 0u;
                ws->hole_mask[idx] = (uint8_t)ZC_LR_HOLE_OUT_OF_BOUND;
                ctx->tel.border_hole_pixels++;
                /* Controlled darkened edge clamping for out-of-bounds pixels */
                int32_t csx = (sx < 0) ? 0 : ((sx >= (int32_t)w) ? (int32_t)w - 1 : sx);
                int32_t csy = (sy < 0) ? 0 : ((sy >= (int32_t)h) ? (int32_t)h - 1 : sy);
                zc_lr_rgba8_t c = bufs->scene_color[(uint32_t)csy * w + (uint32_t)csx];
                c.r = (uint8_t)zc_lr__border_darken(c.r, ctx->cfg.border_darken_permille);
                c.g = (uint8_t)zc_lr__border_darken(c.g, ctx->cfg.border_darken_permille);
                c.b = (uint8_t)zc_lr__border_darken(c.b, ctx->cfg.border_darken_permille);
                ws->color_a[idx] = c;
                ctx->tel.filled_pixels++;
            } else {
                ws->valid_a[idx] = 1u;
                ws->hole_mask[idx] = (uint8_t)ZC_LR_HOLE_NONE;
                ws->color_a[idx] = bufs->scene_color[(uint32_t)sy * w + (uint32_t)sx];
                ctx->tel.valid_reprojected_pixels++;
            }
        }
    }

    for (uint32_t i = 0u; i < total; ++i) {
        bufs->out_color[i] = ws->color_a[i];
    }
    zc_lr__composite_hud(bufs->out_color, bufs->hud_layer, total, &ctx->tel.hud_composited_pixels);
}

/*
 * Background-depth-guided ping-pong hole filling (strictly deterministic).
 * Uses ONLY neighbors belonging to the farthest depth plane around a hole
 * so foreground colors never bleed into internal disocclusions.
 */
static inline void zc_lr__fill_holes_bg_guided(zc_lr_ctx_t *ctx,
                                               const zc_lr_workspace_t *ws,
                                               zc_lr_rgba8_t **io_color,
                                               zc_q16_t **io_depth,
                                               uint8_t **io_valid) {
    uint32_t w = ctx->width;
    uint32_t h = ctx->height;
    uint32_t total = w * h;

    zc_lr_rgba8_t *cur_c = ws->color_a;
    zc_lr_rgba8_t *nxt_c = ws->color_b;
    zc_q16_t *cur_d = ws->depth_a;
    zc_q16_t *nxt_d = ws->depth_b;
    uint8_t *cur_v = ws->valid_a;
    uint8_t *nxt_v = ws->valid_b;

    /* Classify initial missing pixels */
    for (uint32_t y = 0u; y < h; ++y) {
        for (uint32_t x = 0u; x < w; ++x) {
            uint32_t idx = y * w + x;
            if (cur_v[idx]) {
                ws->hole_mask[idx] = (uint8_t)ZC_LR_HOLE_NONE;
                continue;
            }
            if (x == 0u || y == 0u || x == w - 1u || y == h - 1u) {
                ws->hole_mask[idx] = (uint8_t)ZC_LR_HOLE_OUT_OF_BOUND;
                ctx->tel.border_hole_pixels++;
                continue;
            }
            /* Check if opposite valid neighbors share similar depth => micro-gap */
            uint32_t is_micro = 0u;
            uint32_t il = idx - 1u, ir = idx + 1u;
            uint32_t iu = idx - w, id = idx + w;
            if (cur_v[il] && cur_v[ir]) {
                if (cur_d[il] == cur_d[ir] ||
                    (cur_d[il] != ZC_LR_DEPTH_INF_SENTINEL &&
                     cur_d[ir] != ZC_LR_DEPTH_INF_SENTINEL &&
                     zc_q16_abs(cur_d[il] - cur_d[ir]) <= ctx->cfg.micro_gap_depth_tol_q16)) {
                    is_micro = 1u;
                }
            }
            if (!is_micro && cur_v[iu] && cur_v[id]) {
                if (cur_d[iu] == cur_d[id] ||
                    (cur_d[iu] != ZC_LR_DEPTH_INF_SENTINEL &&
                     cur_d[id] != ZC_LR_DEPTH_INF_SENTINEL &&
                     zc_q16_abs(cur_d[iu] - cur_d[id]) <= ctx->cfg.micro_gap_depth_tol_q16)) {
                    is_micro = 1u;
                }
            }
            if (is_micro) {
                ws->hole_mask[idx] = (uint8_t)ZC_LR_HOLE_MICRO_GAP;
                ctx->tel.micro_gap_pixels++;
            } else {
                ws->hole_mask[idx] = (uint8_t)ZC_LR_HOLE_DISOCCLUSION;
                ctx->tel.disocclusion_pixels++;
            }
        }
    }

    /* Iterative synchronous background-guided propagation */
    uint32_t max_passes = ctx->cfg.inpaint_max_passes;
    for (uint32_t pass = 0u; pass < max_passes; ++pass) {
        uint32_t filled_this_pass = 0u;
        for (uint32_t y = 0u; y < h; ++y) {
            for (uint32_t x = 0u; x < w; ++x) {
                uint32_t idx = y * w + x;
                if (cur_v[idx]) {
                    nxt_c[idx] = cur_c[idx];
                    nxt_d[idx] = cur_d[idx];
                    nxt_v[idx] = 1u;
                    continue;
                }

                /* Pass 1: find local max valid depth in 3x3 neighborhood */
                zc_q16_t max_d = -1;
                int32_t y0 = (y > 0u) ? (int32_t)y - 1 : 0;
                int32_t y1 = (y + 1u < h) ? (int32_t)y + 1 : (int32_t)h - 1;
                int32_t x0 = (x > 0u) ? (int32_t)x - 1 : 0;
                int32_t x1 = (x + 1u < w) ? (int32_t)x + 1 : (int32_t)w - 1;

                for (int32_t ny = y0; ny <= y1; ++ny) {
                    for (int32_t nx = x0; nx <= x1; ++nx) {
                        uint32_t ni = (uint32_t)ny * w + (uint32_t)nx;
                        if (!cur_v[ni]) {
                            continue;
                        }
                        if (cur_d[ni] > max_d) {
                            max_d = cur_d[ni];
                        }
                    }
                }

                if (max_d < 0) {
                    nxt_c[idx] = cur_c[idx];
                    nxt_d[idx] = cur_d[idx];
                    nxt_v[idx] = 0u;
                    continue;
                }

                /*
                 * Guard against wide disocclusions where a pixel initially touches only
                 * the closer foreground edge: scan 4 cardinal directions to find the
                 * farthest bounding valid depth of this hole region. Defer filling until
                 * the background wave reaches this pixel (unless on final pass).
                 */
                if (pass + 1u < max_passes && max_d != ZC_LR_DEPTH_INF_SENTINEL) {
                    zc_q16_t region_max_d = max_d;
                    static const int32_t dirs[4][2] = { { -1, 0 }, { 1, 0 }, { 0, -1 }, { 0, 1 } };
                    for (uint32_t d = 0u; d < 4u; ++d) {
                        int32_t px = (int32_t)x;
                        int32_t py = (int32_t)y;
                        for (uint32_t step = 0u; step < max_passes; ++step) {
                            px += dirs[d][0];
                            py += dirs[d][1];
                            if (px < 0 || py < 0 || px >= (int32_t)w || py >= (int32_t)h) {
                                break;
                            }
                            uint32_t ri = (uint32_t)py * w + (uint32_t)px;
                            if (cur_v[ri]) {
                                if (cur_d[ri] > region_max_d) {
                                    region_max_d = cur_d[ri];
                                }
                                break;
                            }
                        }
                    }
                    uint32_t has_bg_neighbor = 0u;
                    if (region_max_d == ZC_LR_DEPTH_INF_SENTINEL) {
                        has_bg_neighbor = (max_d == ZC_LR_DEPTH_INF_SENTINEL);
                    } else if ((region_max_d - max_d) <= ctx->cfg.bg_depth_tol_q16) {
                        has_bg_neighbor = 1u;
                    }
                    if (!has_bg_neighbor) {
                        nxt_c[idx] = cur_c[idx];
                        nxt_d[idx] = cur_d[idx];
                        nxt_v[idx] = 0u;
                        continue;
                    }
                }

                /* Pass 2: average ONLY background-plane neighbors matching max_d */
                uint32_t sr = 0u, sg = 0u, sb = 0u, cnt = 0u;
                for (int32_t ny = y0; ny <= y1; ++ny) {
                    for (int32_t nx = x0; nx <= x1; ++nx) {
                        uint32_t ni = (uint32_t)ny * w + (uint32_t)nx;
                        if (!cur_v[ni]) {
                            continue;
                        }
                        uint32_t is_bg = 0u;
                        if (max_d == ZC_LR_DEPTH_INF_SENTINEL) {
                            is_bg = (cur_d[ni] == ZC_LR_DEPTH_INF_SENTINEL);
                        } else if (cur_d[ni] != ZC_LR_DEPTH_INF_SENTINEL) {
                            zc_q16_t diff = max_d - cur_d[ni];
                            if (diff >= 0 && diff <= ctx->cfg.bg_depth_tol_q16) {
                                is_bg = 1u;
                            }
                        }
                        if (is_bg) {
                            sr += cur_c[ni].r;
                            sg += cur_c[ni].g;
                            sb += cur_c[ni].b;
                            cnt++;
                        }
                    }
                }

                if (cnt > 0u) {
                    nxt_c[idx].r = (uint8_t)(sr / cnt);
                    nxt_c[idx].g = (uint8_t)(sg / cnt);
                    nxt_c[idx].b = (uint8_t)(sb / cnt);
                    nxt_c[idx].a = 255u;
                    nxt_d[idx] = max_d;
                    nxt_v[idx] = 1u;
                    filled_this_pass++;
                } else {
                    nxt_c[idx] = cur_c[idx];
                    nxt_d[idx] = cur_d[idx];
                    nxt_v[idx] = 0u;
                }
            }
        }

        /* Swap ping-pong buffers */
        zc_lr_rgba8_t *tc = cur_c; cur_c = nxt_c; nxt_c = tc;
        zc_q16_t *td = cur_d; cur_d = nxt_d; nxt_d = td;
        uint8_t *tv = cur_v; cur_v = nxt_v; nxt_v = tv;
        ctx->tel.filled_pixels += filled_this_pass;
        if (filled_this_pass == 0u) {
            break;
        }
    }

    /* Controlled fallback for any pixels still uncovered (e.g. wide OOB bands) */
    for (uint32_t i = 0u; i < total; ++i) {
        if (!cur_v[i]) {
            cur_c[i].r = (uint8_t)zc_lr__border_darken(cur_c[i].r, ctx->cfg.border_darken_permille);
            cur_c[i].g = (uint8_t)zc_lr__border_darken(cur_c[i].g, ctx->cfg.border_darken_permille);
            cur_c[i].b = (uint8_t)zc_lr__border_darken(cur_c[i].b, ctx->cfg.border_darken_permille);
            cur_c[i].a = 255u;
        }
    }

    *io_color = cur_c;
    *io_depth = cur_d;
    *io_valid = cur_v;
}

/* -------------------------------------------------------------------------- */
/* Public API                                                                 */
/* -------------------------------------------------------------------------- */

static inline void zc_lr_default_config(zc_lr_config_t *cfg) {
    if (!cfg) {
        return;
    }
    zc_lr__zero_bytes(cfg, sizeof(*cfg));
    cfg->enabled = 1u;
    cfg->enable_6dof = 1u;
    cfg->enable_motion_extrap = 1u;
    cfg->inpaint_max_passes = 16u;
    cfg->min_valid_depth_permille = 500u;     /* >= 50% valid depth required for 6DoF */
    cfg->border_darken_permille = 500u;       /* 50% brightness on wide OOB bands */
    cfg->bg_depth_tol_q16 = ZC_Q16_ONE;       /* 1.0m background similarity tolerance */
    cfg->micro_gap_depth_tol_q16 = ZC_Q16_HALF; /* 0.5m micro-gap similarity tolerance */
    cfg->max_rot_deg_q16 = ZC_Q16_FROM_INT(30);
    cfg->max_trans_m_q16 = ZC_Q16_FROM_INT(5);
    cfg->damp_trans_start_m_q16 = ZC_Q16_FROM_INT(2);
    cfg->min_trans_m_q16 = 64;                /* ~0.001m threshold */
    cfg->max_motion_extrap_q16 = ZC_Q16_FROM_INT(4);
    cfg->max_frame_age_ns = UINT64_C(100000000); /* 100ms */
}

static inline void zc_lr_default_projection(zc_lr_projection_t *proj) {
    if (!proj) {
        return;
    }
    proj->depth_convention = ZC_LR_DEPTH_NORMAL;
    proj->handedness = ZC_LR_LEFT_HANDED;
    proj->origin = ZC_LR_ORIGIN_TOP_LEFT;
    proj->near_plane_q16 = ZC_Q16_ONE / 10;      /* 0.1m */
    proj->far_plane_q16 = ZC_Q16_FROM_INT(1000); /* 1000m */
}

static inline zc_lr_status_t zc_lr_init(zc_lr_ctx_t *ctx,
                                        const zc_lr_config_t *cfg,
                                        const zc_lr_projection_t *proj,
                                        uint32_t width,
                                        uint32_t height) {
    if (!ctx) {
        return ZC_LR_ERR_NULL;
    }
    if (width == 0u || height == 0u) {
        return ZC_LR_ERR_BAD_DIM;
    }
    zc_lr__zero_bytes(ctx, sizeof(*ctx));
    if (cfg) {
        ctx->cfg = *cfg;
    } else {
        zc_lr_default_config(&ctx->cfg);
    }
    if (proj) {
        ctx->proj = *proj;
    } else {
        zc_lr_default_projection(&ctx->proj);
    }
    ctx->width = width;
    ctx->height = height;
    return ZC_LR_OK;
}

static inline void zc_lr_set_enabled(zc_lr_ctx_t *ctx, uint32_t enabled) {
    if (!ctx) {
        return;
    }
    ctx->cfg.enabled = enabled ? 1u : 0u;
}

static inline void zc_lr_notify_resize(zc_lr_ctx_t *ctx,
                                       const zc_lr_workspace_t *ws,
                                       uint32_t new_width,
                                       uint32_t new_height) {
    if (!ctx) {
        return;
    }
    ctx->width = new_width;
    ctx->height = new_height;
    if (ws && ws->valid_a && ws->valid_b && ws->hole_mask && ws->capacity_pixels > 0u) {
        zc_lr__zero_bytes(ws->valid_a, ws->capacity_pixels);
        zc_lr__zero_bytes(ws->valid_b, ws->capacity_pixels);
        zc_lr__zero_bytes(ws->hole_mask, ws->capacity_pixels);
    }
}

static inline zc_lr_status_t zc_lr_process_frame(zc_lr_ctx_t *ctx,
                                                 const zc_lr_buffers_t *bufs,
                                                 const zc_lr_workspace_t *ws,
                                                 const zc_lr_pose_t *rendered_pose,
                                                 const zc_lr_pose_t *late_pose) {
    if (!ctx || !bufs || !ws || !rendered_pose || !late_pose) {
        return ZC_LR_ERR_NULL;
    }
    if (!bufs->scene_color || !bufs->out_color) {
        return ZC_LR_ERR_NULL;
    }
    if (bufs->out_width == 0u || bufs->out_height == 0u) {
        return ZC_LR_ERR_BAD_DIM;
    }

    uint32_t total = bufs->out_width * bufs->out_height;
    if (ws->capacity_pixels < total ||
        !ws->color_a || !ws->color_b ||
        !ws->depth_a || !ws->depth_b ||
        !ws->valid_a || !ws->valid_b || !ws->hole_mask) {
        return ZC_LR_ERR_WORKSPACE;
    }

    /* Reset per-frame telemetry while preserving cumulative counters */
    uint64_t saved_proc = ctx->tel.frames_processed;
    uint64_t saved_cut = ctx->tel.cut_bypass_count;
    uint64_t saved_stale = ctx->tel.stale_bypass_count;
    uint64_t saved_resize = ctx->tel.resize_bypass_count;
    uint64_t saved_depth_fb = ctx->tel.depth_fallback_count;
    uint64_t saved_dis = ctx->tel.disabled_bypass_count;
    zc_lr__zero_bytes(&ctx->tel, sizeof(ctx->tel));
    ctx->tel.frames_processed = saved_proc + 1u;
    ctx->tel.cut_bypass_count = saved_cut;
    ctx->tel.stale_bypass_count = saved_stale;
    ctx->tel.resize_bypass_count = saved_resize;
    ctx->tel.depth_fallback_count = saved_depth_fb;
    ctx->tel.disabled_bypass_count = saved_dis;
    ctx->tel.total_pixels = total;

    /* Hot-disable check */
    if (!ctx->cfg.enabled) {
        ctx->tel.applied_mode = ZC_LR_MODE_BYPASS_DISABLED;
        ctx->tel.disabled_bypass_count++;
        zc_lr__copy_with_hud(ctx, bufs, total);
        return ZC_LR_OK;
    }

    /* Resolution / dimension mismatch check (§4.3) */
    uint32_t dim_mismatch = 0u;
    if (bufs->src_width != ctx->width || bufs->src_height != ctx->height ||
        bufs->out_width != ctx->width || bufs->out_height != ctx->height) {
        dim_mismatch = 1u;
    }
    if (bufs->depth && (bufs->depth_width != ctx->width || bufs->depth_height != ctx->height)) {
        dim_mismatch = 1u;
    }
    if (bufs->motion && (bufs->motion_width != ctx->width || bufs->motion_height != ctx->height)) {
        dim_mismatch = 1u;
    }
    if (bufs->hud_layer && (bufs->hud_width != ctx->width || bufs->hud_height != ctx->height)) {
        dim_mismatch = 1u;
    }
    if (dim_mismatch) {
        ctx->tel.applied_mode = ZC_LR_MODE_BYPASS_RESIZE;
        ctx->tel.resize_bypass_count++;
        if (bufs->src_width == bufs->out_width && bufs->src_height == bufs->out_height) {
            zc_lr__copy_with_hud(ctx, bufs, total);
        }
        return ZC_LR_OK;
    }

    /* Frame age / staleness check (§4.1) */
    if (ctx->cfg.max_frame_age_ns > 0u &&
        late_pose->timestamp_ns > rendered_pose->timestamp_ns &&
        (late_pose->timestamp_ns - rendered_pose->timestamp_ns) > ctx->cfg.max_frame_age_ns) {
        ctx->tel.applied_mode = ZC_LR_MODE_BYPASS_STALE;
        ctx->tel.stale_bypass_count++;
        zc_lr__copy_with_hud(ctx, bufs, total);
        return ZC_LR_OK;
    }

    /* Compute relative pose */
    zc_q16_t dyaw = late_pose->yaw_deg_q16 - rendered_pose->yaw_deg_q16;
    zc_q16_t dpitch = late_pose->pitch_deg_q16 - rendered_pose->pitch_deg_q16;
    zc_q16_t droll = late_pose->roll_deg_q16 - rendered_pose->roll_deg_q16;

    zc_lr_vec3_t rot_v = { dyaw, dpitch, droll };
    zc_q16_t rot_mag = zc_lr__vec3_len(rot_v);

    zc_lr_vec3_t delta_pos = {
        rendered_pose->pos_q16.x - late_pose->pos_q16.x,
        rendered_pose->pos_q16.y - late_pose->pos_q16.y,
        rendered_pose->pos_q16.z - late_pose->pos_q16.z
    };
    zc_q16_t trans_dist = zc_lr__vec3_len(delta_pos);

    /* Camera cut / teleport / excessive jump bypass (§4.5) */
    if (rendered_pose->camera_cut_flag || late_pose->camera_cut_flag ||
        rot_mag > ctx->cfg.max_rot_deg_q16 ||
        trans_dist > ctx->cfg.max_trans_m_q16) {
        ctx->tel.applied_mode = ZC_LR_MODE_BYPASS_CUT;
        ctx->tel.cut_bypass_count++;
        zc_lr__copy_with_hud(ctx, bufs, total);
        return ZC_LR_OK;
    }

    /* Moderate translation damping (§4.5) */
    if (ctx->cfg.damp_trans_start_m_q16 > 0 && trans_dist > ctx->cfg.damp_trans_start_m_q16) {
        zc_q16_t target_dist = ctx->cfg.damp_trans_start_m_q16;
        zc_q16_t scale = zc_q16_div(target_dist, trans_dist);
        delta_pos.x = zc_q16_mul(delta_pos.x, scale);
        delta_pos.y = zc_q16_mul(delta_pos.y, scale);
        delta_pos.z = zc_q16_mul(delta_pos.z, scale);
        trans_dist = target_dist;
    }

    ctx->tel.applied_rot_deg_q16 = rot_mag;
    ctx->tel.applied_trans_dist_q16 = trans_dist;

    zc_lr_mat3_t r_rend = zc_lr__mat3_from_euler_deg(rendered_pose->yaw_deg_q16,
                                                     rendered_pose->pitch_deg_q16,
                                                     rendered_pose->roll_deg_q16);
    zc_lr_mat3_t r_late = zc_lr__mat3_from_euler_deg(late_pose->yaw_deg_q16,
                                                     late_pose->pitch_deg_q16,
                                                     late_pose->roll_deg_q16);
    zc_lr_mat3_t r_late_t = zc_lr__mat3_transpose(&r_late);
    zc_lr_mat3_t r_rel = zc_lr__mat3_mul(&r_late_t, &r_rend);
    zc_lr_mat3_t r_rel_inv = zc_lr__mat3_transpose(&r_rel);

    /* Validate depth buffer availability & quality (§4.7) */
    uint32_t valid_depth_count = 0u;
    uint32_t depth_usable = 0u;
    if (bufs->depth && !bufs->depth_invalid_flag) {
        for (uint32_t i = 0u; i < total; ++i) {
            zc_q16_t lin = 0;
            uint8_t is_inf = 0u;
            if (zc_lr__depth_decode(bufs->depth[i], &ctx->proj, &lin, &is_inf)) {
                valid_depth_count++;
            } else {
                ctx->tel.invalid_depth_pixels++;
            }
        }
        uint32_t permille = (total > 0u) ? ((valid_depth_count * 1000u) / total) : 0u;
        if (permille >= ctx->cfg.min_valid_depth_permille) {
            depth_usable = 1u;
        }
    }

    /* Decide between pure rotational mode vs full 6DoF */
    uint32_t want_6dof = (ctx->cfg.enable_6dof && trans_dist > ctx->cfg.min_trans_m_q16) ? 1u : 0u;
    if (want_6dof && !depth_usable) {
        ctx->tel.applied_mode = ZC_LR_MODE_FALLBACK_ROT;
        ctx->tel.depth_fallback_count++;
        zc_lr__reproject_rot_only(ctx, bufs, ws, rendered_pose, late_pose, &r_rel_inv);
        ctx->tel.filled_permille = (total > 0u) ? ((ctx->tel.filled_pixels * 1000u) / total) : 0u;
        return ZC_LR_OK;
    }
    if (!want_6dof) {
        ctx->tel.applied_mode = ZC_LR_MODE_ROT_ONLY;
        zc_lr__reproject_rot_only(ctx, bufs, ws, rendered_pose, late_pose, &r_rel_inv);
        ctx->tel.filled_permille = (total > 0u) ? ((ctx->tel.filled_pixels * 1000u) / total) : 0u;
        return ZC_LR_OK;
    }

    /* Full 6DoF forward depth-tested reprojection */
    ctx->tel.applied_mode = ZC_LR_MODE_FULL_6DOF;
    uint32_t w = ctx->width;
    uint32_t h = ctx->height;

    for (uint32_t i = 0u; i < total; ++i) {
        ws->valid_a[i] = 0u;
        ws->valid_b[i] = 0u;
        ws->depth_a[i] = ZC_LR_DEPTH_INF_SENTINEL;
        ws->depth_b[i] = ZC_LR_DEPTH_INF_SENTINEL;
        ws->color_a[i].r = 0u;
        ws->color_a[i].g = 0u;
        ws->color_a[i].b = 0u;
        ws->color_a[i].a = 255u;
        ws->hole_mask[i] = (uint8_t)ZC_LR_HOLE_NONE;
    }

    zc_q16_t fx_r, fy_r, cx_r, cy_r;
    zc_q16_t fx_l, fy_l, cx_l, cy_l;
    zc_lr__compute_intrinsics(w, h, rendered_pose, &fx_r, &fy_r, &cx_r, &cy_r);
    zc_lr__compute_intrinsics(w, h, late_pose, &fx_l, &fy_l, &cx_l, &cy_l);

    /* Translation of rendered origin into late camera frame */
    zc_lr_vec3_t t_late = zc_lr__mat3_mul_vec3(&r_late_t, delta_pos);

    int32_t y_sign = (ctx->proj.origin == ZC_LR_ORIGIN_BOTTOM_LEFT) ? -1 : 1;
    int32_t z_sign = (ctx->proj.handedness == ZC_LR_RIGHT_HANDED) ? -1 : 1;

    for (uint32_t sy = 0u; sy < h; ++sy) {
        for (uint32_t sx = 0u; sx < w; ++sx) {
            uint32_t sidx = sy * w + sx;
            zc_q16_t lin_z = 0;
            uint8_t is_inf = 0u;
            if (!zc_lr__depth_decode(bufs->depth[sidx], &ctx->proj, &lin_z, &is_inf)) {
                continue;
            }

            zc_lr_vec3_t p_l;
            zc_q16_t px = ZC_Q16_FROM_INT((int32_t)sx) - cx_r;
            zc_q16_t py = (ZC_Q16_FROM_INT((int32_t)sy) - cy_r) * y_sign;
            zc_q16_t ray_x = zc_q16_div(px, fx_r);
            zc_q16_t ray_y = zc_q16_div(py, fy_r);

            uint32_t apply_trans = is_inf ? 0u : 1u;
            if (is_inf) {
                ctx->tel.infinite_pixels++;
            }

            zc_q16_t motion_dx = 0;
            zc_q16_t motion_dy = 0;
            if (bufs->motion) {
                zc_lr_motion_t mv = bufs->motion[sidx];
                if (mv.is_translucent) {
                    /* Conservative handling for translucent surfaces (§4.6) */
                    apply_trans = 0u;
                    ctx->tel.translucent_pixels++;
                } else if (mv.is_dynamic) {
                    ctx->tel.dynamic_pixels++;
                    if (ctx->cfg.enable_motion_extrap) {
                        motion_dx = zc_q16_clamp(mv.dx, -ctx->cfg.max_motion_extrap_q16, ctx->cfg.max_motion_extrap_q16);
                        motion_dy = zc_q16_clamp(mv.dy, -ctx->cfg.max_motion_extrap_q16, ctx->cfg.max_motion_extrap_q16);
                    }
                }
            }

            if (!apply_trans) {
                zc_lr_vec3_t ray_r = { ray_x, ray_y, ZC_Q16_ONE * z_sign };
                p_l = zc_lr__mat3_mul_vec3(&r_rel, ray_r);
            } else {
                zc_lr_vec3_t p_r = {
                    zc_q16_mul(ray_x, lin_z),
                    zc_q16_mul(ray_y, lin_z),
                    lin_z * z_sign
                };
                zc_lr_vec3_t pr_rot = zc_lr__mat3_mul_vec3(&r_rel, p_r);
                p_l.x = pr_rot.x + t_late.x;
                p_l.y = pr_rot.y + t_late.y;
                p_l.z = pr_rot.z + t_late.z;
            }

            zc_q16_t lz = p_l.z * z_sign;
            if (lz <= ctx->proj.near_plane_q16 && apply_trans) {
                continue;
            }
            if (lz <= 0) {
                continue;
            }

            zc_q16_t tx_q16 = cx_l + zc_q16_mul(fx_l, zc_q16_div(p_l.x, lz)) + motion_dx;
            zc_q16_t ty_q16 = cy_l + zc_q16_mul(fy_l, zc_q16_div(p_l.y, lz)) * y_sign + motion_dy;

            int32_t tx = (tx_q16 + ZC_Q16_HALF) >> ZC_Q16_SHIFT;
            int32_t ty = (ty_q16 + ZC_Q16_HALF) >> ZC_Q16_SHIFT;
            if (tx < 0 || ty < 0 || tx >= (int32_t)w || ty >= (int32_t)h) {
                continue;
            }

            uint32_t tidx = (uint32_t)ty * w + (uint32_t)tx;
            zc_q16_t write_z = apply_trans ? lz : ZC_LR_DEPTH_INF_SENTINEL;

            /* Closest-depth wins (deterministic occlusion handling) */
            if (!ws->valid_a[tidx] || write_z < ws->depth_a[tidx]) {
                if (!ws->valid_a[tidx]) {
                    ctx->tel.valid_reprojected_pixels++;
                }
                ws->valid_a[tidx] = 1u;
                ws->depth_a[tidx] = write_z;
                ws->color_a[tidx] = bufs->scene_color[sidx];
            }
        }
    }

    /* Background-depth-guided hole filling for disocclusions & gaps */
    zc_lr_rgba8_t *final_c = ws->color_a;
    zc_q16_t *final_d = ws->depth_a;
    uint8_t *final_v = ws->valid_a;
    zc_lr__fill_holes_bg_guided(ctx, ws, &final_c, &final_d, &final_v);
    (void)final_d;
    (void)final_v;

    for (uint32_t i = 0u; i < total; ++i) {
        bufs->out_color[i] = final_c[i];
    }

    /* Compose non-diegetic HUD/UI layer LAST (zero geometric distortion) */
    zc_lr__composite_hud(bufs->out_color, bufs->hud_layer, total, &ctx->tel.hud_composited_pixels);

    ctx->tel.filled_permille = (total > 0u) ? ((ctx->tel.filled_pixels * 1000u) / total) : 0u;
    return ZC_LR_OK;
}

static inline void zc_lr_get_telemetry(const zc_lr_ctx_t *ctx, zc_lr_telemetry_t *out) {
    if (!ctx || !out) {
        return;
    }
    *out = ctx->tel;
}

#ifdef __cplusplus
}
#endif

#endif /* ZC_LATE_REPROJ_V2_H */
