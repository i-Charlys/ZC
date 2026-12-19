#include <assert.h>
#include <stdio.h>
#include <stdint.h>
#include <string.h>

#include "zc_late_reproj_v2.h"

#define TEST_W 64u
#define TEST_H 48u
#define TEST_PIX (TEST_W * TEST_H)

/* Static zero-heap scene & workspace storage */
static zc_lr_rgba8_t g_scene[TEST_PIX];
static zc_q16_t      g_depth[TEST_PIX];
static zc_lr_motion_t g_motion[TEST_PIX];
static zc_lr_rgba8_t g_hud[TEST_PIX];
static zc_lr_rgba8_t g_out_a[TEST_PIX];
static zc_lr_rgba8_t g_out_b[TEST_PIX];

static zc_lr_rgba8_t g_ws_ca[TEST_PIX];
static zc_lr_rgba8_t g_ws_cb[TEST_PIX];
static zc_q16_t      g_ws_da[TEST_PIX];
static zc_q16_t      g_ws_db[TEST_PIX];
static uint8_t       g_ws_va[TEST_PIX];
static uint8_t       g_ws_vb[TEST_PIX];
static uint8_t       g_ws_hm[TEST_PIX];

static zc_lr_workspace_t make_workspace(void) {
    zc_lr_workspace_t ws;
    ws.capacity_pixels = TEST_PIX;
    ws.color_a = g_ws_ca;
    ws.color_b = g_ws_cb;
    ws.depth_a = g_ws_da;
    ws.depth_b = g_ws_db;
    ws.valid_a = g_ws_va;
    ws.valid_b = g_ws_vb;
    ws.hole_mask = g_ws_hm;
    return ws;
}

static zc_lr_buffers_t make_buffers(zc_lr_rgba8_t *out, const zc_q16_t *depth) {
    zc_lr_buffers_t b;
    b.src_width = TEST_W;
    b.src_height = TEST_H;
    b.scene_color = g_scene;
    b.depth_width = TEST_W;
    b.depth_height = TEST_H;
    b.depth = depth;
    b.depth_invalid_flag = 0u;
    b.motion_width = TEST_W;
    b.motion_height = TEST_H;
    b.motion = g_motion;
    b.hud_width = TEST_W;
    b.hud_height = TEST_H;
    b.hud_layer = g_hud;
    b.out_width = TEST_W;
    b.out_height = TEST_H;
    b.out_color = out;
    return b;
}

static zc_lr_pose_t make_base_pose(uint64_t frame_id, uint64_t ts_ns) {
    zc_lr_pose_t p;
    memset(&p, 0, sizeof(p));
    p.fov_h_deg_q16 = ZC_Q16_FROM_INT(90);
    p.fov_v_deg_q16 = ZC_Q16_FROM_INT(68);
    p.frame_id = frame_id;
    p.timestamp_ns = ts_ns;
    return p;
}

static void build_synthetic_scene(void) {
    for (uint32_t y = 0u; y < TEST_H; ++y) {
        for (uint32_t x = 0u; x < TEST_W; ++x) {
            uint32_t idx = y * TEST_W + x;

            /* Clear motion & HUD */
            memset(&g_motion[idx], 0, sizeof(g_motion[idx]));
            g_hud[idx] = (zc_lr_rgba8_t){ 0u, 0u, 0u, 0u };

            if (y < 10u) {
                /* Infinite skybox */
                g_scene[idx] = (zc_lr_rgba8_t){ 20u, 40u, 180u, 255u };
                g_depth[idx] = ZC_LR_DEPTH_INF_SENTINEL;
            } else {
                /* Structured background wall at 10.0m (distinct green tone) */
                uint8_t checker = (((x / 8u) + (y / 8u)) & 1u) ? 20u : 0u;
                g_scene[idx] = (zc_lr_rgba8_t){ 30u, (uint8_t)(160u + checker), 50u, 255u };
                g_depth[idx] = ZC_Q16_FROM_INT(10);
            }

            /* Foreground pillar at 2.0m (bright red) creating disocclusions on lateral move */
            if (x >= 20u && x <= 30u && y >= 14u && y <= 40u) {
                g_scene[idx] = (zc_lr_rgba8_t){ 240u, 20u, 20u, 255u };
                g_depth[idx] = ZC_Q16_FROM_INT(2);
            }

            /* Dynamic object at 5.0m (yellow) with horizontal motion vector */
            if (x >= 44u && x <= 50u && y >= 18u && y <= 26u) {
                g_scene[idx] = (zc_lr_rgba8_t){ 240u, 220u, 30u, 255u };
                g_depth[idx] = ZC_Q16_FROM_INT(5);
                g_motion[idx].dx = ZC_Q16_FROM_INT(2);
                g_motion[idx].dy = 0;
                g_motion[idx].is_dynamic = 1u;
            }
        }
    }

    /* Centered opaque crosshair HUD reticle (magenta) */
    uint32_t cx = TEST_W / 2u;
    uint32_t cy = TEST_H / 2u;
    for (int32_t d = -2; d <= 2; ++d) {
        g_hud[cy * TEST_W + (uint32_t)((int32_t)cx + d)] = (zc_lr_rgba8_t){ 255u, 0u, 255u, 255u };
        g_hud[(uint32_t)((int32_t)cy + d) * TEST_W + cx] = (zc_lr_rgba8_t){ 255u, 0u, 255u, 255u };
    }
    /* Semi-transparent HUD corner badge */
    g_hud[2u * TEST_W + 2u] = (zc_lr_rgba8_t){ 255u, 255u, 255u, 128u };
}

static void assert_reticle_exact(const zc_lr_rgba8_t *out) {
    uint32_t cx = TEST_W / 2u;
    uint32_t cy = TEST_H / 2u;
    for (int32_t d = -2; d <= 2; ++d) {
        zc_lr_rgba8_t ph = out[cy * TEST_W + (uint32_t)((int32_t)cx + d)];
        zc_lr_rgba8_t pv = out[(uint32_t)((int32_t)cy + d) * TEST_W + cx];
        assert(ph.r == 255u && ph.g == 0u && ph.b == 255u && ph.a == 255u);
        assert(pv.r == 255u && pv.g == 0u && pv.b == 255u && pv.a == 255u);
    }
}

static void test_pure_rotational_reprojection(void) {
    zc_lr_ctx_t ctx;
    assert(zc_lr_init(&ctx, NULL, NULL, TEST_W, TEST_H) == ZC_LR_OK);
    zc_lr_workspace_t ws = make_workspace();
    zc_lr_buffers_t bufs = make_buffers(g_out_a, g_depth);

    zc_lr_pose_t rpose = make_base_pose(1u, 10000000u);
    zc_lr_pose_t lpose = make_base_pose(1u, 18000000u);
    lpose.yaw_deg_q16 = ZC_Q16_FROM_INT(5); /* pure 5-deg yaw rotation */

    assert(zc_lr_process_frame(&ctx, &bufs, &ws, &rpose, &lpose) == ZC_LR_OK);

    zc_lr_telemetry_t tel;
    zc_lr_get_telemetry(&ctx, &tel);
    assert(tel.applied_mode == ZC_LR_MODE_ROT_ONLY);
    assert(tel.applied_rot_deg_q16 > 0);
    assert(tel.applied_trans_dist_q16 == 0);
    assert(tel.disocclusion_pixels == 0u);
    assert(tel.border_hole_pixels > 0u);
    assert(tel.hud_composited_pixels == 10u);
    assert_reticle_exact(g_out_a);
}

static void test_6dof_disocclusion_bg_guided_fill(void) {
    zc_lr_ctx_t ctx;
    assert(zc_lr_init(&ctx, NULL, NULL, TEST_W, TEST_H) == ZC_LR_OK);
    zc_lr_workspace_t ws = make_workspace();
    zc_lr_buffers_t bufs = make_buffers(g_out_a, g_depth);

    zc_lr_pose_t rpose = make_base_pose(2u, 20000000u);
    zc_lr_pose_t lpose = make_base_pose(2u, 28000000u);
    /* Translate camera to the left by 0.5m: near pillar shifts right more than far wall */
    lpose.pos_q16.x = -(ZC_Q16_HALF);

    assert(zc_lr_process_frame(&ctx, &bufs, &ws, &rpose, &lpose) == ZC_LR_OK);

    zc_lr_telemetry_t tel;
    zc_lr_get_telemetry(&ctx, &tel);
    assert(tel.applied_mode == ZC_LR_MODE_FULL_6DOF);
    assert(tel.applied_trans_dist_q16 > 0);
    assert(tel.infinite_pixels > 0u);
    assert(tel.dynamic_pixels > 0u);
    assert(tel.disocclusion_pixels > 0u);
    assert(tel.filled_pixels > 0u);
    assert(tel.filled_permille > 0u);
    assert_reticle_exact(g_out_a);

    /*
     * Check background-guided disocclusion fill on the uncovered strip just left
     * of the shifted red pillar (around y = 24, where HUD is not covering).
     * None of the newly disoccluded pixels should bleed foreground red (r > 180).
     */
    uint32_t bg_verified = 0u;
    for (uint32_t x = 18u; x <= 32u; ++x) {
        uint32_t idx = 28u * TEST_W + x;
        if (ws.hole_mask[idx] == (uint8_t)ZC_LR_HOLE_DISOCCLUSION) {
            zc_lr_rgba8_t c = g_out_a[idx];
            assert(c.g > c.r); /* Filled by green background wall, NOT red pillar */
            assert(c.r < 100u);
            bg_verified++;
        }
    }
    assert(bg_verified > 0u);
}

static void test_determinism(void) {
    zc_lr_ctx_t ctx1, ctx2;
    assert(zc_lr_init(&ctx1, NULL, NULL, TEST_W, TEST_H) == ZC_LR_OK);
    assert(zc_lr_init(&ctx2, NULL, NULL, TEST_W, TEST_H) == ZC_LR_OK);
    zc_lr_workspace_t ws = make_workspace();

    zc_lr_pose_t rpose = make_base_pose(3u, 30000000u);
    zc_lr_pose_t lpose = make_base_pose(3u, 38000000u);
    lpose.yaw_deg_q16 = ZC_Q16_FROM_INT(2);
    lpose.pos_q16.x = ZC_Q16_HALF;

    zc_lr_buffers_t ba = make_buffers(g_out_a, g_depth);
    zc_lr_buffers_t bb = make_buffers(g_out_b, g_depth);
    assert(zc_lr_process_frame(&ctx1, &ba, &ws, &rpose, &lpose) == ZC_LR_OK);
    assert(zc_lr_process_frame(&ctx2, &bb, &ws, &rpose, &lpose) == ZC_LR_OK);

    assert(memcmp(g_out_a, g_out_b, sizeof(g_out_a)) == 0);
    zc_lr_telemetry_t t1, t2;
    zc_lr_get_telemetry(&ctx1, &t1);
    zc_lr_get_telemetry(&ctx2, &t2);
    assert(t1.valid_reprojected_pixels == t2.valid_reprojected_pixels);
    assert(t1.disocclusion_pixels == t2.disocclusion_pixels);
    assert(t1.filled_pixels == t2.filled_pixels);
}

static void test_cut_stale_and_hot_disable(void) {
    zc_lr_ctx_t ctx;
    assert(zc_lr_init(&ctx, NULL, NULL, TEST_W, TEST_H) == ZC_LR_OK);
    zc_lr_workspace_t ws = make_workspace();
    zc_lr_buffers_t bufs = make_buffers(g_out_a, g_depth);

    zc_lr_pose_t rpose = make_base_pose(4u, 40000000u);
    zc_lr_pose_t lpose = make_base_pose(4u, 48000000u);

    /* Explicit camera cut */
    lpose.camera_cut_flag = 1u;
    assert(zc_lr_process_frame(&ctx, &bufs, &ws, &rpose, &lpose) == ZC_LR_OK);
    zc_lr_telemetry_t tel;
    zc_lr_get_telemetry(&ctx, &tel);
    assert(tel.applied_mode == ZC_LR_MODE_BYPASS_CUT);
    assert(tel.cut_bypass_count == 1u);
    assert_reticle_exact(g_out_a);

    /* Excessive rotation jump */
    lpose.camera_cut_flag = 0u;
    lpose.yaw_deg_q16 = ZC_Q16_FROM_INT(45);
    assert(zc_lr_process_frame(&ctx, &bufs, &ws, &rpose, &lpose) == ZC_LR_OK);
    zc_lr_get_telemetry(&ctx, &tel);
    assert(tel.applied_mode == ZC_LR_MODE_BYPASS_CUT);
    assert(tel.cut_bypass_count == 2u);

    /* Stale frame age bypass */
    lpose.yaw_deg_q16 = ZC_Q16_FROM_INT(2);
    lpose.timestamp_ns = rpose.timestamp_ns + UINT64_C(250000000); /* 250ms > 100ms */
    assert(zc_lr_process_frame(&ctx, &bufs, &ws, &rpose, &lpose) == ZC_LR_OK);
    zc_lr_get_telemetry(&ctx, &tel);
    assert(tel.applied_mode == ZC_LR_MODE_BYPASS_STALE);
    assert(tel.stale_bypass_count == 1u);

    /* Hot disable */
    lpose.timestamp_ns = rpose.timestamp_ns + UINT64_C(8000000);
    zc_lr_set_enabled(&ctx, 0u);
    assert(zc_lr_process_frame(&ctx, &bufs, &ws, &rpose, &lpose) == ZC_LR_OK);
    zc_lr_get_telemetry(&ctx, &tel);
    assert(tel.applied_mode == ZC_LR_MODE_BYPASS_DISABLED);
    assert(tel.disabled_bypass_count == 1u);
    assert_reticle_exact(g_out_a);
}

static void test_depth_fallback_and_resize(void) {
    zc_lr_ctx_t ctx;
    assert(zc_lr_init(&ctx, NULL, NULL, TEST_W, TEST_H) == ZC_LR_OK);
    zc_lr_workspace_t ws = make_workspace();

    zc_lr_pose_t rpose = make_base_pose(5u, 50000000u);
    zc_lr_pose_t lpose = make_base_pose(5u, 58000000u);
    lpose.pos_q16.x = ZC_Q16_HALF;
    lpose.yaw_deg_q16 = ZC_Q16_FROM_INT(3);

    /* Missing depth buffer => automatic fallback to rotational-only */
    zc_lr_buffers_t no_depth = make_buffers(g_out_a, NULL);
    assert(zc_lr_process_frame(&ctx, &no_depth, &ws, &rpose, &lpose) == ZC_LR_OK);
    zc_lr_telemetry_t tel;
    zc_lr_get_telemetry(&ctx, &tel);
    assert(tel.applied_mode == ZC_LR_MODE_FALLBACK_ROT);
    assert(tel.depth_fallback_count == 1u);
    assert_reticle_exact(g_out_a);

    /* Corrupted / flagged invalid depth buffer => fallback again */
    zc_lr_buffers_t bad_depth = make_buffers(g_out_a, g_depth);
    bad_depth.depth_invalid_flag = 1u;
    assert(zc_lr_process_frame(&ctx, &bad_depth, &ws, &rpose, &lpose) == ZC_LR_OK);
    zc_lr_get_telemetry(&ctx, &tel);
    assert(tel.applied_mode == ZC_LR_MODE_FALLBACK_ROT);
    assert(tel.depth_fallback_count == 2u);

    /* Resolution mismatch triggers resize bypass */
    zc_lr_buffers_t bufs = make_buffers(g_out_a, g_depth);
    zc_lr_notify_resize(&ctx, &ws, 128u, 72u);
    assert(zc_lr_process_frame(&ctx, &bufs, &ws, &rpose, &lpose) == ZC_LR_OK);
    zc_lr_get_telemetry(&ctx, &tel);
    assert(tel.applied_mode == ZC_LR_MODE_BYPASS_RESIZE);
    assert(tel.resize_bypass_count == 1u);
    assert_reticle_exact(g_out_a);
}

int main(void) {
    build_synthetic_scene();
    test_pure_rotational_reprojection();
    test_6dof_disocclusion_bg_guided_fill();
    test_determinism();
    test_cut_stale_and_hot_disable();
    test_depth_fallback_and_resize();
    printf("PASS: test_late_reproj_v2 (5/5 suites)\n");
    return 0;
}
