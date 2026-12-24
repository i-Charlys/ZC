/*
 * zc_runara_2d.h — Zero-Malloc 2D Instanced Batch Renderer & Shelf Atlas Packer
 *
 * Harvests the core 2D rendering architecture of `cococry/runara` (+ Leif's
 * damage-rect culling) into a strict ISO C11 header-only runtime:
 *   - ZERO malloc/calloc/realloc/free, ZERO <stdlib.h>
 *   - ZERO binary floating-point types or operations (deterministic integer /
 *     normalized uint16_t UVs & Q12.4 corner radius)
 *   - ZERO __int128 (portable across GCC/Clang/MSVC/MinGW & freestanding)
 *   - ZERO raw T* pointers inside packed GPU instance buffers
 *   - Strict-aliasing safe (memcpy helper for heterogeneous DMA buffers)
 *   - Overflow-safe uint32_t / uint64_t / int64_t arithmetic
 *
 * Components:
 *   1. 32-byte aligned GPU instance descriptor (`ZcRnInstance`).
 *   2. Overflow-safe integer rectangle math & scissor/damage-rect culling.
 *   3. Immediate-mode instanced quad/rect/glyph queue with automatic adjacent
 *      batch merging on `(texture_id, pipeline_id, scissor_rect)`.
 *   4. Dynamic 2D best-fit shelf texture atlas packer with configurable padding
 *      and normalized `uint16_t` UV generation (`0..65535`).
 */

#ifndef ZC_RUNARA_2D_H
#define ZC_RUNARA_2D_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * Status Codes & Flags
 * ========================================================================= */

#define ZC_RN_OK                0
#define ZC_RN_ERR_INVALID_ARG  (-1)
#define ZC_RN_ERR_ATLAS_FULL   (-2)
#define ZC_RN_ERR_OVERFLOW     (-3)
#define ZC_RN_ERR_QUEUE_FULL   (-4)
#define ZC_RN_ERR_BATCH_FULL   (-5)
#define ZC_RN_ERR_STACK_FULL   (-6)
#define ZC_RN_ERR_STACK_EMPTY  (-7)

#define ZC_RN_FLAG_NONE        0u
#define ZC_RN_FLAG_TEXTURED    (1u << 0)
#define ZC_RN_FLAG_MSDF_GLYPH  (1u << 1)
#define ZC_RN_FLAG_ROUNDED     (1u << 2)
#define ZC_RN_FLAG_SOLID       (1u << 3)
#define ZC_RN_FLAG_CLIPPED     (1u << 4)

#define ZC_RN_UV_MIN           0u
#define ZC_RN_UV_MAX           65535u

/* =========================================================================
 * 32-Byte GPU Instance Descriptor (Zero-Copy DMA Ready)
 * ========================================================================= */

typedef struct ZcRnInstance {
    _Alignas(32) int32_t x;
    int32_t y;
    uint32_t w;
    uint32_t h;
    uint32_t color_rgba8;
    uint16_t uv_u0;
    uint16_t uv_v0;
    uint16_t uv_u1;
    uint16_t uv_v1;
    uint16_t corner_radius_q4;
    uint16_t flags;
} ZcRnInstance;

_Static_assert(sizeof(ZcRnInstance) == 32u, "ZcRnInstance must be exactly 32 bytes");
_Static_assert(_Alignof(ZcRnInstance) == 32u, "ZcRnInstance must be 32-byte aligned");
_Static_assert(offsetof(ZcRnInstance, x) == 0u, "x offset");
_Static_assert(offsetof(ZcRnInstance, y) == 4u, "y offset");
_Static_assert(offsetof(ZcRnInstance, w) == 8u, "w offset");
_Static_assert(offsetof(ZcRnInstance, h) == 12u, "h offset");
_Static_assert(offsetof(ZcRnInstance, color_rgba8) == 16u, "color_rgba8 offset");
_Static_assert(offsetof(ZcRnInstance, uv_u0) == 20u, "uv_u0 offset");
_Static_assert(offsetof(ZcRnInstance, uv_v0) == 22u, "uv_v0 offset");
_Static_assert(offsetof(ZcRnInstance, uv_u1) == 24u, "uv_u1 offset");
_Static_assert(offsetof(ZcRnInstance, uv_v1) == 26u, "uv_v1 offset");
_Static_assert(offsetof(ZcRnInstance, corner_radius_q4) == 28u, "corner_radius_q4 offset");
_Static_assert(offsetof(ZcRnInstance, flags) == 30u, "flags offset");

/* Strict-aliasing-safe serialization into a heterogeneous byte/DMA buffer. */
static inline void zc_rn_instance_pack(uint8_t dst[32], const ZcRnInstance *inst) {
    if (dst == NULL || inst == NULL) {
        return;
    }
    memcpy(dst, inst, sizeof(ZcRnInstance));
}

static inline void zc_rn_instance_unpack(ZcRnInstance *out, const uint8_t src[32]) {
    if (out == NULL || src == NULL) {
        return;
    }
    memcpy(out, src, sizeof(ZcRnInstance));
}

/* =========================================================================
 * Geometry & Overflow-Safe Rect Culling
 * ========================================================================= */

typedef struct ZcRnRect {
    int32_t x;
    int32_t y;
    uint32_t w;
    uint32_t h;
} ZcRnRect;

static inline ZcRnRect zc_rn_rect_empty(void) {
    ZcRnRect r = {0, 0, 0u, 0u};
    return r;
}

static inline bool zc_rn_rect_is_empty(ZcRnRect r) {
    return (r.w == 0u) || (r.h == 0u);
}

static inline bool zc_rn_rect_equal(ZcRnRect a, ZcRnRect b) {
    return (a.x == b.x) && (a.y == b.y) && (a.w == b.w) && (a.h == b.h);
}

/*
 * Computes the intersection of two axis-aligned rects using int64_t arithmetic
 * to eliminate signed/unsigned overflow on extreme coordinates.
 * Returns true iff the intersection has positive area (w > 0 && h > 0).
 */
static inline bool zc_rn_rect_intersect(ZcRnRect a, ZcRnRect b, ZcRnRect *out) {
    if (zc_rn_rect_is_empty(a) || zc_rn_rect_is_empty(b)) {
        if (out != NULL) {
            *out = zc_rn_rect_empty();
        }
        return false;
    }

    int64_t ax0 = (int64_t)a.x;
    int64_t ay0 = (int64_t)a.y;
    int64_t ax1 = ax0 + (int64_t)a.w;
    int64_t ay1 = ay0 + (int64_t)a.h;

    int64_t bx0 = (int64_t)b.x;
    int64_t by0 = (int64_t)b.y;
    int64_t bx1 = bx0 + (int64_t)b.w;
    int64_t by1 = by0 + (int64_t)b.h;

    int64_t x0 = (ax0 > bx0) ? ax0 : bx0;
    int64_t y0 = (ay0 > by0) ? ay0 : by0;
    int64_t x1 = (ax1 < bx1) ? ax1 : bx1;
    int64_t y1 = (ay1 < by1) ? ay1 : by1;

    if (x1 <= x0 || y1 <= y0) {
        if (out != NULL) {
            *out = zc_rn_rect_empty();
        }
        return false;
    }

    if (out != NULL) {
        out->x = (int32_t)x0;
        out->y = (int32_t)y0;
        out->w = (uint32_t)(x1 - x0);
        out->h = (uint32_t)(y1 - y0);
    }
    return true;
}

/* =========================================================================
 * Immediate-Mode Batch Queue & Renderer
 * ========================================================================= */

typedef struct ZcRnBatch {
    uint32_t texture_id;
    uint32_t pipeline_id;
    ZcRnRect scissor_rect;
    uint32_t first_instance;
    uint32_t instance_count;
} ZcRnBatch;

typedef struct ZcRnQuadDesc {
    int32_t x;
    int32_t y;
    uint32_t w;
    uint32_t h;
    uint32_t color_rgba8;
    uint32_t texture_id;
    uint32_t pipeline_id;
    uint16_t uv_u0;
    uint16_t uv_v0;
    uint16_t uv_u1;
    uint16_t uv_v1;
    uint16_t corner_radius_q4;
    uint16_t flags;
} ZcRnQuadDesc;

typedef struct ZcRnTelemetry {
    uint64_t submitted_quads;
    uint64_t emitted_instances;
    uint64_t culled_quads;
    uint64_t batches_emitted;
    uint64_t batches_merged;
} ZcRnTelemetry;

typedef struct ZcRnRenderer {
    ZcRnInstance *instances;
    uint32_t instance_cap;
    uint32_t instance_count;

    ZcRnBatch *batches;
    uint32_t batch_cap;
    uint32_t batch_count;

    ZcRnRect *scissor_stack;
    uint32_t scissor_cap;
    uint32_t scissor_depth;

    ZcRnRect viewport_rect;
    ZcRnRect damage_rect;
    bool has_damage_rect;
    bool in_frame;

    ZcRnTelemetry telemetry;
} ZcRnRenderer;

static inline int zc_rn_init(
    ZcRnRenderer *r,
    ZcRnInstance *instances,
    uint32_t instance_cap,
    ZcRnBatch *batches,
    uint32_t batch_cap,
    ZcRnRect *scissor_stack,
    uint32_t scissor_cap
) {
    if (r == NULL || instances == NULL || instance_cap == 0u ||
        batches == NULL || batch_cap == 0u) {
        return ZC_RN_ERR_INVALID_ARG;
    }
    if (scissor_cap > 0u && scissor_stack == NULL) {
        return ZC_RN_ERR_INVALID_ARG;
    }

    memset(r, 0, sizeof(*r));
    r->instances = instances;
    r->instance_cap = instance_cap;
    r->batches = batches;
    r->batch_cap = batch_cap;
    r->scissor_stack = scissor_stack;
    r->scissor_cap = scissor_cap;
    return ZC_RN_OK;
}

static inline void zc_rn_reset(ZcRnRenderer *r) {
    if (r == NULL) {
        return;
    }
    r->instance_count = 0u;
    r->batch_count = 0u;
    r->scissor_depth = 0u;
    r->viewport_rect = zc_rn_rect_empty();
    r->damage_rect = zc_rn_rect_empty();
    r->has_damage_rect = false;
    r->in_frame = false;
    memset(&r->telemetry, 0, sizeof(r->telemetry));
}

static inline int zc_rn_begin_frame(ZcRnRenderer *r, ZcRnRect viewport_rect) {
    if (r == NULL || r->instances == NULL || r->batches == NULL) {
        return ZC_RN_ERR_INVALID_ARG;
    }
    r->instance_count = 0u;
    r->batch_count = 0u;
    r->scissor_depth = 0u;
    r->viewport_rect = viewport_rect;
    r->damage_rect = zc_rn_rect_empty();
    r->has_damage_rect = false;
    r->in_frame = true;
    memset(&r->telemetry, 0, sizeof(r->telemetry));
    return ZC_RN_OK;
}

static inline int zc_rn_set_damage_rect(ZcRnRenderer *r, ZcRnRect rect) {
    if (r == NULL) {
        return ZC_RN_ERR_INVALID_ARG;
    }
    r->damage_rect = rect;
    r->has_damage_rect = true;
    return ZC_RN_OK;
}

static inline void zc_rn_clear_damage_rect(ZcRnRenderer *r) {
    if (r == NULL) {
        return;
    }
    r->damage_rect = zc_rn_rect_empty();
    r->has_damage_rect = false;
}

static inline int zc_rn_push_scissor(ZcRnRenderer *r, ZcRnRect rect) {
    if (r == NULL || r->scissor_stack == NULL) {
        return ZC_RN_ERR_INVALID_ARG;
    }
    if (r->scissor_depth >= r->scissor_cap) {
        return ZC_RN_ERR_STACK_FULL;
    }

    ZcRnRect effective = rect;
    if (r->scissor_depth > 0u) {
        ZcRnRect top = r->scissor_stack[r->scissor_depth - 1u];
        ZcRnRect inter;
        if (!zc_rn_rect_intersect(top, rect, &inter)) {
            effective = zc_rn_rect_empty();
        } else {
            effective = inter;
        }
    }

    r->scissor_stack[r->scissor_depth++] = effective;
    return ZC_RN_OK;
}

static inline int zc_rn_pop_scissor(ZcRnRenderer *r) {
    if (r == NULL) {
        return ZC_RN_ERR_INVALID_ARG;
    }
    if (r->scissor_depth == 0u) {
        return ZC_RN_ERR_STACK_EMPTY;
    }
    r->scissor_depth--;
    return ZC_RN_OK;
}

static inline bool zc_rn_current_scissor(const ZcRnRenderer *r, ZcRnRect *out) {
    if (r == NULL || r->scissor_depth == 0u) {
        if (out != NULL) {
            *out = zc_rn_rect_empty();
        }
        return false;
    }
    if (out != NULL) {
        *out = r->scissor_stack[r->scissor_depth - 1u];
    }
    return true;
}

static inline int zc_rn_push_quad_desc(ZcRnRenderer *r, const ZcRnQuadDesc *desc) {
    if (r == NULL || desc == NULL) {
        return ZC_RN_ERR_INVALID_ARG;
    }
    if (desc->w == 0u || desc->h == 0u) {
        return ZC_RN_ERR_INVALID_ARG;
    }

    ZcRnRect qrect = {desc->x, desc->y, desc->w, desc->h};
    ZcRnRect batch_scissor = zc_rn_rect_empty();

    /* Scissor culling & batch key capture. */
    if (r->scissor_depth > 0u) {
        batch_scissor = r->scissor_stack[r->scissor_depth - 1u];
        if (!zc_rn_rect_intersect(qrect, batch_scissor, NULL)) {
            r->telemetry.submitted_quads++;
            r->telemetry.culled_quads++;
            return ZC_RN_OK;
        }
    } else if (!zc_rn_rect_is_empty(r->viewport_rect)) {
        if (!zc_rn_rect_intersect(qrect, r->viewport_rect, NULL)) {
            r->telemetry.submitted_quads++;
            r->telemetry.culled_quads++;
            return ZC_RN_OK;
        }
    }

    /* Leif-style damage-rect culling. */
    if (r->has_damage_rect) {
        if (!zc_rn_rect_intersect(qrect, r->damage_rect, NULL)) {
            r->telemetry.submitted_quads++;
            r->telemetry.culled_quads++;
            return ZC_RN_OK;
        }
    }

    /* Capacity checks before mutating any state. */
    if (r->instance_count >= r->instance_cap) {
        return ZC_RN_ERR_QUEUE_FULL;
    }

    bool can_merge = false;
    if (r->batch_count > 0u) {
        const ZcRnBatch *last = &r->batches[r->batch_count - 1u];
        if (last->texture_id == desc->texture_id &&
            last->pipeline_id == desc->pipeline_id &&
            zc_rn_rect_equal(last->scissor_rect, batch_scissor)) {
            can_merge = true;
        }
    }

    if (!can_merge && r->batch_count >= r->batch_cap) {
        return ZC_RN_ERR_BATCH_FULL;
    }

    uint32_t inst_idx = r->instance_count;
    ZcRnInstance inst;
    memset(&inst, 0, sizeof(inst));
    inst.x = desc->x;
    inst.y = desc->y;
    inst.w = desc->w;
    inst.h = desc->h;
    inst.color_rgba8 = desc->color_rgba8;
    inst.uv_u0 = desc->uv_u0;
    inst.uv_v0 = desc->uv_v0;
    inst.uv_u1 = desc->uv_u1;
    inst.uv_v1 = desc->uv_v1;
    inst.corner_radius_q4 = desc->corner_radius_q4;
    inst.flags = desc->flags;

    r->instances[inst_idx] = inst;
    r->instance_count++;

    if (can_merge) {
        r->batches[r->batch_count - 1u].instance_count++;
        r->telemetry.batches_merged++;
    } else {
        ZcRnBatch *b = &r->batches[r->batch_count++];
        b->texture_id = desc->texture_id;
        b->pipeline_id = desc->pipeline_id;
        b->scissor_rect = batch_scissor;
        b->first_instance = inst_idx;
        b->instance_count = 1u;
        r->telemetry.batches_emitted++;
    }

    r->telemetry.submitted_quads++;
    r->telemetry.emitted_instances++;
    return ZC_RN_OK;
}

static inline int zc_rn_push_quad(
    ZcRnRenderer *r,
    int32_t x,
    int32_t y,
    uint32_t w,
    uint32_t h,
    uint32_t color_rgba8,
    uint32_t pipeline_id,
    uint16_t corner_radius_q4,
    uint16_t flags
) {
    ZcRnQuadDesc desc;
    memset(&desc, 0, sizeof(desc));
    desc.x = x;
    desc.y = y;
    desc.w = w;
    desc.h = h;
    desc.color_rgba8 = color_rgba8;
    desc.texture_id = 0u;
    desc.pipeline_id = pipeline_id;
    desc.uv_u0 = ZC_RN_UV_MIN;
    desc.uv_v0 = ZC_RN_UV_MIN;
    desc.uv_u1 = ZC_RN_UV_MAX;
    desc.uv_v1 = ZC_RN_UV_MAX;
    desc.corner_radius_q4 = corner_radius_q4;
    desc.flags = (uint16_t)(flags | ZC_RN_FLAG_SOLID);
    return zc_rn_push_quad_desc(r, &desc);
}

static inline int zc_rn_push_textured(
    ZcRnRenderer *r,
    int32_t x,
    int32_t y,
    uint32_t w,
    uint32_t h,
    uint32_t color_rgba8,
    uint32_t texture_id,
    uint32_t pipeline_id,
    uint16_t uv_u0,
    uint16_t uv_v0,
    uint16_t uv_u1,
    uint16_t uv_v1,
    uint16_t corner_radius_q4,
    uint16_t flags
) {
    ZcRnQuadDesc desc;
    memset(&desc, 0, sizeof(desc));
    desc.x = x;
    desc.y = y;
    desc.w = w;
    desc.h = h;
    desc.color_rgba8 = color_rgba8;
    desc.texture_id = texture_id;
    desc.pipeline_id = pipeline_id;
    desc.uv_u0 = uv_u0;
    desc.uv_v0 = uv_v0;
    desc.uv_u1 = uv_u1;
    desc.uv_v1 = uv_v1;
    desc.corner_radius_q4 = corner_radius_q4;
    desc.flags = (uint16_t)(flags | ZC_RN_FLAG_TEXTURED);
    return zc_rn_push_quad_desc(r, &desc);
}

static inline int zc_rn_flush(ZcRnRenderer *r) {
    if (r == NULL) {
        return ZC_RN_ERR_INVALID_ARG;
    }
    r->in_frame = false;
    return ZC_RN_OK;
}

/* =========================================================================
 * Dynamic 2D Shelf Texture Atlas Packer
 * ========================================================================= */

typedef struct ZcRnAtlasShelf {
    uint32_t y;
    uint32_t height;
    uint32_t cursor_x;
} ZcRnAtlasShelf;

typedef struct ZcRnAtlasRegion {
    uint32_t x;
    uint32_t y;
    uint32_t w;
    uint32_t h;
    uint16_t uv_u0;
    uint16_t uv_v0;
    uint16_t uv_u1;
    uint16_t uv_v1;
} ZcRnAtlasRegion;

typedef struct ZcRnAtlas {
    uint32_t width;
    uint32_t height;
    uint32_t padding;
    uint32_t next_y;
    ZcRnAtlasShelf *shelves;
    uint32_t shelf_cap;
    uint32_t shelf_count;
    uint32_t region_count;
    uint64_t used_pixels;
} ZcRnAtlas;

static inline uint16_t zc_rn_norm_uv(uint32_t coord, uint32_t dim) {
    if (dim == 0u || coord == 0u) {
        return 0u;
    }
    if (coord >= dim) {
        return (uint16_t)ZC_RN_UV_MAX;
    }
    uint64_t num = (uint64_t)coord * (uint64_t)ZC_RN_UV_MAX;
    return (uint16_t)(num / (uint64_t)dim);
}

static inline int zc_rn_atlas_init(
    ZcRnAtlas *atlas,
    uint32_t width,
    uint32_t height,
    uint32_t padding,
    ZcRnAtlasShelf *shelves,
    uint32_t shelf_cap
) {
    if (atlas == NULL || shelves == NULL || shelf_cap == 0u ||
        width == 0u || height == 0u) {
        return ZC_RN_ERR_INVALID_ARG;
    }
    /* Ensure padding alone cannot overflow uint32_t when doubled. */
    if ((uint64_t)padding * 2u > (uint64_t)width ||
        (uint64_t)padding * 2u > (uint64_t)height) {
        return ZC_RN_ERR_INVALID_ARG;
    }

    memset(atlas, 0, sizeof(*atlas));
    atlas->width = width;
    atlas->height = height;
    atlas->padding = padding;
    atlas->next_y = padding;
    atlas->shelves = shelves;
    atlas->shelf_cap = shelf_cap;
    return ZC_RN_OK;
}

static inline void zc_rn_atlas_reset(ZcRnAtlas *atlas) {
    if (atlas == NULL) {
        return;
    }
    atlas->next_y = atlas->padding;
    atlas->shelf_count = 0u;
    atlas->region_count = 0u;
    atlas->used_pixels = 0u;
}

static inline int zc_rn_atlas_pack(
    ZcRnAtlas *atlas,
    uint32_t w,
    uint32_t h,
    ZcRnAtlasRegion *out
) {
    if (atlas == NULL || out == NULL || w == 0u || h == 0u) {
        return ZC_RN_ERR_INVALID_ARG;
    }

    /* Check uint32_t overflow on w + padding / h + padding. */
    uint64_t w_pad = (uint64_t)w + (uint64_t)atlas->padding;
    uint64_t h_pad = (uint64_t)h + (uint64_t)atlas->padding;
    if (w_pad > (uint64_t)UINT32_MAX || h_pad > (uint64_t)UINT32_MAX) {
        return ZC_RN_ERR_OVERFLOW;
    }

    /* Must fit inside atlas with leading and trailing padding margins. */
    uint64_t min_w = (uint64_t)atlas->padding + w_pad;
    uint64_t min_h = (uint64_t)atlas->padding + h_pad;
    if (min_w > (uint64_t)atlas->width || min_h > (uint64_t)atlas->height) {
        return ZC_RN_ERR_ATLAS_FULL;
    }

    /* Best-height fit among existing shelves. */
    uint32_t best_idx = UINT32_MAX;
    uint32_t best_h = UINT32_MAX;
    for (uint32_t i = 0u; i < atlas->shelf_count; ++i) {
        const ZcRnAtlasShelf *s = &atlas->shelves[i];
        if (h <= s->height && s->height < best_h) {
            uint64_t needed_x = (uint64_t)s->cursor_x + w_pad;
            if (needed_x <= (uint64_t)atlas->width) {
                best_idx = i;
                best_h = s->height;
            }
        }
    }

    uint32_t rx = 0u;
    uint32_t ry = 0u;

    if (best_idx != UINT32_MAX) {
        ZcRnAtlasShelf *s = &atlas->shelves[best_idx];
        rx = s->cursor_x;
        ry = s->y;
        s->cursor_x = (uint32_t)((uint64_t)s->cursor_x + w_pad);
    } else {
        if (atlas->shelf_count >= atlas->shelf_cap) {
            return ZC_RN_ERR_ATLAS_FULL;
        }
        uint64_t next_y_end = (uint64_t)atlas->next_y + h_pad;
        if (next_y_end > (uint64_t)atlas->height) {
            return ZC_RN_ERR_ATLAS_FULL;
        }

        ZcRnAtlasShelf *s = &atlas->shelves[atlas->shelf_count++];
        s->y = atlas->next_y;
        s->height = h;
        s->cursor_x = (uint32_t)min_w;
        atlas->next_y = (uint32_t)next_y_end;

        rx = atlas->padding;
        ry = s->y;
    }

    out->x = rx;
    out->y = ry;
    out->w = w;
    out->h = h;
    out->uv_u0 = zc_rn_norm_uv(rx, atlas->width);
    out->uv_v0 = zc_rn_norm_uv(ry, atlas->height);
    out->uv_u1 = zc_rn_norm_uv(rx + w, atlas->width);
    out->uv_v1 = zc_rn_norm_uv(ry + h, atlas->height);

    atlas->region_count++;
    atlas->used_pixels += (uint64_t)w * (uint64_t)h;
    return ZC_RN_OK;
}

#ifdef __cplusplus
}
#endif

#endif /* ZC_RUNARA_2D_H */
