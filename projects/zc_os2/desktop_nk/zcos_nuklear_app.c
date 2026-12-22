/* Real upstream Immediate-Mode-UI/Nuklear desktop wrapper lifted to .zc via c_lift_flat.
 * Compiles with ZERO libc, ZERO malloc, ZERO libm. Uses nk_init_fixed over static arena. */
#define NK_IMPLEMENTATION
#define NK_INCLUDE_FIXED_TYPES
#define NK_ZERO_COMMAND_MEMORY
#define NK_BUTTON_TRIGGER_ON_RELEASE
#define NK_ASSERT(x) ((void)(x))

static float zcos_nk_sinf(float x) {
    float pi = 3.14159265f;
    float twopi = 6.28318530f;
    while (x > pi) x -= twopi;
    while (x < -pi) x += twopi;
    float x2 = x * x;
    return x * (1.0f - x2 / 6.0f + (x2 * x2) / 120.0f);
}

static float zcos_nk_cosf(float x) {
    return zcos_nk_sinf(x + 1.57079632f);
}

#define NK_SIN(x) zcos_nk_sinf(x)
#define NK_COS(x) zcos_nk_cosf(x)

#include "nuklear.h"
#include "zcos2_abi.h"

static struct nk_context g_ctx;
static struct nk_user_font g_font;
static unsigned char g_nk_pool[131072];
static ZcosNkIo g_nk_io;
static int g_nk_initialized = 0;

static void zc_str_copy_n(char *dst, const char *src, int max_len) {
    int i = 0;
    while (i + 1 < max_len && src[i] != '\0') {
        dst[i] = src[i];
        ++i;
    }
    dst[i] = '\0';
}

static void zc_u32_to_dec(uint32_t v, char *out, int max_len) {
    char tmp[16];
    int n = 0;
    int i = 0;
    if (max_len <= 1) return;
    if (v == 0u) {
        out[0] = '0';
        out[1] = '\0';
        return;
    }
    while (v > 0u && n < 15) {
        tmp[n] = (char)('0' + (v % 10u));
        v = v / 10u;
        ++n;
    }
    while (n > 0 && i + 1 < max_len) {
        --n;
        out[i] = tmp[n];
        ++i;
    }
    out[i] = '\0';
}

static int zc_str_append(char *dst, int pos, int max_len, const char *src) {
    int i = 0;
    while (pos + 1 < max_len && src[i] != '\0') {
        dst[pos] = src[i];
        ++pos;
        ++i;
    }
    dst[pos] = '\0';
    return pos;
}

static uint32_t zc_pack_color(struct nk_color c) {
    return ((uint32_t)c.r << 16u) | ((uint32_t)c.g << 8u) | (uint32_t)c.b;
}

static float zcos_nk_text_width(nk_handle handle, float height, const char *text, int len) {
    (void)handle;
    (void)height;
    (void)text;
    if (len < 0) return 0.0f;
    return (float)(len * 8);
}

static void zcos_nk_apply_theme(struct nk_context *ctx) {
    struct nk_color bg       = nk_rgb(20, 24, 34);
    struct nk_color win      = nk_rgb(28, 34, 48);
    struct nk_color header   = nk_rgb(38, 48, 68);
    struct nk_color border   = nk_rgb(70, 92, 130);
    struct nk_color txt      = nk_rgb(232, 238, 248);
    struct nk_color btn      = nk_rgb(48, 96, 178);
    struct nk_color btn_hov  = nk_rgb(66, 120, 212);
    struct nk_color btn_act  = nk_rgb(36, 76, 148);
    struct nk_color bar_bg   = nk_rgb(42, 50, 66);
    struct nk_color bar_fg   = nk_rgb(76, 168, 255);

    ctx->style.window.background = win;
    ctx->style.window.fixed_background = nk_style_item_color(win);
    ctx->style.window.border_color = border;
    ctx->style.window.border = 2.0f;
    ctx->style.window.header.normal = nk_style_item_color(header);
    ctx->style.window.header.hover = nk_style_item_color(header);
    ctx->style.window.header.active = nk_style_item_color(btn);
    ctx->style.window.header.label_normal = txt;
    ctx->style.window.header.label_hover = txt;
    ctx->style.window.header.label_active = txt;
    ctx->style.text.color = txt;
    ctx->style.button.normal = nk_style_item_color(btn);
    ctx->style.button.hover = nk_style_item_color(btn_hov);
    ctx->style.button.active = nk_style_item_color(btn_act);
    ctx->style.button.text_normal = txt;
    ctx->style.button.text_hover = txt;
    ctx->style.button.text_active = txt;
    ctx->style.button.border_color = border;
    ctx->style.progress.normal = nk_style_item_color(bar_bg);
    ctx->style.progress.hover = nk_style_item_color(bar_bg);
    ctx->style.progress.active = nk_style_item_color(bar_bg);
    ctx->style.progress.cursor_normal = nk_style_item_color(bar_fg);
    ctx->style.progress.cursor_hover = nk_style_item_color(bar_fg);
    ctx->style.progress.cursor_active = nk_style_item_color(bar_fg);
    (void)bg;
}

uint32_t zcos_nk_get_io_addr(void) {
    return (uint32_t)(uintptr_t)&g_nk_io;
}

int32_t zcos_nk_init(void) {
    int i;
    g_font.userdata = nk_handle_id(0);
    g_font.height = 10.0f;
    g_font.width = zcos_nk_text_width;
    for (i = 0; i < (int)sizeof(g_nk_io); ++i) {
        ((unsigned char *)&g_nk_io)[i] = 0u;
    }
    g_nk_io.fb_w = ZCOS2_FB_W;
    g_nk_io.fb_h = ZCOS2_FB_H;
    g_nk_io.total_kib = 2048;
    g_nk_io.nk_line_count = 31773;
    if (!nk_init_fixed(&g_ctx, g_nk_pool, sizeof(g_nk_pool), &g_font)) {
        return 0;
    }
    zcos_nk_apply_theme(&g_ctx);
    g_nk_initialized = 1;
    return 1;
}

static void zcos_nk_push_cmd(const ZcosNkCmd *c) {
    if (g_nk_io.cmd_count < ZCOS2_MAX_CMDS) {
        g_nk_io.cmds[g_nk_io.cmd_count] = *c;
        g_nk_io.cmd_count = g_nk_io.cmd_count + 1;
    }
}

int32_t zcos_nk_frame(void) {
    const struct nk_command *cmd;
    char linebuf[96];
    char numbuf[16];
    int p;
    int i;
    nk_size prog_val;

    if (!g_nk_initialized) {
        if (!zcos_nk_init()) return 0;
    }

    g_nk_io.action_flags = 0u;
    g_nk_io.cmd_count = 0;

    nk_input_begin(&g_ctx);
    nk_input_motion(&g_ctx, g_nk_io.mx, g_nk_io.my);
    nk_input_button(&g_ctx, NK_BUTTON_LEFT, g_nk_io.mx, g_nk_io.my, g_nk_io.mbtn_left);
    nk_input_end(&g_ctx);

    /* 1. Top Taskbar */
    if (nk_begin(&g_ctx, "ZC-OS Taskbar", nk_rect(0.0f, 0.0f, 1024.0f, 38.0f),
                 NK_WINDOW_NO_SCROLLBAR | NK_WINDOW_BORDER)) {
        nk_layout_row_begin(&g_ctx, NK_STATIC, 24.0f, 4);
        nk_layout_row_push(&g_ctx, 360.0f);
        if (g_nk_io.arch_id == 0) {
            nk_label(&g_ctx, "ZC-OS 2.0 | x86-64 Bare-Metal | Nuklear .zc", NK_TEXT_LEFT);
        } else {
            nk_label(&g_ctx, "ZC-OS 2.0 | ARM64 Bare-Metal  | Nuklear .zc", NK_TEXT_LEFT);
        }
        nk_layout_row_push(&g_ctx, 250.0f);
        p = 0;
        p = zc_str_append(linebuf, p, 96, "Tick:");
        zc_u32_to_dec(g_nk_io.tick, numbuf, 16);
        p = zc_str_append(linebuf, p, 96, numbuf);
        p = zc_str_append(linebuf, p, 96, "  Mouse:");
        zc_u32_to_dec((uint32_t)(g_nk_io.mx < 0 ? 0 : g_nk_io.mx), numbuf, 16);
        p = zc_str_append(linebuf, p, 96, numbuf);
        p = zc_str_append(linebuf, p, 96, ",");
        zc_u32_to_dec((uint32_t)(g_nk_io.my < 0 ? 0 : g_nk_io.my), numbuf, 16);
        p = zc_str_append(linebuf, p, 96, numbuf);
        nk_label(&g_ctx, linebuf, NK_TEXT_LEFT);
        nk_layout_row_push(&g_ctx, 180.0f);
        if (nk_button_label(&g_ctx, "Run ls")) {
            g_nk_io.action_flags |= ZCOS_ACT_RUN_LS;
        }
        nk_layout_row_push(&g_ctx, 180.0f);
        if (nk_button_label(&g_ctx, "Run uname")) {
            g_nk_io.action_flags |= ZCOS_ACT_RUN_UNAME;
        }
        nk_layout_row_end(&g_ctx);
    }
    nk_end(&g_ctx);

    /* 2. Interactive Terminal Window (movable & resizable real Nuklear window) */
    if (nk_begin(&g_ctx, "ZC-OS Terminal (Nuklear WM)", nk_rect(18.0f, 56.0f, 620.0f, 460.0f),
                 NK_WINDOW_BORDER | NK_WINDOW_MOVABLE | NK_WINDOW_SCALABLE | NK_WINDOW_TITLE | NK_WINDOW_NO_SCROLLBAR)) {
        nk_layout_row_dynamic(&g_ctx, 18.0f, 1);
        for (i = 0; i < g_nk_io.term_line_count && i < ZCOS2_TERM_LINES; ++i) {
            nk_label(&g_ctx, g_nk_io.term_lines[i], NK_TEXT_LEFT);
        }
        p = 0;
        p = zc_str_append(linebuf, p, 96, "zc> ");
        p = zc_str_append(linebuf, p, 96, g_nk_io.term_input);
        if ((g_nk_io.tick & 16u) == 0u) {
            p = zc_str_append(linebuf, p, 96, "_");
        }
        nk_label(&g_ctx, linebuf, NK_TEXT_LEFT);

        nk_layout_row_dynamic(&g_ctx, 26.0f, 3);
        if (nk_button_label(&g_ctx, "Help / ls")) {
            g_nk_io.action_flags |= ZCOS_ACT_RUN_LS;
        }
        if (nk_button_label(&g_ctx, "Clear")) {
            g_nk_io.action_flags |= ZCOS_ACT_CLEAR_TERM;
        }
        if (nk_button_label(&g_ctx, "Spawn Task")) {
            g_nk_io.action_flags |= ZCOS_ACT_SPAWN_TASK;
        }
    }
    nk_end(&g_ctx);

    /* 3. RamFS Explorer Window */
    if (nk_begin(&g_ctx, "RamFS Explorer", nk_rect(658.0f, 56.0f, 348.0f, 320.0f),
                 NK_WINDOW_BORDER | NK_WINDOW_MOVABLE | NK_WINDOW_TITLE | NK_WINDOW_NO_SCROLLBAR)) {
        nk_layout_row_dynamic(&g_ctx, 22.0f, 2);
        for (i = 0; i < g_nk_io.file_count && i < ZCOS2_MAX_FILES; ++i) {
            if (nk_button_label(&g_ctx, g_nk_io.file_names[i])) {
                g_nk_io.action_flags |= (ZCOS_ACT_FILE_BASE << (uint32_t)i);
            }
        }
        nk_layout_row_dynamic(&g_ctx, 18.0f, 1);
        nk_label(&g_ctx, "--- Preview ---", NK_TEXT_LEFT);
        nk_label_wrap(&g_ctx, g_nk_io.file_preview);
    }
    nk_end(&g_ctx);

    /* 4. Kernel Monitor Window */
    if (nk_begin(&g_ctx, "Kernel Monitor", nk_rect(658.0f, 396.0f, 348.0f, 240.0f),
                 NK_WINDOW_BORDER | NK_WINDOW_MOVABLE | NK_WINDOW_TITLE | NK_WINDOW_NO_SCROLLBAR)) {
        nk_layout_row_dynamic(&g_ctx, 20.0f, 1);
        if (g_nk_io.arch_id == 0) {
            nk_label(&g_ctx, "Arch: x86-64 Long Mode (LFB 1024x768)", NK_TEXT_LEFT);
        } else {
            nk_label(&g_ctx, "Arch: ARM64 AArch64 (ramfb 1024x768)", NK_TEXT_LEFT);
        }
        p = 0;
        p = zc_str_append(linebuf, p, 96, "Tasks: ");
        zc_u32_to_dec((uint32_t)g_nk_io.task_count, numbuf, 16);
        p = zc_str_append(linebuf, p, 96, numbuf);
        p = zc_str_append(linebuf, p, 96, "  |  Files: ");
        zc_u32_to_dec((uint32_t)g_nk_io.file_count, numbuf, 16);
        p = zc_str_append(linebuf, p, 96, numbuf);
        nk_label(&g_ctx, linebuf, NK_TEXT_LEFT);

        p = 0;
        p = zc_str_append(linebuf, p, 96, "Nuklear C->ZC: ");
        zc_u32_to_dec((uint32_t)g_nk_io.nk_line_count, numbuf, 16);
        p = zc_str_append(linebuf, p, 96, numbuf);
        p = zc_str_append(linebuf, p, 96, " lines");
        nk_label(&g_ctx, linebuf, NK_TEXT_LEFT);

        p = 0;
        p = zc_str_append(linebuf, p, 96, "Arena: ");
        zc_u32_to_dec((uint32_t)g_nk_io.used_kib, numbuf, 16);
        p = zc_str_append(linebuf, p, 96, numbuf);
        p = zc_str_append(linebuf, p, 96, " / ");
        zc_u32_to_dec((uint32_t)g_nk_io.total_kib, numbuf, 16);
        p = zc_str_append(linebuf, p, 96, numbuf);
        p = zc_str_append(linebuf, p, 96, " KiB");
        nk_label(&g_ctx, linebuf, NK_TEXT_LEFT);

        prog_val = (nk_size)(g_nk_io.used_kib < 0 ? 0 : g_nk_io.used_kib);
        nk_progress(&g_ctx, &prog_val, (nk_size)g_nk_io.total_kib, NK_FIXED);

        nk_layout_row_dynamic(&g_ctx, 26.0f, 1);
        if (nk_button_label(&g_ctx, "+ Spawn Kernel Task")) {
            g_nk_io.action_flags |= ZCOS_ACT_SPAWN_TASK;
        }
    }
    nk_end(&g_ctx);

    /* 5. Bottom Status Strip */
    if (nk_begin(&g_ctx, "Status", nk_rect(18.0f, 540.0f, 620.0f, 96.0f),
                 NK_WINDOW_BORDER | NK_WINDOW_MOVABLE | NK_WINDOW_TITLE | NK_WINDOW_NO_SCROLLBAR)) {
        nk_layout_row_dynamic(&g_ctx, 20.0f, 1);
        nk_label(&g_ctx, "GUI: Immediate-Mode-UI/Nuklear parsed & lifted to .zc by c_lift_flat", NK_TEXT_LEFT);
        nk_label(&g_ctx, "Commands: help  uname  ls  cat <file>  touch <file>  ps  mem  nuklear  clear", NK_TEXT_LEFT);
    }
    nk_end(&g_ctx);

    /* Serialize real Nuklear draw commands into flat buffer for ZC framebuffer rasterizer */
    nk_foreach(cmd, &g_ctx) {
        ZcosNkCmd out;
        out.type = ZCOS_CMD_NONE;
        out.x = 0; out.y = 0; out.w = 0; out.h = 0;
        out.color = 0u; out.extra = 0u; out.text_len = 0u;
        out.text[0] = '\0';

        switch (cmd->type) {
            case NK_COMMAND_SCISSOR: {
                const struct nk_command_scissor *s = (const struct nk_command_scissor *)cmd;
                out.type = ZCOS_CMD_SCISSOR;
                out.x = s->x; out.y = s->y; out.w = s->w; out.h = s->h;
                zcos_nk_push_cmd(&out);
                break;
            }
            case NK_COMMAND_RECT_FILLED: {
                const struct nk_command_rect_filled *r = (const struct nk_command_rect_filled *)cmd;
                out.type = ZCOS_CMD_RECT_FILLED;
                out.x = r->x; out.y = r->y; out.w = r->w; out.h = r->h;
                out.color = zc_pack_color(r->color);
                out.extra = (uint32_t)r->rounding;
                zcos_nk_push_cmd(&out);
                break;
            }
            case NK_COMMAND_RECT: {
                const struct nk_command_rect *r = (const struct nk_command_rect *)cmd;
                out.type = ZCOS_CMD_RECT;
                out.x = r->x; out.y = r->y; out.w = r->w; out.h = r->h;
                out.color = zc_pack_color(r->color);
                out.extra = (uint32_t)r->line_thickness;
                zcos_nk_push_cmd(&out);
                break;
            }
            case NK_COMMAND_LINE: {
                const struct nk_command_line *l = (const struct nk_command_line *)cmd;
                out.type = ZCOS_CMD_LINE;
                out.x = l->begin.x; out.y = l->begin.y;
                out.w = l->end.x; out.h = l->end.y;
                out.color = zc_pack_color(l->color);
                out.extra = (uint32_t)l->line_thickness;
                zcos_nk_push_cmd(&out);
                break;
            }
            case NK_COMMAND_TEXT: {
                const struct nk_command_text *t = (const struct nk_command_text *)cmd;
                int tl = t->length;
                if (tl > ZCOS2_CMD_TEXT_LEN - 1) tl = ZCOS2_CMD_TEXT_LEN - 1;
                if (tl < 0) tl = 0;
                out.type = ZCOS_CMD_TEXT;
                out.x = t->x; out.y = t->y; out.w = t->w; out.h = t->h;
                out.color = zc_pack_color(t->foreground);
                out.extra = zc_pack_color(t->background);
                out.text_len = (uint32_t)tl;
                for (i = 0; i < tl; ++i) {
                    out.text[i] = t->string[i];
                }
                out.text[tl] = '\0';
                zcos_nk_push_cmd(&out);
                break;
            }
            case NK_COMMAND_CIRCLE_FILLED: {
                const struct nk_command_circle_filled *c = (const struct nk_command_circle_filled *)cmd;
                out.type = ZCOS_CMD_CIRCLE_FILLED;
                out.x = c->x; out.y = c->y; out.w = c->w; out.h = c->h;
                out.color = zc_pack_color(c->color);
                zcos_nk_push_cmd(&out);
                break;
            }
            case NK_COMMAND_TRIANGLE_FILLED: {
                const struct nk_command_triangle_filled *tr = (const struct nk_command_triangle_filled *)cmd;
                out.type = ZCOS_CMD_TRIANGLE_FILLED;
                out.x = tr->a.x; out.y = tr->a.y;
                out.w = tr->b.x; out.h = tr->b.y;
                out.color = zc_pack_color(tr->color);
                out.extra = ((uint32_t)(uint16_t)tr->c.x) | (((uint32_t)(uint16_t)tr->c.y) << 16u);
                zcos_nk_push_cmd(&out);
                break;
            }
            default:
                break;
        }
    }

    nk_clear(&g_ctx);
    return g_nk_io.cmd_count;
}
