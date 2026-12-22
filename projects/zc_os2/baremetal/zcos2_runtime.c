/* zcos2_runtime.c — Shared freestanding OS kernel runtime for ZC-OS 2.0 (x86-64 & ARM64).
 * Connects:
 *   - Lifted upstream 31,773-line Immediate-Mode-UI/Nuklear (.zc -> C11)
 *   - Canonical --strict-syntax ZC OS core (zcos_core.zc -> C11)
 *   - Double-buffered 1024x768 XRGB8888 software framebuffer rasterizer + 8x8 font + cursor
 *   - Real interactive RamFS, Task Scheduler, and Shell
 */
#include <stddef.h>
#include <stdint.h>

#include "font8x8.h"
#include "zcos2_abi.h"
#include "zcvid_silicon_dialect_gen.h"

/* Exported by zcos_core_wrap.c (compiled from os_zc/zcos_core.zc) */
extern uint32_t zcos2_bg_px(int32_t x, int32_t y);
extern int32_t  zcos2_clamp(int32_t v, int32_t lo, int32_t hi);
extern int64_t  zcos2_calc(int64_t a, int64_t b, int32_t op_char);
extern int32_t  zcos2_next_tasks(int32_t cur, int32_t max_t);
extern int32_t  zcos2_mem_kib(int32_t tasks, int32_t files);
extern uint32_t zcos2_crc32_byte(uint32_t acc, uint8_t b);
extern uint32_t zcos2_mix_assoc(uint32_t a, uint32_t b);

/* Exported by zcos_nk_wrap.c (compiled from lifted upstream nuklear.h -> .zc) */
extern int32_t   zcos2_nk_boot(void);
extern int32_t   zcos2_nk_step(void);
extern ZcosNkIo *zcos2_nk_io_ptr(void);

/* Architecture HAL hooks */
extern void zcos_hal_log(const char *s);
extern void zcos_hal_blit_fb(const uint32_t *backbuf, int32_t w, int32_t h);
extern void zcos_hal_halt(void);

/* Backing 4 MiB BSS arena for ZC flat MMU runtime (zero malloc, zero mmap!) */
_Alignas(16) uint8_t zc_bm_arena_mem[4u * 1024u * 1024u];
uint8_t *zc_mmu_arena_base_ptr = zc_bm_arena_mem;
uint32_t g_zc_mmu_heap_base = 0u;

/* 3 MiB backbuffer for flicker-free 1024x768 rendering */
_Alignas(16) static uint32_t g_backbuf[ZCOS2_FB_W * ZCOS2_FB_H];

void zcos_bm_halt(void) {
    zcos_hal_halt();
}

/* Minimal freestanding memory/string functions (shared across x86-64 & ARM64) */
void *memcpy(void *dst, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    for (size_t i = 0u; i < n; ++i) d[i] = s[i];
    return dst;
}

void *memset(void *dst, int c, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    for (size_t i = 0u; i < n; ++i) d[i] = (uint8_t)c;
    return dst;
}

void *memmove(void *dst, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    if (d < s) {
        for (size_t i = 0u; i < n; ++i) d[i] = s[i];
    } else if (d > s) {
        for (size_t i = n; i > 0u; --i) d[i - 1u] = s[i - 1u];
    }
    return dst;
}

static int s_len(const char *s) {
    int n = 0;
    while (s[n] != '\0') ++n;
    return n;
}

static void s_copy(char *dst, const char *src, int cap) {
    int i = 0;
    while (i + 1 < cap && src[i] != '\0') { dst[i] = src[i]; ++i; }
    dst[i] = '\0';
}

static int s_eq(const char *a, const char *b) {
    int i = 0;
    while (a[i] != '\0' && b[i] != '\0') {
        if (a[i] != b[i]) return 0;
        ++i;
    }
    return a[i] == b[i];
}

static int s_starts(const char *s, const char *pref) {
    int i = 0;
    while (pref[i] != '\0') {
        if (s[i] != pref[i]) return 0;
        ++i;
    }
    return 1;
}

static int s_append(char *dst, int pos, int cap, const char *src) {
    int i = 0;
    while (pos + 1 < cap && src[i] != '\0') { dst[pos++] = src[i++]; }
    dst[pos] = '\0';
    return pos;
}

static int s_append_u32(char *dst, int pos, int cap, uint32_t v) {
    char tmp[16];
    int n = 0;
    if (v == 0u) return s_append(dst, pos, cap, "0");
    while (v > 0u && n < 15) { tmp[n++] = (char)('0' + (v % 10u)); v /= 10u; }
    while (n > 0 && pos + 1 < cap) dst[pos++] = tmp[--n];
    dst[pos] = '\0';
    return pos;
}

/* --------------------------------------------------------------------------
 * Real RamFS & Task Scheduler State
 * -------------------------------------------------------------------------- */
typedef struct RamFile {
    char name[ZCOS2_FILE_NAME_LEN];
    char body[ZCOS2_FILE_PREVIEW_LEN];
} RamFile;

static RamFile g_files[ZCOS2_MAX_FILES];
static int32_t g_file_count = 0;
static int32_t g_selected_file = 0;

#define ZCOS2_MAX_TASKS 16
static char    g_task_names[ZCOS2_MAX_TASKS][24];
static int32_t g_task_count = 0;
static int32_t g_arch_id = 0;

static void term_push(ZcosNkIo *io, const char *line) {
    if (io->term_line_count < ZCOS2_TERM_LINES) {
        s_copy(io->term_lines[io->term_line_count], line, ZCOS2_TERM_COLS);
        io->term_line_count += 1;
    } else {
        for (int i = 1; i < ZCOS2_TERM_LINES; ++i) {
            s_copy(io->term_lines[i - 1], io->term_lines[i], ZCOS2_TERM_COLS);
        }
        s_copy(io->term_lines[ZCOS2_TERM_LINES - 1], line, ZCOS2_TERM_COLS);
    }
}

static void sync_files_to_io(ZcosNkIo *io) {
    io->file_count = g_file_count;
    io->selected_file = g_selected_file;
    for (int i = 0; i < g_file_count && i < ZCOS2_MAX_FILES; ++i) {
        s_copy(io->file_names[i], g_files[i].name, ZCOS2_FILE_NAME_LEN);
    }
    if (g_selected_file >= 0 && g_selected_file < g_file_count) {
        s_copy(io->file_preview, g_files[g_selected_file].body, ZCOS2_FILE_PREVIEW_LEN);
    }
}

static void fs_add(const char *name, const char *body) {
    if (g_file_count >= ZCOS2_MAX_FILES) return;
    s_copy(g_files[g_file_count].name, name, ZCOS2_FILE_NAME_LEN);
    s_copy(g_files[g_file_count].body, body, ZCOS2_FILE_PREVIEW_LEN);
    g_file_count += 1;
}

static void spawn_task(ZcosNkIo *io, const char *name) {
    int32_t nt = zcos2_next_tasks(g_task_count, ZCOS2_MAX_TASKS);
    if (nt > g_task_count) {
        s_copy(g_task_names[g_task_count], name, 24);
        g_task_count = nt;
        io->task_count = g_task_count;
        io->used_kib = zcos2_mem_kib(g_task_count, g_file_count);
    }
}

static void exec_shell_cmd(ZcosNkIo *io, const char *cmd) {
    char echo[ZCOS2_TERM_COLS];
    char buf[ZCOS2_TERM_COLS];
    int p = 0;
    p = s_append(echo, p, ZCOS2_TERM_COLS, "zc> ");
    s_append(echo, p, ZCOS2_TERM_COLS, cmd);
    term_push(io, echo);

    if (cmd[0] == '\0') return;
    if (s_eq(cmd, "help")) {
        term_push(io, "Commands: help uname ls cat <f> touch <f> ps mem nuklear silicon clear calc");
    } else if (s_eq(cmd, "silicon")) {
        ZcSiliconOpDesc d;
        const char *tag = "ZC-OS-2.0";
        uint32_t crc = 0xFFFFFFFFu;
        for (int i = 0; tag[i] != '\0'; ++i) crc = zcos2_crc32_byte(crc, (uint8_t)tag[i]);
        crc = ~crc;
        d.magic = ZC_SILICON_MAGIC;
        d.version = ZC_SILICON_VERSION;
        d.op_id = 3001u;
        d.arch_id = g_arch_id == 0 ? ZC_ARCH_X86_64 : ZC_ARCH_AARCH64;
        d.effect_mask = ZC_EFF_PURE;
        d.law_mask = ZC_SLAW_PURE | ZC_SLAW_ASSOC | ZC_SLAW_COMM;
        d.reads_bytes = 1u;
        d.writes_bytes = 0u;
        d.aara_pages = 0u;
        d.priv_required = 0u;
        d.flags = 0u;
        d.seal = zc_silicon_op_seal(&d);
        int vr = zc_silicon_op_validate(&d, ZC_EFF_PURE, 4u);
        int dr = zc_silicon_frame_disjoint(0u, 64u, 64u, 64u);
        uint32_t mx = zcos2_mix_assoc(0x1234u, 0x00FFu);
        p = 0;
        p = s_append(buf, p, ZCOS2_TERM_COLS, "Lean4 seal OK=");
        p = s_append_u32(buf, p, ZCOS2_TERM_COLS, (uint32_t)(vr == 0 && dr == 1 && mx == 0x12CBu));
        p = s_append(buf, p, ZCOS2_TERM_COLS, " seal=");
        p = s_append_u32(buf, p, ZCOS2_TERM_COLS, d.seal);
        p = s_append(buf, p, ZCOS2_TERM_COLS, " crc=");
        s_append_u32(buf, p, ZCOS2_TERM_COLS, crc);
        term_push(io, buf);
    } else if (s_eq(cmd, "uname")) {
        if (g_arch_id == 0) term_push(io, "ZC-OS 2.0 x86_64 LongMode (LFB 1024x768, PS/2, Nuklear .zc)");
        else                term_push(io, "ZC-OS 2.0 aarch64 BareMetal (ramfb 1024x768, Virtio, Nuklear .zc)");
    } else if (s_eq(cmd, "nuklear")) {
        term_push(io, "Upstream Immediate-Mode-UI/Nuklear: 31,773 C lines -> 22,841 .zc lines");
        term_push(io, "Compiled by bin/zc inside ZC 4MiB static flat arena (0 malloc, 0 libc)");
    } else if (s_eq(cmd, "ls")) {
        p = 0; buf[0] = '\0';
        for (int i = 0; i < g_file_count; ++i) {
            if (i > 0) p = s_append(buf, p, ZCOS2_TERM_COLS, "  ");
            p = s_append(buf, p, ZCOS2_TERM_COLS, g_files[i].name);
        }
        term_push(io, buf);
    } else if (s_starts(cmd, "cat ")) {
        const char *name = cmd + 4;
        int found = 0;
        for (int i = 0; i < g_file_count; ++i) {
            if (s_eq(g_files[i].name, name)) {
                g_selected_file = i;
                sync_files_to_io(io);
                term_push(io, g_files[i].body);
                found = 1;
                break;
            }
        }
        if (!found) term_push(io, "cat: file not found");
    } else if (s_starts(cmd, "touch ")) {
        const char *name = cmd + 6;
        if (g_file_count < ZCOS2_MAX_FILES && name[0] != '\0') {
            fs_add(name, "Created live inside ZC-OS 2.0 RamFS.");
            g_selected_file = g_file_count - 1;
            sync_files_to_io(io);
            io->used_kib = zcos2_mem_kib(g_task_count, g_file_count);
            p = 0; p = s_append(buf, p, ZCOS2_TERM_COLS, "created: ");
            s_append(buf, p, ZCOS2_TERM_COLS, name);
            term_push(io, buf);
        } else {
            term_push(io, "touch: table full or empty name");
        }
    } else if (s_eq(cmd, "ps")) {
        p = 0; buf[0] = '\0';
        for (int i = 0; i < g_task_count; ++i) {
            if (i > 0) p = s_append(buf, p, ZCOS2_TERM_COLS, ", ");
            p = s_append(buf, p, ZCOS2_TERM_COLS, g_task_names[i]);
        }
        term_push(io, buf);
    } else if (s_eq(cmd, "mem")) {
        p = 0; p = s_append(buf, p, ZCOS2_TERM_COLS, "Arena used: ");
        p = s_append_u32(buf, p, ZCOS2_TERM_COLS, (uint32_t)io->used_kib);
        p = s_append(buf, p, ZCOS2_TERM_COLS, " / ");
        p = s_append_u32(buf, p, ZCOS2_TERM_COLS, (uint32_t)io->total_kib);
        s_append(buf, p, ZCOS2_TERM_COLS, " KiB (0 heap malloc)");
        term_push(io, buf);
    } else if (s_eq(cmd, "calc")) {
        int64_t r = zcos2_calc(21, 2, '*');
        p = 0; p = s_append(buf, p, ZCOS2_TERM_COLS, "zcos_core.zc calc(21 * 2) = ");
        s_append_u32(buf, p, ZCOS2_TERM_COLS, (uint32_t)r);
        term_push(io, buf);
    } else if (s_eq(cmd, "clear")) {
        io->term_line_count = 0;
    } else {
        term_push(io, "unknown cmd (type 'help')");
    }
    zcos_hal_log("[CMD] ");
    zcos_hal_log(cmd);
    zcos_hal_log("\n");
}

/* --------------------------------------------------------------------------
 * Software 1024x768 XRGB8888 Rasterizer for Real Nuklear Draw Commands
 * -------------------------------------------------------------------------- */
static int32_t g_clip_x0 = 0, g_clip_y0 = 0, g_clip_x1 = ZCOS2_FB_W, g_clip_y1 = ZCOS2_FB_H;

static inline void put_px(int32_t x, int32_t y, uint32_t rgb) {
    if (x >= g_clip_x0 && x < g_clip_x1 && y >= g_clip_y0 && y < g_clip_y1) {
        g_backbuf[y * ZCOS2_FB_W + x] = rgb;
    }
}

static void draw_rect_filled(int32_t x, int32_t y, int32_t w, int32_t h, uint32_t rgb) {
    int32_t x0 = zcos2_clamp(x, g_clip_x0, g_clip_x1);
    int32_t y0 = zcos2_clamp(y, g_clip_y0, g_clip_y1);
    int32_t x1 = zcos2_clamp(x + w, g_clip_x0, g_clip_x1);
    int32_t y1 = zcos2_clamp(y + h, g_clip_y0, g_clip_y1);
    for (int32_t yy = y0; yy < y1; ++yy) {
        uint32_t *row = g_backbuf + (yy * ZCOS2_FB_W);
        for (int32_t xx = x0; xx < x1; ++xx) row[xx] = rgb;
    }
}

static void draw_rect_outline(int32_t x, int32_t y, int32_t w, int32_t h, int32_t th, uint32_t rgb) {
    if (th < 1) th = 1;
    draw_rect_filled(x, y, w, th, rgb);
    draw_rect_filled(x, y + h - th, w, th, rgb);
    draw_rect_filled(x, y, th, h, rgb);
    draw_rect_filled(x + w - th, y, th, h, rgb);
}

static void draw_line(int32_t x0, int32_t y0, int32_t x1, int32_t y1, uint32_t rgb) {
    int32_t dx = x1 > x0 ? (x1 - x0) : (x0 - x1);
    int32_t dy = y1 > y0 ? (y1 - y0) : (y0 - y1);
    int32_t sx = x0 < x1 ? 1 : -1;
    int32_t sy = y0 < y1 ? 1 : -1;
    int32_t err = dx - dy;
    for (int step = 0; step < 2048; ++step) {
        put_px(x0, y0, rgb);
        if (x0 == x1 && y0 == y1) break;
        int32_t e2 = err * 2;
        if (e2 > -dy) { err -= dy; x0 += sx; }
        if (e2 < dx)  { err += dx; y0 += sy; }
    }
}

static void draw_circle_filled(int32_t x, int32_t y, int32_t w, int32_t h, uint32_t rgb) {
    int32_t rx = w / 2, ry = h / 2;
    int32_t cx = x + rx, cy = y + ry;
    int32_t r = rx < ry ? rx : ry;
    for (int32_t dy = -r; dy <= r; ++dy) {
        for (int32_t dx = -r; dx <= r; ++dx) {
            if (dx * dx + dy * dy <= r * r) put_px(cx + dx, cy + dy, rgb);
        }
    }
}

static int32_t edge_fn(int32_t ax, int32_t ay, int32_t bx, int32_t by, int32_t px, int32_t py) {
    return (px - ax) * (by - ay) - (py - ay) * (bx - ax);
}

static void draw_triangle_filled(int32_t x1, int32_t y1, int32_t x2, int32_t y2,
                                 int32_t x3, int32_t y3, uint32_t rgb) {
    int32_t minx = x1 < x2 ? x1 : x2; if (x3 < minx) minx = x3;
    int32_t miny = y1 < y2 ? y1 : y2; if (y3 < miny) miny = y3;
    int32_t maxx = x1 > x2 ? x1 : x2; if (x3 > maxx) maxx = x3;
    int32_t maxy = y1 > y2 ? y1 : y2; if (y3 > maxy) maxy = y3;
    minx = zcos2_clamp(minx, g_clip_x0, g_clip_x1 - 1);
    miny = zcos2_clamp(miny, g_clip_y0, g_clip_y1 - 1);
    maxx = zcos2_clamp(maxx, g_clip_x0, g_clip_x1 - 1);
    maxy = zcos2_clamp(maxy, g_clip_y0, g_clip_y1 - 1);
    for (int32_t py = miny; py <= maxy; ++py) {
        for (int32_t px = minx; px <= maxx; ++px) {
            int32_t w0 = edge_fn(x1, y1, x2, y2, px, py);
            int32_t w1 = edge_fn(x2, y2, x3, y3, px, py);
            int32_t w2 = edge_fn(x3, y3, x1, y1, px, py);
            if ((w0 >= 0 && w1 >= 0 && w2 >= 0) || (w0 <= 0 && w1 <= 0 && w2 <= 0)) {
                put_px(px, py, rgb);
            }
        }
    }
}

static void draw_glyph(int32_t x, int32_t y, char ch, uint32_t fg) {
    if ((unsigned char)ch < 32u || (unsigned char)ch > 126u) ch = '?';
    const uint8_t *g = ZCOS2_FONT8X8[(unsigned char)ch - 32u];
    for (int row = 0; row < 8; ++row) {
        uint8_t bits = g[row];
        for (int col = 0; col < 8; ++col) {
            if ((bits & (0x80u >> col)) != 0u) put_px(x + col, y + row, fg);
        }
    }
}

static void draw_text_line(int32_t x, int32_t y, const char *s, uint32_t len, uint32_t fg) {
    for (uint32_t i = 0u; i < len && s[i] != '\0'; ++i) {
        draw_glyph(x + (int32_t)(i * 8u), y, s[i], fg);
    }
}

static void draw_mouse_cursor(int32_t mx, int32_t my) {
    static const uint16_t mask[14] = {
        0x8000, 0xC000, 0xE000, 0xF000, 0xF800, 0xFC00, 0xFE00,
        0xFF00, 0xF800, 0xDC00, 0x8C00, 0x0600, 0x0600, 0x0000
    };
    g_clip_x0 = 0; g_clip_y0 = 0; g_clip_x1 = ZCOS2_FB_W; g_clip_y1 = ZCOS2_FB_H;
    for (int r = 0; r < 14; ++r) {
        for (int c = 0; c < 12; ++c) {
            if ((mask[r] & (0x8000u >> c)) != 0u) {
                put_px(mx + c + 1, my + r + 1, 0x000000u);
                put_px(mx + c, my + r, 0xFFFFFFu);
            }
        }
    }
}

static void render_nk_commands(const ZcosNkIo *io) {
    for (int32_t y = 0; y < ZCOS2_FB_H; ++y) {
        uint32_t *row = g_backbuf + (y * ZCOS2_FB_W);
        for (int32_t x = 0; x < ZCOS2_FB_W; ++x) {
            row[x] = zcos2_bg_px(x, y);
        }
    }
    g_clip_x0 = 0; g_clip_y0 = 0; g_clip_x1 = ZCOS2_FB_W; g_clip_y1 = ZCOS2_FB_H;

    for (int32_t i = 0; i < io->cmd_count && i < ZCOS2_MAX_CMDS; ++i) {
        const ZcosNkCmd *c = &io->cmds[i];
        switch (c->type) {
            case ZCOS_CMD_SCISSOR:
                g_clip_x0 = zcos2_clamp(c->x, 0, ZCOS2_FB_W);
                g_clip_y0 = zcos2_clamp(c->y, 0, ZCOS2_FB_H);
                g_clip_x1 = zcos2_clamp(c->x + c->w, 0, ZCOS2_FB_W);
                g_clip_y1 = zcos2_clamp(c->y + c->h, 0, ZCOS2_FB_H);
                break;
            case ZCOS_CMD_RECT_FILLED:
                draw_rect_filled(c->x, c->y, c->w, c->h, c->color);
                break;
            case ZCOS_CMD_RECT:
                draw_rect_outline(c->x, c->y, c->w, c->h, (int32_t)c->extra, c->color);
                break;
            case ZCOS_CMD_LINE:
                draw_line(c->x, c->y, c->w, c->h, c->color);
                break;
            case ZCOS_CMD_TEXT:
                draw_text_line(c->x, c->y + 1, c->text, c->text_len, c->color);
                break;
            case ZCOS_CMD_CIRCLE_FILLED:
                draw_circle_filled(c->x, c->y, c->w, c->h, c->color);
                break;
            case ZCOS_CMD_TRIANGLE_FILLED: {
                int32_t x3 = (int32_t)(int16_t)(c->extra & 0xFFFFu);
                int32_t y3 = (int32_t)(int16_t)((c->extra >> 16u) & 0xFFFFu);
                draw_triangle_filled(c->x, c->y, c->w, c->h, x3, y3, c->color);
                break;
            }
            default:
                break;
        }
    }
    draw_mouse_cursor(io->mx, io->my);
}

/* --------------------------------------------------------------------------
 * Public Kernel Entrypoints Called by arch_x86_64 & arch_arm64 HALs
 * -------------------------------------------------------------------------- */
static ZcosNkIo *g_io = NULL;
static uint32_t g_frame_counter = 0u;

void zcos2_init(int32_t arch_id) {
    g_arch_id = arch_id;
    zcos2_nk_boot();
    g_io = zcos2_nk_io_ptr();
    g_io->arch_id = arch_id;
    g_io->mx = 512;
    g_io->my = 384;

    g_file_count = 0;
    fs_add("os-release", "ZC-OS 2.0 Sovereign Bare-Metal (1024x768 + Nuklear .zc)");
    fs_add("README.zc", "Real upstream Nuklear (31,773 C lines) lifted by c_lift_flat to .zc.");
    fs_add("nuklear.info", "22,841 .zc lines compiled by bin/zc inside a 4 MiB static arena.");
    fs_add("arch.txt", arch_id == 0 ? "Target: x86-64 Long Mode (Bochs LFB + PS/2)"
                                    : "Target: ARM64 AArch64 (ramfb + Virtio-Input)");
    g_selected_file = 0;
    sync_files_to_io(g_io);

    g_task_count = 0;
    s_copy(g_task_names[g_task_count++], "init", 24);
    s_copy(g_task_names[g_task_count++], "nuklear-wm", 24);
    s_copy(g_task_names[g_task_count++], "zcshell", 24);
    s_copy(g_task_names[g_task_count++], "ramfsd", 24);
    g_io->task_count = g_task_count;
    g_io->used_kib = zcos2_mem_kib(g_task_count, g_file_count);

    term_push(g_io, "Welcome to ZC-OS 2.0 Bare-Metal Desktop!");
    term_push(g_io, "GUI: Immediate-Mode-UI/Nuklear (31,773 C lines -> 22,841 .zc lines)");
    term_push(g_io, arch_id == 0 ? "HAL: x86-64 Bochs VGA 1024x768 + PS/2 Kbd/Mouse"
                                 : "HAL: ARM64 ramfb 1024x768 + Virtio Kbd/Tablet");
    term_push(g_io, "Type 'help', 'silicon', 'uname', 'ls', 'nuklear', 'ps', 'touch <f>'...");
    g_io->term_input[0] = '\0';
    g_io->term_input_len = 0;
}

void zcos2_on_key(char ch) {
    if (!g_io) return;
    if (ch == '\r' || ch == '\n') {
        char cmd[ZCOS2_TERM_COLS];
        s_copy(cmd, g_io->term_input, ZCOS2_TERM_COLS);
        g_io->term_input[0] = '\0';
        g_io->term_input_len = 0;
        exec_shell_cmd(g_io, cmd);
    } else if (ch == '\b' || ch == 127) {
        if (g_io->term_input_len > 0) {
            g_io->term_input_len -= 1;
            g_io->term_input[g_io->term_input_len] = '\0';
        }
    } else if ((unsigned char)ch >= 32u && (unsigned char)ch <= 126u) {
        if (g_io->term_input_len + 1 < ZCOS2_TERM_COLS) {
            g_io->term_input[g_io->term_input_len] = ch;
            g_io->term_input_len += 1;
            g_io->term_input[g_io->term_input_len] = '\0';
        }
    }
}

void zcos2_on_mouse_abs(int32_t x, int32_t y, int32_t left_down) {
    if (!g_io) return;
    g_io->mx = zcos2_clamp(x, 0, ZCOS2_FB_W - 1);
    g_io->my = zcos2_clamp(y, 0, ZCOS2_FB_H - 1);
    g_io->mbtn_left = left_down ? 1 : 0;
}

void zcos2_on_mouse_rel(int32_t dx, int32_t dy, int32_t left_down) {
    if (!g_io) return;
    g_io->mx = zcos2_clamp(g_io->mx + dx, 0, ZCOS2_FB_W - 1);
    g_io->my = zcos2_clamp(g_io->my + dy, 0, ZCOS2_FB_H - 1);
    g_io->mbtn_left = left_down ? 1 : 0;
}

void zcos2_step_frame(void) {
    if (!g_io) return;
    g_frame_counter += 1u;
    g_io->tick = g_frame_counter;
    g_io->used_kib = zcos2_mem_kib(g_task_count, g_file_count);

    (void)zcos2_nk_step();

    uint32_t acts = g_io->action_flags;
    if (acts & ZCOS_ACT_SPAWN_TASK) {
        char tname[24];
        int p = s_append(tname, 0, 24, "worker-");
        s_append_u32(tname, p, 24, (uint32_t)g_task_count);
        spawn_task(g_io, tname);
    }
    if (acts & ZCOS_ACT_RUN_LS)    exec_shell_cmd(g_io, "ls");
    if (acts & ZCOS_ACT_RUN_UNAME) exec_shell_cmd(g_io, "uname");
    if (acts & ZCOS_ACT_CLEAR_TERM) g_io->term_line_count = 0;
    for (int i = 0; i < g_file_count && i < ZCOS2_MAX_FILES; ++i) {
        if (acts & (ZCOS_ACT_FILE_BASE << (uint32_t)i)) {
            g_selected_file = i;
            sync_files_to_io(g_io);
        }
    }

    render_nk_commands(g_io);
    zcos_hal_blit_fb(g_backbuf, ZCOS2_FB_W, ZCOS2_FB_H);
}
