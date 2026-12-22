#ifndef ZCOS2_ABI_H
#define ZCOS2_ABI_H

#include <stdint.h>

#define ZCOS2_FB_W 1024
#define ZCOS2_FB_H 768
#define ZCOS2_MAX_CMDS 1024
#define ZCOS2_TERM_LINES 16
#define ZCOS2_TERM_COLS 80
#define ZCOS2_MAX_FILES 8
#define ZCOS2_FILE_NAME_LEN 32
#define ZCOS2_FILE_PREVIEW_LEN 256
#define ZCOS2_CMD_TEXT_LEN 80

enum {
    ZCOS_CMD_NONE = 0,
    ZCOS_CMD_SCISSOR = 1,
    ZCOS_CMD_RECT_FILLED = 2,
    ZCOS_CMD_RECT = 3,
    ZCOS_CMD_LINE = 4,
    ZCOS_CMD_TEXT = 5,
    ZCOS_CMD_CIRCLE_FILLED = 6,
    ZCOS_CMD_TRIANGLE_FILLED = 7
};

enum {
    ZCOS_ACT_SPAWN_TASK = 1u << 0,
    ZCOS_ACT_RUN_LS     = 1u << 1,
    ZCOS_ACT_CLEAR_TERM = 1u << 2,
    ZCOS_ACT_RUN_UNAME  = 1u << 3,
    ZCOS_ACT_FILE_BASE  = 1u << 8
};

/* Flat 92-byte draw command emitted by lifted upstream Nuklear (.zc) */
typedef struct ZcosNkCmd {
    int32_t  type;
    int32_t  x;
    int32_t  y;
    int32_t  w;
    int32_t  h;
    uint32_t color;     /* 0x00RRGGBB */
    uint32_t extra;     /* line thickness / rounding / tri_x3|tri_y3 */
    uint32_t text_len;
    char     text[ZCOS2_CMD_TEXT_LEN];
} ZcosNkCmd;

/* Shared flat I/O block living inside ZC's linear MMU arena (zero raw pointers!) */
typedef struct ZcosNkIo {
    int32_t  mx;
    int32_t  my;
    int32_t  mbtn_left;
    int32_t  fb_w;
    int32_t  fb_h;
    int32_t  arch_id;          /* 0 = x86-64, 1 = ARM64 */
    uint32_t tick;
    int32_t  task_count;
    int32_t  used_kib;
    int32_t  total_kib;
    int32_t  file_count;
    int32_t  selected_file;
    int32_t  term_line_count;
    int32_t  term_input_len;
    int32_t  nk_line_count;
    uint32_t action_flags;     /* written by Nuklear (.zc), consumed/cleared by OS core */
    int32_t  cmd_count;
    int32_t  reserved;
    char     term_lines[ZCOS2_TERM_LINES][ZCOS2_TERM_COLS];
    char     term_input[ZCOS2_TERM_COLS];
    char     file_names[ZCOS2_MAX_FILES][ZCOS2_FILE_NAME_LEN];
    char     file_preview[ZCOS2_FILE_PREVIEW_LEN];
    ZcosNkCmd cmds[ZCOS2_MAX_CMDS];
} ZcosNkIo;

#endif /* ZCOS2_ABI_H */
