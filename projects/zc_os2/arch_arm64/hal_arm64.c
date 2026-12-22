/* ARM64 Bare-Metal HAL: PL011 UART + QEMU ramfb (fw_cfg DMA 1024x768) + Virtio-MMIO Input */
#include <stddef.h>
#include <stdint.h>
#include "zcos2_abi.h"

extern void zcos2_init(int32_t arch_id);
extern void zcos2_on_key(char ch);
extern void zcos2_on_mouse_abs(int32_t x, int32_t y, int32_t left_down);
extern void zcos2_step_frame(void);

#define UART0_DR     ((volatile uint32_t *)0x09000000UL)
#define FW_CFG_DATA  ((volatile uint8_t  *)0x09020000UL)
#define FW_CFG_SEL   ((volatile uint16_t *)0x09020008UL)
#define FW_CFG_DMA   ((volatile uint64_t *)0x09020010UL)

static inline uint16_t bswap16(uint16_t v) { return (uint16_t)((v >> 8u) | (v << 8u)); }
static inline uint32_t bswap32(uint32_t v) {
    return ((v & 0x000000FFu) << 24u) | ((v & 0x0000FF00u) << 8u)
         | ((v & 0x00FF0000u) >> 8u)  | ((v & 0xFF000000u) >> 24u);
}
static inline uint64_t bswap64(uint64_t v) {
    return ((uint64_t)bswap32((uint32_t)(v & 0xFFFFFFFFULL)) << 32u)
         | (uint64_t)bswap32((uint32_t)(v >> 32u));
}

void zcos_hal_log(const char *s) {
    while (*s) {
        if (*s == '\n') *UART0_DR = (uint32_t)'\r';
        *UART0_DR = (uint32_t)(unsigned char)*s++;
    }
}

void zcos_hal_halt(void) {
    for (;;) __asm__ volatile("wfe");
}

/* --------------------------------------------------------------------------
 * QEMU ramfb via fw_cfg MMIO DMA (1024x768 XRGB8888)
 * -------------------------------------------------------------------------- */
_Alignas(4096) static uint32_t g_arm_fb[ZCOS2_FB_W * ZCOS2_FB_H];

typedef struct FwCfgDma {
    uint32_t control;
    uint32_t length;
    uint64_t address;
} FwCfgDma;

typedef struct FwCfgFile {
    uint32_t size;
    uint16_t select;
    uint16_t reserved;
    char     name[56];
} FwCfgFile;

typedef struct __attribute__((packed)) RamfbCfg {
    uint64_t addr;
    uint32_t fourcc;
    uint32_t flags;
    uint32_t width;
    uint32_t height;
    uint32_t stride;
} RamfbCfg;

_Static_assert(sizeof(RamfbCfg) == 28, "RamfbCfg must be 28 bytes");

_Alignas(64) static FwCfgDma g_dma_cmd;
_Alignas(64) static uint8_t  g_fw_dir_buf[4096];
_Alignas(64) static RamfbCfg g_ramfb_cfg;

static uint32_t fw_cfg_dma_xfer(uint32_t ctl, void *buf, uint32_t len) {
    g_dma_cmd.control = bswap32(ctl);
    g_dma_cmd.length  = bswap32(len);
    g_dma_cmd.address = bswap64((uint64_t)(uintptr_t)buf);
    __asm__ volatile("dsb sy" ::: "memory");
    *FW_CFG_DMA = bswap64((uint64_t)(uintptr_t)&g_dma_cmd);
    uint32_t st = bswap32(g_dma_cmd.control);
    while ((st & ~1u) != 0u) {
        __asm__ volatile("yield" ::: "memory");
        st = bswap32(g_dma_cmd.control);
    }
    __asm__ volatile("dsb sy" ::: "memory");
    return st;
}

static int str_eq_fw(const char *a, const char *b) {
    for (int i = 0; i < 56; ++i) {
        if (a[i] != b[i]) return 0;
        if (a[i] == '\0') return 1;
    }
    return 1;
}

static int ramfb_init_1024x768(void) {
    /* Read FW_CFG_FILE_DIR (selector 0x0019) via DMA */
    uint32_t sel_ctl = (0x0019u << 16u) | (1u << 3) | (1u << 1); /* SELECT | READ */
    fw_cfg_dma_xfer(sel_ctl, g_fw_dir_buf, sizeof(g_fw_dir_buf));
    uint32_t count = 0u;
    const uint8_t *p = g_fw_dir_buf;
    count = ((uint32_t)p[0] << 24u) | ((uint32_t)p[1] << 16u) | ((uint32_t)p[2] << 8u) | (uint32_t)p[3];
    if (count > 60u) count = 60u;

    uint16_t ramfb_sel = 0u;
    for (uint32_t i = 0u; i < count; ++i) {
        const uint8_t *e = g_fw_dir_buf + 4u + (size_t)i * 64u;
        uint16_t sel = (uint16_t)(((uint16_t)e[4] << 8u) | (uint16_t)e[5]);
        if (str_eq_fw((const char *)(e + 8u), "etc/ramfb")) {
            ramfb_sel = sel;
            break;
        }
    }
    if (ramfb_sel == 0u) return 0;

    g_ramfb_cfg.addr   = bswap64((uint64_t)(uintptr_t)g_arm_fb);
    g_ramfb_cfg.fourcc = bswap32(0x34325258u); /* DRM_FORMAT_XRGB8888 'XR24' */
    g_ramfb_cfg.flags  = 0u;
    g_ramfb_cfg.width  = bswap32(ZCOS2_FB_W);
    g_ramfb_cfg.height = bswap32(ZCOS2_FB_H);
    g_ramfb_cfg.stride = bswap32(ZCOS2_FB_W * 4u);

    uint32_t wr_ctl = ((uint32_t)ramfb_sel << 16u) | (1u << 3) | (1u << 4); /* SELECT | WRITE */
    uint32_t wr_res = fw_cfg_dma_xfer(wr_ctl, &g_ramfb_cfg, sizeof(g_ramfb_cfg));
    if ((wr_res & 1u) != 0u) {
        zcos_hal_log("[ERR] ramfb DMA write error\n");
        return 0;
    }
    return 1;
}

void zcos_hal_blit_fb(const uint32_t *backbuf, int32_t w, int32_t h) {
    size_t n = (size_t)w * (size_t)h;
    for (size_t i = 0u; i < n; ++i) g_arm_fb[i] = backbuf[i];
    __asm__ volatile("dsb sy" ::: "memory");
}

/* --------------------------------------------------------------------------
 * Virtio-MMIO Input Polling (virtio-keyboard-device + virtio-tablet-device)
 * -------------------------------------------------------------------------- */
#define VQ_SIZE 16

typedef struct VringDesc {
    uint64_t addr;
    uint32_t len;
    uint16_t flags;
    uint16_t next;
} VringDesc;

typedef struct VringAvail {
    uint16_t flags;
    uint16_t idx;
    uint16_t ring[VQ_SIZE];
} VringAvail;

typedef struct VringUsedElem {
    uint32_t id;
    uint32_t len;
} VringUsedElem;

typedef struct VringUsed {
    uint16_t flags;
    uint16_t idx;
    VringUsedElem ring[VQ_SIZE];
} VringUsed;

typedef struct VirtioInputEvt {
    uint16_t type;
    uint16_t code;
    int32_t  value;
} VirtioInputEvt;

#define MAX_VINPUT 4
typedef struct VirtioInputDev {
    volatile uint8_t *base;
    uint32_t version;
    uint16_t last_used;
    int      active;
    VringDesc *desc;
    VringAvail *avail;
    VringUsed *used;
    VirtioInputEvt *evts;
} VirtioInputDev;

/* Legacy virtio-mmio requires contiguous page-aligned ring memory */
_Alignas(4096) static uint8_t g_vq_mem[MAX_VINPUT][8192];
_Alignas(64)   static VirtioInputEvt g_vq_evts[MAX_VINPUT][VQ_SIZE];
static VirtioInputDev g_vin[MAX_VINPUT];
static int g_vin_count = 0;

static inline uint32_t mmio_r32(volatile uint8_t *b, uint32_t off) {
    return *(volatile uint32_t *)(b + off);
}
static inline void mmio_w32(volatile uint8_t *b, uint32_t off, uint32_t v) {
    *(volatile uint32_t *)(b + off) = v;
}

static void virtio_input_probe_all(void) {
    for (uint32_t slot = 0u; slot < 32u && g_vin_count < MAX_VINPUT; ++slot) {
        volatile uint8_t *base = (volatile uint8_t *)(uintptr_t)(0x0a000000UL + (slot * 0x200UL));
        uint32_t magic = mmio_r32(base, 0x000);
        uint32_t ver   = mmio_r32(base, 0x004);
        uint32_t devid = mmio_r32(base, 0x008);
        if (magic != 0x74726976u || devid != 18u) continue;
        if (ver != 1u && ver != 2u) continue;

        VirtioInputDev *d = &g_vin[g_vin_count];
        uint8_t *qmem = g_vq_mem[g_vin_count];
        d->base = base;
        d->version = ver;
        d->last_used = 0u;
        d->evts = g_vq_evts[g_vin_count];
        d->desc  = (VringDesc *)qmem;
        d->avail = (VringAvail *)(qmem + sizeof(VringDesc) * VQ_SIZE);
        d->used  = (VringUsed *)(qmem + 4096u);

        for (size_t i = 0u; i < 8192u; ++i) qmem[i] = 0u;

        mmio_w32(base, 0x070, 0u);          /* reset */
        mmio_w32(base, 0x070, 1u | 2u);     /* ACK | DRIVER */
        if (ver == 2u) {
            mmio_w32(base, 0x014, 0u);
            mmio_w32(base, 0x020, 0u);
            mmio_w32(base, 0x014, 1u);
            mmio_w32(base, 0x020, 1u);      /* VIRTIO_F_VERSION_1 */
            mmio_w32(base, 0x070, 1u | 2u | 8u); /* FEATURES_OK */
        } else {
            mmio_w32(base, 0x020, 0u);
            mmio_w32(base, 0x028, 4096u);   /* GuestPageSize */
        }

        mmio_w32(base, 0x030, 0u);          /* QueueSel = 0 (eventq) */
        uint32_t qmax = mmio_r32(base, 0x034);
        if (qmax < VQ_SIZE) continue;
        mmio_w32(base, 0x038, VQ_SIZE);

        for (uint16_t i = 0u; i < VQ_SIZE; ++i) {
            d->desc[i].addr  = (uint64_t)(uintptr_t)&d->evts[i];
            d->desc[i].len   = (uint32_t)sizeof(VirtioInputEvt);
            d->desc[i].flags = 2u; /* VRING_DESC_F_WRITE */
            d->desc[i].next  = 0u;
            d->avail->ring[i] = i;
        }
        d->avail->idx = VQ_SIZE;
        __asm__ volatile("dsb sy" ::: "memory");

        if (ver == 2u) {
            uint64_t da = (uint64_t)(uintptr_t)d->desc;
            uint64_t aa = (uint64_t)(uintptr_t)d->avail;
            uint64_t ua = (uint64_t)(uintptr_t)d->used;
            mmio_w32(base, 0x080, (uint32_t)da);
            mmio_w32(base, 0x084, (uint32_t)(da >> 32u));
            mmio_w32(base, 0x090, (uint32_t)aa);
            mmio_w32(base, 0x094, (uint32_t)(aa >> 32u));
            mmio_w32(base, 0x0a0, (uint32_t)ua);
            mmio_w32(base, 0x0a4, (uint32_t)(ua >> 32u));
            mmio_w32(base, 0x044, 1u);      /* QueueReady */
            mmio_w32(base, 0x070, 1u | 2u | 8u | 4u); /* DRIVER_OK */
        } else {
            mmio_w32(base, 0x03c, 4096u);   /* QueueAlign */
            mmio_w32(base, 0x040, (uint32_t)((uintptr_t)qmem >> 12u)); /* QueuePFN */
            mmio_w32(base, 0x070, 1u | 2u | 4u); /* DRIVER_OK */
        }
        mmio_w32(base, 0x050, 0u);          /* Notify queue 0 */
        d->active = 1;
        g_vin_count += 1;
    }
}

static int g_shift_arm = 0;
static int32_t g_abs_x = 512, g_abs_y = 384, g_btn_left = 0;

static char evdev_to_ascii(uint16_t code, int shift) {
    static const char base[64] = {
        0,27,'1','2','3','4','5','6','7','8','9','0','-','=','\b','\t',
        'q','w','e','r','t','y','u','i','o','p','[',']','\n',0,'a','s',
        'd','f','g','h','j','k','l',';','\'','`',0,'\\','z','x','c','v',
        'b','n','m',',','.','/',0,'*',0,' ',0,0,0,0,0,0
    };
    static const char sh[64] = {
        0,27,'!','@','#','$','%','^','&','*','(',')','_','+','\b','\t',
        'Q','W','E','R','T','Y','U','I','O','P','{','}','\n',0,'A','S',
        'D','F','G','H','J','K','L',':','"','~',0,'|','Z','X','C','V',
        'B','N','M','<','>','?',0,'*',0,' ',0,0,0,0,0,0
    };
    if (code >= 64u) return 0;
    return shift ? sh[code] : base[code];
}

static void virtio_input_poll_all(void) {
    for (int di = 0; di < g_vin_count; ++di) {
        VirtioInputDev *d = &g_vin[di];
        if (!d->active) continue;
        int notified = 0;
        __asm__ volatile("dsb sy" ::: "memory");
        while (d->last_used != d->used->idx) {
            uint16_t u_slot = d->last_used % VQ_SIZE;
            uint32_t desc_id = d->used->ring[u_slot].id % VQ_SIZE;
            VirtioInputEvt ev = d->evts[desc_id];

            if (ev.type == 1u) { /* EV_KEY */
                if (ev.code == 42u || ev.code == 54u) {
                    g_shift_arm = (ev.value != 0);
                } else if (ev.code == 272u) { /* BTN_LEFT */
                    g_btn_left = (ev.value != 0);
                    zcos2_on_mouse_abs(g_abs_x, g_abs_y, g_btn_left);
                } else if (ev.value != 0) {
                    char ch = evdev_to_ascii(ev.code, g_shift_arm);
                    if (ch != 0) zcos2_on_key(ch);
                }
            } else if (ev.type == 3u) { /* EV_ABS */
                if (ev.code == 0u) g_abs_x = (ev.value * ZCOS2_FB_W) / 32768;
                if (ev.code == 1u) g_abs_y = (ev.value * ZCOS2_FB_H) / 32768;
                zcos2_on_mouse_abs(g_abs_x, g_abs_y, g_btn_left);
            }

            d->avail->ring[d->avail->idx % VQ_SIZE] = (uint16_t)desc_id;
            d->avail->idx = (uint16_t)(d->avail->idx + 1u);
            d->last_used = (uint16_t)(d->last_used + 1u);
            notified = 1;
        }
        if (notified) {
            __asm__ volatile("dsb sy" ::: "memory");
            mmio_w32(d->base, 0x050, 0u);
        }
    }
}

void kmain_arm64(void) {
    zcos_hal_log("ZC-OS 2.0 ARM64 booting...\n");
    if (ramfb_init_1024x768()) {
        zcos_hal_log("[OK] ramfb 1024x768 XRGB8888 active\n");
    } else {
        zcos_hal_log("[WARN] ramfb not found\n");
    }
    virtio_input_probe_all();
    zcos_hal_log("[OK] Virtio input devices probed\n");

    zcos2_init(1);
    zcos2_step_frame();
    zcos_hal_log("[ZCOS2_ARM64_READY]\n");

    for (;;) {
        virtio_input_poll_all();
        zcos2_step_frame();
        for (volatile int d = 0; d < 120000; ++d) {}
    }
}
