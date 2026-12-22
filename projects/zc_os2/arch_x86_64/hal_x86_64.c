/* x86-64 Bare-Metal HAL: COM1 Serial + Bochs/QEMU VGA 1024x768 LFB + PS/2 Kbd/Mouse */
#include <stddef.h>
#include <stdint.h>
#include "zcos2_abi.h"

extern void zcos2_init(int32_t arch_id);
extern void zcos2_on_key(char ch);
extern void zcos2_on_mouse_rel(int32_t dx, int32_t dy, int32_t left_down);
extern void zcos2_step_frame(void);

static inline void outb(uint16_t port, uint8_t val) {
    __asm__ volatile("outb %0, %1" :: "a"(val), "Nd"(port));
}
static inline uint8_t inb(uint16_t port) {
    uint8_t v = 0;
    __asm__ volatile("inb %1, %0" : "=a"(v) : "Nd"(port));
    return v;
}
static inline void outw(uint16_t port, uint16_t val) {
    __asm__ volatile("outw %0, %1" :: "a"(val), "Nd"(port));
}
static inline void outl(uint16_t port, uint32_t val) {
    __asm__ volatile("outl %0, %1" :: "a"(val), "Nd"(port));
}
static inline uint32_t inl(uint16_t port) {
    uint32_t v = 0;
    __asm__ volatile("inl %1, %0" : "=a"(v) : "Nd"(port));
    return v;
}

/* COM1 Serial Logging */
static void com1_init(void) {
    outb(0x3F9, 0x00);
    outb(0x3FB, 0x80);
    outb(0x3F8, 0x03);
    outb(0x3F9, 0x00);
    outb(0x3FB, 0x03);
    outb(0x3FA, 0xC7);
}

void zcos_hal_log(const char *s) {
    while (*s) {
        while ((inb(0x3FD) & 0x20u) == 0u) {}
        outb(0x3F8, (uint8_t)*s++);
    }
}

void zcos_hal_halt(void) {
    for (;;) __asm__ volatile("cli; hlt");
}

/* PCI BAR0 scan for Bochs/QEMU std VGA (vendor 0x1234, device 0x1111) */
static uint32_t pci_read32(uint8_t bus, uint8_t slot, uint8_t func, uint8_t off) {
    uint32_t addr = 0x80000000u
                  | ((uint32_t)bus << 16u)
                  | ((uint32_t)slot << 11u)
                  | ((uint32_t)func << 8u)
                  | (off & 0xFCu);
    outl(0xCF8, addr);
    return inl(0xCFC);
}

static volatile uint32_t *g_lfb = (volatile uint32_t *)0;

static void bga_write(uint16_t idx, uint16_t val) {
    outw(0x01CE, idx);
    outw(0x01CF, val);
}

static void bochs_vga_init_1024x768(void) {
    uint32_t bar0 = 0xFD000000u; /* QEMU -vga std default */
    for (uint8_t slot = 0; slot < 32; ++slot) {
        uint32_t id = pci_read32(0, slot, 0, 0x00);
        if (id == 0x11111234u) {
            uint32_t b = pci_read32(0, slot, 0, 0x10) & 0xFFFFFFF0u;
            if (b != 0u) bar0 = b;
            break;
        }
    }
    bga_write(4, 0x00);            /* disable */
    bga_write(1, ZCOS2_FB_W);      /* xres */
    bga_write(2, ZCOS2_FB_H);      /* yres */
    bga_write(3, 32);              /* bpp */
    bga_write(4, 0x01 | 0x40);     /* enable + LFB */
    g_lfb = (volatile uint32_t *)(uintptr_t)bar0;
}

void zcos_hal_blit_fb(const uint32_t *backbuf, int32_t w, int32_t h) {
    if (!g_lfb) return;
    size_t n = (size_t)w * (size_t)h;
    for (size_t i = 0u; i < n; ++i) g_lfb[i] = backbuf[i];
}

/* PS/2 Keyboard & Mouse polling (zero IRQ races, deterministic inside QEMU) */
static void ps2_wait_write(void) {
    for (int i = 0; i < 100000; ++i) {
        if ((inb(0x64) & 2u) == 0u) return;
    }
}
static void ps2_wait_read(void) {
    for (int i = 0; i < 100000; ++i) {
        if ((inb(0x64) & 1u) != 0u) return;
    }
}

static void ps2_init_kbd_mouse(void) {
    /* Flush stale bytes */
    for (int i = 0; i < 16 && (inb(0x64) & 1u); ++i) (void)inb(0x60);
    /* Enable auxiliary mouse device */
    ps2_wait_write(); outb(0x64, 0xA8);
    /* Configure controller status: keep IRQ off (polling), enable kbd+mouse clocks */
    ps2_wait_write(); outb(0x64, 0x20);
    ps2_wait_read();
    uint8_t status = inb(0x60);
    status = (uint8_t)((status | 0x03u) & ~0x30u);
    ps2_wait_write(); outb(0x64, 0x60);
    ps2_wait_write(); outb(0x60, status);
    /* Set defaults + enable mouse streaming */
    ps2_wait_write(); outb(0x64, 0xD4); ps2_wait_write(); outb(0x60, 0xF6);
    ps2_wait_read(); (void)inb(0x60);
    ps2_wait_write(); outb(0x64, 0xD4); ps2_wait_write(); outb(0x60, 0xF4);
    ps2_wait_read(); (void)inb(0x60);
}

static int g_shift = 0;
static uint8_t g_mouse_pkt[3];
static int g_mouse_idx = 0;

static char scancode_to_ascii(uint8_t sc, int shift) {
    static const char base[128] = {
        0,27,'1','2','3','4','5','6','7','8','9','0','-','=','\b','\t',
        'q','w','e','r','t','y','u','i','o','p','[',']','\n',0,'a','s',
        'd','f','g','h','j','k','l',';','\'','`',0,'\\','z','x','c','v',
        'b','n','m',',','.','/',0,'*',0,' ',
    };
    static const char sh[128] = {
        0,27,'!','@','#','$','%','^','&','*','(',')','_','+','\b','\t',
        'Q','W','E','R','T','Y','U','I','O','P','{','}','\n',0,'A','S',
        'D','F','G','H','J','K','L',':','"','~',0,'|','Z','X','C','V',
        'B','N','M','<','>','?',0,'*',0,' ',
    };
    if (sc >= 128u) return 0;
    return shift ? sh[sc] : base[sc];
}

static void ps2_poll(void) {
    for (int budget = 0; budget < 64; ++budget) {
        uint8_t st = inb(0x64);
        if ((st & 1u) == 0u) break;
        uint8_t b = inb(0x60);
        if ((st & 0x20u) != 0u) {
            /* Mouse byte */
            if (g_mouse_idx == 0 && (b & 0x08u) == 0u) continue;
            g_mouse_pkt[g_mouse_idx++] = b;
            if (g_mouse_idx == 3) {
                g_mouse_idx = 0;
                int32_t dx = (int32_t)(int8_t)g_mouse_pkt[1];
                int32_t dy = -(int32_t)(int8_t)g_mouse_pkt[2];
                int32_t btn = (g_mouse_pkt[0] & 0x01u) ? 1 : 0;
                zcos2_on_mouse_rel(dx, dy, btn);
            }
        } else {
            /* Keyboard scancode set 1 */
            if (b == 0x2A || b == 0x36) { g_shift = 1; continue; }
            if (b == 0xAA || b == 0xB6) { g_shift = 0; continue; }
            if ((b & 0x80u) != 0u) continue;
            char ch = scancode_to_ascii(b, g_shift);
            if (ch != 0) zcos2_on_key(ch);
        }
    }
}

void kmain_x86_64(void) {
    com1_init();
    zcos_hal_log("ZC-OS 2.0 x86-64 booting...\n");
    bochs_vga_init_1024x768();
    ps2_init_kbd_mouse();
    zcos2_init(0);
    zcos2_step_frame();
    zcos_hal_log("[ZCOS2_X86_64_READY]\n");

    for (;;) {
        ps2_poll();
        zcos2_step_frame();
        for (volatile int d = 0; d < 120000; ++d) {}
    }
}
