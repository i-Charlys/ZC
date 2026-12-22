/* Freestanding ARM64 bare-metal kernel entry (PL011 UART @ 0x09000000). */
#include <stdint.h>

#define UART0_DR ((volatile uint32_t *)0x09000000UL)

extern int slab_selftest(void);
extern int sched_selftest(void);
extern int vfs_selftest(void);
extern int zclz4_selftest(void);
extern int crypto_selftest(void);
extern uint32_t chacha_block_checksum(uint32_t key0, uint32_t counter);

static void uart_putc(char c) {
    *UART0_DR = (uint32_t)(unsigned char)c;
}

static void uart_puts(const char *s) {
    while (*s) {
        if (*s == '\n') {
            uart_putc('\r');
        }
        uart_putc(*s++);
    }
}

static void uart_put_hex32(uint32_t v) {
    static const char hex[] = "0123456789ABCDEF";
    int i;
    uart_puts("0x");
    for (i = 28; i >= 0; i -= 4) {
        uart_putc(hex[(v >> i) & 0xFU]);
    }
}

static void uart_put_dec(uint32_t v) {
    char buf[16];
    int n = 0;
    if (v == 0U) {
        uart_putc('0');
        return;
    }
    while (v > 0U && n < 15) {
        buf[n++] = (char)('0' + (v % 10U));
        v /= 10U;
    }
    while (n > 0) {
        uart_putc(buf[--n]);
    }
}

void kmain(void) {
    int ok = 0;
    int lz4_ratio;
    uint32_t tag;

    uart_puts("========================================\n");
    uart_puts("  ZC-OS 1.0 ARM64 Bare-Metal (QEMU virt)\n");
    uart_puts("  Lifted Subsystems: C/C++ -> .zc\n");
    uart_puts("========================================\n");

    if (slab_selftest()) {
        uart_puts("[PASS] zc_slab_c    (dynamic 16KiB pages)\n");
        ++ok;
    } else {
        uart_puts("[FAIL] zc_slab_c\n");
    }

    if (sched_selftest()) {
        uart_puts("[PASS] zc_sched_cpp (priority round-robin)\n");
        ++ok;
    } else {
        uart_puts("[FAIL] zc_sched_cpp\n");
    }

    if (vfs_selftest()) {
        uart_puts("[PASS] zc_vfs_c     (inodes + IPC pipe)\n");
        ++ok;
    } else {
        uart_puts("[FAIL] zc_vfs_c\n");
    }

    lz4_ratio = zclz4_selftest();
    if (lz4_ratio > 0 && lz4_ratio < 50) {
        uart_puts("[PASS] zc_lz4_c     (ratio=");
        uart_put_dec((uint32_t)lz4_ratio);
        uart_puts("%)\n");
        ++ok;
    } else {
        uart_puts("[FAIL] zc_lz4_c\n");
    }

    tag = chacha_block_checksum(0x5A434F53U, 1U);
    if (crypto_selftest()) {
        uart_puts("[PASS] zc_chacha_c  (tag=");
        uart_put_hex32(tag);
        uart_puts(")\n");
        ++ok;
    } else {
        uart_puts("[FAIL] zc_chacha_c\n");
    }

    uart_puts("Subsystems passed: ");
    uart_put_dec((uint32_t)ok);
    uart_puts("/5\n");
    if (ok == 5) {
        uart_puts("[ZCOS_BOOT_OK]\n");
    } else {
        uart_puts("[ZCOS_BOOT_FAIL]\n");
    }
}
