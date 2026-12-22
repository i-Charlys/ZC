/* ARM64 EL1 bare-metal boot stub for QEMU virt (-M virt -cpu cortex-a72). */
.section ".text.boot"
.global _start

_start:
    ldr x0, =_stack_top
    mov sp, x0

    /* Zero .bss */
    ldr x1, =__bss_start
    ldr x2, =__bss_end
1:
    cmp x1, x2
    b.ge 2f
    str xzr, [x1], #8
    b 1b
2:
    bl kmain

    /* PSCI SYSTEM_OFF (0x84000008) so QEMU exits cleanly after boot verification. */
    ldr x0, =0x84000008
    hvc #0

3:
    wfe
    b 3b
