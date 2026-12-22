/* ARM64 EL1 Bare-Metal Boot Stub: enables FP/NEON (CPACR_EL1) for Nuklear floats! */
.section ".text.boot"
.global _start
.extern kmain_arm64
.extern __bss_start
.extern __bss_end

_start:
    /* Enable FP / SIMD at EL1 (CPACR_EL1.FPEN = 0b11 at bits [21:20]) */
    mrs x0, cpacr_el1
    orr x0, x0, #(3 << 20)
    msr cpacr_el1, x0
    isb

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
    bl kmain_arm64

3:
    wfe
    b 3b
