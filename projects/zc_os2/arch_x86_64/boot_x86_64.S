/* Multiboot1 -> 32-bit Protected Mode -> 64-bit Long Mode (4 GiB identity 2MiB pages) */
.section .multiboot, "a"
.align 4
    .long 0x1BADB002              /* magic */
    .long 0x00000003              /* flags: align + meminfo */
    .long -(0x1BADB002 + 0x00000003)

.section .text.boot, "ax"
.code32
.global _start
.extern kmain_x86_64
.extern __bss_start
.extern __bss_end

_start:
    cli
    mov $stack_top, %esp

    /* Clear page tables (PML4, PDPT, 4x PD = 6 pages = 24 KiB) */
    mov $pml4_table, %edi
    xor %eax, %eax
    mov $(6 * 1024), %ecx
    rep stosl

    /* PML4[0] -> PDPT */
    mov $pdpt_table, %eax
    or $0x03, %eax
    mov %eax, pml4_table

    /* PDPT[0..3] -> PD0..PD3 (covers full 0..4 GiB incl. Bochs VGA PCI BAR0 @ 0xFD000000!) */
    mov $pd0_table, %eax
    or $0x03, %eax
    mov %eax, pdpt_table + 0
    mov $pd1_table, %eax
    or $0x03, %eax
    mov %eax, pdpt_table + 8
    mov $pd2_table, %eax
    or $0x03, %eax
    mov %eax, pdpt_table + 16
    mov $pd3_table, %eax
    or $0x03, %eax
    mov %eax, pdpt_table + 24

    /* Fill 2048 x 2 MiB identity huge pages (4 GiB total) */
    mov $pd0_table, %edi
    mov $0x00000083, %eax   /* Present | RW | PS(2MiB) */
    mov $2048, %ecx
.fill_pd:
    mov %eax, (%edi)
    movl $0, 4(%edi)
    add $0x200000, %eax
    add $8, %edi
    loop .fill_pd

    /* Load CR3, enable PAE + SSE/OSFXSR */
    mov $pml4_table, %eax
    mov %eax, %cr3
    mov %cr4, %eax
    or $((1 << 5) | (1 << 9) | (1 << 10)), %eax
    mov %eax, %cr4

    /* Enable CR0.MP and clear CR0.EM for SSE float ops used by Nuklear */
    mov %cr0, %eax
    and $~(1 << 2), %eax
    or $(1 << 1), %eax
    mov %eax, %cr0

    /* Set IA32_EFER.LME (MSR 0xC0000080, bit 8) */
    mov $0xC0000080, %ecx
    rdmsr
    or $(1 << 8), %eax
    wrmsr

    /* Enable Paging (CR0.PG) */
    mov %cr0, %eax
    or $(1 << 31), %eax
    mov %eax, %cr0

    /* Load 64-bit GDT and far jump into Long Mode */
    lgdt gdt64_ptr
    ljmp $0x08, $long_mode_start

.code64
long_mode_start:
    mov $0x10, %ax
    mov %ax, %ds
    mov %ax, %es
    mov %ax, %fs
    mov %ax, %gs
    mov %ax, %ss
    mov $stack_top, %rsp

    /* Zero .bss */
    mov $__bss_start, %rdi
    mov $__bss_end, %rcx
    sub %rdi, %rcx
    xor %eax, %eax
    rep stosb

    call kmain_x86_64
.hang:
    hlt
    jmp .hang

.section .rodata
.align 8
gdt64:
    .quad 0x0000000000000000
    .quad 0x00AF9A000000FFFF  /* 64-bit code */
    .quad 0x00AF92000000FFFF  /* 64-bit data */
gdt64_end:
gdt64_ptr:
    .word gdt64_end - gdt64 - 1
    .long gdt64

.section .data
.align 4096
pml4_table: .space 4096
pdpt_table: .space 4096
pd0_table:  .space 4096
pd1_table:  .space 4096
pd2_table:  .space 4096
pd3_table:  .space 4096

.section .bss
.align 16
stack_bottom:
    .space 131072 /* 128 KiB kernel stack (for Nuklear layout!) */
stack_top:
