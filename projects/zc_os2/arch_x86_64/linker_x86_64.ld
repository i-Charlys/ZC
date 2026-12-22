ENTRY(_start)

SECTIONS
{
    . = 0x00100000;

    .text ALIGN(4096) : {
        KEEP(*(.multiboot))
        KEEP(*(.text.boot))
        *(.text*)
    }

    .rodata ALIGN(4096) : {
        *(.rodata*)
    }

    .data ALIGN(4096) : {
        *(.data*)
    }

    .bss ALIGN(4096) : {
        __bss_start = .;
        *(COMMON)
        *(.bss*)
        . = ALIGN(16);
        __bss_end = .;
    }
}
