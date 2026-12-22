ENTRY(_start)

SECTIONS
{
    . = 0x40080000;

    .text ALIGN(4096) : {
        KEEP(*(.text.boot))
        *(.text*)
    }

    .rodata ALIGN(4096) : {
        *(.rodata*)
    }

    .data ALIGN(4096) : {
        *(.data*)
    }

    .bss (NOLOAD) : ALIGN(4096) {
        __bss_start = .;
        *(COMMON)
        *(.bss*)
        . = ALIGN(16);
        __bss_end = .;
    }

    . = ALIGN(4096);
    . += 0x40000; /* 256 KiB kernel stack (for Nuklear layout!) */
    _stack_top = .;
}
