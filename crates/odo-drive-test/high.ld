/* SPDX-License-Identifier: MIT */
/* The same as `image.ld` for QEMU's `sbsa-ref` board, whose RAM starts at 1 TiB. */
ENTRY(entry)
SECTIONS
{
  . = 0x10000200000;
  .text : { KEEP(*(.text.entry)) *(.text .text.*) }
  .rodata : { *(.rodata .rodata.*) }
  .data : { *(.data .data.*) }
  .bss (NOLOAD) : { *(.bss .bss.*) }
  .stack (NOLOAD) : ALIGN(16) { . += 0x400000; stack_top = .; }
  /DISCARD/ : { *(.eh_frame*) *(.comment) }
}
