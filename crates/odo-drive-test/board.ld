/* SPDX-License-Identifier: MIT */
/* A plain image for a real Raspberry Pi 5 or 4, whose firmware puts it at the address
   that `config.txt` names. Nobody clears memory for it, so nothing may rely on that. */
ENTRY(entry)
OUTPUT_FORMAT(binary)
SECTIONS
{
  . = 0x200000;
  .text : { KEEP(*(.text.entry)) *(.text .text.*) }
  .rodata : { *(.rodata .rodata.*) }
  .data : { *(.data .data.*) }
  .bss : { *(.bss .bss.*) }
  ASSERT(SIZEOF(.bss) == 0, "the program has memory that somebody would have to clear")
  .stack (NOLOAD) : ALIGN(16) { . += 0x400000; stack_top = .; }
  /DISCARD/ : { *(.eh_frame*) *(.comment) }
}
