/* Fixed layout for the Track B ELF:
 * `rust/crates/core/proofs/lean-bin/Tools/extract_elf.py` copies these
 * virtual addresses verbatim into `SimplicityBin/Program/*.lean`. */
SECTIONS {
  . = 0x10000;
  .text   : { *(.text .text.*) }
  . = 0x80000;
  .rodata : { *(.rodata .rodata.*) }
  /DISCARD/ : { *(.comment) *(.note*) *(.eh_frame*) *(.ARM.*) *(.debug*) }
}
