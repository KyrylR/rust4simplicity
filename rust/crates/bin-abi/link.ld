/* Fixed layout for the Track B ELF:
 * `rust/crates/core/proofs/lean-bin/Tools/extract_elf.py` copies these
 * virtual addresses verbatim into `SimplicityBin/Program/*.lean`.
 * `.text` and `.rodata` get one page-aligned `PT_LOAD` each: `R|X` and `R`. */
PHDRS {
  text   PT_LOAD FLAGS(5);  /* PF_R | PF_X */
  rodata PT_LOAD FLAGS(4);  /* PF_R */
}
SECTIONS {
  . = 0x10000;
  .text   : { *(.text .text.*) } :text
  . = 0x20000;
  .rodata : { *(.rodata .rodata.*) } :rodata
  /DISCARD/ : { *(.comment) *(.note*) *(.eh_frame*) *(.ARM.*) *(.debug*) }
}
