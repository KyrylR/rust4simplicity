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
  /* The `r4s_sha256_*` functions first, in name order, then everything else
   * they and the other exports reach; the SHA-256 `K` table (an anonymous
   * constant) first in `.rodata`. */
  .text   : { *(SORT_BY_NAME(.text.r4s_sha256_*)) *(.text .text.*) } :text
  . = 0x20000;
  .rodata : { *(.rodata..Lanon.*) *(.rodata .rodata.*) } :rodata
  /DISCARD/ : { *(.comment) *(.note*) *(.eh_frame*) *(.ARM.*) *(.debug*) }
}
