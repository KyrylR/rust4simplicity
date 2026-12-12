/* Fixed layout for the Track B ELF:
 * `rust/crates/core/proofs/lean-bin/Tools/extract_elf.py` copies these
 * virtual addresses verbatim into `SimplicityBin/Program/Sha256.lean`.
 * `.text` and `.rodata` get one page-aligned `PT_LOAD` each: `R|X` and `R`. */
PHDRS {
  text   PT_LOAD FLAGS(5);  /* PF_R | PF_X */
  rodata PT_LOAD FLAGS(4);  /* PF_R */
}
SECTIONS {
  . = 0x10000;
  /* Proved symbols are listed in fixed groups (generic `simplicity_core`
   * instances by mangled-name pattern) with a trailing catch-all so appending
   * new exports at the end usually keeps earlier addresses stable — unless a
   * new symbol matches an earlier `SORT_BY_NAME` wildcard or changes codegen. */
  .text   : {
    *(SORT_BY_NAME(.text.r4s_sha256_*))
    *(.text._RINvNt*15simplicity_core6sha25618compress_2x32_into*)
    *(.text._RINvNt*15simplicity_core6sha25618compress_half_into*)
    *(.text.r4s_amr_comp) *(.text.r4s_cmr_comp) *(.text.r4s_cmr_injl)
    *(.text.r4s_compress_2x32) *(.text.r4s_compress_half) *(.text.r4s_ihr_finalize)
    *(.text.r4s_tmr_prod) *(.text.r4s_tmr_sum)
    *(.text.r4s_ty_bit_width) *(.text.r4s_ty_pad_left) *(.text.r4s_ty_pad_right)
    *(.text._RNvNt*15simplicity_core5types11ty_pad_left)
    *(.text._RNvNt*15simplicity_core5types12ty_pad_right)
    *(.text.r4s_get_bit) *(.text.r4s_is_consensus_cost_valid)
    *(SORT_BY_NAME(.text.r4s_jet_*))
    *(.text.r4s_set_bit) *(.text.r4s_total_cells) *(.text.r4s_total_frames)
    *(.text._RNvNt*15simplicity_core8analysis11total_cells)
    *(.text.r4s_fe_add) *(.text.r4s_fe_is_odd) *(.text.r4s_fe_is_zero)
    *(.text.r4s_fe_negate) *(.text.r4s_fe_normalize)
    *(.text.r4s_scalar_add) *(.text.r4s_scalar_is_zero)
    *(.text.r4s_scalar_negate) *(.text.r4s_scalar_normalize)
    *(.text.r4s_fe_multiply) *(.text.r4s_fe_square)
    *(.text.r4s_ge_is_on_curve) *(.text.r4s_gej_double)
    *(.text.r4s_gej_is_infinity) *(.text.r4s_gej_negate)
    *(.text.r4s_gej_add) *(.text.r4s_gej_add_ge)
    *(.text.r4s_gej_equiv) *(.text.r4s_gej_ge_equiv)
    *(.text.r4s_fe_multiply_beta) *(.text.r4s_scalar_multiply)
    *(.text.r4s_scalar_square) *(.text.r4s_scalar_multiply_lambda)
    *(.text.r4s_gej_rescale)
    *(.text._RNvNtNt*15simplicity_core4jets15secp256k1_arith15scalar_multiply)
    *(.text .text.*)
  } :text
  . = 0x20000;
  /* The SHA-256 `K` table (an anonymous constant) first in `.rodata`. */
  .rodata : {
    *(.rodata..Lanon.*) *(.rodata.*6merkle*2IV)
    *(.rodata.*3abi12THREE_HALVES) *(.rodata.*3abi7CURVE_B)
    *(.rodata.*3abi10FIELD_ZERO) *(.rodata.*3abi9FIELD_ONE)
    *(.rodata.*9secp256k14BETA) *(.rodata.*9secp256k16LAMBDA)
    *(.rodata .rodata.*)
  } :rodata
  /DISCARD/ : { *(.comment) *(.note*) *(.eh_frame*) *(.ARM.*) *(.debug*) }
}
