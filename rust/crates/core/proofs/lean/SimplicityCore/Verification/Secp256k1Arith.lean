/- Panic freedom of the shared secp256k1 field, scalar and curve operations and frame adapters. -/
import SimplicityCore.Verification.JetsCells

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common
open SimplicityCore.Verification.Sha256

namespace SimplicityCore.Verification.Jets.Secp

open simplicity_core

section Arith

open jets.secp256k1_arith

private abbrev U := Array Std.U32 8#usize
private abbrev Wide := Array Std.U32 16#usize

@[scoped step] theorem reverse_words_total (x : U) : reverse_words x ⦃ fun _ => True ⦄ := by unfold reverse_words; step*
@[local step] theorem pick_total (bit : Std.U32) (x y : U) : pick bit x y ⦃ fun _ => True ⦄ := by
  unfold pick; rw [u32_wrap_sub, bind_tc_ok]; unfold pick_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => 8 - i.val) (inv := fun _ => True)
  · rintro ⟨_, _⟩ _; unfold pick_loop.body; step*
  · trivial
@[local step] theorem add_total (x y : U) : add x y ⦃ fun _ => True ⦄ := by
  unfold add add_loop
  apply loop.spec_decr_nat (measure := fun (_, _, i) => 8 - i.val) (inv := fun _ => True)
  · rintro ⟨_, _, _⟩ _; unfold add_loop.body; step*
  · trivial
@[local step] private theorem equal_loop_total (x y : U) : equal_loop x y 0#u32 0#usize ⦃ fun _ => True ⦄ := by
  unfold equal_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => 8 - i.val) (inv := fun _ => True)
  · rintro ⟨_, _⟩ _; unfold equal_loop.body; step*
  · trivial
@[scoped step] theorem equal_total (x y : U) : equal x y ⦃ fun _ => True ⦄ := by unfold equal; step*
@[local step] private theorem sub_loop_total (x y : U) : sub_loop x y ZERO 0#u32 0#usize ⦃ fun _ => True ⦄ := by
  unfold sub_loop
  apply loop.spec_decr_nat (measure := fun (_, _, i) => 8 - i.val) (inv := fun _ => True)
  · rintro ⟨_, _, _⟩ _; unfold sub_loop.body; simp only [u64_wrap_sub, bind_tc_ok]; step*
  · trivial
@[scoped step] theorem sub_total (x y m : U) : sub x y m ⦃ fun _ => True ⦄ := by unfold sub; step*
@[local step] theorem reduce_total (x : U) (top : Std.U32) (c : U) : reduce x top c ⦃ fun _ => True ⦄ := by unfold reduce; step*
@[local step] theorem add_mod_total (x y c : U) : add_mod x y c ⦃ fun _ => True ⦄ := by unfold add_mod; step*
@[local step] private theorem mac_seed_total (seed : U) (t : Wide) : mac_loop0 seed t 0#usize ⦃ fun _ => True ⦄ := by
  unfold mac_loop0
  apply loop.spec_decr_nat (measure := fun (_, i) => 8 - i.val) (inv := fun _ => True)
  · rintro ⟨_, _⟩ _; unfold mac_loop0.body; step*
  · trivial
@[local step] private theorem mac_inner_total (a b : U) (t : Wide) (i : Std.Usize) (hi : i.val < 8) :
    mac_loop1_loop0 a b t i 0#u32 0#usize ⦃ fun _ => True ⦄ := by
  unfold mac_loop1_loop0
  apply loop.spec_decr_nat (measure := fun (_, _, j) => 8 - j.val) (inv := fun _ => True)
  · rintro ⟨_, _, _⟩ _; unfold mac_loop1_loop0.body; step*
  · trivial
@[local step] private theorem mac_rows_total (a b : U) (rows : Std.Usize) (t : Wide) :
    mac_loop1 a b rows t 0#usize ⦃ fun _ => True ⦄ := by
  unfold mac_loop1
  apply loop.spec_decr_nat (measure := fun (_, i) => 8 - i.val) (inv := fun _ => True)
  · rintro ⟨_, _⟩ _; unfold mac_loop1.body; step*
  · trivial
@[local step] theorem mac_total (seed a b : U) (rows : Std.Usize) : mac seed a b rows ⦃ fun _ => True ⦄ := by unfold mac; step*
@[scoped step] theorem mul_wide_total (x y : U) : mul_wide x y ⦃ fun _ => True ⦄ := mac_total _ _ _ _
@[local step] theorem lo_total (t : Wide) : lo t ⦃ fun _ => True ⦄ := by unfold lo; step*
@[local step] theorem hi_total (t : Wide) : hi t ⦃ fun _ => True ⦄ := by unfold hi; step*
@[local step] theorem mul_mod_total (x y c : U) (rows : Std.Usize) : mul_mod x y c rows ⦃ fun _ => True ⦄ := by unfold mul_mod; step*
@[local step] theorem pow_mod_total (x exp c : U) (rows : Std.Usize) : pow_mod x exp c rows ⦃ fun _ => True ⦄ := by
  unfold pow_mod pow_mod_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => i.val) (inv := fun (_, i) => i.val ≤ 256)
  · rintro ⟨_, _⟩ _; unfold pow_mod_loop.body; step*
  · decide

@[scoped step] theorem fe_normalize_total (x : U) : fe_normalize x ⦃ fun _ => True ⦄ := reduce_total x 0#u32 CP
@[scoped step] theorem fe_negate_total (x : U) : fe_negate x ⦃ fun _ => True ⦄ := by unfold fe_negate; step*
@[scoped step] theorem fe_add_total (x y : U) : fe_add x y ⦃ fun _ => True ⦄ := add_mod_total x y CP
@[scoped step] theorem fe_multiply_total (x y : U) : fe_multiply x y ⦃ fun _ => True ⦄ := mul_mod_total x y CP 2#usize
@[scoped step] theorem fe_square_total (x : U) : fe_square x ⦃ fun _ => True ⦄ := fe_multiply_total x x
@[scoped step] theorem fe_multiply_beta_total (x : U) : fe_multiply_beta x ⦃ fun _ => True ⦄ := fe_multiply_total x BETA
@[scoped step] theorem fe_invert_total (x : U) : fe_invert x ⦃ fun _ => True ⦄ := pow_mod_total x P_MINUS_TWO CP 2#usize
@[local step] theorem fe_is_zero_total (x : U) : fe_is_zero x ⦃ fun _ => True ⦄ := by unfold fe_is_zero; step*
@[scoped step] theorem root_power_total (x : U) : root_power x ⦃ fun _ => True ⦄ := pow_mod_total x SQRT_EXP CP 2#usize
@[scoped step] theorem fe_square_root_total (x : U) : fe_square_root x ⦃ fun _ => True ⦄ := by unfold fe_square_root; step*
@[scoped step] theorem fe_is_odd_total (x : U) : fe_is_odd x ⦃ fun _ => True ⦄ := by unfold fe_is_odd; step*
@[scoped step] theorem scalar_normalize_total (x : U) : scalar_normalize x ⦃ fun _ => True ⦄ := reduce_total x 0#u32 CN
@[scoped step] theorem scalar_negate_total (x : U) : scalar_negate x ⦃ fun _ => True ⦄ := by unfold scalar_negate; step*
@[scoped step] theorem scalar_add_total (x y : U) : scalar_add x y ⦃ fun _ => True ⦄ := add_mod_total x y CN
@[scoped step] theorem scalar_multiply_total (x y : U) : scalar_multiply x y ⦃ fun _ => True ⦄ := mul_mod_total x y CN 5#usize
@[local step] theorem scalar_square_total (x : U) : scalar_square x ⦃ fun _ => True ⦄ := scalar_multiply_total x x
@[scoped step] theorem scalar_multiply_lambda_total (x : U) : scalar_multiply_lambda x ⦃ fun _ => True ⦄ := scalar_multiply_total x LAMBDA
@[local step] theorem scalar_invert_total (x : U) : scalar_invert x ⦃ fun _ => True ⦄ := pow_mod_total x N_MINUS_TWO CN 5#usize
@[local step] theorem scalar_is_zero_total (x : U) : scalar_is_zero x ⦃ fun _ => True ⦄ := by unfold scalar_is_zero; step*

@[scoped step] theorem write_bit_wp (c : Slice Std.U8) (w : Std.U32) (b : Std.U8) :
    jets.write_bit c w b ⦃ fun _ => True ⦄ := WP.exists_imp_spec (let ⟨_, _, h⟩ := write_bit_total c w b; ⟨_, h, trivial⟩)
@[scoped step] theorem write_word_wp (c : Slice Std.U8) (w : Std.U32) (x : U) :
    jets.write_u32s_8 c w x ⦃ fun _ => True ⦄ := WP.exists_imp_spec (let ⟨_, _, h⟩ := write_u32s_8_total c w x; ⟨_, h, trivial⟩)
@[scoped step] theorem read_word_wp (c : Slice Std.U8) (r : Std.U32) :
    jets.read_u32s_8 c r ⦃ fun _ => True ⦄ := WP.exists_imp_spec (let ⟨_, h⟩ := read_u32s_8_total c r; ⟨_, h, trivial⟩)
@[local step] theorem write_result_total op (x y : U) c w : write_result op x y c w ⦃ fun _ => True ⦄ := by unfold write_result; step*

theorem exec_secp_total (op : jets.catalog.SecpOp) (bits : Std.U32) (cells : Slice Std.U8)
    (r w : Std.U32) : ∃ p, exec_secp op bits cells r w = ok p :=
  let ⟨_, he, _⟩ := WP.spec_imp_exists (show exec_secp op bits cells r w ⦃ fun _ => True ⦄ by unfold exec_secp; step*); ⟨_, he⟩

end Arith

section Curve

open jets.secp256k1_curve

private abbrev LimbArray := Array Std.U32 8#usize
private abbrev Point := LimbArray × LimbArray
private abbrev Table := Array Point 8#usize
private abbrev Digit := Std.U16 × Bool
private abbrev Digits := Array Digit 129#usize
private abbrev Block := Array Std.U8 64#usize

local macro "curve_steps" : tactic =>
  `(tactic| (step* <;> repeat' (
    (first | split | casesm Jacobian, Prod _ _) <;>
    (try simp only [bind_tc_ok, uncurry]) <;> step*)))

local macro "curve_total " n:ident xs:ident* " => " fn:ident : command =>
  `(@[local step] theorem $n $xs* : $fn $xs* ⦃ fun _ => True ⦄ := by unfold $fn; curve_steps)

theorem jacobian_clone_total (a : Jacobian) : Jacobian.Insts.CoreCloneClone.clone a = ok a := rfl
theorem curve_op_clone_total (op : jets.catalog.CurveOp) : jets.catalog.CurveOp.Insts.CoreCloneClone.clone op = ok op := rfl

curve_total cube_total x => cube
curve_total on_curve_total a => on_curve
curve_total decompress_total o x => decompress
curve_total negate_total p => negate
curve_total scale_xy_total p c => scale_xy
curve_total normalize_total a => jets.secp256k1_curve.normalize
curve_total double_total a => double
curve_total add_ex_total a b => add_ex
curve_total mixed_add_total a b => mixed_add
curve_total equiv_total a b => equiv
curve_total rounded_product_total k g => rounded_product
curve_total split_lambda_total k => split_lambda

@[local step] private theorem wnaf_loop_total (gen sign : Bool) (s : LimbArray)
    (radix : Std.U32) (out : Digits) (hr : 0 < radix.val) :
    wnaf_loop gen sign s radix out 0#u32 0#usize ⦃ fun _ => True ⦄ := by
  unfold wnaf_loop
  apply loop.spec_decr_nat (measure := fun (_, _, i) => 129 - i.val) (inv := fun _ => True)
  · rintro ⟨_, _, _⟩ _; unfold wnaf_loop.body; simp only [u32_wrap_add, u32_wrap_sub, bind_tc_ok]; curve_steps <;> scalar_tac
  · trivial
curve_total wnaf_total k gen => wnaf

@[local step] private theorem odd_multiples_loop0_total (d p : Point) (z : LimbArray)
    (t : Table) (rs : Array LimbArray 8#usize) :
    odd_multiples_loop0 d p z t rs 1#usize ⦃ fun _ => True ⦄ := by
  unfold odd_multiples_loop0
  apply loop.spec_decr_nat (measure := fun (_, _, _, _, i) => 8 - i.val) (inv := fun _ => True)
  · rintro ⟨_, _, _, _, _⟩ _; unfold odd_multiples_loop0.body; curve_steps
  · trivial
@[local step] private theorem odd_multiples_loop1_total (t : Table)
    (rs : Array LimbArray 8#usize) (c : LimbArray) :
    odd_multiples_loop1 t rs c 7#usize ⦃ fun _ => True ⦄ := by
  unfold odd_multiples_loop1
  apply loop.spec_decr_nat (measure := fun (_, _, i) => i.val) (inv := fun (_, _, i) => i.val < 8)
  · rintro ⟨_, _, _⟩ _; unfold odd_multiples_loop1.body; step*
  · dsimp only; decide
curve_total odd_multiples_total a => odd_multiples
curve_total add_digit_total r d t lam => add_digit

@[local step] private theorem add_generator_loop_total (m : Std.U16) (p : Point) (q : Jacobian) :
    add_generator_loop m p q 14#u32 ⦃ fun _ => True ⦄ := by
  unfold add_generator_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => i.val) (inv := fun (_, i) => i.val ≤ 14)
  · rintro ⟨_, _⟩ _; unfold add_generator_loop.body; step*
  · dsimp only; decide
curve_total add_generator_total r d p z => add_generator

@[local step] private theorem ecmult_loop_total (t : Table) (z : LimbArray)
    (a b g h : Digits) (r : Jacobian) :
    ecmult_loop t z a b g h r 129#usize ⦃ fun _ => True ⦄ := by
  unfold ecmult_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => i.val) (inv := fun (_, i) => i.val ≤ 129)
  · rintro ⟨_, _⟩ _; unfold ecmult_loop.body; step*
  · dsimp only; decide
curve_total ecmult_total k a g => ecmult
curve_total linear_verify_total k a g b => linear_verify

@[local step] private theorem finalize_wp (s : LimbArray) (b : Block) (n : Std.U64) :
    sha256.finalize s b n ⦃ fun _ => True ⦄ := WP.exists_imp_spec (let ⟨_, h⟩ := finalize_total s b n; ⟨_, h, trivial⟩)
@[local step] private theorem tag_wp (tag : Slice Std.U8) :
    sha256.bip340_tag tag ⦃ fun _ => True ⦄ := WP.exists_imp_spec (let ⟨_, h, _⟩ := bip340_tag_refines tag; ⟨_, h, trivial⟩)

curve_total bytes_total x => bytes
curve_total swu_total t => swu
curve_total map_hashes_total a b => map_hashes

@[local step] private theorem generation_hash_loop0_total (p : Array Std.U8 16#usize) (b : Block) :
    generation_hash_loop0 p b 0#usize ⦃ fun _ => True ⦄ := by
  unfold generation_hash_loop0
  apply loop.spec_decr_nat (measure := fun (_, i) => 16 - i.val) (inv := fun _ => True)
  · rintro ⟨_, _⟩ _; unfold generation_hash_loop0.body; step*
  · trivial
@[local step] private theorem generation_hash_loop1_total (k : Array Std.U8 32#usize) (b : Block) :
    generation_hash_loop1 k b 0#usize ⦃ fun _ => True ⦄ := by
  unfold generation_hash_loop1
  apply loop.spec_decr_nat (measure := fun (_, i) => 32 - i.val) (inv := fun _ => True)
  · rintro ⟨_, _⟩ _; unfold generation_hash_loop1.body; step*
  · trivial
curve_total generation_hash_total p k => generation_hash
curve_total hash_to_curve_total k => hash_to_curve

@[local step] private theorem challenge_loop_total (m : Array Std.U8 32#usize) (b : Block) :
    challenge_loop m b 0#usize ⦃ fun _ => True ⦄ := by
  unfold challenge_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => 32 - i.val) (inv := fun _ => True)
  · rintro ⟨_, _⟩ _; unfold challenge_loop.body; step*
  · trivial
curve_total challenge_total r pk m => challenge
curve_total signature_hash_total m => signature_hash
curve_total bip_0340_verify_total pk m r s => bip_0340_verify

@[local step] private theorem read_bit_wp (c : Slice Std.U8) (r : Std.U32) :
    jets.read_bit c r ⦃ fun _ => True ⦄ := WP.exists_imp_spec (let ⟨_, h⟩ := read_bit_total c r; ⟨_, h, trivial⟩)
set_option maxRecDepth 2048 in
@[local step] private theorem read_block_wp (c : Slice Std.U8) (r : Std.U32) :
    jets.read_bytes_64 c r ⦃ fun _ => True ⦄ := WP.exists_imp_spec (let ⟨_, h⟩ := read_bytes_64_total c r; ⟨_, h, trivial⟩)

curve_total raw_total c r => raw
curve_total field_total c r => field
curve_total affine_total c r => affine
curve_total jacobian_total c r => jacobian
curve_total compressed_total c r => compressed
curve_total write_affine_total c w a => write_affine
curve_total write_optional_total c w a => write_optional
curve_total write_jacobian_total c w a => write_jacobian
curve_total verify_total b => verify

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem exec_curve_total (cells : Slice Std.U8) (r w : Std.U32) (op : jets.catalog.CurveOp) :
    ∃ p, exec_curve op cells r w = ok p :=
  let ⟨_, he, _⟩ := WP.spec_imp_exists (show exec_curve op cells r w ⦃ fun _ => True ⦄ by unfold exec_curve; curve_steps); ⟨_, he⟩

end Curve

end SimplicityCore.Verification.Jets.Secp
