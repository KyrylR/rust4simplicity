/- Panic freedom of the shared secp256k1 arithmetic and its frame adapters. -/
import SimplicityCore.Verification.JetsCells

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common

namespace SimplicityCore.Verification.Jets.Secp

open simplicity_core jets.secp256k1_arith

private abbrev U := Array Std.U32 8#usize
private abbrev Wide := Array Std.U32 16#usize

@[scoped step] theorem reverse_words_total (x : U) : reverse_words x ⦃ fun _ => True ⦄ := by
  unfold reverse_words
  step*

@[local step] theorem pick_total (bit : Std.U32) (x y : U) :
    pick bit x y ⦃ fun _ => True ⦄ := by
  unfold pick
  rw [u32_wrap_sub, bind_tc_ok]
  unfold pick_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => 8 - i.val) (inv := fun _ => True)
  · rintro ⟨out, i⟩ _
    unfold pick_loop.body
    step*
  · trivial

@[local step] theorem add_total (x y : U) : add x y ⦃ fun _ => True ⦄ := by
  unfold add add_loop
  apply loop.spec_decr_nat (measure := fun (_, _, i) => 8 - i.val) (inv := fun _ => True)
  · rintro ⟨out, carry, i⟩ _
    unfold add_loop.body
    step*
  · trivial

@[local step] private theorem equal_loop_total (x y : U) :
    equal_loop x y 0#u32 0#usize ⦃ fun _ => True ⦄ := by
  unfold equal_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => 8 - i.val) (inv := fun _ => True)
  · rintro ⟨diff, i⟩ _
    unfold equal_loop.body
    step*
  · trivial

@[scoped step] theorem equal_total (x y : U) : equal x y ⦃ fun _ => True ⦄ := by
  unfold equal
  step*

@[local step] private theorem sub_loop_total (x y : U) :
    sub_loop x y ZERO 0#u32 0#usize ⦃ fun _ => True ⦄ := by
  unfold sub_loop
  apply loop.spec_decr_nat (measure := fun (_, _, i) => 8 - i.val) (inv := fun _ => True)
  · rintro ⟨out, borrow, i⟩ _
    unfold sub_loop.body
    simp only [u64_wrap_sub, bind_tc_ok]
    step*
  · trivial

@[scoped step] theorem sub_total (x y m : U) : sub x y m ⦃ fun _ => True ⦄ := by
  unfold sub
  step*

@[local step] theorem reduce_total (x : U) (top : Std.U32) (c : U) :
    reduce x top c ⦃ fun _ => True ⦄ := by
  unfold reduce
  step*

@[local step] theorem add_mod_total (x y c : U) : add_mod x y c ⦃ fun _ => True ⦄ := by
  unfold add_mod
  step*

@[local step] private theorem mac_seed_total (seed : U) (t : Wide) :
    mac_loop0 seed t 0#usize ⦃ fun _ => True ⦄ := by
  unfold mac_loop0
  apply loop.spec_decr_nat (measure := fun (_, i) => 8 - i.val) (inv := fun _ => True)
  · rintro ⟨out, i⟩ _
    unfold mac_loop0.body
    step*
  · trivial

-- The row index bounds both the multiplier lookup and the carry slot.
-- The U32 column and carry bounds suffice even for the maximal U64 sum.
@[local step] private theorem mac_inner_total (a b : U) (t : Wide) (i : Std.Usize) (hi : i.val < 8) :
    mac_loop1_loop0 a b t i 0#u32 0#usize ⦃ fun _ => True ⦄ := by
  unfold mac_loop1_loop0
  apply loop.spec_decr_nat (measure := fun (_, _, j) => 8 - j.val) (inv := fun _ => True)
  · rintro ⟨out, carry, j⟩ _
    unfold mac_loop1_loop0.body
    step*
  · trivial

@[local step] private theorem mac_rows_total (a b : U) (rows : Std.Usize) (t : Wide) :
    mac_loop1 a b rows t 0#usize ⦃ fun _ => True ⦄ := by
  unfold mac_loop1
  apply loop.spec_decr_nat (measure := fun (_, i) => 8 - i.val) (inv := fun _ => True)
  · rintro ⟨out, i⟩ _
    unfold mac_loop1.body
    step*
  · trivial

@[local step] theorem mac_total (seed a b : U) (rows : Std.Usize) :
    mac seed a b rows ⦃ fun _ => True ⦄ := by
  unfold mac
  step*

@[scoped step] theorem mul_wide_total (x y : U) : mul_wide x y ⦃ fun _ => True ⦄ :=
  mac_total _ _ _ _

@[local step] theorem lo_total (t : Wide) : lo t ⦃ fun _ => True ⦄ := by
  unfold lo
  step*

@[local step] theorem hi_total (t : Wide) : hi t ⦃ fun _ => True ⦄ := by
  unfold hi
  step*

@[local step] theorem mul_mod_total (x y c : U) (rows : Std.Usize) :
    mul_mod x y c rows ⦃ fun _ => True ⦄ := by
  unfold mul_mod
  step*

@[local step] theorem pow_mod_total (x exp c : U) (rows : Std.Usize) :
    pow_mod x exp c rows ⦃ fun _ => True ⦄ := by
  unfold pow_mod pow_mod_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => i.val) (inv := fun (_, i) => i.val ≤ 256)
  · rintro ⟨r, i⟩ hi
    unfold pow_mod_loop.body
    step*
  · decide

/-! ### Canonical field and scalar operations -/

@[scoped step] theorem fe_normalize_total (x : U) :
    fe_normalize x ⦃ fun _ => True ⦄ :=
  reduce_total x 0#u32 CP

@[scoped step] theorem fe_negate_total (x : U) :
    fe_negate x ⦃ fun _ => True ⦄ := by
  unfold fe_negate
  step*

@[scoped step] theorem fe_add_total (x y : U) :
    fe_add x y ⦃ fun _ => True ⦄ :=
  add_mod_total x y CP

@[scoped step] theorem fe_multiply_total (x y : U) :
    fe_multiply x y ⦃ fun _ => True ⦄ :=
  mul_mod_total x y CP 2#usize

@[scoped step] theorem fe_square_total (x : U) :
    fe_square x ⦃ fun _ => True ⦄ :=
  fe_multiply_total x x

@[scoped step] theorem fe_multiply_beta_total (x : U) :
    fe_multiply_beta x ⦃ fun _ => True ⦄ :=
  fe_multiply_total x BETA

@[scoped step] theorem fe_invert_total (x : U) :
    fe_invert x ⦃ fun _ => True ⦄ :=
  pow_mod_total x P_MINUS_TWO CP 2#usize

@[local step] theorem fe_is_zero_total (x : U) :
    fe_is_zero x ⦃ fun _ => True ⦄ := by
  unfold fe_is_zero
  step*

@[scoped step] theorem root_power_total (x : U) :
    root_power x ⦃ fun _ => True ⦄ :=
  pow_mod_total x SQRT_EXP CP 2#usize

@[scoped step] theorem fe_square_root_total (x : U) :
    fe_square_root x ⦃ fun _ => True ⦄ := by
  unfold fe_square_root
  step*

@[scoped step] theorem fe_is_odd_total (x : U) :
    fe_is_odd x ⦃ fun _ => True ⦄ := by
  unfold fe_is_odd
  step*

@[scoped step] theorem scalar_normalize_total (x : U) :
    scalar_normalize x ⦃ fun _ => True ⦄ :=
  reduce_total x 0#u32 CN

@[scoped step] theorem scalar_negate_total (x : U) :
    scalar_negate x ⦃ fun _ => True ⦄ := by
  unfold scalar_negate
  step*

@[scoped step] theorem scalar_add_total (x y : U) :
    scalar_add x y ⦃ fun _ => True ⦄ :=
  add_mod_total x y CN

@[scoped step] theorem scalar_multiply_total (x y : U) :
    scalar_multiply x y ⦃ fun _ => True ⦄ :=
  mul_mod_total x y CN 5#usize

@[local step] theorem scalar_square_total (x : U) :
    scalar_square x ⦃ fun _ => True ⦄ :=
  scalar_multiply_total x x

@[scoped step] theorem scalar_multiply_lambda_total (x : U) :
    scalar_multiply_lambda x ⦃ fun _ => True ⦄ :=
  scalar_multiply_total x LAMBDA

@[local step] theorem scalar_invert_total (x : U) :
    scalar_invert x ⦃ fun _ => True ⦄ :=
  pow_mod_total x N_MINUS_TWO CN 5#usize

@[local step] theorem scalar_is_zero_total (x : U) :
    scalar_is_zero x ⦃ fun _ => True ⦄ := by
  unfold scalar_is_zero
  step*

/-! ### Frame adapters, including malformed ranges -/

@[scoped step] theorem write_bit_wp (cells : Slice Std.U8) (w : Std.U32) (b : Std.U8) :
    jets.write_bit cells w b ⦃ fun _ => True ⦄ :=
  WP.exists_imp_spec (let ⟨_, _, h⟩ := write_bit_total cells w b; ⟨_, h, trivial⟩)

@[scoped step] theorem write_word_wp (cells : Slice Std.U8) (w : Std.U32) (x : U) :
    jets.write_u32s_8 cells w x ⦃ fun _ => True ⦄ :=
  WP.exists_imp_spec (let ⟨_, _, h⟩ := write_u32s_8_total cells w x; ⟨_, h, trivial⟩)

@[scoped step] theorem read_word_wp (cells : Slice Std.U8) (r : Std.U32) :
    jets.read_u32s_8 cells r ⦃ fun _ => True ⦄ :=
  WP.exists_imp_spec (let ⟨_, h⟩ := read_u32s_8_total cells r; ⟨_, h, trivial⟩)

@[local step] theorem write_result_total (op : jets.catalog.SecpOp) (x y : U)
    (cells : Slice Std.U8) (w : Std.U32) :
    write_result op x y cells w ⦃ fun _ => True ⦄ := by
  unfold write_result
  step*

theorem exec_secp_total (op : jets.catalog.SecpOp) (bits : Std.U32) (cells : Slice Std.U8)
    (r w : Std.U32) : ∃ p, exec_secp op bits cells r w = ok p := by
  have h : exec_secp op bits cells r w ⦃ fun _ => True ⦄ := by
    unfold exec_secp
    step*
  obtain ⟨_, he, _⟩ := WP.spec_imp_exists h
  exact ⟨_, he⟩

end SimplicityCore.Verification.Jets.Secp
