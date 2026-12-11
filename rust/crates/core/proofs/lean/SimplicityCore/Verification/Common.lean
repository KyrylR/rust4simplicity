/- Shared facts about extracted scalar arithmetic, storage and discriminants. -/
import SimplicityCore.Extraction

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace SimplicityCore.Verification.Common

open simplicity_core

theorem u32_max_eq : U32.max = 4294967295 := by simp [U32.max, U32.numBits]

theorem u32_val_le_max (x : Std.U32) : x.val ≤ U32.max := by
  have := x.hBounds; change x.val < 2 ^ 32 at this; rw [u32_max_eq]; omega

theorem u32_max_val : core.num.U32.MAX.val = 4294967295 := by
  unfold core.num.U32.MAX; decide

theorem u32_eq_iff (a b : Std.U32) : a = b ↔ a.val = b.val := by
  cases a; cases b; simp [UScalar.val, BitVec.toNat_eq]

theorem u8_eq_iff (a b : Std.U8) : a = b ↔ a.bv = b.bv := by
  cases a; cases b; simp

theorem slice_len_ok {α : Type} (s : Slice α) :
    core.slice.Slice.len s = ok (Slice.len s) := rfl

theorem u32_checked_add_spec (x y : Std.U32) :
    ∃ o, core.num.U32.checked_add x y = ok o ∧
      if x.val + y.val ≤ U32.max then
        ∃ w, o = core.option.Option.Some w ∧ w.val = x.val + y.val
      else
        o = core.option.Option.None := by
  unfold core.num.U32.checked_add core.num.U32.overflowing_add
    rust_primitives.arithmetic.overflowing_add_u32 UScalar.overflowing_add
  simp only [bind_tc_ok]
  have hov : BitVec.uaddOverflow x.bv y.bv = decide (2 ^ 32 ≤ x.val + y.val) := by
    simp only [BitVec.uaddOverflow, UScalar.bv_toNat]
  by_cases hle : x.val + y.val ≤ U32.max
  · have hlt : x.val + y.val < 2 ^ 32 := by rw [u32_max_eq] at hle; omega
    have hno : BitVec.uaddOverflow x.bv y.bv = false := by
      rw [hov, decide_eq_false_iff_not]; omega
    simp only [hno, ↓reduceIte, hle]
    refine ⟨core.option.Option.Some ⟨x.bv + y.bv⟩, rfl, ⟨x.bv + y.bv⟩, rfl, ?_⟩
    change (x.bv + y.bv).toNat = x.val + y.val
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt hlt
  · have hyes : BitVec.uaddOverflow x.bv y.bv = true := by
      rw [hov, decide_eq_true_eq]; rw [u32_max_eq] at hle; omega
    simp only [hyes, ↓reduceIte, hle]
    exact ⟨core.option.Option.None, rfl, rfl⟩

theorem u32_add_ok {x y : Std.U32} (h : x.val + y.val ≤ U32.max) :
    ∃ z, (x + y) = ok z ∧ z.val = x.val + y.val :=
  WP.spec_imp_exists (by step as ⟨z, hz⟩; exact hz)

theorem u32_succ_of_lt {i n : Std.U32} (h : i < n) :
    ∃ j, (i + 1#u32) = ok j ∧ j.val = i.val + 1 :=
  u32_add_ok (x := i) (y := 1#u32) (Nat.le_trans h (u32_val_le_max n))

theorem u32_sub_ok {x y : Std.U32} (h : y.val ≤ x.val) :
    ∃ z, (x - y) = ok z ∧ z.val = x.val - y.val :=
  WP.spec_imp_exists (by step as ⟨z, hz⟩; exact hz)

theorem u32_div_ok (x : Std.U32) {y : Std.U32} (hy : 0 < y.val) :
    ∃ z, (x / y) = ok z ∧ z.val = x.val / y.val :=
  WP.spec_imp_exists (by step as ⟨z, hz⟩; exact hz)

theorem u32_rem_ok (x : Std.U32) {y : Std.U32} (hy : 0 < y.val) :
    ∃ z, (x % y) = ok z ∧ z.val = x.val % y.val :=
  WP.spec_imp_exists (by step as ⟨z, hz⟩; exact hz)

theorem u64_shl_ok (x : Std.U64) (s : Std.U32) (hs : s.val < 64) :
    (x <<< s) = ok ⟨x.bv.shiftLeft s.val⟩ := by
  show UScalar.shiftLeft_UScalar _ s = _
  unfold UScalar.shiftLeft_UScalar UScalar.shiftLeft; simp [UScalarTy.numBits, hs]

theorem u64_shr_ok (x : Std.U64) (s : Std.U32) (hs : s.val < 64) :
    (x >>> s) = ok ⟨x.bv.ushiftRight s.val⟩ := by
  show UScalar.shiftRight_UScalar _ s = _
  unfold UScalar.shiftRight_UScalar UScalar.shiftRight; simp [UScalarTy.numBits, hs]

theorem u64_wrap_add (x y : Std.U64) :
    core.num.U64.wrapping_add x y = ok ⟨x.bv + y.bv⟩ := rfl

theorem u64_wrap_sub (x y : Std.U64) :
    core.num.U64.wrapping_sub x y = ok ⟨x.bv - y.bv⟩ := rfl

theorem u64_wrap_mul (x y : Std.U64) :
    core.num.U64.wrapping_mul x y = ok ⟨x.bv * y.bv⟩ := rfl

theorem u32_wrap_add (x y : Std.U32) :
    core.num.U32.wrapping_add x y = ok ⟨x.bv + y.bv⟩ := rfl

theorem u32_wrap_sub (x y : Std.U32) :
    core.num.U32.wrapping_sub x y = ok ⟨x.bv - y.bv⟩ := rfl

theorem usize_add_ok {x y : Std.Usize} (h : x.val + y.val ≤ Usize.max) :
    ∃ z, (x + y) = ok z ∧ z.val = x.val + y.val :=
  WP.spec_imp_exists (by step as ⟨z, hz⟩; exact hz)

theorem usize_succ_of_index {α : Type} (s : Slice α) (i : Std.Usize) (h : i.val < s.length) :
    ∃ j, (i + 1#usize) = ok j ∧ j.val = i.val + 1 :=
  usize_add_ok (x := i) (y := 1#usize) (Nat.le_trans h s.length_ineq)

theorem usize_small_le_max {n : Nat} (h : n ≤ 4294967295) : n ≤ Usize.max := by
  rcases Usize.bounds_eq with h1 | h1 <;> rw [h1]
  · rw [u32_max_eq]; exact h
  · have : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
    rw [this]; omega

theorem array_index_eq {α : Type} {n : Std.Usize} (a : Array α n) (i : Std.Usize)
    (hi : i.val < n.val) :
    Array.index_usize a i = ok (a.val[i.val]'(by rw [Array.length_eq]; exact hi)) := by
  have hlt : i.val < a.val.length := by rw [Array.length_eq]; exact hi
  simp only [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hlt]

theorem array_update_eq {α : Type} {n : Std.Usize} (a : Array α n) (i : Std.Usize)
    (x : α) (hi : i.val < n.val) :
    Array.update a i x = ok (a.set i x) := by
  have hlt : i.val < a.val.length := by rw [Array.length_eq]; exact hi
  simp only [Array.update, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hlt]; rfl

theorem slice_index_usize_ok {α : Type} (s : Slice α) (i : Std.Usize)
    (h : i.val < s.length) :
    Slice.index_usize s i = ok (s.val[i.val]'h) := by
  simp [Slice.index_usize, List.getElem?_eq_getElem h]

theorem slice_index_eq {α : Type} (s : Slice α) {i : Std.Usize} {k : Nat}
    (hi : i.val = k) (h : k < s.length) :
    Slice.index_usize s i = ok (s.val[k]'h) := by
  subst k; exact slice_index_usize_ok s i h

theorem slice_update_ok {α : Type} (s : Slice α) (i : Std.Usize) (v : α)
    (h : i.val < s.length) :
    Slice.update s i v = ok (s.set i v) := by
  simp only [Slice.update, List.getElem?_eq_getElem h, Slice.set, Slice.setAtNat]

theorem ty_unit_val : types.TY_UNIT.val = 0 := by unfold types.TY_UNIT; decide
theorem ty_sum_val : types.TY_SUM.val = 1 := by unfold types.TY_SUM; decide
theorem ty_prod_val : types.TY_PROD.val = 2 := by unfold types.TY_PROD; decide
theorem ty_unit_ne_sum : types.TY_UNIT ≠ types.TY_SUM := by
  intro h; have := congrArg UScalar.val h; rw [ty_unit_val, ty_sum_val] at this; omega

theorem ty_unit_ne_prod : types.TY_UNIT ≠ types.TY_PROD := by
  intro h; have := congrArg UScalar.val h; rw [ty_unit_val, ty_prod_val] at this; omega

theorem ty_sum_ne_prod : types.TY_SUM ≠ types.TY_PROD := by
  intro h; have := congrArg UScalar.val h; rw [ty_sum_val, ty_prod_val] at this; omega

theorem op_iden_val : node.OP_IDEN.val = 0 := by unfold node.OP_IDEN; decide
theorem op_unit_val : node.OP_UNIT.val = 1 := by unfold node.OP_UNIT; decide
theorem op_injl_val : node.OP_INJL.val = 2 := by unfold node.OP_INJL; decide
theorem op_injr_val : node.OP_INJR.val = 3 := by unfold node.OP_INJR; decide
theorem op_take_val : node.OP_TAKE.val = 4 := by unfold node.OP_TAKE; decide
theorem op_drop_val : node.OP_DROP.val = 5 := by unfold node.OP_DROP; decide
theorem op_comp_val : node.OP_COMP.val = 6 := by unfold node.OP_COMP; decide
theorem op_case_val : node.OP_CASE.val = 7 := by unfold node.OP_CASE; decide
theorem op_assertl_val : node.OP_ASSERTL.val = 8 := by unfold node.OP_ASSERTL; decide
theorem op_assertr_val : node.OP_ASSERTR.val = 9 := by unfold node.OP_ASSERTR; decide
theorem op_pair_val : node.OP_PAIR.val = 10 := by unfold node.OP_PAIR; decide
theorem op_disconnect_val : node.OP_DISCONNECT.val = 11 := by
  unfold node.OP_DISCONNECT; decide
theorem op_witness_val : node.OP_WITNESS.val = 12 := by unfold node.OP_WITNESS; decide
theorem op_fail_val : node.OP_FAIL.val = 13 := by unfold node.OP_FAIL; decide
theorem op_word_val : node.OP_WORD.val = 14 := by unfold node.OP_WORD; decide
theorem op_jet_val : node.OP_JET.val = 15 := by unfold node.OP_JET; decide

end SimplicityCore.Verification.Common
