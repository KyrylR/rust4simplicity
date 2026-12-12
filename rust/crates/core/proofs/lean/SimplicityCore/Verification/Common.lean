/- Shared totality foundation, `WP`/`IsOk`/`sbind` combinators, scalar arithmetic,
storage indexing, and discriminant facts for Track A verification. -/
import SimplicityCore.Extraction

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace SimplicityCore.Verification.Common

open simplicity_core

/-! ### Shared totality and monadic stepping foundation -/

theorem wp_of_ok {α : Type} {m : RustM α} {x : α} (h : m = ok x) : m ⦃ fun _ => True ⦄ :=
  WP.exists_imp_spec ⟨x, h, trivial⟩

theorem wp_of_exists {α : Type} {m : RustM α} (h : ∃ x, m = ok x) : m ⦃ fun _ => True ⦄ :=
  let ⟨_, hx⟩ := h; wp_of_ok hx

theorem wp_of_exists2 {α β : Type} {m : RustM (α × β)} (h : ∃ a b, m = ok (a, b)) :
    m ⦃ fun _ => True ⦄ :=
  let ⟨_, _, hx⟩ := h; wp_of_ok hx

theorem exists_of_wp {α : Type} {m : RustM α} (h : m ⦃ fun _ => True ⦄) : ∃ x, m = ok x :=
  let ⟨_, hx, _⟩ := WP.spec_imp_exists h; ⟨_, hx⟩

theorem exists2_of_wp {α β : Type} {m : RustM (α × β)} (h : m ⦃ fun _ => True ⦄) :
    ∃ a b, m = ok (a, b) :=
  let ⟨⟨_, _⟩, hx, _⟩ := WP.spec_imp_exists h; ⟨_, _, hx⟩

/-- Forget intermediate values at a bind; checked Rust `Err` values are ordinary continuations. -/
theorem bind_total {α β : Type} {m : RustM α} {k : α → RustM β} {Q : WP.Post β}
    (h : m ⦃ fun _ => True ⦄) (next : ∀ x, k x ⦃ Q ⦄) :
    (m >>= k) ⦃ Q ⦄ := by
  obtain ⟨x, hx, _⟩ := WP.spec_imp_exists h
  rw [hx, bind_tc_ok]; exact next x

theorem branch {α : Type} {Q : WP.Post α} {c : Prop} [Decidable c] {l r : RustM α}
    (yes : c → l ⦃ Q ⦄) (no : ¬ c → r ⦃ Q ⦄) :
    (if c then l else r) ⦃ Q ⦄ := by
  split <;> simp_all

theorem bind_success {α β : Type} {m : RustM α} {k : α → RustM β} {y : β}
    (h : (m >>= k) = ok y) : ∃ x, m = ok x ∧ k x = ok y := by
  cases m with
  | ok x => exact ⟨x, rfl, h⟩
  | fail | div => cases h

theorem guard_passed {α : Type} {c : Prop} [Decidable c] {x y z : α}
    (h : (if c then x else y) = z) (ne : x ≠ z) : ¬ c ∧ y = z := by
  split at h <;> first | exact (ne h).elim | exact ⟨by assumption, h⟩

abbrev IsOk {α : Type} (m : RustM α) : Prop := ∃ x, m = ok x

theorem isOk_bind {α β : Type} {m : RustM α} {f : α → RustM β}
    (hm : IsOk m) (hf : ∀ x, IsOk (f x)) : IsOk (m >>= f) := by
  rcases hm with ⟨x, hx⟩
  rw [hx, bind_tc_ok]
  exact hf x

theorem isOk_ite {α : Type} {c : Prop} [Decidable c] {a b : RustM α}
    (ha : c → IsOk a) (hb : ¬ c → IsOk b) : IsOk (if c then a else b) := by
  by_cases h : c <;> simp [h, ha, hb]

theorem isOk_ite_l {α : Type} {c : Prop} [Decidable c] {x : α} {b : RustM α}
    (hb : ¬ c → IsOk b) : IsOk (if c then ok x else b) :=
  isOk_ite (fun _ => ⟨x, rfl⟩) hb

theorem isOk_ite_r {α : Type} {c : Prop} [Decidable c] {a : RustM α} {x : α}
    (ha : c → IsOk a) : IsOk (if c then a else ok x) :=
  isOk_ite ha (fun _ => ⟨x, rfl⟩)

theorem isOk_of_spec {α : Type} {m : RustM α} {p : α → Prop}
    (h : ∃ x, m = ok x ∧ p x) : IsOk m :=
  let ⟨x, hx, _⟩ := h; ⟨x, hx⟩

/-- Apply `WP.spec_bind` to a refinement hypothesis and introduce the bound value and postcondition. -/
macro "sbind " h:term " => " x:rcasesPat hx:rcasesPat : tactic =>
  `(tactic| (apply WP.spec_bind ($h); rintro $x $hx))

/-! ### Shared slice/array abbreviations and scalar helpers -/

abbrev Digest := Array Std.U8 32#usize
abbrev Digests := Slice Digest
abbrev Order := Slice Std.U32
abbrev Wire := Slice codec.WireNode
abbrev Roots := Slice node.NodeRoots

def u32 (n : Nat) : Std.U32 := ⟨BitVec.ofNat 32 n⟩
def u64 (n : Nat) : Std.U64 := ⟨BitVec.ofNat 64 n⟩

theorem val32 {n : Nat} (h : n < 2^32) : (u32 n).val = n := Nat.mod_eq_of_lt h
theorem val64 {n : Nat} (h : n < 2^64) : (u64 n).val = n := Nat.mod_eq_of_lt h

theorem eq32 {x : Std.U32} {n : Nat} (h : x.val = n) : x = u32 n := by
  subst n; exact UScalar.eq_of_val_eq (val32 x.hBounds).symm

theorem positive32 {n : Nat} (h : n + 1 < 2^32) : u32 (n + 1) > 0#u32 := by
  change 0 < (u32 _).val
  rw [val32 h]
  omega

theorem masked_lt (x : Std.U32) (m : Std.U32) : (x &&& m).val ≤ m.val := by
  change (x.bv &&& m.bv).toNat ≤ m.bv.toNat
  rw [BitVec.toNat_and]; exact Nat.and_le_right

theorem and31 {x : Std.U32} (h : x.val < 32) : x &&& 31#u32 = x :=
  UScalar.eq_of_val_eq (by rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 5) h)

theorem u32_max_eq : U32.max = 4294967295 := by simp [U32.max, U32.numBits]

theorem u32_val_le_max (x : Std.U32) : x.val ≤ U32.max := by
  rw [u32_max_eq]
  exact Nat.le_of_lt_succ x.hBounds

theorem u32_max_val : core.num.U32.MAX.val = 4294967295 := by
  unfold core.num.U32.MAX; decide

theorem u32_eq_iff (a b : Std.U32) : a = b ↔ a.val = b.val := by
  cases a
  cases b
  simp [UScalar.val, BitVec.toNat_eq]

theorem u8_eq_iff (a b : Std.U8) : a = b ↔ a.bv = b.bv := by
  cases a
  cases b
  simp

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
      rw [hov, decide_eq_true_eq]
      rw [u32_max_eq] at hle
      omega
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

theorem u32_wrap_mul (x y : Std.U32) :
    core.num.U32.wrapping_mul x y = ok ⟨x.bv * y.bv⟩ := rfl

theorem u32_shr_ok (x s : Std.U32) (hs : s.val < 32) :
    (x >>> s) = ok ⟨x.bv.ushiftRight s.val⟩ := by
  show UScalar.shiftRight_UScalar _ s = _
  unfold UScalar.shiftRight_UScalar UScalar.shiftRight; simp [UScalarTy.numBits, hs]

theorem shl32 (x s : Std.U32) (h : s.val < 32) : (x <<< s) = ok ⟨x.bv.shiftLeft s.val⟩ := by
  show UScalar.shiftLeft_UScalar _ _ = _
  unfold UScalar.shiftLeft_UScalar UScalar.shiftLeft; simp [UScalarTy.numBits, h]

theorem shr32 {x k : Std.U32} (h : k.val < 32) : (x >>> k) = ok (u32 (x.val >>> k.val)) := by
  rw [u32_shr_ok x k h,
    eq32 (x := ⟨x.bv.ushiftRight k.val⟩) (n := x.val >>> k.val) (BitVec.toNat_ushiftRight ..)]

theorem dec32 {n : Nat} (h' : n + 1 < 2^32) : (u32 (n + 1) - 1#u32) = ok (u32 n) := by
  obtain ⟨x, hx, hv⟩ := u32_sub_ok (x := u32 (n + 1)) (y := 1#u32)
    (by rw [val32 h']; exact Nat.le_add_left _ _)
  rw [hx, eq32 (x := x) (n := n) (by rw [hv, val32 h']; rfl)]

theorem add32 (x y : Std.U32) : core.num.U32.wrapping_add x y = ok (u32 (x.val + y.val)) := by
  rw [u32_wrap_add]; exact congrArg ok (UScalar.eq_of_val_eq (BitVec.toNat_add ..))

theorem inc32 (x : Std.U32) : core.num.U32.wrapping_add x 1#u32 = ok (u32 (x.val + 1)) :=
  add32 x 1#u32

theorem sub32 {x y : Std.U32} (h : y.val ≤ x.val) :
    core.num.U32.wrapping_sub x y = ok (u32 (x.val - y.val)) := by
  rw [u32_wrap_sub]
  refine congrArg ok (eq32 ?_)
  change (x.bv - y.bv).toNat = _
  rw [BitVec.toNat_sub, UScalar.bv_toNat, UScalar.bv_toNat]; have : x.val < 2^32 := x.hBounds
  change (2^32 - _ + _) % 2^32 = _; omega

theorem pow32 {n : Std.U32} (h : n.val < 32) : (1#u32 <<< n) = ok (u32 (2^n.val)) := by
  rw [shl32 _ _ h]
  refine congrArg ok (eq32 ?_)
  change (1#32 <<< n.val).toNat = _
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; change 1 * 2^n.val % 2^32 = _
  rw [Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)]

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

/-- The workspace guard used before indexing or updating a Rust slice. -/
theorem slice_in_bounds {α : Type} {s : Slice α} {i : Std.Usize} :
    (¬ i ≥ Slice.len s) ↔ i.val < s.length := by
  rw [ge_iff_le, UScalar.le_equiv, Slice.len_val, Nat.not_le]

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
  rw [Ne, u32_eq_iff, ty_unit_val, ty_sum_val]
  decide

theorem ty_unit_ne_prod : types.TY_UNIT ≠ types.TY_PROD := by
  rw [Ne, u32_eq_iff, ty_unit_val, ty_prod_val]
  decide

theorem ty_sum_ne_prod : types.TY_SUM ≠ types.TY_PROD := by
  rw [Ne, u32_eq_iff, ty_sum_val, ty_prod_val]
  decide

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
