/- Total-correctness refinement proofs for `simplicity_core::types`
against the pure-kernel specifications `Simplicity.Ty` and `Simplicity.Merkle`.

Defines the type-arena invariant `WfTyArena` and proves panic-freedom and exact
functional refinement for all 10 public `types::*` functions (`ty_unit_entry`,
`ty_sum_entry`, `ty_prod_entry`, `ty_push_unit`, `ty_push_sum`, `ty_push_prod`,
`ty_bit_width`, `ty_pad_left`, `ty_pad_right`, `ty_push_word`), including
rollback preservation on error. -/
import SimplicityCore.Extraction
import SimplicityCore.Spec.Ty
import SimplicityCore.Spec.MerkleRoot
import SimplicityCore.Verification.Merkle

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Sha256
open SimplicityCore.Verification.Merkle

namespace SimplicityCore.Verification.Types

open simplicity_core

/-! ### Extracted constant values -/

private theorem ty_unit_val : types.TY_UNIT.val = 0 := by unfold types.TY_UNIT; decide
private theorem ty_sum_val : types.TY_SUM.val = 1 := by unfold types.TY_SUM; decide
private theorem ty_prod_val : types.TY_PROD.val = 2 := by unfold types.TY_PROD; decide
private theorem max_cells_val : types.MAX_CELLS.val = 2147483647 := by unfold types.MAX_CELLS; decide
private theorem u32_max_val : core.num.U32.MAX.val = 4294967295 := by unfold core.num.U32.MAX; decide
private theorem u32_max_eq : U32.max = 4294967295 := by simp [U32.max, U32.numBits]

private theorem ty_unit_ne_sum : types.TY_UNIT ≠ types.TY_SUM := by
  intro h; have := congrArg UScalar.val h; rw [ty_unit_val, ty_sum_val] at this; omega

private theorem ty_sum_ne_prod : types.TY_SUM ≠ types.TY_PROD := by
  intro h; have := congrArg UScalar.val h; rw [ty_sum_val, ty_prod_val] at this; omega

/-! ### Well-formed type-arena invariant -/

/-- Extend a semantic denotation map `Fin n → Simplicity.Ty` by appending `ty` at index `n`. -/
def extendDenote {n : Nat} (denote : Fin n → Simplicity.Ty) (ty : Simplicity.Ty) :
    Fin (n + 1) → Simplicity.Ty :=
  fun i => if h : i.val < n then denote ⟨i.val, h⟩ else ty

@[simp] theorem extendDenote_lt {n : Nat} (denote : Fin n → Simplicity.Ty) (ty : Simplicity.Ty)
    (i : Fin (n + 1)) (hi : i.val < n) :
    extendDenote denote ty i = denote ⟨i.val, hi⟩ := by
  simp [extendDenote, hi]

/-- Well-formedness invariant for a caller-owned type arena `(tys, tmrs, len)`
interpreted by `denote : Fin len → Simplicity.Ty`:
- `len` is within both `tys` and `tmrs`;
- every live entry `i < len` stores the exact `bitSize` (bounded by `MAX_CELLS`),
  the exact `typeRoot` bytes in `tmrs[i]`, and a topologically ordered structural
  tag (`TY_UNIT`, `TY_SUM`, or `TY_PROD`) matching `denote i`. -/
structure WfTyArena
    (tys : Slice types.TyEntry)
    (tmrs : Slice (Array Std.U8 32#usize))
    (len : Nat)
    (denote : Fin len → Simplicity.Ty) : Prop where
  len_le_tys : len ≤ tys.length
  len_le_tmrs : len ≤ tmrs.length
  entry_wf : ∀ (i : Fin len),
    let e := tys.val[i.val]'(Nat.lt_of_lt_of_le i.isLt len_le_tys)
    e.bit_width.val = (denote i).bitSize ∧
    e.bit_width.val ≤ types.MAX_CELLS.val ∧
    toBytesList (tmrs.val[i.val]'(Nat.lt_of_lt_of_le i.isLt len_le_tmrs)) =
      (Simplicity.Merkle.typeRoot (denote i)).toBytes ∧
    ((e.tag = types.TY_UNIT ∧ denote i = .unit) ∨
     (∃ (hl : e.left.val < i.val) (hr : e.right.val < i.val),
        e.tag = types.TY_SUM ∧
        denote i = .sum (denote ⟨e.left.val, by omega⟩) (denote ⟨e.right.val, by omega⟩)) ∨
     (∃ (hl : e.left.val < i.val) (hr : e.right.val < i.val),
        e.tag = types.TY_PROD ∧
        denote i = .prod (denote ⟨e.left.val, by omega⟩) (denote ⟨e.right.val, by omega⟩)))

theorem WfTyArena.empty
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) :
    WfTyArena tys tmrs 0 (fun i => Fin.elim0 i) where
  len_le_tys := Nat.zero_le _
  len_le_tmrs := Nat.zero_le _
  entry_wf i := Fin.elim0 i

theorem WfTyArena.of_prefix_eq
    {tys tys' : Slice types.TyEntry} {tmrs tmrs' : Slice (Array Std.U8 32#usize)}
    {len : Nat} {denote : Fin len → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs len denote)
    (htys_len : len ≤ tys'.length) (htmrs_len : len ≤ tmrs'.length)
    (hpref : ∀ (j : Nat) (hj : j < len),
      tys'.val[j]'(Nat.lt_of_lt_of_le hj htys_len) =
        tys.val[j]'(Nat.lt_of_lt_of_le hj hwf.len_le_tys) ∧
      tmrs'.val[j]'(Nat.lt_of_lt_of_le hj htmrs_len) =
        tmrs.val[j]'(Nat.lt_of_lt_of_le hj hwf.len_le_tmrs)) :
    WfTyArena tys' tmrs' len denote where
  len_le_tys := htys_len
  len_le_tmrs := htmrs_len
  entry_wf i := by
    have ⟨ht, hm⟩ := hpref i.val i.isLt
    simpa only [ht, hm] using hwf.entry_wf i

theorem WfTyArena.tag_le_prod
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {len : Nat} {denote : Fin len → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs len denote) (i : Fin len) :
    (tys.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_tys)).tag.val ≤ types.TY_PROD.val := by
  rcases (hwf.entry_wf i).2.2.2 with ⟨ht, _⟩ | ⟨_, _, ht, _⟩ | ⟨_, _, ht, _⟩
  · rw [ht, ty_unit_val, ty_prod_val]; omega
  · rw [ht, ty_sum_val, ty_prod_val]; omega
  · rw [ht]

private theorem WfTyArena.sum_children
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {len : Nat} {denote : Fin len → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs len denote) (i : Fin len) {A B : Simplicity.Ty}
    (hsum : denote i = .sum A B) :
    let e := tys.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_tys)
    ∃ (hl : e.left.val < i.val) (hr : e.right.val < i.val),
      e.tag = types.TY_SUM ∧
      denote ⟨e.left.val, by omega⟩ = A ∧
      denote ⟨e.right.val, by omega⟩ = B := by
  rcases (hwf.entry_wf i).2.2.2 with ⟨_, hu⟩ | ⟨hl, hr, ht, hs⟩ | ⟨_, _, _, hp⟩
  · rw [hsum] at hu; cases hu
  · rw [hsum] at hs
    injection hs with hA hB
    exact ⟨hl, hr, ht, hA.symm, hB.symm⟩
  · rw [hsum] at hp; cases hp

private theorem WfTyArena.tag_ne_sum_of_not_sum
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {len : Nat} {denote : Fin len → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs len denote) (i : Fin len)
    (hnot : ∀ A B, denote i ≠ .sum A B) :
    (tys.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_tys)).tag ≠ types.TY_SUM := by
  rcases (hwf.entry_wf i).2.2.2 with ⟨ht, _⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, ht, _⟩
  · rw [ht]; exact ty_unit_ne_sum
  · exact absurd hs (hnot _ _)
  · rw [ht]; exact ty_sum_ne_prod.symm

/-! ### Core primitive specifications -/

private theorem slice_len_ok {α : Type} (s : Slice α) :
    core.slice.Slice.len s = ok (Slice.len s) := rfl

private theorem u32_checked_add_refines (x y : Std.U32) :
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
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt hlt
  · have hge : 2 ^ 32 ≤ x.val + y.val := by rw [u32_max_eq] at hle; omega
    have hyes : BitVec.uaddOverflow x.bv y.bv = true := by
      rw [hov, decide_eq_true_eq]; omega
    simp only [hyes, ↓reduceIte, hle]
    exact ⟨core.option.Option.None, rfl, rfl⟩

private theorem max_refines (a b : Std.U32) :
    ∃ r, types.max a b = ok r ∧ r.val = max a.val b.val := by
  unfold types.max
  by_cases h : a > b
  · have hlt : b.val < a.val := by simpa using h
    exact ⟨a, by simp [h], by omega⟩
  · have hle : a.val ≤ b.val := by simp at h; omega
    exact ⟨b, by simp [h], by omega⟩

private theorem get_refines
    (tys : Slice types.TyEntry) (len : Std.Usize) (idx : Std.U32) (err : types.TyError) :
    types.get tys len idx err =
      if hlen : len.val > tys.length then
        ok (core.result.Result.Err types.TyError.OutOfBounds)
      else if hidx : idx.val ≥ len.val then
        ok (core.result.Result.Err err)
      else
        ok (core.result.Result.Ok
          (tys.val[idx.val]'(by simp only [Slice.length] at hlen; omega))) := by
  unfold types.get
  simp only [lift, slice_len_ok, bind_tc_ok]
  have hcast : (UScalar.cast .Usize idx).val = idx.val := U32.cast_Usize_val_eq idx
  by_cases hlen : len.val > tys.length
  · have hcond : len > Slice.len tys := by simpa [Slice.len_val] using hlen
    simp [hlen, hcond]
  · have hcond : ¬ (len > Slice.len tys) := by simpa [Slice.len_val] using hlen
    simp only [hlen, hcond, ↓reduceDIte, ↓reduceIte]
    by_cases hidx : idx.val ≥ len.val
    · have hge : UScalar.cast .Usize idx ≥ len := by
        show len.val ≤ (UScalar.cast .Usize idx).val; omega
      simp [hidx, hge]
    · have hlt : ¬ (UScalar.cast .Usize idx ≥ len) := by
        show ¬ (len.val ≤ (UScalar.cast .Usize idx).val); omega
      have hlt2 : ¬ (UScalar.cast .Usize idx ≥ Slice.len tys) := by
        show ¬ ((Slice.len tys).val ≤ (UScalar.cast .Usize idx).val)
        rw [Slice.len_val]; omega
      simp only [hidx, hlt, hlt2, ↓reduceDIte, ↓reduceIte]
      have hidx_lt : idx.val < tys.val.length := by simp only [Slice.length] at hlen; omega
      have hget : Slice.index_usize tys (UScalar.cast .Usize idx) =
          ok (tys.val[idx.val]'hidx_lt) := by
        simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hcast,
          List.getElem?_eq_getElem hidx_lt]
      simp [hget]

private theorem child_widths_refines
    (tys : Slice types.TyEntry) (len : Std.Usize) (left right : Std.U32) :
    types.child_widths tys len left right =
      if hlen : len.val > tys.length then
        ok (core.result.Result.Err types.TyError.OutOfBounds)
      else if h : left.val < len.val ∧ right.val < len.val then
        ok (core.result.Result.Ok
          ((tys.val[left.val]'(by simp only [Slice.length] at hlen; omega)).bit_width,
           (tys.val[right.val]'(by simp only [Slice.length] at hlen; omega)).bit_width))
      else
        ok (core.result.Result.Err types.TyError.InvalidChild) := by
  unfold types.child_widths
  rw [get_refines]
  by_cases hlen : len.val > tys.length
  · simp [hlen]
  · simp only [hlen, ↓reduceDIte]
    by_cases hl : left.val ≥ len.val
    · have hnot : ¬ (left.val < len.val ∧ right.val < len.val) := by omega
      simp [hl, hnot]
    · simp only [hl, ↓reduceDIte, bind_tc_ok]
      rw [get_refines]
      simp only [hlen, ↓reduceDIte]
      by_cases hr : right.val ≥ len.val
      · have hnot : ¬ (left.val < len.val ∧ right.val < len.val) := by omega
        simp [hr, hnot]
      · have hboth : left.val < len.val ∧ right.val < len.val := by omega
        simp [hr, hboth]

private theorem store_refines
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (len : Std.Usize) (entry : types.TyEntry) (tmr : Array Std.U8 32#usize) :
    ∃ res tys' tmrs' len',
      types.store tys tmrs len entry tmr = ok (res, tys', tmrs', len') ∧
      if len.val < tys.length ∧ len.val < tmrs.length ∧ len.val ≤ U32.max then
        ∃ idx, res = core.result.Result.Ok idx ∧
          idx.val = len.val ∧
          tys' = tys.set len entry ∧
          tmrs' = tmrs.set len tmr ∧
          len'.val = len.val + 1
      else
        res = core.result.Result.Err types.TyError.CapacityExceeded ∧
        tys' = tys ∧ tmrs' = tmrs ∧ len' = len := by
  unfold types.store
  simp only [slice_len_ok, bind_tc_ok, lift]
  have hmax_cast : (UScalar.cast .Usize core.num.U32.MAX).val = U32.max := by
    rw [U32.cast_Usize_val_eq, u32_max_val, u32_max_eq]
  by_cases h1 : len ≥ Slice.len tys
  · have hge : ¬ (len.val < tys.length) := by
      have : (Slice.len tys).val ≤ len.val := h1; rw [Slice.len_val] at this; omega
    exact ⟨core.result.Result.Err types.TyError.CapacityExceeded, tys, tmrs, len,
      by simp [h1], by simp [hge]⟩
  · have hlt1 : len.val < tys.length := by
      have : ¬ ((Slice.len tys).val ≤ len.val) := h1; rw [Slice.len_val] at this; omega
    simp only [h1, ↓reduceIte]
    by_cases h2 : len ≥ Slice.len tmrs
    · have hge : ¬ (len.val < tmrs.length) := by
        have : (Slice.len tmrs).val ≤ len.val := h2; rw [Slice.len_val] at this; omega
      exact ⟨core.result.Result.Err types.TyError.CapacityExceeded, tys, tmrs, len,
        by simp [h2], by simp [hge]⟩
    · have hlt2 : len.val < tmrs.length := by
        have : ¬ ((Slice.len tmrs).val ≤ len.val) := h2; rw [Slice.len_val] at this; omega
      simp only [h2, ↓reduceIte]
      by_cases h3 : len > UScalar.cast .Usize core.num.U32.MAX
      · have hgt : ¬ (len.val ≤ U32.max) := by
          have : (UScalar.cast .Usize core.num.U32.MAX).val < len.val := h3
          rw [hmax_cast] at this; omega
        exact ⟨core.result.Result.Err types.TyError.CapacityExceeded, tys, tmrs, len,
          by simp [h3], by simp [hgt]⟩
      · have hle3 : len.val ≤ U32.max := by
          have : ¬ ((UScalar.cast .Usize core.num.U32.MAX).val < len.val) := h3
          rw [hmax_cast] at this; omega
        simp only [h3, ↓reduceIte]
        have hlt1' : len.val < tys.val.length := hlt1
        have hlt2' : len.val < tmrs.val.length := hlt2
        have hupd1 : Slice.update tys len entry = ok (tys.set len entry) := by
          simp only [Slice.update, List.getElem?_eq_getElem hlt1', Slice.set, Slice.setAtNat]
        have hupd2 : Slice.update tmrs len tmr = ok (tmrs.set len tmr) := by
          simp only [Slice.update, List.getElem?_eq_getElem hlt2', Slice.set, Slice.setAtNat]
        have hadd_le : len.val + 1 ≤ Usize.max := by
          have := tys.length_ineq; omega
        obtain ⟨len1, hlen1, hlen1_val⟩ :
            ∃ len1, (len + 1#usize) = ok len1 ∧ len1.val = len.val + 1 := by
          apply WP.spec_imp_exists
          step as ⟨len1, hlen1_val⟩
          exact hlen1_val
        have hidx_val : (UScalar.cast .U32 len).val = len.val := by
          apply UScalar.cast_val_mod_pow_of_inBounds_eq
          rw [u32_max_eq] at hle3
          change len.val < 2 ^ 32
          omega
        refine ⟨core.result.Result.Ok (UScalar.cast .U32 len),
          tys.set len entry, tmrs.set len tmr, len1, ?_, ?_⟩
        · simp [hupd1, hupd2, hlen1]
        · rw [if_pos ⟨hlt1, hlt2, hle3⟩]
          exact ⟨UScalar.cast .U32 len, rfl, hidx_val, rfl, rfl, hlen1_val⟩

private theorem push_node_refines
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (len : Std.Usize) (entry : types.TyEntry)
    (hl : entry.left.val < tmrs.val.length) (hr : entry.right.val < tmrs.val.length) :
    ∃ tmr res tys' tmrs' len',
      types.push_node tys tmrs len entry = ok (res, tys', tmrs', len') ∧
      (if entry.tag = types.TY_SUM then
         toBytesList tmr =
           (Simplicity.Merkle.tmrSum
             (bytesToHash256 (tmrs.val[entry.left.val]'hl))
             (bytesToHash256 (tmrs.val[entry.right.val]'hr))).toBytes
       else
         toBytesList tmr =
           (Simplicity.Merkle.tmrProd
             (bytesToHash256 (tmrs.val[entry.left.val]'hl))
             (bytesToHash256 (tmrs.val[entry.right.val]'hr))).toBytes) ∧
      if len.val < tys.length ∧ len.val < tmrs.length ∧ len.val ≤ U32.max then
        ∃ idx, res = core.result.Result.Ok idx ∧
          idx.val = len.val ∧
          tys' = tys.set len entry ∧
          tmrs' = tmrs.set len tmr ∧
          len'.val = len.val + 1
      else
        res = core.result.Result.Err types.TyError.CapacityExceeded ∧
        tys' = tys ∧ tmrs' = tmrs ∧ len' = len := by
  unfold types.push_node
  simp only [lift, slice_len_ok, bind_tc_ok]
  have hl_cast : (UScalar.cast .Usize entry.left).val = entry.left.val := U32.cast_Usize_val_eq _
  have hr_cast : (UScalar.cast .Usize entry.right).val = entry.right.val := U32.cast_Usize_val_eq _
  have hnotl : ¬ (UScalar.cast .Usize entry.left ≥ Slice.len tmrs) := by
    show ¬ ((Slice.len tmrs).val ≤ (UScalar.cast .Usize entry.left).val)
    rw [Slice.len_val, hl_cast]; exact Nat.not_le_of_gt hl
  have hnotr : ¬ (UScalar.cast .Usize entry.right ≥ Slice.len tmrs) := by
    show ¬ ((Slice.len tmrs).val ≤ (UScalar.cast .Usize entry.right).val)
    rw [Slice.len_val, hr_cast]; exact Nat.not_le_of_gt hr
  simp only [hnotl, hnotr, ↓reduceIte]
  have hgetl : Slice.index_usize tmrs (UScalar.cast .Usize entry.left) =
      ok (tmrs.val[entry.left.val]'hl) := by
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hl_cast, List.getElem?_eq_getElem hl]
  have hgetr : Slice.index_usize tmrs (UScalar.cast .Usize entry.right) =
      ok (tmrs.val[entry.right.val]'hr) := by
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hr_cast, List.getElem?_eq_getElem hr]
  by_cases htag : entry.tag = types.TY_SUM
  · obtain ⟨tmr, htmr, htmr_bytes⟩ :=
      tmr_sum_refines (tmrs.val[entry.left.val]'hl) (tmrs.val[entry.right.val]'hr)
    obtain ⟨res, tys', tmrs', len', hstore, hspec⟩ := store_refines tys tmrs len entry tmr
    exact ⟨tmr, res, tys', tmrs', len', by simp [htag, hgetl, hgetr, htmr, hstore],
      by simp [htag, htmr_bytes], hspec⟩
  · obtain ⟨tmr, htmr, htmr_bytes⟩ :=
      tmr_prod_refines (tmrs.val[entry.left.val]'hl) (tmrs.val[entry.right.val]'hr)
    obtain ⟨res, tys', tmrs', len', hstore, hspec⟩ := store_refines tys tmrs len entry tmr
    exact ⟨tmr, res, tys', tmrs', len', by simp [htag, hgetl, hgetr, htmr, hstore],
      by simp [htag, htmr_bytes], hspec⟩

private theorem push_node_total
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (len : Std.Usize) (entry : types.TyEntry) :
    ∃ res tys' tmrs' len', types.push_node tys tmrs len entry = ok (res, tys', tmrs', len') := by
  by_cases hl : entry.left.val < tmrs.val.length
  · by_cases hr : entry.right.val < tmrs.val.length
    · obtain ⟨_, res, tys', tmrs', len', hpn, _, _⟩ := push_node_refines tys tmrs len entry hl hr
      exact ⟨res, tys', tmrs', len', hpn⟩
    · unfold types.push_node
      simp only [lift, slice_len_ok, bind_tc_ok]
      have hl_cast : (UScalar.cast .Usize entry.left).val = entry.left.val := U32.cast_Usize_val_eq _
      have hr_cast : (UScalar.cast .Usize entry.right).val = entry.right.val := U32.cast_Usize_val_eq _
      have hnotl : ¬ (UScalar.cast .Usize entry.left ≥ Slice.len tmrs) := by
        show ¬ ((Slice.len tmrs).val ≤ (UScalar.cast .Usize entry.left).val)
        rw [Slice.len_val, hl_cast]; exact Nat.not_le_of_gt hl
      have hger : UScalar.cast .Usize entry.right ≥ Slice.len tmrs := by
        show (Slice.len tmrs).val ≤ (UScalar.cast .Usize entry.right).val
        rw [Slice.len_val, hr_cast]; exact Nat.le_of_not_lt hr
      exact ⟨core.result.Result.Err types.TyError.CapacityExceeded, tys, tmrs, len,
        by simp [hnotl, hger]⟩
  · unfold types.push_node
    simp only [lift, slice_len_ok, bind_tc_ok]
    have hl_cast : (UScalar.cast .Usize entry.left).val = entry.left.val := U32.cast_Usize_val_eq _
    have hgel : UScalar.cast .Usize entry.left ≥ Slice.len tmrs := by
      show (Slice.len tmrs).val ≤ (UScalar.cast .Usize entry.left).val
      rw [Slice.len_val, hl_cast]; exact Nat.le_of_not_lt hl
    exact ⟨core.result.Result.Err types.TyError.CapacityExceeded, tys, tmrs, len,
      by simp [hgel]⟩

/-! ### Invariant preservation helpers -/

private theorem wf_push_unit
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {len : Std.Usize} {denote : Fin len.val → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs len.val denote)
    (hlt_tys : len.val < tys.length) (hlt_tmrs : len.val < tmrs.length)
    (e : types.TyEntry) (he : e.tag = types.TY_UNIT ∧ e.bit_width.val = 0)
    (tmr : Array Std.U8 32#usize)
    (htmr : toBytesList tmr = Simplicity.Merkle.tmrUnit.toBytes)
    (len' : Nat) (hlen' : len' = len.val + 1) :
    WfTyArena (tys.set len e) (tmrs.set len tmr) len'
      (fun i => extendDenote denote .unit ⟨i.val, by omega⟩) := by
  have hle_tys' : len' ≤ (tys.set len e).length := by
    rw [Slice.set_length]; omega
  have hle_tmrs' : len' ≤ (tmrs.set len tmr).length := by
    rw [Slice.set_length]; omega
  refine ⟨hle_tys', hle_tmrs', ?_⟩
  intro i
  by_cases hi : i.val < len.val
  · have hi_tys : i.val < tys.val.length := Nat.lt_of_lt_of_le hi hwf.len_le_tys
    have hi_tmrs : i.val < tmrs.val.length := Nat.lt_of_lt_of_le hi hwf.len_le_tmrs
    have hty_eq : (tys.set len e).val[i.val]'(Nat.lt_of_lt_of_le i.isLt hle_tys') =
        tys.val[i.val]'hi_tys := by
      simp [Slice.set_val_eq, show len.val ≠ i.val by omega]
    have htmr_eq : (tmrs.set len tmr).val[i.val]'(Nat.lt_of_lt_of_le i.isLt hle_tmrs') =
        tmrs.val[i.val]'hi_tmrs := by
      simp [Slice.set_val_eq, show len.val ≠ i.val by omega]
    have hden_eq : extendDenote denote .unit ⟨i.val, by omega⟩ = denote ⟨i.val, hi⟩ :=
      extendDenote_lt denote .unit ⟨i.val, by omega⟩ hi
    have hprev := hwf.entry_wf ⟨i.val, hi⟩
    dsimp only at hprev
    refine ⟨by simpa only [hty_eq, hden_eq] using hprev.1,
            by simpa only [hty_eq] using hprev.2.1,
            by simpa only [htmr_eq, hden_eq] using hprev.2.2.1, ?_⟩
    rcases hprev.2.2.2 with ⟨ht, hd⟩ | ⟨hl, hr, ht, hd⟩ | ⟨hl, hr, ht, hd⟩
    · left; exact ⟨by rw [hty_eq]; exact ht, by rw [hden_eq]; exact hd⟩
    · right; left
      refine ⟨by rw [hty_eq]; exact hl, by rw [hty_eq]; exact hr,
              by rw [hty_eq]; exact ht, ?_⟩
      simp only [hty_eq, extendDenote, hi,
        show (tys.val[i.val]'hi_tys).left.val < len.val by omega,
        show (tys.val[i.val]'hi_tys).right.val < len.val by omega, ↓reduceDIte]
      exact hd
    · right; right
      refine ⟨by rw [hty_eq]; exact hl, by rw [hty_eq]; exact hr,
              by rw [hty_eq]; exact ht, ?_⟩
      simp only [hty_eq, extendDenote, hi,
        show (tys.val[i.val]'hi_tys).left.val < len.val by omega,
        show (tys.val[i.val]'hi_tys).right.val < len.val by omega, ↓reduceDIte]
      exact hd
  · have hi_eq : i.val = len.val := by omega
    have hty_eq : (tys.set len e).val[i.val]'(Nat.lt_of_lt_of_le i.isLt hle_tys') = e := by
      simp [Slice.set_val_eq, hi_eq]
    have htmr_eq : (tmrs.set len tmr).val[i.val]'(Nat.lt_of_lt_of_le i.isLt hle_tmrs') = tmr := by
      simp [Slice.set_val_eq, hi_eq]
    have hden_eq : extendDenote denote .unit ⟨i.val, by omega⟩ = .unit := by
      simp [extendDenote, hi]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hty_eq, hden_eq, he.2]; rfl
    · rw [hty_eq, he.2]; exact Nat.zero_le _
    · rw [htmr_eq, hden_eq, htmr]; rfl
    · left; exact ⟨by rw [hty_eq]; exact he.1, hden_eq⟩

private theorem wf_push_binary
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {len : Std.Usize} {denote : Fin len.val → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs len.val denote)
    (hlt_tys : len.val < tys.length) (hlt_tmrs : len.val < tmrs.length)
    (left right : Std.U32) (hl : left.val < len.val) (hr : right.val < len.val)
    (isSum : Bool)
    (e : types.TyEntry)
    (he_tag : e.tag = if isSum then types.TY_SUM else types.TY_PROD)
    (he_left : e.left = left) (he_right : e.right = right)
    (ty : Simplicity.Ty)
    (hty : ty = if isSum then Simplicity.Ty.sum (denote ⟨left.val, hl⟩) (denote ⟨right.val, hr⟩)
                else Simplicity.Ty.prod (denote ⟨left.val, hl⟩) (denote ⟨right.val, hr⟩))
    (he_bw : e.bit_width.val = ty.bitSize)
    (he_max : e.bit_width.val ≤ types.MAX_CELLS.val)
    (tmr : Array Std.U8 32#usize)
    (htmr : toBytesList tmr = (Simplicity.Merkle.typeRoot ty).toBytes)
    (len' : Nat) (hlen' : len' = len.val + 1) :
    WfTyArena (tys.set len e) (tmrs.set len tmr) len'
      (fun i => extendDenote denote ty ⟨i.val, by omega⟩) := by
  have hle_tys' : len' ≤ (tys.set len e).length := by
    rw [Slice.set_length]; omega
  have hle_tmrs' : len' ≤ (tmrs.set len tmr).length := by
    rw [Slice.set_length]; omega
  refine ⟨hle_tys', hle_tmrs', ?_⟩
  intro i
  by_cases hi : i.val < len.val
  · have hi_tys : i.val < tys.val.length := Nat.lt_of_lt_of_le hi hwf.len_le_tys
    have hi_tmrs : i.val < tmrs.val.length := Nat.lt_of_lt_of_le hi hwf.len_le_tmrs
    have hty_eq : (tys.set len e).val[i.val]'(Nat.lt_of_lt_of_le i.isLt hle_tys') =
        tys.val[i.val]'hi_tys := by
      simp [Slice.set_val_eq, show len.val ≠ i.val by omega]
    have htmr_eq : (tmrs.set len tmr).val[i.val]'(Nat.lt_of_lt_of_le i.isLt hle_tmrs') =
        tmrs.val[i.val]'hi_tmrs := by
      simp [Slice.set_val_eq, show len.val ≠ i.val by omega]
    have hden_eq : extendDenote denote ty ⟨i.val, by omega⟩ = denote ⟨i.val, hi⟩ :=
      extendDenote_lt denote ty ⟨i.val, by omega⟩ hi
    have hprev := hwf.entry_wf ⟨i.val, hi⟩
    dsimp only at hprev
    refine ⟨by simpa only [hty_eq, hden_eq] using hprev.1,
            by simpa only [hty_eq] using hprev.2.1,
            by simpa only [htmr_eq, hden_eq] using hprev.2.2.1, ?_⟩
    rcases hprev.2.2.2 with ⟨ht, hd⟩ | ⟨hl', hr', ht, hd⟩ | ⟨hl', hr', ht, hd⟩
    · left; exact ⟨by rw [hty_eq]; exact ht, by rw [hden_eq]; exact hd⟩
    · right; left
      refine ⟨by rw [hty_eq]; exact hl', by rw [hty_eq]; exact hr',
              by rw [hty_eq]; exact ht, ?_⟩
      simp only [hty_eq, extendDenote, hi,
        show (tys.val[i.val]'hi_tys).left.val < len.val by omega,
        show (tys.val[i.val]'hi_tys).right.val < len.val by omega, ↓reduceDIte]
      exact hd
    · right; right
      refine ⟨by rw [hty_eq]; exact hl', by rw [hty_eq]; exact hr',
              by rw [hty_eq]; exact ht, ?_⟩
      simp only [hty_eq, extendDenote, hi,
        show (tys.val[i.val]'hi_tys).left.val < len.val by omega,
        show (tys.val[i.val]'hi_tys).right.val < len.val by omega, ↓reduceDIte]
      exact hd
  · have hi_eq : i.val = len.val := by omega
    have hty_eq : (tys.set len e).val[i.val]'(Nat.lt_of_lt_of_le i.isLt hle_tys') = e := by
      simp [Slice.set_val_eq, hi_eq]
    have htmr_eq : (tmrs.set len tmr).val[i.val]'(Nat.lt_of_lt_of_le i.isLt hle_tmrs') = tmr := by
      simp [Slice.set_val_eq, hi_eq]
    have hden_eq : extendDenote denote ty ⟨i.val, by omega⟩ = ty := by
      simp [extendDenote, hi]
    refine ⟨by rw [hty_eq, hden_eq]; exact he_bw,
            by rw [hty_eq]; exact he_max,
            by rw [htmr_eq, hden_eq]; exact htmr, ?_⟩
    cases isSum
    · right; right
      simp only [Bool.false_eq_true, ↓reduceIte] at he_tag hty
      refine ⟨by rw [hty_eq, he_left]; omega, by rw [hty_eq, he_right]; omega,
              by rw [hty_eq]; exact he_tag, ?_⟩
      simp only [hty_eq, he_left, he_right, hty, extendDenote, hi, hl, hr, ↓reduceDIte]
    · right; left
      simp only [↓reduceIte] at he_tag hty
      refine ⟨by rw [hty_eq, he_left]; omega, by rw [hty_eq, he_right]; omega,
              by rw [hty_eq]; exact he_tag, ?_⟩
      simp only [hty_eq, he_left, he_right, hty, extendDenote, hi, hl, hr, ↓reduceDIte]

/-! ### 1–3. Entry constructors (`ty_unit_entry`, `ty_sum_entry`, `ty_prod_entry`) -/

theorem ty_unit_entry_refines :
    ∃ e, types.ty_unit_entry = ok e ∧
      e.tag = types.TY_UNIT ∧ e.left = 0#u32 ∧ e.right = 0#u32 ∧
      e.bit_width.val = Simplicity.Ty.unit.bitSize :=
  ⟨{ tag := types.TY_UNIT, left := 0#u32, right := 0#u32, bit_width := 0#u32 },
    rfl, rfl, rfl, rfl, rfl⟩

/-- `ty_sum_entry` never panics on any inputs. -/
theorem ty_sum_entry_total
    (tys : Slice types.TyEntry) (len : Std.Usize) (left right : Std.U32) :
    ∃ res, types.ty_sum_entry tys len left right = ok res := by
  unfold types.ty_sum_entry
  rw [child_widths_refines]
  split
  · exact ⟨_, rfl⟩
  · rename_i hlen
    split
    · rename_i hch
      set lw := (tys.val[left.val]'(by simp only [Slice.length] at hlen; omega)).bit_width
      set rw_ := (tys.val[right.val]'(by simp only [Slice.length] at hlen; omega)).bit_width
      obtain ⟨m, hm, _⟩ := max_refines lw rw_
      obtain ⟨o, ho, _⟩ := u32_checked_add_refines m 1#u32
      cases o with
      | none =>
        refine ⟨core.result.Result.Err types.TyError.BitWidthOverflow, ?_⟩
        show (do let i ← types.max lw rw_; let o ← core.num.U32.checked_add i 1#u32; _) = _
        rw [hm, bind_tc_ok, ho, bind_tc_ok]
      | some w1 =>
        by_cases hgt : w1 > types.MAX_CELLS
        · refine ⟨core.result.Result.Err types.TyError.BitWidthOverflow, ?_⟩
          show (do let i ← types.max lw rw_; let o ← core.num.U32.checked_add i 1#u32; _) = _
          rw [hm, bind_tc_ok, ho, bind_tc_ok]; simp [hgt]
        · refine ⟨core.result.Result.Ok { tag := types.TY_SUM, left, right, bit_width := w1 }, ?_⟩
          show (do let i ← types.max lw rw_; let o ← core.num.U32.checked_add i 1#u32; _) = _
          rw [hm, bind_tc_ok, ho, bind_tc_ok]; simp [hgt]
    · exact ⟨_, rfl⟩

theorem ty_sum_entry_refines
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (len : Std.Usize) (denote : Fin len.val → Simplicity.Ty)
    (hwf : WfTyArena tys tmrs len.val denote)
    (left right : Std.U32) :
    ∃ res, types.ty_sum_entry tys len left right = ok res ∧
      if h : left.val < len.val ∧ right.val < len.val then
        let ty := Simplicity.Ty.sum (denote ⟨left.val, h.1⟩) (denote ⟨right.val, h.2⟩)
        if ty.bitSize ≤ types.MAX_CELLS.val then
          ∃ e, res = core.result.Result.Ok e ∧
            e.tag = types.TY_SUM ∧ e.left = left ∧ e.right = right ∧
            e.bit_width.val = ty.bitSize
        else
          res = core.result.Result.Err types.TyError.BitWidthOverflow
      else
        res = core.result.Result.Err types.TyError.InvalidChild := by
  have hcw : types.child_widths tys len left right =
      if h : left.val < len.val ∧ right.val < len.val then
        ok (core.result.Result.Ok
          ((tys.val[left.val]'(Nat.lt_of_lt_of_le h.1 hwf.len_le_tys)).bit_width,
           (tys.val[right.val]'(Nat.lt_of_lt_of_le h.2 hwf.len_le_tys)).bit_width))
      else
        ok (core.result.Result.Err types.TyError.InvalidChild) := by
    rw [child_widths_refines, dif_neg (Nat.not_lt_of_ge hwf.len_le_tys)]
  by_cases h : left.val < len.val ∧ right.val < len.val
  · rw [dif_pos h] at hcw
    set lw := (tys.val[left.val]'(Nat.lt_of_lt_of_le h.1 hwf.len_le_tys)).bit_width
    set rw_ := (tys.val[right.val]'(Nat.lt_of_lt_of_le h.2 hwf.len_le_tys)).bit_width
    have hlw := hwf.entry_wf ⟨left.val, h.1⟩
    have hrw := hwf.entry_wf ⟨right.val, h.2⟩
    dsimp only at hlw hrw
    obtain ⟨m, hm, hm_val⟩ := max_refines lw rw_
    obtain ⟨o, ho, ho_spec⟩ := u32_checked_add_refines m 1#u32
    have hle_u32 : m.val + (1#u32).val ≤ U32.max := by
      have h1 : lw.val ≤ types.MAX_CELLS.val := hlw.2.1
      have h2 : rw_.val ≤ types.MAX_CELLS.val := hrw.2.1
      have := max_cells_val; rw [u32_max_eq]
      change m.val + 1 ≤ 4294967295; omega
    rw [if_pos hle_u32] at ho_spec
    obtain ⟨w1, rfl, hw1_val⟩ := ho_spec
    have hw1_bs : w1.val =
        (Simplicity.Ty.sum (denote ⟨left.val, h.1⟩) (denote ⟨right.val, h.2⟩)).bitSize := by
      simp only [Simplicity.Ty.bitSize]
      have h1 : lw.val = (denote ⟨left.val, h.1⟩).bitSize := hlw.1
      have h2 : rw_.val = (denote ⟨right.val, h.2⟩).bitSize := hrw.1
      change w1.val = m.val + 1 at hw1_val
      omega
    have heval : types.ty_sum_entry tys len left right =
        if w1 > types.MAX_CELLS then ok (core.result.Result.Err types.TyError.BitWidthOverflow)
        else ok (core.result.Result.Ok { tag := types.TY_SUM, left, right, bit_width := w1 }) := by
      unfold types.ty_sum_entry
      rw [hcw, bind_tc_ok]
      show (do let i ← types.max lw rw_; let o ← core.num.U32.checked_add i 1#u32; _) = _
      rw [hm, bind_tc_ok, ho, bind_tc_ok]
    by_cases hcap :
        (Simplicity.Ty.sum (denote ⟨left.val, h.1⟩) (denote ⟨right.val, h.2⟩)).bitSize ≤
          types.MAX_CELLS.val
    · have hnotgt : ¬ (w1 > types.MAX_CELLS) := by
        show ¬ (types.MAX_CELLS.val < w1.val); omega
      rw [if_neg hnotgt] at heval
      refine ⟨core.result.Result.Ok { tag := types.TY_SUM, left, right, bit_width := w1 },
        heval, ?_⟩
      rw [dif_pos h, if_pos hcap]
      exact ⟨_, rfl, rfl, rfl, rfl, hw1_bs⟩
    · have hgt : w1 > types.MAX_CELLS := by
        show types.MAX_CELLS.val < w1.val; omega
      rw [if_pos hgt] at heval
      refine ⟨core.result.Result.Err types.TyError.BitWidthOverflow, heval, ?_⟩
      rw [dif_pos h, if_neg hcap]
  · rw [dif_neg h] at hcw
    refine ⟨core.result.Result.Err types.TyError.InvalidChild, ?_, ?_⟩
    · unfold types.ty_sum_entry; rw [hcw, bind_tc_ok]
    · rw [dif_neg h]

/-- `ty_prod_entry` never panics on any inputs. -/
theorem ty_prod_entry_total
    (tys : Slice types.TyEntry) (len : Std.Usize) (left right : Std.U32) :
    ∃ res, types.ty_prod_entry tys len left right = ok res := by
  unfold types.ty_prod_entry
  rw [child_widths_refines]
  split
  · exact ⟨_, rfl⟩
  · rename_i hlen
    split
    · rename_i hch
      set lw := (tys.val[left.val]'(by simp only [Slice.length] at hlen; omega)).bit_width
      set rw_ := (tys.val[right.val]'(by simp only [Slice.length] at hlen; omega)).bit_width
      obtain ⟨o, ho, _⟩ := u32_checked_add_refines lw rw_
      cases o with
      | none =>
        refine ⟨core.result.Result.Err types.TyError.BitWidthOverflow, ?_⟩
        show (do let o ← core.num.U32.checked_add lw rw_; _) = _
        rw [ho, bind_tc_ok]
      | some w1 =>
        by_cases hgt : w1 > types.MAX_CELLS
        · refine ⟨core.result.Result.Err types.TyError.BitWidthOverflow, ?_⟩
          show (do let o ← core.num.U32.checked_add lw rw_; _) = _
          rw [ho, bind_tc_ok]; simp [hgt]
        · refine ⟨core.result.Result.Ok { tag := types.TY_PROD, left, right, bit_width := w1 }, ?_⟩
          show (do let o ← core.num.U32.checked_add lw rw_; _) = _
          rw [ho, bind_tc_ok]; simp [hgt]
    · exact ⟨_, rfl⟩

theorem ty_prod_entry_refines
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (len : Std.Usize) (denote : Fin len.val → Simplicity.Ty)
    (hwf : WfTyArena tys tmrs len.val denote)
    (left right : Std.U32) :
    ∃ res, types.ty_prod_entry tys len left right = ok res ∧
      if h : left.val < len.val ∧ right.val < len.val then
        let ty := Simplicity.Ty.prod (denote ⟨left.val, h.1⟩) (denote ⟨right.val, h.2⟩)
        if ty.bitSize ≤ types.MAX_CELLS.val then
          ∃ e, res = core.result.Result.Ok e ∧
            e.tag = types.TY_PROD ∧ e.left = left ∧ e.right = right ∧
            e.bit_width.val = ty.bitSize
        else
          res = core.result.Result.Err types.TyError.BitWidthOverflow
      else
        res = core.result.Result.Err types.TyError.InvalidChild := by
  have hcw : types.child_widths tys len left right =
      if h : left.val < len.val ∧ right.val < len.val then
        ok (core.result.Result.Ok
          ((tys.val[left.val]'(Nat.lt_of_lt_of_le h.1 hwf.len_le_tys)).bit_width,
           (tys.val[right.val]'(Nat.lt_of_lt_of_le h.2 hwf.len_le_tys)).bit_width))
      else
        ok (core.result.Result.Err types.TyError.InvalidChild) := by
    rw [child_widths_refines, dif_neg (Nat.not_lt_of_ge hwf.len_le_tys)]
  by_cases h : left.val < len.val ∧ right.val < len.val
  · rw [dif_pos h] at hcw
    set lw := (tys.val[left.val]'(Nat.lt_of_lt_of_le h.1 hwf.len_le_tys)).bit_width
    set rw_ := (tys.val[right.val]'(Nat.lt_of_lt_of_le h.2 hwf.len_le_tys)).bit_width
    have hlw := hwf.entry_wf ⟨left.val, h.1⟩
    have hrw := hwf.entry_wf ⟨right.val, h.2⟩
    dsimp only at hlw hrw
    obtain ⟨o, ho, ho_spec⟩ := u32_checked_add_refines lw rw_
    have hle_u32 : lw.val + rw_.val ≤ U32.max := by
      have h1 : lw.val ≤ types.MAX_CELLS.val := hlw.2.1
      have h2 : rw_.val ≤ types.MAX_CELLS.val := hrw.2.1
      have := max_cells_val; rw [u32_max_eq]; omega
    rw [if_pos hle_u32] at ho_spec
    obtain ⟨w1, rfl, hw1_val⟩ := ho_spec
    have hw1_bs : w1.val =
        (Simplicity.Ty.prod (denote ⟨left.val, h.1⟩) (denote ⟨right.val, h.2⟩)).bitSize := by
      simp only [Simplicity.Ty.bitSize]
      have h1 : lw.val = (denote ⟨left.val, h.1⟩).bitSize := hlw.1
      have h2 : rw_.val = (denote ⟨right.val, h.2⟩).bitSize := hrw.1
      omega
    have heval : types.ty_prod_entry tys len left right =
        if w1 > types.MAX_CELLS then ok (core.result.Result.Err types.TyError.BitWidthOverflow)
        else ok (core.result.Result.Ok { tag := types.TY_PROD, left, right, bit_width := w1 }) := by
      unfold types.ty_prod_entry
      rw [hcw, bind_tc_ok]
      show (do let o ← core.num.U32.checked_add lw rw_; _) = _
      rw [ho, bind_tc_ok]
    by_cases hcap :
        (Simplicity.Ty.prod (denote ⟨left.val, h.1⟩) (denote ⟨right.val, h.2⟩)).bitSize ≤
          types.MAX_CELLS.val
    · have hnotgt : ¬ (w1 > types.MAX_CELLS) := by
        show ¬ (types.MAX_CELLS.val < w1.val); omega
      rw [if_neg hnotgt] at heval
      refine ⟨core.result.Result.Ok { tag := types.TY_PROD, left, right, bit_width := w1 },
        heval, ?_⟩
      rw [dif_pos h, if_pos hcap]
      exact ⟨_, rfl, rfl, rfl, rfl, hw1_bs⟩
    · have hgt : w1 > types.MAX_CELLS := by
        show types.MAX_CELLS.val < w1.val; omega
      rw [if_pos hgt] at heval
      refine ⟨core.result.Result.Err types.TyError.BitWidthOverflow, heval, ?_⟩
      rw [dif_pos h, if_neg hcap]
  · rw [dif_neg h] at hcw
    refine ⟨core.result.Result.Err types.TyError.InvalidChild, ?_, ?_⟩
    · unfold types.ty_prod_entry; rw [hcw, bind_tc_ok]
    · rw [dif_neg h]

/-! ### 4–6. Arena push operations (`ty_push_unit`, `ty_push_sum`, `ty_push_prod`) -/

/-- `ty_push_unit` never panics on any inputs. -/
theorem ty_push_unit_total
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (len : Std.Usize) :
    ∃ res tys' tmrs' len', types.ty_push_unit tys tmrs len = ok (res, tys', tmrs', len') := by
  unfold types.ty_push_unit
  obtain ⟨e, he, _⟩ := ty_unit_entry_refines
  obtain ⟨tmr, htmr, _⟩ := tmr_unit_refines
  obtain ⟨res, tys', tmrs', len', hstore, _⟩ := store_refines tys tmrs len e tmr
  exact ⟨res, tys', tmrs', len', by simp [he, htmr, hstore]⟩

/-- `ty_push_sum` never panics on any inputs. -/
theorem ty_push_sum_total
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (len : Std.Usize) (left right : Std.U32) :
    ∃ res tys' tmrs' len',
      types.ty_push_sum tys tmrs len left right = ok (res, tys', tmrs', len') := by
  unfold types.ty_push_sum
  obtain ⟨r, hr⟩ := ty_sum_entry_total tys len left right
  rw [hr, bind_tc_ok]
  cases r with
  | Ok e => exact push_node_total tys tmrs len e
  | Err e => exact ⟨_, _, _, _, rfl⟩

/-- `ty_push_prod` never panics on any inputs. -/
theorem ty_push_prod_total
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (len : Std.Usize) (left right : Std.U32) :
    ∃ res tys' tmrs' len',
      types.ty_push_prod tys tmrs len left right = ok (res, tys', tmrs', len') := by
  unfold types.ty_push_prod
  obtain ⟨r, hr⟩ := ty_prod_entry_total tys len left right
  rw [hr, bind_tc_ok]
  cases r with
  | Ok e => exact push_node_total tys tmrs len e
  | Err e => exact ⟨_, _, _, _, rfl⟩

theorem ty_push_unit_refines
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (len : Std.Usize) (denote : Fin len.val → Simplicity.Ty)
    (hwf : WfTyArena tys tmrs len.val denote) :
    ∃ res tys' tmrs' len',
      types.ty_push_unit tys tmrs len = ok (res, tys', tmrs', len') ∧
      ∃ (htys' : tys'.length = tys.length)
        (htmrs' : tmrs'.length = tmrs.length),
      match res with
      | core.result.Result.Ok idx =>
        ∃ (hlen' : len'.val = len.val + 1),
          idx.val = len.val ∧
          len.val < tys.length ∧ len.val < tmrs.length ∧ len.val ≤ U32.max ∧
          (∀ (j : Nat) (hj : j < len.val),
            tys'.val[j]'(by simp only [Slice.length] at htys'; have := hwf.len_le_tys; simp only [Slice.length] at this; omega) =
              tys.val[j]'(Nat.lt_of_lt_of_le hj hwf.len_le_tys) ∧
            tmrs'.val[j]'(by simp only [Slice.length] at htmrs'; have := hwf.len_le_tmrs; simp only [Slice.length] at this; omega) =
              tmrs.val[j]'(Nat.lt_of_lt_of_le hj hwf.len_le_tmrs)) ∧
          WfTyArena tys' tmrs' len'.val
            (fun i => extendDenote denote .unit ⟨i.val, by omega⟩)
      | core.result.Result.Err e =>
        e = types.TyError.CapacityExceeded ∧
        ¬ (len.val < tys.length ∧ len.val < tmrs.length ∧ len.val ≤ U32.max) ∧
        len' = len ∧ tys' = tys ∧ tmrs' = tmrs := by
  unfold types.ty_push_unit
  obtain ⟨e, he, he_tag, _, _, he_bw⟩ := ty_unit_entry_refines
  obtain ⟨tmr, htmr, htmr_bytes⟩ := tmr_unit_refines
  obtain ⟨res, tys', tmrs', len', hstore, hspec⟩ := store_refines tys tmrs len e tmr
  by_cases hcap : len.val < tys.length ∧ len.val < tmrs.length ∧ len.val ≤ U32.max
  · rw [if_pos hcap] at hspec
    obtain ⟨idx, rfl, hidx, htys_eq, htmrs_eq, hlen'⟩ := hspec
    subst htys_eq htmrs_eq
    refine ⟨core.result.Result.Ok idx, tys.set len e, tmrs.set len tmr, len',
      by simp [he, htmr, hstore], Slice.set_length _ _ _, Slice.set_length _ _ _, ?_⟩
    refine ⟨hlen', hidx, hcap.1, hcap.2.1, hcap.2.2, ?_, ?_⟩
    · intro j hj
      exact ⟨by simp [Slice.set_val_eq, show len.val ≠ j by omega],
             by simp [Slice.set_val_eq, show len.val ≠ j by omega]⟩
    · exact wf_push_unit hwf hcap.1 hcap.2.1 e ⟨he_tag, he_bw⟩ tmr htmr_bytes len'.val hlen'
  · rw [if_neg hcap] at hspec
    obtain ⟨rfl, htys_eq, htmrs_eq, hlen_eq⟩ := hspec
    subst tys' tmrs' len'
    exact ⟨core.result.Result.Err types.TyError.CapacityExceeded, tys, tmrs, len,
      by simp [he, htmr, hstore], rfl, rfl, rfl, hcap, rfl, rfl, rfl⟩

theorem ty_push_sum_refines
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (len : Std.Usize) (denote : Fin len.val → Simplicity.Ty)
    (hwf : WfTyArena tys tmrs len.val denote)
    (left right : Std.U32) :
    ∃ res tys' tmrs' len',
      types.ty_push_sum tys tmrs len left right = ok (res, tys', tmrs', len') ∧
      ∃ (htys' : tys'.length = tys.length)
        (htmrs' : tmrs'.length = tmrs.length),
      match res with
      | core.result.Result.Ok idx =>
        ∃ (hl : left.val < len.val) (hr : right.val < len.val)
          (hlen' : len'.val = len.val + 1),
          let ty := Simplicity.Ty.sum (denote ⟨left.val, hl⟩) (denote ⟨right.val, hr⟩)
          idx.val = len.val ∧
          ty.bitSize ≤ types.MAX_CELLS.val ∧
          len.val < tys.length ∧ len.val < tmrs.length ∧ len.val ≤ U32.max ∧
          (∀ (j : Nat) (hj : j < len.val),
            tys'.val[j]'(by simp only [Slice.length] at htys'; have := hwf.len_le_tys; simp only [Slice.length] at this; omega) =
              tys.val[j]'(Nat.lt_of_lt_of_le hj hwf.len_le_tys) ∧
            tmrs'.val[j]'(by simp only [Slice.length] at htmrs'; have := hwf.len_le_tmrs; simp only [Slice.length] at this; omega) =
              tmrs.val[j]'(Nat.lt_of_lt_of_le hj hwf.len_le_tmrs)) ∧
          WfTyArena tys' tmrs' len'.val
            (fun i => extendDenote denote ty ⟨i.val, by omega⟩)
      | core.result.Result.Err _ =>
        (¬ (∃ (hl : left.val < len.val) (hr : right.val < len.val),
              (Simplicity.Ty.sum (denote ⟨left.val, hl⟩) (denote ⟨right.val, hr⟩)).bitSize ≤
                types.MAX_CELLS.val ∧
              len.val < tys.length ∧ len.val < tmrs.length ∧ len.val ≤ U32.max)) ∧
        len' = len ∧ tys' = tys ∧ tmrs' = tmrs := by
  unfold types.ty_push_sum
  obtain ⟨r, hr_eq, hr_spec⟩ := ty_sum_entry_refines tys tmrs len denote hwf left right
  rw [hr_eq, bind_tc_ok]
  by_cases hch : left.val < len.val ∧ right.val < len.val
  · rw [dif_pos hch] at hr_spec
    set ty := Simplicity.Ty.sum (denote ⟨left.val, hch.1⟩) (denote ⟨right.val, hch.2⟩)
    by_cases hbw : ty.bitSize ≤ types.MAX_CELLS.val
    · rw [if_pos hbw] at hr_spec
      obtain ⟨e, rfl, he_tag, he_l, he_r, he_bw⟩ := hr_spec
      have hl_tmrs : e.left.val < tmrs.val.length := by
        rw [he_l]; exact Nat.lt_of_lt_of_le hch.1 hwf.len_le_tmrs
      have hr_tmrs : e.right.val < tmrs.val.length := by
        rw [he_r]; exact Nat.lt_of_lt_of_le hch.2 hwf.len_le_tmrs
      obtain ⟨tmr, res, tys', tmrs', len', hpn, htmr_bytes, hstore_spec⟩ :=
        push_node_refines tys tmrs len e hl_tmrs hr_tmrs
      rw [if_pos he_tag] at htmr_bytes
      have htmr_spec : toBytesList tmr = (Simplicity.Merkle.typeRoot ty).toBytes := by
        have hlt_eq : bytesToHash256 (tmrs.val[e.left.val]'hl_tmrs) =
            Simplicity.Merkle.typeRoot (denote ⟨left.val, hch.1⟩) := by
          apply bytesToHash256_of_toBytesList
          simpa [he_l] using (hwf.entry_wf ⟨left.val, hch.1⟩).2.2.1
        have hrt_eq : bytesToHash256 (tmrs.val[e.right.val]'hr_tmrs) =
            Simplicity.Merkle.typeRoot (denote ⟨right.val, hch.2⟩) := by
          apply bytesToHash256_of_toBytesList
          simpa [he_r] using (hwf.entry_wf ⟨right.val, hch.2⟩).2.2.1
        rw [htmr_bytes, hlt_eq, hrt_eq]
        rfl
      by_cases hcap : len.val < tys.length ∧ len.val < tmrs.length ∧ len.val ≤ U32.max
      · rw [if_pos hcap] at hstore_spec
        obtain ⟨idx, rfl, hidx, htys_eq, htmrs_eq, hlen'⟩ := hstore_spec
        subst htys_eq htmrs_eq
        refine ⟨core.result.Result.Ok idx, tys.set len e, tmrs.set len tmr, len',
          hpn, Slice.set_length _ _ _, Slice.set_length _ _ _, ?_⟩
        refine ⟨hch.1, hch.2, hlen', hidx, hbw, hcap.1, hcap.2.1, hcap.2.2, ?_, ?_⟩
        · intro j hj
          exact ⟨by simp [Slice.set_val_eq, show len.val ≠ j by omega],
                 by simp [Slice.set_val_eq, show len.val ≠ j by omega]⟩
        · exact wf_push_binary hwf hcap.1 hcap.2.1 left right hch.1 hch.2 true
            e (by simp [he_tag]) he_l he_r ty rfl he_bw (by omega) tmr htmr_spec len'.val hlen'
      · rw [if_neg hcap] at hstore_spec
        obtain ⟨rfl, htys_eq, htmrs_eq, hlen_eq⟩ := hstore_spec
        subst tys' tmrs' len'
        refine ⟨core.result.Result.Err types.TyError.CapacityExceeded, tys, tmrs, len,
          hpn, rfl, rfl, ?_, rfl, rfl, rfl⟩
        rintro ⟨_, _, _, h1, h2, h3⟩; exact hcap ⟨h1, h2, h3⟩
    · rw [if_neg hbw] at hr_spec
      subst hr_spec
      refine ⟨core.result.Result.Err types.TyError.BitWidthOverflow, tys, tmrs, len,
        rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
      rintro ⟨_, _, hle, _, _, _⟩; exact hbw hle
  · rw [dif_neg hch] at hr_spec
    subst hr_spec
    refine ⟨core.result.Result.Err types.TyError.InvalidChild, tys, tmrs, len,
      rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
    rintro ⟨hl, hr, _, _, _, _⟩; exact hch ⟨hl, hr⟩

theorem ty_push_prod_refines
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (len : Std.Usize) (denote : Fin len.val → Simplicity.Ty)
    (hwf : WfTyArena tys tmrs len.val denote)
    (left right : Std.U32) :
    ∃ res tys' tmrs' len',
      types.ty_push_prod tys tmrs len left right = ok (res, tys', tmrs', len') ∧
      ∃ (htys' : tys'.length = tys.length)
        (htmrs' : tmrs'.length = tmrs.length),
      match res with
      | core.result.Result.Ok idx =>
        ∃ (hl : left.val < len.val) (hr : right.val < len.val)
          (hlen' : len'.val = len.val + 1),
          let ty := Simplicity.Ty.prod (denote ⟨left.val, hl⟩) (denote ⟨right.val, hr⟩)
          idx.val = len.val ∧
          ty.bitSize ≤ types.MAX_CELLS.val ∧
          len.val < tys.length ∧ len.val < tmrs.length ∧ len.val ≤ U32.max ∧
          (∀ (j : Nat) (hj : j < len.val),
            tys'.val[j]'(by simp only [Slice.length] at htys'; have := hwf.len_le_tys; simp only [Slice.length] at this; omega) =
              tys.val[j]'(Nat.lt_of_lt_of_le hj hwf.len_le_tys) ∧
            tmrs'.val[j]'(by simp only [Slice.length] at htmrs'; have := hwf.len_le_tmrs; simp only [Slice.length] at this; omega) =
              tmrs.val[j]'(Nat.lt_of_lt_of_le hj hwf.len_le_tmrs)) ∧
          WfTyArena tys' tmrs' len'.val
            (fun i => extendDenote denote ty ⟨i.val, by omega⟩)
      | core.result.Result.Err _ =>
        (¬ (∃ (hl : left.val < len.val) (hr : right.val < len.val),
              (Simplicity.Ty.prod (denote ⟨left.val, hl⟩) (denote ⟨right.val, hr⟩)).bitSize ≤
                types.MAX_CELLS.val ∧
              len.val < tys.length ∧ len.val < tmrs.length ∧ len.val ≤ U32.max)) ∧
        len' = len ∧ tys' = tys ∧ tmrs' = tmrs := by
  unfold types.ty_push_prod
  obtain ⟨r, hr_eq, hr_spec⟩ := ty_prod_entry_refines tys tmrs len denote hwf left right
  rw [hr_eq, bind_tc_ok]
  by_cases hch : left.val < len.val ∧ right.val < len.val
  · rw [dif_pos hch] at hr_spec
    set ty := Simplicity.Ty.prod (denote ⟨left.val, hch.1⟩) (denote ⟨right.val, hch.2⟩)
    by_cases hbw : ty.bitSize ≤ types.MAX_CELLS.val
    · rw [if_pos hbw] at hr_spec
      obtain ⟨e, rfl, he_tag, he_l, he_r, he_bw⟩ := hr_spec
      have hl_tmrs : e.left.val < tmrs.val.length := by
        rw [he_l]; exact Nat.lt_of_lt_of_le hch.1 hwf.len_le_tmrs
      have hr_tmrs : e.right.val < tmrs.val.length := by
        rw [he_r]; exact Nat.lt_of_lt_of_le hch.2 hwf.len_le_tmrs
      obtain ⟨tmr, res, tys', tmrs', len', hpn, htmr_bytes, hstore_spec⟩ :=
        push_node_refines tys tmrs len e hl_tmrs hr_tmrs
      have hne_sum : e.tag ≠ types.TY_SUM := by rw [he_tag]; exact ty_sum_ne_prod.symm
      rw [if_neg hne_sum] at htmr_bytes
      have htmr_spec : toBytesList tmr = (Simplicity.Merkle.typeRoot ty).toBytes := by
        have hlt_eq : bytesToHash256 (tmrs.val[e.left.val]'hl_tmrs) =
            Simplicity.Merkle.typeRoot (denote ⟨left.val, hch.1⟩) := by
          apply bytesToHash256_of_toBytesList
          simpa [he_l] using (hwf.entry_wf ⟨left.val, hch.1⟩).2.2.1
        have hrt_eq : bytesToHash256 (tmrs.val[e.right.val]'hr_tmrs) =
            Simplicity.Merkle.typeRoot (denote ⟨right.val, hch.2⟩) := by
          apply bytesToHash256_of_toBytesList
          simpa [he_r] using (hwf.entry_wf ⟨right.val, hch.2⟩).2.2.1
        rw [htmr_bytes, hlt_eq, hrt_eq]
        rfl
      by_cases hcap : len.val < tys.length ∧ len.val < tmrs.length ∧ len.val ≤ U32.max
      · rw [if_pos hcap] at hstore_spec
        obtain ⟨idx, rfl, hidx, htys_eq, htmrs_eq, hlen'⟩ := hstore_spec
        subst htys_eq htmrs_eq
        refine ⟨core.result.Result.Ok idx, tys.set len e, tmrs.set len tmr, len',
          hpn, Slice.set_length _ _ _, Slice.set_length _ _ _, ?_⟩
        refine ⟨hch.1, hch.2, hlen', hidx, hbw, hcap.1, hcap.2.1, hcap.2.2, ?_, ?_⟩
        · intro j hj
          exact ⟨by simp [Slice.set_val_eq, show len.val ≠ j by omega],
                 by simp [Slice.set_val_eq, show len.val ≠ j by omega]⟩
        · exact wf_push_binary hwf hcap.1 hcap.2.1 left right hch.1 hch.2 false
            e (by simp [he_tag]) he_l he_r ty rfl he_bw (by omega) tmr htmr_spec len'.val hlen'
      · rw [if_neg hcap] at hstore_spec
        obtain ⟨rfl, htys_eq, htmrs_eq, hlen_eq⟩ := hstore_spec
        subst tys' tmrs' len'
        refine ⟨core.result.Result.Err types.TyError.CapacityExceeded, tys, tmrs, len,
          hpn, rfl, rfl, ?_, rfl, rfl, rfl⟩
        rintro ⟨_, _, _, h1, h2, h3⟩; exact hcap ⟨h1, h2, h3⟩
    · rw [if_neg hbw] at hr_spec
      subst hr_spec
      refine ⟨core.result.Result.Err types.TyError.BitWidthOverflow, tys, tmrs, len,
        rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
      rintro ⟨_, _, hle, _, _, _⟩; exact hbw hle
  · rw [dif_neg hch] at hr_spec
    subst hr_spec
    refine ⟨core.result.Result.Err types.TyError.InvalidChild, tys, tmrs, len,
      rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
    rintro ⟨hl, hr, _, _, _, _⟩; exact hch ⟨hl, hr⟩

/-! ### 7–9. Arena queries (`ty_bit_width`, `ty_pad_left`, `ty_pad_right`) -/

/-- `ty_bit_width` never panics on any inputs. -/
theorem ty_bit_width_total
    (tys : Slice types.TyEntry) (len : Std.Usize) (idx : Std.U32) :
    ∃ res, types.ty_bit_width tys len idx = ok res := by
  unfold types.ty_bit_width
  rw [get_refines]
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · simp only [bind_tc_ok]
      split <;> exact ⟨_, rfl⟩

theorem ty_bit_width_refines
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (len : Std.Usize) (denote : Fin len.val → Simplicity.Ty)
    (hwf : WfTyArena tys tmrs len.val denote)
    (idx : Std.U32) :
    if hidx : idx.val < len.val then
      ∃ w, types.ty_bit_width tys len idx = ok (core.result.Result.Ok w) ∧
        w.val = (denote ⟨idx.val, hidx⟩).bitSize
    else
      types.ty_bit_width tys len idx = ok (core.result.Result.Err types.TyError.OutOfBounds) := by
  unfold types.ty_bit_width
  rw [get_refines]
  have hlen_le : ¬ (len.val > tys.length) := Nat.not_lt_of_ge hwf.len_le_tys
  simp only [hlen_le, ↓reduceDIte]
  by_cases hidx : idx.val < len.val
  · have hnotge : ¬ (idx.val ≥ len.val) := by omega
    simp only [hidx, hnotge, ↓reduceDIte, bind_tc_ok]
    have htag := hwf.tag_le_prod ⟨idx.val, hidx⟩
    dsimp only at htag
    have hnotgt :
        ¬ ((tys.val[idx.val]'(Nat.lt_of_lt_of_le hidx hwf.len_le_tys)).tag > types.TY_PROD) := by
      show ¬ (types.TY_PROD.val <
        (tys.val[idx.val]'(Nat.lt_of_lt_of_le hidx hwf.len_le_tys)).tag.val)
      omega
    simp only [hnotgt, ↓reduceIte]
    exact ⟨_, rfl, (hwf.entry_wf ⟨idx.val, hidx⟩).1⟩
  · have hge : idx.val ≥ len.val := by omega
    simp [hidx, hge]

private theorem sum_widths_total
    (tys : Slice types.TyEntry) (len : Std.Usize) (sum_idx : Std.U32) :
    ∃ res, types.sum_widths tys len sum_idx = ok res := by
  unfold types.sum_widths
  rw [get_refines]
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · simp only [bind_tc_ok]
      split
      · exact ⟨_, rfl⟩
      · split
        · exact ⟨_, rfl⟩
        · rw [child_widths_refines]
          split
          · exact ⟨_, rfl⟩
          · split <;> exact ⟨_, rfl⟩

private theorem sum_widths_refines
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (len : Std.Usize) (denote : Fin len.val → Simplicity.Ty)
    (hwf : WfTyArena tys tmrs len.val denote)
    (sum_idx : Std.U32) :
    if hidx : sum_idx.val < len.val then
      match denote ⟨sum_idx.val, hidx⟩ with
      | .sum A B =>
        ∃ lw rw_, types.sum_widths tys len sum_idx = ok (core.result.Result.Ok (lw, rw_)) ∧
          lw.val = A.bitSize ∧ rw_.val = B.bitSize
      | .unit | .prod _ _ =>
        types.sum_widths tys len sum_idx = ok (core.result.Result.Err types.TyError.NotSum)
    else
      types.sum_widths tys len sum_idx = ok (core.result.Result.Err types.TyError.OutOfBounds) := by
  unfold types.sum_widths
  rw [get_refines]
  have hlen_le : ¬ (len.val > tys.length) := Nat.not_lt_of_ge hwf.len_le_tys
  simp only [hlen_le, ↓reduceDIte]
  by_cases hidx : sum_idx.val < len.val
  · have hnotge : ¬ (sum_idx.val ≥ len.val) := by omega
    simp only [hidx, hnotge, ↓reduceDIte, bind_tc_ok]
    have htag := hwf.tag_le_prod ⟨sum_idx.val, hidx⟩
    dsimp only at htag
    have hnotgt :
        ¬ ((tys.val[sum_idx.val]'(Nat.lt_of_lt_of_le hidx hwf.len_le_tys)).tag > types.TY_PROD) := by
      show ¬ (types.TY_PROD.val <
        (tys.val[sum_idx.val]'(Nat.lt_of_lt_of_le hidx hwf.len_le_tys)).tag.val)
      omega
    simp only [hnotgt, ↓reduceIte]
    cases hden : denote ⟨sum_idx.val, hidx⟩ with
    | unit =>
      have hne := hwf.tag_ne_sum_of_not_sum ⟨sum_idx.val, hidx⟩ (by intro _ _; rw [hden]; nofun)
      have hb :
          ((tys.val[sum_idx.val]'(Nat.lt_of_lt_of_le hidx hwf.len_le_tys)).tag != types.TY_SUM) =
            true := by simp [hne]
      simp [hb]
    | prod A B =>
      have hne := hwf.tag_ne_sum_of_not_sum ⟨sum_idx.val, hidx⟩ (by intro _ _; rw [hden]; nofun)
      have hb :
          ((tys.val[sum_idx.val]'(Nat.lt_of_lt_of_le hidx hwf.len_le_tys)).tag != types.TY_SUM) =
            true := by simp [hne]
      simp [hb]
    | sum A B =>
      obtain ⟨hl, hr, he_tag, hA, hB⟩ := hwf.sum_children ⟨sum_idx.val, hidx⟩ hden
      dsimp only at hl hr he_tag hA hB
      have hb :
          ((tys.val[sum_idx.val]'(Nat.lt_of_lt_of_le hidx hwf.len_le_tys)).tag != types.TY_SUM) =
            false := by simp [he_tag]
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [child_widths_refines]
      have hch :
          (tys.val[sum_idx.val]'(Nat.lt_of_lt_of_le hidx hwf.len_le_tys)).left.val < len.val ∧
          (tys.val[sum_idx.val]'(Nat.lt_of_lt_of_le hidx hwf.len_le_tys)).right.val < len.val :=
        ⟨by omega, by omega⟩
      simp only [hlen_le, hch, ↓reduceDIte]
      refine ⟨_, _, rfl, ?_, ?_⟩
      · rw [(hwf.entry_wf ⟨_, hch.1⟩).1, hA]
      · rw [(hwf.entry_wf ⟨_, hch.2⟩).1, hB]
  · have hge : sum_idx.val ≥ len.val := by omega
    simp [hidx, hge]

/-- `ty_pad_left` never panics on any inputs. -/
theorem ty_pad_left_total
    (tys : Slice types.TyEntry) (len : Std.Usize) (sum_idx : Std.U32) :
    ∃ res, types.ty_pad_left tys len sum_idx = ok res := by
  unfold types.ty_pad_left
  obtain ⟨r, hr⟩ := sum_widths_total tys len sum_idx
  rw [hr, bind_tc_ok]
  cases r with
  | Err e => exact ⟨_, rfl⟩
  | Ok p =>
    rcases p with ⟨lw, rw_⟩
    obtain ⟨m, hm, hm_val⟩ := max_refines lw rw_
    obtain ⟨d, hd, _⟩ : ∃ d, (m - lw) = ok d ∧ d.val = m.val - lw.val := by
      apply WP.spec_imp_exists
      have hle : lw.val ≤ m.val := by omega
      step as ⟨d, hd_val⟩
      exact hd_val
    refine ⟨core.result.Result.Ok d, ?_⟩
    show (do let i ← types.max lw rw_; let i1 ← i - lw; ok (core.result.Result.Ok i1)) = _
    rw [hm, bind_tc_ok, hd, bind_tc_ok]

theorem ty_pad_left_refines
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (len : Std.Usize) (denote : Fin len.val → Simplicity.Ty)
    (hwf : WfTyArena tys tmrs len.val denote)
    (sum_idx : Std.U32) :
    if hidx : sum_idx.val < len.val then
      match denote ⟨sum_idx.val, hidx⟩ with
      | .sum A B =>
        ∃ p, types.ty_pad_left tys len sum_idx = ok (core.result.Result.Ok p) ∧
          p.val = Simplicity.Ty.padL A B
      | .unit | .prod _ _ =>
        types.ty_pad_left tys len sum_idx = ok (core.result.Result.Err types.TyError.NotSum)
    else
      types.ty_pad_left tys len sum_idx = ok (core.result.Result.Err types.TyError.OutOfBounds) := by
  unfold types.ty_pad_left
  have hsw := sum_widths_refines tys tmrs len denote hwf sum_idx
  by_cases hidx : sum_idx.val < len.val
  · simp only [hidx, ↓reduceDIte] at hsw ⊢
    cases hden : denote ⟨sum_idx.val, hidx⟩ with
    | unit => simp only [hden] at hsw; simp [hsw]
    | prod A B => simp only [hden] at hsw; simp [hsw]
    | sum A B =>
      simp only [hden] at hsw
      obtain ⟨lw, rw_, hsw_eq, hlw, hrw⟩ := hsw
      obtain ⟨m, hm, hm_val⟩ := max_refines lw rw_
      obtain ⟨p, hp, hp_val⟩ : ∃ p, (m - lw) = ok p ∧ p.val = m.val - lw.val := by
        apply WP.spec_imp_exists
        have hle : lw.val ≤ m.val := by omega
        step as ⟨p, hp_val⟩
        exact hp_val
      refine ⟨p, by simp [hsw_eq, hm, hp], ?_⟩
      simp only [Simplicity.Ty.padL]; omega
  · simp only [hidx, ↓reduceDIte] at hsw ⊢
    simp [hsw]

/-- `ty_pad_right` never panics on any inputs. -/
theorem ty_pad_right_total
    (tys : Slice types.TyEntry) (len : Std.Usize) (sum_idx : Std.U32) :
    ∃ res, types.ty_pad_right tys len sum_idx = ok res := by
  unfold types.ty_pad_right
  obtain ⟨r, hr⟩ := sum_widths_total tys len sum_idx
  rw [hr, bind_tc_ok]
  cases r with
  | Err e => exact ⟨_, rfl⟩
  | Ok p =>
    rcases p with ⟨lw, rw_⟩
    obtain ⟨m, hm, hm_val⟩ := max_refines lw rw_
    obtain ⟨d, hd, _⟩ : ∃ d, (m - rw_) = ok d ∧ d.val = m.val - rw_.val := by
      apply WP.spec_imp_exists
      have hle : rw_.val ≤ m.val := by omega
      step as ⟨d, hd_val⟩
      exact hd_val
    refine ⟨core.result.Result.Ok d, ?_⟩
    show (do let i ← types.max lw rw_; let i1 ← i - rw_; ok (core.result.Result.Ok i1)) = _
    rw [hm, bind_tc_ok, hd, bind_tc_ok]

theorem ty_pad_right_refines
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (len : Std.Usize) (denote : Fin len.val → Simplicity.Ty)
    (hwf : WfTyArena tys tmrs len.val denote)
    (sum_idx : Std.U32) :
    if hidx : sum_idx.val < len.val then
      match denote ⟨sum_idx.val, hidx⟩ with
      | .sum A B =>
        ∃ p, types.ty_pad_right tys len sum_idx = ok (core.result.Result.Ok p) ∧
          p.val = Simplicity.Ty.padR A B
      | .unit | .prod _ _ =>
        types.ty_pad_right tys len sum_idx = ok (core.result.Result.Err types.TyError.NotSum)
    else
      types.ty_pad_right tys len sum_idx = ok (core.result.Result.Err types.TyError.OutOfBounds) := by
  unfold types.ty_pad_right
  have hsw := sum_widths_refines tys tmrs len denote hwf sum_idx
  by_cases hidx : sum_idx.val < len.val
  · simp only [hidx, ↓reduceDIte] at hsw ⊢
    cases hden : denote ⟨sum_idx.val, hidx⟩ with
    | unit => simp only [hden] at hsw; simp [hsw]
    | prod A B => simp only [hden] at hsw; simp [hsw]
    | sum A B =>
      simp only [hden] at hsw
      obtain ⟨lw, rw_, hsw_eq, hlw, hrw⟩ := hsw
      obtain ⟨m, hm, hm_val⟩ := max_refines lw rw_
      obtain ⟨p, hp, hp_val⟩ : ∃ p, (m - rw_) = ok p ∧ p.val = m.val - rw_.val := by
        apply WP.spec_imp_exists
        have hle : rw_.val ≤ m.val := by omega
        step as ⟨p, hp_val⟩
        exact hp_val
      refine ⟨p, by simp [hsw_eq, hm, hp], ?_⟩
      simp only [Simplicity.Ty.padR]; omega
  · simp only [hidx, ↓reduceDIte] at hsw ⊢
    simp [hsw]

/-! ### 10. Word type builder (`ty_push_word`) -/

private theorem ty_push_word_loop_spec
    (tys₀ : Slice types.TyEntry) (tmrs₀ : Slice (Array Std.U8 32#usize))
    (start : Std.Usize) (denote₀ : Fin start.val → Simplicity.Ty)
    (hwf₀ : WfTyArena tys₀ tmrs₀ start.val denote₀)
    (n : Std.U32)
    (tysInit : Slice types.TyEntry) (tmrsInit : Slice (Array Std.U8 32#usize))
    (lenInit : Std.Usize) (curInit : Std.U32)
    (hlenInit : lenInit.val = start.val + 2)
    (hcurInit : curInit.val = start.val + 1)
    (htysInit : tysInit.length = tys₀.length)
    (htmrsInit : tmrsInit.length = tmrs₀.length)
    (hprefInit : ∀ (j : Nat) (hj : j < start.val),
      tysInit.val[j]'(by simp only [Slice.length] at htysInit; have := hwf₀.len_le_tys; simp only [Slice.length] at this; omega) =
        tys₀.val[j]'(Nat.lt_of_lt_of_le hj hwf₀.len_le_tys) ∧
      tmrsInit.val[j]'(by simp only [Slice.length] at htmrsInit; have := hwf₀.len_le_tmrs; simp only [Slice.length] at this; omega) =
        tmrs₀.val[j]'(Nat.lt_of_lt_of_le hj hwf₀.len_le_tmrs))
    (denoteInit : Fin lenInit.val → Simplicity.Ty)
    (hwfInit : WfTyArena tysInit tmrsInit lenInit.val denoteInit)
    (hdenPrefInit : ∀ (j : Nat) (hj : j < start.val),
      denoteInit ⟨j, by omega⟩ = denote₀ ⟨j, hj⟩)
    (hdenCurInit : denoteInit ⟨curInit.val, by omega⟩ = Simplicity.Ty.word 0) :
    types.ty_push_word_loop tysInit tmrsInit lenInit n start curInit 0#u32
      ⦃ fun (res, tys', tmrs', len') =>
        ∃ (htys' : tys'.length = tys₀.length)
          (htmrs' : tmrs'.length = tmrs₀.length),
        (∀ (j : Nat) (hj : j < start.val),
          tys'.val[j]'(by simp only [Slice.length] at htys'; have := hwf₀.len_le_tys; simp only [Slice.length] at this; omega) =
            tys₀.val[j]'(Nat.lt_of_lt_of_le hj hwf₀.len_le_tys) ∧
          tmrs'.val[j]'(by simp only [Slice.length] at htmrs'; have := hwf₀.len_le_tmrs; simp only [Slice.length] at this; omega) =
            tmrs₀.val[j]'(Nat.lt_of_lt_of_le hj hwf₀.len_le_tmrs)) ∧
        match res with
        | core.result.Result.Ok idx =>
          ∃ (hlen' : len'.val = start.val + n.val + 2)
            (hidx : idx.val = start.val + n.val + 1)
            (denote' : Fin len'.val → Simplicity.Ty)
            (hwf' : WfTyArena tys' tmrs' len'.val denote'),
            (∀ (j : Nat) (hj : j < start.val), denote' ⟨j, by omega⟩ = denote₀ ⟨j, hj⟩) ∧
            denote' ⟨idx.val, by omega⟩ = Simplicity.Ty.word n.val ∧
            (tys'.val[idx.val]'(Nat.lt_of_lt_of_le (by omega) hwf'.len_le_tys)).bit_width.val =
              2 ^ n.val ∧
            toBytesList (tmrs'.val[idx.val]'(Nat.lt_of_lt_of_le (by omega) hwf'.len_le_tmrs)) =
              (Simplicity.Merkle.typeRoot (.word n.val)).toBytes
        | core.result.Result.Err _ =>
          ¬ (start.val + n.val + 2 ≤ tys₀.length ∧
             start.val + n.val + 2 ≤ tmrs₀.length ∧
             start.val + n.val + 1 ≤ U32.max ∧
             2 ^ n.val ≤ types.MAX_CELLS.val) ∧
          len' = start ∧
          WfTyArena tys' tmrs' start.val denote₀ ⦄ := by
  unfold types.ty_push_word_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, _, _, i) => n.val - i.val)
    (inv := fun (tysK, tmrsK, lenK, curK, iK) =>
      ∃ (hi : iK.val ≤ n.val)
        (hlenK : lenK.val = start.val + iK.val + 2)
        (hcurK : curK.val = start.val + iK.val + 1)
        (htysK : tysK.length = tys₀.length)
        (htmrsK : tmrsK.length = tmrs₀.length)
        (denoteK : Fin lenK.val → Simplicity.Ty),
        (∀ (j : Nat) (hj : j < start.val),
          tysK.val[j]'(by simp only [Slice.length] at htysK; have := hwf₀.len_le_tys; simp only [Slice.length] at this; omega) =
            tys₀.val[j]'(Nat.lt_of_lt_of_le hj hwf₀.len_le_tys) ∧
          tmrsK.val[j]'(by simp only [Slice.length] at htmrsK; have := hwf₀.len_le_tmrs; simp only [Slice.length] at this; omega) =
            tmrs₀.val[j]'(Nat.lt_of_lt_of_le hj hwf₀.len_le_tmrs)) ∧
        WfTyArena tysK tmrsK lenK.val denoteK ∧
        (∀ (j : Nat) (hj : j < start.val), denoteK ⟨j, by omega⟩ = denote₀ ⟨j, hj⟩) ∧
        denoteK ⟨curK.val, by omega⟩ = Simplicity.Ty.word iK.val)
  · rintro ⟨tysK, tmrsK, lenK, curK, iK⟩
      ⟨hi, hlenK, hcurK, htysK, htmrsK, denoteK, hprefK, hwfK, hdenPrefK, hdenCurK⟩
    unfold types.ty_push_word_loop.body
    by_cases hlt : iK < n
    · have hi_lt : iK.val < n.val := by simpa using hlt
      simp only [hlt, ↓reduceIte]
      obtain ⟨r, tys1, tmrs1, len1, hpush, htys1, htmrs1, hpush_spec⟩ :=
        ty_push_prod_refines tysK tmrsK lenK denoteK hwfK curK curK
      rw [hpush, bind_tc_ok]
      cases r with
      | Ok c =>
        obtain ⟨hl, hr, hlen1, hc, _, _, _, _, hpref1, hwf1⟩ := hpush_spec
        have hi_add_le : iK.val + 1 ≤ U32.max := by
          have := n.hBounds; change n.val < 2 ^ 32 at this; rw [u32_max_eq]; omega
        obtain ⟨i1, hi1, hi1_val⟩ : ∃ i1, (iK + 1#u32) = ok i1 ∧ i1.val = iK.val + 1 := by
          apply WP.spec_imp_exists
          step as ⟨i1, hi1_val⟩
          exact hi1_val
        change (do let i1 ← iK + 1#u32; ok (ControlFlow.cont (tys1, tmrs1, len1, c, i1))) ⦃ _ ⦄
        rw [hi1, bind_tc_ok, WP.spec_ok]
        show (∃ (hi : i1.val ≤ n.val) (hlen1' : len1.val = start.val + i1.val + 2)
                (hcur1 : c.val = start.val + i1.val + 1)
                (htys1' : tys1.length = tys₀.length) (htmrs1' : tmrs1.length = tmrs₀.length)
                (denote1 : Fin len1.val → Simplicity.Ty), _) ∧
             n.val - i1.val < n.val - iK.val
        refine ⟨⟨by omega, by omega, by omega, htys1.trans htysK, htmrs1.trans htmrsK,
          fun j => extendDenote denoteK
            (.prod (denoteK ⟨curK.val, hl⟩) (denoteK ⟨curK.val, hr⟩)) ⟨j.val, by omega⟩,
          ?_, hwf1, ?_, ?_⟩, by omega⟩
        · intro j hj
          have ⟨h1, h2⟩ := hpref1 j (by omega)
          have ⟨h3, h4⟩ := hprefK j hj
          exact ⟨h1.trans h3, h2.trans h4⟩
        · intro j hj
          simp only [extendDenote, show j < lenK.val by omega, ↓reduceDIte]
          exact hdenPrefK j hj
        · simp only [extendDenote, show ¬ (c.val < lenK.val) by omega, ↓reduceDIte,
            hdenCurK, hi1_val, Simplicity.Ty.word]
      | Err e =>
        obtain ⟨hfail, hlen1_eq, htys1_eq, htmrs1_eq⟩ := hpush_spec
        subst len1 tys1 tmrs1
        change ok (ControlFlow.done (core.result.Result.Err e, tysK, tmrsK, start)) ⦃ _ ⦄
        rw [WP.spec_ok]
        refine ⟨htysK, htmrsK, hprefK, ?_, rfl, ?_⟩
        · rintro ⟨h1, h2, h3, h4⟩
          apply hfail
          refine ⟨by omega, by omega, ?_, by omega, by omega, by omega⟩
          have hpow : 2 ^ (iK.val + 1) ≤ 2 ^ n.val := Nat.pow_le_pow_right (by decide) (by omega)
          have hbs : (Simplicity.Ty.prod (denoteK ⟨curK.val, by omega⟩)
              (denoteK ⟨curK.val, by omega⟩)).bitSize = 2 ^ (iK.val + 1) := by
            rw [hdenCurK]
            exact Simplicity.Ty.word_bitSize (iK.val + 1)
          omega
        · exact hwf₀.of_prefix_eq (by rw [htysK]; exact hwf₀.len_le_tys)
            (by rw [htmrsK]; exact hwf₀.len_le_tmrs) hprefK
    · have hi_eq : iK.val = n.val := by simp at hlt; omega
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      refine ⟨htysK, htmrsK, hprefK, by omega, by omega, denoteK, hwfK, hdenPrefK, ?_, ?_, ?_⟩
      · simpa [hi_eq] using hdenCurK
      · have hcur_wf := hwfK.entry_wf ⟨curK.val, by omega⟩
        rw [hcur_wf.1, hdenCurK, hi_eq, Simplicity.Ty.word_bitSize]
      · have hcur_wf := hwfK.entry_wf ⟨curK.val, by omega⟩
        rw [hcur_wf.2.2.1, hdenCurK, hi_eq]
  · exact ⟨Nat.zero_le _, by simpa using hlenInit, by simpa using hcurInit,
      htysInit, htmrsInit, denoteInit, hprefInit, hwfInit, hdenPrefInit, hdenCurInit⟩

theorem ty_push_word_refines
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (len : Std.Usize) (denote : Fin len.val → Simplicity.Ty)
    (hwf : WfTyArena tys tmrs len.val denote)
    (n : Std.U32) :
    ∃ res tys' tmrs' len',
      types.ty_push_word tys tmrs len n = ok (res, tys', tmrs', len') ∧
      ∃ (htys' : tys'.length = tys.length)
        (htmrs' : tmrs'.length = tmrs.length),
      (∀ (j : Nat) (hj : j < len.val),
        tys'.val[j]'(by simp only [Slice.length] at htys'; have := hwf.len_le_tys; simp only [Slice.length] at this; omega) =
          tys.val[j]'(Nat.lt_of_lt_of_le hj hwf.len_le_tys) ∧
        tmrs'.val[j]'(by simp only [Slice.length] at htmrs'; have := hwf.len_le_tmrs; simp only [Slice.length] at this; omega) =
          tmrs.val[j]'(Nat.lt_of_lt_of_le hj hwf.len_le_tmrs)) ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (hlen' : len'.val = len.val + n.val + 2)
          (hidx : idx.val = len.val + n.val + 1)
          (denote' : Fin len'.val → Simplicity.Ty)
          (hwf' : WfTyArena tys' tmrs' len'.val denote'),
          (∀ (j : Nat) (hj : j < len.val), denote' ⟨j, by omega⟩ = denote ⟨j, hj⟩) ∧
          denote' ⟨idx.val, by omega⟩ = Simplicity.Ty.word n.val ∧
          (tys'.val[idx.val]'(Nat.lt_of_lt_of_le (by omega) hwf'.len_le_tys)).bit_width.val =
            2 ^ n.val ∧
          toBytesList (tmrs'.val[idx.val]'(Nat.lt_of_lt_of_le (by omega) hwf'.len_le_tmrs)) =
            (Simplicity.Merkle.typeRoot (.word n.val)).toBytes
      | core.result.Result.Err _ =>
        ¬ (len.val + n.val + 2 ≤ tys.length ∧
           len.val + n.val + 2 ≤ tmrs.length ∧
           len.val + n.val + 1 ≤ U32.max ∧
           2 ^ n.val ≤ types.MAX_CELLS.val) ∧
        len' = len ∧
        WfTyArena tys' tmrs' len.val denote := by
  obtain ⟨r, tys1, tmrs1, len1, hpush1, htys1, htmrs1, hspec1⟩ :=
    ty_push_unit_refines tys tmrs len denote hwf
  cases r with
  | Err e =>
    obtain ⟨_, hfail1, hlen1_eq, htys1_eq, htmrs1_eq⟩ := hspec1
    subst len1 tys1 tmrs1
    have heval : types.ty_push_word tys tmrs len n =
        ok (core.result.Result.Err e, tys, tmrs, len) := by
      unfold types.ty_push_word; rw [hpush1, bind_tc_ok]; rfl
    refine ⟨core.result.Result.Err e, tys, tmrs, len, heval, rfl, rfl,
      fun _ _ => ⟨rfl, rfl⟩, ?_, rfl, hwf⟩
    rintro ⟨h1, h2, h3, _⟩; exact hfail1 ⟨by omega, by omega, by omega⟩
  | Ok uIdx =>
    obtain ⟨hlen1, huIdx, _, _, _, hpref1, hwf1⟩ := hspec1
    set denote1 : Fin len1.val → Simplicity.Ty :=
      fun i => extendDenote denote .unit ⟨i.val, by omega⟩
    obtain ⟨r1, tys2, tmrs2, len2, hpush2, htys2, htmrs2, hspec2⟩ :=
      ty_push_sum_refines tys1 tmrs1 len1 denote1 hwf1 uIdx uIdx
    cases r1 with
    | Err e =>
      obtain ⟨hfail2, hlen2_eq, htys2_eq, htmrs2_eq⟩ := hspec2
      subst len2 tys2 tmrs2
      have heval : types.ty_push_word tys tmrs len n =
          ok (core.result.Result.Err e, tys1, tmrs1, len) := by
        unfold types.ty_push_word
        rw [hpush1, bind_tc_ok]
        show (do let (r1, tys2, tmrs2, len2) ← types.ty_push_sum tys1 tmrs1 len1 uIdx uIdx; _) = _
        rw [hpush2, bind_tc_ok]; rfl
      refine ⟨core.result.Result.Err e, tys1, tmrs1, len, heval, htys1, htmrs1, hpref1,
        ?_, rfl, ?_⟩
      · rintro ⟨h1, h2, h3, _⟩
        apply hfail2
        refine ⟨by omega, by omega, ?_, by omega, by omega, by omega⟩
        have hdenu : denote1 ⟨uIdx.val, by omega⟩ = .unit := by
          simp [denote1, extendDenote, huIdx]
        rw [hdenu]; simp [Simplicity.Ty.bitSize, max_cells_val]
      · exact hwf.of_prefix_eq (by rw [htys1]; exact hwf.len_le_tys)
          (by rw [htmrs1]; exact hwf.len_le_tmrs) hpref1
    | Ok w0Idx =>
      obtain ⟨hl2, hr2, hlen2, hw0Idx, _, _, _, _, hpref2, hwf2⟩ := hspec2
      have hpref12 : ∀ (j : Nat) (hj : j < len.val),
          tys2.val[j]'(by simp only [Slice.length] at htys1 htys2; have := hwf.len_le_tys; simp only [Slice.length] at this; omega) =
            tys.val[j]'(Nat.lt_of_lt_of_le hj hwf.len_le_tys) ∧
          tmrs2.val[j]'(by simp only [Slice.length] at htmrs1 htmrs2; have := hwf.len_le_tmrs; simp only [Slice.length] at this; omega) =
            tmrs.val[j]'(Nat.lt_of_lt_of_le hj hwf.len_le_tmrs) := by
        intro j hj
        have ⟨h1, h2⟩ := hpref2 j (by omega)
        have ⟨h3, h4⟩ := hpref1 j hj
        exact ⟨h1.trans h3, h2.trans h4⟩
      set denote2 : Fin len2.val → Simplicity.Ty :=
        fun i => extendDenote denote1
          (.sum (denote1 ⟨uIdx.val, hl2⟩) (denote1 ⟨uIdx.val, hr2⟩)) ⟨i.val, by omega⟩
      have hdenPref2 : ∀ (j : Nat) (hj : j < len.val),
          denote2 ⟨j, by omega⟩ = denote ⟨j, hj⟩ := by
        intro j hj
        simp [denote2, denote1, extendDenote, hj, show j < len1.val by omega]
      have hdenCur2 : denote2 ⟨w0Idx.val, by omega⟩ = Simplicity.Ty.word 0 := by
        simp [denote2, denote1, extendDenote, hw0Idx, huIdx, hlen1,
          Simplicity.Ty.word, Simplicity.Ty.two]
      obtain ⟨⟨res, tys', tmrs', len'⟩, hloop, hpost⟩ :=
        WP.spec_imp_exists
          (ty_push_word_loop_spec tys tmrs len denote hwf n tys2 tmrs2 len2 w0Idx
            (by omega) (by omega) (htys2.trans htys1) (htmrs2.trans htmrs1)
            hpref12 denote2 hwf2 hdenPref2 hdenCur2)
      have heval : types.ty_push_word tys tmrs len n = ok (res, tys', tmrs', len') := by
        unfold types.ty_push_word
        rw [hpush1, bind_tc_ok]
        show (do let (r1, tys2, tmrs2, len2) ← types.ty_push_sum tys1 tmrs1 len1 uIdx uIdx; _) = _
        rw [hpush2, bind_tc_ok]
        exact hloop
      exact ⟨res, tys', tmrs', len', heval, hpost⟩

/-- `ty_push_word` never panics on any inputs. -/
theorem ty_push_word_total
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (len : Std.Usize) (n : Std.U32) :
    ∃ res tys' tmrs' len',
      types.ty_push_word tys tmrs len n = ok (res, tys', tmrs', len') := by
  obtain ⟨r, tys1, tmrs1, len1, h1⟩ := ty_push_unit_total tys tmrs len
  cases r with
  | Err e =>
    refine ⟨core.result.Result.Err e, tys1, tmrs1, len1, ?_⟩
    unfold types.ty_push_word; rw [h1, bind_tc_ok]; rfl
  | Ok uIdx =>
    obtain ⟨r1, tys2, tmrs2, len2, h2⟩ := ty_push_sum_total tys1 tmrs1 len1 uIdx uIdx
    cases r1 with
    | Err e =>
      refine ⟨core.result.Result.Err e, tys2, tmrs2, len, ?_⟩
      unfold types.ty_push_word; rw [h1, bind_tc_ok]
      show (do let (r1, tys2, tmrs2, len2) ← types.ty_push_sum tys1 tmrs1 len1 uIdx uIdx; _) = _
      rw [h2, bind_tc_ok]; rfl
    | Ok w0Idx =>
      have hloop_spec :
          types.ty_push_word_loop tys2 tmrs2 len2 n len w0Idx 0#u32 ⦃ fun _ => True ⦄ := by
        unfold types.ty_push_word_loop
        apply loop.spec_decr_nat
          (measure := fun (_, _, _, _, i) => n.val - i.val)
          (inv := fun (_, _, _, _, i) => i.val ≤ n.val)
        · rintro ⟨tysK, tmrsK, lenK, curK, iK⟩ hi
          unfold types.ty_push_word_loop.body
          by_cases hlt : iK < n
          · have hi_lt : iK.val < n.val := by simpa using hlt
            simp only [hlt, ↓reduceIte]
            obtain ⟨r2, tys3, tmrs3, len3, h3⟩ := ty_push_prod_total tysK tmrsK lenK curK curK
            rw [h3, bind_tc_ok]
            cases r2 with
            | Ok c =>
              have hi_add_le : iK.val + 1 ≤ U32.max := by
                have := n.hBounds; change n.val < 2 ^ 32 at this; rw [u32_max_eq]; omega
              obtain ⟨i1, hi1, hi1_val⟩ : ∃ i1, (iK + 1#u32) = ok i1 ∧ i1.val = iK.val + 1 := by
                apply WP.spec_imp_exists
                step as ⟨i1, hi1_val⟩
                exact hi1_val
              change (do let i1 ← iK + 1#u32; ok (ControlFlow.cont (tys3, tmrs3, len3, c, i1))) ⦃ _ ⦄
              rw [hi1, bind_tc_ok, WP.spec_ok]
              show i1.val ≤ n.val ∧ n.val - i1.val < n.val - iK.val
              exact ⟨by omega, by omega⟩
            | Err e =>
              change ok (ControlFlow.done (core.result.Result.Err e, tys3, tmrs3, len)) ⦃ _ ⦄
              rw [WP.spec_ok]
              trivial
          · simp only [hlt, ↓reduceIte, WP.spec_ok]
        · exact Nat.zero_le _
      obtain ⟨⟨res, tys', tmrs', len'⟩, hloop, _⟩ := WP.spec_imp_exists hloop_spec
      refine ⟨res, tys', tmrs', len', ?_⟩
      unfold types.ty_push_word; rw [h1, bind_tc_ok]
      show (do let (r1, tys2, tmrs2, len2) ← types.ty_push_sum tys1 tmrs1 len1 uIdx uIdx; _) = _
      rw [h2, bind_tc_ok]; exact hloop

end SimplicityCore.Verification.Types
