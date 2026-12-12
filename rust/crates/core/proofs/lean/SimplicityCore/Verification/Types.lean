/- Total-correctness refinement proofs for `simplicity_core::types`
against the pure-kernel specifications `Simplicity.Ty` and `Simplicity.Merkle`.

Defines the type-arena invariant `WfTyArena` and proves panic-freedom and exact
functional refinement for all 10 public `types::*` functions (`ty_unit_entry`,
`ty_sum_entry`, `ty_prod_entry`, `ty_push_unit`, `ty_push_sum`, `ty_push_prod`,
`ty_bit_width`, `ty_pad_left`, `ty_pad_right`, `ty_push_word`), including
rollback preservation on error. -/
import SimplicityCore.Verification.Common
import SimplicityCore.Spec.Ty
import SimplicityCore.Spec.MerkleRoot
import SimplicityCore.Verification.Merkle

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common
open SimplicityCore.Verification.Sha256
open SimplicityCore.Verification.Merkle

namespace SimplicityCore.Verification.Types

open simplicity_core

local notation "TyEntries" => Slice types.TyEntry
local notation "TyRoots" => Slice (Array Std.U8 32#usize)

/-! ### Extracted constant values -/
private theorem max_cells_val : types.MAX_CELLS.val = 2147483647 := by unfold types.MAX_CELLS; decide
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
structure WfTyArena (tys : TyEntries) (tmrs : TyRoots) (len : Nat)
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

/-- `tys[idx]` is a live type-arena entry with tag `tag` and children `(l, r)`. -/
def IsTyTag (tys : TyEntries) (tyLen : Nat) (hLen : tyLen ≤ tys.length)
    (idx tag l r : Std.U32) : Prop :=
  ∃ (h : idx.val < tyLen), let e := tys.val[idx.val]'(Nat.lt_of_lt_of_le h hLen)
    e.tag = tag ∧ e.left = l ∧ e.right = r

theorem wfTy_sum_of_tag {tys : TyEntries} {tmrs : TyRoots}
    {tyLen : Nat} {tyDenote : Fin tyLen → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs tyLen tyDenote) (i : Fin tyLen)
    (htag : (tys.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_tys)).tag = types.TY_SUM) :
    let e := tys.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_tys)
    ∃ (hl : e.left.val < i.val) (hr : e.right.val < i.val),
      tyDenote i = .sum (tyDenote ⟨e.left.val, by omega⟩) (tyDenote ⟨e.right.val, by omega⟩) := by
  rcases (hwf.entry_wf i).2.2.2 with ⟨ht, _⟩ | ⟨hl, hr, _, hs⟩ | ⟨_, _, ht, _⟩
  · exact absurd (ht.symm.trans htag) ty_unit_ne_sum
  · exact ⟨hl, hr, hs⟩
  · exact absurd (htag.symm.trans ht) ty_sum_ne_prod

theorem wfTy_prod_of_tag {tys : TyEntries} {tmrs : TyRoots}
    {tyLen : Nat} {tyDenote : Fin tyLen → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs tyLen tyDenote) (i : Fin tyLen)
    (htag : (tys.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_tys)).tag = types.TY_PROD) :
    let e := tys.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_tys)
    ∃ (hl : e.left.val < i.val) (hr : e.right.val < i.val),
      tyDenote i = .prod (tyDenote ⟨e.left.val, by omega⟩) (tyDenote ⟨e.right.val, by omega⟩) := by
  rcases (hwf.entry_wf i).2.2.2 with ⟨ht, _⟩ | ⟨_, _, ht, _⟩ | ⟨hl, hr, _, hp⟩
  · exact absurd (ht.symm.trans htag) ty_unit_ne_prod
  · exact absurd (ht.symm.trans htag) ty_sum_ne_prod
  · exact ⟨hl, hr, hp⟩

theorem IsTyTag.unique {tys : TyEntries} {tyLen : Nat}
    {hLen : tyLen ≤ tys.length} {idx tag l₁ r₁ l₂ r₂ : Std.U32}
    (h₁ : IsTyTag tys tyLen hLen idx tag l₁ r₁)
    (h₂ : IsTyTag tys tyLen hLen idx tag l₂ r₂) :
    l₁ = l₂ ∧ r₁ = r₂ := by
  rcases h₁ with ⟨_, _, hl₁, hr₁⟩
  rcases h₂ with ⟨_, _, hl₂, hr₂⟩
  exact ⟨hl₁.symm.trans hl₂, hr₁.symm.trans hr₂⟩

theorem IsTyTag.sum_denote {tys : TyEntries} {tmrs : TyRoots}
    {tyLen : Nat} {tyDenote : Fin tyLen → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs tyLen tyDenote) {idx l r : Std.U32}
    (h : IsTyTag tys tyLen hwf.len_le_tys idx types.TY_SUM l r) :
    ∃ (hidx : idx.val < tyLen) (hl : l.val < tyLen) (hr : r.val < tyLen),
      tyDenote ⟨idx.val, hidx⟩ = .sum (tyDenote ⟨l.val, hl⟩) (tyDenote ⟨r.val, hr⟩) := by
  rcases h with ⟨hidx, htag, hl_eq, hr_eq⟩
  obtain ⟨hl, hr, hsum⟩ := wfTy_sum_of_tag hwf ⟨idx.val, hidx⟩ htag
  dsimp only at hl hr hsum
  have hl' : l.val < tyLen := by rw [← hl_eq]; omega
  have hr' : r.val < tyLen := by rw [← hr_eq]; omega
  refine ⟨hidx, hl', hr', ?_⟩
  simpa only [hl_eq, hr_eq] using hsum

theorem IsTyTag.prod_denote {tys : TyEntries}
    {tmrs : TyRoots}
    {tyLen : Nat} {tyDenote : Fin tyLen → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs tyLen tyDenote) {idx l r : Std.U32}
    (h : IsTyTag tys tyLen hwf.len_le_tys idx types.TY_PROD l r) :
    ∃ (hidx : idx.val < tyLen) (hl : l.val < tyLen) (hr : r.val < tyLen),
      tyDenote ⟨idx.val, hidx⟩ = .prod (tyDenote ⟨l.val, hl⟩) (tyDenote ⟨r.val, hr⟩) := by
  rcases h with ⟨hidx, htag, hl_eq, hr_eq⟩
  obtain ⟨hl, hr, hprod⟩ := wfTy_prod_of_tag hwf ⟨idx.val, hidx⟩ htag
  dsimp only at hl hr hprod
  have hl' : l.val < tyLen := by rw [← hl_eq]; omega
  have hr' : r.val < tyLen := by rw [← hr_eq]; omega
  refine ⟨hidx, hl', hr', ?_⟩
  simpa only [hl_eq, hr_eq] using hprod

theorem WfTyArena.empty (tys : TyEntries) (tmrs : TyRoots) :
    WfTyArena tys tmrs 0 (fun i => Fin.elim0 i) where
  len_le_tys := Nat.zero_le _
  len_le_tmrs := Nat.zero_le _
  entry_wf i := Fin.elim0 i

theorem WfTyArena.of_prefix_eq {tys tys' : TyEntries} {tmrs tmrs' : TyRoots}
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

theorem WfTyArena.tag_le_prod {tys : TyEntries} {tmrs : TyRoots}
    {len : Nat} {denote : Fin len → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs len denote) (i : Fin len) :
    (tys.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_tys)).tag.val ≤ types.TY_PROD.val := by
  rcases (hwf.entry_wf i).2.2.2 with ⟨ht, _⟩ | ⟨_, _, ht, _⟩ | ⟨_, _, ht, _⟩
  · rw [ht, ty_unit_val, ty_prod_val]; omega
  · rw [ht, ty_sum_val, ty_prod_val]; omega
  · rw [ht]

/-! ### Core primitive specifications -/
private theorem max_refines (a b : Std.U32) :
    ∃ r, types.max a b = ok r ∧ r.val = max a.val b.val := by
  unfold types.max; split <;> rename_i h <;> simp at h <;> exact ⟨_, rfl, by omega⟩

private theorem get_refines
    (tys : TyEntries) (len : Std.Usize) (idx : Std.U32) (err : types.TyError) :
    types.get tys len idx err =
      if hlen : len.val > tys.length then
        ok (core.result.Result.Err types.TyError.OutOfBounds)
      else if hidx : idx.val ≥ len.val then
        ok (core.result.Result.Err err)
      else
        ok (core.result.Result.Ok
          (tys.val[idx.val]'(by simp only [Slice.length] at hlen; omega))) := by
  unfold types.get
  simp only [lift, slice_len_ok, bind_tc_ok, gt_iff_lt, ge_iff_le, UScalar.lt_equiv,
    UScalar.le_equiv, Slice.len_val, U32.cast_Usize_val_eq]
  by_cases h1 : tys.length < len.val
  · simp [h1]
  · by_cases h2 : len.val ≤ idx.val
    · simp [h1, h2]
    · have hlt : idx.val < tys.val.length := by simp only [Slice.length] at h1; omega
      simp [h1, h2, show ¬ (tys.length ≤ idx.val) by omega, slice_index_eq tys (U32.cast_Usize_val_eq idx) hlt]

private theorem child_widths_refines (tys : TyEntries) (len : Std.Usize) (left right : Std.U32) :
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
  by_cases hlen : len.val > tys.length
  · simp [get_refines, hlen]
  · by_cases hl : left.val < len.val <;> by_cases hr : right.val < len.val <;>
      simp [get_refines, hlen, ge_iff_le, ← Nat.not_lt, hl, hr]

private theorem store_refines (tys : TyEntries) (tmrs : TyRoots)
    (len : Std.Usize) (entry : types.TyEntry) (tmr : Array Std.U8 32#usize) :
    ∃ res tys' tmrs' len', types.store tys tmrs len entry tmr = ok (res, tys', tmrs', len') ∧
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
  have hm : (UScalar.cast .Usize core.num.U32.MAX).val = U32.max := by
    rw [U32.cast_Usize_val_eq, u32_max_val, u32_max_eq]
  simp only [slice_len_ok, bind_tc_ok, lift, gt_iff_lt, ge_iff_le, UScalar.lt_equiv,
    UScalar.le_equiv, Slice.len_val, hm]
  by_cases h : len.val < tys.length ∧ len.val < tmrs.length ∧ len.val ≤ U32.max
  · rw [if_neg (Nat.not_le_of_gt h.1), if_neg (Nat.not_le_of_gt h.2.1), if_neg (Nat.not_lt_of_ge h.2.2)]
    obtain ⟨len1, hs, hv⟩ := usize_succ_of_index tys len h.1
    have hi : (UScalar.cast .U32 len).val = len.val := by
      apply UScalar.cast_val_mod_pow_of_inBounds_eq
      change len.val < 2 ^ 32; have := u32_max_eq; omega
    rw [slice_update_ok tys len entry h.1, bind_tc_ok, slice_update_ok tmrs len tmr h.2.1, bind_tc_ok,
      hs, bind_tc_ok]
    exact ⟨_, _, _, _, rfl, by rw [if_pos h]; exact ⟨_, rfl, hi, rfl, rfl, hv⟩⟩
  · refine ⟨core.result.Result.Err types.TyError.CapacityExceeded, tys, tmrs, len, ?_, by simp [h]⟩
    split_ifs <;> first | rfl | omega

private theorem push_node_refines (tys : TyEntries) (tmrs : TyRoots)
    (len : Std.Usize) (entry : types.TyEntry)
    (hl : entry.left.val < tmrs.val.length) (hr : entry.right.val < tmrs.val.length) :
    ∃ tmr res tys' tmrs' len', types.push_node tys tmrs len entry = ok (res, tys', tmrs', len') ∧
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
  have hgetl := slice_index_eq tmrs (U32.cast_Usize_val_eq entry.left) hl
  have hgetr := slice_index_eq tmrs (U32.cast_Usize_val_eq entry.right) hr
  simp only [lift, slice_len_ok, bind_tc_ok, ge_iff_le, UScalar.le_equiv, Slice.len_val,
    U32.cast_Usize_val_eq, Slice.length, Nat.not_le_of_gt hl, Nat.not_le_of_gt hr, ↓reduceIte]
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

private theorem push_node_total (tys : TyEntries) (tmrs : TyRoots)
    (len : Std.Usize) (entry : types.TyEntry) :
    ∃ res tys' tmrs' len', types.push_node tys tmrs len entry = ok (res, tys', tmrs', len') := by
  by_cases h : entry.left.val < tmrs.val.length ∧ entry.right.val < tmrs.val.length
  · obtain ⟨_, res, tys', tmrs', len', hpn, _, _⟩ := push_node_refines tys tmrs len entry h.1 h.2
    exact ⟨res, tys', tmrs', len', hpn⟩
  · unfold types.push_node
    simp only [lift, slice_len_ok, bind_tc_ok, ge_iff_le, UScalar.le_equiv, Slice.len_val,
      U32.cast_Usize_val_eq, Slice.length]
    split_ifs <;> first | exact ⟨_, _, _, _, rfl⟩ | omega

/-! ### Invariant preservation helpers -/
-- Old entries refer only to earlier entries. It therefore suffices to check the
-- width, root and constructor of the new entry against the old denotation.
private theorem wf_push {tys : TyEntries} {tmrs : TyRoots}
    {len : Std.Usize} {denote : Fin len.val → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs len.val denote) (ht : len.val < tys.length) (hm : len.val < tmrs.length)
    (e : types.TyEntry) (tmr : Array Std.U8 32#usize) (ty : Simplicity.Ty)
    (hb : e.bit_width.val = ty.bitSize) (hmax : e.bit_width.val ≤ types.MAX_CELLS.val)
    (hr : toBytesList tmr = (Simplicity.Merkle.typeRoot ty).toBytes)
    (hs : (e.tag = types.TY_UNIT ∧ ty = .unit) ∨
      ∃ (hl : e.left.val < len.val) (hr : e.right.val < len.val),
        let l := denote ⟨e.left.val, hl⟩
        let r := denote ⟨e.right.val, hr⟩
        (e.tag = types.TY_SUM ∧ ty = .sum l r) ∨ (e.tag = types.TY_PROD ∧ ty = .prod l r))
    (len' : Nat) (hlen : len' = len.val + 1) :
    WfTyArena (tys.set len e) (tmrs.set len tmr) len'
      (fun i => extendDenote denote ty ⟨i.val, by omega⟩) := by
  subst len'
  refine ⟨by rw [Slice.set_length]; exact ht, by rw [Slice.set_length]; exact hm, ?_⟩
  intro i
  by_cases hi : i.val < len.val
  · simp only [Slice.set_val_eq, List.getElem_set, show len.val ≠ i.val by omega, ↓reduceIte,
      extendDenote_lt denote ty i hi]
    have hp := hwf.entry_wf ⟨i.val, hi⟩
    dsimp only at hp
    refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_⟩
    rcases hp.2.2.2 with hu | ⟨hl, hr, ht, hd⟩ | ⟨hl, hr, ht, hd⟩
    · exact .inl hu
    · exact .inr (.inl ⟨hl, hr, ht, by
        simpa only [extendDenote, hi, Nat.lt_trans hl hi, Nat.lt_trans hr hi, ↓reduceDIte] using hd⟩)
    · exact .inr (.inr ⟨hl, hr, ht, by
        simpa only [extendDenote, hi, Nat.lt_trans hl hi, Nat.lt_trans hr hi, ↓reduceDIte] using hd⟩)
  · have he : i.val = len.val := by omega
    simp only [Slice.set_val_eq, List.getElem_set, he, ↓reduceIte, extendDenote, Nat.lt_irrefl, ↓reduceDIte]
    refine ⟨hb, hmax, hr, ?_⟩
    rcases hs with hu | ⟨hl, hr, hs⟩
    · exact .inl hu
    · rcases hs with ⟨ht, hd⟩ | ⟨ht, hd⟩
      · exact .inr (.inl ⟨hl, hr, ht, by simpa only [hl, hr, ↓reduceDIte] using hd⟩)
      · exact .inr (.inr ⟨hl, hr, ht, by simpa only [hl, hr, ↓reduceDIte] using hd⟩)

/-! ### 1–3. Entry constructors (`ty_unit_entry`, `ty_sum_entry`, `ty_prod_entry`) -/
theorem ty_unit_entry_refines :
    ∃ e, types.ty_unit_entry = ok e ∧
      e.tag = types.TY_UNIT ∧ e.left = 0#u32 ∧ e.right = 0#u32 ∧
      e.bit_width.val = Simplicity.Ty.unit.bitSize :=
  ⟨{ tag := types.TY_UNIT, left := 0#u32, right := 0#u32, bit_width := 0#u32 },
    rfl, rfl, rfl, rfl, rfl⟩

/-- `ty_sum_entry` never panics on any inputs. -/
theorem ty_sum_entry_total (tys : TyEntries) (len : Std.Usize) (left right : Std.U32) :
    ∃ res, types.ty_sum_entry tys len left right = ok res := by
  unfold types.ty_sum_entry; rw [child_widths_refines]
  simp only [uncurry, types.max, core.num.U32.checked_add,
    core.num.U32.overflowing_add, rust_primitives.arithmetic.overflowing_add_u32, UScalar.overflowing_add]
  repeat' first | exact ⟨_, rfl⟩ | simp only [bind_tc_ok, uncurry] | split

/-- The computed entry records both child indices, its constructor, and its exact width. -/
def BinaryEntrySpec {n : Nat} (denote : Fin n → Simplicity.Ty) (left right tag : Std.U32)
    (mk : Simplicity.Ty → Simplicity.Ty → Simplicity.Ty)
    (entry : RustM (core.result.Result types.TyEntry types.TyError)) : Prop :=
    ∃ res, entry = ok res ∧
      if h : left.val < n ∧ right.val < n then
        let ty := mk (denote ⟨left.val, h.1⟩) (denote ⟨right.val, h.2⟩)
        if ty.bitSize ≤ types.MAX_CELLS.val then
          ∃ e, res = core.result.Result.Ok e ∧
            e.tag = tag ∧ e.left = left ∧ e.right = right ∧
            e.bit_width.val = ty.bitSize
        else
          res = core.result.Result.Err types.TyError.BitWidthOverflow
      else
        res = core.result.Result.Err types.TyError.InvalidChild

theorem ty_sum_entry_refines (tys : TyEntries) (tmrs : TyRoots)
    (len : Std.Usize) (denote : Fin len.val → Simplicity.Ty)
    (hwf : WfTyArena tys tmrs len.val denote) (left right : Std.U32) :
    BinaryEntrySpec denote left right types.TY_SUM Simplicity.Ty.sum
      (types.ty_sum_entry tys len left right) := by
  unfold BinaryEntrySpec types.ty_sum_entry
  rw [child_widths_refines, dif_neg (Nat.not_lt_of_ge hwf.len_le_tys)]
  by_cases h : left.val < len.val ∧ right.val < len.val
  · rw [dif_pos h, bind_tc_ok]
    set lw := (tys.val[left.val]'(Nat.lt_of_lt_of_le h.1 hwf.len_le_tys)).bit_width
    set rw_ := (tys.val[right.val]'(Nat.lt_of_lt_of_le h.2 hwf.len_le_tys)).bit_width
    have hl := hwf.entry_wf ⟨left.val, h.1⟩
    have hr := hwf.entry_wf ⟨right.val, h.2⟩
    have hlv : lw.val = _ := hl.1; have hrv : rw_.val = _ := hr.1
    have hlm : lw.val ≤ types.MAX_CELLS.val := hl.2.1; have hrm : rw_.val ≤ types.MAX_CELLS.val := hr.2.1
    obtain ⟨m, hm, hmv⟩ := max_refines lw rw_
    obtain ⟨o, ho, hs⟩ := u32_checked_add_spec m 1#u32
    have hle : m.val + (1#u32).val ≤ U32.max := by
      have := max_cells_val; rw [u32_max_eq]; change m.val + 1 ≤ 4294967295; omega
    rw [if_pos hle] at hs
    obtain ⟨w, rfl, hw⟩ := hs
    simp only [h, true_and, ↓reduceDIte, uncurry, hm, ho, bind_tc_ok, Simplicity.Ty.bitSize, ← hlv, ← hrv]
    change w.val = m.val + 1 at hw
    split <;> rename_i hgt <;> simp at hgt
    · exact ⟨_, rfl, by rw [if_neg (by omega)]⟩
    · exact ⟨_, rfl, by rw [if_pos (by omega)]; exact ⟨_, rfl, rfl, rfl, rfl, by dsimp only; omega⟩⟩
  · simp [h]

/-- `ty_prod_entry` never panics on any inputs. -/
theorem ty_prod_entry_total (tys : TyEntries) (len : Std.Usize) (left right : Std.U32) :
    ∃ res, types.ty_prod_entry tys len left right = ok res := by
  unfold types.ty_prod_entry; rw [child_widths_refines]
  simp only [uncurry, core.num.U32.checked_add,
    core.num.U32.overflowing_add, rust_primitives.arithmetic.overflowing_add_u32, UScalar.overflowing_add]
  repeat' first | exact ⟨_, rfl⟩ | simp only [bind_tc_ok, uncurry] | split

theorem ty_prod_entry_refines (tys : TyEntries) (tmrs : TyRoots)
    (len : Std.Usize) (denote : Fin len.val → Simplicity.Ty)
    (hwf : WfTyArena tys tmrs len.val denote) (left right : Std.U32) :
    BinaryEntrySpec denote left right types.TY_PROD Simplicity.Ty.prod
      (types.ty_prod_entry tys len left right) := by
  unfold BinaryEntrySpec types.ty_prod_entry
  rw [child_widths_refines, dif_neg (Nat.not_lt_of_ge hwf.len_le_tys)]
  by_cases h : left.val < len.val ∧ right.val < len.val
  · rw [dif_pos h, bind_tc_ok]
    set lw := (tys.val[left.val]'(Nat.lt_of_lt_of_le h.1 hwf.len_le_tys)).bit_width
    set rw_ := (tys.val[right.val]'(Nat.lt_of_lt_of_le h.2 hwf.len_le_tys)).bit_width
    have hl := hwf.entry_wf ⟨left.val, h.1⟩
    have hr := hwf.entry_wf ⟨right.val, h.2⟩
    have hlv : lw.val = _ := hl.1; have hrv : rw_.val = _ := hr.1
    have hlm : lw.val ≤ types.MAX_CELLS.val := hl.2.1; have hrm : rw_.val ≤ types.MAX_CELLS.val := hr.2.1
    obtain ⟨o, ho, hs⟩ := u32_checked_add_spec lw rw_
    have hle : lw.val + rw_.val ≤ U32.max := by
      have := max_cells_val; rw [u32_max_eq]; omega
    rw [if_pos hle] at hs
    obtain ⟨w, rfl, hw⟩ := hs
    simp only [h, true_and, ↓reduceDIte, uncurry, ho, bind_tc_ok, Simplicity.Ty.bitSize, ← hlv, ← hrv]
    split <;> rename_i hgt <;> simp at hgt
    · exact ⟨_, rfl, by rw [if_neg (by omega)]⟩
    · exact ⟨_, rfl, by rw [if_pos (by omega)]; exact ⟨_, rfl, rfl, rfl, rfl, by dsimp only; omega⟩⟩
  · simp [h]

/-! ### 4–6. Arena push operations (`ty_push_unit`, `ty_push_sum`, `ty_push_prod`) -/
/-- `ty_push_unit` never panics on any inputs. -/
theorem ty_push_unit_total (tys : TyEntries) (tmrs : TyRoots) (len : Std.Usize) :
    ∃ res tys' tmrs' len', types.ty_push_unit tys tmrs len = ok (res, tys', tmrs', len') := by
  unfold types.ty_push_unit; obtain ⟨e, he, _⟩ := ty_unit_entry_refines
  obtain ⟨tmr, htmr, _⟩ := tmr_unit_refines
  obtain ⟨res, tys', tmrs', len', hstore, _⟩ := store_refines tys tmrs len e tmr
  exact ⟨res, tys', tmrs', len', by simp [he, htmr, hstore]⟩

/-- `ty_push_sum` never panics on any inputs. -/
theorem ty_push_sum_total (tys : TyEntries) (tmrs : TyRoots)
    (len : Std.Usize) (left right : Std.U32) :
    ∃ res tys' tmrs' len',
      types.ty_push_sum tys tmrs len left right = ok (res, tys', tmrs', len') := by
  unfold types.ty_push_sum; obtain ⟨r, hr⟩ := ty_sum_entry_total tys len left right
  rw [hr, bind_tc_ok]; cases r with
  | Ok e => exact push_node_total tys tmrs len e
  | Err e => exact ⟨_, _, _, _, rfl⟩

/-- `ty_push_prod` never panics on any inputs. -/
theorem ty_push_prod_total (tys : TyEntries) (tmrs : TyRoots)
    (len : Std.Usize) (left right : Std.U32) :
    ∃ res tys' tmrs' len',
      types.ty_push_prod tys tmrs len left right = ok (res, tys', tmrs', len') := by
  unfold types.ty_push_prod; obtain ⟨r, hr⟩ := ty_prod_entry_total tys len left right
  rw [hr, bind_tc_ok]; cases r with
  | Ok e => exact push_node_total tys tmrs len e
  | Err e => exact ⟨_, _, _, _, rfl⟩

theorem ty_push_unit_refines (tys : TyEntries) (tmrs : TyRoots)
    (len : Std.Usize) (denote : Fin len.val → Simplicity.Ty)
    (hwf : WfTyArena tys tmrs len.val denote) :
    ∃ res tys' tmrs' len', types.ty_push_unit tys tmrs len = ok (res, tys', tmrs', len') ∧
      ∃ (htys' : tys'.length = tys.length) (htmrs' : tmrs'.length = tmrs.length),
      match res with
      | core.result.Result.Ok idx =>
        ∃ (hlen' : len'.val = len.val + 1), idx.val = len.val ∧
          len.val < tys.length ∧ len.val < tmrs.length ∧ len.val ≤ U32.max ∧
          (∀ (j : Nat) (hj : j < len.val),
            tys'.val[j]'(Nat.lt_of_lt_of_le hj (Nat.le_trans hwf.len_le_tys (Nat.le_of_eq htys'.symm))) =
              tys.val[j]'(Nat.lt_of_lt_of_le hj hwf.len_le_tys) ∧
            tmrs'.val[j]'(Nat.lt_of_lt_of_le hj (Nat.le_trans hwf.len_le_tmrs (Nat.le_of_eq htmrs'.symm))) =
              tmrs.val[j]'(Nat.lt_of_lt_of_le hj hwf.len_le_tmrs)) ∧
          WfTyArena tys' tmrs' len'.val
            (fun i => extendDenote denote .unit ⟨i.val, by omega⟩)
      | core.result.Result.Err e =>
        e = types.TyError.CapacityExceeded ∧
        ¬ (len.val < tys.length ∧ len.val < tmrs.length ∧ len.val ≤ U32.max) ∧
        len' = len ∧ tys' = tys ∧ tmrs' = tmrs := by
  unfold types.ty_push_unit; obtain ⟨e, he, he_tag, _, _, he_bw⟩ := ty_unit_entry_refines
  obtain ⟨tmr, htmr, htmr_bytes⟩ := tmr_unit_refines
  obtain ⟨res, tys', tmrs', len', hstore, hspec⟩ := store_refines tys tmrs len e tmr
  by_cases hcap : len.val < tys.length ∧ len.val < tmrs.length ∧ len.val ≤ U32.max
  · rw [if_pos hcap] at hspec
    obtain ⟨idx, rfl, hidx, htys_eq, htmrs_eq, hlen'⟩ := hspec
    subst htys_eq htmrs_eq
    refine ⟨core.result.Result.Ok idx, tys.set len e, tmrs.set len tmr, len',
      by simp [he, htmr, hstore], Slice.set_length _ _ _, Slice.set_length _ _ _, ?_⟩
    refine ⟨hlen', hidx, hcap.1, hcap.2.1, hcap.2.2, ?_, ?_⟩
    · intro j hj; simp [Slice.set_val_eq, show len.val ≠ j by omega]
    · exact wf_push hwf hcap.1 hcap.2.1 e tmr .unit he_bw (by rw [he_bw]; exact Nat.zero_le _)
        htmr_bytes (.inl ⟨he_tag, rfl⟩) len'.val hlen'
  · rw [if_neg hcap] at hspec
    obtain ⟨rfl, htys_eq, htmrs_eq, hlen_eq⟩ := hspec
    subst tys' tmrs' len'
    exact ⟨core.result.Result.Err types.TyError.CapacityExceeded, tys, tmrs, len,
      by simp [he, htmr, hstore], rfl, rfl, rfl, hcap, rfl, rfl, rfl⟩

/-- A binary push records the exact child indices as well as the denoted type. -/
def BinaryPushSpec {tys : TyEntries} {tmrs : TyRoots}
    {len : Std.Usize} {denote : Fin len.val → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs len.val denote) (left right tag : Std.U32)
    (mk : Simplicity.Ty → Simplicity.Ty → Simplicity.Ty)
    (push : RustM (core.result.Result Std.U32 types.TyError × TyEntries ×
      TyRoots × Std.Usize)) : Prop :=
    ∃ res tys' tmrs' len', push = ok (res, tys', tmrs', len') ∧
      ∃ (htys' : tys'.length = tys.length) (htmrs' : tmrs'.length = tmrs.length),
      match res with
      | core.result.Result.Ok idx =>
        ∃ (hl : left.val < len.val) (hr : right.val < len.val) (hlen' : len'.val = len.val + 1),
          let ty := mk (denote ⟨left.val, hl⟩) (denote ⟨right.val, hr⟩)
          idx.val = len.val ∧
          ty.bitSize ≤ types.MAX_CELLS.val ∧
          len.val < tys.length ∧ len.val < tmrs.length ∧ len.val ≤ U32.max ∧
          (∀ (j : Nat) (hj : j < len.val),
            tys'.val[j]'(Nat.lt_of_lt_of_le hj (Nat.le_trans hwf.len_le_tys (Nat.le_of_eq htys'.symm))) =
              tys.val[j]'(Nat.lt_of_lt_of_le hj hwf.len_le_tys) ∧
            tmrs'.val[j]'(Nat.lt_of_lt_of_le hj (Nat.le_trans hwf.len_le_tmrs (Nat.le_of_eq htmrs'.symm))) =
              tmrs.val[j]'(Nat.lt_of_lt_of_le hj hwf.len_le_tmrs)) ∧
          (∀ hlen, IsTyTag tys' len'.val hlen idx tag left right) ∧
          WfTyArena tys' tmrs' len'.val
            (fun i => extendDenote denote ty ⟨i.val, by omega⟩)
      | core.result.Result.Err _ =>
        (¬ (∃ (hl : left.val < len.val) (hr : right.val < len.val),
              (mk (denote ⟨left.val, hl⟩) (denote ⟨right.val, hr⟩)).bitSize ≤
                types.MAX_CELLS.val ∧
              len.val < tys.length ∧ len.val < tmrs.length ∧ len.val ≤ U32.max)) ∧
        len' = len ∧ tys' = tys ∧ tmrs' = tmrs

private theorem ty_push_binary_refines (isSum : Bool)
    (tys : TyEntries) (tmrs : TyRoots)
    (len : Std.Usize) (denote : Fin len.val → Simplicity.Ty)
    (hwf : WfTyArena tys tmrs len.val denote) (left right : Std.U32) :
    BinaryPushSpec hwf left right (if isSum then types.TY_SUM else types.TY_PROD)
      (if isSum then Simplicity.Ty.sum else Simplicity.Ty.prod)
      ((if isSum then types.ty_push_sum else types.ty_push_prod) tys tmrs len left right) := by
  let tag := if isSum then types.TY_SUM else types.TY_PROD
  let mk := if isSum then Simplicity.Ty.sum else Simplicity.Ty.prod
  let entry := if isSum then types.ty_sum_entry else types.ty_prod_entry
  obtain ⟨r, hr_eq, hr_spec⟩ :
      BinaryEntrySpec denote left right tag mk (entry tys len left right) := by
    cases isSum
    · exact ty_prod_entry_refines tys tmrs len denote hwf left right
    · exact ty_sum_entry_refines tys tmrs len denote hwf left right
  have heval : (if isSum then types.ty_push_sum else types.ty_push_prod) tys tmrs len left right =
      (do let r ← entry tys len left right
          match r with
          | core.result.Result.Ok e => types.push_node tys tmrs len e
          | core.result.Result.Err e => ok (core.result.Result.Err e, tys, tmrs, len)) := by
    cases isSum <;> rfl
  rw [heval]
  unfold BinaryPushSpec
  rw [hr_eq, bind_tc_ok]
  by_cases hch : left.val < len.val ∧ right.val < len.val
  · rw [dif_pos hch] at hr_spec
    set ty := mk (denote ⟨left.val, hch.1⟩) (denote ⟨right.val, hch.2⟩)
    by_cases hbw : ty.bitSize ≤ types.MAX_CELLS.val
    · rw [if_pos hbw] at hr_spec
      obtain ⟨e, rfl, he_tag, he_l, he_r, he_bw⟩ := hr_spec
      have hl_tmrs : e.left.val < tmrs.val.length := by
        rw [he_l]; exact Nat.lt_of_lt_of_le hch.1 hwf.len_le_tmrs
      have hr_tmrs : e.right.val < tmrs.val.length := by
        rw [he_r]; exact Nat.lt_of_lt_of_le hch.2 hwf.len_le_tmrs
      obtain ⟨tmr, res, tys', tmrs', len', hpn, htmr_bytes, hstore_spec⟩ :=
        push_node_refines tys tmrs len e hl_tmrs hr_tmrs
      have htmr_spec : toBytesList tmr = (Simplicity.Merkle.typeRoot ty).toBytes := by
        have hlt_eq : bytesToHash256 (tmrs.val[e.left.val]'hl_tmrs) =
            Simplicity.Merkle.typeRoot (denote ⟨left.val, hch.1⟩) := by
          apply bytesToHash256_of_toBytesList
          simpa [he_l] using (hwf.entry_wf ⟨left.val, hch.1⟩).2.2.1
        have hrt_eq : bytesToHash256 (tmrs.val[e.right.val]'hr_tmrs) =
            Simplicity.Merkle.typeRoot (denote ⟨right.val, hch.2⟩) := by
          apply bytesToHash256_of_toBytesList
          simpa [he_r] using (hwf.entry_wf ⟨right.val, hch.2⟩).2.2.1
        rw [he_tag, hlt_eq, hrt_eq] at htmr_bytes
        cases isSum <;>
          simp only [tag, Bool.false_eq_true, ↓reduceIte, ty_sum_ne_prod.symm] at htmr_bytes <;>
          exact htmr_bytes
      by_cases hcap : len.val < tys.length ∧ len.val < tmrs.length ∧ len.val ≤ U32.max
      · rw [if_pos hcap] at hstore_spec
        obtain ⟨idx, rfl, hidx, htys_eq, htmrs_eq, hlen'⟩ := hstore_spec
        subst htys_eq htmrs_eq
        refine ⟨core.result.Result.Ok idx, tys.set len e, tmrs.set len tmr, len',
          hpn, Slice.set_length _ _ _, Slice.set_length _ _ _, ?_⟩
        refine ⟨hch.1, hch.2, hlen', hidx, hbw, hcap.1, hcap.2.1, hcap.2.2, ?_, ?_, ?_⟩
        · intro j hj; simp [Slice.set_val_eq, show len.val ≠ j by omega]
        · intro hlen
          refine ⟨by omega, ?_⟩
          simp [Slice.set_val_eq, hidx, he_tag, tag, he_l, he_r]
        · refine wf_push hwf hcap.1 hcap.2.1 e tmr ty he_bw (by omega) htmr_spec (.inr ?_) len'.val hlen'
          refine ⟨by rw [he_l]; exact hch.1, by rw [he_r]; exact hch.2, ?_⟩
          cases isSum <;> simp [he_tag, tag, ty, mk, he_l, he_r]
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

theorem ty_push_sum_refines (tys : TyEntries) (tmrs : TyRoots)
    (len : Std.Usize) (denote : Fin len.val → Simplicity.Ty)
    (hwf : WfTyArena tys tmrs len.val denote) (left right : Std.U32) :
    BinaryPushSpec hwf left right types.TY_SUM Simplicity.Ty.sum
      (types.ty_push_sum tys tmrs len left right) :=
  ty_push_binary_refines true tys tmrs len denote hwf left right

theorem ty_push_prod_refines (tys : TyEntries) (tmrs : TyRoots)
    (len : Std.Usize) (denote : Fin len.val → Simplicity.Ty)
    (hwf : WfTyArena tys tmrs len.val denote) (left right : Std.U32) :
    BinaryPushSpec hwf left right types.TY_PROD Simplicity.Ty.prod
      (types.ty_push_prod tys tmrs len left right) :=
  ty_push_binary_refines false tys tmrs len denote hwf left right

/-! ### 7–9. Arena queries (`ty_bit_width`, `ty_pad_left`, `ty_pad_right`) -/
/-- `ty_bit_width` never panics on any inputs. -/
theorem ty_bit_width_total (tys : TyEntries) (len : Std.Usize) (idx : Std.U32) :
    ∃ res, types.ty_bit_width tys len idx = ok res := by
  unfold types.ty_bit_width; rw [get_refines]
  repeat' first | exact ⟨_, rfl⟩ | simp only [bind_tc_ok] | split

theorem ty_bit_width_refines (tys : TyEntries) (tmrs : TyRoots)
    (len : Std.Usize) (denote : Fin len.val → Simplicity.Ty)
    (hwf : WfTyArena tys tmrs len.val denote) (idx : Std.U32) :
    if hidx : idx.val < len.val then
      ∃ w, types.ty_bit_width tys len idx = ok (core.result.Result.Ok w) ∧
        w.val = (denote ⟨idx.val, hidx⟩).bitSize
    else
      types.ty_bit_width tys len idx = ok (core.result.Result.Err types.TyError.OutOfBounds) := by
  unfold types.ty_bit_width; rw [get_refines, dif_neg (Nat.not_lt_of_ge hwf.len_le_tys)]
  by_cases h : idx.val < len.val
  · simp only [dif_neg (Nat.not_le_of_gt h), bind_tc_ok, gt_iff_lt, UScalar.lt_equiv,
      Nat.not_lt_of_ge (hwf.tag_le_prod ⟨idx.val, h⟩), ↓reduceIte, dif_pos h]
    exact ⟨_, rfl, (hwf.entry_wf ⟨idx.val, h⟩).1⟩
  · rw [dif_neg h, dif_pos (Nat.le_of_not_lt h)]; rfl

private theorem sum_widths_total (tys : TyEntries) (len : Std.Usize) (sum_idx : Std.U32) :
    ∃ res, types.sum_widths tys len sum_idx = ok res := by
  unfold types.sum_widths; rw [get_refines]
  repeat' first | exact ⟨_, rfl⟩ | simp only [bind_tc_ok, child_widths_refines] | split

private theorem sum_widths_refines (tys : TyEntries) (tmrs : TyRoots)
    (len : Std.Usize) (denote : Fin len.val → Simplicity.Ty)
    (hwf : WfTyArena tys tmrs len.val denote) (sum_idx : Std.U32) :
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
  have hn := Nat.not_lt_of_ge hwf.len_le_tys
  rw [get_refines, dif_neg hn]
  by_cases h : sum_idx.val < len.val
  · simp only [dif_neg (Nat.not_le_of_gt h), bind_tc_ok, gt_iff_lt, UScalar.lt_equiv,
      Nat.not_lt_of_ge (hwf.tag_le_prod ⟨sum_idx.val, h⟩), ↓reduceIte, dif_pos h]
    have hs := (hwf.entry_wf ⟨sum_idx.val, h⟩).2.2.2
    dsimp only at hs
    rcases hs with ⟨ht, hd⟩ | ⟨hl, hr, ht, hd⟩ | ⟨_, _, ht, hd⟩
    · simp [hd, ht, ty_unit_ne_sum]
    · simp only [hd, ht, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hc := And.intro (Nat.lt_trans hl h) (Nat.lt_trans hr h)
      rw [child_widths_refines, dif_neg hn, dif_pos hc]
      exact ⟨_, _, rfl, (hwf.entry_wf ⟨_, hc.1⟩).1, (hwf.entry_wf ⟨_, hc.2⟩).1⟩
    · simp [hd, ht, ty_sum_ne_prod.symm]
  · rw [dif_neg h, dif_pos (Nat.le_of_not_lt h)]; rfl

theorem ty_pad_left_total (tys : TyEntries) (len : Std.Usize) (sum_idx : Std.U32) :
    ∃ res, types.ty_pad_left tys len sum_idx = ok res := by
  unfold types.ty_pad_left; obtain ⟨r, hr⟩ := sum_widths_total tys len sum_idx
  rw [hr, bind_tc_ok]; rcases r with ⟨lw, rw_⟩ | e
  · obtain ⟨m, hm, hv⟩ := max_refines lw rw_
    obtain ⟨d, hd, _⟩ := u32_sub_ok (x := m) (y := lw) (by omega)
    exact ⟨core.result.Result.Ok d, by simp [hm, hd]⟩
  · exact ⟨_, rfl⟩

theorem ty_pad_left_refines (tys : TyEntries) (tmrs : TyRoots)
    (len : Std.Usize) (denote : Fin len.val → Simplicity.Ty)
    (hwf : WfTyArena tys tmrs len.val denote) (sum_idx : Std.U32) :
    if hidx : sum_idx.val < len.val then
      match denote ⟨sum_idx.val, hidx⟩ with
      | .sum A B => ∃ p, types.ty_pad_left tys len sum_idx = ok (core.result.Result.Ok p) ∧ p.val = Simplicity.Ty.padL A B
      | .unit | .prod _ _ => types.ty_pad_left tys len sum_idx = ok (core.result.Result.Err types.TyError.NotSum)
    else types.ty_pad_left tys len sum_idx = ok (core.result.Result.Err types.TyError.OutOfBounds) := by
  unfold types.ty_pad_left
  have hs := sum_widths_refines tys tmrs len denote hwf sum_idx
  split <;> rename_i h
  · rw [dif_pos h] at hs
    cases he : denote ⟨sum_idx.val, h⟩ <;> rw [he] at hs
    · simp [hs]
    · obtain ⟨lw, rw_, heq, hl, hr⟩ := hs
      obtain ⟨m, hm, hv⟩ := max_refines lw rw_
      obtain ⟨p, hp, hpv⟩ := u32_sub_ok (x := m) (y := lw) (by omega)
      exact ⟨p, by simp [heq, hm, hp], by unfold Simplicity.Ty.padL; omega⟩
    · simp [hs]
  · rw [dif_neg h] at hs; simp [hs]

theorem ty_pad_right_total (tys : TyEntries) (len : Std.Usize) (sum_idx : Std.U32) :
    ∃ res, types.ty_pad_right tys len sum_idx = ok res := by
  unfold types.ty_pad_right; obtain ⟨r, hr⟩ := sum_widths_total tys len sum_idx
  rw [hr, bind_tc_ok]; rcases r with ⟨lw, rw_⟩ | e
  · obtain ⟨m, hm, hv⟩ := max_refines lw rw_
    obtain ⟨d, hd, _⟩ := u32_sub_ok (x := m) (y := rw_) (by omega)
    exact ⟨core.result.Result.Ok d, by simp [hm, hd]⟩
  · exact ⟨_, rfl⟩

theorem ty_pad_right_refines (tys : TyEntries) (tmrs : TyRoots)
    (len : Std.Usize) (denote : Fin len.val → Simplicity.Ty)
    (hwf : WfTyArena tys tmrs len.val denote) (sum_idx : Std.U32) :
    if hidx : sum_idx.val < len.val then
      match denote ⟨sum_idx.val, hidx⟩ with
      | .sum A B => ∃ p, types.ty_pad_right tys len sum_idx = ok (core.result.Result.Ok p) ∧ p.val = Simplicity.Ty.padR A B
      | .unit | .prod _ _ => types.ty_pad_right tys len sum_idx = ok (core.result.Result.Err types.TyError.NotSum)
    else types.ty_pad_right tys len sum_idx = ok (core.result.Result.Err types.TyError.OutOfBounds) := by
  unfold types.ty_pad_right
  have hs := sum_widths_refines tys tmrs len denote hwf sum_idx
  split <;> rename_i h
  · rw [dif_pos h] at hs
    cases he : denote ⟨sum_idx.val, h⟩ <;> rw [he] at hs
    · simp [hs]
    · obtain ⟨lw, rw_, heq, hl, hr⟩ := hs
      obtain ⟨m, hm, hv⟩ := max_refines lw rw_
      obtain ⟨p, hp, hpv⟩ := u32_sub_ok (x := m) (y := rw_) (by omega)
      exact ⟨p, by simp [heq, hm, hp], by unfold Simplicity.Ty.padR; omega⟩
    · simp [hs]
  · rw [dif_neg h] at hs; simp [hs]

/-! ### 10. Word type builder (`ty_push_word`) -/
private theorem ty_push_word_loop_spec (tys₀ : TyEntries) (tmrs₀ : TyRoots)
    (start : Std.Usize) (denote₀ : Fin start.val → Simplicity.Ty)
    (hwf₀ : WfTyArena tys₀ tmrs₀ start.val denote₀)
    (n : Std.U32)
    (tysInit : TyEntries) (tmrsInit : TyRoots)
    (lenInit : Std.Usize) (curInit : Std.U32)
    (hlenInit : lenInit.val = start.val + 2)
    (hcurInit : curInit.val = start.val + 1)
    (htysInit : tysInit.length = tys₀.length)
    (htmrsInit : tmrsInit.length = tmrs₀.length)
    (hprefInit : ∀ (j : Nat) (hj : j < start.val),
      tysInit.val[j]'(Nat.lt_of_lt_of_le hj (Nat.le_trans hwf₀.len_le_tys (Nat.le_of_eq htysInit.symm))) =
        tys₀.val[j]'(Nat.lt_of_lt_of_le hj hwf₀.len_le_tys) ∧
      tmrsInit.val[j]'(Nat.lt_of_lt_of_le hj (Nat.le_trans hwf₀.len_le_tmrs (Nat.le_of_eq htmrsInit.symm))) =
        tmrs₀.val[j]'(Nat.lt_of_lt_of_le hj hwf₀.len_le_tmrs))
    (denoteInit : Fin lenInit.val → Simplicity.Ty)
    (hwfInit : WfTyArena tysInit tmrsInit lenInit.val denoteInit)
    (hdenPrefInit : ∀ (j : Nat) (hj : j < start.val), denoteInit ⟨j, by omega⟩ = denote₀ ⟨j, hj⟩)
    (hdenCurInit : denoteInit ⟨curInit.val, by omega⟩ = Simplicity.Ty.word 0) :
    types.ty_push_word_loop tysInit tmrsInit lenInit n start curInit 0#u32
      ⦃ fun (res, tys', tmrs', len') =>
        ∃ (htys' : tys'.length = tys₀.length) (htmrs' : tmrs'.length = tmrs₀.length),
        (∀ (j : Nat) (hj : j < start.val),
          tys'.val[j]'(Nat.lt_of_lt_of_le hj (Nat.le_trans hwf₀.len_le_tys (Nat.le_of_eq htys'.symm))) =
            tys₀.val[j]'(Nat.lt_of_lt_of_le hj hwf₀.len_le_tys) ∧
          tmrs'.val[j]'(Nat.lt_of_lt_of_le hj (Nat.le_trans hwf₀.len_le_tmrs (Nat.le_of_eq htmrs'.symm))) =
            tmrs₀.val[j]'(Nat.lt_of_lt_of_le hj hwf₀.len_le_tmrs)) ∧
        match res with
        | core.result.Result.Ok idx =>
          ∃ (hlen' : len'.val = start.val + n.val + 2) (hidx : idx.val = start.val + n.val + 1)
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
      ∃ (hi : iK.val ≤ n.val) (hlenK : lenK.val = start.val + iK.val + 2)
        (hcurK : curK.val = start.val + iK.val + 1)
        (htysK : tysK.length = tys₀.length)
        (htmrsK : tmrsK.length = tmrs₀.length)
        (denoteK : Fin lenK.val → Simplicity.Ty),
        (∀ (j : Nat) (hj : j < start.val),
          tysK.val[j]'(Nat.lt_of_lt_of_le hj (Nat.le_trans hwf₀.len_le_tys (Nat.le_of_eq htysK.symm))) =
            tys₀.val[j]'(Nat.lt_of_lt_of_le hj hwf₀.len_le_tys) ∧
          tmrsK.val[j]'(Nat.lt_of_lt_of_le hj (Nat.le_trans hwf₀.len_le_tmrs (Nat.le_of_eq htmrsK.symm))) =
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
      rw [hpush, bind_tc_ok]; cases r with
      | Ok c =>
        obtain ⟨hl, hr, hlen1, hc, _, _, _, _, hpref1, _, hwf1⟩ := hpush_spec
        obtain ⟨i1, hi1, hi1_val⟩ := u32_succ_of_lt hlt
        change (do let i1 ← iK + 1#u32; ok (ControlFlow.cont (tys1, tmrs1, len1, c, i1))) ⦃ _ ⦄
        rw [hi1, bind_tc_ok, WP.spec_ok]
        dsimp only [uncurry]
        refine ⟨⟨by omega, by omega, by omega, htys1.trans htysK, htmrs1.trans htmrsK,
          fun j => extendDenote denoteK
            (.prod (denoteK ⟨curK.val, hl⟩) (denoteK ⟨curK.val, hr⟩)) ⟨j.val, by omega⟩,
          ?_, hwf1, ?_, ?_⟩, by omega⟩
        · intro j hj; have ⟨h1, h2⟩ := hpref1 j (by omega)
          exact ⟨h1.trans (hprefK j hj).1, h2.trans (hprefK j hj).2⟩
        · intro j hj; simpa [extendDenote, show j < lenK.val by omega] using hdenPrefK j hj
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

theorem ty_push_word_refines (tys : TyEntries) (tmrs : TyRoots)
    (len : Std.Usize) (denote : Fin len.val → Simplicity.Ty)
    (hwf : WfTyArena tys tmrs len.val denote) (n : Std.U32) :
    ∃ res tys' tmrs' len', types.ty_push_word tys tmrs len n = ok (res, tys', tmrs', len') ∧
      ∃ (htys' : tys'.length = tys.length) (htmrs' : tmrs'.length = tmrs.length),
      (∀ (j : Nat) (hj : j < len.val),
        tys'.val[j]'(Nat.lt_of_lt_of_le hj (Nat.le_trans hwf.len_le_tys (Nat.le_of_eq htys'.symm))) =
          tys.val[j]'(Nat.lt_of_lt_of_le hj hwf.len_le_tys) ∧
        tmrs'.val[j]'(Nat.lt_of_lt_of_le hj (Nat.le_trans hwf.len_le_tmrs (Nat.le_of_eq htmrs'.symm))) =
          tmrs.val[j]'(Nat.lt_of_lt_of_le hj hwf.len_le_tmrs)) ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (hlen' : len'.val = len.val + n.val + 2) (hidx : idx.val = len.val + n.val + 1)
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
  unfold types.ty_push_word; rw [hpush1, bind_tc_ok]
  cases r with
  | Err e =>
    obtain ⟨_, hfail1, hlen1_eq, htys1_eq, htmrs1_eq⟩ := hspec1
    subst len1 tys1 tmrs1
    refine ⟨_, _, _, _, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, ?_, rfl, hwf⟩
    rintro ⟨h1, h2, h3, _⟩; exact hfail1 ⟨by omega, by omega, by omega⟩
  | Ok uIdx =>
    obtain ⟨hlen1, huIdx, _, _, _, hpref1, hwf1⟩ := hspec1
    set denote1 : Fin len1.val → Simplicity.Ty :=
      fun i => extendDenote denote .unit ⟨i.val, by omega⟩
    obtain ⟨r1, tys2, tmrs2, len2, hpush2, htys2, htmrs2, hspec2⟩ :=
      ty_push_sum_refines tys1 tmrs1 len1 denote1 hwf1 uIdx uIdx
    simp only [uncurry, hpush2, bind_tc_ok]
    cases r1 with
    | Err e =>
      obtain ⟨hfail2, hlen2_eq, htys2_eq, htmrs2_eq⟩ := hspec2
      subst len2 tys2 tmrs2
      refine ⟨_, _, _, _, rfl, htys1, htmrs1, hpref1, ?_, rfl, ?_⟩
      · rintro ⟨h1, h2, h3, _⟩
        apply hfail2
        refine ⟨by omega, by omega, ?_, by omega, by omega, by omega⟩
        have hdenu : denote1 ⟨uIdx.val, by omega⟩ = .unit := by
          simp [denote1, extendDenote, huIdx]
        rw [hdenu]; simp [Simplicity.Ty.bitSize, max_cells_val]
      · exact hwf.of_prefix_eq (by rw [htys1]; exact hwf.len_le_tys)
          (by rw [htmrs1]; exact hwf.len_le_tmrs) hpref1
    | Ok w0Idx =>
      obtain ⟨hl2, hr2, hlen2, hw0Idx, _, _, _, _, hpref2, _, hwf2⟩ := hspec2
      have hpref12 (j : Nat) (hj : j < len.val) :=
        And.intro ((hpref2 j (by omega)).1.trans (hpref1 j hj).1) ((hpref2 j (by omega)).2.trans (hpref1 j hj).2)
      set denote2 : Fin len2.val → Simplicity.Ty :=
        fun i => extendDenote denote1
          (.sum (denote1 ⟨uIdx.val, hl2⟩) (denote1 ⟨uIdx.val, hr2⟩)) ⟨i.val, by omega⟩
      have hdenPref2 : ∀ (j : Nat) (hj : j < len.val), denote2 ⟨j, by omega⟩ = denote ⟨j, hj⟩ := by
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
      exact ⟨res, tys', tmrs', len', hloop, hpost⟩

/-- `ty_push_word` never panics on any inputs. -/
theorem ty_push_word_total (tys : TyEntries) (tmrs : TyRoots)
    (len : Std.Usize) (n : Std.U32) :
    ∃ res tys' tmrs' len', types.ty_push_word tys tmrs len n = ok (res, tys', tmrs', len') := by
  obtain ⟨r, tys1, tmrs1, len1, h1⟩ := ty_push_unit_total tys tmrs len
  unfold types.ty_push_word; rw [h1, bind_tc_ok]
  cases r with
  | Err _ => exact ⟨_, _, _, _, rfl⟩
  | Ok uIdx =>
    obtain ⟨r1, tys2, tmrs2, len2, h2⟩ := ty_push_sum_total tys1 tmrs1 len1 uIdx uIdx
    simp only [uncurry, h2, bind_tc_ok]
    cases r1 with
    | Err _ => exact ⟨_, _, _, _, rfl⟩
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
            rw [h3, bind_tc_ok]; cases r2 with
            | Ok c =>
              obtain ⟨i1, hi1, hi1_val⟩ := u32_succ_of_lt hlt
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
      exact ⟨res, tys', tmrs', len', hloop⟩

end SimplicityCore.Verification.Types
