/- Total-correctness refinement proofs for `simplicity_core::node`
against the pure-kernel specifications `Simplicity.Ty`, `Simplicity.Term`,
and `Simplicity.Merkle`. -/
import SimplicityCore.Verification.Common
import SimplicityCore.Spec.Ty
import SimplicityCore.Spec.Term
import SimplicityCore.Spec.MerkleRoot
import SimplicityCore.Verification.Merkle
import SimplicityCore.Verification.Types

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common
open SimplicityCore.Verification.Sha256
open SimplicityCore.Verification.Merkle
open SimplicityCore.Verification.Types

namespace SimplicityCore.Verification.Node

open simplicity_core

/-! ### Type-arena structural helpers -/

private theorem wfTy_tmr_bytes
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {tyLen : Nat} {tyDenote : Fin tyLen → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs tyLen tyDenote) (i : Fin tyLen) :
    toBytesList (tmrs.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_tmrs)) =
      (Simplicity.Merkle.typeRoot (tyDenote i)).toBytes := (hwf.entry_wf i).2.2.1

private theorem wfTy_tmr_hash
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {tyLen : Nat} {tyDenote : Fin tyLen → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs tyLen tyDenote) (i : Fin tyLen) :
    bytesToHash256 (tmrs.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_tmrs)) =
      Simplicity.Merkle.typeRoot (tyDenote i) := bytesToHash256_of_toBytesList (wfTy_tmr_bytes hwf i)

private theorem wfTy_unit_of_tag
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {tyLen : Nat} {tyDenote : Fin tyLen → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs tyLen tyDenote) (i : Fin tyLen)
    (htag : (tys.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_tys)).tag = types.TY_UNIT) :
    tyDenote i = .unit := by
  rcases (hwf.entry_wf i).2.2.2 with ⟨_, hu⟩ | ⟨_, _, ht, _⟩ | ⟨_, _, ht, _⟩
  · exact hu
  · exact absurd (htag.symm.trans ht) ty_unit_ne_sum
  · exact absurd (htag.symm.trans ht) ty_unit_ne_prod

theorem wfTy_tag_of_unit
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {tyLen : Nat} {tyDenote : Fin tyLen → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs tyLen tyDenote) (i : Fin tyLen) (hu : tyDenote i = .unit) :
    (tys.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_tys)).tag = types.TY_UNIT := by
  rcases (hwf.entry_wf i).2.2.2 with ⟨ht, _⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hp⟩
  · exact ht
  · rw [hu] at hs; cases hs
  · rw [hu] at hp; cases hp

export SimplicityCore.Verification.Types (IsTyTag)

/-- `tys[idx]` is a live `(A + B) × C` entry decomposed into `(a, b, c)`. -/
def IsCaseSrc (tys : Slice types.TyEntry) (tyLen : Nat) (hLen : tyLen ≤ tys.length)
    (idx a b c : Std.U32) : Prop :=
  ∃ ab, IsTyTag tys tyLen hLen idx types.TY_PROD ab c ∧
        IsTyTag tys tyLen hLen ab types.TY_SUM a b

/-- Exact structural predicate checked by `node::ty_is_word`. -/
def TyIsWord (tys : Slice types.TyEntry) (tyLen : Nat) (hLen : tyLen ≤ tys.length) :
    Std.U32 → Nat → Prop
  | idx, 0 =>
    ∃ (h : idx.val < tyLen),
      let e := tys.val[idx.val]'(Nat.lt_of_lt_of_le h hLen)
      e.tag = types.TY_SUM ∧
      ∃ (hl : e.left.val < tyLen) (hr : e.right.val < tyLen),
        (tys.val[e.left.val]'(Nat.lt_of_lt_of_le hl hLen)).tag = types.TY_UNIT ∧
        (tys.val[e.right.val]'(Nat.lt_of_lt_of_le hr hLen)).tag = types.TY_UNIT
  | idx, n + 1 =>
    ∃ (h : idx.val < tyLen),
      let e := tys.val[idx.val]'(Nat.lt_of_lt_of_le h hLen)
      e.tag = types.TY_PROD ∧ e.left = e.right ∧ TyIsWord tys tyLen hLen e.left n

private theorem IsCaseSrc.unique {tys : Slice types.TyEntry} {tyLen : Nat}
    {hLen : tyLen ≤ tys.length} {idx a₁ b₁ c₁ a₂ b₂ c₂ : Std.U32}
    (h₁ : IsCaseSrc tys tyLen hLen idx a₁ b₁ c₁) (h₂ : IsCaseSrc tys tyLen hLen idx a₂ b₂ c₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  rcases h₁ with ⟨ab₁, hp₁, hs₁⟩; rcases h₂ with ⟨ab₂, hp₂, hs₂⟩
  obtain ⟨rfl, rfl⟩ := hp₁.unique hp₂; obtain ⟨rfl, rfl⟩ := hs₁.unique hs₂; exact ⟨rfl, rfl, rfl⟩

private theorem IsCaseSrc.denote {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {tyLen : Nat} {tyDenote : Fin tyLen → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs tyLen tyDenote) {idx a b c : Std.U32}
    (h : IsCaseSrc tys tyLen hwf.len_le_tys idx a b c) :
    ∃ (hidx : idx.val < tyLen) (ha : a.val < tyLen) (hb : b.val < tyLen) (hc : c.val < tyLen),
      tyDenote ⟨idx.val, hidx⟩ =
        .prod (.sum (tyDenote ⟨a.val, ha⟩) (tyDenote ⟨b.val, hb⟩)) (tyDenote ⟨c.val, hc⟩) := by
  rcases h with ⟨_, hprod, hsum⟩
  obtain ⟨hidx, _, hc, hp⟩ := hprod.prod_denote hwf
  obtain ⟨_, ha, hb, hs⟩ := hsum.sum_denote hwf
  exact ⟨hidx, ha, hb, hc, by rw [hp, hs]⟩

theorem TyIsWord.denote_eq {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {tyLen : Nat} {tyDenote : Fin tyLen → Simplicity.Ty} (hwf : WfTyArena tys tmrs tyLen tyDenote) :
    ∀ (n : Nat) (idx : Std.U32),
      TyIsWord tys tyLen hwf.len_le_tys idx n →
      ∃ (hidx : idx.val < tyLen), tyDenote ⟨idx.val, hidx⟩ = Simplicity.Ty.word n
  | 0, idx, ⟨hidx, htag, hl, hr, hlu, hru⟩ => by
      obtain ⟨_, _, hsum⟩ := wfTy_sum_of_tag hwf ⟨idx.val, hidx⟩ htag
      exact ⟨hidx, by simp [hsum, wfTy_unit_of_tag hwf ⟨_, hl⟩ hlu, wfTy_unit_of_tag hwf ⟨_, hr⟩ hru,
        Simplicity.Ty.word, Simplicity.Ty.two]⟩
  | n + 1, idx, ⟨hidx, htag, heq, hrec⟩ => by
      obtain ⟨_, _, hprod⟩ := wfTy_prod_of_tag hwf ⟨idx.val, hidx⟩ htag
      obtain ⟨_, hden⟩ := TyIsWord.denote_eq hwf n _ hrec
      dsimp only at hprod hden heq; exact ⟨hidx, by simp only [hprod, Simplicity.Ty.word, ← heq, hden]⟩

/-! ### Extracted helper specifications -/

private theorem ty_entry_eq (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx : Std.U32) :
    node.ty_entry tys ty_len idx =
      if hlen : ty_len.val > tys.length then ok (core.result.Result.Err node.NodeError.OutOfBounds)
      else if hidx : idx.val ≥ ty_len.val then ok (core.result.Result.Err node.NodeError.InvalidType)
      else ok (core.result.Result.Ok (tys.val[idx.val]'(by simp only [Slice.length] at hlen; omega))) := by
  unfold node.ty_entry
  simp only [lift, slice_len_ok, bind_tc_ok, gt_iff_lt, ge_iff_le, UScalar.lt_equiv,
    UScalar.le_equiv, Slice.len_val, U32.cast_Usize_val_eq]
  by_cases h1 : tys.length < ty_len.val
  · simp [h1]
  · by_cases h2 : ty_len.val ≤ idx.val
    · simp [h1, h2]
    · have hlt : idx.val < tys.val.length := by simp only [Slice.length] at h1; omega
      simp [h1, h2, show ¬ (tys.length ≤ idx.val) by omega, slice_index_eq tys (U32.cast_Usize_val_eq idx) hlt]

private theorem ty_tmrs_eq (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (ty_len : Std.Usize) (x y : Std.U32) :
    node.ty_tmrs tys tmrs ty_len x y =
      if hlen : ty_len.val > tys.length ∨ ty_len.val > tmrs.length then
        ok (core.result.Result.Err node.NodeError.OutOfBounds)
      else if hidx : x.val ≥ ty_len.val ∨ y.val ≥ ty_len.val then
        ok (core.result.Result.Err node.NodeError.InvalidType)
      else
        ok (core.result.Result.Ok
          (tmrs.val[x.val]'(by simp only [Slice.length] at hlen; omega),
           tmrs.val[y.val]'(by simp only [Slice.length] at hlen; omega))) := by
  unfold node.ty_tmrs
  simp only [lift, slice_len_ok, bind_tc_ok, gt_iff_lt, ge_iff_le, UScalar.lt_equiv,
    UScalar.le_equiv, Slice.len_val, U32.cast_Usize_val_eq]
  by_cases h1 : tys.length < ty_len.val
  · simp [h1]
  by_cases h2 : tmrs.length < ty_len.val
  · simp [h1, h2]
  by_cases hx : ty_len.val ≤ x.val
  · simp [h1, h2, hx]
  by_cases hy : ty_len.val ≤ y.val
  · simp [h1, h2, hx, hy]
  have hx_lt : x.val < tmrs.val.length := by simp only [Slice.length] at h2; omega
  have hy_lt : y.val < tmrs.val.length := by simp only [Slice.length] at h2; omega
  simp [h1, h2, hx, hy, show ¬ (tmrs.length ≤ x.val) by omega, show ¬ (tmrs.length ≤ y.val) by omega,
    slice_index_eq tmrs (U32.cast_Usize_val_eq x) hx_lt, slice_index_eq tmrs (U32.cast_Usize_val_eq y) hy_lt]

private theorem ty_tmrs_ok {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs ty_len.val tyDenote) {x y : Std.U32} (hx : x.val < ty_len.val) (hy : y.val < ty_len.val) :
    node.ty_tmrs tys tmrs ty_len x y =
      ok (core.result.Result.Ok
        (tmrs.val[x.val]'(Nat.lt_of_lt_of_le hx hwf.len_le_tmrs),
         tmrs.val[y.val]'(Nat.lt_of_lt_of_le hy hwf.len_le_tmrs))) := by
  rw [ty_tmrs_eq, dif_neg (by have := hwf.len_le_tys; have := hwf.len_le_tmrs; omega), dif_neg (by omega)]

private theorem ty_tmrs_total (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (ty_len : Std.Usize) (x y : Std.U32) :
    ∃ res, node.ty_tmrs tys tmrs ty_len x y = ok res := by
  rw [ty_tmrs_eq]; repeat (first | exact ⟨_, rfl⟩ | split)

private theorem tmrs_abcd_total (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (ty_len : Std.Usize) (a b c d p : Std.U32) :
    ∃ res, node.tmrs_abcd tys tmrs ty_len a b c d p = ok res := by
  unfold node.tmrs_abcd
  obtain ⟨r, hr⟩ := ty_tmrs_total tys tmrs ty_len a b; rw [hr, bind_tc_ok]
  cases r with | Err _ => exact ⟨_, rfl⟩ | Ok _ =>
    obtain ⟨r1, hr1⟩ := ty_tmrs_total tys tmrs ty_len c d; simp only [hr1, bind_tc_ok]
    cases r1 with | Err _ => exact ⟨_, rfl⟩ | Ok _ =>
      obtain ⟨r2, hr2⟩ := ty_tmrs_total tys tmrs ty_len p p; simp only [hr2, bind_tc_ok]
      cases r2 <;> exact ⟨_, rfl⟩

private theorem tmrs_abcd_ok {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs ty_len.val tyDenote) {a b c d p : Std.U32}
    (ha : a.val < ty_len.val) (hb : b.val < ty_len.val) (hc : c.val < ty_len.val)
    (hd : d.val < ty_len.val) (hp : p.val < ty_len.val) :
    node.tmrs_abcd tys tmrs ty_len a b c d p =
      ok (core.result.Result.Ok
        (tmrs.val[a.val]'(Nat.lt_of_lt_of_le ha hwf.len_le_tmrs),
         tmrs.val[b.val]'(Nat.lt_of_lt_of_le hb hwf.len_le_tmrs),
         tmrs.val[c.val]'(Nat.lt_of_lt_of_le hc hwf.len_le_tmrs),
         tmrs.val[d.val]'(Nat.lt_of_lt_of_le hd hwf.len_le_tmrs),
         tmrs.val[p.val]'(Nat.lt_of_lt_of_le hp hwf.len_le_tmrs))) := by
  unfold node.tmrs_abcd; simp [ty_tmrs_ok hwf ha hb, ty_tmrs_ok hwf hc hd, ty_tmrs_ok hwf hp hp]

theorem ty_split_total (tys : Slice types.TyEntry) (ty_len : Std.Usize)
    (idx tag : Std.U32) (err : node.NodeError) :
    ∃ res, node.ty_split tys ty_len idx tag err = ok res := by
  unfold node.ty_split; rw [ty_entry_eq]
  split; · exact ⟨_, rfl⟩
  split; · exact ⟨_, rfl⟩
  simp only [bind_tc_ok]; split <;> exact ⟨_, rfl⟩

theorem ty_split_wf {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs ty_len.val tyDenote) (idx tag : Std.U32) (err : node.NodeError) :
    ∃ res, node.ty_split tys ty_len idx tag err = ok res ∧
      match res with
      | core.result.Result.Ok (l, r) => IsTyTag tys ty_len.val hwf.len_le_tys idx tag l r
      | core.result.Result.Err _ => ∀ l r, ¬ IsTyTag tys ty_len.val hwf.len_le_tys idx tag l r := by
  unfold node.ty_split; rw [ty_entry_eq, dif_neg (Nat.not_lt_of_ge hwf.len_le_tys)]
  by_cases hidx : idx.val ≥ ty_len.val
  · rw [dif_pos hidx, bind_tc_ok]; exact ⟨_, rfl, fun _ _ ⟨h, _⟩ => by omega⟩
  · rw [dif_neg hidx, bind_tc_ok]; have hlt : idx.val < ty_len.val := by omega
    by_cases ht : (tys.val[idx.val]'(Nat.lt_of_lt_of_le hlt hwf.len_le_tys)).tag = tag
    · exact ⟨core.result.Result.Ok (_, _), by simp [ht], ⟨hlt, ht, rfl, rfl⟩⟩
    · exact ⟨core.result.Result.Err err, by simp [ht], fun _ _ ⟨_, ht', _, _⟩ => ht ht'⟩

private theorem ty_expect_prod_total (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx left right : Std.U32) :
    ∃ res, node.ty_expect_prod tys ty_len idx left right = ok res := by
  unfold node.ty_expect_prod
  obtain ⟨r, hr⟩ := ty_split_total tys ty_len idx types.TY_PROD node.NodeError.TypeMismatch
  rw [hr, bind_tc_ok]; cases r with
  | Err _ => exact ⟨_, rfl⟩
  | Ok p => simp only [uncurry]; split <;> first | exact ⟨_, rfl⟩ | split <;> exact ⟨_, rfl⟩

private theorem ty_expect_prod_wf {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs ty_len.val tyDenote) (idx left right : Std.U32) :
    ∃ res, node.ty_expect_prod tys ty_len idx left right = ok res ∧
      match res with
      | core.result.Result.Ok () => IsTyTag tys ty_len.val hwf.len_le_tys idx types.TY_PROD left right
      | core.result.Result.Err _ => ¬ IsTyTag tys ty_len.val hwf.len_le_tys idx types.TY_PROD left right := by
  unfold node.ty_expect_prod
  obtain ⟨r, hr, hs⟩ := ty_split_wf hwf idx types.TY_PROD node.NodeError.TypeMismatch; rw [hr, bind_tc_ok]
  cases r with
  | Err _ => exact ⟨_, rfl, hs left right⟩
  | Ok p =>
    dsimp only [uncurry]
    by_cases hl : p.1 = left
    · by_cases hr' : p.2 = right
      · exact ⟨core.result.Result.Ok (), by simp [hl, hr'], by rw [← hl, ← hr']; exact hs⟩
      · exact ⟨core.result.Result.Err node.NodeError.TypeMismatch, by simp [hl, hr'], fun h => hr' (hs.unique h).2⟩
    · exact ⟨core.result.Result.Err node.NodeError.TypeMismatch, by simp [hl], fun h => hl (hs.unique h).1⟩

private theorem ty_case_split_total (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx : Std.U32) :
    ∃ res, node.ty_case_split tys ty_len idx = ok res := by
  unfold node.ty_case_split
  obtain ⟨r, hr⟩ := ty_split_total tys ty_len idx types.TY_PROD node.NodeError.InvalidType; rw [hr, bind_tc_ok]
  cases r with
  | Err _ => exact ⟨_, rfl⟩
  | Ok p =>
    dsimp only [uncurry]
    obtain ⟨r1, hr1⟩ := ty_split_total tys ty_len p.1 types.TY_SUM node.NodeError.InvalidType
    rw [hr1, bind_tc_ok]; cases r1 <;> exact ⟨_, rfl⟩

private theorem ty_case_split_wf {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs ty_len.val tyDenote) (idx : Std.U32) :
    ∃ res, node.ty_case_split tys ty_len idx = ok res ∧
      match res with
      | core.result.Result.Ok (a, b, c) => IsCaseSrc tys ty_len.val hwf.len_le_tys idx a b c
      | core.result.Result.Err _ => ∀ a b c, ¬ IsCaseSrc tys ty_len.val hwf.len_le_tys idx a b c := by
  unfold node.ty_case_split
  obtain ⟨r, hr, hs⟩ := ty_split_wf hwf idx types.TY_PROD node.NodeError.InvalidType; rw [hr, bind_tc_ok]
  cases r with
  | Err _ => exact ⟨_, rfl, fun _ _ _ ⟨ab, hp, _⟩ => hs ab _ hp⟩
  | Ok lr =>
    dsimp only [uncurry]
    obtain ⟨r1, hr1, hs1⟩ := ty_split_wf hwf lr.1 types.TY_SUM node.NodeError.InvalidType
    rw [hr1, bind_tc_ok]
    cases r1 with
    | Err _ => exact ⟨_, rfl, fun a b _ ⟨_, hp', hs'⟩ => by obtain ⟨rfl, _⟩ := hs.unique hp'; exact hs1 a b hs'⟩
    | Ok _ => exact ⟨_, rfl, ⟨lr.1, hs, hs1⟩⟩

theorem ty_is_unit_total (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx : Std.U32) :
    ∃ b, node.ty_is_unit tys ty_len idx = ok b := by
  unfold node.ty_is_unit; rw [ty_entry_eq]; repeat (first | exact ⟨_, rfl⟩ | split)

theorem ty_is_unit_wf {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs ty_len.val tyDenote) (idx : Std.U32) :
    ∃ b, node.ty_is_unit tys ty_len idx = ok b ∧
      (b = true ↔ ∃ (h : idx.val < ty_len.val), tyDenote ⟨idx.val, h⟩ = .unit) := by
  unfold node.ty_is_unit; rw [ty_entry_eq, dif_neg (Nat.not_lt_of_ge hwf.len_le_tys)]
  by_cases hidx : idx.val ≥ ty_len.val
  · rw [dif_pos hidx, bind_tc_ok]; exact ⟨false, rfl, by simp; omega⟩
  · rw [dif_neg hidx, bind_tc_ok]; have hlt : idx.val < ty_len.val := by omega
    refine ⟨_, rfl, ?_⟩; simp only [decide_eq_true_eq]
    exact ⟨fun ht => ⟨hlt, wfTy_unit_of_tag hwf ⟨idx.val, hlt⟩ ht⟩, fun ⟨_, hu⟩ => wfTy_tag_of_unit hwf ⟨idx.val, hlt⟩ hu⟩

/-! ### 1. Structural `ty_is_word` total-correctness refinement -/

theorem ty_is_word_total (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx n : Std.U32) :
    ∃ b, node.ty_is_word tys ty_len idx n = ok b := by
  obtain ⟨b, hb, _⟩ := WP.spec_imp_exists (by
    unfold node.ty_is_word node.ty_is_word_loop
    apply loop.spec_decr_nat (measure := fun (_, i) => n.val - i.val) (inv := fun (_, i) => i.val ≤ n.val)
    · rintro ⟨curK, iK⟩ hi; unfold node.ty_is_word_loop.body
      by_cases hlt : iK < n
      · have : iK.val < n.val := hlt; simp only [hlt, ↓reduceIte, ty_entry_eq]
        split; · simp [WP.spec_ok]
        split; · simp [WP.spec_ok]
        simp only [bind_tc_ok]; split; · simp [WP.spec_ok]
        split; · simp [WP.spec_ok]
        obtain ⟨i1, hi1, hi1v⟩ := u32_succ_of_lt hlt
        simp only [hi1, bind_tc_ok, WP.spec_ok]; exact ⟨by omega, by omega⟩
      · simp only [hlt, ↓reduceIte]
        obtain ⟨r, hr⟩ := ty_split_total tys ty_len curK types.TY_SUM node.NodeError.InvalidType
        rw [hr, bind_tc_ok]
        cases r with
        | Err _ => simp [WP.spec_ok]
        | Ok p =>
          dsimp only [uncurry]
          obtain ⟨b, hb⟩ := ty_is_unit_total tys ty_len p.1
          cases b
          · simp [hb]
          · obtain ⟨b1, hb1⟩ := ty_is_unit_total tys ty_len p.2; simp [hb, hb1]
    · exact Nat.zero_le _ : node.ty_is_word tys ty_len idx n ⦃ fun _ => True ⦄)
  exact ⟨b, hb⟩

theorem ty_is_word_refines {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs ty_len.val tyDenote) (idx n : Std.U32) :
    ∃ b, node.ty_is_word tys ty_len idx n = ok b ∧
      (b = true ↔ TyIsWord tys ty_len.val hwf.len_le_tys idx n.val) ∧
      (b = true → ∃ (hidx : idx.val < ty_len.val), tyDenote ⟨idx.val, hidx⟩ = Simplicity.Ty.word n.val) := by
  have hspec : node.ty_is_word tys ty_len idx n ⦃ fun b => b = true ↔ TyIsWord tys ty_len.val hwf.len_le_tys idx n.val ⦄ := by
    unfold node.ty_is_word node.ty_is_word_loop
    apply loop.spec_decr_nat (measure := fun (_, i) => n.val - i.val)
      (inv := fun (curK, iK) => iK.val ≤ n.val ∧
        (TyIsWord tys ty_len.val hwf.len_le_tys idx n.val ↔ TyIsWord tys ty_len.val hwf.len_le_tys curK (n.val - iK.val)))
    · rintro ⟨curK, iK⟩ ⟨hi, hinv⟩; unfold node.ty_is_word_loop.body
      by_cases hlt : iK < n
      · have hi_lt : iK.val < n.val := hlt; have hs : n.val - iK.val = (n.val - iK.val - 1) + 1 := by omega
        simp only [hlt, ↓reduceIte, ty_entry_eq, dif_neg (Nat.not_lt_of_ge hwf.len_le_tys)]
        by_cases hc : curK.val ≥ ty_len.val
        · rw [dif_pos hc, bind_tc_ok, WP.spec_ok]; exact ⟨by simp, fun hw => by exfalso; have := hinv.mp hw; rw [hs] at this; rcases this with ⟨h, _⟩; omega⟩
        · rw [dif_neg hc, bind_tc_ok]; have hlt' : curK.val < ty_len.val := by omega
          set e := tys.val[curK.val]'(Nat.lt_of_lt_of_le hlt' hwf.len_le_tys)
          by_cases htag : e.tag = types.TY_PROD
          · by_cases hlr : e.left = e.right
            · obtain ⟨i1, hi1, hi1v⟩ := u32_succ_of_lt hlt
              simp only [htag, hlr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hi1, bind_tc_ok, WP.spec_ok]
              refine ⟨⟨by omega, hinv.trans ?_⟩, by omega⟩
              rw [hs, show n.val - i1.val = n.val - iK.val - 1 by omega]
              exact ⟨fun ⟨_, _, _, h⟩ => by rw [← hlr]; exact h, fun h => ⟨hlt', htag, hlr, by rw [hlr]; exact h⟩⟩
            · simp only [htag, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq, hlr, not_false_eq_true, WP.spec_ok]
              exact ⟨by simp, fun hw => by exfalso; have := hinv.mp hw; rw [hs] at this; rcases this with ⟨_, _, h', _⟩; exact hlr h'⟩
          · simp only [bne_iff_ne, ne_eq, htag, not_false_eq_true, ↓reduceIte, WP.spec_ok]
            exact ⟨by simp, fun hw => by exfalso; have := hinv.mp hw; rw [hs] at this; rcases this with ⟨_, h', _⟩; exact htag h'⟩
      · have hz : n.val - iK.val = 0 := by simp at hlt; omega
        simp only [hlt, ↓reduceIte]
        obtain ⟨r, hr, hrs⟩ := ty_split_wf hwf curK types.TY_SUM node.NodeError.InvalidType; rw [hr, bind_tc_ok]
        cases r with
        | Err _ => rw [WP.spec_ok]; exact ⟨by simp, fun hw => by exfalso; have := hinv.mp hw; rw [hz] at this; rcases this with ⟨h, ht, _⟩; exact hrs _ _ ⟨h, ht, rfl, rfl⟩⟩
        | Ok p =>
          rcases hrs with ⟨hcur, htag, hle, hre⟩
          obtain ⟨bl, hbl, hbl_i⟩ := ty_is_unit_wf hwf p.1
          dsimp only [uncurry]; rw [hbl, bind_tc_ok]
          cases bl with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
            exact ⟨by simp, fun hw => by
              exfalso
              have := hinv.mp hw; rw [hz] at this; rcases this with ⟨_, _, hl, _, hlu, _⟩
              exact absurd (hbl_i.mpr ⟨hle ▸ hl, by simpa only [hle] using wfTy_unit_of_tag hwf ⟨_, hl⟩ hlu⟩) Bool.false_ne_true⟩
          | true =>
            obtain ⟨br, hbr, hbr_i⟩ := ty_is_unit_wf hwf p.2
            simp only [↓reduceIte, hbr, bind_tc_ok, WP.spec_ok]
            refine Iff.trans ?_ hinv.symm; rw [hz]
            obtain ⟨hl, hlu⟩ := hbl_i.mp rfl; have hlut := wfTy_tag_of_unit hwf ⟨p.1.val, hl⟩ hlu
            exact ⟨fun hbrt => let ⟨hr', hru⟩ := hbr_i.mp hbrt; ⟨hcur, htag, hle.symm ▸ hl, hre.symm ▸ hr',
              by simpa only [hle] using hlut, by simpa only [hre] using wfTy_tag_of_unit hwf ⟨p.2.val, hr'⟩ hru⟩,
              fun ⟨_, _, _, hr', _, hrut⟩ => hbr_i.mpr ⟨hre ▸ hr', by simpa only [hre] using wfTy_unit_of_tag hwf ⟨_, hr'⟩ hrut⟩⟩
    · exact ⟨Nat.zero_le _, by simp⟩
  obtain ⟨b, hb, hiff⟩ := WP.spec_imp_exists hspec
  exact ⟨b, hb, hiff, fun ht => TyIsWord.denote_eq hwf n.val idx (hiff.mp ht)⟩

/-! ### Child lookup, root assembly, and `store_node` specifications -/

private theorem child_eq (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (node_len : Std.Usize) (idx : Std.U32) :
    node.child nodes roots node_len idx =
      if hlen : node_len.val > nodes.length ∨ node_len.val > roots.length then
        ok (core.result.Result.Err node.NodeError.OutOfBounds)
      else if hidx : idx.val ≥ node_len.val then
        ok (core.result.Result.Err node.NodeError.InvalidChild)
      else
        ok (core.result.Result.Ok
          (nodes.val[idx.val]'(by simp only [Slice.length] at hlen; omega),
           roots.val[idx.val]'(by simp only [Slice.length] at hlen; omega))) := by
  unfold node.child
  simp only [lift, slice_len_ok, bind_tc_ok, gt_iff_lt, ge_iff_le, UScalar.lt_equiv,
    UScalar.le_equiv, Slice.len_val, U32.cast_Usize_val_eq]
  by_cases h1 : nodes.length < node_len.val
  · simp [h1]
  by_cases h2 : roots.length < node_len.val
  · simp [h1, h2]
  by_cases hi : node_len.val ≤ idx.val
  · simp [h1, h2, hi]
  have hn : idx.val < nodes.val.length := by simp only [Slice.length] at h1; omega
  have hr : idx.val < roots.val.length := by simp only [Slice.length] at h2; omega
  simp [h1, h2, hi, show ¬ (nodes.length ≤ idx.val) by omega, show ¬ (roots.length ≤ idx.val) by omega,
    slice_index_eq nodes (U32.cast_Usize_val_eq idx) hn, slice_index_eq roots (U32.cast_Usize_val_eq idx) hr]

private theorem child_total (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (node_len : Std.Usize) (idx : Std.U32) : ∃ res, node.child nodes roots node_len idx = ok res := by
  rw [child_eq]; repeat (first | exact ⟨_, rfl⟩ | split)

private theorem mk_node_eq (op left right src_ty tgt_ty aux0 : Std.U32) :
    node.mk_node op left right src_ty tgt_ty aux0 =
      ok { op, left, right, src_ty, tgt_ty, aux0, aux1 := 0#u32, aux2 := 0#u32 } := rfl

private theorem mk_roots_spec (cmr imr amr a b : Array Std.U8 32#usize) :
    ∃ r, node.mk_roots cmr imr amr a b = ok r ∧
      r.cmr = cmr ∧ r.imr = imr ∧ r.amr = amr ∧
      toBytesList r.ihr = (Simplicity.Merkle.ihrFinalize (bytesToHash256 imr) (bytesToHash256 a) (bytesToHash256 b)).toBytes := by
  unfold node.mk_roots; obtain ⟨ihr, hihr, hb⟩ := ihr_finalize_refines imr a b
  exact ⟨{ cmr, imr, ihr, amr }, by simp [hihr], rfl, rfl, rfl, hb⟩

private theorem mk_roots_for_term
    {J : Simplicity.Ty → Simplicity.Ty → Type} {jr : Simplicity.Merkle.JetRoot J}
    {A B : Simplicity.Ty} (tm : Simplicity.Term J A B)
    (cmrArr imrArr amrArr aArr bArr : Array Std.U8 32#usize)
    (hcmr : toBytesList cmrArr = (Simplicity.Merkle.cmr jr tm).toBytes)
    (himr : toBytesList imrArr = (Simplicity.Merkle.imr jr tm).toBytes)
    (hamr : toBytesList amrArr = (Simplicity.Merkle.amr jr tm).toBytes)
    (ha : toBytesList aArr = (Simplicity.Merkle.typeRoot A).toBytes)
    (hb : toBytesList bArr = (Simplicity.Merkle.typeRoot B).toBytes) :
    ∃ r, node.mk_roots cmrArr imrArr amrArr aArr bArr = ok r ∧
      toBytesList r.cmr = (Simplicity.Merkle.cmr jr tm).toBytes ∧
      toBytesList r.imr = (Simplicity.Merkle.imr jr tm).toBytes ∧
      toBytesList r.ihr = (Simplicity.Merkle.ihr jr tm).toBytes ∧
      toBytesList r.amr = (Simplicity.Merkle.amr jr tm).toBytes := by
  obtain ⟨r, hr, hrc, hri, hra, hrihr⟩ := mk_roots_spec cmrArr imrArr amrArr aArr bArr
  exact ⟨r, hr, hrc ▸ hcmr, hri ▸ himr, by rw [hrihr, bytesToHash256_of_toBytesList himr, bytesToHash256_of_toBytesList ha, bytesToHash256_of_toBytesList hb]; rfl, hra ▸ hamr⟩

/-- Whether the node arena has a free `u32`-addressable slot at `node_len`. -/
abbrev HasCapacity (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize) : Prop :=
  node_len.val < nodes.length ∧ node_len.val < roots.length ∧ node_len.val ≤ U32.max

private theorem store_node_spec (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (node_len : Std.Usize) (nd : node.Node) (r : node.NodeRoots) :
    ∃ res nodes' roots' node_len',
      node.store_node nodes roots node_len nd r = ok (res, nodes', roots', node_len') ∧
      if HasCapacity nodes roots node_len then
        ∃ idx, res = core.result.Result.Ok idx ∧ idx.val = node_len.val ∧
          nodes' = nodes.set node_len nd ∧ roots' = roots.set node_len r ∧ node_len'.val = node_len.val + 1
      else
        res = core.result.Result.Err node.NodeError.CapacityExceeded ∧
        nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len := by
  unfold node.store_node HasCapacity
  have hmc : (UScalar.cast .Usize core.num.U32.MAX).val = U32.max := by
    rw [U32.cast_Usize_val_eq, u32_max_val, u32_max_eq]
  simp only [slice_len_ok, bind_tc_ok, lift, ge_iff_le, gt_iff_lt, UScalar.le_equiv,
    UScalar.lt_equiv, Slice.len_val, hmc]
  by_cases h1 : nodes.length ≤ node_len.val
  · exact ⟨core.result.Result.Err node.NodeError.CapacityExceeded, nodes, roots, node_len,
      by simp [h1], by rw [if_neg (by omega)]; exact ⟨rfl, rfl, rfl, rfl⟩⟩
  by_cases h2 : roots.length ≤ node_len.val
  · exact ⟨core.result.Result.Err node.NodeError.CapacityExceeded, nodes, roots, node_len,
      by simp [h1, h2], by rw [if_neg (by omega)]; exact ⟨rfl, rfl, rfl, rfl⟩⟩
  by_cases h3 : U32.max < node_len.val
  · exact ⟨core.result.Result.Err node.NodeError.CapacityExceeded, nodes, roots, node_len,
      by simp [h1, h2, h3], by rw [if_neg (by omega)]; exact ⟨rfl, rfl, rfl, rfl⟩⟩
  have hlt1 : node_len.val < nodes.length := by omega
  have hlt2 : node_len.val < roots.length := by omega
  have hle3 : node_len.val ≤ U32.max := by omega
  obtain ⟨len1, hlen1, hlen1v⟩ := usize_succ_of_index nodes node_len hlt1
  have hidx_val : (UScalar.cast .U32 node_len).val = node_len.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq .U32 node_len (by rw [u32_max_eq] at hle3; change node_len.val < 2 ^ 32; omega)
  exact ⟨core.result.Result.Ok (UScalar.cast .U32 node_len), nodes.set node_len nd, roots.set node_len r, len1,
    by simp [h1, h2, h3, slice_update_ok nodes node_len nd hlt1, slice_update_ok roots node_len r hlt2, hlen1],
    by rw [if_pos ⟨hlt1, hlt2, hle3⟩]; exact ⟨_, rfl, hidx_val, rfl, rfl, hlen1v⟩⟩

/-! ### 2. Well-formed DAG Node Arena invariant (`WfNodeArena`) -/

def castTerm {J : Simplicity.Ty → Simplicity.Ty → Type}
    {A A' B B' : Simplicity.Ty} (hA : A = A') (hB : B = B') (t : Simplicity.Term J A B) :
    Simplicity.Term J A' B' := hA ▸ hB ▸ t

@[simp] theorem castTerm_heq {J : Simplicity.Ty → Simplicity.Ty → Type}
    {A A' B B' : Simplicity.Ty} (hA : A = A') (hB : B = B') (t : Simplicity.Term J A B) :
    HEq (castTerm hA hB t) t := by subst hA hB; rfl
@[simp] theorem cmr_castTerm {J : Simplicity.Ty → Simplicity.Ty → Type}
    (jr : Simplicity.Merkle.JetRoot J) {A A' B B' : Simplicity.Ty}
    (hA : A = A') (hB : B = B') (t : Simplicity.Term J A B) :
    Simplicity.Merkle.cmr jr (castTerm hA hB t) = Simplicity.Merkle.cmr jr t := by subst hA hB; rfl
@[simp] theorem imr_castTerm {J : Simplicity.Ty → Simplicity.Ty → Type}
    (jr : Simplicity.Merkle.JetRoot J) {A A' B B' : Simplicity.Ty}
    (hA : A = A') (hB : B = B') (t : Simplicity.Term J A B) :
    Simplicity.Merkle.imr jr (castTerm hA hB t) = Simplicity.Merkle.imr jr t := by subst hA hB; rfl
@[simp] theorem ihr_castTerm {J : Simplicity.Ty → Simplicity.Ty → Type}
    (jr : Simplicity.Merkle.JetRoot J) {A A' B B' : Simplicity.Ty}
    (hA : A = A') (hB : B = B') (t : Simplicity.Term J A B) :
    Simplicity.Merkle.ihr jr (castTerm hA hB t) = Simplicity.Merkle.ihr jr t := by subst hA hB; rfl
@[simp] theorem amr_castTerm {J : Simplicity.Ty → Simplicity.Ty → Type}
    (jr : Simplicity.Merkle.JetRoot J) {A A' B B' : Simplicity.Ty}
    (hA : A = A') (hB : B = B') (t : Simplicity.Term J A B) :
    Simplicity.Merkle.amr jr (castTerm hA hB t) = Simplicity.Merkle.amr jr t := by subst hA hB; rfl

structure PrefixEq
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (nodes' : Slice node.Node) (roots' : Slice node.NodeRoots) (len : Nat) : Prop where
  nodes_len : nodes'.length = nodes.length
  roots_len : roots'.length = roots.length
  eq_at : ∀ (j : Nat), j < len → ∀ (hn : j < nodes.length) (hr : j < roots.length),
    nodes'.val[j]'(by simp only [Slice.length] at nodes_len hn ⊢; omega) = nodes.val[j]'hn ∧
    roots'.val[j]'(by simp only [Slice.length] at roots_len hr ⊢; omega) = roots.val[j]'hr

theorem PrefixEq.refl (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (len : Nat) :
    PrefixEq nodes roots nodes roots len where
  nodes_len := rfl; roots_len := rfl; eq_at _ _ _ _ := ⟨rfl, rfl⟩

private theorem PrefixEq.set_at_len (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (node_len : Std.Usize) (nd : node.Node) (r : node.NodeRoots) :
    PrefixEq nodes roots (nodes.set node_len nd) (roots.set node_len r) node_len.val where
  nodes_len := Slice.set_length _ _ _; roots_len := Slice.set_length _ _ _
  eq_at j hj _ _ := ⟨by simp [Slice.set_val_eq, show node_len.val ≠ j by omega],
                     by simp [Slice.set_val_eq, show node_len.val ≠ j by omega]⟩

inductive NodeOpWf {J : Simplicity.Ty → Simplicity.Ty → Type}
    (jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32)
    {tyLen : Nat} (tyDenote : Fin tyLen → Simplicity.Ty) (i : Nat)
    (childSrc childTgt : (k : Nat) → k < i → Fin tyLen)
    (childTerm : (k : Nat) → (hk : k < i) →
      Simplicity.Term J (tyDenote (childSrc k hk)) (tyDenote (childTgt k hk)))
    (nd : node.Node) (sIdx tIdx : Fin tyLen)
    : Simplicity.Term J (tyDenote sIdx) (tyDenote tIdx) → Prop where
  | iden (hst : sIdx = tIdx) :
      nd.op = node.OP_IDEN → nd.left = 0#u32 → nd.right = 0#u32 → nd.aux0 = 0#u32 →
      NodeOpWf jetId tyDenote i childSrc childTgt childTerm nd sIdx tIdx
        (castTerm rfl (congrArg tyDenote hst) .iden)
  | unit (ht : .unit = tyDenote tIdx) :
      nd.op = node.OP_UNIT → nd.left = 0#u32 → nd.right = 0#u32 → nd.aux0 = 0#u32 →
      NodeOpWf jetId tyDenote i childSrc childTgt childTerm nd sIdx tIdx
        (castTerm rfl ht .unit)
  | injl (ht : nd.left.val < i) (C : Simplicity.Ty)
      (hsrc : childSrc nd.left.val ht = sIdx)
      (htgt : .sum (tyDenote (childTgt nd.left.val ht)) C = tyDenote tIdx) :
      nd.op = node.OP_INJL → nd.right = 0#u32 → nd.aux0 = 0#u32 →
      NodeOpWf jetId tyDenote i childSrc childTgt childTerm nd sIdx tIdx
        (castTerm (congrArg tyDenote hsrc) htgt (.injl (childTerm nd.left.val ht)))
  | injr (ht : nd.left.val < i) (B : Simplicity.Ty)
      (hsrc : childSrc nd.left.val ht = sIdx)
      (htgt : .sum B (tyDenote (childTgt nd.left.val ht)) = tyDenote tIdx) :
      nd.op = node.OP_INJR → nd.right = 0#u32 → nd.aux0 = 0#u32 →
      NodeOpWf jetId tyDenote i childSrc childTgt childTerm nd sIdx tIdx
        (castTerm (congrArg tyDenote hsrc) htgt (.injr (childTerm nd.left.val ht)))
  | take (ht : nd.left.val < i) (B : Simplicity.Ty)
      (hsrc : .prod (tyDenote (childSrc nd.left.val ht)) B = tyDenote sIdx)
      (htgt : childTgt nd.left.val ht = tIdx) :
      nd.op = node.OP_TAKE → nd.right = 0#u32 → nd.aux0 = 0#u32 →
      NodeOpWf jetId tyDenote i childSrc childTgt childTerm nd sIdx tIdx
        (castTerm hsrc (congrArg tyDenote htgt) (.take (childTerm nd.left.val ht)))
  | drop (ht : nd.left.val < i) (A : Simplicity.Ty)
      (hsrc : .prod A (tyDenote (childSrc nd.left.val ht)) = tyDenote sIdx)
      (htgt : childTgt nd.left.val ht = tIdx) :
      nd.op = node.OP_DROP → nd.right = 0#u32 → nd.aux0 = 0#u32 →
      NodeOpWf jetId tyDenote i childSrc childTgt childTerm nd sIdx tIdx
        (castTerm hsrc (congrArg tyDenote htgt) (.drop (childTerm nd.left.val ht)))
  | comp (hs : nd.left.val < i) (ht : nd.right.val < i)
      (hsrc : childSrc nd.left.val hs = sIdx)
      (hmid : childTgt nd.left.val hs = childSrc nd.right.val ht)
      (htgt : childTgt nd.right.val ht = tIdx) :
      nd.op = node.OP_COMP → nd.aux0 = 0#u32 →
      NodeOpWf jetId tyDenote i childSrc childTgt childTerm nd sIdx tIdx
        (castTerm (congrArg tyDenote hsrc) (congrArg tyDenote htgt)
          (.comp (childTerm nd.left.val hs)
                 (castTerm (congrArg tyDenote hmid.symm) rfl (childTerm nd.right.val ht))))
  | case (hs : nd.left.val < i) (ht : nd.right.val < i) (A B C : Simplicity.Ty)
      (hsrc : .prod (.sum A B) C = tyDenote sIdx)
      (hsSrc : tyDenote (childSrc nd.left.val hs) = .prod A C)
      (htSrc : tyDenote (childSrc nd.right.val ht) = .prod B C)
      (hsTgt : childTgt nd.left.val hs = tIdx) (htTgt : childTgt nd.right.val ht = tIdx) :
      nd.op = node.OP_CASE → nd.aux0 = 0#u32 →
      NodeOpWf jetId tyDenote i childSrc childTgt childTerm nd sIdx tIdx
        (castTerm hsrc rfl
          (.case (castTerm hsSrc (congrArg tyDenote hsTgt) (childTerm nd.left.val hs))
                 (castTerm htSrc (congrArg tyDenote htTgt) (childTerm nd.right.val ht))))
  | assertl (hs : nd.left.val < i) (A B C : Simplicity.Ty) (cmrR : Simplicity.Hash256)
      (hsrc : .prod (.sum A B) C = tyDenote sIdx)
      (hsSrc : tyDenote (childSrc nd.left.val hs) = .prod A C)
      (hsTgt : childTgt nd.left.val hs = tIdx) :
      nd.op = node.OP_ASSERTL → nd.right = 0#u32 → nd.aux0 = 0#u32 →
      NodeOpWf jetId tyDenote i childSrc childTgt childTerm nd sIdx tIdx
        (castTerm hsrc rfl
          (.assertl (B := B) (castTerm hsSrc (congrArg tyDenote hsTgt) (childTerm nd.left.val hs)) cmrR))
  | assertr (ht : nd.right.val < i) (A B C : Simplicity.Ty) (cmrL : Simplicity.Hash256)
      (hsrc : .prod (.sum A B) C = tyDenote sIdx)
      (htSrc : tyDenote (childSrc nd.right.val ht) = .prod B C)
      (htTgt : childTgt nd.right.val ht = tIdx) :
      nd.op = node.OP_ASSERTR → nd.left = 0#u32 → nd.aux0 = 0#u32 →
      NodeOpWf jetId tyDenote i childSrc childTgt childTerm nd sIdx tIdx
        (castTerm hsrc rfl
          (.assertr (A := A) cmrL (castTerm htSrc (congrArg tyDenote htTgt) (childTerm nd.right.val ht))))
  | pair (hs : nd.left.val < i) (ht : nd.right.val < i)
      (hsSrc : childSrc nd.left.val hs = sIdx) (htSrc : childSrc nd.right.val ht = sIdx)
      (htgt : .prod (tyDenote (childTgt nd.left.val hs)) (tyDenote (childTgt nd.right.val ht)) = tyDenote tIdx) :
      nd.op = node.OP_PAIR → nd.aux0 = 0#u32 →
      NodeOpWf jetId tyDenote i childSrc childTgt childTerm nd sIdx tIdx
        (castTerm rfl htgt
          (.pair (castTerm (congrArg tyDenote hsSrc) rfl (childTerm nd.left.val hs))
                 (castTerm (congrArg tyDenote htSrc) rfl (childTerm nd.right.val ht))))
  | disconnect (hs : nd.left.val < i) (ht : nd.right.val < i) (B C D : Simplicity.Ty)
      (hsSrc : tyDenote (childSrc nd.left.val hs) = .prod (.word 8) (tyDenote sIdx))
      (hsTgt : tyDenote (childTgt nd.left.val hs) = .prod B C)
      (htSrc : tyDenote (childSrc nd.right.val ht) = C)
      (htTgt : tyDenote (childTgt nd.right.val ht) = D)
      (htgt : .prod B D = tyDenote tIdx) :
      nd.op = node.OP_DISCONNECT → nd.aux0 = 0#u32 →
      NodeOpWf jetId tyDenote i childSrc childTgt childTerm nd sIdx tIdx
        (castTerm rfl htgt
          (.disconnect (castTerm hsSrc hsTgt (childTerm nd.left.val hs))
                       (castTerm htSrc htTgt (childTerm nd.right.val ht))))
  | witness (b : (tyDenote tIdx).Sem) :
      nd.op = node.OP_WITNESS → nd.aux0 = 0#u32 →
      NodeOpWf jetId tyDenote i childSrc childTgt childTerm nd sIdx tIdx (.witness b)
  | fail (h1 h2 : Simplicity.Hash256) :
      nd.op = node.OP_FAIL → nd.left = 0#u32 → nd.right = 0#u32 → nd.aux0 = 0#u32 →
      NodeOpWf jetId tyDenote i childSrc childTgt childTerm nd sIdx tIdx (.fail h1 h2)
  | word (w : BitVec (2 ^ nd.aux0.val)) (hn : nd.aux0.val < 32)
      (hsrc : .unit = tyDenote sIdx) (htgt : .word nd.aux0.val = tyDenote tIdx) :
      nd.op = node.OP_WORD → nd.right = 0#u32 →
      NodeOpWf jetId tyDenote i childSrc childTgt childTerm nd sIdx tIdx
        (castTerm hsrc htgt (.word nd.aux0.val w))
  | jet (j : J (tyDenote sIdx) (tyDenote tIdx)) :
      nd.op = node.OP_JET → nd.left = 0#u32 → nd.right = 0#u32 → nd.aux0 = jetId j →
      NodeOpWf jetId tyDenote i childSrc childTgt childTerm nd sIdx tIdx (.jet j)

private theorem NodeOpWf.congr {J : Simplicity.Ty → Simplicity.Ty → Type}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {tyLen : Nat} {tyDenote : Fin tyLen → Simplicity.Ty} {i₁ i₂ : Nat} (hi : i₁ = i₂)
    {cSrc₁ cTgt₁ : (k : Nat) → k < i₁ → Fin tyLen} {cSrc₂ cTgt₂ : (k : Nat) → k < i₂ → Fin tyLen}
    {cTerm₁ : (k : Nat) → (hk : k < i₁) → Simplicity.Term J (tyDenote (cSrc₁ k hk)) (tyDenote (cTgt₁ k hk))}
    {cTerm₂ : (k : Nat) → (hk : k < i₂) → Simplicity.Term J (tyDenote (cSrc₂ k hk)) (tyDenote (cTgt₂ k hk))}
    {nd₁ nd₂ : node.Node} {s₁ t₁ s₂ t₂ : Fin tyLen}
    {tm₁ : Simplicity.Term J (tyDenote s₁) (tyDenote t₁)}
    {tm₂ : Simplicity.Term J (tyDenote s₂) (tyDenote t₂)}
    (hSrc : HEq cSrc₁ cSrc₂) (hTgt : HEq cTgt₁ cTgt₂) (hTerm : HEq cTerm₁ cTerm₂)
    (hnd : nd₁ = nd₂) (hs : s₁ = s₂) (ht : t₁ = t₂) (htm : HEq tm₁ tm₂)
    (h : NodeOpWf jetId tyDenote i₁ cSrc₁ cTgt₁ cTerm₁ nd₁ s₁ t₁ tm₁) :
    NodeOpWf jetId tyDenote i₂ cSrc₂ cTgt₂ cTerm₂ nd₂ s₂ t₂ tm₂ := by
  subst hi hnd hs ht; cases hSrc; cases hTgt; cases hTerm; cases htm; exact h

private theorem childIdx_heq {tyLen i₁ i₂ : Nat} (hi : i₁ = i₂)
    (f₁ : (k : Nat) → k < i₁ → Fin tyLen) (f₂ : (k : Nat) → k < i₂ → Fin tyLen)
    (hf : ∀ (k : Nat) (hk₁ : k < i₁) (hk₂ : k < i₂), f₁ k hk₁ = f₂ k hk₂) : HEq f₁ f₂ := by
  subst hi; exact heq_of_eq (funext fun k => funext fun hk => hf k hk hk)

private theorem childTerm_heq {J : Simplicity.Ty → Simplicity.Ty → Type}
    {tyLen i₁ i₂ : Nat} {tyDenote : Fin tyLen → Simplicity.Ty} (hi : i₁ = i₂)
    {cSrc₁ cTgt₁ : (k : Nat) → k < i₁ → Fin tyLen} {cSrc₂ cTgt₂ : (k : Nat) → k < i₂ → Fin tyLen}
    (hSrc : HEq cSrc₁ cSrc₂) (hTgt : HEq cTgt₁ cTgt₂)
    (f₁ : (k : Nat) → (hk : k < i₁) → Simplicity.Term J (tyDenote (cSrc₁ k hk)) (tyDenote (cTgt₁ k hk)))
    (f₂ : (k : Nat) → (hk : k < i₂) → Simplicity.Term J (tyDenote (cSrc₂ k hk)) (tyDenote (cTgt₂ k hk)))
    (hf : ∀ (k : Nat) (hk₁ : k < i₁) (hk₂ : k < i₂), HEq (f₁ k hk₁) (f₂ k hk₂)) : HEq f₁ f₂ := by
  subst hi; cases hSrc; cases hTgt; exact heq_of_eq (funext fun k => funext fun hk => eq_of_heq (hf k hk hk))

structure WfNodeArena
    {J : Simplicity.Ty → Simplicity.Ty → Type}
    (jr : Simplicity.Merkle.JetRoot J)
    (jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32)
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (tyLen : Nat) (tyDenote : Fin tyLen → Simplicity.Ty)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (nodeLen : Nat) (srcIdx tgtIdx : Fin nodeLen → Fin tyLen)
    (denote : (i : Fin nodeLen) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))) : Prop where
  wf_ty : WfTyArena tys tmrs tyLen tyDenote
  len_le_nodes : nodeLen ≤ nodes.length
  len_le_roots : nodeLen ≤ roots.length
  entry_wf : ∀ (i : Fin nodeLen),
    let nd := nodes.val[i.val]'(Nat.lt_of_lt_of_le i.isLt len_le_nodes)
    let rt := roots.val[i.val]'(Nat.lt_of_lt_of_le i.isLt len_le_roots)
    nd.src_ty.val = (srcIdx i).val ∧ nd.tgt_ty.val = (tgtIdx i).val ∧
    nd.aux1 = 0#u32 ∧ nd.aux2 = 0#u32 ∧
    NodeOpWf jetId tyDenote i.val
      (fun k hk => srcIdx ⟨k, Nat.lt_trans hk i.isLt⟩)
      (fun k hk => tgtIdx ⟨k, Nat.lt_trans hk i.isLt⟩)
      (fun k hk => denote ⟨k, Nat.lt_trans hk i.isLt⟩) nd (srcIdx i) (tgtIdx i) (denote i) ∧
    toBytesList rt.cmr = (Simplicity.Merkle.cmr jr (denote i)).toBytes ∧
    toBytesList rt.imr = (Simplicity.Merkle.imr jr (denote i)).toBytes ∧
    toBytesList rt.ihr = (Simplicity.Merkle.ihr jr (denote i)).toBytes ∧
    toBytesList rt.amr = (Simplicity.Merkle.amr jr (denote i)).toBytes

theorem WfNodeArena.empty
    {J : Simplicity.Ty → Simplicity.Ty → Type}
    (jr : Simplicity.Merkle.JetRoot J) (jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32)
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {tyLen : Nat} {tyDenote : Fin tyLen → Simplicity.Ty}
    (hwfTy : WfTyArena tys tmrs tyLen tyDenote) (nodes : Slice node.Node) (roots : Slice node.NodeRoots) :
    WfNodeArena jr jetId tys tmrs tyLen tyDenote nodes roots 0
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) where
  wf_ty := hwfTy; len_le_nodes := Nat.zero_le _; len_le_roots := Nat.zero_le _; entry_wf i := Fin.elim0 i

theorem WfNodeArena.of_prefix_eq
    {J : Simplicity.Ty → Simplicity.Ty → Type} {jr : Simplicity.Merkle.JetRoot J}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {tyLen : Nat} {tyDenote : Fin tyLen → Simplicity.Ty}
    {nodes nodes' : Slice node.Node} {roots roots' : Slice node.NodeRoots}
    {nodeLen : Nat} {srcIdx tgtIdx : Fin nodeLen → Fin tyLen}
    {denote : (i : Fin nodeLen) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs tyLen tyDenote nodes roots nodeLen srcIdx tgtIdx denote)
    (hpref : PrefixEq nodes roots nodes' roots' nodeLen) :
    WfNodeArena jr jetId tys tmrs tyLen tyDenote nodes' roots' nodeLen srcIdx tgtIdx denote where
  wf_ty := hwf.wf_ty
  len_le_nodes := by rw [hpref.nodes_len]; exact hwf.len_le_nodes
  len_le_roots := by rw [hpref.roots_len]; exact hwf.len_le_roots
  entry_wf i := by
    have ⟨hn, hr⟩ := hpref.eq_at i.val i.isLt (Nat.lt_of_lt_of_le i.isLt hwf.len_le_nodes) (Nat.lt_of_lt_of_le i.isLt hwf.len_le_roots)
    simpa only [hn, hr] using hwf.entry_wf i

theorem WfNodeArena.src_ty_lt
    {J : Simplicity.Ty → Simplicity.Ty → Type} {jr : Simplicity.Merkle.JetRoot J}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {tyLen : Nat} {tyDenote : Fin tyLen → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots}
    {nodeLen : Nat} {srcIdx tgtIdx : Fin nodeLen → Fin tyLen}
    {denote : (i : Fin nodeLen) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs tyLen tyDenote nodes roots nodeLen srcIdx tgtIdx denote) (i : Fin nodeLen) :
    (nodes.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_nodes)).src_ty.val < tyLen := by
  rw [(hwf.entry_wf i).1]; exact (srcIdx i).isLt

theorem WfNodeArena.tgt_ty_lt
    {J : Simplicity.Ty → Simplicity.Ty → Type} {jr : Simplicity.Merkle.JetRoot J}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {tyLen : Nat} {tyDenote : Fin tyLen → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots}
    {nodeLen : Nat} {srcIdx tgtIdx : Fin nodeLen → Fin tyLen}
    {denote : (i : Fin nodeLen) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs tyLen tyDenote nodes roots nodeLen srcIdx tgtIdx denote) (i : Fin nodeLen) :
    (nodes.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_nodes)).tgt_ty.val < tyLen := by
  rw [(hwf.entry_wf i).2.1]; exact (tgtIdx i).isLt

private theorem WfNodeArena.child_roots_hash
    {J : Simplicity.Ty → Simplicity.Ty → Type} {jr : Simplicity.Merkle.JetRoot J}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {tyLen : Nat} {tyDenote : Fin tyLen → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots}
    {nodeLen : Nat} {srcIdx tgtIdx : Fin nodeLen → Fin tyLen}
    {denote : (i : Fin nodeLen) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs tyLen tyDenote nodes roots nodeLen srcIdx tgtIdx denote) (i : Fin nodeLen) :
    let rt := roots.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_roots)
    bytesToHash256 rt.cmr = Simplicity.Merkle.cmr jr (denote i) ∧
    bytesToHash256 rt.imr = Simplicity.Merkle.imr jr (denote i) ∧
    bytesToHash256 rt.ihr = Simplicity.Merkle.ihr jr (denote i) ∧
    bytesToHash256 rt.amr = Simplicity.Merkle.amr jr (denote i) :=
  let h := (hwf.entry_wf i).2.2.2.2.2
  ⟨bytesToHash256_of_toBytesList h.1, bytesToHash256_of_toBytesList h.2.1,
   bytesToHash256_of_toBytesList h.2.2.1, bytesToHash256_of_toBytesList h.2.2.2⟩

def PushOk {J : Simplicity.Ty → Simplicity.Ty → Type}
    (jr : Simplicity.Merkle.JetRoot J) (jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32)
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (tyLen : Nat) (tyDenote : Fin tyLen → Simplicity.Ty)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (nodeLen : Nat)
    (srcIdx tgtIdx : Fin nodeLen → Fin tyLen)
    (denote : (i : Fin nodeLen) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i)))
    (idx : Std.U32) (nodes' : Slice node.Node) (roots' : Slice node.NodeRoots) (nodeLen' : Std.Usize)
    (nd : node.Node) (sNew tNew : Fin tyLen) (newTerm : Simplicity.Term J (tyDenote sNew) (tyDenote tNew)) : Prop :=
  ∃ (hlen' : nodeLen'.val = nodeLen + 1)
    (srcIdx' tgtIdx' : Fin nodeLen'.val → Fin tyLen)
    (denote' : (i : Fin nodeLen'.val) → Simplicity.Term J (tyDenote (srcIdx' i)) (tyDenote (tgtIdx' i))),
    idx.val = nodeLen ∧ (∃ h : nodeLen < nodes'.length, nodes'.val[nodeLen]'h = nd) ∧
    PrefixEq nodes roots nodes' roots' nodeLen ∧
    (∀ (j : Nat) (hj : j < nodeLen),
      srcIdx' ⟨j, by omega⟩ = srcIdx ⟨j, hj⟩ ∧ tgtIdx' ⟨j, by omega⟩ = tgtIdx ⟨j, hj⟩ ∧
      HEq (denote' ⟨j, by omega⟩) (denote ⟨j, hj⟩)) ∧
    srcIdx' ⟨nodeLen, by omega⟩ = sNew ∧ tgtIdx' ⟨nodeLen, by omega⟩ = tNew ∧
    HEq (denote' ⟨nodeLen, by omega⟩) newTerm ∧
    WfNodeArena jr jetId tys tmrs tyLen tyDenote nodes' roots' nodeLen'.val srcIdx' tgtIdx' denote'

def PushErr {J : Simplicity.Ty → Simplicity.Ty → Type}
    (jr : Simplicity.Merkle.JetRoot J) (jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32)
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (tyLen : Nat) (tyDenote : Fin tyLen → Simplicity.Ty)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (nodeLen : Std.Usize)
    (srcIdx tgtIdx : Fin nodeLen.val → Fin tyLen)
    (denote : (i : Fin nodeLen.val) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i)))
    (nodes' : Slice node.Node) (roots' : Slice node.NodeRoots) (nodeLen' : Std.Usize) : Prop :=
  nodeLen' = nodeLen ∧ nodes' = nodes ∧ roots' = roots ∧
  PrefixEq nodes roots nodes' roots' nodeLen.val ∧
  WfNodeArena jr jetId tys tmrs tyLen tyDenote nodes' roots' nodeLen.val srcIdx tgtIdx denote

theorem PushErr.of_hwf
    {J : Simplicity.Ty → Simplicity.Ty → Type} {jr : Simplicity.Merkle.JetRoot J}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {tyLen : Nat} {tyDenote : Fin tyLen → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {nodeLen : Std.Usize}
    {srcIdx tgtIdx : Fin nodeLen.val → Fin tyLen}
    {denote : (i : Fin nodeLen.val) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs tyLen tyDenote nodes roots nodeLen.val srcIdx tgtIdx denote) :
    PushErr jr jetId tys tmrs tyLen tyDenote nodes roots nodeLen srcIdx tgtIdx denote nodes roots nodeLen :=
  ⟨rfl, rfl, rfl, PrefixEq.refl nodes roots nodeLen.val, hwf⟩

private theorem store_node_push_refines
    {J : Simplicity.Ty → Simplicity.Ty → Type} {jr : Simplicity.Merkle.JetRoot J}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {tyLen : Nat} {tyDenote : Fin tyLen → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {srcIdx tgtIdx : Fin node_len.val → Fin tyLen}
    {denote : (i : Fin node_len.val) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs tyLen tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (nd : node.Node) (r : node.NodeRoots) (sNew tNew : Fin tyLen)
    (newTerm : Simplicity.Term J (tyDenote sNew) (tyDenote tNew))
    (hnd_src : nd.src_ty.val = sNew.val) (hnd_tgt : nd.tgt_ty.val = tNew.val)
    (hnd_aux1 : nd.aux1 = 0#u32) (hnd_aux2 : nd.aux2 = 0#u32)
    (hop : NodeOpWf jetId tyDenote node_len.val
      (fun k hk => srcIdx ⟨k, hk⟩) (fun k hk => tgtIdx ⟨k, hk⟩) (fun k hk => denote ⟨k, hk⟩)
      nd sNew tNew newTerm)
    (hcmr : toBytesList r.cmr = (Simplicity.Merkle.cmr jr newTerm).toBytes)
    (himr : toBytesList r.imr = (Simplicity.Merkle.imr jr newTerm).toBytes)
    (hihr : toBytesList r.ihr = (Simplicity.Merkle.ihr jr newTerm).toBytes)
    (hamr : toBytesList r.amr = (Simplicity.Merkle.amr jr newTerm).toBytes) :
    ∃ res nodes' roots' node_len',
      node.store_node nodes roots node_len nd r = ok (res, nodes', roots', node_len') ∧
      match res with
      | core.result.Result.Ok idx =>
          HasCapacity nodes roots node_len ∧
          PushOk jr jetId tys tmrs tyLen tyDenote nodes roots node_len.val srcIdx tgtIdx denote
            idx nodes' roots' node_len' nd sNew tNew newTerm
      | core.result.Result.Err e =>
          e = node.NodeError.CapacityExceeded ∧ ¬ HasCapacity nodes roots node_len ∧
          PushErr jr jetId tys tmrs tyLen tyDenote nodes roots node_len srcIdx tgtIdx denote
            nodes' roots' node_len' := by
  obtain ⟨res, nodes', roots', node_len', hstore, hspec⟩ := store_node_spec nodes roots node_len nd r
  by_cases hcap : HasCapacity nodes roots node_len
  · rw [if_pos hcap] at hspec; obtain ⟨idx, rfl, hidx, rfl, rfl, hlen'⟩ := hspec
    let srcIdx' : Fin node_len'.val → Fin tyLen := fun i => if h : i.val < node_len.val then srcIdx ⟨i.val, h⟩ else sNew
    let tgtIdx' : Fin node_len'.val → Fin tyLen := fun i => if h : i.val < node_len.val then tgtIdx ⟨i.val, h⟩ else tNew
    let denote' : (i : Fin node_len'.val) → Simplicity.Term J (tyDenote (srcIdx' i)) (tyDenote (tgtIdx' i)) :=
      fun i => if h : i.val < node_len.val then castTerm (by simp [srcIdx', h]) (by simp [tgtIdx', h]) (denote ⟨i.val, h⟩)
               else castTerm (by simp [srcIdx', h]) (by simp [tgtIdx', h]) newTerm
    have hle_n' : node_len'.val ≤ (nodes.set node_len nd).length := by rw [Slice.set_length]; have := hcap.1; omega
    have hle_r' : node_len'.val ≤ (roots.set node_len r).length := by rw [Slice.set_length]; have := hcap.2.1; omega
    have hwf' : WfNodeArena jr jetId tys tmrs tyLen tyDenote (nodes.set node_len nd) (roots.set node_len r) node_len'.val srcIdx' tgtIdx' denote' := by
      refine ⟨hwf.wf_ty, hle_n', hle_r', fun i => ?_⟩
      by_cases hi : i.val < node_len.val
      · have hnd_eq : (nodes.set node_len nd).val[i.val]'(Nat.lt_of_lt_of_le i.isLt hle_n') =
            nodes.val[i.val]'(Nat.lt_of_lt_of_le hi hwf.len_le_nodes) := by simp [Slice.set_val_eq, show node_len.val ≠ i.val by omega]
        have hrt_eq : (roots.set node_len r).val[i.val]'(Nat.lt_of_lt_of_le i.isLt hle_r') =
            roots.val[i.val]'(Nat.lt_of_lt_of_le hi hwf.len_le_roots) := by simp [Slice.set_val_eq, show node_len.val ≠ i.val by omega]
        have hp := hwf.entry_wf ⟨i.val, hi⟩; dsimp only at hp
        have hcSrc := childIdx_heq (i₁ := i.val) (i₂ := i.val) rfl (fun k hk => srcIdx ⟨k, Nat.lt_trans hk hi⟩)
          (fun k hk => srcIdx' ⟨k, Nat.lt_trans hk i.isLt⟩) (fun k hk _ => by simp [srcIdx', Nat.lt_trans hk hi])
        have hcTgt := childIdx_heq (i₁ := i.val) (i₂ := i.val) rfl (fun k hk => tgtIdx ⟨k, Nat.lt_trans hk hi⟩)
          (fun k hk => tgtIdx' ⟨k, Nat.lt_trans hk i.isLt⟩) (fun k hk _ => by simp [tgtIdx', Nat.lt_trans hk hi])
        have hcTerm := childTerm_heq rfl hcSrc hcTgt (fun k hk => denote ⟨k, Nat.lt_trans hk hi⟩)
          (fun k hk => denote' ⟨k, Nat.lt_trans hk i.isLt⟩) (fun k hk _ => by simp only [denote', Nat.lt_trans hk hi, ↓reduceDIte]; exact (castTerm_heq _ _ _).symm)
        dsimp only
        refine ⟨by rw [hnd_eq]; simp [srcIdx', hi, hp.1], by rw [hnd_eq]; simp [tgtIdx', hi, hp.2.1],
          by rw [hnd_eq]; exact hp.2.2.1, by rw [hnd_eq]; exact hp.2.2.2.1,
          NodeOpWf.congr rfl hcSrc hcTgt hcTerm hnd_eq.symm (by simp [srcIdx', hi]) (by simp [tgtIdx', hi])
            (by simp only [denote', hi, ↓reduceDIte]; exact (castTerm_heq _ _ _).symm) hp.2.2.2.2.1,
          by rw [hrt_eq]; simp [denote', hi, hp.2.2.2.2.2.1], by rw [hrt_eq]; simp [denote', hi, hp.2.2.2.2.2.2.1],
          by rw [hrt_eq]; simp [denote', hi, hp.2.2.2.2.2.2.2.1], by rw [hrt_eq]; simp [denote', hi, hp.2.2.2.2.2.2.2.2]⟩
      · have hie : i.val = node_len.val := by omega
        have hnd_eq : (nodes.set node_len nd).val[i.val]'(Nat.lt_of_lt_of_le i.isLt hle_n') = nd := by simp [Slice.set_val_eq, hie]
        have hrt_eq : (roots.set node_len r).val[i.val]'(Nat.lt_of_lt_of_le i.isLt hle_r') = r := by simp [Slice.set_val_eq, hie]
        have hcSrc := childIdx_heq hie.symm (fun k hk => srcIdx ⟨k, hk⟩)
          (fun k hk => srcIdx' ⟨k, Nat.lt_trans hk i.isLt⟩) (fun k hk _ => by simp [srcIdx', hk])
        have hcTgt := childIdx_heq hie.symm (fun k hk => tgtIdx ⟨k, hk⟩)
          (fun k hk => tgtIdx' ⟨k, Nat.lt_trans hk i.isLt⟩) (fun k hk _ => by simp [tgtIdx', hk])
        have hcTerm := childTerm_heq hie.symm hcSrc hcTgt (fun k hk => denote ⟨k, hk⟩)
          (fun k hk => denote' ⟨k, Nat.lt_trans hk i.isLt⟩) (fun k hk _ => by simp only [denote', hk, ↓reduceDIte]; exact (castTerm_heq _ _ _).symm)
        dsimp only
        refine ⟨by rw [hnd_eq]; simp [srcIdx', hi, hnd_src], by rw [hnd_eq]; simp [tgtIdx', hi, hnd_tgt],
          by rw [hnd_eq]; exact hnd_aux1, by rw [hnd_eq]; exact hnd_aux2,
          NodeOpWf.congr hie.symm hcSrc hcTgt hcTerm hnd_eq.symm (by simp [srcIdx', hi]) (by simp [tgtIdx', hi])
            (by simp only [denote', hi, ↓reduceDIte]; exact (castTerm_heq _ _ _).symm) hop,
          by rw [hrt_eq]; simp [denote', hi, hcmr], by rw [hrt_eq]; simp [denote', hi, himr],
          by rw [hrt_eq]; simp [denote', hi, hihr], by rw [hrt_eq]; simp [denote', hi, hamr]⟩
    exact ⟨_, _, _, _, hstore, hcap, hlen', srcIdx', tgtIdx', denote', hidx,
      ⟨by rw [Slice.set_length]; exact hcap.1, by simp [Slice.set_val_eq]⟩,
      PrefixEq.set_at_len nodes roots node_len nd r,
      fun j hj => ⟨by simp [srcIdx', hj], by simp [tgtIdx', hj], by simp only [denote', hj, ↓reduceDIte]; exact castTerm_heq _ _ _⟩,
      by simp [srcIdx'], by simp [tgtIdx'], by simp only [denote', Nat.lt_irrefl, ↓reduceDIte]; exact castTerm_heq _ _ _, hwf'⟩
  · rw [if_neg hcap] at hspec; obtain ⟨rfl, rfl, rfl, rfl⟩ := hspec
    exact ⟨_, _, _, _, hstore, rfl, hcap, PushErr.of_hwf hwf⟩

/-! ### 3. Unconditional panic-freedom & refinement for all 16 `node_push_*` functions -/

section PushCombinators

variable {J : Simplicity.Ty → Simplicity.Ty → Type} {jr : Simplicity.Merkle.JetRoot J}
variable {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
variable {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
variable {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
variable {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
variable {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
variable {denote : (i : Fin node_len.val) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}

private theorem child_wf
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (idx : Std.U32) :
    node.child nodes roots node_len idx =
      if h : idx.val < node_len.val then
        ok (core.result.Result.Ok
          (nodes.val[idx.val]'(Nat.lt_of_lt_of_le h hwf.len_le_nodes),
           roots.val[idx.val]'(Nat.lt_of_lt_of_le h hwf.len_le_roots)))
      else ok (core.result.Result.Err node.NodeError.InvalidChild) := by
  rw [child_eq, dif_neg (by have := hwf.len_le_nodes; have := hwf.len_le_roots; omega)]
  by_cases h : idx.val < node_len.val
  · rw [dif_neg (by omega), dif_pos h]
  · rw [dif_pos (by omega), dif_neg h]

private theorem ty_tmrs_err (hwf : WfTyArena tys tmrs ty_len.val tyDenote)
    {x y : Std.U32} (h : ¬ (x.val < ty_len.val ∧ y.val < ty_len.val)) :
    node.ty_tmrs tys tmrs ty_len x y = ok (core.result.Result.Err node.NodeError.InvalidType) := by
  rw [ty_tmrs_eq, dif_neg (by have := hwf.len_le_tys; have := hwf.len_le_tmrs; omega), dif_pos (by omega)]

private theorem node_src_tmr_bytes
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (i : Fin node_len.val) :
    let nd := nodes.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_nodes)
    toBytesList (tmrs.val[nd.src_ty.val]'(Nat.lt_of_lt_of_le (hwf.src_ty_lt i) hwf.wf_ty.len_le_tmrs)) =
      (Simplicity.Merkle.typeRoot (tyDenote (srcIdx i))).toBytes := by
  simpa only [(hwf.entry_wf i).1] using wfTy_tmr_bytes hwf.wf_ty (srcIdx i)

private theorem node_src_tmr_hash
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (i : Fin node_len.val) :
    let nd := nodes.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_nodes)
    bytesToHash256 (tmrs.val[nd.src_ty.val]'(Nat.lt_of_lt_of_le (hwf.src_ty_lt i) hwf.wf_ty.len_le_tmrs)) =
      Simplicity.Merkle.typeRoot (tyDenote (srcIdx i)) := bytesToHash256_of_toBytesList (node_src_tmr_bytes hwf i)

private theorem node_tgt_tmr_bytes
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (i : Fin node_len.val) :
    let nd := nodes.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_nodes)
    toBytesList (tmrs.val[nd.tgt_ty.val]'(Nat.lt_of_lt_of_le (hwf.tgt_ty_lt i) hwf.wf_ty.len_le_tmrs)) =
      (Simplicity.Merkle.typeRoot (tyDenote (tgtIdx i))).toBytes := by
  simpa only [(hwf.entry_wf i).2.1] using wfTy_tmr_bytes hwf.wf_ty (tgtIdx i)

private theorem node_tgt_tmr_hash
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (i : Fin node_len.val) :
    let nd := nodes.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_nodes)
    bytesToHash256 (tmrs.val[nd.tgt_ty.val]'(Nat.lt_of_lt_of_le (hwf.tgt_ty_lt i) hwf.wf_ty.len_le_tmrs)) =
      Simplicity.Merkle.typeRoot (tyDenote (tgtIdx i)) := bytesToHash256_of_toBytesList (node_tgt_tmr_bytes hwf i)

private theorem total_push_of_wp
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {m : RustM (core.result.Result Std.U32 node.NodeError × Slice node.Node × Slice node.NodeRoots × Std.Usize)}
    (h : m ⦃ fun p => ∀ e, p.1 = core.result.Result.Err e → p.2.1 = nodes ∧ p.2.2.1 = roots ∧ p.2.2.2 = node_len ⦄) :
    ∃ res nodes' roots' node_len', m = ok (res, nodes', roots', node_len') ∧
      (∀ e, res = core.result.Result.Err e → nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len) :=
  let ⟨⟨res, n', r', l'⟩, hm, hrb⟩ := WP.spec_imp_exists h; ⟨res, n', r', l', hm, hrb⟩

private theorem wp_true_of_exists {m : RustM α} (h : ∃ x, m = ok x) : m ⦃ fun _ => True ⦄ :=
  WP.exists_imp_spec (let ⟨x, hx⟩ := h; ⟨x, hx, trivial⟩)

@[local step] private theorem ty_tmrs_wp (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize) (x y : Std.U32) :
    node.ty_tmrs tys tmrs ty_len x y ⦃ fun _ => True ⦄ := wp_true_of_exists (ty_tmrs_total tys tmrs ty_len x y)
@[local step] private theorem tmrs_abcd_wp (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize) (a b c d p : Std.U32) :
    node.tmrs_abcd tys tmrs ty_len a b c d p ⦃ fun _ => True ⦄ := wp_true_of_exists (tmrs_abcd_total tys tmrs ty_len a b c d p)
@[local step] private theorem ty_split_wp (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx tag : Std.U32) (err : node.NodeError) :
    node.ty_split tys ty_len idx tag err ⦃ fun _ => True ⦄ := wp_true_of_exists (ty_split_total tys ty_len idx tag err)
@[local step] private theorem ty_expect_prod_wp (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx left right : Std.U32) :
    node.ty_expect_prod tys ty_len idx left right ⦃ fun _ => True ⦄ := wp_true_of_exists (ty_expect_prod_total tys ty_len idx left right)
@[local step] private theorem ty_case_split_wp (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx : Std.U32) :
    node.ty_case_split tys ty_len idx ⦃ fun _ => True ⦄ := wp_true_of_exists (ty_case_split_total tys ty_len idx)
@[local step] private theorem ty_is_unit_wp (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx : Std.U32) :
    node.ty_is_unit tys ty_len idx ⦃ fun _ => True ⦄ := wp_true_of_exists (ty_is_unit_total tys ty_len idx)
@[local step] private theorem ty_is_word_wp (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx n : Std.U32) :
    node.ty_is_word tys ty_len idx n ⦃ fun _ => True ⦄ := wp_true_of_exists (ty_is_word_total tys ty_len idx n)
@[local step] private theorem child_wp (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize) (idx : Std.U32) :
    node.child nodes roots node_len idx ⦃ fun _ => True ⦄ := wp_true_of_exists (child_total nodes roots node_len idx)
@[local step] private theorem mk_node_wp (op left right src_ty tgt_ty aux0 : Std.U32) :
    node.mk_node op left right src_ty tgt_ty aux0 ⦃ fun _ => True ⦄ := wp_true_of_exists ⟨_, mk_node_eq ..⟩
@[local step] private theorem mk_roots_wp (cmr imr amr a b : Array Std.U8 32#usize) :
    node.mk_roots cmr imr amr a b ⦃ fun _ => True ⦄ := wp_true_of_exists (let ⟨r, hr, _⟩ := mk_roots_spec cmr imr amr a b; ⟨r, hr⟩)

@[local step] private theorem store_node_wp (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (node_len : Std.Usize) (nd : node.Node) (r : node.NodeRoots) :
    node.store_node nodes roots node_len nd r
      ⦃ fun p => ∀ e, p.1 = core.result.Result.Err e → p.2.1 = nodes ∧ p.2.2.1 = roots ∧ p.2.2.2 = node_len ⦄ := by
  obtain ⟨res, n', r', l', h, hs⟩ := store_node_spec nodes roots node_len nd r
  refine WP.exists_imp_spec ⟨(res, n', r', l'), h, fun e he => ?_⟩
  by_cases hcap : HasCapacity nodes roots node_len
  · rw [if_pos hcap] at hs; obtain ⟨_, hok, _⟩ := hs; rw [hok] at he; cases he
  · rw [if_neg hcap] at hs; exact hs.2

-- (1) iden

theorem node_push_iden_total (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize) (a : Std.U32) :
    ∃ res nodes' roots' node_len', node.node_push_iden tys tmrs ty_len nodes roots node_len a = ok (res, nodes', roots', node_len') ∧
      (∀ e, res = core.result.Result.Err e → nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len) :=
  total_push_of_wp (by unfold node.node_push_iden; step*; try (rcases t with ⟨_, _⟩; step*))

theorem node_push_iden_refines (ty_len node_len : Std.Usize)
    {tyDenote : Fin ty_len.val → Simplicity.Ty} {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote) (a : Std.U32) :
    ∃ res nodes' roots' node_len',
      node.node_push_iden tys tmrs ty_len nodes roots node_len a = ok (res, nodes', roots', node_len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (ha : a.val < ty_len.val), PushOk jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote
          idx nodes' roots' node_len' { op := node.OP_IDEN, left := 0#u32, right := 0#u32, src_ty := a, tgt_ty := a, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
          ⟨a.val, ha⟩ ⟨a.val, ha⟩ .iden
      | core.result.Result.Err _ =>
        ¬ (a.val < ty_len.val ∧ HasCapacity nodes roots node_len) ∧
        PushErr jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len srcIdx tgtIdx denote nodes' roots' node_len' := by
  unfold node.node_push_iden
  by_cases ha : a.val < ty_len.val
  · rw [ty_tmrs_ok hwf.wf_ty ha ha, bind_tc_ok]
    set aIdx : Fin ty_len.val := ⟨a.val, ha⟩; set ta := tmrs.val[a.val]'(Nat.lt_of_lt_of_le ha hwf.wf_ty.len_le_tmrs)
    obtain ⟨imr, himr, himr_b⟩ := cmr_iden_refines; obtain ⟨amr, hamr, hamr_b⟩ := amr_iden_refines ta
    obtain ⟨r1, hr1, hrc, hri, hrihr, hra⟩ := mk_roots_for_term (jr := jr) (Simplicity.Term.iden : Simplicity.Term J (tyDenote aIdx) (tyDenote aIdx))
      imr imr amr ta ta himr_b himr_b (by rw [hamr_b, wfTy_tmr_hash hwf.wf_ty aIdx]; rfl)
      (wfTy_tmr_bytes hwf.wf_ty aIdx) (wfTy_tmr_bytes hwf.wf_ty aIdx)
    obtain ⟨res, n', r', l', hst, hsp⟩ := store_node_push_refines hwf
      { op := node.OP_IDEN, left := 0#u32, right := 0#u32, src_ty := a, tgt_ty := a, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
      r1 aIdx aIdx .iden rfl rfl rfl rfl (NodeOpWf.iden rfl rfl rfl rfl rfl) hrc hri hrihr hra
    refine ⟨res, n', r', l', by simp [himr, hamr, hr1, mk_node_eq]; exact hst, ?_⟩
    cases res with | Ok _ => exact ⟨ha, hsp.2⟩ | Err _ => exact ⟨fun ⟨_, hc⟩ => hsp.2.1 hc, hsp.2.2⟩
  · rw [ty_tmrs_err hwf.wf_ty (by omega), bind_tc_ok]
    exact ⟨_, _, _, _, rfl, fun ⟨h, _⟩ => ha h, PushErr.of_hwf hwf⟩

-- (2) unit

theorem node_push_unit_total (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize) (a unit_ty : Std.U32) :
    ∃ res nodes' roots' node_len', node.node_push_unit tys tmrs ty_len nodes roots node_len a unit_ty = ok (res, nodes', roots', node_len') ∧
      (∀ e, res = core.result.Result.Err e → nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len) :=
  total_push_of_wp (by unfold node.node_push_unit; step*; try (rcases t with ⟨_, _⟩; step*))

theorem node_push_unit_refines (ty_len node_len : Std.Usize)
    {tyDenote : Fin ty_len.val → Simplicity.Ty} {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote) (a unit_ty : Std.U32) :
    ∃ res nodes' roots' node_len',
      node.node_push_unit tys tmrs ty_len nodes roots node_len a unit_ty = ok (res, nodes', roots', node_len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (ha : a.val < ty_len.val) (hu : unit_ty.val < ty_len.val) (hU : .unit = tyDenote ⟨unit_ty.val, hu⟩),
          PushOk jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote idx nodes' roots' node_len'
            { op := node.OP_UNIT, left := 0#u32, right := 0#u32, src_ty := a, tgt_ty := unit_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
            ⟨a.val, ha⟩ ⟨unit_ty.val, hu⟩ (castTerm rfl hU .unit)
      | core.result.Result.Err _ =>
        ¬ (∃ (_ : a.val < ty_len.val) (hu : unit_ty.val < ty_len.val), tyDenote ⟨unit_ty.val, hu⟩ = .unit ∧ HasCapacity nodes roots node_len) ∧
        PushErr jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len srcIdx tgtIdx denote nodes' roots' node_len' := by
  unfold node.node_push_unit
  by_cases hab : a.val < ty_len.val ∧ unit_ty.val < ty_len.val
  · obtain ⟨ha, hu⟩ := hab; rw [ty_tmrs_ok hwf.wf_ty ha hu, bind_tc_ok]
    set aIdx : Fin ty_len.val := ⟨a.val, ha⟩; set uIdx : Fin ty_len.val := ⟨unit_ty.val, hu⟩
    set ta := tmrs.val[a.val]'(Nat.lt_of_lt_of_le ha hwf.wf_ty.len_le_tmrs)
    set tu := tmrs.val[unit_ty.val]'(Nat.lt_of_lt_of_le hu hwf.wf_ty.len_le_tmrs)
    obtain ⟨b, hb, hb_iff⟩ := ty_is_unit_wf hwf.wf_ty unit_ty
    cases b with
    | false => exact ⟨core.result.Result.Err node.NodeError.InvalidType, nodes, roots, node_len, by simp [hb], fun ⟨_, hu', hU, _⟩ => absurd (hb_iff.mpr ⟨hu', hU⟩) Bool.false_ne_true, PushErr.of_hwf hwf⟩
    | true =>
      obtain ⟨_, hU⟩ := hb_iff.mp rfl
      obtain ⟨imr, himr, himr_b⟩ := cmr_unit_refines; obtain ⟨amr, hamr, hamr_b⟩ := amr_unit_refines ta
      let tm : Simplicity.Term J (tyDenote aIdx) (tyDenote uIdx) := castTerm rfl hU.symm .unit
      obtain ⟨r1, hr1, hrc, hri, hrihr, hra⟩ := mk_roots_for_term (jr := jr) tm imr imr amr ta tu
        (by simp only [tm, cmr_castTerm]; exact himr_b) (by simp only [tm, imr_castTerm]; exact himr_b)
        (by simp only [tm, amr_castTerm, Simplicity.Merkle.amr]; rw [hamr_b, wfTy_tmr_hash hwf.wf_ty aIdx])
        (wfTy_tmr_bytes hwf.wf_ty aIdx) (wfTy_tmr_bytes hwf.wf_ty uIdx)
      obtain ⟨res, n', r', l', hst, hsp⟩ := store_node_push_refines hwf
        { op := node.OP_UNIT, left := 0#u32, right := 0#u32, src_ty := a, tgt_ty := unit_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
        r1 aIdx uIdx tm rfl rfl rfl rfl (NodeOpWf.unit hU.symm rfl rfl rfl rfl) hrc hri hrihr hra
      refine ⟨res, n', r', l', by simp [hb, himr, hamr, hr1, mk_node_eq]; exact hst, ?_⟩
      cases res with | Ok _ => exact ⟨ha, hu, hU.symm, hsp.2⟩ | Err _ => exact ⟨fun ⟨_, _, _, hc⟩ => hsp.2.1 hc, hsp.2.2⟩
  · rw [ty_tmrs_err hwf.wf_ty hab, bind_tc_ok]
    exact ⟨_, _, _, _, rfl, fun ⟨ha, hu, _⟩ => hab ⟨ha, hu⟩, PushErr.of_hwf hwf⟩

-- (3–4) injl & injr

theorem node_push_injl_total (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize) (t sum_ty : Std.U32) :
    ∃ res nodes' roots' node_len', node.node_push_injl tys tmrs ty_len nodes roots node_len t sum_ty = ok (res, nodes', roots', node_len') ∧
      (∀ e, res = core.result.Result.Err e → nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len) :=
  total_push_of_wp (by unfold node.node_push_injl; step*; try (rcases c with ⟨_, _⟩; step*); try (rcases bc with ⟨_, _⟩; step*); try (rcases t1 with ⟨_, _⟩; step*); try (rcases t2 with ⟨_, _⟩; step*))

theorem node_push_injr_total (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize) (t sum_ty : Std.U32) :
    ∃ res nodes' roots' node_len', node.node_push_injr tys tmrs ty_len nodes roots node_len t sum_ty = ok (res, nodes', roots', node_len') ∧
      (∀ e, res = core.result.Result.Err e → nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len) :=
  total_push_of_wp (by unfold node.node_push_injr; step*; try (rcases c with ⟨_, _⟩; step*); try (rcases bc with ⟨_, _⟩; step*); try (rcases t1 with ⟨_, _⟩; step*); try (rcases t2 with ⟨_, _⟩; step*))

private theorem node_push_inj_refines (isLeft : Bool) (ty_len node_len : Std.Usize)
    {tyDenote : Fin ty_len.val → Simplicity.Ty} {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote) (t sum_ty : Std.U32) :
    ∃ res nodes' roots' node_len',
      (if isLeft then node.node_push_injl else node.node_push_injr) tys tmrs ty_len nodes roots node_len t sum_ty =
        ok (res, nodes', roots', node_len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (ht : t.val < node_len.val) (hsum : sum_ty.val < ty_len.val) (X : Simplicity.Ty)
          (hSum : (if isLeft then .sum (tyDenote (tgtIdx ⟨t.val, ht⟩)) X else .sum X (tyDenote (tgtIdx ⟨t.val, ht⟩))) = tyDenote ⟨sum_ty.val, hsum⟩),
          PushOk jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote idx nodes' roots' node_len'
            { op := if isLeft then node.OP_INJL else node.OP_INJR, left := t, right := 0#u32,
              src_ty := (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)).src_ty,
              tgt_ty := sum_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
            (srcIdx ⟨t.val, ht⟩) ⟨sum_ty.val, hsum⟩
            (castTerm rfl hSum (if hL : isLeft then castTerm rfl (by simp [hL]) (.injl (C := X) (denote ⟨t.val, ht⟩))
                                else castTerm rfl (by simp [hL]) (.injr (B := X) (denote ⟨t.val, ht⟩))))
      | core.result.Result.Err _ =>
        ¬ (∃ (ht : t.val < node_len.val) (b c : Std.U32),
              IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys sum_ty types.TY_SUM b c ∧
              (if isLeft then b.val else c.val) = (tgtIdx ⟨t.val, ht⟩).val ∧ HasCapacity nodes roots node_len) ∧
        PushErr jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len srcIdx tgtIdx denote nodes' roots' node_len' := by
  have hdef : (if isLeft then node.node_push_injl else node.node_push_injr) tys tmrs ty_len nodes roots node_len t sum_ty =
      (do let r ← node.child nodes roots node_len t
          match r with
          | core.result.Result.Ok c =>
            let (nt, rt) := c
            let r1 ← node.ty_split tys ty_len sum_ty types.TY_SUM node.NodeError.InvalidType
            match r1 with
            | core.result.Result.Ok bc =>
              let (b, c1) := bc
              if (if isLeft then b else c1) != nt.tgt_ty then
                ok (core.result.Result.Err node.NodeError.TypeMismatch, nodes, roots, node_len)
              else
                let r2 ← node.ty_tmrs tys tmrs ty_len nt.src_ty sum_ty
                match r2 with
                | core.result.Result.Ok t1 =>
                  let (ta, ts) := t1
                  let r3 ← node.ty_tmrs tys tmrs ty_len b c1
                  match r3 with
                  | core.result.Result.Ok t2 =>
                    let (tb, tc) := t2
                    let imr ← (if isLeft then merkle.cmr_injl else merkle.cmr_injr) rt.imr
                    let amr ← (if isLeft then merkle.amr_injl else merkle.amr_injr) ta tb tc rt.amr
                    let cmr ← (if isLeft then merkle.cmr_injl else merkle.cmr_injr) rt.cmr
                    let r4 ← node.mk_roots cmr imr amr ta ts
                    let nd ← node.mk_node (if isLeft then node.OP_INJL else node.OP_INJR) t 0#u32 nt.src_ty sum_ty 0#u32
                    node.store_node nodes roots node_len nd r4
                  | core.result.Result.Err e => ok (core.result.Result.Err e, nodes, roots, node_len)
                | core.result.Result.Err e => ok (core.result.Result.Err e, nodes, roots, node_len)
            | core.result.Result.Err e => ok (core.result.Result.Err e, nodes, roots, node_len)
          | core.result.Result.Err e => ok (core.result.Result.Err e, nodes, roots, node_len)) := by cases isLeft <;> rfl
  rw [hdef]
  by_cases ht : t.val < node_len.val
  · rw [child_wf hwf t, dif_pos ht, bind_tc_ok]
    set tFin : Fin node_len.val := ⟨t.val, ht⟩
    set nt := nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)
    set rt := roots.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_roots)
    obtain ⟨r1, hr1, hr1_s⟩ := ty_split_wf hwf.wf_ty sum_ty types.TY_SUM node.NodeError.InvalidType
    cases r1 with
    | Err e => exact ⟨core.result.Result.Err e, nodes, roots, node_len, by simp [hr1], fun ⟨_, b, c, htag, _⟩ => hr1_s b c htag, PushErr.of_hwf hwf⟩
    | Ok bc =>
      rcases bc with ⟨b, c⟩
      by_cases hmeq : (if isLeft then b.val else c.val) = nt.tgt_ty.val
      · obtain ⟨hsum, hb, hc, hSum0⟩ := hr1_s.sum_denote hwf.wf_ty
        have hsrc_lt := hwf.src_ty_lt tFin; have hrt := hwf.child_roots_hash tFin
        set ta := tmrs.val[nt.src_ty.val]'(Nat.lt_of_lt_of_le hsrc_lt hwf.wf_ty.len_le_tmrs)
        set ts := tmrs.val[sum_ty.val]'(Nat.lt_of_lt_of_le hsum hwf.wf_ty.len_le_tmrs)
        set tb := tmrs.val[b.val]'(Nat.lt_of_lt_of_le hb hwf.wf_ty.len_le_tmrs)
        set tc := tmrs.val[c.val]'(Nat.lt_of_lt_of_le hc hwf.wf_ty.len_le_tmrs)
        have htm1 : node.ty_tmrs tys tmrs ty_len nt.src_ty sum_ty = ok (core.result.Result.Ok (ta, ts)) := ty_tmrs_ok hwf.wf_ty hsrc_lt hsum
        have htm2 : node.ty_tmrs tys tmrs ty_len b c = ok (core.result.Result.Ok (tb, tc)) := ty_tmrs_ok hwf.wf_ty hb hc
        cases isLeft
        · simp only [Bool.false_eq_true, ↓reduceIte] at hmeq
          have hc_fin : (⟨c.val, hc⟩ : Fin ty_len.val) = tgtIdx tFin := Fin.ext (hmeq.trans (hwf.entry_wf tFin).2.1)
          have hSum : .sum (tyDenote ⟨b.val, hb⟩) (tyDenote (tgtIdx tFin)) = tyDenote ⟨sum_ty.val, hsum⟩ := by rw [← hc_fin, hSum0]
          obtain ⟨imr, himr, himr_b⟩ := cmr_injr_refines rt.imr; obtain ⟨amr, hamr, hamr_b⟩ := amr_injr_refines ta tb tc rt.amr
          obtain ⟨cmr, hcmr, hcmr_b⟩ := cmr_injr_refines rt.cmr
          let tm : Simplicity.Term J (tyDenote (srcIdx tFin)) (tyDenote ⟨sum_ty.val, hsum⟩) := castTerm rfl hSum (.injr (B := tyDenote ⟨b.val, hb⟩) (denote tFin))
          obtain ⟨r4, hr4, hrc, hri, hrihr, hra⟩ := mk_roots_for_term (jr := jr) tm cmr imr amr ta ts
            (by simp only [tm, cmr_castTerm, Simplicity.Merkle.cmr]; rw [hcmr_b, hrt.1])
            (by simp only [tm, imr_castTerm, Simplicity.Merkle.imr]; rw [himr_b, hrt.2.1])
            (by simp only [tm, amr_castTerm, Simplicity.Merkle.amr]; rw [hamr_b, node_src_tmr_hash hwf tFin, wfTy_tmr_hash hwf.wf_ty ⟨b.val, hb⟩, wfTy_tmr_hash hwf.wf_ty ⟨c.val, hc⟩, hc_fin, hrt.2.2.2])
            (node_src_tmr_bytes hwf tFin) (wfTy_tmr_bytes hwf.wf_ty ⟨sum_ty.val, hsum⟩)
          set nd : node.Node := { op := node.OP_INJR, left := t, right := 0#u32, src_ty := nt.src_ty, tgt_ty := sum_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
          obtain ⟨res, n', r', l', hst, hsp⟩ := store_node_push_refines hwf nd r4 (srcIdx tFin) ⟨sum_ty.val, hsum⟩ tm
            (hwf.entry_wf tFin).1 rfl rfl rfl (NodeOpWf.injr ht (tyDenote ⟨b.val, hb⟩) rfl hSum rfl rfl rfl) hrc hri hrihr hra
          refine ⟨res, n', r', l', by simp [hr1, hmeq, htm1, htm2, himr, hamr, hcmr, hr4, mk_node_eq]; exact hst, ?_⟩
          cases res with | Ok _ => exact ⟨ht, hsum, tyDenote ⟨b.val, hb⟩, hSum, hsp.2⟩ | Err _ => exact ⟨fun ⟨_, _, _, _, _, hcap⟩ => hsp.2.1 hcap, hsp.2.2⟩
        · simp only [↓reduceIte] at hmeq
          have hb_fin : (⟨b.val, hb⟩ : Fin ty_len.val) = tgtIdx tFin := Fin.ext (hmeq.trans (hwf.entry_wf tFin).2.1)
          have hSum : .sum (tyDenote (tgtIdx tFin)) (tyDenote ⟨c.val, hc⟩) = tyDenote ⟨sum_ty.val, hsum⟩ := by rw [← hb_fin, hSum0]
          obtain ⟨imr, himr, himr_b⟩ := cmr_injl_refines rt.imr; obtain ⟨amr, hamr, hamr_b⟩ := amr_injl_refines ta tb tc rt.amr
          obtain ⟨cmr, hcmr, hcmr_b⟩ := cmr_injl_refines rt.cmr
          let tm : Simplicity.Term J (tyDenote (srcIdx tFin)) (tyDenote ⟨sum_ty.val, hsum⟩) := castTerm rfl hSum (.injl (C := tyDenote ⟨c.val, hc⟩) (denote tFin))
          obtain ⟨r4, hr4, hrc, hri, hrihr, hra⟩ := mk_roots_for_term (jr := jr) tm cmr imr amr ta ts
            (by simp only [tm, cmr_castTerm, Simplicity.Merkle.cmr]; rw [hcmr_b, hrt.1])
            (by simp only [tm, imr_castTerm, Simplicity.Merkle.imr]; rw [himr_b, hrt.2.1])
            (by simp only [tm, amr_castTerm, Simplicity.Merkle.amr]; rw [hamr_b, node_src_tmr_hash hwf tFin, wfTy_tmr_hash hwf.wf_ty ⟨b.val, hb⟩, hb_fin, wfTy_tmr_hash hwf.wf_ty ⟨c.val, hc⟩, hrt.2.2.2])
            (node_src_tmr_bytes hwf tFin) (wfTy_tmr_bytes hwf.wf_ty ⟨sum_ty.val, hsum⟩)
          set nd : node.Node := { op := node.OP_INJL, left := t, right := 0#u32, src_ty := nt.src_ty, tgt_ty := sum_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
          obtain ⟨res, n', r', l', hst, hsp⟩ := store_node_push_refines hwf nd r4 (srcIdx tFin) ⟨sum_ty.val, hsum⟩ tm
            (hwf.entry_wf tFin).1 rfl rfl rfl (NodeOpWf.injl ht (tyDenote ⟨c.val, hc⟩) rfl hSum rfl rfl rfl) hrc hri hrihr hra
          refine ⟨res, n', r', l', by simp [hr1, hmeq, htm1, htm2, himr, hamr, hcmr, hr4, mk_node_eq]; exact hst, ?_⟩
          cases res with | Ok _ => exact ⟨ht, hsum, tyDenote ⟨c.val, hc⟩, hSum, hsp.2⟩ | Err _ => exact ⟨fun ⟨_, _, _, _, _, hcap⟩ => hsp.2.1 hcap, hsp.2.2⟩
      · refine ⟨core.result.Result.Err node.NodeError.TypeMismatch, nodes, roots, node_len,
          by simp [hr1, apply_ite UScalar.val, hmeq], ?_, PushErr.of_hwf hwf⟩
        rintro ⟨_, b', c', htag', heq', _⟩; obtain ⟨rfl, rfl⟩ := hr1_s.unique htag'
        exact hmeq (heq'.trans (hwf.entry_wf tFin).2.1.symm)
  · rw [child_wf hwf t, dif_neg ht, bind_tc_ok]; exact ⟨_, _, _, _, rfl, fun ⟨h, _⟩ => ht h, PushErr.of_hwf hwf⟩

theorem node_push_injl_refines (ty_len node_len : Std.Usize)
    {tyDenote : Fin ty_len.val → Simplicity.Ty} {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote) (t sum_ty : Std.U32) :
    ∃ res nodes' roots' node_len',
      node.node_push_injl tys tmrs ty_len nodes roots node_len t sum_ty = ok (res, nodes', roots', node_len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (ht : t.val < node_len.val) (hsum : sum_ty.val < ty_len.val) (C : Simplicity.Ty)
          (hSum : .sum (tyDenote (tgtIdx ⟨t.val, ht⟩)) C = tyDenote ⟨sum_ty.val, hsum⟩),
          PushOk jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote idx nodes' roots' node_len'
            { op := node.OP_INJL, left := t, right := 0#u32,
              src_ty := (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)).src_ty,
              tgt_ty := sum_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
            (srcIdx ⟨t.val, ht⟩) ⟨sum_ty.val, hsum⟩ (castTerm rfl hSum (.injl (C := C) (denote ⟨t.val, ht⟩)))
      | core.result.Result.Err _ =>
        ¬ (∃ (ht : t.val < node_len.val) (b c : Std.U32),
              IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys sum_ty types.TY_SUM b c ∧
              b.val = (tgtIdx ⟨t.val, ht⟩).val ∧ HasCapacity nodes roots node_len) ∧
        PushErr jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len srcIdx tgtIdx denote nodes' roots' node_len' :=
  node_push_inj_refines true ty_len node_len hwf t sum_ty

theorem node_push_injr_refines (ty_len node_len : Std.Usize)
    {tyDenote : Fin ty_len.val → Simplicity.Ty} {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote) (t sum_ty : Std.U32) :
    ∃ res nodes' roots' node_len',
      node.node_push_injr tys tmrs ty_len nodes roots node_len t sum_ty = ok (res, nodes', roots', node_len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (ht : t.val < node_len.val) (hsum : sum_ty.val < ty_len.val) (B : Simplicity.Ty)
          (hSum : .sum B (tyDenote (tgtIdx ⟨t.val, ht⟩)) = tyDenote ⟨sum_ty.val, hsum⟩),
          PushOk jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote idx nodes' roots' node_len'
            { op := node.OP_INJR, left := t, right := 0#u32,
              src_ty := (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)).src_ty,
              tgt_ty := sum_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
            (srcIdx ⟨t.val, ht⟩) ⟨sum_ty.val, hsum⟩ (castTerm rfl hSum (.injr (B := B) (denote ⟨t.val, ht⟩)))
      | core.result.Result.Err _ =>
        ¬ (∃ (ht : t.val < node_len.val) (b c : Std.U32),
              IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys sum_ty types.TY_SUM b c ∧
              c.val = (tgtIdx ⟨t.val, ht⟩).val ∧ HasCapacity nodes roots node_len) ∧
        PushErr jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len srcIdx tgtIdx denote nodes' roots' node_len' :=
  node_push_inj_refines false ty_len node_len hwf t sum_ty

-- (5–6) take & drop

theorem node_push_take_total (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize) (t prod_ty : Std.U32) :
    ∃ res nodes' roots' node_len', node.node_push_take tys tmrs ty_len nodes roots node_len t prod_ty = ok (res, nodes', roots', node_len') ∧
      (∀ e, res = core.result.Result.Err e → nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len) :=
  total_push_of_wp (by unfold node.node_push_take; step*; try (rcases c with ⟨_, _⟩; step*); try (rcases ab with ⟨_, _⟩; step*); try (rcases t1 with ⟨_, _⟩; step*); try (rcases t2 with ⟨_, _⟩; step*))

theorem node_push_drop_total (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize) (t prod_ty : Std.U32) :
    ∃ res nodes' roots' node_len', node.node_push_drop tys tmrs ty_len nodes roots node_len t prod_ty = ok (res, nodes', roots', node_len') ∧
      (∀ e, res = core.result.Result.Err e → nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len) :=
  total_push_of_wp (by unfold node.node_push_drop; step*; try (rcases c with ⟨_, _⟩; step*); try (rcases ab with ⟨_, _⟩; step*); try (rcases t1 with ⟨_, _⟩; step*); try (rcases t2 with ⟨_, _⟩; step*))

private theorem node_push_proj_refines (isTake : Bool) (ty_len node_len : Std.Usize)
    {tyDenote : Fin ty_len.val → Simplicity.Ty} {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote) (t prod_ty : Std.U32) :
    ∃ res nodes' roots' node_len',
      (if isTake then node.node_push_take else node.node_push_drop) tys tmrs ty_len nodes roots node_len t prod_ty =
        ok (res, nodes', roots', node_len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (ht : t.val < node_len.val) (hprod : prod_ty.val < ty_len.val) (X : Simplicity.Ty)
          (hProd : (if isTake then .prod (tyDenote (srcIdx ⟨t.val, ht⟩)) X else .prod X (tyDenote (srcIdx ⟨t.val, ht⟩))) = tyDenote ⟨prod_ty.val, hprod⟩),
          PushOk jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote idx nodes' roots' node_len'
            { op := if isTake then node.OP_TAKE else node.OP_DROP, left := t, right := 0#u32,
              src_ty := prod_ty, tgt_ty := (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)).tgt_ty,
              aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
            ⟨prod_ty.val, hprod⟩ (tgtIdx ⟨t.val, ht⟩)
            (castTerm hProd rfl (if hT : isTake then castTerm (by simp [hT]) rfl (.take (B := X) (denote ⟨t.val, ht⟩))
                                 else castTerm (by simp [hT]) rfl (.drop (A := X) (denote ⟨t.val, ht⟩))))
      | core.result.Result.Err _ =>
        ¬ (∃ (ht : t.val < node_len.val) (a b : Std.U32),
              IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys prod_ty types.TY_PROD a b ∧
              (if isTake then a.val else b.val) = (srcIdx ⟨t.val, ht⟩).val ∧ HasCapacity nodes roots node_len) ∧
        PushErr jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len srcIdx tgtIdx denote nodes' roots' node_len' := by
  have hdef : (if isTake then node.node_push_take else node.node_push_drop) tys tmrs ty_len nodes roots node_len t prod_ty =
      (do let r ← node.child nodes roots node_len t
          match r with
          | core.result.Result.Ok c =>
            let (nt, rt) := c
            let r1 ← node.ty_split tys ty_len prod_ty types.TY_PROD node.NodeError.InvalidType
            match r1 with
            | core.result.Result.Ok ab =>
              let (a, b) := ab
              if (if isTake then a else b) != nt.src_ty then
                ok (core.result.Result.Err node.NodeError.TypeMismatch, nodes, roots, node_len)
              else
                let r2 ← node.ty_tmrs tys tmrs ty_len prod_ty nt.tgt_ty
                match r2 with
                | core.result.Result.Ok t1 =>
                  let (tp, tc) := t1
                  let r3 ← node.ty_tmrs tys tmrs ty_len a b
                  match r3 with
                  | core.result.Result.Ok t2 =>
                    let (ta, tb) := t2
                    let imr ← (if isTake then merkle.cmr_take else merkle.cmr_drop) rt.imr
                    let amr ← (if isTake then merkle.amr_take else merkle.amr_drop) ta tb tc rt.amr
                    let cmr ← (if isTake then merkle.cmr_take else merkle.cmr_drop) rt.cmr
                    let r4 ← node.mk_roots cmr imr amr tp tc
                    let nd ← node.mk_node (if isTake then node.OP_TAKE else node.OP_DROP) t 0#u32 prod_ty nt.tgt_ty 0#u32
                    node.store_node nodes roots node_len nd r4
                  | core.result.Result.Err e => ok (core.result.Result.Err e, nodes, roots, node_len)
                | core.result.Result.Err e => ok (core.result.Result.Err e, nodes, roots, node_len)
            | core.result.Result.Err e => ok (core.result.Result.Err e, nodes, roots, node_len)
          | core.result.Result.Err e => ok (core.result.Result.Err e, nodes, roots, node_len)) := by cases isTake <;> rfl
  rw [hdef]
  by_cases ht : t.val < node_len.val
  · rw [child_wf hwf t, dif_pos ht, bind_tc_ok]
    set tFin : Fin node_len.val := ⟨t.val, ht⟩
    set nt := nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)
    set rt := roots.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_roots)
    obtain ⟨r1, hr1, hr1_s⟩ := ty_split_wf hwf.wf_ty prod_ty types.TY_PROD node.NodeError.InvalidType
    cases r1 with
    | Err e => exact ⟨core.result.Result.Err e, nodes, roots, node_len, by simp [hr1], fun ⟨_, a, b, htag, _⟩ => hr1_s a b htag, PushErr.of_hwf hwf⟩
    | Ok ab =>
      rcases ab with ⟨a, b⟩
      by_cases hmeq : (if isTake then a.val else b.val) = nt.src_ty.val
      · obtain ⟨hprod, ha, hb, hProd0⟩ := hr1_s.prod_denote hwf.wf_ty
        have htgt_lt := hwf.tgt_ty_lt tFin; have hrt := hwf.child_roots_hash tFin
        set tp := tmrs.val[prod_ty.val]'(Nat.lt_of_lt_of_le hprod hwf.wf_ty.len_le_tmrs)
        set tc := tmrs.val[nt.tgt_ty.val]'(Nat.lt_of_lt_of_le htgt_lt hwf.wf_ty.len_le_tmrs)
        set ta := tmrs.val[a.val]'(Nat.lt_of_lt_of_le ha hwf.wf_ty.len_le_tmrs)
        set tb := tmrs.val[b.val]'(Nat.lt_of_lt_of_le hb hwf.wf_ty.len_le_tmrs)
        have htm1 : node.ty_tmrs tys tmrs ty_len prod_ty nt.tgt_ty = ok (core.result.Result.Ok (tp, tc)) := ty_tmrs_ok hwf.wf_ty hprod htgt_lt
        have htm2 : node.ty_tmrs tys tmrs ty_len a b = ok (core.result.Result.Ok (ta, tb)) := ty_tmrs_ok hwf.wf_ty ha hb
        cases isTake
        · simp only [Bool.false_eq_true, ↓reduceIte] at hmeq
          have hb_fin : (⟨b.val, hb⟩ : Fin ty_len.val) = srcIdx tFin := Fin.ext (hmeq.trans (hwf.entry_wf tFin).1)
          have hProd : .prod (tyDenote ⟨a.val, ha⟩) (tyDenote (srcIdx tFin)) = tyDenote ⟨prod_ty.val, hprod⟩ := by rw [← hb_fin, hProd0]
          obtain ⟨imr, himr, himr_b⟩ := cmr_drop_refines rt.imr; obtain ⟨amr, hamr, hamr_b⟩ := amr_drop_refines ta tb tc rt.amr
          obtain ⟨cmr, hcmr, hcmr_b⟩ := cmr_drop_refines rt.cmr
          let tm : Simplicity.Term J (tyDenote ⟨prod_ty.val, hprod⟩) (tyDenote (tgtIdx tFin)) := castTerm hProd rfl (.drop (A := tyDenote ⟨a.val, ha⟩) (denote tFin))
          obtain ⟨r4, hr4, hrc, hri, hrihr, hra⟩ := mk_roots_for_term (jr := jr) tm cmr imr amr tp tc
            (by simp only [tm, cmr_castTerm, Simplicity.Merkle.cmr]; rw [hcmr_b, hrt.1])
            (by simp only [tm, imr_castTerm, Simplicity.Merkle.imr]; rw [himr_b, hrt.2.1])
            (by simp only [tm, amr_castTerm, Simplicity.Merkle.amr]; rw [hamr_b, wfTy_tmr_hash hwf.wf_ty ⟨a.val, ha⟩, wfTy_tmr_hash hwf.wf_ty ⟨b.val, hb⟩, hb_fin, node_tgt_tmr_hash hwf tFin, hrt.2.2.2])
            (wfTy_tmr_bytes hwf.wf_ty ⟨prod_ty.val, hprod⟩) (node_tgt_tmr_bytes hwf tFin)
          set nd : node.Node := { op := node.OP_DROP, left := t, right := 0#u32, src_ty := prod_ty, tgt_ty := nt.tgt_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
          obtain ⟨res, n', r', l', hst, hsp⟩ := store_node_push_refines hwf nd r4 ⟨prod_ty.val, hprod⟩ (tgtIdx tFin) tm
            rfl (hwf.entry_wf tFin).2.1 rfl rfl (NodeOpWf.drop ht (tyDenote ⟨a.val, ha⟩) hProd rfl rfl rfl rfl) hrc hri hrihr hra
          refine ⟨res, n', r', l', by simp [hr1, hmeq, htm1, htm2, himr, hamr, hcmr, hr4, mk_node_eq]; exact hst, ?_⟩
          cases res with | Ok _ => exact ⟨ht, hprod, tyDenote ⟨a.val, ha⟩, hProd, hsp.2⟩ | Err _ => exact ⟨fun ⟨_, _, _, _, _, hcap⟩ => hsp.2.1 hcap, hsp.2.2⟩
        · simp only [↓reduceIte] at hmeq
          have ha_fin : (⟨a.val, ha⟩ : Fin ty_len.val) = srcIdx tFin := Fin.ext (hmeq.trans (hwf.entry_wf tFin).1)
          have hProd : .prod (tyDenote (srcIdx tFin)) (tyDenote ⟨b.val, hb⟩) = tyDenote ⟨prod_ty.val, hprod⟩ := by rw [← ha_fin, hProd0]
          obtain ⟨imr, himr, himr_b⟩ := cmr_take_refines rt.imr; obtain ⟨amr, hamr, hamr_b⟩ := amr_take_refines ta tb tc rt.amr
          obtain ⟨cmr, hcmr, hcmr_b⟩ := cmr_take_refines rt.cmr
          let tm : Simplicity.Term J (tyDenote ⟨prod_ty.val, hprod⟩) (tyDenote (tgtIdx tFin)) := castTerm hProd rfl (.take (B := tyDenote ⟨b.val, hb⟩) (denote tFin))
          obtain ⟨r4, hr4, hrc, hri, hrihr, hra⟩ := mk_roots_for_term (jr := jr) tm cmr imr amr tp tc
            (by simp only [tm, cmr_castTerm, Simplicity.Merkle.cmr]; rw [hcmr_b, hrt.1])
            (by simp only [tm, imr_castTerm, Simplicity.Merkle.imr]; rw [himr_b, hrt.2.1])
            (by simp only [tm, amr_castTerm, Simplicity.Merkle.amr]; rw [hamr_b, wfTy_tmr_hash hwf.wf_ty ⟨a.val, ha⟩, ha_fin, wfTy_tmr_hash hwf.wf_ty ⟨b.val, hb⟩, node_tgt_tmr_hash hwf tFin, hrt.2.2.2])
            (wfTy_tmr_bytes hwf.wf_ty ⟨prod_ty.val, hprod⟩) (node_tgt_tmr_bytes hwf tFin)
          set nd : node.Node := { op := node.OP_TAKE, left := t, right := 0#u32, src_ty := prod_ty, tgt_ty := nt.tgt_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
          obtain ⟨res, n', r', l', hst, hsp⟩ := store_node_push_refines hwf nd r4 ⟨prod_ty.val, hprod⟩ (tgtIdx tFin) tm
            rfl (hwf.entry_wf tFin).2.1 rfl rfl (NodeOpWf.take ht (tyDenote ⟨b.val, hb⟩) hProd rfl rfl rfl rfl) hrc hri hrihr hra
          refine ⟨res, n', r', l', by simp [hr1, hmeq, htm1, htm2, himr, hamr, hcmr, hr4, mk_node_eq]; exact hst, ?_⟩
          cases res with | Ok _ => exact ⟨ht, hprod, tyDenote ⟨b.val, hb⟩, hProd, hsp.2⟩ | Err _ => exact ⟨fun ⟨_, _, _, _, _, hcap⟩ => hsp.2.1 hcap, hsp.2.2⟩
      · refine ⟨core.result.Result.Err node.NodeError.TypeMismatch, nodes, roots, node_len,
          by simp [hr1, apply_ite UScalar.val, hmeq], ?_, PushErr.of_hwf hwf⟩
        rintro ⟨_, a', b', htag', heq', _⟩; obtain ⟨rfl, rfl⟩ := hr1_s.unique htag'
        exact hmeq (heq'.trans (hwf.entry_wf tFin).1.symm)
  · rw [child_wf hwf t, dif_neg ht, bind_tc_ok]; exact ⟨_, _, _, _, rfl, fun ⟨h, _⟩ => ht h, PushErr.of_hwf hwf⟩

theorem node_push_take_refines (ty_len node_len : Std.Usize)
    {tyDenote : Fin ty_len.val → Simplicity.Ty} {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote) (t prod_ty : Std.U32) :
    ∃ res nodes' roots' node_len',
      node.node_push_take tys tmrs ty_len nodes roots node_len t prod_ty = ok (res, nodes', roots', node_len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (ht : t.val < node_len.val) (hprod : prod_ty.val < ty_len.val) (B : Simplicity.Ty)
          (hProd : .prod (tyDenote (srcIdx ⟨t.val, ht⟩)) B = tyDenote ⟨prod_ty.val, hprod⟩),
          PushOk jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote idx nodes' roots' node_len'
            { op := node.OP_TAKE, left := t, right := 0#u32, src_ty := prod_ty,
              tgt_ty := (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)).tgt_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
            ⟨prod_ty.val, hprod⟩ (tgtIdx ⟨t.val, ht⟩) (castTerm hProd rfl (.take (B := B) (denote ⟨t.val, ht⟩)))
      | core.result.Result.Err _ =>
        ¬ (∃ (ht : t.val < node_len.val) (a b : Std.U32),
              IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys prod_ty types.TY_PROD a b ∧
              a.val = (srcIdx ⟨t.val, ht⟩).val ∧ HasCapacity nodes roots node_len) ∧
        PushErr jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len srcIdx tgtIdx denote nodes' roots' node_len' :=
  node_push_proj_refines true ty_len node_len hwf t prod_ty

theorem node_push_drop_refines (ty_len node_len : Std.Usize)
    {tyDenote : Fin ty_len.val → Simplicity.Ty} {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote) (t prod_ty : Std.U32) :
    ∃ res nodes' roots' node_len',
      node.node_push_drop tys tmrs ty_len nodes roots node_len t prod_ty = ok (res, nodes', roots', node_len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (ht : t.val < node_len.val) (hprod : prod_ty.val < ty_len.val) (A : Simplicity.Ty)
          (hProd : .prod A (tyDenote (srcIdx ⟨t.val, ht⟩)) = tyDenote ⟨prod_ty.val, hprod⟩),
          PushOk jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote idx nodes' roots' node_len'
            { op := node.OP_DROP, left := t, right := 0#u32, src_ty := prod_ty,
              tgt_ty := (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)).tgt_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
            ⟨prod_ty.val, hprod⟩ (tgtIdx ⟨t.val, ht⟩) (castTerm hProd rfl (.drop (A := A) (denote ⟨t.val, ht⟩)))
      | core.result.Result.Err _ =>
        ¬ (∃ (ht : t.val < node_len.val) (a b : Std.U32),
              IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys prod_ty types.TY_PROD a b ∧
              b.val = (srcIdx ⟨t.val, ht⟩).val ∧ HasCapacity nodes roots node_len) ∧
        PushErr jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len srcIdx tgtIdx denote nodes' roots' node_len' :=
  node_push_proj_refines false ty_len node_len hwf t prod_ty

-- (7) comp

theorem node_push_comp_total (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize) (s t : Std.U32) :
    ∃ res nodes' roots' node_len', node.node_push_comp tys tmrs ty_len nodes roots node_len s t = ok (res, nodes', roots', node_len') ∧
      (∀ e, res = core.result.Result.Err e → nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len) :=
  total_push_of_wp (by unfold node.node_push_comp; step*; try (rcases c with ⟨_, _⟩; step*); try (rcases c1 with ⟨_, _⟩; step*); try (rcases t1 with ⟨_, _⟩; step*); try (rcases t2 with ⟨_, _⟩; step*))

theorem node_push_comp_refines (ty_len node_len : Std.Usize)
    {tyDenote : Fin ty_len.val → Simplicity.Ty} {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote) (s t : Std.U32) :
    ∃ res nodes' roots' node_len',
      node.node_push_comp tys tmrs ty_len nodes roots node_len s t = ok (res, nodes', roots', node_len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (hs : s.val < node_len.val) (ht : t.val < node_len.val) (hmid : tgtIdx ⟨s.val, hs⟩ = srcIdx ⟨t.val, ht⟩),
          PushOk jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote idx nodes' roots' node_len'
            { op := node.OP_COMP, left := s, right := t,
              src_ty := (nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes)).src_ty,
              tgt_ty := (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)).tgt_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
            (srcIdx ⟨s.val, hs⟩) (tgtIdx ⟨t.val, ht⟩) (.comp (denote ⟨s.val, hs⟩) (castTerm (congrArg tyDenote hmid.symm) rfl (denote ⟨t.val, ht⟩)))
      | core.result.Result.Err _ =>
        ¬ (∃ (hs : s.val < node_len.val) (ht : t.val < node_len.val), tgtIdx ⟨s.val, hs⟩ = srcIdx ⟨t.val, ht⟩ ∧ HasCapacity nodes roots node_len) ∧
        PushErr jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len srcIdx tgtIdx denote nodes' roots' node_len' := by
  unfold node.node_push_comp
  by_cases hs : s.val < node_len.val
  · rw [child_wf hwf s, dif_pos hs, bind_tc_ok]
    set sFin : Fin node_len.val := ⟨s.val, hs⟩; set ns := nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes); set rs := roots.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_roots)
    by_cases ht : t.val < node_len.val
    · have hct : node.child nodes roots node_len t = ok (.Ok (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes), roots.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_roots))) := by rw [child_wf hwf t, dif_pos ht]
      set tFin : Fin node_len.val := ⟨t.val, ht⟩; set nt := nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes); set rt := roots.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_roots)
      by_cases hmeq : ns.tgt_ty.val = nt.src_ty.val
      · have hmid : tgtIdx sFin = srcIdx tFin := Fin.ext (by rw [← (hwf.entry_wf sFin).2.1, hmeq, (hwf.entry_wf tFin).1])
        have hsrc_lt := hwf.src_ty_lt sFin; have htgt_lt := hwf.tgt_ty_lt tFin; have hmid_lt := hwf.tgt_ty_lt sFin
        set ta := tmrs.val[ns.src_ty.val]'(Nat.lt_of_lt_of_le hsrc_lt hwf.wf_ty.len_le_tmrs)
        set tc := tmrs.val[nt.tgt_ty.val]'(Nat.lt_of_lt_of_le htgt_lt hwf.wf_ty.len_le_tmrs)
        set tb := tmrs.val[ns.tgt_ty.val]'(Nat.lt_of_lt_of_le hmid_lt hwf.wf_ty.len_le_tmrs)
        obtain ⟨imr, himr, himr_b⟩ := cmr_comp_refines rs.imr rt.imr; obtain ⟨amr, hamr, hamr_b⟩ := amr_comp_refines ta tb tc rs.amr rt.amr
        obtain ⟨cmr, hcmr, hcmr_b⟩ := cmr_comp_refines rs.cmr rt.cmr
        have hrs := hwf.child_roots_hash sFin; have hrt := hwf.child_roots_hash tFin
        let tm : Simplicity.Term J (tyDenote (srcIdx sFin)) (tyDenote (tgtIdx tFin)) := .comp (denote sFin) (castTerm (congrArg tyDenote hmid.symm) rfl (denote tFin))
        obtain ⟨r4, hr4, hrc, hri, hrihr, hra⟩ := mk_roots_for_term (jr := jr) tm cmr imr amr ta tc
          (by simp only [tm, Simplicity.Merkle.cmr, cmr_castTerm]; rw [hcmr_b, hrs.1, hrt.1])
          (by simp only [tm, Simplicity.Merkle.imr, imr_castTerm]; rw [himr_b, hrs.2.1, hrt.2.1])
          (by simp only [tm, Simplicity.Merkle.amr, amr_castTerm]; rw [hamr_b, node_src_tmr_hash hwf sFin, node_tgt_tmr_hash hwf sFin, node_tgt_tmr_hash hwf tFin, hrs.2.2.2, hrt.2.2.2])
          (node_src_tmr_bytes hwf sFin) (node_tgt_tmr_bytes hwf tFin)
        set nd : node.Node := { op := node.OP_COMP, left := s, right := t, src_ty := ns.src_ty, tgt_ty := nt.tgt_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
        obtain ⟨res, n', r', l', hst, hsp⟩ := store_node_push_refines hwf nd r4 (srcIdx sFin) (tgtIdx tFin) tm
          (hwf.entry_wf sFin).1 (hwf.entry_wf tFin).2.1 rfl rfl (NodeOpWf.comp (nd := nd) hs ht rfl hmid rfl rfl rfl) hrc hri hrihr hra
        have htm1 : node.ty_tmrs tys tmrs ty_len ns.src_ty nt.tgt_ty = ok (core.result.Result.Ok (ta, tc)) := ty_tmrs_ok hwf.wf_ty hsrc_lt htgt_lt
        have htm2 : node.ty_tmrs tys tmrs ty_len ns.tgt_ty ns.tgt_ty = ok (core.result.Result.Ok (tb, tb)) := ty_tmrs_ok hwf.wf_ty hmid_lt hmid_lt
        refine ⟨res, n', r', l', by simp [hct, hmeq, htm1, htm2, himr, hamr, hcmr, hr4, mk_node_eq]; exact hst, ?_⟩
        cases res with | Ok _ => exact ⟨hs, ht, hmid, hsp.2⟩ | Err _ => exact ⟨fun ⟨_, _, _, hc⟩ => hsp.2.1 hc, hsp.2.2⟩
      · exact ⟨core.result.Result.Err node.NodeError.TypeMismatch, nodes, roots, node_len, by simp [hct, u32_eq_iff, hmeq], fun ⟨_, _, hmid, _⟩ => hmeq ((hwf.entry_wf sFin).2.1.trans ((congrArg Fin.val hmid).trans (hwf.entry_wf tFin).1.symm)), PushErr.of_hwf hwf⟩
    · exact ⟨core.result.Result.Err node.NodeError.InvalidChild, nodes, roots, node_len, by simp [child_wf hwf t, ht], fun ⟨_, h, _⟩ => ht h, PushErr.of_hwf hwf⟩
  · rw [child_wf hwf s, dif_neg hs, bind_tc_ok]; exact ⟨_, _, _, _, rfl, fun ⟨h, _⟩ => hs h, PushErr.of_hwf hwf⟩

-- (8) case

theorem node_push_case_total (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize) (s t prod_ab_c : Std.U32) :
    ∃ res nodes' roots' node_len', node.node_push_case tys tmrs ty_len nodes roots node_len s t prod_ab_c = ok (res, nodes', roots', node_len') ∧
      (∀ e, res = core.result.Result.Err e → nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len) :=
  total_push_of_wp (by unfold node.node_push_case; step*; try (rcases c with ⟨_, _⟩; step*); try (rcases c1 with ⟨_, _⟩; step*); try (rcases abc with ⟨_, _, _⟩; step*); try (rcases t1 with ⟨_, _, _, _, _⟩; step*))

theorem node_push_case_refines (ty_len node_len : Std.Usize)
    {tyDenote : Fin ty_len.val → Simplicity.Ty} {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote) (s t prod_ab_c : Std.U32) :
    ∃ res nodes' roots' node_len',
      node.node_push_case tys tmrs ty_len nodes roots node_len s t prod_ab_c = ok (res, nodes', roots', node_len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (hs : s.val < node_len.val) (ht : t.val < node_len.val) (hp : prod_ab_c.val < ty_len.val) (A B C : Simplicity.Ty)
          (hP : .prod (.sum A B) C = tyDenote ⟨prod_ab_c.val, hp⟩)
          (hsSrc : tyDenote (srcIdx ⟨s.val, hs⟩) = .prod A C) (htSrc : tyDenote (srcIdx ⟨t.val, ht⟩) = .prod B C)
          (htTgt : tgtIdx ⟨t.val, ht⟩ = tgtIdx ⟨s.val, hs⟩),
          PushOk jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote idx nodes' roots' node_len'
            { op := node.OP_CASE, left := s, right := t, src_ty := prod_ab_c,
              tgt_ty := (nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes)).tgt_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
            ⟨prod_ab_c.val, hp⟩ (tgtIdx ⟨s.val, hs⟩)
            (castTerm hP rfl (.case (castTerm hsSrc rfl (denote ⟨s.val, hs⟩)) (castTerm htSrc (congrArg tyDenote htTgt) (denote ⟨t.val, ht⟩))))
      | core.result.Result.Err _ =>
        ¬ (∃ (hs : s.val < node_len.val) (ht : t.val < node_len.val) (a b c : Std.U32),
              IsCaseSrc tys ty_len.val hwf.wf_ty.len_le_tys prod_ab_c a b c ∧
              IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys (nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes)).src_ty types.TY_PROD a c ∧
              IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)).src_ty types.TY_PROD b c ∧
              tgtIdx ⟨s.val, hs⟩ = tgtIdx ⟨t.val, ht⟩ ∧ HasCapacity nodes roots node_len) ∧
        PushErr jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len srcIdx tgtIdx denote nodes' roots' node_len' := by
  unfold node.node_push_case
  by_cases hs : s.val < node_len.val
  · rw [child_wf hwf s, dif_pos hs, bind_tc_ok]
    set sFin : Fin node_len.val := ⟨s.val, hs⟩; set ns := nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes); set rs := roots.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_roots)
    by_cases ht : t.val < node_len.val
    · have hct : node.child nodes roots node_len t = ok (.Ok (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes), roots.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_roots))) := by rw [child_wf hwf t, dif_pos ht]
      set tFin : Fin node_len.val := ⟨t.val, ht⟩; set nt := nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes); set rt := roots.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_roots)
      obtain ⟨r2, hr2, hr2_s⟩ := ty_case_split_wf hwf.wf_ty prod_ab_c
      cases r2 with
      | Err e => exact ⟨core.result.Result.Err e, nodes, roots, node_len, by simp [hct, hr2], fun ⟨_, _, a, b, c, hcs, _⟩ => hr2_s a b c hcs, PushErr.of_hwf hwf⟩
      | Ok abc =>
        rcases abc with ⟨a, b, c⟩
        obtain ⟨r3, hr3, hr3_s⟩ := ty_expect_prod_wf hwf.wf_ty ns.src_ty a c
        cases r3 with
        | Err e => exact ⟨core.result.Result.Err e, nodes, roots, node_len, by simp [hct, hr2, hr3], fun ⟨_, _, _, _, _, hcs', hsp', _⟩ => by obtain ⟨rfl, rfl, rfl⟩ := hr2_s.unique hcs'; exact hr3_s hsp', PushErr.of_hwf hwf⟩
        | Ok _ =>
          obtain ⟨r4, hr4, hr4_s⟩ := ty_expect_prod_wf hwf.wf_ty nt.src_ty b c
          cases r4 with
          | Err e => exact ⟨core.result.Result.Err e, nodes, roots, node_len, by simp [hct, hr2, hr3, hr4], fun ⟨_, _, _, _, _, hcs', _, htp', _⟩ => by obtain ⟨rfl, rfl, rfl⟩ := hr2_s.unique hcs'; exact hr4_s htp', PushErr.of_hwf hwf⟩
          | Ok _ =>
            by_cases hdeq : ns.tgt_ty.val = nt.tgt_ty.val
            · obtain ⟨hp, ha, hb, hc, hP0⟩ := hr2_s.denote hwf.wf_ty
              obtain ⟨hsSrcLt, _, _, hsSrc0⟩ := hr3_s.prod_denote hwf.wf_ty; obtain ⟨htSrcLt, _, _, htSrc0⟩ := hr4_s.prod_denote hwf.wf_ty
              have hsSrc : tyDenote (srcIdx sFin) = .prod (tyDenote ⟨a.val, ha⟩) (tyDenote ⟨c.val, hc⟩) := by rw [← (Fin.ext (hwf.entry_wf sFin).1 : (⟨ns.src_ty.val, hsSrcLt⟩ : Fin ty_len.val) = srcIdx sFin), hsSrc0]
              have htSrc : tyDenote (srcIdx tFin) = .prod (tyDenote ⟨b.val, hb⟩) (tyDenote ⟨c.val, hc⟩) := by rw [← (Fin.ext (hwf.entry_wf tFin).1 : (⟨nt.src_ty.val, htSrcLt⟩ : Fin ty_len.val) = srcIdx tFin), htSrc0]
              have htTgt : tgtIdx tFin = tgtIdx sFin := Fin.ext (by rw [← (hwf.entry_wf tFin).2.1, ← hdeq, (hwf.entry_wf sFin).2.1])
              have hdLt := hwf.tgt_ty_lt sFin; have hrs := hwf.child_roots_hash sFin; have hrt := hwf.child_roots_hash tFin
              set ta := tmrs.val[a.val]'(Nat.lt_of_lt_of_le ha hwf.wf_ty.len_le_tmrs); set tb := tmrs.val[b.val]'(Nat.lt_of_lt_of_le hb hwf.wf_ty.len_le_tmrs)
              set tc := tmrs.val[c.val]'(Nat.lt_of_lt_of_le hc hwf.wf_ty.len_le_tmrs); set td := tmrs.val[ns.tgt_ty.val]'(Nat.lt_of_lt_of_le hdLt hwf.wf_ty.len_le_tmrs)
              set tp := tmrs.val[prod_ab_c.val]'(Nat.lt_of_lt_of_le hp hwf.wf_ty.len_le_tmrs)
              obtain ⟨imr, himr, himr_b⟩ := cmr_case_refines rs.imr rt.imr; obtain ⟨amr, hamr, hamr_b⟩ := amr_case_refines ta tb tc td rs.amr rt.amr
              obtain ⟨cmr, hcmr, hcmr_b⟩ := cmr_case_refines rs.cmr rt.cmr
              let tm : Simplicity.Term J (tyDenote ⟨prod_ab_c.val, hp⟩) (tyDenote (tgtIdx sFin)) :=
                castTerm hP0.symm rfl (.case (castTerm hsSrc rfl (denote sFin)) (castTerm htSrc (congrArg tyDenote htTgt) (denote tFin)))
              obtain ⟨r6, hr6, hrc, hri, hrihr, hra⟩ := mk_roots_for_term (jr := jr) tm cmr imr amr tp td
                (by simp only [tm, cmr_castTerm, Simplicity.Merkle.cmr]; rw [hcmr_b, hrs.1, hrt.1])
                (by simp only [tm, imr_castTerm, Simplicity.Merkle.imr]; rw [himr_b, hrs.2.1, hrt.2.1])
                (by simp only [tm, amr_castTerm, Simplicity.Merkle.amr]; rw [hamr_b, wfTy_tmr_hash hwf.wf_ty ⟨a.val, ha⟩, wfTy_tmr_hash hwf.wf_ty ⟨b.val, hb⟩, wfTy_tmr_hash hwf.wf_ty ⟨c.val, hc⟩, node_tgt_tmr_hash hwf sFin, hrs.2.2.2, hrt.2.2.2])
                (wfTy_tmr_bytes hwf.wf_ty ⟨prod_ab_c.val, hp⟩) (node_tgt_tmr_bytes hwf sFin)
              set nd : node.Node := { op := node.OP_CASE, left := s, right := t, src_ty := prod_ab_c, tgt_ty := ns.tgt_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
              obtain ⟨res, n', r', l', hst, hsp⟩ := store_node_push_refines hwf nd r6 ⟨prod_ab_c.val, hp⟩ (tgtIdx sFin) tm
                rfl (hwf.entry_wf sFin).2.1 rfl rfl (NodeOpWf.case (nd := nd) hs ht (tyDenote ⟨a.val, ha⟩) (tyDenote ⟨b.val, hb⟩) (tyDenote ⟨c.val, hc⟩) hP0.symm hsSrc htSrc rfl htTgt rfl rfl) hrc hri hrihr hra
              have htm : node.tmrs_abcd tys tmrs ty_len a b c ns.tgt_ty prod_ab_c = ok (core.result.Result.Ok (ta, tb, tc, td, tp)) := tmrs_abcd_ok hwf.wf_ty ha hb hc hdLt hp
              refine ⟨res, n', r', l', by simp [hct, hr2, hr3, hr4, hdeq, htm, himr, hamr, hcmr, hr6, mk_node_eq]; exact hst, ?_⟩
              cases res with | Ok _ => exact ⟨hs, ht, hp, _, _, _, hP0.symm, hsSrc, htSrc, htTgt, hsp.2⟩ | Err _ => exact ⟨fun ⟨_, _, _, _, _, _, _, _, _, hc⟩ => hsp.2.1 hc, hsp.2.2⟩
            · exact ⟨core.result.Result.Err node.NodeError.TypeMismatch, nodes, roots, node_len, by simp [hct, hr2, hr3, hr4, u32_eq_iff, hdeq], fun ⟨_, _, _, _, _, _, _, _, hteq, _⟩ => hdeq ((hwf.entry_wf sFin).2.1.trans ((congrArg Fin.val hteq).trans (hwf.entry_wf tFin).2.1.symm)), PushErr.of_hwf hwf⟩
    · exact ⟨core.result.Result.Err node.NodeError.InvalidChild, nodes, roots, node_len, by simp [child_wf hwf t, ht], fun ⟨_, h, _⟩ => ht h, PushErr.of_hwf hwf⟩
  · rw [child_wf hwf s, dif_neg hs, bind_tc_ok]; exact ⟨_, _, _, _, rfl, fun ⟨h, _⟩ => hs h, PushErr.of_hwf hwf⟩

-- (9–10) assertl & assertr

theorem node_push_assertl_total (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize) (s : Std.U32) (cmr_r : Array Std.U8 32#usize) (prod_ab_c : Std.U32) :
    ∃ res nodes' roots' node_len', node.node_push_assertl tys tmrs ty_len nodes roots node_len s cmr_r prod_ab_c = ok (res, nodes', roots', node_len') ∧
      (∀ e, res = core.result.Result.Err e → nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len) :=
  total_push_of_wp (by unfold node.node_push_assertl; step*; try (rcases c with ⟨_, _⟩; step*); try (rcases abc with ⟨_, _, _⟩; step*); try (rcases t with ⟨_, _, _, _, _⟩; step*))

theorem node_push_assertr_total (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize) (cmr_l : Array Std.U8 32#usize) (t prod_ab_c : Std.U32) :
    ∃ res nodes' roots' node_len', node.node_push_assertr tys tmrs ty_len nodes roots node_len cmr_l t prod_ab_c = ok (res, nodes', roots', node_len') ∧
      (∀ e, res = core.result.Result.Err e → nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len) :=
  total_push_of_wp (by unfold node.node_push_assertr; step*; try (rcases c with ⟨_, _⟩; step*); try (rcases abc with ⟨_, _, _⟩; step*); try (rcases t1 with ⟨_, _, _, _, _⟩; step*))

private theorem node_push_assert_refines (isLeft : Bool) (ty_len node_len : Std.Usize)
    {tyDenote : Fin ty_len.val → Simplicity.Ty} {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (ch : Std.U32) (cmrH : Array Std.U8 32#usize) (prod_ab_c : Std.U32) :
    ∃ res nodes' roots' node_len',
      (if isLeft then node.node_push_assertl tys tmrs ty_len nodes roots node_len ch cmrH prod_ab_c
       else node.node_push_assertr tys tmrs ty_len nodes roots node_len cmrH ch prod_ab_c) =
        ok (res, nodes', roots', node_len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (hch : ch.val < node_len.val) (hp : prod_ab_c.val < ty_len.val) (A B C : Simplicity.Ty)
          (hP : .prod (.sum A B) C = tyDenote ⟨prod_ab_c.val, hp⟩)
          (hSrc : tyDenote (srcIdx ⟨ch.val, hch⟩) = .prod (if isLeft then A else B) C),
          PushOk jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote idx nodes' roots' node_len'
            { op := if isLeft then node.OP_ASSERTL else node.OP_ASSERTR,
              left := if isLeft then ch else 0#u32, right := if isLeft then 0#u32 else ch,
              src_ty := prod_ab_c, tgt_ty := (nodes.val[ch.val]'(Nat.lt_of_lt_of_le hch hwf.len_le_nodes)).tgt_ty,
              aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
            ⟨prod_ab_c.val, hp⟩ (tgtIdx ⟨ch.val, hch⟩)
            (castTerm hP rfl (if hL : isLeft then .assertl (B := B) (castTerm (by simpa [hL] using hSrc) rfl (denote ⟨ch.val, hch⟩)) (bytesToHash256 cmrH)
                              else .assertr (A := A) (bytesToHash256 cmrH) (castTerm (by simpa [hL] using hSrc) rfl (denote ⟨ch.val, hch⟩))))
      | core.result.Result.Err _ =>
        ¬ (∃ (hch : ch.val < node_len.val) (a b c : Std.U32),
              IsCaseSrc tys ty_len.val hwf.wf_ty.len_le_tys prod_ab_c a b c ∧
              IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys (nodes.val[ch.val]'(Nat.lt_of_lt_of_le hch hwf.len_le_nodes)).src_ty
                types.TY_PROD (if isLeft then a else b) c ∧ HasCapacity nodes roots node_len) ∧
        PushErr jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len srcIdx tgtIdx denote nodes' roots' node_len' := by
  have hdef : (if isLeft then node.node_push_assertl tys tmrs ty_len nodes roots node_len ch cmrH prod_ab_c
       else node.node_push_assertr tys tmrs ty_len nodes roots node_len cmrH ch prod_ab_c) =
      (do let r ← node.child nodes roots node_len ch
          match r with
          | core.result.Result.Ok c =>
            let (nc, rc) := c
            let r1 ← node.ty_case_split tys ty_len prod_ab_c
            match r1 with
            | core.result.Result.Ok abc =>
              let (a, b, c1) := abc
              let r2 ← node.ty_expect_prod tys ty_len nc.src_ty (if isLeft then a else b) c1
              match r2 with
              | core.result.Result.Ok _ =>
                let r3 ← node.tmrs_abcd tys tmrs ty_len a b c1 nc.tgt_ty prod_ab_c
                match r3 with
                | core.result.Result.Ok t =>
                  let (ta, tb, tc, td, tp) := t
                  let imr ← if isLeft then merkle.cmr_case rc.imr cmrH else merkle.cmr_case cmrH rc.imr
                  let amr ← if isLeft then merkle.amr_assertl ta tb tc td rc.amr cmrH else merkle.amr_assertr ta tb tc td cmrH rc.amr
                  let cmr ← if isLeft then merkle.cmr_case rc.cmr cmrH else merkle.cmr_case cmrH rc.cmr
                  let r4 ← node.mk_roots cmr imr amr tp td
                  let nd ← node.mk_node (if isLeft then node.OP_ASSERTL else node.OP_ASSERTR) (if isLeft then ch else 0#u32) (if isLeft then 0#u32 else ch) prod_ab_c nc.tgt_ty 0#u32
                  node.store_node nodes roots node_len nd r4
                | core.result.Result.Err e => ok (core.result.Result.Err e, nodes, roots, node_len)
              | core.result.Result.Err e => ok (core.result.Result.Err e, nodes, roots, node_len)
            | core.result.Result.Err e => ok (core.result.Result.Err e, nodes, roots, node_len)
          | core.result.Result.Err e => ok (core.result.Result.Err e, nodes, roots, node_len)) := by cases isLeft <;> rfl
  rw [hdef]
  by_cases hch : ch.val < node_len.val
  · rw [child_wf hwf ch, dif_pos hch, bind_tc_ok]
    set cFin : Fin node_len.val := ⟨ch.val, hch⟩
    set nc := nodes.val[ch.val]'(Nat.lt_of_lt_of_le hch hwf.len_le_nodes); set rc := roots.val[ch.val]'(Nat.lt_of_lt_of_le hch hwf.len_le_roots)
    obtain ⟨r1, hr1, hr1_s⟩ := ty_case_split_wf hwf.wf_ty prod_ab_c
    cases r1 with
    | Err e => exact ⟨core.result.Result.Err e, nodes, roots, node_len, by simp [hr1], fun ⟨_, a, b, c, hcs, _⟩ => hr1_s a b c hcs, PushErr.of_hwf hwf⟩
    | Ok abc =>
      rcases abc with ⟨a, b, c⟩
      obtain ⟨r2, hr2, hr2_s⟩ := ty_expect_prod_wf hwf.wf_ty nc.src_ty (if isLeft then a else b) c
      cases r2 with
      | Err e => exact ⟨core.result.Result.Err e, nodes, roots, node_len, by simp [hr1, hr2], fun ⟨_, _, _, _, hcs', hp', _⟩ => by obtain ⟨rfl, rfl, rfl⟩ := hr1_s.unique hcs'; exact hr2_s hp', PushErr.of_hwf hwf⟩
      | Ok _ =>
        obtain ⟨hp, ha, hb, hc, hP0⟩ := hr1_s.denote hwf.wf_ty
        obtain ⟨hSrcLt, _, _, hSrc0⟩ := hr2_s.prod_denote hwf.wf_ty
        have hdLt := hwf.tgt_ty_lt cFin; have hrc_h := hwf.child_roots_hash cFin
        set ta := tmrs.val[a.val]'(Nat.lt_of_lt_of_le ha hwf.wf_ty.len_le_tmrs); set tb := tmrs.val[b.val]'(Nat.lt_of_lt_of_le hb hwf.wf_ty.len_le_tmrs)
        set tc := tmrs.val[c.val]'(Nat.lt_of_lt_of_le hc hwf.wf_ty.len_le_tmrs); set td := tmrs.val[nc.tgt_ty.val]'(Nat.lt_of_lt_of_le hdLt hwf.wf_ty.len_le_tmrs)
        set tp := tmrs.val[prod_ab_c.val]'(Nat.lt_of_lt_of_le hp hwf.wf_ty.len_le_tmrs)
        have htmrs : node.tmrs_abcd tys tmrs ty_len a b c nc.tgt_ty prod_ab_c = ok (core.result.Result.Ok (ta, tb, tc, td, tp)) := tmrs_abcd_ok hwf.wf_ty ha hb hc hdLt hp
        cases isLeft
        · have hSrc : tyDenote (srcIdx cFin) = .prod (tyDenote ⟨b.val, hb⟩) (tyDenote ⟨c.val, hc⟩) := by
            rw [← (Fin.ext (hwf.entry_wf cFin).1 : (⟨nc.src_ty.val, hSrcLt⟩ : Fin ty_len.val) = srcIdx cFin)]; exact hSrc0
          obtain ⟨imr, himr, himr_b⟩ := cmr_case_refines cmrH rc.imr; obtain ⟨amr, hamr, hamr_b⟩ := amr_assertr_refines ta tb tc td cmrH rc.amr
          obtain ⟨cmr, hcmr, hcmr_b⟩ := cmr_case_refines cmrH rc.cmr
          let tm : Simplicity.Term J (tyDenote ⟨prod_ab_c.val, hp⟩) (tyDenote (tgtIdx cFin)) :=
            castTerm hP0.symm rfl (.assertr (A := tyDenote ⟨a.val, ha⟩) (bytesToHash256 cmrH) (castTerm hSrc rfl (denote cFin)))
          obtain ⟨r4, hr4, hrc, hri, hrihr, hra⟩ := mk_roots_for_term (jr := jr) tm cmr imr amr tp td
            (by simp only [tm, cmr_castTerm, Simplicity.Merkle.cmr]; rw [hcmr_b, hrc_h.1])
            (by simp only [tm, imr_castTerm, Simplicity.Merkle.imr]; rw [himr_b, hrc_h.2.1])
            (by simp only [tm, amr_castTerm, Simplicity.Merkle.amr]; rw [hamr_b, wfTy_tmr_hash hwf.wf_ty ⟨a.val, ha⟩, wfTy_tmr_hash hwf.wf_ty ⟨b.val, hb⟩, wfTy_tmr_hash hwf.wf_ty ⟨c.val, hc⟩, node_tgt_tmr_hash hwf cFin, hrc_h.2.2.2])
            (wfTy_tmr_bytes hwf.wf_ty ⟨prod_ab_c.val, hp⟩) (node_tgt_tmr_bytes hwf cFin)
          set nd : node.Node := { op := node.OP_ASSERTR, left := 0#u32, right := ch, src_ty := prod_ab_c, tgt_ty := nc.tgt_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
          obtain ⟨res, n', r', l', hst, hsp⟩ := store_node_push_refines hwf nd r4 ⟨prod_ab_c.val, hp⟩ (tgtIdx cFin) tm
            rfl (hwf.entry_wf cFin).2.1 rfl rfl (NodeOpWf.assertr (nd := nd) hch (tyDenote ⟨a.val, ha⟩) (tyDenote ⟨b.val, hb⟩) (tyDenote ⟨c.val, hc⟩) (bytesToHash256 cmrH) hP0.symm hSrc rfl rfl rfl rfl) hrc hri hrihr hra
          refine ⟨res, n', r', l', by simp at hr2; simp [hr1, hr2, htmrs, himr, hamr, hcmr, hr4, mk_node_eq]; exact hst, ?_⟩
          cases res with | Ok _ => exact ⟨hch, hp, _, _, _, hP0.symm, hSrc, hsp.2⟩ | Err _ => exact ⟨fun ⟨_, _, _, _, _, _, hc⟩ => hsp.2.1 hc, hsp.2.2⟩
        · have hSrc : tyDenote (srcIdx cFin) = .prod (tyDenote ⟨a.val, ha⟩) (tyDenote ⟨c.val, hc⟩) := by
            rw [← (Fin.ext (hwf.entry_wf cFin).1 : (⟨nc.src_ty.val, hSrcLt⟩ : Fin ty_len.val) = srcIdx cFin)]; exact hSrc0
          obtain ⟨imr, himr, himr_b⟩ := cmr_case_refines rc.imr cmrH; obtain ⟨amr, hamr, hamr_b⟩ := amr_assertl_refines ta tb tc td rc.amr cmrH
          obtain ⟨cmr, hcmr, hcmr_b⟩ := cmr_case_refines rc.cmr cmrH
          let tm : Simplicity.Term J (tyDenote ⟨prod_ab_c.val, hp⟩) (tyDenote (tgtIdx cFin)) :=
            castTerm hP0.symm rfl (.assertl (B := tyDenote ⟨b.val, hb⟩) (castTerm hSrc rfl (denote cFin)) (bytesToHash256 cmrH))
          obtain ⟨r4, hr4, hrc, hri, hrihr, hra⟩ := mk_roots_for_term (jr := jr) tm cmr imr amr tp td
            (by simp only [tm, cmr_castTerm, Simplicity.Merkle.cmr]; rw [hcmr_b, hrc_h.1])
            (by simp only [tm, imr_castTerm, Simplicity.Merkle.imr]; rw [himr_b, hrc_h.2.1])
            (by simp only [tm, amr_castTerm, Simplicity.Merkle.amr]; rw [hamr_b, wfTy_tmr_hash hwf.wf_ty ⟨a.val, ha⟩, wfTy_tmr_hash hwf.wf_ty ⟨b.val, hb⟩, wfTy_tmr_hash hwf.wf_ty ⟨c.val, hc⟩, node_tgt_tmr_hash hwf cFin, hrc_h.2.2.2])
            (wfTy_tmr_bytes hwf.wf_ty ⟨prod_ab_c.val, hp⟩) (node_tgt_tmr_bytes hwf cFin)
          set nd : node.Node := { op := node.OP_ASSERTL, left := ch, right := 0#u32, src_ty := prod_ab_c, tgt_ty := nc.tgt_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
          obtain ⟨res, n', r', l', hst, hsp⟩ := store_node_push_refines hwf nd r4 ⟨prod_ab_c.val, hp⟩ (tgtIdx cFin) tm
            rfl (hwf.entry_wf cFin).2.1 rfl rfl (NodeOpWf.assertl (nd := nd) hch (tyDenote ⟨a.val, ha⟩) (tyDenote ⟨b.val, hb⟩) (tyDenote ⟨c.val, hc⟩) (bytesToHash256 cmrH) hP0.symm hSrc rfl rfl rfl rfl) hrc hri hrihr hra
          refine ⟨res, n', r', l', by simp at hr2; simp [hr1, hr2, htmrs, himr, hamr, hcmr, hr4, mk_node_eq]; exact hst, ?_⟩
          cases res with | Ok _ => exact ⟨hch, hp, _, _, _, hP0.symm, hSrc, hsp.2⟩ | Err _ => exact ⟨fun ⟨_, _, _, _, _, _, hc⟩ => hsp.2.1 hc, hsp.2.2⟩
  · rw [child_wf hwf ch, dif_neg hch, bind_tc_ok]; exact ⟨_, _, _, _, rfl, fun ⟨h, _⟩ => hch h, PushErr.of_hwf hwf⟩

theorem node_push_assertl_refines (ty_len node_len : Std.Usize)
    {tyDenote : Fin ty_len.val → Simplicity.Ty} {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (s : Std.U32) (cmr_r : Array Std.U8 32#usize) (prod_ab_c : Std.U32) :
    ∃ res nodes' roots' node_len',
      node.node_push_assertl tys tmrs ty_len nodes roots node_len s cmr_r prod_ab_c = ok (res, nodes', roots', node_len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (hs : s.val < node_len.val) (hp : prod_ab_c.val < ty_len.val) (A B C : Simplicity.Ty)
          (hP : .prod (.sum A B) C = tyDenote ⟨prod_ab_c.val, hp⟩) (hsSrc : tyDenote (srcIdx ⟨s.val, hs⟩) = .prod A C),
          PushOk jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote idx nodes' roots' node_len'
            { op := node.OP_ASSERTL, left := s, right := 0#u32, src_ty := prod_ab_c,
              tgt_ty := (nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes)).tgt_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
            ⟨prod_ab_c.val, hp⟩ (tgtIdx ⟨s.val, hs⟩)
            (castTerm hP rfl (.assertl (B := B) (castTerm hsSrc rfl (denote ⟨s.val, hs⟩)) (bytesToHash256 cmr_r)))
      | core.result.Result.Err _ =>
        ¬ (∃ (hs : s.val < node_len.val) (a b c : Std.U32),
              IsCaseSrc tys ty_len.val hwf.wf_ty.len_le_tys prod_ab_c a b c ∧
              IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys (nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes)).src_ty types.TY_PROD a c ∧
              HasCapacity nodes roots node_len) ∧
        PushErr jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len srcIdx tgtIdx denote nodes' roots' node_len' :=
  node_push_assert_refines true ty_len node_len hwf s cmr_r prod_ab_c

theorem node_push_assertr_refines (ty_len node_len : Std.Usize)
    {tyDenote : Fin ty_len.val → Simplicity.Ty} {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (cmr_l : Array Std.U8 32#usize) (t prod_ab_c : Std.U32) :
    ∃ res nodes' roots' node_len',
      node.node_push_assertr tys tmrs ty_len nodes roots node_len cmr_l t prod_ab_c = ok (res, nodes', roots', node_len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (ht : t.val < node_len.val) (hp : prod_ab_c.val < ty_len.val) (A B C : Simplicity.Ty)
          (hP : .prod (.sum A B) C = tyDenote ⟨prod_ab_c.val, hp⟩) (htSrc : tyDenote (srcIdx ⟨t.val, ht⟩) = .prod B C),
          PushOk jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote idx nodes' roots' node_len'
            { op := node.OP_ASSERTR, left := 0#u32, right := t, src_ty := prod_ab_c,
              tgt_ty := (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)).tgt_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
            ⟨prod_ab_c.val, hp⟩ (tgtIdx ⟨t.val, ht⟩)
            (castTerm hP rfl (.assertr (A := A) (bytesToHash256 cmr_l) (castTerm htSrc rfl (denote ⟨t.val, ht⟩))))
      | core.result.Result.Err _ =>
        ¬ (∃ (ht : t.val < node_len.val) (a b c : Std.U32),
              IsCaseSrc tys ty_len.val hwf.wf_ty.len_le_tys prod_ab_c a b c ∧
              IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)).src_ty types.TY_PROD b c ∧
              HasCapacity nodes roots node_len) ∧
        PushErr jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len srcIdx tgtIdx denote nodes' roots' node_len' :=
  node_push_assert_refines false ty_len node_len hwf t cmr_l prod_ab_c

-- (11) pair

theorem node_push_pair_total (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize) (s t prod_bc : Std.U32) :
    ∃ res nodes' roots' node_len', node.node_push_pair tys tmrs ty_len nodes roots node_len s t prod_bc = ok (res, nodes', roots', node_len') ∧
      (∀ e, res = core.result.Result.Err e → nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len) :=
  total_push_of_wp (by unfold node.node_push_pair; step*; try (rcases c with ⟨_, _⟩; step*); try (rcases c1 with ⟨_, _⟩; step*); try (rcases bc with ⟨_, _⟩; step*); try (rcases t1 with ⟨_, _⟩; step*); try (rcases t2 with ⟨_, _⟩; step*))

theorem node_push_pair_refines (ty_len node_len : Std.Usize)
    {tyDenote : Fin ty_len.val → Simplicity.Ty} {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote) (s t prod_bc : Std.U32) :
    ∃ res nodes' roots' node_len',
      node.node_push_pair tys tmrs ty_len nodes roots node_len s t prod_bc = ok (res, nodes', roots', node_len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (hs : s.val < node_len.val) (ht : t.val < node_len.val) (hp : prod_bc.val < ty_len.val)
          (htSrc : srcIdx ⟨t.val, ht⟩ = srcIdx ⟨s.val, hs⟩)
          (hP : .prod (tyDenote (tgtIdx ⟨s.val, hs⟩)) (tyDenote (tgtIdx ⟨t.val, ht⟩)) = tyDenote ⟨prod_bc.val, hp⟩),
          PushOk jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote idx nodes' roots' node_len'
            { op := node.OP_PAIR, left := s, right := t,
              src_ty := (nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes)).src_ty,
              tgt_ty := prod_bc, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
            (srcIdx ⟨s.val, hs⟩) ⟨prod_bc.val, hp⟩
            (castTerm rfl hP (.pair (denote ⟨s.val, hs⟩) (castTerm (congrArg tyDenote htSrc) rfl (denote ⟨t.val, ht⟩))))
      | core.result.Result.Err _ =>
        ¬ (∃ (hs : s.val < node_len.val) (ht : t.val < node_len.val) (b c : Std.U32),
              IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys prod_bc types.TY_PROD b c ∧
              srcIdx ⟨s.val, hs⟩ = srcIdx ⟨t.val, ht⟩ ∧ b.val = (tgtIdx ⟨s.val, hs⟩).val ∧ c.val = (tgtIdx ⟨t.val, ht⟩).val ∧
              HasCapacity nodes roots node_len) ∧
        PushErr jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len srcIdx tgtIdx denote nodes' roots' node_len' := by
  unfold node.node_push_pair
  by_cases hs : s.val < node_len.val
  · rw [child_wf hwf s, dif_pos hs, bind_tc_ok]
    set sFin : Fin node_len.val := ⟨s.val, hs⟩; set ns := nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes); set rs := roots.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_roots)
    by_cases ht : t.val < node_len.val
    · have hct : node.child nodes roots node_len t = ok (.Ok (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes), roots.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_roots))) := by rw [child_wf hwf t, dif_pos ht]
      set tFin : Fin node_len.val := ⟨t.val, ht⟩; set nt := nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes); set rt := roots.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_roots)
      obtain ⟨r2, hr2, hr2_s⟩ := ty_split_wf hwf.wf_ty prod_bc types.TY_PROD node.NodeError.InvalidType
      cases r2 with
      | Err e => exact ⟨core.result.Result.Err e, nodes, roots, node_len, by simp [hct, hr2], fun ⟨_, _, b, c, htag, _⟩ => hr2_s b c htag, PushErr.of_hwf hwf⟩
      | Ok bc =>
        rcases bc with ⟨b, c⟩
        by_cases h1 : ns.src_ty.val = nt.src_ty.val
        · by_cases h2 : b.val = ns.tgt_ty.val
          · by_cases h3 : c.val = nt.tgt_ty.val
            · obtain ⟨hp, hb, hc, hP0⟩ := hr2_s.prod_denote hwf.wf_ty
              have htSrc : srcIdx tFin = srcIdx sFin := Fin.ext (by rw [← (hwf.entry_wf tFin).1, ← h1, (hwf.entry_wf sFin).1])
              have hbFin : (⟨b.val, hb⟩ : Fin ty_len.val) = tgtIdx sFin := Fin.ext (h2.trans (hwf.entry_wf sFin).2.1)
              have hcFin : (⟨c.val, hc⟩ : Fin ty_len.val) = tgtIdx tFin := Fin.ext (h3.trans (hwf.entry_wf tFin).2.1)
              have hP : .prod (tyDenote (tgtIdx sFin)) (tyDenote (tgtIdx tFin)) = tyDenote ⟨prod_bc.val, hp⟩ := by rw [← hbFin, ← hcFin, hP0]
              have hsrcLt := hwf.src_ty_lt sFin; have hrs := hwf.child_roots_hash sFin; have hrt := hwf.child_roots_hash tFin
              set ta := tmrs.val[ns.src_ty.val]'(Nat.lt_of_lt_of_le hsrcLt hwf.wf_ty.len_le_tmrs); set tp := tmrs.val[prod_bc.val]'(Nat.lt_of_lt_of_le hp hwf.wf_ty.len_le_tmrs)
              set tb := tmrs.val[b.val]'(Nat.lt_of_lt_of_le hb hwf.wf_ty.len_le_tmrs); set tc := tmrs.val[c.val]'(Nat.lt_of_lt_of_le hc hwf.wf_ty.len_le_tmrs)
              obtain ⟨imr, himr, himr_b⟩ := cmr_pair_refines rs.imr rt.imr; obtain ⟨amr, hamr, hamr_b⟩ := amr_pair_refines ta tb tc rs.amr rt.amr
              obtain ⟨cmr, hcmr, hcmr_b⟩ := cmr_pair_refines rs.cmr rt.cmr
              let tm : Simplicity.Term J (tyDenote (srcIdx sFin)) (tyDenote ⟨prod_bc.val, hp⟩) :=
                castTerm rfl hP (.pair (denote sFin) (castTerm (congrArg tyDenote htSrc) rfl (denote tFin)))
              obtain ⟨r5, hr5, hrc, hri, hrihr, hra⟩ := mk_roots_for_term (jr := jr) tm cmr imr amr ta tp
                (by simp only [tm, cmr_castTerm, Simplicity.Merkle.cmr]; rw [hcmr_b, hrs.1, hrt.1])
                (by simp only [tm, imr_castTerm, Simplicity.Merkle.imr]; rw [himr_b, hrs.2.1, hrt.2.1])
                (by simp only [tm, amr_castTerm, Simplicity.Merkle.amr]; rw [hamr_b, node_src_tmr_hash hwf sFin, wfTy_tmr_hash hwf.wf_ty ⟨b.val, hb⟩, hbFin, wfTy_tmr_hash hwf.wf_ty ⟨c.val, hc⟩, hcFin, hrs.2.2.2, hrt.2.2.2])
                (node_src_tmr_bytes hwf sFin) (wfTy_tmr_bytes hwf.wf_ty ⟨prod_bc.val, hp⟩)
              set nd : node.Node := { op := node.OP_PAIR, left := s, right := t, src_ty := ns.src_ty, tgt_ty := prod_bc, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
              obtain ⟨res, n', r', l', hst, hsp⟩ := store_node_push_refines hwf nd r5 (srcIdx sFin) ⟨prod_bc.val, hp⟩ tm
                (hwf.entry_wf sFin).1 rfl rfl rfl (NodeOpWf.pair (nd := nd) hs ht rfl htSrc hP rfl rfl) hrc hri hrihr hra
              have htm1 : node.ty_tmrs tys tmrs ty_len ns.src_ty prod_bc = ok (core.result.Result.Ok (ta, tp)) := ty_tmrs_ok hwf.wf_ty hsrcLt hp
              have htm2 : node.ty_tmrs tys tmrs ty_len b c = ok (core.result.Result.Ok (tb, tc)) := ty_tmrs_ok hwf.wf_ty hb hc
              refine ⟨res, n', r', l', by simp [hct, hr2, h1, h2, h3, htm1, htm2, himr, hamr, hcmr, hr5, mk_node_eq]; exact hst, ?_⟩
              cases res with | Ok _ => exact ⟨hs, ht, hp, htSrc, hP, hsp.2⟩ | Err _ => exact ⟨fun ⟨_, _, _, _, _, _, _, _, hc⟩ => hsp.2.1 hc, hsp.2.2⟩
            · exact ⟨core.result.Result.Err node.NodeError.TypeMismatch, nodes, roots, node_len, by simp [hct, hr2, u32_eq_iff, h2, h3], fun ⟨_, _, _, _, htag', _, _, hc', _⟩ => by obtain ⟨_, rfl⟩ := hr2_s.unique htag'; exact h3 (hc'.trans (hwf.entry_wf tFin).2.1.symm), PushErr.of_hwf hwf⟩
          · exact ⟨core.result.Result.Err node.NodeError.TypeMismatch, nodes, roots, node_len, by simp [hct, hr2, u32_eq_iff, h1, h2], fun ⟨_, _, _, _, htag', _, hb', _, _⟩ => by obtain ⟨rfl, _⟩ := hr2_s.unique htag'; exact h2 (hb'.trans (hwf.entry_wf sFin).2.1.symm), PushErr.of_hwf hwf⟩
        · exact ⟨core.result.Result.Err node.NodeError.TypeMismatch, nodes, roots, node_len, by simp [hct, hr2, u32_eq_iff, h1], fun ⟨_, _, _, _, _, hseq, _⟩ => h1 ((hwf.entry_wf sFin).1.trans ((congrArg Fin.val hseq).trans (hwf.entry_wf tFin).1.symm)), PushErr.of_hwf hwf⟩
    · exact ⟨core.result.Result.Err node.NodeError.InvalidChild, nodes, roots, node_len, by simp [child_wf hwf t, ht], fun ⟨_, h, _⟩ => ht h, PushErr.of_hwf hwf⟩
  · rw [child_wf hwf s, dif_neg hs, bind_tc_ok]; exact ⟨_, _, _, _, rfl, fun ⟨h, _⟩ => hs h, PushErr.of_hwf hwf⟩

-- (12) disconnect

theorem node_push_disconnect_total (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize) (s t prod_bd : Std.U32) :
    ∃ res nodes' roots' node_len', node.node_push_disconnect tys tmrs ty_len nodes roots node_len s t prod_bd = ok (res, nodes', roots', node_len') ∧
      (∀ e, res = core.result.Result.Err e → nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len) :=
  total_push_of_wp (by unfold node.node_push_disconnect; step*; try (rcases c with ⟨_, _⟩; step*); try (rcases c1 with ⟨_, _⟩; step*); try (rcases bd with ⟨_, _⟩; step*); try (rcases wa with ⟨_, _⟩; step*); try (rcases t1 with ⟨_, _, _, _, _⟩; step*))

theorem node_push_disconnect_refines (ty_len node_len : Std.Usize)
    {tyDenote : Fin ty_len.val → Simplicity.Ty} {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote) (s t prod_bd : Std.U32) :
    ∃ res nodes' roots' node_len',
      node.node_push_disconnect tys tmrs ty_len nodes roots node_len s t prod_bd = ok (res, nodes', roots', node_len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (hs : s.val < node_len.val) (ht : t.val < node_len.val)
          (ha : (tys.val[(srcIdx ⟨s.val, hs⟩).val]'(Nat.lt_of_lt_of_le (srcIdx ⟨s.val, hs⟩).isLt hwf.wf_ty.len_le_tys)).right.val < ty_len.val)
          (hp : prod_bd.val < ty_len.val) (B C D : Simplicity.Ty)
          (hsSrc : tyDenote (srcIdx ⟨s.val, hs⟩) = .prod (.word 8) (tyDenote ⟨_, ha⟩))
          (hsTgt : tyDenote (tgtIdx ⟨s.val, hs⟩) = .prod B C)
          (htSrc : tyDenote (srcIdx ⟨t.val, ht⟩) = C) (htTgt : tyDenote (tgtIdx ⟨t.val, ht⟩) = D)
          (hBD : .prod B D = tyDenote ⟨prod_bd.val, hp⟩),
          PushOk jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote idx nodes' roots' node_len'
            { op := node.OP_DISCONNECT, left := s, right := t,
              src_ty := (tys.val[(srcIdx ⟨s.val, hs⟩).val]'(Nat.lt_of_lt_of_le (srcIdx ⟨s.val, hs⟩).isLt hwf.wf_ty.len_le_tys)).right,
              tgt_ty := prod_bd, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
            ⟨_, ha⟩ ⟨prod_bd.val, hp⟩
            (castTerm rfl hBD (.disconnect (castTerm hsSrc hsTgt (denote ⟨s.val, hs⟩)) (castTerm htSrc htTgt (denote ⟨t.val, ht⟩))))
      | core.result.Result.Err _ =>
        ¬ (∃ (hs : s.val < node_len.val) (ht : t.val < node_len.val) (b d w a : Std.U32),
              IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys prod_bd types.TY_PROD b d ∧
              IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys (nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes)).src_ty types.TY_PROD w a ∧
              TyIsWord tys ty_len.val hwf.wf_ty.len_le_tys w 8 ∧
              IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys (nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes)).tgt_ty types.TY_PROD b
                (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)).src_ty ∧
              d.val = (tgtIdx ⟨t.val, ht⟩).val ∧ HasCapacity nodes roots node_len) ∧
        PushErr jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len srcIdx tgtIdx denote nodes' roots' node_len' := by
  unfold node.node_push_disconnect
  by_cases hs : s.val < node_len.val
  · rw [child_wf hwf s, dif_pos hs, bind_tc_ok]
    set sFin : Fin node_len.val := ⟨s.val, hs⟩; set ns := nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes); set rs := roots.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_roots)
    by_cases ht : t.val < node_len.val
    · have hct : node.child nodes roots node_len t = ok (.Ok (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes), roots.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_roots))) := by rw [child_wf hwf t, dif_pos ht]
      set tFin : Fin node_len.val := ⟨t.val, ht⟩; set nt := nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes); set rt := roots.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_roots)
      obtain ⟨r2, hr2, hr2_s⟩ := ty_split_wf hwf.wf_ty prod_bd types.TY_PROD node.NodeError.InvalidType
      cases r2 with
      | Err e => exact ⟨core.result.Result.Err e, nodes, roots, node_len, by simp [hct, hr2], fun ⟨_, _, b, d, _, _, hbd, _⟩ => hr2_s b d hbd, PushErr.of_hwf hwf⟩
      | Ok bd =>
        rcases bd with ⟨b, d⟩
        obtain ⟨r3, hr3, hr3_s⟩ := ty_split_wf hwf.wf_ty ns.src_ty types.TY_PROD node.NodeError.TypeMismatch
        cases r3 with
        | Err e => exact ⟨core.result.Result.Err e, nodes, roots, node_len, by simp [hct, hr2, hr3], fun ⟨_, _, _, _, w, a, _, hwa, _⟩ => hr3_s w a hwa, PushErr.of_hwf hwf⟩
        | Ok wa =>
          rcases wa with ⟨w, a⟩
          obtain ⟨b1, hb1, hb1_i, hb1_w⟩ := ty_is_word_refines hwf.wf_ty w 8#u32
          cases b1 with
          | false => exact ⟨core.result.Result.Err node.NodeError.TypeMismatch, nodes, roots, node_len, by simp [hct, hr2, hr3, hb1], fun ⟨_, _, _, _, _, _, _, hwa', hw8', _⟩ => by obtain ⟨rfl, rfl⟩ := hr3_s.unique hwa'; exact absurd (hb1_i.mpr hw8') Bool.false_ne_true, PushErr.of_hwf hwf⟩
          | true =>
            obtain ⟨r4, hr4, hr4_s⟩ := ty_expect_prod_wf hwf.wf_ty ns.tgt_ty b nt.src_ty
            cases r4 with
            | Err e => exact ⟨core.result.Result.Err e, nodes, roots, node_len, by simp [hct, hr2, hr3, hb1, hr4], fun ⟨_, _, _, _, _, _, hbd', _, _, hbc', _⟩ => by obtain ⟨rfl, rfl⟩ := hr2_s.unique hbd'; exact hr4_s hbc', PushErr.of_hwf hwf⟩
            | Ok _ =>
              by_cases hdeq : d.val = nt.tgt_ty.val
              · obtain ⟨hp, hb, hd, hBD0⟩ := hr2_s.prod_denote hwf.wf_ty
                obtain ⟨hsSrcLt, _, ha, hsSrc0⟩ := hr3_s.prod_denote hwf.wf_ty
                obtain ⟨_, hW8⟩ := hb1_w rfl; obtain ⟨hsTgtLt, _, hc, hsTgt0⟩ := hr4_s.prod_denote hwf.wf_ty
                have ha_eq : a = (tys.val[(srcIdx sFin).val]'(Nat.lt_of_lt_of_le (srcIdx sFin).isLt hwf.wf_ty.len_le_tys)).right := by
                  rcases hr3_s with ⟨_, _, _, har⟩
                  have hseq : ns.src_ty.val = (srcIdx sFin).val := (hwf.entry_wf sFin).1
                  simpa only [hseq] using har.symm
                have ha' : (tys.val[(srcIdx sFin).val]'(Nat.lt_of_lt_of_le (srcIdx sFin).isLt hwf.wf_ty.len_le_tys)).right.val < ty_len.val := by rw [← congrArg UScalar.val ha_eq]; exact ha
                have haFin : (⟨a.val, ha⟩ : Fin ty_len.val) = ⟨_, ha'⟩ := Fin.ext (congrArg UScalar.val ha_eq)
                have hsSrc : tyDenote (srcIdx sFin) = .prod (.word 8) (tyDenote ⟨_, ha'⟩) := by
                  rw [← haFin, ← (Fin.ext (hwf.entry_wf sFin).1 : (⟨ns.src_ty.val, hsSrcLt⟩ : Fin ty_len.val) = srcIdx sFin), hsSrc0]
                  simpa using congrArg (fun x => Simplicity.Ty.prod x (tyDenote ⟨a.val, ha⟩)) hW8
                have hsTgt : tyDenote (tgtIdx sFin) = .prod (tyDenote ⟨b.val, hb⟩) (tyDenote (srcIdx tFin)) := by
                  rw [← (Fin.ext (hwf.entry_wf sFin).2.1 : (⟨ns.tgt_ty.val, hsTgtLt⟩ : Fin ty_len.val) = tgtIdx sFin), hsTgt0,
                    (Fin.ext (hwf.entry_wf tFin).1 : (⟨nt.src_ty.val, hc⟩ : Fin ty_len.val) = srcIdx tFin)]
                have htTgt : tyDenote (tgtIdx tFin) = tyDenote ⟨d.val, hd⟩ := by rw [(Fin.ext (hdeq.trans (hwf.entry_wf tFin).2.1) : (⟨d.val, hd⟩ : Fin ty_len.val) = tgtIdx tFin)]
                set ta := tmrs.val[a.val]'(Nat.lt_of_lt_of_le ha hwf.wf_ty.len_le_tmrs); set tb := tmrs.val[b.val]'(Nat.lt_of_lt_of_le hb hwf.wf_ty.len_le_tmrs)
                set tc := tmrs.val[nt.src_ty.val]'(Nat.lt_of_lt_of_le hc hwf.wf_ty.len_le_tmrs); set td := tmrs.val[d.val]'(Nat.lt_of_lt_of_le hd hwf.wf_ty.len_le_tmrs)
                set tp := tmrs.val[prod_bd.val]'(Nat.lt_of_lt_of_le hp hwf.wf_ty.len_le_tmrs)
                obtain ⟨imr, himr, himr_b⟩ := imr_disconnect_refines rs.imr rt.imr; obtain ⟨amr, hamr, hamr_b⟩ := amr_disconnect_refines ta tb tc td rs.amr rt.amr
                obtain ⟨cmr, hcmr, hcmr_b⟩ := cmr_disconnect_refines rs.cmr
                have hrs := hwf.child_roots_hash sFin; have hrt := hwf.child_roots_hash tFin
                let tm : Simplicity.Term J (tyDenote ⟨_, ha'⟩) (tyDenote ⟨prod_bd.val, hp⟩) :=
                  castTerm rfl hBD0.symm (.disconnect (castTerm hsSrc hsTgt (denote sFin)) (castTerm rfl htTgt (denote tFin)))
                obtain ⟨r6, hr6, hrc, hri, hrihr, hra⟩ := mk_roots_for_term (jr := jr) tm cmr imr amr ta tp
                  (by simp only [tm, cmr_castTerm, Simplicity.Merkle.cmr]; rw [hcmr_b, hrs.1])
                  (by simp only [tm, imr_castTerm, Simplicity.Merkle.imr]; rw [himr_b, hrs.2.1, hrt.2.1])
                  (by simp only [tm, amr_castTerm, Simplicity.Merkle.amr]; rw [hamr_b, wfTy_tmr_hash hwf.wf_ty ⟨a.val, ha⟩, haFin, wfTy_tmr_hash hwf.wf_ty ⟨b.val, hb⟩, node_src_tmr_hash hwf tFin, wfTy_tmr_hash hwf.wf_ty ⟨d.val, hd⟩, hrs.2.2.2, hrt.2.2.2])
                  (by rw [← haFin]; exact wfTy_tmr_bytes hwf.wf_ty ⟨a.val, ha⟩) (wfTy_tmr_bytes hwf.wf_ty ⟨prod_bd.val, hp⟩)
                set nd : node.Node := { op := node.OP_DISCONNECT, left := s, right := t, src_ty := a, tgt_ty := prod_bd, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
                obtain ⟨res, n', r', l', hst, hsp⟩ := store_node_push_refines hwf nd r6 ⟨_, ha'⟩ ⟨prod_bd.val, hp⟩ tm
                  (congrArg UScalar.val ha_eq) rfl rfl rfl (NodeOpWf.disconnect (nd := nd) hs ht (tyDenote ⟨b.val, hb⟩) (tyDenote (srcIdx tFin)) (tyDenote ⟨d.val, hd⟩) hsSrc hsTgt rfl htTgt hBD0.symm rfl rfl) hrc hri hrihr hra
                have htm : node.tmrs_abcd tys tmrs ty_len a b nt.src_ty d prod_bd = ok (core.result.Result.Ok (ta, tb, tc, td, tp)) := tmrs_abcd_ok hwf.wf_ty ha hb hc hd hp
                refine ⟨res, n', r', l', by simp [hct, hr2, hr3, hb1, hr4, hdeq, htm, himr, hamr, hcmr, hr6, mk_node_eq]; exact hst, ?_⟩
                cases res with
                | Ok _ => have hpok := hsp.2; simp only [nd, ha_eq] at hpok; exact ⟨hs, ht, ha', hp, _, _, _, hsSrc, hsTgt, rfl, htTgt, hBD0.symm, hpok⟩
                | Err _ => exact ⟨fun ⟨_, _, _, _, _, _, _, _, _, _, _, hc⟩ => hsp.2.1 hc, hsp.2.2⟩
              · exact ⟨core.result.Result.Err node.NodeError.TypeMismatch, nodes, roots, node_len, by simp [hct, hr2, hr3, hb1, hr4, u32_eq_iff, hdeq], fun ⟨_, _, _, _, _, _, hbd', _, _, _, hd', _⟩ => by obtain ⟨_, rfl⟩ := hr2_s.unique hbd'; exact hdeq (hd'.trans (hwf.entry_wf tFin).2.1.symm), PushErr.of_hwf hwf⟩
    · exact ⟨core.result.Result.Err node.NodeError.InvalidChild, nodes, roots, node_len, by simp [child_wf hwf t, ht], fun ⟨_, h, _⟩ => ht h, PushErr.of_hwf hwf⟩
  · rw [child_wf hwf s, dif_neg hs, bind_tc_ok]; exact ⟨_, _, _, _, rfl, fun ⟨h, _⟩ => hs h, PushErr.of_hwf hwf⟩

-- (13) witness

theorem node_push_witness_total (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (src_ty tgt_ty val_offset val_len : Std.U32) (value_hash : Array Std.U8 32#usize) :
    ∃ res nodes' roots' node_len',
      node.node_push_witness tys tmrs ty_len nodes roots node_len src_ty tgt_ty val_offset val_len value_hash = ok (res, nodes', roots', node_len') ∧
      (∀ e, res = core.result.Result.Err e → nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len) :=
  total_push_of_wp (by unfold node.node_push_witness; step*; try (rcases t with ⟨_, _⟩; step*))

theorem node_push_witness_refines (ty_len node_len : Std.Usize)
    {tyDenote : Fin ty_len.val → Simplicity.Ty} {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (src_ty tgt_ty val_offset val_len : Std.U32) (value_hash : Array Std.U8 32#usize)
    (b : (htgt : tgt_ty.val < ty_len.val) → (tyDenote ⟨tgt_ty.val, htgt⟩).Sem)
    (hval : ∀ (htgt : tgt_ty.val < ty_len.val), toBytesList value_hash = (Simplicity.Merkle.valueHash (b htgt)).toBytes) :
    ∃ res nodes' roots' node_len',
      node.node_push_witness tys tmrs ty_len nodes roots node_len src_ty tgt_ty val_offset val_len value_hash = ok (res, nodes', roots', node_len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (hsrc : src_ty.val < ty_len.val) (htgt : tgt_ty.val < ty_len.val),
          PushOk jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote idx nodes' roots' node_len'
            { op := node.OP_WITNESS, left := val_offset, right := val_len, src_ty, tgt_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
            ⟨src_ty.val, hsrc⟩ ⟨tgt_ty.val, htgt⟩ (.witness (b htgt))
      | core.result.Result.Err _ =>
        ¬ (src_ty.val < ty_len.val ∧ tgt_ty.val < ty_len.val ∧ HasCapacity nodes roots node_len) ∧
        PushErr jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len srcIdx tgtIdx denote nodes' roots' node_len' := by
  unfold node.node_push_witness
  by_cases hst : src_ty.val < ty_len.val ∧ tgt_ty.val < ty_len.val
  · obtain ⟨hsrc, htgt⟩ := hst; rw [ty_tmrs_ok hwf.wf_ty hsrc htgt, bind_tc_ok]
    set sIdx : Fin ty_len.val := ⟨src_ty.val, hsrc⟩; set tIdx : Fin ty_len.val := ⟨tgt_ty.val, htgt⟩
    set ta := tmrs.val[src_ty.val]'(Nat.lt_of_lt_of_le hsrc hwf.wf_ty.len_le_tmrs); set tb := tmrs.val[tgt_ty.val]'(Nat.lt_of_lt_of_le htgt hwf.wf_ty.len_le_tmrs)
    obtain ⟨imr, himr, himr_b⟩ := imr_witness_refines value_hash tb; obtain ⟨cmr, hcmr, hcmr_b⟩ := cmr_witness_refines
    obtain ⟨amr, hamr, hamr_b⟩ := amr_witness_refines ta tb value_hash
    have hvh := bytesToHash256_of_toBytesList (hval htgt)
    let tm : Simplicity.Term J (tyDenote sIdx) (tyDenote tIdx) := .witness (b htgt)
    obtain ⟨r1, hr1, hrc, hri, hrihr, hra⟩ := mk_roots_for_term (jr := jr) tm cmr imr amr ta tb hcmr_b
      (by rw [himr_b, hvh, wfTy_tmr_hash hwf.wf_ty tIdx]; rfl)
      (by rw [hamr_b, wfTy_tmr_hash hwf.wf_ty sIdx, wfTy_tmr_hash hwf.wf_ty tIdx, hvh]; rfl)
      (wfTy_tmr_bytes hwf.wf_ty sIdx) (wfTy_tmr_bytes hwf.wf_ty tIdx)
    obtain ⟨res, n', r', l', hst', hsp⟩ := store_node_push_refines hwf
      { op := node.OP_WITNESS, left := val_offset, right := val_len, src_ty, tgt_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
      r1 sIdx tIdx tm rfl rfl rfl rfl (NodeOpWf.witness (b htgt) rfl rfl) hrc hri hrihr hra
    refine ⟨res, n', r', l', by simp [himr, hcmr, hamr, hr1, mk_node_eq]; exact hst', ?_⟩
    cases res with | Ok _ => exact ⟨hsrc, htgt, hsp.2⟩ | Err _ => exact ⟨fun ⟨_, _, hc⟩ => hsp.2.1 hc, hsp.2.2⟩
  · rw [ty_tmrs_err hwf.wf_ty hst, bind_tc_ok]; exact ⟨_, _, _, _, rfl, fun ⟨h1, h2, _⟩ => hst ⟨h1, h2⟩, PushErr.of_hwf hwf⟩

-- (14) fail

theorem node_push_fail_total (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (src_ty tgt_ty : Std.U32) (h1 h2 : Array Std.U8 32#usize) :
    ∃ res nodes' roots' node_len', node.node_push_fail tys tmrs ty_len nodes roots node_len src_ty tgt_ty h1 h2 = ok (res, nodes', roots', node_len') ∧
      (∀ e, res = core.result.Result.Err e → nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len) :=
  total_push_of_wp (by unfold node.node_push_fail; step*; try (rcases t with ⟨_, _⟩; step*))

theorem node_push_fail_refines (ty_len node_len : Std.Usize)
    {tyDenote : Fin ty_len.val → Simplicity.Ty} {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (src_ty tgt_ty : Std.U32) (h1 h2 : Array Std.U8 32#usize) :
    ∃ res nodes' roots' node_len',
      node.node_push_fail tys tmrs ty_len nodes roots node_len src_ty tgt_ty h1 h2 = ok (res, nodes', roots', node_len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (hsrc : src_ty.val < ty_len.val) (htgt : tgt_ty.val < ty_len.val),
          PushOk jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote idx nodes' roots' node_len'
            { op := node.OP_FAIL, left := 0#u32, right := 0#u32, src_ty, tgt_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
            ⟨src_ty.val, hsrc⟩ ⟨tgt_ty.val, htgt⟩ (.fail (bytesToHash256 h1) (bytesToHash256 h2))
      | core.result.Result.Err _ =>
        ¬ (src_ty.val < ty_len.val ∧ tgt_ty.val < ty_len.val ∧ HasCapacity nodes roots node_len) ∧
        PushErr jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len srcIdx tgtIdx denote nodes' roots' node_len' := by
  unfold node.node_push_fail
  by_cases hst : src_ty.val < ty_len.val ∧ tgt_ty.val < ty_len.val
  · obtain ⟨hsrc, htgt⟩ := hst; rw [ty_tmrs_ok hwf.wf_ty hsrc htgt, bind_tc_ok]
    set sIdx : Fin ty_len.val := ⟨src_ty.val, hsrc⟩; set tIdx : Fin ty_len.val := ⟨tgt_ty.val, htgt⟩
    set ta := tmrs.val[src_ty.val]'(Nat.lt_of_lt_of_le hsrc hwf.wf_ty.len_le_tmrs); set tb := tmrs.val[tgt_ty.val]'(Nat.lt_of_lt_of_le htgt hwf.wf_ty.len_le_tmrs)
    obtain ⟨imr, himr, himr_b⟩ := cmr_fail_refines h1 h2; obtain ⟨amr, hamr, hamr_b⟩ := amr_fail_refines h1 h2
    let tm : Simplicity.Term J (tyDenote sIdx) (tyDenote tIdx) := .fail (bytesToHash256 h1) (bytesToHash256 h2)
    obtain ⟨r1, hr1, hrc, hri, hrihr, hra⟩ := mk_roots_for_term (jr := jr) tm imr imr amr ta tb himr_b himr_b hamr_b
      (wfTy_tmr_bytes hwf.wf_ty sIdx) (wfTy_tmr_bytes hwf.wf_ty tIdx)
    obtain ⟨res, n', r', l', hst', hsp⟩ := store_node_push_refines hwf
      { op := node.OP_FAIL, left := 0#u32, right := 0#u32, src_ty, tgt_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
      r1 sIdx tIdx tm rfl rfl rfl rfl (NodeOpWf.fail (bytesToHash256 h1) (bytesToHash256 h2) rfl rfl rfl rfl) hrc hri hrihr hra
    refine ⟨res, n', r', l', by simp [himr, hamr, hr1, mk_node_eq]; exact hst', ?_⟩
    cases res with | Ok _ => exact ⟨hsrc, htgt, hsp.2⟩ | Err _ => exact ⟨fun ⟨_, _, hc⟩ => hsp.2.1 hc, hsp.2.2⟩
  · rw [ty_tmrs_err hwf.wf_ty hst, bind_tc_ok]; exact ⟨_, _, _, _, rfl, fun ⟨h1, h2, _⟩ => hst ⟨h1, h2⟩, PushErr.of_hwf hwf⟩

-- (15) word

theorem node_push_word_total (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (unit_ty word_ty n bit_offset : Std.U32) (word_cmr : Array Std.U8 32#usize) :
    ∃ res nodes' roots' node_len',
      node.node_push_word tys tmrs ty_len nodes roots node_len unit_ty word_ty n bit_offset word_cmr = ok (res, nodes', roots', node_len') ∧
      (∀ e, res = core.result.Result.Err e → nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len) :=
  total_push_of_wp (by unfold node.node_push_word; step*; all_goals (rcases t with ⟨_, _⟩; step*))

theorem node_push_word_refines (ty_len node_len : Std.Usize)
    {tyDenote : Fin ty_len.val → Simplicity.Ty} {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (unit_ty word_ty n bit_offset : Std.U32) (word_cmr : Array Std.U8 32#usize)
    (w : BitVec (2 ^ n.val)) (hw_cmr : toBytesList word_cmr = (Simplicity.Merkle.wordCmr n.val w).toBytes) :
    ∃ res nodes' roots' node_len',
      node.node_push_word tys tmrs ty_len nodes roots node_len unit_ty word_ty n bit_offset word_cmr = ok (res, nodes', roots', node_len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (hu : unit_ty.val < ty_len.val) (hw : word_ty.val < ty_len.val) (_ : n.val < 32)
          (hU : .unit = tyDenote ⟨unit_ty.val, hu⟩) (hW : .word n.val = tyDenote ⟨word_ty.val, hw⟩),
          PushOk jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote idx nodes' roots' node_len'
            { op := node.OP_WORD, left := bit_offset, right := 0#u32, src_ty := unit_ty, tgt_ty := word_ty, aux0 := n, aux1 := 0#u32, aux2 := 0#u32 }
            ⟨unit_ty.val, hu⟩ ⟨word_ty.val, hw⟩ (castTerm hU hW (.word n.val w))
      | core.result.Result.Err _ =>
        ¬ (∃ (hu : unit_ty.val < ty_len.val) (_ : word_ty.val < ty_len.val),
              n.val < 32 ∧ tyDenote ⟨unit_ty.val, hu⟩ = .unit ∧ TyIsWord tys ty_len.val hwf.wf_ty.len_le_tys word_ty n.val ∧
              HasCapacity nodes roots node_len) ∧
        PushErr jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len srcIdx tgtIdx denote nodes' roots' node_len' := by
  unfold node.node_push_word
  by_cases huw : unit_ty.val < ty_len.val ∧ word_ty.val < ty_len.val
  · obtain ⟨hu, hw⟩ := huw; rw [ty_tmrs_ok hwf.wf_ty hu hw, bind_tc_ok]
    set uIdx : Fin ty_len.val := ⟨unit_ty.val, hu⟩; set wIdx : Fin ty_len.val := ⟨word_ty.val, hw⟩
    set tu := tmrs.val[unit_ty.val]'(Nat.lt_of_lt_of_le hu hwf.wf_ty.len_le_tmrs); set tw := tmrs.val[word_ty.val]'(Nat.lt_of_lt_of_le hw hwf.wf_ty.len_le_tmrs)
    by_cases hn : n ≥ 32#u32
    · exact ⟨core.result.Result.Err node.NodeError.InvalidType, nodes, roots, node_len, by simp [hn], fun ⟨_, _, hlt, _⟩ => by have : 32 ≤ n.val := hn; omega, PushErr.of_hwf hwf⟩
    · have hn_lt : n.val < 32 := by have : ¬ (32 ≤ n.val) := hn; omega
      obtain ⟨b, hb, hb_i⟩ := ty_is_unit_wf hwf.wf_ty unit_ty
      cases b with
      | false => exact ⟨core.result.Result.Err node.NodeError.InvalidType, nodes, roots, node_len, by simp [hn, hb], fun ⟨hu', _, _, hU, _⟩ => absurd (hb_i.mpr ⟨hu', hU⟩) Bool.false_ne_true, PushErr.of_hwf hwf⟩
      | true =>
        obtain ⟨_, hU⟩ := hb_i.mp rfl
        obtain ⟨b1, hb1, hb1_i, hb1_w⟩ := ty_is_word_refines hwf.wf_ty word_ty n
        cases b1 with
        | false => exact ⟨core.result.Result.Err node.NodeError.InvalidType, nodes, roots, node_len, by simp [hn, hb, hb1], fun ⟨_, _, _, _, hW, _⟩ => absurd (hb1_i.mpr hW) Bool.false_ne_true, PushErr.of_hwf hwf⟩
        | true =>
          obtain ⟨_, hW⟩ := hb1_w rfl
          let tm : Simplicity.Term J (tyDenote uIdx) (tyDenote wIdx) := castTerm hU.symm hW.symm (.word n.val w)
          obtain ⟨r1, hr1, hrc, hri, hrihr, hra⟩ := mk_roots_for_term (jr := jr) tm word_cmr word_cmr word_cmr tu tw
            (by simp only [tm, cmr_castTerm, Simplicity.Merkle.cmr]; exact hw_cmr)
            (by simp only [tm, imr_castTerm, Simplicity.Merkle.imr]; exact hw_cmr)
            (by simp only [tm, amr_castTerm, Simplicity.Merkle.amr]; exact hw_cmr)
            (wfTy_tmr_bytes hwf.wf_ty uIdx) (wfTy_tmr_bytes hwf.wf_ty wIdx)
          set nd : node.Node := { op := node.OP_WORD, left := bit_offset, right := 0#u32, src_ty := unit_ty, tgt_ty := word_ty, aux0 := n, aux1 := 0#u32, aux2 := 0#u32 }
          obtain ⟨res, n', r', l', hst', hsp⟩ := store_node_push_refines hwf nd r1 uIdx wIdx tm
            rfl rfl rfl rfl (NodeOpWf.word (nd := nd) w hn_lt hU.symm hW.symm rfl rfl) hrc hri hrihr hra
          refine ⟨res, n', r', l', by simp [hn, hb, hb1, hr1, mk_node_eq]; exact hst', ?_⟩
          cases res with | Ok _ => exact ⟨hu, hw, hn_lt, hU.symm, hW.symm, hsp.2⟩ | Err _ => exact ⟨fun ⟨_, _, _, _, _, hc⟩ => hsp.2.1 hc, hsp.2.2⟩
  · rw [ty_tmrs_err hwf.wf_ty huw, bind_tc_ok]; exact ⟨_, _, _, _, rfl, fun ⟨hu, hw, _⟩ => huw ⟨hu, hw⟩, PushErr.of_hwf hwf⟩

-- (16) jet

theorem node_push_jet_total (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (src_ty tgt_ty jet_id : Std.U32) (jet_cmr : Array Std.U8 32#usize) :
    ∃ res nodes' roots' node_len',
      node.node_push_jet tys tmrs ty_len nodes roots node_len src_ty tgt_ty jet_id jet_cmr = ok (res, nodes', roots', node_len') ∧
      (∀ e, res = core.result.Result.Err e → nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len) :=
  total_push_of_wp (by unfold node.node_push_jet; step*; try (rcases t with ⟨_, _⟩; step*))

theorem node_push_jet_refines (ty_len node_len : Std.Usize)
    {tyDenote : Fin ty_len.val → Simplicity.Ty} {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (src_ty tgt_ty jet_id : Std.U32) (jet_cmr : Array Std.U8 32#usize)
    (j : (hsrc : src_ty.val < ty_len.val) → (htgt : tgt_ty.val < ty_len.val) → J (tyDenote ⟨src_ty.val, hsrc⟩) (tyDenote ⟨tgt_ty.val, htgt⟩))
    (hjet : ∀ (hsrc : src_ty.val < ty_len.val) (htgt : tgt_ty.val < ty_len.val), toBytesList jet_cmr = (jr.cmr (j hsrc htgt)).toBytes)
    (hjet_id : ∀ (hsrc : src_ty.val < ty_len.val) (htgt : tgt_ty.val < ty_len.val), jet_id = jetId (j hsrc htgt)) :
    ∃ res nodes' roots' node_len',
      node.node_push_jet tys tmrs ty_len nodes roots node_len src_ty tgt_ty jet_id jet_cmr = ok (res, nodes', roots', node_len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (hsrc : src_ty.val < ty_len.val) (htgt : tgt_ty.val < ty_len.val),
          PushOk jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote idx nodes' roots' node_len'
            { op := node.OP_JET, left := 0#u32, right := 0#u32, src_ty, tgt_ty, aux0 := jet_id, aux1 := 0#u32, aux2 := 0#u32 }
            ⟨src_ty.val, hsrc⟩ ⟨tgt_ty.val, htgt⟩ (.jet (j hsrc htgt))
      | core.result.Result.Err _ =>
        ¬ (src_ty.val < ty_len.val ∧ tgt_ty.val < ty_len.val ∧ HasCapacity nodes roots node_len) ∧
        PushErr jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len srcIdx tgtIdx denote nodes' roots' node_len' := by
  unfold node.node_push_jet
  by_cases hst : src_ty.val < ty_len.val ∧ tgt_ty.val < ty_len.val
  · obtain ⟨hsrc, htgt⟩ := hst; rw [ty_tmrs_ok hwf.wf_ty hsrc htgt, bind_tc_ok]
    set sIdx : Fin ty_len.val := ⟨src_ty.val, hsrc⟩; set tIdx : Fin ty_len.val := ⟨tgt_ty.val, htgt⟩
    set ta := tmrs.val[src_ty.val]'(Nat.lt_of_lt_of_le hsrc hwf.wf_ty.len_le_tmrs); set tb := tmrs.val[tgt_ty.val]'(Nat.lt_of_lt_of_le htgt hwf.wf_ty.len_le_tmrs)
    let tm : Simplicity.Term J (tyDenote sIdx) (tyDenote tIdx) := .jet (j hsrc htgt)
    obtain ⟨r1, hr1, hrc, hri, hrihr, hra⟩ := mk_roots_for_term (jr := jr) tm jet_cmr jet_cmr jet_cmr ta tb
      (hjet hsrc htgt) (hjet hsrc htgt) (hjet hsrc htgt) (wfTy_tmr_bytes hwf.wf_ty sIdx) (wfTy_tmr_bytes hwf.wf_ty tIdx)
    obtain ⟨res, n', r', l', hst', hsp⟩ := store_node_push_refines hwf
      { op := node.OP_JET, left := 0#u32, right := 0#u32, src_ty, tgt_ty, aux0 := jet_id, aux1 := 0#u32, aux2 := 0#u32 }
      r1 sIdx tIdx tm rfl rfl rfl rfl (NodeOpWf.jet (j hsrc htgt) rfl rfl rfl (hjet_id hsrc htgt)) hrc hri hrihr hra
    refine ⟨res, n', r', l', by simp [hr1, mk_node_eq]; exact hst', ?_⟩
    cases res with | Ok _ => exact ⟨hsrc, htgt, hsp.2⟩ | Err _ => exact ⟨fun ⟨_, _, hc⟩ => hsp.2.1 hc, hsp.2.2⟩
  · rw [ty_tmrs_err hwf.wf_ty hst, bind_tc_ok]; exact ⟨_, _, _, _, rfl, fun ⟨h1, h2, _⟩ => hst ⟨h1, h2⟩, PushErr.of_hwf hwf⟩

end PushCombinators

end SimplicityCore.Verification.Node
