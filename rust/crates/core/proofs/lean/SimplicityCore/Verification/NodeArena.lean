/- Node arena invariants, type-arena lookups, and storage specs for `simplicity_core::node`. -/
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
namespace Internal
end Internal
open Internal

/-! ### Type-arena structural helpers -/

theorem Internal.wfTy_tmr_bytes
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {tyLen : Nat} {tyDenote : Fin tyLen → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs tyLen tyDenote) (i : Fin tyLen) :
    toBytesList (tmrs.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_tmrs)) =
      (Simplicity.Merkle.typeRoot (tyDenote i)).toBytes := (hwf.entry_wf i).2.2.1

theorem Internal.wfTy_tmr_hash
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

theorem IsCaseSrc.unique {tys : Slice types.TyEntry} {tyLen : Nat}
    {hLen : tyLen ≤ tys.length} {idx a₁ b₁ c₁ a₂ b₂ c₂ : Std.U32}
    (h₁ : IsCaseSrc tys tyLen hLen idx a₁ b₁ c₁) (h₂ : IsCaseSrc tys tyLen hLen idx a₂ b₂ c₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  rcases h₁ with ⟨ab₁, hp₁, hs₁⟩; rcases h₂ with ⟨ab₂, hp₂, hs₂⟩
  obtain ⟨rfl, rfl⟩ := hp₁.unique hp₂; obtain ⟨rfl, rfl⟩ := hs₁.unique hs₂; exact ⟨rfl, rfl, rfl⟩

theorem IsCaseSrc.denote {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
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

theorem Internal.ty_tmrs_eq (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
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

theorem Internal.ty_tmrs_ok {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs ty_len.val tyDenote) {x y : Std.U32} (hx : x.val < ty_len.val) (hy : y.val < ty_len.val) :
    node.ty_tmrs tys tmrs ty_len x y =
      ok (core.result.Result.Ok
        (tmrs.val[x.val]'(Nat.lt_of_lt_of_le hx hwf.len_le_tmrs),
         tmrs.val[y.val]'(Nat.lt_of_lt_of_le hy hwf.len_le_tmrs))) := by
  rw [ty_tmrs_eq, dif_neg (by have := hwf.len_le_tys; have := hwf.len_le_tmrs; omega), dif_neg (by omega)]

theorem Internal.ty_tmrs_total (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (ty_len : Std.Usize) (x y : Std.U32) :
    ∃ res, node.ty_tmrs tys tmrs ty_len x y = ok res := by
  rw [ty_tmrs_eq]; repeat (first | exact ⟨_, rfl⟩ | split)

theorem Internal.tmrs_abcd_total (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (ty_len : Std.Usize) (a b c d p : Std.U32) :
    ∃ res, node.tmrs_abcd tys tmrs ty_len a b c d p = ok res := by
  unfold node.tmrs_abcd
  obtain ⟨r, hr⟩ := ty_tmrs_total tys tmrs ty_len a b; rw [hr, bind_tc_ok]
  cases r with | Err _ => exact ⟨_, rfl⟩ | Ok _ =>
    obtain ⟨r1, hr1⟩ := ty_tmrs_total tys tmrs ty_len c d; simp only [hr1, bind_tc_ok]
    cases r1 with | Err _ => exact ⟨_, rfl⟩ | Ok _ =>
      obtain ⟨r2, hr2⟩ := ty_tmrs_total tys tmrs ty_len p p; simp only [hr2, bind_tc_ok]
      cases r2 <;> exact ⟨_, rfl⟩

theorem Internal.tmrs_abcd_ok {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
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

theorem Internal.ty_expect_prod_total (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx left right : Std.U32) :
    ∃ res, node.ty_expect_prod tys ty_len idx left right = ok res := by
  unfold node.ty_expect_prod
  obtain ⟨r, hr⟩ := ty_split_total tys ty_len idx types.TY_PROD node.NodeError.TypeMismatch
  rw [hr, bind_tc_ok]; cases r with
  | Err _ => exact ⟨_, rfl⟩
  | Ok p => simp only [uncurry]; split <;> first | exact ⟨_, rfl⟩ | split <;> exact ⟨_, rfl⟩

theorem Internal.ty_expect_prod_wf {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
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

theorem Internal.ty_case_split_total (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx : Std.U32) :
    ∃ res, node.ty_case_split tys ty_len idx = ok res := by
  unfold node.ty_case_split
  obtain ⟨r, hr⟩ := ty_split_total tys ty_len idx types.TY_PROD node.NodeError.InvalidType; rw [hr, bind_tc_ok]
  cases r with
  | Err _ => exact ⟨_, rfl⟩
  | Ok p =>
    dsimp only [uncurry]
    obtain ⟨r1, hr1⟩ := ty_split_total tys ty_len p.1 types.TY_SUM node.NodeError.InvalidType
    rw [hr1, bind_tc_ok]; cases r1 <;> exact ⟨_, rfl⟩

theorem Internal.ty_case_split_wf {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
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
        · rw [dif_pos hc, bind_tc_ok, WP.spec_ok]
          refine ⟨by simp, fun hw => ?_⟩
          exfalso; have := hinv.mp hw; rw [hs] at this; rcases this with ⟨h, _⟩; omega
        · rw [dif_neg hc, bind_tc_ok]; have hlt' : curK.val < ty_len.val := by omega
          set e := tys.val[curK.val]'(Nat.lt_of_lt_of_le hlt' hwf.len_le_tys)
          by_cases htag : e.tag = types.TY_PROD
          · by_cases hlr : e.left = e.right
            · obtain ⟨i1, hi1, hi1v⟩ := u32_succ_of_lt hlt
              simp only [htag, hlr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                hi1, bind_tc_ok, WP.spec_ok]
              refine ⟨⟨by omega, hinv.trans ?_⟩, by omega⟩
              rw [hs, show n.val - i1.val = n.val - iK.val - 1 by omega]
              exact ⟨fun ⟨_, _, _, h⟩ => by rw [← hlr]; exact h,
                fun h => ⟨hlt', htag, hlr, by rw [hlr]; exact h⟩⟩
            · simp only [htag, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                bne_iff_ne, ne_eq, hlr, not_false_eq_true, WP.spec_ok]
              refine ⟨by simp, fun hw => ?_⟩
              exfalso; have := hinv.mp hw; rw [hs] at this; rcases this with ⟨_, _, h', _⟩
              exact hlr h'
          · simp only [bne_iff_ne, ne_eq, htag, not_false_eq_true, ↓reduceIte, WP.spec_ok]
            refine ⟨by simp, fun hw => ?_⟩
            exfalso; have := hinv.mp hw; rw [hs] at this; rcases this with ⟨_, h', _⟩
            exact htag h'
      · have hz : n.val - iK.val = 0 := by simp at hlt; omega
        simp only [hlt, ↓reduceIte]
        obtain ⟨r, hr, hrs⟩ := ty_split_wf hwf curK types.TY_SUM node.NodeError.InvalidType
        rw [hr, bind_tc_ok]
        cases r with
        | Err _ =>
          rw [WP.spec_ok]
          refine ⟨by simp, fun hw => ?_⟩
          exfalso; have := hinv.mp hw; rw [hz] at this; rcases this with ⟨h, ht, _⟩
          exact hrs _ _ ⟨h, ht, rfl, rfl⟩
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

theorem Internal.child_eq (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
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

theorem Internal.child_total (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (node_len : Std.Usize) (idx : Std.U32) : ∃ res, node.child nodes roots node_len idx = ok res := by
  rw [child_eq]; repeat (first | exact ⟨_, rfl⟩ | split)

theorem Internal.mk_node_eq (op left right src_ty tgt_ty aux0 : Std.U32) :
    node.mk_node op left right src_ty tgt_ty aux0 =
      ok { op, left, right, src_ty, tgt_ty, aux0, aux1 := 0#u32, aux2 := 0#u32 } := rfl

theorem Internal.mk_roots_spec (cmr imr amr a b : Array Std.U8 32#usize) :
    ∃ r, node.mk_roots cmr imr amr a b = ok r ∧
      r.cmr = cmr ∧ r.imr = imr ∧ r.amr = amr ∧
      toBytesList r.ihr = (Simplicity.Merkle.ihrFinalize (bytesToHash256 imr) (bytesToHash256 a) (bytesToHash256 b)).toBytes := by
  unfold node.mk_roots; obtain ⟨ihr, hihr, hb⟩ := ihr_finalize_refines imr a b
  exact ⟨{ cmr, imr, ihr, amr }, by simp [hihr], rfl, rfl, rfl, hb⟩

theorem Internal.mk_roots_for_term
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
  refine ⟨r, hr, hrc ▸ hcmr, hri ▸ himr, ?_, hra ▸ hamr⟩
  rw [hrihr, bytesToHash256_of_toBytesList himr, bytesToHash256_of_toBytesList ha,
    bytesToHash256_of_toBytesList hb]
  rfl

/-- Whether the node arena has a free `u32`-addressable slot at `node_len`. -/
abbrev HasCapacity (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize) : Prop :=
  node_len.val < nodes.length ∧ node_len.val < roots.length ∧ node_len.val ≤ U32.max

theorem Internal.store_node_spec (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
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

section CastTerm
variable {J : Simplicity.Ty → Simplicity.Ty → Type}
    (jr : Simplicity.Merkle.JetRoot J) {A A' B B' : Simplicity.Ty}
    (hA : A = A') (hB : B = B') (t : Simplicity.Term J A B)

@[simp] theorem castTerm_heq :
    HEq (castTerm hA hB t) t := by subst hA hB; rfl
@[simp] theorem cmr_castTerm :
    Simplicity.Merkle.cmr jr (castTerm hA hB t) = Simplicity.Merkle.cmr jr t := by subst hA hB; rfl
@[simp] theorem imr_castTerm :
    Simplicity.Merkle.imr jr (castTerm hA hB t) = Simplicity.Merkle.imr jr t := by subst hA hB; rfl
@[simp] theorem ihr_castTerm :
    Simplicity.Merkle.ihr jr (castTerm hA hB t) = Simplicity.Merkle.ihr jr t := by subst hA hB; rfl
@[simp] theorem amr_castTerm :
    Simplicity.Merkle.amr jr (castTerm hA hB t) = Simplicity.Merkle.amr jr t := by subst hA hB; rfl

end CastTerm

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

/-- Per-combinator well-formedness relating one arena row `nd` to its `Simplicity.Term`. -/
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

/-- Well-formedness invariant for the flat node/root arena against `WfTyArena` and `Simplicity.Term`. -/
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

section NodeArena
variable
    {J : Simplicity.Ty → Simplicity.Ty → Type} {jr : Simplicity.Merkle.JetRoot J}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {tyLen : Nat} {tyDenote : Fin tyLen → Simplicity.Ty}
    {nodes nodes' : Slice node.Node} {roots roots' : Slice node.NodeRoots}
    {nodeLen : Nat} {srcIdx tgtIdx : Fin nodeLen → Fin tyLen}
    {denote : (i : Fin nodeLen) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}

theorem WfNodeArena.of_prefix_eq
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
    (hwf : WfNodeArena jr jetId tys tmrs tyLen tyDenote nodes roots nodeLen srcIdx tgtIdx denote) (i : Fin nodeLen) :
    (nodes.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_nodes)).src_ty.val < tyLen := by
  rw [(hwf.entry_wf i).1]; exact (srcIdx i).isLt

theorem WfNodeArena.tgt_ty_lt
    (hwf : WfNodeArena jr jetId tys tmrs tyLen tyDenote nodes roots nodeLen srcIdx tgtIdx denote) (i : Fin nodeLen) :
    (nodes.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_nodes)).tgt_ty.val < tyLen := by
  rw [(hwf.entry_wf i).2.1]; exact (tgtIdx i).isLt

theorem WfNodeArena.child_roots_hash
    (hwf : WfNodeArena jr jetId tys tmrs tyLen tyDenote nodes roots nodeLen srcIdx tgtIdx denote) (i : Fin nodeLen) :
    let rt := roots.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_roots)
    bytesToHash256 rt.cmr = Simplicity.Merkle.cmr jr (denote i) ∧
    bytesToHash256 rt.imr = Simplicity.Merkle.imr jr (denote i) ∧
    bytesToHash256 rt.ihr = Simplicity.Merkle.ihr jr (denote i) ∧
    bytesToHash256 rt.amr = Simplicity.Merkle.amr jr (denote i) :=
  let h := (hwf.entry_wf i).2.2.2.2.2
  ⟨bytesToHash256_of_toBytesList h.1, bytesToHash256_of_toBytesList h.2.1,
   bytesToHash256_of_toBytesList h.2.2.1, bytesToHash256_of_toBytesList h.2.2.2⟩

end NodeArena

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

theorem Internal.store_node_push_refines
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
    have hwf' : WfNodeArena jr jetId tys tmrs tyLen tyDenote
        (nodes.set node_len nd) (roots.set node_len r) node_len'.val srcIdx' tgtIdx' denote' := by
      refine ⟨hwf.wf_ty, hle_n', hle_r', fun i => ?_⟩
      by_cases hi : i.val < node_len.val
      · have hnd_eq : (nodes.set node_len nd).val[i.val]'(Nat.lt_of_lt_of_le i.isLt hle_n') =
            nodes.val[i.val]'(Nat.lt_of_lt_of_le hi hwf.len_le_nodes) := by
          simp [Slice.set_val_eq, show node_len.val ≠ i.val by omega]
        have hrt_eq : (roots.set node_len r).val[i.val]'(Nat.lt_of_lt_of_le i.isLt hle_r') =
            roots.val[i.val]'(Nat.lt_of_lt_of_le hi hwf.len_le_roots) := by
          simp [Slice.set_val_eq, show node_len.val ≠ i.val by omega]
        have hp := hwf.entry_wf ⟨i.val, hi⟩; dsimp only at hp
        have hcSrc := childIdx_heq (i₁ := i.val) (i₂ := i.val) rfl
          (fun k hk => srcIdx ⟨k, Nat.lt_trans hk hi⟩)
          (fun k hk => srcIdx' ⟨k, Nat.lt_trans hk i.isLt⟩)
          (fun k hk _ => by simp [srcIdx', Nat.lt_trans hk hi])
        have hcTgt := childIdx_heq (i₁ := i.val) (i₂ := i.val) rfl
          (fun k hk => tgtIdx ⟨k, Nat.lt_trans hk hi⟩)
          (fun k hk => tgtIdx' ⟨k, Nat.lt_trans hk i.isLt⟩)
          (fun k hk _ => by simp [tgtIdx', Nat.lt_trans hk hi])
        have hcTerm := childTerm_heq rfl hcSrc hcTgt
          (fun k hk => denote ⟨k, Nat.lt_trans hk hi⟩)
          (fun k hk => denote' ⟨k, Nat.lt_trans hk i.isLt⟩)
          (fun k hk _ => by
            simp only [denote', Nat.lt_trans hk hi, ↓reduceDIte]
            exact (castTerm_heq _ _ _).symm)
        dsimp only
        refine ⟨by rw [hnd_eq]; simp [srcIdx', hi, hp.1], by rw [hnd_eq]; simp [tgtIdx', hi, hp.2.1],
          by rw [hnd_eq]; exact hp.2.2.1, by rw [hnd_eq]; exact hp.2.2.2.1,
          NodeOpWf.congr rfl hcSrc hcTgt hcTerm hnd_eq.symm
            (by simp [srcIdx', hi]) (by simp [tgtIdx', hi])
            (by simp only [denote', hi, ↓reduceDIte]; exact (castTerm_heq _ _ _).symm)
            hp.2.2.2.2.1,
          by rw [hrt_eq]; simp [denote', hi, hp.2.2.2.2.2.1],
          by rw [hrt_eq]; simp [denote', hi, hp.2.2.2.2.2.2.1],
          by rw [hrt_eq]; simp [denote', hi, hp.2.2.2.2.2.2.2.1],
          by rw [hrt_eq]; simp [denote', hi, hp.2.2.2.2.2.2.2.2]⟩
      · have hie : i.val = node_len.val := by omega
        have hnd_eq : (nodes.set node_len nd).val[i.val]'(Nat.lt_of_lt_of_le i.isLt hle_n') = nd := by
          simp [Slice.set_val_eq, hie]
        have hrt_eq : (roots.set node_len r).val[i.val]'(Nat.lt_of_lt_of_le i.isLt hle_r') = r := by
          simp [Slice.set_val_eq, hie]
        have hcSrc := childIdx_heq hie.symm (fun k hk => srcIdx ⟨k, hk⟩)
          (fun k hk => srcIdx' ⟨k, Nat.lt_trans hk i.isLt⟩) (fun k hk _ => by simp [srcIdx', hk])
        have hcTgt := childIdx_heq hie.symm (fun k hk => tgtIdx ⟨k, hk⟩)
          (fun k hk => tgtIdx' ⟨k, Nat.lt_trans hk i.isLt⟩) (fun k hk _ => by simp [tgtIdx', hk])
        have hcTerm := childTerm_heq hie.symm hcSrc hcTgt (fun k hk => denote ⟨k, hk⟩)
          (fun k hk => denote' ⟨k, Nat.lt_trans hk i.isLt⟩)
          (fun k hk _ => by simp only [denote', hk, ↓reduceDIte]; exact (castTerm_heq _ _ _).symm)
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


end SimplicityCore.Verification.Node
