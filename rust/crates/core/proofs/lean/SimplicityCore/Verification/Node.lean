/- Total-correctness refinement proofs for `simplicity_core::node`
against the pure-kernel specifications `Simplicity.Ty`, `Simplicity.Term`,
and `Simplicity.Merkle`.

Defines the well-formed DAG node-arena invariant `WfNodeArena` (tracking
type-arena indices, topological child ordering, structural combinator tags,
and all four Merkle roots CMR/IMR/IHR/AMR) and proves unconditional
panic-freedom and exact functional refinement for `ty_is_word` and all 16
public `node_push_*` constructors. -/
import SimplicityCore.Extraction
import SimplicityCore.Spec.Ty
import SimplicityCore.Spec.Term
import SimplicityCore.Spec.MerkleRoot
import SimplicityCore.Verification.Merkle
import SimplicityCore.Verification.Types

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Sha256
open SimplicityCore.Verification.Merkle
open SimplicityCore.Verification.Types

namespace SimplicityCore.Verification.Node

open simplicity_core

/-! ### Extracted constant facts -/

private theorem ty_unit_val : types.TY_UNIT.val = 0 := by unfold types.TY_UNIT; decide
private theorem ty_sum_val : types.TY_SUM.val = 1 := by unfold types.TY_SUM; decide
private theorem ty_prod_val : types.TY_PROD.val = 2 := by unfold types.TY_PROD; decide
private theorem u32_max_val : core.num.U32.MAX.val = 4294967295 := by
  unfold core.num.U32.MAX; decide
private theorem u32_max_eq : U32.max = 4294967295 := by simp [U32.max, U32.numBits]

private theorem ty_unit_ne_sum : types.TY_UNIT ≠ types.TY_SUM := by
  intro h; have := congrArg UScalar.val h; rw [ty_unit_val, ty_sum_val] at this; omega

private theorem ty_unit_ne_prod : types.TY_UNIT ≠ types.TY_PROD := by
  intro h; have := congrArg UScalar.val h; rw [ty_unit_val, ty_prod_val] at this; omega

private theorem ty_sum_ne_prod : types.TY_SUM ≠ types.TY_PROD := by
  intro h; have := congrArg UScalar.val h; rw [ty_sum_val, ty_prod_val] at this; omega

private theorem slice_len_ok {α : Type} (s : Slice α) :
    core.slice.Slice.len s = ok (Slice.len s) := rfl

/-! ### Type-arena structural helpers -/

private theorem wfTy_tmr_bytes
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {tyLen : Nat} {tyDenote : Fin tyLen → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs tyLen tyDenote) (i : Fin tyLen) :
    toBytesList (tmrs.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_tmrs)) =
      (Simplicity.Merkle.typeRoot (tyDenote i)).toBytes :=
  (hwf.entry_wf i).2.2.1

private theorem wfTy_tmr_hash
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {tyLen : Nat} {tyDenote : Fin tyLen → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs tyLen tyDenote) (i : Fin tyLen) :
    bytesToHash256 (tmrs.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_tmrs)) =
      Simplicity.Merkle.typeRoot (tyDenote i) :=
  bytesToHash256_of_toBytesList (wfTy_tmr_bytes hwf i)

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

private theorem wfTy_tag_of_unit
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {tyLen : Nat} {tyDenote : Fin tyLen → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs tyLen tyDenote) (i : Fin tyLen)
    (hu : tyDenote i = .unit) :
    (tys.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_tys)).tag = types.TY_UNIT := by
  rcases (hwf.entry_wf i).2.2.2 with ⟨ht, _⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hp⟩
  · exact ht
  · rw [hu] at hs; cases hs
  · rw [hu] at hp; cases hp

private theorem wfTy_sum_of_tag
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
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

private theorem wfTy_prod_of_tag
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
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

/-- `tys[idx]` is a live type-arena entry with tag `tag` and children `(l, r)`. -/
def IsTyTag (tys : Slice types.TyEntry) (tyLen : Nat) (hLen : tyLen ≤ tys.length)
    (idx tag l r : Std.U32) : Prop :=
  ∃ (h : idx.val < tyLen),
    let e := tys.val[idx.val]'(Nat.lt_of_lt_of_le h hLen)
    e.tag = tag ∧ e.left = l ∧ e.right = r

/-- `tys[idx]` is a live `(A + B) × C` entry decomposed into `(a, b, c)`. -/
def IsCaseSrc (tys : Slice types.TyEntry) (tyLen : Nat) (hLen : tyLen ≤ tys.length)
    (idx a b c : Std.U32) : Prop :=
  ∃ ab, IsTyTag tys tyLen hLen idx types.TY_PROD ab c ∧
        IsTyTag tys tyLen hLen ab types.TY_SUM a b

/-- Exact structural predicate checked by `node::ty_is_word`: `n` nested
self-shared products over a sum of two units. -/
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

private theorem IsTyTag.unique {tys : Slice types.TyEntry} {tyLen : Nat}
    {hLen : tyLen ≤ tys.length} {idx tag l₁ r₁ l₂ r₂ : Std.U32}
    (h₁ : IsTyTag tys tyLen hLen idx tag l₁ r₁)
    (h₂ : IsTyTag tys tyLen hLen idx tag l₂ r₂) :
    l₁ = l₂ ∧ r₁ = r₂ := by
  rcases h₁ with ⟨_, _, hl₁, hr₁⟩
  rcases h₂ with ⟨_, _, hl₂, hr₂⟩
  exact ⟨hl₁.symm.trans hl₂, hr₁.symm.trans hr₂⟩

private theorem IsCaseSrc.unique {tys : Slice types.TyEntry} {tyLen : Nat}
    {hLen : tyLen ≤ tys.length} {idx a₁ b₁ c₁ a₂ b₂ c₂ : Std.U32}
    (h₁ : IsCaseSrc tys tyLen hLen idx a₁ b₁ c₁)
    (h₂ : IsCaseSrc tys tyLen hLen idx a₂ b₂ c₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  rcases h₁ with ⟨ab₁, hp₁, hs₁⟩
  rcases h₂ with ⟨ab₂, hp₂, hs₂⟩
  obtain ⟨rfl, rfl⟩ := hp₁.unique hp₂
  obtain ⟨rfl, rfl⟩ := hs₁.unique hs₂
  exact ⟨rfl, rfl, rfl⟩

private theorem IsTyTag.sum_denote {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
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

private theorem IsTyTag.prod_denote {tys : Slice types.TyEntry}
    {tmrs : Slice (Array Std.U8 32#usize)}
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

private theorem IsCaseSrc.denote {tys : Slice types.TyEntry}
    {tmrs : Slice (Array Std.U8 32#usize)}
    {tyLen : Nat} {tyDenote : Fin tyLen → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs tyLen tyDenote) {idx a b c : Std.U32}
    (h : IsCaseSrc tys tyLen hwf.len_le_tys idx a b c) :
    ∃ (hidx : idx.val < tyLen) (ha : a.val < tyLen) (hb : b.val < tyLen) (hc : c.val < tyLen),
      tyDenote ⟨idx.val, hidx⟩ =
        .prod (.sum (tyDenote ⟨a.val, ha⟩) (tyDenote ⟨b.val, hb⟩)) (tyDenote ⟨c.val, hc⟩) := by
  rcases h with ⟨ab, hprod, hsum⟩
  obtain ⟨hidx, hab, hc, hp⟩ := hprod.prod_denote hwf
  obtain ⟨_, ha, hb, hs⟩ := hsum.sum_denote hwf
  exact ⟨hidx, ha, hb, hc, by rw [hp, hs]⟩

/-- Pure structural induction (zero cryptographic assumptions): if `TyIsWord`
holds in a well-formed type arena, `idx` denotes `Simplicity.Ty.word n`. -/
theorem TyIsWord.denote_eq {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {tyLen : Nat} {tyDenote : Fin tyLen → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs tyLen tyDenote) :
    ∀ (n : Nat) (idx : Std.U32),
      TyIsWord tys tyLen hwf.len_le_tys idx n →
      ∃ (hidx : idx.val < tyLen), tyDenote ⟨idx.val, hidx⟩ = Simplicity.Ty.word n
  | 0, idx, ⟨hidx, htag, hl, hr, hlu, hru⟩ => by
      obtain ⟨_, _, hsum⟩ := wfTy_sum_of_tag hwf ⟨idx.val, hidx⟩ htag
      have hdl := wfTy_unit_of_tag hwf ⟨_, hl⟩ hlu
      have hdr := wfTy_unit_of_tag hwf ⟨_, hr⟩ hru
      exact ⟨hidx, by simp [hsum, hdl, hdr, Simplicity.Ty.word, Simplicity.Ty.two]⟩
  | n + 1, idx, ⟨hidx, htag, heq, hrec⟩ => by
      obtain ⟨_, _, hprod⟩ := wfTy_prod_of_tag hwf ⟨idx.val, hidx⟩ htag
      obtain ⟨hl, hden⟩ := TyIsWord.denote_eq hwf n _ hrec
      refine ⟨hidx, ?_⟩
      dsimp only at hprod hden heq
      simp only [hprod, Simplicity.Ty.word, ← heq, hden]

/-! ### Extracted helper specifications (total & well-formed) -/

private theorem ty_entry_eq
    (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx : Std.U32) :
    node.ty_entry tys ty_len idx =
      if hlen : ty_len.val > tys.length then
        ok (core.result.Result.Err node.NodeError.OutOfBounds)
      else if hidx : idx.val ≥ ty_len.val then
        ok (core.result.Result.Err node.NodeError.InvalidType)
      else
        ok (core.result.Result.Ok
          (tys.val[idx.val]'(by simp only [Slice.length] at hlen; omega))) := by
  unfold node.ty_entry
  simp only [lift, slice_len_ok, bind_tc_ok]
  have hcast : (UScalar.cast .Usize idx).val = idx.val := U32.cast_Usize_val_eq idx
  by_cases hlen : ty_len.val > tys.length
  · have hcond : ty_len > Slice.len tys := by simpa [Slice.len_val] using hlen
    simp [hlen, hcond]
  · have hcond : ¬ (ty_len > Slice.len tys) := by simpa [Slice.len_val] using hlen
    simp only [hlen, hcond, ↓reduceDIte, ↓reduceIte]
    by_cases hidx : idx.val ≥ ty_len.val
    · have hge : UScalar.cast .Usize idx ≥ ty_len := by
        show ty_len.val ≤ (UScalar.cast .Usize idx).val; omega
      simp [hidx, hge]
    · have hlt : ¬ (UScalar.cast .Usize idx ≥ ty_len) := by
        show ¬ (ty_len.val ≤ (UScalar.cast .Usize idx).val); omega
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

private theorem ty_tmrs_eq
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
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
  simp only [lift, slice_len_ok, bind_tc_ok]
  have hx : (UScalar.cast .Usize x).val = x.val := U32.cast_Usize_val_eq x
  have hy : (UScalar.cast .Usize y).val = y.val := U32.cast_Usize_val_eq y
  by_cases h1 : ty_len.val > tys.length
  · have hc1 : ty_len > Slice.len tys := by simpa [Slice.len_val] using h1
    simp [h1, hc1]
  · have hc1 : ¬ (ty_len > Slice.len tys) := by simpa [Slice.len_val] using h1
    simp only [hc1, ↓reduceIte]
    by_cases h2 : ty_len.val > tmrs.length
    · have hc2 : ty_len > Slice.len tmrs := by simpa [Slice.len_val] using h2
      simp [h2, hc2]
    · have hc2 : ¬ (ty_len > Slice.len tmrs) := by simpa [Slice.len_val] using h2
      have hnotlen : ¬ (ty_len.val > tys.length ∨ ty_len.val > tmrs.length) := by omega
      simp only [hc2, hnotlen, ↓reduceDIte, ↓reduceIte]
      by_cases hx_ge : x.val ≥ ty_len.val
      · have hcx : UScalar.cast .Usize x ≥ ty_len := by
          show ty_len.val ≤ (UScalar.cast .Usize x).val; omega
        simp [hx_ge, hcx]
      · have hcx : ¬ (UScalar.cast .Usize x ≥ ty_len) := by
          show ¬ (ty_len.val ≤ (UScalar.cast .Usize x).val); omega
        simp only [hcx, ↓reduceIte]
        by_cases hy_ge : y.val ≥ ty_len.val
        · have hcy : UScalar.cast .Usize y ≥ ty_len := by
            show ty_len.val ≤ (UScalar.cast .Usize y).val; omega
          simp [hy_ge, hcy]
        · have hcy : ¬ (UScalar.cast .Usize y ≥ ty_len) := by
            show ¬ (ty_len.val ≤ (UScalar.cast .Usize y).val); omega
          have hnotidx : ¬ (x.val ≥ ty_len.val ∨ y.val ≥ ty_len.val) := by omega
          have hcx2 : ¬ (UScalar.cast .Usize x ≥ Slice.len tmrs) := by
            show ¬ ((Slice.len tmrs).val ≤ (UScalar.cast .Usize x).val)
            rw [Slice.len_val]; omega
          have hcy2 : ¬ (UScalar.cast .Usize y ≥ Slice.len tmrs) := by
            show ¬ ((Slice.len tmrs).val ≤ (UScalar.cast .Usize y).val)
            rw [Slice.len_val]; omega
          simp only [hcy, hnotidx, hcx2, hcy2, ↓reduceDIte, ↓reduceIte]
          have hx_lt : x.val < tmrs.val.length := by simp only [Slice.length] at h2; omega
          have hy_lt : y.val < tmrs.val.length := by simp only [Slice.length] at h2; omega
          have hgetx : Slice.index_usize tmrs (UScalar.cast .Usize x) =
              ok (tmrs.val[x.val]'hx_lt) := by
            simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hx,
              List.getElem?_eq_getElem hx_lt]
          have hgety : Slice.index_usize tmrs (UScalar.cast .Usize y) =
              ok (tmrs.val[y.val]'hy_lt) := by
            simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hy,
              List.getElem?_eq_getElem hy_lt]
          simp [hgetx, hgety]

private theorem ty_tmrs_ok
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs ty_len.val tyDenote)
    {x y : Std.U32} (hx : x.val < ty_len.val) (hy : y.val < ty_len.val) :
    node.ty_tmrs tys tmrs ty_len x y =
      ok (core.result.Result.Ok
        (tmrs.val[x.val]'(Nat.lt_of_lt_of_le hx hwf.len_le_tmrs),
         tmrs.val[y.val]'(Nat.lt_of_lt_of_le hy hwf.len_le_tmrs))) := by
  rw [ty_tmrs_eq, dif_neg (by have := hwf.len_le_tys; have := hwf.len_le_tmrs; omega),
      dif_neg (by omega)]

private theorem ty_tmrs_total
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (ty_len : Std.Usize) (x y : Std.U32) :
    ∃ res, node.ty_tmrs tys tmrs ty_len x y = ok res := by
  rw [ty_tmrs_eq]; split <;> [exact ⟨_, rfl⟩; (split <;> exact ⟨_, rfl⟩)]

private theorem tmrs_abcd_total
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (ty_len : Std.Usize) (a b c d p : Std.U32) :
    ∃ res, node.tmrs_abcd tys tmrs ty_len a b c d p = ok res := by
  unfold node.tmrs_abcd
  obtain ⟨r, hr⟩ := ty_tmrs_total tys tmrs ty_len a b
  rw [hr, bind_tc_ok]; cases r with
  | Err _ => exact ⟨_, rfl⟩
  | Ok ab =>
    rcases ab with ⟨ta, tb⟩
    obtain ⟨r1, hr1⟩ := ty_tmrs_total tys tmrs ty_len c d
    simp only [hr1, bind_tc_ok]
    cases r1 with
    | Err _ => exact ⟨_, rfl⟩
    | Ok cd =>
      rcases cd with ⟨tc, td⟩
      obtain ⟨r2, hr2⟩ := ty_tmrs_total tys tmrs ty_len p p
      simp only [hr2, bind_tc_ok]
      cases r2 with
      | Err _ => exact ⟨_, rfl⟩
      | Ok pp => rcases pp with ⟨tp, _⟩; exact ⟨_, rfl⟩

private theorem tmrs_abcd_ok
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs ty_len.val tyDenote)
    {a b c d p : Std.U32}
    (ha : a.val < ty_len.val) (hb : b.val < ty_len.val)
    (hc : c.val < ty_len.val) (hd : d.val < ty_len.val)
    (hp : p.val < ty_len.val) :
    node.tmrs_abcd tys tmrs ty_len a b c d p =
      ok (core.result.Result.Ok
        (tmrs.val[a.val]'(Nat.lt_of_lt_of_le ha hwf.len_le_tmrs),
         tmrs.val[b.val]'(Nat.lt_of_lt_of_le hb hwf.len_le_tmrs),
         tmrs.val[c.val]'(Nat.lt_of_lt_of_le hc hwf.len_le_tmrs),
         tmrs.val[d.val]'(Nat.lt_of_lt_of_le hd hwf.len_le_tmrs),
         tmrs.val[p.val]'(Nat.lt_of_lt_of_le hp hwf.len_le_tmrs))) := by
  unfold node.tmrs_abcd
  simp [ty_tmrs_ok hwf ha hb, ty_tmrs_ok hwf hc hd, ty_tmrs_ok hwf hp hp]

private theorem ty_split_total
    (tys : Slice types.TyEntry) (ty_len : Std.Usize)
    (idx tag : Std.U32) (err : node.NodeError) :
    ∃ res, node.ty_split tys ty_len idx tag err = ok res := by
  unfold node.ty_split
  rw [ty_entry_eq]
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · simp only [bind_tc_ok]; split <;> exact ⟨_, rfl⟩

private theorem ty_split_wf
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs ty_len.val tyDenote)
    (idx tag : Std.U32) (err : node.NodeError) :
    ∃ res, node.ty_split tys ty_len idx tag err = ok res ∧
      match res with
      | core.result.Result.Ok (l, r) =>
          IsTyTag tys ty_len.val hwf.len_le_tys idx tag l r
      | core.result.Result.Err _ =>
          ∀ l r, ¬ IsTyTag tys ty_len.val hwf.len_le_tys idx tag l r := by
  unfold node.ty_split
  rw [ty_entry_eq, dif_neg (Nat.not_lt_of_ge hwf.len_le_tys)]
  by_cases hidx : idx.val ≥ ty_len.val
  · rw [dif_pos hidx, bind_tc_ok]
    exact ⟨core.result.Result.Err node.NodeError.InvalidType, rfl,
      fun _ _ ⟨h, _⟩ => by omega⟩
  · rw [dif_neg hidx, bind_tc_ok]
    have hlt : idx.val < ty_len.val := by omega
    set e := tys.val[idx.val]'(Nat.lt_of_lt_of_le hlt hwf.len_le_tys)
    by_cases ht : e.tag = tag
    · refine ⟨core.result.Result.Ok (e.left, e.right), by simp [ht], ⟨hlt, ht, rfl, rfl⟩⟩
    · refine ⟨core.result.Result.Err err, by simp [ht], fun _ _ ⟨_, ht', _, _⟩ => ht ht'⟩

private theorem ty_expect_prod_total
    (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx left right : Std.U32) :
    ∃ res, node.ty_expect_prod tys ty_len idx left right = ok res := by
  unfold node.ty_expect_prod
  obtain ⟨r, hr⟩ := ty_split_total tys ty_len idx types.TY_PROD node.NodeError.TypeMismatch
  rw [hr, bind_tc_ok]
  cases r with
  | Err _ => exact ⟨_, rfl⟩
  | Ok p =>
    rcases p with ⟨l, r1⟩
    by_cases hl : l = left
    · by_cases hr' : r1 = right
      · exact ⟨core.result.Result.Ok (), by simp [hl, hr']⟩
      · exact ⟨core.result.Result.Err node.NodeError.TypeMismatch, by simp [hl, hr']⟩
    · exact ⟨core.result.Result.Err node.NodeError.TypeMismatch, by simp [hl]⟩

private theorem ty_expect_prod_wf
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs ty_len.val tyDenote)
    (idx left right : Std.U32) :
    ∃ res, node.ty_expect_prod tys ty_len idx left right = ok res ∧
      match res with
      | core.result.Result.Ok () =>
          IsTyTag tys ty_len.val hwf.len_le_tys idx types.TY_PROD left right
      | core.result.Result.Err _ =>
          ¬ IsTyTag tys ty_len.val hwf.len_le_tys idx types.TY_PROD left right := by
  unfold node.ty_expect_prod
  obtain ⟨r, hr, hr_spec⟩ :=
    ty_split_wf hwf idx types.TY_PROD node.NodeError.TypeMismatch
  rw [hr, bind_tc_ok]
  cases r with
  | Err e =>
    exact ⟨core.result.Result.Err e, rfl, hr_spec left right⟩
  | Ok p =>
    rcases p with ⟨l, r1⟩
    by_cases hl : l = left
    · by_cases hr' : r1 = right
      · subst hl hr'
        exact ⟨core.result.Result.Ok (), by simp, hr_spec⟩
      · refine ⟨core.result.Result.Err node.NodeError.TypeMismatch, by simp [hl, hr'], ?_⟩
        intro htag; exact hr' (hr_spec.unique htag).2
    · refine ⟨core.result.Result.Err node.NodeError.TypeMismatch, by simp [hl], ?_⟩
      intro htag; exact hl (hr_spec.unique htag).1

private theorem ty_case_split_total
    (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx : Std.U32) :
    ∃ res, node.ty_case_split tys ty_len idx = ok res := by
  unfold node.ty_case_split
  obtain ⟨r, hr⟩ := ty_split_total tys ty_len idx types.TY_PROD node.NodeError.InvalidType
  rw [hr, bind_tc_ok]
  cases r with
  | Err _ => exact ⟨_, rfl⟩
  | Ok p =>
    rcases p with ⟨ab, c⟩
    obtain ⟨r1, hr1⟩ := ty_split_total tys ty_len ab types.TY_SUM node.NodeError.InvalidType
    cases r1 with
    | Err e => exact ⟨core.result.Result.Err e, by simp [hr1]⟩
    | Ok q => rcases q with ⟨a, b⟩; exact ⟨core.result.Result.Ok (a, b, c), by simp [hr1]⟩

private theorem ty_case_split_wf
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs ty_len.val tyDenote)
    (idx : Std.U32) :
    ∃ res, node.ty_case_split tys ty_len idx = ok res ∧
      match res with
      | core.result.Result.Ok (a, b, c) =>
          IsCaseSrc tys ty_len.val hwf.len_le_tys idx a b c
      | core.result.Result.Err _ =>
          ∀ a b c, ¬ IsCaseSrc tys ty_len.val hwf.len_le_tys idx a b c := by
  unfold node.ty_case_split
  obtain ⟨r, hr, hr_spec⟩ :=
    ty_split_wf hwf idx types.TY_PROD node.NodeError.InvalidType
  rw [hr, bind_tc_ok]
  cases r with
  | Err e =>
    exact ⟨core.result.Result.Err e, rfl, fun _ _ _ ⟨ab, hp, _⟩ => hr_spec ab _ hp⟩
  | Ok lr =>
    rcases lr with ⟨ab, c⟩
    obtain ⟨r1, hr1, hr1_spec⟩ :=
      ty_split_wf hwf ab types.TY_SUM node.NodeError.InvalidType
    cases r1 with
    | Err e =>
      refine ⟨core.result.Result.Err e, by simp [hr1], fun a b c' ⟨ab', hp', hs'⟩ => ?_⟩
      obtain ⟨rfl, _⟩ := hr_spec.unique hp'
      exact hr1_spec a b hs'
    | Ok p =>
      rcases p with ⟨a, b⟩
      exact ⟨core.result.Result.Ok (a, b, c), by simp [hr1], ⟨ab, hr_spec, hr1_spec⟩⟩

private theorem ty_is_unit_total
    (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx : Std.U32) :
    ∃ b, node.ty_is_unit tys ty_len idx = ok b := by
  unfold node.ty_is_unit
  rw [ty_entry_eq]
  split
  · exact ⟨false, rfl⟩
  · split <;> [exact ⟨false, rfl⟩; exact ⟨_, rfl⟩]

private theorem ty_is_unit_wf
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs ty_len.val tyDenote)
    (idx : Std.U32) :
    ∃ b, node.ty_is_unit tys ty_len idx = ok b ∧
      (b = true ↔ ∃ (h : idx.val < ty_len.val), tyDenote ⟨idx.val, h⟩ = .unit) := by
  unfold node.ty_is_unit
  rw [ty_entry_eq, dif_neg (Nat.not_lt_of_ge hwf.len_le_tys)]
  by_cases hidx : idx.val ≥ ty_len.val
  · rw [dif_pos hidx, bind_tc_ok]
    exact ⟨false, rfl, by simp; intro h; omega⟩
  · rw [dif_neg hidx, bind_tc_ok]
    have hlt : idx.val < ty_len.val := by omega
    refine ⟨decide ((tys.val[idx.val]'(Nat.lt_of_lt_of_le hlt hwf.len_le_tys)).tag = types.TY_UNIT),
      rfl, ?_⟩
    simp only [decide_eq_true_eq]
    constructor
    · intro htag; exact ⟨hlt, wfTy_unit_of_tag hwf ⟨idx.val, hlt⟩ htag⟩
    · rintro ⟨_, hu⟩; exact wfTy_tag_of_unit hwf ⟨idx.val, hlt⟩ hu

/-! ### 1. Structural `ty_is_word` total-correctness refinement -/

/-- `ty_is_word` never panics on any inputs. -/
theorem ty_is_word_total
    (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx n : Std.U32) :
    ∃ b, node.ty_is_word tys ty_len idx n = ok b := by
  have hspec : node.ty_is_word tys ty_len idx n ⦃ fun _ => True ⦄ := by
    unfold node.ty_is_word node.ty_is_word_loop
    apply loop.spec_decr_nat
      (measure := fun (_, i) => n.val - i.val)
      (inv := fun (_, i) => i.val ≤ n.val)
    · rintro ⟨curK, iK⟩ hi
      unfold node.ty_is_word_loop.body
      by_cases hlt : iK < n
      · have hi_lt : iK.val < n.val := by simpa using hlt
        simp only [hlt, ↓reduceIte]
        rw [ty_entry_eq]
        split
        · simp [WP.spec_ok]
        · split
          · simp [WP.spec_ok]
          · simp only [bind_tc_ok]
            split
            · simp [WP.spec_ok]
            · split
              · simp [WP.spec_ok]
              · have hi_add_le : iK.val + 1 ≤ U32.max := by
                  have := n.hBounds; change n.val < 2 ^ 32 at this; rw [u32_max_eq]; omega
                obtain ⟨i1, hi1, hi1_val⟩ :
                    ∃ i1, (iK + 1#u32) = ok i1 ∧ i1.val = iK.val + 1 := by
                  apply WP.spec_imp_exists
                  step as ⟨i1, hi1_val⟩
                  exact hi1_val
                change (do let i1 ← iK + 1#u32; ok (ControlFlow.cont (_, i1))) ⦃ _ ⦄
                rw [hi1, bind_tc_ok, WP.spec_ok]
                show i1.val ≤ n.val ∧ n.val - i1.val < n.val - iK.val
                exact ⟨by omega, by omega⟩
      · simp only [hlt, ↓reduceIte]
        obtain ⟨r, hr⟩ := ty_split_total tys ty_len curK types.TY_SUM node.NodeError.InvalidType
        rw [hr, bind_tc_ok]
        cases r with
        | Err _ => simp [WP.spec_ok]
        | Ok p =>
          rcases p with ⟨l, r1⟩
          obtain ⟨b, hb⟩ := ty_is_unit_total tys ty_len l
          cases b
          · simp [hb]
          · obtain ⟨b1, hb1⟩ := ty_is_unit_total tys ty_len r1
            simp [hb, hb1]
    · exact Nat.zero_le _
  obtain ⟨b, hb, _⟩ := WP.spec_imp_exists hspec
  exact ⟨b, hb⟩

/-- Structural refinement of `ty_is_word` over `ty_is_word_loop`: under `WfTyArena`,
`ty_is_word` never panics, returns `true` iff `TyIsWord` holds, and in particular
`b = true` implies `idx < ty_len ∧ tyDenote ⟨idx, _⟩ = Simplicity.Ty.word n.val`
with zero cryptographic assumptions. -/
theorem ty_is_word_refines
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs ty_len.val tyDenote)
    (idx n : Std.U32) :
    ∃ b, node.ty_is_word tys ty_len idx n = ok b ∧
      (b = true ↔ TyIsWord tys ty_len.val hwf.len_le_tys idx n.val) ∧
      (b = true → ∃ (hidx : idx.val < ty_len.val),
        tyDenote ⟨idx.val, hidx⟩ = Simplicity.Ty.word n.val) := by
  have hspec :
      node.ty_is_word tys ty_len idx n ⦃ fun b =>
        b = true ↔ TyIsWord tys ty_len.val hwf.len_le_tys idx n.val ⦄ := by
    unfold node.ty_is_word node.ty_is_word_loop
    apply loop.spec_decr_nat
      (measure := fun (_, i) => n.val - i.val)
      (inv := fun (curK, iK) =>
        iK.val ≤ n.val ∧
        (TyIsWord tys ty_len.val hwf.len_le_tys idx n.val ↔
         TyIsWord tys ty_len.val hwf.len_le_tys curK (n.val - iK.val)))
    · rintro ⟨curK, iK⟩ ⟨hi, hinv⟩
      unfold node.ty_is_word_loop.body
      by_cases hlt : iK < n
      · have hi_lt : iK.val < n.val := by simpa using hlt
        have hsucc : n.val - iK.val = (n.val - iK.val - 1) + 1 := by omega
        simp only [hlt, ↓reduceIte]
        rw [ty_entry_eq, dif_neg (Nat.not_lt_of_ge hwf.len_le_tys)]
        by_cases hcur : curK.val ≥ ty_len.val
        · rw [dif_pos hcur, bind_tc_ok, WP.spec_ok]
          constructor
          · intro hf; cases hf
          · intro hw
            have hw' := hinv.mp hw
            rw [hsucc] at hw'
            rcases hw' with ⟨h, _⟩
            omega
        · rw [dif_neg hcur, bind_tc_ok]
          have hcur_lt : curK.val < ty_len.val := by omega
          set e := tys.val[curK.val]'(Nat.lt_of_lt_of_le hcur_lt hwf.len_le_tys)
          by_cases htag : e.tag = types.TY_PROD
          · have htag_b : (e.tag != types.TY_PROD) = false := by simp [htag]
            simp only [htag_b, Bool.false_eq_true, ↓reduceIte]
            by_cases hlr : e.left = e.right
            · have hlr_b : (e.left != e.right) = false := by simp [hlr]
              simp only [hlr_b, Bool.false_eq_true, ↓reduceIte]
              have hi_add_le : iK.val + 1 ≤ U32.max := by
                have := n.hBounds; change n.val < 2 ^ 32 at this; rw [u32_max_eq]; omega
              obtain ⟨i1, hi1, hi1_val⟩ :
                  ∃ i1, (iK + 1#u32) = ok i1 ∧ i1.val = iK.val + 1 := by
                apply WP.spec_imp_exists
                step as ⟨i1, hi1_val⟩
                exact hi1_val
              change (do let i1 ← iK + 1#u32; ok (ControlFlow.cont (e.left, i1))) ⦃ _ ⦄
              rw [hi1, bind_tc_ok, WP.spec_ok]
              show (i1.val ≤ n.val ∧
                    (TyIsWord tys ty_len.val hwf.len_le_tys idx n.val ↔
                     TyIsWord tys ty_len.val hwf.len_le_tys e.left (n.val - i1.val))) ∧
                   n.val - i1.val < n.val - iK.val
              refine ⟨⟨by omega, hinv.trans ?_⟩, by omega⟩
              rw [hsucc, show n.val - i1.val = n.val - iK.val - 1 by omega]
              constructor
              · rintro ⟨_, _, _, hrec⟩; exact hrec
              · intro hrec; exact ⟨hcur_lt, htag, hlr, hrec⟩
            · have hlr_b : (e.left != e.right) = true := by simp [hlr]
              simp only [hlr_b, ↓reduceIte, WP.spec_ok]
              constructor
              · intro hf; cases hf
              · intro hw
                have hw' := hinv.mp hw
                rw [hsucc] at hw'
                rcases hw' with ⟨_, _, hlr', _⟩
                exact False.elim (hlr hlr')
          · have htag_b : (e.tag != types.TY_PROD) = true := by simp [htag]
            simp only [htag_b, ↓reduceIte, WP.spec_ok]
            constructor
            · intro hf; cases hf
            · intro hw
              have hw' := hinv.mp hw
              rw [hsucc] at hw'
              rcases hw' with ⟨_, htag', _⟩
              exact False.elim (htag htag')
      · have hi_eq : iK.val = n.val := by simp at hlt; omega
        have hzero : n.val - iK.val = 0 := by omega
        simp only [hlt, ↓reduceIte]
        obtain ⟨r, hr, hr_spec⟩ :=
          ty_split_wf hwf curK types.TY_SUM node.NodeError.InvalidType
        rw [hr, bind_tc_ok]
        cases r with
        | Err _ =>
          rw [WP.spec_ok]
          constructor
          · intro hf; cases hf
          · intro hw
            have hw' := hinv.mp hw
            rw [hzero] at hw'
            rcases hw' with ⟨h, htag, _⟩
            exact False.elim (hr_spec _ _ ⟨h, htag, rfl, rfl⟩)
        | Ok p =>
          rcases p with ⟨l, r1⟩
          rcases hr_spec with ⟨hcur, htag, hl_eq, hr_eq⟩
          obtain ⟨bl, hbl, hbl_iff⟩ := ty_is_unit_wf hwf l
          change (do let b ← node.ty_is_unit tys ty_len l; if b then do let b1 ← node.ty_is_unit tys ty_len r1; ok (ControlFlow.done b1) else ok (ControlFlow.done false)) ⦃ _ ⦄
          rw [hbl, bind_tc_ok]
          cases bl with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
            constructor
            · intro hf; cases hf
            · intro hw
              have hw' := hinv.mp hw
              rw [hzero] at hw'
              rcases hw' with ⟨_, _, hl, _, hlu, _⟩
              have htrue : false = true :=
                hbl_iff.mpr ⟨by rw [← hl_eq]; exact hl,
                  by simpa only [hl_eq] using wfTy_unit_of_tag hwf ⟨_, hl⟩ hlu⟩
              cases htrue
          | true =>
            simp only [↓reduceIte]
            obtain ⟨br, hbr, hbr_iff⟩ := ty_is_unit_wf hwf r1
            rw [hbr, bind_tc_ok, WP.spec_ok]
            refine Iff.trans ?_ hinv.symm
            rw [hzero]
            obtain ⟨hl, hlu⟩ := hbl_iff.mp rfl
            have hlu_tag := wfTy_tag_of_unit hwf ⟨l.val, hl⟩ hlu
            constructor
            · intro hbr_true
              obtain ⟨hr', hru⟩ := hbr_iff.mp hbr_true
              have hru_tag := wfTy_tag_of_unit hwf ⟨r1.val, hr'⟩ hru
              refine ⟨hcur, htag, ?_, ?_, ?_, ?_⟩
              · rw [hl_eq]; exact hl
              · rw [hr_eq]; exact hr'
              · simpa only [hl_eq] using hlu_tag
              · simpa only [hr_eq] using hru_tag
            · rintro ⟨_, _, _, hr', _, hru_tag⟩
              apply hbr_iff.mpr
              refine ⟨by rw [← hr_eq]; exact hr', ?_⟩
              have := wfTy_unit_of_tag hwf ⟨_, hr'⟩ hru_tag
              simpa only [hr_eq] using this
    · exact ⟨Nat.zero_le _, by simp⟩
  obtain ⟨b, hb, hiff⟩ := WP.spec_imp_exists hspec
  exact ⟨b, hb, hiff, fun htrue => TyIsWord.denote_eq hwf n.val idx (hiff.mp htrue)⟩

/-! ### Child lookup, root assembly, and `store_node` specifications -/

private theorem child_eq
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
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
  simp only [lift, slice_len_ok, bind_tc_ok]
  have hcast : (UScalar.cast .Usize idx).val = idx.val := U32.cast_Usize_val_eq idx
  by_cases h1 : node_len.val > nodes.length
  · have hc1 : node_len > Slice.len nodes := by simpa [Slice.len_val] using h1
    simp [h1, hc1]
  · have hc1 : ¬ (node_len > Slice.len nodes) := by simpa [Slice.len_val] using h1
    simp only [hc1, ↓reduceIte]
    by_cases h2 : node_len.val > roots.length
    · have hc2 : node_len > Slice.len roots := by simpa [Slice.len_val] using h2
      simp [h2, hc2]
    · have hc2 : ¬ (node_len > Slice.len roots) := by simpa [Slice.len_val] using h2
      have hnotlen : ¬ (node_len.val > nodes.length ∨ node_len.val > roots.length) := by omega
      simp only [hc2, hnotlen, ↓reduceDIte, ↓reduceIte]
      by_cases hidx : idx.val ≥ node_len.val
      · have hge : UScalar.cast .Usize idx ≥ node_len := by
          show node_len.val ≤ (UScalar.cast .Usize idx).val; omega
        simp [hidx, hge]
      · have hlt : ¬ (UScalar.cast .Usize idx ≥ node_len) := by
          show ¬ (node_len.val ≤ (UScalar.cast .Usize idx).val); omega
        have hlt1 : ¬ (UScalar.cast .Usize idx ≥ Slice.len nodes) := by
          show ¬ ((Slice.len nodes).val ≤ (UScalar.cast .Usize idx).val)
          rw [Slice.len_val]; omega
        have hlt2 : ¬ (UScalar.cast .Usize idx ≥ Slice.len roots) := by
          show ¬ ((Slice.len roots).val ≤ (UScalar.cast .Usize idx).val)
          rw [Slice.len_val]; omega
        simp only [hidx, hlt, hlt1, hlt2, ↓reduceDIte, ↓reduceIte]
        have hn_lt : idx.val < nodes.val.length := by simp only [Slice.length] at h1; omega
        have hr_lt : idx.val < roots.val.length := by simp only [Slice.length] at h2; omega
        have hgetn : Slice.index_usize nodes (UScalar.cast .Usize idx) =
            ok (nodes.val[idx.val]'hn_lt) := by
          simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hcast,
            List.getElem?_eq_getElem hn_lt]
        have hgetr : Slice.index_usize roots (UScalar.cast .Usize idx) =
            ok (roots.val[idx.val]'hr_lt) := by
          simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hcast,
            List.getElem?_eq_getElem hr_lt]
        simp [hgetn, hgetr]

private theorem child_total
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (node_len : Std.Usize) (idx : Std.U32) :
    ∃ res, node.child nodes roots node_len idx = ok res := by
  rw [child_eq]; split <;> [exact ⟨_, rfl⟩; (split <;> exact ⟨_, rfl⟩)]

private theorem mk_node_eq (op left right src_ty tgt_ty aux0 : Std.U32) :
    node.mk_node op left right src_ty tgt_ty aux0 =
      ok { op, left, right, src_ty, tgt_ty, aux0, aux1 := 0#u32, aux2 := 0#u32 } := rfl

private theorem mk_roots_spec
    (cmr imr amr a b : Array Std.U8 32#usize) :
    ∃ r, node.mk_roots cmr imr amr a b = ok r ∧
      r.cmr = cmr ∧ r.imr = imr ∧ r.amr = amr ∧
      toBytesList r.ihr =
        (Simplicity.Merkle.ihrFinalize
          (bytesToHash256 imr) (bytesToHash256 a) (bytesToHash256 b)).toBytes := by
  unfold node.mk_roots
  obtain ⟨ihr, hihr, hihr_bytes⟩ := ihr_finalize_refines imr a b
  exact ⟨{ cmr, imr, ihr, amr }, by simp [hihr], rfl, rfl, rfl, hihr_bytes⟩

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
  refine ⟨r, hr, by rw [hrc, hcmr], by rw [hri, himr], ?_, by rw [hra, hamr]⟩
  rw [hrihr, bytesToHash256_of_toBytesList himr, bytesToHash256_of_toBytesList ha,
      bytesToHash256_of_toBytesList hb]
  rfl

/-- Whether the node arena has a free `u32`-addressable slot at `node_len`. -/
abbrev HasCapacity (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (node_len : Std.Usize) : Prop :=
  node_len.val < nodes.length ∧ node_len.val < roots.length ∧ node_len.val ≤ U32.max

private theorem store_node_spec
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (node_len : Std.Usize) (nd : node.Node) (r : node.NodeRoots) :
    ∃ res nodes' roots' node_len',
      node.store_node nodes roots node_len nd r = ok (res, nodes', roots', node_len') ∧
      if HasCapacity nodes roots node_len then
        ∃ idx, res = core.result.Result.Ok idx ∧
          idx.val = node_len.val ∧
          nodes' = nodes.set node_len nd ∧
          roots' = roots.set node_len r ∧
          node_len'.val = node_len.val + 1
      else
        res = core.result.Result.Err node.NodeError.CapacityExceeded ∧
        nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len := by
  unfold node.store_node HasCapacity
  simp only [slice_len_ok, bind_tc_ok, lift]
  have hmax_cast : (UScalar.cast .Usize core.num.U32.MAX).val = U32.max := by
    rw [U32.cast_Usize_val_eq, u32_max_val, u32_max_eq]
  by_cases h1 : node_len ≥ Slice.len nodes
  · have hge : ¬ (node_len.val < nodes.length) := by
      have : (Slice.len nodes).val ≤ node_len.val := h1; rw [Slice.len_val] at this; omega
    exact ⟨core.result.Result.Err node.NodeError.CapacityExceeded, nodes, roots, node_len,
      by simp [h1], by simp [hge]⟩
  · have hlt1 : node_len.val < nodes.length := by
      have : ¬ ((Slice.len nodes).val ≤ node_len.val) := h1; rw [Slice.len_val] at this; omega
    simp only [h1, ↓reduceIte]
    by_cases h2 : node_len ≥ Slice.len roots
    · have hge : ¬ (node_len.val < roots.length) := by
        have : (Slice.len roots).val ≤ node_len.val := h2; rw [Slice.len_val] at this; omega
      exact ⟨core.result.Result.Err node.NodeError.CapacityExceeded, nodes, roots, node_len,
        by simp [h2], by simp [hge]⟩
    · have hlt2 : node_len.val < roots.length := by
        have : ¬ ((Slice.len roots).val ≤ node_len.val) := h2; rw [Slice.len_val] at this; omega
      simp only [h2, ↓reduceIte]
      by_cases h3 : node_len > UScalar.cast .Usize core.num.U32.MAX
      · have hgt : ¬ (node_len.val ≤ U32.max) := by
          have : (UScalar.cast .Usize core.num.U32.MAX).val < node_len.val := h3
          rw [hmax_cast] at this; omega
        exact ⟨core.result.Result.Err node.NodeError.CapacityExceeded, nodes, roots, node_len,
          by simp [h3], by simp [hgt]⟩
      · have hle3 : node_len.val ≤ U32.max := by
          have : ¬ ((UScalar.cast .Usize core.num.U32.MAX).val < node_len.val) := h3
          rw [hmax_cast] at this; omega
        simp only [h3, ↓reduceIte]
        have hlt1' : node_len.val < nodes.val.length := hlt1
        have hlt2' : node_len.val < roots.val.length := hlt2
        have hupd1 : Slice.update nodes node_len nd = ok (nodes.set node_len nd) := by
          simp only [Slice.update, List.getElem?_eq_getElem hlt1', Slice.set, Slice.setAtNat]
        have hupd2 : Slice.update roots node_len r = ok (roots.set node_len r) := by
          simp only [Slice.update, List.getElem?_eq_getElem hlt2', Slice.set, Slice.setAtNat]
        have hadd_le : node_len.val + 1 ≤ Usize.max := by
          have := nodes.length_ineq; omega
        obtain ⟨len1, hlen1, hlen1_val⟩ :
            ∃ len1, (node_len + 1#usize) = ok len1 ∧ len1.val = node_len.val + 1 := by
          apply WP.spec_imp_exists
          step as ⟨len1, hlen1_val⟩
          exact hlen1_val
        have hidx_val : (UScalar.cast .U32 node_len).val = node_len.val := by
          apply UScalar.cast_val_mod_pow_of_inBounds_eq
          rw [u32_max_eq] at hle3
          change node_len.val < 2 ^ 32
          omega
        refine ⟨core.result.Result.Ok (UScalar.cast .U32 node_len),
          nodes.set node_len nd, roots.set node_len r, len1, ?_, ?_⟩
        · simp [hupd1, hupd2, hlen1]
        · rw [if_pos ⟨hlt1, hlt2, hle3⟩]
          exact ⟨UScalar.cast .U32 node_len, rfl, hidx_val, rfl, rfl, hlen1_val⟩

/-! ### 2. Well-formed DAG Node Arena invariant (`WfNodeArena`) -/

/-- Transport a `Simplicity.Term` across equal source/target types. -/
def castTerm {J : Simplicity.Ty → Simplicity.Ty → Type}
    {A A' B B' : Simplicity.Ty} (hA : A = A') (hB : B = B')
    (t : Simplicity.Term J A B) : Simplicity.Term J A' B' :=
  hA ▸ hB ▸ t

@[simp] theorem castTerm_heq {J : Simplicity.Ty → Simplicity.Ty → Type}
    {A A' B B' : Simplicity.Ty} (hA : A = A') (hB : B = B')
    (t : Simplicity.Term J A B) : HEq (castTerm hA hB t) t := by
  subst hA; subst hB; rfl

@[simp] theorem cmr_castTerm {J : Simplicity.Ty → Simplicity.Ty → Type}
    (jr : Simplicity.Merkle.JetRoot J) {A A' B B' : Simplicity.Ty}
    (hA : A = A') (hB : B = B') (t : Simplicity.Term J A B) :
    Simplicity.Merkle.cmr jr (castTerm hA hB t) = Simplicity.Merkle.cmr jr t := by
  subst hA; subst hB; rfl

@[simp] theorem imr_castTerm {J : Simplicity.Ty → Simplicity.Ty → Type}
    (jr : Simplicity.Merkle.JetRoot J) {A A' B B' : Simplicity.Ty}
    (hA : A = A') (hB : B = B') (t : Simplicity.Term J A B) :
    Simplicity.Merkle.imr jr (castTerm hA hB t) = Simplicity.Merkle.imr jr t := by
  subst hA; subst hB; rfl

@[simp] theorem ihr_castTerm {J : Simplicity.Ty → Simplicity.Ty → Type}
    (jr : Simplicity.Merkle.JetRoot J) {A A' B B' : Simplicity.Ty}
    (hA : A = A') (hB : B = B') (t : Simplicity.Term J A B) :
    Simplicity.Merkle.ihr jr (castTerm hA hB t) = Simplicity.Merkle.ihr jr t := by
  subst hA; subst hB; rfl

@[simp] theorem amr_castTerm {J : Simplicity.Ty → Simplicity.Ty → Type}
    (jr : Simplicity.Merkle.JetRoot J) {A A' B B' : Simplicity.Ty}
    (hA : A = A') (hB : B = B') (t : Simplicity.Term J A B) :
    Simplicity.Merkle.amr jr (castTerm hA hB t) = Simplicity.Merkle.amr jr t := by
  subst hA; subst hB; rfl

/-- Live prefix `[0, len)` of `(nodes, roots)` and both slice lengths are preserved. -/
structure PrefixEq
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (nodes' : Slice node.Node) (roots' : Slice node.NodeRoots)
    (len : Nat) : Prop where
  nodes_len : nodes'.length = nodes.length
  roots_len : roots'.length = roots.length
  eq_at : ∀ (j : Nat), j < len → ∀ (hn : j < nodes.length) (hr : j < roots.length),
    nodes'.val[j]'(by simp only [Slice.length] at nodes_len hn ⊢; omega) = nodes.val[j]'hn ∧
    roots'.val[j]'(by simp only [Slice.length] at roots_len hr ⊢; omega) = roots.val[j]'hr

theorem PrefixEq.refl
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (len : Nat) :
    PrefixEq nodes roots nodes roots len where
  nodes_len := rfl
  roots_len := rfl
  eq_at _ _ _ _ := ⟨rfl, rfl⟩

private theorem PrefixEq.set_at_len
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (node_len : Std.Usize) (nd : node.Node) (r : node.NodeRoots) :
    PrefixEq nodes roots (nodes.set node_len nd) (roots.set node_len r) node_len.val where
  nodes_len := Slice.set_length _ _ _
  roots_len := Slice.set_length _ _ _
  eq_at j hj _ _ :=
    ⟨by simp [Slice.set_val_eq, show node_len.val ≠ j by omega],
     by simp [Slice.set_val_eq, show node_len.val ≠ j by omega]⟩

/-- Structural correspondence between a live node entry `nd = nodes[i]` and its
`Simplicity.Term` denotation across all 16 Simplicity combinators, with
topological child indices strictly below `i`. -/
inductive NodeOpWf {J : Simplicity.Ty → Simplicity.Ty → Type}
    (jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32)
    {tyLen : Nat} (tyDenote : Fin tyLen → Simplicity.Ty)
    (i : Nat)
    (childSrc childTgt : (k : Nat) → k < i → Fin tyLen)
    (childTerm : (k : Nat) → (hk : k < i) →
      Simplicity.Term J (tyDenote (childSrc k hk)) (tyDenote (childTgt k hk)))
    (nd : node.Node)
    (sIdx tIdx : Fin tyLen)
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
      (hsTgt : childTgt nd.left.val hs = tIdx)
      (htTgt : childTgt nd.right.val ht = tIdx) :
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
          (.assertl (B := B)
            (castTerm hsSrc (congrArg tyDenote hsTgt) (childTerm nd.left.val hs)) cmrR))
  | assertr (ht : nd.right.val < i) (A B C : Simplicity.Ty) (cmrL : Simplicity.Hash256)
      (hsrc : .prod (.sum A B) C = tyDenote sIdx)
      (htSrc : tyDenote (childSrc nd.right.val ht) = .prod B C)
      (htTgt : childTgt nd.right.val ht = tIdx) :
      nd.op = node.OP_ASSERTR → nd.left = 0#u32 → nd.aux0 = 0#u32 →
      NodeOpWf jetId tyDenote i childSrc childTgt childTerm nd sIdx tIdx
        (castTerm hsrc rfl
          (.assertr (A := A) cmrL
            (castTerm htSrc (congrArg tyDenote htTgt) (childTerm nd.right.val ht))))
  | pair (hs : nd.left.val < i) (ht : nd.right.val < i)
      (hsSrc : childSrc nd.left.val hs = sIdx)
      (htSrc : childSrc nd.right.val ht = sIdx)
      (htgt : .prod (tyDenote (childTgt nd.left.val hs)) (tyDenote (childTgt nd.right.val ht)) =
        tyDenote tIdx) :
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
          (.disconnect
            (castTerm hsSrc hsTgt (childTerm nd.left.val hs))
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
    {tyLen : Nat} {tyDenote : Fin tyLen → Simplicity.Ty}
    {i₁ i₂ : Nat} (hi : i₁ = i₂)
    {cSrc₁ cTgt₁ : (k : Nat) → k < i₁ → Fin tyLen}
    {cSrc₂ cTgt₂ : (k : Nat) → k < i₂ → Fin tyLen}
    {cTerm₁ : (k : Nat) → (hk : k < i₁) →
      Simplicity.Term J (tyDenote (cSrc₁ k hk)) (tyDenote (cTgt₁ k hk))}
    {cTerm₂ : (k : Nat) → (hk : k < i₂) →
      Simplicity.Term J (tyDenote (cSrc₂ k hk)) (tyDenote (cTgt₂ k hk))}
    {nd₁ nd₂ : node.Node} {s₁ t₁ s₂ t₂ : Fin tyLen}
    {tm₁ : Simplicity.Term J (tyDenote s₁) (tyDenote t₁)}
    {tm₂ : Simplicity.Term J (tyDenote s₂) (tyDenote t₂)}
    (hSrc : HEq cSrc₁ cSrc₂) (hTgt : HEq cTgt₁ cTgt₂) (hTerm : HEq cTerm₁ cTerm₂)
    (hnd : nd₁ = nd₂) (hs : s₁ = s₂) (ht : t₁ = t₂) (htm : HEq tm₁ tm₂)
    (h : NodeOpWf jetId tyDenote i₁ cSrc₁ cTgt₁ cTerm₁ nd₁ s₁ t₁ tm₁) :
    NodeOpWf jetId tyDenote i₂ cSrc₂ cTgt₂ cTerm₂ nd₂ s₂ t₂ tm₂ := by
  subst hi hnd hs ht
  cases hSrc; cases hTgt; cases hTerm; cases htm
  exact h

private theorem childIdx_heq {tyLen i₁ i₂ : Nat} (hi : i₁ = i₂)
    (f₁ : (k : Nat) → k < i₁ → Fin tyLen)
    (f₂ : (k : Nat) → k < i₂ → Fin tyLen)
    (hf : ∀ (k : Nat) (hk₁ : k < i₁) (hk₂ : k < i₂), f₁ k hk₁ = f₂ k hk₂) :
    HEq f₁ f₂ := by
  subst hi
  exact heq_of_eq (funext fun k => funext fun hk => hf k hk hk)

private theorem childTerm_heq {J : Simplicity.Ty → Simplicity.Ty → Type}
    {tyLen i₁ i₂ : Nat} {tyDenote : Fin tyLen → Simplicity.Ty} (hi : i₁ = i₂)
    {cSrc₁ cTgt₁ : (k : Nat) → k < i₁ → Fin tyLen}
    {cSrc₂ cTgt₂ : (k : Nat) → k < i₂ → Fin tyLen}
    (hSrc : HEq cSrc₁ cSrc₂) (hTgt : HEq cTgt₁ cTgt₂)
    (f₁ : (k : Nat) → (hk : k < i₁) →
      Simplicity.Term J (tyDenote (cSrc₁ k hk)) (tyDenote (cTgt₁ k hk)))
    (f₂ : (k : Nat) → (hk : k < i₂) →
      Simplicity.Term J (tyDenote (cSrc₂ k hk)) (tyDenote (cTgt₂ k hk)))
    (hf : ∀ (k : Nat) (hk₁ : k < i₁) (hk₂ : k < i₂), HEq (f₁ k hk₁) (f₂ k hk₂)) :
    HEq f₁ f₂ := by
  subst hi
  cases hSrc; cases hTgt
  exact heq_of_eq (funext fun k => funext fun hk => eq_of_heq (hf k hk hk))

/-- Well-formedness invariant for a caller-owned DAG node arena `(nodes, roots, nodeLen)`
over an abstract jet family `J` with `jr : JetRoot J` and a well-formed type arena
`(tys, tmrs, tyLen, tyDenote)`:
- `nodeLen` is within both `nodes` and `roots`;
- every live node `i < nodeLen` has in-bounds type indices `(srcIdx i, tgtIdx i)`
  matching `(nodes[i].src_ty, nodes[i].tgt_ty)`, zero reserved words `aux1/aux2`,
  topological child indices `< i` and structural `op` matching `denote i` (`NodeOpWf`),
  and all four Merkle roots (`cmr`, `imr`, `ihr`, `amr`) matching `Simplicity.Merkle`
  byte for byte. -/
structure WfNodeArena
    {J : Simplicity.Ty → Simplicity.Ty → Type}
    (jr : Simplicity.Merkle.JetRoot J)
    (jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32)
    (tys : Slice types.TyEntry)
    (tmrs : Slice (Array Std.U8 32#usize))
    (tyLen : Nat)
    (tyDenote : Fin tyLen → Simplicity.Ty)
    (nodes : Slice node.Node)
    (roots : Slice node.NodeRoots)
    (nodeLen : Nat)
    (srcIdx tgtIdx : Fin nodeLen → Fin tyLen)
    (denote : (i : Fin nodeLen) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i)))
    : Prop where
  wf_ty : WfTyArena tys tmrs tyLen tyDenote
  len_le_nodes : nodeLen ≤ nodes.length
  len_le_roots : nodeLen ≤ roots.length
  entry_wf : ∀ (i : Fin nodeLen),
    let nd := nodes.val[i.val]'(Nat.lt_of_lt_of_le i.isLt len_le_nodes)
    let rt := roots.val[i.val]'(Nat.lt_of_lt_of_le i.isLt len_le_roots)
    nd.src_ty.val = (srcIdx i).val ∧
    nd.tgt_ty.val = (tgtIdx i).val ∧
    nd.aux1 = 0#u32 ∧
    nd.aux2 = 0#u32 ∧
    NodeOpWf jetId tyDenote i.val
      (fun k hk => srcIdx ⟨k, Nat.lt_trans hk i.isLt⟩)
      (fun k hk => tgtIdx ⟨k, Nat.lt_trans hk i.isLt⟩)
      (fun k hk => denote ⟨k, Nat.lt_trans hk i.isLt⟩)
      nd (srcIdx i) (tgtIdx i) (denote i) ∧
    toBytesList rt.cmr = (Simplicity.Merkle.cmr jr (denote i)).toBytes ∧
    toBytesList rt.imr = (Simplicity.Merkle.imr jr (denote i)).toBytes ∧
    toBytesList rt.ihr = (Simplicity.Merkle.ihr jr (denote i)).toBytes ∧
    toBytesList rt.amr = (Simplicity.Merkle.amr jr (denote i)).toBytes

/-- Non-vacuity: an empty node arena (`nodeLen = 0`) over any well-formed type arena
satisfies `WfNodeArena`. -/
theorem WfNodeArena.empty
    {J : Simplicity.Ty → Simplicity.Ty → Type}
    (jr : Simplicity.Merkle.JetRoot J)
    (jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32)
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {tyLen : Nat} {tyDenote : Fin tyLen → Simplicity.Ty}
    (hwfTy : WfTyArena tys tmrs tyLen tyDenote)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) :
    WfNodeArena jr jetId tys tmrs tyLen tyDenote nodes roots 0
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) where
  wf_ty := hwfTy
  len_le_nodes := Nat.zero_le _
  len_le_roots := Nat.zero_le _
  entry_wf i := Fin.elim0 i

theorem WfNodeArena.of_prefix_eq
    {J : Simplicity.Ty → Simplicity.Ty → Type} {jr : Simplicity.Merkle.JetRoot J}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {tyLen : Nat} {tyDenote : Fin tyLen → Simplicity.Ty}
    {nodes nodes' : Slice node.Node} {roots roots' : Slice node.NodeRoots}
    {nodeLen : Nat} {srcIdx tgtIdx : Fin nodeLen → Fin tyLen}
    {denote : (i : Fin nodeLen) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs tyLen tyDenote nodes roots nodeLen srcIdx tgtIdx denote)
    (hpref : PrefixEq nodes roots nodes' roots' nodeLen) :
    WfNodeArena jr jetId tys tmrs tyLen tyDenote nodes' roots' nodeLen srcIdx tgtIdx denote where
  wf_ty := hwf.wf_ty
  len_le_nodes := by rw [hpref.nodes_len]; exact hwf.len_le_nodes
  len_le_roots := by rw [hpref.roots_len]; exact hwf.len_le_roots
  entry_wf i := by
    have ⟨hn, hr⟩ := hpref.eq_at i.val i.isLt
      (Nat.lt_of_lt_of_le i.isLt hwf.len_le_nodes)
      (Nat.lt_of_lt_of_le i.isLt hwf.len_le_roots)
    simpa only [hn, hr] using hwf.entry_wf i

theorem WfNodeArena.src_ty_lt
    {J : Simplicity.Ty → Simplicity.Ty → Type} {jr : Simplicity.Merkle.JetRoot J}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {tyLen : Nat} {tyDenote : Fin tyLen → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots}
    {nodeLen : Nat} {srcIdx tgtIdx : Fin nodeLen → Fin tyLen}
    {denote : (i : Fin nodeLen) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs tyLen tyDenote nodes roots nodeLen srcIdx tgtIdx denote)
    (i : Fin nodeLen) :
    (nodes.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_nodes)).src_ty.val < tyLen := by
  rw [(hwf.entry_wf i).1]; exact (srcIdx i).isLt

theorem WfNodeArena.tgt_ty_lt
    {J : Simplicity.Ty → Simplicity.Ty → Type} {jr : Simplicity.Merkle.JetRoot J}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {tyLen : Nat} {tyDenote : Fin tyLen → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots}
    {nodeLen : Nat} {srcIdx tgtIdx : Fin nodeLen → Fin tyLen}
    {denote : (i : Fin nodeLen) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs tyLen tyDenote nodes roots nodeLen srcIdx tgtIdx denote)
    (i : Fin nodeLen) :
    (nodes.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_nodes)).tgt_ty.val < tyLen := by
  rw [(hwf.entry_wf i).2.1]; exact (tgtIdx i).isLt

private theorem WfNodeArena.child_roots_hash
    {J : Simplicity.Ty → Simplicity.Ty → Type} {jr : Simplicity.Merkle.JetRoot J}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {tyLen : Nat} {tyDenote : Fin tyLen → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots}
    {nodeLen : Nat} {srcIdx tgtIdx : Fin nodeLen → Fin tyLen}
    {denote : (i : Fin nodeLen) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs tyLen tyDenote nodes roots nodeLen srcIdx tgtIdx denote)
    (i : Fin nodeLen) :
    let rt := roots.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_roots)
    bytesToHash256 rt.cmr = Simplicity.Merkle.cmr jr (denote i) ∧
    bytesToHash256 rt.imr = Simplicity.Merkle.imr jr (denote i) ∧
    bytesToHash256 rt.ihr = Simplicity.Merkle.ihr jr (denote i) ∧
    bytesToHash256 rt.amr = Simplicity.Merkle.amr jr (denote i) := by
  have h := (hwf.entry_wf i).2.2.2.2.2
  exact ⟨bytesToHash256_of_toBytesList h.1, bytesToHash256_of_toBytesList h.2.1,
         bytesToHash256_of_toBytesList h.2.2.1, bytesToHash256_of_toBytesList h.2.2.2⟩

/-- Postcondition on `Result.Ok idx` for any `node_push_*`: `node_len` increases by 1,
`idx.val = node_len.val`, the live prefix `[0, node_len)` is preserved, slot `node_len`
stores the exact `nd : node.Node`, and `WfNodeArena` holds for the extended arena whose
new slot `node_len` denotes `newTerm`. -/
def PushOk {J : Simplicity.Ty → Simplicity.Ty → Type}
    (jr : Simplicity.Merkle.JetRoot J)
    (jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32)
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (tyLen : Nat) (tyDenote : Fin tyLen → Simplicity.Ty)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (nodeLen : Nat)
    (srcIdx tgtIdx : Fin nodeLen → Fin tyLen)
    (denote : (i : Fin nodeLen) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i)))
    (idx : Std.U32) (nodes' : Slice node.Node) (roots' : Slice node.NodeRoots)
    (nodeLen' : Std.Usize)
    (nd : node.Node)
    (sNew tNew : Fin tyLen)
    (newTerm : Simplicity.Term J (tyDenote sNew) (tyDenote tNew)) : Prop :=
  ∃ (hlen' : nodeLen'.val = nodeLen + 1)
    (srcIdx' tgtIdx' : Fin nodeLen'.val → Fin tyLen)
    (denote' : (i : Fin nodeLen'.val) →
      Simplicity.Term J (tyDenote (srcIdx' i)) (tyDenote (tgtIdx' i))),
    idx.val = nodeLen ∧
    (∃ h : nodeLen < nodes'.length, nodes'.val[nodeLen]'h = nd) ∧
    PrefixEq nodes roots nodes' roots' nodeLen ∧
    (∀ (j : Nat) (hj : j < nodeLen),
      srcIdx' ⟨j, by omega⟩ = srcIdx ⟨j, hj⟩ ∧
      tgtIdx' ⟨j, by omega⟩ = tgtIdx ⟨j, hj⟩ ∧
      HEq (denote' ⟨j, by omega⟩) (denote ⟨j, hj⟩)) ∧
    srcIdx' ⟨nodeLen, by omega⟩ = sNew ∧
    tgtIdx' ⟨nodeLen, by omega⟩ = tNew ∧
    HEq (denote' ⟨nodeLen, by omega⟩) newTerm ∧
    WfNodeArena jr jetId tys tmrs tyLen tyDenote nodes' roots' nodeLen'.val srcIdx' tgtIdx' denote'

/-- Postcondition on `Result.Err _` for any `node_push_*`: `node_len`, the live prefix,
and `WfNodeArena` are preserved unchanged. -/
def PushErr {J : Simplicity.Ty → Simplicity.Ty → Type}
    (jr : Simplicity.Merkle.JetRoot J)
    (jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32)
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (tyLen : Nat) (tyDenote : Fin tyLen → Simplicity.Ty)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (nodeLen : Std.Usize)
    (srcIdx tgtIdx : Fin nodeLen.val → Fin tyLen)
    (denote : (i : Fin nodeLen.val) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i)))
    (nodes' : Slice node.Node) (roots' : Slice node.NodeRoots)
    (nodeLen' : Std.Usize) : Prop :=
  nodeLen' = nodeLen ∧
  nodes' = nodes ∧
  roots' = roots ∧
  PrefixEq nodes roots nodes' roots' nodeLen.val ∧
  WfNodeArena jr jetId tys tmrs tyLen tyDenote nodes' roots' nodeLen.val srcIdx tgtIdx denote

private theorem PushErr.of_hwf
    {J : Simplicity.Ty → Simplicity.Ty → Type} {jr : Simplicity.Merkle.JetRoot J}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {tyLen : Nat} {tyDenote : Fin tyLen → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {nodeLen : Std.Usize}
    {srcIdx tgtIdx : Fin nodeLen.val → Fin tyLen}
    {denote : (i : Fin nodeLen.val) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs tyLen tyDenote nodes roots nodeLen.val srcIdx tgtIdx denote) :
    PushErr jr jetId tys tmrs tyLen tyDenote nodes roots nodeLen srcIdx tgtIdx denote
      nodes roots nodeLen :=
  ⟨rfl, rfl, rfl, PrefixEq.refl nodes roots nodeLen.val, hwf⟩

/-- Shared master preservation theorem for `store_node`: appends `(nd, r)` at slot
`node_len` and lifts `WfNodeArena` for any of the 16 combinators. -/
private theorem store_node_push_refines
    {J : Simplicity.Ty → Simplicity.Ty → Type} {jr : Simplicity.Merkle.JetRoot J}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {tyLen : Nat} {tyDenote : Fin tyLen → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {srcIdx tgtIdx : Fin node_len.val → Fin tyLen}
    {denote : (i : Fin node_len.val) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs tyLen tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (nd : node.Node) (r : node.NodeRoots)
    (sNew tNew : Fin tyLen)
    (newTerm : Simplicity.Term J (tyDenote sNew) (tyDenote tNew))
    (hnd_src : nd.src_ty.val = sNew.val)
    (hnd_tgt : nd.tgt_ty.val = tNew.val)
    (hnd_aux1 : nd.aux1 = 0#u32)
    (hnd_aux2 : nd.aux2 = 0#u32)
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
          e = node.NodeError.CapacityExceeded ∧
          ¬ HasCapacity nodes roots node_len ∧
          PushErr jr jetId tys tmrs tyLen tyDenote nodes roots node_len srcIdx tgtIdx denote
            nodes' roots' node_len' := by
  obtain ⟨res, nodes', roots', node_len', hstore, hspec⟩ :=
    store_node_spec nodes roots node_len nd r
  by_cases hcap : HasCapacity nodes roots node_len
  · rw [if_pos hcap] at hspec
    obtain ⟨idx, rfl, hidx, rfl, rfl, hlen'⟩ := hspec
    let srcIdx' : Fin node_len'.val → Fin tyLen :=
      fun i => if h : i.val < node_len.val then srcIdx ⟨i.val, h⟩ else sNew
    let tgtIdx' : Fin node_len'.val → Fin tyLen :=
      fun i => if h : i.val < node_len.val then tgtIdx ⟨i.val, h⟩ else tNew
    let denote' : (i : Fin node_len'.val) →
        Simplicity.Term J (tyDenote (srcIdx' i)) (tyDenote (tgtIdx' i)) :=
      fun i =>
        if h : i.val < node_len.val then
          castTerm (by simp [srcIdx', h]) (by simp [tgtIdx', h]) (denote ⟨i.val, h⟩)
        else
          castTerm (by simp [srcIdx', h]) (by simp [tgtIdx', h]) newTerm
    have hle_n' : node_len'.val ≤ (nodes.set node_len nd).length := by
      rw [Slice.set_length]; have := hcap.1; omega
    have hle_r' : node_len'.val ≤ (roots.set node_len r).length := by
      rw [Slice.set_length]; have := hcap.2.1; omega
    have hwf' : WfNodeArena jr jetId tys tmrs tyLen tyDenote
        (nodes.set node_len nd) (roots.set node_len r) node_len'.val srcIdx' tgtIdx' denote' := by
      refine ⟨hwf.wf_ty, hle_n', hle_r', ?_⟩
      intro i
      by_cases hi : i.val < node_len.val
      · have hnd_eq : (nodes.set node_len nd).val[i.val]'(Nat.lt_of_lt_of_le i.isLt hle_n') =
            nodes.val[i.val]'(Nat.lt_of_lt_of_le hi hwf.len_le_nodes) := by
          simp [Slice.set_val_eq, show node_len.val ≠ i.val by omega]
        have hrt_eq : (roots.set node_len r).val[i.val]'(Nat.lt_of_lt_of_le i.isLt hle_r') =
            roots.val[i.val]'(Nat.lt_of_lt_of_le hi hwf.len_le_roots) := by
          simp [Slice.set_val_eq, show node_len.val ≠ i.val by omega]
        have hprev := hwf.entry_wf ⟨i.val, hi⟩
        dsimp only at hprev
        have hs_eq : srcIdx' i = srcIdx ⟨i.val, hi⟩ := by simp [srcIdx', hi]
        have ht_eq : tgtIdx' i = tgtIdx ⟨i.val, hi⟩ := by simp [tgtIdx', hi]
        have hd_heq : HEq (denote ⟨i.val, hi⟩) (denote' i) := by
          simp only [denote', hi, ↓reduceDIte]
          exact (castTerm_heq _ _ _).symm
        have hcSrc : HEq
            (fun k hk => srcIdx ⟨k, Nat.lt_trans hk hi⟩)
            (fun k hk => srcIdx' ⟨k, Nat.lt_trans hk i.isLt⟩) :=
          childIdx_heq rfl _ _ (fun k hk _ => by simp [srcIdx', Nat.lt_trans hk hi])
        have hcTgt : HEq
            (fun k hk => tgtIdx ⟨k, Nat.lt_trans hk hi⟩)
            (fun k hk => tgtIdx' ⟨k, Nat.lt_trans hk i.isLt⟩) :=
          childIdx_heq rfl _ _ (fun k hk _ => by simp [tgtIdx', Nat.lt_trans hk hi])
        have hcTerm : HEq
            (fun k hk => denote ⟨k, Nat.lt_trans hk hi⟩)
            (fun k hk => denote' ⟨k, Nat.lt_trans hk i.isLt⟩) :=
          childTerm_heq rfl hcSrc hcTgt _ _ (fun k hk _ => by
            simp only [denote', Nat.lt_trans hk hi, ↓reduceDIte]
            exact (castTerm_heq _ _ _).symm)
        refine ⟨by rw [hnd_eq, hs_eq]; exact hprev.1,
                by rw [hnd_eq, ht_eq]; exact hprev.2.1,
                by rw [hnd_eq]; exact hprev.2.2.1,
                by rw [hnd_eq]; exact hprev.2.2.2.1,
                NodeOpWf.congr rfl hcSrc hcTgt hcTerm hnd_eq.symm hs_eq.symm ht_eq.symm hd_heq
                  hprev.2.2.2.2.1,
                ?_, ?_, ?_, ?_⟩
        · rw [hrt_eq]; simp only [denote', hi, ↓reduceDIte, cmr_castTerm]; exact hprev.2.2.2.2.2.1
        · rw [hrt_eq]; simp only [denote', hi, ↓reduceDIte, imr_castTerm]; exact hprev.2.2.2.2.2.2.1
        · rw [hrt_eq]; simp only [denote', hi, ↓reduceDIte, ihr_castTerm]; exact hprev.2.2.2.2.2.2.2.1
        · rw [hrt_eq]; simp only [denote', hi, ↓reduceDIte, amr_castTerm]; exact hprev.2.2.2.2.2.2.2.2
      · have hi_eq : i.val = node_len.val := by omega
        have hnd_eq : (nodes.set node_len nd).val[i.val]'(Nat.lt_of_lt_of_le i.isLt hle_n') = nd := by
          simp [Slice.set_val_eq, hi_eq]
        have hrt_eq : (roots.set node_len r).val[i.val]'(Nat.lt_of_lt_of_le i.isLt hle_r') = r := by
          simp [Slice.set_val_eq, hi_eq]
        have hs_eq : srcIdx' i = sNew := by simp [srcIdx', hi]
        have ht_eq : tgtIdx' i = tNew := by simp [tgtIdx', hi]
        have hd_heq : HEq newTerm (denote' i) := by
          simp only [denote', hi, ↓reduceDIte]
          exact (castTerm_heq _ _ _).symm
        have hcSrc : HEq
            (fun k hk => srcIdx ⟨k, hk⟩)
            (fun k hk => srcIdx' ⟨k, Nat.lt_trans hk i.isLt⟩) :=
          childIdx_heq hi_eq.symm _ _ (fun k hk _ => by simp [srcIdx', hk])
        have hcTgt : HEq
            (fun k hk => tgtIdx ⟨k, hk⟩)
            (fun k hk => tgtIdx' ⟨k, Nat.lt_trans hk i.isLt⟩) :=
          childIdx_heq hi_eq.symm _ _ (fun k hk _ => by simp [tgtIdx', hk])
        have hcTerm : HEq
            (fun k hk => denote ⟨k, hk⟩)
            (fun k hk => denote' ⟨k, Nat.lt_trans hk i.isLt⟩) :=
          childTerm_heq hi_eq.symm hcSrc hcTgt _ _ (fun k hk _ => by
            simp only [denote', hk, ↓reduceDIte]
            exact (castTerm_heq _ _ _).symm)
        refine ⟨by rw [hnd_eq, hs_eq]; exact hnd_src,
                by rw [hnd_eq, ht_eq]; exact hnd_tgt,
                by rw [hnd_eq]; exact hnd_aux1,
                by rw [hnd_eq]; exact hnd_aux2,
                NodeOpWf.congr hi_eq.symm hcSrc hcTgt hcTerm hnd_eq.symm hs_eq.symm ht_eq.symm
                  hd_heq hop,
                ?_, ?_, ?_, ?_⟩
        · rw [hrt_eq]; simp only [denote', hi, ↓reduceDIte, cmr_castTerm]; exact hcmr
        · rw [hrt_eq]; simp only [denote', hi, ↓reduceDIte, imr_castTerm]; exact himr
        · rw [hrt_eq]; simp only [denote', hi, ↓reduceDIte, ihr_castTerm]; exact hihr
        · rw [hrt_eq]; simp only [denote', hi, ↓reduceDIte, amr_castTerm]; exact hamr
    refine ⟨core.result.Result.Ok idx, nodes.set node_len nd, roots.set node_len r, node_len',
      hstore, hcap, hlen', srcIdx', tgtIdx', denote', hidx,
      ⟨by rw [Slice.set_length]; exact hcap.1, by simp [Slice.set_val_eq]⟩,
      PrefixEq.set_at_len nodes roots node_len nd r, ?_, ?_, ?_, ?_, hwf'⟩
    · intro j hj
      refine ⟨by simp [srcIdx', hj], by simp [tgtIdx', hj], ?_⟩
      simp only [denote', hj, ↓reduceDIte]
      exact castTerm_heq _ _ _
    · simp [srcIdx']
    · simp [tgtIdx']
    · simp only [denote', Nat.lt_irrefl, ↓reduceDIte]
      exact castTerm_heq _ _ _
  · rw [if_neg hcap] at hspec
    obtain ⟨rfl, hn_eq, hr_eq, hl_eq⟩ := hspec
    subst nodes' roots' node_len'
    exact ⟨core.result.Result.Err node.NodeError.CapacityExceeded, nodes, roots, node_len,
      hstore, rfl, hcap, PushErr.of_hwf hwf⟩

/-! ### 3. Unconditional panic-freedom & refinement for all 16 `node_push_*` functions -/

section PushCombinators

variable {J : Simplicity.Ty → Simplicity.Ty → Type} {jr : Simplicity.Merkle.JetRoot J}
variable {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
variable {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
variable {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
variable {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
variable {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
variable {denote : (i : Fin node_len.val) →
  Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}

private theorem child_wf
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (idx : Std.U32) :
    node.child nodes roots node_len idx =
      if h : idx.val < node_len.val then
        ok (core.result.Result.Ok
          (nodes.val[idx.val]'(Nat.lt_of_lt_of_le h hwf.len_le_nodes),
           roots.val[idx.val]'(Nat.lt_of_lt_of_le h hwf.len_le_roots)))
      else
        ok (core.result.Result.Err node.NodeError.InvalidChild) := by
  rw [child_eq, dif_neg (by have := hwf.len_le_nodes; have := hwf.len_le_roots; omega)]
  by_cases h : idx.val < node_len.val
  · rw [dif_neg (by omega), dif_pos h]
  · rw [dif_pos (by omega), dif_neg h]

private theorem ty_tmrs_err
    (hwf : WfTyArena tys tmrs ty_len.val tyDenote)
    {x y : Std.U32} (h : ¬ (x.val < ty_len.val ∧ y.val < ty_len.val)) :
    node.ty_tmrs tys tmrs ty_len x y =
      ok (core.result.Result.Err node.NodeError.InvalidType) := by
  rw [ty_tmrs_eq, dif_neg (by have := hwf.len_le_tys; have := hwf.len_le_tmrs; omega),
      dif_pos (by omega)]

private theorem node_src_tmr_bytes
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (i : Fin node_len.val) :
    let nd := nodes.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_nodes)
    toBytesList (tmrs.val[nd.src_ty.val]'(Nat.lt_of_lt_of_le (hwf.src_ty_lt i) hwf.wf_ty.len_le_tmrs)) =
      (Simplicity.Merkle.typeRoot (tyDenote (srcIdx i))).toBytes := by
  have h := wfTy_tmr_bytes hwf.wf_ty (srcIdx i)
  have heq : (nodes.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_nodes)).src_ty.val =
      (srcIdx i).val := (hwf.entry_wf i).1
  simpa only [heq] using h

private theorem node_src_tmr_hash
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (i : Fin node_len.val) :
    let nd := nodes.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_nodes)
    bytesToHash256
      (tmrs.val[nd.src_ty.val]'(Nat.lt_of_lt_of_le (hwf.src_ty_lt i) hwf.wf_ty.len_le_tmrs)) =
      Simplicity.Merkle.typeRoot (tyDenote (srcIdx i)) :=
  bytesToHash256_of_toBytesList (node_src_tmr_bytes hwf i)

private theorem node_tgt_tmr_bytes
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (i : Fin node_len.val) :
    let nd := nodes.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_nodes)
    toBytesList (tmrs.val[nd.tgt_ty.val]'(Nat.lt_of_lt_of_le (hwf.tgt_ty_lt i) hwf.wf_ty.len_le_tmrs)) =
      (Simplicity.Merkle.typeRoot (tyDenote (tgtIdx i))).toBytes := by
  have h := wfTy_tmr_bytes hwf.wf_ty (tgtIdx i)
  have heq : (nodes.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_nodes)).tgt_ty.val =
      (tgtIdx i).val := (hwf.entry_wf i).2.1
  simpa only [heq] using h

private theorem node_tgt_tmr_hash
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (i : Fin node_len.val) :
    let nd := nodes.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_nodes)
    bytesToHash256
      (tmrs.val[nd.tgt_ty.val]'(Nat.lt_of_lt_of_le (hwf.tgt_ty_lt i) hwf.wf_ty.len_le_tmrs)) =
      Simplicity.Merkle.typeRoot (tyDenote (tgtIdx i)) :=
  bytesToHash256_of_toBytesList (node_tgt_tmr_bytes hwf i)

private theorem total_push_of_wp
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {m : RustM (core.result.Result Std.U32 node.NodeError ×
      Slice node.Node × Slice node.NodeRoots × Std.Usize)}
    (h : m ⦃ fun p => ∀ e, p.1 = core.result.Result.Err e →
        p.2.1 = nodes ∧ p.2.2.1 = roots ∧ p.2.2.2 = node_len ⦄) :
    ∃ res nodes' roots' node_len',
      m = ok (res, nodes', roots', node_len') ∧
      (∀ e, res = core.result.Result.Err e →
        nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len) := by
  obtain ⟨⟨res, nodes', roots', node_len'⟩, hm, hrb⟩ := WP.spec_imp_exists h
  exact ⟨res, nodes', roots', node_len', hm, hrb⟩

@[local step] private theorem ty_tmrs_wp
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (ty_len : Std.Usize) (x y : Std.U32) :
    node.ty_tmrs tys tmrs ty_len x y ⦃ fun _ => True ⦄ :=
  WP.exists_imp_spec (let ⟨r, hr⟩ := ty_tmrs_total tys tmrs ty_len x y; ⟨r, hr, trivial⟩)

@[local step] private theorem tmrs_abcd_wp
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (ty_len : Std.Usize) (a b c d p : Std.U32) :
    node.tmrs_abcd tys tmrs ty_len a b c d p ⦃ fun _ => True ⦄ :=
  WP.exists_imp_spec (let ⟨r, hr⟩ := tmrs_abcd_total tys tmrs ty_len a b c d p; ⟨r, hr, trivial⟩)

@[local step] private theorem ty_split_wp
    (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx tag : Std.U32) (err : node.NodeError) :
    node.ty_split tys ty_len idx tag err ⦃ fun _ => True ⦄ :=
  WP.exists_imp_spec (let ⟨r, hr⟩ := ty_split_total tys ty_len idx tag err; ⟨r, hr, trivial⟩)

@[local step] private theorem ty_expect_prod_wp
    (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx left right : Std.U32) :
    node.ty_expect_prod tys ty_len idx left right ⦃ fun _ => True ⦄ :=
  WP.exists_imp_spec (let ⟨r, hr⟩ := ty_expect_prod_total tys ty_len idx left right; ⟨r, hr, trivial⟩)

@[local step] private theorem ty_case_split_wp
    (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx : Std.U32) :
    node.ty_case_split tys ty_len idx ⦃ fun _ => True ⦄ :=
  WP.exists_imp_spec (let ⟨r, hr⟩ := ty_case_split_total tys ty_len idx; ⟨r, hr, trivial⟩)

@[local step] private theorem ty_is_unit_wp
    (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx : Std.U32) :
    node.ty_is_unit tys ty_len idx ⦃ fun _ => True ⦄ :=
  WP.exists_imp_spec (let ⟨r, hr⟩ := ty_is_unit_total tys ty_len idx; ⟨r, hr, trivial⟩)

@[local step] private theorem ty_is_word_wp
    (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx n : Std.U32) :
    node.ty_is_word tys ty_len idx n ⦃ fun _ => True ⦄ :=
  WP.exists_imp_spec (let ⟨r, hr⟩ := ty_is_word_total tys ty_len idx n; ⟨r, hr, trivial⟩)

@[local step] private theorem child_wp
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize) (idx : Std.U32) :
    node.child nodes roots node_len idx ⦃ fun _ => True ⦄ :=
  WP.exists_imp_spec (let ⟨r, hr⟩ := child_total nodes roots node_len idx; ⟨r, hr, trivial⟩)

@[local step] private theorem mk_node_wp (op left right src_ty tgt_ty aux0 : Std.U32) :
    node.mk_node op left right src_ty tgt_ty aux0 ⦃ fun _ => True ⦄ := by
  rw [mk_node_eq, WP.spec_ok]; trivial

@[local step] private theorem mk_roots_wp (cmr imr amr a b : Array Std.U8 32#usize) :
    node.mk_roots cmr imr amr a b ⦃ fun _ => True ⦄ :=
  WP.exists_imp_spec (let ⟨r, hr, _⟩ := mk_roots_spec cmr imr amr a b; ⟨r, hr, trivial⟩)

@[local step] private theorem store_node_wp
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (node_len : Std.Usize) (nd : node.Node) (r : node.NodeRoots) :
    node.store_node nodes roots node_len nd r
      ⦃ fun p => ∀ e, p.1 = core.result.Result.Err e →
          p.2.1 = nodes ∧ p.2.2.1 = roots ∧ p.2.2.2 = node_len ⦄ := by
  obtain ⟨res, n', r', l', h, hspec⟩ := store_node_spec nodes roots node_len nd r
  refine WP.exists_imp_spec ⟨(res, n', r', l'), h, ?_⟩
  intro e he
  by_cases hcap : HasCapacity nodes roots node_len
  · rw [if_pos hcap] at hspec
    obtain ⟨_, hok, _⟩ := hspec
    rw [hok] at he; cases he
  · rw [if_neg hcap] at hspec
    exact hspec.2

-- (1) iden

/-- `node_push_iden` never panics on any inputs, and leaves the arena unchanged on `Err`. -/
theorem node_push_iden_total
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (a : Std.U32) :
    ∃ res nodes' roots' node_len',
      node.node_push_iden tys tmrs ty_len nodes roots node_len a =
        ok (res, nodes', roots', node_len') ∧
      (∀ e, res = core.result.Result.Err e →
        nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len) :=
  total_push_of_wp (by unfold node.node_push_iden; step*; try (rcases t with ⟨_, _⟩; step*))

theorem node_push_iden_refines
    (ty_len node_len : Std.Usize)
    {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (a : Std.U32) :
    ∃ res nodes' roots' node_len',
      node.node_push_iden tys tmrs ty_len nodes roots node_len a =
        ok (res, nodes', roots', node_len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (ha : a.val < ty_len.val),
          PushOk jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote
            idx nodes' roots' node_len'
            { op := node.OP_IDEN, left := 0#u32, right := 0#u32,
              src_ty := a, tgt_ty := a, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
            ⟨a.val, ha⟩ ⟨a.val, ha⟩ .iden
      | core.result.Result.Err _ =>
        ¬ (a.val < ty_len.val ∧ HasCapacity nodes roots node_len) ∧
        PushErr jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len srcIdx tgtIdx denote
          nodes' roots' node_len' := by
  unfold node.node_push_iden
  by_cases ha : a.val < ty_len.val
  · rw [ty_tmrs_ok hwf.wf_ty ha ha, bind_tc_ok]
    set aIdx : Fin ty_len.val := ⟨a.val, ha⟩
    set ta := tmrs.val[a.val]'(Nat.lt_of_lt_of_le ha hwf.wf_ty.len_le_tmrs)
    obtain ⟨imr, himr, himr_b⟩ := cmr_iden_refines
    obtain ⟨amr, hamr, hamr_b⟩ := amr_iden_refines ta
    let tm : Simplicity.Term J (tyDenote aIdx) (tyDenote aIdx) := .iden
    obtain ⟨r1, hr1, hrc, hri, hrihr, hra⟩ :=
      mk_roots_for_term (jr := jr) tm imr imr amr ta ta
        himr_b himr_b
        (by rw [hamr_b, wfTy_tmr_hash hwf.wf_ty aIdx]; rfl)
        (wfTy_tmr_bytes hwf.wf_ty aIdx) (wfTy_tmr_bytes hwf.wf_ty aIdx)
    set nd : node.Node :=
      { op := node.OP_IDEN, left := 0#u32, right := 0#u32,
        src_ty := a, tgt_ty := a, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
    have hop : NodeOpWf jetId tyDenote node_len.val
        (fun k hk => srcIdx ⟨k, hk⟩) (fun k hk => tgtIdx ⟨k, hk⟩) (fun k hk => denote ⟨k, hk⟩)
        nd aIdx aIdx tm :=
      NodeOpWf.iden rfl rfl rfl rfl rfl
    obtain ⟨res, nodes', roots', len', hst, hspec⟩ :=
      store_node_push_refines hwf nd r1 aIdx aIdx tm rfl rfl rfl rfl hop hrc hri hrihr hra
    refine ⟨res, nodes', roots', len', by simp [himr, hamr, hr1, mk_node_eq]; exact hst, ?_⟩
    cases res with
    | Ok idx => exact ⟨ha, hspec.2⟩
    | Err _ => exact ⟨fun ⟨_, hcap⟩ => hspec.2.1 hcap, hspec.2.2⟩
  · rw [ty_tmrs_err hwf.wf_ty (by omega), bind_tc_ok]
    exact ⟨core.result.Result.Err node.NodeError.InvalidType, nodes, roots, node_len,
      rfl, fun ⟨h, _⟩ => ha h, PushErr.of_hwf hwf⟩

-- (2) unit

/-- `node_push_unit` never panics on any inputs, and leaves the arena unchanged on `Err`. -/
theorem node_push_unit_total
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (a unit_ty : Std.U32) :
    ∃ res nodes' roots' node_len',
      node.node_push_unit tys tmrs ty_len nodes roots node_len a unit_ty =
        ok (res, nodes', roots', node_len') ∧
      (∀ e, res = core.result.Result.Err e →
        nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len) :=
  total_push_of_wp (by unfold node.node_push_unit; step*; try (rcases t with ⟨_, _⟩; step*))

theorem node_push_unit_refines
    (ty_len node_len : Std.Usize)
    {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (a unit_ty : Std.U32) :
    ∃ res nodes' roots' node_len',
      node.node_push_unit tys tmrs ty_len nodes roots node_len a unit_ty =
        ok (res, nodes', roots', node_len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (ha : a.val < ty_len.val) (hu : unit_ty.val < ty_len.val)
          (hU : .unit = tyDenote ⟨unit_ty.val, hu⟩),
          PushOk jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote
            idx nodes' roots' node_len'
            { op := node.OP_UNIT, left := 0#u32, right := 0#u32,
              src_ty := a, tgt_ty := unit_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
            ⟨a.val, ha⟩ ⟨unit_ty.val, hu⟩
            (castTerm rfl hU .unit)
      | core.result.Result.Err _ =>
        ¬ (∃ (_ : a.val < ty_len.val) (hu : unit_ty.val < ty_len.val),
              tyDenote ⟨unit_ty.val, hu⟩ = .unit ∧ HasCapacity nodes roots node_len) ∧
        PushErr jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len srcIdx tgtIdx denote
          nodes' roots' node_len' := by
  unfold node.node_push_unit
  by_cases hab : a.val < ty_len.val ∧ unit_ty.val < ty_len.val
  · obtain ⟨ha, hu⟩ := hab
    rw [ty_tmrs_ok hwf.wf_ty ha hu, bind_tc_ok]
    set aIdx : Fin ty_len.val := ⟨a.val, ha⟩
    set uIdx : Fin ty_len.val := ⟨unit_ty.val, hu⟩
    set ta := tmrs.val[a.val]'(Nat.lt_of_lt_of_le ha hwf.wf_ty.len_le_tmrs)
    set tu := tmrs.val[unit_ty.val]'(Nat.lt_of_lt_of_le hu hwf.wf_ty.len_le_tmrs)
    obtain ⟨b, hb, hb_iff⟩ := ty_is_unit_wf hwf.wf_ty unit_ty
    cases b with
    | false =>
      refine ⟨core.result.Result.Err node.NodeError.InvalidType, nodes, roots, node_len,
        by simp [hb], ?_, PushErr.of_hwf hwf⟩
      rintro ⟨_, hu', hU, _⟩
      have htrue : false = true := hb_iff.mpr ⟨hu', hU⟩
      cases htrue
    | true =>
      obtain ⟨_, hU⟩ := hb_iff.mp rfl
      obtain ⟨imr, himr, himr_b⟩ := cmr_unit_refines
      obtain ⟨amr, hamr, hamr_b⟩ := amr_unit_refines ta
      let tm : Simplicity.Term J (tyDenote aIdx) (tyDenote uIdx) := castTerm rfl hU.symm .unit
      obtain ⟨r1, hr1, hrc, hri, hrihr, hra⟩ :=
        mk_roots_for_term (jr := jr) tm imr imr amr ta tu
          (by simp only [tm, cmr_castTerm]; exact himr_b)
          (by simp only [tm, imr_castTerm]; exact himr_b)
          (by simp only [tm, amr_castTerm, Simplicity.Merkle.amr]; rw [hamr_b, wfTy_tmr_hash hwf.wf_ty aIdx])
          (wfTy_tmr_bytes hwf.wf_ty aIdx) (wfTy_tmr_bytes hwf.wf_ty uIdx)
      set nd : node.Node :=
        { op := node.OP_UNIT, left := 0#u32, right := 0#u32,
          src_ty := a, tgt_ty := unit_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
      have hop : NodeOpWf jetId tyDenote node_len.val
          (fun k hk => srcIdx ⟨k, hk⟩) (fun k hk => tgtIdx ⟨k, hk⟩) (fun k hk => denote ⟨k, hk⟩)
          nd aIdx uIdx tm :=
        NodeOpWf.unit hU.symm rfl rfl rfl rfl
      obtain ⟨res, nodes', roots', len', hst, hspec⟩ :=
        store_node_push_refines hwf nd r1 aIdx uIdx tm rfl rfl rfl rfl hop hrc hri hrihr hra
      refine ⟨res, nodes', roots', len', by simp [hb, himr, hamr, hr1, mk_node_eq]; exact hst, ?_⟩
      cases res with
      | Ok idx => exact ⟨ha, hu, hU.symm, hspec.2⟩
      | Err _ => exact ⟨fun ⟨_, _, _, hcap⟩ => hspec.2.1 hcap, hspec.2.2⟩
  · rw [ty_tmrs_err hwf.wf_ty hab, bind_tc_ok]
    exact ⟨core.result.Result.Err node.NodeError.InvalidType, nodes, roots, node_len,
      rfl, fun ⟨ha, hu, _, _⟩ => hab ⟨ha, hu⟩, PushErr.of_hwf hwf⟩

-- (3) injl

/-- `node_push_injl` never panics on any inputs, and leaves the arena unchanged on `Err`. -/
theorem node_push_injl_total
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (t sum_ty : Std.U32) :
    ∃ res nodes' roots' node_len',
      node.node_push_injl tys tmrs ty_len nodes roots node_len t sum_ty =
        ok (res, nodes', roots', node_len') ∧
      (∀ e, res = core.result.Result.Err e →
        nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len) :=
  total_push_of_wp (by
    unfold node.node_push_injl
    step*; try (rcases c with ⟨_, _⟩; step*); try (rcases bc with ⟨_, _⟩; step*)
    try (rcases t1 with ⟨_, _⟩; step*); try (rcases t2 with ⟨_, _⟩; step*))

theorem node_push_injl_refines
    (ty_len node_len : Std.Usize)
    {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (t sum_ty : Std.U32) :
    ∃ res nodes' roots' node_len',
      node.node_push_injl tys tmrs ty_len nodes roots node_len t sum_ty =
        ok (res, nodes', roots', node_len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (ht : t.val < node_len.val) (hsum : sum_ty.val < ty_len.val) (C : Simplicity.Ty)
          (hSum : .sum (tyDenote (tgtIdx ⟨t.val, ht⟩)) C = tyDenote ⟨sum_ty.val, hsum⟩),
          PushOk jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote
            idx nodes' roots' node_len'
            { op := node.OP_INJL, left := t, right := 0#u32,
              src_ty := (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)).src_ty,
              tgt_ty := sum_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
            (srcIdx ⟨t.val, ht⟩) ⟨sum_ty.val, hsum⟩
            (castTerm rfl hSum (.injl (C := C) (denote ⟨t.val, ht⟩)))
      | core.result.Result.Err _ =>
        ¬ (∃ (ht : t.val < node_len.val) (b c : Std.U32),
              IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys sum_ty types.TY_SUM b c ∧
              b.val = (tgtIdx ⟨t.val, ht⟩).val ∧ HasCapacity nodes roots node_len) ∧
        PushErr jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len srcIdx tgtIdx denote
          nodes' roots' node_len' := by
  unfold node.node_push_injl
  by_cases ht : t.val < node_len.val
  · rw [child_wf hwf t, dif_pos ht, bind_tc_ok]
    set tFin : Fin node_len.val := ⟨t.val, ht⟩
    set nt := nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)
    set rt := roots.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_roots)
    obtain ⟨r1, hr1, hr1_spec⟩ :=
      ty_split_wf hwf.wf_ty sum_ty types.TY_SUM node.NodeError.InvalidType
    cases r1 with
    | Err e =>
      exact ⟨core.result.Result.Err e, nodes, roots, node_len, by simp [hr1],
        fun ⟨_, b, c, htag, _, _⟩ => hr1_spec b c htag, PushErr.of_hwf hwf⟩
    | Ok bc =>
      rcases bc with ⟨b, c⟩
      by_cases hbeq : b.val = nt.tgt_ty.val
      · obtain ⟨hsum, hb, hc, hSum0⟩ := hr1_spec.sum_denote hwf.wf_ty
        have hb_fin : (⟨b.val, hb⟩ : Fin ty_len.val) = tgtIdx tFin :=
          Fin.ext (hbeq.trans (hwf.entry_wf tFin).2.1)
        have hSum : .sum (tyDenote (tgtIdx tFin)) (tyDenote ⟨c.val, hc⟩) =
            tyDenote ⟨sum_ty.val, hsum⟩ := by rw [← hb_fin, hSum0]
        have hsrc_lt : nt.src_ty.val < ty_len.val := hwf.src_ty_lt tFin
        set ta := tmrs.val[nt.src_ty.val]'(Nat.lt_of_lt_of_le hsrc_lt hwf.wf_ty.len_le_tmrs)
        set ts := tmrs.val[sum_ty.val]'(Nat.lt_of_lt_of_le hsum hwf.wf_ty.len_le_tmrs)
        set tb := tmrs.val[b.val]'(Nat.lt_of_lt_of_le hb hwf.wf_ty.len_le_tmrs)
        set tc := tmrs.val[c.val]'(Nat.lt_of_lt_of_le hc hwf.wf_ty.len_le_tmrs)
        have htmrs1 : node.ty_tmrs tys tmrs ty_len nt.src_ty sum_ty =
            ok (core.result.Result.Ok (ta, ts)) := ty_tmrs_ok hwf.wf_ty hsrc_lt hsum
        have htmrs2 : node.ty_tmrs tys tmrs ty_len b c =
            ok (core.result.Result.Ok (tb, tc)) := ty_tmrs_ok hwf.wf_ty hb hc
        obtain ⟨imr, himr, himr_b⟩ := cmr_injl_refines rt.imr
        obtain ⟨amr, hamr, hamr_b⟩ := amr_injl_refines ta tb tc rt.amr
        obtain ⟨cmr, hcmr, hcmr_b⟩ := cmr_injl_refines rt.cmr
        have hrt := hwf.child_roots_hash tFin
        let tm : Simplicity.Term J (tyDenote (srcIdx tFin)) (tyDenote ⟨sum_ty.val, hsum⟩) :=
          castTerm rfl hSum (.injl (C := tyDenote ⟨c.val, hc⟩) (denote tFin))
        obtain ⟨r4, hr4, hrc, hri, hrihr, hra⟩ :=
          mk_roots_for_term (jr := jr) tm cmr imr amr ta ts
            (by simp only [tm, cmr_castTerm, Simplicity.Merkle.cmr]; rw [hcmr_b, hrt.1])
            (by simp only [tm, imr_castTerm, Simplicity.Merkle.imr]; rw [himr_b, hrt.2.1])
            (by simp only [tm, amr_castTerm, Simplicity.Merkle.amr]
                rw [hamr_b, node_src_tmr_hash hwf tFin, wfTy_tmr_hash hwf.wf_ty ⟨b.val, hb⟩,
                    hb_fin, wfTy_tmr_hash hwf.wf_ty ⟨c.val, hc⟩, hrt.2.2.2])
            (node_src_tmr_bytes hwf tFin) (wfTy_tmr_bytes hwf.wf_ty ⟨sum_ty.val, hsum⟩)
        set nd : node.Node :=
          { op := node.OP_INJL, left := t, right := 0#u32,
            src_ty := nt.src_ty, tgt_ty := sum_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
        have hop : NodeOpWf jetId tyDenote node_len.val
            (fun k hk => srcIdx ⟨k, hk⟩) (fun k hk => tgtIdx ⟨k, hk⟩) (fun k hk => denote ⟨k, hk⟩)
            nd (srcIdx tFin) ⟨sum_ty.val, hsum⟩ tm :=
          NodeOpWf.injl ht (tyDenote ⟨c.val, hc⟩) rfl hSum rfl rfl rfl
        obtain ⟨res, nodes', roots', len', hst, hspec⟩ :=
          store_node_push_refines hwf nd r4 (srcIdx tFin) ⟨sum_ty.val, hsum⟩ tm
            (hwf.entry_wf tFin).1 rfl rfl rfl hop hrc hri hrihr hra
        refine ⟨res, nodes', roots', len',
          by simp [hr1, hbeq, htmrs1, htmrs2, himr, hamr, hcmr, hr4, mk_node_eq]; exact hst, ?_⟩
        cases res with
        | Ok idx => exact ⟨ht, hsum, tyDenote ⟨c.val, hc⟩, hSum, hspec.2⟩
        | Err _ => exact ⟨fun ⟨_, _, _, _, _, hcap⟩ => hspec.2.1 hcap, hspec.2.2⟩
      · refine ⟨core.result.Result.Err node.NodeError.TypeMismatch, nodes, roots, node_len,
          by simp [hr1, hbeq], ?_, PushErr.of_hwf hwf⟩
        rintro ⟨_, b', c', htag', hb', _⟩
        obtain ⟨rfl, _⟩ := hr1_spec.unique htag'
        exact hbeq (hb'.trans (hwf.entry_wf tFin).2.1.symm)
  · rw [child_wf hwf t, dif_neg ht, bind_tc_ok]
    exact ⟨core.result.Result.Err node.NodeError.InvalidChild, nodes, roots, node_len,
      rfl, fun ⟨h, _⟩ => ht h, PushErr.of_hwf hwf⟩

-- (4) injr

/-- `node_push_injr` never panics on any inputs, and leaves the arena unchanged on `Err`. -/
theorem node_push_injr_total
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (t sum_ty : Std.U32) :
    ∃ res nodes' roots' node_len',
      node.node_push_injr tys tmrs ty_len nodes roots node_len t sum_ty =
        ok (res, nodes', roots', node_len') ∧
      (∀ e, res = core.result.Result.Err e →
        nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len) :=
  total_push_of_wp (by
    unfold node.node_push_injr
    step*; try (rcases c with ⟨_, _⟩; step*); try (rcases bc with ⟨_, _⟩; step*)
    try (rcases t1 with ⟨_, _⟩; step*); try (rcases t2 with ⟨_, _⟩; step*))

theorem node_push_injr_refines
    (ty_len node_len : Std.Usize)
    {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (t sum_ty : Std.U32) :
    ∃ res nodes' roots' node_len',
      node.node_push_injr tys tmrs ty_len nodes roots node_len t sum_ty =
        ok (res, nodes', roots', node_len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (ht : t.val < node_len.val) (hsum : sum_ty.val < ty_len.val) (B : Simplicity.Ty)
          (hSum : .sum B (tyDenote (tgtIdx ⟨t.val, ht⟩)) = tyDenote ⟨sum_ty.val, hsum⟩),
          PushOk jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote
            idx nodes' roots' node_len'
            { op := node.OP_INJR, left := t, right := 0#u32,
              src_ty := (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)).src_ty,
              tgt_ty := sum_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
            (srcIdx ⟨t.val, ht⟩) ⟨sum_ty.val, hsum⟩
            (castTerm rfl hSum (.injr (B := B) (denote ⟨t.val, ht⟩)))
      | core.result.Result.Err _ =>
        ¬ (∃ (ht : t.val < node_len.val) (b c : Std.U32),
              IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys sum_ty types.TY_SUM b c ∧
              c.val = (tgtIdx ⟨t.val, ht⟩).val ∧ HasCapacity nodes roots node_len) ∧
        PushErr jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len srcIdx tgtIdx denote
          nodes' roots' node_len' := by
  unfold node.node_push_injr
  by_cases ht : t.val < node_len.val
  · rw [child_wf hwf t, dif_pos ht, bind_tc_ok]
    set tFin : Fin node_len.val := ⟨t.val, ht⟩
    set nt := nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)
    set rt := roots.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_roots)
    obtain ⟨r1, hr1, hr1_spec⟩ :=
      ty_split_wf hwf.wf_ty sum_ty types.TY_SUM node.NodeError.InvalidType
    cases r1 with
    | Err e =>
      exact ⟨core.result.Result.Err e, nodes, roots, node_len, by simp [hr1],
        fun ⟨_, b, c, htag, _, _⟩ => hr1_spec b c htag, PushErr.of_hwf hwf⟩
    | Ok bc =>
      rcases bc with ⟨b, c⟩
      by_cases hceq : c.val = nt.tgt_ty.val
      · obtain ⟨hsum, hb, hc, hSum0⟩ := hr1_spec.sum_denote hwf.wf_ty
        have hc_fin : (⟨c.val, hc⟩ : Fin ty_len.val) = tgtIdx tFin :=
          Fin.ext (hceq.trans (hwf.entry_wf tFin).2.1)
        have hSum : .sum (tyDenote ⟨b.val, hb⟩) (tyDenote (tgtIdx tFin)) =
            tyDenote ⟨sum_ty.val, hsum⟩ := by rw [← hc_fin, hSum0]
        have hsrc_lt : nt.src_ty.val < ty_len.val := hwf.src_ty_lt tFin
        set ta := tmrs.val[nt.src_ty.val]'(Nat.lt_of_lt_of_le hsrc_lt hwf.wf_ty.len_le_tmrs)
        set ts := tmrs.val[sum_ty.val]'(Nat.lt_of_lt_of_le hsum hwf.wf_ty.len_le_tmrs)
        set tb := tmrs.val[b.val]'(Nat.lt_of_lt_of_le hb hwf.wf_ty.len_le_tmrs)
        set tc := tmrs.val[c.val]'(Nat.lt_of_lt_of_le hc hwf.wf_ty.len_le_tmrs)
        have htmrs1 : node.ty_tmrs tys tmrs ty_len nt.src_ty sum_ty =
            ok (core.result.Result.Ok (ta, ts)) := ty_tmrs_ok hwf.wf_ty hsrc_lt hsum
        have htmrs2 : node.ty_tmrs tys tmrs ty_len b c =
            ok (core.result.Result.Ok (tb, tc)) := ty_tmrs_ok hwf.wf_ty hb hc
        obtain ⟨imr, himr, himr_b⟩ := cmr_injr_refines rt.imr
        obtain ⟨amr, hamr, hamr_b⟩ := amr_injr_refines ta tb tc rt.amr
        obtain ⟨cmr, hcmr, hcmr_b⟩ := cmr_injr_refines rt.cmr
        have hrt := hwf.child_roots_hash tFin
        let tm : Simplicity.Term J (tyDenote (srcIdx tFin)) (tyDenote ⟨sum_ty.val, hsum⟩) :=
          castTerm rfl hSum (.injr (B := tyDenote ⟨b.val, hb⟩) (denote tFin))
        obtain ⟨r4, hr4, hrc, hri, hrihr, hra⟩ :=
          mk_roots_for_term (jr := jr) tm cmr imr amr ta ts
            (by simp only [tm, cmr_castTerm, Simplicity.Merkle.cmr]; rw [hcmr_b, hrt.1])
            (by simp only [tm, imr_castTerm, Simplicity.Merkle.imr]; rw [himr_b, hrt.2.1])
            (by simp only [tm, amr_castTerm, Simplicity.Merkle.amr]
                rw [hamr_b, node_src_tmr_hash hwf tFin, wfTy_tmr_hash hwf.wf_ty ⟨b.val, hb⟩,
                    wfTy_tmr_hash hwf.wf_ty ⟨c.val, hc⟩, hc_fin, hrt.2.2.2])
            (node_src_tmr_bytes hwf tFin) (wfTy_tmr_bytes hwf.wf_ty ⟨sum_ty.val, hsum⟩)
        set nd : node.Node :=
          { op := node.OP_INJR, left := t, right := 0#u32,
            src_ty := nt.src_ty, tgt_ty := sum_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
        have hop : NodeOpWf jetId tyDenote node_len.val
            (fun k hk => srcIdx ⟨k, hk⟩) (fun k hk => tgtIdx ⟨k, hk⟩) (fun k hk => denote ⟨k, hk⟩)
            nd (srcIdx tFin) ⟨sum_ty.val, hsum⟩ tm :=
          NodeOpWf.injr ht (tyDenote ⟨b.val, hb⟩) rfl hSum rfl rfl rfl
        obtain ⟨res, nodes', roots', len', hst, hspec⟩ :=
          store_node_push_refines hwf nd r4 (srcIdx tFin) ⟨sum_ty.val, hsum⟩ tm
            (hwf.entry_wf tFin).1 rfl rfl rfl hop hrc hri hrihr hra
        refine ⟨res, nodes', roots', len',
          by simp [hr1, hceq, htmrs1, htmrs2, himr, hamr, hcmr, hr4, mk_node_eq]; exact hst, ?_⟩
        cases res with
        | Ok idx => exact ⟨ht, hsum, tyDenote ⟨b.val, hb⟩, hSum, hspec.2⟩
        | Err _ => exact ⟨fun ⟨_, _, _, _, _, hcap⟩ => hspec.2.1 hcap, hspec.2.2⟩
      · refine ⟨core.result.Result.Err node.NodeError.TypeMismatch, nodes, roots, node_len,
          by simp [hr1, hceq], ?_, PushErr.of_hwf hwf⟩
        rintro ⟨_, b', c', htag', hc', _⟩
        obtain ⟨_, rfl⟩ := hr1_spec.unique htag'
        exact hceq (hc'.trans (hwf.entry_wf tFin).2.1.symm)
  · rw [child_wf hwf t, dif_neg ht, bind_tc_ok]
    exact ⟨core.result.Result.Err node.NodeError.InvalidChild, nodes, roots, node_len,
      rfl, fun ⟨h, _⟩ => ht h, PushErr.of_hwf hwf⟩

-- (5) take

/-- `node_push_take` never panics on any inputs, and leaves the arena unchanged on `Err`. -/
theorem node_push_take_total
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (t prod_ty : Std.U32) :
    ∃ res nodes' roots' node_len',
      node.node_push_take tys tmrs ty_len nodes roots node_len t prod_ty =
        ok (res, nodes', roots', node_len') ∧
      (∀ e, res = core.result.Result.Err e →
        nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len) :=
  total_push_of_wp (by
    unfold node.node_push_take
    step*; try (rcases c with ⟨_, _⟩; step*); try (rcases ab with ⟨_, _⟩; step*)
    try (rcases t1 with ⟨_, _⟩; step*); try (rcases t2 with ⟨_, _⟩; step*))

theorem node_push_take_refines
    (ty_len node_len : Std.Usize)
    {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (t prod_ty : Std.U32) :
    ∃ res nodes' roots' node_len',
      node.node_push_take tys tmrs ty_len nodes roots node_len t prod_ty =
        ok (res, nodes', roots', node_len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (ht : t.val < node_len.val) (hprod : prod_ty.val < ty_len.val) (B : Simplicity.Ty)
          (hProd : .prod (tyDenote (srcIdx ⟨t.val, ht⟩)) B = tyDenote ⟨prod_ty.val, hprod⟩),
          PushOk jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote
            idx nodes' roots' node_len'
            { op := node.OP_TAKE, left := t, right := 0#u32,
              src_ty := prod_ty,
              tgt_ty := (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)).tgt_ty,
              aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
            ⟨prod_ty.val, hprod⟩ (tgtIdx ⟨t.val, ht⟩)
            (castTerm hProd rfl (.take (B := B) (denote ⟨t.val, ht⟩)))
      | core.result.Result.Err _ =>
        ¬ (∃ (ht : t.val < node_len.val) (a b : Std.U32),
              IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys prod_ty types.TY_PROD a b ∧
              a.val = (srcIdx ⟨t.val, ht⟩).val ∧ HasCapacity nodes roots node_len) ∧
        PushErr jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len srcIdx tgtIdx denote
          nodes' roots' node_len' := by
  unfold node.node_push_take
  by_cases ht : t.val < node_len.val
  · rw [child_wf hwf t, dif_pos ht, bind_tc_ok]
    set tFin : Fin node_len.val := ⟨t.val, ht⟩
    set nt := nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)
    set rt := roots.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_roots)
    obtain ⟨r1, hr1, hr1_spec⟩ :=
      ty_split_wf hwf.wf_ty prod_ty types.TY_PROD node.NodeError.InvalidType
    cases r1 with
    | Err e =>
      exact ⟨core.result.Result.Err e, nodes, roots, node_len, by simp [hr1],
        fun ⟨_, a, b, htag, _, _⟩ => hr1_spec a b htag, PushErr.of_hwf hwf⟩
    | Ok ab =>
      rcases ab with ⟨a, b⟩
      by_cases haeq : a.val = nt.src_ty.val
      · obtain ⟨hprod, ha, hb, hProd0⟩ := hr1_spec.prod_denote hwf.wf_ty
        have ha_fin : (⟨a.val, ha⟩ : Fin ty_len.val) = srcIdx tFin :=
          Fin.ext (haeq.trans (hwf.entry_wf tFin).1)
        have hProd : .prod (tyDenote (srcIdx tFin)) (tyDenote ⟨b.val, hb⟩) =
            tyDenote ⟨prod_ty.val, hprod⟩ := by rw [← ha_fin, hProd0]
        have htgt_lt : nt.tgt_ty.val < ty_len.val := hwf.tgt_ty_lt tFin
        set tp := tmrs.val[prod_ty.val]'(Nat.lt_of_lt_of_le hprod hwf.wf_ty.len_le_tmrs)
        set tc := tmrs.val[nt.tgt_ty.val]'(Nat.lt_of_lt_of_le htgt_lt hwf.wf_ty.len_le_tmrs)
        set ta := tmrs.val[a.val]'(Nat.lt_of_lt_of_le ha hwf.wf_ty.len_le_tmrs)
        set tb := tmrs.val[b.val]'(Nat.lt_of_lt_of_le hb hwf.wf_ty.len_le_tmrs)
        have htmrs1 : node.ty_tmrs tys tmrs ty_len prod_ty nt.tgt_ty =
            ok (core.result.Result.Ok (tp, tc)) := ty_tmrs_ok hwf.wf_ty hprod htgt_lt
        have htmrs2 : node.ty_tmrs tys tmrs ty_len a b =
            ok (core.result.Result.Ok (ta, tb)) := ty_tmrs_ok hwf.wf_ty ha hb
        obtain ⟨imr, himr, himr_b⟩ := cmr_take_refines rt.imr
        obtain ⟨amr, hamr, hamr_b⟩ := amr_take_refines ta tb tc rt.amr
        obtain ⟨cmr, hcmr, hcmr_b⟩ := cmr_take_refines rt.cmr
        have hrt := hwf.child_roots_hash tFin
        let tm : Simplicity.Term J (tyDenote ⟨prod_ty.val, hprod⟩) (tyDenote (tgtIdx tFin)) :=
          castTerm hProd rfl (.take (B := tyDenote ⟨b.val, hb⟩) (denote tFin))
        obtain ⟨r4, hr4, hrc, hri, hrihr, hra⟩ :=
          mk_roots_for_term (jr := jr) tm cmr imr amr tp tc
            (by simp only [tm, cmr_castTerm, Simplicity.Merkle.cmr]; rw [hcmr_b, hrt.1])
            (by simp only [tm, imr_castTerm, Simplicity.Merkle.imr]; rw [himr_b, hrt.2.1])
            (by simp only [tm, amr_castTerm, Simplicity.Merkle.amr]
                rw [hamr_b, wfTy_tmr_hash hwf.wf_ty ⟨a.val, ha⟩, ha_fin,
                    wfTy_tmr_hash hwf.wf_ty ⟨b.val, hb⟩, node_tgt_tmr_hash hwf tFin, hrt.2.2.2])
            (wfTy_tmr_bytes hwf.wf_ty ⟨prod_ty.val, hprod⟩) (node_tgt_tmr_bytes hwf tFin)
        set nd : node.Node :=
          { op := node.OP_TAKE, left := t, right := 0#u32,
            src_ty := prod_ty, tgt_ty := nt.tgt_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
        have hop : NodeOpWf jetId tyDenote node_len.val
            (fun k hk => srcIdx ⟨k, hk⟩) (fun k hk => tgtIdx ⟨k, hk⟩) (fun k hk => denote ⟨k, hk⟩)
            nd ⟨prod_ty.val, hprod⟩ (tgtIdx tFin) tm :=
          NodeOpWf.take ht (tyDenote ⟨b.val, hb⟩) hProd rfl rfl rfl rfl
        obtain ⟨res, nodes', roots', len', hst, hspec⟩ :=
          store_node_push_refines hwf nd r4 ⟨prod_ty.val, hprod⟩ (tgtIdx tFin) tm
            rfl (hwf.entry_wf tFin).2.1 rfl rfl hop hrc hri hrihr hra
        refine ⟨res, nodes', roots', len',
          by simp [hr1, haeq, htmrs1, htmrs2, himr, hamr, hcmr, hr4, mk_node_eq]; exact hst, ?_⟩
        cases res with
        | Ok idx => exact ⟨ht, hprod, tyDenote ⟨b.val, hb⟩, hProd, hspec.2⟩
        | Err _ => exact ⟨fun ⟨_, _, _, _, _, hcap⟩ => hspec.2.1 hcap, hspec.2.2⟩
      · refine ⟨core.result.Result.Err node.NodeError.TypeMismatch, nodes, roots, node_len,
          by simp [hr1, haeq], ?_, PushErr.of_hwf hwf⟩
        rintro ⟨_, a', b', htag', ha', _⟩
        obtain ⟨rfl, _⟩ := hr1_spec.unique htag'
        exact haeq (ha'.trans (hwf.entry_wf tFin).1.symm)
  · rw [child_wf hwf t, dif_neg ht, bind_tc_ok]
    exact ⟨core.result.Result.Err node.NodeError.InvalidChild, nodes, roots, node_len,
      rfl, fun ⟨h, _⟩ => ht h, PushErr.of_hwf hwf⟩

-- (6) drop

/-- `node_push_drop` never panics on any inputs, and leaves the arena unchanged on `Err`. -/
theorem node_push_drop_total
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (t prod_ty : Std.U32) :
    ∃ res nodes' roots' node_len',
      node.node_push_drop tys tmrs ty_len nodes roots node_len t prod_ty =
        ok (res, nodes', roots', node_len') ∧
      (∀ e, res = core.result.Result.Err e →
        nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len) :=
  total_push_of_wp (by
    unfold node.node_push_drop
    step*; try (rcases c with ⟨_, _⟩; step*); try (rcases ab with ⟨_, _⟩; step*)
    try (rcases t1 with ⟨_, _⟩; step*); try (rcases t2 with ⟨_, _⟩; step*))

theorem node_push_drop_refines
    (ty_len node_len : Std.Usize)
    {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (t prod_ty : Std.U32) :
    ∃ res nodes' roots' node_len',
      node.node_push_drop tys tmrs ty_len nodes roots node_len t prod_ty =
        ok (res, nodes', roots', node_len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (ht : t.val < node_len.val) (hprod : prod_ty.val < ty_len.val) (A : Simplicity.Ty)
          (hProd : .prod A (tyDenote (srcIdx ⟨t.val, ht⟩)) = tyDenote ⟨prod_ty.val, hprod⟩),
          PushOk jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote
            idx nodes' roots' node_len'
            { op := node.OP_DROP, left := t, right := 0#u32,
              src_ty := prod_ty,
              tgt_ty := (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)).tgt_ty,
              aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
            ⟨prod_ty.val, hprod⟩ (tgtIdx ⟨t.val, ht⟩)
            (castTerm hProd rfl (.drop (A := A) (denote ⟨t.val, ht⟩)))
      | core.result.Result.Err _ =>
        ¬ (∃ (ht : t.val < node_len.val) (a b : Std.U32),
              IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys prod_ty types.TY_PROD a b ∧
              b.val = (srcIdx ⟨t.val, ht⟩).val ∧ HasCapacity nodes roots node_len) ∧
        PushErr jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len srcIdx tgtIdx denote
          nodes' roots' node_len' := by
  unfold node.node_push_drop
  by_cases ht : t.val < node_len.val
  · rw [child_wf hwf t, dif_pos ht, bind_tc_ok]
    set tFin : Fin node_len.val := ⟨t.val, ht⟩
    set nt := nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)
    set rt := roots.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_roots)
    obtain ⟨r1, hr1, hr1_spec⟩ :=
      ty_split_wf hwf.wf_ty prod_ty types.TY_PROD node.NodeError.InvalidType
    cases r1 with
    | Err e =>
      exact ⟨core.result.Result.Err e, nodes, roots, node_len, by simp [hr1],
        fun ⟨_, a, b, htag, _, _⟩ => hr1_spec a b htag, PushErr.of_hwf hwf⟩
    | Ok ab =>
      rcases ab with ⟨a, b⟩
      by_cases hbeq : b.val = nt.src_ty.val
      · obtain ⟨hprod, ha, hb, hProd0⟩ := hr1_spec.prod_denote hwf.wf_ty
        have hb_fin : (⟨b.val, hb⟩ : Fin ty_len.val) = srcIdx tFin :=
          Fin.ext (hbeq.trans (hwf.entry_wf tFin).1)
        have hProd : .prod (tyDenote ⟨a.val, ha⟩) (tyDenote (srcIdx tFin)) =
            tyDenote ⟨prod_ty.val, hprod⟩ := by rw [← hb_fin, hProd0]
        have htgt_lt : nt.tgt_ty.val < ty_len.val := hwf.tgt_ty_lt tFin
        set tp := tmrs.val[prod_ty.val]'(Nat.lt_of_lt_of_le hprod hwf.wf_ty.len_le_tmrs)
        set tc := tmrs.val[nt.tgt_ty.val]'(Nat.lt_of_lt_of_le htgt_lt hwf.wf_ty.len_le_tmrs)
        set ta := tmrs.val[a.val]'(Nat.lt_of_lt_of_le ha hwf.wf_ty.len_le_tmrs)
        set tb := tmrs.val[b.val]'(Nat.lt_of_lt_of_le hb hwf.wf_ty.len_le_tmrs)
        have htmrs1 : node.ty_tmrs tys tmrs ty_len prod_ty nt.tgt_ty =
            ok (core.result.Result.Ok (tp, tc)) := ty_tmrs_ok hwf.wf_ty hprod htgt_lt
        have htmrs2 : node.ty_tmrs tys tmrs ty_len a b =
            ok (core.result.Result.Ok (ta, tb)) := ty_tmrs_ok hwf.wf_ty ha hb
        obtain ⟨imr, himr, himr_b⟩ := cmr_drop_refines rt.imr
        obtain ⟨amr, hamr, hamr_b⟩ := amr_drop_refines ta tb tc rt.amr
        obtain ⟨cmr, hcmr, hcmr_b⟩ := cmr_drop_refines rt.cmr
        have hrt := hwf.child_roots_hash tFin
        let tm : Simplicity.Term J (tyDenote ⟨prod_ty.val, hprod⟩) (tyDenote (tgtIdx tFin)) :=
          castTerm hProd rfl (.drop (A := tyDenote ⟨a.val, ha⟩) (denote tFin))
        obtain ⟨r4, hr4, hrc, hri, hrihr, hra⟩ :=
          mk_roots_for_term (jr := jr) tm cmr imr amr tp tc
            (by simp only [tm, cmr_castTerm, Simplicity.Merkle.cmr]; rw [hcmr_b, hrt.1])
            (by simp only [tm, imr_castTerm, Simplicity.Merkle.imr]; rw [himr_b, hrt.2.1])
            (by simp only [tm, amr_castTerm, Simplicity.Merkle.amr]
                rw [hamr_b, wfTy_tmr_hash hwf.wf_ty ⟨a.val, ha⟩,
                    wfTy_tmr_hash hwf.wf_ty ⟨b.val, hb⟩, hb_fin,
                    node_tgt_tmr_hash hwf tFin, hrt.2.2.2])
            (wfTy_tmr_bytes hwf.wf_ty ⟨prod_ty.val, hprod⟩) (node_tgt_tmr_bytes hwf tFin)
        set nd : node.Node :=
          { op := node.OP_DROP, left := t, right := 0#u32,
            src_ty := prod_ty, tgt_ty := nt.tgt_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
        have hop : NodeOpWf jetId tyDenote node_len.val
            (fun k hk => srcIdx ⟨k, hk⟩) (fun k hk => tgtIdx ⟨k, hk⟩) (fun k hk => denote ⟨k, hk⟩)
            nd ⟨prod_ty.val, hprod⟩ (tgtIdx tFin) tm :=
          NodeOpWf.drop ht (tyDenote ⟨a.val, ha⟩) hProd rfl rfl rfl rfl
        obtain ⟨res, nodes', roots', len', hst, hspec⟩ :=
          store_node_push_refines hwf nd r4 ⟨prod_ty.val, hprod⟩ (tgtIdx tFin) tm
            rfl (hwf.entry_wf tFin).2.1 rfl rfl hop hrc hri hrihr hra
        refine ⟨res, nodes', roots', len',
          by simp [hr1, hbeq, htmrs1, htmrs2, himr, hamr, hcmr, hr4, mk_node_eq]; exact hst, ?_⟩
        cases res with
        | Ok idx => exact ⟨ht, hprod, tyDenote ⟨a.val, ha⟩, hProd, hspec.2⟩
        | Err _ => exact ⟨fun ⟨_, _, _, _, _, hcap⟩ => hspec.2.1 hcap, hspec.2.2⟩
      · refine ⟨core.result.Result.Err node.NodeError.TypeMismatch, nodes, roots, node_len,
          by simp [hr1, hbeq], ?_, PushErr.of_hwf hwf⟩
        rintro ⟨_, a', b', htag', hb', _⟩
        obtain ⟨_, rfl⟩ := hr1_spec.unique htag'
        exact hbeq (hb'.trans (hwf.entry_wf tFin).1.symm)
  · rw [child_wf hwf t, dif_neg ht, bind_tc_ok]
    exact ⟨core.result.Result.Err node.NodeError.InvalidChild, nodes, roots, node_len,
      rfl, fun ⟨h, _⟩ => ht h, PushErr.of_hwf hwf⟩

-- (7) comp

/-- `node_push_comp` never panics on any inputs, and leaves the arena unchanged on `Err`. -/
theorem node_push_comp_total
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (s t : Std.U32) :
    ∃ res nodes' roots' node_len',
      node.node_push_comp tys tmrs ty_len nodes roots node_len s t =
        ok (res, nodes', roots', node_len') ∧
      (∀ e, res = core.result.Result.Err e →
        nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len) :=
  total_push_of_wp (by
    unfold node.node_push_comp
    step*; try (rcases c with ⟨_, _⟩; step*); try (rcases c1 with ⟨_, _⟩; step*)
    try (rcases t1 with ⟨_, _⟩; step*); try (rcases t2 with ⟨_, _⟩; step*))

theorem node_push_comp_refines
    (ty_len node_len : Std.Usize)
    {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (s t : Std.U32) :
    ∃ res nodes' roots' node_len',
      node.node_push_comp tys tmrs ty_len nodes roots node_len s t =
        ok (res, nodes', roots', node_len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (hs : s.val < node_len.val) (ht : t.val < node_len.val)
          (hmid : tgtIdx ⟨s.val, hs⟩ = srcIdx ⟨t.val, ht⟩),
          PushOk jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote
            idx nodes' roots' node_len'
            { op := node.OP_COMP, left := s, right := t,
              src_ty := (nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes)).src_ty,
              tgt_ty := (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)).tgt_ty,
              aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
            (srcIdx ⟨s.val, hs⟩) (tgtIdx ⟨t.val, ht⟩)
            (.comp (denote ⟨s.val, hs⟩)
                   (castTerm (congrArg tyDenote hmid.symm) rfl (denote ⟨t.val, ht⟩)))
      | core.result.Result.Err _ =>
        ¬ (∃ (hs : s.val < node_len.val) (ht : t.val < node_len.val),
              tgtIdx ⟨s.val, hs⟩ = srcIdx ⟨t.val, ht⟩ ∧ HasCapacity nodes roots node_len) ∧
        PushErr jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len srcIdx tgtIdx denote
          nodes' roots' node_len' := by
  unfold node.node_push_comp
  by_cases hs : s.val < node_len.val
  · rw [child_wf hwf s, dif_pos hs, bind_tc_ok]
    set sFin : Fin node_len.val := ⟨s.val, hs⟩
    set ns := nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes)
    set rs := roots.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_roots)
    by_cases ht : t.val < node_len.val
    · have hct : node.child nodes roots node_len t =
          ok (core.result.Result.Ok
            (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes),
             roots.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_roots))) := by
        rw [child_wf hwf t, dif_pos ht]
      set tFin : Fin node_len.val := ⟨t.val, ht⟩
      set nt := nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)
      set rt := roots.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_roots)
      by_cases hmeq : ns.tgt_ty.val = nt.src_ty.val
      · have hmid : tgtIdx sFin = srcIdx tFin :=
          Fin.ext (by rw [← (hwf.entry_wf sFin).2.1, hmeq, (hwf.entry_wf tFin).1])
        have hsrc_lt : ns.src_ty.val < ty_len.val := hwf.src_ty_lt sFin
        have htgt_lt : nt.tgt_ty.val < ty_len.val := hwf.tgt_ty_lt tFin
        have hmid_lt : ns.tgt_ty.val < ty_len.val := hwf.tgt_ty_lt sFin
        set ta := tmrs.val[ns.src_ty.val]'(Nat.lt_of_lt_of_le hsrc_lt hwf.wf_ty.len_le_tmrs)
        set tc := tmrs.val[nt.tgt_ty.val]'(Nat.lt_of_lt_of_le htgt_lt hwf.wf_ty.len_le_tmrs)
        set tb := tmrs.val[ns.tgt_ty.val]'(Nat.lt_of_lt_of_le hmid_lt hwf.wf_ty.len_le_tmrs)
        have htmrs1 : node.ty_tmrs tys tmrs ty_len ns.src_ty nt.tgt_ty =
            ok (core.result.Result.Ok (ta, tc)) := ty_tmrs_ok hwf.wf_ty hsrc_lt htgt_lt
        have htmrs2 : node.ty_tmrs tys tmrs ty_len ns.tgt_ty ns.tgt_ty =
            ok (core.result.Result.Ok (tb, tb)) := ty_tmrs_ok hwf.wf_ty hmid_lt hmid_lt
        obtain ⟨imr, himr, himr_b⟩ := cmr_comp_refines rs.imr rt.imr
        obtain ⟨amr, hamr, hamr_b⟩ := amr_comp_refines ta tb tc rs.amr rt.amr
        obtain ⟨cmr, hcmr, hcmr_b⟩ := cmr_comp_refines rs.cmr rt.cmr
        have hrs := hwf.child_roots_hash sFin
        have hrt := hwf.child_roots_hash tFin
        let tm : Simplicity.Term J (tyDenote (srcIdx sFin)) (tyDenote (tgtIdx tFin)) :=
          .comp (denote sFin) (castTerm (congrArg tyDenote hmid.symm) rfl (denote tFin))
        obtain ⟨r4, hr4, hrc, hri, hrihr, hra⟩ :=
          mk_roots_for_term (jr := jr) tm cmr imr amr ta tc
            (by simp only [tm, Simplicity.Merkle.cmr, cmr_castTerm]; rw [hcmr_b, hrs.1, hrt.1])
            (by simp only [tm, Simplicity.Merkle.imr, imr_castTerm]; rw [himr_b, hrs.2.1, hrt.2.1])
            (by simp only [tm, Simplicity.Merkle.amr, amr_castTerm]
                rw [hamr_b, node_src_tmr_hash hwf sFin, node_tgt_tmr_hash hwf sFin,
                    node_tgt_tmr_hash hwf tFin, hrs.2.2.2, hrt.2.2.2])
            (node_src_tmr_bytes hwf sFin) (node_tgt_tmr_bytes hwf tFin)
        set nd : node.Node :=
          { op := node.OP_COMP, left := s, right := t,
            src_ty := ns.src_ty, tgt_ty := nt.tgt_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
        have hop : NodeOpWf jetId tyDenote node_len.val
            (fun k hk => srcIdx ⟨k, hk⟩) (fun k hk => tgtIdx ⟨k, hk⟩) (fun k hk => denote ⟨k, hk⟩)
            nd (srcIdx sFin) (tgtIdx tFin) tm :=
          NodeOpWf.comp (nd := nd) hs ht rfl hmid rfl rfl rfl
        obtain ⟨res, nodes', roots', len', hst, hspec⟩ :=
          store_node_push_refines hwf nd r4 (srcIdx sFin) (tgtIdx tFin) tm
            (hwf.entry_wf sFin).1 (hwf.entry_wf tFin).2.1 rfl rfl hop hrc hri hrihr hra
        refine ⟨res, nodes', roots', len',
          by simp [hct, hmeq, htmrs1, htmrs2, himr, hamr, hcmr, hr4, mk_node_eq]; exact hst, ?_⟩
        cases res with
        | Ok idx => exact ⟨hs, ht, hmid, hspec.2⟩
        | Err _ => exact ⟨fun ⟨_, _, _, hcap⟩ => hspec.2.1 hcap, hspec.2.2⟩
      · refine ⟨core.result.Result.Err node.NodeError.TypeMismatch, nodes, roots, node_len,
          by simp [hct, hmeq], ?_, PushErr.of_hwf hwf⟩
        rintro ⟨_, _, hmid, _⟩
        exact hmeq ((hwf.entry_wf sFin).2.1.trans ((congrArg Fin.val hmid).trans (hwf.entry_wf tFin).1.symm))
    · have hct : node.child nodes roots node_len t =
          ok (core.result.Result.Err node.NodeError.InvalidChild) := by
        rw [child_wf hwf t, dif_neg ht]
      exact ⟨core.result.Result.Err node.NodeError.InvalidChild, nodes, roots, node_len,
        by simp [hct], fun ⟨_, h, _⟩ => ht h, PushErr.of_hwf hwf⟩
  · rw [child_wf hwf s, dif_neg hs, bind_tc_ok]
    exact ⟨core.result.Result.Err node.NodeError.InvalidChild, nodes, roots, node_len,
      rfl, fun ⟨h, _⟩ => hs h, PushErr.of_hwf hwf⟩

-- (8) case

/-- `node_push_case` never panics on any inputs, and leaves the arena unchanged on `Err`. -/
theorem node_push_case_total
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (s t prod_ab_c : Std.U32) :
    ∃ res nodes' roots' node_len',
      node.node_push_case tys tmrs ty_len nodes roots node_len s t prod_ab_c =
        ok (res, nodes', roots', node_len') ∧
      (∀ e, res = core.result.Result.Err e →
        nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len) :=
  total_push_of_wp (by
    unfold node.node_push_case
    step*; try (rcases c with ⟨_, _⟩; step*); try (rcases c1 with ⟨_, _⟩; step*)
    try (rcases abc with ⟨_, _, _⟩; step*); try (rcases t1 with ⟨_, _, _, _, _⟩; step*))

theorem node_push_case_refines
    (ty_len node_len : Std.Usize)
    {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (s t prod_ab_c : Std.U32) :
    ∃ res nodes' roots' node_len',
      node.node_push_case tys tmrs ty_len nodes roots node_len s t prod_ab_c =
        ok (res, nodes', roots', node_len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (hs : s.val < node_len.val) (ht : t.val < node_len.val)
          (hp : prod_ab_c.val < ty_len.val) (A B C : Simplicity.Ty)
          (hP : .prod (.sum A B) C = tyDenote ⟨prod_ab_c.val, hp⟩)
          (hsSrc : tyDenote (srcIdx ⟨s.val, hs⟩) = .prod A C)
          (htSrc : tyDenote (srcIdx ⟨t.val, ht⟩) = .prod B C)
          (htTgt : tgtIdx ⟨t.val, ht⟩ = tgtIdx ⟨s.val, hs⟩),
          PushOk jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote
            idx nodes' roots' node_len'
            { op := node.OP_CASE, left := s, right := t, src_ty := prod_ab_c,
              tgt_ty := (nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes)).tgt_ty,
              aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
            ⟨prod_ab_c.val, hp⟩ (tgtIdx ⟨s.val, hs⟩)
            (castTerm hP rfl
              (.case (castTerm hsSrc rfl (denote ⟨s.val, hs⟩))
                     (castTerm htSrc (congrArg tyDenote htTgt) (denote ⟨t.val, ht⟩))))
      | core.result.Result.Err _ =>
        ¬ (∃ (hs : s.val < node_len.val) (ht : t.val < node_len.val) (a b c : Std.U32),
              IsCaseSrc tys ty_len.val hwf.wf_ty.len_le_tys prod_ab_c a b c ∧
              IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys
                (nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes)).src_ty types.TY_PROD a c ∧
              IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys
                (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)).src_ty types.TY_PROD b c ∧
              tgtIdx ⟨s.val, hs⟩ = tgtIdx ⟨t.val, ht⟩ ∧ HasCapacity nodes roots node_len) ∧
        PushErr jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len srcIdx tgtIdx denote
          nodes' roots' node_len' := by
  unfold node.node_push_case
  by_cases hs : s.val < node_len.val
  · rw [child_wf hwf s, dif_pos hs, bind_tc_ok]
    set sFin : Fin node_len.val := ⟨s.val, hs⟩
    set ns := nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes)
    set rs := roots.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_roots)
    by_cases ht : t.val < node_len.val
    · have hct : node.child nodes roots node_len t =
          ok (core.result.Result.Ok
            (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes),
             roots.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_roots))) := by
        rw [child_wf hwf t, dif_pos ht]
      set tFin : Fin node_len.val := ⟨t.val, ht⟩
      set nt := nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)
      set rt := roots.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_roots)
      obtain ⟨r2, hr2, hr2_spec⟩ := ty_case_split_wf hwf.wf_ty prod_ab_c
      cases r2 with
      | Err e =>
        exact ⟨core.result.Result.Err e, nodes, roots, node_len, by simp [hct, hr2],
          fun ⟨_, _, a, b, c, hcs, _⟩ => hr2_spec a b c hcs, PushErr.of_hwf hwf⟩
      | Ok abc =>
        rcases abc with ⟨a, b, c⟩
        obtain ⟨r3, hr3, hr3_spec⟩ := ty_expect_prod_wf hwf.wf_ty ns.src_ty a c
        cases r3 with
        | Err e =>
          refine ⟨core.result.Result.Err e, nodes, roots, node_len, by simp [hct, hr2, hr3],
            ?_, PushErr.of_hwf hwf⟩
          rintro ⟨_, _, a', b', c', hcs', hsp', _⟩
          obtain ⟨rfl, rfl, rfl⟩ := hr2_spec.unique hcs'
          exact hr3_spec hsp'
        | Ok _ =>
          obtain ⟨r4, hr4, hr4_spec⟩ := ty_expect_prod_wf hwf.wf_ty nt.src_ty b c
          cases r4 with
          | Err e =>
            refine ⟨core.result.Result.Err e, nodes, roots, node_len, by simp [hct, hr2, hr3, hr4],
              ?_, PushErr.of_hwf hwf⟩
            rintro ⟨_, _, a', b', c', hcs', _, htp', _⟩
            obtain ⟨rfl, rfl, rfl⟩ := hr2_spec.unique hcs'
            exact hr4_spec htp'
          | Ok _ =>
            by_cases hdeq : ns.tgt_ty.val = nt.tgt_ty.val
            · obtain ⟨hp, ha, hb, hc, hP0⟩ := hr2_spec.denote hwf.wf_ty
              obtain ⟨hsSrcLt, _, _, hsSrc0⟩ := hr3_spec.prod_denote hwf.wf_ty
              obtain ⟨htSrcLt, _, _, htSrc0⟩ := hr4_spec.prod_denote hwf.wf_ty
              have hsSrcFin : (⟨ns.src_ty.val, hsSrcLt⟩ : Fin ty_len.val) = srcIdx sFin :=
                Fin.ext (hwf.entry_wf sFin).1
              have htSrcFin : (⟨nt.src_ty.val, htSrcLt⟩ : Fin ty_len.val) = srcIdx tFin :=
                Fin.ext (hwf.entry_wf tFin).1
              have hsSrc : tyDenote (srcIdx sFin) =
                  .prod (tyDenote ⟨a.val, ha⟩) (tyDenote ⟨c.val, hc⟩) := by
                rw [← hsSrcFin, hsSrc0]
              have htSrc : tyDenote (srcIdx tFin) =
                  .prod (tyDenote ⟨b.val, hb⟩) (tyDenote ⟨c.val, hc⟩) := by
                rw [← htSrcFin, htSrc0]
              have htTgt : tgtIdx tFin = tgtIdx sFin :=
                Fin.ext (by rw [← (hwf.entry_wf tFin).2.1, ← hdeq, (hwf.entry_wf sFin).2.1])
              have hdLt : ns.tgt_ty.val < ty_len.val := hwf.tgt_ty_lt sFin
              set ta := tmrs.val[a.val]'(Nat.lt_of_lt_of_le ha hwf.wf_ty.len_le_tmrs)
              set tb := tmrs.val[b.val]'(Nat.lt_of_lt_of_le hb hwf.wf_ty.len_le_tmrs)
              set tc := tmrs.val[c.val]'(Nat.lt_of_lt_of_le hc hwf.wf_ty.len_le_tmrs)
              set td := tmrs.val[ns.tgt_ty.val]'(Nat.lt_of_lt_of_le hdLt hwf.wf_ty.len_le_tmrs)
              set tp := tmrs.val[prod_ab_c.val]'(Nat.lt_of_lt_of_le hp hwf.wf_ty.len_le_tmrs)
              have htmrs : node.tmrs_abcd tys tmrs ty_len a b c ns.tgt_ty prod_ab_c =
                  ok (core.result.Result.Ok (ta, tb, tc, td, tp)) :=
                tmrs_abcd_ok hwf.wf_ty ha hb hc hdLt hp
              obtain ⟨imr, himr, himr_b⟩ := cmr_case_refines rs.imr rt.imr
              obtain ⟨amr, hamr, hamr_b⟩ := amr_case_refines ta tb tc td rs.amr rt.amr
              obtain ⟨cmr, hcmr, hcmr_b⟩ := cmr_case_refines rs.cmr rt.cmr
              have hrs := hwf.child_roots_hash sFin
              have hrt := hwf.child_roots_hash tFin
              let tm : Simplicity.Term J (tyDenote ⟨prod_ab_c.val, hp⟩) (tyDenote (tgtIdx sFin)) :=
                castTerm hP0.symm rfl
                  (.case (castTerm hsSrc rfl (denote sFin))
                         (castTerm htSrc (congrArg tyDenote htTgt) (denote tFin)))
              obtain ⟨r6, hr6, hrc, hri, hrihr, hra⟩ :=
                mk_roots_for_term (jr := jr) tm cmr imr amr tp td
                  (by simp only [tm, cmr_castTerm, Simplicity.Merkle.cmr]; rw [hcmr_b, hrs.1, hrt.1])
                  (by simp only [tm, imr_castTerm, Simplicity.Merkle.imr]; rw [himr_b, hrs.2.1, hrt.2.1])
                  (by simp only [tm, amr_castTerm, Simplicity.Merkle.amr]
                      rw [hamr_b, wfTy_tmr_hash hwf.wf_ty ⟨a.val, ha⟩,
                          wfTy_tmr_hash hwf.wf_ty ⟨b.val, hb⟩, wfTy_tmr_hash hwf.wf_ty ⟨c.val, hc⟩,
                          node_tgt_tmr_hash hwf sFin, hrs.2.2.2, hrt.2.2.2])
                  (wfTy_tmr_bytes hwf.wf_ty ⟨prod_ab_c.val, hp⟩) (node_tgt_tmr_bytes hwf sFin)
              set nd : node.Node :=
                { op := node.OP_CASE, left := s, right := t, src_ty := prod_ab_c,
                  tgt_ty := ns.tgt_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
              have hop : NodeOpWf jetId tyDenote node_len.val
                  (fun k hk => srcIdx ⟨k, hk⟩) (fun k hk => tgtIdx ⟨k, hk⟩) (fun k hk => denote ⟨k, hk⟩)
                  nd ⟨prod_ab_c.val, hp⟩ (tgtIdx sFin) tm :=
                NodeOpWf.case (nd := nd) hs ht (tyDenote ⟨a.val, ha⟩) (tyDenote ⟨b.val, hb⟩)
                  (tyDenote ⟨c.val, hc⟩) hP0.symm hsSrc htSrc rfl htTgt rfl rfl
              obtain ⟨res, nodes', roots', len', hst, hspec⟩ :=
                store_node_push_refines hwf nd r6 ⟨prod_ab_c.val, hp⟩ (tgtIdx sFin) tm
                  rfl (hwf.entry_wf sFin).2.1 rfl rfl hop hrc hri hrihr hra
              refine ⟨res, nodes', roots', len',
                by simp [hct, hr2, hr3, hr4, hdeq, htmrs, himr, hamr, hcmr, hr6, mk_node_eq]; exact hst, ?_⟩
              cases res with
              | Ok idx =>
                exact ⟨hs, ht, hp, tyDenote ⟨a.val, ha⟩, tyDenote ⟨b.val, hb⟩, tyDenote ⟨c.val, hc⟩,
                  hP0.symm, hsSrc, htSrc, htTgt, hspec.2⟩
              | Err _ => exact ⟨fun ⟨_, _, _, _, _, _, _, _, _, hcap⟩ => hspec.2.1 hcap, hspec.2.2⟩
            · refine ⟨core.result.Result.Err node.NodeError.TypeMismatch, nodes, roots, node_len,
                by simp [hct, hr2, hr3, hr4, hdeq], ?_, PushErr.of_hwf hwf⟩
              rintro ⟨_, _, _, _, _, _, _, _, hteq, _⟩
              exact hdeq ((hwf.entry_wf sFin).2.1.trans ((congrArg Fin.val hteq).trans (hwf.entry_wf tFin).2.1.symm))
    · have hct : node.child nodes roots node_len t =
          ok (core.result.Result.Err node.NodeError.InvalidChild) := by
        rw [child_wf hwf t, dif_neg ht]
      exact ⟨core.result.Result.Err node.NodeError.InvalidChild, nodes, roots, node_len,
        by simp [hct], fun ⟨_, h, _⟩ => ht h, PushErr.of_hwf hwf⟩
  · rw [child_wf hwf s, dif_neg hs, bind_tc_ok]
    exact ⟨core.result.Result.Err node.NodeError.InvalidChild, nodes, roots, node_len,
      rfl, fun ⟨h, _⟩ => hs h, PushErr.of_hwf hwf⟩

-- (9) assertl

/-- `node_push_assertl` never panics on any inputs, and leaves the arena unchanged on `Err`. -/
theorem node_push_assertl_total
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (s : Std.U32) (cmr_r : Array Std.U8 32#usize) (prod_ab_c : Std.U32) :
    ∃ res nodes' roots' node_len',
      node.node_push_assertl tys tmrs ty_len nodes roots node_len s cmr_r prod_ab_c =
        ok (res, nodes', roots', node_len') ∧
      (∀ e, res = core.result.Result.Err e →
        nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len) :=
  total_push_of_wp (by
    unfold node.node_push_assertl
    step*; try (rcases c with ⟨_, _⟩; step*); try (rcases abc with ⟨_, _, _⟩; step*)
    try (rcases t with ⟨_, _, _, _, _⟩; step*))

theorem node_push_assertl_refines
    (ty_len node_len : Std.Usize)
    {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (s : Std.U32) (cmr_r : Array Std.U8 32#usize) (prod_ab_c : Std.U32) :
    ∃ res nodes' roots' node_len',
      node.node_push_assertl tys tmrs ty_len nodes roots node_len s cmr_r prod_ab_c =
        ok (res, nodes', roots', node_len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (hs : s.val < node_len.val) (hp : prod_ab_c.val < ty_len.val) (A B C : Simplicity.Ty)
          (hP : .prod (.sum A B) C = tyDenote ⟨prod_ab_c.val, hp⟩)
          (hsSrc : tyDenote (srcIdx ⟨s.val, hs⟩) = .prod A C),
          PushOk jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote
            idx nodes' roots' node_len'
            { op := node.OP_ASSERTL, left := s, right := 0#u32, src_ty := prod_ab_c,
              tgt_ty := (nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes)).tgt_ty,
              aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
            ⟨prod_ab_c.val, hp⟩ (tgtIdx ⟨s.val, hs⟩)
            (castTerm hP rfl
              (.assertl (B := B) (castTerm hsSrc rfl (denote ⟨s.val, hs⟩)) (bytesToHash256 cmr_r)))
      | core.result.Result.Err _ =>
        ¬ (∃ (hs : s.val < node_len.val) (a b c : Std.U32),
              IsCaseSrc tys ty_len.val hwf.wf_ty.len_le_tys prod_ab_c a b c ∧
              IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys
                (nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes)).src_ty types.TY_PROD a c ∧
              HasCapacity nodes roots node_len) ∧
        PushErr jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len srcIdx tgtIdx denote
          nodes' roots' node_len' := by
  unfold node.node_push_assertl
  by_cases hs : s.val < node_len.val
  · rw [child_wf hwf s, dif_pos hs, bind_tc_ok]
    set sFin : Fin node_len.val := ⟨s.val, hs⟩
    set ns := nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes)
    set rs := roots.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_roots)
    obtain ⟨r1, hr1, hr1_spec⟩ := ty_case_split_wf hwf.wf_ty prod_ab_c
    cases r1 with
    | Err e =>
      exact ⟨core.result.Result.Err e, nodes, roots, node_len, by simp [hr1],
        fun ⟨_, a, b, c, hcs, _⟩ => hr1_spec a b c hcs, PushErr.of_hwf hwf⟩
    | Ok abc =>
      rcases abc with ⟨a, b, c⟩
      obtain ⟨r2, hr2, hr2_spec⟩ := ty_expect_prod_wf hwf.wf_ty ns.src_ty a c
      cases r2 with
      | Err e =>
        refine ⟨core.result.Result.Err e, nodes, roots, node_len, by simp [hr1, hr2],
          ?_, PushErr.of_hwf hwf⟩
        rintro ⟨_, a', b', c', hcs', hsp', _⟩
        obtain ⟨rfl, rfl, rfl⟩ := hr1_spec.unique hcs'
        exact hr2_spec hsp'
      | Ok _ =>
        obtain ⟨hp, ha, hb, hc, hP0⟩ := hr1_spec.denote hwf.wf_ty
        obtain ⟨hsSrcLt, _, _, hsSrc0⟩ := hr2_spec.prod_denote hwf.wf_ty
        have hsSrcFin : (⟨ns.src_ty.val, hsSrcLt⟩ : Fin ty_len.val) = srcIdx sFin :=
          Fin.ext (hwf.entry_wf sFin).1
        have hsSrc : tyDenote (srcIdx sFin) =
            .prod (tyDenote ⟨a.val, ha⟩) (tyDenote ⟨c.val, hc⟩) := by
          rw [← hsSrcFin, hsSrc0]
        have hdLt : ns.tgt_ty.val < ty_len.val := hwf.tgt_ty_lt sFin
        set ta := tmrs.val[a.val]'(Nat.lt_of_lt_of_le ha hwf.wf_ty.len_le_tmrs)
        set tb := tmrs.val[b.val]'(Nat.lt_of_lt_of_le hb hwf.wf_ty.len_le_tmrs)
        set tc := tmrs.val[c.val]'(Nat.lt_of_lt_of_le hc hwf.wf_ty.len_le_tmrs)
        set td := tmrs.val[ns.tgt_ty.val]'(Nat.lt_of_lt_of_le hdLt hwf.wf_ty.len_le_tmrs)
        set tp := tmrs.val[prod_ab_c.val]'(Nat.lt_of_lt_of_le hp hwf.wf_ty.len_le_tmrs)
        have htmrs : node.tmrs_abcd tys tmrs ty_len a b c ns.tgt_ty prod_ab_c =
            ok (core.result.Result.Ok (ta, tb, tc, td, tp)) :=
          tmrs_abcd_ok hwf.wf_ty ha hb hc hdLt hp
        obtain ⟨imr, himr, himr_b⟩ := cmr_case_refines rs.imr cmr_r
        obtain ⟨amr, hamr, hamr_b⟩ := amr_assertl_refines ta tb tc td rs.amr cmr_r
        obtain ⟨cmr, hcmr, hcmr_b⟩ := cmr_case_refines rs.cmr cmr_r
        have hrs := hwf.child_roots_hash sFin
        let tm : Simplicity.Term J (tyDenote ⟨prod_ab_c.val, hp⟩) (tyDenote (tgtIdx sFin)) :=
          castTerm hP0.symm rfl
            (.assertl (B := tyDenote ⟨b.val, hb⟩) (castTerm hsSrc rfl (denote sFin)) (bytesToHash256 cmr_r))
        obtain ⟨r4, hr4, hrc, hri, hrihr, hra⟩ :=
          mk_roots_for_term (jr := jr) tm cmr imr amr tp td
            (by simp only [tm, cmr_castTerm, Simplicity.Merkle.cmr]; rw [hcmr_b, hrs.1])
            (by simp only [tm, imr_castTerm, Simplicity.Merkle.imr]; rw [himr_b, hrs.2.1])
            (by simp only [tm, amr_castTerm, Simplicity.Merkle.amr]
                rw [hamr_b, wfTy_tmr_hash hwf.wf_ty ⟨a.val, ha⟩,
                    wfTy_tmr_hash hwf.wf_ty ⟨b.val, hb⟩, wfTy_tmr_hash hwf.wf_ty ⟨c.val, hc⟩,
                    node_tgt_tmr_hash hwf sFin, hrs.2.2.2])
            (wfTy_tmr_bytes hwf.wf_ty ⟨prod_ab_c.val, hp⟩) (node_tgt_tmr_bytes hwf sFin)
        set nd : node.Node :=
          { op := node.OP_ASSERTL, left := s, right := 0#u32, src_ty := prod_ab_c,
            tgt_ty := ns.tgt_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
        have hop : NodeOpWf jetId tyDenote node_len.val
            (fun k hk => srcIdx ⟨k, hk⟩) (fun k hk => tgtIdx ⟨k, hk⟩) (fun k hk => denote ⟨k, hk⟩)
            nd ⟨prod_ab_c.val, hp⟩ (tgtIdx sFin) tm :=
          NodeOpWf.assertl (nd := nd) hs (tyDenote ⟨a.val, ha⟩) (tyDenote ⟨b.val, hb⟩)
            (tyDenote ⟨c.val, hc⟩) (bytesToHash256 cmr_r) hP0.symm hsSrc rfl rfl rfl rfl
        obtain ⟨res, nodes', roots', len', hst, hspec⟩ :=
          store_node_push_refines hwf nd r4 ⟨prod_ab_c.val, hp⟩ (tgtIdx sFin) tm
            rfl (hwf.entry_wf sFin).2.1 rfl rfl hop hrc hri hrihr hra
        refine ⟨res, nodes', roots', len',
          by simp [hr1, hr2, htmrs, himr, hamr, hcmr, hr4, mk_node_eq]; exact hst, ?_⟩
        cases res with
        | Ok idx =>
          exact ⟨hs, hp, tyDenote ⟨a.val, ha⟩, tyDenote ⟨b.val, hb⟩, tyDenote ⟨c.val, hc⟩,
            hP0.symm, hsSrc, hspec.2⟩
        | Err _ => exact ⟨fun ⟨_, _, _, _, _, _, hcap⟩ => hspec.2.1 hcap, hspec.2.2⟩
  · rw [child_wf hwf s, dif_neg hs, bind_tc_ok]
    exact ⟨core.result.Result.Err node.NodeError.InvalidChild, nodes, roots, node_len,
      rfl, fun ⟨h, _⟩ => hs h, PushErr.of_hwf hwf⟩

-- (10) assertr

/-- `node_push_assertr` never panics on any inputs, and leaves the arena unchanged on `Err`. -/
theorem node_push_assertr_total
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (cmr_l : Array Std.U8 32#usize) (t prod_ab_c : Std.U32) :
    ∃ res nodes' roots' node_len',
      node.node_push_assertr tys tmrs ty_len nodes roots node_len cmr_l t prod_ab_c =
        ok (res, nodes', roots', node_len') ∧
      (∀ e, res = core.result.Result.Err e →
        nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len) :=
  total_push_of_wp (by
    unfold node.node_push_assertr
    step*; try (rcases c with ⟨_, _⟩; step*); try (rcases abc with ⟨_, _, _⟩; step*)
    try (rcases t1 with ⟨_, _, _, _, _⟩; step*))

theorem node_push_assertr_refines
    (ty_len node_len : Std.Usize)
    {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (cmr_l : Array Std.U8 32#usize) (t prod_ab_c : Std.U32) :
    ∃ res nodes' roots' node_len',
      node.node_push_assertr tys tmrs ty_len nodes roots node_len cmr_l t prod_ab_c =
        ok (res, nodes', roots', node_len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (ht : t.val < node_len.val) (hp : prod_ab_c.val < ty_len.val) (A B C : Simplicity.Ty)
          (hP : .prod (.sum A B) C = tyDenote ⟨prod_ab_c.val, hp⟩)
          (htSrc : tyDenote (srcIdx ⟨t.val, ht⟩) = .prod B C),
          PushOk jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote
            idx nodes' roots' node_len'
            { op := node.OP_ASSERTR, left := 0#u32, right := t, src_ty := prod_ab_c,
              tgt_ty := (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)).tgt_ty,
              aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
            ⟨prod_ab_c.val, hp⟩ (tgtIdx ⟨t.val, ht⟩)
            (castTerm hP rfl
              (.assertr (A := A) (bytesToHash256 cmr_l) (castTerm htSrc rfl (denote ⟨t.val, ht⟩))))
      | core.result.Result.Err _ =>
        ¬ (∃ (ht : t.val < node_len.val) (a b c : Std.U32),
              IsCaseSrc tys ty_len.val hwf.wf_ty.len_le_tys prod_ab_c a b c ∧
              IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys
                (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)).src_ty types.TY_PROD b c ∧
              HasCapacity nodes roots node_len) ∧
        PushErr jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len srcIdx tgtIdx denote
          nodes' roots' node_len' := by
  unfold node.node_push_assertr
  by_cases ht : t.val < node_len.val
  · rw [child_wf hwf t, dif_pos ht, bind_tc_ok]
    set tFin : Fin node_len.val := ⟨t.val, ht⟩
    set nt := nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)
    set rt := roots.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_roots)
    obtain ⟨r1, hr1, hr1_spec⟩ := ty_case_split_wf hwf.wf_ty prod_ab_c
    cases r1 with
    | Err e =>
      exact ⟨core.result.Result.Err e, nodes, roots, node_len, by simp [hr1],
        fun ⟨_, a, b, c, hcs, _⟩ => hr1_spec a b c hcs, PushErr.of_hwf hwf⟩
    | Ok abc =>
      rcases abc with ⟨a, b, c⟩
      obtain ⟨r2, hr2, hr2_spec⟩ := ty_expect_prod_wf hwf.wf_ty nt.src_ty b c
      cases r2 with
      | Err e =>
        refine ⟨core.result.Result.Err e, nodes, roots, node_len, by simp [hr1, hr2],
          ?_, PushErr.of_hwf hwf⟩
        rintro ⟨_, a', b', c', hcs', htp', _⟩
        obtain ⟨rfl, rfl, rfl⟩ := hr1_spec.unique hcs'
        exact hr2_spec htp'
      | Ok _ =>
        obtain ⟨hp, ha, hb, hc, hP0⟩ := hr1_spec.denote hwf.wf_ty
        obtain ⟨htSrcLt, _, _, htSrc0⟩ := hr2_spec.prod_denote hwf.wf_ty
        have htSrcFin : (⟨nt.src_ty.val, htSrcLt⟩ : Fin ty_len.val) = srcIdx tFin :=
          Fin.ext (hwf.entry_wf tFin).1
        have htSrc : tyDenote (srcIdx tFin) =
            .prod (tyDenote ⟨b.val, hb⟩) (tyDenote ⟨c.val, hc⟩) := by
          rw [← htSrcFin, htSrc0]
        have hdLt : nt.tgt_ty.val < ty_len.val := hwf.tgt_ty_lt tFin
        set ta := tmrs.val[a.val]'(Nat.lt_of_lt_of_le ha hwf.wf_ty.len_le_tmrs)
        set tb := tmrs.val[b.val]'(Nat.lt_of_lt_of_le hb hwf.wf_ty.len_le_tmrs)
        set tc := tmrs.val[c.val]'(Nat.lt_of_lt_of_le hc hwf.wf_ty.len_le_tmrs)
        set td := tmrs.val[nt.tgt_ty.val]'(Nat.lt_of_lt_of_le hdLt hwf.wf_ty.len_le_tmrs)
        set tp := tmrs.val[prod_ab_c.val]'(Nat.lt_of_lt_of_le hp hwf.wf_ty.len_le_tmrs)
        have htmrs : node.tmrs_abcd tys tmrs ty_len a b c nt.tgt_ty prod_ab_c =
            ok (core.result.Result.Ok (ta, tb, tc, td, tp)) :=
          tmrs_abcd_ok hwf.wf_ty ha hb hc hdLt hp
        obtain ⟨imr, himr, himr_b⟩ := cmr_case_refines cmr_l rt.imr
        obtain ⟨amr, hamr, hamr_b⟩ := amr_assertr_refines ta tb tc td cmr_l rt.amr
        obtain ⟨cmr, hcmr, hcmr_b⟩ := cmr_case_refines cmr_l rt.cmr
        have hrt := hwf.child_roots_hash tFin
        let tm : Simplicity.Term J (tyDenote ⟨prod_ab_c.val, hp⟩) (tyDenote (tgtIdx tFin)) :=
          castTerm hP0.symm rfl
            (.assertr (A := tyDenote ⟨a.val, ha⟩) (bytesToHash256 cmr_l) (castTerm htSrc rfl (denote tFin)))
        obtain ⟨r4, hr4, hrc, hri, hrihr, hra⟩ :=
          mk_roots_for_term (jr := jr) tm cmr imr amr tp td
            (by simp only [tm, cmr_castTerm, Simplicity.Merkle.cmr]; rw [hcmr_b, hrt.1])
            (by simp only [tm, imr_castTerm, Simplicity.Merkle.imr]; rw [himr_b, hrt.2.1])
            (by simp only [tm, amr_castTerm, Simplicity.Merkle.amr]
                rw [hamr_b, wfTy_tmr_hash hwf.wf_ty ⟨a.val, ha⟩,
                    wfTy_tmr_hash hwf.wf_ty ⟨b.val, hb⟩, wfTy_tmr_hash hwf.wf_ty ⟨c.val, hc⟩,
                    node_tgt_tmr_hash hwf tFin, hrt.2.2.2])
            (wfTy_tmr_bytes hwf.wf_ty ⟨prod_ab_c.val, hp⟩) (node_tgt_tmr_bytes hwf tFin)
        set nd : node.Node :=
          { op := node.OP_ASSERTR, left := 0#u32, right := t, src_ty := prod_ab_c,
            tgt_ty := nt.tgt_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
        have hop : NodeOpWf jetId tyDenote node_len.val
            (fun k hk => srcIdx ⟨k, hk⟩) (fun k hk => tgtIdx ⟨k, hk⟩) (fun k hk => denote ⟨k, hk⟩)
            nd ⟨prod_ab_c.val, hp⟩ (tgtIdx tFin) tm :=
          NodeOpWf.assertr (nd := nd) ht (tyDenote ⟨a.val, ha⟩) (tyDenote ⟨b.val, hb⟩)
            (tyDenote ⟨c.val, hc⟩) (bytesToHash256 cmr_l) hP0.symm htSrc rfl rfl rfl rfl
        obtain ⟨res, nodes', roots', len', hst, hspec⟩ :=
          store_node_push_refines hwf nd r4 ⟨prod_ab_c.val, hp⟩ (tgtIdx tFin) tm
            rfl (hwf.entry_wf tFin).2.1 rfl rfl hop hrc hri hrihr hra
        refine ⟨res, nodes', roots', len',
          by simp [hr1, hr2, htmrs, himr, hamr, hcmr, hr4, mk_node_eq]; exact hst, ?_⟩
        cases res with
        | Ok idx =>
          exact ⟨ht, hp, tyDenote ⟨a.val, ha⟩, tyDenote ⟨b.val, hb⟩, tyDenote ⟨c.val, hc⟩,
            hP0.symm, htSrc, hspec.2⟩
        | Err _ => exact ⟨fun ⟨_, _, _, _, _, _, hcap⟩ => hspec.2.1 hcap, hspec.2.2⟩
  · rw [child_wf hwf t, dif_neg ht, bind_tc_ok]
    exact ⟨core.result.Result.Err node.NodeError.InvalidChild, nodes, roots, node_len,
      rfl, fun ⟨h, _⟩ => ht h, PushErr.of_hwf hwf⟩

-- (11) pair

/-- `node_push_pair` never panics on any inputs, and leaves the arena unchanged on `Err`. -/
theorem node_push_pair_total
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (s t prod_bc : Std.U32) :
    ∃ res nodes' roots' node_len',
      node.node_push_pair tys tmrs ty_len nodes roots node_len s t prod_bc =
        ok (res, nodes', roots', node_len') ∧
      (∀ e, res = core.result.Result.Err e →
        nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len) :=
  total_push_of_wp (by
    unfold node.node_push_pair
    step*; try (rcases c with ⟨_, _⟩; step*); try (rcases c1 with ⟨_, _⟩; step*)
    try (rcases bc with ⟨_, _⟩; step*); try (rcases t1 with ⟨_, _⟩; step*)
    try (rcases t2 with ⟨_, _⟩; step*))

theorem node_push_pair_refines
    (ty_len node_len : Std.Usize)
    {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (s t prod_bc : Std.U32) :
    ∃ res nodes' roots' node_len',
      node.node_push_pair tys tmrs ty_len nodes roots node_len s t prod_bc =
        ok (res, nodes', roots', node_len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (hs : s.val < node_len.val) (ht : t.val < node_len.val)
          (hp : prod_bc.val < ty_len.val)
          (htSrc : srcIdx ⟨t.val, ht⟩ = srcIdx ⟨s.val, hs⟩)
          (hP : .prod (tyDenote (tgtIdx ⟨s.val, hs⟩)) (tyDenote (tgtIdx ⟨t.val, ht⟩)) =
            tyDenote ⟨prod_bc.val, hp⟩),
          PushOk jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote
            idx nodes' roots' node_len'
            { op := node.OP_PAIR, left := s, right := t,
              src_ty := (nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes)).src_ty,
              tgt_ty := prod_bc, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
            (srcIdx ⟨s.val, hs⟩) ⟨prod_bc.val, hp⟩
            (castTerm rfl hP
              (.pair (denote ⟨s.val, hs⟩)
                     (castTerm (congrArg tyDenote htSrc) rfl (denote ⟨t.val, ht⟩))))
      | core.result.Result.Err _ =>
        ¬ (∃ (hs : s.val < node_len.val) (ht : t.val < node_len.val) (b c : Std.U32),
              IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys prod_bc types.TY_PROD b c ∧
              srcIdx ⟨s.val, hs⟩ = srcIdx ⟨t.val, ht⟩ ∧
              b.val = (tgtIdx ⟨s.val, hs⟩).val ∧ c.val = (tgtIdx ⟨t.val, ht⟩).val ∧
              HasCapacity nodes roots node_len) ∧
        PushErr jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len srcIdx tgtIdx denote
          nodes' roots' node_len' := by
  unfold node.node_push_pair
  by_cases hs : s.val < node_len.val
  · rw [child_wf hwf s, dif_pos hs, bind_tc_ok]
    set sFin : Fin node_len.val := ⟨s.val, hs⟩
    set ns := nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes)
    set rs := roots.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_roots)
    by_cases ht : t.val < node_len.val
    · have hct : node.child nodes roots node_len t =
          ok (core.result.Result.Ok
            (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes),
             roots.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_roots))) := by
        rw [child_wf hwf t, dif_pos ht]
      set tFin : Fin node_len.val := ⟨t.val, ht⟩
      set nt := nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)
      set rt := roots.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_roots)
      obtain ⟨r2, hr2, hr2_spec⟩ :=
        ty_split_wf hwf.wf_ty prod_bc types.TY_PROD node.NodeError.InvalidType
      cases r2 with
      | Err e =>
        exact ⟨core.result.Result.Err e, nodes, roots, node_len, by simp [hct, hr2],
          fun ⟨_, _, b, c, htag, _⟩ => hr2_spec b c htag, PushErr.of_hwf hwf⟩
      | Ok bc =>
        rcases bc with ⟨b, c⟩
        by_cases h1 : ns.src_ty.val = nt.src_ty.val
        · by_cases h2 : b.val = ns.tgt_ty.val
          · by_cases h3 : c.val = nt.tgt_ty.val
            · obtain ⟨hp, hb, hc, hP0⟩ := hr2_spec.prod_denote hwf.wf_ty
              have htSrc : srcIdx tFin = srcIdx sFin :=
                Fin.ext (by rw [← (hwf.entry_wf tFin).1, ← h1, (hwf.entry_wf sFin).1])
              have hbFin : (⟨b.val, hb⟩ : Fin ty_len.val) = tgtIdx sFin :=
                Fin.ext (h2.trans (hwf.entry_wf sFin).2.1)
              have hcFin : (⟨c.val, hc⟩ : Fin ty_len.val) = tgtIdx tFin :=
                Fin.ext (h3.trans (hwf.entry_wf tFin).2.1)
              have hP : .prod (tyDenote (tgtIdx sFin)) (tyDenote (tgtIdx tFin)) =
                  tyDenote ⟨prod_bc.val, hp⟩ := by rw [← hbFin, ← hcFin, hP0]
              have hsrcLt : ns.src_ty.val < ty_len.val := hwf.src_ty_lt sFin
              set ta := tmrs.val[ns.src_ty.val]'(Nat.lt_of_lt_of_le hsrcLt hwf.wf_ty.len_le_tmrs)
              set tp := tmrs.val[prod_bc.val]'(Nat.lt_of_lt_of_le hp hwf.wf_ty.len_le_tmrs)
              set tb := tmrs.val[b.val]'(Nat.lt_of_lt_of_le hb hwf.wf_ty.len_le_tmrs)
              set tc := tmrs.val[c.val]'(Nat.lt_of_lt_of_le hc hwf.wf_ty.len_le_tmrs)
              have htmrs1 : node.ty_tmrs tys tmrs ty_len ns.src_ty prod_bc =
                  ok (core.result.Result.Ok (ta, tp)) := ty_tmrs_ok hwf.wf_ty hsrcLt hp
              have htmrs2 : node.ty_tmrs tys tmrs ty_len b c =
                  ok (core.result.Result.Ok (tb, tc)) := ty_tmrs_ok hwf.wf_ty hb hc
              obtain ⟨imr, himr, himr_b⟩ := cmr_pair_refines rs.imr rt.imr
              obtain ⟨amr, hamr, hamr_b⟩ := amr_pair_refines ta tb tc rs.amr rt.amr
              obtain ⟨cmr, hcmr, hcmr_b⟩ := cmr_pair_refines rs.cmr rt.cmr
              have hrs := hwf.child_roots_hash sFin
              have hrt := hwf.child_roots_hash tFin
              let tm : Simplicity.Term J (tyDenote (srcIdx sFin)) (tyDenote ⟨prod_bc.val, hp⟩) :=
                castTerm rfl hP
                  (.pair (denote sFin) (castTerm (congrArg tyDenote htSrc) rfl (denote tFin)))
              obtain ⟨r5, hr5, hrc, hri, hrihr, hra⟩ :=
                mk_roots_for_term (jr := jr) tm cmr imr amr ta tp
                  (by simp only [tm, cmr_castTerm, Simplicity.Merkle.cmr]; rw [hcmr_b, hrs.1, hrt.1])
                  (by simp only [tm, imr_castTerm, Simplicity.Merkle.imr]; rw [himr_b, hrs.2.1, hrt.2.1])
                  (by simp only [tm, amr_castTerm, Simplicity.Merkle.amr]
                      rw [hamr_b, node_src_tmr_hash hwf sFin, wfTy_tmr_hash hwf.wf_ty ⟨b.val, hb⟩,
                          hbFin, wfTy_tmr_hash hwf.wf_ty ⟨c.val, hc⟩, hcFin, hrs.2.2.2, hrt.2.2.2])
                  (node_src_tmr_bytes hwf sFin) (wfTy_tmr_bytes hwf.wf_ty ⟨prod_bc.val, hp⟩)
              set nd : node.Node :=
                { op := node.OP_PAIR, left := s, right := t, src_ty := ns.src_ty,
                  tgt_ty := prod_bc, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
              have hop : NodeOpWf jetId tyDenote node_len.val
                  (fun k hk => srcIdx ⟨k, hk⟩) (fun k hk => tgtIdx ⟨k, hk⟩) (fun k hk => denote ⟨k, hk⟩)
                  nd (srcIdx sFin) ⟨prod_bc.val, hp⟩ tm :=
                NodeOpWf.pair (nd := nd) hs ht rfl htSrc hP rfl rfl
              obtain ⟨res, nodes', roots', len', hst, hspec⟩ :=
                store_node_push_refines hwf nd r5 (srcIdx sFin) ⟨prod_bc.val, hp⟩ tm
                  (hwf.entry_wf sFin).1 rfl rfl rfl hop hrc hri hrihr hra
              refine ⟨res, nodes', roots', len',
                by simp [hct, hr2, h1, h2, h3, htmrs1, htmrs2, himr, hamr, hcmr, hr5, mk_node_eq]; exact hst, ?_⟩
              cases res with
              | Ok idx => exact ⟨hs, ht, hp, htSrc, hP, hspec.2⟩
              | Err _ => exact ⟨fun ⟨_, _, _, _, _, _, _, _, hcap⟩ => hspec.2.1 hcap, hspec.2.2⟩
            · refine ⟨core.result.Result.Err node.NodeError.TypeMismatch, nodes, roots, node_len,
                by simp [hct, hr2, h2, h3], ?_, PushErr.of_hwf hwf⟩
              rintro ⟨_, _, b', c', htag', _, _, hc', _⟩
              obtain ⟨_, rfl⟩ := hr2_spec.unique htag'
              exact h3 (hc'.trans (hwf.entry_wf tFin).2.1.symm)
          · refine ⟨core.result.Result.Err node.NodeError.TypeMismatch, nodes, roots, node_len,
              by simp [hct, hr2, h1, h2], ?_, PushErr.of_hwf hwf⟩
            rintro ⟨_, _, b', c', htag', _, hb', _, _⟩
            obtain ⟨rfl, _⟩ := hr2_spec.unique htag'
            exact h2 (hb'.trans (hwf.entry_wf sFin).2.1.symm)
        · refine ⟨core.result.Result.Err node.NodeError.TypeMismatch, nodes, roots, node_len,
            by simp [hct, hr2, h1], ?_, PushErr.of_hwf hwf⟩
          rintro ⟨_, _, _, _, _, hseq, _⟩
          exact h1 ((hwf.entry_wf sFin).1.trans ((congrArg Fin.val hseq).trans (hwf.entry_wf tFin).1.symm))
    · have hct : node.child nodes roots node_len t =
          ok (core.result.Result.Err node.NodeError.InvalidChild) := by
        rw [child_wf hwf t, dif_neg ht]
      exact ⟨core.result.Result.Err node.NodeError.InvalidChild, nodes, roots, node_len,
        by simp [hct], fun ⟨_, h, _⟩ => ht h, PushErr.of_hwf hwf⟩
  · rw [child_wf hwf s, dif_neg hs, bind_tc_ok]
    exact ⟨core.result.Result.Err node.NodeError.InvalidChild, nodes, roots, node_len,
      rfl, fun ⟨h, _⟩ => hs h, PushErr.of_hwf hwf⟩

-- (12) disconnect

/-- `node_push_disconnect` never panics on any inputs, and leaves the arena unchanged on `Err`. -/
theorem node_push_disconnect_total
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (s t prod_bd : Std.U32) :
    ∃ res nodes' roots' node_len',
      node.node_push_disconnect tys tmrs ty_len nodes roots node_len s t prod_bd =
        ok (res, nodes', roots', node_len') ∧
      (∀ e, res = core.result.Result.Err e →
        nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len) :=
  total_push_of_wp (by
    unfold node.node_push_disconnect
    step*; try (rcases c with ⟨_, _⟩; step*); try (rcases c1 with ⟨_, _⟩; step*)
    try (rcases bd with ⟨_, _⟩; step*); try (rcases wa with ⟨_, _⟩; step*)
    try (rcases t1 with ⟨_, _, _, _, _⟩; step*))

theorem node_push_disconnect_refines
    (ty_len node_len : Std.Usize)
    {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (s t prod_bd : Std.U32) :
    ∃ res nodes' roots' node_len',
      node.node_push_disconnect tys tmrs ty_len nodes roots node_len s t prod_bd =
        ok (res, nodes', roots', node_len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (hs : s.val < node_len.val) (ht : t.val < node_len.val)
          (ha : (tys.val[(srcIdx ⟨s.val, hs⟩).val]'(Nat.lt_of_lt_of_le (srcIdx ⟨s.val, hs⟩).isLt
            hwf.wf_ty.len_le_tys)).right.val < ty_len.val)
          (hp : prod_bd.val < ty_len.val) (B C D : Simplicity.Ty)
          (hsSrc : tyDenote (srcIdx ⟨s.val, hs⟩) =
            .prod (.word 8) (tyDenote ⟨_, ha⟩))
          (hsTgt : tyDenote (tgtIdx ⟨s.val, hs⟩) = .prod B C)
          (htSrc : tyDenote (srcIdx ⟨t.val, ht⟩) = C)
          (htTgt : tyDenote (tgtIdx ⟨t.val, ht⟩) = D)
          (hBD : .prod B D = tyDenote ⟨prod_bd.val, hp⟩),
          PushOk jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote
            idx nodes' roots' node_len'
            { op := node.OP_DISCONNECT, left := s, right := t,
              src_ty := (tys.val[(srcIdx ⟨s.val, hs⟩).val]'(Nat.lt_of_lt_of_le (srcIdx ⟨s.val, hs⟩).isLt
                hwf.wf_ty.len_le_tys)).right,
              tgt_ty := prod_bd, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
            ⟨_, ha⟩ ⟨prod_bd.val, hp⟩
            (castTerm rfl hBD
              (.disconnect
                (castTerm hsSrc hsTgt (denote ⟨s.val, hs⟩))
                (castTerm htSrc htTgt (denote ⟨t.val, ht⟩))))
      | core.result.Result.Err _ =>
        ¬ (∃ (hs : s.val < node_len.val) (ht : t.val < node_len.val) (b d w a : Std.U32),
              IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys prod_bd types.TY_PROD b d ∧
              IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys
                (nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes)).src_ty types.TY_PROD w a ∧
              TyIsWord tys ty_len.val hwf.wf_ty.len_le_tys w 8 ∧
              IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys
                (nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes)).tgt_ty types.TY_PROD b
                (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)).src_ty ∧
              d.val = (tgtIdx ⟨t.val, ht⟩).val ∧ HasCapacity nodes roots node_len) ∧
        PushErr jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len srcIdx tgtIdx denote
          nodes' roots' node_len' := by
  unfold node.node_push_disconnect
  by_cases hs : s.val < node_len.val
  · rw [child_wf hwf s, dif_pos hs, bind_tc_ok]
    set sFin : Fin node_len.val := ⟨s.val, hs⟩
    set ns := nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes)
    set rs := roots.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_roots)
    by_cases ht : t.val < node_len.val
    · have hct : node.child nodes roots node_len t =
          ok (core.result.Result.Ok
            (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes),
             roots.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_roots))) := by
        rw [child_wf hwf t, dif_pos ht]
      set tFin : Fin node_len.val := ⟨t.val, ht⟩
      set nt := nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)
      set rt := roots.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_roots)
      obtain ⟨r2, hr2, hr2_spec⟩ :=
        ty_split_wf hwf.wf_ty prod_bd types.TY_PROD node.NodeError.InvalidType
      cases r2 with
      | Err e =>
        exact ⟨core.result.Result.Err e, nodes, roots, node_len, by simp [hct, hr2],
          fun ⟨_, _, b, d, _, _, hbd, _⟩ => hr2_spec b d hbd, PushErr.of_hwf hwf⟩
      | Ok bd =>
        rcases bd with ⟨b, d⟩
        obtain ⟨r3, hr3, hr3_spec⟩ :=
          ty_split_wf hwf.wf_ty ns.src_ty types.TY_PROD node.NodeError.TypeMismatch
        cases r3 with
        | Err e =>
          exact ⟨core.result.Result.Err e, nodes, roots, node_len, by simp [hct, hr2, hr3],
            fun ⟨_, _, _, _, w, a, _, hwa, _⟩ => hr3_spec w a hwa, PushErr.of_hwf hwf⟩
        | Ok wa =>
          rcases wa with ⟨w, a⟩
          obtain ⟨b1, hb1, hb1_iff, hb1_word⟩ := ty_is_word_refines hwf.wf_ty w 8#u32
          cases b1 with
          | false =>
            refine ⟨core.result.Result.Err node.NodeError.TypeMismatch, nodes, roots, node_len,
              by simp [hct, hr2, hr3, hb1], ?_, PushErr.of_hwf hwf⟩
            rintro ⟨_, _, _, _, w', a', _, hwa', hw8', _⟩
            obtain ⟨rfl, rfl⟩ := hr3_spec.unique hwa'
            have htrue : false = true := hb1_iff.mpr hw8'
            cases htrue
          | true =>
            obtain ⟨r4, hr4, hr4_spec⟩ := ty_expect_prod_wf hwf.wf_ty ns.tgt_ty b nt.src_ty
            cases r4 with
            | Err e =>
              refine ⟨core.result.Result.Err e, nodes, roots, node_len,
                by simp [hct, hr2, hr3, hb1, hr4], ?_, PushErr.of_hwf hwf⟩
              rintro ⟨_, _, b', d', _, _, hbd', _, _, hbc', _⟩
              obtain ⟨rfl, rfl⟩ := hr2_spec.unique hbd'
              exact hr4_spec hbc'
            | Ok _ =>
              by_cases hdeq : d.val = nt.tgt_ty.val
              · obtain ⟨hp, hb, hd, hBD0⟩ := hr2_spec.prod_denote hwf.wf_ty
                obtain ⟨hsSrcLt, hwLt, ha, hsSrc0⟩ := hr3_spec.prod_denote hwf.wf_ty
                obtain ⟨_, hW8⟩ := hb1_word rfl
                obtain ⟨hsTgtLt, _, hc, hsTgt0⟩ := hr4_spec.prod_denote hwf.wf_ty
                have ha_eq : a = (tys.val[(srcIdx sFin).val]'(Nat.lt_of_lt_of_le (srcIdx sFin).isLt
                    hwf.wf_ty.len_le_tys)).right := by
                  rcases hr3_spec with ⟨_, _, _, har⟩
                  have hseq : ns.src_ty.val = (srcIdx sFin).val := (hwf.entry_wf sFin).1
                  simpa only [hseq] using har.symm
                have ha' : (tys.val[(srcIdx sFin).val]'(Nat.lt_of_lt_of_le (srcIdx sFin).isLt
                    hwf.wf_ty.len_le_tys)).right.val < ty_len.val := by
                  rw [← congrArg UScalar.val ha_eq]; exact ha
                have haFin : (⟨a.val, ha⟩ : Fin ty_len.val) = ⟨_, ha'⟩ :=
                  Fin.ext (congrArg UScalar.val ha_eq)
                have hsSrcFin : (⟨ns.src_ty.val, hsSrcLt⟩ : Fin ty_len.val) = srcIdx sFin :=
                  Fin.ext (hwf.entry_wf sFin).1
                have hsTgtFin : (⟨ns.tgt_ty.val, hsTgtLt⟩ : Fin ty_len.val) = tgtIdx sFin :=
                  Fin.ext (hwf.entry_wf sFin).2.1
                have hcFin : (⟨nt.src_ty.val, hc⟩ : Fin ty_len.val) = srcIdx tFin :=
                  Fin.ext (hwf.entry_wf tFin).1
                have hdFin : (⟨d.val, hd⟩ : Fin ty_len.val) = tgtIdx tFin :=
                  Fin.ext (hdeq.trans (hwf.entry_wf tFin).2.1)
                have hsSrc : tyDenote (srcIdx sFin) =
                    .prod (.word 8) (tyDenote ⟨_, ha'⟩) := by
                  rw [← haFin]
                  exact (congrArg tyDenote hsSrcFin.symm).trans
                    (by rw [hsSrc0]; simpa using
                      congrArg (fun x => Simplicity.Ty.prod x (tyDenote ⟨a.val, ha⟩)) hW8)
                have hsTgt : tyDenote (tgtIdx sFin) =
                    .prod (tyDenote ⟨b.val, hb⟩) (tyDenote (srcIdx tFin)) := by
                  rw [← hsTgtFin, hsTgt0, hcFin]
                have htTgt : tyDenote (tgtIdx tFin) = tyDenote ⟨d.val, hd⟩ := by rw [hdFin]
                set ta := tmrs.val[a.val]'(Nat.lt_of_lt_of_le ha hwf.wf_ty.len_le_tmrs)
                set tb := tmrs.val[b.val]'(Nat.lt_of_lt_of_le hb hwf.wf_ty.len_le_tmrs)
                set tc := tmrs.val[nt.src_ty.val]'(Nat.lt_of_lt_of_le hc hwf.wf_ty.len_le_tmrs)
                set td := tmrs.val[d.val]'(Nat.lt_of_lt_of_le hd hwf.wf_ty.len_le_tmrs)
                set tp := tmrs.val[prod_bd.val]'(Nat.lt_of_lt_of_le hp hwf.wf_ty.len_le_tmrs)
                have htmrs : node.tmrs_abcd tys tmrs ty_len a b nt.src_ty d prod_bd =
                    ok (core.result.Result.Ok (ta, tb, tc, td, tp)) :=
                  tmrs_abcd_ok hwf.wf_ty ha hb hc hd hp
                obtain ⟨imr, himr, himr_b⟩ := imr_disconnect_refines rs.imr rt.imr
                obtain ⟨amr, hamr, hamr_b⟩ := amr_disconnect_refines ta tb tc td rs.amr rt.amr
                obtain ⟨cmr, hcmr, hcmr_b⟩ := cmr_disconnect_refines rs.cmr
                have hrs := hwf.child_roots_hash sFin
                have hrt := hwf.child_roots_hash tFin
                let tm : Simplicity.Term J (tyDenote ⟨_, ha'⟩) (tyDenote ⟨prod_bd.val, hp⟩) :=
                  castTerm rfl hBD0.symm
                    (.disconnect
                      (castTerm hsSrc hsTgt (denote sFin))
                      (castTerm rfl htTgt (denote tFin)))
                obtain ⟨r6, hr6, hrc, hri, hrihr, hra⟩ :=
                  mk_roots_for_term (jr := jr) tm cmr imr amr ta tp
                    (by simp only [tm, cmr_castTerm, Simplicity.Merkle.cmr]; rw [hcmr_b, hrs.1])
                    (by simp only [tm, imr_castTerm, Simplicity.Merkle.imr]; rw [himr_b, hrs.2.1, hrt.2.1])
                    (by simp only [tm, amr_castTerm, Simplicity.Merkle.amr]
                        rw [hamr_b, wfTy_tmr_hash hwf.wf_ty ⟨a.val, ha⟩, haFin,
                            wfTy_tmr_hash hwf.wf_ty ⟨b.val, hb⟩, node_src_tmr_hash hwf tFin,
                            wfTy_tmr_hash hwf.wf_ty ⟨d.val, hd⟩, hrs.2.2.2, hrt.2.2.2])
                    (by rw [← haFin]; exact wfTy_tmr_bytes hwf.wf_ty ⟨a.val, ha⟩)
                    (wfTy_tmr_bytes hwf.wf_ty ⟨prod_bd.val, hp⟩)
                set nd : node.Node :=
                  { op := node.OP_DISCONNECT, left := s, right := t, src_ty := a,
                    tgt_ty := prod_bd, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
                have hop : NodeOpWf jetId tyDenote node_len.val
                    (fun k hk => srcIdx ⟨k, hk⟩) (fun k hk => tgtIdx ⟨k, hk⟩) (fun k hk => denote ⟨k, hk⟩)
                    nd ⟨_, ha'⟩ ⟨prod_bd.val, hp⟩ tm :=
                  NodeOpWf.disconnect (nd := nd) hs ht (tyDenote ⟨b.val, hb⟩)
                    (tyDenote (srcIdx tFin)) (tyDenote ⟨d.val, hd⟩)
                    hsSrc hsTgt rfl htTgt hBD0.symm rfl rfl
                obtain ⟨res, nodes', roots', len', hst, hspec⟩ :=
                  store_node_push_refines hwf nd r6 ⟨_, ha'⟩ ⟨prod_bd.val, hp⟩ tm
                    (congrArg UScalar.val ha_eq) rfl rfl rfl hop hrc hri hrihr hra
                refine ⟨res, nodes', roots', len',
                  by simp [hct, hr2, hr3, hb1, hr4, hdeq, htmrs, himr, hamr, hcmr, hr6, mk_node_eq]; exact hst, ?_⟩
                cases res with
                | Ok idx =>
                  have hpok := hspec.2
                  simp only [nd, ha_eq] at hpok
                  exact ⟨hs, ht, ha', hp, tyDenote ⟨b.val, hb⟩, tyDenote (srcIdx tFin),
                    tyDenote ⟨d.val, hd⟩, hsSrc, hsTgt, rfl, htTgt, hBD0.symm, hpok⟩
                | Err _ =>
                  exact ⟨fun ⟨_, _, _, _, _, _, _, _, _, _, _, hcap⟩ => hspec.2.1 hcap, hspec.2.2⟩
              · refine ⟨core.result.Result.Err node.NodeError.TypeMismatch, nodes, roots, node_len,
                  by simp [hct, hr2, hr3, hb1, hr4, hdeq], ?_, PushErr.of_hwf hwf⟩
                rintro ⟨_, _, b', d', _, _, hbd', _, _, _, hd', _⟩
                obtain ⟨_, rfl⟩ := hr2_spec.unique hbd'
                exact hdeq (hd'.trans (hwf.entry_wf tFin).2.1.symm)
    · have hct : node.child nodes roots node_len t =
          ok (core.result.Result.Err node.NodeError.InvalidChild) := by
        rw [child_wf hwf t, dif_neg ht]
      exact ⟨core.result.Result.Err node.NodeError.InvalidChild, nodes, roots, node_len,
        by simp [hct], fun ⟨_, h, _⟩ => ht h, PushErr.of_hwf hwf⟩
  · rw [child_wf hwf s, dif_neg hs, bind_tc_ok]
    exact ⟨core.result.Result.Err node.NodeError.InvalidChild, nodes, roots, node_len,
      rfl, fun ⟨h, _⟩ => hs h, PushErr.of_hwf hwf⟩

-- (13) witness

/-- `node_push_witness` never panics on any inputs, and leaves the arena unchanged on `Err`. -/
theorem node_push_witness_total
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (src_ty tgt_ty val_offset val_len : Std.U32) (value_hash : Array Std.U8 32#usize) :
    ∃ res nodes' roots' node_len',
      node.node_push_witness tys tmrs ty_len nodes roots node_len
          src_ty tgt_ty val_offset val_len value_hash =
        ok (res, nodes', roots', node_len') ∧
      (∀ e, res = core.result.Result.Err e →
        nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len) :=
  total_push_of_wp (by unfold node.node_push_witness; step*; try (rcases t with ⟨_, _⟩; step*))

theorem node_push_witness_refines
    (ty_len node_len : Std.Usize)
    {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (src_ty tgt_ty val_offset val_len : Std.U32) (value_hash : Array Std.U8 32#usize)
    (b : (htgt : tgt_ty.val < ty_len.val) → (tyDenote ⟨tgt_ty.val, htgt⟩).Sem)
    (hval : ∀ (htgt : tgt_ty.val < ty_len.val),
      toBytesList value_hash = (Simplicity.Merkle.valueHash (b htgt)).toBytes) :
    ∃ res nodes' roots' node_len',
      node.node_push_witness tys tmrs ty_len nodes roots node_len
          src_ty tgt_ty val_offset val_len value_hash =
        ok (res, nodes', roots', node_len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (hsrc : src_ty.val < ty_len.val) (htgt : tgt_ty.val < ty_len.val),
          PushOk jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote
            idx nodes' roots' node_len'
            { op := node.OP_WITNESS, left := val_offset, right := val_len,
              src_ty, tgt_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
            ⟨src_ty.val, hsrc⟩ ⟨tgt_ty.val, htgt⟩
            (.witness (b htgt))
      | core.result.Result.Err _ =>
        ¬ (src_ty.val < ty_len.val ∧ tgt_ty.val < ty_len.val ∧ HasCapacity nodes roots node_len) ∧
        PushErr jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len srcIdx tgtIdx denote
          nodes' roots' node_len' := by
  unfold node.node_push_witness
  by_cases hst : src_ty.val < ty_len.val ∧ tgt_ty.val < ty_len.val
  · obtain ⟨hsrc, htgt⟩ := hst
    rw [ty_tmrs_ok hwf.wf_ty hsrc htgt, bind_tc_ok]
    set sIdx : Fin ty_len.val := ⟨src_ty.val, hsrc⟩
    set tIdx : Fin ty_len.val := ⟨tgt_ty.val, htgt⟩
    set ta := tmrs.val[src_ty.val]'(Nat.lt_of_lt_of_le hsrc hwf.wf_ty.len_le_tmrs)
    set tb := tmrs.val[tgt_ty.val]'(Nat.lt_of_lt_of_le htgt hwf.wf_ty.len_le_tmrs)
    obtain ⟨imr, himr, himr_b⟩ := imr_witness_refines value_hash tb
    obtain ⟨cmr, hcmr, hcmr_b⟩ := cmr_witness_refines
    obtain ⟨amr, hamr, hamr_b⟩ := amr_witness_refines ta tb value_hash
    have hvh : bytesToHash256 value_hash = Simplicity.Merkle.valueHash (b htgt) :=
      bytesToHash256_of_toBytesList (hval htgt)
    let tm : Simplicity.Term J (tyDenote sIdx) (tyDenote tIdx) := .witness (b htgt)
    obtain ⟨r1, hr1, hrc, hri, hrihr, hra⟩ :=
      mk_roots_for_term (jr := jr) tm cmr imr amr ta tb
        hcmr_b
        (by rw [himr_b, hvh, wfTy_tmr_hash hwf.wf_ty tIdx]; rfl)
        (by rw [hamr_b, wfTy_tmr_hash hwf.wf_ty sIdx, wfTy_tmr_hash hwf.wf_ty tIdx, hvh]; rfl)
        (wfTy_tmr_bytes hwf.wf_ty sIdx) (wfTy_tmr_bytes hwf.wf_ty tIdx)
    set nd : node.Node :=
      { op := node.OP_WITNESS, left := val_offset, right := val_len,
        src_ty, tgt_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
    have hop : NodeOpWf jetId tyDenote node_len.val
        (fun k hk => srcIdx ⟨k, hk⟩) (fun k hk => tgtIdx ⟨k, hk⟩) (fun k hk => denote ⟨k, hk⟩)
        nd sIdx tIdx tm :=
      NodeOpWf.witness (b htgt) rfl rfl
    obtain ⟨res, nodes', roots', len', hst', hspec⟩ :=
      store_node_push_refines hwf nd r1 sIdx tIdx tm rfl rfl rfl rfl hop hrc hri hrihr hra
    refine ⟨res, nodes', roots', len', by simp [himr, hcmr, hamr, hr1, mk_node_eq]; exact hst', ?_⟩
    cases res with
    | Ok idx => exact ⟨hsrc, htgt, hspec.2⟩
    | Err _ => exact ⟨fun ⟨_, _, hcap⟩ => hspec.2.1 hcap, hspec.2.2⟩
  · rw [ty_tmrs_err hwf.wf_ty hst, bind_tc_ok]
    exact ⟨core.result.Result.Err node.NodeError.InvalidType, nodes, roots, node_len,
      rfl, fun ⟨h1, h2, _⟩ => hst ⟨h1, h2⟩, PushErr.of_hwf hwf⟩

-- (14) fail

/-- `node_push_fail` never panics on any inputs, and leaves the arena unchanged on `Err`. -/
theorem node_push_fail_total
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (src_ty tgt_ty : Std.U32) (h1 h2 : Array Std.U8 32#usize) :
    ∃ res nodes' roots' node_len',
      node.node_push_fail tys tmrs ty_len nodes roots node_len src_ty tgt_ty h1 h2 =
        ok (res, nodes', roots', node_len') ∧
      (∀ e, res = core.result.Result.Err e →
        nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len) :=
  total_push_of_wp (by unfold node.node_push_fail; step*; try (rcases t with ⟨_, _⟩; step*))

theorem node_push_fail_refines
    (ty_len node_len : Std.Usize)
    {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (src_ty tgt_ty : Std.U32) (h1 h2 : Array Std.U8 32#usize) :
    ∃ res nodes' roots' node_len',
      node.node_push_fail tys tmrs ty_len nodes roots node_len src_ty tgt_ty h1 h2 =
        ok (res, nodes', roots', node_len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (hsrc : src_ty.val < ty_len.val) (htgt : tgt_ty.val < ty_len.val),
          PushOk jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote
            idx nodes' roots' node_len'
            { op := node.OP_FAIL, left := 0#u32, right := 0#u32,
              src_ty, tgt_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
            ⟨src_ty.val, hsrc⟩ ⟨tgt_ty.val, htgt⟩
            (.fail (bytesToHash256 h1) (bytesToHash256 h2))
      | core.result.Result.Err _ =>
        ¬ (src_ty.val < ty_len.val ∧ tgt_ty.val < ty_len.val ∧ HasCapacity nodes roots node_len) ∧
        PushErr jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len srcIdx tgtIdx denote
          nodes' roots' node_len' := by
  unfold node.node_push_fail
  by_cases hst : src_ty.val < ty_len.val ∧ tgt_ty.val < ty_len.val
  · obtain ⟨hsrc, htgt⟩ := hst
    rw [ty_tmrs_ok hwf.wf_ty hsrc htgt, bind_tc_ok]
    set sIdx : Fin ty_len.val := ⟨src_ty.val, hsrc⟩
    set tIdx : Fin ty_len.val := ⟨tgt_ty.val, htgt⟩
    set ta := tmrs.val[src_ty.val]'(Nat.lt_of_lt_of_le hsrc hwf.wf_ty.len_le_tmrs)
    set tb := tmrs.val[tgt_ty.val]'(Nat.lt_of_lt_of_le htgt hwf.wf_ty.len_le_tmrs)
    obtain ⟨imr, himr, himr_b⟩ := cmr_fail_refines h1 h2
    obtain ⟨amr, hamr, hamr_b⟩ := amr_fail_refines h1 h2
    let tm : Simplicity.Term J (tyDenote sIdx) (tyDenote tIdx) :=
      .fail (bytesToHash256 h1) (bytesToHash256 h2)
    obtain ⟨r1, hr1, hrc, hri, hrihr, hra⟩ :=
      mk_roots_for_term (jr := jr) tm imr imr amr ta tb
        himr_b himr_b hamr_b
        (wfTy_tmr_bytes hwf.wf_ty sIdx) (wfTy_tmr_bytes hwf.wf_ty tIdx)
    set nd : node.Node :=
      { op := node.OP_FAIL, left := 0#u32, right := 0#u32,
        src_ty, tgt_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
    have hop : NodeOpWf jetId tyDenote node_len.val
        (fun k hk => srcIdx ⟨k, hk⟩) (fun k hk => tgtIdx ⟨k, hk⟩) (fun k hk => denote ⟨k, hk⟩)
        nd sIdx tIdx tm :=
      NodeOpWf.fail (bytesToHash256 h1) (bytesToHash256 h2) rfl rfl rfl rfl
    obtain ⟨res, nodes', roots', len', hst', hspec⟩ :=
      store_node_push_refines hwf nd r1 sIdx tIdx tm rfl rfl rfl rfl hop hrc hri hrihr hra
    refine ⟨res, nodes', roots', len', by simp [himr, hamr, hr1, mk_node_eq]; exact hst', ?_⟩
    cases res with
    | Ok idx => exact ⟨hsrc, htgt, hspec.2⟩
    | Err _ => exact ⟨fun ⟨_, _, hcap⟩ => hspec.2.1 hcap, hspec.2.2⟩
  · rw [ty_tmrs_err hwf.wf_ty hst, bind_tc_ok]
    exact ⟨core.result.Result.Err node.NodeError.InvalidType, nodes, roots, node_len,
      rfl, fun ⟨h1, h2, _⟩ => hst ⟨h1, h2⟩, PushErr.of_hwf hwf⟩

-- (15) word

/-- `node_push_word` never panics on any inputs, and leaves the arena unchanged on `Err`. -/
theorem node_push_word_total
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (unit_ty word_ty n bit_offset : Std.U32) (word_cmr : Array Std.U8 32#usize) :
    ∃ res nodes' roots' node_len',
      node.node_push_word tys tmrs ty_len nodes roots node_len
          unit_ty word_ty n bit_offset word_cmr =
        ok (res, nodes', roots', node_len') ∧
      (∀ e, res = core.result.Result.Err e →
        nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len) :=
  total_push_of_wp (by unfold node.node_push_word; step*; all_goals (rcases t with ⟨_, _⟩; step*))

theorem node_push_word_refines
    (ty_len node_len : Std.Usize)
    {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (unit_ty word_ty n bit_offset : Std.U32) (word_cmr : Array Std.U8 32#usize)
    (w : BitVec (2 ^ n.val))
    (hw_cmr : toBytesList word_cmr = (Simplicity.Merkle.wordCmr n.val w).toBytes) :
    ∃ res nodes' roots' node_len',
      node.node_push_word tys tmrs ty_len nodes roots node_len
          unit_ty word_ty n bit_offset word_cmr =
        ok (res, nodes', roots', node_len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (hu : unit_ty.val < ty_len.val) (hw : word_ty.val < ty_len.val)
          (_ : n.val < 32)
          (hU : .unit = tyDenote ⟨unit_ty.val, hu⟩)
          (hW : .word n.val = tyDenote ⟨word_ty.val, hw⟩),
          PushOk jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote
            idx nodes' roots' node_len'
            { op := node.OP_WORD, left := bit_offset, right := 0#u32,
              src_ty := unit_ty, tgt_ty := word_ty, aux0 := n, aux1 := 0#u32, aux2 := 0#u32 }
            ⟨unit_ty.val, hu⟩ ⟨word_ty.val, hw⟩
            (castTerm hU hW (.word n.val w))
      | core.result.Result.Err _ =>
        ¬ (∃ (hu : unit_ty.val < ty_len.val) (_ : word_ty.val < ty_len.val),
              n.val < 32 ∧ tyDenote ⟨unit_ty.val, hu⟩ = .unit ∧
              TyIsWord tys ty_len.val hwf.wf_ty.len_le_tys word_ty n.val ∧
              HasCapacity nodes roots node_len) ∧
        PushErr jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len srcIdx tgtIdx denote
          nodes' roots' node_len' := by
  unfold node.node_push_word
  by_cases huw : unit_ty.val < ty_len.val ∧ word_ty.val < ty_len.val
  · obtain ⟨hu, hw⟩ := huw
    rw [ty_tmrs_ok hwf.wf_ty hu hw, bind_tc_ok]
    set uIdx : Fin ty_len.val := ⟨unit_ty.val, hu⟩
    set wIdx : Fin ty_len.val := ⟨word_ty.val, hw⟩
    set tu := tmrs.val[unit_ty.val]'(Nat.lt_of_lt_of_le hu hwf.wf_ty.len_le_tmrs)
    set tw := tmrs.val[word_ty.val]'(Nat.lt_of_lt_of_le hw hwf.wf_ty.len_le_tmrs)
    by_cases hn : n ≥ 32#u32
    · have hge : 32 ≤ n.val := hn
      refine ⟨core.result.Result.Err node.NodeError.InvalidType, nodes, roots, node_len,
        by simp [hn], ?_, PushErr.of_hwf hwf⟩
      rintro ⟨_, _, hlt, _⟩; omega
    · have hn_lt : n.val < 32 := by
        have : ¬ ((32#u32).val ≤ n.val) := hn; change ¬ (32 ≤ n.val) at this; omega
      obtain ⟨b, hb, hb_iff⟩ := ty_is_unit_wf hwf.wf_ty unit_ty
      cases b with
      | false =>
        refine ⟨core.result.Result.Err node.NodeError.InvalidType, nodes, roots, node_len,
          by simp [hn, hb], ?_, PushErr.of_hwf hwf⟩
        rintro ⟨hu', _, _, hU, _⟩
        have htrue : false = true := hb_iff.mpr ⟨hu', hU⟩
        cases htrue
      | true =>
        obtain ⟨_, hU⟩ := hb_iff.mp rfl
        obtain ⟨b1, hb1, hb1_iff, hb1_word⟩ := ty_is_word_refines hwf.wf_ty word_ty n
        cases b1 with
        | false =>
          refine ⟨core.result.Result.Err node.NodeError.InvalidType, nodes, roots, node_len,
            by simp [hn, hb, hb1], ?_, PushErr.of_hwf hwf⟩
          rintro ⟨_, _, _, _, hW, _⟩
          have htrue : false = true := hb1_iff.mpr hW
          cases htrue
        | true =>
          obtain ⟨_, hW⟩ := hb1_word rfl
          let tm : Simplicity.Term J (tyDenote uIdx) (tyDenote wIdx) :=
            castTerm hU.symm hW.symm (.word n.val w)
          obtain ⟨r1, hr1, hrc, hri, hrihr, hra⟩ :=
            mk_roots_for_term (jr := jr) tm word_cmr word_cmr word_cmr tu tw
              (by simp only [tm, cmr_castTerm, Simplicity.Merkle.cmr]; exact hw_cmr)
              (by simp only [tm, imr_castTerm, Simplicity.Merkle.imr]; exact hw_cmr)
              (by simp only [tm, amr_castTerm, Simplicity.Merkle.amr]; exact hw_cmr)
              (wfTy_tmr_bytes hwf.wf_ty uIdx) (wfTy_tmr_bytes hwf.wf_ty wIdx)
          set nd : node.Node :=
            { op := node.OP_WORD, left := bit_offset, right := 0#u32,
              src_ty := unit_ty, tgt_ty := word_ty, aux0 := n, aux1 := 0#u32, aux2 := 0#u32 }
          have hop : NodeOpWf jetId tyDenote node_len.val
              (fun k hk => srcIdx ⟨k, hk⟩) (fun k hk => tgtIdx ⟨k, hk⟩) (fun k hk => denote ⟨k, hk⟩)
              nd uIdx wIdx tm :=
            NodeOpWf.word (nd := nd) w hn_lt hU.symm hW.symm rfl rfl
          obtain ⟨res, nodes', roots', len', hst', hspec⟩ :=
            store_node_push_refines hwf nd r1 uIdx wIdx tm rfl rfl rfl rfl hop hrc hri hrihr hra
          refine ⟨res, nodes', roots', len',
            by simp [hn, hb, hb1, hr1, mk_node_eq]; exact hst', ?_⟩
          cases res with
          | Ok idx => exact ⟨hu, hw, hn_lt, hU.symm, hW.symm, hspec.2⟩
          | Err _ => exact ⟨fun ⟨_, _, _, _, _, hcap⟩ => hspec.2.1 hcap, hspec.2.2⟩
  · rw [ty_tmrs_err hwf.wf_ty huw, bind_tc_ok]
    exact ⟨core.result.Result.Err node.NodeError.InvalidType, nodes, roots, node_len,
      rfl, fun ⟨hu, hw, _⟩ => huw ⟨hu, hw⟩, PushErr.of_hwf hwf⟩

-- (16) jet

/-- `node_push_jet` never panics on any inputs, and leaves the arena unchanged on `Err`. -/
theorem node_push_jet_total
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (src_ty tgt_ty jet_id : Std.U32) (jet_cmr : Array Std.U8 32#usize) :
    ∃ res nodes' roots' node_len',
      node.node_push_jet tys tmrs ty_len nodes roots node_len src_ty tgt_ty jet_id jet_cmr =
        ok (res, nodes', roots', node_len') ∧
      (∀ e, res = core.result.Result.Err e →
        nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len) :=
  total_push_of_wp (by unfold node.node_push_jet; step*; try (rcases t with ⟨_, _⟩; step*))

theorem node_push_jet_refines
    (ty_len node_len : Std.Usize)
    {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (src_ty tgt_ty jet_id : Std.U32) (jet_cmr : Array Std.U8 32#usize)
    (j : (hsrc : src_ty.val < ty_len.val) → (htgt : tgt_ty.val < ty_len.val) →
      J (tyDenote ⟨src_ty.val, hsrc⟩) (tyDenote ⟨tgt_ty.val, htgt⟩))
    (hjet : ∀ (hsrc : src_ty.val < ty_len.val) (htgt : tgt_ty.val < ty_len.val),
      toBytesList jet_cmr = (jr.cmr (j hsrc htgt)).toBytes)
    (hjet_id : ∀ (hsrc : src_ty.val < ty_len.val) (htgt : tgt_ty.val < ty_len.val),
      jet_id = jetId (j hsrc htgt)) :
    ∃ res nodes' roots' node_len',
      node.node_push_jet tys tmrs ty_len nodes roots node_len src_ty tgt_ty jet_id jet_cmr =
        ok (res, nodes', roots', node_len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (hsrc : src_ty.val < ty_len.val) (htgt : tgt_ty.val < ty_len.val),
          PushOk jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote
            idx nodes' roots' node_len'
            { op := node.OP_JET, left := 0#u32, right := 0#u32,
              src_ty, tgt_ty, aux0 := jet_id, aux1 := 0#u32, aux2 := 0#u32 }
            ⟨src_ty.val, hsrc⟩ ⟨tgt_ty.val, htgt⟩
            (.jet (j hsrc htgt))
      | core.result.Result.Err _ =>
        ¬ (src_ty.val < ty_len.val ∧ tgt_ty.val < ty_len.val ∧ HasCapacity nodes roots node_len) ∧
        PushErr jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len srcIdx tgtIdx denote
          nodes' roots' node_len' := by
  unfold node.node_push_jet
  by_cases hst : src_ty.val < ty_len.val ∧ tgt_ty.val < ty_len.val
  · obtain ⟨hsrc, htgt⟩ := hst
    rw [ty_tmrs_ok hwf.wf_ty hsrc htgt, bind_tc_ok]
    set sIdx : Fin ty_len.val := ⟨src_ty.val, hsrc⟩
    set tIdx : Fin ty_len.val := ⟨tgt_ty.val, htgt⟩
    set ta := tmrs.val[src_ty.val]'(Nat.lt_of_lt_of_le hsrc hwf.wf_ty.len_le_tmrs)
    set tb := tmrs.val[tgt_ty.val]'(Nat.lt_of_lt_of_le htgt hwf.wf_ty.len_le_tmrs)
    let tm : Simplicity.Term J (tyDenote sIdx) (tyDenote tIdx) := .jet (j hsrc htgt)
    obtain ⟨r1, hr1, hrc, hri, hrihr, hra⟩ :=
      mk_roots_for_term (jr := jr) tm jet_cmr jet_cmr jet_cmr ta tb
        (hjet hsrc htgt) (hjet hsrc htgt) (hjet hsrc htgt)
        (wfTy_tmr_bytes hwf.wf_ty sIdx) (wfTy_tmr_bytes hwf.wf_ty tIdx)
    set nd : node.Node :=
      { op := node.OP_JET, left := 0#u32, right := 0#u32,
        src_ty, tgt_ty, aux0 := jet_id, aux1 := 0#u32, aux2 := 0#u32 }
    have hop : NodeOpWf jetId tyDenote node_len.val
        (fun k hk => srcIdx ⟨k, hk⟩) (fun k hk => tgtIdx ⟨k, hk⟩) (fun k hk => denote ⟨k, hk⟩)
        nd sIdx tIdx tm :=
      NodeOpWf.jet (j hsrc htgt) rfl rfl rfl (hjet_id hsrc htgt)
    obtain ⟨res, nodes', roots', len', hst', hspec⟩ :=
      store_node_push_refines hwf nd r1 sIdx tIdx tm rfl rfl rfl rfl hop hrc hri hrihr hra
    refine ⟨res, nodes', roots', len', by simp [hr1, mk_node_eq]; exact hst', ?_⟩
    cases res with
    | Ok idx => exact ⟨hsrc, htgt, hspec.2⟩
    | Err _ => exact ⟨fun ⟨_, _, hcap⟩ => hspec.2.1 hcap, hspec.2.2⟩
  · rw [ty_tmrs_err hwf.wf_ty hst, bind_tc_ok]
    exact ⟨core.result.Result.Err node.NodeError.InvalidType, nodes, roots, node_len,
      rfl, fun ⟨h1, h2, _⟩ => hst ⟨h1, h2⟩, PushErr.of_hwf hwf⟩

end PushCombinators

end SimplicityCore.Verification.Node
