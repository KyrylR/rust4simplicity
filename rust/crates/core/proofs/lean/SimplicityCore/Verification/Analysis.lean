/- Total-correctness refinement proofs for `simplicity_core::analysis`
against the pure-kernel specification `Simplicity.StaticAnalysis` and
`WfNodeArena`. -/
import SimplicityCore.Verification.Common
import SimplicityCore.Spec.Ty
import SimplicityCore.Spec.Term
import SimplicityCore.Spec.StaticAnalysis
import SimplicityCore.Verification.Types
import SimplicityCore.Verification.Node

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common
open SimplicityCore.Verification.Types
open SimplicityCore.Verification.Node

namespace SimplicityCore.Verification.Analysis

open simplicity_core

/-! ### Extracted constant and scalar facts -/

private theorem cost_overhead_val :
    analysis.COST_OVERHEAD.val = Simplicity.StaticAnalysis.costOverhead := by
  unfold analysis.COST_OVERHEAD Simplicity.StaticAnalysis.costOverhead; decide

private theorem io_extra_frames_val :
    analysis.IO_EXTRA_FRAMES.val = Simplicity.StaticAnalysis.ioExtraFrames := by
  unfold analysis.IO_EXTRA_FRAMES Simplicity.StaticAnalysis.ioExtraFrames; decide

private theorem consensus_max_cost_val :
    analysis.CONSENSUS_MAX_COST.val = 4000050000 := by
  unfold analysis.CONSENSUS_MAX_COST; decide

/-! ### Exact `maxStack`, `BoundsRefines`, `BoundsFitU32`, and `JetCostsWf` -/

/-- Exact peak call-stack depth of `simplicity_core::bit_machine::exec_into`
for a `Simplicity.Term` (matching `analysis.rs`'s `max_stack` recurrence). -/
def maxStack {J : Simplicity.Ty → Simplicity.Ty → Type} :
    {A B : Simplicity.Ty} → Simplicity.Term J A B → Nat
  | _, _, .iden | _, _, .unit | _, _, .witness _ | _, _, .fail _ _
  | _, _, .word _ _ | _, _, .jet _ => 1
  | _, _, .injl t | _, _, .injr t | _, _, .take t => maxStack t
  | _, _, .drop t | _, _, .assertl t _ | _, _, .assertr _ t => 1 + maxStack t
  | _, _, .case s t => 1 + max (maxStack s) (maxStack t)
  | _, _, .pair s t => max (1 + maxStack s) (maxStack t)
  | _, _, .comp s t => max (3 + maxStack s) (1 + maxStack t)
  | _, _, .disconnect s t => max (5 + maxStack s) (2 + maxStack t)

theorem maxStack_pos {J : Simplicity.Ty → Simplicity.Ty → Type}
    {A B : Simplicity.Ty} (t : Simplicity.Term J A B) :
    1 ≤ maxStack t := by
  induction t with
  | iden | unit | witness _ | fail _ _ | word _ _ | jet _ => exact Nat.le_refl 1
  | injl _ ih | injr _ ih | take _ ih => exact ih
  | drop _ ih | assertl _ _ ih | assertr _ _ ih
  | case _ _ ihs iht | pair _ _ ihs iht | comp _ _ ihs iht | disconnect _ _ ihs iht =>
      simp only [maxStack]; omega

@[simp] theorem extraCells_castTerm {J : Simplicity.Ty → Simplicity.Ty → Type}
    {A A' B B' : Simplicity.Ty} (hA : A = A') (hB : B = B') (t : Simplicity.Term J A B) :
    Simplicity.StaticAnalysis.extraCells (castTerm hA hB t) =
      Simplicity.StaticAnalysis.extraCells t := by subst hA hB; rfl

@[simp] theorem extraFrames_castTerm {J : Simplicity.Ty → Simplicity.Ty → Type}
    {A A' B B' : Simplicity.Ty} (hA : A = A') (hB : B = B') (t : Simplicity.Term J A B) :
    Simplicity.StaticAnalysis.extraFrames (castTerm hA hB t) =
      Simplicity.StaticAnalysis.extraFrames t := by subst hA hB; rfl

@[simp] theorem costBound_castTerm {J : Simplicity.Ty → Simplicity.Ty → Type}
    (jc : Simplicity.StaticAnalysis.JetCost J)
    {A A' B B' : Simplicity.Ty} (hA : A = A') (hB : B = B') (t : Simplicity.Term J A B) :
    Simplicity.StaticAnalysis.costBound jc (castTerm hA hB t) =
      Simplicity.StaticAnalysis.costBound jc t := by subst hA hB; rfl

@[simp] theorem maxStack_castTerm {J : Simplicity.Ty → Simplicity.Ty → Type}
    {A A' B B' : Simplicity.Ty} (hA : A = A') (hB : B = B') (t : Simplicity.Term J A B) :
    maxStack (castTerm hA hB t) = maxStack t := by subst hA hB; rfl

@[simp] theorem totalCells_castTerm {J : Simplicity.Ty → Simplicity.Ty → Type}
    {A A' B B' : Simplicity.Ty} (hA : A = A') (hB : B = B') (t : Simplicity.Term J A B) :
    Simplicity.StaticAnalysis.totalCells (castTerm hA hB t) =
      Simplicity.StaticAnalysis.totalCells t := by subst hA hB; rfl

@[simp] theorem totalFrames_castTerm {J : Simplicity.Ty → Simplicity.Ty → Type}
    {A A' B B' : Simplicity.Ty} (hA : A = A') (hB : B = B') (t : Simplicity.Term J A B) :
    Simplicity.StaticAnalysis.totalFrames (castTerm hA hB t) =
      Simplicity.StaticAnalysis.totalFrames t := by subst hA hB; rfl

/-- Exact refinement relation between a Rust `analysis.NodeBounds` and the
pure-kernel static resource bounds of `t : Simplicity.Term J A B` under `jc`. -/
structure BoundsRefines {J : Simplicity.Ty → Simplicity.Ty → Type}
    (jc : Simplicity.StaticAnalysis.JetCost J)
    {A B : Simplicity.Ty} (t : Simplicity.Term J A B)
    (b : analysis.NodeBounds) : Prop where
  extra_cells : b.extra_cells.val = Simplicity.StaticAnalysis.extraCells t
  extra_frames : b.extra_frames.val = Simplicity.StaticAnalysis.extraFrames t
  cost : b.cost.val = min (Simplicity.StaticAnalysis.costBound jc t) U32.max
  max_stack : b.max_stack.val = maxStack t

/-- Exact non-overflow condition for a `Simplicity.Term`'s checked `u32` bounds:
`extraCells`, `extraFrames`, and `maxStack` all fit in `u32` (`cost` saturates). -/
def BoundsFitU32 {J : Simplicity.Ty → Simplicity.Ty → Type}
    {A B : Simplicity.Ty} (t : Simplicity.Term J A B) : Prop :=
  Simplicity.StaticAnalysis.extraCells t ≤ U32.max ∧
  Simplicity.StaticAnalysis.extraFrames t ≤ U32.max ∧
  maxStack t ≤ U32.max

@[simp] theorem boundsFitU32_castTerm {J : Simplicity.Ty → Simplicity.Ty → Type}
    {A A' B B' : Simplicity.Ty} (hA : A = A') (hB : B = B') (t : Simplicity.Term J A B) :
    BoundsFitU32 (castTerm hA hB t) ↔ BoundsFitU32 t := by subst hA hB; rfl

theorem not_boundsFitU32_iff {J : Simplicity.Ty → Simplicity.Ty → Type}
    {A B : Simplicity.Ty} (t : Simplicity.Term J A B) :
    ¬ BoundsFitU32 t ↔
      Simplicity.StaticAnalysis.extraCells t > U32.max ∨
      Simplicity.StaticAnalysis.extraFrames t > U32.max ∨
      maxStack t > U32.max := by unfold BoundsFitU32; omega

theorem BoundsRefines.fit_u32 {J : Simplicity.Ty → Simplicity.Ty → Type}
    {jc : Simplicity.StaticAnalysis.JetCost J}
    {A B : Simplicity.Ty} {t : Simplicity.Term J A B} {b : analysis.NodeBounds}
    (h : BoundsRefines jc t b) : BoundsFitU32 t :=
  ⟨h.extra_cells ▸ u32_val_le_max b.extra_cells,
   h.extra_frames ▸ u32_val_le_max b.extra_frames,
   h.max_stack ▸ u32_val_le_max b.max_stack⟩

/-- Correspondence between a Rust `jet_costs : Slice Std.U32` table and an
abstract jet family `J` indexed by `jetId` with static cost model `jc`. -/
def JetCostsWf {J : Simplicity.Ty → Simplicity.Ty → Type}
    (jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32)
    (jc : Simplicity.StaticAnalysis.JetCost J)
    (jet_costs : Slice Std.U32) : Prop :=
  ∀ {A B : Simplicity.Ty} (j : J A B),
    ∃ h : (jetId j).val < jet_costs.length,
      (jet_costs.val[(jetId j).val]'h).val = jc.cost j

theorem JetCostsWf.empty (jet_costs : Slice Std.U32) :
    JetCostsWf (J := fun _ _ => PEmpty) (fun j => nomatch j)
      Simplicity.StaticAnalysis.JetCost.empty jet_costs :=
  fun j => nomatch j

/-! ### Saturating and checked `u32` arithmetic helpers -/

theorem saturating_add_min_u32 (a b : Nat) :
    min (min a U32.max + min b U32.max) U32.max = min (a + b) U32.max := by omega

theorem saturating_add_u32_val (x y : Std.U32) :
    (UScalar.saturating_add x y).val = min (x.val + y.val) U32.max := by
  unfold UScalar.saturating_add
  simp only [UScalar.val, UScalarTy.numBits, UScalar.max, U32.max, U32.numBits, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt] <;> omega

theorem saturating_add_u32_eq (x y : Std.U32) :
    core.num.U32.saturating_add x y = ok (UScalar.saturating_add x y) := rfl

/-! ### Internal helper specifications -/

private theorem max_spec (a b : Std.U32) :
    ∃ r, analysis.max a b = ok r ∧ r.val = max a.val b.val := by
  unfold analysis.max
  by_cases h : a > b
  · exact ⟨a, by simp [h], by have : b.val < a.val := h; omega⟩
  · exact ⟨b, by simp [h], by have : ¬ (b.val < a.val) := h; omega⟩

private theorem add_spec (a b : Std.U32) :
    ∃ res, analysis.add a b = ok res ∧
      if a.val + b.val ≤ U32.max then
        ∃ w, res = core.result.Result.Ok w ∧ w.val = a.val + b.val
      else
        res = core.result.Result.Err analysis.AnalysisError.Overflow := by
  unfold analysis.add
  obtain ⟨o, ho, hspec⟩ := u32_checked_add_spec a b
  rw [ho, bind_tc_ok]
  by_cases hle : a.val + b.val ≤ U32.max
  · rw [if_pos hle] at hspec; obtain ⟨w, rfl, hw⟩ := hspec
    exact ⟨_, rfl, by rw [if_pos hle]; exact ⟨w, rfl, hw⟩⟩
  · rw [if_neg hle] at hspec; subst hspec
    exact ⟨_, rfl, by rw [if_neg hle]⟩

private theorem cost1_spec (a : Std.U32) :
    ∃ r, analysis.cost1 a = ok r ∧
      r.val = min (Simplicity.StaticAnalysis.costOverhead + a.val) U32.max :=
  ⟨UScalar.saturating_add analysis.COST_OVERHEAD a, rfl, by rw [saturating_add_u32_val, cost_overhead_val]⟩

private theorem cost2_spec (a b : Std.U32) :
    ∃ r, analysis.cost2 a b = ok r ∧
      r.val = min (Simplicity.StaticAnalysis.costOverhead + a.val + b.val) U32.max := by
  unfold analysis.cost2; obtain ⟨r1, hr1, hr1v⟩ := cost1_spec a
  rw [hr1, bind_tc_ok, saturating_add_u32_eq]
  exact ⟨_, rfl, by rw [saturating_add_u32_val, hr1v]; omega⟩

private theorem cost3_spec (a b c : Std.U32) :
    ∃ r, analysis.cost3 a b c = ok r ∧
      r.val = min (Simplicity.StaticAnalysis.costOverhead + a.val + b.val + c.val) U32.max := by
  unfold analysis.cost3; obtain ⟨r1, hr1, hr1v⟩ := cost2_spec a b
  rw [hr1, bind_tc_ok, saturating_add_u32_eq]
  exact ⟨_, rfl, by rw [saturating_add_u32_val, hr1v]; omega⟩

private theorem leaf_eq (extra_cells cost : Std.U32) :
    analysis.leaf extra_cells cost =
      ok { extra_cells, extra_frames := 0#u32, cost, max_stack := 1#u32 } := rfl

private theorem ty_entry_eq (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx : Std.U32) :
    analysis.ty_entry tys ty_len idx =
      if hlen : ty_len.val > tys.length then
        ok (core.result.Result.Err analysis.AnalysisError.OutOfBounds)
      else if hidx : idx.val ≥ ty_len.val then
        ok (core.result.Result.Err analysis.AnalysisError.InvalidType)
      else
        let e := tys.val[idx.val]'(by simp only [Slice.length] at hlen; omega)
        if e.tag > types.TY_PROD then ok (core.result.Result.Err analysis.AnalysisError.InvalidType)
        else ok (core.result.Result.Ok e) := by
  unfold analysis.ty_entry
  simp only [lift, slice_len_ok, bind_tc_ok, gt_iff_lt, ge_iff_le, UScalar.lt_equiv,
    UScalar.le_equiv, Slice.len_val, U32.cast_Usize_val_eq]
  by_cases hlen : tys.length < ty_len.val
  · simp [hlen]
  · simp only [hlen, ↓reduceDIte, ↓reduceIte]
    by_cases hidx : ty_len.val ≤ idx.val
    · simp [hidx]
    · have hlt : idx.val < tys.val.length := by simp only [Slice.length] at hlen; omega
      simp [hidx, show ¬ (tys.length ≤ idx.val) by omega, slice_index_eq tys (U32.cast_Usize_val_eq idx) hlt]

private theorem ty_entry_total (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx : Std.U32) :
    ∃ res, analysis.ty_entry tys ty_len idx = ok res := by
  rw [ty_entry_eq]
  split; · exact ⟨_, rfl⟩
  split; · exact ⟨_, rfl⟩
  dsimp only; split <;> exact ⟨_, rfl⟩

private theorem ty_width_total (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx : Std.U32) :
    ∃ res, analysis.ty_width tys ty_len idx = ok res := by
  unfold analysis.ty_width
  obtain ⟨r, hr⟩ := ty_entry_total tys ty_len idx; rw [hr, bind_tc_ok]; cases r <;> exact ⟨_, rfl⟩

private theorem ty_entry_wf
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs ty_len.val tyDenote) {idx : Std.U32} (hidx : idx.val < ty_len.val) :
    analysis.ty_entry tys ty_len idx =
      ok (core.result.Result.Ok (tys.val[idx.val]'(Nat.lt_of_lt_of_le hidx hwf.len_le_tys))) := by
  rw [ty_entry_eq, dif_neg (Nat.not_lt_of_ge hwf.len_le_tys), dif_neg (by omega)]
  have hle := hwf.tag_le_prod ⟨idx.val, hidx⟩; dsimp only at hle
  have hng : ¬ ((tys.val[idx.val]'(Nat.lt_of_lt_of_le hidx hwf.len_le_tys)).tag > types.TY_PROD) := by
    show ¬ (types.TY_PROD.val < _); omega
  dsimp only; rw [if_neg hng]

private theorem ty_width_wf
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs ty_len.val tyDenote) {idx : Std.U32} (hidx : idx.val < ty_len.val) :
    ∃ w, analysis.ty_width tys ty_len idx = ok (core.result.Result.Ok w) ∧
      w.val = (tyDenote ⟨idx.val, hidx⟩).bitSize := by
  unfold analysis.ty_width; rw [ty_entry_wf hwf hidx, bind_tc_ok]
  exact ⟨_, rfl, (hwf.entry_wf ⟨idx.val, hidx⟩).1⟩

theorem wfTy_prod_of_denote
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {tyLen : Nat} {tyDenote : Fin tyLen → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs tyLen tyDenote) (i : Fin tyLen) {B C : Simplicity.Ty}
    (hprod : tyDenote i = .prod B C) :
    let e := tys.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_tys)
    e.tag = types.TY_PROD ∧
    e.bit_width.val = (Simplicity.Ty.prod B C).bitSize ∧
    ∃ (hl : e.left.val < tyLen), tyDenote ⟨e.left.val, hl⟩ = B := by
  have he := hwf.entry_wf i; dsimp only at he
  rcases he.2.2.2 with ⟨_, hu⟩ | ⟨_, _, _, hs⟩ | ⟨hl, _, htag, hp⟩
  · rw [hprod] at hu; cases hu
  · rw [hprod] at hs; cases hs
  · rw [hprod] at hp; injection hp with hB _
    exact ⟨htag, by rw [he.1, hprod], Nat.lt_trans hl i.isLt, hB.symm⟩

private theorem child_eq (nodes : Slice node.Node) (bounds : Slice analysis.NodeBounds)
    (i : Std.Usize) (c : Std.U32) :
    analysis.child nodes bounds i c =
      if c.val ≥ i.val then ok (core.result.Result.Err analysis.AnalysisError.InvalidChild)
      else if hn : c.val ≥ nodes.length then ok (core.result.Result.Err analysis.AnalysisError.OutOfBounds)
      else if hb : c.val ≥ bounds.length then ok (core.result.Result.Err analysis.AnalysisError.OutOfBounds)
      else ok (core.result.Result.Ok
        (nodes.val[c.val]'(by simp only [Slice.length] at hn; omega),
         bounds.val[c.val]'(by simp only [Slice.length] at hb; omega))) := by
  unfold analysis.child
  simp only [lift, slice_len_ok, bind_tc_ok, ge_iff_le, UScalar.le_equiv, Slice.len_val,
    U32.cast_Usize_val_eq]
  by_cases hc : i.val ≤ c.val
  · simp [hc]
  · simp only [hc, ↓reduceIte]
    by_cases hn : nodes.length ≤ c.val
    · simp [hn]
    · simp only [hn, ↓reduceDIte, ↓reduceIte]
      by_cases hb : bounds.length ≤ c.val
      · simp [hb]
      · have hn_lt : c.val < nodes.val.length := by simp only [Slice.length] at hn; omega
        have hb_lt : c.val < bounds.val.length := by simp only [Slice.length] at hb; omega
        simp [hb, slice_index_eq nodes (U32.cast_Usize_val_eq c) hn_lt,
          slice_index_eq bounds (U32.cast_Usize_val_eq c) hb_lt]

private theorem child_total (nodes : Slice node.Node) (bounds : Slice analysis.NodeBounds)
    (i : Std.Usize) (c : Std.U32) :
    ∃ res, analysis.child nodes bounds i c = ok res := by
  rw [child_eq]; repeat (first | exact ⟨_, rfl⟩ | split)

private theorem child_ok {nodes : Slice node.Node} {bounds : Slice analysis.NodeBounds}
    {i : Std.Usize} {c : Std.U32}
    (hci : c.val < i.val) (hcn : c.val < nodes.val.length) (hcb : c.val < bounds.val.length) :
    analysis.child nodes bounds i c =
      ok (core.result.Result.Ok (nodes.val[c.val]'hcn, bounds.val[c.val]'hcb)) := by
  rw [child_eq, if_neg (by omega), dif_neg (by simp only [Slice.length]; omega),
    dif_neg (by simp only [Slice.length]; omega)]

/-! ### Combinator step helper specifications -/

private theorem u32_lit_vals :
    (0#u32).val = 0 ∧ (1#u32).val = 1 ∧ (2#u32).val = 2 ∧ (3#u32).val = 3 ∧ (5#u32).val = 5 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

local macro "step_add" a:term "," b:term " => " v:ident "," hv:ident : tactic => `(tactic| (
  obtain ⟨r_, hr_, hs_⟩ := add_spec $a $b
  rw [hr_, bind_tc_ok]
  by_cases h_ : ($a).val + ($b).val ≤ U32.max
  swap
  · rw [if_neg h_] at hs_; rw [hs_]; dsimp only
    try simp only [u32_lit_vals] at h_
    exact ⟨_, rfl, by rw [if_neg (by omega)]⟩
  rw [if_pos h_] at hs_; obtain ⟨$v, heq_, hv_⟩ := hs_
  rw [heq_]; dsimp only
  try simp only [u32_lit_vals] at h_
  try simp only [u32_lit_vals] at hv_
  have $hv := hv_; clear hv_))

private theorem unary_spec (t : analysis.NodeBounds) (stack : Std.U32) :
    ∃ res, analysis.unary t stack = ok res ∧
      if stack.val + t.max_stack.val ≤ U32.max then
        ∃ b, res = core.result.Result.Ok b ∧
          b.extra_cells = t.extra_cells ∧ b.extra_frames = t.extra_frames ∧
          b.cost.val = min (Simplicity.StaticAnalysis.costOverhead + t.cost.val) U32.max ∧
          b.max_stack.val = stack.val + t.max_stack.val
      else res = core.result.Result.Err analysis.AnalysisError.Overflow := by
  unfold analysis.unary
  step_add stack, t.max_stack => ms, hms
  obtain ⟨c, hc, hcv⟩ := cost1_spec t.cost; simp only [hc, bind_tc_ok]
  exact ⟨_, rfl, by rw [if_pos (by omega)]; exact ⟨_, rfl, rfl, rfl, hcv, hms⟩⟩

private theorem comp_spec (s t : analysis.NodeBounds) (mid : Std.U32) :
    ∃ res, analysis.comp s t mid = ok res ∧
      if mid.val + max s.extra_cells.val t.extra_cells.val ≤ U32.max ∧
         1 + max s.extra_frames.val t.extra_frames.val ≤ U32.max ∧
         max (3 + s.max_stack.val) (1 + t.max_stack.val) ≤ U32.max then
        ∃ b, res = core.result.Result.Ok b ∧
          b.extra_cells.val = mid.val + max s.extra_cells.val t.extra_cells.val ∧
          b.extra_frames.val = 1 + max s.extra_frames.val t.extra_frames.val ∧
          b.cost.val = min (Simplicity.StaticAnalysis.costOverhead + mid.val + s.cost.val + t.cost.val) U32.max ∧
          b.max_stack.val = max (3 + s.max_stack.val) (1 + t.max_stack.val)
      else res = core.result.Result.Err analysis.AnalysisError.Overflow := by
  unfold analysis.comp
  obtain ⟨mc, hmc, hmcv⟩ := max_spec s.extra_cells t.extra_cells; rw [hmc, bind_tc_ok]
  step_add mid, mc => vc, hvc
  obtain ⟨mf, hmf, hmfv⟩ := max_spec s.extra_frames t.extra_frames; rw [hmf, bind_tc_ok]
  step_add 1#u32, mf => vf, hvf
  step_add 3#u32, s.max_stack => vls, hvls
  step_add 1#u32, t.max_stack => vrs, hvrs
  obtain ⟨cost, hcost, hcostv⟩ := cost3_spec mid s.cost t.cost
  obtain ⟨ms, hms, hmsv⟩ := max_spec vls vrs
  rw [hcost, bind_tc_ok, hms, bind_tc_ok]
  exact ⟨_, rfl, by rw [if_pos (by omega)]; exact ⟨_, rfl, by dsimp only; omega, by dsimp only; omega, hcostv, by dsimp only; omega⟩⟩

private theorem case_spec (s t : analysis.NodeBounds) :
    ∃ res, analysis.case s t = ok res ∧
      if 1 + max s.max_stack.val t.max_stack.val ≤ U32.max then
        ∃ b, res = core.result.Result.Ok b ∧
          b.extra_cells.val = max s.extra_cells.val t.extra_cells.val ∧
          b.extra_frames.val = max s.extra_frames.val t.extra_frames.val ∧
          b.cost.val = min (Simplicity.StaticAnalysis.costOverhead + max s.cost.val t.cost.val) U32.max ∧
          b.max_stack.val = 1 + max s.max_stack.val t.max_stack.val
      else res = core.result.Result.Err analysis.AnalysisError.Overflow := by
  unfold analysis.case
  obtain ⟨mms, hmms, hmmsv⟩ := max_spec s.max_stack t.max_stack; rw [hmms, bind_tc_ok]
  step_add 1#u32, mms => ms, hms
  obtain ⟨mc, hmc, hmcv⟩ := max_spec s.extra_cells t.extra_cells
  obtain ⟨mf, hmf, hmfv⟩ := max_spec s.extra_frames t.extra_frames
  obtain ⟨mcost, hmcost, hmcostv⟩ := max_spec s.cost t.cost
  obtain ⟨cost, hcost, hcostv⟩ := cost1_spec mcost
  rw [hmc, bind_tc_ok, hmf, bind_tc_ok, hmcost, bind_tc_ok, hcost, bind_tc_ok]
  exact ⟨_, rfl, by rw [if_pos (by omega)]; exact ⟨_, rfl, hmcv, hmfv, by rw [hcostv, hmcostv], by dsimp only; omega⟩⟩

private theorem pair_spec (s t : analysis.NodeBounds) :
    ∃ res, analysis.pair s t = ok res ∧
      if max (1 + s.max_stack.val) t.max_stack.val ≤ U32.max then
        ∃ b, res = core.result.Result.Ok b ∧
          b.extra_cells.val = max s.extra_cells.val t.extra_cells.val ∧
          b.extra_frames.val = max s.extra_frames.val t.extra_frames.val ∧
          b.cost.val = min (Simplicity.StaticAnalysis.costOverhead + s.cost.val + t.cost.val) U32.max ∧
          b.max_stack.val = max (1 + s.max_stack.val) t.max_stack.val
      else res = core.result.Result.Err analysis.AnalysisError.Overflow := by
  unfold analysis.pair
  have ht_le := u32_val_le_max t.max_stack
  step_add 1#u32, s.max_stack => ls, hls
  obtain ⟨mc, hmc, hmcv⟩ := max_spec s.extra_cells t.extra_cells
  obtain ⟨mf, hmf, hmfv⟩ := max_spec s.extra_frames t.extra_frames
  obtain ⟨cost, hcost, hcostv⟩ := cost2_spec s.cost t.cost
  obtain ⟨ms, hms, hmsv⟩ := max_spec ls t.max_stack
  rw [hmc, bind_tc_ok, hmf, bind_tc_ok, hcost, bind_tc_ok, hms, bind_tc_ok]
  exact ⟨_, rfl, by rw [if_pos (by omega)]; exact ⟨_, rfl, hmcv, hmfv, hcostv, by dsimp only; omega⟩⟩

private theorem disconnect_spec (s t : analysis.NodeBounds) (src tgt bw : Std.U32) :
    ∃ res, analysis.disconnect s t src tgt bw = ok res ∧
      if src.val + tgt.val + max s.extra_cells.val t.extra_cells.val ≤ U32.max ∧
         2 + max s.extra_frames.val t.extra_frames.val ≤ U32.max ∧
         max (5 + s.max_stack.val) (2 + t.max_stack.val) ≤ U32.max then
        ∃ b, res = core.result.Result.Ok b ∧
          b.extra_cells.val = src.val + tgt.val + max s.extra_cells.val t.extra_cells.val ∧
          b.extra_frames.val = 2 + max s.extra_frames.val t.extra_frames.val ∧
          b.cost.val = min (Simplicity.StaticAnalysis.costOverhead + src.val + src.val +
            tgt.val + bw.val + s.cost.val + t.cost.val) U32.max ∧
          b.max_stack.val = max (5 + s.max_stack.val) (2 + t.max_stack.val)
      else res = core.result.Result.Err analysis.AnalysisError.Overflow := by
  unfold analysis.disconnect
  step_add src, tgt => vio, hvio
  obtain ⟨mc, hmc, hmcv⟩ := max_spec s.extra_cells t.extra_cells; rw [hmc, bind_tc_ok]
  step_add vio, mc => vc, hvc
  obtain ⟨mf, hmf, hmfv⟩ := max_spec s.extra_frames t.extra_frames; rw [hmf, bind_tc_ok]
  step_add 2#u32, mf => vf, hvf
  step_add 5#u32, s.max_stack => vls, hvls
  step_add 2#u32, t.max_stack => vrs, hvrs
  obtain ⟨c0, hc0, hc0v⟩ := cost3_spec src src tgt
  obtain ⟨ms, hms, hmsv⟩ := max_spec vls vrs
  rw [hc0, bind_tc_ok, saturating_add_u32_eq, bind_tc_ok, saturating_add_u32_eq, bind_tc_ok,
    saturating_add_u32_eq, bind_tc_ok, hms, bind_tc_ok]
  exact ⟨_, rfl, by
    rw [if_pos (by omega)]
    exact ⟨_, rfl, by dsimp only; omega, by dsimp only; omega,
      by dsimp only; rw [saturating_add_u32_val, saturating_add_u32_val, saturating_add_u32_val, hc0v]; omega,
      by dsimp only; omega⟩⟩

/-! ### 1–3. `is_consensus_cost_valid`, `total_frames`, `total_cells` -/

theorem is_consensus_cost_valid_total (cost : Std.U32) :
    ∃ b, analysis.is_consensus_cost_valid cost = ok b := ⟨_, rfl⟩

theorem is_consensus_cost_valid_refines (cost : Std.U32) :
    ∃ b, analysis.is_consensus_cost_valid cost = ok b ∧ (b = true ↔ cost.val ≤ 4000050000) := by
  refine ⟨decide (cost ≤ analysis.CONSENSUS_MAX_COST), rfl, ?_⟩
  simp only [decide_eq_true_eq]
  change cost.val ≤ analysis.CONSENSUS_MAX_COST.val ↔ _; rw [consensus_max_cost_val]

theorem total_frames_total (b : analysis.NodeBounds) :
    ∃ res, analysis.total_frames b = ok res :=
  let ⟨res, hres, _⟩ := add_spec analysis.IO_EXTRA_FRAMES b.extra_frames; ⟨res, hres⟩

theorem total_frames_refines
    {J : Simplicity.Ty → Simplicity.Ty → Type}
    {jc : Simplicity.StaticAnalysis.JetCost J}
    {A B : Simplicity.Ty} {t : Simplicity.Term J A B}
    {b : analysis.NodeBounds} (hb : BoundsRefines jc t b) :
    ∃ res, analysis.total_frames b = ok res ∧
      match res with
      | core.result.Result.Ok tf =>
          tf.val = Simplicity.StaticAnalysis.totalFrames t ∧
          Simplicity.StaticAnalysis.totalFrames t ≤ U32.max
      | core.result.Result.Err e =>
          e = analysis.AnalysisError.Overflow ∧
          Simplicity.StaticAnalysis.totalFrames t > U32.max := by
  unfold analysis.total_frames
  obtain ⟨res, hres, hspec⟩ := add_spec analysis.IO_EXTRA_FRAMES b.extra_frames
  have hsum : analysis.IO_EXTRA_FRAMES.val + b.extra_frames.val =
      Simplicity.StaticAnalysis.totalFrames t := by rw [io_extra_frames_val, hb.extra_frames]; rfl
  rw [hsum] at hspec
  by_cases hle : Simplicity.StaticAnalysis.totalFrames t ≤ U32.max
  · rw [if_pos hle] at hspec; obtain ⟨tf, rfl, htf⟩ := hspec; exact ⟨_, hres, htf, hle⟩
  · rw [if_neg hle] at hspec; subst hspec; exact ⟨_, hres, rfl, by omega⟩

private def IsOk (m : RustM α) : Prop := ∃ x, m = ok x

private theorem isOk_ite {c : Prop} [Decidable c] {a b : RustM α}
    (ha : c → IsOk a) (hb : ¬ c → IsOk b) : IsOk (if c then a else b) := by
  by_cases h : c <;> simp [h, ha, hb]

private theorem isOk_bind {m : RustM α} {f : α → RustM β}
    (hm : IsOk m) (hf : ∀ x, IsOk (f x)) : IsOk (m >>= f) := by
  obtain ⟨x, hx⟩ := hm; obtain ⟨y, hy⟩ := hf x; exact ⟨y, by rw [hx, bind_tc_ok, hy]⟩

theorem total_cells_total
    (tys : Slice types.TyEntry) (ty_len : Std.Usize) (nd : node.Node) (b : analysis.NodeBounds) :
    ∃ res, analysis.total_cells tys ty_len nd b = ok res := by
  change IsOk _; unfold analysis.total_cells
  apply isOk_bind (ty_width_total tys ty_len nd.src_ty); rintro (w | _); swap; · exact ⟨_, rfl⟩
  apply isOk_bind (ty_width_total tys ty_len nd.tgt_ty); rintro (w1 | _); swap; · exact ⟨_, rfl⟩
  apply isOk_bind (let ⟨r, hr, _⟩ := add_spec w w1; ⟨r, hr⟩); rintro (io | _); swap; · exact ⟨_, rfl⟩
  exact let ⟨r, hr, _⟩ := add_spec io b.extra_cells; ⟨r, hr⟩

theorem total_cells_refines
    {J : Simplicity.Ty → Simplicity.Ty → Type}
    {jr : Simplicity.Merkle.JetRoot J}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {jc : Simplicity.StaticAnalysis.JetCost J}
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots}
    {nodeLen : Nat} {srcIdx tgtIdx : Fin nodeLen → Fin ty_len.val}
    {denote : (i : Fin nodeLen) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots nodeLen srcIdx tgtIdx denote)
    (i : Fin nodeLen) {b : analysis.NodeBounds} (hb : BoundsRefines jc (denote i) b) :
    ∃ res,
      analysis.total_cells tys ty_len
        (nodes.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_nodes)) b = ok res ∧
      match res with
      | core.result.Result.Ok tc =>
          tc.val = Simplicity.StaticAnalysis.totalCells (denote i) ∧
          Simplicity.StaticAnalysis.totalCells (denote i) ≤ U32.max
      | core.result.Result.Err e =>
          e = analysis.AnalysisError.Overflow ∧
          Simplicity.StaticAnalysis.totalCells (denote i) > U32.max := by
  unfold analysis.total_cells
  have hent := hwf.entry_wf i; dsimp only at hent
  obtain ⟨w, hw, hwv⟩ := ty_width_wf hwf.wf_ty (hwf.src_ty_lt i)
  obtain ⟨w1, hw1, hw1v⟩ := ty_width_wf hwf.wf_ty (hwf.tgt_ty_lt i)
  have hw_bs : w.val = (tyDenote (srcIdx i)).bitSize := by
    simpa only [show (⟨_, hwf.src_ty_lt i⟩ : Fin ty_len.val) = srcIdx i from Fin.ext hent.1] using hwv
  have hw1_bs : w1.val = (tyDenote (tgtIdx i)).bitSize := by
    simpa only [show (⟨_, hwf.tgt_ty_lt i⟩ : Fin ty_len.val) = tgtIdx i from Fin.ext hent.2.1] using hw1v
  simp only [hw, hw1, bind_tc_ok]
  obtain ⟨r2, hr2, hr2s⟩ := add_spec w w1; rw [hr2, bind_tc_ok]
  by_cases hio : w.val + w1.val ≤ U32.max
  · rw [if_pos hio] at hr2s; obtain ⟨io, rfl, hiov⟩ := hr2s
    obtain ⟨r3, hr3, hr3s⟩ := add_spec io b.extra_cells
    have htot : io.val + b.extra_cells.val = Simplicity.StaticAnalysis.totalCells (denote i) := by
      simp only [Simplicity.StaticAnalysis.totalCells, hiov, hw_bs, hw1_bs, hb.extra_cells]
    rw [htot] at hr3s
    by_cases hle : Simplicity.StaticAnalysis.totalCells (denote i) ≤ U32.max
    · rw [if_pos hle] at hr3s; obtain ⟨tc, rfl, htc⟩ := hr3s; exact ⟨_, hr3, htc, hle⟩
    · rw [if_neg hle] at hr3s; subst hr3s; exact ⟨_, hr3, rfl, by omega⟩
  · rw [if_neg hio] at hr2s; subst hr2s
    exact ⟨_, rfl, rfl, by simp only [Simplicity.StaticAnalysis.totalCells, ← hw_bs, ← hw1_bs]; omega⟩

/-! ### 4. `node_bounds_step` -/

theorem node_bounds_step_total
    (tys : Slice types.TyEntry) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (bounds : Slice analysis.NodeBounds)
    (i : Std.Usize) (jet_costs : Slice Std.U32) :
    ∃ res, analysis.node_bounds_step tys ty_len nodes bounds i jet_costs = ok res := by
  change IsOk _; unfold analysis.node_bounds_step
  simp only [slice_len_ok, bind_tc_ok]
  apply isOk_ite (fun _ => ⟨_, rfl⟩) fun hi => ?_
  have hi_lt : i.val < nodes.val.length := by
    have : ¬ ((Slice.len nodes).val ≤ i.val) := hi; rw [Slice.len_val, Slice.length] at this; omega
  rw [slice_index_usize_ok nodes i hi_lt, bind_tc_ok]
  have hleaf_ok (ec c : Std.U32) :
      IsOk (do let b ← analysis.leaf ec c; ok (core.result.Result.Ok b : core.result.Result analysis.NodeBounds analysis.AnalysisError)) := by
    simp only [leaf_eq, bind_tc_ok]; exact ⟨_, rfl⟩
  have hleaf_w (idx : Std.U32) :
      IsOk (do
        let r ← analysis.ty_width tys ty_len idx
        match r with
        | core.result.Result.Ok w =>
          let c ← analysis.cost1 w
          let b ← analysis.leaf 0#u32 c
          ok (core.result.Result.Ok b)
        | core.result.Result.Err e => ok (core.result.Result.Err e)) := by
    apply isOk_bind (ty_width_total tys ty_len idx); rintro (w | _); swap; · exact ⟨_, rfl⟩
    apply isOk_bind (let ⟨c, hc, _⟩ := cost1_spec w; ⟨c, hc⟩); intro c; exact hleaf_ok 0#u32 c
  have hunary (c s : Std.U32) :
      IsOk (do
        let r ← analysis.child nodes bounds i c
        match r with
        | core.result.Result.Ok p => let (_, t) := p; analysis.unary t s
        | core.result.Result.Err e => ok (core.result.Result.Err e)) := by
    apply isOk_bind (child_total nodes bounds i c); rintro (⟨_, t⟩ | _); swap; · exact ⟨_, rfl⟩
    exact let ⟨u, hu, _⟩ := unary_spec t s; ⟨u, hu⟩
  have hbinary : IsOk (do
      let r ← analysis.child nodes bounds i (nodes.val[i.val]'hi_lt).left
      match r with
      | core.result.Result.Ok c =>
        let (ls, s) := c
        let r1 ← analysis.child nodes bounds i (nodes.val[i.val]'hi_lt).right
        match r1 with
        | core.result.Result.Ok c1 =>
          let (_, t) := c1
          if (nodes.val[i.val]'hi_lt).op = node.OP_COMP then
            let r2 ← analysis.ty_width tys ty_len ls.tgt_ty
            match r2 with | core.result.Result.Ok mid => analysis.comp s t mid | core.result.Result.Err e => ok (core.result.Result.Err e)
          else if (nodes.val[i.val]'hi_lt).op = node.OP_CASE then analysis.case s t
          else if (nodes.val[i.val]'hi_lt).op = node.OP_PAIR then analysis.pair s t
          else
            let r2 ← analysis.ty_width tys ty_len ls.src_ty
            match r2 with
            | core.result.Result.Ok w =>
              let r3 ← analysis.ty_entry tys ty_len ls.tgt_ty
              match r3 with
              | core.result.Result.Ok e =>
                if e.tag != types.TY_PROD then ok (core.result.Result.Err analysis.AnalysisError.InvalidType)
                else
                  let r4 ← analysis.ty_width tys ty_len e.left
                  match r4 with
                  | core.result.Result.Ok b => analysis.disconnect s t w e.bit_width b
                  | core.result.Result.Err e1 => ok (core.result.Result.Err e1)
              | core.result.Result.Err e => ok (core.result.Result.Err e)
            | core.result.Result.Err e => ok (core.result.Result.Err e)
        | core.result.Result.Err e => ok (core.result.Result.Err e)
      | core.result.Result.Err e => ok (core.result.Result.Err e)) := by
    apply isOk_bind (child_total nodes bounds i _); rintro (⟨ls, s⟩ | _); swap; · exact ⟨_, rfl⟩
    dsimp only [uncurry]
    apply isOk_bind (child_total nodes bounds i _); rintro (⟨_, t⟩ | _); swap; · exact ⟨_, rfl⟩
    dsimp only [uncurry]
    apply isOk_ite
    · intro _; apply isOk_bind (ty_width_total tys ty_len ls.tgt_ty); rintro (mid | _); swap; · exact ⟨_, rfl⟩
      exact let ⟨u, hu, _⟩ := comp_spec s t mid; ⟨u, hu⟩
    intro _; apply isOk_ite (fun _ => let ⟨u, hu, _⟩ := case_spec s t; ⟨u, hu⟩)
    intro _; apply isOk_ite (fun _ => let ⟨u, hu, _⟩ := pair_spec s t; ⟨u, hu⟩)
    intro _; apply isOk_bind (ty_width_total tys ty_len ls.src_ty); rintro (w | _); swap; · exact ⟨_, rfl⟩
    apply isOk_bind (ty_entry_total tys ty_len ls.tgt_ty); rintro (e | _); swap; · exact ⟨_, rfl⟩
    apply isOk_ite (fun _ => ⟨_, rfl⟩); intro _
    apply isOk_bind (ty_width_total tys ty_len e.left); rintro (bw | _); swap; · exact ⟨_, rfl⟩
    exact let ⟨u, hu, _⟩ := disconnect_spec s t w e.bit_width bw; ⟨u, hu⟩
  refine isOk_ite (fun _ => hleaf_w _) fun _ =>
    isOk_ite (fun _ => hleaf_ok _ _) fun _ =>
    isOk_ite (fun _ => hunary _ 0#u32) fun _ =>
    isOk_ite (fun _ => hunary _ 0#u32) fun _ =>
    isOk_ite (fun _ => hunary _ 0#u32) fun _ =>
    isOk_ite (fun _ => hunary _ 1#u32) fun _ =>
    isOk_ite (fun _ => hunary _ 1#u32) fun _ =>
    isOk_ite (fun _ => hunary _ 1#u32) fun _ =>
    isOk_ite (fun _ => hbinary) fun _ =>
    isOk_ite (fun _ => hbinary) fun _ =>
    isOk_ite (fun _ => hbinary) fun _ =>
    isOk_ite (fun _ => hbinary) fun _ =>
    isOk_ite (fun _ => by
      apply isOk_bind (ty_width_total tys ty_len _); rintro (w | _); swap; · exact ⟨_, rfl⟩
      apply isOk_bind (let ⟨c, hc, _⟩ := cost1_spec w; ⟨c, hc⟩); intro c; exact hleaf_ok w c) fun _ =>
    isOk_ite (fun _ => hleaf_ok _ _) fun _ =>
    isOk_ite (fun _ => hleaf_w _) fun _ =>
    isOk_ite (fun _ => by
      simp only [lift, bind_tc_ok]
      apply isOk_ite (fun _ => ⟨_, rfl⟩) fun hj => ?_
      have hcast := U32.cast_Usize_val_eq (nodes.val[i.val]'hi_lt).aux0
      have hj_lt : (nodes.val[i.val]'hi_lt).aux0.val < jet_costs.val.length := by
        have : ¬ ((Slice.len jet_costs).val ≤ (UScalar.cast .Usize (nodes.val[i.val]'hi_lt).aux0).val) := hj
        rw [Slice.len_val, Slice.length, hcast] at this; omega
      rw [slice_index_eq jet_costs hcast hj_lt, bind_tc_ok]
      exact isOk_bind (let ⟨c, hc, _⟩ := cost1_spec _; ⟨c, hc⟩) fun c => hleaf_ok 0#u32 c)
    fun _ => ⟨_, rfl⟩

private theorem leaf_bounds_refines {J : Simplicity.Ty → Simplicity.Ty → Type}
    {jc : Simplicity.StaticAnalysis.JetCost J} {A B : Simplicity.Ty} {tm : Simplicity.Term J A B}
    (ec c : Std.U32)
    (hec : ec.val = Simplicity.StaticAnalysis.extraCells tm)
    (hef : Simplicity.StaticAnalysis.extraFrames tm = 0)
    (hc : c.val = min (Simplicity.StaticAnalysis.costBound jc tm) U32.max)
    (hms : maxStack tm = 1) :
    ∃ res, (do let b ← analysis.leaf ec c; ok (core.result.Result.Ok b)) = ok res ∧
      match res with
      | core.result.Result.Ok b => BoundsRefines jc tm b ∧ BoundsFitU32 tm
      | core.result.Result.Err e => e = analysis.AnalysisError.Overflow ∧ ¬ BoundsFitU32 tm := by
  simp only [leaf_eq, bind_tc_ok]
  refine ⟨_, rfl, ⟨hec, by simp [hef], hc, by simp [hms]⟩,
    ⟨hec ▸ u32_val_le_max ec, by omega, by rw [hms, u32_max_eq]; decide⟩⟩

private theorem unary_bounds_refines {J : Simplicity.Ty → Simplicity.Ty → Type}
    {jc : Simplicity.StaticAnalysis.JetCost J}
    {A B A' B' : Simplicity.Ty} {ch : Simplicity.Term J A' B'} {tm : Simplicity.Term J A B}
    {cb : analysis.NodeBounds} (hch : BoundsRefines jc ch cb) (stack : Std.U32)
    (hec : Simplicity.StaticAnalysis.extraCells tm = Simplicity.StaticAnalysis.extraCells ch)
    (hef : Simplicity.StaticAnalysis.extraFrames tm = Simplicity.StaticAnalysis.extraFrames ch)
    (hc : Simplicity.StaticAnalysis.costBound jc tm =
      Simplicity.StaticAnalysis.costOverhead + Simplicity.StaticAnalysis.costBound jc ch)
    (hms : maxStack tm = stack.val + maxStack ch) :
    ∃ res, analysis.unary cb stack = ok res ∧
      match res with
      | core.result.Result.Ok b => BoundsRefines jc tm b ∧ BoundsFitU32 tm
      | core.result.Result.Err e => e = analysis.AnalysisError.Overflow ∧ ¬ BoundsFitU32 tm := by
  obtain ⟨r, hr, hs⟩ := unary_spec cb stack
  have hfit := hch.fit_u32
  by_cases hle : stack.val + cb.max_stack.val ≤ U32.max
  · rw [if_pos hle] at hs; obtain ⟨b, rfl, hbec, hbef, hbc, hbms⟩ := hs
    refine ⟨_, hr, ⟨by rw [hbec, hch.extra_cells, hec], by rw [hbef, hch.extra_frames, hef],
      by rw [hbc, hch.cost, hc]; omega, by rw [hbms, hch.max_stack, hms]⟩,
      ⟨hec ▸ hfit.1, hef ▸ hfit.2.1, by rw [hms, ← hch.max_stack]; exact hle⟩⟩
  · rw [if_neg hle] at hs; subst hs
    exact ⟨_, hr, rfl, fun h => hle (by rw [hch.max_stack, ← hms]; exact h.2.2)⟩

local macro "dispatch_op" h:term : tactic => `(tactic| (
  rw [$h:term]
  simp only [u32_eq_iff, op_iden_val, op_unit_val, op_injl_val, op_injr_val, op_take_val,
    op_drop_val, op_assertl_val, op_assertr_val, op_comp_val, op_case_val, op_pair_val,
    op_disconnect_val, op_witness_val, op_fail_val, op_word_val, op_jet_val,
    Nat.reduceEqDiff, ↓reduceIte]))

private theorem node_bounds_step_refines_aux
    {J : Simplicity.Ty → Simplicity.Ty → Type}
    {jr : Simplicity.Merkle.JetRoot J}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {jc : Simplicity.StaticAnalysis.JetCost J}
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots}
    {nodeLen : Nat} {srcIdx tgtIdx : Fin nodeLen → Fin ty_len.val}
    {denote : (i : Fin nodeLen) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots nodeLen srcIdx tgtIdx denote)
    {jet_costs : Slice Std.U32} (hjc : JetCostsWf jetId jc jet_costs)
    {bounds : Slice analysis.NodeBounds}
    {i : Std.Usize} (hi : i.val < nodeLen) (hbounds : i.val ≤ bounds.length)
    (hpref : ∀ (k : Nat) (hk : k < i.val),
      BoundsRefines jc (denote ⟨k, Nat.lt_trans hk hi⟩)
        (bounds.val[k]'(Nat.lt_of_lt_of_le hk hbounds)))
    {nd : node.Node} (hnd : nodes.val[i.val]'(Nat.lt_of_lt_of_le hi hwf.len_le_nodes) = nd)
    {sIdx tIdx : Fin ty_len.val} (hnd_src : nd.src_ty.val = sIdx.val) (hnd_tgt : nd.tgt_ty.val = tIdx.val)
    {tm : Simplicity.Term J (tyDenote sIdx) (tyDenote tIdx)}
    (hop : NodeOpWf jetId tyDenote i.val
      (fun k hk => srcIdx ⟨k, Nat.lt_trans hk hi⟩)
      (fun k hk => tgtIdx ⟨k, Nat.lt_trans hk hi⟩)
      (fun k hk => denote ⟨k, Nat.lt_trans hk hi⟩) nd sIdx tIdx tm) :
    ∃ res,
      analysis.node_bounds_step tys ty_len nodes bounds i jet_costs = ok res ∧
      match res with
      | core.result.Result.Ok b => BoundsRefines jc tm b ∧ BoundsFitU32 tm
      | core.result.Result.Err e => e = analysis.AnalysisError.Overflow ∧ ¬ BoundsFitU32 tm := by
  have hi_nodes : i.val < nodes.val.length := Nat.lt_of_lt_of_le hi hwf.len_le_nodes
  have hnotge : ¬ (i ≥ Slice.len nodes) := by
    show ¬ ((Slice.len nodes).val ≤ i.val); rw [Slice.len_val]; exact Nat.not_le_of_gt hi_nodes
  have hgetn : Slice.index_usize nodes i = ok nd := by rw [slice_index_usize_ok nodes i hi_nodes, hnd]
  have hsrc_lt : nd.src_ty.val < ty_len.val := hnd_src ▸ sIdx.isLt
  have htgt_lt : nd.tgt_ty.val < ty_len.val := hnd_tgt ▸ tIdx.isLt
  have hsrc_fin : (⟨nd.src_ty.val, hsrc_lt⟩ : Fin ty_len.val) = sIdx := Fin.ext hnd_src
  have htgt_fin : (⟨nd.tgt_ty.val, htgt_lt⟩ : Fin ty_len.val) = tIdx := Fin.ext hnd_tgt
  unfold analysis.node_bounds_step
  simp only [slice_len_ok, bind_tc_ok, hnotge, ↓reduceIte, hgetn]
  cases hop with
  | iden _ hop_eq _ _ _ =>
      dispatch_op hop_eq
      obtain ⟨w, hw, hwv⟩ := ty_width_wf hwf.wf_ty hsrc_lt; rw [hsrc_fin] at hwv
      obtain ⟨c, hc, hcv⟩ := cost1_spec w; simp only [hw, hc, bind_tc_ok]
      exact leaf_bounds_refines 0#u32 c (by simp [Simplicity.StaticAnalysis.extraCells])
        (by simp [Simplicity.StaticAnalysis.extraFrames])
        (by simp [Simplicity.StaticAnalysis.costBound, hcv, hwv]) (by simp [maxStack])
  | unit _ hop_eq _ _ _ =>
      dispatch_op hop_eq
      exact leaf_bounds_refines 0#u32 analysis.COST_OVERHEAD
        (by simp [Simplicity.StaticAnalysis.extraCells])
        (by simp [Simplicity.StaticAnalysis.extraFrames])
        (by simp [Simplicity.StaticAnalysis.costBound, cost_overhead_val, Simplicity.StaticAnalysis.costOverhead, u32_max_eq])
        (by simp [maxStack])
  | injl hlt _ _ _ hop_eq _ _ | injr hlt _ _ _ hop_eq _ _ | take hlt _ _ _ hop_eq _ _ =>
      dispatch_op hop_eq
      simp only [child_ok hlt (Nat.lt_trans hlt hi_nodes) (Nat.lt_of_lt_of_le hlt hbounds), bind_tc_ok]
      exact unary_bounds_refines (hpref _ hlt) 0#u32
        (by simp [Simplicity.StaticAnalysis.extraCells]) (by simp [Simplicity.StaticAnalysis.extraFrames])
        (by simp [Simplicity.StaticAnalysis.costBound]) (by simp [maxStack])
  | drop hlt _ _ _ hop_eq _ _ | assertl hlt _ _ _ _ _ _ _ hop_eq _ _ | assertr hlt _ _ _ _ _ _ _ hop_eq _ _ =>
      dispatch_op hop_eq
      simp only [child_ok hlt (Nat.lt_trans hlt hi_nodes) (Nat.lt_of_lt_of_le hlt hbounds), bind_tc_ok]
      exact unary_bounds_refines (hpref _ hlt) 1#u32
        (by simp [Simplicity.StaticAnalysis.extraCells]) (by simp [Simplicity.StaticAnalysis.extraFrames])
        (by simp [Simplicity.StaticAnalysis.costBound]) (by simp [maxStack])
  | comp hs ht hsrc hmid htgt hop_eq _ =>
      dispatch_op hop_eq
      have hsn := Nat.lt_trans hs hi_nodes; have hsb := Nat.lt_of_lt_of_le hs hbounds
      have htn := Nat.lt_trans ht hi_nodes; have htb := Nat.lt_of_lt_of_le ht hbounds
      obtain ⟨ls, hls_def⟩ : ∃ x, nodes.val[nd.left.val]'hsn = x := ⟨_, rfl⟩
      obtain ⟨sb, hsb_def⟩ : ∃ x, bounds.val[nd.left.val]'hsb = x := ⟨_, rfl⟩
      obtain ⟨tb, htb_def⟩ : ∃ x, bounds.val[nd.right.val]'htb = x := ⟨_, rfl⟩
      rw [child_ok hs hsn hsb, hls_def, hsb_def, bind_tc_ok]; dsimp only [uncurry]
      rw [child_ok ht htn htb, htb_def, bind_tc_ok]; dsimp only [uncurry]
      have hls_wf := hwf.entry_wf ⟨nd.left.val, Nat.lt_trans hs hi⟩; dsimp only at hls_wf
      have hmid_lt : ls.tgt_ty.val < ty_len.val := hls_def ▸ hwf.tgt_ty_lt ⟨nd.left.val, Nat.lt_trans hs hi⟩
      obtain ⟨mid, hmid_eq, hmid_v⟩ := ty_width_wf hwf.wf_ty hmid_lt
      rw [show (⟨ls.tgt_ty.val, hmid_lt⟩ : Fin ty_len.val) = tgtIdx ⟨nd.left.val, Nat.lt_trans hs hi⟩ from
        Fin.ext ((congrArg (fun x : node.Node => x.tgt_ty.val) hls_def.symm).trans hls_wf.2.1)] at hmid_v
      rw [hmid_eq, bind_tc_ok]; dsimp only
      have hs_ref : BoundsRefines jc (denote ⟨nd.left.val, Nat.lt_trans hs hi⟩) sb := hsb_def ▸ hpref _ hs
      have ht_ref : BoundsRefines jc (denote ⟨nd.right.val, Nat.lt_trans ht hi⟩) tb := htb_def ▸ hpref _ ht
      obtain ⟨r, hr, hr_s⟩ := comp_spec sb tb mid
      by_cases hc : mid.val + max sb.extra_cells.val tb.extra_cells.val ≤ U32.max ∧
          1 + max sb.extra_frames.val tb.extra_frames.val ≤ U32.max ∧
          max (3 + sb.max_stack.val) (1 + tb.max_stack.val) ≤ U32.max
      · rw [if_pos hc] at hr_s; obtain ⟨b, rfl, h1, h2, h3, h4⟩ := hr_s
        refine ⟨_, hr, ⟨by simp [Simplicity.StaticAnalysis.extraCells, h1, hmid_v, hs_ref.extra_cells, ht_ref.extra_cells],
          by simp [Simplicity.StaticAnalysis.extraFrames, h2, hs_ref.extra_frames, ht_ref.extra_frames],
          by simp [Simplicity.StaticAnalysis.costBound, h3, hmid_v, hs_ref.cost, ht_ref.cost]; omega,
          by simp [maxStack, h4, hs_ref.max_stack, ht_ref.max_stack]⟩, ?_⟩
        simpa only [BoundsFitU32, Simplicity.StaticAnalysis.extraCells, Simplicity.StaticAnalysis.extraFrames,
          maxStack, extraCells_castTerm, extraFrames_castTerm, maxStack_castTerm,
          hs_ref.extra_cells, ht_ref.extra_cells, hs_ref.extra_frames, ht_ref.extra_frames,
          hs_ref.max_stack, ht_ref.max_stack, hmid_v] using hc
      · rw [if_neg hc] at hr_s; subst hr_s
        refine ⟨_, hr, rfl, fun h => hc ?_⟩
        simpa only [BoundsFitU32, Simplicity.StaticAnalysis.extraCells, Simplicity.StaticAnalysis.extraFrames,
          maxStack, extraCells_castTerm, extraFrames_castTerm, maxStack_castTerm,
          hs_ref.extra_cells, ht_ref.extra_cells, hs_ref.extra_frames, ht_ref.extra_frames,
          hs_ref.max_stack, ht_ref.max_stack, hmid_v] using h
  | case hs ht _ _ _ _ _ _ _ _ hop_eq _ =>
      dispatch_op hop_eq
      have hsb := Nat.lt_of_lt_of_le hs hbounds; have htb := Nat.lt_of_lt_of_le ht hbounds
      simp only [child_ok hs (Nat.lt_trans hs hi_nodes) hsb, child_ok ht (Nat.lt_trans ht hi_nodes) htb, bind_tc_ok]
      have hs_ref := hpref _ hs; have ht_ref := hpref _ ht
      obtain ⟨r, hr, hr_s⟩ := case_spec (bounds.val[nd.left.val]'hsb) (bounds.val[nd.right.val]'htb)
      by_cases hc : 1 + max (bounds.val[nd.left.val]'hsb).max_stack.val (bounds.val[nd.right.val]'htb).max_stack.val ≤ U32.max
      · rw [if_pos hc] at hr_s; obtain ⟨b, rfl, h1, h2, h3, h4⟩ := hr_s
        have hfs := hs_ref.fit_u32; have hft := ht_ref.fit_u32
        refine ⟨_, hr, ⟨by simp [Simplicity.StaticAnalysis.extraCells, h1, hs_ref.extra_cells, ht_ref.extra_cells],
          by simp [Simplicity.StaticAnalysis.extraFrames, h2, hs_ref.extra_frames, ht_ref.extra_frames],
          by simp [Simplicity.StaticAnalysis.costBound, h3, hs_ref.cost, ht_ref.cost]; omega,
          by simp [maxStack, h4, hs_ref.max_stack, ht_ref.max_stack]⟩, ?_⟩
        simp only [BoundsFitU32, Simplicity.StaticAnalysis.extraCells,
          Simplicity.StaticAnalysis.extraFrames, maxStack, extraCells_castTerm, extraFrames_castTerm, maxStack_castTerm]
        rw [hs_ref.max_stack, ht_ref.max_stack] at hc
        exact ⟨Nat.max_le.mpr ⟨hfs.1, hft.1⟩, Nat.max_le.mpr ⟨hfs.2.1, hft.2.1⟩, hc⟩
      · rw [if_neg hc] at hr_s; subst hr_s
        refine ⟨_, hr, rfl, fun h => hc ?_⟩
        rw [hs_ref.max_stack, ht_ref.max_stack]
        simpa [boundsFitU32_castTerm, BoundsFitU32, maxStack] using h.2.2
  | pair hs ht _ _ _ hop_eq _ =>
      dispatch_op hop_eq
      have hsb := Nat.lt_of_lt_of_le hs hbounds; have htb := Nat.lt_of_lt_of_le ht hbounds
      simp only [child_ok hs (Nat.lt_trans hs hi_nodes) hsb, child_ok ht (Nat.lt_trans ht hi_nodes) htb, bind_tc_ok]
      have hs_ref := hpref _ hs; have ht_ref := hpref _ ht
      obtain ⟨r, hr, hr_s⟩ := pair_spec (bounds.val[nd.left.val]'hsb) (bounds.val[nd.right.val]'htb)
      by_cases hc : max (1 + (bounds.val[nd.left.val]'hsb).max_stack.val) (bounds.val[nd.right.val]'htb).max_stack.val ≤ U32.max
      · rw [if_pos hc] at hr_s; obtain ⟨b, rfl, h1, h2, h3, h4⟩ := hr_s
        have hfs := hs_ref.fit_u32; have hft := ht_ref.fit_u32
        refine ⟨_, hr, ⟨by simp [Simplicity.StaticAnalysis.extraCells, h1, hs_ref.extra_cells, ht_ref.extra_cells],
          by simp [Simplicity.StaticAnalysis.extraFrames, h2, hs_ref.extra_frames, ht_ref.extra_frames],
          by simp [Simplicity.StaticAnalysis.costBound, h3, hs_ref.cost, ht_ref.cost]; omega,
          by simp [maxStack, h4, hs_ref.max_stack, ht_ref.max_stack]⟩, ?_⟩
        simp only [BoundsFitU32, Simplicity.StaticAnalysis.extraCells,
          Simplicity.StaticAnalysis.extraFrames, maxStack, extraCells_castTerm, extraFrames_castTerm, maxStack_castTerm]
        rw [hs_ref.max_stack, ht_ref.max_stack] at hc
        exact ⟨Nat.max_le.mpr ⟨hfs.1, hft.1⟩, Nat.max_le.mpr ⟨hfs.2.1, hft.2.1⟩, hc⟩
      · rw [if_neg hc] at hr_s; subst hr_s
        refine ⟨_, hr, rfl, fun h => hc ?_⟩
        rw [hs_ref.max_stack, ht_ref.max_stack]
        simpa [boundsFitU32_castTerm, BoundsFitU32, maxStack] using h.2.2
  | disconnect hs ht B C _ hsSrc hsTgt _ _ _ hop_eq _ =>
      dispatch_op hop_eq
      have hsn := Nat.lt_trans hs hi_nodes; have hsb := Nat.lt_of_lt_of_le hs hbounds
      have htn := Nat.lt_trans ht hi_nodes; have htb := Nat.lt_of_lt_of_le ht hbounds
      obtain ⟨ls, hls_def⟩ : ∃ x, nodes.val[nd.left.val]'hsn = x := ⟨_, rfl⟩
      obtain ⟨sb, hsb_def⟩ : ∃ x, bounds.val[nd.left.val]'hsb = x := ⟨_, rfl⟩
      obtain ⟨tb, htb_def⟩ : ∃ x, bounds.val[nd.right.val]'htb = x := ⟨_, rfl⟩
      rw [child_ok hs hsn hsb, hls_def, hsb_def, bind_tc_ok]; dsimp only [uncurry]
      rw [child_ok ht htn htb, htb_def, bind_tc_ok]; dsimp only [uncurry]
      have hls_wf := hwf.entry_wf ⟨nd.left.val, Nat.lt_trans hs hi⟩; dsimp only at hls_wf
      have hls_src_lt : ls.src_ty.val < ty_len.val := hls_def ▸ hwf.src_ty_lt ⟨nd.left.val, Nat.lt_trans hs hi⟩
      have hls_tgt_lt : ls.tgt_ty.val < ty_len.val := hls_def ▸ hwf.tgt_ty_lt ⟨nd.left.val, Nat.lt_trans hs hi⟩
      obtain ⟨wsrc, hwsrc, hwsrc_v⟩ := ty_width_wf hwf.wf_ty hls_src_lt
      rw [show (⟨ls.src_ty.val, hls_src_lt⟩ : Fin ty_len.val) = srcIdx ⟨nd.left.val, Nat.lt_trans hs hi⟩ from
        Fin.ext ((congrArg (fun x : node.Node => x.src_ty.val) hls_def.symm).trans hls_wf.1), hsSrc] at hwsrc_v
      have hprod_den : tyDenote ⟨ls.tgt_ty.val, hls_tgt_lt⟩ = .prod B C := by
        rw [show (⟨ls.tgt_ty.val, hls_tgt_lt⟩ : Fin ty_len.val) = tgtIdx ⟨nd.left.val, Nat.lt_trans hs hi⟩ from
          Fin.ext ((congrArg (fun x : node.Node => x.tgt_ty.val) hls_def.symm).trans hls_wf.2.1)]; exact hsTgt
      obtain ⟨he_tag, he_bw, he_left_lt, he_left_den⟩ := wfTy_prod_of_denote hwf.wf_ty ⟨_, hls_tgt_lt⟩ hprod_den
      obtain ⟨te, hte_def⟩ : ∃ x, tys.val[ls.tgt_ty.val]'(Nat.lt_of_lt_of_le hls_tgt_lt hwf.wf_ty.len_le_tys) = x := ⟨_, rfl⟩
      have hte_eq : analysis.ty_entry tys ty_len ls.tgt_ty = ok (core.result.Result.Ok te) := by
        rw [ty_entry_wf hwf.wf_ty hls_tgt_lt, hte_def]
      have htag_ne : (te.tag != types.TY_PROD) = false := by rw [← hte_def]; simp [he_tag]
      have hte_bw : te.bit_width.val = (Simplicity.Ty.prod B C).bitSize := hte_def ▸ he_bw
      have hte_left_lt : te.left.val < ty_len.val := hte_def ▸ he_left_lt
      obtain ⟨bw, hbw, hbw_v⟩ := ty_width_wf hwf.wf_ty hte_left_lt
      have hbw_bs : bw.val = B.bitSize := by
        rw [hbw_v, show (⟨te.left.val, hte_left_lt⟩ : Fin ty_len.val) = ⟨_, he_left_lt⟩ from
          Fin.ext (congrArg (fun x : types.TyEntry => x.left.val) hte_def.symm), he_left_den]
      rw [hwsrc, bind_tc_ok]; dsimp only
      rw [hte_eq, bind_tc_ok]; dsimp only
      rw [htag_ne, if_neg Bool.false_ne_true, hbw, bind_tc_ok]; dsimp only
      have hs_ref : BoundsRefines jc (denote ⟨nd.left.val, Nat.lt_trans hs hi⟩) sb := hsb_def ▸ hpref _ hs
      have ht_ref : BoundsRefines jc (denote ⟨nd.right.val, Nat.lt_trans ht hi⟩) tb := htb_def ▸ hpref _ ht
      obtain ⟨r, hr, hr_s⟩ := disconnect_spec sb tb wsrc te.bit_width bw
      by_cases hc : wsrc.val + te.bit_width.val + max sb.extra_cells.val tb.extra_cells.val ≤ U32.max ∧
          2 + max sb.extra_frames.val tb.extra_frames.val ≤ U32.max ∧
          max (5 + sb.max_stack.val) (2 + tb.max_stack.val) ≤ U32.max
      · rw [if_pos hc] at hr_s; obtain ⟨b, rfl, h1, h2, h3, h4⟩ := hr_s
        refine ⟨_, hr, ⟨by simp [Simplicity.StaticAnalysis.extraCells, h1, hwsrc_v, hte_bw, hs_ref.extra_cells, ht_ref.extra_cells],
          by simp [Simplicity.StaticAnalysis.extraFrames, h2, hs_ref.extra_frames, ht_ref.extra_frames],
          by simp [Simplicity.StaticAnalysis.costBound, h3, hwsrc_v, hte_bw, hbw_bs, hs_ref.cost, ht_ref.cost]; omega,
          by simp [maxStack, h4, hs_ref.max_stack, ht_ref.max_stack]⟩, ?_⟩
        simpa only [BoundsFitU32, Simplicity.StaticAnalysis.extraCells, Simplicity.StaticAnalysis.extraFrames,
          maxStack, extraCells_castTerm, extraFrames_castTerm, maxStack_castTerm,
          hs_ref.extra_cells, ht_ref.extra_cells, hs_ref.extra_frames, ht_ref.extra_frames,
          hs_ref.max_stack, ht_ref.max_stack, hwsrc_v, hte_bw] using hc
      · rw [if_neg hc] at hr_s; subst hr_s
        refine ⟨_, hr, rfl, fun h => hc ?_⟩
        simpa only [BoundsFitU32, Simplicity.StaticAnalysis.extraCells, Simplicity.StaticAnalysis.extraFrames,
          maxStack, extraCells_castTerm, extraFrames_castTerm, maxStack_castTerm,
          hs_ref.extra_cells, ht_ref.extra_cells, hs_ref.extra_frames, ht_ref.extra_frames,
          hs_ref.max_stack, ht_ref.max_stack, hwsrc_v, hte_bw] using h
  | witness _ hop_eq _ =>
      dispatch_op hop_eq
      obtain ⟨w, hw, hwv⟩ := ty_width_wf hwf.wf_ty htgt_lt; rw [htgt_fin] at hwv
      obtain ⟨c, hc, hcv⟩ := cost1_spec w; simp only [hw, hc, bind_tc_ok]
      exact leaf_bounds_refines w c (by simp [Simplicity.StaticAnalysis.extraCells, hwv])
        (by simp [Simplicity.StaticAnalysis.extraFrames])
        (by simp [Simplicity.StaticAnalysis.costBound, hcv, hwv]) (by simp [maxStack])
  | fail _ _ hop_eq _ _ _ =>
      dispatch_op hop_eq
      exact leaf_bounds_refines 0#u32 0#u32
        (by simp [Simplicity.StaticAnalysis.extraCells])
        (by simp [Simplicity.StaticAnalysis.extraFrames])
        (by simp [Simplicity.StaticAnalysis.costBound]) (by simp [maxStack])
  | word _ _ _ htgt hop_eq _ =>
      dispatch_op hop_eq
      obtain ⟨bw, hbw, hbwv⟩ := ty_width_wf hwf.wf_ty htgt_lt; rw [htgt_fin, ← htgt] at hbwv
      obtain ⟨c, hc, hcv⟩ := cost1_spec bw; simp only [hbw, hc, bind_tc_ok]
      exact leaf_bounds_refines 0#u32 c (by simp [Simplicity.StaticAnalysis.extraCells])
        (by simp [Simplicity.StaticAnalysis.extraFrames])
        (by simp [Simplicity.StaticAnalysis.costBound, hcv, hbwv]) (by simp [maxStack])
  | jet j hop_eq _ _ haux =>
      dispatch_op hop_eq; simp only [lift, bind_tc_ok]
      obtain ⟨hj_lt, hj_cost⟩ := hjc j
      have hcast : (UScalar.cast .Usize nd.aux0).val = (jetId j).val := by rw [U32.cast_Usize_val_eq, haux]
      have hng : ¬ (UScalar.cast .Usize nd.aux0 ≥ Slice.len jet_costs) := by
        show ¬ ((Slice.len jet_costs).val ≤ _); rw [Slice.len_val, hcast]; exact Nat.not_le_of_gt hj_lt
      obtain ⟨c, hc, hcv⟩ := cost1_spec (jet_costs.val[(jetId j).val]'hj_lt)
      simp only [hng, ↓reduceIte, slice_index_eq jet_costs hcast hj_lt, hc, bind_tc_ok]
      exact leaf_bounds_refines 0#u32 c (by simp [Simplicity.StaticAnalysis.extraCells])
        (by simp [Simplicity.StaticAnalysis.extraFrames])
        (by simp [Simplicity.StaticAnalysis.costBound, hcv, hj_cost]) (by simp [maxStack])

theorem node_bounds_step_refines
    {J : Simplicity.Ty → Simplicity.Ty → Type}
    {jr : Simplicity.Merkle.JetRoot J}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {jc : Simplicity.StaticAnalysis.JetCost J}
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots}
    {nodeLen : Nat} {srcIdx tgtIdx : Fin nodeLen → Fin ty_len.val}
    {denote : (i : Fin nodeLen) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots nodeLen srcIdx tgtIdx denote)
    {jet_costs : Slice Std.U32} (hjc : JetCostsWf jetId jc jet_costs)
    {bounds : Slice analysis.NodeBounds}
    {i : Std.Usize} (hi : i.val < nodeLen) (hbounds : i.val ≤ bounds.length)
    (hpref : ∀ (k : Nat) (hk : k < i.val),
      BoundsRefines jc (denote ⟨k, Nat.lt_trans hk hi⟩)
        (bounds.val[k]'(Nat.lt_of_lt_of_le hk hbounds))) :
    ∃ res,
      analysis.node_bounds_step tys ty_len nodes bounds i jet_costs = ok res ∧
      match res with
      | core.result.Result.Ok b => BoundsRefines jc (denote ⟨i.val, hi⟩) b ∧ BoundsFitU32 (denote ⟨i.val, hi⟩)
      | core.result.Result.Err e => e = analysis.AnalysisError.Overflow ∧ ¬ BoundsFitU32 (denote ⟨i.val, hi⟩) := by
  have hent := hwf.entry_wf ⟨i.val, hi⟩; dsimp only at hent
  exact node_bounds_step_refines_aux hwf hjc hi hbounds hpref rfl hent.1 hent.2.1 hent.2.2.2.2.1

/-! ### 5. `compute_bounds_into` -/

theorem compute_bounds_into_total
    (tys : Slice types.TyEntry) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (node_len : Std.Usize)
    (jet_costs : Slice Std.U32) (bounds : Slice analysis.NodeBounds) :
    ∃ res bounds',
      analysis.compute_bounds_into tys ty_len nodes node_len jet_costs bounds = ok (res, bounds') := by
  unfold analysis.compute_bounds_into
  simp only [slice_len_ok, bind_tc_ok]
  by_cases h1 : ty_len > Slice.len tys
  · simp only [h1, ↓reduceIte]; exact ⟨_, _, rfl⟩
  by_cases h2 : node_len > Slice.len nodes
  · simp only [h1, h2, ↓reduceIte]; exact ⟨_, _, rfl⟩
  by_cases h3 : node_len > Slice.len bounds
  · simp only [h1, h2, h3, ↓reduceIte]; exact ⟨_, _, rfl⟩
  simp only [h1, h2, h3, ↓reduceIte]
  obtain ⟨⟨res, bounds'⟩, hres, _⟩ := WP.spec_imp_exists (by
    unfold analysis.compute_bounds_into_loop
    apply loop.spec_decr_nat (measure := fun (_, iK) => node_len.val - iK.val)
      (inv := fun (_, iK) => iK.val ≤ node_len.val)
    · rintro ⟨boundsK, iK⟩ hiK
      unfold analysis.compute_bounds_into_loop.body
      by_cases hlt : iK < node_len
      · have hi_lt : iK.val < node_len.val := hlt
        simp only [hlt, ↓reduceIte]
        obtain ⟨r, hr⟩ := node_bounds_step_total tys ty_len nodes boundsK iK jet_costs
        rw [hr, bind_tc_ok]
        cases r with
        | Err _ => simp [WP.spec_ok]
        | Ok b =>
          simp only [slice_len_ok, bind_tc_ok]
          by_cases hge : iK ≥ Slice.len boundsK
          · simp [hge, WP.spec_ok]
          · have hi_blt : iK.val < boundsK.val.length := by
              have : ¬ ((Slice.len boundsK).val ≤ iK.val) := hge; rw [Slice.len_val, Slice.length] at this; omega
            obtain ⟨i1, hi1, hi1v⟩ := usize_succ_of_index boundsK iK hi_blt
            simp only [hge, ↓reduceIte, slice_update_ok boundsK iK b hi_blt, hi1, bind_tc_ok, WP.spec_ok]
            exact ⟨by omega, by omega⟩
      · simp [hlt, WP.spec_ok]
    · exact Nat.zero_le _ : analysis.compute_bounds_into_loop tys ty_len nodes node_len jet_costs bounds 0#usize ⦃ fun _ => True ⦄)
  exact ⟨res, bounds', hres⟩

theorem compute_bounds_into_refines
    {J : Simplicity.Ty → Simplicity.Ty → Type}
    {jr : Simplicity.Merkle.JetRoot J}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {jc : Simplicity.StaticAnalysis.JetCost J}
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots}
    {node_len : Std.Usize} {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    {jet_costs : Slice Std.U32} (hjc : JetCostsWf jetId jc jet_costs)
    (bounds : Slice analysis.NodeBounds) (hbounds : node_len.val ≤ bounds.length) :
    ∃ res bounds',
      analysis.compute_bounds_into tys ty_len nodes node_len jet_costs bounds = ok (res, bounds') ∧
      ∃ (hlen' : bounds'.length = bounds.length),
      match res with
      | core.result.Result.Ok () =>
          ∀ (i : Fin node_len.val),
            BoundsRefines jc (denote i)
              (bounds'.val[i.val]'(by simp only [Slice.length] at hlen' hbounds; omega))
      | core.result.Result.Err e =>
          e = analysis.AnalysisError.Overflow ∧
          ∃ (i : Fin node_len.val), ¬ BoundsFitU32 (denote i) := by
  have h1 : ¬ (ty_len > Slice.len tys) := by show ¬ ((Slice.len tys).val < _); rw [Slice.len_val]; exact Nat.not_lt_of_ge hwf.wf_ty.len_le_tys
  have h2 : ¬ (node_len > Slice.len nodes) := by show ¬ ((Slice.len nodes).val < _); rw [Slice.len_val]; exact Nat.not_lt_of_ge hwf.len_le_nodes
  have h3 : ¬ (node_len > Slice.len bounds) := by show ¬ ((Slice.len bounds).val < _); rw [Slice.len_val]; exact Nat.not_lt_of_ge hbounds
  have hspec :
      analysis.compute_bounds_into_loop tys ty_len nodes node_len jet_costs bounds 0#usize
        ⦃ fun (res, bounds') =>
          ∃ (hlen' : bounds'.length = bounds.length),
          match res with
          | core.result.Result.Ok () =>
              ∀ (i : Fin node_len.val), BoundsRefines jc (denote i)
                (bounds'.val[i.val]'(by simp only [Slice.length] at hlen' hbounds; omega))
          | core.result.Result.Err e =>
              e = analysis.AnalysisError.Overflow ∧ ∃ (i : Fin node_len.val), ¬ BoundsFitU32 (denote i) ⦄ := by
    unfold analysis.compute_bounds_into_loop
    apply loop.spec_decr_nat (measure := fun (_, iK) => node_len.val - iK.val)
      (inv := fun (boundsK, iK) =>
        ∃ (hiK : iK.val ≤ node_len.val) (hlenK : boundsK.length = bounds.length),
          ∀ (k : Nat) (hk : k < iK.val),
            BoundsRefines jc (denote ⟨k, Nat.lt_of_lt_of_le hk hiK⟩)
              (boundsK.val[k]'(by simp only [Slice.length] at hlenK hbounds; omega)))
    · rintro ⟨boundsK, iK⟩ ⟨hiK, hlenK, hpref⟩
      unfold analysis.compute_bounds_into_loop.body
      by_cases hlt : iK < node_len
      · have hi_lt : iK.val < node_len.val := hlt
        simp only [hlt, ↓reduceIte]
        obtain ⟨r, hr, hrs⟩ := node_bounds_step_refines hwf hjc hi_lt (by rw [hlenK]; omega) hpref
        rw [hr, bind_tc_ok]
        cases r with
        | Err _ => rw [WP.spec_ok]; exact ⟨hlenK, hrs.1, ⟨iK.val, hi_lt⟩, hrs.2⟩
        | Ok b =>
          have hi_blt : iK.val < boundsK.val.length := by simp only [Slice.length] at hlenK hbounds; omega
          have hng : ¬ (iK ≥ Slice.len boundsK) := by
            show ¬ ((Slice.len boundsK).val ≤ _); rw [Slice.len_val, Slice.length]; exact Nat.not_le_of_gt hi_blt
          obtain ⟨i1, hi1, hi1v⟩ := usize_succ_of_index boundsK iK hi_blt
          simp only [slice_len_ok, bind_tc_ok, hng, ↓reduceIte, slice_update_ok boundsK iK b hi_blt, hi1, WP.spec_ok]
          have hlen1 : (boundsK.set iK b).length = bounds.length := by rw [Slice.set_length, hlenK]
          refine ⟨⟨by omega, hlen1, fun k hk => ?_⟩, by omega⟩
          by_cases hki : k < iK.val
          · simpa [Slice.set_val_eq, show iK.val ≠ k by omega] using hpref k hki
          · obtain rfl : k = iK.val := by omega
            simpa [Slice.set_val_eq] using hrs.1
      · have hi_eq : iK.val = node_len.val := by simp at hlt; omega
        simp only [hlt, ↓reduceIte, WP.spec_ok]
        exact ⟨hlenK, fun i => hpref i.val (by omega)⟩
    · exact ⟨Nat.zero_le _, rfl, fun _ hk => by cases hk⟩
  obtain ⟨⟨res, bounds'⟩, hloop, hpost⟩ := WP.spec_imp_exists hspec
  refine ⟨res, bounds', ?_, hpost⟩
  unfold analysis.compute_bounds_into; simp only [slice_len_ok, bind_tc_ok, h1, h2, h3, ↓reduceIte]; exact hloop

theorem compute_bounds_into_ok_of_fit
    {J : Simplicity.Ty → Simplicity.Ty → Type}
    {jr : Simplicity.Merkle.JetRoot J}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {jc : Simplicity.StaticAnalysis.JetCost J}
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots}
    {node_len : Std.Usize} {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    {jet_costs : Slice Std.U32} (hjc : JetCostsWf jetId jc jet_costs)
    (bounds : Slice analysis.NodeBounds) (hbounds : node_len.val ≤ bounds.length)
    (hfit : ∀ (i : Fin node_len.val), BoundsFitU32 (denote i)) :
    ∃ bounds',
      analysis.compute_bounds_into tys ty_len nodes node_len jet_costs bounds =
        ok (core.result.Result.Ok (), bounds') ∧
      ∃ (hlen' : bounds'.length = bounds.length),
      ∀ (i : Fin node_len.val),
        BoundsRefines jc (denote i)
          (bounds'.val[i.val]'(by simp only [Slice.length] at hlen' hbounds; omega)) := by
  obtain ⟨res, bounds', hrun, hlen', hpost⟩ := compute_bounds_into_refines hwf hjc bounds hbounds
  cases res with
  | Ok u => cases u; exact ⟨bounds', hrun, hlen', hpost⟩
  | Err _ => obtain ⟨_, i, hnot⟩ := hpost; exact False.elim (hnot (hfit i))

/-! ### Non-vacuity check -/

theorem compute_bounds_into_empty_nonvacuous
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (jet_costs : Slice Std.U32) (bounds : Slice analysis.NodeBounds) :
    ∃ bounds',
      analysis.compute_bounds_into tys 0#usize nodes 0#usize jet_costs bounds =
        ok (core.result.Result.Ok (), bounds') ∧
      bounds'.length = bounds.length := by
  have hwf := WfNodeArena.empty
    (J := fun _ _ => PEmpty) Simplicity.Merkle.JetRoot.empty (fun j => nomatch j)
    (WfTyArena.empty tys tmrs) nodes roots
  obtain ⟨bounds', hres, hlen', _⟩ :=
    compute_bounds_into_ok_of_fit (ty_len := 0#usize) (node_len := 0#usize)
      hwf (JetCostsWf.empty jet_costs) bounds (Nat.zero_le _) (fun i => Fin.elim0 i)
  exact ⟨bounds', hres, hlen'⟩

end SimplicityCore.Verification.Analysis
