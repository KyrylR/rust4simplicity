/- Total-correctness refinement proofs for `simplicity_core::analysis`
against the pure-kernel specification `Simplicity.StaticAnalysis` and
`WfNodeArena`.

Defines the call-stack bound specification `maxStack` over `Simplicity.Term`
(reused by `Verification/BitMachine.lean`), the exact bounds refinement
predicate `BoundsRefines`, the checked-`u32` fit predicate `BoundsFitU32`, and
the jet-cost table correspondence `JetCostsWf`, and proves unconditional
panic-freedom (`*_total`) and exact functional refinement (`*_refines`) for
every public function in `simplicity_core::analysis`:
`is_consensus_cost_valid`, `total_frames`, `total_cells`, `node_bounds_step`,
and `compute_bounds_into`. -/
import SimplicityCore.Extraction
import SimplicityCore.Spec.Ty
import SimplicityCore.Spec.Term
import SimplicityCore.Spec.StaticAnalysis
import SimplicityCore.Verification.Types
import SimplicityCore.Verification.Node

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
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

private theorem op_iden_val : node.OP_IDEN.val = 0 := by unfold node.OP_IDEN; decide
private theorem op_unit_val : node.OP_UNIT.val = 1 := by unfold node.OP_UNIT; decide
private theorem op_injl_val : node.OP_INJL.val = 2 := by unfold node.OP_INJL; decide
private theorem op_injr_val : node.OP_INJR.val = 3 := by unfold node.OP_INJR; decide
private theorem op_take_val : node.OP_TAKE.val = 4 := by unfold node.OP_TAKE; decide
private theorem op_drop_val : node.OP_DROP.val = 5 := by unfold node.OP_DROP; decide
private theorem op_comp_val : node.OP_COMP.val = 6 := by unfold node.OP_COMP; decide
private theorem op_case_val : node.OP_CASE.val = 7 := by unfold node.OP_CASE; decide
private theorem op_assertl_val : node.OP_ASSERTL.val = 8 := by unfold node.OP_ASSERTL; decide
private theorem op_assertr_val : node.OP_ASSERTR.val = 9 := by unfold node.OP_ASSERTR; decide
private theorem op_pair_val : node.OP_PAIR.val = 10 := by unfold node.OP_PAIR; decide
private theorem op_disconnect_val : node.OP_DISCONNECT.val = 11 := by
  unfold node.OP_DISCONNECT; decide
private theorem op_witness_val : node.OP_WITNESS.val = 12 := by unfold node.OP_WITNESS; decide
private theorem op_fail_val : node.OP_FAIL.val = 13 := by unfold node.OP_FAIL; decide
private theorem op_word_val : node.OP_WORD.val = 14 := by unfold node.OP_WORD; decide
private theorem op_jet_val : node.OP_JET.val = 15 := by unfold node.OP_JET; decide

private theorem u32_max_eq : U32.max = 4294967295 := by simp [U32.max, U32.numBits]

private theorem u32_val_le_max (x : Std.U32) : x.val ≤ U32.max := by
  have := x.hBounds
  change x.val < 2 ^ 32 at this
  rw [u32_max_eq]
  omega

private theorem u32_eq_iff (a b : Std.U32) : a = b ↔ a.val = b.val := by
  cases a; cases b; simp [UScalar.val, BitVec.toNat_eq]

private theorem slice_len_ok {α : Type} (s : Slice α) :
    core.slice.Slice.len s = ok (Slice.len s) := rfl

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
  | drop _ ih | assertl _ _ ih | assertr _ _ ih => simp only [maxStack]; omega
  | case _ _ ihs iht | pair _ _ ihs iht | comp _ _ ihs iht | disconnect _ _ ihs iht =>
      simp only [maxStack]; omega

@[simp] theorem extraCells_castTerm {J : Simplicity.Ty → Simplicity.Ty → Type}
    {A A' B B' : Simplicity.Ty} (hA : A = A') (hB : B = B')
    (t : Simplicity.Term J A B) :
    Simplicity.StaticAnalysis.extraCells (castTerm hA hB t) =
      Simplicity.StaticAnalysis.extraCells t := by
  subst hA; subst hB; rfl

@[simp] theorem extraFrames_castTerm {J : Simplicity.Ty → Simplicity.Ty → Type}
    {A A' B B' : Simplicity.Ty} (hA : A = A') (hB : B = B')
    (t : Simplicity.Term J A B) :
    Simplicity.StaticAnalysis.extraFrames (castTerm hA hB t) =
      Simplicity.StaticAnalysis.extraFrames t := by
  subst hA; subst hB; rfl

@[simp] theorem costBound_castTerm {J : Simplicity.Ty → Simplicity.Ty → Type}
    (jc : Simplicity.StaticAnalysis.JetCost J)
    {A A' B B' : Simplicity.Ty} (hA : A = A') (hB : B = B')
    (t : Simplicity.Term J A B) :
    Simplicity.StaticAnalysis.costBound jc (castTerm hA hB t) =
      Simplicity.StaticAnalysis.costBound jc t := by
  subst hA; subst hB; rfl

@[simp] theorem maxStack_castTerm {J : Simplicity.Ty → Simplicity.Ty → Type}
    {A A' B B' : Simplicity.Ty} (hA : A = A') (hB : B = B')
    (t : Simplicity.Term J A B) :
    maxStack (castTerm hA hB t) = maxStack t := by
  subst hA; subst hB; rfl

@[simp] theorem totalCells_castTerm {J : Simplicity.Ty → Simplicity.Ty → Type}
    {A A' B B' : Simplicity.Ty} (hA : A = A') (hB : B = B')
    (t : Simplicity.Term J A B) :
    Simplicity.StaticAnalysis.totalCells (castTerm hA hB t) =
      Simplicity.StaticAnalysis.totalCells t := by
  subst hA; subst hB; rfl

@[simp] theorem totalFrames_castTerm {J : Simplicity.Ty → Simplicity.Ty → Type}
    {A A' B B' : Simplicity.Ty} (hA : A = A') (hB : B = B')
    (t : Simplicity.Term J A B) :
    Simplicity.StaticAnalysis.totalFrames (castTerm hA hB t) =
      Simplicity.StaticAnalysis.totalFrames t := by
  subst hA; subst hB; rfl

/-- Exact refinement relation between a Rust `analysis.NodeBounds` and the
pure-kernel static resource bounds of `t : Simplicity.Term J A B` under `jc`:
`extra_cells`, `extra_frames`, and `max_stack` match exactly, while `cost`
matches `min (costBound jc t) U32.max` (saturating `u32` arithmetic). -/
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
    {A A' B B' : Simplicity.Ty} (hA : A = A') (hB : B = B')
    (t : Simplicity.Term J A B) :
    BoundsFitU32 (castTerm hA hB t) ↔ BoundsFitU32 t := by
  subst hA; subst hB; rfl

theorem not_boundsFitU32_iff {J : Simplicity.Ty → Simplicity.Ty → Type}
    {A B : Simplicity.Ty} (t : Simplicity.Term J A B) :
    ¬ BoundsFitU32 t ↔
      Simplicity.StaticAnalysis.extraCells t > U32.max ∨
      Simplicity.StaticAnalysis.extraFrames t > U32.max ∨
      maxStack t > U32.max := by
  unfold BoundsFitU32; omega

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

/-- Non-vacuity: the empty jet family (`PEmpty`) satisfies `JetCostsWf` for any
`jet_costs` slice. -/
theorem JetCostsWf.empty (jet_costs : Slice Std.U32) :
    JetCostsWf (J := fun _ _ => PEmpty) (fun j => nomatch j)
      Simplicity.StaticAnalysis.JetCost.empty jet_costs :=
  fun j => nomatch j

/-! ### Saturating and checked `u32` arithmetic helpers -/

theorem saturating_add_min_u32 (a b : Nat) :
    min (min a U32.max + min b U32.max) U32.max = min (a + b) U32.max := by
  omega

private theorem saturating_add_u32_val (x y : Std.U32) :
    (UScalar.saturating_add x y).val = min (x.val + y.val) U32.max := by
  unfold UScalar.saturating_add
  simp only [UScalar.val, UScalarTy.numBits, UScalar.max, U32.max, U32.numBits,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt]
  · omega
  · omega

private theorem saturating_add_u32_eq (x y : Std.U32) :
    core.num.U32.saturating_add x y = ok (UScalar.saturating_add x y) := rfl

private theorem u32_checked_add_spec (x y : Std.U32) :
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

/-! ### Internal helper specifications (`max`, `add`, `cost1..3`, `ty_entry`, `ty_width`, `child`) -/

private theorem max_spec (a b : Std.U32) :
    ∃ r, analysis.max a b = ok r ∧ r.val = max a.val b.val := by
  unfold analysis.max
  by_cases h : a > b
  · have hlt : b.val < a.val := by simpa using h
    exact ⟨a, by simp [h], by omega⟩
  · have hle : a.val ≤ b.val := by simp at h; omega
    exact ⟨b, by simp [h], by omega⟩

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
  · rw [if_pos hle] at hspec
    obtain ⟨w, rfl, hw⟩ := hspec
    exact ⟨core.result.Result.Ok w, rfl, by rw [if_pos hle]; exact ⟨w, rfl, hw⟩⟩
  · rw [if_neg hle] at hspec
    subst hspec
    exact ⟨core.result.Result.Err analysis.AnalysisError.Overflow, rfl, by rw [if_neg hle]⟩

private theorem cost1_spec (a : Std.U32) :
    ∃ r, analysis.cost1 a = ok r ∧
      r.val = min (Simplicity.StaticAnalysis.costOverhead + a.val) U32.max := by
  unfold analysis.cost1
  refine ⟨UScalar.saturating_add analysis.COST_OVERHEAD a, rfl, ?_⟩
  rw [saturating_add_u32_val, cost_overhead_val]

private theorem cost2_spec (a b : Std.U32) :
    ∃ r, analysis.cost2 a b = ok r ∧
      r.val = min (Simplicity.StaticAnalysis.costOverhead + a.val + b.val) U32.max := by
  unfold analysis.cost2
  obtain ⟨r1, hr1, hr1_val⟩ := cost1_spec a
  rw [hr1, bind_tc_ok, saturating_add_u32_eq]
  refine ⟨UScalar.saturating_add r1 b, rfl, ?_⟩
  rw [saturating_add_u32_val, hr1_val]
  omega

private theorem cost3_spec (a b c : Std.U32) :
    ∃ r, analysis.cost3 a b c = ok r ∧
      r.val = min (Simplicity.StaticAnalysis.costOverhead + a.val + b.val + c.val) U32.max := by
  unfold analysis.cost3
  obtain ⟨r1, hr1, hr1_val⟩ := cost2_spec a b
  rw [hr1, bind_tc_ok, saturating_add_u32_eq]
  refine ⟨UScalar.saturating_add r1 c, rfl, ?_⟩
  rw [saturating_add_u32_val, hr1_val]
  omega

private theorem leaf_eq (extra_cells cost : Std.U32) :
    analysis.leaf extra_cells cost =
      ok { extra_cells, extra_frames := 0#u32, cost, max_stack := 1#u32 } := rfl

private theorem ty_entry_eq
    (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx : Std.U32) :
    analysis.ty_entry tys ty_len idx =
      if hlen : ty_len.val > tys.length then
        ok (core.result.Result.Err analysis.AnalysisError.OutOfBounds)
      else if hidx : idx.val ≥ ty_len.val then
        ok (core.result.Result.Err analysis.AnalysisError.InvalidType)
      else
        let e := tys.val[idx.val]'(by simp only [Slice.length] at hlen; omega)
        if e.tag > types.TY_PROD then
          ok (core.result.Result.Err analysis.AnalysisError.InvalidType)
        else
          ok (core.result.Result.Ok e) := by
  unfold analysis.ty_entry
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

private theorem ty_entry_total
    (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx : Std.U32) :
    ∃ res, analysis.ty_entry tys ty_len idx = ok res := by
  rw [ty_entry_eq]
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · dsimp only; split <;> exact ⟨_, rfl⟩

private theorem ty_width_total
    (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx : Std.U32) :
    ∃ res, analysis.ty_width tys ty_len idx = ok res := by
  unfold analysis.ty_width
  obtain ⟨r, hr⟩ := ty_entry_total tys ty_len idx
  rw [hr, bind_tc_ok]
  cases r <;> exact ⟨_, rfl⟩

private theorem ty_entry_wf
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs ty_len.val tyDenote)
    {idx : Std.U32} (hidx : idx.val < ty_len.val) :
    analysis.ty_entry tys ty_len idx =
      ok (core.result.Result.Ok
        (tys.val[idx.val]'(Nat.lt_of_lt_of_le hidx hwf.len_le_tys))) := by
  rw [ty_entry_eq, dif_neg (Nat.not_lt_of_ge hwf.len_le_tys), dif_neg (by omega)]
  have hle : (tys.val[idx.val]'(Nat.lt_of_lt_of_le hidx hwf.len_le_tys)).tag.val ≤
      types.TY_PROD.val := hwf.tag_le_prod ⟨idx.val, hidx⟩
  have hnotgt : ¬ ((tys.val[idx.val]'(Nat.lt_of_lt_of_le hidx hwf.len_le_tys)).tag >
      types.TY_PROD) := by
    show ¬ (types.TY_PROD.val < (tys.val[idx.val]'(Nat.lt_of_lt_of_le hidx hwf.len_le_tys)).tag.val)
    omega
  simp [hnotgt]

private theorem ty_width_wf
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs ty_len.val tyDenote)
    {idx : Std.U32} (hidx : idx.val < ty_len.val) :
    ∃ w, analysis.ty_width tys ty_len idx = ok (core.result.Result.Ok w) ∧
      w.val = (tyDenote ⟨idx.val, hidx⟩).bitSize := by
  unfold analysis.ty_width
  rw [ty_entry_wf hwf hidx, bind_tc_ok]
  exact ⟨_, rfl, (hwf.entry_wf ⟨idx.val, hidx⟩).1⟩

private theorem wfTy_prod_of_denote
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {tyLen : Nat} {tyDenote : Fin tyLen → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs tyLen tyDenote)
    (i : Fin tyLen) {B C : Simplicity.Ty}
    (hprod : tyDenote i = .prod B C) :
    let e := tys.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_tys)
    e.tag = types.TY_PROD ∧
    e.bit_width.val = (Simplicity.Ty.prod B C).bitSize ∧
    ∃ (hl : e.left.val < tyLen), tyDenote ⟨e.left.val, hl⟩ = B := by
  have he := hwf.entry_wf i
  dsimp only at he
  rcases he.2.2.2 with ⟨_, hu⟩ | ⟨_, _, _, hs⟩ | ⟨hl, _, htag, hp⟩
  · rw [hprod] at hu; cases hu
  · rw [hprod] at hs; cases hs
  · rw [hprod] at hp
    injection hp with hB _
    exact ⟨htag, by rw [he.1, hprod], Nat.lt_trans hl i.isLt, hB.symm⟩

private theorem child_eq
    (nodes : Slice node.Node) (bounds : Slice analysis.NodeBounds)
    (i : Std.Usize) (c : Std.U32) :
    analysis.child nodes bounds i c =
      if c.val ≥ i.val then
        ok (core.result.Result.Err analysis.AnalysisError.InvalidChild)
      else if hn : c.val ≥ nodes.length then
        ok (core.result.Result.Err analysis.AnalysisError.OutOfBounds)
      else if hb : c.val ≥ bounds.length then
        ok (core.result.Result.Err analysis.AnalysisError.OutOfBounds)
      else
        ok (core.result.Result.Ok
          (nodes.val[c.val]'(by simp only [Slice.length] at hn; omega),
           bounds.val[c.val]'(by simp only [Slice.length] at hb; omega))) := by
  unfold analysis.child
  simp only [lift, slice_len_ok, bind_tc_ok]
  have hcast : (UScalar.cast .Usize c).val = c.val := U32.cast_Usize_val_eq c
  by_cases hc : c.val ≥ i.val
  · have hge : UScalar.cast .Usize c ≥ i := by
      show i.val ≤ (UScalar.cast .Usize c).val; omega
    simp [hc, hge]
  · have hlt : ¬ (UScalar.cast .Usize c ≥ i) := by
      show ¬ (i.val ≤ (UScalar.cast .Usize c).val); omega
    simp only [hc, hlt, ↓reduceIte]
    by_cases hn : c.val ≥ nodes.length
    · have hge : UScalar.cast .Usize c ≥ Slice.len nodes := by
        show (Slice.len nodes).val ≤ (UScalar.cast .Usize c).val
        rw [Slice.len_val]; omega
      simp [hn, hge]
    · have hlt_n : ¬ (UScalar.cast .Usize c ≥ Slice.len nodes) := by
        show ¬ ((Slice.len nodes).val ≤ (UScalar.cast .Usize c).val)
        rw [Slice.len_val]; omega
      simp only [hn, hlt_n, ↓reduceDIte, ↓reduceIte]
      by_cases hb : c.val ≥ bounds.length
      · have hge : UScalar.cast .Usize c ≥ Slice.len bounds := by
          show (Slice.len bounds).val ≤ (UScalar.cast .Usize c).val
          rw [Slice.len_val]; omega
        simp [hb, hge]
      · have hlt_b : ¬ (UScalar.cast .Usize c ≥ Slice.len bounds) := by
          show ¬ ((Slice.len bounds).val ≤ (UScalar.cast .Usize c).val)
          rw [Slice.len_val]; omega
        simp only [hb, hlt_b, ↓reduceDIte, ↓reduceIte]
        have hn_lt : c.val < nodes.val.length := by simp only [Slice.length] at hn; omega
        have hb_lt : c.val < bounds.val.length := by simp only [Slice.length] at hb; omega
        have hgetn : Slice.index_usize nodes (UScalar.cast .Usize c) =
            ok (nodes.val[c.val]'hn_lt) := by
          simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hcast,
            List.getElem?_eq_getElem hn_lt]
        have hgetb : Slice.index_usize bounds (UScalar.cast .Usize c) =
            ok (bounds.val[c.val]'hb_lt) := by
          simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hcast,
            List.getElem?_eq_getElem hb_lt]
        simp [hgetn, hgetb]

private theorem child_total
    (nodes : Slice node.Node) (bounds : Slice analysis.NodeBounds)
    (i : Std.Usize) (c : Std.U32) :
    ∃ res, analysis.child nodes bounds i c = ok res := by
  rw [child_eq]
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · split <;> exact ⟨_, rfl⟩

private theorem child_ok
    {nodes : Slice node.Node} {bounds : Slice analysis.NodeBounds}
    {i : Std.Usize} {c : Std.U32}
    (hci : c.val < i.val) (hcn : c.val < nodes.val.length) (hcb : c.val < bounds.val.length) :
    analysis.child nodes bounds i c =
      ok (core.result.Result.Ok (nodes.val[c.val]'hcn, bounds.val[c.val]'hcb)) := by
  have hcn' : ¬ (c.val ≥ nodes.length) := by simp only [Slice.length]; omega
  have hcb' : ¬ (c.val ≥ bounds.length) := by simp only [Slice.length]; omega
  rw [child_eq, if_neg (by omega), dif_neg hcn', dif_neg hcb']

/-! ### Combinator step helper specifications (`unary`, `comp`, `case`, `pair`, `disconnect`) -/

private theorem unary_spec (t : analysis.NodeBounds) (stack : Std.U32) :
    ∃ res, analysis.unary t stack = ok res ∧
      if stack.val + t.max_stack.val ≤ U32.max then
        ∃ b, res = core.result.Result.Ok b ∧
          b.extra_cells = t.extra_cells ∧
          b.extra_frames = t.extra_frames ∧
          b.cost.val = min (Simplicity.StaticAnalysis.costOverhead + t.cost.val) U32.max ∧
          b.max_stack.val = stack.val + t.max_stack.val
      else
        res = core.result.Result.Err analysis.AnalysisError.Overflow := by
  unfold analysis.unary
  obtain ⟨r, hr, hr_spec⟩ := add_spec stack t.max_stack
  rw [hr, bind_tc_ok]
  by_cases hle : stack.val + t.max_stack.val ≤ U32.max
  · rw [if_pos hle] at hr_spec
    obtain ⟨ms, rfl, hms⟩ := hr_spec
    obtain ⟨c, hc, hc_val⟩ := cost1_spec t.cost
    simp only [hc, bind_tc_ok]
    refine ⟨core.result.Result.Ok { t with cost := c, max_stack := ms }, rfl, ?_⟩
    rw [if_pos hle]
    exact ⟨_, rfl, rfl, rfl, hc_val, hms⟩
  · rw [if_neg hle] at hr_spec
    subst hr_spec
    exact ⟨core.result.Result.Err analysis.AnalysisError.Overflow, rfl, by rw [if_neg hle]⟩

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
      else
        res = core.result.Result.Err analysis.AnalysisError.Overflow := by
  unfold analysis.comp
  obtain ⟨mc, hmc, hmc_val⟩ := max_spec s.extra_cells t.extra_cells
  rw [hmc, bind_tc_ok]
  obtain ⟨rc, hrc, hrc_spec⟩ := add_spec mid mc
  rw [hrc, bind_tc_ok]
  by_cases hc : mid.val + mc.val ≤ U32.max
  · rw [if_pos hc] at hrc_spec
    obtain ⟨vc, rfl, hvc⟩ := hrc_spec
    obtain ⟨mf, hmf, hmf_val⟩ := max_spec s.extra_frames t.extra_frames
    simp only [hmf, bind_tc_ok]
    obtain ⟨rf, hrf, hrf_spec⟩ := add_spec 1#u32 mf
    rw [hrf, bind_tc_ok]
    by_cases hf : (1#u32).val + mf.val ≤ U32.max
    · rw [if_pos hf] at hrf_spec
      obtain ⟨vf, rfl, hvf⟩ := hrf_spec
      obtain ⟨rls, hrls, hrls_spec⟩ := add_spec 3#u32 s.max_stack
      simp only [hrls, bind_tc_ok]
      by_cases hls : (3#u32).val + s.max_stack.val ≤ U32.max
      · rw [if_pos hls] at hrls_spec
        obtain ⟨vls, rfl, hvls⟩ := hrls_spec
        obtain ⟨rrs, hrrs, hrrs_spec⟩ := add_spec 1#u32 t.max_stack
        simp only [hrrs, bind_tc_ok]
        by_cases hrs : (1#u32).val + t.max_stack.val ≤ U32.max
        · rw [if_pos hrs] at hrrs_spec
          obtain ⟨vrs, rfl, hvrs⟩ := hrrs_spec
          obtain ⟨cost, hcost, hcost_val⟩ := cost3_spec mid s.cost t.cost
          obtain ⟨ms, hms, hms_val⟩ := max_spec vls vrs
          simp only [hcost, hms, bind_tc_ok]
          have hall :
              mid.val + max s.extra_cells.val t.extra_cells.val ≤ U32.max ∧
              1 + max s.extra_frames.val t.extra_frames.val ≤ U32.max ∧
              max (3 + s.max_stack.val) (1 + t.max_stack.val) ≤ U32.max := by
            change 1 + mf.val ≤ U32.max at hf
            change 3 + s.max_stack.val ≤ U32.max at hls
            change 1 + t.max_stack.val ≤ U32.max at hrs
            omega
          refine ⟨core.result.Result.Ok
            { extra_cells := vc, extra_frames := vf, cost, max_stack := ms }, rfl, ?_⟩
          rw [if_pos hall]
          refine ⟨_, rfl, ?_, ?_, hcost_val, ?_⟩
          · dsimp only; omega
          · dsimp only; change vf.val = 1 + mf.val at hvf; omega
          · dsimp only
            change vls.val = 3 + s.max_stack.val at hvls
            change vrs.val = 1 + t.max_stack.val at hvrs
            omega
        · rw [if_neg hrs] at hrrs_spec; subst hrrs_spec
          have hnot : ¬ (mid.val + max s.extra_cells.val t.extra_cells.val ≤ U32.max ∧
              1 + max s.extra_frames.val t.extra_frames.val ≤ U32.max ∧
              max (3 + s.max_stack.val) (1 + t.max_stack.val) ≤ U32.max) := by
            change ¬ (1 + t.max_stack.val ≤ U32.max) at hrs; omega
          exact ⟨core.result.Result.Err analysis.AnalysisError.Overflow, rfl, by rw [if_neg hnot]⟩
      · rw [if_neg hls] at hrls_spec; subst hrls_spec
        have hnot : ¬ (mid.val + max s.extra_cells.val t.extra_cells.val ≤ U32.max ∧
            1 + max s.extra_frames.val t.extra_frames.val ≤ U32.max ∧
            max (3 + s.max_stack.val) (1 + t.max_stack.val) ≤ U32.max) := by
          change ¬ (3 + s.max_stack.val ≤ U32.max) at hls; omega
        exact ⟨core.result.Result.Err analysis.AnalysisError.Overflow, rfl, by rw [if_neg hnot]⟩
    · rw [if_neg hf] at hrf_spec; subst hrf_spec
      have hnot : ¬ (mid.val + max s.extra_cells.val t.extra_cells.val ≤ U32.max ∧
          1 + max s.extra_frames.val t.extra_frames.val ≤ U32.max ∧
          max (3 + s.max_stack.val) (1 + t.max_stack.val) ≤ U32.max) := by
        change ¬ (1 + mf.val ≤ U32.max) at hf; omega
      exact ⟨core.result.Result.Err analysis.AnalysisError.Overflow, rfl, by rw [if_neg hnot]⟩
  · rw [if_neg hc] at hrc_spec; subst hrc_spec
    have hnot : ¬ (mid.val + max s.extra_cells.val t.extra_cells.val ≤ U32.max ∧
        1 + max s.extra_frames.val t.extra_frames.val ≤ U32.max ∧
        max (3 + s.max_stack.val) (1 + t.max_stack.val) ≤ U32.max) := by
      omega
    exact ⟨core.result.Result.Err analysis.AnalysisError.Overflow, rfl, by rw [if_neg hnot]⟩

private theorem case_spec (s t : analysis.NodeBounds) :
    ∃ res, analysis.case s t = ok res ∧
      if 1 + max s.max_stack.val t.max_stack.val ≤ U32.max then
        ∃ b, res = core.result.Result.Ok b ∧
          b.extra_cells.val = max s.extra_cells.val t.extra_cells.val ∧
          b.extra_frames.val = max s.extra_frames.val t.extra_frames.val ∧
          b.cost.val = min (Simplicity.StaticAnalysis.costOverhead + max s.cost.val t.cost.val) U32.max ∧
          b.max_stack.val = 1 + max s.max_stack.val t.max_stack.val
      else
        res = core.result.Result.Err analysis.AnalysisError.Overflow := by
  unfold analysis.case
  obtain ⟨mms, hmms, hmms_val⟩ := max_spec s.max_stack t.max_stack
  rw [hmms, bind_tc_ok]
  obtain ⟨r, hr, hr_spec⟩ := add_spec 1#u32 mms
  rw [hr, bind_tc_ok]
  by_cases hle : (1#u32).val + mms.val ≤ U32.max
  · rw [if_pos hle] at hr_spec
    obtain ⟨ms, rfl, hms⟩ := hr_spec
    obtain ⟨mc, hmc, hmc_val⟩ := max_spec s.extra_cells t.extra_cells
    obtain ⟨mf, hmf, hmf_val⟩ := max_spec s.extra_frames t.extra_frames
    obtain ⟨mcost, hmcost, hmcost_val⟩ := max_spec s.cost t.cost
    obtain ⟨cost, hcost, hcost_val⟩ := cost1_spec mcost
    simp only [hmc, hmf, hmcost, hcost, bind_tc_ok]
    have hcond : 1 + max s.max_stack.val t.max_stack.val ≤ U32.max := by
      change 1 + mms.val ≤ U32.max at hle; omega
    refine ⟨core.result.Result.Ok
      { extra_cells := mc, extra_frames := mf, cost, max_stack := ms }, rfl, ?_⟩
    rw [if_pos hcond]
    refine ⟨_, rfl, hmc_val, hmf_val, by rw [hcost_val, hmcost_val], ?_⟩
    dsimp only; change ms.val = 1 + mms.val at hms; omega
  · rw [if_neg hle] at hr_spec; subst hr_spec
    have hnot : ¬ (1 + max s.max_stack.val t.max_stack.val ≤ U32.max) := by
      change ¬ (1 + mms.val ≤ U32.max) at hle; omega
    exact ⟨core.result.Result.Err analysis.AnalysisError.Overflow, rfl, by rw [if_neg hnot]⟩

private theorem pair_spec (s t : analysis.NodeBounds) :
    ∃ res, analysis.pair s t = ok res ∧
      if max (1 + s.max_stack.val) t.max_stack.val ≤ U32.max then
        ∃ b, res = core.result.Result.Ok b ∧
          b.extra_cells.val = max s.extra_cells.val t.extra_cells.val ∧
          b.extra_frames.val = max s.extra_frames.val t.extra_frames.val ∧
          b.cost.val = min (Simplicity.StaticAnalysis.costOverhead + s.cost.val + t.cost.val) U32.max ∧
          b.max_stack.val = max (1 + s.max_stack.val) t.max_stack.val
      else
        res = core.result.Result.Err analysis.AnalysisError.Overflow := by
  unfold analysis.pair
  obtain ⟨r, hr, hr_spec⟩ := add_spec 1#u32 s.max_stack
  rw [hr, bind_tc_ok]
  have ht_le : t.max_stack.val ≤ U32.max := u32_val_le_max t.max_stack
  by_cases hle : (1#u32).val + s.max_stack.val ≤ U32.max
  · rw [if_pos hle] at hr_spec
    obtain ⟨ls, rfl, hls⟩ := hr_spec
    obtain ⟨mc, hmc, hmc_val⟩ := max_spec s.extra_cells t.extra_cells
    obtain ⟨mf, hmf, hmf_val⟩ := max_spec s.extra_frames t.extra_frames
    obtain ⟨cost, hcost, hcost_val⟩ := cost2_spec s.cost t.cost
    obtain ⟨ms, hms, hms_val⟩ := max_spec ls t.max_stack
    simp only [hmc, hmf, hcost, hms, bind_tc_ok]
    have hcond : max (1 + s.max_stack.val) t.max_stack.val ≤ U32.max := by
      change 1 + s.max_stack.val ≤ U32.max at hle; omega
    refine ⟨core.result.Result.Ok
      { extra_cells := mc, extra_frames := mf, cost, max_stack := ms }, rfl, ?_⟩
    rw [if_pos hcond]
    refine ⟨_, rfl, hmc_val, hmf_val, hcost_val, ?_⟩
    dsimp only; change ls.val = 1 + s.max_stack.val at hls; omega
  · rw [if_neg hle] at hr_spec; subst hr_spec
    have hnot : ¬ (max (1 + s.max_stack.val) t.max_stack.val ≤ U32.max) := by
      change ¬ (1 + s.max_stack.val ≤ U32.max) at hle; omega
    exact ⟨core.result.Result.Err analysis.AnalysisError.Overflow, rfl, by rw [if_neg hnot]⟩

private theorem disconnect_spec
    (s t : analysis.NodeBounds) (src tgt bw : Std.U32) :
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
      else
        res = core.result.Result.Err analysis.AnalysisError.Overflow := by
  unfold analysis.disconnect
  obtain ⟨rio, hrio, hrio_spec⟩ := add_spec src tgt
  rw [hrio, bind_tc_ok]
  by_cases hio : src.val + tgt.val ≤ U32.max
  · rw [if_pos hio] at hrio_spec
    obtain ⟨vio, rfl, hvio⟩ := hrio_spec
    obtain ⟨mc, hmc, hmc_val⟩ := max_spec s.extra_cells t.extra_cells
    simp only [hmc, bind_tc_ok]
    obtain ⟨rc, hrc, hrc_spec⟩ := add_spec vio mc
    rw [hrc, bind_tc_ok]
    by_cases hc : vio.val + mc.val ≤ U32.max
    · rw [if_pos hc] at hrc_spec
      obtain ⟨vc, rfl, hvc⟩ := hrc_spec
      obtain ⟨mf, hmf, hmf_val⟩ := max_spec s.extra_frames t.extra_frames
      simp only [hmf, bind_tc_ok]
      obtain ⟨rf, hrf, hrf_spec⟩ := add_spec 2#u32 mf
      rw [hrf, bind_tc_ok]
      by_cases hf : (2#u32).val + mf.val ≤ U32.max
      · rw [if_pos hf] at hrf_spec
        obtain ⟨vf, rfl, hvf⟩ := hrf_spec
        obtain ⟨rls, hrls, hrls_spec⟩ := add_spec 5#u32 s.max_stack
        simp only [hrls, bind_tc_ok]
        by_cases hls : (5#u32).val + s.max_stack.val ≤ U32.max
        · rw [if_pos hls] at hrls_spec
          obtain ⟨vls, rfl, hvls⟩ := hrls_spec
          obtain ⟨rrs, hrrs, hrrs_spec⟩ := add_spec 2#u32 t.max_stack
          simp only [hrrs, bind_tc_ok]
          by_cases hrs : (2#u32).val + t.max_stack.val ≤ U32.max
          · rw [if_pos hrs] at hrrs_spec
            obtain ⟨vrs, rfl, hvrs⟩ := hrrs_spec
            obtain ⟨c0, hc0, hc0_val⟩ := cost3_spec src src tgt
            obtain ⟨ms, hms, hms_val⟩ := max_spec vls vrs
            simp only [hc0, saturating_add_u32_eq, hms, bind_tc_ok]
            have hall :
                src.val + tgt.val + max s.extra_cells.val t.extra_cells.val ≤ U32.max ∧
                2 + max s.extra_frames.val t.extra_frames.val ≤ U32.max ∧
                max (5 + s.max_stack.val) (2 + t.max_stack.val) ≤ U32.max := by
              change 2 + mf.val ≤ U32.max at hf
              change 5 + s.max_stack.val ≤ U32.max at hls
              change 2 + t.max_stack.val ≤ U32.max at hrs
              omega
            refine ⟨core.result.Result.Ok
              { extra_cells := vc, extra_frames := vf,
                cost := UScalar.saturating_add
                  (UScalar.saturating_add (UScalar.saturating_add c0 bw) s.cost) t.cost,
                max_stack := ms }, rfl, ?_⟩
            rw [if_pos hall]
            refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
            · dsimp only; omega
            · dsimp only; change vf.val = 2 + mf.val at hvf; omega
            · dsimp only
              rw [saturating_add_u32_val, saturating_add_u32_val, saturating_add_u32_val,
                  hc0_val]
              omega
            · dsimp only
              change vls.val = 5 + s.max_stack.val at hvls
              change vrs.val = 2 + t.max_stack.val at hvrs
              omega
          · rw [if_neg hrs] at hrrs_spec; subst hrrs_spec
            have hnot : ¬ (src.val + tgt.val + max s.extra_cells.val t.extra_cells.val ≤ U32.max ∧
                2 + max s.extra_frames.val t.extra_frames.val ≤ U32.max ∧
                max (5 + s.max_stack.val) (2 + t.max_stack.val) ≤ U32.max) := by
              change ¬ (2 + t.max_stack.val ≤ U32.max) at hrs; omega
            exact ⟨core.result.Result.Err analysis.AnalysisError.Overflow, rfl, by rw [if_neg hnot]⟩
        · rw [if_neg hls] at hrls_spec; subst hrls_spec
          have hnot : ¬ (src.val + tgt.val + max s.extra_cells.val t.extra_cells.val ≤ U32.max ∧
              2 + max s.extra_frames.val t.extra_frames.val ≤ U32.max ∧
              max (5 + s.max_stack.val) (2 + t.max_stack.val) ≤ U32.max) := by
            change ¬ (5 + s.max_stack.val ≤ U32.max) at hls; omega
          exact ⟨core.result.Result.Err analysis.AnalysisError.Overflow, rfl, by rw [if_neg hnot]⟩
      · rw [if_neg hf] at hrf_spec; subst hrf_spec
        have hnot : ¬ (src.val + tgt.val + max s.extra_cells.val t.extra_cells.val ≤ U32.max ∧
            2 + max s.extra_frames.val t.extra_frames.val ≤ U32.max ∧
            max (5 + s.max_stack.val) (2 + t.max_stack.val) ≤ U32.max) := by
          change ¬ (2 + mf.val ≤ U32.max) at hf; omega
        exact ⟨core.result.Result.Err analysis.AnalysisError.Overflow, rfl, by rw [if_neg hnot]⟩
    · rw [if_neg hc] at hrc_spec; subst hrc_spec
      have hnot : ¬ (src.val + tgt.val + max s.extra_cells.val t.extra_cells.val ≤ U32.max ∧
          2 + max s.extra_frames.val t.extra_frames.val ≤ U32.max ∧
          max (5 + s.max_stack.val) (2 + t.max_stack.val) ≤ U32.max) := by
        omega
      exact ⟨core.result.Result.Err analysis.AnalysisError.Overflow, rfl, by rw [if_neg hnot]⟩
  · rw [if_neg hio] at hrio_spec; subst hrio_spec
    have hnot : ¬ (src.val + tgt.val + max s.extra_cells.val t.extra_cells.val ≤ U32.max ∧
        2 + max s.extra_frames.val t.extra_frames.val ≤ U32.max ∧
        max (5 + s.max_stack.val) (2 + t.max_stack.val) ≤ U32.max) := by
      omega
    exact ⟨core.result.Result.Err analysis.AnalysisError.Overflow, rfl, by rw [if_neg hnot]⟩

/-! ### 1. `is_consensus_cost_valid` -/

/-- `is_consensus_cost_valid` never panics on any input. -/
theorem is_consensus_cost_valid_total (cost : Std.U32) :
    ∃ b, analysis.is_consensus_cost_valid cost = ok b :=
  ⟨_, rfl⟩

/-- Exact refinement of `is_consensus_cost_valid`: returns `true` iff
`cost.val ≤ 4000050000` (`CONSENSUS_MAX_COST`). -/
theorem is_consensus_cost_valid_refines (cost : Std.U32) :
    ∃ b, analysis.is_consensus_cost_valid cost = ok b ∧
      (b = true ↔ cost.val ≤ 4000050000) := by
  refine ⟨decide (cost ≤ analysis.CONSENSUS_MAX_COST), rfl, ?_⟩
  simp only [decide_eq_true_eq]
  change cost.val ≤ analysis.CONSENSUS_MAX_COST.val ↔ cost.val ≤ 4000050000
  rw [consensus_max_cost_val]

/-! ### 2. `total_frames` -/

/-- `total_frames` never panics on any input. -/
theorem total_frames_total (b : analysis.NodeBounds) :
    ∃ res, analysis.total_frames b = ok res := by
  unfold analysis.total_frames
  obtain ⟨res, hres, _⟩ := add_spec analysis.IO_EXTRA_FRAMES b.extra_frames
  exact ⟨res, hres⟩

/-- Exact refinement of `total_frames`: given `BoundsRefines jc t b`, returns
`Ok tf` with `tf.val = totalFrames t` when `totalFrames t ≤ U32.max`, and
`Err Overflow` iff `totalFrames t > U32.max`. -/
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
      Simplicity.StaticAnalysis.totalFrames t := by
    rw [io_extra_frames_val, hb.extra_frames]; rfl
  rw [hsum] at hspec
  by_cases hle : Simplicity.StaticAnalysis.totalFrames t ≤ U32.max
  · rw [if_pos hle] at hspec
    obtain ⟨tf, rfl, htf⟩ := hspec
    exact ⟨core.result.Result.Ok tf, hres, htf, hle⟩
  · rw [if_neg hle] at hspec
    subst hspec
    exact ⟨core.result.Result.Err analysis.AnalysisError.Overflow, hres, rfl, by omega⟩

/-! ### 3. `total_cells` -/

/-- `total_cells` never panics on any inputs. -/
theorem total_cells_total
    (tys : Slice types.TyEntry) (ty_len : Std.Usize)
    (nd : node.Node) (b : analysis.NodeBounds) :
    ∃ res, analysis.total_cells tys ty_len nd b = ok res := by
  unfold analysis.total_cells
  obtain ⟨r, hr⟩ := ty_width_total tys ty_len nd.src_ty
  rw [hr, bind_tc_ok]
  cases r with
  | Err _ => exact ⟨_, rfl⟩
  | Ok w =>
    obtain ⟨r1, hr1⟩ := ty_width_total tys ty_len nd.tgt_ty
    simp only [hr1, bind_tc_ok]
    cases r1 with
    | Err _ => exact ⟨_, rfl⟩
    | Ok w1 =>
      obtain ⟨r2, hr2, _⟩ := add_spec w w1
      simp only [hr2, bind_tc_ok]
      cases r2 with
      | Err _ => exact ⟨_, rfl⟩
      | Ok io =>
        obtain ⟨r3, hr3, _⟩ := add_spec io b.extra_cells
        exact ⟨r3, hr3⟩

/-- Exact refinement of `total_cells` for any live node `i : Fin nodeLen` of a
well-formed node arena whose bounds `b` refine `denote i`:
returns `Ok tc` with `tc.val = totalCells (denote i)` when
`totalCells (denote i) ≤ U32.max`, and `Err Overflow` iff
`totalCells (denote i) > U32.max`. -/
theorem total_cells_refines
    {J : Simplicity.Ty → Simplicity.Ty → Type}
    {jr : Simplicity.Merkle.JetRoot J}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {jc : Simplicity.StaticAnalysis.JetCost J}
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots}
    {nodeLen : Nat} {srcIdx tgtIdx : Fin nodeLen → Fin ty_len.val}
    {denote : (i : Fin nodeLen) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote
      nodes roots nodeLen srcIdx tgtIdx denote)
    (i : Fin nodeLen) {b : analysis.NodeBounds}
    (hb : BoundsRefines jc (denote i) b) :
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
  have hent := hwf.entry_wf i
  dsimp only at hent
  have hsrc_lt := hwf.src_ty_lt i
  have htgt_lt := hwf.tgt_ty_lt i
  obtain ⟨w, hw, hw_val⟩ := ty_width_wf hwf.wf_ty hsrc_lt
  obtain ⟨w1, hw1, hw1_val⟩ := ty_width_wf hwf.wf_ty htgt_lt
  have hw_bs : w.val = (tyDenote (srcIdx i)).bitSize := by
    simpa only [show (⟨_, hsrc_lt⟩ : Fin ty_len.val) = srcIdx i from Fin.ext hent.1] using hw_val
  have hw1_bs : w1.val = (tyDenote (tgtIdx i)).bitSize := by
    simpa only [show (⟨_, htgt_lt⟩ : Fin ty_len.val) = tgtIdx i from Fin.ext hent.2.1] using hw1_val
  simp only [hw, hw1, bind_tc_ok]
  obtain ⟨r2, hr2, hr2_spec⟩ := add_spec w w1
  rw [hr2, bind_tc_ok]
  by_cases hio : w.val + w1.val ≤ U32.max
  · rw [if_pos hio] at hr2_spec
    obtain ⟨io, rfl, hio_val⟩ := hr2_spec
    obtain ⟨r3, hr3, hr3_spec⟩ := add_spec io b.extra_cells
    have htot : io.val + b.extra_cells.val =
        Simplicity.StaticAnalysis.totalCells (denote i) := by
      simp only [Simplicity.StaticAnalysis.totalCells]
      rw [hio_val, hw_bs, hw1_bs, hb.extra_cells]
    rw [htot] at hr3_spec
    by_cases hle : Simplicity.StaticAnalysis.totalCells (denote i) ≤ U32.max
    · rw [if_pos hle] at hr3_spec
      obtain ⟨tc, rfl, htc⟩ := hr3_spec
      exact ⟨core.result.Result.Ok tc, hr3, htc, hle⟩
    · rw [if_neg hle] at hr3_spec
      subst hr3_spec
      exact ⟨core.result.Result.Err analysis.AnalysisError.Overflow, hr3, rfl, by omega⟩
  · rw [if_neg hio] at hr2_spec
    subst hr2_spec
    have hgt : Simplicity.StaticAnalysis.totalCells (denote i) > U32.max := by
      simp only [Simplicity.StaticAnalysis.totalCells]
      rw [← hw_bs, ← hw1_bs]
      omega
    exact ⟨core.result.Result.Err analysis.AnalysisError.Overflow, rfl, rfl, hgt⟩

/-! ### 4. `node_bounds_step` -/

/-- `node_bounds_step` never panics on any inputs. -/
theorem node_bounds_step_total
    (tys : Slice types.TyEntry) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (bounds : Slice analysis.NodeBounds)
    (i : Std.Usize) (jet_costs : Slice Std.U32) :
    ∃ res, analysis.node_bounds_step tys ty_len nodes bounds i jet_costs = ok res := by
  unfold analysis.node_bounds_step
  simp only [slice_len_ok, bind_tc_ok]
  by_cases hi : i ≥ Slice.len nodes
  · exact ⟨core.result.Result.Err analysis.AnalysisError.OutOfBounds, by simp [hi]⟩
  · simp only [hi, ↓reduceIte]
    have hi_lt : i.val < nodes.val.length := by
      have : ¬ ((Slice.len nodes).val ≤ i.val) := hi
      rw [Slice.len_val, Slice.length] at this; omega
    have hgetn : Slice.index_usize nodes i = ok (nodes.val[i.val]'hi_lt) := by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hi_lt]
    rw [hgetn, bind_tc_ok]
    set nd := nodes.val[i.val]'hi_lt
    by_cases h0 : nd.op = node.OP_IDEN
    · simp only [h0, ↓reduceIte]
      obtain ⟨r, hr⟩ := ty_width_total tys ty_len nd.src_ty
      rw [hr, bind_tc_ok]
      cases r with
      | Err _ => exact ⟨_, rfl⟩
      | Ok w =>
        obtain ⟨c, hc, _⟩ := cost1_spec w
        simp only [hc, leaf_eq, bind_tc_ok]
        exact ⟨_, rfl⟩
    · simp only [h0, ↓reduceIte]
      by_cases h1 : nd.op = node.OP_UNIT
      · simp only [h1, ↓reduceIte, leaf_eq, bind_tc_ok]; exact ⟨_, rfl⟩
      · simp only [h1, ↓reduceIte]
        by_cases h2 : nd.op = node.OP_INJL
        · simp only [h2, ↓reduceIte]
          obtain ⟨r, hr⟩ := child_total nodes bounds i nd.left
          rw [hr, bind_tc_ok]
          cases r with
          | Err _ => exact ⟨_, rfl⟩
          | Ok p => obtain ⟨u, hu, _⟩ := unary_spec p.2 0#u32; exact ⟨u, hu⟩
        · simp only [h2, ↓reduceIte]
          by_cases h3 : nd.op = node.OP_INJR
          · simp only [h3, ↓reduceIte]
            obtain ⟨r, hr⟩ := child_total nodes bounds i nd.left
            rw [hr, bind_tc_ok]
            cases r with
            | Err _ => exact ⟨_, rfl⟩
            | Ok p => obtain ⟨u, hu, _⟩ := unary_spec p.2 0#u32; exact ⟨u, hu⟩
          · simp only [h3, ↓reduceIte]
            by_cases h4 : nd.op = node.OP_TAKE
            · simp only [h4, ↓reduceIte]
              obtain ⟨r, hr⟩ := child_total nodes bounds i nd.left
              rw [hr, bind_tc_ok]
              cases r with
              | Err _ => exact ⟨_, rfl⟩
              | Ok p => obtain ⟨u, hu, _⟩ := unary_spec p.2 0#u32; exact ⟨u, hu⟩
            · simp only [h4, ↓reduceIte]
              by_cases h5 : nd.op = node.OP_DROP
              · simp only [h5, ↓reduceIte]
                obtain ⟨r, hr⟩ := child_total nodes bounds i nd.left
                rw [hr, bind_tc_ok]
                cases r with
                | Err _ => exact ⟨_, rfl⟩
                | Ok p => obtain ⟨u, hu, _⟩ := unary_spec p.2 1#u32; exact ⟨u, hu⟩
              · simp only [h5, ↓reduceIte]
                by_cases h6 : nd.op = node.OP_ASSERTL
                · simp only [h6, ↓reduceIte]
                  obtain ⟨r, hr⟩ := child_total nodes bounds i nd.left
                  rw [hr, bind_tc_ok]
                  cases r with
                  | Err _ => exact ⟨_, rfl⟩
                  | Ok p => obtain ⟨u, hu, _⟩ := unary_spec p.2 1#u32; exact ⟨u, hu⟩
                · simp only [h6, ↓reduceIte]
                  by_cases h7 : nd.op = node.OP_ASSERTR
                  · simp only [h7, ↓reduceIte]
                    obtain ⟨r, hr⟩ := child_total nodes bounds i nd.right
                    rw [hr, bind_tc_ok]
                    cases r with
                    | Err _ => exact ⟨_, rfl⟩
                    | Ok p => obtain ⟨u, hu, _⟩ := unary_spec p.2 1#u32; exact ⟨u, hu⟩
                  · simp only [h7, ↓reduceIte]
                    by_cases h8 : nd.op = node.OP_COMP
                    · simp only [h8, ↓reduceIte]
                      obtain ⟨r, hr⟩ := child_total nodes bounds i nd.left
                      rw [hr, bind_tc_ok]
                      cases r with
                      | Err _ => exact ⟨_, rfl⟩
                      | Ok c =>
                        rcases c with ⟨ls, s⟩
                        obtain ⟨r1, hr1⟩ := child_total nodes bounds i nd.right
                        simp only [hr1, bind_tc_ok]
                        cases r1 with
                        | Err _ => exact ⟨_, rfl⟩
                        | Ok c1 =>
                          rcases c1 with ⟨_, t⟩
                          change ∃ res, (do
                            let r2 ← analysis.ty_width tys ty_len ls.tgt_ty
                            match r2 with
                            | core.result.Result.Ok mid => analysis.comp s t mid
                            | core.result.Result.Err e => ok (core.result.Result.Err e)) = ok res
                          obtain ⟨r2, hr2⟩ := ty_width_total tys ty_len ls.tgt_ty
                          simp only [hr2, bind_tc_ok]
                          cases r2 with
                          | Err _ => exact ⟨_, rfl⟩
                          | Ok mid => obtain ⟨u, hu, _⟩ := comp_spec s t mid; exact ⟨u, hu⟩
                    · simp only [h8, ↓reduceIte]
                      by_cases h9 : nd.op = node.OP_CASE
                      · simp only [h9, ↓reduceIte]
                        obtain ⟨r, hr⟩ := child_total nodes bounds i nd.left
                        rw [hr, bind_tc_ok]
                        cases r with
                        | Err _ => exact ⟨_, rfl⟩
                        | Ok c =>
                          obtain ⟨r1, hr1⟩ := child_total nodes bounds i nd.right
                          simp only [hr1, bind_tc_ok]
                          cases r1 with
                          | Err _ => exact ⟨_, rfl⟩
                          | Ok c1 => obtain ⟨u, hu, _⟩ := case_spec c.2 c1.2; exact ⟨u, hu⟩
                      · simp only [h9, ↓reduceIte]
                        by_cases h10 : nd.op = node.OP_PAIR
                        · simp only [h10, ↓reduceIte]
                          obtain ⟨r, hr⟩ := child_total nodes bounds i nd.left
                          rw [hr, bind_tc_ok]
                          cases r with
                          | Err _ => exact ⟨_, rfl⟩
                          | Ok c =>
                            obtain ⟨r1, hr1⟩ := child_total nodes bounds i nd.right
                            simp only [hr1, bind_tc_ok]
                            cases r1 with
                            | Err _ => exact ⟨_, rfl⟩
                            | Ok c1 => obtain ⟨u, hu, _⟩ := pair_spec c.2 c1.2; exact ⟨u, hu⟩
                        · simp only [h10, ↓reduceIte]
                          by_cases h11 : nd.op = node.OP_DISCONNECT
                          · simp only [h11, ↓reduceIte]
                            obtain ⟨r, hr⟩ := child_total nodes bounds i nd.left
                            rw [hr, bind_tc_ok]
                            cases r with
                            | Err _ => exact ⟨_, rfl⟩
                            | Ok c =>
                              rcases c with ⟨ls, s⟩
                              obtain ⟨r1, hr1⟩ := child_total nodes bounds i nd.right
                              simp only [hr1, bind_tc_ok]
                              cases r1 with
                              | Err _ => exact ⟨_, rfl⟩
                              | Ok c1 =>
                                rcases c1 with ⟨_, t⟩
                                change ∃ res, (do
                                  let r2 ← analysis.ty_width tys ty_len ls.src_ty
                                  match r2 with
                                  | core.result.Result.Ok w =>
                                    let r3 ← analysis.ty_entry tys ty_len ls.tgt_ty
                                    match r3 with
                                    | core.result.Result.Ok e =>
                                      if e.tag != types.TY_PROD then
                                        ok (core.result.Result.Err analysis.AnalysisError.InvalidType)
                                      else
                                        let r4 ← analysis.ty_width tys ty_len e.left
                                        match r4 with
                                        | core.result.Result.Ok bw =>
                                          analysis.disconnect s t w e.bit_width bw
                                        | core.result.Result.Err e1 =>
                                          ok (core.result.Result.Err e1)
                                    | core.result.Result.Err e => ok (core.result.Result.Err e)
                                  | core.result.Result.Err e => ok (core.result.Result.Err e)) = ok res
                                obtain ⟨r2, hr2⟩ := ty_width_total tys ty_len ls.src_ty
                                simp only [hr2, bind_tc_ok]
                                cases r2 with
                                | Err _ => exact ⟨_, rfl⟩
                                | Ok w =>
                                  obtain ⟨r3, hr3⟩ := ty_entry_total tys ty_len ls.tgt_ty
                                  simp only [hr3, bind_tc_ok]
                                  cases r3 with
                                  | Err _ => exact ⟨_, rfl⟩
                                  | Ok e =>
                                    by_cases htag : e.tag != types.TY_PROD
                                    · simp only [htag]; exact ⟨_, rfl⟩
                                    · simp only [htag]
                                      obtain ⟨r4, hr4⟩ := ty_width_total tys ty_len e.left
                                      simp only [hr4, bind_tc_ok]
                                      cases r4 with
                                      | Err _ => exact ⟨_, rfl⟩
                                      | Ok bw =>
                                        obtain ⟨u, hu, _⟩ := disconnect_spec s t w e.bit_width bw
                                        exact ⟨u, hu⟩
                          · simp only [h11, ↓reduceIte]
                            by_cases h12 : nd.op = node.OP_WITNESS
                            · simp only [h12, ↓reduceIte]
                              obtain ⟨r, hr⟩ := ty_width_total tys ty_len nd.tgt_ty
                              rw [hr, bind_tc_ok]
                              cases r with
                              | Err _ => exact ⟨_, rfl⟩
                              | Ok w =>
                                obtain ⟨c, hc, _⟩ := cost1_spec w
                                simp only [hc, leaf_eq, bind_tc_ok]
                                exact ⟨_, rfl⟩
                            · simp only [h12, ↓reduceIte]
                              by_cases h13 : nd.op = node.OP_FAIL
                              · simp only [h13, ↓reduceIte, leaf_eq, bind_tc_ok]; exact ⟨_, rfl⟩
                              · simp only [h13, ↓reduceIte]
                                by_cases h14 : nd.op = node.OP_WORD
                                · simp only [h14, ↓reduceIte]
                                  obtain ⟨r, hr⟩ := ty_width_total tys ty_len nd.tgt_ty
                                  rw [hr, bind_tc_ok]
                                  cases r with
                                  | Err _ => exact ⟨_, rfl⟩
                                  | Ok w =>
                                    obtain ⟨c, hc, _⟩ := cost1_spec w
                                    simp only [hc, leaf_eq, bind_tc_ok]
                                    exact ⟨_, rfl⟩
                                · simp only [h14, ↓reduceIte]
                                  by_cases h15 : nd.op = node.OP_JET
                                  · simp only [h15, ↓reduceIte, lift, bind_tc_ok]
                                    by_cases hj : UScalar.cast .Usize nd.aux0 ≥ Slice.len jet_costs
                                    · simp only [hj, ↓reduceIte]; exact ⟨_, rfl⟩
                                    · simp only [hj, ↓reduceIte]
                                      have hcast : (UScalar.cast .Usize nd.aux0).val = nd.aux0.val :=
                                        U32.cast_Usize_val_eq _
                                      have hj_lt : nd.aux0.val < jet_costs.val.length := by
                                        have : ¬ ((Slice.len jet_costs).val ≤
                                            (UScalar.cast .Usize nd.aux0).val) := hj
                                        rw [Slice.len_val, Slice.length, hcast] at this; omega
                                      have hgetj : Slice.index_usize jet_costs
                                          (UScalar.cast .Usize nd.aux0) =
                                          ok (jet_costs.val[nd.aux0.val]'hj_lt) := by
                                        simp only [Slice.index_usize, Slice.getElem?_Usize_eq,
                                          hcast, List.getElem?_eq_getElem hj_lt]
                                      rw [hgetj, bind_tc_ok]
                                      obtain ⟨c, hc, _⟩ :=
                                        cost1_spec (jet_costs.val[nd.aux0.val]'hj_lt)
                                      simp only [hc, leaf_eq, bind_tc_ok]
                                      exact ⟨_, rfl⟩
                                  · simp only [h15, ↓reduceIte]; exact ⟨_, rfl⟩

/-- Internal worker for `node_bounds_step_refines` with `tm` abstracted as a
free variable so `cases hop` splits cleanly across all 16 combinators. -/
private theorem node_bounds_step_refines_aux
    {J : Simplicity.Ty → Simplicity.Ty → Type}
    {jr : Simplicity.Merkle.JetRoot J}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {jc : Simplicity.StaticAnalysis.JetCost J}
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots}
    {nodeLen : Nat} {srcIdx tgtIdx : Fin nodeLen → Fin ty_len.val}
    {denote : (i : Fin nodeLen) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote
      nodes roots nodeLen srcIdx tgtIdx denote)
    {jet_costs : Slice Std.U32}
    (hjc : JetCostsWf jetId jc jet_costs)
    {bounds : Slice analysis.NodeBounds}
    {i : Std.Usize} (hi : i.val < nodeLen) (hbounds : i.val ≤ bounds.length)
    (hpref : ∀ (k : Nat) (hk : k < i.val),
      BoundsRefines jc (denote ⟨k, Nat.lt_trans hk hi⟩)
        (bounds.val[k]'(Nat.lt_of_lt_of_le hk hbounds)))
    {nd : node.Node}
    (hnd : nodes.val[i.val]'(Nat.lt_of_lt_of_le hi hwf.len_le_nodes) = nd)
    {sIdx tIdx : Fin ty_len.val}
    (hnd_src : nd.src_ty.val = sIdx.val)
    (hnd_tgt : nd.tgt_ty.val = tIdx.val)
    {tm : Simplicity.Term J (tyDenote sIdx) (tyDenote tIdx)}
    (hop : NodeOpWf jetId tyDenote i.val
      (fun k hk => srcIdx ⟨k, Nat.lt_trans hk hi⟩)
      (fun k hk => tgtIdx ⟨k, Nat.lt_trans hk hi⟩)
      (fun k hk => denote ⟨k, Nat.lt_trans hk hi⟩)
      nd sIdx tIdx tm) :
    ∃ res,
      analysis.node_bounds_step tys ty_len nodes bounds i jet_costs = ok res ∧
      match res with
      | core.result.Result.Ok b =>
          BoundsRefines jc tm b ∧ BoundsFitU32 tm
      | core.result.Result.Err e =>
          e = analysis.AnalysisError.Overflow ∧ ¬ BoundsFitU32 tm := by
  have hi_nodes : i.val < nodes.val.length := Nat.lt_of_lt_of_le hi hwf.len_le_nodes
  have hnotge : ¬ (i ≥ Slice.len nodes) := by
    show ¬ ((Slice.len nodes).val ≤ i.val)
    rw [Slice.len_val]; exact Nat.not_le_of_gt hi_nodes
  have hgetn : Slice.index_usize nodes i = ok nd := by
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hi_nodes, hnd]
  have hsrc_lt : nd.src_ty.val < ty_len.val := hnd_src ▸ sIdx.isLt
  have htgt_lt : nd.tgt_ty.val < ty_len.val := hnd_tgt ▸ tIdx.isLt
  have hsrc_fin : (⟨nd.src_ty.val, hsrc_lt⟩ : Fin ty_len.val) = sIdx := Fin.ext hnd_src
  have htgt_fin : (⟨nd.tgt_ty.val, htgt_lt⟩ : Fin ty_len.val) = tIdx := Fin.ext hnd_tgt
  unfold analysis.node_bounds_step
  simp only [slice_len_ok, bind_tc_ok, hnotge, ↓reduceIte, hgetn]
  cases hop with
  | iden hst hop_eq _ _ _ =>
      have hopv : nd.op.val = 0 := by rw [hop_eq, op_iden_val]
      simp only [u32_eq_iff, hopv, op_iden_val, ↓reduceIte]
      obtain ⟨w, hw, hw_val⟩ := ty_width_wf hwf.wf_ty hsrc_lt
      rw [hsrc_fin] at hw_val
      obtain ⟨c, hc, hc_val⟩ := cost1_spec w
      simp only [hw, hc, leaf_eq, bind_tc_ok]
      refine ⟨_, rfl, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [Simplicity.StaticAnalysis.extraCells]
      · simp [Simplicity.StaticAnalysis.extraFrames]
      · simp only [costBound_castTerm, Simplicity.StaticAnalysis.costBound, hc_val, hw_val]
      · simp [maxStack]
      · simp [BoundsFitU32, Simplicity.StaticAnalysis.extraCells,
              Simplicity.StaticAnalysis.extraFrames, maxStack, u32_max_eq]
  | unit ht hop_eq _ _ _ =>
      have hopv : nd.op.val = 1 := by rw [hop_eq, op_unit_val]
      simp only [u32_eq_iff, hopv, op_iden_val, op_unit_val, Nat.reduceEqDiff, ↓reduceIte,
        leaf_eq, bind_tc_ok]
      refine ⟨_, rfl, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [Simplicity.StaticAnalysis.extraCells]
      · simp [Simplicity.StaticAnalysis.extraFrames]
      · simp only [costBound_castTerm, Simplicity.StaticAnalysis.costBound,
          cost_overhead_val, Simplicity.StaticAnalysis.costOverhead, u32_max_eq]
        decide
      · simp [maxStack]
      · simp [BoundsFitU32, Simplicity.StaticAnalysis.extraCells,
              Simplicity.StaticAnalysis.extraFrames, maxStack, u32_max_eq]
  | injl hlt C hsrc htgt hop_eq _ _ =>
      have hopv : nd.op.val = 2 := by rw [hop_eq, op_injl_val]
      simp only [u32_eq_iff, hopv, op_iden_val, op_unit_val, op_injl_val,
        Nat.reduceEqDiff, ↓reduceIte]
      have hcn : nd.left.val < nodes.length := Nat.lt_trans hlt hi_nodes
      have hcb : nd.left.val < bounds.length := Nat.lt_of_lt_of_le hlt hbounds
      simp only [child_ok hlt hcn hcb, bind_tc_ok]
      have hch := hpref nd.left.val hlt
      obtain ⟨r, hr, hr_spec⟩ := unary_spec (bounds.val[nd.left.val]'hcb) 0#u32
      have hle : (0#u32).val + (bounds.val[nd.left.val]'hcb).max_stack.val ≤ U32.max := by
        have := u32_val_le_max (bounds.val[nd.left.val]'hcb).max_stack
        change 0 + _ ≤ U32.max; omega
      rw [if_pos hle] at hr_spec
      obtain ⟨b, rfl, hbec, hbef, hbcost, hbms⟩ := hr_spec
      refine ⟨_, hr, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simp only [extraCells_castTerm, Simplicity.StaticAnalysis.extraCells, hbec, hch.extra_cells]
      · simp only [extraFrames_castTerm, Simplicity.StaticAnalysis.extraFrames,
          hbef, hch.extra_frames]
      · simp only [costBound_castTerm, Simplicity.StaticAnalysis.costBound, hbcost, hch.cost]
        omega
      · simp only [maxStack_castTerm, maxStack]
        change b.max_stack.val = 0 + (bounds.val[nd.left.val]'hcb).max_stack.val at hbms
        rw [hbms, Nat.zero_add, hch.max_stack]
      · rw [boundsFitU32_castTerm]
        exact hch.fit_u32
  | injr hlt B hsrc htgt hop_eq _ _ =>
      have hopv : nd.op.val = 3 := by rw [hop_eq, op_injr_val]
      simp only [u32_eq_iff, hopv, op_iden_val, op_unit_val, op_injl_val, op_injr_val,
        Nat.reduceEqDiff, ↓reduceIte]
      have hcn : nd.left.val < nodes.length := Nat.lt_trans hlt hi_nodes
      have hcb : nd.left.val < bounds.length := Nat.lt_of_lt_of_le hlt hbounds
      simp only [child_ok hlt hcn hcb, bind_tc_ok]
      have hch := hpref nd.left.val hlt
      obtain ⟨r, hr, hr_spec⟩ := unary_spec (bounds.val[nd.left.val]'hcb) 0#u32
      have hle : (0#u32).val + (bounds.val[nd.left.val]'hcb).max_stack.val ≤ U32.max := by
        have := u32_val_le_max (bounds.val[nd.left.val]'hcb).max_stack
        change 0 + _ ≤ U32.max; omega
      rw [if_pos hle] at hr_spec
      obtain ⟨b, rfl, hbec, hbef, hbcost, hbms⟩ := hr_spec
      refine ⟨_, hr, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simp only [extraCells_castTerm, Simplicity.StaticAnalysis.extraCells, hbec, hch.extra_cells]
      · simp only [extraFrames_castTerm, Simplicity.StaticAnalysis.extraFrames,
          hbef, hch.extra_frames]
      · simp only [costBound_castTerm, Simplicity.StaticAnalysis.costBound, hbcost, hch.cost]
        omega
      · simp only [maxStack_castTerm, maxStack]
        change b.max_stack.val = 0 + (bounds.val[nd.left.val]'hcb).max_stack.val at hbms
        rw [hbms, Nat.zero_add, hch.max_stack]
      · rw [boundsFitU32_castTerm]
        exact hch.fit_u32
  | take hlt B hsrc htgt hop_eq _ _ =>
      have hopv : nd.op.val = 4 := by rw [hop_eq, op_take_val]
      simp only [u32_eq_iff, hopv, op_iden_val, op_unit_val, op_injl_val, op_injr_val,
        op_take_val, Nat.reduceEqDiff, ↓reduceIte]
      have hcn : nd.left.val < nodes.length := Nat.lt_trans hlt hi_nodes
      have hcb : nd.left.val < bounds.length := Nat.lt_of_lt_of_le hlt hbounds
      simp only [child_ok hlt hcn hcb, bind_tc_ok]
      have hch := hpref nd.left.val hlt
      obtain ⟨r, hr, hr_spec⟩ := unary_spec (bounds.val[nd.left.val]'hcb) 0#u32
      have hle : (0#u32).val + (bounds.val[nd.left.val]'hcb).max_stack.val ≤ U32.max := by
        have := u32_val_le_max (bounds.val[nd.left.val]'hcb).max_stack
        change 0 + _ ≤ U32.max; omega
      rw [if_pos hle] at hr_spec
      obtain ⟨b, rfl, hbec, hbef, hbcost, hbms⟩ := hr_spec
      refine ⟨_, hr, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simp only [extraCells_castTerm, Simplicity.StaticAnalysis.extraCells, hbec, hch.extra_cells]
      · simp only [extraFrames_castTerm, Simplicity.StaticAnalysis.extraFrames,
          hbef, hch.extra_frames]
      · simp only [costBound_castTerm, Simplicity.StaticAnalysis.costBound, hbcost, hch.cost]
        omega
      · simp only [maxStack_castTerm, maxStack]
        change b.max_stack.val = 0 + (bounds.val[nd.left.val]'hcb).max_stack.val at hbms
        rw [hbms, Nat.zero_add, hch.max_stack]
      · rw [boundsFitU32_castTerm]
        exact hch.fit_u32
  | drop hlt A hsrc htgt hop_eq _ _ =>
      have hopv : nd.op.val = 5 := by rw [hop_eq, op_drop_val]
      simp only [u32_eq_iff, hopv, op_iden_val, op_unit_val, op_injl_val, op_injr_val,
        op_take_val, op_drop_val, Nat.reduceEqDiff, ↓reduceIte]
      have hcn : nd.left.val < nodes.length := Nat.lt_trans hlt hi_nodes
      have hcb : nd.left.val < bounds.length := Nat.lt_of_lt_of_le hlt hbounds
      simp only [child_ok hlt hcn hcb, bind_tc_ok]
      have hch := hpref nd.left.val hlt
      obtain ⟨r, hr, hr_spec⟩ := unary_spec (bounds.val[nd.left.val]'hcb) 1#u32
      by_cases hle : (1#u32).val + (bounds.val[nd.left.val]'hcb).max_stack.val ≤ U32.max
      · rw [if_pos hle] at hr_spec
        obtain ⟨b, rfl, hbec, hbef, hbcost, hbms⟩ := hr_spec
        have hfit_ch := hch.fit_u32
        refine ⟨_, hr, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
        · simp only [extraCells_castTerm, Simplicity.StaticAnalysis.extraCells,
            hbec, hch.extra_cells]
        · simp only [extraFrames_castTerm, Simplicity.StaticAnalysis.extraFrames,
            hbef, hch.extra_frames]
        · simp only [costBound_castTerm, Simplicity.StaticAnalysis.costBound, hbcost, hch.cost]
          omega
        · simp only [maxStack_castTerm, maxStack]
          change b.max_stack.val = 1 + (bounds.val[nd.left.val]'hcb).max_stack.val at hbms
          rw [hbms, hch.max_stack]
        · rw [boundsFitU32_castTerm]
          simp only [BoundsFitU32, Simplicity.StaticAnalysis.extraCells,
            Simplicity.StaticAnalysis.extraFrames, maxStack]
          change 1 + (bounds.val[nd.left.val]'hcb).max_stack.val ≤ U32.max at hle
          exact ⟨hfit_ch.1, hfit_ch.2.1, by rw [← hch.max_stack]; exact hle⟩
      · rw [if_neg hle] at hr_spec; subst hr_spec
        refine ⟨_, hr, rfl, ?_⟩
        rw [boundsFitU32_castTerm]
        simp only [BoundsFitU32, maxStack]
        change ¬ (1 + (bounds.val[nd.left.val]'hcb).max_stack.val ≤ U32.max) at hle
        rw [hch.max_stack] at hle
        intro hfit; exact hle hfit.2.2
  | assertl hs A B C cmrR hsrc hsSrc hsTgt hop_eq _ _ =>
      have hopv : nd.op.val = 8 := by rw [hop_eq, op_assertl_val]
      simp only [u32_eq_iff, hopv, op_iden_val, op_unit_val, op_injl_val, op_injr_val,
        op_take_val, op_drop_val, op_assertl_val, Nat.reduceEqDiff, ↓reduceIte]
      have hcn : nd.left.val < nodes.length := Nat.lt_trans hs hi_nodes
      have hcb : nd.left.val < bounds.length := Nat.lt_of_lt_of_le hs hbounds
      simp only [child_ok hs hcn hcb, bind_tc_ok]
      have hch := hpref nd.left.val hs
      obtain ⟨r, hr, hr_spec⟩ := unary_spec (bounds.val[nd.left.val]'hcb) 1#u32
      by_cases hle : (1#u32).val + (bounds.val[nd.left.val]'hcb).max_stack.val ≤ U32.max
      · rw [if_pos hle] at hr_spec
        obtain ⟨b, rfl, hbec, hbef, hbcost, hbms⟩ := hr_spec
        have hfit_ch := hch.fit_u32
        refine ⟨_, hr, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
        · simp only [extraCells_castTerm, Simplicity.StaticAnalysis.extraCells,
            hbec, hch.extra_cells]
        · simp only [extraFrames_castTerm, Simplicity.StaticAnalysis.extraFrames,
            hbef, hch.extra_frames]
        · simp only [costBound_castTerm, Simplicity.StaticAnalysis.costBound, hbcost, hch.cost]
          omega
        · simp only [maxStack_castTerm, maxStack]
          change b.max_stack.val = 1 + (bounds.val[nd.left.val]'hcb).max_stack.val at hbms
          rw [hbms, hch.max_stack]
        · rw [boundsFitU32_castTerm]
          simp only [BoundsFitU32, Simplicity.StaticAnalysis.extraCells,
            Simplicity.StaticAnalysis.extraFrames, maxStack,
            extraCells_castTerm, extraFrames_castTerm, maxStack_castTerm]
          change 1 + (bounds.val[nd.left.val]'hcb).max_stack.val ≤ U32.max at hle
          exact ⟨hfit_ch.1, hfit_ch.2.1, by rw [← hch.max_stack]; exact hle⟩
      · rw [if_neg hle] at hr_spec; subst hr_spec
        refine ⟨_, hr, rfl, ?_⟩
        rw [boundsFitU32_castTerm]
        simp only [BoundsFitU32, maxStack, maxStack_castTerm]
        change ¬ (1 + (bounds.val[nd.left.val]'hcb).max_stack.val ≤ U32.max) at hle
        rw [hch.max_stack] at hle
        intro hfit; exact hle hfit.2.2
  | assertr ht A B C cmrL hsrc htSrc htTgt hop_eq _ _ =>
      have hopv : nd.op.val = 9 := by rw [hop_eq, op_assertr_val]
      simp only [u32_eq_iff, hopv, op_iden_val, op_unit_val, op_injl_val, op_injr_val,
        op_take_val, op_drop_val, op_assertl_val, op_assertr_val, Nat.reduceEqDiff, ↓reduceIte]
      have hcn : nd.right.val < nodes.length := Nat.lt_trans ht hi_nodes
      have hcb : nd.right.val < bounds.length := Nat.lt_of_lt_of_le ht hbounds
      simp only [child_ok ht hcn hcb, bind_tc_ok]
      have hch := hpref nd.right.val ht
      obtain ⟨r, hr, hr_spec⟩ := unary_spec (bounds.val[nd.right.val]'hcb) 1#u32
      by_cases hle : (1#u32).val + (bounds.val[nd.right.val]'hcb).max_stack.val ≤ U32.max
      · rw [if_pos hle] at hr_spec
        obtain ⟨b, rfl, hbec, hbef, hbcost, hbms⟩ := hr_spec
        have hfit_ch := hch.fit_u32
        refine ⟨_, hr, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
        · simp only [extraCells_castTerm, Simplicity.StaticAnalysis.extraCells,
            hbec, hch.extra_cells]
        · simp only [extraFrames_castTerm, Simplicity.StaticAnalysis.extraFrames,
            hbef, hch.extra_frames]
        · simp only [costBound_castTerm, Simplicity.StaticAnalysis.costBound, hbcost, hch.cost]
          omega
        · simp only [maxStack_castTerm, maxStack]
          change b.max_stack.val = 1 + (bounds.val[nd.right.val]'hcb).max_stack.val at hbms
          rw [hbms, hch.max_stack]
        · rw [boundsFitU32_castTerm]
          simp only [BoundsFitU32, Simplicity.StaticAnalysis.extraCells,
            Simplicity.StaticAnalysis.extraFrames, maxStack,
            extraCells_castTerm, extraFrames_castTerm, maxStack_castTerm]
          change 1 + (bounds.val[nd.right.val]'hcb).max_stack.val ≤ U32.max at hle
          exact ⟨hfit_ch.1, hfit_ch.2.1, by rw [← hch.max_stack]; exact hle⟩
      · rw [if_neg hle] at hr_spec; subst hr_spec
        refine ⟨_, hr, rfl, ?_⟩
        rw [boundsFitU32_castTerm]
        simp only [BoundsFitU32, maxStack, maxStack_castTerm]
        change ¬ (1 + (bounds.val[nd.right.val]'hcb).max_stack.val ≤ U32.max) at hle
        rw [hch.max_stack] at hle
        intro hfit; exact hle hfit.2.2
  | comp hs ht hsrc hmid htgt hop_eq _ =>
      have hopv : nd.op.val = 6 := by rw [hop_eq, op_comp_val]
      simp only [u32_eq_iff, hopv, op_iden_val, op_unit_val, op_injl_val, op_injr_val,
        op_take_val, op_drop_val, op_assertl_val, op_assertr_val, op_comp_val,
        Nat.reduceEqDiff, ↓reduceIte]
      have hsn : nd.left.val < nodes.val.length := Nat.lt_trans hs hi_nodes
      have hsb : nd.left.val < bounds.val.length := Nat.lt_of_lt_of_le hs hbounds
      have htn : nd.right.val < nodes.val.length := Nat.lt_trans ht hi_nodes
      have htb : nd.right.val < bounds.val.length := Nat.lt_of_lt_of_le ht hbounds
      obtain ⟨ls, hls_def⟩ : ∃ ls, nodes.val[nd.left.val]'hsn = ls := ⟨_, rfl⟩
      obtain ⟨sb, hsb_def⟩ : ∃ sb, bounds.val[nd.left.val]'hsb = sb := ⟨_, rfl⟩
      obtain ⟨lt, hlt_def⟩ : ∃ lt, nodes.val[nd.right.val]'htn = lt := ⟨_, rfl⟩
      obtain ⟨tb, htb_def⟩ : ∃ tb, bounds.val[nd.right.val]'htb = tb := ⟨_, rfl⟩
      have hcl : analysis.child nodes bounds i nd.left =
          ok (core.result.Result.Ok (ls, sb)) := by
        rw [child_ok hs hsn hsb, hls_def, hsb_def]
      have hcr : analysis.child nodes bounds i nd.right =
          ok (core.result.Result.Ok (lt, tb)) := by
        rw [child_ok ht htn htb, hlt_def, htb_def]
      simp only [hcl, hcr, bind_tc_ok]
      change ∃ res, (do
        let r2 ← analysis.ty_width tys ty_len ls.tgt_ty
        match r2 with
        | core.result.Result.Ok mid => analysis.comp sb tb mid
        | core.result.Result.Err e => ok (core.result.Result.Err e)) = ok res ∧ _
      have hls_wf := hwf.entry_wf ⟨nd.left.val, Nat.lt_trans hs hi⟩
      dsimp only at hls_wf
      have hmid_lt : ls.tgt_ty.val < ty_len.val := by
        rw [← hls_def]; exact hwf.tgt_ty_lt ⟨nd.left.val, Nat.lt_trans hs hi⟩
      obtain ⟨mid, hmid_eq, hmid_val⟩ := ty_width_wf hwf.wf_ty hmid_lt
      have hmid_fin : (⟨ls.tgt_ty.val, hmid_lt⟩ : Fin ty_len.val) =
          tgtIdx ⟨nd.left.val, Nat.lt_trans hs hi⟩ :=
        Fin.ext ((congrArg (fun x : node.Node => x.tgt_ty.val) hls_def.symm).trans hls_wf.2.1)
      rw [hmid_fin] at hmid_val
      simp only [hmid_eq, bind_tc_ok]
      have hs_ref : BoundsRefines jc (denote ⟨nd.left.val, Nat.lt_trans hs hi⟩) sb :=
        hsb_def ▸ hpref nd.left.val hs
      have ht_ref : BoundsRefines jc (denote ⟨nd.right.val, Nat.lt_trans ht hi⟩) tb :=
        htb_def ▸ hpref nd.right.val ht
      obtain ⟨r, hr, hr_spec⟩ := comp_spec sb tb mid
      have hcond_iff :
          (mid.val + max sb.extra_cells.val tb.extra_cells.val ≤ U32.max ∧
           1 + max sb.extra_frames.val tb.extra_frames.val ≤ U32.max ∧
           max (3 + sb.max_stack.val) (1 + tb.max_stack.val) ≤ U32.max) ↔
          BoundsFitU32 (castTerm (congrArg tyDenote hsrc) (congrArg tyDenote htgt)
            (.comp (denote ⟨nd.left.val, Nat.lt_trans hs hi⟩)
              (castTerm (congrArg tyDenote hmid.symm) rfl
                (denote ⟨nd.right.val, Nat.lt_trans ht hi⟩)))) := by
        rw [boundsFitU32_castTerm]
        simp only [BoundsFitU32,
          Simplicity.StaticAnalysis.extraCells, Simplicity.StaticAnalysis.extraFrames, maxStack,
          extraCells_castTerm, extraFrames_castTerm, maxStack_castTerm,
          hs_ref.extra_cells, ht_ref.extra_cells, hs_ref.extra_frames, ht_ref.extra_frames,
          hs_ref.max_stack, ht_ref.max_stack, hmid_val]
      by_cases hcond :
          mid.val + max sb.extra_cells.val tb.extra_cells.val ≤ U32.max ∧
          1 + max sb.extra_frames.val tb.extra_frames.val ≤ U32.max ∧
          max (3 + sb.max_stack.val) (1 + tb.max_stack.val) ≤ U32.max
      · rw [if_pos hcond] at hr_spec
        obtain ⟨b, rfl, hbec, hbef, hbcost, hbms⟩ := hr_spec
        refine ⟨_, hr, ⟨?_, ?_, ?_, ?_⟩, hcond_iff.mp hcond⟩
        · simp only [extraCells_castTerm, Simplicity.StaticAnalysis.extraCells,
            hbec, hmid_val, hs_ref.extra_cells, ht_ref.extra_cells]
        · simp only [extraFrames_castTerm, Simplicity.StaticAnalysis.extraFrames,
            hbef, hs_ref.extra_frames, ht_ref.extra_frames]
        · simp only [costBound_castTerm, Simplicity.StaticAnalysis.costBound,
            hbcost, hmid_val, hs_ref.cost, ht_ref.cost]
          omega
        · simp only [maxStack_castTerm, maxStack, hbms, hs_ref.max_stack, ht_ref.max_stack]
      · rw [if_neg hcond] at hr_spec; subst hr_spec
        exact ⟨_, hr, rfl, fun hfit => hcond (hcond_iff.mpr hfit)⟩
  | case hs ht A B C hsrc hsSrc htSrc hsTgt htTgt hop_eq _ =>
      have hopv : nd.op.val = 7 := by rw [hop_eq, op_case_val]
      simp only [u32_eq_iff, hopv, op_iden_val, op_unit_val, op_injl_val, op_injr_val,
        op_take_val, op_drop_val, op_assertl_val, op_assertr_val, op_comp_val, op_case_val,
        Nat.reduceEqDiff, ↓reduceIte]
      have hsn : nd.left.val < nodes.length := Nat.lt_trans hs hi_nodes
      have hsb : nd.left.val < bounds.length := Nat.lt_of_lt_of_le hs hbounds
      have htn : nd.right.val < nodes.length := Nat.lt_trans ht hi_nodes
      have htb : nd.right.val < bounds.length := Nat.lt_of_lt_of_le ht hbounds
      simp only [child_ok hs hsn hsb, child_ok ht htn htb, bind_tc_ok]
      have hs_ref := hpref nd.left.val hs
      have ht_ref := hpref nd.right.val ht
      obtain ⟨r, hr, hr_spec⟩ :=
        case_spec (bounds.val[nd.left.val]'hsb) (bounds.val[nd.right.val]'htb)
      by_cases hcond :
          1 + max (bounds.val[nd.left.val]'hsb).max_stack.val
            (bounds.val[nd.right.val]'htb).max_stack.val ≤ U32.max
      · rw [if_pos hcond] at hr_spec
        obtain ⟨b, rfl, hbec, hbef, hbcost, hbms⟩ := hr_spec
        have hfs := hs_ref.fit_u32
        have hft := ht_ref.fit_u32
        refine ⟨_, hr, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
        · simp only [extraCells_castTerm, Simplicity.StaticAnalysis.extraCells,
            hbec, hs_ref.extra_cells, ht_ref.extra_cells]
        · simp only [extraFrames_castTerm, Simplicity.StaticAnalysis.extraFrames,
            hbef, hs_ref.extra_frames, ht_ref.extra_frames]
        · simp only [costBound_castTerm, Simplicity.StaticAnalysis.costBound,
            hbcost, hs_ref.cost, ht_ref.cost]
          omega
        · simp only [maxStack_castTerm, maxStack, hbms, hs_ref.max_stack, ht_ref.max_stack]
        · rw [boundsFitU32_castTerm]
          simp only [BoundsFitU32,
            Simplicity.StaticAnalysis.extraCells, Simplicity.StaticAnalysis.extraFrames, maxStack,
            extraCells_castTerm, extraFrames_castTerm, maxStack_castTerm]
          rw [hs_ref.max_stack, ht_ref.max_stack] at hcond
          exact ⟨Nat.max_le.mpr ⟨hfs.1, hft.1⟩, Nat.max_le.mpr ⟨hfs.2.1, hft.2.1⟩, hcond⟩
      · rw [if_neg hcond] at hr_spec; subst hr_spec
        refine ⟨_, hr, rfl, ?_⟩
        rw [boundsFitU32_castTerm]
        simp only [BoundsFitU32, maxStack, maxStack_castTerm]
        rw [hs_ref.max_stack, ht_ref.max_stack] at hcond
        intro hfit; exact hcond hfit.2.2
  | pair hs ht hsSrc htSrc htgt hop_eq _ =>
      have hopv : nd.op.val = 10 := by rw [hop_eq, op_pair_val]
      simp only [u32_eq_iff, hopv, op_iden_val, op_unit_val, op_injl_val, op_injr_val,
        op_take_val, op_drop_val, op_assertl_val, op_assertr_val, op_comp_val, op_case_val,
        op_pair_val, Nat.reduceEqDiff, ↓reduceIte]
      have hsn : nd.left.val < nodes.length := Nat.lt_trans hs hi_nodes
      have hsb : nd.left.val < bounds.length := Nat.lt_of_lt_of_le hs hbounds
      have htn : nd.right.val < nodes.length := Nat.lt_trans ht hi_nodes
      have htb : nd.right.val < bounds.length := Nat.lt_of_lt_of_le ht hbounds
      simp only [child_ok hs hsn hsb, child_ok ht htn htb, bind_tc_ok]
      have hs_ref := hpref nd.left.val hs
      have ht_ref := hpref nd.right.val ht
      obtain ⟨r, hr, hr_spec⟩ :=
        pair_spec (bounds.val[nd.left.val]'hsb) (bounds.val[nd.right.val]'htb)
      by_cases hcond :
          max (1 + (bounds.val[nd.left.val]'hsb).max_stack.val)
            (bounds.val[nd.right.val]'htb).max_stack.val ≤ U32.max
      · rw [if_pos hcond] at hr_spec
        obtain ⟨b, rfl, hbec, hbef, hbcost, hbms⟩ := hr_spec
        have hfs := hs_ref.fit_u32
        have hft := ht_ref.fit_u32
        refine ⟨_, hr, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
        · simp only [extraCells_castTerm, Simplicity.StaticAnalysis.extraCells,
            hbec, hs_ref.extra_cells, ht_ref.extra_cells]
        · simp only [extraFrames_castTerm, Simplicity.StaticAnalysis.extraFrames,
            hbef, hs_ref.extra_frames, ht_ref.extra_frames]
        · simp only [costBound_castTerm, Simplicity.StaticAnalysis.costBound,
            hbcost, hs_ref.cost, ht_ref.cost]
          omega
        · simp only [maxStack_castTerm, maxStack, hbms, hs_ref.max_stack, ht_ref.max_stack]
        · rw [boundsFitU32_castTerm]
          simp only [BoundsFitU32,
            Simplicity.StaticAnalysis.extraCells, Simplicity.StaticAnalysis.extraFrames, maxStack,
            extraCells_castTerm, extraFrames_castTerm, maxStack_castTerm]
          rw [hs_ref.max_stack, ht_ref.max_stack] at hcond
          exact ⟨Nat.max_le.mpr ⟨hfs.1, hft.1⟩, Nat.max_le.mpr ⟨hfs.2.1, hft.2.1⟩, hcond⟩
      · rw [if_neg hcond] at hr_spec; subst hr_spec
        refine ⟨_, hr, rfl, ?_⟩
        rw [boundsFitU32_castTerm]
        simp only [BoundsFitU32, maxStack, maxStack_castTerm]
        rw [hs_ref.max_stack, ht_ref.max_stack] at hcond
        intro hfit; exact hcond hfit.2.2
  | disconnect hs ht B C D hsSrc hsTgt htSrc htTgt htgt hop_eq _ =>
      have hopv : nd.op.val = 11 := by rw [hop_eq, op_disconnect_val]
      simp only [u32_eq_iff, hopv, op_iden_val, op_unit_val, op_injl_val, op_injr_val,
        op_take_val, op_drop_val, op_assertl_val, op_assertr_val, op_comp_val, op_case_val,
        op_pair_val, op_disconnect_val, Nat.reduceEqDiff, ↓reduceIte]
      have hsn : nd.left.val < nodes.val.length := Nat.lt_trans hs hi_nodes
      have hsb : nd.left.val < bounds.val.length := Nat.lt_of_lt_of_le hs hbounds
      have htn : nd.right.val < nodes.val.length := Nat.lt_trans ht hi_nodes
      have htb : nd.right.val < bounds.val.length := Nat.lt_of_lt_of_le ht hbounds
      obtain ⟨ls, hls_def⟩ : ∃ ls, nodes.val[nd.left.val]'hsn = ls := ⟨_, rfl⟩
      obtain ⟨sb, hsb_def⟩ : ∃ sb, bounds.val[nd.left.val]'hsb = sb := ⟨_, rfl⟩
      obtain ⟨lt, hlt_def⟩ : ∃ lt, nodes.val[nd.right.val]'htn = lt := ⟨_, rfl⟩
      obtain ⟨tb, htb_def⟩ : ∃ tb, bounds.val[nd.right.val]'htb = tb := ⟨_, rfl⟩
      have hcl : analysis.child nodes bounds i nd.left =
          ok (core.result.Result.Ok (ls, sb)) := by
        rw [child_ok hs hsn hsb, hls_def, hsb_def]
      have hcr : analysis.child nodes bounds i nd.right =
          ok (core.result.Result.Ok (lt, tb)) := by
        rw [child_ok ht htn htb, hlt_def, htb_def]
      simp only [hcl, hcr, bind_tc_ok]
      change ∃ res, (do
        let r2 ← analysis.ty_width tys ty_len ls.src_ty
        match r2 with
        | core.result.Result.Ok w =>
          let r3 ← analysis.ty_entry tys ty_len ls.tgt_ty
          match r3 with
          | core.result.Result.Ok e =>
            if e.tag != types.TY_PROD then
              ok (core.result.Result.Err analysis.AnalysisError.InvalidType)
            else
              let r4 ← analysis.ty_width tys ty_len e.left
              match r4 with
              | core.result.Result.Ok bw => analysis.disconnect sb tb w e.bit_width bw
              | core.result.Result.Err e1 => ok (core.result.Result.Err e1)
          | core.result.Result.Err e => ok (core.result.Result.Err e)
        | core.result.Result.Err e => ok (core.result.Result.Err e)) = ok res ∧ _
      have hls_wf := hwf.entry_wf ⟨nd.left.val, Nat.lt_trans hs hi⟩
      dsimp only at hls_wf
      have hls_src_lt : ls.src_ty.val < ty_len.val := by
        rw [← hls_def]; exact hwf.src_ty_lt ⟨nd.left.val, Nat.lt_trans hs hi⟩
      have hls_tgt_lt : ls.tgt_ty.val < ty_len.val := by
        rw [← hls_def]; exact hwf.tgt_ty_lt ⟨nd.left.val, Nat.lt_trans hs hi⟩
      obtain ⟨wsrc, hwsrc, hwsrc_val⟩ := ty_width_wf hwf.wf_ty hls_src_lt
      have hls_src_fin : (⟨ls.src_ty.val, hls_src_lt⟩ : Fin ty_len.val) =
          srcIdx ⟨nd.left.val, Nat.lt_trans hs hi⟩ :=
        Fin.ext ((congrArg (fun x : node.Node => x.src_ty.val) hls_def.symm).trans hls_wf.1)
      rw [hls_src_fin, hsSrc] at hwsrc_val
      have hls_tgt_fin : (⟨ls.tgt_ty.val, hls_tgt_lt⟩ : Fin ty_len.val) =
          tgtIdx ⟨nd.left.val, Nat.lt_trans hs hi⟩ :=
        Fin.ext ((congrArg (fun x : node.Node => x.tgt_ty.val) hls_def.symm).trans hls_wf.2.1)
      have hprod_den : tyDenote ⟨ls.tgt_ty.val, hls_tgt_lt⟩ = .prod B C := by
        rw [hls_tgt_fin]; exact hsTgt
      obtain ⟨he_tag, he_bw, he_left_lt, he_left_den⟩ :=
        wfTy_prod_of_denote hwf.wf_ty ⟨_, hls_tgt_lt⟩ hprod_den
      obtain ⟨te, hte_def⟩ :
          ∃ te, tys.val[ls.tgt_ty.val]'(Nat.lt_of_lt_of_le hls_tgt_lt hwf.wf_ty.len_le_tys) = te :=
        ⟨_, rfl⟩
      have hte_eq : analysis.ty_entry tys ty_len ls.tgt_ty = ok (core.result.Result.Ok te) := by
        rw [ty_entry_wf hwf.wf_ty hls_tgt_lt, hte_def]
      have htag_ne : (te.tag != types.TY_PROD) = false := by
        rw [← hte_def]; simp [he_tag]
      have hte_bw : te.bit_width.val = (Simplicity.Ty.prod B C).bitSize := by
        rw [← hte_def]; exact he_bw
      have hte_left_lt : te.left.val < ty_len.val := by
        rw [← hte_def]; exact he_left_lt
      obtain ⟨bw, hbw, hbw_val⟩ := ty_width_wf hwf.wf_ty hte_left_lt
      have hbw_bs : bw.val = B.bitSize := by
        have hfin : (⟨te.left.val, hte_left_lt⟩ : Fin ty_len.val) =
            ⟨(tys.val[ls.tgt_ty.val]'(Nat.lt_of_lt_of_le hls_tgt_lt
              hwf.wf_ty.len_le_tys)).left.val, he_left_lt⟩ :=
          Fin.ext (congrArg (fun x : types.TyEntry => x.left.val) hte_def.symm)
        rw [hbw_val, hfin, he_left_den]
      simp only [hwsrc, hte_eq, htag_ne, Bool.false_eq_true, ↓reduceIte, hbw, bind_tc_ok]
      have hs_ref : BoundsRefines jc (denote ⟨nd.left.val, Nat.lt_trans hs hi⟩) sb :=
        hsb_def ▸ hpref nd.left.val hs
      have ht_ref : BoundsRefines jc (denote ⟨nd.right.val, Nat.lt_trans ht hi⟩) tb :=
        htb_def ▸ hpref nd.right.val ht
      obtain ⟨r, hr, hr_spec⟩ := disconnect_spec sb tb wsrc te.bit_width bw
      have hcond_iff :
          (wsrc.val + te.bit_width.val + max sb.extra_cells.val tb.extra_cells.val ≤ U32.max ∧
           2 + max sb.extra_frames.val tb.extra_frames.val ≤ U32.max ∧
           max (5 + sb.max_stack.val) (2 + tb.max_stack.val) ≤ U32.max) ↔
          BoundsFitU32 (castTerm rfl htgt
            (.disconnect
              (castTerm hsSrc hsTgt (denote ⟨nd.left.val, Nat.lt_trans hs hi⟩))
              (castTerm htSrc htTgt (denote ⟨nd.right.val, Nat.lt_trans ht hi⟩)))) := by
        rw [boundsFitU32_castTerm]
        simp only [BoundsFitU32,
          Simplicity.StaticAnalysis.extraCells, Simplicity.StaticAnalysis.extraFrames, maxStack,
          extraCells_castTerm, extraFrames_castTerm, maxStack_castTerm,
          hs_ref.extra_cells, ht_ref.extra_cells, hs_ref.extra_frames, ht_ref.extra_frames,
          hs_ref.max_stack, ht_ref.max_stack, hwsrc_val, hte_bw]
      by_cases hcond :
          wsrc.val + te.bit_width.val + max sb.extra_cells.val tb.extra_cells.val ≤ U32.max ∧
          2 + max sb.extra_frames.val tb.extra_frames.val ≤ U32.max ∧
          max (5 + sb.max_stack.val) (2 + tb.max_stack.val) ≤ U32.max
      · rw [if_pos hcond] at hr_spec
        obtain ⟨b, rfl, hbec, hbef, hbcost, hbms⟩ := hr_spec
        refine ⟨_, hr, ⟨?_, ?_, ?_, ?_⟩, hcond_iff.mp hcond⟩
        · simp only [extraCells_castTerm, Simplicity.StaticAnalysis.extraCells,
            hbec, hwsrc_val, hte_bw, hs_ref.extra_cells, ht_ref.extra_cells]
        · simp only [extraFrames_castTerm, Simplicity.StaticAnalysis.extraFrames,
            hbef, hs_ref.extra_frames, ht_ref.extra_frames]
        · simp only [costBound_castTerm, Simplicity.StaticAnalysis.costBound,
            hbcost, hwsrc_val, hte_bw, hbw_bs, hs_ref.cost, ht_ref.cost]
          omega
        · simp only [maxStack_castTerm, maxStack, hbms, hs_ref.max_stack, ht_ref.max_stack]
      · rw [if_neg hcond] at hr_spec; subst hr_spec
        exact ⟨_, hr, rfl, fun hfit => hcond (hcond_iff.mpr hfit)⟩
  | witness bval hop_eq _ =>
      have hopv : nd.op.val = 12 := by rw [hop_eq, op_witness_val]
      simp only [u32_eq_iff, hopv, op_iden_val, op_unit_val, op_injl_val, op_injr_val,
        op_take_val, op_drop_val, op_assertl_val, op_assertr_val, op_comp_val, op_case_val,
        op_pair_val, op_disconnect_val, op_witness_val, Nat.reduceEqDiff, ↓reduceIte]
      obtain ⟨w, hw, hw_val⟩ := ty_width_wf hwf.wf_ty htgt_lt
      rw [htgt_fin] at hw_val
      obtain ⟨c, hc, hc_val⟩ := cost1_spec w
      simp only [hw, hc, leaf_eq, bind_tc_ok]
      refine ⟨_, rfl, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simp only [Simplicity.StaticAnalysis.extraCells, hw_val]
      · simp [Simplicity.StaticAnalysis.extraFrames]
      · simp only [Simplicity.StaticAnalysis.costBound, hc_val, hw_val]
      · simp [maxStack]
      · simp only [BoundsFitU32, Simplicity.StaticAnalysis.extraCells,
          Simplicity.StaticAnalysis.extraFrames, maxStack]
        exact ⟨hw_val ▸ u32_val_le_max w, Nat.zero_le _, by rw [u32_max_eq]; omega⟩
  | fail h1 h2 hop_eq _ _ _ =>
      have hopv : nd.op.val = 13 := by rw [hop_eq, op_fail_val]
      simp only [u32_eq_iff, hopv, op_iden_val, op_unit_val, op_injl_val, op_injr_val,
        op_take_val, op_drop_val, op_assertl_val, op_assertr_val, op_comp_val, op_case_val,
        op_pair_val, op_disconnect_val, op_witness_val, op_fail_val,
        Nat.reduceEqDiff, ↓reduceIte, leaf_eq, bind_tc_ok]
      refine ⟨_, rfl, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [Simplicity.StaticAnalysis.extraCells]
      · simp [Simplicity.StaticAnalysis.extraFrames]
      · simp [Simplicity.StaticAnalysis.costBound]
      · simp [maxStack]
      · simp [BoundsFitU32, Simplicity.StaticAnalysis.extraCells,
              Simplicity.StaticAnalysis.extraFrames, maxStack, u32_max_eq]
  | word w hn hsrc htgt hop_eq _ =>
      have hopv : nd.op.val = 14 := by rw [hop_eq, op_word_val]
      simp only [u32_eq_iff, hopv, op_iden_val, op_unit_val, op_injl_val, op_injr_val,
        op_take_val, op_drop_val, op_assertl_val, op_assertr_val, op_comp_val, op_case_val,
        op_pair_val, op_disconnect_val, op_witness_val, op_fail_val, op_word_val,
        Nat.reduceEqDiff, ↓reduceIte]
      obtain ⟨bw, hbw, hbw_val⟩ := ty_width_wf hwf.wf_ty htgt_lt
      rw [htgt_fin, ← htgt] at hbw_val
      obtain ⟨c, hc, hc_val⟩ := cost1_spec bw
      simp only [hbw, hc, leaf_eq, bind_tc_ok]
      refine ⟨_, rfl, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [Simplicity.StaticAnalysis.extraCells]
      · simp [Simplicity.StaticAnalysis.extraFrames]
      · simp only [costBound_castTerm, Simplicity.StaticAnalysis.costBound, hc_val, hbw_val]
      · simp [maxStack]
      · simp [BoundsFitU32, Simplicity.StaticAnalysis.extraCells,
              Simplicity.StaticAnalysis.extraFrames, maxStack, u32_max_eq]
  | jet j hop_eq _ _ haux =>
      have hopv : nd.op.val = 15 := by rw [hop_eq, op_jet_val]
      simp only [u32_eq_iff, hopv, op_iden_val, op_unit_val, op_injl_val, op_injr_val,
        op_take_val, op_drop_val, op_assertl_val, op_assertr_val, op_comp_val, op_case_val,
        op_pair_val, op_disconnect_val, op_witness_val, op_fail_val, op_word_val, op_jet_val,
        Nat.reduceEqDiff, ↓reduceIte, lift, bind_tc_ok]
      obtain ⟨hj_lt, hj_cost⟩ := hjc j
      have hcast : (UScalar.cast .Usize nd.aux0).val = (jetId j).val := by
        rw [U32.cast_Usize_val_eq, haux]
      have hnotge_j : ¬ (UScalar.cast .Usize nd.aux0 ≥ Slice.len jet_costs) := by
        show ¬ ((Slice.len jet_costs).val ≤ (UScalar.cast .Usize nd.aux0).val)
        rw [Slice.len_val, hcast]
        exact Nat.not_le_of_gt hj_lt
      simp only [hnotge_j, ↓reduceIte]
      have hgetj : Slice.index_usize jet_costs (UScalar.cast .Usize nd.aux0) =
          ok (jet_costs.val[(jetId j).val]'hj_lt) := by
        simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hcast,
          List.getElem?_eq_getElem hj_lt]
      obtain ⟨c, hc, hc_val⟩ := cost1_spec (jet_costs.val[(jetId j).val]'hj_lt)
      simp only [hgetj, hc, leaf_eq, bind_tc_ok]
      refine ⟨_, rfl, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [Simplicity.StaticAnalysis.extraCells]
      · simp [Simplicity.StaticAnalysis.extraFrames]
      · simp only [Simplicity.StaticAnalysis.costBound, hc_val, hj_cost]
      · simp [maxStack]
      · simp [BoundsFitU32, Simplicity.StaticAnalysis.extraCells,
              Simplicity.StaticAnalysis.extraFrames, maxStack, u32_max_eq]

/-- Exact refinement of `node_bounds_step`: on a well-formed DAG node arena
with valid `jet_costs` and an already-computed prefix `bounds[..i]`,
`node_bounds_step` never panics, returns `Ok b` with `BoundsRefines` iff
`BoundsFitU32 (denote ⟨i, hi⟩)`, and otherwise returns `Err Overflow` (the only
possible error on a well-formed DAG with valid `jet_costs`). -/
theorem node_bounds_step_refines
    {J : Simplicity.Ty → Simplicity.Ty → Type}
    {jr : Simplicity.Merkle.JetRoot J}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {jc : Simplicity.StaticAnalysis.JetCost J}
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots}
    {nodeLen : Nat} {srcIdx tgtIdx : Fin nodeLen → Fin ty_len.val}
    {denote : (i : Fin nodeLen) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote
      nodes roots nodeLen srcIdx tgtIdx denote)
    {jet_costs : Slice Std.U32}
    (hjc : JetCostsWf jetId jc jet_costs)
    {bounds : Slice analysis.NodeBounds}
    {i : Std.Usize} (hi : i.val < nodeLen) (hbounds : i.val ≤ bounds.length)
    (hpref : ∀ (k : Nat) (hk : k < i.val),
      BoundsRefines jc (denote ⟨k, Nat.lt_trans hk hi⟩)
        (bounds.val[k]'(Nat.lt_of_lt_of_le hk hbounds))) :
    ∃ res,
      analysis.node_bounds_step tys ty_len nodes bounds i jet_costs = ok res ∧
      match res with
      | core.result.Result.Ok b =>
          BoundsRefines jc (denote ⟨i.val, hi⟩) b ∧
          BoundsFitU32 (denote ⟨i.val, hi⟩)
      | core.result.Result.Err e =>
          e = analysis.AnalysisError.Overflow ∧
          ¬ BoundsFitU32 (denote ⟨i.val, hi⟩) := by
  have hent := hwf.entry_wf ⟨i.val, hi⟩
  dsimp only at hent
  exact node_bounds_step_refines_aux hwf hjc hi hbounds hpref rfl
    hent.1 hent.2.1 hent.2.2.2.2.1

/-! ### 5. `compute_bounds_into` -/

/-- `compute_bounds_into` never panics on any inputs. -/
theorem compute_bounds_into_total
    (tys : Slice types.TyEntry) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (node_len : Std.Usize)
    (jet_costs : Slice Std.U32) (bounds : Slice analysis.NodeBounds) :
    ∃ res bounds',
      analysis.compute_bounds_into tys ty_len nodes node_len jet_costs bounds =
        ok (res, bounds') := by
  unfold analysis.compute_bounds_into
  simp only [slice_len_ok, bind_tc_ok]
  by_cases h1 : ty_len > Slice.len tys
  · exact ⟨core.result.Result.Err analysis.AnalysisError.OutOfBounds, bounds, by simp [h1]⟩
  · simp only [h1, ↓reduceIte]
    by_cases h2 : node_len > Slice.len nodes
    · exact ⟨core.result.Result.Err analysis.AnalysisError.OutOfBounds, bounds, by simp [h2]⟩
    · simp only [h2, ↓reduceIte]
      by_cases h3 : node_len > Slice.len bounds
      · exact ⟨core.result.Result.Err analysis.AnalysisError.OutOfBounds, bounds, by simp [h3]⟩
      · simp only [h3, ↓reduceIte]
        have hspec :
            analysis.compute_bounds_into_loop tys ty_len nodes node_len jet_costs bounds 0#usize
              ⦃ fun _ => True ⦄ := by
          unfold analysis.compute_bounds_into_loop
          apply loop.spec_decr_nat
            (measure := fun (_, iK) => node_len.val - iK.val)
            (inv := fun (_, iK) => iK.val ≤ node_len.val)
          · rintro ⟨boundsK, iK⟩ hiK
            unfold analysis.compute_bounds_into_loop.body
            by_cases hlt : iK < node_len
            · have hi_lt : iK.val < node_len.val := by simpa using hlt
              simp only [hlt, ↓reduceIte]
              obtain ⟨r, hr⟩ := node_bounds_step_total tys ty_len nodes boundsK iK jet_costs
              rw [hr, bind_tc_ok]
              cases r with
              | Err e => simp [WP.spec_ok]
              | Ok b =>
                simp only [slice_len_ok, bind_tc_ok]
                by_cases hge : iK ≥ Slice.len boundsK
                · simp [hge, WP.spec_ok]
                · simp only [hge, ↓reduceIte]
                  have hi_blt : iK.val < boundsK.val.length := by
                    have : ¬ ((Slice.len boundsK).val ≤ iK.val) := hge
                    rw [Slice.len_val, Slice.length] at this; omega
                  have hupd : Slice.update boundsK iK b = ok (boundsK.set iK b) := by
                    simp only [Slice.update, List.getElem?_eq_getElem hi_blt,
                      Slice.set, Slice.setAtNat]
                  have hadd_le : iK.val + 1 ≤ Usize.max := by
                    have := boundsK.length_ineq; omega
                  obtain ⟨i1, hi1, hi1_val⟩ :
                      ∃ i1, (iK + 1#usize) = ok i1 ∧ i1.val = iK.val + 1 := by
                    apply WP.spec_imp_exists
                    step as ⟨i1, hi1_val⟩
                    exact hi1_val
                  rw [hupd, bind_tc_ok, hi1, bind_tc_ok, WP.spec_ok]
                  show i1.val ≤ node_len.val ∧ node_len.val - i1.val < node_len.val - iK.val
                  exact ⟨by omega, by omega⟩
            · simp [hlt, WP.spec_ok]
          · exact Nat.zero_le _
        obtain ⟨⟨res, bounds'⟩, hres, _⟩ := WP.spec_imp_exists hspec
        exact ⟨res, bounds', hres⟩

/-- Exact refinement of `compute_bounds_into`: on a well-formed DAG node arena
with valid `jet_costs` and `node_len.val ≤ bounds.length`, `compute_bounds_into`
never panics, preserves `bounds.length`, and:
- on `Ok ()`: every live node `i < node_len` has exact `BoundsRefines` in
  `bounds'[i]`;
- on `Err e`: `e = AnalysisError.Overflow` and some live node `i < node_len`
  violates `BoundsFitU32`. -/
theorem compute_bounds_into_refines
    {J : Simplicity.Ty → Simplicity.Ty → Type}
    {jr : Simplicity.Merkle.JetRoot J}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {jc : Simplicity.StaticAnalysis.JetCost J}
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots}
    {node_len : Std.Usize} {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote
      nodes roots node_len.val srcIdx tgtIdx denote)
    {jet_costs : Slice Std.U32}
    (hjc : JetCostsWf jetId jc jet_costs)
    (bounds : Slice analysis.NodeBounds)
    (hbounds : node_len.val ≤ bounds.length) :
    ∃ res bounds',
      analysis.compute_bounds_into tys ty_len nodes node_len jet_costs bounds =
        ok (res, bounds') ∧
      ∃ (hlen' : bounds'.length = bounds.length),
      match res with
      | core.result.Result.Ok () =>
          ∀ (i : Fin node_len.val),
            BoundsRefines jc (denote i)
              (bounds'.val[i.val]'(by simp only [Slice.length] at hlen' hbounds; omega))
      | core.result.Result.Err e =>
          e = analysis.AnalysisError.Overflow ∧
          ∃ (i : Fin node_len.val), ¬ BoundsFitU32 (denote i) := by
  have h1 : ¬ (ty_len > Slice.len tys) := by
    show ¬ ((Slice.len tys).val < ty_len.val)
    rw [Slice.len_val]; exact Nat.not_lt_of_ge hwf.wf_ty.len_le_tys
  have h2 : ¬ (node_len > Slice.len nodes) := by
    show ¬ ((Slice.len nodes).val < node_len.val)
    rw [Slice.len_val]; exact Nat.not_lt_of_ge hwf.len_le_nodes
  have h3 : ¬ (node_len > Slice.len bounds) := by
    show ¬ ((Slice.len bounds).val < node_len.val)
    rw [Slice.len_val]; exact Nat.not_lt_of_ge hbounds
  have hspec :
      analysis.compute_bounds_into_loop tys ty_len nodes node_len jet_costs bounds 0#usize
        ⦃ fun (res, bounds') =>
          ∃ (hlen' : bounds'.length = bounds.length),
          match res with
          | core.result.Result.Ok () =>
              ∀ (i : Fin node_len.val),
                BoundsRefines jc (denote i)
                  (bounds'.val[i.val]'(by simp only [Slice.length] at hlen' hbounds; omega))
          | core.result.Result.Err e =>
              e = analysis.AnalysisError.Overflow ∧
              ∃ (i : Fin node_len.val), ¬ BoundsFitU32 (denote i) ⦄ := by
    unfold analysis.compute_bounds_into_loop
    apply loop.spec_decr_nat
      (measure := fun (_, iK) => node_len.val - iK.val)
      (inv := fun (boundsK, iK) =>
        ∃ (hiK : iK.val ≤ node_len.val) (hlenK : boundsK.length = bounds.length),
          ∀ (k : Nat) (hk : k < iK.val),
            BoundsRefines jc (denote ⟨k, Nat.lt_of_lt_of_le hk hiK⟩)
              (boundsK.val[k]'(by simp only [Slice.length] at hlenK hbounds; omega)))
    · rintro ⟨boundsK, iK⟩ ⟨hiK, hlenK, hpref⟩
      unfold analysis.compute_bounds_into_loop.body
      by_cases hlt : iK < node_len
      · have hi_lt : iK.val < node_len.val := by simpa using hlt
        simp only [hlt, ↓reduceIte]
        have hi_le_bK : iK.val ≤ boundsK.length := by rw [hlenK]; omega
        obtain ⟨r, hr, hr_spec⟩ :=
          node_bounds_step_refines hwf hjc hi_lt hi_le_bK
            (fun k hk => hpref k hk)
        rw [hr, bind_tc_ok]
        cases r with
        | Err e =>
          rw [WP.spec_ok]
          exact ⟨hlenK, hr_spec.1, ⟨iK.val, hi_lt⟩, hr_spec.2⟩
        | Ok b =>
          simp only [slice_len_ok, bind_tc_ok]
          have hi_blt : iK.val < boundsK.val.length := by
            simp only [Slice.length] at hlenK hbounds; omega
          have hnotge : ¬ (iK ≥ Slice.len boundsK) := by
            show ¬ ((Slice.len boundsK).val ≤ iK.val)
            rw [Slice.len_val, Slice.length]; exact Nat.not_le_of_gt hi_blt
          simp only [hnotge, ↓reduceIte]
          have hupd : Slice.update boundsK iK b = ok (boundsK.set iK b) := by
            simp only [Slice.update, List.getElem?_eq_getElem hi_blt,
              Slice.set, Slice.setAtNat]
          have hadd_le : iK.val + 1 ≤ Usize.max := by
            have := boundsK.length_ineq; omega
          obtain ⟨i1, hi1, hi1_val⟩ :
              ∃ i1, (iK + 1#usize) = ok i1 ∧ i1.val = iK.val + 1 := by
            apply WP.spec_imp_exists
            step as ⟨i1, hi1_val⟩
            exact hi1_val
          rw [hupd, bind_tc_ok, hi1, bind_tc_ok, WP.spec_ok]
          dsimp only
          have hlen1 : (boundsK.set iK b).length = bounds.length := by
            rw [Slice.set_length, hlenK]
          refine ⟨⟨by omega, hlen1, ?_⟩, by omega⟩
          intro k hk
          by_cases hki : k < iK.val
          · have hkeq :
                (boundsK.set iK b).val[k]'(by simp only [Slice.length] at hlen1 hbounds; omega) =
                boundsK.val[k]'(by simp only [Slice.length] at hlenK hbounds; omega) := by
              simp [Slice.set_val_eq, show iK.val ≠ k by omega]
            rw [hkeq]
            exact hpref k hki
          · have hkeq_idx : k = iK.val := by omega
            subst hkeq_idx
            have hkeq :
                (boundsK.set iK b).val[iK.val]'(by simp only [Slice.length] at hlen1 hbounds; omega) = b := by
              simp [Slice.set_val_eq]
            rw [hkeq]
            exact hr_spec.1
      · have hi_eq : iK.val = node_len.val := by simp at hlt; omega
        simp only [hlt, ↓reduceIte, WP.spec_ok]
        refine ⟨hlenK, fun i => ?_⟩
        exact hpref i.val (by omega)
    · exact ⟨Nat.zero_le _, rfl, fun k hk => by cases hk⟩
  obtain ⟨⟨res, bounds'⟩, hloop, hpost⟩ := WP.spec_imp_exists hspec
  refine ⟨res, bounds', ?_, hpost⟩
  unfold analysis.compute_bounds_into
  simp only [slice_len_ok, bind_tc_ok, h1, h2, h3, ↓reduceIte]
  exact hloop

/-- Corollary: when every live node in a well-formed DAG fits in `u32`
(`BoundsFitU32`), `compute_bounds_into` is guaranteed to return `Ok ()` with
every slot `i < node_len` refining `denote i`. -/
theorem compute_bounds_into_ok_of_fit
    {J : Simplicity.Ty → Simplicity.Ty → Type}
    {jr : Simplicity.Merkle.JetRoot J}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {jc : Simplicity.StaticAnalysis.JetCost J}
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots}
    {node_len : Std.Usize} {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote
      nodes roots node_len.val srcIdx tgtIdx denote)
    {jet_costs : Slice Std.U32}
    (hjc : JetCostsWf jetId jc jet_costs)
    (bounds : Slice analysis.NodeBounds)
    (hbounds : node_len.val ≤ bounds.length)
    (hfit : ∀ (i : Fin node_len.val), BoundsFitU32 (denote i)) :
    ∃ bounds',
      analysis.compute_bounds_into tys ty_len nodes node_len jet_costs bounds =
        ok (core.result.Result.Ok (), bounds') ∧
      ∃ (hlen' : bounds'.length = bounds.length),
      ∀ (i : Fin node_len.val),
        BoundsRefines jc (denote i)
          (bounds'.val[i.val]'(by simp only [Slice.length] at hlen' hbounds; omega)) := by
  obtain ⟨res, bounds', hrun, hlen', hpost⟩ :=
    compute_bounds_into_refines hwf hjc bounds hbounds
  cases res with
  | Ok u =>
    cases u
    exact ⟨bounds', hrun, hlen', hpost⟩
  | Err e =>
    obtain ⟨_, i, hnot⟩ := hpost
    exact False.elim (hnot (hfit i))

/-! ### Non-vacuity check -/

/-- Non-vacuity: `compute_bounds_into_refines` applies to `WfNodeArena.empty`
and `JetCostsWf.empty`, succeeding with `Ok ()` for any caller-owned slices. -/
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
