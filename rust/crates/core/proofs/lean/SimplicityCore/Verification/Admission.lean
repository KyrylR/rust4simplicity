import SimplicityCore.Verification.BitMachineSteps
import SimplicityCore.Verification.JetsTx

/-! Totality of consensus checks and tracked execution, including the profile-specific jet roots. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common
open SimplicityCore.Verification.Codec
open SimplicityCore.Verification
open simplicity_core

namespace SimplicityCore.Verification.Admission

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

/-! ### Profile tables and jet-root specification -/

abbrev Commitments := Slice (Array Std.U8 32#usize)

def profileCosts : codec.Profile → Slice Std.U32
  | .Core _ => jets.catalog.CORE_JET_COSTS.to_slice
  | .Bitcoin => jets.catalog.bitcoin.BITCOIN_JET_COSTS.to_slice
  | .Elements => jets.catalog.elements.ELEMENTS_JET_COSTS.to_slice

def profileCMRs : codec.Profile → Commitments
  | .Core _ => jets.catalog.CORE_JET_CMRS.to_slice
  | .Bitcoin => jets.catalog.bitcoin.BITCOIN_JET_CMRS.to_slice
  | .Elements => jets.catalog.elements.ELEMENTS_JET_CMRS.to_slice

/-- Each jet node uses `aux0` to select the commitment that must appear in its root record. -/
def JetRootsMatch (ns : Slice node.Node) (rs : Slice node.NodeRoots) (cs : Commitments) : Prop :=
  rs.length = ns.length ∧ ∀ i (hi : i < ns.length) (hr : i < rs.length),
    ns.val[i].op = node.OP_JET → ∃ hj : ns.val[i].aux0.val < cs.length,
      rs.val[i].cmr = cs.val[ns.val[i].aux0.val]

/-! ### Consensus admission totality and refinement -/

@[step] private theorem sat_total (a b : Std.U32) :
    core.num.U32.saturating_add a b ⦃ fun _ => True ⦄ :=
  wp_of_ok (x := UScalar.saturating_add a b) rfl

wire_total AdmissionError.Insts.CoreCloneClone.clone_total a => admission.AdmissionError.Insts.CoreCloneClone.clone
wire_total Extra.Insts.CoreCloneClone.clone_total a => admission.Extra.Insts.CoreCloneClone.clone
wire_total Bounds.Insts.CoreCloneClone.clone_total a => admission.Bounds.Insts.CoreCloneClone.clone
wire_total Totals.Insts.CoreCloneClone.clone_total a => admission.Totals.Insts.CoreCloneClone.clone
wire_total max_total a b => admission.max
wire_total round_total a b => admission.round
wire_total add_total a b c => admission.add
wire_total peak_total a b => admission.peak
wire_total space_total a b c d e f => admission.space
wire_total combine_total a b c d e f g => admission.combine
wire_total child_total a b c d => admission.child
wire_total step_total a b c d e f => admission.step
wire_loop consensus_bounds_into_loop_total a b c d e f g =>
  admission.consensus_bounds_into_loop admission.consensus_bounds_into_loop.body
  | (fun (_, n, _) => n.val)
wire_total consensus_bounds_into_total a b c d e => admission.consensus_bounds_into

theorem jet_roots_match_refines (ns : Slice node.Node) (rs : Slice node.NodeRoots) (cs : Commitments) :
    admission.jet_roots_match ns rs cs ⦃ fun b => b = true ↔ JetRootsMatch ns rs cs ⦄ := by
  simp only [admission.jet_roots_match, slice_len_ok, bind_tc_ok, bne_iff_ne, ne_eq,
    UScalar.eq_equiv, Slice.len_val]
  split
  · rename_i mismatch
    exact (WP.spec_ok _).mpr ⟨by simp, fun h => (mismatch h.1).elim⟩

  have size := not_not.mp ‹_›
  unfold admission.jet_roots_match_loop
  let valid := fun (i : Nat) (hi : i < ns.length) (hr : i < rs.length) =>
    ns.val[i].op = node.OP_JET → ∃ hj : ns.val[i].aux0.val < cs.length,
      rs.val[i].cmr = cs.val[ns.val[i].aux0.val]
  apply loop.spec_decr_nat (measure := fun n => n.val)
    (inv := fun n => n.val ≤ ns.length ∧ ∀ i hi hr, n.val ≤ i → valid i hi hr)

  · rintro n ⟨le, prev⟩
    unfold admission.jet_roots_match_loop.body
    split
    · rename_i pos
      change 0 < n.val at pos
      obtain ⟨k, ek, vk, _⟩ := WP.spec_imp_exists (UScalar.sub_bv_spec (x := n) (y := 1#usize) pos)
      change k.val = n.val - 1 at vk
      have hi : k.val < ns.length := by omega
      have hr : k.val < rs.length := by omega
      have advance (h : valid k.val hi hr) :
          (k.val ≤ ns.length ∧ ∀ i hi hr, k.val ≤ i → valid i hi hr) ∧ k.val < n.val :=
        ⟨⟨hi.le, fun i h1 h2 l => l.eq_or_lt.elim (fun e => e ▸ h) (fun lt => prev _ h1 h2 (by omega))⟩, by omega⟩

      simp only [ek, bind_tc_ok, slice_index_usize_ok ns k hi, lift, slice_len_ok,
        ge_iff_le, UScalar.le_equiv, Slice.len_val, U32.cast_Usize_val_eq, bne_iff_ne]
      split
      case isFalse =>
        rename_i other
        exact (WP.spec_ok _).mpr (advance (fun h => (other h).elim))

      rename_i jet
      split
      · exact (WP.spec_ok _).mpr ⟨by simp, fun h => (Nat.not_lt_of_le ‹_› (h.2 _ hi hr jet).choose).elim⟩

      have hj := Nat.lt_of_not_ge ‹_›
      simp only [slice_index_usize_ok rs k hr, slice_index_eq cs (U32.cast_Usize_val_eq _) hj, bind_tc_ok]
      sbind Tx.compare_refines _ _ => z ⟨_, same⟩
      split
      · rename_i different
        exact (WP.spec_ok _).mpr ⟨by simp, fun h => (different (same.mpr (h.2 _ hi hr jet).choose_spec)).elim⟩
      · exact (WP.spec_ok _).mpr (advance (fun _ => ⟨hj, same.mp (not_not.mp ‹_›)⟩))

    · change ¬ 0 < n.val at *
      exact (WP.spec_ok _).mpr ⟨fun _ => ⟨size, fun i hi hr => prev i hi hr (by omega)⟩, fun _ => rfl⟩

  · simp only [Slice.len_val]
    exact ⟨le_rfl, fun _ hi _ h => False.elim (Nat.not_le_of_lt hi h)⟩

/-- A profile supplies its own jet costs and rejects mismatched commitments without touching scratch space. -/
theorem consensus_bounds_profile_into_refines
    (p : codec.Profile) (ys : Slice types.TyEntry) (ns : Slice node.Node)
    (rs : Slice node.NodeRoots) (bits : Std.U32) (rows : Slice admission.Bounds) :
    let call := admission.consensus_bounds_profile_into p ys ns rs bits rows
    (JetRootsMatch ns rs (profileCMRs p) ∧
      call = admission.consensus_bounds_into ys ns (profileCosts p) bits rows) ∨
    (¬JetRootsMatch ns rs (profileCMRs p) ∧
      call = ok (core.result.Result.Err admission.AdmissionError.InvalidDag, rows)) := by
  obtain ⟨b, eb, hb⟩ := WP.spec_imp_exists (jet_roots_match_refines ns rs (profileCMRs p))
  have eq : admission.consensus_bounds_profile_into p ys ns rs bits rows =
      (do let valid ← admission.jet_roots_match ns rs (profileCMRs p)
          if valid then admission.consensus_bounds_into ys ns (profileCosts p) bits rows
          else ok (.Err .InvalidDag, rows)) := by cases p <;> rfl

  dsimp only
  rw [eq, eb, bind_tc_ok]
  cases b
  · exact .inr ⟨mt hb.mpr (by decide), rfl⟩
  · exact .inl ⟨hb.mp rfl, rfl⟩

@[step] theorem consensus_bounds_profile_into_total p ys ns rs bits rows :
    admission.consensus_bounds_profile_into p ys ns rs bits rows ⦃ fun _ => True ⦄ := by
  rcases consensus_bounds_profile_into_refines p ys ns rs bits rows with ⟨_, e⟩ | ⟨_, e⟩
  · rw [e]
    exact consensus_bounds_into_total ..
  · exact wp_of_ok e

wire_total milliweight_total a => admission.milliweight
wire_total check_consensus_admission_total a b c => admission.check_consensus_admission
wire_loop check_coverage_loop_total a b c => admission.check_coverage_loop admission.check_coverage_loop.body | (fun n => n.val)
wire_total check_coverage_total a b c => admission.check_coverage

end SimplicityCore.Verification.Admission

namespace SimplicityCore.Verification.BitMachine

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

/-! ### Tracked execution totality -/

@[step] private theorem top_spec f l : bit_machine.top f l ⦃ fun _ => True ⦄ := wp_of_exists (BitMachine.top_total f l)
@[step] private theorem bit_spec c p : bit_machine.get_bit c p ⦃ fun _ => True ⦄ := wp_of_exists (BitMachine.get_bit_total c p)
@[step] private theorem node_spec n l i : bit_machine.node_at n l i ⦃ fun _ => True ⦄ := wp_of_exists (BitMachine.node_at_total n l i)
@[step] private theorem width_spec t l i : bit_machine.ty_width t l i ⦃ fun _ => True ⦄ :=
  wp_of_exists (BitMachine.ty_width_total t l i)
@[step] private theorem bits_fit_spec l e : jets.bits_fit l e ⦃ fun _ => True ⦄ := wp_of_exists (Jets.bits_fit_total l e)
@[step] private theorem exec_step_spec e t tl n r nl wb wo c rf wf cs rg s :
    bit_machine.exec_step e t tl n r nl wb wo c rf wf cs rg s ⦃ fun _ => True ⦄ :=
  let ⟨_, _, _, _, _, _, h⟩ := BitMachine.exec_step_total e t tl n r nl wb wo c rf wf cs rg s
  wp_of_ok h
@[step] private theorem checked_spec a b : core.num.U32.checked_add a b ⦃ fun _ => True ⦄ :=
  let ⟨_, h, _⟩ := u32_checked_add_spec a b
  wp_of_ok h

wire_total record_visit_total a b c d e f => bit_machine.record_visit
wire_loop run_tracked_loop_total a b c d e f g h i j k l m n o => bit_machine.run_tracked_loop bit_machine.run_tracked_loop.body
  | (fun (_, _, _, _, _, _, n) => n.val)
wire_total run_tracked_total a b c d e f g h i j k l m n o => bit_machine.run_tracked by
  unfold bit_machine.run_tracked
  wire_steps
  all_goals casesm core.option.Option _ <;> wire_steps
wire_total exec_into_tracked_total a b c d e f g h i j k l m n => bit_machine.exec_into_tracked
wire_total exec_into_bitcoin_tracked_total a b c d e f g h i j k l m n o => bit_machine.exec_into_bitcoin_tracked
wire_total exec_into_elements_tracked_total a b c d e f g h i j k l m n o => bit_machine.exec_into_elements_tracked

end SimplicityCore.Verification.BitMachine
