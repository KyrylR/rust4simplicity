/- Totality of the consensus fold, coverage and tracked execution. -/
import SimplicityCore.Verification.Codec
import SimplicityCore.Verification.BitMachine
import SimplicityCore.Verification.JetsTx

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

@[step] private theorem sat_total (a b : Std.U32) :
    core.num.U32.saturating_add a b ⦃ fun _ => True ⦄ :=
  WP.exists_imp_spec ⟨_, show _ = ok (UScalar.saturating_add a b) from rfl, trivial⟩

@[step] theorem AdmissionError.Insts.CoreCloneClone.clone_total
    (self : admission.AdmissionError) :
    admission.AdmissionError.Insts.CoreCloneClone.clone self ⦃ fun _ => True ⦄ := by
  unfold admission.AdmissionError.Insts.CoreCloneClone.clone
  wire_steps

@[step] theorem Extra.Insts.CoreCloneClone.clone_total
    (self : admission.Extra) :
    admission.Extra.Insts.CoreCloneClone.clone self ⦃ fun _ => True ⦄ := by
  unfold admission.Extra.Insts.CoreCloneClone.clone
  wire_steps

@[step] theorem Bounds.Insts.CoreCloneClone.clone_total
    (self : admission.Bounds) :
    admission.Bounds.Insts.CoreCloneClone.clone self ⦃ fun _ => True ⦄ := by
  unfold admission.Bounds.Insts.CoreCloneClone.clone
  wire_steps

@[step] theorem Totals.Insts.CoreCloneClone.clone_total
    (self : admission.Totals) :
    admission.Totals.Insts.CoreCloneClone.clone self ⦃ fun _ => True ⦄ := by
  unfold admission.Totals.Insts.CoreCloneClone.clone
  wire_steps

@[step] theorem max_total
    (a : Std.U32) (b : Std.U32) :
    admission.max a b ⦃ fun _ => True ⦄ := by
  unfold admission.max
  wire_steps

@[step] theorem round_total
    (width : Std.U32) (bits : Std.U32) :
    admission.round width bits ⦃ fun _ => True ⦄ := by
  unfold admission.round
  wire_steps

@[step] theorem add_total
    (a : Std.U32) (b : Std.U32) (words : Bool) :
    admission.add a b words ⦃ fun _ => True ⦄ := by
  unfold admission.add
  wire_steps

@[step] theorem peak_total
    (l : admission.Extra) (r : admission.Extra) :
    admission.peak l r ⦃ fun _ => True ⦄ := by
  unfold admission.peak
  wire_steps

@[step] theorem space_total
    (op : Std.U32) (l : admission.Extra) (r : admission.Extra) (x : Std.U32)
    (y : Std.U32) (words : Bool) :
    admission.space op l r x y words ⦃ fun _ => True ⦄ := by
  unfold admission.space
  wire_steps

@[step] theorem combine_total
    (op : Std.U32) (l : admission.Bounds) (r : admission.Bounds) (x : Std.U32)
    (y : Std.U32) (b : Std.U32) (bits : Std.U32) :
    admission.combine op l r x y b bits ⦃ fun _ => True ⦄ := by
  unfold admission.combine
  wire_steps

@[step] theorem child_total
    (rows : Slice admission.Bounds) (i : Std.Usize) (j : Std.Usize)
    (present : Bool) :
    admission.child rows i j present ⦃ fun _ => True ⦄ := by
  unfold admission.child
  wire_steps

@[step] theorem step_total
    (tys : Slice types.TyEntry) (nodes : Slice node.Node) (costs : Slice Std.U32)
    (rows : Slice admission.Bounds) (i : Std.Usize) (bits : Std.U32) :
    admission.step tys nodes costs rows i bits ⦃ fun _ => True ⦄ := by
  unfold admission.step
  wire_steps

@[step] theorem consensus_bounds_into_loop_total
    (tys : Slice types.TyEntry) (nodes : Slice node.Node)
    (jet_costs : Slice Std.U32) (uword_bit : Std.U32)
    (rows : Slice admission.Bounds) (left : Std.Usize)
    (status : core.result.Result admission.Bounds admission.AdmissionError) :
    admission.consensus_bounds_into_loop tys nodes jet_costs uword_bit rows left status ⦃ fun _ => True ⦄ := by
  unfold admission.consensus_bounds_into_loop
  apply loop.spec_decr_nat (measure := fun (_, n, _) => n.val) (inv := fun _ => True)
  · rintro ⟨rows, left, status⟩ _
    unfold admission.consensus_bounds_into_loop.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem consensus_bounds_into_total
    (tys : Slice types.TyEntry) (nodes : Slice node.Node)
    (jet_costs : Slice Std.U32) (uword_bit : Std.U32)
    (rows : Slice admission.Bounds) :
    admission.consensus_bounds_into tys nodes jet_costs uword_bit rows ⦃ fun _ => True ⦄ := by
  unfold admission.consensus_bounds_into
  wire_steps

abbrev Commitments := Slice (Array Std.U8 32#usize)

def profileCosts : codec.Profile → Slice Std.U32
  | .Core _ => jets.catalog.CORE_JET_COSTS.to_slice
  | .Bitcoin => jets.catalog.bitcoin.BITCOIN_JET_COSTS.to_slice
  | .Elements => jets.catalog.elements.ELEMENTS_JET_COSTS.to_slice

def profileCMRs : codec.Profile → Commitments
  | .Core _ => jets.catalog.CORE_JET_CMRS.to_slice
  | .Bitcoin => jets.catalog.bitcoin.BITCOIN_JET_CMRS.to_slice
  | .Elements => jets.catalog.elements.ELEMENTS_JET_CMRS.to_slice

/-- Executable jet identifiers are stored in aux0. The corresponding wire
record stores the same identifier in its left field. -/
def JetRootsMatch (ns : Slice node.Node) (rs : Slice node.NodeRoots) (cs : Commitments) : Prop :=
  rs.length = ns.length ∧ ∀ i (hi : i < ns.length) (hr : i < rs.length),
    ns.val[i].op = node.OP_JET → ∃ hj : ns.val[i].aux0.val < cs.length,
      rs.val[i].cmr = cs.val[ns.val[i].aux0.val]

theorem jet_roots_match_refines (ns : Slice node.Node) (rs : Slice node.NodeRoots)
    (cs : Commitments) :
    admission.jet_roots_match ns rs cs ⦃ fun b => b = true ↔ JetRootsMatch ns rs cs ⦄ := by
  simp only [admission.jet_roots_match,slice_len_ok,bind_tc_ok,bne_iff_ne,ne_eq,
    UScalar.eq_equiv,Slice.len_val]
  split
  · rename_i ne
    exact (WP.spec_ok _).mpr ⟨by simp,fun h => (ne h.1).elim⟩
  rename_i eq
  have size := not_not.mp eq
  unfold admission.jet_roots_match_loop
  let valid := fun (i : Nat) (hi : i < ns.length) (hr : i < rs.length) =>
    ns.val[i].op = node.OP_JET → ∃ hj : ns.val[i].aux0.val < cs.length,
      rs.val[i].cmr = cs.val[ns.val[i].aux0.val]
  apply loop.spec_decr_nat (measure := fun n => n.val)
    (inv := fun n => n.val ≤ ns.length ∧ ∀ i hi hr, n.val ≤ i → valid i hi hr)
  · rintro n ⟨le,prev⟩
    unfold admission.jet_roots_match_loop.body
    split
    · rename_i pos
      change 0 < n.val at pos
      obtain ⟨k,ek,vk,_⟩ := WP.spec_imp_exists (UScalar.sub_bv_spec (x := n) (y := 1#usize) pos)
      change k.val = n.val - 1 at vk
      have hi : k.val < ns.length := by omega
      have hr : k.val < rs.length := by omega
      have advance (h : valid k.val hi hr) :
          (k.val ≤ ns.length ∧ ∀ i hi hr, k.val ≤ i → valid i hi hr) ∧ k.val < n.val := by
        refine ⟨⟨hi.le,?_⟩,by omega⟩
        intro i h1 h2 l
        rcases l.eq_or_lt with rfl | lt
        · exact h
        · exact prev _ h1 h2 (by omega)
      simp only [ek,bind_tc_ok,slice_index_usize_ok ns k hi,lift,slice_len_ok,
        ge_iff_le,UScalar.le_equiv,Slice.len_val,U32.cast_Usize_val_eq,bne_iff_ne]
      split
      case isFalse =>
        rename_i other
        exact (WP.spec_ok _).mpr (advance (fun h => (other h).elim))
      rename_i jet
      split
      · rename_i bad
        exact (WP.spec_ok _).mpr ⟨by simp,fun h =>
          (Nat.not_lt_of_le bad (h.2 _ hi hr jet).choose).elim⟩
      rename_i good
      have hj := Nat.lt_of_not_ge good
      simp only [slice_index_usize_ok rs k hr,slice_index_eq cs (U32.cast_Usize_val_eq _) hj,bind_tc_ok]
      apply WP.spec_bind (Tx.compare_refines _ _)
      rintro z ⟨_,same⟩
      split
      · rename_i ne
        exact (WP.spec_ok _).mpr ⟨by simp,fun h =>
          (ne (same.mpr (h.2 _ hi hr jet).choose_spec)).elim⟩
      · rename_i he
        exact (WP.spec_ok _).mpr (advance (fun _ => ⟨hj,same.mp (not_not.mp he)⟩))
    · rename_i stop
      change ¬ 0 < n.val at stop
      exact (WP.spec_ok _).mpr ⟨fun _ => ⟨size,fun i hi hr => prev i hi hr (by omega)⟩,fun _ => rfl⟩
  · simp only [Slice.len_val]
    exact ⟨le_rfl,fun _ hi _ h => False.elim (Nat.not_le_of_lt hi h)⟩

/-- The profile entry point performs the exact generic fold with its fixed
costs, or rejects a mismatched live prefix without modifying scratch. -/
theorem consensus_bounds_profile_into_refines
    (p : codec.Profile) (ys : Slice types.TyEntry) (ns : Slice node.Node)
    (rs : Slice node.NodeRoots) (bits : Std.U32) (rows : Slice admission.Bounds) :
    let call := admission.consensus_bounds_profile_into p ys ns rs bits rows
    (JetRootsMatch ns rs (profileCMRs p) ∧
      call = admission.consensus_bounds_into ys ns (profileCosts p) bits rows) ∨
    (¬JetRootsMatch ns rs (profileCMRs p) ∧
      call = ok (core.result.Result.Err admission.AdmissionError.InvalidDag,rows)) := by
  obtain ⟨b,eb,hb⟩ := WP.spec_imp_exists (jet_roots_match_refines ns rs (profileCMRs p))
  have eq : admission.consensus_bounds_profile_into p ys ns rs bits rows =
      (do let valid ← admission.jet_roots_match ns rs (profileCMRs p)
          if valid then admission.consensus_bounds_into ys ns (profileCosts p) bits rows
          else ok (.Err .InvalidDag,rows)) := by cases p <;> rfl
  dsimp only
  rw [eq,eb,bind_tc_ok]
  cases b
  · exact .inr ⟨mt hb.mpr (by decide),rfl⟩
  · exact .inl ⟨hb.mp rfl,rfl⟩

@[step] theorem consensus_bounds_profile_into_total
    (p : codec.Profile) (ys : Slice types.TyEntry) (ns : Slice node.Node)
    (rs : Slice node.NodeRoots) (bits : Std.U32) (rows : Slice admission.Bounds) :
    admission.consensus_bounds_profile_into p ys ns rs bits rows ⦃ fun _ => True ⦄ := by
  rcases consensus_bounds_profile_into_refines p ys ns rs bits rows with ⟨_,e⟩ | ⟨_,e⟩
  · rw [e]; exact consensus_bounds_into_total ..
  · exact WP.exists_imp_spec ⟨_,e,trivial⟩

@[step] theorem milliweight_total
    (wu : Std.U64) :
    admission.milliweight wu ⦃ fun _ => True ⦄ := by
  unfold admission.milliweight
  wire_steps

@[step] theorem check_consensus_admission_total
    (total : admission.Totals) (min_cost : Std.U64) (budget : Std.U64) :
    admission.check_consensus_admission total min_cost budget ⦃ fun _ => True ⦄ := by
  unfold admission.check_consensus_admission
  wire_steps

@[step] theorem check_coverage_loop_total
    (nodes : Slice node.Node) (visit_mask : Slice Std.U8) (left : Std.Usize) :
    admission.check_coverage_loop nodes visit_mask left ⦃ fun _ => True ⦄ := by
  unfold admission.check_coverage_loop
  apply loop.spec_decr_nat (measure := fun n => n.val) (inv := fun _ => True)
  · rintro left _
    unfold admission.check_coverage_loop.body
    wire_steps
  · trivial

@[step] theorem check_coverage_total
    (nodes : Slice node.Node) (count : Std.Usize) (visit_mask : Slice Std.U8) :
    admission.check_coverage nodes count visit_mask ⦃ fun _ => True ⦄ := by
  unfold admission.check_coverage
  wire_steps

end SimplicityCore.Verification.Admission

namespace SimplicityCore.Verification.BitMachine

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

@[step] private theorem top_spec (frames : Slice bit_machine.Frame) (len : Std.U32) :
    bit_machine.top frames len ⦃ fun _ => True ⦄ := by
  obtain ⟨_, h⟩ := BitMachine.top_total frames len
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[step] private theorem bit_spec (cells : Slice Std.U8) (pos : Std.U32) :
    bit_machine.get_bit cells pos ⦃ fun _ => True ⦄ := by
  obtain ⟨_, h⟩ := BitMachine.get_bit_total cells pos
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[step] private theorem node_spec (nodes : Slice node.Node) (len : Std.Usize) (idx : Std.U32) :
    bit_machine.node_at nodes len idx ⦃ fun _ => True ⦄ := by
  obtain ⟨_, h⟩ := BitMachine.node_at_total nodes len idx
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[step] private theorem width_spec (tys : Slice types.TyEntry) (len : Std.Usize) (idx : Std.U32) :
    bit_machine.ty_width tys len idx ⦃ fun _ => True ⦄ := by
  obtain ⟨_, h⟩ := BitMachine.ty_width_total tys len idx
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[step] private theorem bits_fit_spec (len : Std.Usize) (e : Std.U32) :
    jets.bits_fit len e ⦃ fun _ => True ⦄ := by
  obtain ⟨_, h⟩ := Jets.bits_fit_total len e
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[step] private theorem exec_step_spec (env : bit_machine.Environment)
    (tys : Slice types.TyEntry) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (witness_bits word_bits cells : Slice Std.U8)
    (rf wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep)
    (regs : bit_machine.Regs) (step : bit_machine.CallStep) :
    bit_machine.exec_step env tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs regs step ⦃ fun _ => True ⦄ := by
  obtain ⟨_, _, _, _, _, _, h⟩ := BitMachine.exec_step_total env tys ty_len nodes roots node_len
    witness_bits word_bits cells rf wf cs regs step
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[step] private theorem checked_spec (a b : Std.U32) :
    core.num.U32.checked_add a b ⦃ fun _ => True ⦄ := by
  obtain ⟨_, h, _⟩ := u32_checked_add_spec a b
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[step] theorem record_visit_total
    (nodes : Slice node.Node) (idx : Std.U32) (cells : Slice Std.U8)
    (reads : Slice bit_machine.Frame) (len : Std.U32) (mask : Slice Std.U8) :
    bit_machine.record_visit nodes idx cells reads len mask ⦃ fun _ => True ⦄ := by
  unfold bit_machine.record_visit
  wire_steps

@[step] theorem run_tracked_loop_total (env : bit_machine.Environment)
    (tys : Slice types.TyEntry) (ty_len : Std.Usize) (nodes : Slice node.Node)
    (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (witness_bits : Slice Std.U8) (word_bits : Slice Std.U8)
    (cells : Slice Std.U8) (read_frames : Slice bit_machine.Frame)
    (write_frames : Slice bit_machine.Frame)
    (call_stack : Slice bit_machine.CallStep) (visit_mask : Slice Std.U8)
    (regs : bit_machine.Regs) (remaining : Std.U32) :
    bit_machine.run_tracked_loop env tys ty_len nodes roots node_len witness_bits word_bits cells read_frames write_frames call_stack visit_mask regs remaining ⦃ fun _ => True ⦄ := by
  unfold bit_machine.run_tracked_loop
  apply loop.spec_decr_nat (measure := fun (_, _, _, _, _, _, n) => n.val) (inv := fun _ => True)
  · rintro ⟨cells, read_frames, write_frames, call_stack, visit_mask, regs, remaining⟩ _
    unfold bit_machine.run_tracked_loop.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem run_tracked_total (env : bit_machine.Environment)
    (tys : Slice types.TyEntry) (ty_len : Std.Usize) (nodes : Slice node.Node)
    (roots : Slice node.NodeRoots) (node_len : Std.Usize) (root_idx : Std.U32)
    (witness_bits : Slice Std.U8) (word_bits : Slice Std.U8)
    (cells : Slice Std.U8) (read_frames : Slice bit_machine.Frame)
    (write_frames : Slice bit_machine.Frame)
    (call_stack : Slice bit_machine.CallStep) (max_steps : Std.U32)
    (visit_mask : Slice Std.U8) :
    bit_machine.run_tracked env tys ty_len nodes roots node_len root_idx witness_bits word_bits cells read_frames write_frames call_stack max_steps visit_mask ⦃ fun _ => True ⦄ := by
  unfold bit_machine.run_tracked
  wire_steps
  all_goals casesm core.option.Option _ <;> wire_steps

@[step] theorem exec_into_tracked_total
    (tys : Slice types.TyEntry) (ty_len : Std.Usize) (nodes : Slice node.Node)
    (roots : Slice node.NodeRoots) (node_len : Std.Usize) (root_idx : Std.U32)
    (witness_bits : Slice Std.U8) (word_bits : Slice Std.U8)
    (cells : Slice Std.U8) (read_frames : Slice bit_machine.Frame)
    (write_frames : Slice bit_machine.Frame)
    (call_stack : Slice bit_machine.CallStep) (max_steps : Std.U32)
    (visit_mask : Slice Std.U8) :
    bit_machine.exec_into_tracked tys ty_len nodes roots node_len root_idx witness_bits word_bits cells read_frames write_frames call_stack max_steps visit_mask ⦃ fun _ => True ⦄ := by
  unfold bit_machine.exec_into_tracked
  wire_steps

@[step] theorem exec_into_bitcoin_tracked_total
    (tys : Slice types.TyEntry) (ty_len : Std.Usize) (nodes : Slice node.Node)
    (roots : Slice node.NodeRoots) (node_len : Std.Usize) (root_idx : Std.U32)
    (witness_bits : Slice Std.U8) (word_bits : Slice Std.U8)
    (cells : Slice Std.U8) (read_frames : Slice bit_machine.Frame)
    (write_frames : Slice bit_machine.Frame)
    (call_stack : Slice bit_machine.CallStep) (max_steps : Std.U32)
    (visit_mask : Slice Std.U8) (bitcoin : jets.bitcoin.BitcoinRun) :
    bit_machine.exec_into_bitcoin_tracked tys ty_len nodes roots node_len root_idx witness_bits word_bits cells read_frames write_frames call_stack max_steps visit_mask bitcoin ⦃ fun _ => True ⦄ := by
  unfold bit_machine.exec_into_bitcoin_tracked
  wire_steps

@[step] theorem exec_into_elements_tracked_total
    (tys : Slice types.TyEntry) (ty_len : Std.Usize) (nodes : Slice node.Node)
    (roots : Slice node.NodeRoots) (node_len : Std.Usize) (root_idx : Std.U32)
    (witness_bits : Slice Std.U8) (word_bits : Slice Std.U8)
    (cells : Slice Std.U8) (read_frames : Slice bit_machine.Frame)
    (write_frames : Slice bit_machine.Frame)
    (call_stack : Slice bit_machine.CallStep) (max_steps : Std.U32)
    (visit_mask : Slice Std.U8) (elements : jets.elements.ElementsRun) :
    bit_machine.exec_into_elements_tracked tys ty_len nodes roots node_len root_idx witness_bits word_bits cells read_frames write_frames call_stack max_steps visit_mask elements ⦃ fun _ => True ⦄ := by
  unfold bit_machine.exec_into_elements_tracked
  wire_steps

end SimplicityCore.Verification.BitMachine
