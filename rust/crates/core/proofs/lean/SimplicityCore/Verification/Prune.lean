/- Totality of representative selection, traversal, projection and replay. -/
import SimplicityCore.Verification.Admission
import SimplicityCore.Verification.Infer

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common
open SimplicityCore.Verification.Codec
open SimplicityCore.Verification
open simplicity_core

namespace SimplicityCore.Verification.Prune

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

wire_total LEAF_total => prune.LEAF

private theorem digest_index (a : Array Std.U8 32#usize) (i : Std.U32) :
    (UScalar.cast .Usize (i &&& 31#u32)).val < a.length := by
  rw [U32.cast_Usize_val_eq]; change (i &&& 31#u32).val < a.val.length
  rw [a.property]; exact Nat.lt_of_le_of_lt (masked_lt _ _) (by decide)

private theorem prefix_total {α : Type} (s : Slice α) (n : Std.Usize) (h : ¬ n > Slice.len s) :
    core.Slice.Insts.CoreOpsIndexIndex.index
      (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice α)
      s { «end» := n } ⦃ fun _ => True ⦄ := by
  have hn : n ≤ Slice.len s := le_of_not_gt h
  have hs : (0#usize).val ≤ n.val ∧ n.val ≤ s.length := by rw [← Slice.len_val]; exact ⟨Nat.zero_le _, hn⟩
  simp only [core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice, bind_tc_ok,
    hn, ↓reduceIte, Slice.subslice, hs, true_and, WP.spec_ok]

wire_total PruneError.Insts.CoreCloneClone.clone_total a => prune.PruneError.Insts.CoreCloneClone.clone
wire_total Key.Insts.CoreCloneClone.clone_total a => prune.Key.Insts.CoreCloneClone.clone
wire_loop difference_loop_total a b c => prune.difference_loop prune.difference_loop.body | (fun n => n.val) then exact digest_index _ _
wire_total difference_total a b => prune.difference
wire_total zero_total a b => prune.zero by unfold prune.zero; wire_steps; exact digest_index _ _
wire_loop descend_loop_total a b c d e f => prune.descend_loop prune.descend_loop.body | (fun (_, _, n) => n.val)
wire_total descend_total a b c d => prune.descend
wire_total intern_total a b c d => prune.intern
wire_total index_total a b => prune.index
wire_total share_row_total a b c d e f g h => prune.share_row
wire_loop share_loop_total a b c d e f g h i j => prune.share_loop prune.share_loop.body | (fun (_, _, _, _, _, n, _) => n.val)
wire_total share_total a b c d e f g => prune.share
wire_total Pending.Insts.CoreCloneClone.clone_total a => prune.Pending.Insts.CoreCloneClone.clone
wire_total digest_total a b c d e => prune.digest
wire_total hide_total a b c d e => prune.hide
wire_total commitment_total a b c => prune.commitment
wire_total emit_total a b c d e => prune.emit
wire_total emit_hidden_total a b c d e f => prune.emit_hidden
wire_total walk_total a b c d e f g h i j k l m => prune.walk
wire_loop prune_wire_dag_into_loop0_total a b => prune.prune_wire_dag_into_loop0 prune.prune_wire_dag_into_loop0.body | (fun (_, n) => n.val)
wire_loop prune_wire_dag_into_loop1_total a b c d e f g h i j k l m n => prune.prune_wire_dag_into_loop1 prune.prune_wire_dag_into_loop1.body | (fun (_, _, _, _, _, _, _, _, n) => n.val)
wire_total prune_wire_dag_into_total a b c d e f g h i j k => prune.prune_wire_dag_into
wire_loop empty_shape_loop0_total a b c => prune.empty_shape_loop0 prune.empty_shape_loop0.body | (fun (_, n) => n.val)
wire_loop empty_shape_loop1_total a b c d e f g h i j k => prune.empty_shape_loop1 prune.empty_shape_loop1.body | (fun (_, _, _, _, _, n) => n.val)
wire_total empty_shape_total a b c d e f => prune.empty_shape
wire_loop project_loop_total a b c d e f g h i j k l => prune.project_loop prune.project_loop.body | (fun (_, _, _, _, _, n, _, _, _) => n.val)
wire_total project_total a b c d e f g h i j => prune.project
wire_total project_witness_value_into_total a b c d e f g h i => prune.project_witness_value_into
wire_loop witnesses_loop_total a b c d e f g h i j k => prune.witnesses_loop prune.witnesses_loop.body | (fun (_, _, _, n) => n.val)
wire_total witnesses_total a b c d e f g h i => prune.witnesses
wire_loop fill_loop_total a b c => prune.fill_loop prune.fill_loop.body | (fun (_, n) => n.val)
wire_total fill_total a b => prune.fill
wire_total run_total a b c d e f g h i j k l m => prune.run
wire_total bytes_total a => prune.bytes
wire_total Pruned.Insts.CoreCloneClone.clone_total a => prune.Pruned.Insts.CoreCloneClone.clone
wire_total rebuild_total a b c d e f g h i j k l m n o p q r s t => prune.rebuild
wire_total prune_core_program_into_total a b c d e f g h i j k l m n o p q r s t u v w x y z a1 b1 => prune.prune_core_program_into by
  unfold prune.prune_core_program_into; wire_steps; all_goals (apply prefix_total; assumption)

end SimplicityCore.Verification.Prune
