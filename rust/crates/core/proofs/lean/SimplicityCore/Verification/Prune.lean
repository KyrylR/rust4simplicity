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

@[step] theorem LEAF_total : prune.LEAF ⦃ fun _ => True ⦄ := by
  unfold prune.LEAF
  exact WP.exists_imp_spec ⟨2147483648#u32, rfl, trivial⟩

private theorem digest_index (a : Array Std.U8 32#usize) (i : Std.U32) :
    (UScalar.cast .Usize (i &&& 31#u32)).val < a.length := by
  rw [U32.cast_Usize_val_eq]
  change (i &&& 31#u32).val < a.val.length
  rw [a.property]
  exact Nat.lt_of_le_of_lt (masked_lt _ _) (by decide)

-- The encoded byte buffers and the canonical wire prefix can be larger
-- than the published lengths. The Rust checks precede all four borrows.
private theorem prefix_total {α : Type} (s : Slice α) (n : Std.Usize)
    (h : ¬ n > Slice.len s) :
    core.Slice.Insts.CoreOpsIndexIndex.index
      (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice α)
      s { «end» := n } ⦃ fun _ => True ⦄ := by
  have hn : n ≤ Slice.len s := le_of_not_gt h
  have hs : (0#usize).val ≤ n.val ∧ n.val ≤ s.length := by
    rw [← Slice.len_val]
    exact ⟨Nat.zero_le _, hn⟩
  simp only [core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice, bind_tc_ok,
    hn, ↓reduceIte, Slice.subslice, hs, true_and, WP.spec_ok]

@[step] theorem PruneError.Insts.CoreCloneClone.clone_total
    (self : prune.PruneError) :
    prune.PruneError.Insts.CoreCloneClone.clone self ⦃ fun _ => True ⦄ := by
  unfold prune.PruneError.Insts.CoreCloneClone.clone
  wire_steps

@[step] theorem Key.Insts.CoreCloneClone.clone_total
    (self : prune.Key) :
    prune.Key.Insts.CoreCloneClone.clone self ⦃ fun _ => True ⦄ := by
  unfold prune.Key.Insts.CoreCloneClone.clone
  wire_steps

@[step] theorem difference_loop_total
    (a : Array Std.U8 32#usize) (b : Array Std.U8 32#usize) (left : Std.U32) :
    prune.difference_loop a b left ⦃ fun _ => True ⦄ := by
  unfold prune.difference_loop
  apply loop.spec_decr_nat (measure := fun n => n.val) (inv := fun _ => True)
  · rintro left _
    unfold prune.difference_loop.body
    wire_steps
    exact digest_index _ _
  · trivial

@[step] theorem difference_total
    (a : Array Std.U8 32#usize) (b : Array Std.U8 32#usize) :
    prune.difference a b ⦃ fun _ => True ⦄ := by
  unfold prune.difference
  wire_steps

@[step] theorem zero_total
    (key : Array Std.U8 32#usize) (bit : Std.U32) :
    prune.zero key bit ⦃ fun _ => True ⦄ := by
  unfold prune.zero
  wire_steps
  exact digest_index _ _

@[step] theorem descend_loop_total
    (keys : Slice prune.Key) (key : Array Std.U8 32#usize) (stop : Std.U32)
    (edge : Std.U32) (parent : Std.U32) (left : Std.U32) :
    prune.descend_loop keys key stop edge parent left ⦃ fun _ => True ⦄ := by
  unfold prune.descend_loop
  apply loop.spec_decr_nat (measure := fun (_, _, n) => n.val) (inv := fun _ => True)
  · rintro ⟨edge, parent, left⟩ _
    unfold prune.descend_loop.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem descend_total
    (keys : Slice prune.Key) (root : Std.U32) (key : Array Std.U8 32#usize)
    (stop : Std.U32) :
    prune.descend keys root key stop ⦃ fun _ => True ⦄ := by
  unfold prune.descend
  wire_steps

@[step] theorem intern_total
    (keys : Slice prune.Key) (root : Std.U32) (digest : Array Std.U8 32#usize)
    (value : Std.U32) :
    prune.intern keys root digest value ⦃ fun _ => True ⦄ := by
  unfold prune.intern
  wire_steps

@[step] theorem index_total
    (map : Slice Std.U32) (i : Std.U32) :
    prune.index map i ⦃ fun _ => True ⦄ := by
  unfold prune.index
  wire_steps

@[step] theorem share_row_total
    (wire : Slice codec.WireNode) (map : Slice Std.U32) (nodes : Slice node.Node)
    (roots : Slice node.NodeRoots) (first : Slice Std.U32)
    (keys : Slice prune.Key) (root : Std.U32) (i : Std.U32) :
    prune.share_row wire map nodes roots first keys root i ⦃ fun _ => True ⦄ := by
  unfold prune.share_row
  wire_steps

@[step] theorem share_loop_total
    (wire : Slice codec.WireNode) (count : Std.U32) (map : Slice Std.U32)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (first : Slice Std.U32) (keys : Slice prune.Key) (require_unique : Bool)
    (root : Std.U32) (left : Std.U32)
    (result : core.result.Result Std.U32 prune.PruneError) :
    prune.share_loop wire count map nodes roots first keys require_unique root left result ⦃ fun _ => True ⦄ := by
  unfold prune.share_loop
  apply loop.spec_decr_nat (measure := fun (_, _, _, _, _, _, n, _) => n.val) (inv := fun _ => True)
  · rintro ⟨wire, nodes, first, keys, require_unique, root, left, result⟩ _
    unfold prune.share_loop.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem share_total
    (wire : Slice codec.WireNode) (count : Std.U32) (map : Slice Std.U32)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (first : Slice Std.U32) (keys : Slice prune.Key) (require_unique : Bool) :
    prune.share wire count map nodes roots first keys require_unique ⦃ fun _ => True ⦄ := by
  unfold prune.share
  wire_steps

@[step] theorem Pending.Insts.CoreCloneClone.clone_total
    (self : prune.Pending) :
    prune.Pending.Insts.CoreCloneClone.clone self ⦃ fun _ => True ⦄ := by
  unfold prune.Pending.Insts.CoreCloneClone.clone
  wire_steps

@[step] theorem digest_total
    (n : codec.WireNode) (i : Std.U32) (hidden : Slice (Array Std.U8 32#usize))
    (map : Slice Std.U32) (roots : Slice node.NodeRoots) :
    prune.digest n i hidden map roots ⦃ fun _ => True ⦄ := by
  unfold prune.digest
  wire_steps

@[step] theorem hide_total
    (wire : Slice codec.WireNode) (map : Slice Std.U32) (mask : Slice Std.U8)
    (i : Std.U32) (edge : Std.U32) :
    prune.hide wire map mask i edge ⦃ fun _ => True ⦄ := by
  unfold prune.hide
  wire_steps

@[step] theorem commitment_total
    (n : codec.WireNode) (original : Array Std.U8 32#usize)
    (cmrs : Slice (Array Std.U8 32#usize)) :
    prune.commitment n original cmrs ⦃ fun _ => True ⦄ := by
  unfold prune.commitment
  wire_steps

@[step] theorem emit_total
    (out : Slice codec.WireNode) (cmrs : Slice (Array Std.U8 32#usize))
    (count : Std.U32) (n : codec.WireNode) (cmr : Array Std.U8 32#usize) :
    prune.emit out cmrs count n cmr ⦃ fun _ => True ⦄ := by
  unfold prune.emit
  wire_steps

@[step] theorem emit_hidden_total
    (keys : Slice prune.Key) (root : Std.U32) (out : Slice codec.WireNode)
    (cmrs : Slice (Array Std.U8 32#usize)) (count : Std.U32)
    (cmr : Array Std.U8 32#usize) :
    prune.emit_hidden keys root out cmrs count cmr ⦃ fun _ => True ⦄ := by
  unfold prune.emit_hidden
  wire_steps

@[step] theorem walk_total
    (wire : Slice codec.WireNode) (hidden : Slice (Array Std.U8 32#usize))
    (map : Slice Std.U32) (roots : Slice node.NodeRoots) (mask : Slice Std.U8)
    (stack : Slice prune.Pending) (sp : Std.U32) (old_to_new : Slice Std.U32)
    (keys : Slice prune.Key) (root : Std.U32) (out : Slice codec.WireNode)
    (cmrs : Slice (Array Std.U8 32#usize)) (count : Std.U32) :
    prune.walk wire hidden map roots mask stack sp old_to_new keys root out cmrs count ⦃ fun _ => True ⦄ := by
  unfold prune.walk
  wire_steps

@[step] theorem prune_wire_dag_into_loop0_total
    (old_to_new : Slice Std.U32) (left : Std.U32) :
    prune.prune_wire_dag_into_loop0 old_to_new left ⦃ fun _ => True ⦄ := by
  unfold prune.prune_wire_dag_into_loop0
  apply loop.spec_decr_nat (measure := fun (_, n) => n.val) (inv := fun _ => True)
  · rintro ⟨old_to_new, left⟩ _
    unfold prune.prune_wire_dag_into_loop0.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem prune_wire_dag_into_loop1_total
    (wire : Slice codec.WireNode) (hidden : Slice (Array Std.U8 32#usize))
    (map : Slice Std.U32) (roots : Slice node.NodeRoots)
    (visit_mask : Slice Std.U8) (stack : Slice prune.Pending)
    (old_to_new : Slice Std.U32) (keys : Slice prune.Key)
    (out : Slice codec.WireNode) (cmrs : Slice (Array Std.U8 32#usize))
    (sp : Std.U32) (root : Std.U32) (count : Std.U32) (fuel : Std.U32) :
    prune.prune_wire_dag_into_loop1 wire hidden map roots visit_mask stack old_to_new keys out cmrs sp root count fuel ⦃ fun _ => True ⦄ := by
  unfold prune.prune_wire_dag_into_loop1
  apply loop.spec_decr_nat (measure := fun (_, _, _, _, _, _, _, _, n) => n.val) (inv := fun _ => True)
  · rintro ⟨stack, old_to_new, keys, out, cmrs, sp, root, count, fuel⟩ _
    unfold prune.prune_wire_dag_into_loop1.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem prune_wire_dag_into_total
    (wire : Slice codec.WireNode) (root_idx : Std.U32)
    (hidden : Slice (Array Std.U8 32#usize)) (map : Slice Std.U32)
    (roots : Slice node.NodeRoots) (visit_mask : Slice Std.U8)
    (stack : Slice prune.Pending) (old_to_new : Slice Std.U32)
    (keys : Slice prune.Key) (out : Slice codec.WireNode)
    (cmrs : Slice (Array Std.U8 32#usize)) :
    prune.prune_wire_dag_into wire root_idx hidden map roots visit_mask stack old_to_new keys out cmrs ⦃ fun _ => True ⦄ := by
  unfold prune.prune_wire_dag_into
  wire_steps

@[step] theorem empty_shape_loop0_total
    (stack : Slice Std.U32) (base : Std.U32) (left : Std.U64) :
    prune.empty_shape_loop0 stack base left ⦃ fun _ => True ⦄ := by
  unfold prune.empty_shape_loop0
  apply loop.spec_decr_nat (measure := fun (_, n) => n.val) (inv := fun _ => True)
  · rintro ⟨stack, left⟩ _
    unfold prune.empty_shape_loop0.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem empty_shape_loop1_total
    (old : Slice types.TyEntry) (new : Slice types.TyEntry)
    (stack : Slice Std.U32) (base : Std.U32) (columns : Std.U64)
    («end» : Std.U64) (dense : Bool) (a : Std.U32) (b : Std.U32)
    (parent : Std.U32) (steps : Std.U64) :
    prune.empty_shape_loop1 old new stack base columns «end» dense a b parent steps ⦃ fun _ => True ⦄ := by
  unfold prune.empty_shape_loop1
  apply loop.spec_decr_nat (measure := fun (_, _, _, _, _, n) => n.val) (inv := fun _ => True)
  · rintro ⟨stack, dense, a, b, parent, steps⟩ _
    unfold prune.empty_shape_loop1.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem empty_shape_total
    (old : Slice types.TyEntry) (start : Std.U32) (new : Slice types.TyEntry)
    (target : Std.U32) (stack : Slice Std.U32) (base : Std.U32) :
    prune.empty_shape old start new target stack base ⦃ fun _ => True ⦄ := by
  unfold prune.empty_shape
  wire_steps

@[step] theorem project_loop_total
    (old : Slice types.TyEntry) (new : Slice types.TyEntry) (padded : Bool)
    (reader : codec.BitReader) (data : Slice Std.U8) (writer : codec.BitWriter)
    (out : Slice Std.U8) (stack : Slice Std.U32) (steps : Std.U64) (sp : Std.U32)
    (a : Std.U32) (b : Std.U32) :
    prune.project_loop old new padded reader data writer out stack steps sp a b ⦃ fun _ => True ⦄ := by
  unfold prune.project_loop
  apply loop.spec_decr_nat (measure := fun (_, _, _, _, _, n, _, _, _) => n.val) (inv := fun _ => True)
  · rintro ⟨padded, reader, writer, out, stack, steps, sp, a, b⟩ _
    unfold prune.project_loop.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem project_total
    (old : Slice types.TyEntry) (old_ty : Std.U32) (new : Slice types.TyEntry)
    (new_ty : Std.U32) (padded : Bool) (reader : codec.BitReader)
    (data : Slice Std.U8) (writer : codec.BitWriter) (out : Slice Std.U8)
    (stack : Slice Std.U32) :
    prune.project old old_ty new new_ty padded reader data writer out stack ⦃ fun _ => True ⦄ := by
  unfold prune.project
  wire_steps

@[step] theorem project_witness_value_into_total
    (old : Slice types.TyEntry) (old_ty : Std.U32) (new : Slice types.TyEntry)
    (new_ty : Std.U32) (reader : codec.BitReader) (compact : Slice Std.U8)
    (writer : codec.BitWriter) (out : Slice Std.U8) (stack : Slice Std.U32) :
    prune.project_witness_value_into old old_ty new new_ty reader compact writer out stack ⦃ fun _ => True ⦄ := by
  unfold prune.project_witness_value_into
  wire_steps

@[step] theorem witnesses_loop_total
    (wire : Slice codec.WireNode) (count : Std.U32) (vars : Slice infer.Var)
    (old : Slice types.TyEntry) (nodes : Slice node.Node) (padded : Slice Std.U8)
    (new : Slice types.TyEntry) (work : Slice Std.U32) (out : Slice Std.U8)
    (w : codec.BitWriter) (left : Std.U32) :
    prune.witnesses_loop wire count vars old nodes padded new work out w left ⦃ fun _ => True ⦄ := by
  unfold prune.witnesses_loop
  apply loop.spec_decr_nat (measure := fun (_, _, _, n) => n.val) (inv := fun _ => True)
  · rintro ⟨work, out, w, left⟩ _
    unfold prune.witnesses_loop.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem witnesses_total
    (wire : Slice codec.WireNode) (count : Std.U32) (vars : Slice infer.Var)
    (old : Slice types.TyEntry) (nodes : Slice node.Node) (padded : Slice Std.U8)
    (new : Slice types.TyEntry) (work : Slice Std.U32) (out : Slice Std.U8) :
    prune.witnesses wire count vars old nodes padded new work out ⦃ fun _ => True ⦄ := by
  unfold prune.witnesses
  wire_steps

@[step] theorem fill_loop_total
    (mask : Slice Std.U8) (value : Std.U8) (left : Std.Usize) :
    prune.fill_loop mask value left ⦃ fun _ => True ⦄ := by
  unfold prune.fill_loop
  apply loop.spec_decr_nat (measure := fun (_, n) => n.val) (inv := fun _ => True)
  · rintro ⟨mask, left⟩ _
    unfold prune.fill_loop.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem fill_total
    (mask : Slice Std.U8) (value : Std.U8) :
    prune.fill mask value ⦃ fun _ => True ⦄ := by
  unfold prune.fill
  wire_steps

@[step] theorem run_total
    (len : infer.Lengths) (root : Std.U32) (tys : Slice types.TyEntry)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (padded : Slice Std.U8) (program : Slice Std.U8) (cells : Slice Std.U8)
    (reads : Slice bit_machine.Frame) (writes : Slice bit_machine.Frame)
    (calls : Slice bit_machine.CallStep) (fuel : Std.U32) (mask : Slice Std.U8) :
    prune.run len root tys nodes roots padded program cells reads writes calls fuel mask ⦃ fun _ => True ⦄ := by
  unfold prune.run
  wire_steps

@[step] theorem bytes_total
    (bits : Std.U64) :
    prune.bytes bits ⦃ fun _ => True ⦄ := by
  unfold prune.bytes
  wire_steps

@[step] theorem Pruned.Insts.CoreCloneClone.clone_total
    (self : prune.Pruned) :
    prune.Pruned.Insts.CoreCloneClone.clone self ⦃ fun _ => True ⦄ := by
  unfold prune.Pruned.Insts.CoreCloneClone.clone
  wire_steps

@[step] theorem rebuild_total
    (wire : Slice codec.WireNode) (count : Std.U32)
    (hidden : Slice (Array Std.U8 32#usize)) (program : Slice Std.U8)
    (compact : Slice Std.U8) (network : Slice (Array Std.U8 32#usize))
    (vars : Slice infer.Var) (work : Slice Std.U32) (tree : Slice infer.Branch)
    (map : Slice Std.U32) (tys : Slice types.TyEntry)
    (tmrs : Slice (Array Std.U8 32#usize)) (nodes : Slice node.Node)
    (roots : Slice node.NodeRoots) (padded : Slice Std.U8)
    (keys : Slice prune.Key) (stack : Slice prune.Pending) (mask : Slice Std.U8)
    (out : Slice codec.WireNode) (cmrs : Slice (Array Std.U8 32#usize)) :
    prune.rebuild wire count hidden program compact network vars work tree map tys tmrs nodes roots padded keys stack mask out cmrs ⦃ fun _ => True ⦄ := by
  unfold prune.rebuild
  wire_steps

@[step] theorem prune_core_program_into_total
    (program : Slice Std.U8) (compact : Slice Std.U8) (leading_zero : Bool)
    (network : Slice (Array Std.U8 32#usize)) (wire : Slice codec.WireNode)
    (hidden : Slice (Array Std.U8 32#usize)) (vars : Slice infer.Var)
    (work : Slice Std.U32) (tree : Slice infer.Branch) (map : Slice Std.U32)
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (padded : Slice Std.U8) (cells : Slice Std.U8)
    (reads : Slice bit_machine.Frame) (writes : Slice bit_machine.Frame)
    (calls : Slice bit_machine.CallStep) (fuel : Std.U32) (mask : Slice Std.U8)
    (keys : Slice prune.Key) (stack : Slice prune.Pending)
    (retained : Slice codec.WireNode) (cmrs : Slice (Array Std.U8 32#usize))
    (fresh : Slice types.TyEntry) (program_out : Slice Std.U8)
    (witness_out : Slice Std.U8) :
    prune.prune_core_program_into program compact leading_zero network wire hidden vars work tree map tys tmrs nodes roots padded cells reads writes calls fuel mask keys stack retained cmrs fresh program_out witness_out ⦃ fun _ => True ⦄ := by
  unfold prune.prune_core_program_into
  wire_steps
  all_goals apply prefix_total; assumption

end SimplicityCore.Verification.Prune
