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
wire_loop difference_loop_total a b c => prune.difference_loop prune.difference_loop.body
  | (fun n => n.val) then exact digest_index _ _
wire_total difference_total a b => prune.difference
wire_total zero_total a b => prune.zero by
  unfold prune.zero; wire_steps
  exact digest_index _ _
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
wire_loop prune_wire_dag_into_loop0_total a b => prune.prune_wire_dag_into_loop0 prune.prune_wire_dag_into_loop0.body
  | (fun (_, n) => n.val)
wire_loop prune_wire_dag_into_loop1_total a b c d e f g h i j k l m n =>
  prune.prune_wire_dag_into_loop1 prune.prune_wire_dag_into_loop1.body
  | (fun (_, _, _, _, _, _, _, _, n) => n.val)
wire_total prune_wire_dag_into_total a b c d e f g h i j k => prune.prune_wire_dag_into
wire_loop empty_shape_loop0_total a b c => prune.empty_shape_loop0 prune.empty_shape_loop0.body | (fun (_, n) => n.val)
wire_loop empty_shape_loop1_total a b c d e f g h i j k => prune.empty_shape_loop1 prune.empty_shape_loop1.body
  | (fun (_, _, _, _, _, n) => n.val)
wire_total empty_shape_total a b c d e f => prune.empty_shape
wire_loop project_loop_total a b c d e f g h i j k l => prune.project_loop prune.project_loop.body
  | (fun (_, _, _, _, _, n, _, _, _) => n.val)
wire_total project_total a b c d e f g h i j => prune.project
wire_total project_witness_value_into_total a b c d e f g h i => prune.project_witness_value_into
wire_loop witnesses_loop_total a b c d e f g h i j k => prune.witnesses_loop prune.witnesses_loop.body | (fun (_, _, _, n) => n.val)
wire_total witnesses_total a b c d e f g h i => prune.witnesses
wire_loop fill_loop_total a b c => prune.fill_loop prune.fill_loop.body | (fun (_, n) => n.val)
wire_total fill_total a b => prune.fill
wire_total Run.Insts.CoreCloneClone.clone_total a => prune.Run.Insts.CoreCloneClone.clone
wire_total profile_total env => prune.profile by induction env <;> unfold prune.profile <;> wire_steps
wire_total decode_total p prof net wire hidden map => prune.decode by induction prof <;> unfold prune.decode <;> wire_steps
wire_total run_total env a b c d e f g h i j k l m => prune.run by induction env <;> unfold prune.run <;> wire_steps
wire_total bytes_total a => prune.bytes
wire_total Pruned.Insts.CoreCloneClone.clone_total a => prune.Pruned.Insts.CoreCloneClone.clone
wire_total rebuild_total a b c d e f g h i j k l m n o p q r s t => prune.rebuild
wire_total strict_total p w prof net a b c d e f g h i j k => prune.strict by
  induction prof <;> unfold prune.strict <;> wire_steps
wire_total prune_program_into_total a b c d e f g h i j k l m n o p q r s t u v w x y z a1 b1 =>
  prune.prune_program_into by
  unfold prune.prune_program_into; wire_steps
  all_goals (apply prefix_total; assumption)
wire_total prune_core_program_into_total a b c d e f g h i j k l m n o p q r s t u v w x y z a1 b1 =>
  prune.prune_core_program_into
wire_total prune_bitcoin_program_into_total a b c d e f g h i j k l m n o p q r s t u v w x y z a1 =>
  prune.prune_bitcoin_program_into
wire_total prune_elements_program_into_total a b c d e f g h i j k l m n o p q r s t u v w x y z a1 =>
  prune.prune_elements_program_into

export SimplicityCore.Verification.Common (guard_passed)

private theorem split_lt (x : Std.U32) (d : Std.U8) (h : x.val < 32) {k : Std.U32}
    (run : (do
      let p ← core.num.U32.wrapping_mul x 8#u32
      let n ← codec.log2 (UScalar.cast .U32 d)
      core.num.U32.wrapping_add p (n ^^^ 7#u32)) = ok k) :
    k.val < 256 := by
  have hd : (UScalar.cast .U32 d).val < 256 := by rw [U8.cast_U32_val_eq]; exact d.hBounds
  have hlog : (UScalar.cast .U32 d).val.log2 < 8 :=
    if he : (UScalar.cast .U32 d).val = 0 then by simp [he] else (Nat.log2_lt he).2 hd
  have hy := (by decide +kernel : ∀ i : Fin 8, (u32 i.val ^^^ 7#u32).val < 8) ⟨_, hlog⟩
  rw [show core.num.U32.wrapping_mul x 8#u32 = ok ⟨x.bv * (8#u32).bv⟩ from rfl, bind_tc_ok,
    log2_refines, bind_tc_ok, u32_wrap_add] at run
  cases run
  change ((x.bv * (8#u32).bv) + (u32 (UScalar.cast .U32 d).val.log2 ^^^ 7#u32).bv).toNat < 256
  rw [BitVec.toNat_add, BitVec.toNat_mul, UScalar.bv_toNat, UScalar.bv_toNat, UScalar.bv_toNat]
  dsimp only at hy
  change ((x.val * 8) % 2^32 + _) % 2^32 < 256; omega

private theorem suffix {a b : Digest} (n : Std.U32) (hn : n.val ≤ 32)
    (run : prune.difference_loop a b n = ok 256#u32) :
    ∀ j (hj : j < 32), 32 - n.val ≤ j →
      a.val[j]'(hj.trans_eq a.property.symm) = b.val[j]'(hj.trans_eq b.property.symm) := by
  induction n using WellFounded.induction (measure (fun x : Std.U32 => x.val)).wf with
  | h n ih =>
    intro j hj lo
    have pos : n > 0#u32 := by change 0 < n.val; omega
    obtain ⟨k, hk, vk⟩ := u32_sub_ok (x := n) (y := 1#u32) pos; change k.val = n.val - 1 at vk
    let x := u32 ((31#u32).val - k.val)
    have vx : x.val = 32 - n.val := by
      change (u32 (31 - k.val)).val = _
      rw [val32 (by omega)]; omega
    have hx : x.val < 32 := by omega
    let i := UScalar.cast .Usize x; have vi : i.val = x.val := U32.cast_Usize_val_eq _
    have hi : i.val < (32#usize).val := by change i.val < 32; omega
    rw [prune.difference_loop, loop.eq_1] at run
    simp only [prune.difference_loop.body.eq_def a b n, pos, ↓reduceIte, hk, bind_tc_ok,
      sub32 (show k.val ≤ (31#u32).val by change k.val ≤ 31; omega), lift] at run
    rw [and31 hx, array_index_eq a i hi, bind_tc_ok, array_index_eq b i hi, bind_tc_ok] at run
    let d := a.val[i.val]'(hi.trans_eq a.property.symm) ^^^ b.val[i.val]'(hi.trans_eq b.property.symm)
    by_cases hd : d != 0#u8
    · rw [if_pos hd] at run
      simp only [show core.num.U32.wrapping_mul x 8#u32 = ok ⟨x.bv * (8#u32).bv⟩ from rfl,
        bind_tc_ok, log2_refines, u32_wrap_add] at run
      have bound := split_lt x d hx (k := 256#u32) (by
        rw [show core.num.U32.wrapping_mul x 8#u32 = ok ⟨x.bv * (8#u32).bv⟩ from rfl,
          bind_tc_ok, log2_refines, bind_tc_ok, u32_wrap_add]
        exact run)
      exact (Nat.lt_irrefl 256 bound).elim
    rw [if_neg hd] at run; by_cases eq : j = i.val
    · subst j; simp only [d, bne_iff_ne, not_not, u8_eq_iff] at hd
      exact (u8_eq_iff _ _).2 (BitVec.xor_eq_zero_iff.mp hd)
    exact ih k (show k.val < n.val by omega) (by omega) run j hj (by omega)

theorem difference_eq {a b : Digest} (h : prune.difference a b = ok 256#u32) : a = b :=
  Subtype.ext (List.ext_getElem (by rw [a.property, b.property]) fun j hj _ => by
    rw [a.property] at hj; exact suffix 32#u32 (by decide) h j hj (Nat.zero_le _))

end SimplicityCore.Verification.Prune
