import SimplicityCore.Spec.Admission

import SimplicityCore.Verification.Admission
import SimplicityCore.Verification.CodecWord

/-! Consensus checks for resource bounds, execution budgets and branch coverage. -/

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

open Simplicity.Admission Analysis

/-! ### Abstraction maps and specifications -/

def extra (e : admission.Extra) : Extra := ⟨e.off.val, e.on.val⟩
def bounds (b : admission.Bounds) : Bounds := ⟨extra b.cells, extra b.uwords, extra b.frames, b.cost.val⟩
def summary (t : admission.Totals) : Totals := ⟨t.cells.val, t.uwords.val, t.frames.val, t.cost.val⟩

def shape (op : Std.U32) : Shape :=
  match decide (op = node.OP_PAIR), decide (op = node.OP_COMP), decide (op = node.OP_DISCONNECT) with
  | true, _, _ => .pair
  | _, true, _ => .comp
  | _, _, true => .disconnect
  | _, _, _ => .other

def decision : Option Rejection → core.result.Result Unit admission.AdmissionError
  | none => .Ok ()
  | some .execMemory => .Err .ExecMemory
  | some .execBudget => .Err .ExecBudget
  | some .overweight => .Err .Overweight

def Coverage (nodes : Slice node.Node) (mask : Bytes) (n : Nat) : Prop :=
  n ≤ nodes.length ∧ n ≤ mask.length ∧ CheckAll n
    (fun i => (nodes.val[i]?).map node.Node.op = some node.OP_CASE)
    (fun i => (mask.val[i]?.getD 0#u8).val)

/-! ### Scalar, space and flag helpers -/

theorem mx (a b : Std.U32) : admission.max a b = ok (max a b) := by
  unfold admission.max
  split
  · rw [max_eq_left (le_of_lt (by assumption))]
  · rw [max_eq_right (le_of_not_gt (by assumption))]

theorem mx_val (a b : Std.U32) : (max a b).val = max a.val b.val := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (UScalar.le_equiv _ _ |>.mp h)]
  · rw [max_eq_left h, max_eq_left (UScalar.le_equiv _ _ |>.mp h)]

theorem round_eq (x b : Std.U32) :
    ∃ y, admission.round x b = ok y ∧ y.val = round x.val b.val := by
  by_cases h : b = 0#u32
  · subst b
    exact ⟨0#u32, by simp [admission.round], (Nat.div_zero _).symm⟩

  have hb : 0 < b.val := Nat.pos_of_ne_zero (fun e => h (UScalar.eq_of_val_eq e))
  let a := UScalar.cast .U64 x
  let d := UScalar.cast .U64 b
  let n : Std.U64 := ⟨a.bv + d.bv - (1#u64).bv⟩
  have hd : d.val = b.val := U32.cast_U64_val_eq _
  have hn : n.val = x.val + b.val - 1 := by
    change (a.bv + d.bv - (1#u64).bv).toNat = _
    rw [BitVec.toNat_sub, BitVec.toNat_add, UScalar.bv_toNat, UScalar.bv_toNat,
      UScalar.bv_toNat, hd, show a.val = x.val from U32.cast_U64_val_eq _]
    have : x.val < 2^32 := x.hBounds
    have : b.val < 2^32 := b.hBounds
    change (2^64 - 1 + (x.val + b.val) % 2^64) % 2^64 = _
    omega

  have hp : 0 < d.val := hd.symm ▸ hb
  obtain ⟨z, hz, hv⟩ := UScalar.div_spec n (y := d) hp.ne'
  refine ⟨UScalar.cast .U32 z, ?_, ?_⟩
  · simp only [admission.round, h, ↓reduceIte, lift, bind_tc_ok, u64_wrap_add, u64_wrap_sub]
    rw [hz, bind_tc_ok]
  · rw [UScalar.cast_val_eq, hv, hn, hd, Nat.mod_eq_of_lt]
    · rfl
    apply (Nat.div_lt_iff_lt_mul hb).2
    have := Nat.mul_le_mul_left (2^32 - 1) hb
    have : x.val < 2^32 := x.hBounds
    change _ < 2^32 * b.val
    omega

theorem wrap_val (a b : Std.U32) :
    (⟨a.bv + b.bv⟩ : Std.U32).val = wrap a.val b.val := BitVec.toNat_add ..

private theorem space_eq (op : Std.U32) (l r : admission.Extra) (x y : Std.U32) (w : Bool) :
    ∃ z, admission.space op l r x y w = ok z ∧
      extra z = space (if w then wrap else sat) (shape op) (extra l) (extra r) x.val y.val := by
  unfold admission.space
  cases w <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs
  all_goals
    simp only [admission.add, admission.peak, mx, saturating_add_u32_eq, u32_wrap_add,
      Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    simp (disch := assumption) only [shape, decide_eq_true, decide_eq_false, extra, space, peak, mx_val, wrap_val,
      saturating_add_u32_val, u32_max_eq, sat, clip]

private theorem weight (w : Std.U64) :
    ∃ k, admission.milliweight w = ok k ∧ k.val = milliweight w.val := by
  unfold admission.milliweight
  have h : admission.BUDGET_MAX.val = 4000050 := by decide +kernel

  split
  all_goals
    rename_i c
    rw [gt_iff_lt, UScalar.lt_equiv, h] at c
    rw [bind_tc_ok, u64_wrap_mul]
    refine ⟨_, rfl, ?_⟩
    simp only [UScalar.val, BitVec.toNat_mul, milliweight]
    change (_ * 1000) % 2^64 = 1000 * min w.val 4000050
  · rw [show admission.BUDGET_MAX.bv.toNat = 4000050 from h]
    omega
  · change w.val * 1000 % 2^64 = _
    omega

private theorem required (op : Std.U32) (x : Std.U8) :
    let r := if op = node.OP_CASE then admission.VISIT_EXEC ||| admission.VISIT_LEFT |||
      admission.VISIT_RIGHT else admission.VISIT_EXEC
    (x &&& r = r) ↔ covered (op = node.OP_CASE) x.val := by
  have flags : ∀ n : Fin 256,
      (n.val &&& 1 = 1 ↔ n.val.testBit 0) ∧
      (n.val &&& 7 = 7 ↔ n.val.testBit 0 ∧ n.val.testBit 1 ∧ n.val.testBit 2) := by decide +kernel
  have f := flags ⟨x.val, x.hBounds⟩

  dsimp only
  split <;> rename_i h <;> simp only [UScalar.eq_equiv, UScalar.val_and, covered, h,
    true_implies, false_implies, and_true, admission.VISIT_EXEC, admission.VISIT_LEFT, admission.VISIT_RIGHT]
  · exact f.2
  · exact f.1

/-! ### Consensus refinements -/

theorem combine_refines (op : Std.U32) (l r : admission.Bounds) (x y b bits : Std.U32) :
    ∃ z, admission.combine op l r x y b bits = ok z ∧
      bounds z = combine bits.val (shape op) (bounds l) (bounds r) x.val y.val b.val := by
  obtain ⟨u, hu, hx⟩ := round_eq x bits
  obtain ⟨v, hv, hy⟩ := round_eq y bits
  obtain ⟨e, he, ec⟩ := space_eq op l.cells r.cells x y false
  obtain ⟨f, hf, fc⟩ := space_eq op l.uwords r.uwords u v true

  simp only [admission.combine, admission.peak, mx, saturating_add_u32_eq, bind_tc_ok]
  simp only [Bool.false_eq_true, ↓reduceIte] at ec fc
  split_ifs
  all_goals
    simp only [bind_tc_ok, Std.uncurry, hu, hv, he, hf]
    refine ⟨_, rfl, ?_⟩
    simp only [bounds, combine, ec, fc, hx, hy]
    simp (disch := assumption) only [shape, decide_eq_true, decide_eq_false, extra, peak, saturating_add_u32_val, mx_val,
      u32_max_eq, sat, clip, analysis.COST_OVERHEAD, Simplicity.StaticAnalysis.costOverhead]
    rfl

theorem check_consensus_admission_refines (t : admission.Totals) (lo hi : Std.U64) :
    admission.check_consensus_admission t lo hi = ok (decision (check (summary t) lo.val hi.val)) := by
  obtain ⟨_, low, low_val⟩ := weight lo
  obtain ⟨_, high, high_val⟩ := weight hi
  simp only [admission.check_consensus_admission, check, summary, lift, low, high, bind_tc_ok,
    gt_iff_lt, UScalar.lt_equiv, UScalar.le_equiv, U32.cast_U64_val_eq, low_val, high_val,
    show admission.CELLS_MAX.val = 5242880 by decide +kernel]
  split_ifs <;> rfl

theorem check_coverage_refines (nodes : Slice node.Node) (n : Std.Usize) (mask : Bytes) :
    admission.check_coverage nodes n mask = ok (.Ok ()) ↔ Coverage nodes mask n.val := by
  induction n using WellFounded.induction (measure (fun x : Std.Usize => x.val)).wf with
  | h n ih =>
    rw [admission.check_coverage, admission.check_coverage_loop, loop.eq_1]
    simp only [admission.check_coverage_loop.body.eq_def nodes mask n]

    by_cases hn : n > 0#usize
    · rw [if_pos hn]
      change 0 < n.val at hn
      obtain ⟨k, hk, hv, _⟩ := WP.spec_imp_exists (UScalar.sub_bv_spec (x := n) (y := 1#usize) hn)
      change k.val = n.val - 1 at hv
      have he : n.val = k.val + 1 := by omega
      simp only [hk, bind_tc_ok, slice_len_ok, ge_iff_le, UScalar.le_equiv, Slice.len_val, he]

      by_cases h : nodes.length ≤ k.val
      · rw [if_pos h]
        exact ⟨(fun e => nomatch e), fun ⟨le, _⟩ => by omega⟩
      rw [if_neg h]
      by_cases h' : mask.length ≤ k.val
      · rw [if_pos h']
        exact ⟨(fun e => nomatch e), fun ⟨_, le, _⟩ => by omega⟩
      rw [if_neg h']

      have hn' := Nat.lt_of_not_ge h
      have hm' := Nat.lt_of_not_ge h'
      have prev := ih k (show k.val < n.val by omega)
      have iff : Coverage nodes mask (k.val + 1) ↔
          Coverage nodes mask k.val ∧ covered (nodes.val[k.val].op = node.OP_CASE) mask.val[k.val].val := by
        simp only [Coverage, CheckAll, Nat.forall_lt_succ_right, List.getElem?_eq_getElem hn',
          List.getElem?_eq_getElem hm', Option.some.injEq, Option.map_some, Option.getD_some]
        exact ⟨fun ⟨_, _, p, q⟩ => ⟨⟨hn'.le, hm'.le, p⟩, q⟩, fun ⟨⟨_, _, p⟩, q⟩ => ⟨hn', hm', p, q⟩⟩
      have req := required nodes.val[k.val].op mask.val[k.val]
      dsimp only at req

      rw [iff, ← req, ← prev]
      simp only [slice_index_usize_ok nodes k hn', slice_index_usize_ok mask k hm', lift,
        bind_tc_ok, admission.check_coverage, admission.check_coverage_loop]
      split_ifs <;> simp only [bind_tc_ok, bne_iff_ne] <;> split_ifs
      all_goals
        rename_i htest
        simp only [ne_eq, not_not] at htest
        simp [htest]

    · rw [if_neg hn]
      have : n.val = 0 := Nat.eq_zero_of_not_pos hn
      simp [this, Coverage, CheckAll]

end SimplicityCore.Verification.Admission
