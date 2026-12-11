/- Total-correctness refinement proofs for `simplicity_core::bit_machine`
against the pure-kernel specifications `Simplicity.BitMachine`,
`Simplicity.BitMachine.translate`, `Simplicity.StaticAnalysis`,
`Simplicity.eval`, and the arena invariants `WfTyArena`, `WfNodeArena`, and
`BoundsRefines`.

Proves unconditional panic-freedom (`*_total`) and exact semantic refinement
for every public function in `simplicity_core::bit_machine`:
- bit-level primitives (`get_bit`, `set_bit`, `copy_bits`, `copy_from_buf`,
  `write_bytes_bits`) and the CMR-bits bridge (`hash256_bytes_match_encode`);
- exact fuel bound `execSteps` and witness/word payload invariant `PayloadsWf`;
- panic-freedom of jet nodes, which dispatch to `jets::core::exec_core_jet`
  (`SimplicityCore.Verification.Jets`);
- concrete-to-abstract Bit Machine state refinement (`RefinesState`) and
  compositional `exec_into_loop` simulation of `Simplicity.BitMachine.translate` across all 16
  combinators (including pluggable `OP_JET` execution via `CoreJetCompatible`);
- headline end-to-end theorems `exec_into_refines_eval`, `exec_into_with_computed_bounds`,
  `exec_into_with_computed_bounds_of_cost`, `exec_into_refines_eval_nonvacuous`, and
  `exec_into_refines_eval_coreJet_nonvacuous`. -/
import SimplicityCore.Extraction
import SimplicityCore.Spec.Ty
import SimplicityCore.Spec.Digest
import SimplicityCore.Spec.Term
import SimplicityCore.Spec.MerkleRoot
import SimplicityCore.Spec.Semantics
import SimplicityCore.Spec.BitMachine
import SimplicityCore.Spec.Translate
import SimplicityCore.Spec.StaticAnalysis
import SimplicityCore.Spec.Jets.Core
import SimplicityCore.Verification.Sha256
import SimplicityCore.Verification.Merkle
import SimplicityCore.Verification.Types
import SimplicityCore.Verification.Node
import SimplicityCore.Verification.Analysis
import SimplicityCore.Verification.Jets

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Sha256
open SimplicityCore.Verification.Merkle
open SimplicityCore.Verification.Types
open SimplicityCore.Verification.Node
open SimplicityCore.Verification.Analysis
open SimplicityCore.Verification.Jets

namespace SimplicityCore.Verification.BitMachine

export SimplicityCore.Verification.Jets (bitAt CellsMatch)

open simplicity_core

/-! ### Extracted constant and scalar helpers -/

private theorem step_goto_val : bit_machine.STEP_GOTO.val = 0 := by
  unfold bit_machine.STEP_GOTO; decide
private theorem step_move_frame_val : bit_machine.STEP_MOVE_FRAME.val = 1 := by
  unfold bit_machine.STEP_MOVE_FRAME; decide
private theorem step_drop_frame_val : bit_machine.STEP_DROP_FRAME.val = 2 := by
  unfold bit_machine.STEP_DROP_FRAME; decide
private theorem step_copy_fwd_val : bit_machine.STEP_COPY_FWD.val = 3 := by
  unfold bit_machine.STEP_COPY_FWD; decide
private theorem step_back_val : bit_machine.STEP_BACK.val = 4 := by
  unfold bit_machine.STEP_BACK; decide

private theorem ty_unit_val : types.TY_UNIT.val = 0 := by unfold types.TY_UNIT; decide
private theorem ty_sum_val : types.TY_SUM.val = 1 := by unfold types.TY_SUM; decide
private theorem ty_prod_val : types.TY_PROD.val = 2 := by unfold types.TY_PROD; decide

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

private theorem u32_max_val : core.num.U32.MAX.val = 4294967295 := by
  unfold core.num.U32.MAX; decide

private theorem u32_max_eq : U32.max = 4294967295 := by
  simp [U32.max, U32.numBits]

private theorem u32_val_le_max (x : Std.U32) : x.val ≤ U32.max := by
  have := x.hBounds
  change x.val < 2 ^ 32 at this
  rw [u32_max_eq]
  omega

private theorem u32_eq_iff (a b : Std.U32) : a = b ↔ a.val = b.val := by
  cases a; cases b; simp [UScalar.val, BitVec.toNat_eq]

private theorem u8_eq_iff (a b : Std.U8) : a = b ↔ a.bv = b.bv := by
  cases a; cases b; simp

private theorem slice_len_ok {α : Type} (s : Slice α) :
    core.slice.Slice.len s = ok (Slice.len s) := rfl

private theorem loop_cont {α β : Type} {body : α → RustM (ControlFlow α β)} {x x' : α}
    (h : body x = ok (.cont x')) : loop body x = loop body x' := by
  conv => lhs; rw [loop.eq_def]
  rw [h]

private theorem loop_done {α β : Type} {body : α → RustM (ControlFlow α β)} {x : α} {y : β}
    (h : body x = ok (.done y)) : loop body x = ok y := by
  conv => lhs; rw [loop.eq_def]
  rw [h]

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

private theorem u32_checked_sub_spec (x y : Std.U32) :
    ∃ o, core.num.U32.checked_sub x y = ok o ∧
      if y.val ≤ x.val then
        ∃ w, o = core.option.Option.Some w ∧ w.val = x.val - y.val
      else
        o = core.option.Option.None := by
  unfold core.num.U32.checked_sub core.num.U32.overflowing_sub
    rust_primitives.arithmetic.overflowing_sub_u32 uoverflowing_sub
  simp only [bind_tc_ok]
  by_cases hle : y.val ≤ x.val
  · have hnotlt : ¬ (x.val < y.val) := by omega
    simp only [hnotlt, decide_false, ↓reduceIte, hle]
    refine ⟨core.option.Option.Some ⟨x.bv - y.bv⟩, rfl, ⟨x.bv - y.bv⟩, rfl, ?_⟩
    change (x.bv - y.bv).toNat = x.val - y.val
    rw [BitVec.toNat_sub]
    have hx := x.hBounds; change x.val < 2 ^ 32 at hx
    have hy := y.hBounds; change y.val < 2 ^ 32 at hy
    change (2 ^ 32 - y.val + x.val) % 2 ^ 32 = x.val - y.val
    omega
  · have hlt : x.val < y.val := by omega
    simp only [hlt, decide_true, ↓reduceIte, hle]
    exact ⟨core.option.Option.None, rfl, rfl⟩

private theorem u32_add_ok {x y : Std.U32} (h : x.val + y.val ≤ U32.max) :
    ∃ z, (x + y) = ok z ∧ z.val = x.val + y.val := by
  apply WP.spec_imp_exists
  step as ⟨z, hz⟩
  exact hz

private theorem u32_sub_ok {x y : Std.U32} (h : y.val ≤ x.val) :
    ∃ z, (x - y) = ok z ∧ z.val = x.val - y.val := by
  apply WP.spec_imp_exists
  step as ⟨z, hz⟩
  exact hz

private theorem u32_div_ok (x : Std.U32) {y : Std.U32} (hy : 0 < y.val) :
    ∃ z, (x / y) = ok z ∧ z.val = x.val / y.val := by
  apply WP.spec_imp_exists
  step as ⟨z, hz⟩
  exact hz

private theorem u32_rem_ok (x : Std.U32) {y : Std.U32} (hy : 0 < y.val) :
    ∃ z, (x % y) = ok z ∧ z.val = x.val % y.val := by
  apply WP.spec_imp_exists
  step as ⟨z, hz⟩
  exact hz

private theorem u32_mul_ok {x y : Std.U32} (h : x.val * y.val ≤ U32.max) :
    ∃ z, (x * y) = ok z ∧ z.val = x.val * y.val := by
  apply WP.spec_imp_exists
  step as ⟨z, hz⟩
  exact hz

private theorem usize_sub_ok {x y : Std.Usize} (h : y.val ≤ x.val) :
    ∃ z, (x - y) = ok z ∧ z.val = x.val - y.val := by
  apply WP.spec_imp_exists
  step as ⟨z, hz⟩
  exact hz

private theorem max_spec (a b : Std.U32) :
    ∃ r, bit_machine.max a b = ok r ∧ r.val = max a.val b.val := by
  unfold bit_machine.max
  by_cases h : a > b
  · have hlt : b.val < a.val := by simpa using h
    exact ⟨a, by simp [h], by omega⟩
  · have hle : a.val ≤ b.val := by simp at h; omega
    exact ⟨b, by simp [h], by omega⟩

private theorem inc_spec (x : Std.U32) :
    ∃ res, bit_machine.inc x = ok res ∧
      if x.val + 1 ≤ U32.max then
        ∃ y, res = core.result.Result.Ok y ∧ y.val = x.val + 1
      else
        res = core.result.Result.Err bit_machine.ExecError.OutOfBounds := by
  unfold bit_machine.inc
  obtain ⟨o, ho, hspec⟩ := u32_checked_add_spec x 1#u32
  rw [ho, bind_tc_ok]
  change (if x.val + 1 ≤ U32.max then _ else _) at hspec
  by_cases hle : x.val + 1 ≤ U32.max
  · rw [if_pos hle] at hspec
    obtain ⟨y, rfl, hy⟩ := hspec
    exact ⟨core.result.Result.Ok y, rfl, by rw [if_pos hle]; exact ⟨y, rfl, hy⟩⟩
  · rw [if_neg hle] at hspec
    subst hspec
    exact ⟨core.result.Result.Err bit_machine.ExecError.OutOfBounds, rfl, by rw [if_neg hle]⟩

private theorem bits_fit_spec (len : Std.Usize) (e : Std.U32) :
    bit_machine.bits_fit len e = ok (decide (e.val ≤ 8 * len.val)) := by
  unfold bit_machine.bits_fit
  by_cases h0 : e = 0#u32
  · subst h0
    simp only [↓reduceIte, ok.injEq]
    have hle : (0#u32).val ≤ 8 * len.val := Nat.zero_le _
    exact (decide_eq_true hle).symm
  · simp only [h0, ↓reduceIte]
    have hpos : 0 < e.val := by
      by_contra h
      apply h0
      rw [u32_eq_iff]
      change e.val = 0
      omega
    obtain ⟨i, hi, hi_val⟩ := u32_sub_ok (x := e) (y := 1#u32) (by change 1 ≤ e.val; omega)
    obtain ⟨i1, hi1, hi1_val⟩ := u32_div_ok i (y := 8#u32) (by decide)
    rw [hi, bind_tc_ok, hi1, bind_tc_ok]
    simp only [lift, bind_tc_ok, ok.injEq]
    have hcast : (UScalar.cast .Usize i1).val = (e.val - 1) / 8 := by
      rw [U32.cast_Usize_val_eq, hi1_val, hi_val]
      rfl
    have hiff : (UScalar.cast .Usize i1 < len) ↔ e.val ≤ 8 * len.val := by
      show (UScalar.cast .Usize i1).val < len.val ↔ e.val ≤ 8 * len.val
      rw [hcast]
      omega
    rw [decide_eq_decide]
    exact hiff

/-! ### 1. Bit-level primitives (reusing `bitAt` / `CellsMatch` from `Verification.Jets`) -/

/-- Exact refinement of `get_bit`: returns `Ok (if bitAt cells pos.val then 1#u8 else 0#u8)`
iff `pos.val < 8 * cells.length`, and `Err OutOfBounds` otherwise. -/
theorem get_bit_refines (cells : Slice Std.U8) (pos : Std.U32) :
    bit_machine.get_bit cells pos =
      if pos.val < 8 * cells.length then
        ok (core.result.Result.Ok (if bitAt cells pos.val then 1#u8 else 0#u8))
      else
        ok (core.result.Result.Err bit_machine.ExecError.OutOfBounds) := by
  unfold bit_machine.get_bit
  obtain ⟨i, hi, hi_val⟩ := u32_div_ok pos (y := 8#u32) (by decide)
  rw [hi, bind_tc_ok]
  simp only [lift, slice_len_ok, bind_tc_ok]
  have hcast : (UScalar.cast .Usize i).val = pos.val / 8 := by
    rw [U32.cast_Usize_val_eq, hi_val]; rfl
  by_cases hlt : pos.val < 8 * cells.length
  · have hdiv : pos.val / 8 < cells.length := by omega
    have hnotge : ¬ (UScalar.cast .Usize i ≥ Slice.len cells) := by
      show ¬ ((Slice.len cells).val ≤ (UScalar.cast .Usize i).val)
      rw [Slice.len_val, hcast]; omega
    simp only [hlt, hnotge, ↓reduceIte]
    have hget : Slice.index_usize cells (UScalar.cast .Usize i) =
        ok (cells.val[pos.val / 8]'hdiv) := by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hcast, List.getElem?_eq_getElem hdiv]
    obtain ⟨i3, hi3, hi3_val⟩ := u32_rem_ok pos (y := 8#u32) (by decide)
    have hi3_le : i3.val ≤ (7#u32).val := by
      change i3.val ≤ 7; rw [hi3_val]; change pos.val % 8 ≤ 7; omega
    obtain ⟨i4, hi4, hi4_val⟩ := u32_sub_ok hi3_le
    have hi4_eq : i4.val = 7 - pos.val % 8 := by
      rw [hi4_val, hi3_val]; rfl
    have hi4_lt : i4.val < 8 := by omega
    have hshr : (cells.val[pos.val / 8]'hdiv >>> i4) =
        ok ⟨(cells.val[pos.val / 8]'hdiv).bv.ushiftRight i4.val⟩ := by
      show UScalar.shiftRight_UScalar _ i4 = _
      unfold UScalar.shiftRight_UScalar UScalar.shiftRight
      simp [UScalarTy.numBits, hi4_lt]
    rw [hget, bind_tc_ok, hi3, bind_tc_ok, hi4, bind_tc_ok, hshr, bind_tc_ok]
    congr 2
    rw [u8_and_1_eq]
    have hbit : (⟨(cells.val[pos.val / 8]'hdiv).bv.ushiftRight i4.val⟩ : Std.U8).bv.getLsbD 0 =
        bitAt cells pos.val := by
      simp only [bitAt, hdiv, ↓reduceDIte]
      change ((cells.val[pos.val / 8]'hdiv).bv >>> i4.val).getLsbD 0 = _
      rw [BitVec.getLsbD_ushiftRight, hi4_eq, Nat.add_zero]
    rw [hbit]
  · have hge : UScalar.cast .Usize i ≥ Slice.len cells := by
      show (Slice.len cells).val ≤ (UScalar.cast .Usize i).val
      rw [Slice.len_val, hcast]; omega
    simp [hlt, hge]

/-- `get_bit` never panics on any inputs. -/
theorem get_bit_total (cells : Slice Std.U8) (pos : Std.U32) :
    ∃ res, bit_machine.get_bit cells pos = ok res := by
  rw [get_bit_refines]; split <;> exact ⟨_, rfl⟩

/-- Exact refinement of `set_bit`: iff `pos.val < 8 * cells.length`, returns
`Ok ()` with `cells'.length = cells.length`, `bitAt cells' pos.val = (bit.val % 2 == 1)`,
and every other bit position `q ≠ pos.val` preserved; otherwise returns
`Err OutOfBounds` leaving `cells` unchanged. -/
theorem set_bit_refines (cells : Slice Std.U8) (pos : Std.U32) (bit : Std.U8) :
    ∃ res cells', bit_machine.set_bit cells pos bit = ok (res, cells') ∧
      if pos.val < 8 * cells.length then
        res = core.result.Result.Ok () ∧
        cells'.length = cells.length ∧
        bitAt cells' pos.val = (bit.val % 2 == 1) ∧
        ∀ q, q ≠ pos.val → bitAt cells' q = bitAt cells q
      else
        res = core.result.Result.Err bit_machine.ExecError.OutOfBounds ∧
        cells' = cells := by
  unfold bit_machine.set_bit
  obtain ⟨i, hi, hi_val⟩ := u32_div_ok pos (y := 8#u32) (by decide)
  rw [hi, bind_tc_ok]
  simp only [lift, slice_len_ok, bind_tc_ok]
  have hcast : (UScalar.cast .Usize i).val = pos.val / 8 := by
    rw [U32.cast_Usize_val_eq, hi_val]; rfl
  by_cases hlt : pos.val < 8 * cells.length
  · have hdiv : pos.val / 8 < cells.length := by omega
    have hnotge : ¬ (UScalar.cast .Usize i ≥ Slice.len cells) := by
      show ¬ ((Slice.len cells).val ≤ (UScalar.cast .Usize i).val)
      rw [Slice.len_val, hcast]; omega
    simp only [hnotge, ↓reduceIte]
    obtain ⟨i2, hi2, hi2_val⟩ := u32_rem_ok pos (y := 8#u32) (by decide)
    have hi2_le : i2.val ≤ (7#u32).val := by
      change i2.val ≤ 7; rw [hi2_val]; change pos.val % 8 ≤ 7; omega
    obtain ⟨shift, hshift, hshift_val⟩ := u32_sub_ok hi2_le
    have hshift_eq : shift.val = 7 - pos.val % 8 := by
      rw [hshift_val, hi2_val]; rfl
    have hshift_lt : shift.val < 8 := by omega
    have hshl1 : (1#u8 <<< shift) = ok ⟨(1#u8).bv.shiftLeft shift.val⟩ := by
      show UScalar.shiftLeft_UScalar _ shift = _
      unfold UScalar.shiftLeft_UScalar UScalar.shiftLeft
      simp [UScalarTy.numBits, hshift_lt]
    have hshl2 : ((bit &&& 1#u8) <<< shift) = ok ⟨(bit &&& 1#u8).bv.shiftLeft shift.val⟩ := by
      show UScalar.shiftLeft_UScalar _ shift = _
      unfold UScalar.shiftLeft_UScalar UScalar.shiftLeft
      simp [UScalarTy.numBits, hshift_lt]
    have hget : Slice.index_usize cells (UScalar.cast .Usize i) =
        ok (cells.val[pos.val / 8]'hdiv) := by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hcast, List.getElem?_eq_getElem hdiv]
    set newByte : Std.U8 :=
      (cells.val[pos.val / 8]'hdiv &&& ~~~ (⟨(1#u8).bv.shiftLeft shift.val⟩ : Std.U8)) |||
      (⟨(bit &&& 1#u8).bv.shiftLeft shift.val⟩ : Std.U8)
    have hupd : Slice.update cells (UScalar.cast .Usize i) newByte =
        ok (cells.set (UScalar.cast .Usize i) newByte) := by
      simp only [Slice.update, hcast, List.getElem?_eq_getElem hdiv, Slice.set, Slice.setAtNat]
    rw [hi2, bind_tc_ok, hshift, bind_tc_ok, hshl1, bind_tc_ok, hget, bind_tc_ok,
        hshl2, bind_tc_ok, hupd, bind_tc_ok]
    refine ⟨core.result.Result.Ok (), cells.set (UScalar.cast .Usize i) newByte, rfl, ?_⟩
    rw [if_pos hlt]
    have hlen' : (cells.set (UScalar.cast .Usize i) newByte).length = cells.length :=
      Slice.set_length _ _ _
    refine ⟨rfl, hlen', ?_, ?_⟩
    · have hdiv' : pos.val / 8 < (cells.set (UScalar.cast .Usize i) newByte).length := by
        rw [hlen']; exact hdiv
      simp only [bitAt, hdiv', ↓reduceDIte]
      have hsel : (cells.set (UScalar.cast .Usize i) newByte).val[pos.val / 8]'hdiv' = newByte := by
        simp [Slice.set_val_eq, hcast]
      rw [hsel, ← hshift_eq]
      simpa only [↓reduceIte] using
        set_bit_byte_getLsbD (cells.val[pos.val / 8]'hdiv) bit shift.val shift.val hshift_lt hshift_lt
    · intro q hq
      by_cases hqdiv : q / 8 < cells.length
      · have hqdiv' : q / 8 < (cells.set (UScalar.cast .Usize i) newByte).length := by
          rw [hlen']; exact hqdiv
        simp only [bitAt, hqdiv, hqdiv', ↓reduceDIte]
        by_cases hsame : q / 8 = pos.val / 8
        · have hsel : (cells.set (UScalar.cast .Usize i) newByte).val[q / 8]'hqdiv' = newByte := by
            simp [Slice.set_val_eq, hcast, hsame]
          rw [hsel]
          have hne_bit : 7 - q % 8 ≠ shift.val := by rw [hshift_eq]; omega
          have hjb : 7 - q % 8 < 8 := by omega
          rw [set_bit_byte_getLsbD _ _ _ _ hshift_lt hjb, if_neg hne_bit]
          congr 2
          simp [hsame]
        · have hsel : (cells.set (UScalar.cast .Usize i) newByte).val[q / 8]'hqdiv' =
              cells.val[q / 8]'hqdiv := by
            simp [Slice.set_val_eq, hcast, Ne.symm hsame]
          rw [hsel]
      · have hqdiv' : ¬ (q / 8 < (cells.set (UScalar.cast .Usize i) newByte).length) := by
          rw [hlen']; exact hqdiv
        simp only [bitAt, hqdiv, hqdiv', ↓reduceDIte]
  · have hge : UScalar.cast .Usize i ≥ Slice.len cells := by
      show (Slice.len cells).val ≤ (UScalar.cast .Usize i).val
      rw [Slice.len_val, hcast]; omega
    exact ⟨core.result.Result.Err bit_machine.ExecError.OutOfBounds, cells,
      by simp [hge], by rw [if_neg hlt]; exact ⟨rfl, rfl⟩⟩

/-- `set_bit` never panics on any inputs. -/
theorem set_bit_total (cells : Slice Std.U8) (pos : Std.U32) (bit : Std.U8) :
    ∃ res cells', bit_machine.set_bit cells pos bit = ok (res, cells') := by
  obtain ⟨res, cells', h, _⟩ := set_bit_refines cells pos bit
  exact ⟨res, cells', h⟩

private theorem copy_bits_loop_total
    (cells : Slice Std.U8) (src_end dst_end s d : Std.U32) :
    ∃ res cells', bit_machine.copy_bits_loop cells src_end dst_end s d = ok (res, cells') := by
  have hspec :
      bit_machine.copy_bits_loop cells src_end dst_end s d ⦃ fun _ => True ⦄ := by
    unfold bit_machine.copy_bits_loop
    apply loop.spec_decr_nat
      (measure := fun (_, sK, _) => src_end.val - sK.val)
      (inv := fun _ => True)
    · rintro ⟨cellsK, sK, dK⟩ _
      unfold bit_machine.copy_bits_loop.body
      by_cases hs : sK < src_end
      · have hs_lt : sK.val < src_end.val := by simpa using hs
        simp only [hs, ↓reduceIte]
        by_cases hd : dK < dst_end
        · have hd_lt : dK.val < dst_end.val := by simpa using hd
          simp only [hd, ↓reduceIte]
          obtain ⟨r, hr⟩ := get_bit_total cellsK sK
          rw [hr, bind_tc_ok]
          cases r with
          | Err _ => simp [WP.spec_ok]
          | Ok bit =>
            obtain ⟨r1, cells1, hr1⟩ := set_bit_total cellsK dK bit
            simp only [hr1, bind_tc_ok]
            cases r1 with
            | Err _ => simp [WP.spec_ok]
            | Ok _ =>
              have hs_le : sK.val + 1 ≤ U32.max := by
                have := u32_val_le_max src_end; omega
              have hd_le : dK.val + 1 ≤ U32.max := by
                have := u32_val_le_max dst_end; omega
              obtain ⟨s1, hs1, hs1_val⟩ := u32_add_ok (x := sK) (y := 1#u32) (by change sK.val + 1 ≤ U32.max; omega)
              obtain ⟨d1, hd1, hd1_val⟩ := u32_add_ok (x := dK) (y := 1#u32) (by change dK.val + 1 ≤ U32.max; omega)
              change s1.val = sK.val + 1 at hs1_val
              simp [hs1, hd1, WP.spec_ok]
              omega
        · simp [hd, WP.spec_ok]
      · simp [hs, WP.spec_ok]
    · trivial
  obtain ⟨⟨res, cells'⟩, h, _⟩ := WP.spec_imp_exists hspec
  exact ⟨res, cells', h⟩

/-- `copy_bits` never panics on any inputs. -/
theorem copy_bits_total (cells : Slice Std.U8) (src dst len : Std.U32) :
    ∃ res cells', bit_machine.copy_bits cells src dst len = ok (res, cells') := by
  unfold bit_machine.copy_bits
  obtain ⟨o, ho, _⟩ := u32_checked_add_spec src len
  rw [ho, bind_tc_ok]
  cases o with
  | none => exact ⟨_, _, rfl⟩
  | some e =>
    dsimp only
    obtain ⟨o1, ho1, _⟩ := u32_checked_add_spec dst len
    rw [ho1, bind_tc_ok]
    cases o1 with
    | none => exact ⟨_, _, rfl⟩
    | some e1 =>
      dsimp only
      simp only [slice_len_ok, bits_fit_spec, bind_tc_ok]
      split
      · split
        · exact copy_bits_loop_total cells e e1 src dst
        · exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩

/-- Exact refinement of `copy_bits`: when both `[src, src + len)` and
`[dst, dst + len)` fit within `8 * cells.length` and `U32.max`, and either
`dst ≤ src` or `src + len ≤ dst` (in particular for any non-overlapping ranges
`src + len ≤ dst ∨ dst + len ≤ src`), `copy_bits` returns `Ok ()`, preserves
`cells.length`, copies all `len` bits verbatim, and preserves every bit outside
`[dst, dst + len)`. When bounds fail, it returns `Err OutOfBounds` unchanged. -/
theorem copy_bits_refines (cells : Slice Std.U8) (src dst len : Std.U32)
    (hdisj : dst.val ≤ src.val ∨ src.val + len.val ≤ dst.val) :
    ∃ res cells', bit_machine.copy_bits cells src dst len = ok (res, cells') ∧
      if src.val + len.val ≤ 8 * cells.length ∧
         dst.val + len.val ≤ 8 * cells.length ∧
         src.val + len.val ≤ U32.max ∧
         dst.val + len.val ≤ U32.max then
        res = core.result.Result.Ok () ∧
        cells'.length = cells.length ∧
        (∀ k, k < len.val → bitAt cells' (dst.val + k) = bitAt cells (src.val + k)) ∧
        (∀ q, ¬ (dst.val ≤ q ∧ q < dst.val + len.val) → bitAt cells' q = bitAt cells q)
      else
        res = core.result.Result.Err bit_machine.ExecError.OutOfBounds ∧
        cells' = cells := by
  unfold bit_machine.copy_bits
  obtain ⟨o, ho, ho_spec⟩ := u32_checked_add_spec src len
  rw [ho, bind_tc_ok]
  by_cases hs_u32 : src.val + len.val ≤ U32.max
  · rw [if_pos hs_u32] at ho_spec
    obtain ⟨e, rfl, he_val⟩ := ho_spec
    dsimp only
    obtain ⟨o1, ho1, ho1_spec⟩ := u32_checked_add_spec dst len
    rw [ho1, bind_tc_ok]
    by_cases hd_u32 : dst.val + len.val ≤ U32.max
    · rw [if_pos hd_u32] at ho1_spec
      obtain ⟨e1, rfl, he1_val⟩ := ho1_spec
      dsimp only
      simp only [slice_len_ok, bits_fit_spec, Slice.len_val, bind_tc_ok]
      by_cases hs_fit : e.val ≤ 8 * cells.length
      · simp only [hs_fit, decide_true, ↓reduceIte]
        by_cases hd_fit : e1.val ≤ 8 * cells.length
        · simp only [hd_fit, decide_true, ↓reduceIte]
          have hall : src.val + len.val ≤ 8 * cells.length ∧
              dst.val + len.val ≤ 8 * cells.length ∧
              src.val + len.val ≤ U32.max ∧
              dst.val + len.val ≤ U32.max := by omega
          have hspec :
              bit_machine.copy_bits_loop cells e e1 src dst ⦃ fun (res, cells') =>
                res = core.result.Result.Ok () ∧
                cells'.length = cells.length ∧
                (∀ k, k < len.val → bitAt cells' (dst.val + k) = bitAt cells (src.val + k)) ∧
                (∀ q, ¬ (dst.val ≤ q ∧ q < dst.val + len.val) →
                  bitAt cells' q = bitAt cells q) ⦄ := by
            unfold bit_machine.copy_bits_loop
            apply loop.spec_decr_nat
              (measure := fun (_, sK, _) => e.val - sK.val)
              (inv := fun (cellsK, sK, dK) =>
                cellsK.length = cells.length ∧
                src.val ≤ sK.val ∧ sK.val ≤ e.val ∧
                dK.val = dst.val + (sK.val - src.val) ∧
                (∀ k, k < sK.val - src.val →
                  bitAt cellsK (dst.val + k) = bitAt cells (src.val + k)) ∧
                (∀ q, ¬ (dst.val ≤ q ∧ q < dst.val + (sK.val - src.val)) →
                  bitAt cellsK q = bitAt cells q))
            · rintro ⟨cellsK, sK, dK⟩ ⟨hlenK, hs_ge, hs_le, hd_eq, hcopied, hpres⟩
              apply WP.exists_imp_spec
              unfold bit_machine.copy_bits_loop.body
              by_cases hs_lt : sK < e
              · have hs_lt' : sK.val < e.val := by simpa using hs_lt
                have hd_lt : dK < e1 := by
                  show dK.val < e1.val; omega
                simp only [hs_lt, hd_lt, ↓reduceIte]
                have hs_in : sK.val < 8 * cellsK.length := by omega
                have hget : bit_machine.get_bit cellsK sK =
                    ok (core.result.Result.Ok (if bitAt cellsK sK.val then 1#u8 else 0#u8)) := by
                  rw [get_bit_refines, if_pos hs_in]
                set bitVal : Std.U8 := if bitAt cellsK sK.val then 1#u8 else 0#u8
                obtain ⟨r1, cells1, hr1, hr1_spec⟩ := set_bit_refines cellsK dK bitVal
                have hd_in : dK.val < 8 * cellsK.length := by omega
                rw [if_pos hd_in] at hr1_spec
                obtain ⟨rfl, hlen1, hbit_d, hbit_other⟩ := hr1_spec
                obtain ⟨s1, hs1, hs1_val⟩ :=
                  u32_add_ok (x := sK) (y := 1#u32) (by change sK.val + 1 ≤ U32.max; omega)
                obtain ⟨d1, hd1, hd1_val⟩ :=
                  u32_add_ok (x := dK) (y := 1#u32) (by change dK.val + 1 ≤ U32.max; omega)
                change s1.val = sK.val + 1 at hs1_val
                change d1.val = dK.val + 1 at hd1_val
                refine ⟨ControlFlow.cont (cells1, s1, d1), ?_, ?_⟩
                · simp only [hget, hr1, hs1, hd1, bind_tc_ok]; rfl
                · dsimp only
                  have hbit_eq : (bitVal.val % 2 == 1) = bitAt cells sK.val := by
                    have hs_orig : bitAt cellsK sK.val = bitAt cells sK.val := by
                      apply hpres; omega
                    rw [← hs_orig]
                    cases h : bitAt cellsK sK.val <;> simp [bitVal, h]
                  refine ⟨⟨by omega, by omega, by omega, by omega, ?_, ?_⟩, by omega⟩
                  · intro k hk
                    by_cases hlast : k = sK.val - src.val
                    · have hdk : dst.val + k = dK.val := by omega
                      have hsk : src.val + k = sK.val := by omega
                      rw [hdk, hsk, hbit_d, hbit_eq]
                    · have hne : dst.val + k ≠ dK.val := by omega
                      rw [hbit_other _ hne]
                      exact hcopied k (by omega)
                  · intro q hq
                    have hne : q ≠ dK.val := by omega
                    rw [hbit_other _ hne]
                    exact hpres q (by omega)
              · have hs_eq : sK.val = e.val := by simp at hs_lt; omega
                refine ⟨ControlFlow.done (core.result.Result.Ok (), cellsK),
                  by simp [hs_lt], rfl, hlenK, ?_, ?_⟩
                · intro k hk; exact hcopied k (by omega)
                · intro q hq; exact hpres q (by omega)
            · refine ⟨rfl, Nat.le_refl _, by omega, by omega,
                fun k hk => by omega, fun q _ => rfl⟩
          obtain ⟨⟨res, cells'⟩, hloop, hpost⟩ := WP.spec_imp_exists hspec
          exact ⟨res, cells', hloop, by rw [if_pos hall]; exact hpost⟩
        · have hnot : ¬ (src.val + len.val ≤ 8 * cells.length ∧
              dst.val + len.val ≤ 8 * cells.length ∧
              src.val + len.val ≤ U32.max ∧
              dst.val + len.val ≤ U32.max) := by omega
          exact ⟨core.result.Result.Err bit_machine.ExecError.OutOfBounds, cells,
            by simp [hd_fit], by rw [if_neg hnot]; exact ⟨rfl, rfl⟩⟩
      · have hnot : ¬ (src.val + len.val ≤ 8 * cells.length ∧
            dst.val + len.val ≤ 8 * cells.length ∧
            src.val + len.val ≤ U32.max ∧
            dst.val + len.val ≤ U32.max) := by omega
        exact ⟨core.result.Result.Err bit_machine.ExecError.OutOfBounds, cells,
          by simp [hs_fit], by rw [if_neg hnot]; exact ⟨rfl, rfl⟩⟩
    · rw [if_neg hd_u32] at ho1_spec; subst ho1_spec
      have hnot : ¬ (src.val + len.val ≤ 8 * cells.length ∧
          dst.val + len.val ≤ 8 * cells.length ∧
          src.val + len.val ≤ U32.max ∧
          dst.val + len.val ≤ U32.max) := by omega
      exact ⟨core.result.Result.Err bit_machine.ExecError.OutOfBounds, cells,
        rfl, by rw [if_neg hnot]; exact ⟨rfl, rfl⟩⟩
  · rw [if_neg hs_u32] at ho_spec; subst ho_spec
    have hnot : ¬ (src.val + len.val ≤ 8 * cells.length ∧
        dst.val + len.val ≤ 8 * cells.length ∧
        src.val + len.val ≤ U32.max ∧
        dst.val + len.val ≤ U32.max) := by omega
    exact ⟨core.result.Result.Err bit_machine.ExecError.OutOfBounds, cells,
      rfl, by rw [if_neg hnot]; exact ⟨rfl, rfl⟩⟩

private theorem copy_from_buf_loop_total
    (dst_cells src_buf : Slice Std.U8) (src_end dst_end s d : Std.U32) :
    ∃ res dst_cells',
      bit_machine.copy_from_buf_loop dst_cells src_buf src_end dst_end s d =
        ok (res, dst_cells') := by
  have hspec :
      bit_machine.copy_from_buf_loop dst_cells src_buf src_end dst_end s d ⦃ fun _ => True ⦄ := by
    unfold bit_machine.copy_from_buf_loop
    apply loop.spec_decr_nat
      (measure := fun (_, sK, _) => src_end.val - sK.val)
      (inv := fun _ => True)
    · rintro ⟨cellsK, sK, dK⟩ _
      unfold bit_machine.copy_from_buf_loop.body
      by_cases hs : sK < src_end
      · have hs_lt : sK.val < src_end.val := by simpa using hs
        simp only [hs, ↓reduceIte]
        by_cases hd : dK < dst_end
        · have hd_lt : dK.val < dst_end.val := by simpa using hd
          simp only [hd, ↓reduceIte]
          obtain ⟨r, hr⟩ := get_bit_total src_buf sK
          rw [hr, bind_tc_ok]
          cases r with
          | Err _ => simp [WP.spec_ok]
          | Ok bit =>
            obtain ⟨r1, cells1, hr1⟩ := set_bit_total cellsK dK bit
            simp only [hr1, bind_tc_ok]
            cases r1 with
            | Err _ => simp [WP.spec_ok]
            | Ok _ =>
              have hs_le : sK.val + 1 ≤ U32.max := by
                have := u32_val_le_max src_end; omega
              have hd_le : dK.val + 1 ≤ U32.max := by
                have := u32_val_le_max dst_end; omega
              obtain ⟨s1, hs1, hs1_val⟩ :=
                u32_add_ok (x := sK) (y := 1#u32) (by change sK.val + 1 ≤ U32.max; omega)
              obtain ⟨d1, hd1, hd1_val⟩ :=
                u32_add_ok (x := dK) (y := 1#u32) (by change dK.val + 1 ≤ U32.max; omega)
              change s1.val = sK.val + 1 at hs1_val
              simp [hs1, hd1, WP.spec_ok]
              omega
        · simp [hd, WP.spec_ok]
      · simp [hs, WP.spec_ok]
    · trivial
  obtain ⟨⟨res, cells'⟩, h, _⟩ := WP.spec_imp_exists hspec
  exact ⟨res, cells', h⟩

/-- `copy_from_buf` never panics on any inputs. -/
theorem copy_from_buf_total
    (dst_cells : Slice Std.U8) (dst_bit : Std.U32)
    (src_buf : Slice Std.U8) (src_bit len : Std.U32) :
    ∃ res dst_cells',
      bit_machine.copy_from_buf dst_cells dst_bit src_buf src_bit len = ok (res, dst_cells') := by
  unfold bit_machine.copy_from_buf
  obtain ⟨o, ho, _⟩ := u32_checked_add_spec src_bit len
  rw [ho, bind_tc_ok]
  cases o with
  | none => exact ⟨_, _, rfl⟩
  | some e =>
    dsimp only
    obtain ⟨o1, ho1, _⟩ := u32_checked_add_spec dst_bit len
    rw [ho1, bind_tc_ok]
    cases o1 with
    | none => exact ⟨_, _, rfl⟩
    | some e1 =>
      dsimp only
      simp only [slice_len_ok, bits_fit_spec, bind_tc_ok]
      split
      · split
        · exact copy_from_buf_loop_total dst_cells src_buf e e1 src_bit dst_bit
        · exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩

/-- Exact refinement of `copy_from_buf`: iff both `[src_bit, src_bit + len)` in
`src_buf` and `[dst_bit, dst_bit + len)` in `dst_cells` fit in `8 * len` and
`U32.max`, returns `Ok ()`, preserves `dst_cells.length`, copies all `len` bits
from `src_buf`, and preserves every bit outside `[dst_bit, dst_bit + len)`. -/
theorem copy_from_buf_refines
    (dst_cells : Slice Std.U8) (dst_bit : Std.U32)
    (src_buf : Slice Std.U8) (src_bit len : Std.U32) :
    ∃ res dst_cells',
      bit_machine.copy_from_buf dst_cells dst_bit src_buf src_bit len = ok (res, dst_cells') ∧
      if src_bit.val + len.val ≤ 8 * src_buf.length ∧
         dst_bit.val + len.val ≤ 8 * dst_cells.length ∧
         src_bit.val + len.val ≤ U32.max ∧
         dst_bit.val + len.val ≤ U32.max then
        res = core.result.Result.Ok () ∧
        dst_cells'.length = dst_cells.length ∧
        (∀ k, k < len.val → bitAt dst_cells' (dst_bit.val + k) = bitAt src_buf (src_bit.val + k)) ∧
        (∀ q, ¬ (dst_bit.val ≤ q ∧ q < dst_bit.val + len.val) →
          bitAt dst_cells' q = bitAt dst_cells q)
      else
        res = core.result.Result.Err bit_machine.ExecError.OutOfBounds ∧
        dst_cells' = dst_cells := by
  unfold bit_machine.copy_from_buf
  obtain ⟨o, ho, ho_spec⟩ := u32_checked_add_spec src_bit len
  rw [ho, bind_tc_ok]
  by_cases hs_u32 : src_bit.val + len.val ≤ U32.max
  · rw [if_pos hs_u32] at ho_spec
    obtain ⟨e, rfl, he_val⟩ := ho_spec
    dsimp only
    obtain ⟨o1, ho1, ho1_spec⟩ := u32_checked_add_spec dst_bit len
    rw [ho1, bind_tc_ok]
    by_cases hd_u32 : dst_bit.val + len.val ≤ U32.max
    · rw [if_pos hd_u32] at ho1_spec
      obtain ⟨e1, rfl, he1_val⟩ := ho1_spec
      dsimp only
      simp only [slice_len_ok, bits_fit_spec, Slice.len_val, bind_tc_ok]
      by_cases hs_fit : e.val ≤ 8 * src_buf.length
      · simp only [hs_fit, decide_true, ↓reduceIte]
        by_cases hd_fit : e1.val ≤ 8 * dst_cells.length
        · simp only [hd_fit, decide_true, ↓reduceIte]
          have hall : src_bit.val + len.val ≤ 8 * src_buf.length ∧
              dst_bit.val + len.val ≤ 8 * dst_cells.length ∧
              src_bit.val + len.val ≤ U32.max ∧
              dst_bit.val + len.val ≤ U32.max := by omega
          have hspec :
              bit_machine.copy_from_buf_loop dst_cells src_buf e e1 src_bit dst_bit
                ⦃ fun (res, dst_cells') =>
                  res = core.result.Result.Ok () ∧
                  dst_cells'.length = dst_cells.length ∧
                  (∀ k, k < len.val →
                    bitAt dst_cells' (dst_bit.val + k) = bitAt src_buf (src_bit.val + k)) ∧
                  (∀ q, ¬ (dst_bit.val ≤ q ∧ q < dst_bit.val + len.val) →
                    bitAt dst_cells' q = bitAt dst_cells q) ⦄ := by
            unfold bit_machine.copy_from_buf_loop
            apply loop.spec_decr_nat
              (measure := fun (_, sK, _) => e.val - sK.val)
              (inv := fun (cellsK, sK, dK) =>
                cellsK.length = dst_cells.length ∧
                src_bit.val ≤ sK.val ∧ sK.val ≤ e.val ∧
                dK.val = dst_bit.val + (sK.val - src_bit.val) ∧
                (∀ k, k < sK.val - src_bit.val →
                  bitAt cellsK (dst_bit.val + k) = bitAt src_buf (src_bit.val + k)) ∧
                (∀ q, ¬ (dst_bit.val ≤ q ∧ q < dst_bit.val + (sK.val - src_bit.val)) →
                  bitAt cellsK q = bitAt dst_cells q))
            · rintro ⟨cellsK, sK, dK⟩ ⟨hlenK, hs_ge, hs_le, hd_eq, hcopied, hpres⟩
              apply WP.exists_imp_spec
              unfold bit_machine.copy_from_buf_loop.body
              by_cases hs_lt : sK < e
              · have hs_lt' : sK.val < e.val := by simpa using hs_lt
                have hd_lt : dK < e1 := by show dK.val < e1.val; omega
                simp only [hs_lt, hd_lt, ↓reduceIte]
                have hs_in : sK.val < 8 * src_buf.length := by omega
                have hget : bit_machine.get_bit src_buf sK =
                    ok (core.result.Result.Ok (if bitAt src_buf sK.val then 1#u8 else 0#u8)) := by
                  rw [get_bit_refines, if_pos hs_in]
                set bitVal : Std.U8 := if bitAt src_buf sK.val then 1#u8 else 0#u8
                obtain ⟨r1, cells1, hr1, hr1_spec⟩ := set_bit_refines cellsK dK bitVal
                have hd_in : dK.val < 8 * cellsK.length := by omega
                rw [if_pos hd_in] at hr1_spec
                obtain ⟨rfl, hlen1, hbit_d, hbit_other⟩ := hr1_spec
                obtain ⟨s1, hs1, hs1_val⟩ :=
                  u32_add_ok (x := sK) (y := 1#u32) (by change sK.val + 1 ≤ U32.max; omega)
                obtain ⟨d1, hd1, hd1_val⟩ :=
                  u32_add_ok (x := dK) (y := 1#u32) (by change dK.val + 1 ≤ U32.max; omega)
                change s1.val = sK.val + 1 at hs1_val
                change d1.val = dK.val + 1 at hd1_val
                refine ⟨ControlFlow.cont (cells1, s1, d1), ?_, ?_⟩
                · simp only [hget, hr1, hs1, hd1, bind_tc_ok]; rfl
                · dsimp only
                  have hbit_eq : (bitVal.val % 2 == 1) = bitAt src_buf sK.val := by
                    cases h : bitAt src_buf sK.val <;> simp [bitVal, h]
                  refine ⟨⟨by omega, by omega, by omega, by omega, ?_, ?_⟩, by omega⟩
                  · intro k hk
                    by_cases hlast : k = sK.val - src_bit.val
                    · have hdk : dst_bit.val + k = dK.val := by omega
                      have hsk : src_bit.val + k = sK.val := by omega
                      rw [hdk, hsk, hbit_d, hbit_eq]
                    · have hne : dst_bit.val + k ≠ dK.val := by omega
                      rw [hbit_other _ hne]
                      exact hcopied k (by omega)
                  · intro q hq
                    have hne : q ≠ dK.val := by omega
                    rw [hbit_other _ hne]
                    exact hpres q (by omega)
              · have hs_eq : sK.val = e.val := by simp at hs_lt; omega
                refine ⟨ControlFlow.done (core.result.Result.Ok (), cellsK),
                  by simp [hs_lt], rfl, hlenK, ?_, ?_⟩
                · intro k hk; exact hcopied k (by omega)
                · intro q hq; exact hpres q (by omega)
            · refine ⟨rfl, Nat.le_refl _, by omega, by omega,
                fun k hk => by omega, fun q _ => rfl⟩
          obtain ⟨⟨res, cells'⟩, hloop, hpost⟩ := WP.spec_imp_exists hspec
          exact ⟨res, cells', hloop, by rw [if_pos hall]; exact hpost⟩
        · have hnot : ¬ (src_bit.val + len.val ≤ 8 * src_buf.length ∧
              dst_bit.val + len.val ≤ 8 * dst_cells.length ∧
              src_bit.val + len.val ≤ U32.max ∧
              dst_bit.val + len.val ≤ U32.max) := by omega
          exact ⟨core.result.Result.Err bit_machine.ExecError.OutOfBounds, dst_cells,
            by simp [hd_fit], by rw [if_neg hnot]; exact ⟨rfl, rfl⟩⟩
      · have hnot : ¬ (src_bit.val + len.val ≤ 8 * src_buf.length ∧
            dst_bit.val + len.val ≤ 8 * dst_cells.length ∧
            src_bit.val + len.val ≤ U32.max ∧
            dst_bit.val + len.val ≤ U32.max) := by omega
        exact ⟨core.result.Result.Err bit_machine.ExecError.OutOfBounds, dst_cells,
          by simp [hs_fit], by rw [if_neg hnot]; exact ⟨rfl, rfl⟩⟩
    · rw [if_neg hd_u32] at ho1_spec; subst ho1_spec
      have hnot : ¬ (src_bit.val + len.val ≤ 8 * src_buf.length ∧
          dst_bit.val + len.val ≤ 8 * dst_cells.length ∧
          src_bit.val + len.val ≤ U32.max ∧
          dst_bit.val + len.val ≤ U32.max) := by omega
      exact ⟨core.result.Result.Err bit_machine.ExecError.OutOfBounds, dst_cells,
        rfl, by rw [if_neg hnot]; exact ⟨rfl, rfl⟩⟩
  · rw [if_neg hs_u32] at ho_spec; subst ho_spec
    have hnot : ¬ (src_bit.val + len.val ≤ 8 * src_buf.length ∧
        dst_bit.val + len.val ≤ 8 * dst_cells.length ∧
        src_bit.val + len.val ≤ U32.max ∧
        dst_bit.val + len.val ≤ U32.max) := by omega
    exact ⟨core.result.Result.Err bit_machine.ExecError.OutOfBounds, dst_cells,
      rfl, by rw [if_neg hnot]; exact ⟨rfl, rfl⟩⟩

/-- `write_bytes_bits` never panics on any inputs. -/
theorem write_bytes_bits_total
    (cells : Slice Std.U8) (dst : Std.U32) (bytes : Slice Std.U8) :
    ∃ res cells', bit_machine.write_bytes_bits cells dst bytes = ok (res, cells') := by
  unfold bit_machine.write_bytes_bits
  obtain ⟨i1, hi1, hi1_val⟩ := u32_div_ok core.num.U32.MAX (y := 8#u32) (by decide)
  simp only [slice_len_ok, hi1, lift, bind_tc_ok]
  by_cases hgt : Slice.len bytes > UScalar.cast .Usize i1
  · exact ⟨core.result.Result.Err bit_machine.ExecError.OutOfBounds, cells, by simp [hgt]⟩
  · simp only [hgt, ↓reduceIte]
    have hcast1 : (UScalar.cast .Usize i1).val = 536870911 := by
      rw [U32.cast_Usize_val_eq, hi1_val, u32_max_val]; rfl
    have hle : bytes.length ≤ 536870911 := by
      have : ¬ ((UScalar.cast .Usize i1).val < (Slice.len bytes).val) := hgt
      rw [Slice.len_val, hcast1] at this; omega
    have hcast2 : (UScalar.cast .U32 (Slice.len bytes)).val = bytes.length := by
      rw [← Slice.len_val]
      apply UScalar.cast_val_mod_pow_of_inBounds_eq
      change (Slice.len bytes).val < 2 ^ 32
      rw [Slice.len_val]; omega
    obtain ⟨i4, hi4, _⟩ := u32_mul_ok (x := UScalar.cast .U32 (Slice.len bytes)) (y := 8#u32)
      (by rw [hcast2, u32_max_eq]; change bytes.length * 8 ≤ 4294967295; omega)
    rw [hi4, bind_tc_ok]
    exact copy_from_buf_total cells dst bytes 0#u32 i4

/-- Exact refinement of `write_bytes_bits`: iff `dst + 8 * bytes.length` fits in
`8 * cells.length` and `U32.max`, returns `Ok ()`, writes all `8 * bytes.length`
MSB-first bits of `bytes` into `cells[dst .. dst + 8 * bytes.length)`, and
preserves all bits outside. -/
theorem write_bytes_bits_refines
    (cells : Slice Std.U8) (dst : Std.U32) (bytes : Slice Std.U8) :
    ∃ res cells', bit_machine.write_bytes_bits cells dst bytes = ok (res, cells') ∧
      if dst.val + 8 * bytes.length ≤ 8 * cells.length ∧
         dst.val + 8 * bytes.length ≤ U32.max then
        res = core.result.Result.Ok () ∧
        cells'.length = cells.length ∧
        (∀ k, k < 8 * bytes.length → bitAt cells' (dst.val + k) = bitAt bytes k) ∧
        (∀ q, ¬ (dst.val ≤ q ∧ q < dst.val + 8 * bytes.length) →
          bitAt cells' q = bitAt cells q)
      else
        res = core.result.Result.Err bit_machine.ExecError.OutOfBounds ∧
        cells' = cells := by
  unfold bit_machine.write_bytes_bits
  obtain ⟨i1, hi1, hi1_val⟩ := u32_div_ok core.num.U32.MAX (y := 8#u32) (by decide)
  simp only [slice_len_ok, hi1, lift, bind_tc_ok]
  have hcast1 : (UScalar.cast .Usize i1).val = 536870911 := by
    rw [U32.cast_Usize_val_eq, hi1_val, u32_max_val]; rfl
  by_cases hgt : Slice.len bytes > UScalar.cast .Usize i1
  · have hbig : 536870911 < bytes.length := by
      have : (UScalar.cast .Usize i1).val < (Slice.len bytes).val := hgt
      rw [Slice.len_val, hcast1] at this; exact this
    have hnot : ¬ (dst.val + 8 * bytes.length ≤ 8 * cells.length ∧
        dst.val + 8 * bytes.length ≤ U32.max) := by rw [u32_max_eq]; omega
    exact ⟨core.result.Result.Err bit_machine.ExecError.OutOfBounds, cells,
      by simp [hgt], by rw [if_neg hnot]; exact ⟨rfl, rfl⟩⟩
  · simp only [hgt, ↓reduceIte]
    have hle : bytes.length ≤ 536870911 := by
      have : ¬ ((UScalar.cast .Usize i1).val < (Slice.len bytes).val) := hgt
      rw [Slice.len_val, hcast1] at this; omega
    have hcast2 : (UScalar.cast .U32 (Slice.len bytes)).val = bytes.length := by
      rw [← Slice.len_val]
      apply UScalar.cast_val_mod_pow_of_inBounds_eq
      change (Slice.len bytes).val < 2 ^ 32
      rw [Slice.len_val]; omega
    obtain ⟨i4, hi4, hi4_val⟩ := u32_mul_ok (x := UScalar.cast .U32 (Slice.len bytes)) (y := 8#u32)
      (by rw [hcast2, u32_max_eq]; change bytes.length * 8 ≤ 4294967295; omega)
    have hi4_eq : i4.val = 8 * bytes.length := by
      rw [hi4_val, hcast2]; change bytes.length * 8 = 8 * bytes.length; omega
    rw [hi4, bind_tc_ok]
    obtain ⟨res, cells', hcopy, hspec⟩ := copy_from_buf_refines cells dst bytes 0#u32 i4
    refine ⟨res, cells', hcopy, ?_⟩
    have h0val : (0#u32).val = 0 := rfl
    have hiff : ((0#u32).val + i4.val ≤ 8 * bytes.length ∧
        dst.val + i4.val ≤ 8 * cells.length ∧
        (0#u32).val + i4.val ≤ U32.max ∧
        dst.val + i4.val ≤ U32.max) ↔
        (dst.val + 8 * bytes.length ≤ 8 * cells.length ∧
         dst.val + 8 * bytes.length ≤ U32.max) := by
      rw [h0val, hi4_eq, u32_max_eq]; omega
    by_cases hcond : dst.val + 8 * bytes.length ≤ 8 * cells.length ∧
        dst.val + 8 * bytes.length ≤ U32.max
    · rw [if_pos (hiff.mpr hcond)] at hspec
      rw [if_pos hcond]
      obtain ⟨hres, hlen, hbits, hpres⟩ := hspec
      refine ⟨hres, hlen, ?_, ?_⟩
      · intro k hk
        have hb := hbits k (by omega)
        rwa [h0val, Nat.zero_add] at hb
      · intro q hq
        exact hpres q (by omega)
    · rw [if_neg (fun h => hcond (hiff.mp h))] at hspec
      rw [if_neg hcond]
      exact hspec

/-! ### CMR-bits bridge lemma (`hash256_bytes_match_encode`) -/

private theorem wordToBytes_getLsbD (w : BitVec 32) (j b : Nat) (hj : j < 4) (hb : b < 8) :
    ((Simplicity.Hash256.wordToBytes w)[j]'(by simp [Simplicity.Hash256.wordToBytes]; omega)).getLsbD b =
      w.getLsbD (8 * (3 - j) + b) := by
  match j with
  | 0 | 1 | 2 | 3 =>
    simp only [Simplicity.Hash256.wordToBytes, List.getElem_cons_succ, List.getElem_cons_zero,
      BitVec.getLsbD_extractLsb', decide_eq_true hb, Bool.true_and]
  | j + 4 => omega

private theorem bv_append_getLsbD_lt {m n : Nat} (a : BitVec m) (b : BitVec n)
    {i : Nat} (hi : i < n) : (a ++ b).getLsbD i = b.getLsbD i := by
  rw [BitVec.getLsbD_append, if_pos hi]

private theorem bv_append_getLsbD_ge {m n : Nat} (a : BitVec m) (b : BitVec n)
    {i : Nat} (hi : ¬ (i < n)) : (a ++ b).getLsbD i = a.getLsbD (i - n) := by
  rw [BitVec.getLsbD_append, if_neg hi]

private theorem list_getElem_append_left4 {α : Type} (l₁ l₂ : List α)
    (hl₁ : l₁.length = 4) {idx : Nat} (h : idx < (l₁ ++ l₂).length) (hlt : idx < 4) :
    (l₁ ++ l₂)[idx]'h = l₁[idx]'(by omega) := by
  rw [List.getElem_append_left (by omega)]

private theorem list_getElem_append_right4 {α : Type} (l₁ l₂ : List α)
    (hl₁ : l₁.length = 4) {idx : Nat} (h : idx < (l₁ ++ l₂).length) (hge : ¬ (idx < 4)) :
    (l₁ ++ l₂)[idx]'h = l₂[idx - 4]'(by rw [List.length_append, hl₁] at h; omega) := by
  rw [List.getElem_append_right (by omega)]
  simp only [hl₁]

private theorem hash256_toBytes_getLsbD (h : Simplicity.Hash256) (k : Nat) (hk : k < 256) :
    (h.toBytes[k / 8]'(by rw [h.toBytes_length]; omega)).getLsbD (7 - k % 8) =
      h.toBitVec.getLsbD (255 - k) := by
  rcases h with ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩
  have hbit : 7 - k % 8 < 8 := by omega
  have hlen : ∀ w : BitVec 32, (Simplicity.Hash256.wordToBytes w).length = 4 := fun _ => rfl
  simp only [Simplicity.Hash256.toBytes, Simplicity.Hash256.toBitVec, List.append_assoc]
  by_cases c0 : k / 8 < 4
  · rw [list_getElem_append_left4 _ _ (hlen w0) _ c0, wordToBytes_getLsbD _ _ _ c0 hbit,
        bv_append_getLsbD_ge _ _ (by omega), bv_append_getLsbD_ge _ _ (by omega),
        bv_append_getLsbD_ge _ _ (by omega), bv_append_getLsbD_ge _ _ (by omega),
        bv_append_getLsbD_ge _ _ (by omega), bv_append_getLsbD_ge _ _ (by omega),
        bv_append_getLsbD_ge _ _ (by omega)]
    exact congrArg w0.getLsbD (by omega)
  · rw [list_getElem_append_right4 _ _ (hlen w0) _ c0]
    by_cases c1 : k / 8 - 4 < 4
    · rw [list_getElem_append_left4 _ _ (hlen w1) _ c1, wordToBytes_getLsbD _ _ _ c1 hbit,
          bv_append_getLsbD_ge _ _ (by omega), bv_append_getLsbD_ge _ _ (by omega),
          bv_append_getLsbD_ge _ _ (by omega), bv_append_getLsbD_ge _ _ (by omega),
          bv_append_getLsbD_ge _ _ (by omega), bv_append_getLsbD_ge _ _ (by omega),
          bv_append_getLsbD_lt _ _ (by omega)]
      exact congrArg w1.getLsbD (by omega)
    · rw [list_getElem_append_right4 _ _ (hlen w1) _ c1]
      by_cases c2 : k / 8 - 4 - 4 < 4
      · rw [list_getElem_append_left4 _ _ (hlen w2) _ c2, wordToBytes_getLsbD _ _ _ c2 hbit,
            bv_append_getLsbD_ge _ _ (by omega), bv_append_getLsbD_ge _ _ (by omega),
            bv_append_getLsbD_ge _ _ (by omega), bv_append_getLsbD_ge _ _ (by omega),
            bv_append_getLsbD_ge _ _ (by omega), bv_append_getLsbD_lt _ _ (by omega)]
        exact congrArg w2.getLsbD (by omega)
      · rw [list_getElem_append_right4 _ _ (hlen w2) _ c2]
        by_cases c3 : k / 8 - 4 - 4 - 4 < 4
        · rw [list_getElem_append_left4 _ _ (hlen w3) _ c3, wordToBytes_getLsbD _ _ _ c3 hbit,
              bv_append_getLsbD_ge _ _ (by omega), bv_append_getLsbD_ge _ _ (by omega),
              bv_append_getLsbD_ge _ _ (by omega), bv_append_getLsbD_ge _ _ (by omega),
              bv_append_getLsbD_lt _ _ (by omega)]
          exact congrArg w3.getLsbD (by omega)
        · rw [list_getElem_append_right4 _ _ (hlen w3) _ c3]
          by_cases c4 : k / 8 - 4 - 4 - 4 - 4 < 4
          · rw [list_getElem_append_left4 _ _ (hlen w4) _ c4, wordToBytes_getLsbD _ _ _ c4 hbit,
                bv_append_getLsbD_ge _ _ (by omega), bv_append_getLsbD_ge _ _ (by omega),
                bv_append_getLsbD_ge _ _ (by omega), bv_append_getLsbD_lt _ _ (by omega)]
            exact congrArg w4.getLsbD (by omega)
          · rw [list_getElem_append_right4 _ _ (hlen w4) _ c4]
            by_cases c5 : k / 8 - 4 - 4 - 4 - 4 - 4 < 4
            · rw [list_getElem_append_left4 _ _ (hlen w5) _ c5, wordToBytes_getLsbD _ _ _ c5 hbit,
                  bv_append_getLsbD_ge _ _ (by omega), bv_append_getLsbD_ge _ _ (by omega),
                  bv_append_getLsbD_lt _ _ (by omega)]
              exact congrArg w5.getLsbD (by omega)
            · rw [list_getElem_append_right4 _ _ (hlen w5) _ c5]
              by_cases c6 : k / 8 - 4 - 4 - 4 - 4 - 4 - 4 < 4
              · rw [list_getElem_append_left4 _ _ (hlen w6) _ c6, wordToBytes_getLsbD _ _ _ c6 hbit,
                    bv_append_getLsbD_ge _ _ (by omega), bv_append_getLsbD_lt _ _ (by omega)]
                exact congrArg w6.getLsbD (by omega)
              · rw [list_getElem_append_right4 _ _ (hlen w6) _ c6]
                have c7 : k / 8 - 4 - 4 - 4 - 4 - 4 - 4 - 4 < 4 := by omega
                rw [wordToBytes_getLsbD _ _ _ c7 hbit, bv_append_getLsbD_lt _ _ (by omega)]
                exact congrArg w7.getLsbD (by omega)

/-- **CMR-bits bridge lemma**: for any `h : Simplicity.Hash256` and 32-byte
array `arr` whose bytes match `h.toBytes`, the 256 MSB-first bits of
`Array.to_slice arr` match `Simplicity.BitMachine.encode ((Ty.wordEquiv 8).invFun h.toBitVec)`
at offset `0`. -/
theorem hash256_bytes_match_encode (h : Simplicity.Hash256) (arr : Array Std.U8 32#usize)
    (hbytes : toBytesList arr = h.toBytes) :
    CellsMatch (Array.to_slice arr) 0
      (Simplicity.BitMachine.encode ((Simplicity.Ty.wordEquiv 8).invFun h.toBitVec)) := by
  intro k hk b hget
  have hlen : (Simplicity.BitMachine.encode ((Simplicity.Ty.wordEquiv 8).invFun h.toBitVec)).length =
      256 := Simplicity.BitMachine.encode_word_length 8 h.toBitVec
  have hk256 : k < 256 := by omega
  rw [List.getElem?_eq_getElem hk,
      Simplicity.BitMachine.encode_wordEquiv_bit 8 h.toBitVec k hk256,
      Option.some.injEq, Option.some.injEq] at hget
  subst hget
  have hsl_len : (Array.to_slice arr).length = 32 := by
    simp only [Array.to_slice, Slice.length, arr.property]; rfl
  have hdiv : k / 8 < (Array.to_slice arr).length := by omega
  simp only [Nat.zero_add, bitAt, hdiv, ↓reduceDIte]
  have hbyte : ((Array.to_slice arr).val[k / 8]'hdiv).bv =
      h.toBytes[k / 8]'(by rw [h.toBytes_length]; omega) := by
    have hidx : k / 8 < (toBytesList arr).length := by rw [toBytesList_length]; change k / 8 < 32; omega
    have h1 : (toBytesList arr)[k / 8]'hidx =
        (h.toBytes)[k / 8]'(by rw [h.toBytes_length]; omega) := by
      simp [hbytes]
    simpa only [toBytesList, List.getElem_map, Array.to_slice] using h1
  rw [hbyte, hash256_toBytes_getLsbD h k hk256]

/-! ### 2. Exact step budget `execSteps` and witness/word payload invariant `PayloadsWf` -/

/-- Exact worst-case `while regs.stack_len > 0` iteration count of
`simplicity_core::bit_machine::exec_into` for a `Simplicity.Term`. -/
def execSteps {J : Simplicity.Ty → Simplicity.Ty → Type} :
    {A B : Simplicity.Ty} → Simplicity.Term J A B → Nat
  | _, _, .iden | _, _, .unit | _, _, .witness _ | _, _, .fail _ _
  | _, _, .word _ _ | _, _, .jet _ => 1
  | _, _, .injl t | _, _, .injr t | _, _, .take t => 1 + execSteps t
  | _, _, .drop t | _, _, .assertl t _ | _, _, .assertr _ t => 2 + execSteps t
  | _, _, .case s t => 2 + max (execSteps s) (execSteps t)
  | _, _, .pair s t => 1 + execSteps s + execSteps t
  | _, _, .comp s t => 3 + execSteps s + execSteps t
  | _, _, .disconnect s t => 5 + execSteps s + execSteps t

theorem execSteps_pos {J : Simplicity.Ty → Simplicity.Ty → Type}
    {A B : Simplicity.Ty} (t : Simplicity.Term J A B) :
    1 ≤ execSteps t := by
  induction t with
  | iden | unit | witness _ | fail _ _ | word _ _ | jet _ => exact Nat.le_refl 1
  | injl _ _ | injr _ _ | take _ _ | drop _ _ | assertl _ _ _ | assertr _ _ _ =>
      simp only [execSteps]; omega
  | case _ _ _ _ | pair _ _ _ _ | comp _ _ _ _ | disconnect _ _ _ _ =>
      simp only [execSteps]; omega

@[simp] theorem execSteps_castTerm {J : Simplicity.Ty → Simplicity.Ty → Type}
    {A A' B B' : Simplicity.Ty} (hA : A = A') (hB : B = B')
    (t : Simplicity.Term J A B) :
    execSteps (castTerm hA hB t) = execSteps t := by
  subst hA; subst hB; rfl

@[simp] theorem translate_castTerm {J : Simplicity.Ty → Simplicity.Ty → Type} {Env : Type}
    (js : Simplicity.JetSem J Env) (env : Env)
    {A A' B B' : Simplicity.Ty} (hA : A = A') (hB : B = B')
    (t : Simplicity.Term J A B) :
    Simplicity.BitMachine.translate js env (castTerm hA hB t) =
      Simplicity.BitMachine.translate js env t := by
  subst hA; subst hB; rfl

/-- Witness and constant-word payload buffer correspondence for a DAG node arena:
- Every live `OP_WITNESS` node denoting `.witness b` stores its target width in
  `nd.right` and has `encode b` in `witness_bits` at bit offset `nd.left` within
  bounds (`≤ 8 * witness_bits.length` and `≤ U32.max`).
- Every live `OP_WORD` node denoting `castTerm hU hW (.word n w)` has
  `encode ((Ty.wordEquiv n).invFun w)` in `word_bits` at bit offset `nd.left`
  within bounds (`≤ 8 * word_bits.length` and `≤ U32.max`). -/
structure PayloadsWf
    {J : Simplicity.Ty → Simplicity.Ty → Type}
    {tyLen : Nat} (tyDenote : Fin tyLen → Simplicity.Ty)
    (nodes : Slice node.Node) (nodeLen : Nat)
    (srcIdx tgtIdx : Fin nodeLen → Fin tyLen)
    (denote : (i : Fin nodeLen) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i)))
    (witness_bits word_bits : Slice Std.U8) : Prop where
  witness_wf : ∀ (i : Fin nodeLen) (hi : i.val < nodes.length)
    (b : (tyDenote (tgtIdx i)).Sem),
    (nodes.val[i.val]'hi).op = node.OP_WITNESS →
    denote i = .witness b →
    let nd := nodes.val[i.val]'hi
    nd.right.val = (tyDenote (tgtIdx i)).bitSize ∧
    nd.left.val + nd.right.val ≤ 8 * witness_bits.length ∧
    nd.left.val + nd.right.val ≤ U32.max ∧
    CellsMatch witness_bits nd.left.val (Simplicity.BitMachine.encode b)
  word_wf : ∀ (i : Fin nodeLen) (hi : i.val < nodes.length)
    (n : Nat) (w : BitVec (2 ^ n))
    (hsrc : Simplicity.Ty.unit = tyDenote (srcIdx i))
    (htgt : Simplicity.Ty.word n = tyDenote (tgtIdx i)),
    (nodes.val[i.val]'hi).op = node.OP_WORD →
    denote i = castTerm hsrc htgt (.word n w) →
    let nd := nodes.val[i.val]'hi
    nd.left.val + 2 ^ n ≤ 8 * word_bits.length ∧
    nd.left.val + 2 ^ n ≤ U32.max ∧
    CellsMatch word_bits nd.left.val
      (Simplicity.BitMachine.encode ((Simplicity.Ty.wordEquiv n).invFun w))

/-! ### Pluggable Jet Execution Interface (`CoreJetCompatible`) -/

/-- Compatibility interface bridging an abstract Simplicity jet family `(J, Env, js, env, jetId)`
to the concrete `jets.core` dispatch called by `bit_machine.exec_jet`.
Any future Phase 2/3/5 jet family plugs into the full Bit Machine refinement proof by supplying
this 3-field instance with zero duplication of `exec_into_refines_eval`. -/
structure CoreJetCompatible {J : Simplicity.Ty → Simplicity.Ty → Type} {Env : Type}
    (js : Simplicity.JetSem J Env) (env : Env)
    (jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32) : Prop where
  in_bits : ∀ {A B : Simplicity.Ty} (j : J A B),
    ∃ n : Std.U32, jets.core.core_jet_in_bits (jetId j) = ok (core.result.Result.Ok n) ∧
      n.val = A.bitSize
  out_bits : ∀ {A B : Simplicity.Ty} (j : J A B),
    ∃ n : Std.U32, jets.core.core_jet_out_bits (jetId j) = ok (core.result.Result.Ok n) ∧
      n.val = B.bitSize
  exec : ∀ {A B : Simplicity.Ty} (j : J A B) (cells : Slice Std.U8) (r w : Std.U32)
      (a : A.Sem),
    r.val + A.bitSize ≤ min (8 * cells.length) U32.max →
    w.val + B.bitSize ≤ min (8 * cells.length) U32.max →
    CellsMatch cells r.val (Simplicity.BitMachine.encode a) →
    ∃ res cells',
      jets.core.exec_core_jet (jetId j) cells r w = ok (res, cells') ∧
      match js.sem j env a with
      | none =>
          res = core.result.Result.Err jets.JetError.Failed ∧ cells' = cells
      | some b =>
          (∃ n : Std.U32, res = core.result.Result.Ok n ∧ n.val = B.bitSize) ∧
          cells'.length = cells.length ∧
          CellsMatch cells' w.val (Simplicity.BitMachine.encode b) ∧
          ∀ q, (q < w.val ∨ w.val + B.bitSize ≤ q) → bitAt cells' q = bitAt cells q

/-- Trivial instance for the empty jet family (`PEmpty`), recovering jet-free refinement. -/
theorem CoreJetCompatible.empty {Env : Type} (env : Env) :
    CoreJetCompatible (Simplicity.JetSem.empty (Env := Env)) env (fun j => nomatch j) where
  in_bits j := nomatch j
  out_bits j := nomatch j
  exec j := nomatch j

/-- Concrete instance for all 11 core jets (`Simplicity.CoreJet`), discharged directly from
`Verification.Jets`. -/
theorem CoreJetCompatible.coreJet :
    CoreJetCompatible Simplicity.CoreJet.jetSem () coreJetId where
  in_bits j := ⟨_, core_jet_in_bits_refines j, by cases j <;> decide⟩
  out_bits j := ⟨_, core_jet_out_bits_refines j, by cases j <;> decide⟩
  exec j cells r w a hr hw hin := by
    obtain ⟨res, cells', hrun, hpost⟩ := exec_core_jet_refines j cells r w a hr hw hin
    refine ⟨res, cells', hrun, ?_⟩
    cases he : Simplicity.CoreJet.eval j a with
    | none => simpa only [Simplicity.CoreJet.jetSem, he] using hpost
    | some b =>
      simp only [Simplicity.CoreJet.jetSem, he] at hpost ⊢
      obtain ⟨rfl, hlen, hcm, hpres⟩ := hpost
      exact ⟨⟨_, rfl, by cases j <;> decide⟩, hlen, hcm, hpres⟩

/-- `jets.core.CORE_JET_COSTS` refines `Simplicity.CoreJet.jetCost` for `compute_bounds_into_refines`. -/
theorem coreJetCosts_wf :
    JetCostsWf coreJetId Simplicity.CoreJet.jetCost (Array.to_slice jets.core.CORE_JET_COSTS) := by
  intro A B j
  have hlen : (Array.to_slice jets.core.CORE_JET_COSTS).length = 11 := by
    simp only [Array.to_slice, Slice.length, jets.core.CORE_JET_COSTS.property]; decide
  have hlt : (coreJetId j).val < (Array.to_slice jets.core.CORE_JET_COSTS).length := by
    rw [hlen, coreJetId_val]; exact j.id_lt
  refine ⟨hlt, ?_⟩
  simpa only [Array.to_slice, coreJetId_val, Simplicity.CoreJet.jetCost] using core_jet_costs_getElem j

/-! ### 3. Concrete-to-abstract Bit Machine state refinement (`RefinesState`) -/

/-- Concrete frame `f` matches abstract `ReadFrame` `rf` over `cells`:
`f.start + rf.prevData.length = f.cursor`, `f.cursor + rf.nextData.length = f.end`,
`f._pad = 0`, and all defined cells of `rf.prevData.reverse ++ rf.nextData`
match `cells` starting at `f.start`. -/
structure ReadFrameMatches (cells : Slice Std.U8) (f : bit_machine.Frame)
    (rf : Simplicity.BitMachine.ReadFrame) : Prop where
  cursor_eq : f.start.val + rf.prevData.length = f.cursor.val
  end_eq : f.cursor.val + rf.nextData.length = f.«end».val
  pad_zero : f._pad = 0#u32
  cells_match : CellsMatch cells f.start.val (rf.prevData.reverse ++ rf.nextData)

/-- Concrete frame `f` matches abstract `WriteFrame` `wf` over `cells`:
`f.start + wf.writeData.length = f.cursor`, `f.cursor + wf.writeEmpty = f.end`,
`f._pad = 0`, and all defined cells of `wf.writeData.reverse` match `cells`
starting at `f.start`. -/
structure WriteFrameMatches (cells : Slice Std.U8) (f : bit_machine.Frame)
    (wf : Simplicity.BitMachine.WriteFrame) : Prop where
  cursor_eq : f.start.val + wf.writeData.length = f.cursor.val
  end_eq : f.cursor.val + wf.writeEmpty = f.«end».val
  pad_zero : f._pad = 0#u32
  cells_match : CellsMatch cells f.start.val wf.writeData.reverse

/-- Pairwise disjointness of two half-open frame intervals `[f₁.start, f₁.end)`
and `[f₂.start, f₂.end)`. -/
def FramesDisjoint (f₁ f₂ : bit_machine.Frame) : Prop :=
  f₁.«end».val ≤ f₂.start.val ∨ f₂.«end».val ≤ f₁.start.val

theorem FramesDisjoint.symm {f₁ f₂ : bit_machine.Frame} (h : FramesDisjoint f₁ f₂) :
    FramesDisjoint f₂ f₁ :=
  h.elim Or.inr Or.inl

theorem ReadFrameMatches.size_eq {cells : Slice Std.U8} {f : bit_machine.Frame}
    {rf : Simplicity.BitMachine.ReadFrame} (h : ReadFrameMatches cells f rf) :
    f.start.val + Simplicity.BitMachine.readSize rf = f.«end».val := by
  simp only [Simplicity.BitMachine.readSize]
  have := h.cursor_eq; have := h.end_eq; omega

theorem WriteFrameMatches.size_eq {cells : Slice Std.U8} {f : bit_machine.Frame}
    {wf : Simplicity.BitMachine.WriteFrame} (h : WriteFrameMatches cells f wf) :
    f.start.val + Simplicity.BitMachine.writeSize wf = f.«end».val := by
  simp only [Simplicity.BitMachine.writeSize]
  have := h.cursor_eq; have := h.end_eq; omega

theorem ReadFrameMatches.cells_next {cells : Slice Std.U8} {f : bit_machine.Frame}
    {rf : Simplicity.BitMachine.ReadFrame} (h : ReadFrameMatches cells f rf) :
    CellsMatch cells f.cursor.val rf.nextData := by
  have hr := h.cells_match.append_right
  rwa [List.length_reverse, h.cursor_eq] at hr

theorem ReadFrameMatches.congr_cells {cells cells' : Slice Std.U8} {f : bit_machine.Frame}
    {rf : Simplicity.BitMachine.ReadFrame}
    (heq : ∀ q, f.start.val ≤ q → q < f.«end».val → bitAt cells' q = bitAt cells q)
    (h : ReadFrameMatches cells f rf) :
    ReadFrameMatches cells' f rf where
  cursor_eq := h.cursor_eq
  end_eq := h.end_eq
  pad_zero := h.pad_zero
  cells_match := h.cells_match.congr_range fun k hk => by
    rw [List.length_append, List.length_reverse] at hk
    have := h.cursor_eq; have := h.end_eq
    exact heq (f.start.val + k) (by omega) (by omega)

theorem WriteFrameMatches.congr_cells {cells cells' : Slice Std.U8} {f : bit_machine.Frame}
    {wf : Simplicity.BitMachine.WriteFrame}
    (heq : ∀ q, f.start.val ≤ q → q < f.cursor.val → bitAt cells' q = bitAt cells q)
    (h : WriteFrameMatches cells f wf) :
    WriteFrameMatches cells' f wf where
  cursor_eq := h.cursor_eq
  end_eq := h.end_eq
  pad_zero := h.pad_zero
  cells_match := h.cells_match.congr_range fun k hk => by
    rw [List.length_reverse] at hk
    have := h.cursor_eq
    exact heq (f.start.val + k) (by omega) (by omega)

/-- Concrete-to-abstract Bit Machine state refinement relating caller-owned
buffers `(cells, read_frames, write_frames, regs)` to an abstract
`s : Simplicity.BitMachine.RunState`:
- exact live frame counts (`read_len = inactiveReadFrames.length + 1`,
  `write_len = inactiveWriteFrames.length + 1`) within slice capacities;
- exact allocated cell watermark `cell_top = runStateCells s ≤ 8 * cells.length`;
- cell-level agreement for active and inactive read/write frames in LIFO order;
- every live frame lies within `[0, cell_top]` and all live frames are pairwise
  disjoint. -/
structure RefinesState
    (cells : Slice Std.U8)
    (read_frames write_frames : Slice bit_machine.Frame)
    (regs : bit_machine.Regs)
    (s : Simplicity.BitMachine.RunState) : Prop where
  read_len_eq : regs.read_len.val = s.inactiveReadFrames.length + 1
  write_len_eq : regs.write_len.val = s.inactiveWriteFrames.length + 1
  read_len_le : regs.read_len.val ≤ read_frames.length
  write_len_le : regs.write_len.val ≤ write_frames.length
  cell_top_eq : regs.cell_top.val = Simplicity.BitMachine.runStateCells s
  cell_top_le : regs.cell_top.val ≤ 8 * cells.length
  active_read :
    ReadFrameMatches cells
      (read_frames.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < read_frames.length by omega))
      s.activeReadFrame
  inactive_reads : ∀ (j : Nat) (hj : j < regs.read_len.val - 1),
    ReadFrameMatches cells
      (read_frames.val[j]'(show j < read_frames.length by omega))
      (s.inactiveReadFrames[regs.read_len.val - 2 - j]'(by omega))
  active_write :
    WriteFrameMatches cells
      (write_frames.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < write_frames.length by omega))
      s.activeWriteFrame
  inactive_writes : ∀ (j : Nat) (hj : j < regs.write_len.val - 1),
    WriteFrameMatches cells
      (write_frames.val[j]'(show j < write_frames.length by omega))
      (s.inactiveWriteFrames[regs.write_len.val - 2 - j]'(by omega))
  read_end_le : ∀ (j : Nat) (hj : j < regs.read_len.val),
    (read_frames.val[j]'(show j < read_frames.length by omega)).«end».val ≤ regs.cell_top.val
  write_end_le : ∀ (j : Nat) (hj : j < regs.write_len.val),
    (write_frames.val[j]'(show j < write_frames.length by omega)).«end».val ≤ regs.cell_top.val
  read_disjoint : ∀ (i j : Nat) (hi : i < regs.read_len.val) (hj : j < regs.read_len.val),
    i ≠ j → FramesDisjoint
      (read_frames.val[i]'(show i < read_frames.length by omega))
      (read_frames.val[j]'(show j < read_frames.length by omega))
  write_disjoint : ∀ (i j : Nat) (hi : i < regs.write_len.val) (hj : j < regs.write_len.val),
    i ≠ j → FramesDisjoint
      (write_frames.val[i]'(show i < write_frames.length by omega))
      (write_frames.val[j]'(show j < write_frames.length by omega))
  rw_disjoint : ∀ (i j : Nat) (hi : i < regs.read_len.val) (hj : j < regs.write_len.val),
    FramesDisjoint
      (read_frames.val[i]'(show i < read_frames.length by omega))
      (write_frames.val[j]'(show j < write_frames.length by omega))

theorem RefinesState.frames_eq {cells : Slice Std.U8}
    {rf wf : Slice bit_machine.Frame} {regs : bit_machine.Regs}
    {s : Simplicity.BitMachine.RunState}
    (h : RefinesState cells rf wf regs s) :
    regs.read_len.val + regs.write_len.val = Simplicity.BitMachine.runStateFrames s := by
  simp only [Simplicity.BitMachine.runStateFrames]
  have := h.read_len_eq; have := h.write_len_eq; omega

theorem RefinesState.with_stack_len {cells : Slice Std.U8}
    {rf wf : Slice bit_machine.Frame} {regs : bit_machine.Regs}
    {s : Simplicity.BitMachine.RunState} (sl : Std.U32)
    (h : RefinesState cells rf wf regs s) :
    RefinesState cells rf wf { regs with stack_len := sl } s where
  read_len_eq := h.read_len_eq
  write_len_eq := h.write_len_eq
  read_len_le := h.read_len_le
  write_len_le := h.write_len_le
  cell_top_eq := h.cell_top_eq
  cell_top_le := h.cell_top_le
  active_read := h.active_read
  inactive_reads := h.inactive_reads
  active_write := h.active_write
  inactive_writes := h.inactive_writes
  read_end_le := h.read_end_le
  write_end_le := h.write_end_le
  read_disjoint := h.read_disjoint
  write_disjoint := h.write_disjoint
  rw_disjoint := h.rw_disjoint

/-- Master preservation lemma for updating the active write frame and writing
`writtenCells` into `[w.cursor, w.cursor + writtenCells.length)`. -/
private theorem RefinesState.advance_write
    {cells cells' : Slice Std.U8}
    {rf wf : Slice bit_machine.Frame} {regs : bit_machine.Regs}
    {s : Simplicity.BitMachine.RunState}
    (h : RefinesState cells rf wf regs s)
    (writtenCells : List Simplicity.BitMachine.Cell)
    (hn : writtenCells.length ≤ s.activeWriteFrame.writeEmpty)
    (hlen' : cells'.length = cells.length)
    (c : Std.U32)
    (idx : Std.Usize) (hidx : idx.val = regs.write_len.val - 1)
    (hc : c.val = (wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by have := h.write_len_eq; have := h.write_len_le; omega)).cursor.val + writtenCells.length)
    (hmatch : CellsMatch cells'
      (wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by have := h.write_len_eq; have := h.write_len_le; omega)).cursor.val
      writtenCells)
    (hpres : ∀ q,
      ¬ ((wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by have := h.write_len_eq; have := h.write_len_le; omega)).cursor.val ≤ q ∧
         q < (wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by have := h.write_len_eq; have := h.write_len_le; omega)).cursor.val + writtenCells.length) →
      bitAt cells' q = bitAt cells q) :
    let w := wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by have := h.write_len_eq; have := h.write_len_le; omega)
    RefinesState cells' rf (wf.set idx { w with cursor := c, _pad := 0#u32 }) regs
      { s with activeWriteFrame :=
          ⟨writtenCells.reverse ++ s.activeWriteFrame.writeData,
           s.activeWriteFrame.writeEmpty - writtenCells.length⟩ } := by
  have hw_pos : 1 ≤ regs.write_len.val := by have := h.write_len_eq; omega
  have hr_pos : 1 ≤ regs.read_len.val := by have := h.read_len_eq; omega
  intro w
  let w' : bit_machine.Frame := { w with cursor := c, _pad := 0#u32 }
  let wf' := wf.set idx w'
  have hwf'_len : wf'.length = wf.length := Slice.set_length _ _ _
  have hw_match : WriteFrameMatches cells w s.activeWriteFrame := h.active_write
  have hc' : c.val = w.cursor.val + writtenCells.length := hc
  have hpres' : ∀ q, ¬ (w.cursor.val ≤ q ∧ q < w.cursor.val + writtenCells.length) →
      bitAt cells' q = bitAt cells q := hpres
  have hw_start_le : w.start.val ≤ w.cursor.val := by have := hw_match.cursor_eq; omega
  have hc_le_end : c.val ≤ w.«end».val := by have := hw_match.end_eq; omega
  have hcells_eq :
      Simplicity.BitMachine.runStateCells
        { s with activeWriteFrame :=
            ⟨writtenCells.reverse ++ s.activeWriteFrame.writeData,
             s.activeWriteFrame.writeEmpty - writtenCells.length⟩ } =
      Simplicity.BitMachine.runStateCells s := by
    simp only [Simplicity.BitMachine.runStateCells, Simplicity.BitMachine.writeSize,
      List.length_append, List.length_reverse]
    omega
  have hwf_at : ∀ (j : Nat) (hj : j < regs.write_len.val),
      wf'.val[j]'(show j < wf'.length by have := h.write_len_le; omega) =
        if j = regs.write_len.val - 1 then w'
        else wf.val[j]'(show j < wf.length by have := h.write_len_le; omega) := by
    intro j hj
    by_cases hjeq : j = regs.write_len.val - 1
    · simp only [hjeq, ↓reduceIte, wf', Slice.set_val_eq, hidx]
      simp
    · simp only [hjeq, ↓reduceIte, wf', Slice.set_val_eq, hidx]
      simp [show regs.write_len.val - 1 ≠ j by omega]
  have hframe_disj_pres : ∀ (f : bit_machine.Frame),
      FramesDisjoint f w →
      ∀ q, f.start.val ≤ q → q < f.«end».val → bitAt cells' q = bitAt cells q := by
    intro f hdisj q hq1 hq2
    apply hpres'
    rcases hdisj with hle | hge <;> omega
  refine
    { read_len_eq := h.read_len_eq
      write_len_eq := h.write_len_eq
      read_len_le := h.read_len_le
      write_len_le := by rw [hwf'_len]; exact h.write_len_le
      cell_top_eq := by rw [hcells_eq]; exact h.cell_top_eq
      cell_top_le := by rw [hlen']; exact h.cell_top_le
      active_read := h.active_read.congr_cells
        (hframe_disj_pres _ (h.rw_disjoint (regs.read_len.val - 1) (regs.write_len.val - 1)
          (by omega) (by omega)))
      inactive_reads := fun j hj => (h.inactive_reads j hj).congr_cells
        (hframe_disj_pres _ (h.rw_disjoint j (regs.write_len.val - 1) (by omega) (by omega)))
      active_write := ?_
      inactive_writes := fun j hj => ?_
      read_end_le := h.read_end_le
      write_end_le := fun j hj => ?_
      read_disjoint := h.read_disjoint
      write_disjoint := fun i j hi hj hne => ?_
      rw_disjoint := fun i j hi hj => ?_ }
  · rw [hwf_at (regs.write_len.val - 1) (by omega), if_pos rfl]
    refine
      { cursor_eq := by
          simp only [w', List.length_append, List.length_reverse]
          have := hw_match.cursor_eq; omega
        end_eq := by
          simp only [w']; have := hw_match.end_eq; omega
        pad_zero := rfl
        cells_match := by
          simp only [w', List.reverse_append, List.reverse_reverse]
          have hprev : CellsMatch cells' w.start.val s.activeWriteFrame.writeData.reverse :=
            hw_match.cells_match.congr_range fun k hk => by
              rw [List.length_reverse] at hk
              apply hpres'
              have := hw_match.cursor_eq; omega
          have hlen_rev : w.start.val + s.activeWriteFrame.writeData.reverse.length = w.cursor.val := by
            rw [List.length_reverse]; exact hw_match.cursor_eq
          exact hprev.append (by rw [hlen_rev]; exact hmatch) }
  · rw [hwf_at j (by omega), if_neg (by omega)]
    exact (h.inactive_writes j hj).congr_cells fun q hq1 hq2 =>
      hframe_disj_pres _ (h.write_disjoint j (regs.write_len.val - 1) (by omega) (by omega) (by omega))
        q hq1 (by have := (h.inactive_writes j hj).end_eq; omega)
  · rw [hwf_at j hj]
    split
    · exact h.write_end_le (regs.write_len.val - 1) (by omega)
    · exact h.write_end_le j hj
  · rw [hwf_at i hi, hwf_at j hj]
    split <;> split
    · omega
    · rename_i hi_eq _
      subst hi_eq
      exact h.write_disjoint (regs.write_len.val - 1) j hi hj hne
    · rename_i _ hj_eq
      subst hj_eq
      exact h.write_disjoint i (regs.write_len.val - 1) hi hj hne
    · exact h.write_disjoint i j hi hj hne
  · rw [hwf_at j hj]
    split
    · rename_i hj_eq
      subst hj_eq
      exact h.rw_disjoint i (regs.write_len.val - 1) hi hj
    · exact h.rw_disjoint i j hi hj

/-- Master preservation lemma for moving the active read cursor within the
same active read frame (used by both `fwd` and `back`). -/
private theorem RefinesState.move_read_cursor
    {cells : Slice Std.U8}
    {rf wf : Slice bit_machine.Frame} {regs : bit_machine.Regs}
    {s : Simplicity.BitMachine.RunState}
    (h : RefinesState cells rf wf regs s)
    (rfNew : Simplicity.BitMachine.ReadFrame)
    (hrev : rfNew.prevData.reverse ++ rfNew.nextData =
      s.activeReadFrame.prevData.reverse ++ s.activeReadFrame.nextData)
    (hsize : Simplicity.BitMachine.readSize rfNew =
      Simplicity.BitMachine.readSize s.activeReadFrame)
    (c : Std.U32)
    (idx : Std.Usize) (hidx : idx.val = regs.read_len.val - 1)
    (hc : c.val =
      (rf.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf.length by have := h.read_len_eq; have := h.read_len_le; omega)).start.val +
        rfNew.prevData.length) :
    let r := rf.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf.length by have := h.read_len_eq; have := h.read_len_le; omega)
    RefinesState cells (rf.set idx { r with cursor := c, _pad := 0#u32 }) wf regs
      { s with activeReadFrame := rfNew } := by
  have hr_pos : 1 ≤ regs.read_len.val := by have := h.read_len_eq; omega
  intro r
  let r' : bit_machine.Frame := { r with cursor := c, _pad := 0#u32 }
  let rf' := rf.set idx r'
  have hrf'_len : rf'.length = rf.length := Slice.set_length _ _ _
  have hr_match : ReadFrameMatches cells r s.activeReadFrame := h.active_read
  have hc' : c.val = r.start.val + rfNew.prevData.length := hc
  have hcells_eq :
      Simplicity.BitMachine.runStateCells { s with activeReadFrame := rfNew } =
        Simplicity.BitMachine.runStateCells s := by
    simp only [Simplicity.BitMachine.runStateCells, hsize]
  have hrf_at : ∀ (j : Nat) (hj : j < regs.read_len.val),
      rf'.val[j]'(show j < rf'.length by have := h.read_len_le; omega) =
        if j = regs.read_len.val - 1 then r'
        else rf.val[j]'(show j < rf.length by have := h.read_len_le; omega) := by
    intro j hj
    by_cases hjeq : j = regs.read_len.val - 1
    · simp only [hjeq, ↓reduceIte, rf', Slice.set_val_eq, hidx]; simp
    · simp only [hjeq, ↓reduceIte, rf', Slice.set_val_eq, hidx]
      simp [show regs.read_len.val - 1 ≠ j by omega]
  refine
    { read_len_eq := h.read_len_eq
      write_len_eq := h.write_len_eq
      read_len_le := by rw [hrf'_len]; exact h.read_len_le
      write_len_le := h.write_len_le
      cell_top_eq := by rw [hcells_eq]; exact h.cell_top_eq
      cell_top_le := h.cell_top_le
      active_read := ?_
      inactive_reads := fun j hj => ?_
      active_write := h.active_write
      inactive_writes := h.inactive_writes
      read_end_le := fun j hj => ?_
      write_end_le := h.write_end_le
      read_disjoint := fun i j hi hj hne => ?_
      write_disjoint := h.write_disjoint
      rw_disjoint := fun i j hi hj => ?_ }
  · rw [hrf_at (regs.read_len.val - 1) (by omega), if_pos rfl]
    refine
      { cursor_eq := hc'.symm
        end_eq := by
          have := hr_match.size_eq
          simp only [Simplicity.BitMachine.readSize] at hsize this
          simp only [r']; omega
        pad_zero := rfl
        cells_match := by rw [hrev]; exact hr_match.cells_match }
  · rw [hrf_at j (by omega), if_neg (by omega)]
    exact h.inactive_reads j hj
  · rw [hrf_at j hj]
    split
    · exact h.read_end_le (regs.read_len.val - 1) (by omega)
    · exact h.read_end_le j hj
  · rw [hrf_at i hi, hrf_at j hj]
    split <;> split
    · omega
    · rename_i hi_eq _; subst hi_eq
      exact h.read_disjoint (regs.read_len.val - 1) j hi hj hne
    · rename_i _ hj_eq; subst hj_eq
      exact h.read_disjoint i (regs.read_len.val - 1) hi hj hne
    · exact h.read_disjoint i j hi hj hne
  · rw [hrf_at i hi]
    split
    · rename_i hi_eq; subst hi_eq
      exact h.rw_disjoint (regs.read_len.val - 1) j hi hj
    · exact h.rw_disjoint i j hi hj

/-! ### 4. Internal machine helpers: totality and exact specifications -/

private theorem top_spec (frames : Slice bit_machine.Frame) (len : Std.U32) :
    bit_machine.top frames len =
      if h0 : len.val = 0 then
        ok (core.result.Result.Err bit_machine.ExecError.FrameOrder)
      else if hge : len.val - 1 ≥ frames.length then
        ok (core.result.Result.Err bit_machine.ExecError.OutOfBounds)
      else
        ok (core.result.Result.Ok
          (frames.val[len.val - 1]'(show len.val - 1 < frames.length by omega))) := by
  unfold bit_machine.top
  by_cases h0 : len.val = 0
  · have hlen0 : len = 0#u32 := by rw [u32_eq_iff]; exact h0
    simp [hlen0]
  · have hlenne : len ≠ 0#u32 := by intro h; rw [h] at h0; exact h0 rfl
    simp only [h0, hlenne, ↓reduceDIte, ↓reduceIte]
    obtain ⟨i, hi, hi_val⟩ := u32_sub_ok (x := len) (y := 1#u32) (by change 1 ≤ len.val; omega)
    change i.val = len.val - 1 at hi_val
    have hcast : (UScalar.cast .Usize i).val = len.val - 1 := by
      rw [U32.cast_Usize_val_eq, hi_val]
    rw [hi, bind_tc_ok]
    simp only [lift, slice_len_ok, bind_tc_ok]
    by_cases hge : len.val - 1 ≥ frames.length
    · have hcond : UScalar.cast .Usize i ≥ Slice.len frames := by
        show (Slice.len frames).val ≤ (UScalar.cast .Usize i).val
        rw [Slice.len_val, hcast]; omega
      simp [hge, hcond]
    · have hcond : ¬ (UScalar.cast .Usize i ≥ Slice.len frames) := by
        show ¬ ((Slice.len frames).val ≤ (UScalar.cast .Usize i).val)
        rw [Slice.len_val, hcast]; omega
      have hlt : len.val - 1 < frames.val.length := show len.val - 1 < frames.length by omega
      have hget : Slice.index_usize frames (UScalar.cast .Usize i) =
          ok (frames.val[len.val - 1]'hlt) := by
        simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hcast, List.getElem?_eq_getElem hlt]
      simp [hge, hcond, hget]

private theorem top_ok {frames : Slice bit_machine.Frame} {len : Std.U32}
    (hpos : 1 ≤ len.val) (hle : len.val ≤ frames.length) :
    bit_machine.top frames len =
      ok (core.result.Result.Ok (frames.val[len.val - 1]'(show len.val - 1 < frames.length by omega))) := by
  rw [top_spec, dif_neg (by omega), dif_neg (by omega)]

private theorem top_total (frames : Slice bit_machine.Frame) (len : Std.U32) :
    ∃ res, bit_machine.top frames len = ok res := by
  rw [top_spec]; split <;> [exact ⟨_, rfl⟩; (split <;> exact ⟨_, rfl⟩)]

private theorem set_top_total (frames : Slice bit_machine.Frame) (len : Std.U32)
    (f : bit_machine.Frame) :
    ∃ res frames', bit_machine.set_top frames len f = ok (res, frames') := by
  unfold bit_machine.set_top
  by_cases h0 : len = 0#u32
  · exact ⟨core.result.Result.Err bit_machine.ExecError.FrameOrder, frames, by simp [h0]⟩
  · simp only [h0, ↓reduceIte]
    have hpos : 1 ≤ len.val := by
      by_contra h; apply h0; rw [u32_eq_iff]; change len.val = 0; omega
    obtain ⟨i, hi, _⟩ := u32_sub_ok (x := len) (y := 1#u32) (by change 1 ≤ len.val; omega)
    rw [hi, bind_tc_ok]
    simp only [lift, slice_len_ok, bind_tc_ok]
    by_cases hge : UScalar.cast .Usize i ≥ Slice.len frames
    · exact ⟨core.result.Result.Err bit_machine.ExecError.OutOfBounds, frames, by simp [hge]⟩
    · simp only [hge, ↓reduceIte]
      have hlt : (UScalar.cast .Usize i).val < frames.val.length := by
        have : ¬ ((Slice.len frames).val ≤ (UScalar.cast .Usize i).val) := hge
        rw [Slice.len_val, Slice.length] at this; omega
      have hupd : Slice.update frames (UScalar.cast .Usize i) f =
          ok (frames.set (UScalar.cast .Usize i) f) := by
        simp only [Slice.update, List.getElem?_eq_getElem hlt, Slice.set, Slice.setAtNat]
      rw [hupd, bind_tc_ok]
      exact ⟨_, _, rfl⟩

private theorem set_top_ok {frames : Slice bit_machine.Frame} {len : Std.U32}
    (f : bit_machine.Frame) (hpos : 1 ≤ len.val) (hle : len.val ≤ frames.length) :
    ∃ idx : Std.Usize, idx.val = len.val - 1 ∧
      bit_machine.set_top frames len f =
        ok (core.result.Result.Ok (), frames.set idx f) := by
  unfold bit_machine.set_top
  have hne : len ≠ 0#u32 := by intro h; rw [h] at hpos; exact absurd hpos (by decide)
  simp only [hne, ↓reduceIte]
  obtain ⟨i, hi, hi_val⟩ := u32_sub_ok (x := len) (y := 1#u32) (by change 1 ≤ len.val; omega)
  change i.val = len.val - 1 at hi_val
  have hcast : (UScalar.cast .Usize i).val = len.val - 1 := by
    rw [U32.cast_Usize_val_eq, hi_val]
  rw [hi, bind_tc_ok]
  simp only [lift, slice_len_ok, bind_tc_ok]
  have hnotge : ¬ (UScalar.cast .Usize i ≥ Slice.len frames) := by
    show ¬ ((Slice.len frames).val ≤ (UScalar.cast .Usize i).val)
    rw [Slice.len_val, hcast]; omega
  simp only [hnotge, ↓reduceIte]
  have hlt : (UScalar.cast .Usize i).val < frames.val.length := by
    rw [hcast]; simp only [Slice.length] at hle; omega
  have hupd : Slice.update frames (UScalar.cast .Usize i) f =
      ok (frames.set (UScalar.cast .Usize i) f) := by
    simp only [Slice.update, List.getElem?_eq_getElem hlt, Slice.set, Slice.setAtNat]
  rw [hupd, bind_tc_ok]
  exact ⟨UScalar.cast .Usize i, hcast, rfl⟩

private theorem advance_spec (f : bit_machine.Frame) (n : Std.U32) :
    ∃ res, bit_machine.advance f n = ok res ∧
      if f.cursor.val + n.val ≤ f.«end».val then
        ∃ c, res = core.result.Result.Ok c ∧ c.val = f.cursor.val + n.val
      else
        res = core.result.Result.Err bit_machine.ExecError.OutOfBounds := by
  unfold bit_machine.advance
  obtain ⟨o, ho, ho_spec⟩ := u32_checked_add_spec f.cursor n
  rw [ho, bind_tc_ok]
  have hend_le : f.«end».val ≤ U32.max := u32_val_le_max f.«end»
  by_cases hle_u32 : f.cursor.val + n.val ≤ U32.max
  · rw [if_pos hle_u32] at ho_spec
    obtain ⟨c, rfl, hc_val⟩ := ho_spec
    dsimp only
    by_cases hgt : c > f.«end»
    · have hgt' : f.«end».val < c.val := by simpa using hgt
      have hnot : ¬ (f.cursor.val + n.val ≤ f.«end».val) := by omega
      exact ⟨core.result.Result.Err bit_machine.ExecError.OutOfBounds, by simp [hgt],
        by rw [if_neg hnot]⟩
    · have hle' : c.val ≤ f.«end».val := by simp at hgt; omega
      have hok : f.cursor.val + n.val ≤ f.«end».val := by omega
      exact ⟨core.result.Result.Ok c, by simp [hgt], by rw [if_pos hok]; exact ⟨c, rfl, hc_val⟩⟩
  · rw [if_neg hle_u32] at ho_spec; subst ho_spec
    have hnot : ¬ (f.cursor.val + n.val ≤ f.«end».val) := by omega
    exact ⟨core.result.Result.Err bit_machine.ExecError.OutOfBounds, rfl, by rw [if_neg hnot]⟩

private theorem with_cursor_eq (f : bit_machine.Frame) (cursor : Std.U32) :
    bit_machine.with_cursor f cursor = ok { f with cursor, _pad := 0#u32 } := rfl

private theorem push_total (call_stack : Slice bit_machine.CallStep) (regs : bit_machine.Regs)
    (tag arg : Std.U32) :
    ∃ res cs' regs', bit_machine.push call_stack regs tag arg = ok (res, cs', regs') := by
  unfold bit_machine.push
  obtain ⟨r, hr, _⟩ := inc_spec regs.stack_len
  rw [hr, bind_tc_ok]
  cases r with
  | Err _ => exact ⟨_, _, _, rfl⟩
  | Ok l =>
    dsimp only
    simp only [lift, slice_len_ok, bind_tc_ok]
    by_cases hge : UScalar.cast .Usize regs.stack_len ≥ Slice.len call_stack
    · exact ⟨core.result.Result.Err bit_machine.ExecError.OutOfBounds, call_stack, regs,
        by simp [hge]⟩
    · simp only [hge, ↓reduceIte]
      have hlt : (UScalar.cast .Usize regs.stack_len).val < call_stack.val.length := by
        have : ¬ ((Slice.len call_stack).val ≤ (UScalar.cast .Usize regs.stack_len).val) := hge
        rw [Slice.len_val, Slice.length] at this; omega
      have hupd : Slice.update call_stack (UScalar.cast .Usize regs.stack_len) { tag, arg } =
          ok (call_stack.set (UScalar.cast .Usize regs.stack_len) { tag, arg }) := by
        simp only [Slice.update, List.getElem?_eq_getElem hlt, Slice.set, Slice.setAtNat]
      rw [hupd, bind_tc_ok]
      exact ⟨_, _, _, rfl⟩

private theorem push_ok {call_stack : Slice bit_machine.CallStep} {regs : bit_machine.Regs}
    (tag arg : Std.U32)
    (hlen : regs.stack_len.val < call_stack.length)
    (hu32 : regs.stack_len.val + 1 ≤ U32.max) :
    ∃ (l : Std.U32) (idx : Std.Usize),
      l.val = regs.stack_len.val + 1 ∧
      idx.val = regs.stack_len.val ∧
      bit_machine.push call_stack regs tag arg =
        ok (core.result.Result.Ok (), call_stack.set idx { tag, arg }, { regs with stack_len := l }) := by
  unfold bit_machine.push
  obtain ⟨r, hr, hr_spec⟩ := inc_spec regs.stack_len
  rw [if_pos hu32] at hr_spec
  obtain ⟨l, rfl, hl_val⟩ := hr_spec
  rw [hr, bind_tc_ok]
  simp only [lift, slice_len_ok, bind_tc_ok]
  have hcast : (UScalar.cast .Usize regs.stack_len).val = regs.stack_len.val :=
    U32.cast_Usize_val_eq _
  have hnotge : ¬ (UScalar.cast .Usize regs.stack_len ≥ Slice.len call_stack) := by
    show ¬ ((Slice.len call_stack).val ≤ (UScalar.cast .Usize regs.stack_len).val)
    rw [Slice.len_val, hcast]; omega
  simp only [hnotge, ↓reduceIte]
  have hlt : (UScalar.cast .Usize regs.stack_len).val < call_stack.val.length := by
    rw [hcast]; exact hlen
  have hupd : Slice.update call_stack (UScalar.cast .Usize regs.stack_len) { tag, arg } =
      ok (call_stack.set (UScalar.cast .Usize regs.stack_len) { tag, arg }) := by
    simp only [Slice.update, List.getElem?_eq_getElem hlt, Slice.set, Slice.setAtNat]
  rw [hupd, bind_tc_ok]
  exact ⟨l, UScalar.cast .Usize regs.stack_len, hl_val, hcast, rfl⟩

private theorem node_at_spec (nodes : Slice node.Node) (node_len : Std.Usize) (idx : Std.U32) :
    bit_machine.node_at nodes node_len idx =
      if idx.val ≥ node_len.val then
        ok (core.result.Result.Err bit_machine.ExecError.InvalidNode)
      else if hn : idx.val ≥ nodes.length then
        ok (core.result.Result.Err bit_machine.ExecError.OutOfBounds)
      else
        ok (core.result.Result.Ok (nodes.val[idx.val]'(show idx.val < nodes.length by omega))) := by
  unfold bit_machine.node_at
  simp only [lift, slice_len_ok, bind_tc_ok]
  have hcast : (UScalar.cast .Usize idx).val = idx.val := U32.cast_Usize_val_eq idx
  by_cases hidx : idx.val ≥ node_len.val
  · have hc : UScalar.cast .Usize idx ≥ node_len := by
      show node_len.val ≤ (UScalar.cast .Usize idx).val; omega
    simp [hidx, hc]
  · have hc : ¬ (UScalar.cast .Usize idx ≥ node_len) := by
      show ¬ (node_len.val ≤ (UScalar.cast .Usize idx).val); omega
    simp only [hidx, hc, ↓reduceIte]
    by_cases hn : idx.val ≥ nodes.length
    · have hc2 : UScalar.cast .Usize idx ≥ Slice.len nodes := by
        show (Slice.len nodes).val ≤ (UScalar.cast .Usize idx).val
        rw [Slice.len_val]; omega
      simp [hn, hc2]
    · have hc2 : ¬ (UScalar.cast .Usize idx ≥ Slice.len nodes) := by
        show ¬ ((Slice.len nodes).val ≤ (UScalar.cast .Usize idx).val)
        rw [Slice.len_val]; omega
      have hlt : idx.val < nodes.val.length := show idx.val < nodes.length by omega
      have hget : Slice.index_usize nodes (UScalar.cast .Usize idx) = ok (nodes.val[idx.val]'hlt) := by
        simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hcast, List.getElem?_eq_getElem hlt]
      simp [hn, hc2, hget]

private theorem node_at_total (nodes : Slice node.Node) (node_len : Std.Usize) (idx : Std.U32) :
    ∃ res, bit_machine.node_at nodes node_len idx = ok res := by
  rw [node_at_spec]; split <;> [exact ⟨_, rfl⟩; (split <;> exact ⟨_, rfl⟩)]

private theorem node_at_ok {nodes : Slice node.Node} {node_len : Std.Usize} {idx : Std.U32}
    (hidx : idx.val < node_len.val) (hlen : node_len.val ≤ nodes.length) :
    bit_machine.node_at nodes node_len idx =
      ok (core.result.Result.Ok (nodes.val[idx.val]'(show idx.val < nodes.length by omega))) := by
  rw [node_at_spec, if_neg (by omega), dif_neg (by omega)]

private theorem ty_at_spec (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx : Std.U32) :
    bit_machine.ty_at tys ty_len idx =
      if idx.val ≥ ty_len.val then
        ok (core.result.Result.Err bit_machine.ExecError.InvalidNode)
      else if ht : idx.val ≥ tys.length then
        ok (core.result.Result.Err bit_machine.ExecError.OutOfBounds)
      else
        ok (core.result.Result.Ok (tys.val[idx.val]'(show idx.val < tys.length by omega))) := by
  unfold bit_machine.ty_at
  simp only [lift, slice_len_ok, bind_tc_ok]
  have hcast : (UScalar.cast .Usize idx).val = idx.val := U32.cast_Usize_val_eq idx
  by_cases hidx : idx.val ≥ ty_len.val
  · have hc : UScalar.cast .Usize idx ≥ ty_len := by
      show ty_len.val ≤ (UScalar.cast .Usize idx).val; omega
    simp [hidx, hc]
  · have hc : ¬ (UScalar.cast .Usize idx ≥ ty_len) := by
      show ¬ (ty_len.val ≤ (UScalar.cast .Usize idx).val); omega
    simp only [hidx, hc, ↓reduceIte]
    by_cases ht : idx.val ≥ tys.length
    · have hc2 : UScalar.cast .Usize idx ≥ Slice.len tys := by
        show (Slice.len tys).val ≤ (UScalar.cast .Usize idx).val
        rw [Slice.len_val]; omega
      simp [ht, hc2]
    · have hc2 : ¬ (UScalar.cast .Usize idx ≥ Slice.len tys) := by
        show ¬ ((Slice.len tys).val ≤ (UScalar.cast .Usize idx).val)
        rw [Slice.len_val]; omega
      have hlt : idx.val < tys.val.length := show idx.val < tys.length by omega
      have hget : Slice.index_usize tys (UScalar.cast .Usize idx) = ok (tys.val[idx.val]'hlt) := by
        simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hcast, List.getElem?_eq_getElem hlt]
      simp [ht, hc2, hget]

private theorem ty_at_total (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx : Std.U32) :
    ∃ res, bit_machine.ty_at tys ty_len idx = ok res := by
  rw [ty_at_spec]; split <;> [exact ⟨_, rfl⟩; (split <;> exact ⟨_, rfl⟩)]

private theorem ty_width_total (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx : Std.U32) :
    ∃ res, bit_machine.ty_width tys ty_len idx = ok res := by
  unfold bit_machine.ty_width
  obtain ⟨r, hr⟩ := ty_at_total tys ty_len idx
  rw [hr, bind_tc_ok]; cases r <;> exact ⟨_, rfl⟩

private theorem ty_split_total (tys : Slice types.TyEntry) (ty_len : Std.Usize)
    (idx tag : Std.U32) :
    ∃ res, bit_machine.ty_split tys ty_len idx tag = ok res := by
  unfold bit_machine.ty_split
  obtain ⟨r, hr⟩ := ty_at_total tys ty_len idx
  rw [hr, bind_tc_ok]
  cases r with
  | Err _ => exact ⟨_, rfl⟩
  | Ok e => dsimp only; split <;> exact ⟨_, rfl⟩

private theorem sum_pads_total (tys : Slice types.TyEntry) (ty_len : Std.Usize) (idx : Std.U32) :
    ∃ res, bit_machine.sum_pads tys ty_len idx = ok res := by
  unfold bit_machine.sum_pads
  obtain ⟨r, hr⟩ := ty_split_total tys ty_len idx types.TY_SUM
  rw [hr, bind_tc_ok]
  cases r with
  | Err _ => exact ⟨_, rfl⟩
  | Ok ab =>
    rcases ab with ⟨a, b⟩
    obtain ⟨r1, hr1⟩ := ty_width_total tys ty_len a
    cases r1 with
    | Err e => exact ⟨core.result.Result.Err e, by simp [hr1]⟩
    | Ok w =>
      obtain ⟨r2, hr2⟩ := ty_width_total tys ty_len b
      cases r2 with
      | Err e => exact ⟨core.result.Result.Err e, by simp [hr1, hr2]⟩
      | Ok w1 =>
        obtain ⟨m, hm, hm_val⟩ := max_spec w w1
        obtain ⟨i, hi, _⟩ := u32_sub_ok (x := m) (y := w) (by omega)
        obtain ⟨i1, hi1, _⟩ := u32_sub_ok (x := m) (y := w1) (by omega)
        exact ⟨core.result.Result.Ok (i, i1), by simp [hr1, hr2, hm, hi, hi1]⟩

private theorem ty_width_wf
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs ty_len.val tyDenote)
    {idx : Std.U32} (hidx : idx.val < ty_len.val) :
    ∃ w, bit_machine.ty_width tys ty_len idx = ok (core.result.Result.Ok w) ∧
      w.val = (tyDenote ⟨idx.val, hidx⟩).bitSize := by
  unfold bit_machine.ty_width
  rw [ty_at_spec, if_neg (by omega), dif_neg (by have := hwf.len_le_tys; omega), bind_tc_ok]
  exact ⟨_, rfl, (hwf.entry_wf ⟨idx.val, hidx⟩).1⟩

private theorem ty_split_prod_wf
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs ty_len.val tyDenote)
    {idx : Std.U32} (hidx : idx.val < ty_len.val) {A B : Simplicity.Ty}
    (hprod : tyDenote ⟨idx.val, hidx⟩ = .prod A B) :
    ∃ (a b : Std.U32) (ha : a.val < ty_len.val) (hb : b.val < ty_len.val),
      bit_machine.ty_split tys ty_len idx types.TY_PROD = ok (core.result.Result.Ok (a, b)) ∧
      tyDenote ⟨a.val, ha⟩ = A ∧
      tyDenote ⟨b.val, hb⟩ = B := by
  have he := hwf.entry_wf ⟨idx.val, hidx⟩
  dsimp only at he
  rcases he.2.2.2 with ⟨_, hu⟩ | ⟨_, _, _, hs⟩ | ⟨hl, hr, htag, hp⟩
  · rw [hprod] at hu; cases hu
  · rw [hprod] at hs; cases hs
  · rw [hprod] at hp
    injection hp with hA hB
    set e := tys.val[idx.val]'(Nat.lt_of_lt_of_le hidx hwf.len_le_tys)
    refine ⟨e.left, e.right, Nat.lt_trans hl hidx, Nat.lt_trans hr hidx, ?_, hA.symm, hB.symm⟩
    unfold bit_machine.ty_split
    rw [ty_at_spec, if_neg (by omega), dif_neg (by have := hwf.len_le_tys; omega), bind_tc_ok]
    simp [e, htag]

private theorem ty_split_sum_wf
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs ty_len.val tyDenote)
    {idx : Std.U32} (hidx : idx.val < ty_len.val) {A B : Simplicity.Ty}
    (hsum : tyDenote ⟨idx.val, hidx⟩ = .sum A B) :
    ∃ (a b : Std.U32) (ha : a.val < ty_len.val) (hb : b.val < ty_len.val),
      bit_machine.ty_split tys ty_len idx types.TY_SUM = ok (core.result.Result.Ok (a, b)) ∧
      tyDenote ⟨a.val, ha⟩ = A ∧
      tyDenote ⟨b.val, hb⟩ = B := by
  have he := hwf.entry_wf ⟨idx.val, hidx⟩
  dsimp only at he
  rcases he.2.2.2 with ⟨_, hu⟩ | ⟨hl, hr, htag, hs⟩ | ⟨_, _, _, hp⟩
  · rw [hsum] at hu; cases hu
  · rw [hsum] at hs
    injection hs with hA hB
    set e := tys.val[idx.val]'(Nat.lt_of_lt_of_le hidx hwf.len_le_tys)
    refine ⟨e.left, e.right, Nat.lt_trans hl hidx, Nat.lt_trans hr hidx, ?_, hA.symm, hB.symm⟩
    unfold bit_machine.ty_split
    rw [ty_at_spec, if_neg (by omega), dif_neg (by have := hwf.len_le_tys; omega), bind_tc_ok]
    simp [e, htag]
  · rw [hsum] at hp; cases hp

private theorem sum_pads_wf
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    (hwf : WfTyArena tys tmrs ty_len.val tyDenote)
    {idx : Std.U32} (hidx : idx.val < ty_len.val) {A B : Simplicity.Ty}
    (hsum : tyDenote ⟨idx.val, hidx⟩ = .sum A B) :
    ∃ pad_l pad_r,
      bit_machine.sum_pads tys ty_len idx = ok (core.result.Result.Ok (pad_l, pad_r)) ∧
      pad_l.val = Simplicity.Ty.padL A B ∧
      pad_r.val = Simplicity.Ty.padR A B := by
  unfold bit_machine.sum_pads
  obtain ⟨a, b, ha, hb, hsp, hA, hB⟩ := ty_split_sum_wf hwf hidx hsum
  obtain ⟨wa, hwa, hwa_val⟩ := ty_width_wf hwf ha
  obtain ⟨wb, hwb, hwb_val⟩ := ty_width_wf hwf hb
  obtain ⟨m, hm, hm_val⟩ := max_spec wa wb
  obtain ⟨pl, hpl, hpl_val⟩ := u32_sub_ok (x := m) (y := wa) (by omega)
  obtain ⟨pr, hpr, hpr_val⟩ := u32_sub_ok (x := m) (y := wb) (by omega)
  refine ⟨pl, pr, ?_, ?_, ?_⟩
  · simp [hsp, hwa, hwb, hm, hpl, hpr]
  · simp only [Simplicity.Ty.padL]; rw [hpl_val, hm_val, hwa_val, hwb_val, hA, hB]
  · simp only [Simplicity.Ty.padR]; rw [hpr_val, hm_val, hwa_val, hwb_val, hA, hB]

/-! ### 5. Primitive Bit Machine instructions: totality and `Spec/BitMachine.lean` refinement -/

private theorem write_bit_total (cells : Slice Std.U8) (wf : Slice bit_machine.Frame)
    (regs : bit_machine.Regs) (bit : Std.U8) :
    ∃ res cells' wf', bit_machine.write_bit cells wf regs bit = ok (res, cells', wf') := by
  unfold bit_machine.write_bit
  obtain ⟨r, hr⟩ := top_total wf regs.write_len
  rw [hr, bind_tc_ok]
  cases r with
  | Err _ => exact ⟨_, _, _, rfl⟩
  | Ok f =>
    dsimp only
    obtain ⟨r1, hr1, _⟩ := advance_spec f 1#u32
    rw [hr1, bind_tc_ok]
    cases r1 with
    | Err _ => exact ⟨_, _, _, rfl⟩
    | Ok c =>
      dsimp only
      obtain ⟨r2, cells1, hr2⟩ := set_bit_total cells f.cursor bit
      rw [hr2, bind_tc_ok]
      cases r2 with
      | Err _ => exact ⟨_, _, _, rfl⟩
      | Ok _ =>
        obtain ⟨r3, wf1, hr3⟩ := set_top_total wf regs.write_len { f with cursor := c, _pad := 0#u32 }
        exact ⟨r3, cells1, wf1, by simp [with_cursor_eq, hr3]⟩

private theorem skip_total (wf : Slice bit_machine.Frame) (regs : bit_machine.Regs) (n : Std.U32) :
    ∃ res wf', bit_machine.skip wf regs n = ok (res, wf') := by
  unfold bit_machine.skip
  obtain ⟨r, hr⟩ := top_total wf regs.write_len
  rw [hr, bind_tc_ok]
  cases r with
  | Err _ => exact ⟨_, _, rfl⟩
  | Ok f =>
    dsimp only
    obtain ⟨r1, hr1, _⟩ := advance_spec f n
    rw [hr1, bind_tc_ok]
    cases r1 with
    | Err _ => exact ⟨_, _, rfl⟩
    | Ok c =>
      dsimp only
      rw [with_cursor_eq, bind_tc_ok]
      exact set_top_total wf regs.write_len { f with cursor := c, _pad := 0#u32 }

private theorem copy_total (cells : Slice Std.U8) (rf wf : Slice bit_machine.Frame)
    (regs : bit_machine.Regs) (n : Std.U32) :
    ∃ res cells' wf', bit_machine.copy cells rf wf regs n = ok (res, cells', wf') := by
  unfold bit_machine.copy
  obtain ⟨r, hr⟩ := top_total rf regs.read_len
  rw [hr, bind_tc_ok]
  cases r with
  | Err _ => exact ⟨_, _, _, rfl⟩
  | Ok f =>
    dsimp only
    obtain ⟨r1, hr1⟩ := top_total wf regs.write_len
    rw [hr1, bind_tc_ok]
    cases r1 with
    | Err _ => exact ⟨_, _, _, rfl⟩
    | Ok f1 =>
      dsimp only
      obtain ⟨r2, hr2, _⟩ := advance_spec f n
      rw [hr2, bind_tc_ok]
      cases r2 with
      | Err _ => exact ⟨_, _, _, rfl⟩
      | Ok _ =>
        dsimp only
        obtain ⟨r3, hr3, _⟩ := advance_spec f1 n
        rw [hr3, bind_tc_ok]
        cases r3 with
        | Err _ => exact ⟨_, _, _, rfl⟩
        | Ok c =>
          dsimp only
          obtain ⟨r4, cells1, hr4⟩ := copy_bits_total cells f.cursor f1.cursor n
          rw [hr4, bind_tc_ok]
          cases r4 with
          | Err _ => exact ⟨_, _, _, rfl⟩
          | Ok _ =>
            obtain ⟨r5, wf1, hr5⟩ :=
              set_top_total wf regs.write_len { f1 with cursor := c, _pad := 0#u32 }
            simp only [with_cursor_eq, hr5, bind_tc_ok]
            exact ⟨_, _, _, rfl⟩

private theorem write_buf_total (cells : Slice Std.U8) (wf : Slice bit_machine.Frame)
    (regs : bit_machine.Regs) (buf : Slice Std.U8) (off n : Std.U32) :
    ∃ res cells' wf', bit_machine.write_buf cells wf regs buf off n = ok (res, cells', wf') := by
  unfold bit_machine.write_buf
  obtain ⟨r, hr⟩ := top_total wf regs.write_len
  rw [hr, bind_tc_ok]
  cases r with
  | Err _ => exact ⟨_, _, _, rfl⟩
  | Ok f =>
    dsimp only
    obtain ⟨r1, hr1, _⟩ := advance_spec f n
    rw [hr1, bind_tc_ok]
    cases r1 with
    | Err _ => exact ⟨_, _, _, rfl⟩
    | Ok c =>
      dsimp only
      obtain ⟨r2, cells1, hr2⟩ := copy_from_buf_total cells f.cursor buf off n
      rw [hr2, bind_tc_ok]
      cases r2 with
      | Err _ => exact ⟨_, _, _, rfl⟩
      | Ok _ =>
        obtain ⟨r3, wf1, hr3⟩ :=
          set_top_total wf regs.write_len { f with cursor := c, _pad := 0#u32 }
        simp only [with_cursor_eq, hr3, bind_tc_ok]
        exact ⟨_, _, _, rfl⟩

private theorem fwd_total (rf : Slice bit_machine.Frame) (regs : bit_machine.Regs) (n : Std.U32) :
    ∃ res rf', bit_machine.fwd rf regs n = ok (res, rf') := by
  unfold bit_machine.fwd
  obtain ⟨r, hr⟩ := top_total rf regs.read_len
  rw [hr, bind_tc_ok]
  cases r with
  | Err _ => exact ⟨_, _, rfl⟩
  | Ok f =>
    dsimp only
    obtain ⟨r1, hr1, _⟩ := advance_spec f n
    rw [hr1, bind_tc_ok]
    cases r1 with
    | Err _ => exact ⟨_, _, rfl⟩
    | Ok c =>
      dsimp only
      rw [with_cursor_eq, bind_tc_ok]
      exact set_top_total rf regs.read_len { f with cursor := c, _pad := 0#u32 }

private theorem back_total (rf : Slice bit_machine.Frame) (regs : bit_machine.Regs) (n : Std.U32) :
    ∃ res rf', bit_machine.back rf regs n = ok (res, rf') := by
  unfold bit_machine.back
  obtain ⟨r, hr⟩ := top_total rf regs.read_len
  rw [hr, bind_tc_ok]
  cases r with
  | Err _ => exact ⟨_, _, rfl⟩
  | Ok f =>
    dsimp only
    obtain ⟨o, ho, _⟩ := u32_checked_sub_spec f.cursor n
    rw [ho, bind_tc_ok]
    cases o with
    | none => exact ⟨_, _, rfl⟩
    | some c =>
      dsimp only
      split
      · exact ⟨_, _, rfl⟩
      · rw [with_cursor_eq, bind_tc_ok]
        exact set_top_total rf regs.read_len { f with cursor := c, _pad := 0#u32 }

private theorem new_frame_total (cells_len read_cap : Std.Usize)
    (wf : Slice bit_machine.Frame) (regs : bit_machine.Regs) (n : Std.U32) :
    ∃ res wf' regs', bit_machine.new_frame cells_len read_cap wf regs n = ok (res, wf', regs') := by
  unfold bit_machine.new_frame
  simp only [slice_len_ok, lift, bind_tc_ok]
  set cap := if read_cap < Slice.len wf then read_cap else Slice.len wf
  have hcap : (if read_cap < Slice.len wf then ok read_cap else ok (Slice.len wf)) = ok cap := by
    by_cases h : read_cap < Slice.len wf <;> simp [cap, h]
  rw [hcap, bind_tc_ok]
  by_cases h1 : UScalar.cast .Usize regs.write_len ≥ cap
  · exact ⟨core.result.Result.Err bit_machine.ExecError.OutOfBounds, wf, regs, by simp [h1]⟩
  · simp only [h1, ↓reduceIte]
    have hle_cap : (UScalar.cast .Usize regs.write_len).val ≤ cap.val := by
      have : ¬ (cap.val ≤ (UScalar.cast .Usize regs.write_len).val) := h1; omega
    obtain ⟨i2, hi2, _⟩ := usize_sub_ok hle_cap
    rw [hi2, bind_tc_ok]
    by_cases h2 : UScalar.cast .Usize regs.read_len ≥ i2
    · exact ⟨core.result.Result.Err bit_machine.ExecError.OutOfBounds, wf, regs, by simp [h2]⟩
    · simp only [h2, ↓reduceIte]
      obtain ⟨o, ho, _⟩ := u32_checked_add_spec regs.cell_top n
      rw [ho, bind_tc_ok]
      cases o with
      | none => exact ⟨_, _, _, rfl⟩
      | some e =>
        dsimp only
        rw [bits_fit_spec, bind_tc_ok]
        split
        · obtain ⟨r, hr, _⟩ := inc_spec regs.write_len
          rw [hr, bind_tc_ok]
          cases r with
          | Err _ => exact ⟨_, _, _, rfl⟩
          | Ok l =>
            dsimp only
            by_cases h3 : UScalar.cast .Usize regs.write_len ≥ Slice.len wf
            · exact ⟨core.result.Result.Err bit_machine.ExecError.OutOfBounds, wf, regs,
                by simp [h3]⟩
            · simp only [h3, ↓reduceIte]
              have hlt : (UScalar.cast .Usize regs.write_len).val < wf.val.length := by
                have : ¬ ((Slice.len wf).val ≤ (UScalar.cast .Usize regs.write_len).val) := h3
                rw [Slice.len_val, Slice.length] at this; omega
              have hupd : Slice.update wf (UScalar.cast .Usize regs.write_len)
                  { start := regs.cell_top, cursor := regs.cell_top, «end» := e, _pad := 0#u32 } =
                  ok (wf.set (UScalar.cast .Usize regs.write_len)
                    { start := regs.cell_top, cursor := regs.cell_top, «end» := e, _pad := 0#u32 }) := by
                simp only [Slice.update, List.getElem?_eq_getElem hlt, Slice.set, Slice.setAtNat]
              rw [hupd, bind_tc_ok]
              exact ⟨_, _, _, rfl⟩
        · exact ⟨_, _, _, rfl⟩

private theorem move_frame_total (rf wf : Slice bit_machine.Frame) (regs : bit_machine.Regs) :
    ∃ res rf' regs', bit_machine.move_frame rf wf regs = ok (res, rf', regs') := by
  unfold bit_machine.move_frame
  by_cases hlt : regs.write_len < 2#u32
  · exact ⟨core.result.Result.Err bit_machine.ExecError.FrameOrder, rf, regs, by simp [hlt]⟩
  · simp only [hlt, ↓reduceIte]
    have hw2 : 2 ≤ regs.write_len.val := by
      have : ¬ (regs.write_len.val < (2#u32).val) := hlt; change ¬ (regs.write_len.val < 2) at this; omega
    obtain ⟨r, hr⟩ := top_total wf regs.write_len
    rw [hr, bind_tc_ok]
    cases r with
    | Err _ => exact ⟨_, _, _, rfl⟩
    | Ok f =>
      dsimp only
      split
      · exact ⟨_, _, _, rfl⟩
      · obtain ⟨r1, hr1, _⟩ := inc_spec regs.read_len
        rw [hr1, bind_tc_ok]
        cases r1 with
        | Err _ => exact ⟨_, _, _, rfl⟩
        | Ok l =>
          dsimp only
          simp only [lift, slice_len_ok, bind_tc_ok]
          by_cases hge : UScalar.cast .Usize regs.read_len ≥ Slice.len rf
          · exact ⟨core.result.Result.Err bit_machine.ExecError.OutOfBounds, rf, regs,
              by simp [hge]⟩
          · simp only [hge, ↓reduceIte, with_cursor_eq, bind_tc_ok]
            have hlt_r : (UScalar.cast .Usize regs.read_len).val < rf.val.length := by
              have : ¬ ((Slice.len rf).val ≤ (UScalar.cast .Usize regs.read_len).val) := hge
              rw [Slice.len_val, Slice.length] at this; omega
            have hupd : Slice.update rf (UScalar.cast .Usize regs.read_len)
                { f with cursor := f.start, _pad := 0#u32 } =
                ok (rf.set (UScalar.cast .Usize regs.read_len)
                  { f with cursor := f.start, _pad := 0#u32 }) := by
              simp only [Slice.update, List.getElem?_eq_getElem hlt_r, Slice.set, Slice.setAtNat]
            obtain ⟨i1, hi1, _⟩ := u32_sub_ok (x := regs.write_len) (y := 1#u32) (by change 1 ≤ regs.write_len.val; omega)
            rw [hupd, bind_tc_ok, hi1, bind_tc_ok]
            exact ⟨_, _, _, rfl⟩

private theorem drop_frame_total (rf : Slice bit_machine.Frame) (regs : bit_machine.Regs) :
    ∃ res regs', bit_machine.drop_frame rf regs = ok (res, regs') := by
  unfold bit_machine.drop_frame
  by_cases hlt : regs.read_len < 2#u32
  · exact ⟨core.result.Result.Err bit_machine.ExecError.FrameOrder, regs, by simp [hlt]⟩
  · simp only [hlt, ↓reduceIte]
    have hr2 : 2 ≤ regs.read_len.val := by
      have : ¬ (regs.read_len.val < (2#u32).val) := hlt; change ¬ (regs.read_len.val < 2) at this; omega
    obtain ⟨r, hr⟩ := top_total rf regs.read_len
    rw [hr, bind_tc_ok]
    cases r with
    | Err _ => exact ⟨_, _, rfl⟩
    | Ok f =>
      dsimp only
      split
      · exact ⟨_, _, rfl⟩
      · split
        · exact ⟨_, _, rfl⟩
        · obtain ⟨i, hi, _⟩ := u32_sub_ok (x := regs.read_len) (y := 1#u32) (by change 1 ≤ regs.read_len.val; omega)
          rw [hi, bind_tc_ok]
          exact ⟨_, _, rfl⟩

/-! #### Exact refinement of the 9 Bit Machine primitives against `Simplicity.BitMachine.exec` -/

private theorem write_bit_refines_exec
    {cells : Slice Std.U8} {rf wf : Slice bit_machine.Frame} {regs : bit_machine.Regs}
    {s s' : Simplicity.BitMachine.RunState}
    (hst : RefinesState cells rf wf regs s)
    (b : Bool)
    (hexec : Simplicity.BitMachine.exec (.write b) s = .running s') :
    let w := wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by have := hst.write_len_eq; have := hst.write_len_le; omega)
    ∃ cells' wf' c,
      bit_machine.write_bit cells wf regs (if b then 1#u8 else 0#u8) =
        ok (core.result.Result.Ok (), cells', wf') ∧
      RefinesState cells' rf wf' regs s' ∧
      cells'.length = cells.length ∧
      ∃ (hwf'_len : wf'.length = wf.length),
      c.val = w.cursor.val + 1 ∧
      (∀ k (hk : k < regs.write_len.val - 1),
        wf'.val[k]'(show k < wf'.length by have := hst.write_len_le; omega) =
          wf.val[k]'(show k < wf.length by have := hst.write_len_le; omega)) ∧
      wf'.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf'.length by have := hst.write_len_eq; have := hst.write_len_le; omega) =
        { w with cursor := c, _pad := 0#u32 } ∧
      (∀ q, q ≠ w.cursor.val → bitAt cells' q = bitAt cells q) := by
  have hw_pos : 1 ≤ regs.write_len.val := by have := hst.write_len_eq; omega
  intro w
  have hw_match : WriteFrameMatches cells w s.activeWriteFrame := hst.active_write
  simp only [Simplicity.BitMachine.exec] at hexec
  split at hexec
  · rename_i hempty
    injection hexec with hs'
    subst hs'
    unfold bit_machine.write_bit
    have htop : bit_machine.top wf regs.write_len = ok (core.result.Result.Ok w) :=
      top_ok hw_pos hst.write_len_le
    obtain ⟨r1, hr1, hr1_spec⟩ := advance_spec w 1#u32
    have hadv : w.cursor.val + (1#u32).val ≤ w.«end».val := by
      have := hw_match.end_eq; change w.cursor.val + 1 ≤ w.«end».val; omega
    rw [if_pos hadv] at hr1_spec
    obtain ⟨c, rfl, hc_val⟩ := hr1_spec
    change c.val = w.cursor.val + 1 at hc_val
    obtain ⟨r2, cells1, hr2, hr2_spec⟩ := set_bit_refines cells w.cursor (if b then 1#u8 else 0#u8)
    have hcur_in : w.cursor.val < 8 * cells.length := by
      have h1 : w.«end».val ≤ regs.cell_top.val := hst.write_end_le (regs.write_len.val - 1) (by omega)
      have h2 := hst.cell_top_le
      have h3 := hw_match.end_eq
      omega
    rw [if_pos hcur_in] at hr2_spec
    obtain ⟨rfl, hlen1, hbit_set, hbit_other⟩ := hr2_spec
    obtain ⟨idx, hidx, hset⟩ :=
      set_top_ok (frames := wf) { w with cursor := c, _pad := 0#u32 } hw_pos hst.write_len_le
    refine ⟨cells1, wf.set idx { w with cursor := c, _pad := 0#u32 }, c,
      by simp [htop, hr1, hr2, with_cursor_eq, hset], ?_, hlen1,
      Slice.set_length _ _ _, hc_val, ?_, ?_, hbit_other⟩
    · have hbit_b : bitAt cells1 w.cursor.val = b := by
        rw [hbit_set]; cases b <;> rfl
      have hcm : CellsMatch cells1 w.cursor.val [some b] := CellsMatch.singleton _ _ _ hbit_b
      have hst' := hst.advance_write [some b] hempty hlen1 c idx hidx hc_val hcm
        (fun q hq => hbit_other q (by
          have hq' : ¬ (w.cursor.val ≤ q ∧ q < w.cursor.val + 1) := hq
          omega))
      simpa only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
        List.length_singleton] using hst'
    · intro k hk
      simp [Slice.set_val_eq, hidx, show regs.write_len.val - 1 ≠ k by omega]
    · simp [Slice.set_val_eq, hidx]
  · cases hexec

private theorem skip_refines_exec
    {cells : Slice Std.U8} {rf wf : Slice bit_machine.Frame} {regs : bit_machine.Regs}
    {s s' : Simplicity.BitMachine.RunState}
    (hst : RefinesState cells rf wf regs s)
    (n : Std.U32)
    (hexec : Simplicity.BitMachine.exec (.skip n.val) s = .running s') :
    let w := wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by have := hst.write_len_eq; have := hst.write_len_le; omega)
    ∃ wf' c,
      bit_machine.skip wf regs n = ok (core.result.Result.Ok (), wf') ∧
      RefinesState cells rf wf' regs s' ∧
      ∃ (hwf'_len : wf'.length = wf.length),
      c.val = w.cursor.val + n.val ∧
      (∀ k (hk : k < regs.write_len.val - 1),
        wf'.val[k]'(show k < wf'.length by have := hst.write_len_le; omega) =
          wf.val[k]'(show k < wf.length by have := hst.write_len_le; omega)) ∧
      wf'.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf'.length by have := hst.write_len_eq; have := hst.write_len_le; omega) =
        { w with cursor := c, _pad := 0#u32 } := by
  have hw_pos : 1 ≤ regs.write_len.val := by have := hst.write_len_eq; omega
  intro w
  have hw_match : WriteFrameMatches cells w s.activeWriteFrame := hst.active_write
  simp only [Simplicity.BitMachine.exec] at hexec
  split at hexec
  · rename_i hempty
    injection hexec with hs'
    subst hs'
    unfold bit_machine.skip
    have htop : bit_machine.top wf regs.write_len = ok (core.result.Result.Ok w) :=
      top_ok hw_pos hst.write_len_le
    obtain ⟨r1, hr1, hr1_spec⟩ := advance_spec w n
    have hadv : w.cursor.val + n.val ≤ w.«end».val := by
      have := hw_match.end_eq; omega
    rw [if_pos hadv] at hr1_spec
    obtain ⟨c, rfl, hc_val⟩ := hr1_spec
    obtain ⟨idx, hidx, hset⟩ :=
      set_top_ok (frames := wf) { w with cursor := c, _pad := 0#u32 } hw_pos hst.write_len_le
    refine ⟨wf.set idx { w with cursor := c, _pad := 0#u32 }, c,
      by simp [htop, hr1, with_cursor_eq, hset], ?_,
      Slice.set_length _ _ _, hc_val, ?_, ?_⟩
    · have hst' := hst.advance_write (List.replicate n.val none)
        (by rw [List.length_replicate]; exact hempty) rfl c idx hidx
        (by rw [List.length_replicate]; exact hc_val)
        (CellsMatch.replicate_none cells w.cursor.val n.val)
        (fun _ _ => rfl)
      simpa only [List.reverse_replicate, List.length_replicate] using hst'
    · intro k hk
      simp [Slice.set_val_eq, hidx, show regs.write_len.val - 1 ≠ k by omega]
    · simp [Slice.set_val_eq, hidx]
  · cases hexec

private theorem copy_refines_exec
    {cells : Slice Std.U8} {rf wf : Slice bit_machine.Frame} {regs : bit_machine.Regs}
    {s s' : Simplicity.BitMachine.RunState}
    (hst : RefinesState cells rf wf regs s)
    (n : Std.U32)
    (hexec : Simplicity.BitMachine.exec (.copy n.val) s = .running s') :
    let w := wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by have := hst.write_len_eq; have := hst.write_len_le; omega)
    ∃ cells' wf' c,
      bit_machine.copy cells rf wf regs n = ok (core.result.Result.Ok (), cells', wf') ∧
      RefinesState cells' rf wf' regs s' ∧
      cells'.length = cells.length ∧
      ∃ (hwf'_len : wf'.length = wf.length),
      c.val = w.cursor.val + n.val ∧
      (∀ k (hk : k < regs.write_len.val - 1),
        wf'.val[k]'(show k < wf'.length by have := hst.write_len_le; omega) =
          wf.val[k]'(show k < wf.length by have := hst.write_len_le; omega)) ∧
      wf'.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf'.length by have := hst.write_len_eq; have := hst.write_len_le; omega) =
        { w with cursor := c, _pad := 0#u32 } ∧
      (∀ q, ¬ (w.cursor.val ≤ q ∧ q < w.cursor.val + n.val) → bitAt cells' q = bitAt cells q) := by
  have hr_pos : 1 ≤ regs.read_len.val := by have := hst.read_len_eq; omega
  have hw_pos : 1 ≤ regs.write_len.val := by have := hst.write_len_eq; omega
  have hr_lt : regs.read_len.val - 1 < rf.length := by have := hst.read_len_le; omega
  intro w
  let r := rf.val[regs.read_len.val - 1]'hr_lt
  have hr_match : ReadFrameMatches cells r s.activeReadFrame := hst.active_read
  have hw_match : WriteFrameMatches cells w s.activeWriteFrame := hst.active_write
  simp only [Simplicity.BitMachine.exec] at hexec
  split at hexec
  · rename_i hcond
    rcases hcond with ⟨hr_next, hw_empty⟩
    injection hexec with hs'
    subst hs'
    unfold bit_machine.copy
    have htop_r : bit_machine.top rf regs.read_len = ok (core.result.Result.Ok r) :=
      top_ok hr_pos hst.read_len_le
    have htop_w : bit_machine.top wf regs.write_len = ok (core.result.Result.Ok w) :=
      top_ok hw_pos hst.write_len_le
    obtain ⟨r2, hr2, hr2_spec⟩ := advance_spec r n
    have hadv_r : r.cursor.val + n.val ≤ r.«end».val := by
      have := hr_match.end_eq; omega
    rw [if_pos hadv_r] at hr2_spec
    obtain ⟨cr, rfl, _⟩ := hr2_spec
    obtain ⟨r3, hr3, hr3_spec⟩ := advance_spec w n
    have hadv_w : w.cursor.val + n.val ≤ w.«end».val := by
      have := hw_match.end_eq; omega
    rw [if_pos hadv_w] at hr3_spec
    obtain ⟨c, rfl, hc_val⟩ := hr3_spec
    have hdisj : w.cursor.val ≤ r.cursor.val ∨ r.cursor.val + n.val ≤ w.cursor.val := by
      have hdj : FramesDisjoint r w := hst.rw_disjoint (regs.read_len.val - 1) (regs.write_len.val - 1)
        (by omega) (by omega)
      have h1 := hr_match.cursor_eq
      have h2 := hw_match.cursor_eq
      rcases hdj with hle | hge <;> omega
    obtain ⟨r4, cells1, hr4, hr4_spec⟩ := copy_bits_refines cells r.cursor w.cursor n hdisj
    have hbounds : r.cursor.val + n.val ≤ 8 * cells.length ∧
        w.cursor.val + n.val ≤ 8 * cells.length ∧
        r.cursor.val + n.val ≤ U32.max ∧
        w.cursor.val + n.val ≤ U32.max := by
      have hr_end : r.«end».val ≤ regs.cell_top.val := hst.read_end_le (regs.read_len.val - 1) (by omega)
      have hw_end : w.«end».val ≤ regs.cell_top.val := hst.write_end_le (regs.write_len.val - 1) (by omega)
      have htop := hst.cell_top_le
      have hru := u32_val_le_max r.«end»
      have hwu := u32_val_le_max w.«end»
      omega
    rw [if_pos hbounds] at hr4_spec
    obtain ⟨rfl, hlen1, hcopied, hpres⟩ := hr4_spec
    obtain ⟨idx, hidx, hset⟩ :=
      set_top_ok (frames := wf) { w with cursor := c, _pad := 0#u32 } hw_pos hst.write_len_le
    refine ⟨cells1, wf.set idx { w with cursor := c, _pad := 0#u32 }, c,
      by simp [htop_r, htop_w, hr2, hr3, hr4, with_cursor_eq, hset], ?_, hlen1,
      Slice.set_length _ _ _, hc_val, ?_, ?_, hpres⟩
    · set bits := s.activeReadFrame.nextData.take n.val
      have hbits_len : bits.length = n.val := by simp [bits, Nat.min_eq_left hr_next]
      have hcm : CellsMatch cells1 w.cursor.val bits :=
        (hr_match.cells_next.take n.val).copy_range fun k hk => hcopied k (by omega)
      have hc_bits : c.val = w.cursor.val + bits.length := by omega
      have hst' := hst.advance_write bits (by omega) hlen1 c idx hidx
        hc_bits hcm (by simpa only [hbits_len] using hpres)
      simpa only [hbits_len] using hst'
    · intro k hk
      simp [Slice.set_val_eq, hidx, show regs.write_len.val - 1 ≠ k by omega]
    · simp [Slice.set_val_eq, hidx]
  · cases hexec

private theorem write_buf_refines_exec
    {cells : Slice Std.U8} {rf wf : Slice bit_machine.Frame} {regs : bit_machine.Regs}
    {s s' : Simplicity.BitMachine.RunState}
    (hst : RefinesState cells rf wf regs s)
    (buf : Slice Std.U8) (off n : Std.U32)
    (cs : List Simplicity.BitMachine.Cell)
    (hcs_len : cs.length = n.val)
    (hbuf_len : off.val + n.val ≤ 8 * buf.length)
    (hbuf_u32 : off.val + n.val ≤ U32.max)
    (hbuf_match : CellsMatch buf off.val cs)
    (hexec : Simplicity.BitMachine.exec (.writeCells cs) s = .running s') :
    let w := wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by have := hst.write_len_eq; have := hst.write_len_le; omega)
    ∃ cells' wf' c,
      bit_machine.write_buf cells wf regs buf off n = ok (core.result.Result.Ok (), cells', wf') ∧
      RefinesState cells' rf wf' regs s' ∧
      cells'.length = cells.length ∧
      ∃ (hwf'_len : wf'.length = wf.length),
      c.val = w.cursor.val + n.val ∧
      (∀ k (hk : k < regs.write_len.val - 1),
        wf'.val[k]'(show k < wf'.length by have := hst.write_len_le; omega) =
          wf.val[k]'(show k < wf.length by have := hst.write_len_le; omega)) ∧
      wf'.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf'.length by have := hst.write_len_eq; have := hst.write_len_le; omega) =
        { w with cursor := c, _pad := 0#u32 } ∧
      (∀ q, ¬ (w.cursor.val ≤ q ∧ q < w.cursor.val + n.val) → bitAt cells' q = bitAt cells q) := by
  have hw_pos : 1 ≤ regs.write_len.val := by have := hst.write_len_eq; omega
  intro w
  have hw_match : WriteFrameMatches cells w s.activeWriteFrame := hst.active_write
  simp only [Simplicity.BitMachine.exec] at hexec
  split at hexec
  · rename_i hempty
    injection hexec with hs'
    subst hs'
    unfold bit_machine.write_buf
    have htop : bit_machine.top wf regs.write_len = ok (core.result.Result.Ok w) :=
      top_ok hw_pos hst.write_len_le
    obtain ⟨r1, hr1, hr1_spec⟩ := advance_spec w n
    have hadv : w.cursor.val + n.val ≤ w.«end».val := by
      have := hw_match.end_eq; omega
    rw [if_pos hadv] at hr1_spec
    obtain ⟨c, rfl, hc_val⟩ := hr1_spec
    obtain ⟨r2, cells1, hr2, hr2_spec⟩ := copy_from_buf_refines cells w.cursor buf off n
    have hbounds : off.val + n.val ≤ 8 * buf.length ∧
        w.cursor.val + n.val ≤ 8 * cells.length ∧
        off.val + n.val ≤ U32.max ∧
        w.cursor.val + n.val ≤ U32.max := by
      have hw_end : w.«end».val ≤ regs.cell_top.val := hst.write_end_le (regs.write_len.val - 1) (by omega)
      have htop := hst.cell_top_le
      have hwu := u32_val_le_max w.«end»
      omega
    rw [if_pos hbounds] at hr2_spec
    obtain ⟨rfl, hlen1, hcopied, hpres⟩ := hr2_spec
    obtain ⟨idx, hidx, hset⟩ :=
      set_top_ok (frames := wf) { w with cursor := c, _pad := 0#u32 } hw_pos hst.write_len_le
    refine ⟨cells1, wf.set idx { w with cursor := c, _pad := 0#u32 }, c,
      by simp [htop, hr1, hr2, with_cursor_eq, hset], ?_, hlen1,
      Slice.set_length _ _ _, hc_val, ?_, ?_, hpres⟩
    · have hcm : CellsMatch cells1 w.cursor.val cs :=
        hbuf_match.copy_range fun k hk => hcopied k (by omega)
      have hc_cs : c.val = w.cursor.val + cs.length := by omega
      exact hst.advance_write cs hempty hlen1 c idx hidx hc_cs hcm
        (by simpa only [hcs_len] using hpres)
    · intro k hk
      simp [Slice.set_val_eq, hidx, show regs.write_len.val - 1 ≠ k by omega]
    · simp [Slice.set_val_eq, hidx]
  · cases hexec

private theorem fwd_refines_exec
    {cells : Slice Std.U8} {rf wf : Slice bit_machine.Frame} {regs : bit_machine.Regs}
    {s s' : Simplicity.BitMachine.RunState}
    (hst : RefinesState cells rf wf regs s)
    (n : Std.U32)
    (hexec : Simplicity.BitMachine.exec (.fwd n.val) s = .running s') :
    let r := rf.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf.length by have := hst.read_len_eq; have := hst.read_len_le; omega)
    ∃ rf' c,
      bit_machine.fwd rf regs n = ok (core.result.Result.Ok (), rf') ∧
      RefinesState cells rf' wf regs s' ∧
      ∃ (hrf'_len : rf'.length = rf.length),
      c.val = r.cursor.val + n.val ∧
      (∀ k (hk : k < regs.read_len.val - 1),
        rf'.val[k]'(show k < rf'.length by have := hst.read_len_le; omega) =
          rf.val[k]'(show k < rf.length by have := hst.read_len_le; omega)) ∧
      rf'.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf'.length by have := hst.read_len_eq; have := hst.read_len_le; omega) =
        { r with cursor := c, _pad := 0#u32 } := by
  have hr_pos : 1 ≤ regs.read_len.val := by have := hst.read_len_eq; omega
  intro r
  have hr_match : ReadFrameMatches cells r s.activeReadFrame := hst.active_read
  simp only [Simplicity.BitMachine.exec] at hexec
  split at hexec
  · rename_i hnext
    injection hexec with hs'
    subst hs'
    unfold bit_machine.fwd
    have htop : bit_machine.top rf regs.read_len = ok (core.result.Result.Ok r) :=
      top_ok hr_pos hst.read_len_le
    obtain ⟨r1, hr1, hr1_spec⟩ := advance_spec r n
    have hadv : r.cursor.val + n.val ≤ r.«end».val := by
      have := hr_match.end_eq; omega
    rw [if_pos hadv] at hr1_spec
    obtain ⟨c, rfl, hc_val⟩ := hr1_spec
    obtain ⟨idx, hidx, hset⟩ :=
      set_top_ok (frames := rf) { r with cursor := c, _pad := 0#u32 } hr_pos hst.read_len_le
    refine ⟨rf.set idx { r with cursor := c, _pad := 0#u32 }, c,
      by simp [htop, hr1, with_cursor_eq, hset], ?_,
      Slice.set_length _ _ _, hc_val, ?_, ?_⟩
    · refine hst.move_read_cursor
        ⟨(s.activeReadFrame.nextData.take n.val).reverse ++ s.activeReadFrame.prevData,
         s.activeReadFrame.nextData.drop n.val⟩ ?_ ?_ c idx hidx ?_
      · simp only [List.reverse_append, List.reverse_reverse, List.append_assoc,
          List.take_append_drop]
      · simp only [Simplicity.BitMachine.readSize, List.length_append, List.length_reverse,
          List.length_take, List.length_drop]
        omega
      · show c.val = r.start.val + _
        simp only [List.length_append, List.length_reverse, List.length_take]
        have := hr_match.cursor_eq; omega
    · intro k hk
      simp [Slice.set_val_eq, hidx, show regs.read_len.val - 1 ≠ k by omega]
    · simp [Slice.set_val_eq, hidx]
  · cases hexec

private theorem back_refines_exec
    {cells : Slice Std.U8} {rf wf : Slice bit_machine.Frame} {regs : bit_machine.Regs}
    {s s' : Simplicity.BitMachine.RunState}
    (hst : RefinesState cells rf wf regs s)
    (n : Std.U32)
    (hexec : Simplicity.BitMachine.exec (.bwd n.val) s = .running s') :
    let r := rf.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf.length by have := hst.read_len_eq; have := hst.read_len_le; omega)
    ∃ rf' c,
      bit_machine.back rf regs n = ok (core.result.Result.Ok (), rf') ∧
      RefinesState cells rf' wf regs s' ∧
      ∃ (hrf'_len : rf'.length = rf.length),
      c.val = r.cursor.val - n.val ∧
      (∀ k (hk : k < regs.read_len.val - 1),
        rf'.val[k]'(show k < rf'.length by have := hst.read_len_le; omega) =
          rf.val[k]'(show k < rf.length by have := hst.read_len_le; omega)) ∧
      rf'.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf'.length by have := hst.read_len_eq; have := hst.read_len_le; omega) =
        { r with cursor := c, _pad := 0#u32 } := by
  have hr_pos : 1 ≤ regs.read_len.val := by have := hst.read_len_eq; omega
  intro r
  have hr_match : ReadFrameMatches cells r s.activeReadFrame := hst.active_read
  simp only [Simplicity.BitMachine.exec] at hexec
  split at hexec
  · rename_i hprev
    injection hexec with hs'
    subst hs'
    unfold bit_machine.back
    have htop : bit_machine.top rf regs.read_len = ok (core.result.Result.Ok r) :=
      top_ok hr_pos hst.read_len_le
    obtain ⟨o, ho, ho_spec⟩ := u32_checked_sub_spec r.cursor n
    have hn_le : n.val ≤ r.cursor.val := by have := hr_match.cursor_eq; omega
    rw [if_pos hn_le] at ho_spec
    obtain ⟨c, rfl, hc_val⟩ := ho_spec
    have hstart_le : r.start.val ≤ c.val := by
      have := hr_match.cursor_eq; omega
    obtain ⟨idx, hidx, hset⟩ :=
      set_top_ok (frames := rf) { r with cursor := c, _pad := 0#u32 } hr_pos hst.read_len_le
    refine ⟨rf.set idx { r with cursor := c, _pad := 0#u32 }, c,
      by simp [htop, ho, hstart_le, with_cursor_eq, hset], ?_,
      Slice.set_length _ _ _, hc_val, ?_, ?_⟩
    · refine hst.move_read_cursor
        ⟨s.activeReadFrame.prevData.drop n.val,
         (s.activeReadFrame.prevData.take n.val).reverse ++ s.activeReadFrame.nextData⟩
        ?_ ?_ c idx hidx ?_
      · rw [← List.append_assoc, ← List.reverse_append, List.take_append_drop]
      · simp only [Simplicity.BitMachine.readSize, List.length_append, List.length_reverse,
          List.length_take, List.length_drop]
        omega
      · show c.val = r.start.val + _
        simp only [List.length_drop]
        have := hr_match.cursor_eq; omega
    · intro k hk
      simp [Slice.set_val_eq, hidx, show regs.read_len.val - 1 ≠ k by omega]
    · simp [Slice.set_val_eq, hidx]
  · cases hexec

private theorem new_frame_refines_exec
    {cells : Slice Std.U8} {rf wf : Slice bit_machine.Frame} {regs : bit_machine.Regs}
    {s : Simplicity.BitMachine.RunState}
    (hst : RefinesState cells rf wf regs s)
    (n : Std.U32)
    (hcells_cap : Simplicity.BitMachine.runStateCells s + n.val ≤ min (8 * cells.length) U32.max)
    (hframes_cap : Simplicity.BitMachine.runStateFrames s + 1 ≤ min (min rf.length wf.length) U32.max) :
    ∃ wf' regs' e,
      bit_machine.new_frame (Slice.len cells) (Slice.len rf) wf regs n =
        ok (core.result.Result.Ok (), wf', regs') ∧
      RefinesState cells rf wf' regs'
        ⟨s.inactiveReadFrames, s.activeReadFrame,
         Simplicity.BitMachine.newWriteFrame n.val,
         s.activeWriteFrame :: s.inactiveWriteFrames⟩ ∧
      ∃ (hwf'_len : wf'.length = wf.length),
      e.val = regs.cell_top.val + n.val ∧
      regs'.cell_top = e ∧
      regs'.read_len = regs.read_len ∧
      regs'.write_len.val = regs.write_len.val + 1 ∧
      regs'.stack_len = regs.stack_len ∧
      (∀ k (hk : k < regs.write_len.val),
        wf'.val[k]'(show k < wf'.length by have := hst.write_len_le; omega) =
          wf.val[k]'(show k < wf.length by have := hst.write_len_le; omega)) ∧
      wf'.val[regs.write_len.val]'(show regs.write_len.val < wf'.length by
        have := hst.frames_eq; have := hst.read_len_eq; omega) =
        { start := regs.cell_top, cursor := regs.cell_top, «end» := e, _pad := 0#u32 } := by
  have hr_pos : 1 ≤ regs.read_len.val := by have := hst.read_len_eq; omega
  have hw_pos : 1 ≤ regs.write_len.val := by have := hst.write_len_eq; omega
  have hfr_eq := hst.frames_eq
  have hcap_le : regs.read_len.val + regs.write_len.val + 1 ≤ min rf.length wf.length := by omega
  unfold bit_machine.new_frame
  simp only [slice_len_ok, lift, bind_tc_ok]
  set cap := if Slice.len rf < Slice.len wf then Slice.len rf else Slice.len wf
  have hcap_eq : (if Slice.len rf < Slice.len wf then ok (Slice.len rf) else ok (Slice.len wf)) =
      ok cap := by by_cases h : Slice.len rf < Slice.len wf <;> simp [cap, h]
  have hcap_val : cap.val = min rf.length wf.length := by
    by_cases hlt : Slice.len rf < Slice.len wf
    · have hlt' : rf.length < wf.length := by simpa [Slice.len_val] using hlt
      simp only [cap, hlt, ↓reduceIte, Slice.len_val]; omega
    · have hge' : wf.length ≤ rf.length := by
        have : ¬ ((Slice.len rf).val < (Slice.len wf).val) := hlt
        simp only [Slice.len_val] at this; omega
      simp only [cap, hlt, ↓reduceIte, Slice.len_val]; omega
  rw [hcap_eq, bind_tc_ok]
  have hw_cast : (UScalar.cast .Usize regs.write_len).val = regs.write_len.val :=
    U32.cast_Usize_val_eq _
  have hr_cast : (UScalar.cast .Usize regs.read_len).val = regs.read_len.val :=
    U32.cast_Usize_val_eq _
  have h1 : ¬ (UScalar.cast .Usize regs.write_len ≥ cap) := by
    show ¬ (cap.val ≤ (UScalar.cast .Usize regs.write_len).val); omega
  simp only [h1, ↓reduceIte]
  obtain ⟨i2, hi2, hi2_val⟩ := usize_sub_ok (x := cap) (y := UScalar.cast .Usize regs.write_len) (by omega)
  have h2 : ¬ (UScalar.cast .Usize regs.read_len ≥ i2) := by
    show ¬ (i2.val ≤ (UScalar.cast .Usize regs.read_len).val); omega
  rw [hi2, bind_tc_ok]
  simp only [h2, ↓reduceIte]
  obtain ⟨o, ho, ho_spec⟩ := u32_checked_add_spec regs.cell_top n
  have htop_u32 : regs.cell_top.val + n.val ≤ U32.max := by rw [hst.cell_top_eq]; omega
  rw [if_pos htop_u32] at ho_spec
  obtain ⟨e, rfl, he_val⟩ := ho_spec
  have hfit : e.val ≤ 8 * cells.length := by rw [he_val, hst.cell_top_eq]; omega
  obtain ⟨r, hr, hr_spec⟩ := inc_spec regs.write_len
  have hw_u32 : regs.write_len.val + 1 ≤ U32.max := by omega
  rw [if_pos hw_u32] at hr_spec
  obtain ⟨l, rfl, hl_val⟩ := hr_spec
  have h3 : ¬ (UScalar.cast .Usize regs.write_len ≥ Slice.len wf) := by
    show ¬ ((Slice.len wf).val ≤ (UScalar.cast .Usize regs.write_len).val)
    rw [Slice.len_val, hw_cast]; omega
  let fNew : bit_machine.Frame :=
    { start := regs.cell_top, cursor := regs.cell_top, «end» := e, _pad := 0#u32 }
  have hw_vlt : (UScalar.cast .Usize regs.write_len).val < wf.val.length := by
    rw [hw_cast]; show regs.write_len.val < wf.length; omega
  have hupd : Slice.update wf (UScalar.cast .Usize regs.write_len) fNew =
      ok (wf.set (UScalar.cast .Usize regs.write_len) fNew) := by
    simp only [Slice.update, List.getElem?_eq_getElem hw_vlt, Slice.set, Slice.setAtNat]
  let wf' := wf.set (UScalar.cast .Usize regs.write_len) fNew
  have hwf'_len : wf'.length = wf.length := Slice.set_length _ _ _
  have hwf'_at : ∀ (j : Nat) (hj : j < l.val),
      wf'.val[j]'(show j < wf'.length by omega) =
        if j = regs.write_len.val then fNew
        else wf.val[j]'(show j < wf.length by omega) := by
    intro j hj
    by_cases hjeq : j = regs.write_len.val
    · simp only [hjeq, ↓reduceIte, wf', Slice.set_val_eq, hw_cast]; simp
    · simp only [hjeq, ↓reduceIte, wf', Slice.set_val_eq, hw_cast]
      simp [show regs.write_len.val ≠ j by omega]
  refine ⟨wf', { regs with cell_top := e, write_len := l }, e,
    by simp [ho, bits_fit_spec, hfit, hr, h3, hupd, fNew, wf'], ?_,
    hwf'_len, he_val, rfl, rfl, hl_val, rfl, ?_, ?_⟩
  · refine
      { read_len_eq := hst.read_len_eq
        write_len_eq := by dsimp only; simp only [List.length_cons]; have := hst.write_len_eq; omega
        read_len_le := hst.read_len_le
        write_len_le := by dsimp only; rw [hwf'_len]; omega
        cell_top_eq := by
          dsimp only
          have h := Simplicity.BitMachine.exec_newFrame_cells (n := n.val) (s := s) rfl
          rw [h, ← hst.cell_top_eq]; exact he_val
        cell_top_le := hfit
        active_read := hst.active_read
        inactive_reads := hst.inactive_reads
        active_write := ?_
        inactive_writes := fun j hj => ?_
        read_end_le := fun j hj => by dsimp only; exact Nat.le_trans (hst.read_end_le j hj) (by omega)
        write_end_le := fun j hj => ?_
        read_disjoint := hst.read_disjoint
        write_disjoint := fun i j hi hj hne => ?_
        rw_disjoint := fun i j hi hj => ?_ }
    · dsimp only
      have hidx : l.val - 1 = regs.write_len.val := by omega
      simp only [hidx]
      rw [hwf'_at regs.write_len.val (by omega), if_pos rfl]
      exact ⟨by simp [fNew], by simp [fNew, he_val], rfl, CellsMatch.nil _ _⟩
    · dsimp only at hj ⊢
      rw [hwf'_at j (by omega), if_neg (by omega)]
      by_cases htop : j = regs.write_len.val - 1
      · subst htop
        have hzero : l.val - 2 - (regs.write_len.val - 1) = 0 := by omega
        simp only [hzero, List.getElem_cons_zero]
        exact hst.active_write
      · have hsucc : l.val - 2 - j = (regs.write_len.val - 2 - j) + 1 := by omega
        simp only [hsucc, List.getElem_cons_succ]
        exact hst.inactive_writes j (by omega)
    · dsimp only at hj ⊢
      rw [hwf'_at j hj]
      split
      · exact Nat.le_refl _
      · exact Nat.le_trans (hst.write_end_le j (by omega)) (by omega)
    · dsimp only at hi hj ⊢
      rw [hwf'_at i hi, hwf'_at j hj]
      split <;> split
      · omega
      · exact Or.inr (hst.write_end_le j (by omega))
      · exact Or.inl (hst.write_end_le i (by omega))
      · exact hst.write_disjoint i j (by omega) (by omega) hne
    · dsimp only at hi hj ⊢
      rw [hwf'_at j hj]
      split
      · exact Or.inl (hst.read_end_le i hi)
      · exact hst.rw_disjoint i j hi (by omega)
  · intro k hk
    rw [hwf'_at k (by omega), if_neg (by omega)]
  · rw [hwf'_at regs.write_len.val (by omega), if_pos rfl]

private theorem move_frame_refines_exec
    {cells : Slice Std.U8} {rf wf : Slice bit_machine.Frame} {regs : bit_machine.Regs}
    {s s' : Simplicity.BitMachine.RunState}
    (hst : RefinesState cells rf wf regs s)
    (hrf_cap : regs.read_len.val < rf.length)
    (hr_u32 : regs.read_len.val + 1 ≤ U32.max)
    (hexec : Simplicity.BitMachine.exec .moveFrame s = .running s') :
    let w := wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by have := hst.write_len_eq; have := hst.write_len_le; omega)
    ∃ rf' regs',
      bit_machine.move_frame rf wf regs = ok (core.result.Result.Ok (), rf', regs') ∧
      RefinesState cells rf' wf regs' s' ∧
      ∃ (hrf'_len : rf'.length = rf.length),
      regs'.cell_top = regs.cell_top ∧
      regs'.read_len.val = regs.read_len.val + 1 ∧
      regs'.write_len.val = regs.write_len.val - 1 ∧
      regs'.stack_len = regs.stack_len ∧
      (∀ k (hk : k < regs.read_len.val),
        rf'.val[k]'(show k < rf'.length by omega) =
          rf.val[k]'(show k < rf.length by have := hst.read_len_le; omega)) ∧
      rf'.val[regs.read_len.val]'(show regs.read_len.val < rf'.length by omega) =
        { w with cursor := w.start, _pad := 0#u32 } := by
  rcases s with ⟨irf, arf, ⟨wd, we⟩, iwf⟩
  cases we with
  | succ _ => simp only [Simplicity.BitMachine.exec, reduceCtorEq] at hexec
  | zero =>
    cases iwf with
    | nil => simp only [Simplicity.BitMachine.exec, reduceCtorEq] at hexec
    | cons awf' iwf' =>
      simp only [Simplicity.BitMachine.exec, Simplicity.BitMachine.Outcome.running.injEq] at hexec
      subst hexec
      have hr_pos : 1 ≤ regs.read_len.val := by have := hst.read_len_eq; omega
      have hw_ge2 : 2 ≤ regs.write_len.val := by
        have := hst.write_len_eq; simp only [List.length_cons] at this; omega
      intro w
      have hw_match : WriteFrameMatches cells w ⟨wd, 0⟩ := hst.active_write
      unfold bit_machine.move_frame
      have hnotlt : ¬ (regs.write_len < 2#u32) := by
        show ¬ (regs.write_len.val < (2#u32).val); change ¬ (regs.write_len.val < 2); omega
      have htop : bit_machine.top wf regs.write_len = ok (core.result.Result.Ok w) :=
        top_ok (by omega) hst.write_len_le
      have hcur_end_val : w.cursor.val = w.«end».val := by
        have := hw_match.end_eq; dsimp only at this; omega
      obtain ⟨r1, hr1, hr1_spec⟩ := inc_spec regs.read_len
      rw [if_pos hr_u32] at hr1_spec
      obtain ⟨l, rfl, hl_val⟩ := hr1_spec
      have hr_cast : (UScalar.cast .Usize regs.read_len).val = regs.read_len.val :=
        U32.cast_Usize_val_eq _
      have hnotle_rf : ¬ (rf.val.length ≤ regs.read_len.val) := by
        show ¬ (rf.length ≤ regs.read_len.val); omega
      let rNew : bit_machine.Frame := { w with cursor := w.start, _pad := 0#u32 }
      have hr_vlt : (UScalar.cast .Usize regs.read_len).val < rf.val.length := by
        rw [hr_cast]; exact hrf_cap
      have hupd : Slice.update rf (UScalar.cast .Usize regs.read_len) rNew =
          ok (rf.set (UScalar.cast .Usize regs.read_len) rNew) := by
        simp only [Slice.update, List.getElem?_eq_getElem hr_vlt, Slice.set, Slice.setAtNat]
      obtain ⟨i1, hi1, hi1_val⟩ := u32_sub_ok (x := regs.write_len) (y := 1#u32) (by change 1 ≤ regs.write_len.val; omega)
      change i1.val = regs.write_len.val - 1 at hi1_val
      let rf' := rf.set (UScalar.cast .Usize regs.read_len) rNew
      have hrf'_len : rf'.length = rf.length := Slice.set_length _ _ _
      have hrf'_at : ∀ (j : Nat) (hj : j < l.val),
          rf'.val[j]'(show j < rf'.length by omega) =
            if j = regs.read_len.val then rNew
            else rf.val[j]'(show j < rf.length by have := hst.read_len_le; omega) := by
        intro j hj
        by_cases hjeq : j = regs.read_len.val
        · simp only [hjeq, ↓reduceIte, rf', Slice.set_val_eq, hr_cast]; simp
        · simp only [hjeq, ↓reduceIte, rf', Slice.set_val_eq, hr_cast]
          simp [show regs.read_len.val ≠ j by omega]
      refine ⟨rf', { regs with read_len := l, write_len := i1 },
        by simp [hnotlt, htop, hcur_end_val, hr1, lift, slice_len_ok, hnotle_rf, with_cursor_eq, hupd, hi1, rNew, rf'],
        ?_, hrf'_len, rfl, hl_val, hi1_val, rfl, ?_, ?_⟩
      · refine
          { read_len_eq := by dsimp only; simp only [List.length_cons]; have := hst.read_len_eq; dsimp only at this; omega
            write_len_eq := by dsimp only; have := hst.write_len_eq; dsimp only at this; simp only [List.length_cons] at this; omega
            read_len_le := by dsimp only; rw [hrf'_len]; omega
            write_len_le := by dsimp only; have := hst.write_len_le; omega
            cell_top_eq := by
              dsimp only
              have hc := Simplicity.BitMachine.exec_moveFrame_cells
                (s := ⟨irf, arf, ⟨wd, 0⟩, awf' :: iwf'⟩)
                (s' := ⟨arf :: irf, Simplicity.BitMachine.setFrame wd.reverse, awf', iwf'⟩)
                (by simp [Simplicity.BitMachine.exec])
              rw [hc]; exact hst.cell_top_eq
            cell_top_le := hst.cell_top_le
            active_read := ?_
            inactive_reads := fun j hj => ?_
            active_write := ?_
            inactive_writes := fun j hj => ?_
            read_end_le := fun j hj => ?_
            write_end_le := fun j hj => by dsimp only at hj ⊢; exact hst.write_end_le j (by omega)
            read_disjoint := fun i j hi hj hne => ?_
            write_disjoint := fun i j hi hj hne => by
              dsimp only at hi hj ⊢; exact hst.write_disjoint i j (by omega) (by omega) hne
            rw_disjoint := fun i j hi hj => ?_ }
        · dsimp only
          have hidx : l.val - 1 = regs.read_len.val := by omega
          simp only [hidx]
          rw [hrf'_at regs.read_len.val (by omega), if_pos rfl]
          refine ⟨by simp [rNew], ?_, rfl, ?_⟩
          · simp only [rNew, Simplicity.BitMachine.setFrame, List.length_reverse]
            have h1 := hw_match.cursor_eq; have h2 := hw_match.end_eq
            dsimp only at h1 h2; omega
          · simpa only [rNew, Simplicity.BitMachine.setFrame, List.reverse_nil, List.nil_append] using
              hw_match.cells_match
        · dsimp only at hj ⊢
          rw [hrf'_at j (by omega), if_neg (by omega)]
          by_cases htop : j = regs.read_len.val - 1
          · subst htop
            have hzero : l.val - 2 - (regs.read_len.val - 1) = 0 := by omega
            simp only [hzero, List.getElem_cons_zero]
            exact hst.active_read
          · have hsucc : l.val - 2 - j = (regs.read_len.val - 2 - j) + 1 := by omega
            simp only [hsucc, List.getElem_cons_succ]
            exact hst.inactive_reads j (by omega)
        · dsimp only
          have hiw := hst.inactive_writes (i1.val - 1) (by omega)
          have hzero : regs.write_len.val - 2 - (i1.val - 1) = 0 := by omega
          simpa only [hzero, List.getElem_cons_zero] using hiw
        · dsimp only at hj ⊢
          have hiw := hst.inactive_writes j (by omega)
          have hsucc : regs.write_len.val - 2 - j = (i1.val - 2 - j) + 1 := by omega
          simpa only [hsucc, List.getElem_cons_succ] using hiw
        · dsimp only at hj ⊢
          rw [hrf'_at j hj]
          split
          · exact hst.write_end_le (regs.write_len.val - 1) (by omega)
          · exact hst.read_end_le j (by omega)
        · dsimp only at hi hj ⊢
          rw [hrf'_at i hi, hrf'_at j hj]
          split <;> split
          · omega
          · exact (hst.rw_disjoint j (regs.write_len.val - 1) (by omega) (by omega)).symm
          · exact hst.rw_disjoint i (regs.write_len.val - 1) (by omega) (by omega)
          · exact hst.read_disjoint i j (by omega) (by omega) hne
        · dsimp only at hi hj ⊢
          rw [hrf'_at i hi]
          split
          · exact hst.write_disjoint (regs.write_len.val - 1) j (by omega) (by omega) (by omega)
          · exact hst.rw_disjoint i j (by omega) (by omega)
      · intro k hk
        rw [hrf'_at k (by omega), if_neg (by omega)]
      · rw [hrf'_at regs.read_len.val (by omega), if_pos rfl]

private theorem drop_frame_refines_exec
    {cells : Slice Std.U8} {rf wf : Slice bit_machine.Frame} {regs : bit_machine.Regs}
    {s s' : Simplicity.BitMachine.RunState}
    (hst : RefinesState cells rf wf regs s)
    (hexec : Simplicity.BitMachine.exec .dropFrame s = .running s')
    (hr_end :
      (rf.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf.length by have := hst.read_len_eq; have := hst.read_len_le; omega)).«end» =
        regs.cell_top)
    (hrem_r : ∀ (j : Nat) (hj : j < regs.read_len.val - 1),
      (rf.val[j]'(show j < rf.length by have := hst.read_len_le; omega)).«end».val ≤
        (rf.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf.length by have := hst.read_len_eq; have := hst.read_len_le; omega)).start.val)
    (hrem_w : ∀ (j : Nat) (hj : j < regs.write_len.val),
      (wf.val[j]'(show j < wf.length by have := hst.write_len_le; omega)).«end».val ≤
        (rf.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf.length by have := hst.read_len_eq; have := hst.read_len_le; omega)).start.val) :
    let r := rf.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf.length by have := hst.read_len_eq; have := hst.read_len_le; omega)
    ∃ regs',
      bit_machine.drop_frame rf regs = ok (core.result.Result.Ok (), regs') ∧
      RefinesState cells rf wf regs' s' ∧
      regs'.cell_top = r.start ∧
      regs'.read_len.val = regs.read_len.val - 1 ∧
      regs'.write_len = regs.write_len ∧
      regs'.stack_len = regs.stack_len := by
  rcases s with ⟨irf, arf, awf, iwf⟩
  cases irf with
  | nil => simp only [Simplicity.BitMachine.exec, reduceCtorEq] at hexec
  | cons arf' irf' =>
    simp only [Simplicity.BitMachine.exec, Simplicity.BitMachine.Outcome.running.injEq] at hexec
    subst hexec
    have hr_ge2 : 2 ≤ regs.read_len.val := by
      have := hst.read_len_eq; simp only [List.length_cons] at this; omega
    intro r
    have hr_match : ReadFrameMatches cells r arf := hst.active_read
    have hr_end' : r.«end» = regs.cell_top := hr_end
    unfold bit_machine.drop_frame
    have hnotlt : ¬ (regs.read_len < 2#u32) := by
      show ¬ (regs.read_len.val < (2#u32).val); change ¬ (regs.read_len.val < 2); omega
    have htop : bit_machine.top rf regs.read_len = ok (core.result.Result.Ok r) :=
      top_ok (by omega) hst.read_len_le
    have hr_end_val : r.«end».val = regs.cell_top.val := congrArg UScalar.val hr_end'
    have hstart_le : r.start.val ≤ regs.cell_top.val := by
      have := hr_match.size_eq; omega
    obtain ⟨i, hi, hi_val⟩ := u32_sub_ok (x := regs.read_len) (y := 1#u32) (by change 1 ≤ regs.read_len.val; omega)
    change i.val = regs.read_len.val - 1 at hi_val
    refine ⟨{ regs with cell_top := r.start, read_len := i },
      by simp [hnotlt, htop, hr_end_val, hstart_le, hi], ?_, rfl, hi_val, rfl, rfl⟩
    have hcells := Simplicity.BitMachine.exec_dropFrame_cells
      (s := ⟨arf' :: irf', arf, awf, iwf⟩) (s' := ⟨irf', arf', awf, iwf⟩) rfl
    dsimp only at hcells
    have hr_start_eq : r.start.val = Simplicity.BitMachine.runStateCells ⟨irf', arf', awf, iwf⟩ := by
      have h1 := hr_match.size_eq
      have h3 := hst.cell_top_eq
      omega
    refine
      { read_len_eq := by dsimp only; have := hst.read_len_eq; simp only [List.length_cons] at this; omega
        write_len_eq := hst.write_len_eq
        read_len_le := by dsimp only; have := hst.read_len_le; omega
        write_len_le := hst.write_len_le
        cell_top_eq := hr_start_eq
        cell_top_le := by
          dsimp only
          have h1 := hr_match.size_eq
          have h2 : r.«end».val = regs.cell_top.val := congrArg UScalar.val hr_end'
          have h3 := hst.cell_top_le; omega
        active_read := by
          dsimp only
          have hir := hst.inactive_reads (i.val - 1) (by omega)
          have hzero : regs.read_len.val - 2 - (i.val - 1) = 0 := by omega
          simpa only [hzero, List.getElem_cons_zero] using hir
        inactive_reads := fun j hj => by
          dsimp only at hj ⊢
          have hir := hst.inactive_reads j (by omega)
          have hsucc : regs.read_len.val - 2 - j = (i.val - 2 - j) + 1 := by omega
          simpa only [hsucc, List.getElem_cons_succ] using hir
        active_write := hst.active_write
        inactive_writes := hst.inactive_writes
        read_end_le := fun j hj => by dsimp only at hj ⊢; exact hrem_r j (by omega)
        write_end_le := hrem_w
        read_disjoint := fun a b ha hb hne => by dsimp only at ha hb ⊢; exact hst.read_disjoint a b (by omega) (by omega) hne
        write_disjoint := hst.write_disjoint
        rw_disjoint := fun a b ha hb => by dsimp only at ha hb ⊢; exact hst.rw_disjoint a b (by omega) hb }

/-! ## Section 6: Unconditional Totality of `exec_*` and `exec_into` -/

private theorem slice_index_usize_ok {α : Type} (s : Slice α) (i : Std.Usize)
    (h : i.val < s.length) :
    Slice.index_usize s i = ok (s.val[i.val]'h) := by
  simp [Slice.index_usize, List.getElem?_eq_getElem h]

private theorem slice_update_ok {α : Type} (s : Slice α) (i : Std.Usize) (v : α)
    (h : i.val < s.length) :
    Slice.update s i v = ok (s.set i v) := by
  simp only [Slice.update, List.getElem?_eq_getElem h, Slice.set, Slice.setAtNat]

private theorem exec_inj_total
    (tys : Slice types.TyEntry) (ty_len : Std.Usize) (node1 : node.Node)
    (cells : Slice Std.U8) (wf : Slice bit_machine.Frame)
    (cs : Slice bit_machine.CallStep) (regs : bit_machine.Regs) (bit : Std.U8) :
    ∃ r cells' wf' cs' regs',
      bit_machine.exec_inj tys ty_len node1 cells wf cs regs bit =
        ok (r, cells', wf', cs', regs') := by
  unfold bit_machine.exec_inj
  obtain ⟨r, hr⟩ := sum_pads_total tys ty_len node1.tgt_ty
  rw [hr, bind_tc_ok]
  cases r with
  | Err e => exact ⟨_, _, _, _, _, rfl⟩
  | Ok p =>
    rcases p with ⟨pad_l, pad_r⟩
    dsimp only
    obtain ⟨r1, cells1, wf1, hr1⟩ := write_bit_total cells wf regs bit
    simp only [hr1, bind_tc_ok, uncurry]
    cases r1 with
    | Err e => exact ⟨_, _, _, _, _, rfl⟩
    | Ok u =>
      by_cases hb : bit = 0#u8
      · simp only [hb, ↓reduceIte, bind_tc_ok]
        obtain ⟨r2, wf2, hr2⟩ := skip_total wf1 regs pad_l
        simp only [hr2, bind_tc_ok, uncurry]
        cases r2 with
        | Err e => exact ⟨_, _, _, _, _, rfl⟩
        | Ok u2 =>
          obtain ⟨r3, cs1, regs1, hr3⟩ := push_total cs regs bit_machine.STEP_GOTO node1.left
          simp only [hr3, bind_tc_ok, uncurry]
          exact ⟨_, _, _, _, _, rfl⟩
      · simp only [hb, ↓reduceIte, bind_tc_ok]
        obtain ⟨r2, wf2, hr2⟩ := skip_total wf1 regs pad_r
        simp only [hr2, bind_tc_ok, uncurry]
        cases r2 with
        | Err e => exact ⟨_, _, _, _, _, rfl⟩
        | Ok u2 =>
          obtain ⟨r3, cs1, regs1, hr3⟩ := push_total cs regs bit_machine.STEP_GOTO node1.left
          simp only [hr3, bind_tc_ok, uncurry]
          exact ⟨_, _, _, _, _, rfl⟩

private theorem exec_drop_total
    (tys : Slice types.TyEntry) (ty_len : Std.Usize) (node1 : node.Node)
    (rf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep)
    (regs : bit_machine.Regs) :
    ∃ r rf' cs' regs',
      bit_machine.exec_drop tys ty_len node1 rf cs regs = ok (r, rf', cs', regs') := by
  unfold bit_machine.exec_drop
  obtain ⟨r, hr⟩ := ty_split_total tys ty_len node1.src_ty types.TY_PROD
  rw [hr, bind_tc_ok]
  cases r with
  | Err e => exact ⟨_, _, _, _, rfl⟩
  | Ok ab =>
    rcases ab with ⟨a, b⟩
    obtain ⟨r1, hr1⟩ := ty_width_total tys ty_len a
    simp [hr1]
    cases r1 with
    | Err e => exact ⟨_, _, _, _, rfl⟩
    | Ok w =>
      obtain ⟨r2, rf1, hr2⟩ := fwd_total rf regs w
      simp only [hr2, bind_tc_ok, uncurry]
      cases r2 with
      | Err e => exact ⟨_, _, _, _, rfl⟩
      | Ok u =>
        obtain ⟨r3, cs1, regs1, hr3⟩ := push_total cs regs bit_machine.STEP_BACK w
        simp only [hr3, bind_tc_ok, uncurry]
        cases r3 with
        | Err e => exact ⟨_, _, _, _, rfl⟩
        | Ok u3 =>
          obtain ⟨r4, cs2, regs2, hr4⟩ := push_total cs1 regs1 bit_machine.STEP_GOTO node1.left
          simp only [hr4, bind_tc_ok, uncurry]
          exact ⟨_, _, _, _, rfl⟩

private theorem exec_comp_total
    (tys : Slice types.TyEntry) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (node_len : Std.Usize) (node1 : node.Node)
    (cells_len read_cap : Std.Usize)
    (wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep)
    (regs : bit_machine.Regs) :
    ∃ r wf' cs' regs',
      bit_machine.exec_comp tys ty_len nodes node_len node1 cells_len read_cap wf cs regs =
        ok (r, wf', cs', regs') := by
  unfold bit_machine.exec_comp
  obtain ⟨r, hr⟩ := node_at_total nodes node_len node1.left
  rw [hr, bind_tc_ok]
  cases r with
  | Err e => exact ⟨_, _, _, _, rfl⟩
  | Ok n =>
    dsimp only
    obtain ⟨r1, hr1⟩ := ty_width_total tys ty_len n.tgt_ty
    simp only [hr1, bind_tc_ok]
    cases r1 with
    | Err e => exact ⟨_, _, _, _, rfl⟩
    | Ok w =>
      obtain ⟨r2, wf1, regs1, hr2⟩ := new_frame_total cells_len read_cap wf regs w
      simp only [hr2, bind_tc_ok, uncurry]
      cases r2 with
      | Err e => exact ⟨_, _, _, _, rfl⟩
      | Ok u2 =>
        obtain ⟨r3, cs1, regs2, hr3⟩ := push_total cs regs1 bit_machine.STEP_DROP_FRAME 0#u32
        simp only [hr3, bind_tc_ok, uncurry]
        cases r3 with
        | Err e => exact ⟨_, _, _, _, rfl⟩
        | Ok u3 =>
          obtain ⟨r4, cs2, regs3, hr4⟩ := push_total cs1 regs2 bit_machine.STEP_GOTO node1.right
          simp only [hr4, bind_tc_ok, uncurry]
          cases r4 with
          | Err e => exact ⟨_, _, _, _, rfl⟩
          | Ok u4 =>
            obtain ⟨r5, cs3, regs4, hr5⟩ := push_total cs2 regs3 bit_machine.STEP_MOVE_FRAME 0#u32
            simp only [hr5, bind_tc_ok, uncurry]
            cases r5 with
            | Err e => exact ⟨_, _, _, _, rfl⟩
            | Ok u5 =>
              obtain ⟨r6, cs4, regs5, hr6⟩ := push_total cs3 regs4 bit_machine.STEP_GOTO node1.left
              simp only [hr6, bind_tc_ok, uncurry]
              exact ⟨_, _, _, _, rfl⟩

private theorem exec_case_total
    (tys : Slice types.TyEntry) (ty_len : Std.Usize) (node1 : node.Node)
    (cells : Slice Std.U8) (rf : Slice bit_machine.Frame)
    (cs : Slice bit_machine.CallStep) (regs : bit_machine.Regs) :
    ∃ r rf' cs' regs',
      bit_machine.exec_case tys ty_len node1 cells rf cs regs = ok (r, rf', cs', regs') := by
  unfold bit_machine.exec_case
  obtain ⟨r, hr⟩ := ty_split_total tys ty_len node1.src_ty types.TY_PROD
  rw [hr, bind_tc_ok]
  cases r with
  | Err e => exact ⟨_, _, _, _, rfl⟩
  | Ok p =>
    rcases p with ⟨ab, _⟩
    obtain ⟨r1, hr1⟩ := sum_pads_total tys ty_len ab
    simp [hr1]
    cases r1 with
    | Err e => exact ⟨_, _, _, _, rfl⟩
    | Ok p1 =>
      rcases p1 with ⟨pad_l, pad_r⟩
      obtain ⟨r2, hr2⟩ := top_total rf regs.read_len
      simp [hr2]
      cases r2 with
      | Err e => exact ⟨_, _, _, _, rfl⟩
      | Ok f =>
        by_cases hge : f.«end».val ≤ f.cursor.val
        · simp only [hge, ↓reduceIte]; exact ⟨_, _, _, _, rfl⟩
        · simp only [hge, ↓reduceIte]
          obtain ⟨r3, hr3⟩ := get_bit_total cells f.cursor
          simp only [hr3, bind_tc_ok]
          cases r3 with
          | Err e => exact ⟨_, _, _, _, rfl⟩
          | Ok b =>
            by_cases hb : b = 0#u8
            · simp only [hb, ↓reduceIte]
              by_cases hop : node1.op = node.OP_ASSERTR
              · simp only [hop, ↓reduceIte]; exact ⟨_, _, _, _, rfl⟩
              · simp only [hop, ↓reduceIte]
                obtain ⟨o, ho, _⟩ := u32_checked_add_spec pad_l 1#u32
                simp only [ho, bind_tc_ok]
                cases o with
                | none => exact ⟨_, _, _, _, rfl⟩
                | some n =>
                  obtain ⟨r4, rf1, hr4⟩ := fwd_total rf regs n
                  simp only [hr4, bind_tc_ok, uncurry]
                  cases r4 with
                  | Err e => exact ⟨_, _, _, _, rfl⟩
                  | Ok u4 =>
                    obtain ⟨r5, cs1, regs1, hr5⟩ := push_total cs regs bit_machine.STEP_BACK n
                    simp only [hr5, bind_tc_ok, uncurry]
                    cases r5 with
                    | Err e => exact ⟨_, _, _, _, rfl⟩
                    | Ok u5 =>
                      obtain ⟨r6, cs2, regs2, hr6⟩ := push_total cs1 regs1 bit_machine.STEP_GOTO node1.left
                      simp only [hr6, bind_tc_ok, uncurry]
                      exact ⟨_, _, _, _, rfl⟩
            · simp only [hb, ↓reduceIte]
              by_cases hop : node1.op = node.OP_ASSERTL
              · simp only [hop, ↓reduceIte]; exact ⟨_, _, _, _, rfl⟩
              · simp only [hop, ↓reduceIte]
                obtain ⟨o, ho, _⟩ := u32_checked_add_spec pad_r 1#u32
                simp only [ho, bind_tc_ok]
                cases o with
                | none => exact ⟨_, _, _, _, rfl⟩
                | some n =>
                  obtain ⟨r4, rf1, hr4⟩ := fwd_total rf regs n
                  simp only [hr4, bind_tc_ok, uncurry]
                  cases r4 with
                  | Err e => exact ⟨_, _, _, _, rfl⟩
                  | Ok u4 =>
                    obtain ⟨r5, cs1, regs1, hr5⟩ := push_total cs regs bit_machine.STEP_BACK n
                    simp only [hr5, bind_tc_ok, uncurry]
                    cases r5 with
                    | Err e => exact ⟨_, _, _, _, rfl⟩
                    | Ok u5 =>
                      obtain ⟨r6, cs2, regs2, hr6⟩ := push_total cs1 regs1 bit_machine.STEP_GOTO node1.right
                      simp only [hr6, bind_tc_ok, uncurry]
                      exact ⟨_, _, _, _, rfl⟩

private theorem exec_disconnect_total
    (tys : Slice types.TyEntry) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (node1 : node.Node)
    (cells : Slice Std.U8) (rf wf : Slice bit_machine.Frame)
    (cs : Slice bit_machine.CallStep) (regs : bit_machine.Regs) :
    ∃ r cells' rf' wf' cs' regs',
      bit_machine.exec_disconnect tys ty_len nodes roots node_len node1 cells rf wf cs regs =
        ok (r, cells', rf', wf', cs', regs') := by
  unfold bit_machine.exec_disconnect
  obtain ⟨r, hr⟩ := node_at_total nodes node_len node1.left
  rw [hr, bind_tc_ok]
  cases r with
  | Err e => exact ⟨_, _, _, _, _, _, rfl⟩
  | Ok n =>
    simp only [lift, bind_tc_ok]
    set t := UScalar.cast .Usize node1.right
    by_cases hge1 : t ≥ node_len
    · simp only [hge1, ↓reduceIte]; exact ⟨_, _, _, _, _, _, rfl⟩
    · simp only [hge1, ↓reduceIte]
      rw [slice_len_ok, bind_tc_ok]
      by_cases hge2 : t ≥ Slice.len roots
      · simp only [hge2, ↓reduceIte]; exact ⟨_, _, _, _, _, _, rfl⟩
      · simp only [hge2, ↓reduceIte]
        have ht_lt : t.val < roots.length := by
          have : ¬ ((Slice.len roots).val ≤ t.val) := hge2
          rw [Slice.len_val] at this; omega
        rw [slice_index_usize_ok roots t ht_lt, bind_tc_ok]
        set nr := roots.val[t.val]'ht_lt
        obtain ⟨r1, hr1⟩ := ty_width_total tys ty_len n.src_ty
        simp only [hr1, bind_tc_ok]
        cases r1 with
        | Err e => exact ⟨_, _, _, _, _, _, rfl⟩
        | Ok w =>
          obtain ⟨r2, hr2⟩ := ty_width_total tys ty_len node1.src_ty
          simp only [hr2, bind_tc_ok]
          cases r2 with
          | Err e => exact ⟨_, _, _, _, _, _, rfl⟩
          | Ok w1 =>
            obtain ⟨r3, hr3⟩ := ty_split_total tys ty_len n.tgt_ty types.TY_PROD
            simp only [hr3, bind_tc_ok]
            cases r3 with
            | Err e => exact ⟨_, _, _, _, _, _, rfl⟩
            | Ok p =>
              rcases p with ⟨b, _⟩
              obtain ⟨r4, hr4⟩ := ty_width_total tys ty_len n.tgt_ty
              simp [hr4]
              cases r4 with
              | Err e => exact ⟨_, _, _, _, _, _, rfl⟩
              | Ok w2 =>
                obtain ⟨r5, hr5⟩ := ty_width_total tys ty_len b
                simp [hr5]
                cases r5 with
                | Err e => exact ⟨_, _, _, _, _, _, rfl⟩
                | Ok w3 =>
                  obtain ⟨o, ho, _⟩ := u32_checked_add_spec w1 256#u32
                  simp only [ho, bind_tc_ok]
                  cases o with
                  | none => exact ⟨_, _, _, _, _, _, rfl⟩
                  | some w4 =>
                    dsimp only
                    by_cases heq : w4.val = w.val
                    · simp only [heq, ↓reduceIte]
                      rw [slice_len_ok, bind_tc_ok, slice_len_ok, bind_tc_ok]
                      obtain ⟨r6, wf1, regs1, hr6⟩ :=
                        new_frame_total (Slice.len cells) (Slice.len rf) wf regs w
                      simp only [hr6, bind_tc_ok, uncurry]
                      cases r6 with
                      | Err e => exact ⟨_, _, _, _, _, _, rfl⟩
                      | Ok u6 =>
                        obtain ⟨r7, cells1, wf2, hr7⟩ :=
                          write_buf_total cells wf1 regs1 (Array.to_slice nr.cmr) 0#u32 256#u32
                        simp only [hr7, bind_tc_ok, uncurry]
                        cases r7 with
                        | Err e => exact ⟨_, _, _, _, _, _, rfl⟩
                        | Ok u7 =>
                          obtain ⟨r8, cells2, wf3, hr8⟩ :=
                            copy_total cells1 rf wf2 regs1 w1
                          simp only [hr8, bind_tc_ok, uncurry]
                          cases r8 with
                          | Err e => exact ⟨_, _, _, _, _, _, rfl⟩
                          | Ok u8 =>
                            obtain ⟨r9, rf1, regs2, hr9⟩ := move_frame_total rf wf3 regs1
                            simp only [hr9, bind_tc_ok, uncurry]
                            cases r9 with
                            | Err e => exact ⟨_, _, _, _, _, _, rfl⟩
                            | Ok u9 =>
                              rw [slice_len_ok, bind_tc_ok]
                              obtain ⟨r10, wf4, regs3, hr10⟩ :=
                                new_frame_total (Slice.len cells2) (Slice.len rf) wf3 regs2 w2
                              simp only [hr10, bind_tc_ok, uncurry]
                              cases r10 with
                              | Err e => exact ⟨_, _, _, _, _, _, rfl⟩
                              | Ok u10 =>
                                obtain ⟨r11, cs1, regs4, hr11⟩ :=
                                  push_total cs regs3 bit_machine.STEP_DROP_FRAME 0#u32
                                simp only [hr11, bind_tc_ok, uncurry]
                                cases r11 with
                                | Err e => exact ⟨_, _, _, _, _, _, rfl⟩
                                | Ok u11 =>
                                  obtain ⟨r12, cs2, regs5, hr12⟩ :=
                                    push_total cs1 regs4 bit_machine.STEP_DROP_FRAME 0#u32
                                  simp only [hr12, bind_tc_ok, uncurry]
                                  cases r12 with
                                  | Err e => exact ⟨_, _, _, _, _, _, rfl⟩
                                  | Ok u12 =>
                                    obtain ⟨r13, cs3, regs6, hr13⟩ :=
                                      push_total cs2 regs5 bit_machine.STEP_GOTO node1.right
                                    simp only [hr13, bind_tc_ok, uncurry]
                                    cases r13 with
                                    | Err e => exact ⟨_, _, _, _, _, _, rfl⟩
                                    | Ok u13 =>
                                      obtain ⟨r14, cs4, regs7, hr14⟩ :=
                                        push_total cs3 regs6 bit_machine.STEP_COPY_FWD w3
                                      simp only [hr14, bind_tc_ok, uncurry]
                                      cases r14 with
                                      | Err e => exact ⟨_, _, _, _, _, _, rfl⟩
                                      | Ok u14 =>
                                        obtain ⟨r15, cs5, regs8, hr15⟩ :=
                                          push_total cs4 regs7 bit_machine.STEP_MOVE_FRAME 0#u32
                                        simp only [hr15, bind_tc_ok, uncurry]
                                        cases r15 with
                                        | Err e => exact ⟨_, _, _, _, _, _, rfl⟩
                                        | Ok u15 =>
                                          obtain ⟨r16, cs6, regs9, hr16⟩ :=
                                            push_total cs5 regs8 bit_machine.STEP_GOTO node1.left
                                          simp only [hr16, bind_tc_ok, uncurry]
                                          exact ⟨_, _, _, _, _, _, rfl⟩
                    · simp only [heq, ↓reduceIte]; exact ⟨_, _, _, _, _, _, rfl⟩

private theorem jet_error_total (e : jets.JetError) :
    ∃ x, bit_machine.jet_error e = ok x := by
  unfold bit_machine.jet_error
  cases e <;> exact ⟨_, rfl⟩

/-- `exec_jet` never panics on any inputs. -/
private theorem exec_jet_total (tys : Slice types.TyEntry) (ty_len : Std.Usize) (n : node.Node)
    (cells : Slice Std.U8) (rf wf : Slice bit_machine.Frame) (regs : bit_machine.Regs) :
    ∃ r cells' wf', bit_machine.exec_jet tys ty_len n cells rf wf regs = ok (r, cells', wf') := by
  unfold bit_machine.exec_jet
  obtain ⟨r, hr⟩ := Jets.core_jet_in_bits_total n.aux0
  simp only [hr, bind_tc_ok]
  cases r with
  | Err e =>
    obtain ⟨x, hx⟩ := jet_error_total e
    simp only [hx, bind_tc_ok]; exact ⟨_, _, _, rfl⟩
  | Ok k =>
    obtain ⟨r1, hr1⟩ := Jets.core_jet_out_bits_total n.aux0
    simp only [hr1, bind_tc_ok]
    cases r1 with
    | Err e =>
      obtain ⟨x, hx⟩ := jet_error_total e
      simp only [hx, bind_tc_ok]; exact ⟨_, _, _, rfl⟩
    | Ok k1 =>
      obtain ⟨r2, hr2⟩ := ty_width_total tys ty_len n.src_ty
      simp only [hr2, bind_tc_ok]
      cases r2 with
      | Err e => exact ⟨_, _, _, rfl⟩
      | Ok w =>
        obtain ⟨r3, hr3⟩ := ty_width_total tys ty_len n.tgt_ty
        simp only [hr3, bind_tc_ok]
        cases r3 with
        | Err e => exact ⟨_, _, _, rfl⟩
        | Ok w1 =>
          simp only
          by_cases hb : (w != k) = true
          · rw [if_pos hb]; exact ⟨_, _, _, rfl⟩
          rw [if_neg hb]
          by_cases hb1 : (w1 != k1) = true
          · rw [if_pos hb1]; exact ⟨_, _, _, rfl⟩
          rw [if_neg hb1]
          obtain ⟨r4, hr4⟩ := top_total rf regs.read_len
          simp only [hr4, bind_tc_ok]
          cases r4 with
          | Err e => exact ⟨_, _, _, rfl⟩
          | Ok f =>
            obtain ⟨r5, hr5⟩ := top_total wf regs.write_len
            simp only [hr5, bind_tc_ok]
            cases r5 with
            | Err e => exact ⟨_, _, _, rfl⟩
            | Ok f1 =>
              obtain ⟨r6, hr6, _⟩ := advance_spec f k
              simp only [hr6, bind_tc_ok]
              cases r6 with
              | Err e => exact ⟨_, _, _, rfl⟩
              | Ok _ =>
                obtain ⟨r7, hr7, _⟩ := advance_spec f1 k1
                simp only [hr7, bind_tc_ok]
                cases r7 with
                | Err e => exact ⟨_, _, _, rfl⟩
                | Ok c =>
                  obtain ⟨r8, cells1, hr8⟩ :=
                    Jets.exec_core_jet_total n.aux0 cells f.cursor f1.cursor
                  simp only [hr8, bind_tc_ok, uncurry]
                  cases r8 with
                  | Err e =>
                    obtain ⟨x, hx⟩ := jet_error_total e
                    simp only [hx, bind_tc_ok]; exact ⟨_, _, _, rfl⟩
                  | Ok _ =>
                    obtain ⟨r9, wf1, hr9⟩ :=
                      set_top_total wf regs.write_len { f1 with cursor := c, _pad := 0#u32 }
                    simp only [with_cursor_eq, hr9, bind_tc_ok, uncurry]
                    exact ⟨_, _, _, rfl⟩

private theorem exec_node_total
    (tys : Slice types.TyEntry) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (witness_bits word_bits cells : Slice Std.U8)
    (rf wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep)
    (regs : bit_machine.Regs) (idx : Std.U32) :
    ∃ r cells' rf' wf' cs' regs',
      bit_machine.exec_node tys ty_len nodes roots node_len witness_bits word_bits
          cells rf wf cs regs idx =
        ok (r, cells', rf', wf', cs', regs') := by
  unfold bit_machine.exec_node
  obtain ⟨r, hr⟩ := node_at_total nodes node_len idx
  rw [hr, bind_tc_ok]
  cases r with
  | Err e => exact ⟨_, _, _, _, _, _, rfl⟩
  | Ok n =>
    simp only
    by_cases h1 : n.op = node.OP_UNIT
    · simp only [h1, ↓reduceIte]; exact ⟨_, _, _, _, _, _, rfl⟩
    · simp only [h1, ↓reduceIte]
      by_cases h2 : n.op = node.OP_IDEN
      · simp only [h2, ↓reduceIte]
        obtain ⟨r1, hr1⟩ := ty_width_total tys ty_len n.src_ty
        simp only [hr1, bind_tc_ok]
        cases r1 with
        | Err e => exact ⟨_, _, _, _, _, _, rfl⟩
        | Ok w =>
          obtain ⟨r2, cells1, wf1, hr2⟩ := copy_total cells rf wf regs w
          simp only [hr2, bind_tc_ok]; exact ⟨_, _, _, _, _, _, rfl⟩
      · simp only [h2, ↓reduceIte]
        by_cases h3 : n.op = node.OP_INJL
        · simp only [h3, ↓reduceIte]
          obtain ⟨r1, cells1, wf1, cs1, regs1, hr1⟩ := exec_inj_total tys ty_len n cells wf cs regs 0#u8
          simp only [hr1, bind_tc_ok]; exact ⟨_, _, _, _, _, _, rfl⟩
        · simp only [h3, ↓reduceIte]
          by_cases h4 : n.op = node.OP_INJR
          · simp only [h4, ↓reduceIte]
            obtain ⟨r1, cells1, wf1, cs1, regs1, hr1⟩ := exec_inj_total tys ty_len n cells wf cs regs 1#u8
            simp only [hr1, bind_tc_ok]; exact ⟨_, _, _, _, _, _, rfl⟩
          · simp only [h4, ↓reduceIte]
            by_cases h5 : n.op = node.OP_TAKE
            · simp only [h5, ↓reduceIte]
              obtain ⟨r1, cs1, regs1, hr1⟩ := push_total cs regs bit_machine.STEP_GOTO n.left
              simp only [hr1, bind_tc_ok]; exact ⟨_, _, _, _, _, _, rfl⟩
            · simp only [h5, ↓reduceIte]
              by_cases h6 : n.op = node.OP_DROP
              · simp only [h6, ↓reduceIte]
                obtain ⟨r1, rf1, cs1, regs1, hr1⟩ := exec_drop_total tys ty_len n rf cs regs
                simp only [hr1, bind_tc_ok]; exact ⟨_, _, _, _, _, _, rfl⟩
              · simp only [h6, ↓reduceIte]
                by_cases h7 : n.op = node.OP_COMP
                · simp only [h7, ↓reduceIte]
                  rw [slice_len_ok, bind_tc_ok, slice_len_ok, bind_tc_ok]
                  obtain ⟨r1, wf1, cs1, regs1, hr1⟩ :=
                    exec_comp_total tys ty_len nodes node_len n (Slice.len cells) (Slice.len rf) wf cs regs
                  simp only [hr1, bind_tc_ok]; exact ⟨_, _, _, _, _, _, rfl⟩
                · simp only [h7, ↓reduceIte]
                  by_cases h8 : n.op = node.OP_CASE
                  · simp only [h8, ↓reduceIte]
                    obtain ⟨r1, rf1, cs1, regs1, hr1⟩ := exec_case_total tys ty_len n cells rf cs regs
                    simp only [hr1, bind_tc_ok]; exact ⟨_, _, _, _, _, _, rfl⟩
                  · simp only [h8, ↓reduceIte]
                    by_cases h9 : n.op = node.OP_ASSERTL
                    · simp only [h9, ↓reduceIte]
                      obtain ⟨r1, rf1, cs1, regs1, hr1⟩ := exec_case_total tys ty_len n cells rf cs regs
                      simp only [hr1, bind_tc_ok]; exact ⟨_, _, _, _, _, _, rfl⟩
                    · simp only [h9, ↓reduceIte]
                      by_cases h10 : n.op = node.OP_ASSERTR
                      · simp only [h10, ↓reduceIte]
                        obtain ⟨r1, rf1, cs1, regs1, hr1⟩ := exec_case_total tys ty_len n cells rf cs regs
                        simp only [hr1, bind_tc_ok]; exact ⟨_, _, _, _, _, _, rfl⟩
                      · simp only [h10, ↓reduceIte]
                        by_cases h11 : n.op = node.OP_PAIR
                        · simp only [h11, ↓reduceIte]
                          obtain ⟨r1, cs1, regs1, hr1⟩ := push_total cs regs bit_machine.STEP_GOTO n.right
                          simp only [hr1, bind_tc_ok, uncurry]
                          cases r1 with
                          | Err e => exact ⟨_, _, _, _, _, _, rfl⟩
                          | Ok u =>
                            obtain ⟨r2, cs2, regs2, hr2⟩ := push_total cs1 regs1 bit_machine.STEP_GOTO n.left
                            simp only [hr2, bind_tc_ok, uncurry]; exact ⟨_, _, _, _, _, _, rfl⟩
                        · simp only [h11, ↓reduceIte]
                          by_cases h12 : n.op = node.OP_DISCONNECT
                          · simp only [h12, ↓reduceIte]
                            exact exec_disconnect_total tys ty_len nodes roots node_len n cells rf wf cs regs
                          · simp only [h12, ↓reduceIte]
                            by_cases h13 : n.op = node.OP_WITNESS
                            · simp only [h13, ↓reduceIte]
                              obtain ⟨r1, hr1⟩ := ty_width_total tys ty_len n.tgt_ty
                              simp only [hr1, bind_tc_ok]
                              cases r1 with
                              | Err e => exact ⟨_, _, _, _, _, _, rfl⟩
                              | Ok w =>
                                by_cases hne : n.right != w
                                · simp only [hne, ↓reduceIte]; exact ⟨_, _, _, _, _, _, rfl⟩
                                · simp only [hne]
                                  obtain ⟨r2, cells1, wf1, hr2⟩ := write_buf_total cells wf regs witness_bits n.left w
                                  simp only [hr2, bind_tc_ok, uncurry]; exact ⟨_, _, _, _, _, _, rfl⟩
                            · simp only [h13, ↓reduceIte]
                              by_cases h14 : n.op = node.OP_WORD
                              · simp only [h14, ↓reduceIte]
                                obtain ⟨r1, hr1⟩ := ty_width_total tys ty_len n.tgt_ty
                                simp only [hr1, bind_tc_ok]
                                cases r1 with
                                | Err e => exact ⟨_, _, _, _, _, _, rfl⟩
                                | Ok w =>
                                  obtain ⟨r2, cells1, wf1, hr2⟩ := write_buf_total cells wf regs word_bits n.left w
                                  simp only [hr2, bind_tc_ok, uncurry]; exact ⟨_, _, _, _, _, _, rfl⟩
                              · simp only [h14, ↓reduceIte]
                                by_cases h15 : n.op = node.OP_FAIL
                                · simp only [h15, ↓reduceIte]; exact ⟨_, _, _, _, _, _, rfl⟩
                                · simp only [h15, ↓reduceIte]
                                  by_cases h16 : n.op = node.OP_JET
                                  · obtain ⟨r1, cells1, wf1, hr1⟩ :=
                                      exec_jet_total tys ty_len n cells rf wf regs
                                    simp only [h16, ↓reduceIte, hr1, bind_tc_ok, uncurry]
                                    exact ⟨_, _, _, _, _, _, rfl⟩
                                  · simp only [h16, ↓reduceIte]; exact ⟨_, _, _, _, _, _, rfl⟩

private theorem exec_step_total
    (tys : Slice types.TyEntry) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (witness_bits word_bits cells : Slice Std.U8)
    (rf wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep)
    (regs : bit_machine.Regs) (step : bit_machine.CallStep) :
    ∃ r cells' rf' wf' cs' regs',
      bit_machine.exec_step tys ty_len nodes roots node_len witness_bits word_bits
          cells rf wf cs regs step =
        ok (r, cells', rf', wf', cs', regs') := by
  unfold bit_machine.exec_step
  by_cases h1 : step.tag = bit_machine.STEP_GOTO
  · simp only [h1, ↓reduceIte]
    exact exec_node_total tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs regs step.arg
  · simp only [h1, ↓reduceIte]
    by_cases h2 : step.tag = bit_machine.STEP_MOVE_FRAME
    · simp only [h2, ↓reduceIte]
      obtain ⟨r, rf1, regs1, hr⟩ := move_frame_total rf wf regs
      simp only [hr, bind_tc_ok]; exact ⟨_, _, _, _, _, _, rfl⟩
    · simp only [h2, ↓reduceIte]
      by_cases h3 : step.tag = bit_machine.STEP_DROP_FRAME
      · simp only [h3, ↓reduceIte]
        obtain ⟨r, regs1, hr⟩ := drop_frame_total rf regs
        simp only [hr, bind_tc_ok]; exact ⟨_, _, _, _, _, _, rfl⟩
      · simp only [h3, ↓reduceIte]
        by_cases h4 : step.tag = bit_machine.STEP_COPY_FWD
        · simp only [h4, ↓reduceIte]
          obtain ⟨r, cells1, wf1, hr⟩ := copy_total cells rf wf regs step.arg
          simp only [hr, bind_tc_ok, uncurry]
          cases r with
          | Err e => exact ⟨_, _, _, _, _, _, rfl⟩
          | Ok u =>
            obtain ⟨r1, rf1, hr1⟩ := fwd_total rf regs step.arg
            simp only [hr1, bind_tc_ok, uncurry]; exact ⟨_, _, _, _, _, _, rfl⟩
        · simp only [h4, ↓reduceIte]
          by_cases h5 : step.tag = bit_machine.STEP_BACK
          · simp only [h5, ↓reduceIte]
            obtain ⟨r, rf1, hr⟩ := back_total rf regs step.arg
            simp only [hr, bind_tc_ok]; exact ⟨_, _, _, _, _, _, rfl⟩
          · simp only [h5, ↓reduceIte]; exact ⟨_, _, _, _, _, _, rfl⟩

private theorem exec_into_loop_total
    (tys : Slice types.TyEntry) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (witness_bits word_bits cells : Slice Std.U8)
    (rf wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep)
    (regs : bit_machine.Regs) (remaining : Std.U32) :
    ∃ cells' rf' wf' cs' regs' res,
      bit_machine.exec_into_loop tys ty_len nodes roots node_len witness_bits word_bits
          cells rf wf cs regs remaining =
        ok (cells', rf', wf', cs', regs', res) := by
  have hspec : bit_machine.exec_into_loop tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs regs remaining ⦃ fun _ => True ⦄ := by
    unfold bit_machine.exec_into_loop
    apply loop.spec_decr_nat
      (measure := fun (_, _, _, _, _, rem) => rem.val)
      (inv := fun _ => True)
    · rintro ⟨c, rfr, wfr, cst, rg, rem⟩ _
      apply WP.exists_imp_spec
      unfold bit_machine.exec_into_loop.body
      by_cases hgt : rg.stack_len > 0#u32
      · simp only [hgt, ↓reduceIte]
        by_cases hrem : rem = 0#u32
        · simp only [hrem, ↓reduceIte]
          exact ⟨.done (c, rfr, wfr, cst, rg, core.result.Result.Err bit_machine.ExecError.StepLimitExceeded),
            rfl, trivial⟩
        · simp only [hrem, ↓reduceIte]
          have hrem_pos : 1 ≤ rem.val := by
            have hne : rem.val ≠ 0 := fun h0 => hrem (by rw [u32_eq_iff]; exact h0)
            omega
          have hst_pos : 1 ≤ rg.stack_len.val := by
            have : (0#u32).val < rg.stack_len.val := hgt
            change 0 < rg.stack_len.val at this; omega
          obtain ⟨rem1, hrem1, hrem1_val⟩ := u32_sub_ok (x := rem) (y := 1#u32) (by change 1 ≤ rem.val; omega)
          change rem1.val = rem.val - 1 at hrem1_val
          obtain ⟨i, hi, _⟩ := u32_sub_ok (x := rg.stack_len) (y := 1#u32) (by change 1 ≤ rg.stack_len.val; omega)
          rw [hrem1, bind_tc_ok, hi, bind_tc_ok]
          rw [show lift (UScalar.cast .Usize i) = ok (UScalar.cast .Usize i) from rfl, bind_tc_ok,
            slice_len_ok, bind_tc_ok]
          set i1 := UScalar.cast .Usize i
          by_cases hge : i1 ≥ Slice.len cst
          · simp only [hge, ↓reduceIte]
            exact ⟨.done (c, rfr, wfr, cst, { rg with stack_len := i },
              core.result.Result.Err bit_machine.ExecError.OutOfBounds), rfl, trivial⟩
          · simp only [hge, ↓reduceIte]
            have hi1_lt : i1.val < cst.length := by
              have : ¬ ((Slice.len cst).val ≤ i1.val) := hge
              rw [Slice.len_val] at this; omega
            rw [slice_index_usize_ok cst i1 hi1_lt, bind_tc_ok]
            obtain ⟨r, c1, rf1, wf1, cs1, rg1, hstep⟩ :=
              exec_step_total tys ty_len nodes roots node_len witness_bits word_bits
                c rfr wfr cst { rg with stack_len := i } (cst.val[i1.val]'hi1_lt)
            simp only [hstep, bind_tc_ok, uncurry]
            cases r with
            | Ok u =>
              refine ⟨.cont (c1, rf1, wf1, cs1, rg1, rem1), rfl, trivial, ?_⟩
              dsimp only; omega
            | Err e =>
              exact ⟨.done (c1, rf1, wf1, cs1, rg1, core.result.Result.Err e), rfl, trivial⟩
      · simp only [hgt, ↓reduceIte]
        exact ⟨.done (c, rfr, wfr, cst, rg, core.result.Result.Ok ()), rfl, trivial⟩
    · trivial
  obtain ⟨⟨c', rf', wf', cs', rg', res⟩, heq, _⟩ := WP.spec_imp_exists hspec
  exact ⟨c', rf', wf', cs', rg', res, heq⟩

/-- Unconditional panic-freedom of `bit_machine.exec_into`: for ALL inputs
(including arbitrary, malformed, or cyclic node arenas), `exec_into` terminates
without panicking. -/
theorem exec_into_total
    (tys : Slice types.TyEntry) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (root_idx : Std.U32)
    (witness_bits word_bits cells : Slice Std.U8)
    (rf wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep)
    (max_steps : Std.U32) :
    ∃ res cells' rf' wf' cs',
      bit_machine.exec_into tys ty_len nodes roots node_len root_idx witness_bits word_bits
          cells rf wf cs max_steps =
        ok (res, cells', rf', wf', cs') := by
  unfold bit_machine.exec_into
  rw [slice_len_ok, bind_tc_ok]
  by_cases hty : ty_len > Slice.len tys
  · simp only [hty, ↓reduceIte]; exact ⟨_, _, _, _, _, rfl⟩
  · simp only [hty, ↓reduceIte]
    rw [slice_len_ok, bind_tc_ok]
    by_cases hnd : node_len > Slice.len nodes
    · simp only [hnd, ↓reduceIte]; exact ⟨_, _, _, _, _, rfl⟩
    · simp only [hnd, ↓reduceIte]
      rw [slice_len_ok, bind_tc_ok]
      by_cases hrt : node_len > Slice.len roots
      · simp only [hrt, ↓reduceIte]; exact ⟨_, _, _, _, _, rfl⟩
      · simp only [hrt, ↓reduceIte]
        rw [show lift (UScalar.cast .Usize root_idx) = ok (UScalar.cast .Usize root_idx) from rfl, bind_tc_ok]
        by_cases hroot : UScalar.cast .Usize root_idx ≥ node_len
        · simp only [hroot, ↓reduceIte]; exact ⟨_, _, _, _, _, rfl⟩
        · simp only [hroot, ↓reduceIte]
          obtain ⟨r, hr⟩ := node_at_total nodes node_len root_idx
          simp only [hr, bind_tc_ok]
          cases r with
          | Err e => exact ⟨_, _, _, _, _, rfl⟩
          | Ok n =>
            obtain ⟨r1, hr1⟩ := ty_width_total tys ty_len n.src_ty
            simp only [hr1, bind_tc_ok]
            cases r1 with
            | Err e => exact ⟨_, _, _, _, _, rfl⟩
            | Ok w =>
              obtain ⟨r2, hr2⟩ := ty_width_total tys ty_len n.tgt_ty
              simp only [hr2, bind_tc_ok]
              cases r2 with
              | Err e => exact ⟨_, _, _, _, _, rfl⟩
              | Ok w1 =>
                obtain ⟨o, ho, _⟩ := u32_checked_add_spec w w1
                simp only [ho, bind_tc_ok]
                cases o with
                | none => exact ⟨_, _, _, _, _, rfl⟩
                | some w2 =>
                  dsimp only
                  rw [slice_len_ok, bind_tc_ok, bits_fit_spec, bind_tc_ok]
                  by_cases hfit : decide (w2.val ≤ 8 * (Slice.len cells).val) = true
                  · simp only [hfit, ↓reduceIte]
                    rw [slice_len_ok, bind_tc_ok]
                    by_cases hrf_lt : Slice.len rf < 2#usize
                    · simp only [hrf_lt, ↓reduceIte]; exact ⟨_, _, _, _, _, rfl⟩
                    · simp only [hrf_lt, ↓reduceIte]
                      rw [slice_len_ok, bind_tc_ok]
                      by_cases hwf_lt : Slice.len wf < 2#usize
                      · simp only [hwf_lt, ↓reduceIte]; exact ⟨_, _, _, _, _, rfl⟩
                      · simp only [hwf_lt, ↓reduceIte]
                        rw [show core.slice.Slice.is_empty cs = ok (decide (Slice.len cs = 0#usize)) by
                          simp only [core.slice.Slice.is_empty, slice_len_ok, bind_tc_ok], bind_tc_ok]
                        by_cases hcs_emp : decide (Slice.len cs = 0#usize) = true
                        · simp only [hcs_emp]; exact ⟨_, _, _, _, _, rfl⟩
                        · simp only [hcs_emp]
                          have hrf0 : (0#usize).val < rf.length := by
                            have : ¬ ((Slice.len rf).val < (2#usize).val) := hrf_lt
                            rw [Slice.len_val] at this; change ¬ (rf.length < 2) at this
                            change 0 < rf.length; omega
                          have hwf0 : (0#usize).val < wf.length := by
                            have : ¬ ((Slice.len wf).val < (2#usize).val) := hwf_lt
                            rw [Slice.len_val] at this; change ¬ (wf.length < 2) at this
                            change 0 < wf.length; omega
                          have hcs0 : (0#usize).val < cs.length := by
                            have hne : Slice.len cs ≠ 0#usize := by
                              intro h0; exact hcs_emp (by simp [h0])
                            have hne_val : (Slice.len cs).val ≠ 0 := by
                              intro h0; exact hne (by apply UScalar.eq_of_val_eq; simpa using h0)
                            rw [Slice.len_val] at hne_val; change 0 < cs.length; omega
                          rw [slice_update_ok rf 0#usize _ hrf0, bind_tc_ok,
                              slice_update_ok wf 0#usize _ hwf0, bind_tc_ok,
                              slice_update_ok cs 0#usize _ hcs0, bind_tc_ok]
                          obtain ⟨c1, rf1, wf1, cs1, rg1, res, hloop⟩ :=
                            exec_into_loop_total tys ty_len nodes roots node_len witness_bits word_bits
                              cells _ _ _
                              { cell_top := w2, read_len := 1#u32, write_len := 1#u32, stack_len := 1#u32 }
                              max_steps
                          rw [hloop, bind_tc_ok]; dsimp only [uncurry]
                          cases res with
                          | Err e => exact ⟨_, _, _, _, _, rfl⟩
                          | Ok u =>
                            by_cases hrl : rg1.read_len != 1#u32
                            · simp only [hrl]; exact ⟨_, _, _, _, _, rfl⟩
                            · simp only [hrl]
                              by_cases hwl : rg1.write_len != 1#u32
                              · simp only [hwl]; exact ⟨_, _, _, _, _, rfl⟩
                              · simp only [hwl]
                                obtain ⟨r3, hr3⟩ := top_total wf1 rg1.write_len
                                simp only [hr3, bind_tc_ok]
                                cases r3 with
                                | Err e => exact ⟨_, _, _, _, _, rfl⟩
                                | Ok out =>
                                  by_cases hcur : out.cursor != out.«end»
                                  · simp only [hcur]; exact ⟨_, _, _, _, _, rfl⟩
                                  · simp only [hcur]; exact ⟨_, _, _, _, _, rfl⟩
                  · simp only [hfit]; exact ⟨_, _, _, _, _, rfl⟩

/-! ## Section 7: Compositional Loop Refinement (`exec_into_loop` vs `Spec/Translate.lean`) -/

private theorem u32_ne_of_val_ne {a b : Std.U32} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg UScalar.val heq)

private theorem frame_with_cursor_self (f : bit_machine.Frame) (h : f._pad = 0#u32) :
    ({ f with cursor := f.cursor, _pad := 0#u32 } : bit_machine.Frame) = f := by
  cases f; simp only at h; subst h; rfl

private theorem frame_with_cursor_comp (f : bit_machine.Frame) (c₁ c₂ : Std.U32) :
    ({ ({ f with cursor := c₁, _pad := 0#u32 } : bit_machine.Frame) with cursor := c₂, _pad := 0#u32 } : bit_machine.Frame) =
      { f with cursor := c₂, _pad := 0#u32 } := rfl

private theorem exec_seq_assoc (p q r : Simplicity.BitMachine.Program)
    (s : Simplicity.BitMachine.RunState) :
    Simplicity.BitMachine.exec (.seq (.seq p q) r) s =
      Simplicity.BitMachine.exec (.seq p (.seq q r)) s := by
  simp only [Simplicity.BitMachine.exec]
  cases Simplicity.BitMachine.exec p s <;> rfl

private theorem exec_seq_running_eq {p q : Simplicity.BitMachine.Program}
    {s s₁ : Simplicity.BitMachine.RunState}
    (hp : Simplicity.BitMachine.exec p s = .running s₁) :
    Simplicity.BitMachine.exec (.seq p q) s = Simplicity.BitMachine.exec q s₁ := by
  simp only [Simplicity.BitMachine.exec, hp]

private theorem exec_seq_aborted_eq {p q : Simplicity.BitMachine.Program}
    {s : Simplicity.BitMachine.RunState}
    (hp : Simplicity.BitMachine.exec p s = .aborted) :
    Simplicity.BitMachine.exec (.seq p q) s = .aborted := by
  simp only [Simplicity.BitMachine.exec, hp]

private theorem exec_seq_crashed_eq {p q : Simplicity.BitMachine.Program}
    {s : Simplicity.BitMachine.RunState}
    (hp : Simplicity.BitMachine.exec p s = .crashed) :
    Simplicity.BitMachine.exec (.seq p q) s = .crashed := by
  simp only [Simplicity.BitMachine.exec, hp]

private theorem exec_writeCells_ne_aborted (cs : List Simplicity.BitMachine.Cell)
    (s : Simplicity.BitMachine.RunState) :
    Simplicity.BitMachine.exec (.writeCells cs) s ≠ .aborted := by
  simp only [Simplicity.BitMachine.exec]; split <;> intro h <;> cases h

private theorem exec_copy_ne_aborted (n : Nat) (s : Simplicity.BitMachine.RunState) :
    Simplicity.BitMachine.exec (.copy n) s ≠ .aborted := by
  simp only [Simplicity.BitMachine.exec]; split <;> intro h <;> cases h

private theorem exec_fwd_ne_aborted (n : Nat) (s : Simplicity.BitMachine.RunState) :
    Simplicity.BitMachine.exec (.fwd n) s ≠ .aborted := by
  simp only [Simplicity.BitMachine.exec]; split <;> intro h <;> cases h

private theorem exec_moveFrame_ne_aborted (s : Simplicity.BitMachine.RunState) :
    Simplicity.BitMachine.exec .moveFrame s ≠ .aborted := by
  rcases s with ⟨_, _, ⟨_, we⟩, iwf⟩
  cases we <;> [cases iwf <;> (intro h; cases h); (intro h; cases h)]

private theorem exec_dropFrame_ne_aborted (s : Simplicity.BitMachine.RunState) :
    Simplicity.BitMachine.exec .dropFrame s ≠ .aborted := by
  rcases s with ⟨irf, _, _, _⟩; cases irf <;> (intro h; cases h)

private theorem exec_disconnect_peel (a b c : Nat) (cmr : List Simplicity.BitMachine.Cell)
    (p1 p2 : Simplicity.BitMachine.Program) (s : Simplicity.BitMachine.RunState) :
    Simplicity.BitMachine.exec
      (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq
        (.newFrame (256 + a)) (.writeCells cmr)) (.copy a)) .moveFrame)
        (.newFrame (b + c))) p1) .moveFrame) (.copy b)) (.fwd b)) p2) .dropFrame) .dropFrame) s =
    Simplicity.BitMachine.exec
      (.seq (.newFrame (256 + a))
        (.seq (.writeCells cmr)
          (.seq (.copy a)
            (.seq .moveFrame
              (.seq (.newFrame (b + c))
                (.seq p1
                  (.seq .moveFrame
                    (.seq (.copy b)
                      (.seq (.fwd b)
                        (.seq p2 (.seq .dropFrame .dropFrame))))))))))) s := by
  repeat rw [exec_seq_assoc]

private theorem slice_set_at_eq {α : Type} (s : Slice α) (idx : Std.Usize) (v : α)
    (k : Nat) (hk : k < (s.set idx v).length) (heq : idx.val = k) :
    (s.set idx v).val[k]'hk = v := by
  simp [Slice.set_val_eq, heq]

private theorem slice_set_at_ne {α : Type} (s : Slice α) (idx : Std.Usize) (v : α)
    (k : Nat) (hk : k < (s.set idx v).length) (hne : idx.val ≠ k) :
    (s.set idx v).val[k]'hk = s.val[k]'(by rw [Slice.set_length] at hk; exact hk) := by
  simp [Slice.set_val_eq, hne]

private theorem push_ok_at {cs : Slice bit_machine.CallStep} {regs : bit_machine.Regs}
    (tag arg : Std.U32) {P : Nat}
    (hP : regs.stack_len.val = P) (hlen : P < cs.length) (hu32 : P + 1 ≤ U32.max) :
    ∃ (cs1 : Slice bit_machine.CallStep) (regs1 : bit_machine.Regs),
      bit_machine.push cs regs tag arg = ok (core.result.Result.Ok (), cs1, regs1) ∧
      ∃ (hcs1_len : cs1.length = cs.length),
      regs1.cell_top = regs.cell_top ∧
      regs1.read_len = regs.read_len ∧
      regs1.write_len = regs.write_len ∧
      regs1.stack_len.val = P + 1 ∧
      cs1.val[P]'(show P < cs1.length by omega) = { tag, arg } ∧
      (∀ k (hk : k < P),
        cs1.val[k]'(show k < cs1.length by omega) = cs.val[k]'(show k < cs.length by omega)) := by
  obtain ⟨l, idx, hl, hidx, hpush⟩ :=
    push_ok (call_stack := cs) (regs := regs) tag arg (by omega) (by omega)
  refine ⟨cs.set idx { tag, arg }, { regs with stack_len := l }, hpush, Slice.set_length _ _ _,
    rfl, rfl, rfl, by dsimp only; omega, ?_, ?_⟩
  · exact slice_set_at_eq cs idx { tag, arg } P _ (by omega)
  · intro k hk
    exact slice_set_at_ne cs idx { tag, arg } k _ (by omega)

private theorem exec_into_loop_done_empty
    (tys : Slice types.TyEntry) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (witness_bits word_bits cells : Slice Std.U8)
    (rf wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep)
    (regs : bit_machine.Regs) (rem : Std.U32)
    (hzero : regs.stack_len.val = 0) :
    bit_machine.exec_into_loop tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs regs rem =
      ok (cells, rf, wf, cs, regs, core.result.Result.Ok ()) := by
  unfold bit_machine.exec_into_loop
  apply loop_done
  unfold bit_machine.exec_into_loop.body
  have hnotgt : ¬ (regs.stack_len > 0#u32) := by
    show ¬ ((0#u32).val < regs.stack_len.val); change ¬ (0 < regs.stack_len.val); omega
  simp only [hnotgt, ↓reduceIte]

private theorem exec_into_loop_step_ok
    {tys : Slice types.TyEntry} {ty_len : Std.Usize}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {witness_bits word_bits cells cells1 : Slice Std.U8}
    {rf rf1 wf wf1 : Slice bit_machine.Frame}
    {cs cs1 : Slice bit_machine.CallStep}
    {regs regs1 : bit_machine.Regs} (rem : Std.U32)
    {P : Nat} (hst_len : regs.stack_len.val = P + 1)
    (hP_lt : P < cs.length) (hrem_pos : 1 ≤ rem.val)
    (iP : Std.U32) (hiP : iP.val = P)
    (hstep : bit_machine.exec_step tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hP_lt) =
      ok (core.result.Result.Ok (), cells1, rf1, wf1, cs1, regs1)) :
    ∃ rem1, rem1.val = rem.val - 1 ∧
      bit_machine.exec_into_loop tys ty_len nodes roots node_len witness_bits word_bits
          cells rf wf cs regs rem =
        bit_machine.exec_into_loop tys ty_len nodes roots node_len witness_bits word_bits
          cells1 rf1 wf1 cs1 regs1 rem1 := by
  obtain ⟨rem1, hrem1, hrem1_val⟩ := u32_sub_ok (x := rem) (y := 1#u32) (by change 1 ≤ rem.val; omega)
  change rem1.val = rem.val - 1 at hrem1_val
  refine ⟨rem1, hrem1_val, ?_⟩
  unfold bit_machine.exec_into_loop
  apply loop_cont
  unfold bit_machine.exec_into_loop.body
  have hgt : regs.stack_len > 0#u32 := by
    show (0#u32).val < regs.stack_len.val; change 0 < regs.stack_len.val; omega
  have hrem_ne : rem ≠ 0#u32 := u32_ne_of_val_ne (by change rem.val ≠ 0; omega)
  obtain ⟨i, hi, hi_val⟩ := u32_sub_ok (x := regs.stack_len) (y := 1#u32) (by change 1 ≤ regs.stack_len.val; omega)
  change i.val = regs.stack_len.val - 1 at hi_val
  have hi_eq : i = iP := by rw [u32_eq_iff]; omega
  subst hi_eq
  have hcast : (UScalar.cast .Usize i).val = P := by rw [U32.cast_Usize_val_eq]; exact hiP
  have hnotge : ¬ (UScalar.cast .Usize i ≥ Slice.len cs) := by
    show ¬ ((Slice.len cs).val ≤ (UScalar.cast .Usize i).val)
    rw [Slice.len_val, hcast]; omega
  have hidx_ok : Slice.index_usize cs (UScalar.cast .Usize i) = ok (cs.val[P]'hP_lt) := by
    have hlt : (UScalar.cast .Usize i).val < cs.length := by omega
    rw [slice_index_usize_ok cs _ hlt]
    congr 1; simp only [hcast]
  simp only [hgt, hrem_ne, ↓reduceIte, hrem1, hi, lift, slice_len_ok, hnotge, hidx_ok,
    hstep, bind_tc_ok, uncurry]

private theorem exec_into_loop_step_err
    {tys : Slice types.TyEntry} {ty_len : Std.Usize}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {witness_bits word_bits cells cells1 : Slice Std.U8}
    {rf rf1 wf wf1 : Slice bit_machine.Frame}
    {cs cs1 : Slice bit_machine.CallStep}
    {regs regs1 : bit_machine.Regs} (rem : Std.U32)
    {e : bit_machine.ExecError}
    {P : Nat} (hst_len : regs.stack_len.val = P + 1)
    (hP_lt : P < cs.length) (hrem_pos : 1 ≤ rem.val)
    (iP : Std.U32) (hiP : iP.val = P)
    (hstep : bit_machine.exec_step tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hP_lt) =
      ok (core.result.Result.Err e, cells1, rf1, wf1, cs1, regs1)) :
    bit_machine.exec_into_loop tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs regs rem =
      ok (cells1, rf1, wf1, cs1, regs1, core.result.Result.Err e) := by
  obtain ⟨rem1, hrem1, _⟩ := u32_sub_ok (x := rem) (y := 1#u32) (by change 1 ≤ rem.val; omega)
  unfold bit_machine.exec_into_loop
  apply loop_done
  unfold bit_machine.exec_into_loop.body
  have hgt : regs.stack_len > 0#u32 := by
    show (0#u32).val < regs.stack_len.val; change 0 < regs.stack_len.val; omega
  have hrem_ne : rem ≠ 0#u32 := u32_ne_of_val_ne (by change rem.val ≠ 0; omega)
  obtain ⟨i, hi, hi_val⟩ := u32_sub_ok (x := regs.stack_len) (y := 1#u32) (by change 1 ≤ regs.stack_len.val; omega)
  change i.val = regs.stack_len.val - 1 at hi_val
  have hi_eq : i = iP := by rw [u32_eq_iff]; omega
  subst hi_eq
  have hcast : (UScalar.cast .Usize i).val = P := by rw [U32.cast_Usize_val_eq]; exact hiP
  have hnotge : ¬ (UScalar.cast .Usize i ≥ Slice.len cs) := by
    show ¬ ((Slice.len cs).val ≤ (UScalar.cast .Usize i).val)
    rw [Slice.len_val, hcast]; omega
  have hidx_ok : Slice.index_usize cs (UScalar.cast .Usize i) = ok (cs.val[P]'hP_lt) := by
    have hlt : (UScalar.cast .Usize i).val < cs.length := by omega
    rw [slice_index_usize_ok cs _ hlt]
    congr 1; simp only [hcast]
  simp only [hgt, hrem_ne, ↓reduceIte, hrem1, hi, lift, slice_len_ok, hnotge, hidx_ok,
    hstep, bind_tc_ok, uncurry]

/-! #### Single-step refinement lemmas for non-`Goto` `CallStep` tags -/

private theorem exec_into_loop_step_back
    (tys : Slice types.TyEntry) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (witness_bits word_bits : Slice Std.U8)
    {cells : Slice Std.U8} {rf wf : Slice bit_machine.Frame} {cs : Slice bit_machine.CallStep}
    {regs : bit_machine.Regs} (rem : Std.U32) {n : Std.U32}
    {s s' : Simplicity.BitMachine.RunState}
    (hst : RefinesState cells rf wf regs s)
    {P : Nat} (hst_len : regs.stack_len.val = P + 1)
    (hP_lt : P < cs.length) (hrem_pos : 1 ≤ rem.val)
    (htop : cs.val[P]'hP_lt = { tag := bit_machine.STEP_BACK, arg := n })
    (hexec : Simplicity.BitMachine.exec (.bwd n.val) s = .running s') :
    let r := rf.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf.length by have := hst.read_len_eq; have := hst.read_len_le; omega)
    ∃ rf' regs' rem' c,
      bit_machine.exec_into_loop tys ty_len nodes roots node_len witness_bits word_bits
          cells rf wf cs regs rem =
        bit_machine.exec_into_loop tys ty_len nodes roots node_len witness_bits word_bits
          cells rf' wf cs regs' rem' ∧
      RefinesState cells rf' wf regs' s' ∧
      ∃ (hrf'_len : rf'.length = rf.length),
      regs'.cell_top = regs.cell_top ∧
      regs'.read_len = regs.read_len ∧
      regs'.write_len = regs.write_len ∧
      regs'.stack_len.val = P ∧
      rem'.val = rem.val - 1 ∧
      c.val = r.cursor.val - n.val ∧
      (∀ k (hk : k < regs.read_len.val - 1),
        rf'.val[k]'(show k < rf'.length by have := hst.read_len_le; omega) =
          rf.val[k]'(show k < rf.length by have := hst.read_len_le; omega)) ∧
      rf'.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf'.length by have := hst.read_len_eq; have := hst.read_len_le; omega) =
        { r with cursor := c, _pad := 0#u32 } := by
  intro r
  obtain ⟨iP, _, hiP_val⟩ := u32_sub_ok (x := regs.stack_len) (y := 1#u32) (by change 1 ≤ regs.stack_len.val; omega)
  change iP.val = regs.stack_len.val - 1 at hiP_val
  have hiP : iP.val = P := by omega
  have hstP : RefinesState cells rf wf { regs with stack_len := iP } s := hst.with_stack_len iP
  obtain ⟨rf', c, hback, hst', hrf'_len, hc_val, hrf_old, hrf_top⟩ := back_refines_exec hstP n hexec
  have hstep : bit_machine.exec_step tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hP_lt) =
      ok (core.result.Result.Ok (), cells, rf', wf, cs, { regs with stack_len := iP }) := by
    rw [htop]
    unfold bit_machine.exec_step
    have h1 : bit_machine.STEP_BACK ≠ bit_machine.STEP_GOTO := u32_ne_of_val_ne (by rw [step_back_val, step_goto_val]; omega)
    have h2 : bit_machine.STEP_BACK ≠ bit_machine.STEP_MOVE_FRAME := u32_ne_of_val_ne (by rw [step_back_val, step_move_frame_val]; omega)
    have h3 : bit_machine.STEP_BACK ≠ bit_machine.STEP_DROP_FRAME := u32_ne_of_val_ne (by rw [step_back_val, step_drop_frame_val]; omega)
    have h4 : bit_machine.STEP_BACK ≠ bit_machine.STEP_COPY_FWD := u32_ne_of_val_ne (by rw [step_back_val, step_copy_fwd_val]; omega)
    simp only [h1, h2, h3, h4, ↓reduceIte, hback, bind_tc_ok, uncurry]
  obtain ⟨rem1, hrem1_val, hloop⟩ := exec_into_loop_step_ok rem hst_len hP_lt hrem_pos iP hiP hstep
  exact ⟨rf', { regs with stack_len := iP }, rem1, c, hloop, hst', hrf'_len,
    rfl, rfl, rfl, hiP, hrem1_val, hc_val, hrf_old, hrf_top⟩

private theorem exec_into_loop_step_move_frame
    (tys : Slice types.TyEntry) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (witness_bits word_bits : Slice Std.U8)
    {cells : Slice Std.U8} {rf wf : Slice bit_machine.Frame} {cs : Slice bit_machine.CallStep}
    {regs : bit_machine.Regs} (rem : Std.U32) {arg : Std.U32}
    {s s' : Simplicity.BitMachine.RunState}
    (hst : RefinesState cells rf wf regs s)
    (hrf_cap : regs.read_len.val < rf.length)
    (hr_u32 : regs.read_len.val + 1 ≤ U32.max)
    {P : Nat} (hst_len : regs.stack_len.val = P + 1)
    (hP_lt : P < cs.length) (hrem_pos : 1 ≤ rem.val)
    (htop : cs.val[P]'hP_lt = { tag := bit_machine.STEP_MOVE_FRAME, arg := arg })
    (hexec : Simplicity.BitMachine.exec .moveFrame s = .running s') :
    let w := wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by have := hst.write_len_eq; have := hst.write_len_le; omega)
    ∃ rf' regs' rem',
      bit_machine.exec_into_loop tys ty_len nodes roots node_len witness_bits word_bits
          cells rf wf cs regs rem =
        bit_machine.exec_into_loop tys ty_len nodes roots node_len witness_bits word_bits
          cells rf' wf cs regs' rem' ∧
      RefinesState cells rf' wf regs' s' ∧
      ∃ (hrf'_len : rf'.length = rf.length),
      regs'.cell_top = regs.cell_top ∧
      regs'.read_len.val = regs.read_len.val + 1 ∧
      regs'.write_len.val = regs.write_len.val - 1 ∧
      regs'.stack_len.val = P ∧
      rem'.val = rem.val - 1 ∧
      (∀ k (hk : k < regs.read_len.val),
        rf'.val[k]'(show k < rf'.length by omega) =
          rf.val[k]'(show k < rf.length by have := hst.read_len_le; omega)) ∧
      rf'.val[regs.read_len.val]'(show regs.read_len.val < rf'.length by omega) =
        { w with cursor := w.start, _pad := 0#u32 } := by
  intro w
  obtain ⟨iP, _, hiP_val⟩ := u32_sub_ok (x := regs.stack_len) (y := 1#u32) (by change 1 ≤ regs.stack_len.val; omega)
  change iP.val = regs.stack_len.val - 1 at hiP_val
  have hiP : iP.val = P := by omega
  have hstP : RefinesState cells rf wf { regs with stack_len := iP } s := hst.with_stack_len iP
  obtain ⟨rf', regs1, hmv, hst', hrf'_len, hct, hrl, hwl, hsl, hrf_old, hrf_new⟩ :=
    move_frame_refines_exec hstP hrf_cap hr_u32 hexec
  have hstep : bit_machine.exec_step tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hP_lt) =
      ok (core.result.Result.Ok (), cells, rf', wf, cs, regs1) := by
    rw [htop]
    unfold bit_machine.exec_step
    have h1 : bit_machine.STEP_MOVE_FRAME ≠ bit_machine.STEP_GOTO :=
      u32_ne_of_val_ne (by rw [step_move_frame_val, step_goto_val]; omega)
    simp only [h1, ↓reduceIte, hmv, bind_tc_ok, uncurry]
  obtain ⟨rem1, hrem1_val, hloop⟩ := exec_into_loop_step_ok rem hst_len hP_lt hrem_pos iP hiP hstep
  exact ⟨rf', regs1, rem1, hloop, hst', hrf'_len, hct, hrl, hwl, by rw [hsl]; exact hiP,
    hrem1_val, hrf_old, hrf_new⟩

private theorem exec_into_loop_step_drop_frame
    (tys : Slice types.TyEntry) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (witness_bits word_bits : Slice Std.U8)
    {cells : Slice Std.U8} {rf wf : Slice bit_machine.Frame} {cs : Slice bit_machine.CallStep}
    {regs : bit_machine.Regs} (rem : Std.U32) {arg : Std.U32}
    {s s' : Simplicity.BitMachine.RunState}
    (hst : RefinesState cells rf wf regs s)
    {P : Nat} (hst_len : regs.stack_len.val = P + 1)
    (hP_lt : P < cs.length) (hrem_pos : 1 ≤ rem.val)
    (htop : cs.val[P]'hP_lt = { tag := bit_machine.STEP_DROP_FRAME, arg := arg })
    (hexec : Simplicity.BitMachine.exec .dropFrame s = .running s')
    (hr_end :
      (rf.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf.length by have := hst.read_len_eq; have := hst.read_len_le; omega)).«end» =
        regs.cell_top)
    (hrem_r : ∀ (j : Nat) (hj : j < regs.read_len.val - 1),
      (rf.val[j]'(show j < rf.length by have := hst.read_len_le; omega)).«end».val ≤
        (rf.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf.length by have := hst.read_len_eq; have := hst.read_len_le; omega)).start.val)
    (hrem_w : ∀ (j : Nat) (hj : j < regs.write_len.val),
      (wf.val[j]'(show j < wf.length by have := hst.write_len_le; omega)).«end».val ≤
        (rf.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf.length by have := hst.read_len_eq; have := hst.read_len_le; omega)).start.val) :
    let r := rf.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf.length by have := hst.read_len_eq; have := hst.read_len_le; omega)
    ∃ regs' rem',
      bit_machine.exec_into_loop tys ty_len nodes roots node_len witness_bits word_bits
          cells rf wf cs regs rem =
        bit_machine.exec_into_loop tys ty_len nodes roots node_len witness_bits word_bits
          cells rf wf cs regs' rem' ∧
      RefinesState cells rf wf regs' s' ∧
      regs'.cell_top = r.start ∧
      regs'.read_len.val = regs.read_len.val - 1 ∧
      regs'.write_len = regs.write_len ∧
      regs'.stack_len.val = P ∧
      rem'.val = rem.val - 1 := by
  intro r
  obtain ⟨iP, _, hiP_val⟩ := u32_sub_ok (x := regs.stack_len) (y := 1#u32) (by change 1 ≤ regs.stack_len.val; omega)
  change iP.val = regs.stack_len.val - 1 at hiP_val
  have hiP : iP.val = P := by omega
  have hstP : RefinesState cells rf wf { regs with stack_len := iP } s := hst.with_stack_len iP
  obtain ⟨regs1, hdrop, hst', hct, hrl, hwl, hsl⟩ :=
    drop_frame_refines_exec hstP hexec hr_end hrem_r hrem_w
  have hstep : bit_machine.exec_step tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hP_lt) =
      ok (core.result.Result.Ok (), cells, rf, wf, cs, regs1) := by
    rw [htop]
    unfold bit_machine.exec_step
    have h1 : bit_machine.STEP_DROP_FRAME ≠ bit_machine.STEP_GOTO :=
      u32_ne_of_val_ne (by rw [step_drop_frame_val, step_goto_val]; omega)
    have h2 : bit_machine.STEP_DROP_FRAME ≠ bit_machine.STEP_MOVE_FRAME :=
      u32_ne_of_val_ne (by rw [step_drop_frame_val, step_move_frame_val]; omega)
    simp only [h1, h2, ↓reduceIte, hdrop, bind_tc_ok, uncurry]
  obtain ⟨rem1, hrem1_val, hloop⟩ := exec_into_loop_step_ok rem hst_len hP_lt hrem_pos iP hiP hstep
  exact ⟨regs1, rem1, hloop, hst', hct, hrl, hwl, by rw [hsl]; exact hiP, hrem1_val⟩

private theorem exec_into_loop_step_copy_fwd
    (tys : Slice types.TyEntry) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (witness_bits word_bits : Slice Std.U8)
    {cells : Slice Std.U8} {rf wf : Slice bit_machine.Frame} {cs : Slice bit_machine.CallStep}
    {regs : bit_machine.Regs} (rem : Std.U32) {n : Std.U32}
    {s s₁ s₂ : Simplicity.BitMachine.RunState}
    (hst : RefinesState cells rf wf regs s)
    {P : Nat} (hst_len : regs.stack_len.val = P + 1)
    (hP_lt : P < cs.length) (hrem_pos : 1 ≤ rem.val)
    (htop : cs.val[P]'hP_lt = { tag := bit_machine.STEP_COPY_FWD, arg := n })
    (hexec1 : Simplicity.BitMachine.exec (.copy n.val) s = .running s₁)
    (hexec2 : Simplicity.BitMachine.exec (.fwd n.val) s₁ = .running s₂) :
    let r := rf.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf.length by have := hst.read_len_eq; have := hst.read_len_le; omega)
    let w := wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by have := hst.write_len_eq; have := hst.write_len_le; omega)
    ∃ cells' rf' wf' regs' rem' cr cw,
      bit_machine.exec_into_loop tys ty_len nodes roots node_len witness_bits word_bits
          cells rf wf cs regs rem =
        bit_machine.exec_into_loop tys ty_len nodes roots node_len witness_bits word_bits
          cells' rf' wf' cs regs' rem' ∧
      RefinesState cells' rf' wf' regs' s₂ ∧
      cells'.length = cells.length ∧
      ∃ (hrf'_len : rf'.length = rf.length) (hwf'_len : wf'.length = wf.length),
      regs'.cell_top = regs.cell_top ∧
      regs'.read_len = regs.read_len ∧
      regs'.write_len = regs.write_len ∧
      regs'.stack_len.val = P ∧
      rem'.val = rem.val - 1 ∧
      cr.val = r.cursor.val + n.val ∧
      cw.val = w.cursor.val + n.val ∧
      (∀ k (hk : k < regs.read_len.val - 1),
        rf'.val[k]'(show k < rf'.length by have := hst.read_len_le; omega) =
          rf.val[k]'(show k < rf.length by have := hst.read_len_le; omega)) ∧
      rf'.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf'.length by have := hst.read_len_eq; have := hst.read_len_le; omega) =
        { r with cursor := cr, _pad := 0#u32 } ∧
      (∀ k (hk : k < regs.write_len.val - 1),
        wf'.val[k]'(show k < wf'.length by have := hst.write_len_le; omega) =
          wf.val[k]'(show k < wf.length by have := hst.write_len_le; omega)) ∧
      wf'.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf'.length by have := hst.write_len_eq; have := hst.write_len_le; omega) =
        { w with cursor := cw, _pad := 0#u32 } ∧
      (∀ q, ¬ (w.cursor.val ≤ q ∧ q < w.cursor.val + n.val) → bitAt cells' q = bitAt cells q) := by
  intro r w
  obtain ⟨iP, _, hiP_val⟩ := u32_sub_ok (x := regs.stack_len) (y := 1#u32) (by change 1 ≤ regs.stack_len.val; omega)
  change iP.val = regs.stack_len.val - 1 at hiP_val
  have hiP : iP.val = P := by omega
  have hstP : RefinesState cells rf wf { regs with stack_len := iP } s := hst.with_stack_len iP
  obtain ⟨cells1, wf1, cw, hcp, hst1, hclen1, hwf1_len, hcw_val, hwf1_old, hwf1_top, hpres⟩ :=
    copy_refines_exec hstP n hexec1
  obtain ⟨rf1, cr, hfwd, hst2, hrf1_len, hcr_val, hrf1_old, hrf1_top⟩ :=
    fwd_refines_exec hst1 n hexec2
  have hstep : bit_machine.exec_step tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hP_lt) =
      ok (core.result.Result.Ok (), cells1, rf1, wf1, cs, { regs with stack_len := iP }) := by
    rw [htop]
    unfold bit_machine.exec_step
    have h1 : bit_machine.STEP_COPY_FWD ≠ bit_machine.STEP_GOTO :=
      u32_ne_of_val_ne (by rw [step_copy_fwd_val, step_goto_val]; omega)
    have h2 : bit_machine.STEP_COPY_FWD ≠ bit_machine.STEP_MOVE_FRAME :=
      u32_ne_of_val_ne (by rw [step_copy_fwd_val, step_move_frame_val]; omega)
    have h3 : bit_machine.STEP_COPY_FWD ≠ bit_machine.STEP_DROP_FRAME :=
      u32_ne_of_val_ne (by rw [step_copy_fwd_val, step_drop_frame_val]; omega)
    simp only [h1, h2, h3, ↓reduceIte, hcp, hfwd, bind_tc_ok, uncurry]
  obtain ⟨rem1, hrem1_val, hloop⟩ := exec_into_loop_step_ok rem hst_len hP_lt hrem_pos iP hiP hstep
  exact ⟨cells1, rf1, wf1, { regs with stack_len := iP }, rem1, cr, cw,
    hloop, hst2, hclen1, hrf1_len, hwf1_len, rfl, rfl, rfl, hiP, hrem1_val,
    hcr_val, hcw_val, hrf1_old, hrf1_top, hwf1_old, hwf1_top, hpres⟩

/-! #### Compositional postcondition and combinator helpers -/

/-- Compositional refinement postcondition for `exec_into_loop` starting at call-stack
depth `P + 1` with preserved prefix `cs[0..P)` and step budget `steps`. -/
private def LoopRefinesOutcome
    (tys : Slice types.TyEntry) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (witness_bits word_bits cells : Slice Std.U8)
    (rf wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep)
    (regs : bit_machine.Regs) (rem : Std.U32)
    (s : Simplicity.BitMachine.RunState) (hst : RefinesState cells rf wf regs s)
    (P steps : Nat) (hP_le : P ≤ cs.length) :
    Simplicity.BitMachine.Outcome → Prop
  | .crashed => False
  | .aborted =>
      ∃ cells' rf' wf' cs' regs' e,
        bit_machine.exec_into_loop tys ty_len nodes roots node_len witness_bits word_bits
            cells rf wf cs regs rem =
          ok (cells', rf', wf', cs', regs', core.result.Result.Err e) ∧
        (e = bit_machine.ExecError.AssertFailed ∨ e = bit_machine.ExecError.FailNode ∨
          e = bit_machine.ExecError.JetFailed)
  | .running s' =>
      let w₀ := wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by have := hst.write_len_eq; have := hst.write_len_le; omega)
      ∃ cells' rf' wf' cs' regs' rem' c',
        bit_machine.exec_into_loop tys ty_len nodes roots node_len witness_bits word_bits
            cells rf wf cs regs rem =
          bit_machine.exec_into_loop tys ty_len nodes roots node_len witness_bits word_bits
            cells' rf' wf' cs' regs' rem' ∧
        RefinesState cells' rf' wf' regs' s' ∧
        cells'.length = cells.length ∧
        ∃ (hrf'_len : rf'.length = rf.length) (hwf'_len : wf'.length = wf.length) (hcs'_len : cs'.length = cs.length),
        regs'.cell_top = regs.cell_top ∧
        regs'.read_len = regs.read_len ∧
        regs'.write_len = regs.write_len ∧
        regs'.stack_len.val = P ∧
        rem.val - steps ≤ rem'.val ∧ rem'.val ≤ rem.val ∧
        (∀ k (hk : k < regs.read_len.val),
          rf'.val[k]'(show k < rf'.length by have := hst.read_len_le; omega) =
            rf.val[k]'(show k < rf.length by have := hst.read_len_le; omega)) ∧
        (∀ k (hk : k < regs.write_len.val - 1),
          wf'.val[k]'(show k < wf'.length by have := hst.write_len_le; omega) =
            wf.val[k]'(show k < wf.length by have := hst.write_len_le; omega)) ∧
        wf'.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf'.length by have := hst.write_len_eq; have := hst.write_len_le; omega) =
          { w₀ with cursor := c', _pad := 0#u32 } ∧
        w₀.cursor.val ≤ c'.val ∧
        (∀ k (hk : k < P),
          cs'.val[k]'(show k < cs'.length by omega) =
            cs.val[k]'(show k < cs.length by omega)) ∧
        (∀ q, q < regs.cell_top.val → ¬ (w₀.cursor.val ≤ q ∧ q < c'.val) →
          bitAt cells' q = bitAt cells q)

private theorem exec_step_goto
    (tys : Slice types.TyEntry) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (witness_bits word_bits cells : Slice Std.U8)
    (rf wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep)
    (regs : bit_machine.Regs) (arg : Std.U32) :
    bit_machine.exec_step tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs regs { tag := bit_machine.STEP_GOTO, arg := arg } =
      bit_machine.exec_node tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs regs arg := by
  unfold bit_machine.exec_step
  simp only [↓reduceIte]

/-- Reusable tail proof for the `bump n (translate child)` pattern shared by
`drop`, `case` (left/right), `assertl`, and `assertr`:
given a 1-step transition that performed `fwd n`, pushed `STEP_BACK n` at `P`
and `STEP_GOTO child` at `P + 1`, and given the inductive hypothesis for `child`,
completes the execution through `STEP_BACK n` and restores all read frames. -/
private theorem exec_bump_tail
    {tys : Slice types.TyEntry} {ty_len : Std.Usize}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {witness_bits word_bits cells : Slice Std.U8}
    {rf rf1 wf : Slice bit_machine.Frame} {cs cs1 : Slice bit_machine.CallStep}
    {regs regs1 : bit_machine.Regs} {rem rem1 n : Std.U32}
    {s s₁ : Simplicity.BitMachine.RunState}
    {p : Simplicity.BitMachine.Program}
    (hst : RefinesState cells rf wf regs s)
    (hst1 : RefinesState cells rf1 wf regs1 s₁)
    {P steps childSteps : Nat}
    (hP_le : P ≤ cs.length)
    (hcs1_len : cs1.length = cs.length)
    (hP1_lt : P < cs1.length)
    (hcs1_pref : ∀ k (hk : k < P),
      cs1.val[k]'(show k < cs1.length by omega) = cs.val[k]'(show k < cs.length by omega))
    (hcs1_back : cs1.val[P]'hP1_lt = { tag := bit_machine.STEP_BACK, arg := n })
    (hrf1_len : rf1.length = rf.length)
    (hct1 : regs1.cell_top = regs.cell_top)
    (hrl1 : regs1.read_len = regs.read_len)
    (hwl1 : regs1.write_len = regs.write_len)
    (hrem1_val : rem1.val = rem.val - 1)
    (hsteps : 2 + childSteps ≤ steps)
    (hfuel : 2 + childSteps ≤ rem.val)
    (hrf1_old : ∀ k (hk : k < regs.read_len.val - 1),
      rf1.val[k]'(show k < rf1.length by have := hst.read_len_le; omega) =
        rf.val[k]'(show k < rf.length by have := hst.read_len_le; omega))
    (cr1 : Std.U32)
    (hcr1 : cr1.val =
      (rf.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf.length by have := hst.read_len_eq; have := hst.read_len_le; omega)).cursor.val + n.val)
    (hrf1_top :
      rf1.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf1.length by have := hst.read_len_eq; have := hst.read_len_le; omega) =
        { (rf.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf.length by have := hst.read_len_eq; have := hst.read_len_le; omega))
          with cursor := cr1, _pad := 0#u32 })
    (hloop1 :
      bit_machine.exec_into_loop tys ty_len nodes roots node_len witness_bits word_bits
          cells rf wf cs regs rem =
        bit_machine.exec_into_loop tys ty_len nodes roots node_len witness_bits word_bits
          cells rf1 wf cs1 regs1 rem1)
    (hfwd_abs : Simplicity.BitMachine.exec (.fwd n.val) s = .running s₁)
    (hno_crash : Simplicity.BitMachine.exec (Simplicity.BitMachine.bump n.val p) s ≠ .crashed)
    (hchild :
      Simplicity.BitMachine.exec p s₁ ≠ .crashed →
      LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
        cells rf1 wf cs1 regs1 rem1 s₁ hst1 (P + 1) childSteps (by omega)
        (Simplicity.BitMachine.exec p s₁)) :
    LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs regs rem s hst P steps hP_le
      (Simplicity.BitMachine.exec (Simplicity.BitMachine.bump n.val p) s) := by
  have hr_pos : 1 ≤ regs.read_len.val := by have := hst.read_len_eq; omega
  have hr_lt : regs.read_len.val - 1 < rf.length := by have := hst.read_len_le; omega
  let r₀ := rf.val[regs.read_len.val - 1]'hr_lt
  have hcr1' : cr1.val = r₀.cursor.val + n.val := hcr1
  have hrf1_top' : rf1.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf1.length by omega) =
      { r₀ with cursor := cr1, _pad := 0#u32 } := hrf1_top
  have hbump_eq : Simplicity.BitMachine.exec (Simplicity.BitMachine.bump n.val p) s =
      Simplicity.BitMachine.exec (Simplicity.BitMachine.Program.seq p (.bwd n.val)) s₁ := by
    rw [Simplicity.BitMachine.bump, exec_seq_assoc, exec_seq_running_eq hfwd_abs]
  rw [hbump_eq] at hno_crash ⊢
  cases hp : Simplicity.BitMachine.exec p s₁ with
  | crashed =>
    exfalso; apply hno_crash; exact exec_seq_crashed_eq hp
  | aborted =>
    have hres := hchild (by rw [hp]; intro h; cases h)
    rw [hp] at hres
    rw [exec_seq_aborted_eq hp]
    simp only [LoopRefinesOutcome] at hres ⊢
    obtain ⟨c', rf', wf', cs', rg', e, hl, he⟩ := hres
    exact ⟨c', rf', wf', cs', rg', e, hloop1.trans hl, he⟩
  | running s₂ =>
    have hres := hchild (by rw [hp]; intro h; cases h)
    rw [hp] at hres
    have hbwd_ne : Simplicity.BitMachine.exec (.bwd n.val) s₂ ≠ .crashed := by
      intro hc; apply hno_crash; rw [exec_seq_running_eq hp]; exact hc
    cases hbwd : Simplicity.BitMachine.exec (.bwd n.val) s₂ with
    | crashed => exact False.elim (hbwd_ne hbwd)
    | aborted =>
      simp only [Simplicity.BitMachine.exec] at hbwd
      split at hbwd <;> cases hbwd
    | running s₃ =>
      rw [exec_seq_running_eq hp, hbwd]
      simp only [LoopRefinesOutcome] at hres ⊢
      obtain ⟨c₂, rf₂, wf₂, cs₂, rg₂, rem₂, cw₂, hloop2, hst2, hclen2,
        hrf2_len, hwf2_len, hcs2_len, hct2, hrl2, hwl2, hsl2, hrem2_ge, hrem2_le,
        hrf2_eq, hwf2_old, hwf2_top, hcw2_ge, hcs2_eq, hpres2⟩ := hres
      have hP_lt2 : P < cs₂.length := by omega
      have hcs2_back : cs₂.val[P]'hP_lt2 = { tag := bit_machine.STEP_BACK, arg := n } := by
        rw [hcs2_eq P (by omega)]; exact hcs1_back
      have hrem2_pos : 1 ≤ rem₂.val := by omega
      obtain ⟨rf₃, rg₃, rem₃, cr₃, hloop3, hst3, hrf3_len, hct3, hrl3, hwl3, hsl3,
        hrem3_val, hcr3_val, hrf3_old, hrf3_top⟩ :=
        exec_into_loop_step_back tys ty_len nodes roots node_len witness_bits word_bits
          rem₂ hst2 hsl2 hP_lt2 hrem2_pos hcs2_back hbwd
      have hrf2_top_eq : rf₂.val[rg₂.read_len.val - 1]'(show rg₂.read_len.val - 1 < rf₂.length by have := hst2.read_len_le; omega) =
          { r₀ with cursor := cr1, _pad := 0#u32 } := by
        have hidx : rg₂.read_len.val - 1 = regs.read_len.val - 1 := by rw [hrl2, hrl1]
        have heq : rf₂.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf₂.length by omega) =
            rf1.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf1.length by omega) := by
          have h := hrf2_eq (regs1.read_len.val - 1) (by rw [hrl1]; omega)
          simpa only [hrl1] using h
        simpa only [hidx, hrf1_top'] using heq
      have hcr3_eq : cr₃ = r₀.cursor := by
        rw [u32_eq_iff]
        have h1 : cr₃.val = (rf₂.val[rg₂.read_len.val - 1]'(show rg₂.read_len.val - 1 < rf₂.length by have := hst2.read_len_le; omega)).cursor.val - n.val := hcr3_val
        rw [hrf2_top_eq] at h1
        dsimp only at h1
        omega
      refine ⟨c₂, rf₃, wf₂, cs₂, rg₃, rem₃, cw₂,
        hloop1.trans (hloop2.trans hloop3), hst3, hclen2,
        by omega, hwf2_len, by omega,
        by rw [hct3, hct2, hct1], by rw [hrl3, hrl2, hrl1], by rw [hwl3, hwl2, hwl1],
        hsl3, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro k hk
        by_cases hlast : k = regs.read_len.val - 1
        · subst hlast
          have hk2 : rg₂.read_len.val - 1 = regs.read_len.val - 1 := by rw [hrl2, hrl1]
          have htop3 : rf₃.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf₃.length by have := hst.read_len_le; omega) =
              { (rf₂.val[rg₂.read_len.val - 1]'(show rg₂.read_len.val - 1 < rf₂.length by have := hst2.read_len_le; omega))
                with cursor := cr₃, _pad := 0#u32 } := by
            simpa only [hk2] using hrf3_top
          rw [htop3, hrf2_top_eq, hcr3_eq, frame_with_cursor_comp,
              frame_with_cursor_self r₀ hst.active_read.pad_zero]
        · have hk_lt : k < rg₂.read_len.val - 1 := by rw [hrl2, hrl1]; omega
          rw [hrf3_old k hk_lt, hrf2_eq k (by rw [hrl1]; omega), hrf1_old k (by omega)]
      · intro k hk
        have := hwf2_old k (by rw [hwl1]; omega)
        simpa only [hwl1] using this
      · simpa only [hwl1] using hwf2_top
      · simpa only [hwl1] using hcw2_ge
      · intro k hk
        rw [hcs2_eq k (by omega), hcs1_pref k hk]
      · intro q hq1 hq2
        exact hpres2 q (by rw [hct1]; exact hq1) (by simpa only [hwl1] using hq2)

/-- Reusable setup+tail proof for `OP_INJL` (`b = false`) and `OP_INJR` (`b = true`). -/
private theorem exec_inj_refines
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {witness_bits word_bits cells : Slice Std.U8}
    {rf wf : Slice bit_machine.Frame} {cs : Slice bit_machine.CallStep}
    {regs : bit_machine.Regs} {rem : Std.U32}
    {s : Simplicity.BitMachine.RunState}
    (hwfTy : WfTyArena tys tmrs ty_len.val tyDenote)
    (hst : RefinesState cells rf wf regs s)
    (nd : node.Node) (b : Bool) {B C : Simplicity.Ty}
    (htgt_lt : nd.tgt_ty.val < ty_len.val)
    (htgt_sum : tyDenote ⟨nd.tgt_ty.val, htgt_lt⟩ = .sum B C)
    {P childSteps : Nat}
    (hst_len : regs.stack_len.val = P + 1)
    (hP_lt : P < cs.length)
    (hP_u32 : P + 1 ≤ U32.max)
    (hfuel : 1 + childSteps ≤ rem.val)
    {p : Simplicity.BitMachine.Program}
    (hstep_inj : ∀ (iP : Std.U32), iP.val = P →
      bit_machine.exec_step tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hP_lt) =
      (do
        let (r1, cells1, wf1, cs1, regs1) ←
          bit_machine.exec_inj tys ty_len nd cells wf cs { regs with stack_len := iP }
            (if b then 1#u8 else 0#u8)
        ok (r1, cells1, rf, wf1, cs1, regs1)))
    (hno_crash :
      Simplicity.BitMachine.exec
        (Simplicity.BitMachine.Program.seq
          (Simplicity.BitMachine.Program.seq (.write b)
            (.skip (if b then Simplicity.Ty.padR B C else Simplicity.Ty.padL B C))) p) s ≠ .crashed)
    (hchild : ∀ (cells1 : Slice Std.U8) (wf1 : Slice bit_machine.Frame)
        (cs1 : Slice bit_machine.CallStep) (regs1 : bit_machine.Regs) (rem1 : Std.U32)
        (s₂ : Simplicity.BitMachine.RunState)
        (hst2 : RefinesState cells1 rf wf1 regs1 s₂),
      cells1.length = cells.length →
      wf1.length = wf.length →
      (hcs1_len : cs1.length = cs.length) →
      regs1.cell_top = regs.cell_top →
      regs1.read_len = regs.read_len →
      regs1.write_len = regs.write_len →
      regs1.stack_len.val = P + 1 →
      rem1.val = rem.val - 1 →
      (∀ (hP1 : P < cs1.length), cs1.val[P]'hP1 = { tag := bit_machine.STEP_GOTO, arg := nd.left }) →
      Simplicity.BitMachine.exec p s₂ ≠ .crashed →
      LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
        cells1 rf wf1 cs1 regs1 rem1 s₂ hst2 P childSteps (by omega)
        (Simplicity.BitMachine.exec p s₂)) :
    LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs regs rem s hst P (1 + childSteps) (by omega)
      (Simplicity.BitMachine.exec
        (Simplicity.BitMachine.Program.seq
          (Simplicity.BitMachine.Program.seq (.write b)
            (.skip (if b then Simplicity.Ty.padR B C else Simplicity.Ty.padL B C))) p) s) := by
  have hw_pos : 1 ≤ regs.write_len.val := by have := hst.write_len_eq; omega
  have hw_lt : regs.write_len.val - 1 < wf.length := by have := hst.write_len_le; omega
  let w₀ := wf.val[regs.write_len.val - 1]'hw_lt
  obtain ⟨iP, _, hiP_val⟩ := u32_sub_ok (x := regs.stack_len) (y := 1#u32) (by change 1 ≤ regs.stack_len.val; omega)
  change iP.val = regs.stack_len.val - 1 at hiP_val
  have hiP : iP.val = P := by omega
  rw [exec_seq_assoc] at hno_crash ⊢
  cases hwr : Simplicity.BitMachine.exec (.write b) s with
  | crashed =>
    exfalso; apply hno_crash; exact exec_seq_crashed_eq hwr
  | aborted =>
    simp only [Simplicity.BitMachine.exec] at hwr; split at hwr <;> cases hwr
  | running s₁ =>
    rw [exec_seq_running_eq hwr] at hno_crash ⊢
    cases hsk : Simplicity.BitMachine.exec
        (.skip (if b then Simplicity.Ty.padR B C else Simplicity.Ty.padL B C)) s₁ with
    | crashed =>
      exfalso; apply hno_crash; exact exec_seq_crashed_eq hsk
    | aborted =>
      cases b <;>
        (simp only [↓reduceIte, Bool.false_eq_true, Simplicity.BitMachine.exec] at hsk
         split at hsk <;> cases hsk)
    | running s₂ =>
      rw [exec_seq_running_eq hsk] at hno_crash ⊢
      obtain ⟨pad_l, pad_r, hsp, hpl, hpr⟩ := sum_pads_wf hwfTy htgt_lt htgt_sum
      have hstP : RefinesState cells rf wf { regs with stack_len := iP } s := hst.with_stack_len iP
      obtain ⟨cells1, wf1, c1, hwb_ok, hst1, hclen1, hwf1_len, hc1_val, hwf1_old, hwf1_top, hpres1⟩ :=
        write_bit_refines_exec hstP b hwr
      let pad := if b then pad_r else pad_l
      have hpad_val : pad.val = if b then Simplicity.Ty.padR B C else Simplicity.Ty.padL B C := by
        cases b <;> simp [pad, hpl, hpr]
      obtain ⟨wf2, c2, hsk_ok, hst2, hwf2_len, hc2_val, hwf2_old, hwf2_top⟩ :=
        skip_refines_exec hst1 pad (by rw [hpad_val]; exact hsk)
      obtain ⟨cs1, regs1, hpush, hcs1_len, hct1, hrl1, hwl1, hsl1, hcs1_top, hcs1_pref⟩ :=
        push_ok_at (cs := cs) (regs := { regs with stack_len := iP })
          bit_machine.STEP_GOTO nd.left hiP hP_lt hP_u32
      dsimp only at hct1 hrl1 hwl1
      have hst2' : RefinesState cells1 rf wf2 regs1 s₂ := by
        have h := hst2.with_stack_len regs1.stack_len
        have hreq : regs1 = { regs with stack_len := regs1.stack_len } := by
          cases regs1; cases regs; simp only at hct1 hrl1 hwl1; subst hct1 hrl1 hwl1; rfl
        rw [hreq]; exact h
      have hstep : bit_machine.exec_step tys ty_len nodes roots node_len witness_bits word_bits
          cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hP_lt) =
          ok (core.result.Result.Ok (), cells1, rf, wf2, cs1, regs1) := by
        rw [hstep_inj iP hiP]
        unfold bit_machine.exec_inj
        have hbit_ite :
            (if (if b = true then (1#u8 : Std.U8) else 0#u8) = 0#u8 then ok pad_l else ok pad_r) =
              ok pad := by
          cases b
          · simp [pad]
          · have h10 : (1#u8 : Std.U8) ≠ 0#u8 := by decide
            simp [pad, h10]
        simp only [hsp, hwb_ok, hbit_ite, hsk_ok, hpush, bind_tc_ok, uncurry]
      obtain ⟨rem1, hrem1_val, hloop1⟩ := exec_into_loop_step_ok rem hst_len hP_lt (by omega) iP hiP hstep
      have hres := hchild cells1 wf2 cs1 regs1 rem1 s₂ hst2' hclen1 (by omega) hcs1_len
        hct1 hrl1 hwl1 hsl1 hrem1_val (fun _ => hcs1_top) hno_crash
      cases hp : Simplicity.BitMachine.exec p s₂ with
      | crashed => exact False.elim (hno_crash hp)
      | aborted =>
        rw [hp] at hres
        simp only [LoopRefinesOutcome] at hres ⊢
        obtain ⟨c', rf', wf', cs', rg', e, hl, he⟩ := hres
        exact ⟨c', rf', wf', cs', rg', e, hloop1.trans hl, he⟩
      | running s₃ =>
        rw [hp] at hres
        simp only [LoopRefinesOutcome] at hres ⊢
        obtain ⟨c₃, rf₃, wf₃, cs₃, rg₃, rem₃, c3, hloop2, hst3, hclen3,
          hrf3_len, hwf3_len, hcs3_len, hct3, hrl3, hwl3, hsl3, hrem3_ge, hrem3_le,
          hrf3_eq, hwf3_old, hwf3_top, hc3_ge, hcs3_eq, hpres3⟩ := hres
        have hwf2_top_eq :
            wf2.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf2.length by omega) =
              { w₀ with cursor := c2, _pad := 0#u32 } := by
          have h1 : wf2.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf2.length by omega) =
              { (wf1.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf1.length by omega))
                with cursor := c2, _pad := 0#u32 } := hwf2_top
          have h2 : wf1.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf1.length by omega) =
              { w₀ with cursor := c1, _pad := 0#u32 } := hwf1_top
          rw [h1, h2, frame_with_cursor_comp]
        have hc2_eq : c2.val = c1.val + pad.val := by
          have h1 : c2.val = (wf1.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf1.length by omega)).cursor.val + pad.val := hc2_val
          have h2 : wf1.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf1.length by omega) =
              { w₀ with cursor := c1, _pad := 0#u32 } := hwf1_top
          rw [h2] at h1; exact h1
        have hc1_eq : c1.val = (wf.val[regs.write_len.val - 1]'hw_lt).cursor.val + 1 := hc1_val
        have hc3_ge' : c2.val ≤ c3.val := by
          have h1 : (wf2.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf2.length by omega)).cursor.val ≤ c3.val := by
            simpa only [hwl1] using hc3_ge
          rw [hwf2_top_eq] at h1; exact h1
        refine ⟨c₃, rf₃, wf₃, cs₃, rg₃, rem₃, c3,
          hloop1.trans hloop2, hst3, by omega,
          hrf3_len, by omega, by omega,
          by rw [hct3, hct1], by rw [hrl3, hrl1], by rw [hwl3, hwl1], hsl3, by omega, by omega,
          fun k hk => hrf3_eq k (by rw [hrl1]; exact hk), ?_, ?_, by omega, ?_, ?_⟩
        · intro k hk
          rw [hwf3_old k (by rw [hwl1]; exact hk), hwf2_old k hk, hwf1_old k hk]
        · have h1 : wf₃.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf₃.length by omega) =
              { (wf2.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf2.length by omega))
                with cursor := c3, _pad := 0#u32 } := by
            simpa only [hwl1] using hwf3_top
          rw [h1, hwf2_top_eq, frame_with_cursor_comp]
        · intro k hk
          rw [hcs3_eq k hk, hcs1_pref k hk]
        · intro q hq1 hq2
          have hq_not2 : ¬ (c2.val ≤ q ∧ q < c3.val) := by omega
          have hpres3' : bitAt c₃ q = bitAt cells1 q := by
            apply hpres3 q (by rw [hct1]; exact hq1)
            simpa only [hwl1, hwf2_top_eq] using hq_not2
          rw [hpres3']
          exact hpres1 q (by omega)

/-- Single-step refinement of `bit_machine.exec_comp` setup. -/
private theorem exec_comp_setup_refines
    {J : Simplicity.Ty → Simplicity.Ty → Type}
    {jr : Simplicity.Merkle.JetRoot J}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId
      tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    {cells : Slice Std.U8} {rf wf : Slice bit_machine.Frame}
    (cs : Slice bit_machine.CallStep) {regs : bit_machine.Regs}
    {s : Simplicity.BitMachine.RunState}
    (hst : RefinesState cells rf wf regs s)
    (nd : node.Node) (hs_lt : nd.left.val < node_len.val)
    {B : Simplicity.Ty} (hB : tyDenote (tgtIdx ⟨nd.left.val, hs_lt⟩) = B)
    (hcells_cap : Simplicity.BitMachine.runStateCells s + B.bitSize ≤ min (8 * cells.length) U32.max)
    (hframes_cap : Simplicity.BitMachine.runStateFrames s + 1 ≤ min (min rf.length wf.length) U32.max)
    {P : Nat} (hP_eq : regs.stack_len.val = P)
    (hcs_cap : P + 4 ≤ min cs.length U32.max) :
    ∃ wf1 cs1 regs1 e,
      bit_machine.exec_comp tys ty_len nodes node_len nd (Slice.len cells) (Slice.len rf) wf cs regs =
        ok (core.result.Result.Ok (), wf1, cs1, regs1) ∧
      RefinesState cells rf wf1 regs1
        ⟨s.inactiveReadFrames, s.activeReadFrame,
         Simplicity.BitMachine.newWriteFrame B.bitSize,
         s.activeWriteFrame :: s.inactiveWriteFrames⟩ ∧
      ∃ (hwf1_len : wf1.length = wf.length) (hcs1_len : cs1.length = cs.length),
      e.val = regs.cell_top.val + B.bitSize ∧
      regs1.cell_top = e ∧
      regs1.read_len = regs.read_len ∧
      regs1.write_len.val = regs.write_len.val + 1 ∧
      regs1.stack_len.val = P + 4 ∧
      (∀ k (hk : k < regs.write_len.val),
        wf1.val[k]'(show k < wf1.length by have := hst.write_len_le; omega) =
          wf.val[k]'(show k < wf.length by have := hst.write_len_le; omega)) ∧
      wf1.val[regs.write_len.val]'(show regs.write_len.val < wf1.length by
        have := hst.frames_eq; have := hst.read_len_eq; omega) =
        { start := regs.cell_top, cursor := regs.cell_top, «end» := e, _pad := 0#u32 } ∧
      (∀ k (hk : k < P),
        cs1.val[k]'(show k < cs1.length by omega) = cs.val[k]'(show k < cs.length by omega)) ∧
      cs1.val[P]'(show P < cs1.length by omega) = { tag := bit_machine.STEP_DROP_FRAME, arg := 0#u32 } ∧
      cs1.val[P + 1]'(show P + 1 < cs1.length by omega) = { tag := bit_machine.STEP_GOTO, arg := nd.right } ∧
      cs1.val[P + 2]'(show P + 2 < cs1.length by omega) = { tag := bit_machine.STEP_MOVE_FRAME, arg := 0#u32 } ∧
      cs1.val[P + 3]'(show P + 3 < cs1.length by omega) = { tag := bit_machine.STEP_GOTO, arg := nd.left } := by
  have hna := node_at_ok (nodes := nodes) (node_len := node_len) (idx := nd.left) hs_lt hwf.len_le_nodes
  have he_s := hwf.entry_wf ⟨nd.left.val, hs_lt⟩
  dsimp only at he_s
  have htgt_lt : (nodes.val[nd.left.val]'(show nd.left.val < nodes.length by have := hwf.len_le_nodes; omega)).tgt_ty.val < ty_len.val := by
    rw [he_s.2.1]; exact (tgtIdx ⟨nd.left.val, hs_lt⟩).isLt
  obtain ⟨wB, hwB, hwB_val⟩ := ty_width_wf hwf.wf_ty htgt_lt
  have hwB_eq : wB.val = B.bitSize := by
    rw [hwB_val, ← hB]
    exact congrArg Simplicity.Ty.bitSize (congrArg tyDenote (Fin.ext he_s.2.1))
  obtain ⟨wf1, regs1, e, hnf, hst1, hwf1_len, he_val, hct1, hrl1, hwl1, hsl1, hwf1_old, hwf1_new⟩ :=
    new_frame_refines_exec hst wB (by rw [hwB_eq]; exact hcells_cap) hframes_cap
  have hsl1_eq : regs1.stack_len.val = P := by rw [hsl1, hP_eq]
  obtain ⟨cs1, rg2, hp1, hcs1_len, hct2, hrl2, hwl2, hsl2, hcs1_0, hcs1_pref⟩ :=
    push_ok_at (cs := cs) (regs := regs1) bit_machine.STEP_DROP_FRAME 0#u32 hsl1_eq (by omega) (by omega)
  obtain ⟨cs2, rg3, hp2, hcs2_len, hct3, hrl3, hwl3, hsl3, hcs2_1, hcs2_pref⟩ :=
    push_ok_at (cs := cs1) (regs := rg2) bit_machine.STEP_GOTO nd.right hsl2 (by omega) (by omega)
  obtain ⟨cs3, rg4, hp3, hcs3_len, hct4, hrl4, hwl4, hsl4, hcs3_2, hcs3_pref⟩ :=
    push_ok_at (cs := cs2) (regs := rg3) bit_machine.STEP_MOVE_FRAME 0#u32 hsl3 (by omega) (by omega)
  obtain ⟨cs4, rg5, hp4, hcs4_len, hct5, hrl5, hwl5, hsl5, hcs4_3, hcs4_pref⟩ :=
    push_ok_at (cs := cs3) (regs := rg4) bit_machine.STEP_GOTO nd.left hsl4 (by omega) (by omega)
  have hrg5_eq : rg5 = { regs1 with stack_len := rg5.stack_len } := by
    cases rg5; cases regs1
    simp only at hct5 hct4 hct3 hct2 hrl5 hrl4 hrl3 hrl2 hwl5 hwl4 hwl3 hwl2
    have hc : _ = _ := hct5.trans (hct4.trans (hct3.trans hct2))
    have hr : _ = _ := hrl5.trans (hrl4.trans (hrl3.trans hrl2))
    have hw : _ = _ := hwl5.trans (hwl4.trans (hwl3.trans hwl2))
    subst hc hr hw; rfl
  refine ⟨wf1, cs4, rg5, e, ?_, ?_, hwf1_len, by omega,
    by rw [he_val, hwB_eq], by rw [hct5, hct4, hct3, hct2, hct1],
    by rw [hrl5, hrl4, hrl3, hrl2, hrl1], by rw [hwl5, hwl4, hwl3, hwl2, hwl1], hsl5,
    hwf1_old, hwf1_new, ?_, ?_, ?_, ?_, hcs4_3⟩
  · unfold bit_machine.exec_comp
    simp only [hna, hwB, hnf, hp1, hp2, hp3, hp4, bind_tc_ok, uncurry]
  · rw [← hwB_eq, hrg5_eq]; exact hst1.with_stack_len rg5.stack_len
  · intro k hk
    rw [hcs4_pref k (by omega), hcs3_pref k (by omega), hcs2_pref k (by omega), hcs1_pref k hk]
  · rw [hcs4_pref P (by omega), hcs3_pref P (by omega), hcs2_pref P (by omega)]; exact hcs1_0
  · rw [hcs4_pref (P + 1) (by omega), hcs3_pref (P + 1) (by omega)]; exact hcs2_1
  · rw [hcs4_pref (P + 2) (by omega)]; exact hcs3_2

private theorem exec_disconnect_pushes_ok
    (cs : Slice bit_machine.CallStep) (regs3 : bit_machine.Regs)
    (nd_left nd_right w3 : Std.U32)
    {P : Nat} (hsl3_eq : regs3.stack_len.val = P)
    (hcs_cap : P + 6 ≤ min cs.length U32.max) :
    ∃ cs1 cs2 cs3 cs4 cs5 cs6 rg4 rg5 rg6 rg7 rg8 rg9,
      bit_machine.push cs regs3 bit_machine.STEP_DROP_FRAME 0#u32 = ok (core.result.Result.Ok (), cs1, rg4) ∧
      bit_machine.push cs1 rg4 bit_machine.STEP_DROP_FRAME 0#u32 = ok (core.result.Result.Ok (), cs2, rg5) ∧
      bit_machine.push cs2 rg5 bit_machine.STEP_GOTO nd_right = ok (core.result.Result.Ok (), cs3, rg6) ∧
      bit_machine.push cs3 rg6 bit_machine.STEP_COPY_FWD w3 = ok (core.result.Result.Ok (), cs4, rg7) ∧
      bit_machine.push cs4 rg7 bit_machine.STEP_MOVE_FRAME 0#u32 = ok (core.result.Result.Ok (), cs5, rg8) ∧
      bit_machine.push cs5 rg8 bit_machine.STEP_GOTO nd_left = ok (core.result.Result.Ok (), cs6, rg9) ∧
      ∃ (hcs6_len : cs6.length = cs.length),
      rg9 = { regs3 with stack_len := rg9.stack_len } ∧
      rg9.stack_len.val = P + 6 ∧
      (∀ k (hk : k < P),
        cs6.val[k]'(show k < cs6.length by omega) = cs.val[k]'(show k < cs.length by omega)) ∧
      cs6.val[P]'(show P < cs6.length by omega) = { tag := bit_machine.STEP_DROP_FRAME, arg := 0#u32 } ∧
      cs6.val[P + 1]'(show P + 1 < cs6.length by omega) = { tag := bit_machine.STEP_DROP_FRAME, arg := 0#u32 } ∧
      cs6.val[P + 2]'(show P + 2 < cs6.length by omega) = { tag := bit_machine.STEP_GOTO, arg := nd_right } ∧
      cs6.val[P + 3]'(show P + 3 < cs6.length by omega) = { tag := bit_machine.STEP_COPY_FWD, arg := w3 } ∧
      cs6.val[P + 4]'(show P + 4 < cs6.length by omega) = { tag := bit_machine.STEP_MOVE_FRAME, arg := 0#u32 } ∧
      cs6.val[P + 5]'(show P + 5 < cs6.length by omega) = { tag := bit_machine.STEP_GOTO, arg := nd_left } := by
  obtain ⟨cs1, rg4, hp1, hcs1_len, hct4, hrl4, hwl4, hsl4, hcs1_0, hcs1_pref⟩ :=
    push_ok_at (cs := cs) (regs := regs3) bit_machine.STEP_DROP_FRAME 0#u32 hsl3_eq (by omega) (by omega)
  obtain ⟨cs2, rg5, hp2, hcs2_len, hct5, hrl5, hwl5, hsl5, hcs2_1, hcs2_pref⟩ :=
    push_ok_at (cs := cs1) (regs := rg4) bit_machine.STEP_DROP_FRAME 0#u32 hsl4 (by omega) (by omega)
  obtain ⟨cs3, rg6, hp3, hcs3_len, hct6, hrl6, hwl6, hsl6, hcs3_2, hcs3_pref⟩ :=
    push_ok_at (cs := cs2) (regs := rg5) bit_machine.STEP_GOTO nd_right hsl5 (by omega) (by omega)
  obtain ⟨cs4, rg7, hp4, hcs4_len, hct7, hrl7, hwl7, hsl7, hcs4_3, hcs4_pref⟩ :=
    push_ok_at (cs := cs3) (regs := rg6) bit_machine.STEP_COPY_FWD w3 hsl6 (by omega) (by omega)
  obtain ⟨cs5, rg8, hp5, hcs5_len, hct8, hrl8, hwl8, hsl8, hcs5_4, hcs5_pref⟩ :=
    push_ok_at (cs := cs4) (regs := rg7) bit_machine.STEP_MOVE_FRAME 0#u32 hsl7 (by omega) (by omega)
  obtain ⟨cs6, rg9, hp6, hcs6_len, hct9, hrl9, hwl9, hsl9, hcs6_5, hcs6_pref⟩ :=
    push_ok_at (cs := cs5) (regs := rg8) bit_machine.STEP_GOTO nd_left hsl8 (by omega) (by omega)
  have hrg9_eq : rg9 = { regs3 with stack_len := rg9.stack_len } := by
    cases rg9; cases regs3
    simp only at hct9 hct8 hct7 hct6 hct5 hct4 hrl9 hrl8 hrl7 hrl6 hrl5 hrl4 hwl9 hwl8 hwl7 hwl6 hwl5 hwl4
    have hc : _ = _ := hct9.trans (hct8.trans (hct7.trans (hct6.trans (hct5.trans hct4))))
    have hr : _ = _ := hrl9.trans (hrl8.trans (hrl7.trans (hrl6.trans (hrl5.trans hrl4))))
    have hw : _ = _ := hwl9.trans (hwl8.trans (hwl7.trans (hwl6.trans (hwl5.trans hwl4))))
    subst hc hr hw; rfl
  refine ⟨cs1, cs2, cs3, cs4, cs5, cs6, rg4, rg5, rg6, rg7, rg8, rg9,
    hp1, hp2, hp3, hp4, hp5, hp6, by omega, hrg9_eq, hsl9, ?_, ?_, ?_, ?_, ?_, ?_, hcs6_5⟩
  · intro k hk
    rw [hcs6_pref k (by omega), hcs5_pref k (by omega), hcs4_pref k (by omega),
        hcs3_pref k (by omega), hcs2_pref k (by omega), hcs1_pref k hk]
  · rw [hcs6_pref P (by omega), hcs5_pref P (by omega), hcs4_pref P (by omega),
        hcs3_pref P (by omega), hcs2_pref P (by omega)]; exact hcs1_0
  · rw [hcs6_pref (P + 1) (by omega), hcs5_pref (P + 1) (by omega), hcs4_pref (P + 1) (by omega),
        hcs3_pref (P + 1) (by omega)]; exact hcs2_1
  · rw [hcs6_pref (P + 2) (by omega), hcs5_pref (P + 2) (by omega), hcs4_pref (P + 2) (by omega)]; exact hcs3_2
  · rw [hcs6_pref (P + 3) (by omega), hcs5_pref (P + 3) (by omega)]; exact hcs4_3
  · rw [hcs6_pref (P + 4) (by omega)]; exact hcs5_4

/-- Single-step refinement of `bit_machine.exec_disconnect` setup. -/
private theorem exec_disconnect_setup_refines
    {J : Simplicity.Ty → Simplicity.Ty → Type}
    {jr : Simplicity.Merkle.JetRoot J}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId
      tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    {cells : Slice Std.U8} {rf wf : Slice bit_machine.Frame}
    (cs : Slice bit_machine.CallStep) {regs : bit_machine.Regs}
    {s s₁ s₂ s₃ s₄ s₅ : Simplicity.BitMachine.RunState}
    (hst : RefinesState cells rf wf regs s)
    (nd : node.Node) (hs_lt : nd.left.val < node_len.val) (ht_lt : nd.right.val < node_len.val)
    {A B C : Simplicity.Ty}
    (hsrc_lt : nd.src_ty.val < ty_len.val)
    (hA : tyDenote ⟨nd.src_ty.val, hsrc_lt⟩ = A)
    (hsSrc : tyDenote (srcIdx ⟨nd.left.val, hs_lt⟩) = .prod (.word 8) A)
    (hsTgt : tyDenote (tgtIdx ⟨nd.left.val, hs_lt⟩) = .prod B C)
    (hcells_cap :
      Simplicity.BitMachine.runStateCells s +
        (256 + A.bitSize + (B.bitSize + C.bitSize)) ≤
        min (8 * cells.length) U32.max)
    (hframes_cap :
      Simplicity.BitMachine.runStateFrames s + 2 ≤ min (min rf.length wf.length) U32.max)
    {P : Nat} (hP_eq : regs.stack_len.val = P)
    (hcs_cap : P + 6 ≤ min cs.length U32.max)
    (he1 : Simplicity.BitMachine.exec (.newFrame (256 + A.bitSize)) s = .running s₁)
    (he2 : Simplicity.BitMachine.exec
      (.writeCells (Simplicity.BitMachine.encode
        ((Simplicity.Ty.wordEquiv 8).invFun
          (Simplicity.Merkle.cmr jr (denote ⟨nd.right.val, ht_lt⟩)).toBitVec))) s₁ = .running s₂)
    (he3 : Simplicity.BitMachine.exec (.copy A.bitSize) s₂ = .running s₃)
    (he4 : Simplicity.BitMachine.exec .moveFrame s₃ = .running s₄)
    (he5 : Simplicity.BitMachine.exec (.newFrame (B.bitSize + C.bitSize)) s₄ = .running s₅) :
    ∃ cells2 rf1 wf4 cs6 regs9 e1 e2 wB,
      bit_machine.exec_disconnect tys ty_len nodes roots node_len nd cells rf wf cs regs =
        ok (core.result.Result.Ok (), cells2, rf1, wf4, cs6, regs9) ∧
      RefinesState cells2 rf1 wf4 regs9 s₅ ∧
      cells2.length = cells.length ∧
      ∃ (hrf1_len : rf1.length = rf.length) (hwf4_len : wf4.length = wf.length) (hcs6_len : cs6.length = cs.length),
      wB.val = B.bitSize ∧
      e1.val = regs.cell_top.val + (256 + A.bitSize) ∧
      e2.val = e1.val + (B.bitSize + C.bitSize) ∧
      regs9.cell_top = e2 ∧
      regs9.read_len.val = regs.read_len.val + 1 ∧
      regs9.write_len.val = regs.write_len.val + 1 ∧
      regs9.stack_len.val = P + 6 ∧
      (∀ k (hk : k < regs.read_len.val),
        rf1.val[k]'(show k < rf1.length by have := hst.read_len_le; omega) =
          rf.val[k]'(show k < rf.length by have := hst.read_len_le; omega)) ∧
      rf1.val[regs.read_len.val]'(show regs.read_len.val < rf1.length by
        have := hst.frames_eq; have := hst.write_len_eq; omega) =
        { start := regs.cell_top, cursor := regs.cell_top, «end» := e1, _pad := 0#u32 } ∧
      (∀ k (hk : k < regs.write_len.val),
        wf4.val[k]'(show k < wf4.length by have := hst.write_len_le; omega) =
          wf.val[k]'(show k < wf.length by have := hst.write_len_le; omega)) ∧
      wf4.val[regs.write_len.val]'(show regs.write_len.val < wf4.length by
        have := hst.frames_eq; have := hst.read_len_eq; omega) =
        { start := e1, cursor := e1, «end» := e2, _pad := 0#u32 } ∧
      (∀ k (hk : k < P),
        cs6.val[k]'(show k < cs6.length by omega) = cs.val[k]'(show k < cs.length by omega)) ∧
      cs6.val[P]'(show P < cs6.length by omega) = { tag := bit_machine.STEP_DROP_FRAME, arg := 0#u32 } ∧
      cs6.val[P + 1]'(show P + 1 < cs6.length by omega) = { tag := bit_machine.STEP_DROP_FRAME, arg := 0#u32 } ∧
      cs6.val[P + 2]'(show P + 2 < cs6.length by omega) = { tag := bit_machine.STEP_GOTO, arg := nd.right } ∧
      cs6.val[P + 3]'(show P + 3 < cs6.length by omega) = { tag := bit_machine.STEP_COPY_FWD, arg := wB } ∧
      cs6.val[P + 4]'(show P + 4 < cs6.length by omega) = { tag := bit_machine.STEP_MOVE_FRAME, arg := 0#u32 } ∧
      cs6.val[P + 5]'(show P + 5 < cs6.length by omega) = { tag := bit_machine.STEP_GOTO, arg := nd.left } ∧
      (∀ q, q < regs.cell_top.val → bitAt cells2 q = bitAt cells q) := by
  have hna := node_at_ok (nodes := nodes) (node_len := node_len) (idx := nd.left) hs_lt hwf.len_le_nodes
  have he_s := hwf.entry_wf ⟨nd.left.val, hs_lt⟩
  have he_t := hwf.entry_wf ⟨nd.right.val, ht_lt⟩
  dsimp only at he_s he_t
  set tUs := UScalar.cast .Usize nd.right
  have htUs_val : tUs.val = nd.right.val := U32.cast_Usize_val_eq nd.right
  have hnotge1 : ¬ (tUs ≥ node_len) := by show ¬ (node_len.val ≤ tUs.val); omega
  have hnotge2 : ¬ (tUs ≥ Slice.len roots) := by
    show ¬ ((Slice.len roots).val ≤ tUs.val)
    rw [Slice.len_val]; have := hwf.len_le_roots; omega
  have ht_rlt : tUs.val < roots.length := by have := hwf.len_le_roots; omega
  have hidx_rt : Slice.index_usize roots tUs =
      ok (roots.val[nd.right.val]'(show nd.right.val < roots.length by have := hwf.len_le_roots; omega)) := by
    rw [slice_index_usize_ok roots tUs ht_rlt]; congr 1; simp only [htUs_val]
  set nr := roots.val[nd.right.val]'(show nd.right.val < roots.length by have := hwf.len_le_roots; omega)
  have hs_src_lt : (nodes.val[nd.left.val]'(show nd.left.val < nodes.length by have := hwf.len_le_nodes; omega)).src_ty.val < ty_len.val := by
    rw [he_s.1]; exact (srcIdx ⟨nd.left.val, hs_lt⟩).isLt
  have hs_tgt_lt : (nodes.val[nd.left.val]'(show nd.left.val < nodes.length by have := hwf.len_le_nodes; omega)).tgt_ty.val < ty_len.val := by
    rw [he_s.2.1]; exact (tgtIdx ⟨nd.left.val, hs_lt⟩).isLt
  obtain ⟨w_in, hw_in, hw_in_val⟩ := ty_width_wf hwf.wf_ty hs_src_lt
  have hw_in_eq : w_in.val = 256 + A.bitSize := by
    have heq : tyDenote ⟨(nodes.val[nd.left.val]'(show nd.left.val < nodes.length by have := hwf.len_le_nodes; omega)).src_ty.val, hs_src_lt⟩ =
        .prod (.word 8) A := by
      rw [← hsSrc]; congr 1; apply Fin.ext; exact he_s.1
    rw [hw_in_val, heq]
    simp only [Simplicity.Ty.bitSize, Simplicity.Ty.word_bitSize]
  obtain ⟨w1, hw1, hw1_val⟩ := ty_width_wf hwf.wf_ty hsrc_lt
  have hw1_eq : w1.val = A.bitSize := by rw [hw1_val, hA]
  have hs_tgt_prod : tyDenote ⟨(nodes.val[nd.left.val]'(show nd.left.val < nodes.length by have := hwf.len_le_nodes; omega)).tgt_ty.val, hs_tgt_lt⟩ =
      .prod B C := by
    rw [← hsTgt]; congr 1; apply Fin.ext; exact he_s.2.1
  obtain ⟨bIdx, cIdx, hb_lt, _, hsp_bc, hB_den, _⟩ := ty_split_prod_wf hwf.wf_ty hs_tgt_lt hs_tgt_prod
  obtain ⟨w2, hw2, hw2_val⟩ := ty_width_wf hwf.wf_ty hs_tgt_lt
  have hw2_eq : w2.val = B.bitSize + C.bitSize := by
    rw [hw2_val, hs_tgt_prod]; rfl
  obtain ⟨w3, hw3, hw3_val⟩ := ty_width_wf hwf.wf_ty hb_lt
  have hw3_eq : w3.val = B.bitSize := by rw [hw3_val, hB_den]
  obtain ⟨o4, ho4, ho4_spec⟩ := u32_checked_add_spec w1 256#u32
  have hw1_256_u32 : w1.val + (256#u32).val ≤ U32.max := by
    have := u32_val_le_max w_in; change w1.val + 256 ≤ U32.max; omega
  rw [if_pos hw1_256_u32] at ho4_spec
  obtain ⟨w4, rfl, hw4_val⟩ := ho4_spec
  change w4.val = w1.val + 256 at hw4_val
  have hw4_eq_win : w4.val = w_in.val := by omega
  -- Step 1: newFrame (256 + |A|)
  have hs1_eq : s₁ = ⟨s.inactiveReadFrames, s.activeReadFrame,
      Simplicity.BitMachine.newWriteFrame (256 + A.bitSize),
      s.activeWriteFrame :: s.inactiveWriteFrames⟩ := by
    simp only [Simplicity.BitMachine.exec, Simplicity.BitMachine.Outcome.running.injEq] at he1
    exact he1.symm
  have hprod_in_sz : (Simplicity.Ty.prod (.word 8) A).bitSize = 256 + A.bitSize := by
    simp only [Simplicity.Ty.bitSize, Simplicity.Ty.word_bitSize]
  have hprod_out_sz : (Simplicity.Ty.prod B C).bitSize = B.bitSize + C.bitSize := rfl
  obtain ⟨wf1, regs1, e1, hnf1, hst1, hwf1_len, he1_val, hct1, hrl1, hwl1, hsl1, hwf1_old, hwf1_new⟩ :=
    new_frame_refines_exec hst w_in (by omega) (by omega)
  have hst1' : RefinesState cells rf wf1 regs1 s₁ := by
    rw [hs1_eq, ← hw_in_eq]; exact hst1
  -- Step 2: write_buf (CMR of t, 256 bits)
  have hcmr_match : CellsMatch (Array.to_slice nr.cmr) 0
      (Simplicity.BitMachine.encode
        ((Simplicity.Ty.wordEquiv 8).invFun
          (Simplicity.Merkle.cmr jr (denote ⟨nd.right.val, ht_lt⟩)).toBitVec)) :=
    hash256_bytes_match_encode _ nr.cmr he_t.2.2.2.2.2.1
  have hcmr_len : (Simplicity.BitMachine.encode
      ((Simplicity.Ty.wordEquiv 8).invFun
        (Simplicity.Merkle.cmr jr (denote ⟨nd.right.val, ht_lt⟩)).toBitVec)).length =
      (256#u32).val := by
    rw [Simplicity.BitMachine.encode_word_length]; decide
  have hsl_cmr_len : (Array.to_slice nr.cmr).length = 32 := by simp [Array.to_slice, Slice.length]
  obtain ⟨cells1, wf2, cw1, hwb, hst2, hclen1, hwf2_len, hcw1_val, hwf2_old, hwf2_top, hpres1⟩ :=
    write_buf_refines_exec hst1' (Array.to_slice nr.cmr) 0#u32 256#u32 _ hcmr_len
      (by rw [hsl_cmr_len]; decide) (by rw [u32_max_eq]; decide) hcmr_match he2
  -- Step 3: copy |A|
  obtain ⟨cells2, wf3, cw2, hcp, hst3, hclen2, hwf3_len, _, hwf3_old, hwf3_top, hpres2⟩ :=
    copy_refines_exec hst2 w1 (by rw [hw1_eq]; exact he3)
  -- Step 4: move_frame
  have hfr_eq := hst.frames_eq
  have hw_pos : 1 ≤ regs.write_len.val := by have := hst.write_len_eq; omega
  have hr_pos : 1 ≤ regs.read_len.val := by have := hst.read_len_eq; omega
  obtain ⟨rf1, regs2, hmv, hst4, hrf1_len, hct2, hrl2, hwl2, hsl2, hrf1_old, hrf1_new⟩ :=
    move_frame_refines_exec hst3
      (by rw [hrl1]; omega) (by rw [hrl1]; omega) he4
  -- Step 5: new_frame (|B| + |C|)
  have hs5_eq : s₅ = ⟨s₄.inactiveReadFrames, s₄.activeReadFrame,
      Simplicity.BitMachine.newWriteFrame (B.bitSize + C.bitSize),
      s₄.activeWriteFrame :: s₄.inactiveWriteFrames⟩ := by
    simp only [Simplicity.BitMachine.exec, Simplicity.BitMachine.Outcome.running.injEq] at he5
    exact he5.symm
  have hs4_cells : Simplicity.BitMachine.runStateCells s₄ = Simplicity.BitMachine.runStateCells s + (256 + A.bitSize) := by
    have c1 := Simplicity.BitMachine.exec_newFrame_cells he1
    have c2 := Simplicity.BitMachine.runStateCells_of_shape_eq (Simplicity.BitMachine.exec_writeCells_shape he2)
    have c3 := Simplicity.BitMachine.runStateCells_of_shape_eq (Simplicity.BitMachine.exec_copy_shape he3)
    have c4 := Simplicity.BitMachine.exec_moveFrame_cells he4
    omega
  have hs4_frames : Simplicity.BitMachine.runStateFrames s₄ = Simplicity.BitMachine.runStateFrames s + 1 := by
    have f1 := Simplicity.BitMachine.exec_newFrame_frames he1
    have f2 := Simplicity.BitMachine.runStateFrames_of_shape_eq (Simplicity.BitMachine.exec_writeCells_shape he2)
    have f3 := Simplicity.BitMachine.runStateFrames_of_shape_eq (Simplicity.BitMachine.exec_copy_shape he3)
    have f4 := Simplicity.BitMachine.exec_moveFrame_frames he4
    omega
  obtain ⟨wf4, regs3, e2, hnf2, hst5, hwf4_len, he2_val, hct3, hrl3, hwl3, hsl3, hwf4_old, hwf4_new⟩ :=
    new_frame_refines_exec hst4 w2
      (by rw [hs4_cells, hw2_eq, hclen2, hclen1]; omega)
      (by rw [hs4_frames, hrf1_len, hwf3_len, hwf2_len, hwf1_len]; omega)
  have hst5' : RefinesState cells2 rf1 wf4 regs3 s₅ := by
    rw [hs5_eq, ← hw2_eq]; exact hst5
  -- Step 6: 6 pushes
  have hsl3_eq : regs3.stack_len.val = P := by rw [hsl3, hsl2, hsl1, hP_eq]
  obtain ⟨cs1, cs2, cs3, cs4, cs5, cs6, rg4, rg5, rg6, rg7, rg8, rg9,
    hp1, hp2, hp3, hp4, hp5, hp6, hcs6_len, hrg9_eq, hsl9,
    hcs6_pref, hcs6_0, hcs6_1, hcs6_2, hcs6_3, hcs6_4, hcs6_5⟩ :=
    exec_disconnect_pushes_ok cs regs3 nd.left nd.right w3 hsl3_eq hcs_cap
  -- Track frame endpoints through wf1 -> wf2 -> wf3 -> rf1 / wf4
  have hwf1_top_eq : wf1.val[regs1.write_len.val - 1]'(show regs1.write_len.val - 1 < wf1.length by omega) =
      { start := regs.cell_top, cursor := regs.cell_top, «end» := e1, _pad := 0#u32 } := by
    have hidx : regs1.write_len.val - 1 = regs.write_len.val := by omega
    simpa only [hidx] using hwf1_new
  have hwf2_top_eq : wf2.val[regs1.write_len.val - 1]'(show regs1.write_len.val - 1 < wf2.length by omega) =
      { start := regs.cell_top, cursor := cw1, «end» := e1, _pad := 0#u32 } := by
    rw [hwf2_top, hwf1_top_eq]
  have hwf3_top_eq : wf3.val[regs1.write_len.val - 1]'(show regs1.write_len.val - 1 < wf3.length by omega) =
      { start := regs.cell_top, cursor := cw2, «end» := e1, _pad := 0#u32 } := by
    rw [hwf3_top, hwf2_top_eq]
  have hcw1_eq : cw1.val = regs.cell_top.val + 256 := by
    have h1 : cw1.val = (wf1.val[regs1.write_len.val - 1]'(show regs1.write_len.val - 1 < wf1.length by omega)).cursor.val + (256#u32).val := hcw1_val
    rw [hwf1_top_eq] at h1; exact h1
  have hlen_cells2_eq : Slice.len cells2 = Slice.len cells := by
    apply UScalar.eq_of_val_eq; simp only [Slice.len_val]; omega
  have hlen_rf1_eq : Slice.len rf1 = Slice.len rf := by
    apply UScalar.eq_of_val_eq; simp only [Slice.len_val]; omega
  rw [hlen_cells2_eq, hlen_rf1_eq] at hnf2
  refine ⟨cells2, rf1, wf4, cs6, rg9, e1, e2, w3, ?_,
    by rw [hrg9_eq]; exact hst5'.with_stack_len rg9.stack_len, by omega, hrf1_len, by omega, hcs6_len,
    hw3_eq, by rw [he1_val, hw_in_eq], by rw [he2_val, hct2, hct1, hw2_eq],
    by rw [hrg9_eq]; exact hct3,
    by rw [hrg9_eq]; dsimp only; rw [hrl3, hrl2, hrl1],
    by rw [hrg9_eq]; dsimp only; omega, hsl9,
    ?_, ?_, ?_, ?_, hcs6_pref, hcs6_0, hcs6_1, hcs6_2, hcs6_3, hcs6_4, hcs6_5, ?_⟩
  · unfold bit_machine.exec_disconnect
    have hw4_eq : w4 = w_in := by rw [u32_eq_iff]; exact hw4_eq_win
    rw [hna, bind_tc_ok]; dsimp only
    rw [show lift (UScalar.cast .Usize nd.right) = ok tUs from rfl, bind_tc_ok]
    simp only [hnotge1, ↓reduceIte, slice_len_ok, bind_tc_ok, hnotge2, hidx_rt,
      hw_in, hw1, hsp_bc]
    simp [hw2, hw3, ho4, hw4_eq, hnf1, lift, hwb, hcp, hmv, hlen_cells2_eq, hnf2,
      hp1, hp2, hp3, hp4, hp5, hp6, nr]
  · intro k hk
    have := hrf1_old k (by rw [hrl1]; exact hk)
    simpa only [hrl1] using this
  · have := hrf1_new
    rw [hwf3_top_eq] at this
    simpa only [hrl1] using this
  · intro k hk
    have hk2 : k < regs2.write_len.val := by omega
    have h1 := hwf4_old k hk2
    have hk1 : k < regs1.write_len.val - 1 := by omega
    have h2 := hwf3_old k hk1
    have h3 := hwf2_old k hk1
    have h4 := hwf1_old k hk
    rw [h1, h2, h3, h4]
  · have hwl2_eq : regs2.write_len.val = regs.write_len.val := by omega
    have h1 := hwf4_new
    rw [hct2, hct1] at h1
    simpa only [hwl2_eq] using h1
  · intro q hq
    have h2 : bitAt cells2 q = bitAt cells1 q := by
      apply hpres2 q
      rw [hwf2_top_eq]; dsimp only; omega
    have h1 : bitAt cells1 q = bitAt cells q := by
      apply hpres1 q
      rw [hwf1_top_eq]; dsimp only; omega
    rw [h2, h1]

/-! #### Single-step refinement helpers for `bit_machine.exec_case` -/

private theorem exec_case_left_ok
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    (hwfTy : WfTyArena tys tmrs ty_len.val tyDenote)
    {cells : Slice Std.U8} {rf wf : Slice bit_machine.Frame}
    (cs : Slice bit_machine.CallStep) {regs : bit_machine.Regs}
    {s s₁ : Simplicity.BitMachine.RunState}
    (hst : RefinesState cells rf wf regs s)
    (nd : node.Node) {A B C : Simplicity.Ty}
    (hsrc_lt : nd.src_ty.val < ty_len.val)
    (hsrc_eq : tyDenote ⟨nd.src_ty.val, hsrc_lt⟩ = .prod (.sum A B) C)
    (hne_ar : nd.op ≠ node.OP_ASSERTR)
    {rest : List Simplicity.BitMachine.Cell}
    (hnext : s.activeReadFrame.nextData = some false :: rest)
    (hfwd_abs : Simplicity.BitMachine.exec (.fwd (1 + Simplicity.Ty.padL A B)) s = .running s₁)
    {P : Nat} (hP_eq : regs.stack_len.val = P)
    (hcs_cap : P + 2 ≤ min cs.length U32.max) :
    let r₀ := rf.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf.length by have := hst.read_len_eq; have := hst.read_len_le; omega)
    ∃ rf1 cs2 regs2 n cr1,
      bit_machine.exec_case tys ty_len nd cells rf cs regs =
        ok (core.result.Result.Ok (), rf1, cs2, regs2) ∧
      RefinesState cells rf1 wf regs2 s₁ ∧
      ∃ (hrf1_len : rf1.length = rf.length) (hcs2_len : cs2.length = cs.length),
      n.val = 1 + Simplicity.Ty.padL A B ∧
      regs2.cell_top = regs.cell_top ∧
      regs2.read_len = regs.read_len ∧
      regs2.write_len = regs.write_len ∧
      regs2.stack_len.val = P + 2 ∧
      cr1.val = r₀.cursor.val + n.val ∧
      (∀ k (hk : k < regs.read_len.val - 1),
        rf1.val[k]'(show k < rf1.length by have := hst.read_len_le; omega) =
          rf.val[k]'(show k < rf.length by have := hst.read_len_le; omega)) ∧
      rf1.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf1.length by have := hst.read_len_eq; have := hst.read_len_le; omega) =
        { r₀ with cursor := cr1, _pad := 0#u32 } ∧
      (∀ k (hk : k < P),
        cs2.val[k]'(show k < cs2.length by omega) = cs.val[k]'(show k < cs.length by omega)) ∧
      cs2.val[P]'(show P < cs2.length by omega) = { tag := bit_machine.STEP_BACK, arg := n } ∧
      cs2.val[P + 1]'(show P + 1 < cs2.length by omega) = { tag := bit_machine.STEP_GOTO, arg := nd.left } := by
  intro r₀
  have hr_pos : 1 ≤ regs.read_len.val := by have := hst.read_len_eq; omega
  have hr_match : ReadFrameMatches cells r₀ s.activeReadFrame := hst.active_read
  obtain ⟨ab, c, hab_lt, _, hsp_prod, hab_eq, _⟩ := ty_split_prod_wf hwfTy hsrc_lt hsrc_eq
  obtain ⟨pad_l, pad_r, hsp_pads, hpl, _⟩ := sum_pads_wf hwfTy hab_lt hab_eq
  have htop : bit_machine.top rf regs.read_len = ok (core.result.Result.Ok r₀) :=
    top_ok hr_pos hst.read_len_le
  have hr_lt_end : r₀.cursor.val < r₀.«end».val := by
    have := hr_match.end_eq; rw [hnext, List.length_cons] at this; omega
  have hr_in_cells : r₀.cursor.val < 8 * cells.length := by
    have h1 : r₀.«end».val ≤ regs.cell_top.val := hst.read_end_le (regs.read_len.val - 1) (by omega)
    have h2 := hst.cell_top_le; omega
  have hbit_f : bitAt cells r₀.cursor.val = false := by
    have hcm := hr_match.cells_next
    have h0 := hcm 0 (by rw [hnext]; simp) false (by rw [hnext]; rfl)
    simpa only [Nat.add_zero] using h0
  have hget : bit_machine.get_bit cells r₀.cursor = ok (core.result.Result.Ok 0#u8) := by
    rw [get_bit_refines, if_pos hr_in_cells, hbit_f]; rfl
  have hfwd_len : 1 + Simplicity.Ty.padL A B ≤ s.activeReadFrame.nextData.length := by
    simp only [Simplicity.BitMachine.exec] at hfwd_abs
    split at hfwd_abs
    · assumption
    · cases hfwd_abs
  have hpad_u32 : pad_l.val + (1#u32).val ≤ U32.max := by
    have h1 := hr_match.end_eq
    have h2 := u32_val_le_max r₀.«end»
    change pad_l.val + 1 ≤ U32.max; omega
  obtain ⟨o, ho, ho_spec⟩ := u32_checked_add_spec pad_l 1#u32
  rw [if_pos hpad_u32] at ho_spec
  obtain ⟨n, rfl, hn_val⟩ := ho_spec
  change n.val = pad_l.val + 1 at hn_val
  have hn_eq : n.val = 1 + Simplicity.Ty.padL A B := by omega
  obtain ⟨rf1, cr1, hfwd, hst1, hrf1_len, hcr1_val, hrf1_old, hrf1_top⟩ :=
    fwd_refines_exec hst n (by rw [hn_eq]; exact hfwd_abs)
  obtain ⟨l1, idx0, hl1, hidx0, hp1⟩ :=
    push_ok (call_stack := cs) (regs := regs) bit_machine.STEP_BACK n (by omega) (by omega)
  let cs1 := cs.set idx0 { tag := bit_machine.STEP_BACK, arg := n }
  have hcs1_len : cs1.length = cs.length := Slice.set_length _ _ _
  obtain ⟨l2, idx1, hl2, hidx1, hp2⟩ :=
    push_ok (call_stack := cs1) (regs := { regs with stack_len := l1 }) bit_machine.STEP_GOTO nd.left
      (by dsimp only; rw [hcs1_len]; omega) (by dsimp only; omega)
  let cs2 := cs1.set idx1 { tag := bit_machine.STEP_GOTO, arg := nd.left }
  have hcs2_len : cs2.length = cs.length := by rw [Slice.set_length, hcs1_len]
  have hi0 : idx0.val = P := by rw [hidx0, hP_eq]
  have hi1 : idx1.val = P + 1 := by rw [hidx1]; dsimp only; omega
  have hnotle : ¬ (r₀.«end».val ≤ r₀.cursor.val) := by omega
  refine ⟨rf1, cs2, { regs with stack_len := l2 }, n, cr1, ?_,
    hst1.with_stack_len l2, hrf1_len, hcs2_len, hn_eq, rfl, rfl, rfl, by dsimp only; omega,
    hcr1_val, hrf1_old, hrf1_top, ?_, ?_, ?_⟩
  · unfold bit_machine.exec_case
    simp [hsp_prod, hsp_pads, htop, hnotle, hget, hne_ar, ho, hfwd, hp1, hp2, cs1, cs2]
  · intro k hk
    simp [cs2, cs1, Slice.set_val_eq, hi0, hi1, show P + 1 ≠ k by omega, show P ≠ k by omega]
  · simp [cs2, cs1, Slice.set_val_eq, hi0, hi1]
  · simp [cs2, Slice.set_val_eq, hi1]

private theorem exec_case_right_ok
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    (hwfTy : WfTyArena tys tmrs ty_len.val tyDenote)
    {cells : Slice Std.U8} {rf wf : Slice bit_machine.Frame}
    (cs : Slice bit_machine.CallStep) {regs : bit_machine.Regs}
    {s s₁ : Simplicity.BitMachine.RunState}
    (hst : RefinesState cells rf wf regs s)
    (nd : node.Node) {A B C : Simplicity.Ty}
    (hsrc_lt : nd.src_ty.val < ty_len.val)
    (hsrc_eq : tyDenote ⟨nd.src_ty.val, hsrc_lt⟩ = .prod (.sum A B) C)
    (hne_al : nd.op ≠ node.OP_ASSERTL)
    {rest : List Simplicity.BitMachine.Cell}
    (hnext : s.activeReadFrame.nextData = some true :: rest)
    (hfwd_abs : Simplicity.BitMachine.exec (.fwd (1 + Simplicity.Ty.padR A B)) s = .running s₁)
    {P : Nat} (hP_eq : regs.stack_len.val = P)
    (hcs_cap : P + 2 ≤ min cs.length U32.max) :
    let r₀ := rf.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf.length by have := hst.read_len_eq; have := hst.read_len_le; omega)
    ∃ rf1 cs2 regs2 n cr1,
      bit_machine.exec_case tys ty_len nd cells rf cs regs =
        ok (core.result.Result.Ok (), rf1, cs2, regs2) ∧
      RefinesState cells rf1 wf regs2 s₁ ∧
      ∃ (hrf1_len : rf1.length = rf.length) (hcs2_len : cs2.length = cs.length),
      n.val = 1 + Simplicity.Ty.padR A B ∧
      regs2.cell_top = regs.cell_top ∧
      regs2.read_len = regs.read_len ∧
      regs2.write_len = regs.write_len ∧
      regs2.stack_len.val = P + 2 ∧
      cr1.val = r₀.cursor.val + n.val ∧
      (∀ k (hk : k < regs.read_len.val - 1),
        rf1.val[k]'(show k < rf1.length by have := hst.read_len_le; omega) =
          rf.val[k]'(show k < rf.length by have := hst.read_len_le; omega)) ∧
      rf1.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf1.length by have := hst.read_len_eq; have := hst.read_len_le; omega) =
        { r₀ with cursor := cr1, _pad := 0#u32 } ∧
      (∀ k (hk : k < P),
        cs2.val[k]'(show k < cs2.length by omega) = cs.val[k]'(show k < cs.length by omega)) ∧
      cs2.val[P]'(show P < cs2.length by omega) = { tag := bit_machine.STEP_BACK, arg := n } ∧
      cs2.val[P + 1]'(show P + 1 < cs2.length by omega) = { tag := bit_machine.STEP_GOTO, arg := nd.right } := by
  intro r₀
  have hr_pos : 1 ≤ regs.read_len.val := by have := hst.read_len_eq; omega
  have hr_match : ReadFrameMatches cells r₀ s.activeReadFrame := hst.active_read
  obtain ⟨ab, c, hab_lt, _, hsp_prod, hab_eq, _⟩ := ty_split_prod_wf hwfTy hsrc_lt hsrc_eq
  obtain ⟨pad_l, pad_r, hsp_pads, _, hpr⟩ := sum_pads_wf hwfTy hab_lt hab_eq
  have htop : bit_machine.top rf regs.read_len = ok (core.result.Result.Ok r₀) :=
    top_ok hr_pos hst.read_len_le
  have hr_lt_end : r₀.cursor.val < r₀.«end».val := by
    have := hr_match.end_eq; rw [hnext, List.length_cons] at this; omega
  have hr_in_cells : r₀.cursor.val < 8 * cells.length := by
    have h1 : r₀.«end».val ≤ regs.cell_top.val := hst.read_end_le (regs.read_len.val - 1) (by omega)
    have h2 := hst.cell_top_le; omega
  have hbit_t : bitAt cells r₀.cursor.val = true := by
    have hcm := hr_match.cells_next
    have h0 := hcm 0 (by rw [hnext]; simp) true (by rw [hnext]; rfl)
    simpa only [Nat.add_zero] using h0
  have hget : bit_machine.get_bit cells r₀.cursor = ok (core.result.Result.Ok 1#u8) := by
    rw [get_bit_refines, if_pos hr_in_cells, hbit_t]; rfl
  have hfwd_len : 1 + Simplicity.Ty.padR A B ≤ s.activeReadFrame.nextData.length := by
    simp only [Simplicity.BitMachine.exec] at hfwd_abs
    split at hfwd_abs
    · assumption
    · cases hfwd_abs
  have hpad_u32 : pad_r.val + (1#u32).val ≤ U32.max := by
    have h1 := hr_match.end_eq
    have h2 := u32_val_le_max r₀.«end»
    change pad_r.val + 1 ≤ U32.max; omega
  obtain ⟨o, ho, ho_spec⟩ := u32_checked_add_spec pad_r 1#u32
  rw [if_pos hpad_u32] at ho_spec
  obtain ⟨n, rfl, hn_val⟩ := ho_spec
  change n.val = pad_r.val + 1 at hn_val
  have hn_eq : n.val = 1 + Simplicity.Ty.padR A B := by omega
  obtain ⟨rf1, cr1, hfwd, hst1, hrf1_len, hcr1_val, hrf1_old, hrf1_top⟩ :=
    fwd_refines_exec hst n (by rw [hn_eq]; exact hfwd_abs)
  obtain ⟨l1, idx0, hl1, hidx0, hp1⟩ :=
    push_ok (call_stack := cs) (regs := regs) bit_machine.STEP_BACK n (by omega) (by omega)
  let cs1 := cs.set idx0 { tag := bit_machine.STEP_BACK, arg := n }
  have hcs1_len : cs1.length = cs.length := Slice.set_length _ _ _
  obtain ⟨l2, idx1, hl2, hidx1, hp2⟩ :=
    push_ok (call_stack := cs1) (regs := { regs with stack_len := l1 }) bit_machine.STEP_GOTO nd.right
      (by dsimp only; rw [hcs1_len]; omega) (by dsimp only; omega)
  let cs2 := cs1.set idx1 { tag := bit_machine.STEP_GOTO, arg := nd.right }
  have hcs2_len : cs2.length = cs.length := by rw [Slice.set_length, hcs1_len]
  have hi0 : idx0.val = P := by rw [hidx0, hP_eq]
  have hi1 : idx1.val = P + 1 := by rw [hidx1]; dsimp only; omega
  have hnotle : ¬ (r₀.«end».val ≤ r₀.cursor.val) := by omega
  have h1ne0 : (1#u8 : Std.U8) ≠ 0#u8 := by decide
  refine ⟨rf1, cs2, { regs with stack_len := l2 }, n, cr1, ?_,
    hst1.with_stack_len l2, hrf1_len, hcs2_len, hn_eq, rfl, rfl, rfl, by dsimp only; omega,
    hcr1_val, hrf1_old, hrf1_top, ?_, ?_, ?_⟩
  · unfold bit_machine.exec_case
    simp [hsp_prod, hsp_pads, htop, hnotle, hget, h1ne0, hne_al, ho, hfwd, hp1, hp2, cs1, cs2]
  · intro k hk
    simp [cs2, cs1, Slice.set_val_eq, hi0, hi1, show P + 1 ≠ k by omega, show P ≠ k by omega]
  · simp [cs2, cs1, Slice.set_val_eq, hi0, hi1]
  · simp [cs2, Slice.set_val_eq, hi1]

private theorem exec_case_assertl_err
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    (hwfTy : WfTyArena tys tmrs ty_len.val tyDenote)
    {cells : Slice Std.U8} {rf wf : Slice bit_machine.Frame}
    {cs : Slice bit_machine.CallStep} {regs : bit_machine.Regs}
    {s : Simplicity.BitMachine.RunState}
    (hst : RefinesState cells rf wf regs s)
    (nd : node.Node) {A B C : Simplicity.Ty}
    (hsrc_lt : nd.src_ty.val < ty_len.val)
    (hsrc_eq : tyDenote ⟨nd.src_ty.val, hsrc_lt⟩ = .prod (.sum A B) C)
    (hop : nd.op = node.OP_ASSERTL)
    {rest : List Simplicity.BitMachine.Cell}
    (hnext : s.activeReadFrame.nextData = some true :: rest) :
    bit_machine.exec_case tys ty_len nd cells rf cs regs =
      ok (core.result.Result.Err bit_machine.ExecError.AssertFailed, rf, cs, regs) := by
  have hr_pos : 1 ≤ regs.read_len.val := by have := hst.read_len_eq; omega
  have hr_lt : regs.read_len.val - 1 < rf.length := by have := hst.read_len_le; omega
  let r₀ := rf.val[regs.read_len.val - 1]'hr_lt
  have hr_match : ReadFrameMatches cells r₀ s.activeReadFrame := hst.active_read
  obtain ⟨ab, c, hab_lt, _, hsp_prod, hab_eq, _⟩ := ty_split_prod_wf hwfTy hsrc_lt hsrc_eq
  obtain ⟨pad_l, pad_r, hsp_pads, _, _⟩ := sum_pads_wf hwfTy hab_lt hab_eq
  have htop : bit_machine.top rf regs.read_len = ok (core.result.Result.Ok r₀) :=
    top_ok hr_pos hst.read_len_le
  have hr_lt_end : r₀.cursor.val < r₀.«end».val := by
    have := hr_match.end_eq; rw [hnext, List.length_cons] at this; omega
  have hr_in_cells : r₀.cursor.val < 8 * cells.length := by
    have h1 : r₀.«end».val ≤ regs.cell_top.val := hst.read_end_le (regs.read_len.val - 1) (by omega)
    have h2 := hst.cell_top_le; omega
  have hbit_t : bitAt cells r₀.cursor.val = true := by
    have hcm := hr_match.cells_next
    have h0 := hcm 0 (by rw [hnext]; simp) true (by rw [hnext]; rfl)
    simpa only [Nat.add_zero] using h0
  have hget : bit_machine.get_bit cells r₀.cursor = ok (core.result.Result.Ok 1#u8) := by
    rw [get_bit_refines, if_pos hr_in_cells, hbit_t]; rfl
  have hnotle : ¬ (r₀.«end».val ≤ r₀.cursor.val) := by omega
  have h1ne0 : (1#u8 : Std.U8) ≠ 0#u8 := by decide
  unfold bit_machine.exec_case
  simp [hsp_prod, hsp_pads, htop, hnotle, hget, h1ne0, hop]

private theorem exec_case_assertr_err
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    (hwfTy : WfTyArena tys tmrs ty_len.val tyDenote)
    {cells : Slice Std.U8} {rf wf : Slice bit_machine.Frame}
    {cs : Slice bit_machine.CallStep} {regs : bit_machine.Regs}
    {s : Simplicity.BitMachine.RunState}
    (hst : RefinesState cells rf wf regs s)
    (nd : node.Node) {A B C : Simplicity.Ty}
    (hsrc_lt : nd.src_ty.val < ty_len.val)
    (hsrc_eq : tyDenote ⟨nd.src_ty.val, hsrc_lt⟩ = .prod (.sum A B) C)
    (hop : nd.op = node.OP_ASSERTR)
    {rest : List Simplicity.BitMachine.Cell}
    (hnext : s.activeReadFrame.nextData = some false :: rest) :
    bit_machine.exec_case tys ty_len nd cells rf cs regs =
      ok (core.result.Result.Err bit_machine.ExecError.AssertFailed, rf, cs, regs) := by
  have hr_pos : 1 ≤ regs.read_len.val := by have := hst.read_len_eq; omega
  have hr_lt : regs.read_len.val - 1 < rf.length := by have := hst.read_len_le; omega
  let r₀ := rf.val[regs.read_len.val - 1]'hr_lt
  have hr_match : ReadFrameMatches cells r₀ s.activeReadFrame := hst.active_read
  obtain ⟨ab, c, hab_lt, _, hsp_prod, hab_eq, _⟩ := ty_split_prod_wf hwfTy hsrc_lt hsrc_eq
  obtain ⟨pad_l, pad_r, hsp_pads, _, _⟩ := sum_pads_wf hwfTy hab_lt hab_eq
  have htop : bit_machine.top rf regs.read_len = ok (core.result.Result.Ok r₀) :=
    top_ok hr_pos hst.read_len_le
  have hr_lt_end : r₀.cursor.val < r₀.«end».val := by
    have := hr_match.end_eq; rw [hnext, List.length_cons] at this; omega
  have hr_in_cells : r₀.cursor.val < 8 * cells.length := by
    have h1 : r₀.«end».val ≤ regs.cell_top.val := hst.read_end_le (regs.read_len.val - 1) (by omega)
    have h2 := hst.cell_top_le; omega
  have hbit_f : bitAt cells r₀.cursor.val = false := by
    have hcm := hr_match.cells_next
    have h0 := hcm 0 (by rw [hnext]; simp) false (by rw [hnext]; rfl)
    simpa only [Nat.add_zero] using h0
  have hget : bit_machine.get_bit cells r₀.cursor = ok (core.result.Result.Ok 0#u8) := by
    rw [get_bit_refines, if_pos hr_in_cells, hbit_f]; rfl
  have hnotle : ¬ (r₀.«end».val ≤ r₀.cursor.val) := by omega
  unfold bit_machine.exec_case
  simp [hsp_prod, hsp_pads, htop, hnotle, hget, hop]

private theorem exec_case_left_branch_refines
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {witness_bits word_bits cells : Slice Std.U8}
    {rf wf : Slice bit_machine.Frame} (cs : Slice bit_machine.CallStep)
    {regs : bit_machine.Regs} (rem : Std.U32)
    {s : Simplicity.BitMachine.RunState}
    (hwfTy : WfTyArena tys tmrs ty_len.val tyDenote)
    (hst : RefinesState cells rf wf regs s)
    (nd : node.Node) {A B C : Simplicity.Ty}
    (hsrc_lt : nd.src_ty.val < ty_len.val)
    (hsrc_eq : tyDenote ⟨nd.src_ty.val, hsrc_lt⟩ = .prod (.sum A B) C)
    (hne_ar : nd.op ≠ node.OP_ASSERTR)
    {rest : List Simplicity.BitMachine.Cell}
    (hnext : s.activeReadFrame.nextData = some false :: rest)
    {P steps childSteps : Nat}
    (hst_len : regs.stack_len.val = P + 1)
    (hP_lt : P < cs.length)
    (hcs_cap : P + 2 ≤ min cs.length U32.max)
    (hsteps : 2 + childSteps ≤ steps)
    (hfuel : 2 + childSteps ≤ rem.val)
    (iP : Std.U32) (hiP : iP.val = P)
    (hstep_case : bit_machine.exec_step tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hP_lt) =
        (do let (r1, rf1, cs1, regs1) ← bit_machine.exec_case tys ty_len nd cells rf cs { regs with stack_len := iP }
            ok (r1, cells, rf1, wf, cs1, regs1)))
    {p : Simplicity.BitMachine.Program}
    (hno_crash : Simplicity.BitMachine.exec (Simplicity.BitMachine.bump (1 + Simplicity.Ty.padL A B) p) s ≠ .crashed)
    (hchild : ∀ (rf1 : Slice bit_machine.Frame) (cs2 : Slice bit_machine.CallStep)
        (regs2 : bit_machine.Regs) (rem1 : Std.U32) (s₁ : Simplicity.BitMachine.RunState)
        (hst1 : RefinesState cells rf1 wf regs2 s₁),
      rf1.length = rf.length →
      (hcs2_len : cs2.length = cs.length) →
      regs2.cell_top = regs.cell_top →
      regs2.read_len = regs.read_len →
      regs2.write_len = regs.write_len →
      regs2.stack_len.val = P + 2 →
      rem1.val = rem.val - 1 →
      (∀ (hP1 : P + 1 < cs2.length), cs2.val[P + 1]'hP1 = { tag := bit_machine.STEP_GOTO, arg := nd.left }) →
      Simplicity.BitMachine.exec p s₁ ≠ .crashed →
      LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
        cells rf1 wf cs2 regs2 rem1 s₁ hst1 (P + 1) childSteps (by omega)
        (Simplicity.BitMachine.exec p s₁)) :
    LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs regs rem s hst P steps (by omega)
      (Simplicity.BitMachine.exec (Simplicity.BitMachine.bump (1 + Simplicity.Ty.padL A B) p) s) := by
  cases hfwd_abs : Simplicity.BitMachine.exec (.fwd (1 + Simplicity.Ty.padL A B)) s with
  | crashed =>
    exfalso; apply hno_crash
    rw [Simplicity.BitMachine.bump, exec_seq_assoc, exec_seq_crashed_eq hfwd_abs]
  | aborted =>
    simp only [Simplicity.BitMachine.exec] at hfwd_abs; split at hfwd_abs <;> cases hfwd_abs
  | running s₁ =>
    have hstP : RefinesState cells rf wf { regs with stack_len := iP } s := hst.with_stack_len iP
    obtain ⟨rf1, cs2, regs2, n, cr1, hcase, hst1, hrf1_len, hcs2_len, hn_eq,
      hct1, hrl1, hwl1, hsl1, hcr1, hrf1_old, hrf1_top, hcs2_pref, hcs2_back, hcs2_goto⟩ :=
      exec_case_left_ok hwfTy cs hstP nd hsrc_lt hsrc_eq hne_ar hnext hfwd_abs hiP hcs_cap
    dsimp only at hct1 hrl1 hwl1 hcr1 hrf1_old hrf1_top
    have hstep : bit_machine.exec_step tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hP_lt) =
        ok (core.result.Result.Ok (), cells, rf1, wf, cs2, regs2) := by
      rw [hstep_case, hcase, bind_tc_ok]; rfl
    obtain ⟨rem1, hrem1_val, hloop1⟩ := exec_into_loop_step_ok rem hst_len hP_lt (by omega) iP hiP hstep
    rw [← hn_eq] at hno_crash ⊢
    refine exec_bump_tail (childSteps := childSteps) hst hst1 (by omega) hcs2_len (by omega) hcs2_pref hcs2_back
      hrf1_len hct1 hrl1 hwl1 hrem1_val hsteps hfuel
      hrf1_old cr1 hcr1 hrf1_top hloop1 (by rw [hn_eq]; exact hfwd_abs) hno_crash ?_
    intro hnc_child
    exact hchild rf1 cs2 regs2 rem1 s₁ hst1 hrf1_len hcs2_len hct1 hrl1 hwl1 hsl1 hrem1_val
      (fun _ => hcs2_goto) hnc_child

private theorem exec_case_right_branch_refines
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {witness_bits word_bits cells : Slice Std.U8}
    {rf wf : Slice bit_machine.Frame} (cs : Slice bit_machine.CallStep)
    {regs : bit_machine.Regs} (rem : Std.U32)
    {s : Simplicity.BitMachine.RunState}
    (hwfTy : WfTyArena tys tmrs ty_len.val tyDenote)
    (hst : RefinesState cells rf wf regs s)
    (nd : node.Node) {A B C : Simplicity.Ty}
    (hsrc_lt : nd.src_ty.val < ty_len.val)
    (hsrc_eq : tyDenote ⟨nd.src_ty.val, hsrc_lt⟩ = .prod (.sum A B) C)
    (hne_al : nd.op ≠ node.OP_ASSERTL)
    {rest : List Simplicity.BitMachine.Cell}
    (hnext : s.activeReadFrame.nextData = some true :: rest)
    {P steps childSteps : Nat}
    (hst_len : regs.stack_len.val = P + 1)
    (hP_lt : P < cs.length)
    (hcs_cap : P + 2 ≤ min cs.length U32.max)
    (hsteps : 2 + childSteps ≤ steps)
    (hfuel : 2 + childSteps ≤ rem.val)
    (iP : Std.U32) (hiP : iP.val = P)
    (hstep_case : bit_machine.exec_step tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hP_lt) =
        (do let (r1, rf1, cs1, regs1) ← bit_machine.exec_case tys ty_len nd cells rf cs { regs with stack_len := iP }
            ok (r1, cells, rf1, wf, cs1, regs1)))
    {p : Simplicity.BitMachine.Program}
    (hno_crash : Simplicity.BitMachine.exec (Simplicity.BitMachine.bump (1 + Simplicity.Ty.padR A B) p) s ≠ .crashed)
    (hchild : ∀ (rf1 : Slice bit_machine.Frame) (cs2 : Slice bit_machine.CallStep)
        (regs2 : bit_machine.Regs) (rem1 : Std.U32) (s₁ : Simplicity.BitMachine.RunState)
        (hst1 : RefinesState cells rf1 wf regs2 s₁),
      rf1.length = rf.length →
      (hcs2_len : cs2.length = cs.length) →
      regs2.cell_top = regs.cell_top →
      regs2.read_len = regs.read_len →
      regs2.write_len = regs.write_len →
      regs2.stack_len.val = P + 2 →
      rem1.val = rem.val - 1 →
      (∀ (hP1 : P + 1 < cs2.length), cs2.val[P + 1]'hP1 = { tag := bit_machine.STEP_GOTO, arg := nd.right }) →
      Simplicity.BitMachine.exec p s₁ ≠ .crashed →
      LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
        cells rf1 wf cs2 regs2 rem1 s₁ hst1 (P + 1) childSteps (by omega)
        (Simplicity.BitMachine.exec p s₁)) :
    LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs regs rem s hst P steps (by omega)
      (Simplicity.BitMachine.exec (Simplicity.BitMachine.bump (1 + Simplicity.Ty.padR A B) p) s) := by
  cases hfwd_abs : Simplicity.BitMachine.exec (.fwd (1 + Simplicity.Ty.padR A B)) s with
  | crashed =>
    exfalso; apply hno_crash
    rw [Simplicity.BitMachine.bump, exec_seq_assoc, exec_seq_crashed_eq hfwd_abs]
  | aborted =>
    simp only [Simplicity.BitMachine.exec] at hfwd_abs; split at hfwd_abs <;> cases hfwd_abs
  | running s₁ =>
    have hstP : RefinesState cells rf wf { regs with stack_len := iP } s := hst.with_stack_len iP
    obtain ⟨rf1, cs2, regs2, n, cr1, hcase, hst1, hrf1_len, hcs2_len, hn_eq,
      hct1, hrl1, hwl1, hsl1, hcr1, hrf1_old, hrf1_top, hcs2_pref, hcs2_back, hcs2_goto⟩ :=
      exec_case_right_ok hwfTy cs hstP nd hsrc_lt hsrc_eq hne_al hnext hfwd_abs hiP hcs_cap
    dsimp only at hct1 hrl1 hwl1 hcr1 hrf1_old hrf1_top
    have hstep : bit_machine.exec_step tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hP_lt) =
        ok (core.result.Result.Ok (), cells, rf1, wf, cs2, regs2) := by
      rw [hstep_case, hcase, bind_tc_ok]; rfl
    obtain ⟨rem1, hrem1_val, hloop1⟩ := exec_into_loop_step_ok rem hst_len hP_lt (by omega) iP hiP hstep
    rw [← hn_eq] at hno_crash ⊢
    refine exec_bump_tail (childSteps := childSteps) hst hst1 (by omega) hcs2_len (by omega) hcs2_pref hcs2_back
      hrf1_len hct1 hrl1 hwl1 hrem1_val hsteps hfuel
      hrf1_old cr1 hcr1 hrf1_top hloop1 (by rw [hn_eq]; exact hfwd_abs) hno_crash ?_
    intro hnc_child
    exact hchild rf1 cs2 regs2 rem1 s₁ hst1 hrf1_len hcs2_len hct1 hrl1 hwl1 hsl1 hrem1_val
      (fun _ => hcs2_goto) hnc_child

/-! #### Standalone compositional combinator helpers (`pair`, `comp`, `disconnect`) -/

private theorem exec_pair_refines
    {tys : Slice types.TyEntry} {ty_len : Std.Usize}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {witness_bits word_bits cells : Slice Std.U8}
    {rf wf : Slice bit_machine.Frame} {cs cs2 : Slice bit_machine.CallStep}
    {regs regs2 : bit_machine.Regs} {rem rem1 : Std.U32}
    {s : Simplicity.BitMachine.RunState}
    (hst : RefinesState cells rf wf regs s)
    (nd : node.Node)
    {p1 p2 : Simplicity.BitMachine.Program}
    {P steps1 steps2 : Nat}
    (hP_le : P ≤ cs.length)
    (hcs2_len : cs2.length = cs.length)
    (hct2 : regs2.cell_top = regs.cell_top)
    (hrl2 : regs2.read_len = regs.read_len)
    (hwl2 : regs2.write_len = regs.write_len)
    (hsl2 : regs2.stack_len.val = P + 2)
    (hP1_lt : P + 1 < cs2.length)
    (hcs2_pref : ∀ k (hk : k < P),
      cs2.val[k]'(show k < cs2.length by omega) = cs.val[k]'(show k < cs.length by omega))
    (hcs2_0 : cs2.val[P]'(show P < cs2.length by omega) = { tag := bit_machine.STEP_GOTO, arg := nd.right })
    (hrem1_val : rem1.val = rem.val - 1)
    (hfuel : 1 + steps1 + steps2 ≤ rem.val)
    (hloop1 :
      bit_machine.exec_into_loop tys ty_len nodes roots node_len witness_bits word_bits
          cells rf wf cs regs rem =
        bit_machine.exec_into_loop tys ty_len nodes roots node_len witness_bits word_bits
          cells rf wf cs2 regs2 rem1)
    (hst2 : RefinesState cells rf wf regs2 s)
    (hno_crash : Simplicity.BitMachine.exec (.seq p1 p2) s ≠ .crashed)
    (hchild1 :
      Simplicity.BitMachine.exec p1 s ≠ .crashed →
      LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs2 regs2 rem1 s hst2 (P + 1) steps1 (by omega)
        (Simplicity.BitMachine.exec p1 s))
    (hchild2 : ∀ (cells1 : Slice Std.U8) (rf1 wf1 : Slice bit_machine.Frame)
        (cs_s : Slice bit_machine.CallStep) (regs_s : bit_machine.Regs) (rem_s : Std.U32)
        (s₁ : Simplicity.BitMachine.RunState)
        (hst_s : RefinesState cells1 rf1 wf1 regs_s s₁),
      cells1.length = cells.length →
      rf1.length = rf.length →
      wf1.length = wf.length →
      (hcs_s_len : cs_s.length = cs.length) →
      regs_s.cell_top = regs.cell_top →
      regs_s.read_len = regs.read_len →
      regs_s.write_len = regs.write_len →
      regs_s.stack_len.val = P + 1 →
      steps2 ≤ rem_s.val →
      (∀ (hP_s : P < cs_s.length), cs_s.val[P]'hP_s = { tag := bit_machine.STEP_GOTO, arg := nd.right }) →
      Simplicity.BitMachine.exec p2 s₁ ≠ .crashed →
      LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
        cells1 rf1 wf1 cs_s regs_s rem_s s₁ hst_s P steps2 (by omega)
        (Simplicity.BitMachine.exec p2 s₁)) :
    LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs regs rem s hst P (1 + steps1 + steps2) hP_le
      (Simplicity.BitMachine.exec (.seq p1 p2) s) := by
  cases hs_res : Simplicity.BitMachine.exec p1 s with
  | crashed =>
    exfalso; apply hno_crash; exact exec_seq_crashed_eq hs_res
  | aborted =>
    have hih_s := hchild1 (by rw [hs_res]; intro h; cases h)
    rw [hs_res] at hih_s
    rw [exec_seq_aborted_eq hs_res]
    simp only [LoopRefinesOutcome] at hih_s ⊢
    obtain ⟨c', rf', wf', cs', rg', err, hl, he⟩ := hih_s
    exact ⟨c', rf', wf', cs', rg', err, hloop1.trans hl, he⟩
  | running s₁ =>
    have hih_s := hchild1 (by rw [hs_res]; intro h; cases h)
    rw [hs_res] at hih_s
    rw [exec_seq_running_eq hs_res] at hno_crash ⊢
    simp only [LoopRefinesOutcome] at hih_s
    obtain ⟨cells1, rf1, wf1, cs_s, regs_s, rem_s, cw1, hloop2, hst_s, hclen1,
      hrf1_len, hwf1_len, hcs_s_len, hct_s, hrl_s, hwl_s, hsl_s, hrem_s_ge, hrem_s_le,
      hrf1_eq, hwf1_old, hwf1_top, hcw1_ge, hcs_s_eq, hpres1⟩ := hih_s
    have htop_t : ∀ (hP_s : P < cs_s.length),
        cs_s.val[P]'hP_s = { tag := bit_machine.STEP_GOTO, arg := nd.right } := by
      intro hP_s
      rw [hcs_s_eq P (by omega)]
      exact hcs2_0
    have hih_t := hchild2 cells1 rf1 wf1 cs_s regs_s rem_s s₁ hst_s hclen1 hrf1_len hwf1_len
      (by omega) (by rw [hct_s, hct2]) (by rw [hrl_s, hrl2]) (by rw [hwl_s, hwl2])
      hsl_s (by omega) htop_t hno_crash
    cases ht_res : Simplicity.BitMachine.exec p2 s₁ with
    | crashed => exact False.elim (hno_crash ht_res)
    | aborted =>
      rw [ht_res] at hih_t
      simp only [LoopRefinesOutcome] at hih_t ⊢
      obtain ⟨c', rf', wf', cs', rg', err, hl, he⟩ := hih_t
      exact ⟨c', rf', wf', cs', rg', err, hloop1.trans (hloop2.trans hl), he⟩
    | running s₂ =>
      rw [ht_res] at hih_t
      simp only [LoopRefinesOutcome] at hih_t ⊢
      obtain ⟨cells2, rf2, wf2, cs_t, regs_t, rem_t, cw2, hloop3, hst_t, hclen2,
        hrf2_len, hwf2_len, hcs_t_len, hct_t, hrl_t, hwl_t, hsl_t, hrem_t_ge, hrem_t_le,
        hrf2_eq, hwf2_old, hwf2_top, hcw2_ge, hcs_t_eq, hpres2⟩ := hih_t
      have hw_idx : regs_s.write_len.val - 1 = regs.write_len.val - 1 := by rw [hwl_s, hwl2]
      have htop1 : wf1.val[regs_s.write_len.val - 1]'(show regs_s.write_len.val - 1 < wf1.length by
          have := hst_s.write_len_eq; have := hst_s.write_len_le; omega) =
          { (wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by
            have := hst.write_len_eq; have := hst.write_len_le; omega))
            with cursor := cw1, _pad := 0#u32 } := by
        have h := hwf1_top
        simpa only [hwl2, hw_idx] using h
      have hcw1_ge' :
          (wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by
            have := hst.write_len_eq; have := hst.write_len_le; omega)).cursor.val ≤ cw1.val := by
        simpa only [hwl2] using hcw1_ge
      have hcw2_ge' : cw1.val ≤ cw2.val := by
        have h := hcw2_ge; rw [htop1] at h; exact h
      refine ⟨cells2, rf2, wf2, cs_t, regs_t, rem_t, cw2,
        hloop1.trans (hloop2.trans hloop3), hst_t, by omega,
        by omega, by omega, by omega,
        by rw [hct_t, hct_s, hct2], by rw [hrl_t, hrl_s, hrl2], by rw [hwl_t, hwl_s, hwl2],
        hsl_t, by omega, by omega, ?_, ?_, ?_, by omega, ?_, ?_⟩
      · intro k hk
        rw [hrf2_eq k (by rw [hrl_s, hrl2]; exact hk), hrf1_eq k (by rw [hrl2]; exact hk)]
      · intro k hk
        rw [hwf2_old k (by rw [hwl_s, hwl2]; exact hk), hwf1_old k (by rw [hwl2]; exact hk)]
      · have h := hwf2_top
        rw [htop1, frame_with_cursor_comp] at h
        simpa only [hw_idx] using h
      · intro k hk
        rw [hcs_t_eq k hk, hcs_s_eq k (by omega), hcs2_pref k hk]
      · intro q hq1 hq2
        have h2 : bitAt cells2 q = bitAt cells1 q := by
          apply hpres2 q (by rw [hct_s, hct2]; exact hq1)
          rw [htop1]; dsimp only; omega
        have h1 : bitAt cells1 q = bitAt cells q :=
          hpres1 q (by rw [hct2]; exact hq1) (by simpa only [hwl2] using show ¬ (_ ≤ q ∧ q < cw1.val) by omega)
        rw [h2, h1]

private theorem exec_comp_refines
    {tys : Slice types.TyEntry} {ty_len : Std.Usize}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {witness_bits word_bits cells : Slice Std.U8}
    {rf wf wf1 : Slice bit_machine.Frame} {cs cs1 : Slice bit_machine.CallStep}
    {regs regs1 : bit_machine.Regs} {rem rem1 e : Std.U32}
    {s : Simplicity.BitMachine.RunState}
    (hst : RefinesState cells rf wf regs s)
    (nd : node.Node) (B_sz : Nat)
    {p1 p2 : Simplicity.BitMachine.Program}
    {P steps1 steps2 : Nat}
    (hP_le : P ≤ cs.length)
    (hframes_cap : Simplicity.BitMachine.runStateFrames s + 1 ≤ min (min rf.length wf.length) U32.max)
    (hst1 : RefinesState cells rf wf1 regs1
      ⟨s.inactiveReadFrames, s.activeReadFrame,
       Simplicity.BitMachine.newWriteFrame B_sz,
       s.activeWriteFrame :: s.inactiveWriteFrames⟩)
    (hwf1_len : wf1.length = wf.length)
    (hcs1_len : cs1.length = cs.length)
    (he_val : e.val = regs.cell_top.val + B_sz)
    (hct1 : regs1.cell_top = e)
    (hrl1 : regs1.read_len = regs.read_len)
    (hwl1 : regs1.write_len.val = regs.write_len.val + 1)
    (hsl1 : regs1.stack_len.val = P + 4)
    (hwf1_old : ∀ k (hk : k < regs.write_len.val),
      wf1.val[k]'(show k < wf1.length by have := hst.write_len_le; omega) =
        wf.val[k]'(show k < wf.length by have := hst.write_len_le; omega))
    (hwf1_new : wf1.val[regs.write_len.val]'(show regs.write_len.val < wf1.length by
        have := hst.frames_eq; have := hst.read_len_eq; omega) =
      { start := regs.cell_top, cursor := regs.cell_top, «end» := e, _pad := 0#u32 })
    (hP3_lt : P + 3 < cs1.length)
    (hcs1_pref : ∀ k (hk : k < P),
      cs1.val[k]'(show k < cs1.length by omega) = cs.val[k]'(show k < cs.length by omega))
    (hcs1_0 : cs1.val[P]'(show P < cs1.length by omega) = { tag := bit_machine.STEP_DROP_FRAME, arg := 0#u32 })
    (hcs1_1 : cs1.val[P + 1]'(show P + 1 < cs1.length by omega) = { tag := bit_machine.STEP_GOTO, arg := nd.right })
    (hcs1_2 : cs1.val[P + 2]'(show P + 2 < cs1.length by omega) = { tag := bit_machine.STEP_MOVE_FRAME, arg := 0#u32 })
    (hrem1_val : rem1.val = rem.val - 1)
    (hfuel : 3 + steps1 + steps2 ≤ rem.val)
    (hloop1 :
      bit_machine.exec_into_loop tys ty_len nodes roots node_len witness_bits word_bits
          cells rf wf cs regs rem =
        bit_machine.exec_into_loop tys ty_len nodes roots node_len witness_bits word_bits
          cells rf wf1 cs1 regs1 rem1)
    (hno_crash :
      Simplicity.BitMachine.exec
        (Simplicity.BitMachine.Program.seq
          (Simplicity.BitMachine.Program.seq
            (Simplicity.BitMachine.Program.seq
              (Simplicity.BitMachine.Program.seq (.newFrame B_sz) p1)
              .moveFrame)
            p2)
          .dropFrame) s ≠ .crashed)
    (hchild1 :
      Simplicity.BitMachine.exec p1
          ⟨s.inactiveReadFrames, s.activeReadFrame,
           Simplicity.BitMachine.newWriteFrame B_sz,
           s.activeWriteFrame :: s.inactiveWriteFrames⟩ ≠ .crashed →
      LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf1 cs1 regs1 rem1
        ⟨s.inactiveReadFrames, s.activeReadFrame,
         Simplicity.BitMachine.newWriteFrame B_sz,
         s.activeWriteFrame :: s.inactiveWriteFrames⟩ hst1 (P + 3) steps1 (by omega)
        (Simplicity.BitMachine.exec p1
          ⟨s.inactiveReadFrames, s.activeReadFrame,
           Simplicity.BitMachine.newWriteFrame B_sz,
           s.activeWriteFrame :: s.inactiveWriteFrames⟩))
    (hchild2 : ∀ (cells2 : Slice Std.U8) (rf3 wf2 : Slice bit_machine.Frame)
        (cs2 : Slice bit_machine.CallStep) (regs3 : bit_machine.Regs) (rem3 : Std.U32)
        (s₃ : Simplicity.BitMachine.RunState)
        (hst3 : RefinesState cells2 rf3 wf2 regs3 s₃),
      cells2.length = cells.length →
      rf3.length = rf.length →
      wf2.length = wf.length →
      (hcs2_len : cs2.length = cs.length) →
      regs3.cell_top = e →
      regs3.read_len.val = regs.read_len.val + 1 →
      regs3.write_len.val = regs.write_len.val →
      regs3.stack_len.val = P + 2 →
      1 + steps2 ≤ rem3.val →
      (∀ (hP1 : P + 1 < cs2.length), cs2.val[P + 1]'hP1 = { tag := bit_machine.STEP_GOTO, arg := nd.right }) →
      Simplicity.BitMachine.exec p2 s₃ ≠ .crashed →
      LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
        cells2 rf3 wf2 cs2 regs3 rem3 s₃ hst3 (P + 1) steps2 (by omega)
        (Simplicity.BitMachine.exec p2 s₃)) :
    LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs regs rem s hst P (3 + steps1 + steps2) hP_le
      (Simplicity.BitMachine.exec
        (Simplicity.BitMachine.Program.seq
          (Simplicity.BitMachine.Program.seq
            (Simplicity.BitMachine.Program.seq
              (Simplicity.BitMachine.Program.seq (.newFrame B_sz) p1)
              .moveFrame)
            p2)
          .dropFrame) s) := by
  set s₁ : Simplicity.BitMachine.RunState :=
    ⟨s.inactiveReadFrames, s.activeReadFrame, Simplicity.BitMachine.newWriteFrame B_sz,
     s.activeWriteFrame :: s.inactiveWriteFrames⟩
  have hnf_abs : Simplicity.BitMachine.exec (.newFrame B_sz) s = .running s₁ := rfl
  repeat rw [exec_seq_assoc] at hno_crash ⊢
  rw [exec_seq_running_eq hnf_abs] at hno_crash ⊢
  cases hs_res : Simplicity.BitMachine.exec p1 s₁ with
  | crashed =>
    exfalso; apply hno_crash; exact exec_seq_crashed_eq hs_res
  | aborted =>
    have hih_s := hchild1 (by rw [hs_res]; intro h; cases h)
    rw [hs_res] at hih_s
    rw [exec_seq_aborted_eq hs_res]
    simp only [LoopRefinesOutcome] at hih_s ⊢
    obtain ⟨c', rf', wf', cs', rg', err, hl, he⟩ := hih_s
    exact ⟨c', rf', wf', cs', rg', err, hloop1.trans hl, he⟩
  | running s₂ =>
    have hih_s := hchild1 (by rw [hs_res]; intro h; cases h)
    rw [hs_res] at hih_s
    rw [exec_seq_running_eq hs_res] at hno_crash ⊢
    simp only [LoopRefinesOutcome] at hih_s
    obtain ⟨cells2, rf2, wf2, cs2, regs2, rem2, cw_s, hloop2, hst2, hclen2,
      hrf2_len, hwf2_len, hcs2_len, hct2, hrl2, hwl2, hsl2, hrem2_ge, hrem2_le,
      hrf2_eq, hwf2_old, hwf2_top, _, hcs2_eq, hpres2⟩ := hih_s
    cases hmv_abs : Simplicity.BitMachine.exec .moveFrame s₂ with
    | crashed =>
      exfalso; apply hno_crash; exact exec_seq_crashed_eq hmv_abs
    | aborted =>
      simp only [Simplicity.BitMachine.exec] at hmv_abs
      rcases s₂ with ⟨_, _, ⟨_, we⟩, iwf⟩
      cases we <;> [cases iwf <;> cases hmv_abs; cases hmv_abs]
    | running s₃ =>
      rw [exec_seq_running_eq hmv_abs] at hno_crash ⊢
      have hfr_eq := hst.frames_eq
      have hw_pos : 1 ≤ regs.write_len.val := by have := hst.write_len_eq; omega
      have hP2_lt2 : P + 2 < cs2.length := by omega
      have hcs2_mv : cs2.val[P + 2]'hP2_lt2 = { tag := bit_machine.STEP_MOVE_FRAME, arg := 0#u32 } := by
        rw [hcs2_eq (P + 2) (by omega)]; exact hcs1_2
      obtain ⟨rf3, regs3, rem3, hloop3, hst3, hrf3_len, hct3, hrl3, hwl3, hsl3, hrem3_val,
        hrf3_old, hrf3_new⟩ :=
        exec_into_loop_step_move_frame tys ty_len nodes roots node_len witness_bits word_bits
          rem2 hst2
          (by rw [hrl2, hrl1, hrf2_len]; omega) (by rw [hrl2, hrl1]; omega)
          hsl2 hP2_lt2 (by omega) hcs2_mv hmv_abs
      have hcs2_t : ∀ (hP1 : P + 1 < cs2.length),
          cs2.val[P + 1]'hP1 = { tag := bit_machine.STEP_GOTO, arg := nd.right } := by
        intro hP1
        rw [hcs2_eq (P + 1) (by omega)]; exact hcs1_1
      cases ht_res : Simplicity.BitMachine.exec p2 s₃ with
      | crashed =>
        exfalso; apply hno_crash; exact exec_seq_crashed_eq ht_res
      | aborted =>
        have hih_t := hchild2 cells2 rf3 wf2 cs2 regs3 rem3 s₃ hst3 hclen2 (by omega) (by omega)
          (by omega) (by rw [hct3, hct2, hct1]) (by rw [hrl3, hrl2, hrl1]) (by rw [hwl3, hwl2]; omega)
          hsl3 (by omega) hcs2_t (by rw [ht_res]; intro h; cases h)
        rw [ht_res] at hih_t
        rw [exec_seq_aborted_eq ht_res]
        simp only [LoopRefinesOutcome] at hih_t ⊢
        obtain ⟨c', rf', wf', cs', rg', err, hl, he⟩ := hih_t
        exact ⟨c', rf', wf', cs', rg', err, hloop1.trans (hloop2.trans (hloop3.trans hl)), he⟩
      | running s₄ =>
        have hih_t := hchild2 cells2 rf3 wf2 cs2 regs3 rem3 s₃ hst3 hclen2 (by omega) (by omega)
          (by omega) (by rw [hct3, hct2, hct1]) (by rw [hrl3, hrl2, hrl1]) (by rw [hwl3, hwl2]; omega)
          hsl3 (by omega) hcs2_t (by rw [ht_res]; intro h; cases h)
        rw [ht_res] at hih_t
        rw [exec_seq_running_eq ht_res] at hno_crash ⊢
        simp only [LoopRefinesOutcome] at hih_t
        obtain ⟨cells4, rf4, wf4, cs4, regs4, rem4, cw_t, hloop4, hst4, hclen4,
          hrf4_len, hwf4_len, hcs4_len, hct4, hrl4, hwl4, hsl4, hrem4_ge, hrem4_le,
          hrf4_eq, hwf4_old, hwf4_top, hcw_t_ge, hcs4_eq, hpres4⟩ := hih_t
        cases hdrop_abs : Simplicity.BitMachine.exec .dropFrame s₄ with
        | crashed => exact False.elim (hno_crash hdrop_abs)
        | aborted =>
          simp only [Simplicity.BitMachine.exec] at hdrop_abs
          rcases s₄ with ⟨irf, _, _, _⟩; cases irf <;> cases hdrop_abs
        | running s₅ =>
          have hrl1_v : regs1.read_len.val = regs.read_len.val := congrArg UScalar.val hrl1
          have hrl2_v : regs2.read_len.val = regs1.read_len.val := congrArg UScalar.val hrl2
          have hwl2_v : regs2.write_len.val = regs1.write_len.val := congrArg UScalar.val hwl2
          have hrl4_v : regs4.read_len.val = regs3.read_len.val := congrArg UScalar.val hrl4
          have hwl4_v : regs4.write_len.val = regs3.write_len.val := congrArg UScalar.val hwl4
          have hwf2_top_frame :
              wf2.val[regs2.write_len.val - 1]'(show regs2.write_len.val - 1 < wf2.length by
                have := hst2.write_len_le; omega) =
                { start := regs.cell_top, cursor := cw_s, «end» := e, _pad := 0#u32 } := by
            have hidx1 : regs1.write_len.val - 1 = regs.write_len.val := by omega
            have hidx2 : regs2.write_len.val - 1 = regs1.write_len.val - 1 := by omega
            have h1 := hwf2_top
            have h2 : wf1.val[regs1.write_len.val - 1]'(show regs1.write_len.val - 1 < wf1.length by
                have := hst1.write_len_le; omega) =
                { start := regs.cell_top, cursor := regs.cell_top, «end» := e, _pad := 0#u32 } := by
              simpa only [hidx1] using hwf1_new
            rw [h2] at h1
            simpa only [hidx2] using h1
          have hrf4_top_frame :
              rf4.val[regs4.read_len.val - 1]'(show regs4.read_len.val - 1 < rf4.length by
                have := hst4.read_len_le; omega) =
                { start := regs.cell_top, cursor := regs.cell_top, «end» := e, _pad := 0#u32 } := by
            have hidx4 : regs4.read_len.val - 1 = regs.read_len.val := by omega
            have heq4 := hrf4_eq regs.read_len.val (by omega)
            have hidx2 : regs2.read_len.val = regs.read_len.val := by omega
            have h3 : rf3.val[regs.read_len.val]'(show regs.read_len.val < rf3.length by omega) =
                { start := regs.cell_top, cursor := regs.cell_top, «end» := e, _pad := 0#u32 } := by
              have h := hrf3_new
              rw [hwf2_top_frame] at h
              simpa only [hidx2] using h
            simpa only [hidx4, h3] using heq4
          have hwf2_old_orig : ∀ j (hj : j < regs.write_len.val),
              wf2.val[j]'(show j < wf2.length by have := hst.write_len_le; omega) =
                wf.val[j]'(show j < wf.length by have := hst.write_len_le; omega) := by
            intro j hj
            rw [hwf2_old j (by omega), hwf1_old j hj]
          have hP_lt4 : P < cs4.length := by omega
          have hcs4_drop : cs4.val[P]'hP_lt4 = { tag := bit_machine.STEP_DROP_FRAME, arg := 0#u32 } := by
            rw [hcs4_eq P (by omega), hcs2_eq P (by omega)]; exact hcs1_0
          obtain ⟨regs5, rem5, hloop5, hst5, hct5, hrl5, hwl5, hsl5, hrem5_val⟩ :=
            exec_into_loop_step_drop_frame tys ty_len nodes roots node_len witness_bits word_bits
              rem4 hst4 hsl4 hP_lt4 (by omega) hcs4_drop hdrop_abs
              (by rw [hrf4_top_frame, hct4, hct3, hct2, hct1])
              (fun j hj => by
                rw [hrf4_top_frame]
                have hj_orig : j < regs.read_len.val := by omega
                have heq := hrf4_eq j (by omega)
                have h3 := hrf3_old j (by omega)
                have h2 := hrf2_eq j (by omega)
                rw [heq, h3, h2]
                exact hst.read_end_le j hj_orig)
              (fun j hj => by
                rw [hrf4_top_frame]
                have hj_orig : j < regs.write_len.val := by omega
                by_cases hlast : j = regs.write_len.val - 1
                · subst hlast
                  have hidx : regs3.write_len.val - 1 = regs.write_len.val - 1 := by omega
                  have htop4 : wf4.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf4.length by
                      have := hst.write_len_le; omega) =
                      { (wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by
                        have := hst.write_len_le; omega)) with cursor := cw_t, _pad := 0#u32 } := by
                    have h := hwf4_top
                    simp only [hidx] at h
                    rw [hwf2_old_orig (regs.write_len.val - 1) (by omega)] at h
                    exact h
                  rw [htop4]
                  exact hst.write_end_le (regs.write_len.val - 1) (by omega)
                · have heq := hwf4_old j (by omega)
                  rw [heq, hwf2_old_orig j hj_orig]
                  exact hst.write_end_le j hj_orig)
          simp only [LoopRefinesOutcome]
          have hw0_eq : wf2.val[regs3.write_len.val - 1]'(show regs3.write_len.val - 1 < wf2.length by
              have := hst.write_len_le; omega) =
              wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by
                have := hst.write_len_le; omega) := by
            have hidx : regs3.write_len.val - 1 = regs.write_len.val - 1 := by omega
            simpa only [hidx] using hwf2_old_orig (regs.write_len.val - 1) (by omega)
          refine ⟨cells4, rf4, wf4, cs4, regs5, rem5, cw_t,
            hloop1.trans (hloop2.trans (hloop3.trans (hloop4.trans hloop5))),
            hst5, by omega, by omega, by omega, by omega,
            by rw [hct5, hrf4_top_frame],
            by rw [u32_eq_iff]; omega,
            by rw [u32_eq_iff]; rw [hwl5]; omega,
            hsl5, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro k hk
            rw [hrf4_eq k (by omega), hrf3_old k (by omega),
                hrf2_eq k (by omega)]
          · intro k hk
            rw [hwf4_old k (by omega), hwf2_old_orig k (by omega)]
          · have hidx : regs3.write_len.val - 1 = regs.write_len.val - 1 := by omega
            have h := hwf4_top
            rw [hw0_eq] at h
            simpa only [hidx] using h
          · have h := hcw_t_ge; rwa [hw0_eq] at h
          · intro k hk
            rw [hcs4_eq k (by omega), hcs2_eq k (by omega), hcs1_pref k hk]
          · intro q hq1 hq2
            have h4 : bitAt cells4 q = bitAt cells2 q := by
              apply hpres4 q
              · rw [hct3, hct2, hct1]; omega
              · rwa [hw0_eq]
            have h2 : bitAt cells2 q = bitAt cells q := by
              apply hpres2 q
              · rw [hct1]; omega
              · have hidx1 : regs1.write_len.val - 1 = regs.write_len.val := by omega
                have hnew : wf1.val[regs1.write_len.val - 1]'(show regs1.write_len.val - 1 < wf1.length by
                    have := hst1.write_len_le; omega) =
                    { start := regs.cell_top, cursor := regs.cell_top, «end» := e, _pad := 0#u32 } := by
                  simpa only [hidx1] using hwf1_new
                rw [hnew]; dsimp only; omega
            rw [h4, h2]

private theorem exec_disconnect_drops_refines
    {tys : Slice types.TyEntry} {ty_len : Std.Usize}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {witness_bits word_bits cells cells_t : Slice Std.U8}
    {rf rf_t wf wf_t : Slice bit_machine.Frame} {cs cs_t : Slice bit_machine.CallStep}
    {regs regs_t : bit_machine.Regs} {rem rem_t e1 e2 cr_cf cw_t : Std.U32}
    {s s₁₀ : Simplicity.BitMachine.RunState}
    (hst : RefinesState cells rf wf regs s)
    (hst10 : RefinesState cells_t rf_t wf_t regs_t s₁₀)
    {P steps : Nat}
    (hP_le : P ≤ cs.length)
    (hclen_t : cells_t.length = cells.length)
    (hrf_t_len : rf_t.length = rf.length)
    (hwf_t_len : wf_t.length = wf.length)
    (hcs_t_len : cs_t.length = cs.length)
    (hct_t : regs_t.cell_top = e2)
    (hrl_t : regs_t.read_len.val = regs.read_len.val + 2)
    (hwl_t : regs_t.write_len.val = regs.write_len.val)
    (hsl_t : regs_t.stack_len.val = P + 2)
    (he1_ge : regs.cell_top.val ≤ e1.val)
    (hrem_t_ge : 2 ≤ rem_t.val)
    (hrem_t_lo : rem.val - steps ≤ rem_t.val - 2)
    (hrem_t_hi : rem_t.val ≤ rem.val)
    (hP1_ltt : P + 1 < cs_t.length)
    (hcs_t_pref : ∀ k (hk : k < P),
      cs_t.val[k]'(show k < cs_t.length by omega) = cs.val[k]'(show k < cs.length by omega))
    (hcs_d2 : cs_t.val[P]'(show P < cs_t.length by omega) = { tag := bit_machine.STEP_DROP_FRAME, arg := 0#u32 })
    (hcs_d1 : cs_t.val[P + 1]'hP1_ltt = { tag := bit_machine.STEP_DROP_FRAME, arg := 0#u32 })
    (hrf_t_orig : ∀ j (hj : j < regs.read_len.val),
      rf_t.val[j]'(show j < rf_t.length by have := hst.read_len_le; omega) =
        rf.val[j]'(show j < rf.length by have := hst.read_len_le; omega))
    (hrf_t_R : rf_t.val[regs.read_len.val]'(show regs.read_len.val < rf_t.length by have := hst10.read_len_le; omega) =
      { start := regs.cell_top, cursor := regs.cell_top, «end» := e1, _pad := 0#u32 })
    (hrf_t_R1 : rf_t.val[regs.read_len.val + 1]'(show regs.read_len.val + 1 < rf_t.length by have := hst10.read_len_le; omega) =
      { start := e1, cursor := cr_cf, «end» := e2, _pad := 0#u32 })
    (hwf_t_old_orig : ∀ j (hj : j < regs.write_len.val - 1),
      wf_t.val[j]'(show j < wf_t.length by have := hst.write_len_le; omega) =
        wf.val[j]'(show j < wf.length by have := hst.write_len_le; omega))
    (hwf_t_top_orig :
      wf_t.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf_t.length by
        have := hst.write_len_eq; have := hst.write_len_le; omega) =
        { (wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by
          have := hst.write_len_eq; have := hst.write_len_le; omega)) with cursor := cw_t, _pad := 0#u32 })
    (hcw_t_ge :
      (wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by
        have := hst.write_len_eq; have := hst.write_len_le; omega)).cursor.val ≤ cw_t.val)
    (hpres_all : ∀ q, q < regs.cell_top.val →
      ¬ ((wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by
        have := hst.write_len_eq; have := hst.write_len_le; omega)).cursor.val ≤ q ∧ q < cw_t.val) →
      bitAt cells_t q = bitAt cells q)
    (hloop_pre :
      bit_machine.exec_into_loop tys ty_len nodes roots node_len witness_bits word_bits
          cells rf wf cs regs rem =
        bit_machine.exec_into_loop tys ty_len nodes roots node_len witness_bits word_bits
          cells_t rf_t wf_t cs_t regs_t rem_t)
    (hno_crash : Simplicity.BitMachine.exec (.seq .dropFrame .dropFrame) s₁₀ ≠ .crashed) :
    LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs regs rem s hst P steps hP_le
      (Simplicity.BitMachine.exec (.seq .dropFrame .dropFrame) s₁₀) := by
  have hw_pos : 1 ≤ regs.write_len.val := by have := hst.write_len_eq; omega
  have hwf_t_end_le : ∀ j (hj : j < regs.write_len.val),
      (wf_t.val[j]'(show j < wf_t.length by have := hst.write_len_le; omega)).«end».val ≤ regs.cell_top.val := by
    intro j hj
    by_cases hlast : j = regs.write_len.val - 1
    · subst hlast; rw [hwf_t_top_orig]; exact hst.write_end_le (regs.write_len.val - 1) (by omega)
    · rw [hwf_t_old_orig j (by omega)]; exact hst.write_end_le j hj
  cases hd1 : Simplicity.BitMachine.exec .dropFrame s₁₀ with
  | crashed => exfalso; apply hno_crash; exact exec_seq_crashed_eq hd1
  | aborted =>
    simp only [Simplicity.BitMachine.exec] at hd1
    rcases s₁₀ with ⟨irf, _, _, _⟩; cases irf <;> cases hd1
  | running s₁₁ =>
    rw [exec_seq_running_eq hd1] at hno_crash ⊢
    have hidx_t_top : regs_t.read_len.val - 1 = regs.read_len.val + 1 := by omega
    have htop1 : rf_t.val[regs_t.read_len.val - 1]'(show regs_t.read_len.val - 1 < rf_t.length by
        have := hst10.read_len_le; omega) =
        { start := e1, cursor := cr_cf, «end» := e2, _pad := 0#u32 } := by
      simpa only [hidx_t_top] using hrf_t_R1
    obtain ⟨regs_d1, rem_d1, hloop6, hst11, hct_d1, hrl_d1, hwl_d1, hsl_d1, hrem_d1_val⟩ :=
      exec_into_loop_step_drop_frame tys ty_len nodes roots node_len witness_bits word_bits
        rem_t hst10 hsl_t hP1_ltt (by omega) hcs_d1 hd1
        (by rw [htop1, hct_t])
        (fun j hj => by
          rw [htop1]; dsimp only
          by_cases hjR : j = regs.read_len.val
          · subst hjR; rw [hrf_t_R]
          · have hj_lt : j < regs.read_len.val := by omega
            rw [hrf_t_orig j hj_lt]
            have := hst.read_end_le j hj_lt; omega)
        (fun j hj => by
          rw [htop1]; dsimp only
          have hj_w : j < regs.write_len.val := by omega
          have := hwf_t_end_le j hj_w; omega)
    cases hd2 : Simplicity.BitMachine.exec .dropFrame s₁₁ with
    | crashed => exact False.elim (hno_crash hd2)
    | aborted =>
      simp only [Simplicity.BitMachine.exec] at hd2
      rcases s₁₁ with ⟨irf, _, _, _⟩; cases irf <;> cases hd2
    | running s₁₂ =>
      have hidx_d1_top : regs_d1.read_len.val - 1 = regs.read_len.val := by omega
      have htop2 : rf_t.val[regs_d1.read_len.val - 1]'(show regs_d1.read_len.val - 1 < rf_t.length by
          have := hst11.read_len_le; omega) =
          { start := regs.cell_top, cursor := regs.cell_top, «end» := e1, _pad := 0#u32 } := by
        simpa only [hidx_d1_top] using hrf_t_R
      have hct_d1_eq : regs_d1.cell_top = e1 := by rw [hct_d1, htop1]
      have hwl_d1_v : regs_d1.write_len.val = regs_t.write_len.val := congrArg UScalar.val hwl_d1
      obtain ⟨regs_d2, rem_d2, hloop7, hst12, hct_d2, hrl_d2, hwl_d2, hsl_d2, hrem_d2_val⟩ :=
        exec_into_loop_step_drop_frame tys ty_len nodes roots node_len witness_bits word_bits
          rem_d1 hst11 hsl_d1 (show P < cs_t.length by omega) (by omega) hcs_d2 hd2
          (by rw [htop2, hct_d1_eq])
          (fun j hj => by
            rw [htop2]; dsimp only
            have hj_lt : j < regs.read_len.val := by omega
            rw [hrf_t_orig j hj_lt]; exact hst.read_end_le j hj_lt)
          (fun j hj => by
            rw [htop2]; dsimp only
            have hj_w : j < regs.write_len.val := by omega
            exact hwf_t_end_le j hj_w)
      simp only [LoopRefinesOutcome]
      refine ⟨cells_t, rf_t, wf_t, cs_t, regs_d2, rem_d2, cw_t,
        hloop_pre.trans (hloop6.trans hloop7),
        hst12, hclen_t, hrf_t_len, hwf_t_len, hcs_t_len,
        by rw [hct_d2, htop2],
        by rw [u32_eq_iff]; omega,
        by rw [u32_eq_iff, hwl_d2]; omega,
        hsl_d2, by omega, by omega,
        hrf_t_orig, hwf_t_old_orig, hwf_t_top_orig, hcw_t_ge, hcs_t_pref, hpres_all⟩

private theorem exec_disconnect_refines
    {tys : Slice types.TyEntry} {ty_len : Std.Usize}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {witness_bits word_bits cells cells2 : Slice Std.U8}
    {rf rf1 wf wf4 : Slice bit_machine.Frame} {cs cs6 : Slice bit_machine.CallStep}
    {regs regs9 : bit_machine.Regs} {rem rem1 e1 e2 wB : Std.U32}
    {s s₅ : Simplicity.BitMachine.RunState}
    (hst : RefinesState cells rf wf regs s)
    (nd : node.Node) (B_sz : Nat)
    {p1 p2 : Simplicity.BitMachine.Program}
    {P steps1 steps2 : Nat}
    (hP_le : P ≤ cs.length)
    (hframes_cap : Simplicity.BitMachine.runStateFrames s + 2 ≤ min (min rf.length wf.length) U32.max)
    (hst5 : RefinesState cells2 rf1 wf4 regs9 s₅)
    (hclen2 : cells2.length = cells.length)
    (hrf1_len : rf1.length = rf.length)
    (hwf4_len : wf4.length = wf.length)
    (hcs6_len : cs6.length = cs.length)
    (hwB_eq : wB.val = B_sz)
    (he1_ge : regs.cell_top.val ≤ e1.val)
    (he2_ge : e1.val ≤ e2.val)
    (hct9 : regs9.cell_top = e2)
    (hrl9 : regs9.read_len.val = regs.read_len.val + 1)
    (hwl9 : regs9.write_len.val = regs.write_len.val + 1)
    (hsl9 : regs9.stack_len.val = P + 6)
    (hrf1_old : ∀ k (hk : k < regs.read_len.val),
      rf1.val[k]'(show k < rf1.length by have := hst.read_len_le; omega) =
        rf.val[k]'(show k < rf.length by have := hst.read_len_le; omega))
    (hrf1_new : rf1.val[regs.read_len.val]'(show regs.read_len.val < rf1.length by
        have := hst.frames_eq; have := hst.write_len_eq; omega) =
      { start := regs.cell_top, cursor := regs.cell_top, «end» := e1, _pad := 0#u32 })
    (hwf4_old : ∀ k (hk : k < regs.write_len.val),
      wf4.val[k]'(show k < wf4.length by have := hst.write_len_le; omega) =
        wf.val[k]'(show k < wf.length by have := hst.write_len_le; omega))
    (hwf4_new : wf4.val[regs.write_len.val]'(show regs.write_len.val < wf4.length by
        have := hst.frames_eq; have := hst.read_len_eq; omega) =
      { start := e1, cursor := e1, «end» := e2, _pad := 0#u32 })
    (hP5_lt : P + 5 < cs6.length)
    (hcs6_pref : ∀ k (hk : k < P),
      cs6.val[k]'(show k < cs6.length by omega) = cs.val[k]'(show k < cs.length by omega))
    (hcs6_0 : cs6.val[P]'(show P < cs6.length by omega) = { tag := bit_machine.STEP_DROP_FRAME, arg := 0#u32 })
    (hcs6_1 : cs6.val[P + 1]'(show P + 1 < cs6.length by omega) = { tag := bit_machine.STEP_DROP_FRAME, arg := 0#u32 })
    (hcs6_2 : cs6.val[P + 2]'(show P + 2 < cs6.length by omega) = { tag := bit_machine.STEP_GOTO, arg := nd.right })
    (hcs6_3 : cs6.val[P + 3]'(show P + 3 < cs6.length by omega) = { tag := bit_machine.STEP_COPY_FWD, arg := wB })
    (hcs6_4 : cs6.val[P + 4]'(show P + 4 < cs6.length by omega) = { tag := bit_machine.STEP_MOVE_FRAME, arg := 0#u32 })
    (hpres_setup : ∀ q, q < regs.cell_top.val → bitAt cells2 q = bitAt cells q)
    (hrem1_val : rem1.val = rem.val - 1)
    (hfuel : 5 + steps1 + steps2 ≤ rem.val)
    (hloop1 :
      bit_machine.exec_into_loop tys ty_len nodes roots node_len witness_bits word_bits
          cells rf wf cs regs rem =
        bit_machine.exec_into_loop tys ty_len nodes roots node_len witness_bits word_bits
          cells2 rf1 wf4 cs6 regs9 rem1)
    (hno_crash :
      Simplicity.BitMachine.exec
        (.seq p1 (.seq .moveFrame (.seq (.copy B_sz) (.seq (.fwd B_sz)
          (.seq p2 (.seq .dropFrame .dropFrame)))))) s₅ ≠ .crashed)
    (hchild1 :
      Simplicity.BitMachine.exec p1 s₅ ≠ .crashed →
      LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
        cells2 rf1 wf4 cs6 regs9 rem1 s₅ hst5 (P + 5) steps1 (by omega)
        (Simplicity.BitMachine.exec p1 s₅))
    (hchild2 : ∀ (cells_cf : Slice Std.U8) (rf_cf wf_cf : Slice bit_machine.Frame)
        (cs_s : Slice bit_machine.CallStep) (regs_cf : bit_machine.Regs) (rem_cf : Std.U32)
        (s₉ : Simplicity.BitMachine.RunState)
        (hst9 : RefinesState cells_cf rf_cf wf_cf regs_cf s₉),
      cells_cf.length = cells.length →
      rf_cf.length = rf.length →
      wf_cf.length = wf.length →
      (hcs_s_len : cs_s.length = cs.length) →
      regs_cf.cell_top = e2 →
      regs_cf.read_len.val = regs.read_len.val + 2 →
      regs_cf.write_len.val = regs.write_len.val →
      regs_cf.stack_len.val = P + 3 →
      2 + steps2 ≤ rem_cf.val →
      (∀ (hP2 : P + 2 < cs_s.length), cs_s.val[P + 2]'hP2 = { tag := bit_machine.STEP_GOTO, arg := nd.right }) →
      Simplicity.BitMachine.exec p2 s₉ ≠ .crashed →
      LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
        cells_cf rf_cf wf_cf cs_s regs_cf rem_cf s₉ hst9 (P + 2) steps2 (by omega)
        (Simplicity.BitMachine.exec p2 s₉)) :
    LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs regs rem s hst P (5 + steps1 + steps2) hP_le
      (Simplicity.BitMachine.exec
        (.seq p1 (.seq .moveFrame (.seq (.copy B_sz) (.seq (.fwd B_sz)
          (.seq p2 (.seq .dropFrame .dropFrame)))))) s₅) := by
  cases hs_res : Simplicity.BitMachine.exec p1 s₅ with
  | crashed => exfalso; apply hno_crash; exact exec_seq_crashed_eq hs_res
  | aborted =>
    have hih_s := hchild1 (by rw [hs_res]; intro h; cases h)
    rw [hs_res] at hih_s
    rw [exec_seq_aborted_eq hs_res]
    simp only [LoopRefinesOutcome] at hih_s ⊢
    obtain ⟨c', rf', wf', cs', rg', err, hl, he⟩ := hih_s
    exact ⟨c', rf', wf', cs', rg', err, hloop1.trans hl, he⟩
  | running s₆ =>
    have hih_s := hchild1 (by rw [hs_res]; intro h; cases h)
    rw [hs_res] at hih_s
    rw [exec_seq_running_eq hs_res] at hno_crash ⊢
    simp only [LoopRefinesOutcome] at hih_s
    obtain ⟨cells_s, rf_s, wf_s, cs_s, regs_s, rem_s, cw_s, hloop2, hst6, hclen_s,
      hrf_s_len, hwf_s_len, hcs_s_len, hct_s, hrl_s, hwl_s, hsl_s, hrem_s_ge, hrem_s_le,
      hrf_s_eq, hwf_s_old, hwf_s_top, _, hcs_s_eq, hpres_s⟩ := hih_s
    have hrl_s_v : regs_s.read_len.val = regs9.read_len.val := congrArg UScalar.val hrl_s
    have hwl_s_v : regs_s.write_len.val = regs9.write_len.val := congrArg UScalar.val hwl_s
    cases hmv2 : Simplicity.BitMachine.exec .moveFrame s₆ with
    | crashed => exfalso; apply hno_crash; exact exec_seq_crashed_eq hmv2
    | aborted => exact False.elim (exec_moveFrame_ne_aborted s₆ hmv2)
    | running s₇ =>
      rw [exec_seq_running_eq hmv2] at hno_crash ⊢
      have hfr_eq := hst.frames_eq
      have hw_pos : 1 ≤ regs.write_len.val := by have := hst.write_len_eq; omega
      have hP4_lts : P + 4 < cs_s.length := by omega
      have hcs_mv2 : cs_s.val[P + 4]'hP4_lts = { tag := bit_machine.STEP_MOVE_FRAME, arg := 0#u32 } := by
        rw [hcs_s_eq (P + 4) (by omega)]; exact hcs6_4
      obtain ⟨rf_m, regs_m, rem_m, hloop3, hst7, hrf_m_len, hct_m, hrl_m, hwl_m, hsl_m,
        hrem_m_val, hrf_m_old, hrf_m_new⟩ :=
        exec_into_loop_step_move_frame tys ty_len nodes roots node_len witness_bits word_bits
          rem_s hst6
          (by omega) (by omega)
          hsl_s hP4_lts (by omega) hcs_mv2 hmv2
      cases hcp2 : Simplicity.BitMachine.exec (.copy B_sz) s₇ with
      | crashed => exfalso; apply hno_crash; exact exec_seq_crashed_eq hcp2
      | aborted => exact False.elim (exec_copy_ne_aborted B_sz s₇ hcp2)
      | running s₈ =>
        rw [exec_seq_running_eq hcp2] at hno_crash ⊢
        cases hfwd2 : Simplicity.BitMachine.exec (.fwd B_sz) s₈ with
        | crashed => exfalso; apply hno_crash; exact exec_seq_crashed_eq hfwd2
        | aborted => exact False.elim (exec_fwd_ne_aborted B_sz s₈ hfwd2)
        | running s₉ =>
          rw [exec_seq_running_eq hfwd2] at hno_crash ⊢
          have hP3_lts : P + 3 < cs_s.length := by omega
          have hcs_cf : cs_s.val[P + 3]'hP3_lts = { tag := bit_machine.STEP_COPY_FWD, arg := wB } := by
            rw [hcs_s_eq (P + 3) (by omega)]; exact hcs6_3
          obtain ⟨cells_cf, rf_cf, wf_cf, regs_cf, rem_cf, cr_cf, cw_cf, hloop4, hst9, hclen_cf,
            hrf_cf_len, hwf_cf_len, hct_cf, hrl_cf, hwl_cf, hsl_cf, hrem_cf_val,
            _, hcw_cf_val, hrf_cf_old, hrf_cf_top, hwf_cf_old, hwf_cf_top, hpres_cf⟩ :=
            exec_into_loop_step_copy_fwd tys ty_len nodes roots node_len witness_bits word_bits
              rem_m hst7 hsl_m hP3_lts (by omega) hcs_cf
              (by rw [hwB_eq]; exact hcp2) (by rw [hwB_eq]; exact hfwd2)
          have hrl_cf_v : regs_cf.read_len.val = regs_m.read_len.val := congrArg UScalar.val hrl_cf
          have hwl_cf_v : regs_cf.write_len.val = regs_m.write_len.val := congrArg UScalar.val hwl_cf
          have hcs_t : ∀ (hP2 : P + 2 < cs_s.length),
              cs_s.val[P + 2]'hP2 = { tag := bit_machine.STEP_GOTO, arg := nd.right } := by
            intro hP2
            rw [hcs_s_eq (P + 2) (by omega)]; exact hcs6_2
          cases ht_res : Simplicity.BitMachine.exec p2 s₉ with
          | crashed => exfalso; apply hno_crash; exact exec_seq_crashed_eq ht_res
          | aborted =>
            have hih_t := hchild2 cells_cf rf_cf wf_cf cs_s regs_cf rem_cf s₉ hst9
              (by omega) (by omega) (by omega) (by omega)
              (by rw [hct_cf, hct_m, hct_s, hct9]) (by omega) (by omega)
              hsl_cf (by omega) hcs_t (by rw [ht_res]; intro h; cases h)
            rw [ht_res] at hih_t
            rw [exec_seq_aborted_eq ht_res]
            simp only [LoopRefinesOutcome] at hih_t ⊢
            obtain ⟨c', rf', wf', cs', rg', err, hl, he⟩ := hih_t
            exact ⟨c', rf', wf', cs', rg', err,
              hloop1.trans (hloop2.trans (hloop3.trans (hloop4.trans hl))), he⟩
          | running s₁₀ =>
            have hih_t := hchild2 cells_cf rf_cf wf_cf cs_s regs_cf rem_cf s₉ hst9
              (by omega) (by omega) (by omega) (by omega)
              (by rw [hct_cf, hct_m, hct_s, hct9]) (by omega) (by omega)
              hsl_cf (by omega) hcs_t (by rw [ht_res]; intro h; cases h)
            rw [ht_res] at hih_t
            rw [exec_seq_running_eq ht_res] at hno_crash ⊢
            simp only [LoopRefinesOutcome] at hih_t
            obtain ⟨cells_t, rf_t, wf_t, cs_t, regs_t, rem_t, cw_t, hloop5, hst10, hclen_t,
              hrf_t_len, hwf_t_len, hcs_t_len, hct_t, hrl_t, hwl_t, hsl_t, hrem_t_ge, hrem_t_le,
              hrf_t_eq, hwf_t_old, hwf_t_top, hcw_t_ge, hcs_t_eq, hpres_t⟩ := hih_t
            have hrl_t_v : regs_t.read_len.val = regs_cf.read_len.val := congrArg UScalar.val hrl_t
            have hwl_t_v : regs_t.write_len.val = regs_cf.write_len.val := congrArg UScalar.val hwl_t
            have hwf_s_old_orig : ∀ j (hj : j < regs.write_len.val),
                wf_s.val[j]'(show j < wf_s.length by have := hst.write_len_le; omega) =
                  wf.val[j]'(show j < wf.length by have := hst.write_len_le; omega) := by
              intro j hj
              rw [hwf_s_old j (by omega), hwf4_old j hj]
            have hwf_s_top_frame :
                wf_s.val[regs_s.write_len.val - 1]'(show regs_s.write_len.val - 1 < wf_s.length by
                  have := hst6.write_len_le; omega) =
                  { start := e1, cursor := cw_s, «end» := e2, _pad := 0#u32 } := by
              have hidx9 : regs9.write_len.val - 1 = regs.write_len.val := by omega
              have hidxs : regs_s.write_len.val - 1 = regs9.write_len.val - 1 := by omega
              have h1 := hwf_s_top
              have h2 : wf4.val[regs9.write_len.val - 1]'(show regs9.write_len.val - 1 < wf4.length by
                  have := hst5.write_len_le; omega) =
                  { start := e1, cursor := e1, «end» := e2, _pad := 0#u32 } := by
                simpa only [hidx9] using hwf4_new
              rw [h2] at h1
              simpa only [hidxs] using h1
            have hrf_t_orig : ∀ j (hj : j < regs.read_len.val),
                rf_t.val[j]'(show j < rf_t.length by have := hst.read_len_le; omega) =
                  rf.val[j]'(show j < rf.length by have := hst.read_len_le; omega) := by
              intro j hj
              have h1 := hrf_t_eq j (by omega)
              have h2 := hrf_cf_old j (by omega)
              have h3 := hrf_m_old j (by omega)
              have h4 := hrf_s_eq j (by omega)
              have h5 := hrf1_old j hj
              exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
            have hrf_t_R :
                rf_t.val[regs.read_len.val]'(show regs.read_len.val < rf_t.length by have := hst10.read_len_le; omega) =
                  { start := regs.cell_top, cursor := regs.cell_top, «end» := e1, _pad := 0#u32 } := by
              have h1 := hrf_t_eq regs.read_len.val (by omega)
              have h2 := hrf_cf_old regs.read_len.val (by omega)
              have h3 := hrf_m_old regs.read_len.val (by omega)
              have h4 := hrf_s_eq regs.read_len.val (by omega)
              exact h1.trans (h2.trans (h3.trans (h4.trans hrf1_new)))
            have hrf_t_R1 :
                rf_t.val[regs.read_len.val + 1]'(show regs.read_len.val + 1 < rf_t.length by have := hst10.read_len_le; omega) =
                  { start := e1, cursor := cr_cf, «end» := e2, _pad := 0#u32 } := by
              have hidx_cf : regs_m.read_len.val - 1 = regs.read_len.val + 1 := by omega
              have h1 := hrf_t_eq (regs.read_len.val + 1) (by omega)
              have h2 : rf_cf.val[regs.read_len.val + 1]'(show regs.read_len.val + 1 < rf_cf.length by have := hst9.read_len_le; omega) =
                  { (rf_m.val[regs_m.read_len.val - 1]'(show regs_m.read_len.val - 1 < rf_m.length by have := hst7.read_len_le; omega))
                    with cursor := cr_cf, _pad := 0#u32 } := by
                simpa only [hidx_cf] using hrf_cf_top
              have h3 : rf_m.val[regs_m.read_len.val - 1]'(show regs_m.read_len.val - 1 < rf_m.length by have := hst7.read_len_le; omega) =
                  { start := e1, cursor := e1, «end» := e2, _pad := 0#u32 } := by
                have hm := hrf_m_new
                rw [hwf_s_top_frame] at hm
                have heq : regs_m.read_len.val - 1 = regs_s.read_len.val := by omega
                simpa only [heq] using hm
              rw [h1, h2, h3]
            have hwf_s_last :
                wf_s.val[regs_m.write_len.val - 1]'(show regs_m.write_len.val - 1 < wf_s.length by
                  have := hst.write_len_le; omega) =
                  wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by
                    have := hst.write_len_le; omega) := by
              have hidx_m : regs_m.write_len.val - 1 = regs.write_len.val - 1 := by omega
              simpa only [hidx_m] using hwf_s_old_orig (regs.write_len.val - 1) (by omega)
            have hwf_cf_top_orig :
                wf_cf.val[regs_cf.write_len.val - 1]'(show regs_cf.write_len.val - 1 < wf_cf.length by
                  have := hst9.write_len_le; omega) =
                  { (wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by
                    have := hst.write_len_le; omega)) with cursor := cw_cf, _pad := 0#u32 } := by
              have hidx_cf : regs_cf.write_len.val - 1 = regs_m.write_len.val - 1 := by omega
              have h1 := hwf_cf_top
              rw [hwf_s_last] at h1
              simpa only [hidx_cf] using h1
            have hwf_t_top_orig :
                wf_t.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf_t.length by
                  have := hst.write_len_le; omega) =
                  { (wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by
                    have := hst.write_len_le; omega)) with cursor := cw_t, _pad := 0#u32 } := by
              have hidx_cf : regs_cf.write_len.val - 1 = regs.write_len.val - 1 := by omega
              have h1 := hwf_t_top
              rw [hwf_cf_top_orig, frame_with_cursor_comp] at h1
              simpa only [hidx_cf] using h1
            have hwf_t_old_orig : ∀ j (hj : j < regs.write_len.val - 1),
                wf_t.val[j]'(show j < wf_t.length by have := hst.write_len_le; omega) =
                  wf.val[j]'(show j < wf.length by have := hst.write_len_le; omega) := by
              intro j hj
              have h1 := hwf_t_old j (by omega)
              have h2 := hwf_cf_old j (by omega)
              have h3 := hwf_s_old_orig j (by omega)
              exact h1.trans (h2.trans h3)
            have hcw_cf_eq : cw_cf.val =
                (wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by
                  have := hst.write_len_le; omega)).cursor.val + wB.val := by
              have h := hcw_cf_val
              rwa [hwf_s_last] at h
            have hcw_t_ge' : cw_cf.val ≤ cw_t.val := by
              have h := hcw_t_ge
              rwa [hwf_cf_top_orig] at h
            exact exec_disconnect_drops_refines hst hst10 hP_le
              (by omega) (by omega) (by omega) (by omega)
              (by rw [hct_t, hct_cf, hct_m, hct_s, hct9])
              (by omega) (by omega) hsl_t he1_ge
              (by omega) (by omega) (by omega) (by omega)
              (fun k hk => by rw [hcs_t_eq k (by omega), hcs_s_eq k (by omega), hcs6_pref k hk])
              (by rw [hcs_t_eq P (by omega), hcs_s_eq P (by omega)]; exact hcs6_0)
              (by rw [hcs_t_eq (P + 1) (by omega), hcs_s_eq (P + 1) (by omega)]; exact hcs6_1)
              hrf_t_orig hrf_t_R hrf_t_R1 hwf_t_old_orig hwf_t_top_orig (by omega)
              (fun q hq1 hq2 => by
                have h5 : bitAt cells_t q = bitAt cells_cf q := by
                  apply hpres_t q
                  · rw [hct_cf, hct_m, hct_s, hct9]; omega
                  · rw [hwf_cf_top_orig]; dsimp only; omega
                have h4 : bitAt cells_cf q = bitAt cells_s q := by
                  apply hpres_cf q; rw [hwf_s_last]; omega
                have h2 : bitAt cells_s q = bitAt cells2 q := by
                  apply hpres_s q
                  · rw [hct9]; omega
                  · have hidx9 : regs9.write_len.val - 1 = regs.write_len.val := by omega
                    have hw4top : wf4.val[regs9.write_len.val - 1]'(show regs9.write_len.val - 1 < wf4.length by
                        have := hst5.write_len_le; omega) =
                        { start := e1, cursor := e1, «end» := e2, _pad := 0#u32 } := by
                      simpa only [hidx9] using hwf4_new
                    rw [hw4top]; dsimp only; omega
                rw [h5, h4, h2, hpres_setup q hq1])
              (hloop1.trans (hloop2.trans (hloop3.trans (hloop4.trans hloop5)))) hno_crash

private theorem exec_disconnect_node_refines
    {J : Simplicity.Ty → Simplicity.Ty → Type} {Env : Type}
    {js : Simplicity.JetSem J Env} {env : Env}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena js.toJetRoot jetId
      tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    {witness_bits word_bits cells : Slice Std.U8}
    {rf wf : Slice bit_machine.Frame} (cs : Slice bit_machine.CallStep)
    {regs : bit_machine.Regs} (rem : Std.U32)
    {s : Simplicity.BitMachine.RunState}
    (hst : RefinesState cells rf wf regs s)
    (nd : node.Node) (hs_lt : nd.left.val < node_len.val) (ht_lt : nd.right.val < node_len.val)
    {A B C : Simplicity.Ty}
    (hsrc_lt : nd.src_ty.val < ty_len.val)
    (hA : tyDenote ⟨nd.src_ty.val, hsrc_lt⟩ = A)
    (hsSrc : tyDenote (srcIdx ⟨nd.left.val, hs_lt⟩) = .prod (.word 8) A)
    (hsTgt : tyDenote (tgtIdx ⟨nd.left.val, hs_lt⟩) = .prod B C)
    {P : Nat}
    (hst_len : regs.stack_len.val = P + 1)
    (hP_lt : P < cs.length)
    (hcells_cap :
      Simplicity.BitMachine.runStateCells s +
        (256 + A.bitSize + (B.bitSize + C.bitSize)) ≤
        min (8 * cells.length) U32.max)
    (hframes_cap :
      Simplicity.BitMachine.runStateFrames s + 2 ≤ min (min rf.length wf.length) U32.max)
    (hcs_cap : P + 6 ≤ min cs.length U32.max)
    (hfuel :
      5 + execSteps (denote ⟨nd.left.val, hs_lt⟩) + execSteps (denote ⟨nd.right.val, ht_lt⟩) ≤ rem.val)
    (iP : Std.U32) (hiP : iP.val = P)
    (hstep_disc : bit_machine.exec_step tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hP_lt) =
        bit_machine.exec_disconnect tys ty_len nodes roots node_len nd cells rf wf cs
          { regs with stack_len := iP })
    (cmrCells : List Simplicity.BitMachine.Cell)
    (hcmr_eq : cmrCells = Simplicity.BitMachine.encode
      ((Simplicity.Ty.wordEquiv 8).invFun
        (Simplicity.Merkle.cmr js.toJetRoot (denote ⟨nd.right.val, ht_lt⟩)).toBitVec))
    (hno_crash :
      Simplicity.BitMachine.exec
        (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq
          (.newFrame (256 + A.bitSize))
          (.writeCells cmrCells))
          (.copy A.bitSize)) .moveFrame)
          (.newFrame (B.bitSize + C.bitSize)))
          (Simplicity.BitMachine.translate js env (denote ⟨nd.left.val, hs_lt⟩)))
          .moveFrame) (.copy B.bitSize)) (.fwd B.bitSize))
          (Simplicity.BitMachine.translate js env (denote ⟨nd.right.val, ht_lt⟩)))
          .dropFrame) .dropFrame) s ≠ .crashed)
    (hih_s : ∀ (cells2 : Slice Std.U8) (rf1 wf4 : Slice bit_machine.Frame)
        (cs6 : Slice bit_machine.CallStep) (regs9 : bit_machine.Regs) (rem1 : Std.U32)
        (s₅ : Simplicity.BitMachine.RunState) (hst5 : RefinesState cells2 rf1 wf4 regs9 s₅),
      cells2.length = cells.length →
      rf1.length = rf.length →
      wf4.length = wf.length →
      (hcs6_len : cs6.length = cs.length) →
      Simplicity.BitMachine.runStateCells s₅ =
        Simplicity.BitMachine.runStateCells s + (256 + A.bitSize + (B.bitSize + C.bitSize)) →
      Simplicity.BitMachine.runStateFrames s₅ = Simplicity.BitMachine.runStateFrames s + 2 →
      regs9.stack_len.val = P + 6 →
      execSteps (denote ⟨nd.left.val, hs_lt⟩) ≤ rem1.val →
      (∀ (hP5 : P + 5 < cs6.length), cs6.val[P + 5]'hP5 = { tag := bit_machine.STEP_GOTO, arg := nd.left }) →
      Simplicity.BitMachine.exec
        (Simplicity.BitMachine.translate js env (denote ⟨nd.left.val, hs_lt⟩))
        s₅ ≠ .crashed →
      LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
        cells2 rf1 wf4 cs6 regs9 rem1 s₅ hst5 (P + 5) (execSteps (denote ⟨nd.left.val, hs_lt⟩)) (by omega)
        (Simplicity.BitMachine.exec
          (Simplicity.BitMachine.translate js env (denote ⟨nd.left.val, hs_lt⟩))
          s₅))
    (hih_t : ∀ (cells_cf : Slice Std.U8) (rf_cf wf_cf : Slice bit_machine.Frame)
        (cs_s : Slice bit_machine.CallStep) (regs_cf : bit_machine.Regs) (rem_cf : Std.U32)
        (s₉ : Simplicity.BitMachine.RunState) (hst9 : RefinesState cells_cf rf_cf wf_cf regs_cf s₉),
      cells_cf.length = cells.length →
      rf_cf.length = rf.length →
      wf_cf.length = wf.length →
      (hcs_s_len : cs_s.length = cs.length) →
      Simplicity.BitMachine.runStateCells s₉ =
        Simplicity.BitMachine.runStateCells s + (256 + A.bitSize + (B.bitSize + C.bitSize)) →
      Simplicity.BitMachine.runStateFrames s₉ = Simplicity.BitMachine.runStateFrames s + 2 →
      regs_cf.stack_len.val = P + 3 →
      execSteps (denote ⟨nd.right.val, ht_lt⟩) ≤ rem_cf.val →
      (∀ (hP2 : P + 2 < cs_s.length), cs_s.val[P + 2]'hP2 = { tag := bit_machine.STEP_GOTO, arg := nd.right }) →
      Simplicity.BitMachine.exec
        (Simplicity.BitMachine.translate js env (denote ⟨nd.right.val, ht_lt⟩))
        s₉ ≠ .crashed →
      LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
        cells_cf rf_cf wf_cf cs_s regs_cf rem_cf s₉ hst9 (P + 2) (execSteps (denote ⟨nd.right.val, ht_lt⟩)) (by omega)
        (Simplicity.BitMachine.exec
          (Simplicity.BitMachine.translate js env (denote ⟨nd.right.val, ht_lt⟩))
          s₉)) :
    LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs regs rem s hst P
      (5 + execSteps (denote ⟨nd.left.val, hs_lt⟩) + execSteps (denote ⟨nd.right.val, ht_lt⟩)) (by omega)
      (Simplicity.BitMachine.exec
        (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq
          (.newFrame (256 + A.bitSize))
          (.writeCells cmrCells))
          (.copy A.bitSize)) .moveFrame)
          (.newFrame (B.bitSize + C.bitSize)))
          (Simplicity.BitMachine.translate js env (denote ⟨nd.left.val, hs_lt⟩)))
          .moveFrame) (.copy B.bitSize)) (.fwd B.bitSize))
          (Simplicity.BitMachine.translate js env (denote ⟨nd.right.val, ht_lt⟩)))
          .dropFrame) .dropFrame) s) := by
  have hstP : RefinesState cells rf wf { regs with stack_len := iP } s := hst.with_stack_len iP
  set s₁ : Simplicity.BitMachine.RunState :=
    ⟨s.inactiveReadFrames, s.activeReadFrame, Simplicity.BitMachine.newWriteFrame (256 + A.bitSize),
     s.activeWriteFrame :: s.inactiveWriteFrames⟩
  have he1 : Simplicity.BitMachine.exec (.newFrame (256 + A.bitSize)) s = .running s₁ := rfl
  rw [exec_disconnect_peel] at hno_crash ⊢
  rw [exec_seq_running_eq he1] at hno_crash ⊢
  cases he2 : Simplicity.BitMachine.exec (.writeCells cmrCells) s₁ with
  | crashed => exfalso; apply hno_crash; exact exec_seq_crashed_eq he2
  | aborted => exact False.elim (exec_writeCells_ne_aborted _ s₁ he2)
  | running s₂ =>
    rw [exec_seq_running_eq he2] at hno_crash ⊢
    cases he3 : Simplicity.BitMachine.exec (.copy A.bitSize) s₂ with
    | crashed => exfalso; apply hno_crash; exact exec_seq_crashed_eq he3
    | aborted => exact False.elim (exec_copy_ne_aborted A.bitSize s₂ he3)
    | running s₃ =>
      rw [exec_seq_running_eq he3] at hno_crash ⊢
      cases he4 : Simplicity.BitMachine.exec .moveFrame s₃ with
      | crashed => exfalso; apply hno_crash; exact exec_seq_crashed_eq he4
      | aborted => exact False.elim (exec_moveFrame_ne_aborted s₃ he4)
      | running s₄ =>
        rw [exec_seq_running_eq he4] at hno_crash ⊢
        set s₅ : Simplicity.BitMachine.RunState :=
          ⟨s₄.inactiveReadFrames, s₄.activeReadFrame, Simplicity.BitMachine.newWriteFrame (B.bitSize + C.bitSize),
           s₄.activeWriteFrame :: s₄.inactiveWriteFrames⟩
        have he5 : Simplicity.BitMachine.exec (.newFrame (B.bitSize + C.bitSize)) s₄ = .running s₅ := rfl
        rw [exec_seq_running_eq he5] at hno_crash ⊢
        have he2' : Simplicity.BitMachine.exec
            (.writeCells (Simplicity.BitMachine.encode
              ((Simplicity.Ty.wordEquiv 8).invFun
                (Simplicity.Merkle.cmr js.toJetRoot (denote ⟨nd.right.val, ht_lt⟩)).toBitVec))) s₁ = .running s₂ := by
          rwa [← hcmr_eq]
        obtain ⟨cells2, rf1, wf4, cs6, regs9, e1, e2, wB, hdisc, hst5, hclen2,
          hrf1_len, hwf4_len, hcs6_len, hwB_eq, he1_val, he2_val, hct9, hrl9, hwl9, hsl9,
          hrf1_old, hrf1_new, hwf4_old, hwf4_new, hcs6_pref,
          hcs6_0, hcs6_1, hcs6_2, hcs6_3, hcs6_4, hcs6_5, hpres_setup⟩ :=
          exec_disconnect_setup_refines hwf cs hstP nd hs_lt ht_lt
            hsrc_lt hA hsSrc hsTgt
            (by simpa only [Simplicity.Ty.bitSize, Simplicity.Ty.word_bitSize] using hcells_cap)
            hframes_cap hiP hcs_cap he1 he2' he3 he4 he5
        dsimp only at he1_val hrl9 hwl9 hrf1_old hrf1_new hwf4_old hwf4_new hpres_setup
        have hstep : bit_machine.exec_step tys ty_len nodes roots node_len witness_bits word_bits
            cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hP_lt) =
            ok (core.result.Result.Ok (), cells2, rf1, wf4, cs6, regs9) := by
          rw [hstep_disc, hdisc]
        obtain ⟨rem1, hrem1_val, hloop1⟩ := exec_into_loop_step_ok rem hst_len hP_lt (by omega) iP hiP hstep
        refine exec_disconnect_refines hst nd B.bitSize
          (by omega) hframes_cap hst5 hclen2 hrf1_len hwf4_len hcs6_len
          hwB_eq (by omega) (by omega) hct9 hrl9 hwl9 hsl9 hrf1_old hrf1_new hwf4_old hwf4_new
          (by omega) hcs6_pref hcs6_0 hcs6_1 hcs6_2 hcs6_3 hcs6_4 hpres_setup
          hrem1_val hfuel hloop1 hno_crash ?_ ?_
        · intro hnc1
          have hs5_cells : Simplicity.BitMachine.runStateCells s₅ =
              Simplicity.BitMachine.runStateCells s + (256 + A.bitSize + (B.bitSize + C.bitSize)) := by
            rw [← hst5.cell_top_eq, hct9, he2_val, he1_val, hst.cell_top_eq]; omega
          have hs5_frames : Simplicity.BitMachine.runStateFrames s₅ =
              Simplicity.BitMachine.runStateFrames s + 2 := by
            rw [← hst5.frames_eq, hrl9, hwl9, ← hst.frames_eq]; omega
          exact hih_s cells2 rf1 wf4 cs6 regs9 rem1 s₅ hst5 hclen2 hrf1_len hwf4_len hcs6_len
            hs5_cells hs5_frames hsl9 (by omega) (fun _ => hcs6_5) hnc1
        · intro cells_cf rf_cf wf_cf cs_s regs_cf rem_cf s₉ hst9 hclen_cf hrf_cf_len hwf_cf_len
            hcs_s_len hct_cf hrl_cf hwl_cf hsl_cf hrem_cf hcs_t hnc2
          have hs9_cells : Simplicity.BitMachine.runStateCells s₉ =
              Simplicity.BitMachine.runStateCells s + (256 + A.bitSize + (B.bitSize + C.bitSize)) := by
            rw [← hst9.cell_top_eq, hct_cf, he2_val, he1_val, hst.cell_top_eq]; omega
          have hs9_frames : Simplicity.BitMachine.runStateFrames s₉ =
              Simplicity.BitMachine.runStateFrames s + 2 := by
            rw [← hst9.frames_eq, hrl_cf, hwl_cf, ← hst.frames_eq]; omega
          exact hih_t cells_cf rf_cf wf_cf cs_s regs_cf rem_cf s₉ hst9 hclen_cf hrf_cf_len hwf_cf_len
            hcs_s_len hs9_cells hs9_frames hsl_cf (by omega) hcs_t hnc2

private theorem exec_case_node_refines
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {witness_bits word_bits cells : Slice Std.U8}
    {rf wf : Slice bit_machine.Frame} (cs : Slice bit_machine.CallStep)
    {regs : bit_machine.Regs} (rem : Std.U32)
    {s : Simplicity.BitMachine.RunState}
    (hwf_ty : WfTyArena tys tmrs ty_len.val tyDenote)
    (hst : RefinesState cells rf wf regs s)
    (nd : node.Node) {A B C : Simplicity.Ty}
    (hsrc_lt : nd.src_ty.val < ty_len.val)
    (hsrc_eq : tyDenote ⟨nd.src_ty.val, hsrc_lt⟩ = .prod (.sum A B) C)
    (hop : nd.op = node.OP_CASE)
    {P : Nat} (hst_len : regs.stack_len.val = P + 1) (hP_lt : P < cs.length)
    (hP2 : P + 2 ≤ min cs.length U32.max)
    (progL progR : Simplicity.BitMachine.Program) (stepsL stepsR : Nat)
    (hfuel : 2 + max stepsL stepsR ≤ rem.val)
    (iP : Std.U32) (hiP : iP.val = P)
    (hstep_case : bit_machine.exec_step tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hP_lt) =
        (do let (r1, rf1, cs1, regs1) ← bit_machine.exec_case tys ty_len nd cells rf cs { regs with stack_len := iP }
            ok (r1, cells, rf1, wf, cs1, regs1)))
    (hno_crash :
      Simplicity.BitMachine.exec
        (.branch (Simplicity.BitMachine.bump (1 + Simplicity.Ty.padL A B) progL)
                 (Simplicity.BitMachine.bump (1 + Simplicity.Ty.padR A B) progR)) s ≠ .crashed)
    (hih_L : ∀ (rf1 : Slice bit_machine.Frame) (cs2 : Slice bit_machine.CallStep)
        (regs2 : bit_machine.Regs) (rem1 : Std.U32) (s₁ : Simplicity.BitMachine.RunState)
        (hst1 : RefinesState cells rf1 wf regs2 s₁),
      rf1.length = rf.length → (hcs2_len : cs2.length = cs.length) →
      Simplicity.BitMachine.runStateCells s₁ = Simplicity.BitMachine.runStateCells s →
      Simplicity.BitMachine.runStateFrames s₁ = Simplicity.BitMachine.runStateFrames s →
      regs2.stack_len.val = P + 2 → stepsL ≤ rem1.val →
      (∀ (hP1 : P + 1 < cs2.length), cs2.val[P + 1]'hP1 = { tag := bit_machine.STEP_GOTO, arg := nd.left }) →
      Simplicity.BitMachine.exec progL s₁ ≠ .crashed →
      LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
        cells rf1 wf cs2 regs2 rem1 s₁ hst1 (P + 1) stepsL (by omega)
        (Simplicity.BitMachine.exec progL s₁))
    (hih_R : ∀ (rf1 : Slice bit_machine.Frame) (cs2 : Slice bit_machine.CallStep)
        (regs2 : bit_machine.Regs) (rem1 : Std.U32) (s₁ : Simplicity.BitMachine.RunState)
        (hst1 : RefinesState cells rf1 wf regs2 s₁),
      rf1.length = rf.length → (hcs2_len : cs2.length = cs.length) →
      Simplicity.BitMachine.runStateCells s₁ = Simplicity.BitMachine.runStateCells s →
      Simplicity.BitMachine.runStateFrames s₁ = Simplicity.BitMachine.runStateFrames s →
      regs2.stack_len.val = P + 2 → stepsR ≤ rem1.val →
      (∀ (hP1 : P + 1 < cs2.length), cs2.val[P + 1]'hP1 = { tag := bit_machine.STEP_GOTO, arg := nd.right }) →
      Simplicity.BitMachine.exec progR s₁ ≠ .crashed →
      LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
        cells rf1 wf cs2 regs2 rem1 s₁ hst1 (P + 1) stepsR (by omega)
        (Simplicity.BitMachine.exec progR s₁)) :
    LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs regs rem s hst P (2 + max stepsL stepsR) (by omega)
      (Simplicity.BitMachine.exec
        (.branch (Simplicity.BitMachine.bump (1 + Simplicity.Ty.padL A B) progL)
                 (Simplicity.BitMachine.bump (1 + Simplicity.Ty.padR A B) progR)) s) := by
  cases hnext : s.activeReadFrame.nextData with
  | nil =>
    exfalso; apply hno_crash; conv => lhs; unfold Simplicity.BitMachine.exec; simp only [hnext]
  | cons c0 rest =>
    cases c0 with
    | none =>
      exfalso; apply hno_crash; conv => lhs; unfold Simplicity.BitMachine.exec; simp only [hnext]
    | some bit =>
      cases bit with
      | false =>
        have hbr_eq : Simplicity.BitMachine.exec
            (.branch (Simplicity.BitMachine.bump (1 + Simplicity.Ty.padL A B) progL)
                     (Simplicity.BitMachine.bump (1 + Simplicity.Ty.padR A B) progR)) s =
            Simplicity.BitMachine.exec (Simplicity.BitMachine.bump (1 + Simplicity.Ty.padL A B) progL) s := by
          conv => lhs; unfold Simplicity.BitMachine.exec; simp only [hnext]
        rw [hbr_eq] at hno_crash ⊢
        have hne_ar : nd.op ≠ node.OP_ASSERTR := by
          rw [hop]; exact u32_ne_of_val_ne (by rw [op_case_val, op_assertr_val]; omega)
        refine exec_case_left_branch_refines cs rem hwf_ty hst nd hsrc_lt hsrc_eq hne_ar hnext
          hst_len hP_lt hP2 (childSteps := stepsL) (by omega) (by omega) iP hiP hstep_case hno_crash ?_
        intro rf1 cs2 regs2 rem1 s₁ hst1 hrf1_len hcs2_len hct1 hrl1 hwl1 hsl1 hrem1 hgoto hnc_child
        have hs1_cells : Simplicity.BitMachine.runStateCells s₁ = Simplicity.BitMachine.runStateCells s := by
          rw [← hst1.cell_top_eq, hct1, hst.cell_top_eq]
        have hs1_frames : Simplicity.BitMachine.runStateFrames s₁ = Simplicity.BitMachine.runStateFrames s := by
          rw [← hst1.frames_eq, hrl1, hwl1, hst.frames_eq]
        exact hih_L rf1 cs2 regs2 rem1 s₁ hst1 hrf1_len hcs2_len hs1_cells hs1_frames hsl1 (by omega) hgoto hnc_child
      | true =>
        have hbr_eq : Simplicity.BitMachine.exec
            (.branch (Simplicity.BitMachine.bump (1 + Simplicity.Ty.padL A B) progL)
                     (Simplicity.BitMachine.bump (1 + Simplicity.Ty.padR A B) progR)) s =
            Simplicity.BitMachine.exec (Simplicity.BitMachine.bump (1 + Simplicity.Ty.padR A B) progR) s := by
          conv => lhs; unfold Simplicity.BitMachine.exec; simp only [hnext]
        rw [hbr_eq] at hno_crash ⊢
        have hne_al : nd.op ≠ node.OP_ASSERTL := by
          rw [hop]; exact u32_ne_of_val_ne (by rw [op_case_val, op_assertl_val]; omega)
        refine exec_case_right_branch_refines cs rem hwf_ty hst nd hsrc_lt hsrc_eq hne_al hnext
          hst_len hP_lt hP2 (childSteps := stepsR) (by omega) (by omega) iP hiP hstep_case hno_crash ?_
        intro rf1 cs2 regs2 rem1 s₁ hst1 hrf1_len hcs2_len hct1 hrl1 hwl1 hsl1 hrem1 hgoto hnc_child
        have hs1_cells : Simplicity.BitMachine.runStateCells s₁ = Simplicity.BitMachine.runStateCells s := by
          rw [← hst1.cell_top_eq, hct1, hst.cell_top_eq]
        have hs1_frames : Simplicity.BitMachine.runStateFrames s₁ = Simplicity.BitMachine.runStateFrames s := by
          rw [← hst1.frames_eq, hrl1, hwl1, hst.frames_eq]
        exact hih_R rf1 cs2 regs2 rem1 s₁ hst1 hrf1_len hcs2_len hs1_cells hs1_frames hsl1 (by omega) hgoto hnc_child

private theorem exec_assertl_node_refines
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {witness_bits word_bits cells : Slice Std.U8}
    {rf wf : Slice bit_machine.Frame} (cs : Slice bit_machine.CallStep)
    {regs : bit_machine.Regs} (rem : Std.U32)
    {s : Simplicity.BitMachine.RunState}
    (hwf_ty : WfTyArena tys tmrs ty_len.val tyDenote)
    (hst : RefinesState cells rf wf regs s)
    (nd : node.Node) {A B C : Simplicity.Ty}
    (hsrc_lt : nd.src_ty.val < ty_len.val)
    (hsrc_eq : tyDenote ⟨nd.src_ty.val, hsrc_lt⟩ = .prod (.sum A B) C)
    (hop : nd.op = node.OP_ASSERTL)
    {P : Nat} (hst_len : regs.stack_len.val = P + 1) (hP_lt : P < cs.length)
    (hP2 : P + 2 ≤ min cs.length U32.max)
    (progL : Simplicity.BitMachine.Program) (stepsL : Nat)
    (hfuel : 2 + stepsL ≤ rem.val)
    (iP : Std.U32) (hiP : iP.val = P)
    (hstep_case : bit_machine.exec_step tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hP_lt) =
        (do let (r1, rf1, cs1, regs1) ← bit_machine.exec_case tys ty_len nd cells rf cs { regs with stack_len := iP }
            ok (r1, cells, rf1, wf, cs1, regs1)))
    (hno_crash :
      Simplicity.BitMachine.exec
        (.branch (Simplicity.BitMachine.bump (1 + Simplicity.Ty.padL A B) progL) .abort) s ≠ .crashed)
    (hih_L : ∀ (rf1 : Slice bit_machine.Frame) (cs2 : Slice bit_machine.CallStep)
        (regs2 : bit_machine.Regs) (rem1 : Std.U32) (s₁ : Simplicity.BitMachine.RunState)
        (hst1 : RefinesState cells rf1 wf regs2 s₁),
      rf1.length = rf.length → (hcs2_len : cs2.length = cs.length) →
      Simplicity.BitMachine.runStateCells s₁ = Simplicity.BitMachine.runStateCells s →
      Simplicity.BitMachine.runStateFrames s₁ = Simplicity.BitMachine.runStateFrames s →
      regs2.stack_len.val = P + 2 → stepsL ≤ rem1.val →
      (∀ (hP1 : P + 1 < cs2.length), cs2.val[P + 1]'hP1 = { tag := bit_machine.STEP_GOTO, arg := nd.left }) →
      Simplicity.BitMachine.exec progL s₁ ≠ .crashed →
      LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
        cells rf1 wf cs2 regs2 rem1 s₁ hst1 (P + 1) stepsL (by omega)
        (Simplicity.BitMachine.exec progL s₁)) :
    LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs regs rem s hst P (2 + stepsL) (by omega)
      (Simplicity.BitMachine.exec
        (.branch (Simplicity.BitMachine.bump (1 + Simplicity.Ty.padL A B) progL) .abort) s) := by
  have hstP : RefinesState cells rf wf { regs with stack_len := iP } s := hst.with_stack_len iP
  cases hnext : s.activeReadFrame.nextData with
  | nil =>
    exfalso; apply hno_crash; conv => lhs; unfold Simplicity.BitMachine.exec; simp only [hnext]
  | cons c0 rest =>
    cases c0 with
    | none =>
      exfalso; apply hno_crash; conv => lhs; unfold Simplicity.BitMachine.exec; simp only [hnext]
    | some bit =>
      cases bit with
      | false =>
        have hbr_eq : Simplicity.BitMachine.exec
            (.branch (Simplicity.BitMachine.bump (1 + Simplicity.Ty.padL A B) progL) .abort) s =
            Simplicity.BitMachine.exec (Simplicity.BitMachine.bump (1 + Simplicity.Ty.padL A B) progL) s := by
          conv => lhs; unfold Simplicity.BitMachine.exec; simp only [hnext]
        rw [hbr_eq] at hno_crash ⊢
        have hne_ar : nd.op ≠ node.OP_ASSERTR := by
          rw [hop]; exact u32_ne_of_val_ne (by rw [op_assertl_val, op_assertr_val]; omega)
        refine exec_case_left_branch_refines cs rem hwf_ty hst nd hsrc_lt hsrc_eq hne_ar hnext
          hst_len hP_lt hP2 (childSteps := stepsL) (Nat.le_refl _) hfuel iP hiP hstep_case hno_crash ?_
        intro rf1 cs2 regs2 rem1 s₁ hst1 hrf1_len hcs2_len hct1 hrl1 hwl1 hsl1 hrem1 hgoto hnc_child
        have hs1_cells : Simplicity.BitMachine.runStateCells s₁ = Simplicity.BitMachine.runStateCells s := by
          rw [← hst1.cell_top_eq, hct1, hst.cell_top_eq]
        have hs1_frames : Simplicity.BitMachine.runStateFrames s₁ = Simplicity.BitMachine.runStateFrames s := by
          rw [← hst1.frames_eq, hrl1, hwl1, hst.frames_eq]
        exact hih_L rf1 cs2 regs2 rem1 s₁ hst1 hrf1_len hcs2_len hs1_cells hs1_frames hsl1 (by omega) hgoto hnc_child
      | true =>
        have hbr_eq : Simplicity.BitMachine.exec
            (.branch (Simplicity.BitMachine.bump (1 + Simplicity.Ty.padL A B) progL) .abort) s = .aborted := by
          conv => lhs; unfold Simplicity.BitMachine.exec
          simp only [hnext]; rfl
        rw [hbr_eq]
        have herr := exec_case_assertl_err hwf_ty (cs := cs) hstP nd hsrc_lt hsrc_eq hop hnext
        have hstep : bit_machine.exec_step tys ty_len nodes roots node_len witness_bits word_bits
            cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hP_lt) =
            ok (core.result.Result.Err bit_machine.ExecError.AssertFailed, cells, rf, wf, cs,
              { regs with stack_len := iP }) := by
          rw [hstep_case, herr, bind_tc_ok]; rfl
        have hloop_err := exec_into_loop_step_err rem hst_len hP_lt (by omega) iP hiP hstep
        exact ⟨cells, rf, wf, cs, { regs with stack_len := iP },
          bit_machine.ExecError.AssertFailed, hloop_err, Or.inl rfl⟩

private theorem exec_assertr_node_refines
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {witness_bits word_bits cells : Slice Std.U8}
    {rf wf : Slice bit_machine.Frame} (cs : Slice bit_machine.CallStep)
    {regs : bit_machine.Regs} (rem : Std.U32)
    {s : Simplicity.BitMachine.RunState}
    (hwf_ty : WfTyArena tys tmrs ty_len.val tyDenote)
    (hst : RefinesState cells rf wf regs s)
    (nd : node.Node) {A B C : Simplicity.Ty}
    (hsrc_lt : nd.src_ty.val < ty_len.val)
    (hsrc_eq : tyDenote ⟨nd.src_ty.val, hsrc_lt⟩ = .prod (.sum A B) C)
    (hop : nd.op = node.OP_ASSERTR)
    {P : Nat} (hst_len : regs.stack_len.val = P + 1) (hP_lt : P < cs.length)
    (hP2 : P + 2 ≤ min cs.length U32.max)
    (progR : Simplicity.BitMachine.Program) (stepsR : Nat)
    (hfuel : 2 + stepsR ≤ rem.val)
    (iP : Std.U32) (hiP : iP.val = P)
    (hstep_case : bit_machine.exec_step tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hP_lt) =
        (do let (r1, rf1, cs1, regs1) ← bit_machine.exec_case tys ty_len nd cells rf cs { regs with stack_len := iP }
            ok (r1, cells, rf1, wf, cs1, regs1)))
    (hno_crash :
      Simplicity.BitMachine.exec
        (.branch .abort (Simplicity.BitMachine.bump (1 + Simplicity.Ty.padR A B) progR)) s ≠ .crashed)
    (hih_R : ∀ (rf1 : Slice bit_machine.Frame) (cs2 : Slice bit_machine.CallStep)
        (regs2 : bit_machine.Regs) (rem1 : Std.U32) (s₁ : Simplicity.BitMachine.RunState)
        (hst1 : RefinesState cells rf1 wf regs2 s₁),
      rf1.length = rf.length → (hcs2_len : cs2.length = cs.length) →
      Simplicity.BitMachine.runStateCells s₁ = Simplicity.BitMachine.runStateCells s →
      Simplicity.BitMachine.runStateFrames s₁ = Simplicity.BitMachine.runStateFrames s →
      regs2.stack_len.val = P + 2 → stepsR ≤ rem1.val →
      (∀ (hP1 : P + 1 < cs2.length), cs2.val[P + 1]'hP1 = { tag := bit_machine.STEP_GOTO, arg := nd.right }) →
      Simplicity.BitMachine.exec progR s₁ ≠ .crashed →
      LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
        cells rf1 wf cs2 regs2 rem1 s₁ hst1 (P + 1) stepsR (by omega)
        (Simplicity.BitMachine.exec progR s₁)) :
    LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs regs rem s hst P (2 + stepsR) (by omega)
      (Simplicity.BitMachine.exec
        (.branch .abort (Simplicity.BitMachine.bump (1 + Simplicity.Ty.padR A B) progR)) s) := by
  have hstP : RefinesState cells rf wf { regs with stack_len := iP } s := hst.with_stack_len iP
  cases hnext : s.activeReadFrame.nextData with
  | nil =>
    exfalso; apply hno_crash; conv => lhs; unfold Simplicity.BitMachine.exec; simp only [hnext]
  | cons c0 rest =>
    cases c0 with
    | none =>
      exfalso; apply hno_crash; conv => lhs; unfold Simplicity.BitMachine.exec; simp only [hnext]
    | some bit =>
      cases bit with
      | false =>
        have hbr_eq : Simplicity.BitMachine.exec
            (.branch .abort (Simplicity.BitMachine.bump (1 + Simplicity.Ty.padR A B) progR)) s = .aborted := by
          conv => lhs; unfold Simplicity.BitMachine.exec
          simp only [hnext]; rfl
        rw [hbr_eq]
        have herr := exec_case_assertr_err hwf_ty (cs := cs) hstP nd hsrc_lt hsrc_eq hop hnext
        have hstep : bit_machine.exec_step tys ty_len nodes roots node_len witness_bits word_bits
            cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hP_lt) =
            ok (core.result.Result.Err bit_machine.ExecError.AssertFailed, cells, rf, wf, cs,
              { regs with stack_len := iP }) := by
          rw [hstep_case, herr, bind_tc_ok]; rfl
        have hloop_err := exec_into_loop_step_err rem hst_len hP_lt (by omega) iP hiP hstep
        exact ⟨cells, rf, wf, cs, { regs with stack_len := iP },
          bit_machine.ExecError.AssertFailed, hloop_err, Or.inl rfl⟩
      | true =>
        have hbr_eq : Simplicity.BitMachine.exec
            (.branch .abort (Simplicity.BitMachine.bump (1 + Simplicity.Ty.padR A B) progR)) s =
            Simplicity.BitMachine.exec (Simplicity.BitMachine.bump (1 + Simplicity.Ty.padR A B) progR) s := by
          conv => lhs; unfold Simplicity.BitMachine.exec; simp only [hnext]
        rw [hbr_eq] at hno_crash ⊢
        have hne_al : nd.op ≠ node.OP_ASSERTL := by
          rw [hop]; exact u32_ne_of_val_ne (by rw [op_assertr_val, op_assertl_val]; omega)
        refine exec_case_right_branch_refines cs rem hwf_ty hst nd hsrc_lt hsrc_eq hne_al hnext
          hst_len hP_lt hP2 (childSteps := stepsR) (Nat.le_refl _) hfuel iP hiP hstep_case hno_crash ?_
        intro rf1 cs2 regs2 rem1 s₁ hst1 hrf1_len hcs2_len hct1 hrl1 hwl1 hsl1 hrem1 hgoto hnc_child
        have hs1_cells : Simplicity.BitMachine.runStateCells s₁ = Simplicity.BitMachine.runStateCells s := by
          rw [← hst1.cell_top_eq, hct1, hst.cell_top_eq]
        have hs1_frames : Simplicity.BitMachine.runStateFrames s₁ = Simplicity.BitMachine.runStateFrames s := by
          rw [← hst1.frames_eq, hrl1, hwl1, hst.frames_eq]
        exact hih_R rf1 cs2 regs2 rem1 s₁ hst1 hrf1_len hcs2_len hs1_cells hs1_frames hsl1 (by omega) hgoto hnc_child

/-! #### Opcode dispatch lemmas for `bit_machine.exec_node` -/

private theorem exec_node_op_unit
    {tys : Slice types.TyEntry} {ty_len : Std.Usize}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {witness_bits word_bits cells : Slice Std.U8}
    {rf wf : Slice bit_machine.Frame} {cs : Slice bit_machine.CallStep}
    {regs : bit_machine.Regs} {idx : Std.U32} {nd : node.Node}
    (hna : bit_machine.node_at nodes node_len idx = ok (core.result.Result.Ok nd))
    (hop : nd.op = node.OP_UNIT) :
    bit_machine.exec_node tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs regs idx =
      ok (core.result.Result.Ok (), cells, rf, wf, cs, regs) := by
  unfold bit_machine.exec_node
  rw [hna, bind_tc_ok]; dsimp only; rw [hop]
  simp only [↓reduceIte]

private theorem exec_node_op_iden
    {tys : Slice types.TyEntry} {ty_len : Std.Usize}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {witness_bits word_bits cells cells1 : Slice Std.U8}
    {rf wf wf1 : Slice bit_machine.Frame} {cs : Slice bit_machine.CallStep}
    {regs : bit_machine.Regs} {idx w : Std.U32} {nd : node.Node}
    (hna : bit_machine.node_at nodes node_len idx = ok (core.result.Result.Ok nd))
    (hop : nd.op = node.OP_IDEN)
    (hw : bit_machine.ty_width tys ty_len nd.src_ty = ok (core.result.Result.Ok w))
    (hcp : bit_machine.copy cells rf wf regs w = ok (core.result.Result.Ok (), cells1, wf1)) :
    bit_machine.exec_node tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs regs idx =
      ok (core.result.Result.Ok (), cells1, rf, wf1, cs, regs) := by
  unfold bit_machine.exec_node
  rw [hna, bind_tc_ok]; dsimp only; rw [hop]
  simp only [u32_eq_iff, op_iden_val, op_unit_val, Nat.reduceEqDiff, ↓reduceIte,
    hw, hcp, bind_tc_ok, uncurry]

private theorem exec_node_op_injl
    {tys : Slice types.TyEntry} {ty_len : Std.Usize}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {witness_bits word_bits cells : Slice Std.U8}
    {rf wf : Slice bit_machine.Frame} {cs : Slice bit_machine.CallStep}
    {regs : bit_machine.Regs} {idx : Std.U32} {nd : node.Node}
    (hna : bit_machine.node_at nodes node_len idx = ok (core.result.Result.Ok nd))
    (hop : nd.op = node.OP_INJL) :
    bit_machine.exec_node tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs regs idx =
      (do let (r1, cells1, wf1, cs1, regs1) ← bit_machine.exec_inj tys ty_len nd cells wf cs regs 0#u8
          ok (r1, cells1, rf, wf1, cs1, regs1)) := by
  unfold bit_machine.exec_node
  rw [hna, bind_tc_ok]; dsimp only; rw [hop]
  simp only [u32_eq_iff, op_injl_val, op_unit_val, op_iden_val, Nat.reduceEqDiff, ↓reduceIte]

private theorem exec_node_op_injr
    {tys : Slice types.TyEntry} {ty_len : Std.Usize}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {witness_bits word_bits cells : Slice Std.U8}
    {rf wf : Slice bit_machine.Frame} {cs : Slice bit_machine.CallStep}
    {regs : bit_machine.Regs} {idx : Std.U32} {nd : node.Node}
    (hna : bit_machine.node_at nodes node_len idx = ok (core.result.Result.Ok nd))
    (hop : nd.op = node.OP_INJR) :
    bit_machine.exec_node tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs regs idx =
      (do let (r1, cells1, wf1, cs1, regs1) ← bit_machine.exec_inj tys ty_len nd cells wf cs regs 1#u8
          ok (r1, cells1, rf, wf1, cs1, regs1)) := by
  unfold bit_machine.exec_node
  rw [hna, bind_tc_ok]; dsimp only; rw [hop]
  simp only [u32_eq_iff, op_injr_val, op_unit_val, op_iden_val, op_injl_val, Nat.reduceEqDiff, ↓reduceIte]

private theorem exec_node_op_take
    {tys : Slice types.TyEntry} {ty_len : Std.Usize}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {witness_bits word_bits cells : Slice Std.U8}
    {rf wf : Slice bit_machine.Frame} {cs cs1 : Slice bit_machine.CallStep}
    {regs regs1 : bit_machine.Regs} {idx : Std.U32} {nd : node.Node}
    (hna : bit_machine.node_at nodes node_len idx = ok (core.result.Result.Ok nd))
    (hop : nd.op = node.OP_TAKE)
    (hp : bit_machine.push cs regs bit_machine.STEP_GOTO nd.left = ok (core.result.Result.Ok (), cs1, regs1)) :
    bit_machine.exec_node tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs regs idx =
      ok (core.result.Result.Ok (), cells, rf, wf, cs1, regs1) := by
  unfold bit_machine.exec_node
  rw [hna, bind_tc_ok]; dsimp only; rw [hop]
  simp only [u32_eq_iff, op_take_val, op_unit_val, op_iden_val, op_injl_val, op_injr_val,
    Nat.reduceEqDiff, ↓reduceIte, hp, bind_tc_ok, uncurry]

private theorem exec_node_op_drop
    {tys : Slice types.TyEntry} {ty_len : Std.Usize}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {witness_bits word_bits cells : Slice Std.U8}
    {rf rf1 wf : Slice bit_machine.Frame} {cs cs1 cs2 : Slice bit_machine.CallStep}
    {regs rg1 regs2 : bit_machine.Regs} {idx aIdx bIdx wA : Std.U32} {nd : node.Node}
    (hna : bit_machine.node_at nodes node_len idx = ok (core.result.Result.Ok nd))
    (hop : nd.op = node.OP_DROP)
    (hsp : bit_machine.ty_split tys ty_len nd.src_ty types.TY_PROD = ok (core.result.Result.Ok (aIdx, bIdx)))
    (hwA : bit_machine.ty_width tys ty_len aIdx = ok (core.result.Result.Ok wA))
    (hfwd : bit_machine.fwd rf regs wA = ok (core.result.Result.Ok (), rf1))
    (hp1 : bit_machine.push cs regs bit_machine.STEP_BACK wA = ok (core.result.Result.Ok (), cs1, rg1))
    (hp2 : bit_machine.push cs1 rg1 bit_machine.STEP_GOTO nd.left = ok (core.result.Result.Ok (), cs2, regs2)) :
    bit_machine.exec_node tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs regs idx =
      ok (core.result.Result.Ok (), cells, rf1, wf, cs2, regs2) := by
  unfold bit_machine.exec_node
  rw [hna, bind_tc_ok]; dsimp only; rw [hop]
  simp only [u32_eq_iff, op_drop_val, op_unit_val, op_iden_val, op_injl_val, op_injr_val,
    op_take_val, Nat.reduceEqDiff, ↓reduceIte]
  unfold bit_machine.exec_drop
  simp only [hsp, hwA, hfwd, hp1, hp2, bind_tc_ok, uncurry]

private theorem exec_node_op_comp
    {tys : Slice types.TyEntry} {ty_len : Std.Usize}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {witness_bits word_bits cells : Slice Std.U8}
    {rf wf wf1 : Slice bit_machine.Frame} {cs cs1 : Slice bit_machine.CallStep}
    {regs regs1 : bit_machine.Regs} {idx : Std.U32} {nd : node.Node}
    (hna : bit_machine.node_at nodes node_len idx = ok (core.result.Result.Ok nd))
    (hop : nd.op = node.OP_COMP)
    (hcomp : bit_machine.exec_comp tys ty_len nodes node_len nd (Slice.len cells) (Slice.len rf) wf cs regs =
      ok (core.result.Result.Ok (), wf1, cs1, regs1)) :
    bit_machine.exec_node tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs regs idx =
      ok (core.result.Result.Ok (), cells, rf, wf1, cs1, regs1) := by
  unfold bit_machine.exec_node
  rw [hna, bind_tc_ok]; dsimp only; rw [hop]
  simp only [u32_eq_iff, op_comp_val, op_unit_val, op_iden_val, op_injl_val, op_injr_val,
    op_take_val, op_drop_val, Nat.reduceEqDiff, ↓reduceIte,
    slice_len_ok, bind_tc_ok, hcomp, uncurry]

private theorem exec_node_op_case
    {tys : Slice types.TyEntry} {ty_len : Std.Usize}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {witness_bits word_bits cells : Slice Std.U8}
    {rf wf : Slice bit_machine.Frame} {cs : Slice bit_machine.CallStep}
    {regs : bit_machine.Regs} {idx : Std.U32} {nd : node.Node}
    (hna : bit_machine.node_at nodes node_len idx = ok (core.result.Result.Ok nd))
    (hop : nd.op = node.OP_CASE ∨ nd.op = node.OP_ASSERTL ∨ nd.op = node.OP_ASSERTR) :
    bit_machine.exec_node tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs regs idx =
      (do let (r1, rf1, cs1, regs1) ← bit_machine.exec_case tys ty_len nd cells rf cs regs
          ok (r1, cells, rf1, wf, cs1, regs1)) := by
  unfold bit_machine.exec_node
  rw [hna, bind_tc_ok]; dsimp only
  rcases hop with hop | hop | hop <;> rw [hop] <;>
    simp only [u32_eq_iff, op_case_val, op_assertl_val, op_assertr_val, op_unit_val, op_iden_val,
      op_injl_val, op_injr_val, op_take_val, op_drop_val, op_comp_val, Nat.reduceEqDiff, ↓reduceIte]

private theorem exec_node_op_pair
    {tys : Slice types.TyEntry} {ty_len : Std.Usize}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {witness_bits word_bits cells : Slice Std.U8}
    {rf wf : Slice bit_machine.Frame} {cs cs1 cs2 : Slice bit_machine.CallStep}
    {regs rg1 regs2 : bit_machine.Regs} {idx : Std.U32} {nd : node.Node}
    (hna : bit_machine.node_at nodes node_len idx = ok (core.result.Result.Ok nd))
    (hop : nd.op = node.OP_PAIR)
    (hp1 : bit_machine.push cs regs bit_machine.STEP_GOTO nd.right = ok (core.result.Result.Ok (), cs1, rg1))
    (hp2 : bit_machine.push cs1 rg1 bit_machine.STEP_GOTO nd.left = ok (core.result.Result.Ok (), cs2, regs2)) :
    bit_machine.exec_node tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs regs idx =
      ok (core.result.Result.Ok (), cells, rf, wf, cs2, regs2) := by
  unfold bit_machine.exec_node
  rw [hna, bind_tc_ok]; dsimp only; rw [hop]
  simp only [u32_eq_iff, op_pair_val, op_unit_val, op_iden_val, op_injl_val, op_injr_val,
    op_take_val, op_drop_val, op_comp_val, op_case_val, op_assertl_val, op_assertr_val,
    Nat.reduceEqDiff, ↓reduceIte, hp1, hp2, bind_tc_ok, uncurry]

private theorem exec_node_op_disconnect
    {tys : Slice types.TyEntry} {ty_len : Std.Usize}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {witness_bits word_bits cells : Slice Std.U8}
    {rf wf : Slice bit_machine.Frame} {cs : Slice bit_machine.CallStep}
    {regs : bit_machine.Regs} {idx : Std.U32} {nd : node.Node}
    (hna : bit_machine.node_at nodes node_len idx = ok (core.result.Result.Ok nd))
    (hop : nd.op = node.OP_DISCONNECT) :
    bit_machine.exec_node tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs regs idx =
      bit_machine.exec_disconnect tys ty_len nodes roots node_len nd cells rf wf cs regs := by
  unfold bit_machine.exec_node
  rw [hna, bind_tc_ok]; dsimp only; rw [hop]
  simp only [u32_eq_iff, op_disconnect_val, op_unit_val, op_iden_val, op_injl_val, op_injr_val,
    op_take_val, op_drop_val, op_comp_val, op_case_val, op_assertl_val, op_assertr_val,
    op_pair_val, Nat.reduceEqDiff, ↓reduceIte]

private theorem exec_node_op_witness
    {tys : Slice types.TyEntry} {ty_len : Std.Usize}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {witness_bits word_bits cells cells1 : Slice Std.U8}
    {rf wf wf1 : Slice bit_machine.Frame} {cs : Slice bit_machine.CallStep}
    {regs : bit_machine.Regs} {idx w : Std.U32} {nd : node.Node}
    (hna : bit_machine.node_at nodes node_len idx = ok (core.result.Result.Ok nd))
    (hop : nd.op = node.OP_WITNESS)
    (hw : bit_machine.ty_width tys ty_len nd.tgt_ty = ok (core.result.Result.Ok w))
    (hr : nd.right = w)
    (hwb : bit_machine.write_buf cells wf regs witness_bits nd.left w = ok (core.result.Result.Ok (), cells1, wf1)) :
    bit_machine.exec_node tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs regs idx =
      ok (core.result.Result.Ok (), cells1, rf, wf1, cs, regs) := by
  unfold bit_machine.exec_node
  rw [hna, bind_tc_ok]; dsimp only; rw [hop]
  have hne_f : (nd.right != w) = false := by simp [hr]
  simp only [u32_eq_iff, op_witness_val, op_unit_val, op_iden_val, op_injl_val, op_injr_val,
    op_take_val, op_drop_val, op_comp_val, op_case_val, op_assertl_val, op_assertr_val,
    op_pair_val, op_disconnect_val, Nat.reduceEqDiff, Bool.false_eq_true, ↓reduceIte,
    hw, hne_f, hwb, bind_tc_ok, uncurry]

private theorem exec_node_op_word
    {tys : Slice types.TyEntry} {ty_len : Std.Usize}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {witness_bits word_bits cells cells1 : Slice Std.U8}
    {rf wf wf1 : Slice bit_machine.Frame} {cs : Slice bit_machine.CallStep}
    {regs : bit_machine.Regs} {idx w : Std.U32} {nd : node.Node}
    (hna : bit_machine.node_at nodes node_len idx = ok (core.result.Result.Ok nd))
    (hop : nd.op = node.OP_WORD)
    (hw : bit_machine.ty_width tys ty_len nd.tgt_ty = ok (core.result.Result.Ok w))
    (hwb : bit_machine.write_buf cells wf regs word_bits nd.left w = ok (core.result.Result.Ok (), cells1, wf1)) :
    bit_machine.exec_node tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs regs idx =
      ok (core.result.Result.Ok (), cells1, rf, wf1, cs, regs) := by
  unfold bit_machine.exec_node
  rw [hna, bind_tc_ok]; dsimp only; rw [hop]
  simp only [u32_eq_iff, op_word_val, op_unit_val, op_iden_val, op_injl_val, op_injr_val,
    op_take_val, op_drop_val, op_comp_val, op_case_val, op_assertl_val, op_assertr_val,
    op_pair_val, op_disconnect_val, op_witness_val, Nat.reduceEqDiff, ↓reduceIte,
    hw, hwb, bind_tc_ok, uncurry]

private theorem exec_node_op_fail
    {tys : Slice types.TyEntry} {ty_len : Std.Usize}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {witness_bits word_bits cells : Slice Std.U8}
    {rf wf : Slice bit_machine.Frame} {cs : Slice bit_machine.CallStep}
    {regs : bit_machine.Regs} {idx : Std.U32} {nd : node.Node}
    (hna : bit_machine.node_at nodes node_len idx = ok (core.result.Result.Ok nd))
    (hop : nd.op = node.OP_FAIL) :
    bit_machine.exec_node tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs regs idx =
      ok (core.result.Result.Err bit_machine.ExecError.FailNode, cells, rf, wf, cs, regs) := by
  unfold bit_machine.exec_node
  rw [hna, bind_tc_ok]; dsimp only; rw [hop]
  simp only [u32_eq_iff, op_fail_val, op_unit_val, op_iden_val, op_injl_val, op_injr_val,
    op_take_val, op_drop_val, op_comp_val, op_case_val, op_assertl_val, op_assertr_val,
    op_pair_val, op_disconnect_val, op_witness_val, op_word_val, Nat.reduceEqDiff, ↓reduceIte]

private theorem exec_node_op_jet
    {tys : Slice types.TyEntry} {ty_len : Std.Usize}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {witness_bits word_bits cells cells1 : Slice Std.U8}
    {rf wf wf1 : Slice bit_machine.Frame} {cs : Slice bit_machine.CallStep}
    {regs : bit_machine.Regs} {idx : Std.U32} {nd : node.Node}
    {res : core.result.Result Unit bit_machine.ExecError}
    (hna : bit_machine.node_at nodes node_len idx = ok (core.result.Result.Ok nd))
    (hop : nd.op = node.OP_JET)
    (hjet : bit_machine.exec_jet tys ty_len nd cells rf wf regs = ok (res, cells1, wf1)) :
    bit_machine.exec_node tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs regs idx =
      ok (res, cells1, rf, wf1, cs, regs) := by
  unfold bit_machine.exec_node
  rw [hna, bind_tc_ok]; dsimp only; rw [hop]
  simp only [u32_eq_iff, op_jet_val, op_unit_val, op_iden_val, op_injl_val, op_injr_val,
    op_take_val, op_drop_val, op_comp_val, op_case_val, op_assertl_val, op_assertr_val,
    op_pair_val, op_disconnect_val, op_witness_val, op_word_val, op_fail_val,
    Nat.reduceEqDiff, ↓reduceIte, hjet, bind_tc_ok, uncurry]

/-- Single-step refinement of `bit_machine.exec_jet` against
`Simplicity.BitMachine.exec (Simplicity.BitMachine.translate js env (.jet j))` for any
`CoreJetCompatible js env jetId` jet family (handling both succeeding and aborting jets). -/
private theorem exec_jet_refines_exec
    {J : Simplicity.Ty → Simplicity.Ty → Type} {Env : Type}
    {js : Simplicity.JetSem J Env} {env : Env}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    (hjets : CoreJetCompatible js env jetId)
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    (hwf_ty : WfTyArena tys tmrs ty_len.val tyDenote)
    {cells : Slice Std.U8} {rf wf : Slice bit_machine.Frame} {regs : bit_machine.Regs}
    {s : Simplicity.BitMachine.RunState}
    (hst : RefinesState cells rf wf regs s)
    (nd : node.Node) {A B : Simplicity.Ty} (j : J A B)
    (hsrc_lt : nd.src_ty.val < ty_len.val) (htgt_lt : nd.tgt_ty.val < ty_len.val)
    (hsrc_den : tyDenote ⟨nd.src_ty.val, hsrc_lt⟩ = A)
    (htgt_den : tyDenote ⟨nd.tgt_ty.val, htgt_lt⟩ = B)
    (haux : nd.aux0 = jetId j)
    (hno_crash : Simplicity.BitMachine.exec (Simplicity.BitMachine.translate js env (.jet j)) s ≠ .crashed) :
    match Simplicity.BitMachine.exec (Simplicity.BitMachine.translate js env (.jet j)) s with
    | .crashed => False
    | .aborted =>
        bit_machine.exec_jet tys ty_len nd cells rf wf regs =
          ok (core.result.Result.Err bit_machine.ExecError.JetFailed, cells, wf)
    | .running s' =>
        let w := wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by
          have := hst.write_len_eq; have := hst.write_len_le; omega)
        ∃ cells' wf' c,
          bit_machine.exec_jet tys ty_len nd cells rf wf regs =
            ok (core.result.Result.Ok (), cells', wf') ∧
          RefinesState cells' rf wf' regs s' ∧
          cells'.length = cells.length ∧
          ∃ (hwf'_len : wf'.length = wf.length),
          c.val = w.cursor.val + B.bitSize ∧
          (∀ k (hk : k < regs.write_len.val - 1),
            wf'.val[k]'(show k < wf'.length by have := hst.write_len_le; omega) =
              wf.val[k]'(show k < wf.length by have := hst.write_len_le; omega)) ∧
          wf'.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf'.length by
            have := hst.write_len_eq; have := hst.write_len_le; omega) =
            { w with cursor := c, _pad := 0#u32 } ∧
          (∀ q, ¬ (w.cursor.val ≤ q ∧ q < w.cursor.val + B.bitSize) →
            bitAt cells' q = bitAt cells q) := by
  have hr_pos : 1 ≤ regs.read_len.val := by have := hst.read_len_eq; omega
  have hw_pos : 1 ≤ regs.write_len.val := by have := hst.write_len_eq; omega
  have hr_lt : regs.read_len.val - 1 < rf.length := by have := hst.read_len_le; omega
  have hw_lt : regs.write_len.val - 1 < wf.length := by have := hst.write_len_le; omega
  let r := rf.val[regs.read_len.val - 1]'hr_lt
  let w := wf.val[regs.write_len.val - 1]'hw_lt
  have hr_match : ReadFrameMatches cells r s.activeReadFrame := hst.active_read
  have hw_match : WriteFrameMatches cells w s.activeWriteFrame := hst.active_write
  simp only [Simplicity.BitMachine.translate, Simplicity.BitMachine.exec] at hno_crash ⊢
  split at hno_crash
  · rename_i hcond
    rw [if_pos hcond]
    rcases hcond with ⟨hr_next, hw_empty⟩
    cases hdec : Simplicity.BitMachine.decode A (s.activeReadFrame.nextData.take A.bitSize) with
    | none => simp only [hdec] at hno_crash; exact False.elim (hno_crash rfl)
    | some a =>
      simp only [hdec] at hno_crash ⊢
      obtain ⟨n, hn, hn_val⟩ := hjets.in_bits j
      obtain ⟨n1, hn1, hn1_val⟩ := hjets.out_bits j
      obtain ⟨wIn, hwIn, hwIn_val⟩ := ty_width_wf hwf_ty hsrc_lt
      obtain ⟨wOut, hwOut, hwOut_val⟩ := ty_width_wf hwf_ty htgt_lt
      have hwIn_eq : wIn = n := by rw [u32_eq_iff, hwIn_val, hsrc_den, hn_val]
      have hwOut_eq : wOut = n1 := by rw [u32_eq_iff, hwOut_val, htgt_den, hn1_val]
      have htop_r : bit_machine.top rf regs.read_len = ok (core.result.Result.Ok r) :=
        top_ok hr_pos hst.read_len_le
      have htop_w : bit_machine.top wf regs.write_len = ok (core.result.Result.Ok w) :=
        top_ok hw_pos hst.write_len_le
      obtain ⟨r6, hr6, hr6_spec⟩ := advance_spec r n
      have hadv_r : r.cursor.val + n.val ≤ r.«end».val := by have := hr_match.end_eq; omega
      rw [if_pos hadv_r] at hr6_spec
      obtain ⟨cr, rfl, _⟩ := hr6_spec
      obtain ⟨r7, hr7, hr7_spec⟩ := advance_spec w n1
      have hadv_w : w.cursor.val + n1.val ≤ w.«end».val := by have := hw_match.end_eq; omega
      rw [if_pos hadv_w] at hr7_spec
      obtain ⟨c, rfl, hc_val⟩ := hr7_spec
      have hr_bound : r.cursor.val + A.bitSize ≤ min (8 * cells.length) U32.max := by
        have hre : r.«end».val ≤ regs.cell_top.val := hst.read_end_le (regs.read_len.val - 1) (by omega)
        have hct := hst.cell_top_le; have hru := u32_val_le_max r.«end»; omega
      have hw_bound : w.cursor.val + B.bitSize ≤ min (8 * cells.length) U32.max := by
        have hwe : w.«end».val ≤ regs.cell_top.val := hst.write_end_le (regs.write_len.val - 1) (by omega)
        have hct := hst.cell_top_le; have hwu := u32_val_le_max w.«end»; omega
      have hin : CellsMatch cells r.cursor.val (Simplicity.BitMachine.encode a) :=
        (hr_match.cells_next.take A.bitSize).of_decode hdec
      obtain ⟨resJ, cells1, hrunJ, hpostJ⟩ := hjets.exec j cells r.cursor w.cursor a hr_bound hw_bound hin
      cases hsem : js.sem j env a with
      | none =>
        simp only [hsem] at hpostJ ⊢
        obtain ⟨rfl, rfl⟩ := hpostJ
        unfold bit_machine.exec_jet
        rw [haux]
        simp only [hn, hn1, hwIn, hwOut, hwIn_eq, hwOut_eq, bne_self_eq_false, Bool.false_eq_true,
          ↓reduceIte, htop_r, htop_w, hr6, hr7, hrunJ, bit_machine.jet_error, bind_tc_ok, uncurry]
      | some b =>
        simp only [hsem] at hpostJ ⊢
        obtain ⟨⟨nRet, rfl, _⟩, hclen1, hcm1, hpres1⟩ := hpostJ
        have henc_len : (Simplicity.BitMachine.encode b).length = B.bitSize :=
          Simplicity.BitMachine.encode_length b
        rw [if_pos henc_len]
        obtain ⟨idx, hidx, hset⟩ :=
          set_top_ok (frames := wf) { w with cursor := c, _pad := 0#u32 } hw_pos hst.write_len_le
        refine ⟨cells1, wf.set idx { w with cursor := c, _pad := 0#u32 }, c, ?_, ?_, hclen1,
          Slice.set_length _ _ _, show c.val = w.cursor.val + B.bitSize by omega, ?_, ?_,
          fun q hq => hpres1 q (by change ¬ (w.cursor.val ≤ q ∧ q < w.cursor.val + B.bitSize) at hq; omega)⟩
        · unfold bit_machine.exec_jet
          rw [haux]
          simp only [hn, hn1, hwIn, hwOut, hwIn_eq, hwOut_eq, bne_self_eq_false, Bool.false_eq_true,
            ↓reduceIte, htop_r, htop_w, hr6, hr7, hrunJ, with_cursor_eq, hset, bind_tc_ok, uncurry]
        · have hst' := hst.advance_write (Simplicity.BitMachine.encode b) (by omega) hclen1 c idx hidx
            (show c.val = w.cursor.val + (Simplicity.BitMachine.encode b).length by omega)
            hcm1 (fun q hq => hpres1 q (by change ¬ (w.cursor.val ≤ q ∧ q < w.cursor.val + (Simplicity.BitMachine.encode b).length) at hq; omega))
          simpa only [henc_len] using hst'
        · intro k hk
          simp [Slice.set_val_eq, hidx, show regs.write_len.val - 1 ≠ k by omega]
        · simp [Slice.set_val_eq, hidx, w]
  · exact False.elim (hno_crash rfl)

private theorem exec_jet_node_refines
    {J : Simplicity.Ty → Simplicity.Ty → Type} {Env : Type}
    {js : Simplicity.JetSem J Env} {env : Env}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    (hjets : CoreJetCompatible js env jetId)
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {witness_bits word_bits cells : Slice Std.U8}
    {rf wf : Slice bit_machine.Frame} (cs : Slice bit_machine.CallStep)
    {regs : bit_machine.Regs} (rem : Std.U32)
    {s : Simplicity.BitMachine.RunState}
    (hwf_ty : WfTyArena tys tmrs ty_len.val tyDenote)
    (hst : RefinesState cells rf wf regs s)
    (nd : node.Node) {idx : Std.U32}
    (hna : bit_machine.node_at nodes node_len idx = ok (core.result.Result.Ok nd))
    (hop : nd.op = node.OP_JET)
    {A B : Simplicity.Ty} (j : J A B)
    (hsrc_lt : nd.src_ty.val < ty_len.val) (htgt_lt : nd.tgt_ty.val < ty_len.val)
    (hsrc_den : tyDenote ⟨nd.src_ty.val, hsrc_lt⟩ = A)
    (htgt_den : tyDenote ⟨nd.tgt_ty.val, htgt_lt⟩ = B)
    (haux : nd.aux0 = jetId j)
    {P : Nat} (hst_len : regs.stack_len.val = P + 1) (hP_lt : P < cs.length)
    (htop_step : cs.val[P]'hP_lt = { tag := bit_machine.STEP_GOTO, arg := idx })
    (hfuel : 1 ≤ rem.val)
    (iP : Std.U32) (hiP : iP.val = P)
    (hno_crash : Simplicity.BitMachine.exec (Simplicity.BitMachine.translate js env (.jet j)) s ≠ .crashed) :
    LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs regs rem s hst P 1 (by omega)
      (Simplicity.BitMachine.exec (Simplicity.BitMachine.translate js env (.jet j)) s) := by
  have hstP : RefinesState cells rf wf { regs with stack_len := iP } s := hst.with_stack_len iP
  have hjet_ref := exec_jet_refines_exec hjets hwf_ty hstP nd j hsrc_lt htgt_lt
    hsrc_den htgt_den haux hno_crash
  cases hex : Simplicity.BitMachine.exec (Simplicity.BitMachine.translate js env (.jet j)) s with
  | crashed => exact False.elim (hno_crash hex)
  | aborted =>
    rw [hex] at hjet_ref
    have hstep : bit_machine.exec_step tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hP_lt) =
        ok (core.result.Result.Err bit_machine.ExecError.JetFailed, cells, rf, wf, cs,
          { regs with stack_len := iP }) := by
      rw [htop_step, exec_step_goto]
      exact exec_node_op_jet hna hop hjet_ref
    have hloop_err := exec_into_loop_step_err rem hst_len hP_lt hfuel iP hiP hstep
    exact ⟨cells, rf, wf, cs, { regs with stack_len := iP },
      bit_machine.ExecError.JetFailed, hloop_err, Or.inr (Or.inr rfl)⟩
  | running s' =>
    rw [hex] at hjet_ref
    obtain ⟨cells1, wf1, c1, hjet_ok, hst1, hclen1, hwf1_len, hc1_val, hwf1_old, hwf1_top, hpres1⟩ :=
      hjet_ref
    dsimp only at hc1_val hwf1_old hwf1_top hpres1
    have hstep : bit_machine.exec_step tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hP_lt) =
        ok (core.result.Result.Ok (), cells1, rf, wf1, cs, { regs with stack_len := iP }) := by
      rw [htop_step, exec_step_goto]
      exact exec_node_op_jet hna hop hjet_ok
    obtain ⟨rem1, hrem1_val, hloop1⟩ := exec_into_loop_step_ok rem hst_len hP_lt hfuel iP hiP hstep
    simp only [LoopRefinesOutcome]
    refine ⟨cells1, rf, wf1, cs, { regs with stack_len := iP }, rem1, c1,
      hloop1, hst1, hclen1, rfl, hwf1_len, rfl, rfl, rfl, rfl, hiP,
      by omega, by omega, fun k _ => rfl, hwf1_old, hwf1_top, by omega, fun k _ => rfl, ?_⟩
    intro q _ hq; exact hpres1 q (by omega)

private theorem exec_write_leaf_node_refines
    {tys : Slice types.TyEntry} {ty_len : Std.Usize}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {witness_bits word_bits cells : Slice Std.U8}
    {rf wf : Slice bit_machine.Frame} (cs : Slice bit_machine.CallStep)
    {regs : bit_machine.Regs} (rem : Std.U32)
    {s : Simplicity.BitMachine.RunState}
    (hst : RefinesState cells rf wf regs s)
    (buf : Slice Std.U8) (off w : Std.U32)
    (payload : List Simplicity.BitMachine.Cell)
    (hlen : payload.length = w.val)
    (hbuf_len : off.val + w.val ≤ 8 * buf.length)
    (hbuf_u32 : off.val + w.val ≤ U32.max)
    (hbuf_match : CellsMatch buf off.val payload)
    {P : Nat} (hst_len : regs.stack_len.val = P + 1) (hP_lt : P < cs.length)
    (hfuel : 1 ≤ rem.val)
    (iP : Std.U32) (hiP : iP.val = P)
    (hstep_of : ∀ {cells1 wf1},
      bit_machine.write_buf cells wf { regs with stack_len := iP } buf off w =
        ok (core.result.Result.Ok (), cells1, wf1) →
      bit_machine.exec_step tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hP_lt) =
        ok (core.result.Result.Ok (), cells1, rf, wf1, cs, { regs with stack_len := iP }))
    (hno_crash : Simplicity.BitMachine.exec (.writeCells payload) s ≠ .crashed) :
    LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs regs rem s hst P 1 (by omega)
      (Simplicity.BitMachine.exec (.writeCells payload) s) := by
  have hstP : RefinesState cells rf wf { regs with stack_len := iP } s := hst.with_stack_len iP
  cases hwr_abs : Simplicity.BitMachine.exec (.writeCells payload) s with
  | crashed => exact False.elim (hno_crash hwr_abs)
  | aborted => simp only [Simplicity.BitMachine.exec] at hwr_abs; split at hwr_abs <;> cases hwr_abs
  | running s' =>
    obtain ⟨cells1, wf1, c1, hwb, hst1, hclen1, hwf1_len, hc1_val, hwf1_old, hwf1_top, hpres1⟩ :=
      write_buf_refines_exec hstP buf off w payload hlen hbuf_len hbuf_u32 hbuf_match hwr_abs
    dsimp only at hc1_val hwf1_old hwf1_top hpres1
    obtain ⟨rem1, hrem1_val, hloop1⟩ :=
      exec_into_loop_step_ok rem hst_len hP_lt hfuel iP hiP (hstep_of hwb)
    simp only [LoopRefinesOutcome]
    refine ⟨cells1, rf, wf1, cs, { regs with stack_len := iP }, rem1, c1,
      hloop1, hst1, hclen1, rfl, hwf1_len, rfl, rfl, rfl, rfl, hiP,
      by omega, by omega, fun k _ => rfl, hwf1_old, hwf1_top, by omega, fun k _ => rfl, ?_⟩
    intro q _ hq; exact hpres1 q (by omega)

private theorem exec_drop_node_refines
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {witness_bits word_bits cells : Slice Std.U8}
    {rf wf : Slice bit_machine.Frame} (cs : Slice bit_machine.CallStep)
    {regs : bit_machine.Regs} (rem : Std.U32)
    {s : Simplicity.BitMachine.RunState}
    (hwf_ty : WfTyArena tys tmrs ty_len.val tyDenote)
    (hst : RefinesState cells rf wf regs s)
    (nd : node.Node) {idx : Std.U32}
    (hna : bit_machine.node_at nodes node_len idx = ok (core.result.Result.Ok nd))
    (hop : nd.op = node.OP_DROP)
    {A B : Simplicity.Ty} (hsrc_lt : nd.src_ty.val < ty_len.val)
    (hsrc_prod : tyDenote ⟨nd.src_ty.val, hsrc_lt⟩ = .prod A B)
    {P : Nat} (hst_len : regs.stack_len.val = P + 1) (hP_lt : P < cs.length)
    (htop_step : cs.val[P]'hP_lt = { tag := bit_machine.STEP_GOTO, arg := idx })
    (hP2 : P + 2 ≤ min cs.length U32.max)
    (prog : Simplicity.BitMachine.Program) (steps : Nat)
    (hfuel : 2 + steps ≤ rem.val)
    (iP : Std.U32) (hiP : iP.val = P)
    (hno_crash : Simplicity.BitMachine.exec (Simplicity.BitMachine.bump A.bitSize prog) s ≠ .crashed)
    (hih : ∀ (rf1 : Slice bit_machine.Frame) (cs2 : Slice bit_machine.CallStep)
        (regs2 : bit_machine.Regs) (rem1 : Std.U32) (s₁ : Simplicity.BitMachine.RunState)
        (hst1 : RefinesState cells rf1 wf regs2 s₁),
      rf1.length = rf.length → (hcs2_len : cs2.length = cs.length) →
      Simplicity.BitMachine.runStateCells s₁ = Simplicity.BitMachine.runStateCells s →
      Simplicity.BitMachine.runStateFrames s₁ = Simplicity.BitMachine.runStateFrames s →
      regs2.stack_len.val = P + 2 → steps ≤ rem1.val →
      (∀ (hP1 : P + 1 < cs2.length), cs2.val[P + 1]'hP1 = { tag := bit_machine.STEP_GOTO, arg := nd.left }) →
      Simplicity.BitMachine.exec prog s₁ ≠ .crashed →
      LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
        cells rf1 wf cs2 regs2 rem1 s₁ hst1 (P + 1) steps (by omega)
        (Simplicity.BitMachine.exec prog s₁)) :
    LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs regs rem s hst P (2 + steps) (by omega)
      (Simplicity.BitMachine.exec (Simplicity.BitMachine.bump A.bitSize prog) s) := by
  have hstP : RefinesState cells rf wf { regs with stack_len := iP } s := hst.with_stack_len iP
  obtain ⟨aIdx, bIdx, ha_lt, _, hsp_prod, hA_eq, _⟩ := ty_split_prod_wf hwf_ty hsrc_lt hsrc_prod
  obtain ⟨wA, hwA, hwA_val⟩ := ty_width_wf hwf_ty ha_lt
  have hwA_eq : wA.val = A.bitSize := by rw [hwA_val, hA_eq]
  cases hfwd_abs : Simplicity.BitMachine.exec (.fwd A.bitSize) s with
  | crashed =>
    exfalso; apply hno_crash
    rw [Simplicity.BitMachine.bump, exec_seq_assoc, exec_seq_crashed_eq hfwd_abs]
  | aborted =>
    simp only [Simplicity.BitMachine.exec] at hfwd_abs; split at hfwd_abs <;> cases hfwd_abs
  | running s₁ =>
    obtain ⟨rf1, cr1, hfwd_ok, hst1, hrf1_len, hcr1_val, hrf1_old, hrf1_top⟩ :=
      fwd_refines_exec hstP wA (by rw [hwA_eq]; exact hfwd_abs)
    obtain ⟨cs1, rg1, hp1, hcs1_len, hct1, hrl1, hwl1, hsl1, hcs1_0, hcs1_pref⟩ :=
      push_ok_at (cs := cs) (regs := { regs with stack_len := iP })
        bit_machine.STEP_BACK wA hiP (by omega) (by omega)
    obtain ⟨cs2, regs2, hp2, hcs2_len, hct2, hrl2, hwl2, hsl2, hcs2_1, hcs2_pref⟩ :=
      push_ok_at (cs := cs1) (regs := rg1)
        bit_machine.STEP_GOTO nd.left hsl1 (by omega) (by omega)
    dsimp only at hct1 hrl1 hwl1
    have hrg2_eq : regs2 = { regs with stack_len := regs2.stack_len } := by
      cases regs2; cases rg1; cases regs
      simp only at hct2 hct1 hrl2 hrl1 hwl2 hwl1
      have hc := hct2.trans hct1; have hr := hrl2.trans hrl1; have hw := hwl2.trans hwl1
      subst hc hr hw; rfl
    have hstep : bit_machine.exec_step tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hP_lt) =
        ok (core.result.Result.Ok (), cells, rf1, wf, cs2, regs2) := by
      rw [htop_step, exec_step_goto]
      exact exec_node_op_drop hna hop hsp_prod hwA hfwd_ok hp1 hp2
    obtain ⟨rem1, hrem1_val, hloop1⟩ := exec_into_loop_step_ok rem hst_len hP_lt (by omega) iP hiP hstep
    have hst1' : RefinesState cells rf1 wf regs2 s₁ := by
      rw [hrg2_eq]; exact hst1.with_stack_len regs2.stack_len
    rw [← hwA_eq] at hno_crash ⊢
    refine exec_bump_tail hst hst1' (by omega) (by omega) (by omega)
      (fun k hk => by rw [hcs2_pref k (by omega), hcs1_pref k hk])
      (by rw [hcs2_pref P (by omega)]; exact hcs1_0)
      hrf1_len (by rw [hct2, hct1]) (by rw [hrl2, hrl1]) (by rw [hwl2, hwl1])
      hrem1_val (Nat.le_refl _) hfuel
      hrf1_old cr1 hcr1_val hrf1_top hloop1 (by rw [hwA_eq]; exact hfwd_abs) hno_crash ?_
    intro hnc_child
    have hs1_cells : Simplicity.BitMachine.runStateCells s₁ = Simplicity.BitMachine.runStateCells s := by
      rw [← hst1'.cell_top_eq, hct2, hct1, hst.cell_top_eq]
    have hs1_frames : Simplicity.BitMachine.runStateFrames s₁ = Simplicity.BitMachine.runStateFrames s := by
      rw [← hst1'.frames_eq, hrl2, hrl1, hwl2, hwl1, hst.frames_eq]
    exact hih rf1 cs2 regs2 rem1 s₁ hst1' hrf1_len (by omega) hs1_cells hs1_frames hsl2 (by omega)
      (fun _ => hcs2_1) hnc_child

private theorem exec_pair_node_refines
    {tys : Slice types.TyEntry} {ty_len : Std.Usize}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {witness_bits word_bits cells : Slice Std.U8}
    {rf wf : Slice bit_machine.Frame} (cs : Slice bit_machine.CallStep)
    {regs : bit_machine.Regs} (rem : Std.U32)
    {s : Simplicity.BitMachine.RunState}
    (hst : RefinesState cells rf wf regs s)
    (nd : node.Node) {idx : Std.U32}
    (hna : bit_machine.node_at nodes node_len idx = ok (core.result.Result.Ok nd))
    (hop : nd.op = node.OP_PAIR)
    {P : Nat} (hst_len : regs.stack_len.val = P + 1) (hP_lt : P < cs.length)
    (htop_step : cs.val[P]'hP_lt = { tag := bit_machine.STEP_GOTO, arg := idx })
    (hP2 : P + 2 ≤ min cs.length U32.max)
    (progL progR : Simplicity.BitMachine.Program) (stepsL stepsR : Nat)
    (hfuel : 1 + stepsL + stepsR ≤ rem.val)
    (iP : Std.U32) (hiP : iP.val = P)
    (hno_crash : Simplicity.BitMachine.exec (.seq progL progR) s ≠ .crashed)
    (hih_L : ∀ (cs2 : Slice bit_machine.CallStep) (regs2 : bit_machine.Regs) (rem1 : Std.U32)
        (hst2 : RefinesState cells rf wf regs2 s),
      (hcs2_len : cs2.length = cs.length) → regs2.stack_len.val = P + 2 → stepsL ≤ rem1.val →
      (∀ (hP1 : P + 1 < cs2.length), cs2.val[P + 1]'hP1 = { tag := bit_machine.STEP_GOTO, arg := nd.left }) →
      Simplicity.BitMachine.exec progL s ≠ .crashed →
      LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs2 regs2 rem1 s hst2 (P + 1) stepsL (by omega)
        (Simplicity.BitMachine.exec progL s))
    (hih_R : ∀ (cells1 : Slice Std.U8) (rf1 wf1 : Slice bit_machine.Frame)
        (cs_s : Slice bit_machine.CallStep) (regs_s : bit_machine.Regs) (rem_s : Std.U32)
        (s₁ : Simplicity.BitMachine.RunState) (hst_s : RefinesState cells1 rf1 wf1 regs_s s₁),
      cells1.length = cells.length → rf1.length = rf.length → wf1.length = wf.length →
      (hcs_s_len : cs_s.length = cs.length) →
      Simplicity.BitMachine.runStateCells s₁ = Simplicity.BitMachine.runStateCells s →
      Simplicity.BitMachine.runStateFrames s₁ = Simplicity.BitMachine.runStateFrames s →
      regs_s.stack_len.val = P + 1 → stepsR ≤ rem_s.val →
      (∀ (hP0 : P < cs_s.length), cs_s.val[P]'hP0 = { tag := bit_machine.STEP_GOTO, arg := nd.right }) →
      Simplicity.BitMachine.exec progR s₁ ≠ .crashed →
      LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
        cells1 rf1 wf1 cs_s regs_s rem_s s₁ hst_s P stepsR (by omega)
        (Simplicity.BitMachine.exec progR s₁)) :
    LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs regs rem s hst P (1 + stepsL + stepsR) (by omega)
      (Simplicity.BitMachine.exec (.seq progL progR) s) := by
  obtain ⟨cs1, rg1, hp1, hcs1_len, hct1, hrl1, hwl1, hsl1, hcs1_0, hcs1_pref⟩ :=
    push_ok_at (cs := cs) (regs := { regs with stack_len := iP })
      bit_machine.STEP_GOTO nd.right hiP (by omega) (by omega)
  obtain ⟨cs2, regs2, hp2, hcs2_len, hct2, hrl2, hwl2, hsl2, hcs2_1, hcs2_pref⟩ :=
    push_ok_at (cs := cs1) (regs := rg1)
      bit_machine.STEP_GOTO nd.left hsl1 (by omega) (by omega)
  dsimp only at hct1 hrl1 hwl1
  have hrg2_eq : regs2 = { regs with stack_len := regs2.stack_len } := by
    cases regs2; cases rg1; cases regs
    simp only at hct2 hct1 hrl2 hrl1 hwl2 hwl1
    have hc := hct2.trans hct1; have hr := hrl2.trans hrl1; have hw := hwl2.trans hwl1
    subst hc hr hw; rfl
  have hstep : bit_machine.exec_step tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hP_lt) =
      ok (core.result.Result.Ok (), cells, rf, wf, cs2, regs2) := by
    rw [htop_step, exec_step_goto]
    exact exec_node_op_pair hna hop hp1 hp2
  obtain ⟨rem1, hrem1_val, hloop1⟩ := exec_into_loop_step_ok rem hst_len hP_lt (by omega) iP hiP hstep
  have hst2 : RefinesState cells rf wf regs2 s := by rw [hrg2_eq]; exact hst.with_stack_len regs2.stack_len
  refine exec_pair_refines hst nd (by omega) (by omega) (by rw [hct2, hct1]) (by rw [hrl2, hrl1])
    (by rw [hwl2, hwl1]) hsl2 (by omega)
    (fun k hk => by rw [hcs2_pref k (by omega), hcs1_pref k hk])
    (by rw [hcs2_pref P (by omega)]; exact hcs1_0) hrem1_val hfuel hloop1 hst2 hno_crash ?_ ?_
  · intro hnc1
    exact hih_L cs2 regs2 rem1 hst2 (by omega) hsl2 (by omega) (fun _ => hcs2_1) hnc1
  · intro cells1 rf1 wf1 cs_s regs_s rem_s s₁ hst_s hclen1 hrf1_len hwf1_len hcs_s_len
      hct_s hrl_s hwl_s hsl_s hrem_s htop_t hnc2
    have hs1_cells : Simplicity.BitMachine.runStateCells s₁ = Simplicity.BitMachine.runStateCells s := by
      rw [← hst_s.cell_top_eq, hct_s, hst.cell_top_eq]
    have hs1_frames : Simplicity.BitMachine.runStateFrames s₁ = Simplicity.BitMachine.runStateFrames s := by
      rw [← hst_s.frames_eq, hrl_s, hwl_s, hst.frames_eq]
    exact hih_R cells1 rf1 wf1 cs_s regs_s rem_s s₁ hst_s hclen1 hrf1_len hwf1_len hcs_s_len
      hs1_cells hs1_frames hsl_s (by omega) htop_t hnc2

private theorem exec_take_node_refines
    {tys : Slice types.TyEntry} {ty_len : Std.Usize}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {witness_bits word_bits cells : Slice Std.U8}
    {rf wf : Slice bit_machine.Frame} (cs : Slice bit_machine.CallStep)
    {regs : bit_machine.Regs} (rem : Std.U32)
    {s : Simplicity.BitMachine.RunState}
    (hst : RefinesState cells rf wf regs s)
    (nd : node.Node) {idx : Std.U32}
    (hna : bit_machine.node_at nodes node_len idx = ok (core.result.Result.Ok nd))
    (hop : nd.op = node.OP_TAKE)
    {P : Nat} (hst_len : regs.stack_len.val = P + 1) (hP_lt : P < cs.length)
    (htop_step : cs.val[P]'hP_lt = { tag := bit_machine.STEP_GOTO, arg := idx })
    (hP_u32 : P + 1 ≤ U32.max)
    (prog : Simplicity.BitMachine.Program) (steps : Nat)
    (hfuel : 1 + steps ≤ rem.val)
    (iP : Std.U32) (hiP : iP.val = P)
    (hno_crash : Simplicity.BitMachine.exec prog s ≠ .crashed)
    (hih : ∀ (cs1 : Slice bit_machine.CallStep) (regs1 : bit_machine.Regs) (rem1 : Std.U32)
        (hst1 : RefinesState cells rf wf regs1 s),
      (hcs1_len : cs1.length = cs.length) → regs1.stack_len.val = P + 1 → steps ≤ rem1.val →
      (∀ (hP0 : P < cs1.length), cs1.val[P]'hP0 = { tag := bit_machine.STEP_GOTO, arg := nd.left }) →
      LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs1 regs1 rem1 s hst1 P steps (by omega)
        (Simplicity.BitMachine.exec prog s)) :
    LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs regs rem s hst P (1 + steps) (by omega)
      (Simplicity.BitMachine.exec prog s) := by
  obtain ⟨cs1, regs1, hp1, hcs1_len, hct1, hrl1, hwl1, hsl1, hcs1_top, hcs1_pref⟩ :=
    push_ok_at (cs := cs) (regs := { regs with stack_len := iP })
      bit_machine.STEP_GOTO nd.left hiP hP_lt hP_u32
  dsimp only at hct1 hrl1 hwl1
  have hrg1_eq : regs1 = { regs with stack_len := regs1.stack_len } := by
    cases regs1; cases regs; simp only at hct1 hrl1 hwl1; subst hct1 hrl1 hwl1; rfl
  have hstep : bit_machine.exec_step tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hP_lt) =
      ok (core.result.Result.Ok (), cells, rf, wf, cs1, regs1) := by
    rw [htop_step, exec_step_goto]
    exact exec_node_op_take hna hop hp1
  obtain ⟨rem1, hrem1_val, hloop1⟩ := exec_into_loop_step_ok rem hst_len hP_lt (by omega) iP hiP hstep
  have hst1 : RefinesState cells rf wf regs1 s := by rw [hrg1_eq]; exact hst.with_stack_len regs1.stack_len
  have hres := hih cs1 regs1 rem1 hst1 hcs1_len hsl1 (by omega) (fun _ => hcs1_top)
  cases hout : Simplicity.BitMachine.exec prog s with
  | crashed => exact False.elim (hno_crash hout)
  | aborted =>
    rw [hout] at hres
    simp only [LoopRefinesOutcome] at hres ⊢
    obtain ⟨c', rf', wf', cs', rg', e, hl, he⟩ := hres
    exact ⟨c', rf', wf', cs', rg', e, hloop1.trans hl, he⟩
  | running s' =>
    rw [hout] at hres
    simp only [LoopRefinesOutcome] at hres ⊢
    obtain ⟨c', rf', wf', cs', rg', rem', cw', hloop2, hst', hclen', hrf'_len, hwf'_len, hcs'_len,
      hct', hrl', hwl', hsl', hrem'_ge, hrem'_le, hrf'_eq, hwf'_old, hwf'_top, hcw'_ge, hcs'_eq, hpres'⟩ := hres
    refine ⟨c', rf', wf', cs', rg', rem', cw', hloop1.trans hloop2, hst', hclen',
      hrf'_len, hwf'_len, by omega, by rw [hct', hct1], by rw [hrl', hrl1], by rw [hwl', hwl1],
      hsl', by omega, by omega,
      fun k hk => hrf'_eq k (by rw [hrl1]; exact hk),
      fun k hk => hwf'_old k (by rw [hwl1]; exact hk),
      by simpa only [hwl1] using hwf'_top,
      by simpa only [hwl1] using hcw'_ge,
      fun k hk => by rw [hcs'_eq k hk, hcs1_pref k hk],
      fun q hq1 hq2 => hpres' q (by rw [hct1]; exact hq1) (by simpa only [hwl1] using hq2)⟩

private theorem exec_comp_node_refines
    {J : Simplicity.Ty → Simplicity.Ty → Type}
    {jr : Simplicity.Merkle.JetRoot J}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId
      tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    {witness_bits word_bits cells : Slice Std.U8}
    {rf wf : Slice bit_machine.Frame} (cs : Slice bit_machine.CallStep)
    {regs : bit_machine.Regs} (rem : Std.U32)
    {s : Simplicity.BitMachine.RunState}
    (hst : RefinesState cells rf wf regs s)
    (nd : node.Node) {idx : Std.U32}
    (hna : bit_machine.node_at nodes node_len idx = ok (core.result.Result.Ok nd))
    (hop : nd.op = node.OP_COMP)
    (hs_lt : nd.left.val < node_len.val)
    {B : Simplicity.Ty} (hB : tyDenote (tgtIdx ⟨nd.left.val, hs_lt⟩) = B)
    {P : Nat} (hst_len : regs.stack_len.val = P + 1) (hP_lt : P < cs.length)
    (htop_step : cs.val[P]'hP_lt = { tag := bit_machine.STEP_GOTO, arg := idx })
    (hcells_cap : Simplicity.BitMachine.runStateCells s + B.bitSize ≤ min (8 * cells.length) U32.max)
    (hframes_cap : Simplicity.BitMachine.runStateFrames s + 1 ≤ min (min rf.length wf.length) U32.max)
    (hcs_cap : P + 4 ≤ min cs.length U32.max)
    (progL progR : Simplicity.BitMachine.Program) (stepsL stepsR : Nat)
    (hfuel : 3 + stepsL + stepsR ≤ rem.val)
    (iP : Std.U32) (hiP : iP.val = P)
    (hno_crash :
      Simplicity.BitMachine.exec
        (.seq (.seq (.seq (.seq (.newFrame B.bitSize) progL) .moveFrame) progR) .dropFrame) s ≠ .crashed)
    (hih_L : ∀ (wf1 : Slice bit_machine.Frame) (cs1 : Slice bit_machine.CallStep)
        (regs1 : bit_machine.Regs) (rem1 : Std.U32)
        (s₁ : Simplicity.BitMachine.RunState) (hst1 : RefinesState cells rf wf1 regs1 s₁),
      wf1.length = wf.length → (hcs1_len : cs1.length = cs.length) →
      Simplicity.BitMachine.runStateCells s₁ = Simplicity.BitMachine.runStateCells s + B.bitSize →
      Simplicity.BitMachine.runStateFrames s₁ = Simplicity.BitMachine.runStateFrames s + 1 →
      regs1.stack_len.val = P + 4 → stepsL ≤ rem1.val →
      (∀ (hP3 : P + 3 < cs1.length), cs1.val[P + 3]'hP3 = { tag := bit_machine.STEP_GOTO, arg := nd.left }) →
      Simplicity.BitMachine.exec progL s₁ ≠ .crashed →
      LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf1 cs1 regs1 rem1 s₁ hst1 (P + 3) stepsL (by omega)
        (Simplicity.BitMachine.exec progL s₁))
    (hih_R : ∀ (cells2 : Slice Std.U8) (rf3 wf2 : Slice bit_machine.Frame)
        (cs2 : Slice bit_machine.CallStep) (regs3 : bit_machine.Regs) (rem3 : Std.U32)
        (s₃ : Simplicity.BitMachine.RunState) (hst3 : RefinesState cells2 rf3 wf2 regs3 s₃),
      cells2.length = cells.length → rf3.length = rf.length → wf2.length = wf.length →
      (hcs2_len : cs2.length = cs.length) →
      Simplicity.BitMachine.runStateCells s₃ = Simplicity.BitMachine.runStateCells s + B.bitSize →
      Simplicity.BitMachine.runStateFrames s₃ = Simplicity.BitMachine.runStateFrames s + 1 →
      regs3.stack_len.val = P + 2 → stepsR ≤ rem3.val →
      (∀ (hP1 : P + 1 < cs2.length), cs2.val[P + 1]'hP1 = { tag := bit_machine.STEP_GOTO, arg := nd.right }) →
      Simplicity.BitMachine.exec progR s₃ ≠ .crashed →
      LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
        cells2 rf3 wf2 cs2 regs3 rem3 s₃ hst3 (P + 1) stepsR (by omega)
        (Simplicity.BitMachine.exec progR s₃)) :
    LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs regs rem s hst P (3 + stepsL + stepsR) (by omega)
      (Simplicity.BitMachine.exec
        (.seq (.seq (.seq (.seq (.newFrame B.bitSize) progL) .moveFrame) progR) .dropFrame) s) := by
  have hstP : RefinesState cells rf wf { regs with stack_len := iP } s := hst.with_stack_len iP
  obtain ⟨wf1, cs1, regs1, e, hcomp, hst1, hwf1_len, hcs1_len, he_val, hct1, hrl1, hwl1, hsl1,
    hwf1_old, hwf1_new, hcs1_pref, hcs1_0, hcs1_1, hcs1_2, hcs1_3⟩ :=
    exec_comp_setup_refines hwf cs hstP nd hs_lt hB hcells_cap hframes_cap hiP hcs_cap
  dsimp only at he_val hct1 hrl1 hwl1 hwf1_old hwf1_new
  have hstep : bit_machine.exec_step tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hP_lt) =
      ok (core.result.Result.Ok (), cells, rf, wf1, cs1, regs1) := by
    rw [htop_step, exec_step_goto]
    exact exec_node_op_comp hna hop hcomp
  obtain ⟨rem1, hrem1_val, hloop1⟩ := exec_into_loop_step_ok rem hst_len hP_lt (by omega) iP hiP hstep
  refine exec_comp_refines hst nd B.bitSize (by omega) hframes_cap hst1 hwf1_len hcs1_len
    he_val hct1 hrl1 hwl1 hsl1 hwf1_old hwf1_new (by omega) hcs1_pref hcs1_0 hcs1_1 hcs1_2
    hrem1_val hfuel hloop1 hno_crash ?_ ?_
  · intro hnc1
    have hs1_cells : Simplicity.BitMachine.runStateCells
        ⟨s.inactiveReadFrames, s.activeReadFrame, Simplicity.BitMachine.newWriteFrame B.bitSize,
         s.activeWriteFrame :: s.inactiveWriteFrames⟩ =
        Simplicity.BitMachine.runStateCells s + B.bitSize := by
      rw [← hst1.cell_top_eq, hct1, he_val, hst.cell_top_eq]
    have hs1_frames : Simplicity.BitMachine.runStateFrames
        ⟨s.inactiveReadFrames, s.activeReadFrame, Simplicity.BitMachine.newWriteFrame B.bitSize,
         s.activeWriteFrame :: s.inactiveWriteFrames⟩ =
        Simplicity.BitMachine.runStateFrames s + 1 := by
      rw [← hst1.frames_eq, hrl1, hwl1, ← hst.frames_eq]; omega
    exact hih_L wf1 cs1 regs1 rem1 _ hst1 hwf1_len hcs1_len hs1_cells hs1_frames hsl1 (by omega)
      (fun _ => hcs1_3) hnc1
  · intro cells2 rf3 wf2 cs2 regs3 rem3 s₃ hst3 hclen2 hrf3_len hwf2_len hcs2_len
      hct3 hrl3 hwl3 hsl3 hrem3 hcs2_t hnc2
    have hs3_cells : Simplicity.BitMachine.runStateCells s₃ = Simplicity.BitMachine.runStateCells s + B.bitSize := by
      rw [← hst3.cell_top_eq, hct3, he_val, hst.cell_top_eq]
    have hs3_frames : Simplicity.BitMachine.runStateFrames s₃ = Simplicity.BitMachine.runStateFrames s + 1 := by
      rw [← hst3.frames_eq, hrl3, hwl3, ← hst.frames_eq]; omega
    exact hih_R cells2 rf3 wf2 cs2 regs3 rem3 s₃ hst3 hclen2 hrf3_len hwf2_len hcs2_len
      hs3_cells hs3_frames hsl3 (by omega) hcs2_t hnc2

/-! #### Main compositional `exec_into_loop` refinement theorem (all 16 combinators) -/

/-- Compositional simulation of `bit_machine.exec_into_loop` against
`Simplicity.BitMachine.exec (Simplicity.BitMachine.translate js env (denote i))`
over any preserved call-stack prefix `cs[0..P)` across all 16 combinators (including `OP_JET`),
proved by strong induction on the topological node index `i.val`. -/
private theorem exec_into_loop_goto_refines_translate
    {J : Simplicity.Ty → Simplicity.Ty → Type} {Env : Type}
    {js : Simplicity.JetSem J Env} {env : Env}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    (hjets : CoreJetCompatible js env jetId)
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena js.toJetRoot jetId
      tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    {witness_bits word_bits : Slice Std.U8}
    (hpay : PayloadsWf tyDenote nodes node_len.val srcIdx tgtIdx denote
      witness_bits word_bits) :
    ∀ (idxNat : Nat) (hi : idxNat < node_len.val) (idx : Std.U32), idx.val = idxNat →
      ∀ (cells : Slice Std.U8) (rf wf : Slice bit_machine.Frame)
        (cs : Slice bit_machine.CallStep) (regs : bit_machine.Regs) (rem : Std.U32)
        (s : Simplicity.BitMachine.RunState) (P : Nat)
        (hst : RefinesState cells rf wf regs s),
      regs.stack_len.val = P + 1 →
      ∀ (hP_lt : P < cs.length),
      cs.val[P]'hP_lt = { tag := bit_machine.STEP_GOTO, arg := idx } →
      Simplicity.BitMachine.runStateCells s +
        Simplicity.StaticAnalysis.extraCells (denote ⟨idxNat, hi⟩) ≤
        min (8 * cells.length) U32.max →
      Simplicity.BitMachine.runStateFrames s +
        Simplicity.StaticAnalysis.extraFrames (denote ⟨idxNat, hi⟩) ≤
        min (min rf.length wf.length) U32.max →
      P + maxStack (denote ⟨idxNat, hi⟩) ≤ min cs.length U32.max →
      execSteps (denote ⟨idxNat, hi⟩) ≤ rem.val →
      Simplicity.BitMachine.exec
        (Simplicity.BitMachine.translate js env (denote ⟨idxNat, hi⟩)) s ≠ .crashed →
      LoopRefinesOutcome tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs regs rem s hst P (execSteps (denote ⟨idxNat, hi⟩)) (by omega)
        (Simplicity.BitMachine.exec
          (Simplicity.BitMachine.translate js env (denote ⟨idxNat, hi⟩)) s) := by
  intro idxNat
  induction idxNat using Nat.strongRecOn with
  | ind idxNat ih =>
    intro hi idx hidx_eq cells rf wf cs regs rem s P hst hst_len hP_lt htop_step
      hcap_cells hcap_frames hcap_stack hfuel hno_crash
    have he := hwf.entry_wf ⟨idxNat, hi⟩
    dsimp only at he
    rcases he with ⟨hsrc_ty, htgt_ty, _, _, hop_wf, _, _, _, _⟩
    set nd := nodes.val[idxNat]'(Nat.lt_of_lt_of_le hi hwf.len_le_nodes)
    have hna : bit_machine.node_at nodes node_len idx = ok (core.result.Result.Ok nd) := by
      rw [node_at_ok (by omega) hwf.len_le_nodes]
      congr 2; simp only [nd, hidx_eq]
    have hsrc_lt : nd.src_ty.val < ty_len.val := by
      rw [hsrc_ty]; exact (srcIdx ⟨idxNat, hi⟩).isLt
    have htgt_lt : nd.tgt_ty.val < ty_len.val := by
      rw [htgt_ty]; exact (tgtIdx ⟨idxNat, hi⟩).isLt
    have hsrc_den : tyDenote ⟨nd.src_ty.val, hsrc_lt⟩ = tyDenote (srcIdx ⟨idxNat, hi⟩) := by
      congr 1; apply Fin.ext; exact hsrc_ty
    have htgt_den : tyDenote ⟨nd.tgt_ty.val, htgt_lt⟩ = tyDenote (tgtIdx ⟨idxNat, hi⟩) := by
      congr 1; apply Fin.ext; exact htgt_ty
    obtain ⟨iP, _, hiP_val⟩ := u32_sub_ok (x := regs.stack_len) (y := 1#u32)
      (by change 1 ≤ regs.stack_len.val; omega)
    change iP.val = regs.stack_len.val - 1 at hiP_val
    have hiP : iP.val = P := by omega
    have hstP : RefinesState cells rf wf { regs with stack_len := iP } s := hst.with_stack_len iP
    generalize htm_eq : denote ⟨idxNat, hi⟩ = tm at hop_wf hcap_cells hcap_frames hcap_stack hfuel hno_crash ⊢
    cases hop_wf with
    -- 1. IDEN
    | iden hst_eq hop _ _ _ =>
      simp only [translate_castTerm, extraCells_castTerm, extraFrames_castTerm, maxStack_castTerm,
        execSteps_castTerm, Simplicity.BitMachine.translate, execSteps] at hcap_cells hcap_frames hcap_stack hfuel hno_crash ⊢
      cases hcp_abs : Simplicity.BitMachine.exec (.copy (tyDenote (srcIdx ⟨idxNat, hi⟩)).bitSize) s with
      | crashed => exact False.elim (hno_crash hcp_abs)
      | aborted =>
        simp only [Simplicity.BitMachine.exec] at hcp_abs; split at hcp_abs <;> cases hcp_abs
      | running s' =>
        obtain ⟨w, hw, hw_val⟩ := ty_width_wf hwf.wf_ty hsrc_lt
        have hw_eq : w.val = (tyDenote (srcIdx ⟨idxNat, hi⟩)).bitSize := by rw [hw_val, hsrc_den]
        obtain ⟨cells1, wf1, c1, hcp, hst1, hclen1, hwf1_len, hc1_val, hwf1_old, hwf1_top, hpres1⟩ :=
          copy_refines_exec hstP w (by rw [hw_eq]; exact hcp_abs)
        dsimp only at hc1_val hwf1_old hwf1_top hpres1
        have hstep : bit_machine.exec_step tys ty_len nodes roots node_len witness_bits word_bits
            cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hP_lt) =
            ok (core.result.Result.Ok (), cells1, rf, wf1, cs, { regs with stack_len := iP }) := by
          rw [htop_step, exec_step_goto]
          exact exec_node_op_iden hna hop hw hcp
        obtain ⟨rem1, hrem1_val, hloop1⟩ := exec_into_loop_step_ok rem hst_len hP_lt (by omega) iP hiP hstep
        simp only [LoopRefinesOutcome]
        refine ⟨cells1, rf, wf1, cs, { regs with stack_len := iP }, rem1, c1,
          hloop1, hst1, hclen1, rfl, hwf1_len, rfl, rfl, rfl, rfl, hiP,
          by omega, by omega, fun k _ => rfl, hwf1_old, hwf1_top, by omega, fun k _ => rfl, ?_⟩
        intro q _ hq; exact hpres1 q (by omega)
    -- 2. UNIT
    | unit ht_eq hop _ _ _ =>
      simp only [translate_castTerm, extraCells_castTerm, extraFrames_castTerm, maxStack_castTerm,
        execSteps_castTerm, Simplicity.BitMachine.translate, Simplicity.BitMachine.exec, execSteps] at hcap_cells hcap_frames hcap_stack hfuel hno_crash ⊢
      have hstep : bit_machine.exec_step tys ty_len nodes roots node_len witness_bits word_bits
          cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hP_lt) =
          ok (core.result.Result.Ok (), cells, rf, wf, cs, { regs with stack_len := iP }) := by
        rw [htop_step, exec_step_goto]
        exact exec_node_op_unit hna hop
      obtain ⟨rem1, hrem1_val, hloop1⟩ := exec_into_loop_step_ok rem hst_len hP_lt (by omega) iP hiP hstep
      simp only [LoopRefinesOutcome]
      have hw_pos : 1 ≤ regs.write_len.val := by have := hst.write_len_eq; omega
      let w₀ := wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by have := hst.write_len_le; omega)
      refine ⟨cells, rf, wf, cs, { regs with stack_len := iP }, rem1, w₀.cursor,
        hloop1, hstP, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hiP,
        by omega, by omega, fun k _ => rfl, fun k _ => rfl, ?_, Nat.le_refl _,
        fun k _ => rfl, fun _ _ _ => rfl⟩
      exact (frame_with_cursor_self w₀ hst.active_write.pad_zero).symm
    -- 3. INJL
    | injl hlt C hsrc_c htgt_c hop _ _ =>
      simp only [translate_castTerm, extraCells_castTerm, extraFrames_castTerm, maxStack_castTerm,
        execSteps_castTerm, Simplicity.BitMachine.translate, Simplicity.StaticAnalysis.extraCells,
        Simplicity.StaticAnalysis.extraFrames, maxStack, execSteps] at hcap_cells hcap_frames hcap_stack hfuel hno_crash ⊢
      have htgt_sum : tyDenote ⟨nd.tgt_ty.val, htgt_lt⟩ = .sum (tyDenote (tgtIdx ⟨nd.left.val, Nat.lt_trans hlt hi⟩)) C := by
        rw [htgt_den, ← htgt_c]
      have hP_u32 : P + 1 ≤ U32.max := by have := maxStack_pos (denote ⟨nd.left.val, Nat.lt_trans hlt hi⟩); omega
      refine exec_inj_refines hwf.wf_ty hst nd false htgt_lt htgt_sum hst_len hP_lt hP_u32 hfuel ?_ hno_crash ?_
      · intro iP' hiP'
        rw [htop_step, exec_step_goto]
        exact exec_node_op_injl hna hop
      · intro cells1 wf1 cs1 regs1 rem1 s₂ hst2 hclen1 hwf1_len hcs1_len hct1 hrl1 hwl1 hsl1 hrem1 htop1 hnc1
        have hP1_lt : P < cs1.length := by omega
        have hs2_cells : Simplicity.BitMachine.runStateCells s₂ = Simplicity.BitMachine.runStateCells s := by
          rw [← hst2.cell_top_eq, hct1, hst.cell_top_eq]
        have hs2_frames : Simplicity.BitMachine.runStateFrames s₂ = Simplicity.BitMachine.runStateFrames s := by
          rw [← hst2.frames_eq, hrl1, hwl1, hst.frames_eq]
        exact ih nd.left.val hlt (Nat.lt_trans hlt hi) nd.left rfl cells1 rf wf1 cs1 regs1 rem1 s₂ P hst2
          hsl1 hP1_lt (htop1 hP1_lt)
          (by rw [hs2_cells, hclen1]; exact hcap_cells)
          (by rw [hs2_frames, hwf1_len]; exact hcap_frames)
          (by rw [hcs1_len]; exact hcap_stack)
          (by omega) hnc1
    -- 4. INJR
    | injr hlt B hsrc_c htgt_c hop _ _ =>
      simp only [translate_castTerm, extraCells_castTerm, extraFrames_castTerm, maxStack_castTerm,
        execSteps_castTerm, Simplicity.BitMachine.translate, Simplicity.StaticAnalysis.extraCells,
        Simplicity.StaticAnalysis.extraFrames, maxStack, execSteps] at hcap_cells hcap_frames hcap_stack hfuel hno_crash ⊢
      have htgt_sum : tyDenote ⟨nd.tgt_ty.val, htgt_lt⟩ = .sum B (tyDenote (tgtIdx ⟨nd.left.val, Nat.lt_trans hlt hi⟩)) := by
        rw [htgt_den, ← htgt_c]
      have hP_u32 : P + 1 ≤ U32.max := by have := maxStack_pos (denote ⟨nd.left.val, Nat.lt_trans hlt hi⟩); omega
      refine exec_inj_refines hwf.wf_ty hst nd true htgt_lt htgt_sum hst_len hP_lt hP_u32 hfuel ?_ hno_crash ?_
      · intro iP' hiP'
        rw [htop_step, exec_step_goto]
        exact exec_node_op_injr hna hop
      · intro cells1 wf1 cs1 regs1 rem1 s₂ hst2 hclen1 hwf1_len hcs1_len hct1 hrl1 hwl1 hsl1 hrem1 htop1 hnc1
        have hP1_lt : P < cs1.length := by omega
        have hs2_cells : Simplicity.BitMachine.runStateCells s₂ = Simplicity.BitMachine.runStateCells s := by
          rw [← hst2.cell_top_eq, hct1, hst.cell_top_eq]
        have hs2_frames : Simplicity.BitMachine.runStateFrames s₂ = Simplicity.BitMachine.runStateFrames s := by
          rw [← hst2.frames_eq, hrl1, hwl1, hst.frames_eq]
        exact ih nd.left.val hlt (Nat.lt_trans hlt hi) nd.left rfl cells1 rf wf1 cs1 regs1 rem1 s₂ P hst2
          hsl1 hP1_lt (htop1 hP1_lt)
          (by rw [hs2_cells, hclen1]; exact hcap_cells)
          (by rw [hs2_frames, hwf1_len]; exact hcap_frames)
          (by rw [hcs1_len]; exact hcap_stack)
          (by omega) hnc1
    -- 5. TAKE
    | take hlt B hsrc_c htgt_c hop _ _ =>
      simp only [translate_castTerm, extraCells_castTerm, extraFrames_castTerm, maxStack_castTerm,
        execSteps_castTerm, Simplicity.BitMachine.translate, Simplicity.StaticAnalysis.extraCells,
        Simplicity.StaticAnalysis.extraFrames, maxStack, execSteps] at hcap_cells hcap_frames hcap_stack hfuel hno_crash ⊢
      have hP_u32 : P + 1 ≤ U32.max := by have := maxStack_pos (denote ⟨nd.left.val, Nat.lt_trans hlt hi⟩); omega
      refine exec_take_node_refines cs rem hst nd hna hop hst_len hP_lt htop_step hP_u32 _
        (execSteps (denote ⟨nd.left.val, Nat.lt_trans hlt hi⟩)) hfuel iP hiP hno_crash ?_
      intro cs1 regs1 rem1 hst1 hcs1_len hsl1 hrem1 htop1
      exact ih nd.left.val hlt (Nat.lt_trans hlt hi) nd.left rfl cells rf wf cs1 regs1 rem1 s P
        hst1 hsl1 (by omega) (htop1 (by omega))
        hcap_cells hcap_frames (by rw [hcs1_len]; exact hcap_stack) hrem1 hno_crash
    -- 6. DROP
    | drop hlt A hsrc_c htgt_c hop _ _ =>
      simp only [translate_castTerm, extraCells_castTerm, extraFrames_castTerm, maxStack_castTerm,
        execSteps_castTerm, Simplicity.BitMachine.translate, Simplicity.StaticAnalysis.extraCells,
        Simplicity.StaticAnalysis.extraFrames, maxStack, execSteps] at hcap_cells hcap_frames hcap_stack hfuel hno_crash ⊢
      have hsrc_prod : tyDenote ⟨nd.src_ty.val, hsrc_lt⟩ = .prod A (tyDenote (srcIdx ⟨nd.left.val, Nat.lt_trans hlt hi⟩)) := by
        rw [hsrc_den, ← hsrc_c]
      have hmpos := maxStack_pos (denote ⟨nd.left.val, Nat.lt_trans hlt hi⟩)
      refine exec_drop_node_refines cs rem hwf.wf_ty hst nd hna hop hsrc_lt hsrc_prod
        hst_len hP_lt htop_step (by omega) _ (execSteps (denote ⟨nd.left.val, Nat.lt_trans hlt hi⟩))
        hfuel iP hiP hno_crash ?_
      intro rf1 cs2 regs2 rem1 s₁ hst1 hrf1_len hcs2_len hs1_cells hs1_frames hsl2 hrem1 hgoto hnc_child
      exact ih nd.left.val hlt (Nat.lt_trans hlt hi) nd.left rfl cells rf1 wf cs2 regs2 rem1 s₁ (P + 1)
        hst1 hsl2 (by omega) (hgoto (by omega))
        (by rw [hs1_cells]; exact hcap_cells) (by rw [hs1_frames, hrf1_len]; exact hcap_frames)
        (by rw [hcs2_len]; omega) hrem1 hnc_child
    -- 7. COMP
    | comp hs_lt ht_lt hsrc_c hmid_c htgt_c hop _ =>
      simp only [translate_castTerm, extraCells_castTerm, extraFrames_castTerm, maxStack_castTerm,
        execSteps_castTerm, Simplicity.BitMachine.translate, Simplicity.StaticAnalysis.extraCells,
        Simplicity.StaticAnalysis.extraFrames, maxStack, execSteps] at hcap_cells hcap_frames hcap_stack hfuel hno_crash ⊢
      have hmpos_s := maxStack_pos (denote ⟨nd.left.val, Nat.lt_trans hs_lt hi⟩)
      refine exec_comp_node_refines hwf cs rem hst nd hna hop (Nat.lt_trans hs_lt hi) rfl
        hst_len hP_lt htop_step (by omega) (by omega) (by omega) _ _
        (execSteps (denote ⟨nd.left.val, Nat.lt_trans hs_lt hi⟩))
        (execSteps (denote ⟨nd.right.val, Nat.lt_trans ht_lt hi⟩)) hfuel iP hiP hno_crash ?_ ?_
      · intro wf1 cs1 regs1 rem1 s₁ hst1 hwf1_len hcs1_len hs1_cells hs1_frames hsl1 hrem1 htop1 hnc1
        exact ih nd.left.val hs_lt (Nat.lt_trans hs_lt hi) nd.left rfl cells rf wf1 cs1 regs1 rem1
          s₁ (P + 3) hst1 hsl1 (by omega) (htop1 (by omega))
          (by rw [hs1_cells]; omega) (by rw [hs1_frames, hwf1_len]; omega)
          (by rw [hcs1_len]; omega) hrem1 hnc1
      · intro cells2 rf3 wf2 cs2 regs3 rem3 s₃ hst3 hclen2 hrf3_len hwf2_len hcs2_len
          hs3_cells hs3_frames hsl3 hrem3 hcs2_t hnc2
        exact ih nd.right.val ht_lt (Nat.lt_trans ht_lt hi) nd.right rfl cells2 rf3 wf2 cs2 regs3 rem3
          s₃ (P + 1) hst3 hsl3 (by omega) (hcs2_t (by omega))
          (by rw [hs3_cells, hclen2]; omega) (by rw [hs3_frames, hrf3_len, hwf2_len]; omega)
          (by rw [hcs2_len]; omega) hrem3 hnc2
    -- 8. CASE
    | case hs_lt ht_lt A B C hsrc_c hsSrc htSrc hsTgt htTgt hop _ =>
      simp only [translate_castTerm, extraCells_castTerm, extraFrames_castTerm, maxStack_castTerm,
        execSteps_castTerm, Simplicity.BitMachine.translate, Simplicity.StaticAnalysis.extraCells,
        Simplicity.StaticAnalysis.extraFrames, maxStack, execSteps] at hcap_cells hcap_frames hcap_stack hfuel hno_crash ⊢
      have hsrc_eq : tyDenote ⟨nd.src_ty.val, hsrc_lt⟩ = .prod (.sum A B) C := by rw [hsrc_den, ← hsrc_c]
      have hmpos_s := maxStack_pos (denote ⟨nd.left.val, Nat.lt_trans hs_lt hi⟩)
      have hstep_case : bit_machine.exec_step tys ty_len nodes roots node_len witness_bits word_bits
          cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hP_lt) =
          (do let (r1, rf1, cs1, regs1) ← bit_machine.exec_case tys ty_len nd cells rf cs { regs with stack_len := iP }
              ok (r1, cells, rf1, wf, cs1, regs1)) := by
        rw [htop_step, exec_step_goto]
        exact exec_node_op_case hna (Or.inl hop)
      refine exec_case_node_refines cs rem hwf.wf_ty hst nd hsrc_lt hsrc_eq hop hst_len hP_lt
        (by omega) _ _ (execSteps (denote ⟨nd.left.val, Nat.lt_trans hs_lt hi⟩))
        (execSteps (denote ⟨nd.right.val, Nat.lt_trans ht_lt hi⟩)) hfuel iP hiP hstep_case hno_crash ?_ ?_
      · intro rf1 cs2 regs2 rem1 s₁ hst1 hrf1_len hcs2_len hs1_cells hs1_frames hsl1 hrem1 hgoto hnc_child
        exact ih nd.left.val hs_lt (Nat.lt_trans hs_lt hi) nd.left rfl cells rf1 wf cs2 regs2 rem1
          s₁ (P + 1) hst1 hsl1 (by omega) (hgoto (by omega))
          (by rw [hs1_cells]; omega) (by rw [hs1_frames, hrf1_len]; omega)
          (by rw [hcs2_len]; omega) hrem1 hnc_child
      · intro rf1 cs2 regs2 rem1 s₁ hst1 hrf1_len hcs2_len hs1_cells hs1_frames hsl1 hrem1 hgoto hnc_child
        exact ih nd.right.val ht_lt (Nat.lt_trans ht_lt hi) nd.right rfl cells rf1 wf cs2 regs2 rem1
          s₁ (P + 1) hst1 hsl1 (by omega) (hgoto (by omega))
          (by rw [hs1_cells]; omega) (by rw [hs1_frames, hrf1_len]; omega)
          (by rw [hcs2_len]; omega) hrem1 hnc_child
    -- 9. ASSERTL
    | assertl hs_lt A B C cmrR hsrc_c hsSrc hsTgt hop _ _ =>
      simp only [translate_castTerm, extraCells_castTerm, extraFrames_castTerm, maxStack_castTerm,
        execSteps_castTerm, Simplicity.BitMachine.translate, Simplicity.StaticAnalysis.extraCells,
        Simplicity.StaticAnalysis.extraFrames, maxStack, execSteps] at hcap_cells hcap_frames hcap_stack hfuel hno_crash ⊢
      have hsrc_eq : tyDenote ⟨nd.src_ty.val, hsrc_lt⟩ = .prod (.sum A B) C := by rw [hsrc_den, ← hsrc_c]
      have hmpos := maxStack_pos (denote ⟨nd.left.val, Nat.lt_trans hs_lt hi⟩)
      have hstep_case : bit_machine.exec_step tys ty_len nodes roots node_len witness_bits word_bits
          cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hP_lt) =
          (do let (r1, rf1, cs1, regs1) ← bit_machine.exec_case tys ty_len nd cells rf cs { regs with stack_len := iP }
              ok (r1, cells, rf1, wf, cs1, regs1)) := by
        rw [htop_step, exec_step_goto]
        exact exec_node_op_case hna (Or.inr (Or.inl hop))
      refine exec_assertl_node_refines cs rem hwf.wf_ty hst nd hsrc_lt hsrc_eq hop hst_len hP_lt
        (by omega) _ (execSteps (denote ⟨nd.left.val, Nat.lt_trans hs_lt hi⟩)) hfuel iP hiP hstep_case hno_crash ?_
      intro rf1 cs2 regs2 rem1 s₁ hst1 hrf1_len hcs2_len hs1_cells hs1_frames hsl1 hrem1 hgoto hnc_child
      exact ih nd.left.val hs_lt (Nat.lt_trans hs_lt hi) nd.left rfl cells rf1 wf cs2 regs2 rem1
        s₁ (P + 1) hst1 hsl1 (by omega) (hgoto (by omega))
        (by rw [hs1_cells]; exact hcap_cells) (by rw [hs1_frames, hrf1_len]; exact hcap_frames)
        (by rw [hcs2_len]; omega) hrem1 hnc_child
    -- 10. ASSERTR
    | assertr ht_lt A B C cmrL hsrc_c htSrc htTgt hop _ _ =>
      simp only [translate_castTerm, extraCells_castTerm, extraFrames_castTerm, maxStack_castTerm,
        execSteps_castTerm, Simplicity.BitMachine.translate, Simplicity.StaticAnalysis.extraCells,
        Simplicity.StaticAnalysis.extraFrames, maxStack, execSteps] at hcap_cells hcap_frames hcap_stack hfuel hno_crash ⊢
      have hsrc_eq : tyDenote ⟨nd.src_ty.val, hsrc_lt⟩ = .prod (.sum A B) C := by rw [hsrc_den, ← hsrc_c]
      have hmpos := maxStack_pos (denote ⟨nd.right.val, Nat.lt_trans ht_lt hi⟩)
      have hstep_case : bit_machine.exec_step tys ty_len nodes roots node_len witness_bits word_bits
          cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hP_lt) =
          (do let (r1, rf1, cs1, regs1) ← bit_machine.exec_case tys ty_len nd cells rf cs { regs with stack_len := iP }
              ok (r1, cells, rf1, wf, cs1, regs1)) := by
        rw [htop_step, exec_step_goto]
        exact exec_node_op_case hna (Or.inr (Or.inr hop))
      refine exec_assertr_node_refines cs rem hwf.wf_ty hst nd hsrc_lt hsrc_eq hop hst_len hP_lt
        (by omega) _ (execSteps (denote ⟨nd.right.val, Nat.lt_trans ht_lt hi⟩)) hfuel iP hiP hstep_case hno_crash ?_
      intro rf1 cs2 regs2 rem1 s₁ hst1 hrf1_len hcs2_len hs1_cells hs1_frames hsl1 hrem1 hgoto hnc_child
      exact ih nd.right.val ht_lt (Nat.lt_trans ht_lt hi) nd.right rfl cells rf1 wf cs2 regs2 rem1
        s₁ (P + 1) hst1 hsl1 (by omega) (hgoto (by omega))
        (by rw [hs1_cells]; exact hcap_cells) (by rw [hs1_frames, hrf1_len]; exact hcap_frames)
        (by rw [hcs2_len]; omega) hrem1 hnc_child
    -- 11. PAIR
    | pair hs_lt ht_lt hsSrc htSrc htgt hop _ =>
      simp only [translate_castTerm, extraCells_castTerm, extraFrames_castTerm, maxStack_castTerm,
        execSteps_castTerm, Simplicity.BitMachine.translate, Simplicity.StaticAnalysis.extraCells,
        Simplicity.StaticAnalysis.extraFrames, maxStack, execSteps] at hcap_cells hcap_frames hcap_stack hfuel hno_crash ⊢
      have hmpos_s := maxStack_pos (denote ⟨nd.left.val, Nat.lt_trans hs_lt hi⟩)
      refine exec_pair_node_refines cs rem hst nd hna hop hst_len hP_lt htop_step (by omega) _ _
        (execSteps (denote ⟨nd.left.val, Nat.lt_trans hs_lt hi⟩))
        (execSteps (denote ⟨nd.right.val, Nat.lt_trans ht_lt hi⟩)) hfuel iP hiP hno_crash ?_ ?_
      · intro cs2 regs2 rem1 hst2 hcs2_len hsl2 hrem1 hgoto hnc1
        exact ih nd.left.val hs_lt (Nat.lt_trans hs_lt hi) nd.left rfl cells rf wf cs2 regs2 rem1
          s (P + 1) hst2 hsl2 (by omega) (hgoto (by omega))
          (by omega) (by omega) (by rw [hcs2_len]; omega) hrem1 hnc1
      · intro cells1 rf1 wf1 cs_s regs_s rem_s s₁ hst_s hclen1 hrf1_len hwf1_len hcs_s_len
          hs1_cells hs1_frames hsl_s hrem_s htop_t hnc2
        exact ih nd.right.val ht_lt (Nat.lt_trans ht_lt hi) nd.right rfl cells1 rf1 wf1 cs_s regs_s rem_s
          s₁ P hst_s hsl_s (by omega) (htop_t (by omega))
          (by rw [hs1_cells, hclen1]; omega) (by rw [hs1_frames, hrf1_len, hwf1_len]; omega)
          (by rw [hcs_s_len]; omega) hrem_s hnc2
    -- 12. DISCONNECT
    | disconnect hs_lt ht_lt B C D hsSrc hsTgt htSrc htTgt htgt hop _ =>
      simp only [extraCells_castTerm, Simplicity.StaticAnalysis.extraCells] at hcap_cells
      simp only [extraFrames_castTerm, Simplicity.StaticAnalysis.extraFrames] at hcap_frames
      simp only [maxStack_castTerm, maxStack] at hcap_stack
      simp only [execSteps_castTerm, execSteps] at hfuel
      simp only [translate_castTerm, execSteps_castTerm, Simplicity.BitMachine.translate, execSteps,
        cmr_castTerm] at hno_crash ⊢
      rw [show (Simplicity.Ty.prod (.word 8) (tyDenote (srcIdx ⟨idxNat, hi⟩))).bitSize +
            (Simplicity.Ty.prod B C).bitSize =
            256 + (tyDenote (srcIdx ⟨idxNat, hi⟩)).bitSize + (B.bitSize + C.bitSize) by
          simp only [Simplicity.Ty.bitSize, Simplicity.Ty.word_bitSize]] at hcap_cells
      have hmpos_s := maxStack_pos (denote ⟨nd.left.val, Nat.lt_trans hs_lt hi⟩)
      have hstep_disc : bit_machine.exec_step tys ty_len nodes roots node_len witness_bits word_bits
          cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hP_lt) =
          bit_machine.exec_disconnect tys ty_len nodes roots node_len nd cells rf wf cs
            { regs with stack_len := iP } := by
        rw [htop_step, exec_step_goto]
        exact exec_node_op_disconnect hna hop
      generalize hcmr_eq : Simplicity.BitMachine.encode
        ((Simplicity.Ty.wordEquiv 8).invFun
          (Simplicity.Merkle.cmr js.toJetRoot
            (denote ⟨nd.right.val, Nat.lt_trans ht_lt hi⟩)).toBitVec) = cmrCells at hno_crash ⊢
      refine exec_disconnect_node_refines hwf cs rem hst nd (Nat.lt_trans hs_lt hi) (Nat.lt_trans ht_lt hi)
        hsrc_lt hsrc_den hsSrc hsTgt hst_len hP_lt (by omega) (by omega) (by omega) hfuel iP hiP hstep_disc
        cmrCells hcmr_eq.symm hno_crash ?_ ?_
      · intro cells2 rf1 wf4 cs6 regs9 rem1 s₅ hst5 hclen2 hrf1_len hwf4_len hcs6_len
          hs5_cells hs5_frames hsl9 hrem1 hcs6_5 hnc1
        clear hcmr_eq
        exact ih nd.left.val hs_lt (Nat.lt_trans hs_lt hi) nd.left rfl
          cells2 rf1 wf4 cs6 regs9 rem1 s₅ (P + 5) hst5 hsl9 (by omega) (hcs6_5 (by omega))
          (by rw [hs5_cells, hclen2]; omega) (by rw [hs5_frames, hrf1_len, hwf4_len]; omega)
          (by rw [hcs6_len]; omega) hrem1 hnc1
      · intro cells_cf rf_cf wf_cf cs_s regs_cf rem_cf s₉ hst9 hclen_cf hrf_cf_len hwf_cf_len
          hcs_s_len hs9_cells hs9_frames hsl_cf hrem_cf hcs_t hnc2
        clear hcmr_eq
        exact ih nd.right.val ht_lt (Nat.lt_trans ht_lt hi) nd.right rfl
          cells_cf rf_cf wf_cf cs_s regs_cf rem_cf s₉ (P + 2) hst9 hsl_cf (by omega) (hcs_t (by omega))
          (by rw [hs9_cells, hclen_cf]; omega) (by rw [hs9_frames, hrf_cf_len, hwf_cf_len]; omega)
          (by rw [hcs_s_len]; omega) hrem_cf hnc2
    -- 13. WITNESS
    | witness b hop _ =>
      simp only [Simplicity.BitMachine.translate, execSteps] at hcap_cells hcap_frames hcap_stack hfuel hno_crash ⊢
      obtain ⟨hnd_r, hwb_len, hwb_u32, hwb_match⟩ :=
        hpay.witness_wf ⟨idxNat, hi⟩ (Nat.lt_of_lt_of_le hi hwf.len_le_nodes) b hop htm_eq
      obtain ⟨w, hw, hw_val⟩ := ty_width_wf hwf.wf_ty htgt_lt
      have hw_eq : w.val = (tyDenote (tgtIdx ⟨idxNat, hi⟩)).bitSize := by rw [hw_val, htgt_den]
      have hnd_r_eq : nd.right = w := by rw [u32_eq_iff]; change nd.right.val = _ at hnd_r; omega
      exact exec_write_leaf_node_refines cs rem hst witness_bits nd.left w
        (Simplicity.BitMachine.encode b) (by rw [Simplicity.BitMachine.encode_length, hw_eq])
        (by change nd.left.val + nd.right.val ≤ _ at hwb_len; rw [hnd_r_eq] at hwb_len; exact hwb_len)
        (by change nd.left.val + nd.right.val ≤ _ at hwb_u32; rw [hnd_r_eq] at hwb_u32; exact hwb_u32)
        hwb_match hst_len hP_lt hfuel iP hiP
        (fun hwb => by rw [htop_step, exec_step_goto]; exact exec_node_op_witness hna hop hw hnd_r_eq hwb)
        hno_crash
    -- 14. FAIL
    | fail h1 h2 hop _ _ _ =>
      simp only [Simplicity.BitMachine.translate, Simplicity.BitMachine.exec, execSteps] at hfuel ⊢
      have hstep : bit_machine.exec_step tys ty_len nodes roots node_len witness_bits word_bits
          cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hP_lt) =
          ok (core.result.Result.Err bit_machine.ExecError.FailNode, cells, rf, wf, cs,
            { regs with stack_len := iP }) := by
        rw [htop_step, exec_step_goto]
        exact exec_node_op_fail hna hop
      have hloop_err := exec_into_loop_step_err rem hst_len hP_lt (by omega) iP hiP hstep
      exact ⟨cells, rf, wf, cs, { regs with stack_len := iP },
        bit_machine.ExecError.FailNode, hloop_err, Or.inr (Or.inl rfl)⟩
    -- 15. WORD
    | word wval hn hsrc_c htgt_c hop _ =>
      simp only [translate_castTerm, extraCells_castTerm, extraFrames_castTerm, maxStack_castTerm,
        execSteps_castTerm, Simplicity.BitMachine.translate, execSteps] at hcap_cells hcap_frames hcap_stack hfuel hno_crash ⊢
      obtain ⟨hwb_len, hwb_u32, hwb_match⟩ :=
        hpay.word_wf ⟨idxNat, hi⟩ (Nat.lt_of_lt_of_le hi hwf.len_le_nodes) nd.aux0.val wval hsrc_c htgt_c hop htm_eq
      obtain ⟨w, hw, hw_val⟩ := ty_width_wf hwf.wf_ty htgt_lt
      have hw_eq : w.val = 2 ^ nd.aux0.val := by
        rw [hw_val, htgt_den, ← htgt_c, Simplicity.Ty.word_bitSize]
      exact exec_write_leaf_node_refines cs rem hst word_bits nd.left w
        (Simplicity.BitMachine.encode ((Simplicity.Ty.wordEquiv nd.aux0.val).invFun wval))
        (by rw [Simplicity.BitMachine.encode_word_length, hw_eq])
        (by change nd.left.val + 2 ^ nd.aux0.val ≤ _ at hwb_len; omega)
        (by change nd.left.val + 2 ^ nd.aux0.val ≤ _ at hwb_u32; omega)
        hwb_match hst_len hP_lt hfuel iP hiP
        (fun hwb => by rw [htop_step, exec_step_goto]; exact exec_node_op_word hna hop hw hwb)
        hno_crash
    -- 16. JET
    | jet j hop _ _ haux =>
      simp only [execSteps] at hfuel ⊢
      exact exec_jet_node_refines hjets cs rem hwf.wf_ty hst nd hna hop j
        hsrc_lt htgt_lt hsrc_den htgt_den haux hst_len hP_lt htop_step hfuel iP hiP hno_crash

/-! ### 8. Headline End-to-End Semantic Refinement, Bounds Composition, and Non-Vacuity -/

/-- **End-to-End Bit Machine Semantic Refinement (`bit_machine.exec_into` refines `Simplicity.eval`)**:
For any well-formed DAG node arena over any `CoreJetCompatible js env jetId` jet family
(all 16 combinators including `OP_JET`: e.g. `PEmpty` via `CoreJetCompatible.empty` or
`Simplicity.CoreJet` via `CoreJetCompatible.coreJet`) with valid witness/word payloads (`PayloadsWf`),
live `root_idx < node_len`, input `a` encoded in `cells[0 .. A.bitSize)`, and caller-allocated buffers
satisfying the exact static bounds `(totalCells, totalFrames, maxStack)` and step budget `execSteps`:
- `bit_machine.exec_into` NEVER panics and NEVER returns `OutOfBounds`, `InvalidNode`, `FrameOrder`,
  `StepLimitExceeded`, or `UnsupportedJet`;
- when `Simplicity.eval js env (denote root) a = some b`, it returns `Ok outFrame` with
  `outFrame = { start := A.bitSize, cursor := A.bitSize + B.bitSize, end := A.bitSize + B.bitSize, _pad := 0 }`,
  preserving buffer lengths, and `cells'` holds `Simplicity.BitMachine.encode b` at bit offset `A.bitSize`
  while preserving all input cells `[0 .. A.bitSize)`;
- when `Simplicity.eval js env (denote root) a = none`, it aborts cleanly with
  `Err ExecError.AssertFailed ∨ Err ExecError.FailNode ∨ Err ExecError.JetFailed`. -/
theorem exec_into_refines_eval
    {J : Simplicity.Ty → Simplicity.Ty → Type} {Env : Type}
    {js : Simplicity.JetSem J Env} {env : Env}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    (hjets : CoreJetCompatible js env jetId)
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena js.toJetRoot jetId
      tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    {witness_bits word_bits : Slice Std.U8}
    (hpay : PayloadsWf tyDenote nodes node_len.val srcIdx tgtIdx denote
      witness_bits word_bits)
    (root_idx : Std.U32) (hroot : root_idx.val < node_len.val)
    (cells : Slice Std.U8) (read_frames write_frames : Slice bit_machine.Frame)
    (call_stack : Slice bit_machine.CallStep) (max_steps : Std.U32)
    (a : (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).Sem)
    (hcells_in : CellsMatch cells 0 (Simplicity.BitMachine.encode a))
    (hcap_cells :
      Simplicity.StaticAnalysis.totalCells (denote ⟨root_idx.val, hroot⟩) ≤
        min (8 * cells.length) U32.max)
    (hcap_frames :
      Simplicity.StaticAnalysis.totalFrames (denote ⟨root_idx.val, hroot⟩) ≤
        min (min read_frames.length write_frames.length) U32.max)
    (hcap_stack :
      maxStack (denote ⟨root_idx.val, hroot⟩) ≤ min call_stack.length U32.max)
    (hfuel : execSteps (denote ⟨root_idx.val, hroot⟩) ≤ max_steps.val) :
    ∃ res cells' rf' wf' cs',
      bit_machine.exec_into tys ty_len nodes roots node_len root_idx witness_bits word_bits
        cells read_frames write_frames call_stack max_steps =
        ok (res, cells', rf', wf', cs') ∧
      match Simplicity.eval js env (denote ⟨root_idx.val, hroot⟩) a with
      | some b =>
          ∃ outFrame,
            res = core.result.Result.Ok outFrame ∧
            outFrame.start.val = (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize ∧
            outFrame.cursor.val =
              (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize +
              (tyDenote (tgtIdx ⟨root_idx.val, hroot⟩)).bitSize ∧
            outFrame.«end».val =
              (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize +
              (tyDenote (tgtIdx ⟨root_idx.val, hroot⟩)).bitSize ∧
            outFrame._pad = 0#u32 ∧
            cells'.length = cells.length ∧
            rf'.length = read_frames.length ∧
            wf'.length = write_frames.length ∧
            cs'.length = call_stack.length ∧
            CellsMatch cells' (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize
              (Simplicity.BitMachine.encode b) ∧
            (∀ q, q < (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize →
              bitAt cells' q = bitAt cells q)
      | none =>
          res = core.result.Result.Err bit_machine.ExecError.AssertFailed ∨
          res = core.result.Result.Err bit_machine.ExecError.FailNode ∨
          res = core.result.Result.Err bit_machine.ExecError.JetFailed := by
  let root : Fin node_len.val := ⟨root_idx.val, hroot⟩
  let A := tyDenote (srcIdx root)
  let B := tyDenote (tgtIdx root)
  change A.bitSize + B.bitSize + Simplicity.StaticAnalysis.extraCells (denote root) ≤
    min (8 * cells.length) U32.max at hcap_cells
  change 2 + Simplicity.StaticAnalysis.extraFrames (denote root) ≤
    min (min read_frames.length write_frames.length) U32.max at hcap_frames
  change maxStack (denote root) ≤ min call_stack.length U32.max at hcap_stack
  have hmstack_pos : 1 ≤ maxStack (denote root) := maxStack_pos (denote root)
  have hty_notgt : ¬ (ty_len > Slice.len tys) := by
    show ¬ ((Slice.len tys).val < ty_len.val)
    rw [Slice.len_val]; exact Nat.not_lt_of_ge hwf.wf_ty.len_le_tys
  have hnd_notgt : ¬ (node_len > Slice.len nodes) := by
    show ¬ ((Slice.len nodes).val < node_len.val)
    rw [Slice.len_val]; exact Nat.not_lt_of_ge hwf.len_le_nodes
  have hrt_notgt : ¬ (node_len > Slice.len roots) := by
    show ¬ ((Slice.len roots).val < node_len.val)
    rw [Slice.len_val]; exact Nat.not_lt_of_ge hwf.len_le_roots
  have hroot_notge : ¬ (UScalar.cast .Usize root_idx ≥ node_len) := by
    show ¬ (node_len.val ≤ (UScalar.cast .Usize root_idx).val)
    rw [U32.cast_Usize_val_eq]; omega
  have hna := node_at_ok (nodes := nodes) (node_len := node_len) (idx := root_idx) hroot hwf.len_le_nodes
  set nd := nodes.val[root_idx.val]'(Nat.lt_of_lt_of_le hroot hwf.len_le_nodes)
  have he := hwf.entry_wf root
  dsimp only at he
  have hsrc_lt : nd.src_ty.val < ty_len.val := by rw [he.1]; exact (srcIdx root).isLt
  have htgt_lt : nd.tgt_ty.val < ty_len.val := by rw [he.2.1]; exact (tgtIdx root).isLt
  have hsrc_den : tyDenote ⟨nd.src_ty.val, hsrc_lt⟩ = A := by
    change tyDenote ⟨nd.src_ty.val, hsrc_lt⟩ = tyDenote (srcIdx root)
    congr 1; apply Fin.ext; exact he.1
  have htgt_den : tyDenote ⟨nd.tgt_ty.val, htgt_lt⟩ = B := by
    change tyDenote ⟨nd.tgt_ty.val, htgt_lt⟩ = tyDenote (tgtIdx root)
    congr 1; apply Fin.ext; exact he.2.1
  obtain ⟨w, hw, hw_val⟩ := ty_width_wf hwf.wf_ty hsrc_lt
  obtain ⟨w1, hw1, hw1_val⟩ := ty_width_wf hwf.wf_ty htgt_lt
  have hw_eq : w.val = A.bitSize := by rw [hw_val, hsrc_den]
  have hw1_eq : w1.val = B.bitSize := by rw [hw1_val, htgt_den]
  obtain ⟨o, ho, ho_spec⟩ := u32_checked_add_spec w w1
  have hw_sum_u32 : w.val + w1.val ≤ U32.max := by omega
  rw [if_pos hw_sum_u32] at ho_spec
  obtain ⟨w2, rfl, hw2_val⟩ := ho_spec
  have hfit_true : decide (w2.val ≤ 8 * (Slice.len cells).val) = true := by
    rw [Slice.len_val]; exact decide_eq_true (by omega)
  have hrf_notlt : ¬ (Slice.len read_frames < 2#usize) := by
    show ¬ ((Slice.len read_frames).val < (2#usize).val)
    rw [Slice.len_val]; change ¬ (read_frames.length < 2); omega
  have hwf_notlt : ¬ (Slice.len write_frames < 2#usize) := by
    show ¬ ((Slice.len write_frames).val < (2#usize).val)
    rw [Slice.len_val]; change ¬ (write_frames.length < 2); omega
  have hcs_nonemp : decide (Slice.len call_stack = 0#usize) = false := by
    rw [decide_eq_false_iff_not]; intro h0
    have h0' := congrArg UScalar.val h0
    rw [Slice.len_val] at h0'; change call_stack.length = 0 at h0'; omega
  have hrf0 : (0#usize).val < read_frames.length := by change 0 < read_frames.length; omega
  have hwf0 : (0#usize).val < write_frames.length := by change 0 < write_frames.length; omega
  have hcs0 : (0#usize).val < call_stack.length := by change 0 < call_stack.length; omega
  set fR0 : bit_machine.Frame := { start := 0#u32, cursor := 0#u32, «end» := w, _pad := 0#u32 }
  set fW0 : bit_machine.Frame := { start := w, cursor := w, «end» := w2, _pad := 0#u32 }
  set csStep0 : bit_machine.CallStep := { tag := bit_machine.STEP_GOTO, arg := root_idx }
  set sR := read_frames.set 0#usize fR0
  set sW := write_frames.set 0#usize fW0
  set sCS := call_stack.set 0#usize csStep0
  set regs0 : bit_machine.Regs :=
    { cell_top := w2, read_len := 1#u32, write_len := 1#u32, stack_len := 1#u32 }
  have hsR_len : sR.length = read_frames.length := Slice.set_length _ _ _
  have hsW_len : sW.length = write_frames.length := Slice.set_length _ _ _
  have hsCS_len : sCS.length = call_stack.length := Slice.set_length _ _ _
  have hsR_0 : sR.val[0]'(show 0 < sR.length by omega) = fR0 := by
    simp [sR, Slice.set_val_eq]
  have hsW_0 : sW.val[0]'(show 0 < sW.length by omega) = fW0 := by
    simp [sW, Slice.set_val_eq]
  have hsCS_0 : sCS.val[0]'(show 0 < sCS.length by omega) = csStep0 := by
    simp [sCS, Slice.set_val_eq]
  set s0 : Simplicity.BitMachine.RunState :=
    Simplicity.BitMachine.fillContext Simplicity.BitMachine.emptyCtx
      (Simplicity.BitMachine.localBegin B a)
  have hs0_cells : Simplicity.BitMachine.runStateCells s0 = A.bitSize + B.bitSize := by
    simp only [s0, Simplicity.BitMachine.fillContext, Simplicity.BitMachine.emptyCtx,
      Simplicity.BitMachine.localBegin, Simplicity.BitMachine.newWriteFrame,
      Simplicity.BitMachine.runStateCells, Simplicity.BitMachine.natSum,
      Simplicity.BitMachine.readSize, Simplicity.BitMachine.writeSize,
      Simplicity.BitMachine.setFrame, List.map_nil, List.append_nil, List.length_nil]
    rw [Simplicity.BitMachine.encode_length]
    dsimp only [A, B, root]; omega
  have hs0_frames : Simplicity.BitMachine.runStateFrames s0 = 2 := by
    simp only [s0, Simplicity.BitMachine.fillContext, Simplicity.BitMachine.emptyCtx,
      Simplicity.BitMachine.localBegin, Simplicity.BitMachine.runStateFrames,
      List.length_nil]
  have hst0 : RefinesState cells sR sW regs0 s0 :=
    { read_len_eq := rfl
      write_len_eq := rfl
      read_len_le := by change 1 ≤ sR.length; omega
      write_len_le := by change 1 ≤ sW.length; omega
      cell_top_eq := by change w2.val = _; rw [hs0_cells]; omega
      cell_top_le := by change w2.val ≤ 8 * cells.length; omega
      active_read := by
        change ReadFrameMatches cells (sR.val[0]'(show 0 < sR.length by omega))
          ⟨[], Simplicity.BitMachine.encode a ++ []⟩
        rw [hsR_0, List.append_nil]
        exact ⟨rfl, by change 0 + (Simplicity.BitMachine.encode a).length = w.val
                       rw [Simplicity.BitMachine.encode_length]; dsimp only [A, root] at hw_eq; omega,
          rfl, by change CellsMatch cells 0 ([] ++ Simplicity.BitMachine.encode a)
                  simpa only [List.nil_append] using hcells_in⟩
      inactive_reads := fun j hj => by change j < 0 at hj; omega
      active_write := by
        change WriteFrameMatches cells (sW.val[0]'(show 0 < sW.length by omega))
          ⟨[] ++ [], B.bitSize + 0⟩
        rw [hsW_0, List.nil_append, Nat.add_zero]
        exact ⟨rfl, by change w.val + B.bitSize = w2.val; omega, rfl,
          fun k hk => by simp at hk⟩
      inactive_writes := fun j hj => by change j < 0 at hj; omega
      read_end_le := fun j hj => by
        change j < 1 at hj; obtain rfl : j = 0 := by omega
        rw [hsR_0]; change w.val ≤ w2.val; omega
      write_end_le := fun j hj => by
        change j < 1 at hj; obtain rfl : j = 0 := by omega
        rw [hsW_0]
      read_disjoint := fun i j hi hj hne => by
        change i < 1 at hi; change j < 1 at hj; omega
      write_disjoint := fun i j hi hj hne => by
        change i < 1 at hi; change j < 1 at hj; omega
      rw_disjoint := fun i j hi hj => by
        change i < 1 at hi; change j < 1 at hj
        obtain rfl : i = 0 := by omega
        obtain rfl : j = 0 := by omega
        left; rw [hsR_0, hsW_0] }
  have htc := Simplicity.BitMachine.translate_correct
    js env (denote root) a Simplicity.BitMachine.emptyCtx
  have hno_crash : Simplicity.BitMachine.exec
      (Simplicity.BitMachine.translate js env (denote root)) s0 ≠
      .crashed := by
    change Simplicity.BitMachine.exec
      (Simplicity.BitMachine.translate js env (denote root))
      (Simplicity.BitMachine.fillContext Simplicity.BitMachine.emptyCtx (Simplicity.BitMachine.localBegin B a)) ≠ _
    rw [htc]; cases Simplicity.eval js env (denote root) a <;> simp
  have hloop_res := exec_into_loop_goto_refines_translate hjets hwf hpay root_idx.val hroot root_idx rfl
    cells sR sW sCS regs0 max_steps s0 0 hst0 rfl (by omega) hsCS_0
    (by dsimp only [A, B, root] at hcap_cells hs0_cells; rw [hs0_cells]; omega)
    (by dsimp only [root] at hcap_frames; rw [hs0_frames, hsR_len, hsW_len]; omega)
    (by dsimp only [root] at hcap_stack; rw [hsCS_len]; omega) hfuel hno_crash
  have hpre : bit_machine.exec_into tys ty_len nodes roots node_len root_idx witness_bits word_bits
      cells read_frames write_frames call_stack max_steps =
      (do let (cells1, read_frames1, write_frames1, call_stack1, regs, res) ←
            bit_machine.exec_into_loop tys ty_len nodes roots node_len witness_bits word_bits
              cells sR sW sCS regs0 max_steps
          match res with
          | core.result.Result.Ok _ =>
            if regs.read_len != 1#u32 then
              ok (core.result.Result.Err bit_machine.ExecError.FrameOrder, cells1,
                read_frames1, write_frames1, call_stack1)
            else if regs.write_len != 1#u32 then
              ok (core.result.Result.Err bit_machine.ExecError.FrameOrder, cells1,
                read_frames1, write_frames1, call_stack1)
            else
              let r3 ← bit_machine.top write_frames1 regs.write_len
              match r3 with
              | core.result.Result.Ok out =>
                if out.cursor != out.«end» then
                  ok (core.result.Result.Err bit_machine.ExecError.FrameOrder, cells1,
                    read_frames1, write_frames1, call_stack1)
                else ok (r3, cells1, read_frames1, write_frames1, call_stack1)
              | core.result.Result.Err _ =>
                ok (r3, cells1, read_frames1, write_frames1, call_stack1)
          | core.result.Result.Err e =>
            ok (core.result.Result.Err e, cells1, read_frames1, write_frames1, call_stack1)) := by
    unfold bit_machine.exec_into
    simp only [slice_len_ok, bind_tc_ok, hty_notgt, hnd_notgt, hrt_notgt, ↓reduceIte,
      lift, hroot_notge, hna, hw, hw1, ho, bits_fit_spec, hfit_true, hrf_notlt, hwf_notlt]
    rw [show core.slice.Slice.is_empty call_stack = ok (decide (Slice.len call_stack = 0#usize)) by
      simp only [core.slice.Slice.is_empty, slice_len_ok, bind_tc_ok], hcs_nonemp, bind_tc_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [slice_update_ok read_frames 0#usize fR0 hrf0, bind_tc_ok,
        slice_update_ok write_frames 0#usize fW0 hwf0, bind_tc_ok,
        slice_update_ok call_stack 0#usize csStep0 hcs0, bind_tc_ok]
    rfl
  cases heval : Simplicity.eval js env (denote ⟨root_idx.val, hroot⟩) a with
  | none =>
    have htr_abort : Simplicity.BitMachine.exec
        (Simplicity.BitMachine.translate js env (denote root)) s0 = .aborted := by
      change Simplicity.BitMachine.exec _ (Simplicity.BitMachine.fillContext _ _) = _
      rw [htc, heval]
    rw [htr_abort] at hloop_res
    simp only [LoopRefinesOutcome] at hloop_res
    obtain ⟨c', rf', wf', cs', rg', e, hloop_err, he_err⟩ := hloop_res
    refine ⟨core.result.Result.Err e, c', rf', wf', cs', ?_,
      he_err.imp (fun h => by rw [h]) (fun h => h.imp (fun h => by rw [h]) (fun h => by rw [h]))⟩
    rw [hpre, hloop_err, bind_tc_ok]; rfl
  | some b =>
    have htr_run : Simplicity.BitMachine.exec
        (Simplicity.BitMachine.translate js env (denote root)) s0 =
        .running (Simplicity.BitMachine.fillContext Simplicity.BitMachine.emptyCtx
          (Simplicity.BitMachine.localEnd a b)) := by
      change Simplicity.BitMachine.exec _ (Simplicity.BitMachine.fillContext _ _) = _
      rw [htc, heval]
    rw [htr_run] at hloop_res
    simp only [LoopRefinesOutcome] at hloop_res
    obtain ⟨c', rf', wf', cs', rg', rem', cw', hloop_eq, hst', hclen', hrf'_len, hwf'_len, hcs'_len,
      _, hrl', hwl', hsl', _, _, _, _, hwf'_top, _, _, hcells_pres⟩ := hloop_res
    have hdone := exec_into_loop_done_empty tys ty_len nodes roots node_len witness_bits word_bits
      c' rf' wf' cs' rg' rem' hsl'
    have hloop_ok := hloop_eq.trans hdone
    have htop := top_ok (frames := wf') (len := rg'.write_len)
      (by rw [hwl']; exact Nat.le_refl 1)
      (by rw [hwl', hwf'_len, hsW_len]; change 1 ≤ write_frames.length; omega)
    set outFrame := wf'.val[rg'.write_len.val - 1]'(show rg'.write_len.val - 1 < wf'.length by
      rw [hwl', hwf'_len, hsW_len]; change 0 < write_frames.length; omega)
    have hout_eq : outFrame = { start := w, cursor := cw', «end» := w2, _pad := 0#u32 } := by
      have hidx0 : rg'.write_len.val - 1 = 0 := by rw [hwl']; rfl
      have h1 : wf'.val[rg'.write_len.val - 1]'(show rg'.write_len.val - 1 < wf'.length by
          rw [hwl', hwf'_len, hsW_len]; change 0 < write_frames.length; omega) =
          wf'.val[0]'(show 0 < wf'.length by omega) := by
        congr 1
      rw [show outFrame = wf'.val[rg'.write_len.val - 1]'_ from rfl, h1]
      have htop' : wf'.val[0]'(show 0 < wf'.length by omega) =
          { fW0 with cursor := cw', _pad := 0#u32 } := by
        change wf'.val[0]'(show 0 < wf'.length by omega) =
          { sW.val[0]'(show 0 < sW.length by omega) with cursor := cw', _pad := 0#u32 } at hwf'_top
        simpa only [hsW_0] using hwf'_top
      exact htop'
    have haw := hst'.active_write
    simp only [Simplicity.BitMachine.fillContext, Simplicity.BitMachine.emptyCtx,
      Simplicity.BitMachine.localEnd, Simplicity.BitMachine.fullWriteFrame] at haw
    have hcur_eq_end : outFrame.cursor = outFrame.«end» := by
      rw [u32_eq_iff]
      have hend := haw.end_eq
      dsimp only at hend
      change outFrame.cursor.val + (0 + 0) = outFrame.«end».val at hend
      omega
    have hcells_out : CellsMatch c' A.bitSize (Simplicity.BitMachine.encode b) := by
      have hcm := haw.cells_match
      dsimp only at hcm
      change CellsMatch c' outFrame.start.val ((Simplicity.BitMachine.encode b).reverse ++ []).reverse at hcm
      rw [List.append_nil, List.reverse_reverse] at hcm
      have hst_val : outFrame.start.val = A.bitSize := by rw [hout_eq]; exact hw_eq
      rwa [hst_val] at hcm
    have hin_pres : ∀ q, q < A.bitSize → bitAt c' q = bitAt cells q := by
      intro q hq
      apply hcells_pres q
      · change q < w2.val; omega
      · have hwcur : (sW.val[regs0.write_len.val - 1]'(by
            change 0 < sW.length; rw [hsW_len]; omega)).cursor.val = A.bitSize := by
          have h0 : sW.val[regs0.write_len.val - 1]'(by
              change 0 < sW.length; rw [hsW_len]; omega) =
              sW.val[0]'(by change 0 < sW.length; rw [hsW_len]; omega) := rfl
          rw [h0, hsW_0]; exact hw_eq
        omega
    refine ⟨core.result.Result.Ok outFrame, c', rf', wf', cs', ?_,
      outFrame, rfl, by rw [hout_eq]; exact hw_eq,
      by rw [hcur_eq_end, hout_eq]; change w2.val = A.bitSize + B.bitSize; omega,
      by rw [hout_eq]; change w2.val = A.bitSize + B.bitSize; omega,
      by rw [hout_eq], hclen', hrf'_len.trans hsR_len, hwf'_len.trans hsW_len,
      hcs'_len.trans hsCS_len, hcells_out, hin_pres⟩
    rw [hpre, hloop_ok, bind_tc_ok]
    dsimp only [uncurry]
    have hrl_ne : (rg'.read_len != 1#u32) = false := by rw [hrl', bne_self_eq_false]
    have hwl_ne : (rg'.write_len != 1#u32) = false := by rw [hwl', bne_self_eq_false]
    have hcur_ne : (outFrame.cursor != outFrame.«end») = false := by
      rw [hcur_eq_end, bne_self_eq_false]
    simp only [hrl_ne, hwl_ne, Bool.false_eq_true, ↓reduceIte, htop, bind_tc_ok, hcur_ne]

/-- Bridging lemma: `execSteps t` is bounded directly by the static cost bound:
`20 * execSteps t ≤ costBound jc t + 20`. -/
private theorem execSteps_mul20_le_costBound {J : Simplicity.Ty → Simplicity.Ty → Type}
    (jc : Simplicity.StaticAnalysis.JetCost J) :
    {A B : Simplicity.Ty} → (t : Simplicity.Term J A B) →
      20 * execSteps t ≤ Simplicity.StaticAnalysis.costBound jc t + 20
  | _, _, .iden => by
      simp only [execSteps, Simplicity.StaticAnalysis.costBound, Simplicity.StaticAnalysis.costOverhead]
      omega
  | _, _, .unit => by
      simp only [execSteps, Simplicity.StaticAnalysis.costBound, Simplicity.StaticAnalysis.costOverhead]
      omega
  | _, _, .witness _ => by
      simp only [execSteps, Simplicity.StaticAnalysis.costBound, Simplicity.StaticAnalysis.costOverhead]
      omega
  | _, _, .fail _ _ => by
      simp only [execSteps, Simplicity.StaticAnalysis.costBound]
      omega
  | _, _, .word _ _ => by
      simp only [execSteps, Simplicity.StaticAnalysis.costBound, Simplicity.StaticAnalysis.costOverhead]
      omega
  | _, _, .jet _ => by
      simp only [execSteps, Simplicity.StaticAnalysis.costBound, Simplicity.StaticAnalysis.costOverhead]
      omega
  | _, _, .injl t => by
      have ih := execSteps_mul20_le_costBound jc t
      simp only [execSteps, Simplicity.StaticAnalysis.costBound, Simplicity.StaticAnalysis.costOverhead]
      omega
  | _, _, .injr t => by
      have ih := execSteps_mul20_le_costBound jc t
      simp only [execSteps, Simplicity.StaticAnalysis.costBound, Simplicity.StaticAnalysis.costOverhead]
      omega
  | _, _, .take t => by
      have ih := execSteps_mul20_le_costBound jc t
      simp only [execSteps, Simplicity.StaticAnalysis.costBound, Simplicity.StaticAnalysis.costOverhead]
      omega
  | _, _, .drop t => by
      have ih := execSteps_mul20_le_costBound jc t
      simp only [execSteps, Simplicity.StaticAnalysis.costBound, Simplicity.StaticAnalysis.costOverhead]
      omega
  | _, _, .assertl s _ => by
      have ih := execSteps_mul20_le_costBound jc s
      simp only [execSteps, Simplicity.StaticAnalysis.costBound, Simplicity.StaticAnalysis.costOverhead]
      omega
  | _, _, .assertr _ t => by
      have ih := execSteps_mul20_le_costBound jc t
      simp only [execSteps, Simplicity.StaticAnalysis.costBound, Simplicity.StaticAnalysis.costOverhead]
      omega
  | _, _, .case s t => by
      have ihs := execSteps_mul20_le_costBound jc s
      have iht := execSteps_mul20_le_costBound jc t
      simp only [execSteps, Simplicity.StaticAnalysis.costBound, Simplicity.StaticAnalysis.costOverhead]
      omega
  | _, _, .pair s t => by
      have ihs := execSteps_mul20_le_costBound jc s
      have iht := execSteps_mul20_le_costBound jc t
      simp only [execSteps, Simplicity.StaticAnalysis.costBound, Simplicity.StaticAnalysis.costOverhead]
      omega
  | _, _, .comp s t => by
      have ihs := execSteps_mul20_le_costBound jc s
      have iht := execSteps_mul20_le_costBound jc t
      simp only [execSteps, Simplicity.StaticAnalysis.costBound, Simplicity.StaticAnalysis.costOverhead]
      omega
  | _, _, .disconnect s t => by
      have ihs := execSteps_mul20_le_costBound jc s
      have iht := execSteps_mul20_le_costBound jc t
      have hw8 : (Simplicity.Ty.word 8).bitSize = 256 := by decide
      simp only [execSteps, Simplicity.StaticAnalysis.costBound, Simplicity.StaticAnalysis.costOverhead,
        Simplicity.Ty.bitSize, hw8]
      omega

/-- Concrete fuel bound computable directly from `costBound`:
`execSteps t ≤ costBound jc t / 20 + 1`. -/
theorem execSteps_le_costBound_div_20_add_one {J : Simplicity.Ty → Simplicity.Ty → Type}
    (jc : Simplicity.StaticAnalysis.JetCost J) {A B : Simplicity.Ty} (t : Simplicity.Term J A B) :
    execSteps t ≤ Simplicity.StaticAnalysis.costBound jc t / 20 + 1 := by
  have h := execSteps_mul20_le_costBound jc t
  omega

/-- **End-to-End Composition with Static Resource Analysis**:
Composes `Verification.Analysis.{compute_bounds_into_refines, total_cells_refines, total_frames_refines}`
with `exec_into_refines_eval`. If `compute_bounds_into`, `total_cells`, and `total_frames`
succeed for a live root node in a well-formed DAG arena over any `CoreJetCompatible js env jetId`
jet family with cost table `hjc : JetCostsWf jetId jc jet_costs` and the caller sizes
`cells`, `read_frames`, `write_frames`, and `call_stack` to `(tc, tf, bRoot.max_stack)` with
sufficient step fuel (`hfuel`), then `bit_machine.exec_into` refines `Simplicity.eval` end-to-end
with zero panics and zero resource/framing/fuel errors (see `exec_into_with_computed_bounds_of_cost`
for a purely Rust-computable fuel bound `bRoot.cost / 20 + 1`). -/
theorem exec_into_with_computed_bounds
    {J : Simplicity.Ty → Simplicity.Ty → Type} {Env : Type}
    {js : Simplicity.JetSem J Env} {env : Env}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {jc : Simplicity.StaticAnalysis.JetCost J}
    (hjets : CoreJetCompatible js env jetId)
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena js.toJetRoot jetId
      tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    {witness_bits word_bits : Slice Std.U8}
    (hpay : PayloadsWf tyDenote nodes node_len.val srcIdx tgtIdx denote
      witness_bits word_bits)
    (root_idx : Std.U32) (hroot : root_idx.val < node_len.val)
    (jet_costs : Slice Std.U32)
    (hjc : JetCostsWf jetId jc jet_costs)
    (bounds bounds' : Slice analysis.NodeBounds)
    (hbounds : node_len.val ≤ bounds.length)
    (hcomp : analysis.compute_bounds_into tys ty_len nodes node_len jet_costs bounds =
      ok (core.result.Result.Ok (), bounds'))
    (bRoot : analysis.NodeBounds)
    (hbRoot_get : bounds'.val[root_idx.val]? = some bRoot)
    (tc tf : Std.U32)
    (htc : analysis.total_cells tys ty_len
      (nodes.val[root_idx.val]'(Nat.lt_of_lt_of_le hroot hwf.len_le_nodes)) bRoot =
      ok (core.result.Result.Ok tc))
    (htf : analysis.total_frames bRoot = ok (core.result.Result.Ok tf))
    (cells : Slice Std.U8) (read_frames write_frames : Slice bit_machine.Frame)
    (call_stack : Slice bit_machine.CallStep) (max_steps : Std.U32)
    (a : (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).Sem)
    (hcells_in : CellsMatch cells 0 (Simplicity.BitMachine.encode a))
    (hsz_cells : tc.val ≤ 8 * cells.length)
    (hsz_frames : tf.val ≤ min read_frames.length write_frames.length)
    (hsz_stack : bRoot.max_stack.val ≤ call_stack.length)
    (hfuel : execSteps (denote ⟨root_idx.val, hroot⟩) ≤ max_steps.val) :
    ∃ res cells' rf' wf' cs',
      bit_machine.exec_into tys ty_len nodes roots node_len root_idx witness_bits word_bits
        cells read_frames write_frames call_stack max_steps =
        ok (res, cells', rf', wf', cs') ∧
      match Simplicity.eval js env (denote ⟨root_idx.val, hroot⟩) a with
      | some b =>
          ∃ outFrame,
            res = core.result.Result.Ok outFrame ∧
            outFrame.start.val = (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize ∧
            outFrame.cursor.val =
              (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize +
              (tyDenote (tgtIdx ⟨root_idx.val, hroot⟩)).bitSize ∧
            outFrame.«end».val =
              (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize +
              (tyDenote (tgtIdx ⟨root_idx.val, hroot⟩)).bitSize ∧
            outFrame._pad = 0#u32 ∧
            cells'.length = cells.length ∧
            rf'.length = read_frames.length ∧
            wf'.length = write_frames.length ∧
            cs'.length = call_stack.length ∧
            CellsMatch cells' (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize
              (Simplicity.BitMachine.encode b) ∧
            (∀ q, q < (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize →
              bitAt cells' q = bitAt cells q)
      | none =>
          res = core.result.Result.Err bit_machine.ExecError.AssertFailed ∨
          res = core.result.Result.Err bit_machine.ExecError.FailNode ∨
          res = core.result.Result.Err bit_machine.ExecError.JetFailed := by
  obtain ⟨res0, bounds0, hrun0, hlen0, hpost0⟩ :=
    compute_bounds_into_refines hwf hjc bounds hbounds
  rw [hcomp] at hrun0
  injection hrun0 with hpair
  injection hpair with hres_eq hb_eq
  subst hres_eq hb_eq
  have hb_ref0 := hpost0 ⟨root_idx.val, hroot⟩
  have hroot_blt : root_idx.val < bounds'.val.length := by
    simp only [Slice.length] at hlen0 hbounds; omega
  rw [List.getElem?_eq_getElem hroot_blt] at hbRoot_get
  injection hbRoot_get with hb_eq2
  subst hb_eq2
  obtain ⟨res_tc, hrun_tc, hspec_tc⟩ := total_cells_refines hwf ⟨root_idx.val, hroot⟩ hb_ref0
  rw [htc] at hrun_tc
  injection hrun_tc with htc_eq
  subst htc_eq
  obtain ⟨htc_val, htc_u32⟩ := hspec_tc
  obtain ⟨res_tf, hrun_tf, hspec_tf⟩ := total_frames_refines hb_ref0
  rw [htf] at hrun_tf
  injection hrun_tf with htf_eq
  subst htf_eq
  obtain ⟨htf_val, htf_u32⟩ := hspec_tf
  have hms_val : (bounds'.val[root_idx.val]'hroot_blt).max_stack.val =
      maxStack (denote ⟨root_idx.val, hroot⟩) := hb_ref0.max_stack
  have hms_u32 := u32_val_le_max (bounds'.val[root_idx.val]'hroot_blt).max_stack
  exact exec_into_refines_eval hjets hwf hpay root_idx hroot cells read_frames write_frames call_stack
    max_steps a hcells_in (by omega) (by omega) (by omega) hfuel

/-- **Fully Rust-Computable End-to-End Composition**:
Discharges the step-fuel bound directly from `bRoot.cost` whenever `bRoot.cost < u32::MAX`
(for example, any consensus-valid program checked by `analysis.is_consensus_cost_valid`):
passing `max_steps ≥ bRoot.cost / 20 + 1` requires no Spec-level fuel hypothesis, across all
16 combinators including `OP_JET`. -/
theorem exec_into_with_computed_bounds_of_cost
    {J : Simplicity.Ty → Simplicity.Ty → Type} {Env : Type}
    {js : Simplicity.JetSem J Env} {env : Env}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {jc : Simplicity.StaticAnalysis.JetCost J}
    (hjets : CoreJetCompatible js env jetId)
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) →
      Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena js.toJetRoot jetId
      tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    {witness_bits word_bits : Slice Std.U8}
    (hpay : PayloadsWf tyDenote nodes node_len.val srcIdx tgtIdx denote
      witness_bits word_bits)
    (root_idx : Std.U32) (hroot : root_idx.val < node_len.val)
    (jet_costs : Slice Std.U32)
    (hjc : JetCostsWf jetId jc jet_costs)
    (bounds bounds' : Slice analysis.NodeBounds)
    (hbounds : node_len.val ≤ bounds.length)
    (hcomp : analysis.compute_bounds_into tys ty_len nodes node_len jet_costs bounds =
      ok (core.result.Result.Ok (), bounds'))
    (bRoot : analysis.NodeBounds)
    (hbRoot_get : bounds'.val[root_idx.val]? = some bRoot)
    (tc tf : Std.U32)
    (htc : analysis.total_cells tys ty_len
      (nodes.val[root_idx.val]'(Nat.lt_of_lt_of_le hroot hwf.len_le_nodes)) bRoot =
      ok (core.result.Result.Ok tc))
    (htf : analysis.total_frames bRoot = ok (core.result.Result.Ok tf))
    (cells : Slice Std.U8) (read_frames write_frames : Slice bit_machine.Frame)
    (call_stack : Slice bit_machine.CallStep) (max_steps : Std.U32)
    (a : (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).Sem)
    (hcells_in : CellsMatch cells 0 (Simplicity.BitMachine.encode a))
    (hsz_cells : tc.val ≤ 8 * cells.length)
    (hsz_frames : tf.val ≤ min read_frames.length write_frames.length)
    (hsz_stack : bRoot.max_stack.val ≤ call_stack.length)
    (hcost_unsat : bRoot.cost.val < U32.max)
    (hfuel_cost : bRoot.cost.val / 20 + 1 ≤ max_steps.val) :
    ∃ res cells' rf' wf' cs',
      bit_machine.exec_into tys ty_len nodes roots node_len root_idx witness_bits word_bits
        cells read_frames write_frames call_stack max_steps =
        ok (res, cells', rf', wf', cs') ∧
      match Simplicity.eval js env (denote ⟨root_idx.val, hroot⟩) a with
      | some b =>
          ∃ outFrame,
            res = core.result.Result.Ok outFrame ∧
            outFrame.start.val = (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize ∧
            outFrame.cursor.val =
              (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize +
              (tyDenote (tgtIdx ⟨root_idx.val, hroot⟩)).bitSize ∧
            outFrame.«end».val =
              (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize +
              (tyDenote (tgtIdx ⟨root_idx.val, hroot⟩)).bitSize ∧
            outFrame._pad = 0#u32 ∧
            cells'.length = cells.length ∧
            rf'.length = read_frames.length ∧
            wf'.length = write_frames.length ∧
            cs'.length = call_stack.length ∧
            CellsMatch cells' (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize
              (Simplicity.BitMachine.encode b) ∧
            (∀ q, q < (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize →
              bitAt cells' q = bitAt cells q)
      | none =>
          res = core.result.Result.Err bit_machine.ExecError.AssertFailed ∨
          res = core.result.Result.Err bit_machine.ExecError.FailNode ∨
          res = core.result.Result.Err bit_machine.ExecError.JetFailed := by
  obtain ⟨res0, bounds0, hrun0, hlen0, hpost0⟩ :=
    compute_bounds_into_refines hwf hjc bounds hbounds
  rw [hcomp] at hrun0
  injection hrun0 with hpair
  injection hpair with hres_eq hb_eq
  subst hres_eq hb_eq
  have hb_ref0 := hpost0 ⟨root_idx.val, hroot⟩
  have hroot_blt : root_idx.val < bounds'.val.length := by
    simp only [Slice.length] at hlen0 hbounds; omega
  rw [List.getElem?_eq_getElem hroot_blt] at hbRoot_get
  injection hbRoot_get with hb_eq2
  subst hb_eq2
  have hcost_eq : Simplicity.StaticAnalysis.costBound jc
      (denote ⟨root_idx.val, hroot⟩) = (bounds'.val[root_idx.val]'hroot_blt).cost.val := by
    have hc := hb_ref0.cost
    simp only [Nat.min_def] at hc
    split at hc <;> omega
  have hstep_le := execSteps_le_costBound_div_20_add_one jc (denote ⟨root_idx.val, hroot⟩)
  exact exec_into_with_computed_bounds hjets hwf hpay root_idx hroot jet_costs hjc bounds bounds'
    hbounds hcomp (bounds'.val[root_idx.val]'hroot_blt)
    (List.getElem?_eq_getElem hroot_blt) tc tf htc htf
    cells read_frames write_frames call_stack max_steps a hcells_in
    hsz_cells hsz_frames hsz_stack (by omega)

/-- **Non-Vacuity of `exec_into_refines_eval`**:
Constructs a concrete 1-type (`unit`), 1-node (`iden : unit ⊢ unit`) arena via
`ty_push_unit_refines` and `node_push_iden_refines` and instantiates `exec_into_refines_eval`,
demonstrating that all hypotheses of the headline refinement theorem are simultaneously
satisfiable and yield `Ok { start := 0, cursor := 0, end := 0, _pad := 0 }`. -/
theorem exec_into_refines_eval_nonvacuous :
    ∃ (tys : Slice types.TyEntry) (ty_len : Std.Usize)
      (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
      (witness_bits word_bits cells : Slice Std.U8)
      (rf wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep)
      (cells' : Slice Std.U8) (rf' wf' : Slice bit_machine.Frame) (cs' : Slice bit_machine.CallStep),
      bit_machine.exec_into tys ty_len nodes roots node_len 0#u32 witness_bits word_bits
        cells rf wf cs 1#u32 =
        ok (core.result.Result.Ok
          { start := 0#u32, cursor := 0#u32, «end» := 0#u32, _pad := 0#u32 },
          cells', rf', wf', cs') := by
  have h2_usize : 2 ≤ Usize.max := by
    rcases Usize.bounds_eq with h | h <;> rw [h]
    · rw [U32.max_eq]; omega
    · rw [U64.max_eq]; omega
  let dTy : types.TyEntry := { tag := 0#u32, left := 0#u32, right := 0#u32, bit_width := 0#u32 }
  let dB32 : Array Std.U8 32#usize := ⟨List.replicate 32 0#u8, by simp⟩
  let dNd : node.Node :=
    { op := 0#u32, left := 0#u32, right := 0#u32, src_ty := 0#u32, tgt_ty := 0#u32,
      aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
  let dRt : node.NodeRoots := { cmr := dB32, imr := dB32, ihr := dB32, amr := dB32 }
  let dFr : bit_machine.Frame := { start := 0#u32, cursor := 0#u32, «end» := 0#u32, _pad := 0#u32 }
  let dSt : bit_machine.CallStep := { tag := 0#u32, arg := 0#u32 }
  let tys0 : Slice types.TyEntry := ⟨[dTy], by show 1 ≤ Usize.max; omega⟩
  let tmrs0 : Slice (Array Std.U8 32#usize) := ⟨[dB32], by show 1 ≤ Usize.max; omega⟩
  let nodes0 : Slice node.Node := ⟨[dNd], by show 1 ≤ Usize.max; omega⟩
  let roots0 : Slice node.NodeRoots := ⟨[dRt], by show 1 ≤ Usize.max; omega⟩
  let emptyBytes : Slice Std.U8 := ⟨[], Nat.zero_le _⟩
  let rf0 : Slice bit_machine.Frame := ⟨[dFr, dFr], by show 2 ≤ Usize.max; omega⟩
  let wf0 : Slice bit_machine.Frame := ⟨[dFr, dFr], by show 2 ≤ Usize.max; omega⟩
  let cs0 : Slice bit_machine.CallStep := ⟨[dSt], by show 1 ≤ Usize.max; omega⟩
  obtain ⟨resTy, tys1, tmrs1, tyLen1, _, _, _, hspecTy⟩ :=
    ty_push_unit_refines tys0 tmrs0 0#usize (fun i => Fin.elim0 i) (WfTyArena.empty tys0 tmrs0)
  cases resTy with
  | Err e =>
    obtain ⟨_, hnocap, _, _, _⟩ := hspecTy
    exfalso; apply hnocap
    refine ⟨by change 0 < 1; omega, by change 0 < 1; omega, Nat.zero_le _⟩
  | Ok tyIdx =>
    obtain ⟨htyLen1, _, _, _, _, _, hwfTy1⟩ := hspecTy
    have htyLen1_val : tyLen1.val = 1 := by simpa using htyLen1
    obtain ⟨tyDenote1, hwfTy1', hty_all_unit⟩ :
        ∃ (tyDenote1 : Fin tyLen1.val → Simplicity.Ty),
          WfTyArena tys1 tmrs1 tyLen1.val tyDenote1 ∧ ∀ i, tyDenote1 i = .unit :=
      ⟨_, hwfTy1, fun i => by simp [extendDenote]⟩
    obtain ⟨resNd, nodes1, roots1, nodeLen1, _, hspecNd⟩ :=
      node_push_iden_refines (J := fun _ _ => PEmpty)
        (jr := (Simplicity.JetSem.empty (Env := Unit)).toJetRoot) (jetId := fun j => nomatch j)
        tyLen1 0#usize
        (WfNodeArena.empty (Simplicity.JetSem.empty (Env := Unit)).toJetRoot (fun j => nomatch j)
          hwfTy1' nodes0 roots0)
        0#u32
    cases resNd with
    | Err e =>
      obtain ⟨hnocap, _⟩ := hspecNd
      exfalso; apply hnocap
      refine ⟨by change 0 < tyLen1.val; omega,
        by change 0 < 1; omega, by change 0 < 1; omega, Nat.zero_le _⟩
    | Ok ndIdx =>
      obtain ⟨ha0, hnodeLen1, srcIdx1, tgtIdx1, denote1, _, ⟨h0_lt, hnd1_0⟩, _, _,
        hsrc1_0, htgt1_0, hden1_0, hwfNd1⟩ := hspecNd
      have hnodeLen1_val : nodeLen1.val = 1 := by simpa using hnodeLen1
      have hroot0 : (0#u32).val < nodeLen1.val := by change 0 < nodeLen1.val; omega
      let r0 : Fin nodeLen1.val := ⟨(0#u32).val, hroot0⟩
      have hpay : PayloadsWf tyDenote1 nodes1 nodeLen1.val srcIdx1 tgtIdx1 denote1 emptyBytes emptyBytes := by
        refine ⟨?_, ?_⟩
        · intro i hi _ hop _
          have hi0 : i.val = (0#usize).val := by change i.val = 0; omega
          have hnd_eq : nodes1.val[i.val]'hi =
              { op := node.OP_IDEN, left := 0#u32, right := 0#u32,
                src_ty := 0#u32, tgt_ty := 0#u32, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 } := by
            have : nodes1.val[i.val]'hi = nodes1.val[(0#usize).val]'h0_lt := by congr 1
            rw [this, hnd1_0]
          rw [hnd_eq] at hop
          have hval := congrArg UScalar.val hop
          rw [op_iden_val, op_witness_val] at hval; omega
        · intro i hi _ _ _ _ hop _
          have hi0 : i.val = (0#usize).val := by change i.val = 0; omega
          have hnd_eq : nodes1.val[i.val]'hi =
              { op := node.OP_IDEN, left := 0#u32, right := 0#u32,
                src_ty := 0#u32, tgt_ty := 0#u32, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 } := by
            have : nodes1.val[i.val]'hi = nodes1.val[(0#usize).val]'h0_lt := by congr 1
            rw [this, hnd1_0]
          rw [hnd_eq] at hop
          have hval := congrArg UScalar.val hop
          rw [op_iden_val, op_word_val] at hval; omega
      have hty0_unit : tyDenote1 ⟨(0#u32).val, ha0⟩ = .unit := hty_all_unit _
      have hA_unit : tyDenote1 (srcIdx1 r0) = .unit := hty_all_unit _
      have hB_unit : tyDenote1 (tgtIdx1 r0) = .unit := hty_all_unit _
      have hden0_eq : denote1 r0 = castTerm hA_unit.symm hB_unit.symm .iden := by
        apply eq_of_heq
        have hr0_eq : r0 = ⟨(0#usize).val, by omega⟩ := Fin.ext rfl
        have hden_r0 : HEq (denote1 r0)
            (.iden : Simplicity.Term (fun _ _ => PEmpty)
              (tyDenote1 ⟨(0#u32).val, ha0⟩) (tyDenote1 ⟨(0#u32).val, ha0⟩)) := by
          rw [hr0_eq]; exact hden1_0
        refine hden_r0.trans ?_
        have h1 : ∀ {T : Simplicity.Ty} (h : T = .unit),
            HEq (.iden : Simplicity.Term (fun _ _ => PEmpty) T T)
                (.iden : Simplicity.Term (fun _ _ => PEmpty) .unit .unit) := by
          intro T h; subst h; rfl
        exact (h1 hty0_unit).trans (castTerm_heq hA_unit.symm hB_unit.symm .iden).symm
      let aIn : (tyDenote1 (srcIdx1 r0)).Sem := hA_unit.symm ▸ ()
      have hcells_in : CellsMatch emptyBytes 0 (Simplicity.BitMachine.encode aIn) := by
        intro k hk
        have hlen : (Simplicity.BitMachine.encode aIn).length = 0 := by
          rw [Simplicity.BitMachine.encode_length, hA_unit]; rfl
        omega
      have hcap_cells : Simplicity.StaticAnalysis.totalCells (denote1 r0) ≤
          min (8 * emptyBytes.length) U32.max := by
        rw [hden0_eq, totalCells_castTerm]
        simp [Simplicity.StaticAnalysis.totalCells, Simplicity.StaticAnalysis.extraCells, Simplicity.Ty.bitSize]
      have hcap_frames : Simplicity.StaticAnalysis.totalFrames (denote1 r0) ≤
          min (min rf0.length wf0.length) U32.max := by
        rw [hden0_eq, totalFrames_castTerm]
        simp [Simplicity.StaticAnalysis.totalFrames, Simplicity.StaticAnalysis.ioExtraFrames,
          Simplicity.StaticAnalysis.extraFrames, rf0, wf0, Slice.length, u32_max_eq]
      have hcap_stack : maxStack (denote1 r0) ≤ min cs0.length U32.max := by
        rw [hden0_eq, maxStack_castTerm]
        simp [maxStack, cs0, Slice.length, u32_max_eq]
      have hfuel : execSteps (denote1 r0) ≤ (1#u32).val := by
        rw [hden0_eq, execSteps_castTerm]
        simp [execSteps]
      obtain ⟨res, cells', rf', wf', cs', hexec, hmatch⟩ :=
        exec_into_refines_eval (CoreJetCompatible.empty ()) hwfNd1 hpay 0#u32 hroot0
          emptyBytes rf0 wf0 cs0 1#u32 aIn hcells_in hcap_cells hcap_frames hcap_stack hfuel
      have heval_some : ∃ b,
          Simplicity.eval (Simplicity.JetSem.empty (Env := Unit)) () (denote1 r0) aIn = some b := by
        have htr : ∀ {A B : Simplicity.Ty} (hA : .unit = A) (hB : .unit = B) (x : A.Sem),
            Simplicity.eval (Simplicity.JetSem.empty (Env := Unit)) ()
              (castTerm hA hB (.iden : Simplicity.Term (fun _ _ => PEmpty) .unit .unit)) x =
              some (hB ▸ (hA ▸ x)) := by
          intro A B hA hB x; subst hA; subst hB; rfl
        rw [hden0_eq]
        exact ⟨_, htr hA_unit.symm hB_unit.symm aIn⟩
      obtain ⟨b, hb_eval⟩ := heval_some
      rw [hb_eval] at hmatch
      obtain ⟨outFrame, rfl, hst_v, hcu_v, hen_v, hpad_v, _, _, _, _, _, _⟩ := hmatch
      have hst0 : outFrame.start = 0#u32 := by
        rw [u32_eq_iff, hst_v, hty_all_unit]; rfl
      have hcu0 : outFrame.cursor = 0#u32 := by
        rw [u32_eq_iff, hcu_v, hty_all_unit, hty_all_unit]; rfl
      have hen0 : outFrame.«end» = 0#u32 := by
        rw [u32_eq_iff, hen_v, hty_all_unit, hty_all_unit]; rfl
      have hout_eq : outFrame = { start := 0#u32, cursor := 0#u32, «end» := 0#u32, _pad := 0#u32 } := by
        cases outFrame; dsimp only at hst0 hcu0 hen0 hpad_v; subst hst0 hcu0 hen0 hpad_v; rfl
      rw [hout_eq] at hexec
      exact ⟨tys1, tyLen1, nodes1, roots1, nodeLen1, emptyBytes, emptyBytes, emptyBytes,
        rf0, wf0, cs0, cells', rf', wf', cs', hexec⟩

/-- **End-to-End `CoreJet` Non-Vacuity (`exec_into_with_computed_bounds_of_cost` with real jets)**:
Builds a concrete 2-type (`unit`, `2 = unit + unit`), 1-node (`CoreJet.verify`) arena via
`ty_push_unit_refines`, `ty_push_sum_refines`, and `node_push_jet_refines`, computes its static
bounds against `jets.core.CORE_JET_COSTS` via `compute_bounds_into_ok_of_fit`, and instantiates
`exec_into_with_computed_bounds_of_cost` with `CoreJetCompatible.coreJet` on BOTH:
- input `1` (`0x80`), yielding `Ok { start := 1, cursor := 1, end := 1, _pad := 0 }`;
- input `0` (`0x00`), cleanly aborting via `Err AssertFailed ∨ Err FailNode ∨ Err JetFailed`. -/
theorem exec_into_refines_eval_coreJet_nonvacuous :
    ∃ (tys : Slice types.TyEntry) (ty_len : Std.Usize)
      (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
      (witness_bits word_bits cells_ok cells_fail : Slice Std.U8)
      (rf wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep)
      (cells1 cells2 : Slice Std.U8) (rf1 rf2 wf1 wf2 : Slice bit_machine.Frame)
      (cs1 cs2 : Slice bit_machine.CallStep) (e : bit_machine.ExecError),
      bit_machine.exec_into tys ty_len nodes roots node_len 0#u32 witness_bits word_bits
        cells_ok rf wf cs 8#u32 =
        ok (core.result.Result.Ok
          { start := 1#u32, cursor := 1#u32, «end» := 1#u32, _pad := 0#u32 },
          cells1, rf1, wf1, cs1) ∧
      bit_machine.exec_into tys ty_len nodes roots node_len 0#u32 witness_bits word_bits
        cells_fail rf wf cs 8#u32 =
        ok (core.result.Result.Err e, cells2, rf2, wf2, cs2) ∧
      (e = bit_machine.ExecError.AssertFailed ∨ e = bit_machine.ExecError.FailNode ∨
        e = bit_machine.ExecError.JetFailed) := by
  have h2_usize : 2 ≤ Usize.max := by
    rcases Usize.bounds_eq with h | h <;> rw [h]
    · rw [U32.max_eq]; omega
    · rw [U64.max_eq]; omega
  let dTy : types.TyEntry := { tag := 0#u32, left := 0#u32, right := 0#u32, bit_width := 0#u32 }
  let dB32 : Array Std.U8 32#usize := ⟨List.replicate 32 0#u8, by simp⟩
  let dNd : node.Node :=
    { op := 0#u32, left := 0#u32, right := 0#u32, src_ty := 0#u32, tgt_ty := 0#u32,
      aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
  let dRt : node.NodeRoots := { cmr := dB32, imr := dB32, ihr := dB32, amr := dB32 }
  let dFr : bit_machine.Frame := { start := 0#u32, cursor := 0#u32, «end» := 0#u32, _pad := 0#u32 }
  let dSt : bit_machine.CallStep := { tag := 0#u32, arg := 0#u32 }
  let dBd : analysis.NodeBounds :=
    { cost := 0#u32, extra_cells := 0#u32, extra_frames := 0#u32, max_stack := 0#u32 }
  let tys0 : Slice types.TyEntry := ⟨[dTy, dTy], by show 2 ≤ Usize.max; omega⟩
  let tmrs0 : Slice (Array Std.U8 32#usize) := ⟨[dB32, dB32], by show 2 ≤ Usize.max; omega⟩
  let nodes0 : Slice node.Node := ⟨[dNd], by show 1 ≤ Usize.max; omega⟩
  let roots0 : Slice node.NodeRoots := ⟨[dRt], by show 1 ≤ Usize.max; omega⟩
  let bounds0 : Slice analysis.NodeBounds := ⟨[dBd], by show 1 ≤ Usize.max; omega⟩
  let emptyBytes : Slice Std.U8 := ⟨[], Nat.zero_le _⟩
  let cellsOk : Slice Std.U8 := ⟨[0x80#u8], by show 1 ≤ Usize.max; omega⟩
  let cellsFail : Slice Std.U8 := ⟨[0x00#u8], by show 1 ≤ Usize.max; omega⟩
  let rf0 : Slice bit_machine.Frame := ⟨[dFr, dFr], by show 2 ≤ Usize.max; omega⟩
  let wf0 : Slice bit_machine.Frame := ⟨[dFr, dFr], by show 2 ≤ Usize.max; omega⟩
  let cs0 : Slice bit_machine.CallStep := ⟨[dSt], by show 1 ≤ Usize.max; omega⟩
  -- Type 0: unit
  obtain ⟨resTy1, tys1, tmrs1, tyLen1, _, htys1_len, htmrs1_len, hspecTy1⟩ :=
    ty_push_unit_refines tys0 tmrs0 0#usize (fun i => Fin.elim0 i) (WfTyArena.empty tys0 tmrs0)
  cases resTy1 with
  | Err _ =>
    obtain ⟨_, hnocap, _, _, _⟩ := hspecTy1
    exact False.elim (hnocap ⟨by change 0 < 2; omega, by change 0 < 2; omega, Nat.zero_le _⟩)
  | Ok _ =>
    obtain ⟨htyLen1, _, _, _, _, _, hwfTy1⟩ := hspecTy1
    have htyLen1_val : tyLen1.val = 1 := by simpa using htyLen1
    obtain ⟨tyDen1, hwfTy1', htyDen1_all⟩ :
        ∃ (tyDen1 : Fin tyLen1.val → Simplicity.Ty),
          WfTyArena tys1 tmrs1 tyLen1.val tyDen1 ∧ ∀ i, tyDen1 i = .unit :=
      ⟨_, hwfTy1, fun i => by simp [extendDenote]⟩
    -- Type 1: sum unit unit = word 0
    obtain ⟨resTy2, tys2, tmrs2, tyLen2, _, _, _, hspecTy2⟩ :=
      ty_push_sum_refines tys1 tmrs1 tyLen1 tyDen1 hwfTy1' 0#u32 0#u32
    cases resTy2 with
    | Err _ =>
      obtain ⟨hnocap, _, _, _⟩ := hspecTy2
      exfalso; apply hnocap
      refine ⟨by change 0 < tyLen1.val; omega, by change 0 < tyLen1.val; omega, ?_,
        by rw [htys1_len]; show tyLen1.val < 2; omega,
        by rw [htmrs1_len]; show tyLen1.val < 2; omega,
        by rw [u32_max_eq]; omega⟩
      rw [htyDen1_all]
      show (Simplicity.Ty.sum .unit .unit).bitSize ≤ types.MAX_CELLS.val
      unfold types.MAX_CELLS; decide
    | Ok _ =>
      obtain ⟨_, _, htyLen2, _, _, _, _, _, _, hwfTy2⟩ := hspecTy2
      have htyLen2_val : tyLen2.val = 2 := by omega
      obtain ⟨tyDen2, hwfTy2', htyDen2_0, htyDen2_1⟩ :
          ∃ (tyDen2 : Fin tyLen2.val → Simplicity.Ty),
            WfTyArena tys2 tmrs2 tyLen2.val tyDen2 ∧
            (∀ h : (0#u32).val < tyLen2.val, tyDen2 ⟨(0#u32).val, h⟩ = .unit) ∧
            (∀ h : (1#u32).val < tyLen2.val, tyDen2 ⟨(1#u32).val, h⟩ = .word 0) :=
        ⟨_, hwfTy2,
         fun h => by simp [extendDenote, htyLen1_val, htyDen1_all],
         fun h => by simp [extendDenote, htyLen1_val, htyDen1_all, Simplicity.Ty.word, Simplicity.Ty.two]⟩
      -- Node 0: jet CoreJet.verify
      let castJet : ∀ {A A' B B' : Simplicity.Ty}, A = A' → B = B' →
          Simplicity.CoreJet A B → Simplicity.CoreJet A' B'
        | _, _, _, _, rfl, rfl, j => j
      have hcastJet_cmr : ∀ {A A' B B' : Simplicity.Ty} (hA : A = A') (hB : B = B')
          (j : Simplicity.CoreJet A B), (castJet hA hB j).cmr = j.cmr := by
        intro _ _ _ _ hA hB j; subst hA; subst hB; rfl
      have hcastJet_id : ∀ {A A' B B' : Simplicity.Ty} (hA : A = A') (hB : B = B')
          (j : Simplicity.CoreJet A B), coreJetId (castJet hA hB j) = coreJetId j := by
        intro _ _ _ _ hA hB j; subst hA; subst hB; rfl
      let verifyCmr : Array Std.U8 32#usize :=
        jets.core.CORE_JET_CMRS.val[Simplicity.CoreJet.verify.id]'(by
          rw [jets.core.CORE_JET_CMRS.property]; decide)
      obtain ⟨resNd, nodes1, roots1, nodeLen1, _, hspecNd⟩ :=
        node_push_jet_refines (J := Simplicity.CoreJet)
          (jr := Simplicity.CoreJet.jetSem.toJetRoot) (jetId := coreJetId)
          tyLen2 0#usize
          (WfNodeArena.empty Simplicity.CoreJet.jetSem.toJetRoot coreJetId hwfTy2' nodes0 roots0)
          1#u32 0#u32 (coreJetId Simplicity.CoreJet.verify) verifyCmr
          (fun hsrc htgt => castJet (htyDen2_1 hsrc).symm (htyDen2_0 htgt).symm Simplicity.CoreJet.verify)
          (fun hsrc htgt => by
            show toBytesList verifyCmr = (castJet _ _ Simplicity.CoreJet.verify).cmr.toBytes
            rw [hcastJet_cmr]
            exact core_jet_cmrs_getElem Simplicity.CoreJet.verify)
          (fun hsrc htgt => (hcastJet_id _ _ Simplicity.CoreJet.verify).symm)
      cases resNd with
      | Err _ =>
        obtain ⟨hnocap, _⟩ := hspecNd
        exfalso; apply hnocap
        exact ⟨by change 1 < tyLen2.val; omega, by change 0 < tyLen2.val; omega,
          by change 0 < 1; omega, by change 0 < 1; omega, Nat.zero_le _⟩
      | Ok _ =>
        obtain ⟨hsrc1, htgt0, hnodeLen1, srcIdx1, tgtIdx1, denote1, _, ⟨h0_lt, hnd1_0⟩, _, _,
          _, _, hden1_0, hwfNd1⟩ := hspecNd
        have hnodeLen1_val : nodeLen1.val = 1 := by simpa using hnodeLen1
        have hroot0 : (0#u32).val < nodeLen1.val := by change 0 < nodeLen1.val; omega
        let r0 : Fin nodeLen1.val := ⟨(0#u32).val, hroot0⟩
        have hsrc_r0 : tyDen2 (srcIdx1 r0) = .word 0 := by
          have he := hwfNd1.entry_wf r0; dsimp only at he
          have hnd_eq : nodes1.val[r0.val]'(Nat.lt_of_lt_of_le r0.isLt hwfNd1.len_le_nodes) =
              nodes1.val[(0#usize).val]'h0_lt := rfl
          have hst := he.1; rw [hnd_eq, hnd1_0] at hst
          have hfin : srcIdx1 r0 = ⟨(1#u32).val, hsrc1⟩ := Fin.ext hst.symm
          rw [hfin]; exact htyDen2_1 hsrc1
        have htgt_r0 : tyDen2 (tgtIdx1 r0) = .unit := by
          have he := hwfNd1.entry_wf r0; dsimp only at he
          have hnd_eq : nodes1.val[r0.val]'(Nat.lt_of_lt_of_le r0.isLt hwfNd1.len_le_nodes) =
              nodes1.val[(0#usize).val]'h0_lt := rfl
          have htt := he.2.1; rw [hnd_eq, hnd1_0] at htt
          have hfin : tgtIdx1 r0 = ⟨(0#u32).val, htgt0⟩ := Fin.ext htt.symm
          rw [hfin]; exact htyDen2_0 htgt0
        have hden0_eq : denote1 r0 =
            castTerm hsrc_r0.symm htgt_r0.symm (.jet Simplicity.CoreJet.verify) := by
          apply eq_of_heq
          have hr0_eq : r0 = ⟨(0#usize).val, by omega⟩ := Fin.ext rfl
          have hden_r0 : HEq (denote1 r0)
              (.jet (castJet (htyDen2_1 hsrc1).symm (htyDen2_0 htgt0).symm Simplicity.CoreJet.verify) :
                Simplicity.Term Simplicity.CoreJet _ _) := by
            rw [hr0_eq]; exact hden1_0
          have h1 : ∀ {A A' B B' : Simplicity.Ty} (hA : A = A') (hB : B = B')
              (j : Simplicity.CoreJet A B),
              HEq (.jet (castJet hA hB j) : Simplicity.Term Simplicity.CoreJet A' B')
                  (.jet j : Simplicity.Term Simplicity.CoreJet A B) := by
            intro _ _ _ _ hA hB j; subst hA; subst hB; rfl
          exact hden_r0.trans
            ((h1 _ _ Simplicity.CoreJet.verify).trans (castTerm_heq hsrc_r0.symm htgt_r0.symm _).symm)
        have hpay : PayloadsWf tyDen2 nodes1 nodeLen1.val srcIdx1 tgtIdx1 denote1 emptyBytes emptyBytes := by
          refine ⟨?_, ?_⟩ <;>
          · intro i hi
            have hi0 : i.val = (0#usize).val := by change i.val = 0; omega
            have hnd_eq : nodes1.val[i.val]'hi = nodes1.val[(0#usize).val]'h0_lt := by congr 1
            rw [hnd_eq, hnd1_0]
            first
            | (intro _ hop _; have hval := congrArg UScalar.val hop
               rw [op_jet_val, op_witness_val] at hval; omega)
            | (intro _ _ _ _ hop _; have hval := congrArg UScalar.val hop
               rw [op_jet_val, op_word_val] at hval; omega)
        have hfit : ∀ (i : Fin nodeLen1.val), BoundsFitU32 (denote1 i) := by
          intro i
          have hir0 : i = r0 := Fin.ext (by change i.val = 0; omega)
          subst hir0; rw [hden0_eq]
          refine ⟨?_, ?_, ?_⟩
          · rw [extraCells_castTerm]; simp [Simplicity.StaticAnalysis.extraCells]
          · rw [extraFrames_castTerm]; simp [Simplicity.StaticAnalysis.extraFrames]
          · rw [maxStack_castTerm]; simp [maxStack, u32_max_eq]
        obtain ⟨bounds', hcomp, hblen', hb_post⟩ :=
          compute_bounds_into_ok_of_fit hwfNd1 coreJetCosts_wf bounds0
            (by change nodeLen1.val ≤ 1; omega) hfit
        have hroot_blt : (0#u32).val < bounds'.val.length := by
          have hb0 : bounds0.length = 1 := rfl
          have hbl : bounds'.val.length = bounds'.length := rfl
          omega
        set bRoot := bounds'.val[(0#u32).val]'hroot_blt
        have hb_ref : BoundsRefines Simplicity.CoreJet.jetCost (denote1 r0) bRoot := hb_post r0
        obtain ⟨res_tc, htc_run, htc_spec⟩ := total_cells_refines hwfNd1 r0 hb_ref
        have htc_val_eq : Simplicity.StaticAnalysis.totalCells (denote1 r0) = 1 := by
          rw [hden0_eq, totalCells_castTerm]
          simp [Simplicity.StaticAnalysis.totalCells, Simplicity.StaticAnalysis.extraCells,
            Simplicity.Ty.word, Simplicity.Ty.two, Simplicity.Ty.bitSize]
        cases res_tc with
        | Err _ => exfalso; have := htc_spec.2; rw [htc_val_eq, u32_max_eq] at this; omega
        | Ok tc =>
          obtain ⟨htc_v, _⟩ := htc_spec
          obtain ⟨res_tf, htf_run, htf_spec⟩ := total_frames_refines hb_ref
          have htf_val_eq : Simplicity.StaticAnalysis.totalFrames (denote1 r0) = 2 := by
            rw [hden0_eq, totalFrames_castTerm]
            simp [Simplicity.StaticAnalysis.totalFrames, Simplicity.StaticAnalysis.ioExtraFrames,
              Simplicity.StaticAnalysis.extraFrames]
          cases res_tf with
          | Err _ => exfalso; have := htf_spec.2; rw [htf_val_eq, u32_max_eq] at this; omega
          | Ok tf =>
            obtain ⟨htf_v, _⟩ := htf_spec
            have hcost_val : bRoot.cost.val = 144 := by
              have hc := hb_ref.cost
              rw [hden0_eq, costBound_castTerm] at hc
              have hcb : Simplicity.StaticAnalysis.costBound Simplicity.CoreJet.jetCost
                  (.jet Simplicity.CoreJet.verify) = 144 := by decide
              rw [hcb, u32_max_eq] at hc; exact hc
            have hms_val : bRoot.max_stack.val = 1 := by
              have hm := hb_ref.max_stack
              rw [hden0_eq, maxStack_castTerm] at hm; exact hm
            have heval_cast : ∀ {A B : Simplicity.Ty} (hA : Simplicity.Ty.word 0 = A) (hB : Simplicity.Ty.unit = B)
                (x : A.Sem),
                Simplicity.eval Simplicity.CoreJet.jetSem ()
                  (castTerm hA hB (.jet Simplicity.CoreJet.verify)) x =
                (Simplicity.CoreJet.verify.eval (hA ▸ x)).map (fun y => hB ▸ y) := by
              intro A B hA hB x; subst hA; subst hB
              change Simplicity.CoreJet.verify.eval x = (Simplicity.CoreJet.verify.eval x).map id
              cases Simplicity.CoreJet.verify.eval x <;> rfl
            -- Branch 1: input = 1 (0x80) -> Ok { start := 1, cursor := 1, end := 1, _pad := 0 }
            let aOk : (tyDen2 (srcIdx1 r0)).Sem := hsrc_r0.symm ▸ (Sum.inr () : (Simplicity.Ty.word 0).Sem)
            have hcells_ok_in : CellsMatch cellsOk 0 (Simplicity.BitMachine.encode aOk) := by
              have hbit_ok : bitAt cellsOk 0 = true := by
                have h0 : 0 / 8 < cellsOk.length := by change 0 < 1; omega
                simp only [bitAt, dif_pos h0]
                show (0x80#u8).bv.getLsbD 7 = true; decide
              have hcm : ∀ {A : Simplicity.Ty} (hA : Simplicity.Ty.word 0 = A),
                  CellsMatch cellsOk 0 (Simplicity.BitMachine.encode (A := A) (hA ▸ (Sum.inr () : (Simplicity.Ty.word 0).Sem))) := by
                intro A hA; subst hA
                exact CellsMatch.singleton cellsOk 0 true hbit_ok
              exact hcm hsrc_r0.symm
            obtain ⟨res1, cells1, rf1, wf1, cs1, hexec1, hmatch1⟩ :=
              exec_into_with_computed_bounds_of_cost CoreJetCompatible.coreJet hwfNd1 hpay
                0#u32 hroot0 (Array.to_slice jets.core.CORE_JET_COSTS) coreJetCosts_wf
                bounds0 bounds' (by change nodeLen1.val ≤ 1; omega) hcomp
                bRoot (List.getElem?_eq_getElem hroot_blt) tc tf htc_run htf_run
                cellsOk rf0 wf0 cs0 8#u32 aOk hcells_ok_in
                (by change tc.val ≤ 8 * 1; omega)
                (by change tf.val ≤ min 2 2; omega)
                (by change bRoot.max_stack.val ≤ 1; omega)
                (by rw [hcost_val, u32_max_eq]; omega)
                (by rw [hcost_val]; decide)
            have heval1 : Simplicity.eval Simplicity.CoreJet.jetSem () (denote1 r0) aOk =
                some (htgt_r0.symm ▸ ()) := by
              rw [hden0_eq, heval_cast hsrc_r0.symm htgt_r0.symm aOk]
              have hcast_id : ∀ {A : Simplicity.Ty} (h : Simplicity.Ty.word 0 = A) (x : (Simplicity.Ty.word 0).Sem),
                  (h ▸ (h ▸ x : A.Sem) : (Simplicity.Ty.word 0).Sem) = x := by
                intro A h x; subst h; rfl
              simp only [aOk, hcast_id]; rfl
            rw [heval1] at hmatch1
            obtain ⟨outFrame, rfl, hst_v, hcu_v, hen_v, hpad_v, _, _, _, _, _, _⟩ := hmatch1
            have hst1 : outFrame.start = 1#u32 := by
              rw [u32_eq_iff, hst_v, hsrc_r0]; decide
            have hcu1 : outFrame.cursor = 1#u32 := by
              rw [u32_eq_iff, hcu_v, hsrc_r0, htgt_r0]; decide
            have hen1 : outFrame.«end» = 1#u32 := by
              rw [u32_eq_iff, hen_v, hsrc_r0, htgt_r0]; decide
            have hout1 : outFrame = { start := 1#u32, cursor := 1#u32, «end» := 1#u32, _pad := 0#u32 } := by
              cases outFrame; dsimp only at hst1 hcu1 hen1 hpad_v; subst hst1 hcu1 hen1 hpad_v; rfl
            rw [hout1] at hexec1
            -- Branch 2: input = 0 (0x00) -> semantic abort Err e
            let aFail : (tyDen2 (srcIdx1 r0)).Sem := hsrc_r0.symm ▸ (Sum.inl () : (Simplicity.Ty.word 0).Sem)
            have hcells_fail_in : CellsMatch cellsFail 0 (Simplicity.BitMachine.encode aFail) := by
              have hbit_fail : bitAt cellsFail 0 = false := by
                have h0 : 0 / 8 < cellsFail.length := by change 0 < 1; omega
                simp only [bitAt, dif_pos h0]
                show (0x00#u8).bv.getLsbD 7 = false; decide
              have hcm : ∀ {A : Simplicity.Ty} (hA : Simplicity.Ty.word 0 = A),
                  CellsMatch cellsFail 0 (Simplicity.BitMachine.encode (A := A) (hA ▸ (Sum.inl () : (Simplicity.Ty.word 0).Sem))) := by
                intro A hA; subst hA
                exact CellsMatch.singleton cellsFail 0 false hbit_fail
              exact hcm hsrc_r0.symm
            obtain ⟨res2, cells2, rf2, wf2, cs2, hexec2, hmatch2⟩ :=
              exec_into_with_computed_bounds_of_cost CoreJetCompatible.coreJet hwfNd1 hpay
                0#u32 hroot0 (Array.to_slice jets.core.CORE_JET_COSTS) coreJetCosts_wf
                bounds0 bounds' (by change nodeLen1.val ≤ 1; omega) hcomp
                bRoot (List.getElem?_eq_getElem hroot_blt) tc tf htc_run htf_run
                cellsFail rf0 wf0 cs0 8#u32 aFail hcells_fail_in
                (by change tc.val ≤ 8 * 1; omega)
                (by change tf.val ≤ min 2 2; omega)
                (by change bRoot.max_stack.val ≤ 1; omega)
                (by rw [hcost_val, u32_max_eq]; omega)
                (by rw [hcost_val]; decide)
            have heval2 : Simplicity.eval Simplicity.CoreJet.jetSem () (denote1 r0) aFail = none := by
              rw [hden0_eq, heval_cast hsrc_r0.symm htgt_r0.symm aFail]
              have hcast_id : ∀ {A : Simplicity.Ty} (h : Simplicity.Ty.word 0 = A) (x : (Simplicity.Ty.word 0).Sem),
                  (h ▸ (h ▸ x : A.Sem) : (Simplicity.Ty.word 0).Sem) = x := by
                intro A h x; subst h; rfl
              simp only [aFail, hcast_id]; rfl
            rw [heval2] at hmatch2
            rcases hmatch2 with rfl | rfl | rfl
            · exact ⟨tys2, tyLen2, nodes1, roots1, nodeLen1, emptyBytes, emptyBytes, cellsOk, cellsFail,
                rf0, wf0, cs0, cells1, cells2, rf1, rf2, wf1, wf2, cs1, cs2, _, hexec1, hexec2, Or.inl rfl⟩
            · exact ⟨tys2, tyLen2, nodes1, roots1, nodeLen1, emptyBytes, emptyBytes, cellsOk, cellsFail,
                rf0, wf0, cs0, cells1, cells2, rf1, rf2, wf1, wf2, cs1, cs2, _, hexec1, hexec2, Or.inr (Or.inl rfl)⟩
            · exact ⟨tys2, tyLen2, nodes1, roots1, nodeLen1, emptyBytes, emptyBytes, cellsOk, cellsFail,
                rf0, wf0, cs0, cells1, cells2, rf1, rf2, wf1, wf2, cs1, cs2, _, hexec1, hexec2, Or.inr (Or.inr rfl)⟩

end SimplicityCore.Verification.BitMachine
