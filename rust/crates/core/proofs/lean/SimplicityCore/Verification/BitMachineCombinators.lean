import SimplicityCore.Verification.BitMachineSteps

/-! Compositional proofs for the shared `bit_machine.run_loop` driver.
`RunPost` records the frame, stack and fuel guarantees used to compose steps.
`BitMachine` uses these lemmas for the induction over the node arena. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common
open SimplicityCore.Verification.Types

namespace SimplicityCore.Verification.BitMachine.Internal

open simplicity_core

/-! ### Sequencing and primitive outcomes -/

theorem exec_seq_assoc (p q r : Simplicity.BitMachine.Program) (s : Simplicity.BitMachine.RunState) :
    Simplicity.BitMachine.exec (.seq (.seq p q) r) s = Simplicity.BitMachine.exec (.seq p (.seq q r)) s := by
  simp only [Simplicity.BitMachine.exec]
  cases Simplicity.BitMachine.exec p s <;> rfl

theorem exec_seq_running {p q : Simplicity.BitMachine.Program} {s s₁ : Simplicity.BitMachine.RunState}
    (hp : Simplicity.BitMachine.exec p s = .running s₁) :
    Simplicity.BitMachine.exec (.seq p q) s = Simplicity.BitMachine.exec q s₁ := by
  simp only [Simplicity.BitMachine.exec, hp]

theorem exec_prim_seq {p q : Simplicity.BitMachine.Program} {s : Simplicity.BitMachine.RunState}
    (hne : Simplicity.BitMachine.exec p s ≠ .aborted)
    (hnc : Simplicity.BitMachine.exec (.seq p q) s ≠ .crashed) :
    ∃ s₁, Simplicity.BitMachine.exec p s = .running s₁ ∧
      Simplicity.BitMachine.exec (.seq p q) s = Simplicity.BitMachine.exec q s₁ ∧
      Simplicity.BitMachine.exec q s₁ ≠ .crashed := by
  cases hp : Simplicity.BitMachine.exec p s with
  | crashed => exact False.elim (hnc (by simp [Simplicity.BitMachine.exec, hp]))
  | aborted => exact False.elim (hne hp)
  | running s₁ => exact ⟨s₁, rfl, exec_seq_running hp, by rwa [exec_seq_running hp] at hnc⟩

theorem exec_prim_end {p : Simplicity.BitMachine.Program} {s : Simplicity.BitMachine.RunState}
    (hne : Simplicity.BitMachine.exec p s ≠ .aborted) (hnc : Simplicity.BitMachine.exec p s ≠ .crashed) :
    ∃ s₁, Simplicity.BitMachine.exec p s = .running s₁ := by
  cases hp : Simplicity.BitMachine.exec p s with
  | crashed => exact False.elim (hnc hp)
  | aborted => exact False.elim (hne hp)
  | running s₁ => exact ⟨s₁, rfl⟩

theorem prim_ne_aborted_write (b) (s) : Simplicity.BitMachine.exec (.write b) s ≠ .aborted := by
  simp only [Simplicity.BitMachine.exec]
  split <;> simp

theorem prim_ne_aborted_skip (n) (s) : Simplicity.BitMachine.exec (.skip n) s ≠ .aborted := by
  simp only [Simplicity.BitMachine.exec]
  split <;> simp

theorem prim_ne_aborted_writeCells (cs) (s) : Simplicity.BitMachine.exec (.writeCells cs) s ≠ .aborted := by
  simp only [Simplicity.BitMachine.exec]
  split <;> simp

theorem prim_ne_aborted_copy (n) (s) : Simplicity.BitMachine.exec (.copy n) s ≠ .aborted := by
  simp only [Simplicity.BitMachine.exec]
  split <;> simp

theorem prim_ne_aborted_fwd (n) (s) : Simplicity.BitMachine.exec (.fwd n) s ≠ .aborted := by
  simp only [Simplicity.BitMachine.exec]
  split <;> simp

private theorem prim_ne_aborted_bwd (n) (s) : Simplicity.BitMachine.exec (.bwd n) s ≠ .aborted := by
  simp only [Simplicity.BitMachine.exec]
  split <;> simp

theorem prim_ne_aborted_newFrame (n) (s) : Simplicity.BitMachine.exec (.newFrame n) s ≠ .aborted := by
  simp [Simplicity.BitMachine.exec]

theorem prim_ne_aborted_moveFrame (s) : Simplicity.BitMachine.exec .moveFrame s ≠ .aborted := by
  rcases s with ⟨_, _, ⟨_, _ | _⟩, _ | _⟩ <;> simp [Simplicity.BitMachine.exec]

theorem prim_ne_aborted_dropFrame (s) : Simplicity.BitMachine.exec .dropFrame s ≠ .aborted := by
  rcases s with ⟨_ | _, _, _, _⟩ <;> simp [Simplicity.BitMachine.exec]

theorem exec_disconnect_peel (a b c : Nat) (cmr : List Simplicity.BitMachine.Cell)
    (p1 p2 : Simplicity.BitMachine.Program) (s : Simplicity.BitMachine.RunState) :
    Simplicity.BitMachine.exec
      (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq
        (.newFrame (256 + a)) (.writeCells cmr)) (.copy a)) .moveFrame)
        (.newFrame (b + c))) p1) .moveFrame) (.copy b)) (.fwd b)) p2) .dropFrame) .dropFrame) s =
    Simplicity.BitMachine.exec
      (.seq (.newFrame (256 + a)) (.seq (.writeCells cmr) (.seq (.copy a) (.seq .moveFrame
        (.seq (.newFrame (b + c)) (.seq p1 (.seq .moveFrame (.seq (.copy b)
          (.seq (.fwd b) (.seq p2 (.seq .dropFrame .dropFrame))))))))))) s := by
  repeat rw [exec_seq_assoc]

/-! ### Loop steps and postconditions -/

section LoopRefinement
variable {profile : bit_machine.Environment}

theorem exec_into_loop_done_empty
    {tys : Slice types.TyEntry} {tl : Std.Usize} {nodes : Slice node.Node}
    {roots : Slice node.NodeRoots} {nl : Std.Usize} {wb wdb cells : Slice Std.U8}
    {rf wf : Slice bit_machine.Frame} {cs : Slice bit_machine.CallStep}
    {regs : bit_machine.Regs} {rem : Std.U32} (hzero : regs.stack_len.val = 0) :
    bit_machine.run_loop profile tys tl nodes roots nl wb wdb cells rf wf cs regs rem =
      ok (cells, rf, wf, cs, regs, core.result.Result.Ok ()) := by
  unfold bit_machine.run_loop
  apply loop_done
  unfold bit_machine.run_loop.body
  have : ¬ (regs.stack_len > 0#u32) := by
    show ¬ ((0#u32).val < regs.stack_len.val)
    change ¬ (0 < _)
    omega
  simp only [this, ↓reduceIte]

theorem stack_index (height : Std.U32) (k : Nat) (h : height.val = k + 1) :
    ∃ i : Std.U32, i.val = k := by
  have bound : height.val < 2^32 := height.hBounds
  exact ⟨u32 k, val32 (by omega)⟩

section LoopStep
variable
    {tys : Slice types.TyEntry} {tl : Std.Usize} {nodes : Slice node.Node}
    {roots : Slice node.NodeRoots} {nl : Std.Usize} {wb wdb cells c1 : Slice Std.U8}
    {rf rf1 wf wf1 : Slice bit_machine.Frame} {cs cs1 : Slice bit_machine.CallStep}
    {regs rg1 : bit_machine.Regs} {rem : Std.U32} {P : Nat}
    (hsl : regs.stack_len.val = P + 1) (hPlt : P < cs.length) (hrem : 1 ≤ rem.val)
    (iP : Std.U32) (hiP : iP.val = P)

include hsl hrem hiP

theorem exec_into_loop_step {res : core.result.Result Unit bit_machine.ExecError}
    (hstep : bit_machine.exec_step profile tys tl nodes roots nl wb wdb
        cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hPlt) =
      ok (res, c1, rf1, wf1, cs1, rg1)) :
    match res with
    | .Ok _ =>
        ∃ rem1, rem1.val = rem.val - 1 ∧
          bit_machine.run_loop profile tys tl nodes roots nl wb wdb cells rf wf cs regs rem =
            bit_machine.run_loop profile tys tl nodes roots nl wb wdb c1 rf1 wf1 cs1 rg1 rem1
    | .Err e =>
        bit_machine.run_loop profile tys tl nodes roots nl wb wdb cells rf wf cs regs rem =
          ok (c1, rf1, wf1, cs1, rg1, core.result.Result.Err e) := by
  obtain ⟨rem1, hrem1, hrem1v⟩ := u32_sub_ok (x := rem) (y := 1#u32) hrem
  have hgt : regs.stack_len > 0#u32 := (Nat.zero_lt_succ P).trans_eq hsl.symm
  have hne : rem ≠ 0#u32 := u32_ne_of_val_ne (Nat.ne_of_gt hrem)
  obtain ⟨i, hi, hiv⟩ := u32_sub_ok (x := regs.stack_len) (y := 1#u32) hgt
  have hieq : i = iP := (u32_eq_iff _ _).mpr (by
    change i.val = regs.stack_len.val - 1 at hiv
    omega)
  subst hieq
  have hc : (UScalar.cast .Usize i).val = P := by simpa only [U32.cast_Usize_val_eq] using hiP
  have hng : ¬ (UScalar.cast .Usize i ≥ Slice.len cs) := slice_in_bounds.mpr (hc ▸ hPlt)

  cases res
  case' Ok u =>
    cases u
    refine ⟨rem1, hrem1v, ?_⟩
    unfold bit_machine.run_loop
    apply loop_cont
  case' Err =>
    unfold bit_machine.run_loop
    apply loop_done
  all_goals simp only [bit_machine.run_loop.body, hgt, hne, ↓reduceIte, hrem1, hi, lift, slice_len_ok, hng,
    slice_index_eq cs hc hPlt, hstep, bind_tc_ok, uncurry]

theorem exec_into_loop_step_err {e : bit_machine.ExecError}
    (hstep : bit_machine.exec_step profile tys tl nodes roots nl wb wdb
        cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hPlt) =
      ok (core.result.Result.Err e, c1, rf1, wf1, cs1, rg1)) :
    bit_machine.run_loop profile tys tl nodes roots nl wb wdb cells rf wf cs regs rem =
      ok (c1, rf1, wf1, cs1, rg1, core.result.Result.Err e) :=
  exec_into_loop_step hsl hPlt hrem iP hiP hstep

end LoopStep

theorem slice_val_length {α : Type} (s : Slice α) : s.val.length = s.length := rfl

scoped macro "somega" : tactic =>
  `(tactic| (
    try simp only [slice_val_length, Slice.set_length]
    omega))

/-- The active frames are the last entries of two nonempty prefixes. -/
theorem read_top_lt {cells rf wf regs s} (h : RefinesState cells rf wf regs s) :
    regs.read_len.val - 1 < rf.val.length :=
  (Nat.sub_lt h.read_pos Nat.one_pos).trans_le h.read_len_le

theorem write_top_lt {cells rf wf regs s} (h : RefinesState cells rf wf regs s) :
    regs.write_len.val - 1 < wf.val.length :=
  (Nat.sub_lt h.write_pos Nat.one_pos).trans_le h.write_len_le

private theorem read_idx_lt {cells rf wf regs s} (h : RefinesState cells rf wf regs s)
    {rf' : Slice bit_machine.Frame} (hl : rf'.length = rf.length) {k : Nat}
    (hk : k < regs.read_len.val) : k < rf'.val.length :=
  (hk.trans_le h.read_len_le).trans_eq hl.symm

private theorem write_idx_lt {cells rf wf regs s} (h : RefinesState cells rf wf regs s)
    {wf' : Slice bit_machine.Frame} (hl : wf'.length = wf.length) {k : Nat}
    (hk : k < regs.write_len.val) : k < wf'.val.length :=
  (hk.trans_le h.write_len_le).trans_eq hl.symm

-- Later steps need only the length, the new top and the unchanged prefix of an updated slice.
theorem slice_set_exists {α : Type} (s : Slice α) (idx : Std.Usize) (x : α)
    (k : Nat) (hi : idx.val = k) (hk : k < s.length) :
    ∃ s' : Slice α, s.set idx x = s' ∧ ∃ hl : s'.length = s.length,
      s'.val[k]'(hk.trans_eq hl.symm) = x ∧
      ∀ j (hj : j < k), s'.val[j]'((hj.trans hk).trans_eq hl.symm) = s.val[j]'(hj.trans hk) :=
  ⟨_, rfl, Slice.set_length _ _ _, by rw [slice_set_get, if_pos hi],
    fun j hj => by rw [slice_set_get, if_neg (by omega)]⟩

theorem push_step {cs : Slice bit_machine.CallStep} {regs : bit_machine.Regs}
    (tag arg : Std.U32) (h1 : regs.stack_len.val < cs.length) (h2 : regs.stack_len.val < U32.max) :
    ∃ (l : Std.U32) (cs' : Slice bit_machine.CallStep) (hl : cs'.length = cs.length),
      l.val = regs.stack_len.val + 1 ∧
      bit_machine.push cs regs tag arg = ok (core.result.Result.Ok (), cs', { regs with stack_len := l }) ∧
      (∀ k (hk : k < cs.length), k ≠ regs.stack_len.val → cs'.val[k]'(hk.trans_eq hl.symm) = cs.val[k]'hk) ∧
      cs'.val[regs.stack_len.val]'(h1.trans_eq hl.symm) = { tag, arg } := by
  obtain ⟨l, idx, hl, hi, hp⟩ := push_ok (cs := cs) (regs := regs) tag arg h1 h2
  exact ⟨l, cs.set idx { tag, arg }, Slice.set_length _ _ _, hl, hp,
    fun k hk hne => by rw [slice_set_get, if_neg (by omega)],
    by rw [slice_set_get, if_pos (by omega)]⟩

/-- Schedule a call while preserving the entire stack below its depth. -/
theorem push_at (cs : Slice bit_machine.CallStep) (regs : bit_machine.Regs)
    (tag arg : Std.U32) {p : Nat} (depth : regs.stack_len.val = p)
    (room : p < min cs.length U32.max) :
    ∃ (height : Std.U32) (next : Slice bit_machine.CallStep) (len : next.length = cs.length),
      height.val = p + 1 ∧
      bit_machine.push cs regs tag arg = ok (.Ok (), next, { regs with stack_len := height }) ∧
      (∀ k (hk : k < p), next.val[k]'(by somega) = cs.val[k]'(by somega)) ∧
      next.val[p]'(by somega) = { tag, arg } := by
  subst p
  obtain ⟨height, next, len, step, pushed, keep, top⟩ := push_step (cs := cs) (regs := regs) tag arg
    (by omega) (by omega)
  exact ⟨height, next, len, step, pushed, fun k hk => keep k (by omega) hk.ne, top⟩

/-- Schedule two consecutive calls at a known depth, preserving everything below it. -/
theorem push_pair (cs : Slice bit_machine.CallStep) (regs : bit_machine.Regs)
    (t1 a1 t2 a2 : Std.U32) {p : Nat} (depth : regs.stack_len.val = p)
    (room : p + 2 ≤ min cs.length U32.max) :
    ∃ (l1 l2 : Std.U32) (cs1 cs2 : Slice bit_machine.CallStep) (len : cs2.length = cs.length),
      l2.val = p + 2 ∧
      bit_machine.push cs regs t1 a1 = ok (.Ok (), cs1, { regs with stack_len := l1 }) ∧
      bit_machine.push cs1 { regs with stack_len := l1 } t2 a2 =
        ok (.Ok (), cs2, { regs with stack_len := l2 }) ∧
      (∀ k (hk : k < p), cs2.val[k]'(by somega) = cs.val[k]'(by somega)) ∧
      cs2.val[p]'(by somega) = { tag := t1, arg := a1 } ∧
      cs2.val[p + 1]'(by somega) = { tag := t2, arg := a2 } := by
  obtain ⟨l1, cs1, len1, hl1, hp1, keep1, top1⟩ := push_at cs regs t1 a1 depth (by omega)
  obtain ⟨l2, cs2, len2, hl2, hp2, keep2, top2⟩ :=
    push_at cs1 { regs with stack_len := l1 } t2 a2 hl1 (by omega)
  exact ⟨l1, l2, cs1, cs2, len2.trans len1, hl2, hp1, hp2,
    fun k hk => (keep2 k (by omega)).trans (keep1 k hk),
    (keep2 p (by omega)).trans top1, top2⟩

/-- Allocate a write frame with an abstract updated frame slice. -/
theorem new_frame_at {cells rf wf regs s} (hst : RefinesState cells rf wf regs s) (w : Std.U32)
    (hcc : Simplicity.BitMachine.runStateCells s + w.val ≤ min (8 * cells.length) U32.max)
    (hcf : Simplicity.BitMachine.runStateFrames s + 1 ≤ min (min rf.length wf.length) U32.max) :
    ∃ (wf' : Slice bit_machine.Frame) (e lw : Std.U32) (hwfl : wf'.length = wf.length),
      e.val = regs.cell_top.val + w.val ∧ lw.val = regs.write_len.val + 1 ∧
      bit_machine.new_frame (Slice.len cells) (Slice.len rf) wf regs w =
        ok (core.result.Result.Ok (), wf', { regs with cell_top := e, write_len := lw }) ∧
      RefinesState cells rf wf' { regs with cell_top := e, write_len := lw }
        ⟨s.inactiveReadFrames, s.activeReadFrame, Simplicity.BitMachine.newWriteFrame w.val,
          s.activeWriteFrame :: s.inactiveWriteFrames⟩ ∧
      wf'.val[regs.write_len.val]'(by
        have := hst.frames_eq
        somega) =
        { start := regs.cell_top, cursor := regs.cell_top, «end» := e, _pad := 0#u32 } ∧
      ∀ k (hk : k < regs.write_len.val),
        wf'.val[k]'(write_idx_lt hst hwfl hk) = wf.val[k]'(hk.trans_le hst.write_len_le) := by
  obtain ⟨idxW, e, lw, hidxW, hev, hlw, hnf, hst1⟩ := new_frame_refines_exec hst w hcc hcf
  have hlw_le : lw.val ≤ wf.length := by
    have := hst1.write_len_le
    dsimp only at this
    rw [Slice.set_length] at this
    exact this
  obtain ⟨wf', hwf', hwfl, htop, hold⟩ :=
    slice_set_exists wf idxW ⟨regs.cell_top, regs.cell_top, e, 0#u32⟩ regs.write_len.val hidxW (by omega)
  rw [hwf'] at hnf hst1
  exact ⟨wf', e, lw, hwfl, hev, hlw, hnf, hst1, htop, hold⟩

/-- A successful loop segment returns to depth `P` and preserves the stack below it. -/
structure RunPost
    (profile : bit_machine.Environment)
    (tys : Slice types.TyEntry) (tl : Std.Usize) (nodes : Slice node.Node)
    (roots : Slice node.NodeRoots) (nl : Std.Usize) (wb wdb : Slice Std.U8)
    (cells : Slice Std.U8) (rf wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep)
    (regs : bit_machine.Regs) (rem : Std.U32)
    (s : Simplicity.BitMachine.RunState) (hst : RefinesState cells rf wf regs s)
    (P steps : Nat) (hPle : P ≤ cs.length) (s' : Simplicity.BitMachine.RunState)
    (c' : Slice Std.U8) (rf' wf' : Slice bit_machine.Frame) (cs' : Slice bit_machine.CallStep)
    (rg' : bit_machine.Regs) (rem' cw' : Std.U32) : Prop where
  loop_eq : bit_machine.run_loop profile tys tl nodes roots nl wb wdb cells rf wf cs regs rem =
    bit_machine.run_loop profile tys tl nodes roots nl wb wdb c' rf' wf' cs' rg' rem'
  refines : RefinesState c' rf' wf' rg' s'
  clen : c'.length = cells.length
  rflen : rf'.length = rf.length
  wflen : wf'.length = wf.length
  cslen : cs'.length = cs.length
  ct : rg'.cell_top = regs.cell_top
  rl : rg'.read_len = regs.read_len
  wl : rg'.write_len = regs.write_len
  sl : rg'.stack_len.val = P
  rem_ge : rem.val - steps ≤ rem'.val
  rem_le : rem'.val ≤ rem.val
  rf_eq : ∀ k (hk : k < regs.read_len.val),
    rf'.val[k]'((hk.trans_le hst.read_len_le).trans_eq rflen.symm) =
      rf.val[k]'(hk.trans_le hst.read_len_le)
  wf_old : ∀ k (hk : k < regs.write_len.val - 1),
    wf'.val[k]'(((hk.trans_le (Nat.sub_le _ 1)).trans_le hst.write_len_le).trans_eq wflen.symm) =
      wf.val[k]'((hk.trans_le (Nat.sub_le _ 1)).trans_le hst.write_len_le)
  wf_top :
    wf'.val[regs.write_len.val - 1]'((write_top_lt hst).trans_eq wflen.symm) =
      { wf.val[regs.write_len.val - 1]'(write_top_lt hst) with cursor := cw', _pad := 0#u32 }
  cw_ge : (wf.val[regs.write_len.val - 1]'(write_top_lt hst)).cursor.val ≤ cw'.val
  cs_eq : ∀ k (hk : k < P), cs'.val[k]'(by somega) = cs.val[k]'(by somega)
  pres : ∀ q, q < regs.cell_top.val →
    ¬ ((wf.val[regs.write_len.val - 1]'(write_top_lt hst)).cursor.val ≤ q ∧ q < cw'.val) →
    bitAt c' q = bitAt cells q

def LoopRefinesOutcome (profile : bit_machine.Environment)
    (tys : Slice types.TyEntry) (tl : Std.Usize) (nodes : Slice node.Node)
    (roots : Slice node.NodeRoots) (nl : Std.Usize) (wb wdb : Slice Std.U8)
    (cells : Slice Std.U8) (rf wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep)
    (regs : bit_machine.Regs) (rem : Std.U32)
    (s : Simplicity.BitMachine.RunState) (hst : RefinesState cells rf wf regs s)
    (P steps : Nat) (hPle : P ≤ cs.length) : Simplicity.BitMachine.Outcome → Prop
  | .crashed => False
  | .aborted =>
      ∃ c' rf' wf' cs' rg' e,
        bit_machine.run_loop profile tys tl nodes roots nl wb wdb cells rf wf cs regs rem =
          ok (c', rf', wf', cs', rg', core.result.Result.Err e) ∧
        (e = bit_machine.ExecError.AssertFailed ∨ e = bit_machine.ExecError.FailNode ∨
          e = bit_machine.ExecError.JetFailed)
  | .running s' =>
      ∃ c' rf' wf' cs' rg' rem' cw',
        RunPost profile tys tl nodes roots nl wb wdb cells rf wf cs regs rem s hst P steps hPle s'
          c' rf' wf' cs' rg' rem' cw'

/-- Reduce instruction dispatch at a known opcode or step tag. -/
scoped macro "bm_dispatch" : tactic =>
  `(tactic| simp only [u32_eq_iff,
    step_goto_val, step_move_frame_val, step_drop_frame_val, step_copy_fwd_val, step_back_val,
    op_unit_val, op_iden_val, op_injl_val, op_injr_val, op_take_val, op_drop_val,
    op_comp_val, op_case_val, op_assertl_val, op_assertr_val, op_pair_val,
    op_disconnect_val, op_witness_val, op_word_val, op_fail_val, op_jet_val,
    Nat.reduceEqDiff, Bool.false_eq_true, ↓reduceIte, slice_len_ok, bind_tc_ok, uncurry])

/-! ### Single-step dispatch by tag -/

private theorem exec_step_tag_back {tys tl nodes roots nl wb wdb cells rf rf1 wf cs regs n}
    (h : bit_machine.back rf regs n = ok (core.result.Result.Ok (), rf1)) :
    bit_machine.exec_step profile tys tl nodes roots nl wb wdb cells rf wf cs regs
      { tag := bit_machine.STEP_BACK, arg := n } =
    ok (core.result.Result.Ok (), cells, rf1, wf, cs, regs) := by
  unfold bit_machine.exec_step
  bm_dispatch
  rw [h]
  rfl

theorem exec_step_tag_move {tys tl nodes roots nl wb wdb cells rf rf1 wf cs regs rg1 arg}
    (h : bit_machine.move_frame rf wf regs = ok (core.result.Result.Ok (), rf1, rg1)) :
    bit_machine.exec_step profile tys tl nodes roots nl wb wdb cells rf wf cs regs
      { tag := bit_machine.STEP_MOVE_FRAME, arg := arg } =
    ok (core.result.Result.Ok (), cells, rf1, wf, cs, rg1) := by
  unfold bit_machine.exec_step
  bm_dispatch
  rw [h]
  rfl

theorem exec_step_tag_drop {tys tl nodes roots nl wb wdb cells rf wf cs regs rg1 arg}
    (h : bit_machine.drop_frame rf regs = ok (core.result.Result.Ok (), rg1)) :
    bit_machine.exec_step profile tys tl nodes roots nl wb wdb cells rf wf cs regs
      { tag := bit_machine.STEP_DROP_FRAME, arg := arg } =
    ok (core.result.Result.Ok (), cells, rf, wf, cs, rg1) := by
  unfold bit_machine.exec_step
  bm_dispatch
  rw [h]
  rfl

private theorem exec_step_tag_copy_fwd {tys tl nodes roots nl wb wdb cells c1 rf rf1 wf wf1 cs regs n}
    (hcp : bit_machine.copy cells rf wf regs n = ok (core.result.Result.Ok (), c1, wf1))
    (hfwd : bit_machine.fwd rf regs n = ok (core.result.Result.Ok (), rf1)) :
    bit_machine.exec_step profile tys tl nodes roots nl wb wdb cells rf wf cs regs
      { tag := bit_machine.STEP_COPY_FWD, arg := n } =
    ok (core.result.Result.Ok (), c1, rf1, wf1, cs, regs) := by
  unfold bit_machine.exec_step
  bm_dispatch
  simp [hcp, hfwd]

/-- Compose a prefix of `run_loop` transitions with a sequenced abstract program `.seq p q`. -/
theorem loop_seq_refines
    {tys : Slice types.TyEntry} {tl : Std.Usize} {nodes : Slice node.Node}
    {roots : Slice node.NodeRoots} {nl : Std.Usize} {wb wdb cells c₁ : Slice Std.U8}
    {rf rf₁ wf wf₁ : Slice bit_machine.Frame} {cs cs₁ : Slice bit_machine.CallStep}
    {regs rg₁ : bit_machine.Regs} {rem rem₁ : Std.U32}
    {s s₁ : Simplicity.BitMachine.RunState}
    {hst : RefinesState cells rf wf regs s} {hst₁ : RefinesState c₁ rf₁ wf₁ rg₁ s₁}
    {P steps P₁ steps₁ : Nat} {hPle : P ≤ cs.length} {hP₁ : P₁ ≤ cs₁.length}
    {p q : Simplicity.BitMachine.Program}
    (hloop : bit_machine.run_loop profile tys tl nodes roots nl wb wdb cells rf wf cs regs rem =
      bit_machine.run_loop profile tys tl nodes roots nl wb wdb c₁ rf₁ wf₁ cs₁ rg₁ rem₁)
    (hnc : Simplicity.BitMachine.exec (.seq p q) s₁ ≠ .crashed)
    (hp : Simplicity.BitMachine.exec p s₁ ≠ .crashed →
      LoopRefinesOutcome profile tys tl nodes roots nl wb wdb c₁ rf₁ wf₁ cs₁ rg₁ rem₁ s₁ hst₁ P₁ steps₁ hP₁
        (Simplicity.BitMachine.exec p s₁))
    (hq : ∀ s₂ c' rf' wf' cs' rg' rem' cw',
      RunPost profile tys tl nodes roots nl wb wdb c₁ rf₁ wf₁ cs₁ rg₁ rem₁ s₁ hst₁ P₁ steps₁ hP₁ s₂
        c' rf' wf' cs' rg' rem' cw' →
      Simplicity.BitMachine.exec q s₂ ≠ .crashed →
      LoopRefinesOutcome profile tys tl nodes roots nl wb wdb cells rf wf cs regs rem s hst P steps hPle
        (Simplicity.BitMachine.exec q s₂)) :
    LoopRefinesOutcome profile tys tl nodes roots nl wb wdb cells rf wf cs regs rem s hst P steps hPle
      (Simplicity.BitMachine.exec (.seq p q) s₁) := by
  cases hpe : Simplicity.BitMachine.exec p s₁ with
  | crashed => exact False.elim (hnc (by simp [Simplicity.BitMachine.exec, hpe]))
  | aborted =>
    have hr := hp (by simp [hpe])
    rw [hpe] at hr
    rw [show Simplicity.BitMachine.exec (.seq p q) s₁ = .aborted by simp [Simplicity.BitMachine.exec, hpe]]
    obtain ⟨c', rf', wf', cs', rg', e, hl, he⟩ := hr
    exact ⟨c', rf', wf', cs', rg', e, hloop.trans hl, he⟩
  | running s₂ =>
    have hr := hp (by simp [hpe])
    rw [hpe] at hr
    rw [exec_seq_running hpe] at hnc ⊢
    obtain ⟨c', rf', wf', cs', rg', rem', cw', hpost⟩ := hr
    exact hq s₂ c' rf' wf' cs' rg' rem' cw' hpost hnc

/-- Execute a scheduled `STEP_MOVE_FRAME` step in `run_loop` with an abstract read-frame slice. -/
theorem loop_step_move
    {tys tl nodes roots nl wb wdb cells rf wf cs regs s s' Q arg} (rem : Std.U32)
    (hst : RefinesState cells rf wf regs s)
    (hsl : regs.stack_len.val = Q + 1) (hQ : Q < cs.length) (hrem : 1 ≤ rem.val)
    (htop : cs.val[Q]'hQ = { tag := bit_machine.STEP_MOVE_FRAME, arg := arg })
    (hrf_cap : regs.read_len.val < rf.length) (hr_u32 : regs.read_len.val + 1 ≤ U32.max)
    (hmv : Simplicity.BitMachine.exec .moveFrame s = .running s') :
    ∃ (rf' : Slice bit_machine.Frame) (lr iw iQ rem' : Std.U32) (hrfl : rf'.length = rf.length),
      lr.val = regs.read_len.val + 1 ∧ iw.val = regs.write_len.val - 1 ∧
      iQ.val = Q ∧ rem'.val = rem.val - 1 ∧
      bit_machine.run_loop profile tys tl nodes roots nl wb wdb cells rf wf cs regs rem =
        bit_machine.run_loop profile tys tl nodes roots nl wb wdb cells rf' wf cs
          { regs with read_len := lr, write_len := iw, stack_len := iQ } rem' ∧
      RefinesState cells rf' wf { regs with read_len := lr, write_len := iw, stack_len := iQ } s' ∧
      rf'.val[regs.read_len.val]'(hrf_cap.trans_eq hrfl.symm) =
        { wf.val[regs.write_len.val - 1]'(write_top_lt hst) with
          cursor := (wf.val[regs.write_len.val - 1]'(write_top_lt hst)).start, _pad := 0#u32 } ∧
      ∀ k (hk : k < regs.read_len.val),
        rf'.val[k]'(read_idx_lt hst hrfl hk) = rf.val[k]'(hk.trans_le hst.read_len_le) := by
  obtain ⟨iQ, hiQ⟩ := stack_index regs.stack_len Q hsl
  obtain ⟨idxR, lr, iw, hidxR, hlr, hiw, hmv_ok, hst'⟩ :=
    move_frame_refines_exec (hst.with_stack_len iQ) hrf_cap hr_u32 hmv
  dsimp only at hidxR hlr hiw hmv_ok hst'
  let top := wf.val[regs.write_len.val - 1]'(write_top_lt hst)
  obtain ⟨rf', hrf', hrfl, hnew, hold⟩ :=
    slice_set_exists rf idxR { top with cursor := top.start, _pad := 0#u32 } regs.read_len.val hidxR hrf_cap
  rw [hrf'] at hmv_ok hst'

  have hstep : bit_machine.exec_step profile tys tl nodes roots nl wb wdb
      cells rf wf cs { regs with stack_len := iQ } (cs.val[Q]'hQ) =
      ok (core.result.Result.Ok (), cells, rf', wf, cs,
        { regs with read_len := lr, write_len := iw, stack_len := iQ }) := by
    rw [htop]
    exact exec_step_tag_move hmv_ok
  obtain ⟨rem', hrem', hloop⟩ := exec_into_loop_step (res := .Ok ()) hsl hQ hrem iQ hiQ hstep
  exact ⟨rf', lr, iw, iQ, rem', hrfl, hlr, hiw, hiQ, hrem', hloop, hst', hnew, hold⟩

/-- Execute a scheduled `STEP_DROP_FRAME` step in `run_loop`, popping the top read frame `rTop`. -/
theorem loop_step_drop
    {tys tl nodes roots nl wb wdb cells rf wf cs regs s s' Q arg} {rTop : bit_machine.Frame} (rem : Std.U32)
    (hst : RefinesState cells rf wf regs s)
    (hsl : regs.stack_len.val = Q + 1) (hQ : Q < cs.length) (hrem : 1 ≤ rem.val)
    (htop : cs.val[Q]'hQ = { tag := bit_machine.STEP_DROP_FRAME, arg := arg })
    (hdrop : Simplicity.BitMachine.exec .dropFrame s = .running s')
    (hr_top : rf.val[regs.read_len.val - 1]'(read_top_lt hst) = rTop)
    (hr_end : rTop.«end» = regs.cell_top)
    (hrem_r : ∀ j (hj : j < regs.read_len.val - 1),
      (rf.val[j]'((hj.trans_le (Nat.sub_le _ 1)).trans_le hst.read_len_le)).«end».val ≤ rTop.start.val)
    (hrem_w : ∀ j (hj : j < regs.write_len.val),
      (wf.val[j]'(hj.trans_le hst.write_len_le)).«end».val ≤ rTop.start.val) :
    ∃ (ir iQ rem' : Std.U32),
      ir.val = regs.read_len.val - 1 ∧ iQ.val = Q ∧ rem'.val = rem.val - 1 ∧
      bit_machine.run_loop profile tys tl nodes roots nl wb wdb cells rf wf cs regs rem =
        bit_machine.run_loop profile tys tl nodes roots nl wb wdb cells rf wf cs
          { regs with cell_top := rTop.start, read_len := ir, stack_len := iQ } rem' ∧
      RefinesState cells rf wf { regs with cell_top := rTop.start, read_len := ir, stack_len := iQ } s' := by
  obtain ⟨iQ, hiQ⟩ := stack_index regs.stack_len Q hsl
  obtain ⟨ir, hir, hdrop_ok, hst'⟩ := drop_frame_refines_exec (hst.with_stack_len iQ) hdrop
    (by
      dsimp only
      rw [hr_top]
      exact hr_end)
    (fun j hj => by
      dsimp only at hj ⊢
      rw [hr_top]
      exact hrem_r j hj)
    (fun j hj => by
      dsimp only at hj ⊢
      rw [hr_top]
      exact hrem_w j hj)

  have hstep : bit_machine.exec_step profile tys tl nodes roots nl wb wdb
      cells rf wf cs { regs with stack_len := iQ } (cs.val[Q]'hQ) =
      ok (core.result.Result.Ok (), cells, rf, wf, cs,
        { regs with cell_top := rTop.start, read_len := ir, stack_len := iQ }) := by
    rw [htop]
    simpa only [hr_top] using exec_step_tag_drop hdrop_ok
  obtain ⟨rem', hrem', hloop⟩ := exec_into_loop_step (res := .Ok ()) hsl hQ hrem iQ hiQ hstep
  exact ⟨ir, iQ, rem', hir, hiQ, hrem', hloop, by simpa only [hr_top] using hst'⟩

/-- A successful `iden`, `witness`, `word` or `jet` write establishes `RunPost`. -/
theorem runPost_of_write_step
    {tys tl nodes roots nl wb wdb cells c1 rf wf cs regs rem s s' idx cw1 iP P n}
    (hst : RefinesState cells rf wf regs s)
    (hst1 : RefinesState c1 rf
      (wf.set idx { wf.val[regs.write_len.val - 1]'(write_top_lt hst) with cursor := cw1, _pad := 0#u32 })
      { regs with stack_len := iP } s')
    (hidx : idx.val = regs.write_len.val - 1)
    (hcw1 : cw1.val = (wf.val[regs.write_len.val - 1]'(write_top_lt hst)).cursor.val + n)
    (hclen : c1.length = cells.length)
    (hpres : ∀ q,
      ¬ ((wf.val[regs.write_len.val - 1]'(write_top_lt hst)).cursor.val ≤ q ∧
         q < (wf.val[regs.write_len.val - 1]'(write_top_lt hst)).cursor.val + n) →
      bitAt c1 q = bitAt cells q)
    (hsl : regs.stack_len.val = P + 1) (hPlt : P < cs.length) (hfuel : 1 ≤ rem.val)
    (hiP : iP.val = P)
    (hstep : bit_machine.exec_step profile tys tl nodes roots nl wb wdb
        cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hPlt) =
      ok (core.result.Result.Ok (), c1, rf,
        wf.set idx { wf.val[regs.write_len.val - 1]'(write_top_lt hst) with cursor := cw1, _pad := 0#u32 },
        cs, { regs with stack_len := iP })) :
    LoopRefinesOutcome profile tys tl nodes roots nl wb wdb cells rf wf cs regs rem s hst P 1 (by omega) (.running s') := by
  obtain ⟨rem1, hrem1v, hloop⟩ := exec_into_loop_step (res := .Ok ()) hsl hPlt hfuel iP hiP hstep
  exact ⟨c1, rf, _, cs, _, rem1, cw1,
    { loop_eq := hloop, refines := hst1, clen := hclen, rflen := rfl, wflen := Slice.set_length _ _ _,
      cslen := rfl, ct := rfl, rl := rfl, wl := rfl, sl := hiP, rem_ge := by omega, rem_le := by omega,
      rf_eq := fun _ _ => rfl,
      wf_old := fun k hk => by rw [slice_set_get, if_neg (by omega)],
      wf_top := by rw [slice_set_get, if_pos hidx],
      cw_ge := by omega, cs_eq := fun _ _ => rfl, pres := fun q _ hq => hpres q (by omega) }⟩

/-- Run a child between matching forward and backward cursor moves. -/
theorem exec_bump_tail
    {tys tl nodes roots nl wb wdb cells rf wf cs cs1 regs rem rem1 n s s₁ p idxR cr1 P steps childSteps}
    (hst : RefinesState cells rf wf regs s)
    (hst1 : RefinesState cells
      (rf.set idxR { rf.val[regs.read_len.val - 1]'(read_top_lt hst) with cursor := cr1, _pad := 0#u32 })
      wf { regs with stack_len := l2 } s₁)
    (hidxR : idxR.val = regs.read_len.val - 1)
    (hcr1 : cr1.val = (rf.val[regs.read_len.val - 1]'(read_top_lt hst)).cursor.val + n.val)
    (hPle : P ≤ cs.length) (hcs1l : cs1.length = cs.length) (hP1 : P < cs1.length)
    (hpref : ∀ k (hk : k < P), cs1.val[k]'(by somega) = cs.val[k]'(by somega))
    (hback : cs1.val[P]'hP1 = { tag := bit_machine.STEP_BACK, arg := n })
    (hrem1v : rem1.val = rem.val - 1) (hsteps : 2 + childSteps ≤ steps) (hfuel : 2 + childSteps ≤ rem.val)
    (hloop1 : bit_machine.run_loop profile tys tl nodes roots nl wb wdb cells rf wf cs regs rem =
      bit_machine.run_loop profile tys tl nodes roots nl wb wdb cells
        (rf.set idxR { rf.val[regs.read_len.val - 1]'(read_top_lt hst) with cursor := cr1, _pad := 0#u32 })
        wf cs1 { regs with stack_len := l2 } rem1)
    (hfwd : Simplicity.BitMachine.exec (.fwd n.val) s = .running s₁)
    (hnc : Simplicity.BitMachine.exec (Simplicity.BitMachine.bump n.val p) s ≠ .crashed)
    (hchild : Simplicity.BitMachine.exec p s₁ ≠ .crashed →
      LoopRefinesOutcome profile tys tl nodes roots nl wb wdb cells
        (rf.set idxR { rf.val[regs.read_len.val - 1]'(read_top_lt hst) with cursor := cr1, _pad := 0#u32 })
        wf cs1 { regs with stack_len := l2 } rem1 s₁ hst1 (P + 1) childSteps (by omega)
        (Simplicity.BitMachine.exec p s₁)) :
    LoopRefinesOutcome profile tys tl nodes roots nl wb wdb cells rf wf cs regs rem s hst P steps hPle
      (Simplicity.BitMachine.exec (Simplicity.BitMachine.bump n.val p) s) := by
  have hr_pos : 1 ≤ regs.read_len.val := hst.read_pos
  have hbeq : Simplicity.BitMachine.exec (Simplicity.BitMachine.bump n.val p) s =
      Simplicity.BitMachine.exec (.seq p (.bwd n.val)) s₁ := by
    rw [Simplicity.BitMachine.bump, exec_seq_assoc, exec_seq_running hfwd]
  rw [hbeq] at hnc ⊢

  refine loop_seq_refines hloop1 hnc hchild fun s₂ c₂ rf₂ wf₂ cs₂ rg₂ rem₂ cw₂ h2 hnc => ?_
  obtain ⟨s₃, hbwd⟩ := exec_prim_end (prim_ne_aborted_bwd n.val s₂) hnc
  rw [hbwd]
  have hP2 : P < cs₂.length := by
    have := h2.cslen
    omega
  obtain ⟨iP, hiP⟩ := stack_index rg₂.stack_len P h2.sl
  obtain ⟨idxB, cr3, hidxB, hcr3, hbk, hst3⟩ := back_refines_exec (h2.refines.with_stack_len iP) n hbwd

  have hstep : bit_machine.exec_step profile tys tl nodes roots nl wb wdb
      c₂ rf₂ wf₂ cs₂ { rg₂ with stack_len := iP } (cs₂.val[P]'hP2) =
      ok (core.result.Result.Ok (), c₂,
        rf₂.set idxB { rf₂.val[rg₂.read_len.val - 1]'(read_top_lt h2.refines) with cursor := cr3, _pad := 0#u32 },
        wf₂, cs₂, { rg₂ with stack_len := iP }) := by
    rw [h2.cs_eq P (by omega), hback]
    exact exec_step_tag_back hbk
  obtain ⟨rem₃, hrem3v, hloop3⟩ :=
    exec_into_loop_step (res := .Ok ()) (rem := rem₂) h2.sl hP2 (by
      have := h2.rem_ge
      omega) iP hiP hstep

  have hr2_top : rf₂.val[rg₂.read_len.val - 1]'(read_top_lt h2.refines) =
      { rf.val[regs.read_len.val - 1]'(read_top_lt hst) with cursor := cr1, _pad := 0#u32 } := by
    have h := h2.rf_eq (regs.read_len.val - 1) (Nat.sub_lt hst.read_pos Nat.one_pos)
    rw [slice_set_get, if_pos hidxR] at h
    simpa only [h2.rl] using h
  have hcr3_eq : cr3 = (rf.val[regs.read_len.val - 1]'(read_top_lt hst)).cursor := by
    rw [u32_eq_iff]
    have h := hcr3
    rw [hr2_top] at h
    dsimp only at h
    omega

  refine ⟨c₂, _, wf₂, cs₂, { rg₂ with stack_len := iP }, rem₃, cw₂,
    { loop_eq := hloop1.trans (h2.loop_eq.trans hloop3), refines := hst3, clen := h2.clen,
      rflen := by rw [Slice.set_length, h2.rflen, Slice.set_length], wflen := h2.wflen, cslen := by rw [h2.cslen, hcs1l],
      ct := h2.ct
      rl := h2.rl
      wl := h2.wl
      sl := hiP
      rem_ge := by
        have := h2.rem_ge
        omega
      rem_le := by
        have := h2.rem_le
        omega
      rf_eq := fun k hk => by
        have hidxB' : idxB.val = regs.read_len.val - 1 := by
          dsimp only at hidxB
          rw [h2.rl] at hidxB
          exact hidxB
        rw [slice_set_get]
        split
        · rw [hr2_top, hcr3_eq, frame_with_cursor_comp, frame_with_cursor_self _ hst.active_read.pad_zero]
          have : k = regs.read_len.val - 1 := by omega
          subst this
          rfl
        · have h := h2.rf_eq k hk
          rw [slice_set_get, if_neg (by omega)] at h
          exact h
      wf_old := h2.wf_old, wf_top := h2.wf_top, cw_ge := h2.cw_ge,
      cs_eq := fun k hk => by rw [h2.cs_eq k (by omega), hpref k hk], pres := h2.pres }⟩

-- The continuation runs after the tag and padding have been consumed.
abbrev CaseBranchOk (profile : bit_machine.Environment)
    (tys : Slice types.TyEntry) (tl : Std.Usize) (nodes : Slice node.Node)
    (roots : Slice node.NodeRoots) (nl : Std.Usize) (wb wdb cells : Slice Std.U8)
    (rf wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep)
    (regs : bit_machine.Regs) (s : Simplicity.BitMachine.RunState) {P : Nat}
    (hP2 : P + 2 ≤ min cs.length U32.max) (childIdx : Std.U32)
    (prog : Simplicity.BitMachine.Program) (childSteps : Nat) : Prop :=
  ∀ (rf1 : Slice bit_machine.Frame) (cs2 : Slice bit_machine.CallStep)
    (l2 rem1 : Std.U32) (s₁ : Simplicity.BitMachine.RunState)
    (hst1 : RefinesState cells rf1 wf { regs with stack_len := l2 } s₁),
    rf1.length = rf.length → (hcs2l : cs2.length = cs.length) →
    Simplicity.BitMachine.runStateCells s₁ = Simplicity.BitMachine.runStateCells s →
    Simplicity.BitMachine.runStateFrames s₁ = Simplicity.BitMachine.runStateFrames s →
    l2.val = P + 2 → childSteps ≤ rem1.val →
    (∀ (hP1 : P + 1 < cs2.length), cs2.val[P + 1]'hP1 = { tag := bit_machine.STEP_GOTO, arg := childIdx }) →
    Simplicity.BitMachine.exec prog s₁ ≠ .crashed →
    LoopRefinesOutcome profile tys tl nodes roots nl wb wdb cells rf1 wf cs2 { regs with stack_len := l2 } rem1 s₁ hst1
      (P + 1) childSteps (by omega) (Simplicity.BitMachine.exec prog s₁)

/-- Both branches of `case`, `assertl` and `assertr` can finish normally or abort. -/
theorem exec_case_unified
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)} {tl : Std.Usize}
    {tyDenote : Fin tl.val → Simplicity.Ty} {nodes : Slice node.Node}
    {roots : Slice node.NodeRoots} {nl : Std.Usize} {wb wdb cells : Slice Std.U8}
    {rf wf : Slice bit_machine.Frame} {cs : Slice bit_machine.CallStep}
    {regs : bit_machine.Regs} {rem : Std.U32} {s : Simplicity.BitMachine.RunState}
    (hwfTy : WfTyArena tys tmrs tl.val tyDenote) (hst : RefinesState cells rf wf regs s)
    (nd : node.Node) {A B C : Simplicity.Ty} (hsrc_lt : nd.src_ty.val < tl.val)
    (hsrc_eq : tyDenote ⟨nd.src_ty.val, hsrc_lt⟩ = .prod (.sum A B) C)
    {P steps : Nat} (hsl : regs.stack_len.val = P + 1) (hPlt : P < cs.length)
    (hP2 : P + 2 ≤ min cs.length U32.max) (iP : Std.U32) (hiP : iP.val = P)
    (hstep_case : bit_machine.exec_step profile tys tl nodes roots nl wb wdb
        cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hPlt) =
      (do let (r1, rf1, cs1, rg1) ← bit_machine.exec_case tys tl nd cells rf cs { regs with stack_len := iP }
          ok (r1, cells, rf1, wf, cs1, rg1)))
    (pL pR : Simplicity.BitMachine.Program)
    (hnc : Simplicity.BitMachine.exec (.branch pL pR) s ≠ .crashed)
    (hL : ∀ {rest}, s.activeReadFrame.nextData = some false :: rest →
      (pL = .abort ∧ nd.op = node.OP_ASSERTR ∧ 1 ≤ rem.val) ∨
      ∃ prog childSteps, pL = Simplicity.BitMachine.bump (1 + Simplicity.Ty.padL A B) prog ∧
        nd.op ≠ node.OP_ASSERTR ∧ 2 + childSteps ≤ steps ∧ 2 + childSteps ≤ rem.val ∧
        CaseBranchOk profile tys tl nodes roots nl wb wdb cells rf wf cs regs s hP2 nd.left prog childSteps)
    (hR : ∀ {rest}, s.activeReadFrame.nextData = some true :: rest →
      (pR = .abort ∧ nd.op = node.OP_ASSERTL ∧ 1 ≤ rem.val) ∨
      ∃ prog childSteps, pR = Simplicity.BitMachine.bump (1 + Simplicity.Ty.padR A B) prog ∧
        nd.op ≠ node.OP_ASSERTL ∧ 2 + childSteps ≤ steps ∧ 2 + childSteps ≤ rem.val ∧
        CaseBranchOk profile tys tl nodes roots nl wb wdb cells rf wf cs regs s hP2 nd.right prog childSteps) :
    LoopRefinesOutcome profile tys tl nodes roots nl wb wdb cells rf wf cs regs rem s hst P steps (by omega)
      (Simplicity.BitMachine.exec (.branch pL pR) s) := by
  have hr_pos : 1 ≤ regs.read_len.val := hst.read_pos
  let r₀ := rf.val[regs.read_len.val - 1]'(read_top_lt hst)
  have hr_m : ReadFrameMatches cells r₀ s.activeReadFrame := hst.active_read
  have htop : bit_machine.top rf regs.read_len = ok (core.result.Result.Ok r₀) := top_ok hr_pos hst.read_len_le

  cases hnext : s.activeReadFrame.nextData with
  | nil => exact False.elim (hnc (by simp [Simplicity.BitMachine.exec, hnext]))
  | cons c0 rest =>
    cases c0 with
    | none => exact False.elim (hnc (by simp [Simplicity.BitMachine.exec, hnext]))
    | some bit =>
      have hbr : Simplicity.BitMachine.exec (.branch pL pR) s =
          Simplicity.BitMachine.exec (if bit then pR else pL) s := by
        cases bit <;> simp [Simplicity.BitMachine.exec, hnext]
      rw [hbr] at hnc ⊢

      obtain ⟨ab, _, hab_lt, _, hsp_prod, hab_eq, _⟩ := ty_split_prod_wf hwfTy hsrc_lt hsrc_eq
      obtain ⟨pad_l, pad_r, hsp_pads, hpl, hpr⟩ := sum_pads_wf hwfTy hab_lt hab_eq
      have hlt_end : r₀.cursor.val < r₀.«end».val := by
        have := hr_m.end_eq
        rw [hnext, List.length_cons] at this
        omega
      have hin_c : r₀.cursor.val < 8 * cells.length := by
        have hre : r₀.«end».val ≤ regs.cell_top.val := hst.read_end_le _ (by omega)
        have := hst.cell_top_le
        omega
      have hbit : bitAt cells r₀.cursor.val = bit := by
        simpa only [Nat.add_zero] using hr_m.cells_next 0 (by simp [hnext]) bit
          (by simp [hnext])
      have hget : bit_machine.get_bit cells r₀.cursor = ok (core.result.Result.Ok (if bit then 1#u8 else 0#u8)) := by
        rw [get_bit_refines, if_pos hin_c, hbit]
      have hnl : ¬ (r₀.«end».val ≤ r₀.cursor.val) := by omega
      have h10 : (1#u8 : Std.U8) ≠ 0#u8 := by decide

      have habort (hop : if bit then nd.op = node.OP_ASSERTL else nd.op = node.OP_ASSERTR) (hrem : 1 ≤ rem.val) :
          LoopRefinesOutcome profile tys tl nodes roots nl wb wdb cells rf wf cs regs rem s hst P steps (by omega)
            (Simplicity.BitMachine.exec .abort s) := by
        have herr : bit_machine.exec_case tys tl nd cells rf cs { regs with stack_len := iP } =
            ok (core.result.Result.Err bit_machine.ExecError.AssertFailed, rf, cs, { regs with stack_len := iP }) := by
          unfold bit_machine.exec_case
          cases bit
          · simp only [Bool.false_eq_true, ↓reduceIte] at hop
            simp [hsp_prod, hsp_pads, htop, hnl, hget, hop]
          · simp only [↓reduceIte] at hop
            simp [hsp_prod, hsp_pads, htop, hnl, hget, h10, hop]
        exact ⟨cells, rf, wf, cs, { regs with stack_len := iP }, bit_machine.ExecError.AssertFailed,
          exec_into_loop_step_err hsl hPlt hrem iP hiP (by
            rw [hstep_case, herr, bind_tc_ok]
            rfl), Or.inl rfl⟩

      have hbranch : ∀ (pad : Std.U32) (padN : Nat) (childIdx : Std.U32) (prog : Simplicity.BitMachine.Program)
          (childSteps : Nat),
          pad.val = padN → 2 + childSteps ≤ steps → 2 + childSteps ≤ rem.val →
          (if bit then nd.op ≠ node.OP_ASSERTL ∧ pad = pad_r ∧ childIdx = nd.right
           else nd.op ≠ node.OP_ASSERTR ∧ pad = pad_l ∧ childIdx = nd.left) →
          Simplicity.BitMachine.exec (Simplicity.BitMachine.bump (1 + padN) prog) s ≠ .crashed →
          (CaseBranchOk profile tys tl nodes roots nl wb wdb cells rf wf cs regs s hP2 childIdx prog childSteps) →
          LoopRefinesOutcome profile tys tl nodes roots nl wb wdb cells rf wf cs regs rem s hst P steps (by omega)
            (Simplicity.BitMachine.exec (Simplicity.BitMachine.bump (1 + padN) prog) s) := by
        intro pad padN childIdx prog childSteps hpad hst_le hfuel hcond hnc' hih
        obtain ⟨s₁, hfwd_abs, _, _⟩ := exec_prim_seq (prim_ne_aborted_fwd _ s)
          (by rwa [Simplicity.BitMachine.bump, exec_seq_assoc] at hnc')
        have hfl : 1 + padN ≤ s.activeReadFrame.nextData.length := by
          simp only [Simplicity.BitMachine.exec] at hfwd_abs
          split at hfwd_abs
          · assumption
          · cases hfwd_abs

        obtain ⟨o, ho, hos⟩ := u32_checked_add_spec pad 1#u32
        have fits : pad.val + (1#u32).val ≤ U32.max := by
          have := hr_m.end_eq
          have := u32_val_le_max r₀.«end»
          change pad.val + 1 ≤ U32.max
          omega
        rw [if_pos fits] at hos
        obtain ⟨n, rfl, hnv⟩ := hos
        have hneq : n.val = 1 + padN := by
          change n.val = pad.val + 1 at hnv
          omega

        obtain ⟨idxR, cr1, hidxR, hcr1, hfwd, hst1⟩ :=
          fwd_refines_exec (hst.with_stack_len iP) n (by simpa only [hneq] using hfwd_abs)
        obtain ⟨l1, l2, cs1, cs2, hcs2l, hl2, hp1, hp2, keep, backCall, goto⟩ :=
          push_pair cs { regs with stack_len := iP } bit_machine.STEP_BACK n bit_machine.STEP_GOTO childIdx hiP (by omega)
        have hcase_ok : bit_machine.exec_case tys tl nd cells rf cs { regs with stack_len := iP } =
            ok (core.result.Result.Ok (), rf.set idxR { r₀ with cursor := cr1, _pad := 0#u32 },
              cs2, { regs with stack_len := l2 }) := by
          unfold bit_machine.exec_case
          cases bit <;> (
            simp only [Bool.false_eq_true, ↓reduceIte] at hcond
            rcases hcond with ⟨hne, rfl, rfl⟩
            simp [hsp_prod, hsp_pads, htop, hnl, hget, h10, hne, ho, hfwd, hp1, hp2, r₀])
        obtain ⟨rem1, hrem1v, hloop1⟩ :=
          exec_into_loop_step (res := .Ok ()) (rem := rem) hsl hPlt (by omega) iP hiP
            (by
              rw [hstep_case, hcase_ok, bind_tc_ok]
              rfl)

        rw [← hneq] at hnc' ⊢
        refine exec_bump_tail (childSteps := childSteps) hst (hst1.with_stack_len l2) hidxR hcr1 (by omega)
          hcs2l (by omega) keep backCall
          hrem1v hst_le hfuel hloop1 (by simpa only [hneq] using hfwd_abs) hnc' fun hnc_c =>
          hih _ _ l2 rem1 s₁ (hst1.with_stack_len l2) (Slice.set_length _ _ _) hcs2l
            (by rw [← (hst1.with_stack_len l2).cell_top_eq, hst.cell_top_eq])
            (by rw [← (hst1.with_stack_len l2).frames_eq, hst.frames_eq])
            hl2 (by omega) (fun _ => goto) hnc_c

      cases bit
      · simp only [Bool.false_eq_true, ↓reduceIte] at hnc ⊢
        rcases hL hnext with ⟨rfl, hop, hrem⟩ | ⟨prog, cs_, rfl, hne, hst_le, hfuel, hih⟩
        · exact habort hop hrem
        · exact hbranch pad_l _ nd.left prog cs_ hpl hst_le hfuel ⟨hne, rfl, rfl⟩ hnc hih
      · simp only [↓reduceIte] at hnc ⊢
        rcases hR hnext with ⟨rfl, hop, hrem⟩ | ⟨prog, cs_, rfl, hne, hst_le, hfuel, hih⟩
        · exact habort hop hrem
        · exact hbranch pad_r _ nd.right prog cs_ hpr hst_le hfuel ⟨hne, rfl, rfl⟩ hnc hih

theorem exec_disconnect_setup
    {tys : Slice types.TyEntry} {ty_len : Std.Usize} {nodes : Slice node.Node}
    {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {witness_bits word_bits cells : Slice Std.U8}
    {rf wf : Slice bit_machine.Frame} {cs : Slice bit_machine.CallStep}
    {regs : bit_machine.Regs} {rem : Std.U32}
    {s s₁ s₂ s₃ s₄ s₅ : Simplicity.BitMachine.RunState} {P : Nat}
    (hst : RefinesState cells rf wf regs s)
    (hsl : regs.stack_len.val = P + 1) (hPlt : P < cs.length)
    (iP : Std.U32) (hiP : iP.val = P)
    (nd ns : node.Node) (bIdx cIdx w_in w1 w2 w3 : Std.U32) (A_bs B_bs C_bs : Nat)
    (cmrCells : List Simplicity.BitMachine.Cell)
    (ht_lt_nl : nd.right.val < node_len.val) (ht_rlt : nd.right.val < roots.length)
    (hna_s : bit_machine.node_at nodes node_len nd.left = ok (core.result.Result.Ok ns))
    (hw_in : bit_machine.ty_width tys ty_len ns.src_ty = ok (core.result.Result.Ok w_in))
    (hw1 : bit_machine.ty_width tys ty_len nd.src_ty = ok (core.result.Result.Ok w1))
    (hsp_bc : bit_machine.ty_split tys ty_len ns.tgt_ty types.TY_PROD = ok (core.result.Result.Ok (bIdx, cIdx)))
    (hw2 : bit_machine.ty_width tys ty_len ns.tgt_ty = ok (core.result.Result.Ok w2))
    (hw3 : bit_machine.ty_width tys ty_len bIdx = ok (core.result.Result.Ok w3))
    (hwin_eq : w_in.val = 256 + A_bs) (hw1_eq : w1.val = A_bs)
    (hw2_eq : w2.val = B_bs + C_bs) (hw3_eq : w3.val = B_bs)
    (hcmr_len : cmrCells.length = 256)
    (hcmr_match : CellsMatch (Array.to_slice (roots.val[nd.right.val]'ht_rlt).cmr) 0 cmrCells)
    (hstep_disc : bit_machine.exec_step profile tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hPlt) =
      bit_machine.exec_disconnect tys ty_len nodes roots node_len nd cells rf wf cs { regs with stack_len := iP })
    (he1 : Simplicity.BitMachine.exec (.newFrame (256 + A_bs)) s = .running s₁)
    (he2 : Simplicity.BitMachine.exec (.writeCells cmrCells) s₁ = .running s₂)
    (he3 : Simplicity.BitMachine.exec (.copy A_bs) s₂ = .running s₃)
    (he4 : Simplicity.BitMachine.exec .moveFrame s₃ = .running s₄)
    (he5 : Simplicity.BitMachine.exec (.newFrame (B_bs + C_bs)) s₄ = .running s₅)
    (hcc : Simplicity.BitMachine.runStateCells s + (256 + A_bs + (B_bs + C_bs)) ≤ min (8 * cells.length) U32.max)
    (hcf : Simplicity.BitMachine.runStateFrames s + 2 ≤ min (min rf.length wf.length) U32.max)
    (hcs : P + 6 ≤ min cs.length U32.max) (hrem : 1 ≤ rem.val) :
    ∃ (c2 : Slice Std.U8) (rf1 wf4 : Slice bit_machine.Frame) (cs6 : Slice bit_machine.CallStep)
      (e1 e2 lr1 lw2 l6 rem1 : Std.U32)
      (hrf1l : rf1.length = rf.length)
      (hwf4l : wf4.length = wf.length) (hcs6l : cs6.length = cs.length),
      c2.length = cells.length ∧
      e1.val = regs.cell_top.val + (256 + A_bs) ∧
      e2.val = e1.val + (B_bs + C_bs) ∧
      lr1.val = regs.read_len.val + 1 ∧
      lw2.val = regs.write_len.val + 1 ∧
      l6.val = P + 6 ∧
      rem1.val = rem.val - 1 ∧
      (let rg3 := { regs with cell_top := e2, read_len := lr1, write_len := lw2, stack_len := l6 }
       bit_machine.run_loop profile tys ty_len nodes roots node_len witness_bits word_bits cells rf wf cs regs rem =
         bit_machine.run_loop profile tys ty_len nodes roots node_len witness_bits word_bits c2 rf1 wf4 cs6 rg3 rem1 ∧
       RefinesState c2 rf1 wf4 rg3 s₅) ∧
      (∀ (h : regs.read_len.val < rf1.val.length),
        rf1.val[regs.read_len.val]'h =
          { start := regs.cell_top, cursor := regs.cell_top, «end» := e1, _pad := 0#u32 }) ∧
      (∀ k (hk : k < regs.read_len.val),
        rf1.val[k]'(read_idx_lt hst hrf1l hk) = rf.val[k]'(hk.trans_le hst.read_len_le)) ∧
      (∀ (h : regs.write_len.val < wf4.val.length),
        wf4.val[regs.write_len.val]'h = { start := e1, cursor := e1, «end» := e2, _pad := 0#u32 }) ∧
      (∀ k (hk : k < regs.write_len.val),
        wf4.val[k]'(write_idx_lt hst hwf4l hk) = wf.val[k]'(hk.trans_le hst.write_len_le)) ∧
      (∀ k (hk : k < P), cs6.val[k]'(by somega) = cs.val[k]'(by somega)) ∧
      cs6.val[P]'(by somega) = { tag := bit_machine.STEP_DROP_FRAME, arg := 0#u32 } ∧
      cs6.val[P + 1]'(by somega) = { tag := bit_machine.STEP_DROP_FRAME, arg := 0#u32 } ∧
      cs6.val[P + 2]'(by somega) = { tag := bit_machine.STEP_GOTO, arg := nd.right } ∧
      cs6.val[P + 3]'(by somega) = { tag := bit_machine.STEP_COPY_FWD, arg := w3 } ∧
      cs6.val[P + 4]'(by somega) = { tag := bit_machine.STEP_MOVE_FRAME, arg := 0#u32 } ∧
      cs6.val[P + 5]'(by somega) = { tag := bit_machine.STEP_GOTO, arg := nd.left } ∧
      (∀ q, q < regs.cell_top.val → bitAt c2 q = bitAt cells q) := by
  have hstP := hst.with_stack_len iP
  obtain ⟨o4, ho4, ho4s⟩ := u32_checked_add_spec w1 256#u32
  rw [if_pos (by
    have := u32_val_le_max w_in
    change w1.val + 256 ≤ U32.max
    omega)] at ho4s
  obtain ⟨w4, rfl, hw4v⟩ := ho4s
  have hw4_eq : w4 = w_in := (u32_eq_iff _ _).mpr (by
    change w4.val = w1.val + 256 at hw4v
    omega)

  obtain ⟨wf1, e1, lw1, hwf1l, he1v, hlw1, hnf1, hst1, hwf1_top, hwf1_old⟩ :=
    new_frame_at hstP w_in (by
      rw [hwin_eq]
      omega) (by omega)
  dsimp only at he1v hlw1 hwf1_top hwf1_old
  simp only [show regs.write_len.val = lw1.val - 1 by omega] at hwf1_top
  have hst1' : RefinesState cells rf wf1 { regs with cell_top := e1, write_len := lw1, stack_len := iP } s₁ := by
    rw [show s₁ = _ by
      simp [Simplicity.BitMachine.exec] at he1
      exact he1.symm, ← hwin_eq]
    exact hst1
  have hlw1_le : lw1.val ≤ wf.length := by
    have := hst1'.write_len_le
    dsimp only at this
    omega

  set nr := roots.val[nd.right.val]'ht_rlt
  obtain ⟨c1, idxW2, cw1, hidxW2, hcw1v, hcl1, hwb, hst2, hpr1⟩ :=
    write_buf_refines_exec hst1' (Array.to_slice nr.cmr) 0#u32 256#u32 cmrCells
      hcmr_len (by simp [Array.to_slice, Slice.length]) (by
        rw [u32_max_eq]
        decide) hcmr_match he2
  dsimp only at hidxW2 hcw1v hwb hst2 hpr1
  obtain ⟨wf2, hwf2, hl2, hwf2_top, old2⟩ :=
    slice_set_exists wf1 idxW2 { wf1.val[lw1.val - 1]'(by
      rw [slice_val_length, hwf1l]
      omega) with cursor := cw1, _pad := 0#u32 }
      (lw1.val - 1) hidxW2 (by omega)
  rw [hwf2] at hwb hst2
  have hwf2l := hl2.trans hwf1l
  rw [hwf1_top] at hwf2_top
  have hwf2_old (k) (hk : k < regs.write_len.val) :=
    (old2 k (by omega)).trans (hwf1_old k hk)

  obtain ⟨c2, idxW3, cw2, hidxW3, _, hcl2, hcp, hst3, hpr2⟩ :=
    copy_refines_exec hst2 w1 (by simpa only [hw1_eq] using he3)
  dsimp only at hidxW3 hcp hst3 hpr2
  obtain ⟨wf3, hwf3, hl3, hwf3_top, old3⟩ :=
    slice_set_exists wf2 idxW3 { wf2.val[lw1.val - 1]'(by
      rw [slice_val_length, hwf2l]
      omega) with cursor := cw2, _pad := 0#u32 }
      (lw1.val - 1) hidxW3 (by omega)
  rw [hwf3] at hcp hst3
  have hwf3l := hl3.trans hwf2l
  rw [hwf2_top] at hwf3_top
  have hwf3_old (k) (hk : k < regs.write_len.val) :=
    (old3 k (by omega)).trans (hwf2_old k hk)

  have hfr := hst.frames_eq
  have hwp : 1 ≤ regs.write_len.val := hst.write_pos
  obtain ⟨idxR1, lr1, iw1, hidxR1, hlr1, hiw1, hmv1, hst4⟩ :=
    move_frame_refines_exec hst3 (by
      dsimp only
      omega)
      (by
        dsimp only
        omega) he4
  dsimp only at hidxR1 hlr1 hiw1 hmv1 hst4
  have hrl_lt : regs.read_len.val < rf.length := by
    have := hst4.read_len_le
    dsimp only at this
    rw [Slice.set_length] at this
    omega
  obtain ⟨rf1, hrf1, hrf1l, hrf1_new, hrf1_old⟩ :=
    slice_set_exists rf idxR1
      { wf3.val[lw1.val - 1]'(by
        rw [slice_val_length, hwf3l]
        omega) with
        cursor := (wf3.val[lw1.val - 1]'(by
          rw [slice_val_length, hwf3l]
          omega)).start, _pad := 0#u32 }
      regs.read_len.val hidxR1 hrl_lt
  rw [hrf1] at hmv1 hst4
  rw [hwf3_top] at hrf1_new

  have hs4c : Simplicity.BitMachine.runStateCells s₄ = Simplicity.BitMachine.runStateCells s + (256 + A_bs) := by
    have c1 := Simplicity.BitMachine.exec_newFrame_cells he1
    have c2 := Simplicity.BitMachine.runStateCells_of_shape_eq (Simplicity.BitMachine.exec_writeCells_shape he2)
    have c3 := Simplicity.BitMachine.runStateCells_of_shape_eq (Simplicity.BitMachine.exec_copy_shape he3)
    have c4 := Simplicity.BitMachine.exec_moveFrame_cells he4
    omega
  have hs4f : Simplicity.BitMachine.runStateFrames s₄ = Simplicity.BitMachine.runStateFrames s + 1 := by
    have f1 := Simplicity.BitMachine.exec_newFrame_frames he1
    have f2 := Simplicity.BitMachine.runStateFrames_of_shape_eq (Simplicity.BitMachine.exec_writeCells_shape he2)
    have f3 := Simplicity.BitMachine.runStateFrames_of_shape_eq (Simplicity.BitMachine.exec_copy_shape he3)
    have f4 := Simplicity.BitMachine.exec_moveFrame_frames he4
    omega
  obtain ⟨wf4, e2, lw2, hwf4_len, he2v, hlw2, hnf2, hst5, hwf4_new, old4⟩ :=
    new_frame_at hst4 w2
      (by
        rw [hs4c, hw2_eq, hcl2, hcl1]
        omega)
      (by
        rw [hs4f, hrf1l, hwf3l]
        omega)
  dsimp only at he2v hlw2 hnf2 hst5 hwf4_new old4
  have hwf4l := hwf4_len.trans hwf3l
  have hiw1_eq : iw1.val = regs.write_len.val := by omega
  simp only [hiw1_eq] at hwf4_new
  have hwf4_old (k) (hk : k < regs.write_len.val) :=
    (old4 k (by omega)).trans (hwf3_old k hk)
  have hst5' : RefinesState c2 rf1 wf4 { regs with cell_top := e2, read_len := lr1, write_len := lw2, stack_len := iP } s₅ := by
    rw [show s₅ = _ by
      simp [Simplicity.BitMachine.exec] at he5
      exact he5.symm, ← hw2_eq]
    exact hst5

  let rg3 := { regs with cell_top := e2, read_len := lr1, write_len := lw2, stack_len := iP }
  obtain ⟨l1, l2, cs1, cs2, hcs2l, hl2, hp1, hp2, keep2, drop0, drop1⟩ :=
    push_pair cs rg3 bit_machine.STEP_DROP_FRAME 0#u32 bit_machine.STEP_DROP_FRAME 0#u32 hiP (by omega)
  obtain ⟨l3, l4, cs3, cs4, hcs4l, hl4, hp3, hp4, keep4, gotoR, copyFwd⟩ :=
    push_pair cs2 { rg3 with stack_len := l2 } bit_machine.STEP_GOTO nd.right bit_machine.STEP_COPY_FWD w3 hl2 (by omega)
  obtain ⟨l5, l6, cs5, cs6, hcs6l, hl6, hp5, hp6, keep6, moveStep, gotoL⟩ :=
    push_pair cs4 { rg3 with stack_len := l4 } bit_machine.STEP_MOVE_FRAME 0#u32 bit_machine.STEP_GOTO nd.left hl4 (by omega)
  have hcs6l' : cs6.length = cs.length := hcs6l.trans (hcs4l.trans hcs2l)

  have hlen_c2 : Slice.len c2 = Slice.len cells := UScalar.eq_of_val_eq (by
    simp only [Slice.len_val]
    omega)
  have hlen_rf1 : Slice.len rf1 = Slice.len rf := UScalar.eq_of_val_eq (by simp only [Slice.len_val, hrf1l])
  rw [hlen_c2, hlen_rf1] at hnf2
  have hng1 : ¬ (UScalar.cast .Usize nd.right ≥ node_len) := by
    show ¬ (node_len.val ≤ _)
    rw [U32.cast_Usize_val_eq]
    omega
  have hng2 : ¬ (UScalar.cast .Usize nd.right ≥ Slice.len roots) :=
    slice_in_bounds.mpr (by simpa only [U32.cast_Usize_val_eq] using ht_rlt)
  have hstep1 : bit_machine.exec_step profile tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hPlt) =
      ok (core.result.Result.Ok (), c2, rf1, wf4, cs6, { rg3 with stack_len := l6 }) := by
    rw [hstep_disc]
    unfold bit_machine.exec_disconnect
    rw [hna_s, bind_tc_ok]
    dsimp only
    rw [show lift (UScalar.cast .Usize nd.right) = ok (UScalar.cast .Usize nd.right) from rfl, bind_tc_ok]
    simp only [hng1, hng2, ↓reduceIte, slice_len_ok, bind_tc_ok, slice_index_eq roots (U32.cast_Usize_val_eq nd.right) ht_rlt,
      hw_in, hw1, hsp_bc]
    simp [hw2, hw3, ho4, hw4_eq, hnf1, lift, hwb, hcp, hmv1, hlen_c2, hnf2, hp1, hp2, hp3, hp4, hp5, hp6, nr, rg3]
  obtain ⟨rem1, hrem1v, hloop1⟩ := exec_into_loop_step (res := .Ok ()) (rem := rem) hsl hPlt hrem iP hiP hstep1

  refine ⟨c2, rf1, wf4, cs6, e1, e2, lr1, lw2, l6, rem1, hrf1l, hwf4l, hcs6l', hcl2.trans hcl1,
    by omega, by omega, hlr1, by omega, by omega, hrem1v,
    ⟨hloop1, hst5'.with_stack_len l6⟩, fun _ => hrf1_new, hrf1_old, fun _ => hwf4_new, hwf4_old,
    fun k hk => (keep6 k (by omega)).trans ((keep4 k (by omega)).trans (keep2 k hk)),
    (keep6 P (by omega)).trans ((keep4 P (by omega)).trans drop0),
    (keep6 (P + 1) (by omega)).trans ((keep4 (P + 1) (by omega)).trans drop1),
    (keep6 (P + 2) (by omega)).trans gotoR,
    (keep6 (P + 3) (by omega)).trans copyFwd,
    moveStep, gotoL,
    fun q hq => by
      have hcw1' : cw1.val = regs.cell_top.val + 256 := by
        rw [hwf1_top] at hcw1v
        exact hcw1v
      refine (hpr2 q ?_).trans (hpr1 q ?_)
      · rw [hwf2_top]
        dsimp only
        omega
      · rw [hwf1_top]
        dsimp only
        omega⟩

/-- Execute a scheduled `STEP_COPY_FWD` step in `run_loop` with abstract updated frame slices. -/
private theorem loop_step_copy_fwd
    {tys tl nodes roots nl wb wdb cells rf wf cs regs s s₁ s₂ w3 Q} (rem : Std.U32)
    (hst : RefinesState cells rf wf regs s)
    (hsl : regs.stack_len.val = Q + 1) (hQ : Q < cs.length) (hrem : 1 ≤ rem.val)
    (htop : cs.val[Q]'hQ = { tag := bit_machine.STEP_COPY_FWD, arg := w3 })
    (hcp : Simplicity.BitMachine.exec (.copy w3.val) s = .running s₁)
    (hfwd : Simplicity.BitMachine.exec (.fwd w3.val) s₁ = .running s₂) :
    ∃ (c' : Slice Std.U8) (rf' wf' : Slice bit_machine.Frame) (cw' cr' iQ rem' : Std.U32)
      (hrfl : rf'.length = rf.length) (hwfl : wf'.length = wf.length),
      c'.length = cells.length ∧
      cw'.val = (wf.val[regs.write_len.val - 1]'(write_top_lt hst)).cursor.val + w3.val ∧
      iQ.val = Q ∧ rem'.val = rem.val - 1 ∧
      bit_machine.run_loop profile tys tl nodes roots nl wb wdb cells rf wf cs regs rem =
        bit_machine.run_loop profile tys tl nodes roots nl wb wdb c' rf' wf' cs
          { regs with stack_len := iQ } rem' ∧
      RefinesState c' rf' wf' { regs with stack_len := iQ } s₂ ∧
      wf'.val[regs.write_len.val - 1]'((write_top_lt hst).trans_eq hwfl.symm) =
        { wf.val[regs.write_len.val - 1]'(write_top_lt hst) with cursor := cw', _pad := 0#u32 } ∧
      (∀ k (hk : k < regs.write_len.val - 1),
        wf'.val[k]'(write_idx_lt hst hwfl (by omega)) = wf.val[k]'((hk.trans_le (Nat.sub_le _ 1)).trans_le hst.write_len_le)) ∧
      rf'.val[regs.read_len.val - 1]'((read_top_lt hst).trans_eq hrfl.symm) =
        { rf.val[regs.read_len.val - 1]'(read_top_lt hst) with cursor := cr', _pad := 0#u32 } ∧
      (∀ k (hk : k < regs.read_len.val - 1),
        rf'.val[k]'(read_idx_lt hst hrfl (by omega)) = rf.val[k]'((hk.trans_le (Nat.sub_le _ 1)).trans_le hst.read_len_le)) ∧
      ∀ q, ¬ ((wf.val[regs.write_len.val - 1]'(write_top_lt hst)).cursor.val ≤ q ∧
        q < (wf.val[regs.write_len.val - 1]'(write_top_lt hst)).cursor.val + w3.val) →
        bitAt c' q = bitAt cells q := by
  obtain ⟨iQ, hiQ⟩ := stack_index regs.stack_len Q hsl
  obtain ⟨c', idxW, cw', hidxW, hcw', hcl, hcp_ok, hst1, hpr⟩ :=
    copy_refines_exec (hst.with_stack_len iQ) w3 hcp
  dsimp only at hidxW hcw' hcp_ok hst1 hpr
  obtain ⟨wf', hwf', hwfl, hwf_new, hwf_old⟩ :=
    slice_set_exists wf idxW
      { wf.val[regs.write_len.val - 1]'(write_top_lt hst) with cursor := cw', _pad := 0#u32 }
      (regs.write_len.val - 1) hidxW (write_top_lt hst)
  rw [hwf'] at hcp_ok hst1

  obtain ⟨idxR, cr', hidxR, _, hfwd_ok, hst2⟩ := fwd_refines_exec hst1 w3 hfwd
  dsimp only at hidxR hfwd_ok hst2
  obtain ⟨rf', hrf', hrfl, hrf_new, hrf_old⟩ :=
    slice_set_exists rf idxR
      { rf.val[regs.read_len.val - 1]'(read_top_lt hst) with cursor := cr', _pad := 0#u32 }
      (regs.read_len.val - 1) hidxR (read_top_lt hst)
  rw [hrf'] at hfwd_ok hst2

  have hstep : bit_machine.exec_step profile tys tl nodes roots nl wb wdb
      cells rf wf cs { regs with stack_len := iQ } (cs.val[Q]'hQ) =
      ok (core.result.Result.Ok (), c', rf', wf', cs, { regs with stack_len := iQ }) := by
    rw [htop]
    exact exec_step_tag_copy_fwd hcp_ok hfwd_ok
  obtain ⟨rem', hrem', hloop⟩ := exec_into_loop_step (res := .Ok ()) hsl hQ hrem iQ hiQ hstep
  exact ⟨c', rf', wf', cw', cr', iQ, rem', hrfl, hwfl, hcl, hcw', hiQ, hrem',
    hloop, hst2, hwf_new, hwf_old, hrf_new, hrf_old, hpr⟩

set_option maxHeartbeats 800000 in
theorem exec_disconnect_tail
    {tys : Slice types.TyEntry} {ty_len : Std.Usize} {nodes : Slice node.Node}
    {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {witness_bits word_bits cells c2 : Slice Std.U8}
    {rf rf1 wf wf4 : Slice bit_machine.Frame} {cs cs6 : Slice bit_machine.CallStep}
    {regs : bit_machine.Regs} {rem rem1 e1 e2 lr1 lw2 l6 w3 : Std.U32}
    {s s₅ : Simplicity.BitMachine.RunState} {P sSteps tSteps A_bs B_bs C_bs : Nat}
    {nd : node.Node} {p1 p2 : Simplicity.BitMachine.Program}
    (hst : RefinesState cells rf wf regs s)
    (hcl2 : c2.length = cells.length) (hrf1l : rf1.length = rf.length)
    (hwf4l : wf4.length = wf.length) (hcs6l : cs6.length = cs.length)
    (he1v : e1.val = regs.cell_top.val + (256 + A_bs)) (he2v : e2.val = e1.val + (B_bs + C_bs))
    (hlr1 : lr1.val = regs.read_len.val + 1) (hlw2 : lw2.val = regs.write_len.val + 1)
    (_hl6 : l6.val = P + 6) (hrem1v : rem1.val = rem.val - 1) (hw3_eq : w3.val = B_bs)
    (hPle : P + 6 ≤ min cs.length U32.max)
    (hcf : Simplicity.BitMachine.runStateFrames s + 2 ≤ min (min rf.length wf.length) U32.max)
    (hfuel : 5 + sSteps + tSteps ≤ rem.val)
    (hloop1 : bit_machine.run_loop profile tys ty_len nodes roots node_len witness_bits word_bits cells rf wf cs regs rem =
      bit_machine.run_loop profile tys ty_len nodes roots node_len witness_bits word_bits
        c2 rf1 wf4 cs6 { regs with cell_top := e2, read_len := lr1, write_len := lw2, stack_len := l6 } rem1)
    (hst5 : RefinesState c2 rf1 wf4 { regs with cell_top := e2, read_len := lr1, write_len := lw2, stack_len := l6 } s₅)
    (hrf1_new : ∀ h, rf1.val[regs.read_len.val]'h = { start := regs.cell_top, cursor := regs.cell_top, «end» := e1, _pad := 0#u32 })
    (hrf1_old : ∀ k (hk : k < regs.read_len.val),
      rf1.val[k]'(read_idx_lt hst hrf1l hk) = rf.val[k]'(hk.trans_le hst.read_len_le))
    (hwf4_new : ∀ h, wf4.val[regs.write_len.val]'h = { start := e1, cursor := e1, «end» := e2, _pad := 0#u32 })
    (hwf4_old : ∀ k (hk : k < regs.write_len.val),
      wf4.val[k]'(write_idx_lt hst hwf4l hk) = wf.val[k]'(hk.trans_le hst.write_len_le))
    (hcs6_old : ∀ k (hk : k < P), cs6.val[k]'(by somega) = cs.val[k]'(by somega))
    (hcs6_0 : cs6.val[P]'(by somega) = { tag := bit_machine.STEP_DROP_FRAME, arg := 0#u32 })
    (hcs6_1 : cs6.val[P + 1]'(by somega) = { tag := bit_machine.STEP_DROP_FRAME, arg := 0#u32 })
    (hcs6_2 : cs6.val[P + 2]'(by somega) = { tag := bit_machine.STEP_GOTO, arg := nd.right })
    (hcs6_3 : cs6.val[P + 3]'(by somega) = { tag := bit_machine.STEP_COPY_FWD, arg := w3 })
    (hcs6_4 : cs6.val[P + 4]'(by somega) = { tag := bit_machine.STEP_MOVE_FRAME, arg := 0#u32 })
    (hpr_setup : ∀ q, q < regs.cell_top.val → bitAt c2 q = bitAt cells q)
    (hnc : Simplicity.BitMachine.exec
      (.seq p1 (.seq .moveFrame (.seq (.copy B_bs) (.seq (.fwd B_bs) (.seq p2 (.seq .dropFrame .dropFrame)))))) s₅ ≠ .crashed)
    (hih_s : Simplicity.BitMachine.exec p1 s₅ ≠ .crashed →
      LoopRefinesOutcome profile tys ty_len nodes roots node_len witness_bits word_bits
        c2 rf1 wf4 cs6 { regs with cell_top := e2, read_len := lr1, write_len := lw2, stack_len := l6 } rem1
        s₅ hst5 (P + 5) sSteps (by omega) (Simplicity.BitMachine.exec p1 s₅))
    (hih_t : ∀ (c_cf : Slice Std.U8) (rf_cf wf_cf : Slice bit_machine.Frame) (cs_s : Slice bit_machine.CallStep)
      (rg_cf : bit_machine.Regs) (rem_cf : Std.U32) (s₉ : Simplicity.BitMachine.RunState)
      (hst9 : RefinesState c_cf rf_cf wf_cf rg_cf s₉),
      c_cf.length = cells.length → rf_cf.length = rf.length → wf_cf.length = wf.length → (hcs_sl : cs_s.length = cs.length) →
      rg_cf.cell_top = e2 → rg_cf.read_len.val = regs.read_len.val + 2 → rg_cf.write_len.val = regs.write_len.val →
      rg_cf.stack_len.val = P + 3 →
      (∀ (hP2 : P + 2 < cs_s.length), cs_s.val[P + 2]'hP2 = { tag := bit_machine.STEP_GOTO, arg := nd.right }) →
      tSteps ≤ rem_cf.val → Simplicity.BitMachine.exec p2 s₉ ≠ .crashed →
      LoopRefinesOutcome profile tys ty_len nodes roots node_len witness_bits word_bits
        c_cf rf_cf wf_cf cs_s rg_cf rem_cf s₉ hst9 (P + 2) tSteps (by
          rw [hcs_sl]
          omega) (Simplicity.BitMachine.exec p2 s₉)) :
    LoopRefinesOutcome profile tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs regs rem s hst P (5 + sSteps + tSteps) (by omega)
      (Simplicity.BitMachine.exec
        (.seq p1 (.seq .moveFrame (.seq (.copy B_bs) (.seq (.fwd B_bs) (.seq p2 (.seq .dropFrame .dropFrame)))))) s₅) := by
  have hfr := hst.frames_eq
  have hwp : 1 ≤ regs.write_len.val := hst.write_pos

  -- Run the left child into the temporary frame.
  refine loop_seq_refines hloop1 hnc hih_s fun s₆ c_s rf_s wf_s cs_s rg_s rem_s cw_s hs hnc => ?_
  have hwf_s_len : wf_s.length = wf.length := hs.wflen.trans hwf4l
  have hrf_s_len : rf_s.length = rf.length := hs.rflen.trans hrf1l
  have hcs_s_len : cs_s.length = cs.length := hs.cslen.trans hcs6l
  have hrg_s_rl : rg_s.read_len.val = regs.read_len.val + 1 := by simpa only [hs.rl] using hlr1
  have hrg_s_wl : rg_s.write_len.val = regs.write_len.val + 1 := by simpa only [hs.wl] using hlw2

  -- MOVE_FRAME exposes the intermediate result for reading.
  obtain ⟨s₇, hmv2, heq6, hnc⟩ := exec_prim_seq (prim_ne_aborted_moveFrame s₆) hnc
  rw [heq6]
  have hP4_lt : P + 4 < cs_s.length := by omega
  obtain ⟨rf_m, lr2, iw2, iP4, rem_m, hrf_m_len, hlr2, hiw2, hiP4, hrem_mv, hloop_m, hst7, hrf_m_new, hrf_m_old⟩ :=
    loop_step_move rem_s hs.refines hs.sl hP4_lt (by
      have := hs.rem_ge
      omega)
      ((hs.cs_eq (P + 4) (by omega)).trans hcs6_4) (by omega) (by omega) hmv2
  have hrf_ml := hrf_m_len.trans hrf_s_len
  have hlr2_eq : lr2.val = regs.read_len.val + 2 := by omega
  have hiw2_eq : iw2.val = regs.write_len.val := by omega

  -- COPY_FWD copies the first component and skips past it.
  obtain ⟨s₈, hcp2, heq7, hnc⟩ := exec_prim_seq (prim_ne_aborted_copy B_bs s₇) hnc
  rw [heq7]
  obtain ⟨s₉, hfwd2, heq8, hnc⟩ := exec_prim_seq (prim_ne_aborted_fwd B_bs s₈) hnc
  rw [heq8]
  have hP3_lt : P + 3 < cs_s.length := by omega
  let rg_m := { rg_s with read_len := lr2, write_len := iw2, stack_len := iP4 }
  obtain ⟨c_cf, rf_cf, wf_cf, cw_cf, cr_cf, iP3, rem_cf, hrf_cf_len, hwf_cf_len, hcl_cf,
    hcw_cf, hiP3, hrem_cfv, hloop_cf, hst9, hwf_cf_new, hwf_cf_old, hrf_cf_new, hrf_cf_old, hpr_cf⟩ :=
    loop_step_copy_fwd (regs := rg_m) rem_m hst7 hiP4 hP3_lt (by
      have := hs.rem_ge
      omega)
      ((hs.cs_eq (P + 3) (by omega)).trans hcs6_3)
      (by simpa only [hw3_eq] using hcp2)
      (by simpa only [hw3_eq] using hfwd2)
  have hrf_cfl := hrf_cf_len.trans hrf_ml
  have hwf_cfl := hwf_cf_len.trans hwf_s_len
  let rg_cf := { rg_m with stack_len := iP3 }
  have hloop_to_t := hloop1.trans (hs.loop_eq.trans (hloop_m.trans hloop_cf))

  -- Run the right child on the second component.
  refine loop_seq_refines hloop_to_t hnc
    (hih_t c_cf rf_cf wf_cf cs_s rg_cf rem_cf s₉ hst9
      (hcl_cf.trans (hs.clen.trans hcl2)) hrf_cfl hwf_cfl hcs_s_len
      hs.ct hlr2_eq hiw2_eq hiP3
      (fun _ => (hs.cs_eq (P + 2) (by omega)).trans hcs6_2)
      (by
        have := hs.rem_ge
        omega))
    fun s₁₀ c_t rf_t wf_t cs_t rg_t rem_t cw_t ht hnc => ?_

  -- Drop both temporary read frames.
  obtain ⟨s₁₁, hd1, heq9, hnc⟩ := exec_prim_seq (prim_ne_aborted_dropFrame s₁₀) hnc
  rw [heq9]
  obtain ⟨s₁₂, hd2⟩ := exec_prim_end (prim_ne_aborted_dropFrame s₁₁) hnc
  rw [hd2]
  have hwf_t_len : wf_t.length = wf.length := ht.wflen.trans hwf_cfl
  have hrf_t_len : rf_t.length = rf.length := ht.rflen.trans hrf_cfl
  have hcs_t_len : cs_t.length = cs.length := ht.cslen.trans hcs_s_len
  have hrg_t_rl : rg_t.read_len.val = regs.read_len.val + 2 := by simpa only [ht.rl] using hlr2_eq
  have hrg_t_wl : rg_t.write_len.val = regs.write_len.val := by simpa only [ht.wl] using hiw2_eq
  have hwf_s_orig : ∀ j (hj : j < regs.write_len.val),
      wf_s.val[j]'(write_idx_lt hst hwf_s_len hj) = wf.val[j]'(hj.trans_le hst.write_len_le) := fun j hj => by
    rw [hs.wf_old j (show j < lw2.val - 1 by omega), hwf4_old j hj]
  have hwf_s_top : wf_s.val[rg_s.write_len.val - 1]'(write_top_lt hs.refines) =
      { start := e1, cursor := cw_s, «end» := e2, _pad := 0#u32 } := by
    have h := hs.wf_top
    have hiw : lw2.val - 1 = regs.write_len.val := by omega
    dsimp only at h
    simp only [hiw, hwf4_new] at h
    simpa only [hs.wl, hiw] using h

  -- Both children preserve the original read frames and the first temporary frame.
  have read_prefix (j : Nat) (hj : j < lr1.val) :
      rf_t.val[j]'(read_idx_lt hst5 (hrf_t_len.trans hrf1l.symm) hj) =
        rf1.val[j]'(hj.trans_le hst5.read_len_le) := by
    rw [ht.rf_eq j (show j < lr2.val by omega), hrf_cf_old j (show j < lr2.val - 1 by omega),
      hrf_m_old j (by omega), hs.rf_eq j hj]
  have hrf_t_orig : ∀ j (hj : j < regs.read_len.val),
      rf_t.val[j]'(read_idx_lt hst hrf_t_len hj) = rf.val[j]'(hj.trans_le hst.read_len_le) :=
    fun j hj => (read_prefix j (by omega)).trans (hrf1_old j hj)
  have hrf_t_R := (read_prefix regs.read_len.val (by omega)).trans (hrf1_new _)
  have hrf_t_R1 : rf_t.val[regs.read_len.val + 1]'(by
    rw [slice_val_length, hrf_t_len]
    omega) =
      { start := e1, cursor := cr_cf, «end» := e2, _pad := 0#u32 } := by
    rw [ht.rf_eq (regs.read_len.val + 1) (by
      change _ < lr2.val
      omega)]
    have hlr2' : lr2.val - 1 = regs.read_len.val + 1 := by omega
    have hrf_m_top : rf_m.val[regs.read_len.val + 1]'(by
      rw [slice_val_length, hrf_ml]
      omega) =
        { start := e1, cursor := e1, «end» := e2, _pad := 0#u32 } := by
      simpa only [hrg_s_rl, hwf_s_top] using hrf_m_new
    simpa only [rg_m, hlr2', hrf_m_top] using hrf_cf_new

  have hwf_s_orig_top : wf_s.val[iw2.val - 1]'(write_idx_lt hst hwf_s_len (by omega)) =
      wf.val[regs.write_len.val - 1]'(write_top_lt hst) := by
    simpa only [hiw2_eq] using hwf_s_orig (regs.write_len.val - 1) (by omega)
  have hwf_cf_top : wf_cf.val[rg_cf.write_len.val - 1]'(write_top_lt hst9) =
      { wf.val[regs.write_len.val - 1]'(write_top_lt hst) with cursor := cw_cf, _pad := 0#u32 } := by
    simpa only [rg_cf, rg_m, hwf_s_orig_top] using hwf_cf_new
  have hwf_t_top : wf_t.val[regs.write_len.val - 1]'(write_idx_lt hst hwf_t_len (by omega)) =
      { wf.val[regs.write_len.val - 1]'(write_top_lt hst) with cursor := cw_t, _pad := 0#u32 } := by
    have h := ht.wf_top
    rw [hwf_cf_top, frame_with_cursor_comp] at h
    simpa only [rg_cf, rg_m, hiw2_eq] using h
  have hwf_t_old : ∀ j (hj : j < regs.write_len.val - 1),
      wf_t.val[j]'(write_idx_lt hst hwf_t_len (by omega)) = wf.val[j]'((hj.trans_le (Nat.sub_le _ 1)).trans_le hst.write_len_le) := fun j hj => by
    rw [ht.wf_old j (by
      change j < iw2.val - 1
      omega),
      hwf_cf_old j (by
        change j < iw2.val - 1
        omega), hwf_s_orig j (by omega)]
  have hwf_t_end : ∀ j (hj : j < regs.write_len.val),
      (wf_t.val[j]'(write_idx_lt hst hwf_t_len hj)).«end».val ≤ regs.cell_top.val := fun j hj => by
    by_cases hl : j = regs.write_len.val - 1
    · subst hl
      rw [hwf_t_top]
      exact hst.write_end_le _ (by omega)
    · rw [hwf_t_old j (by omega)]
      exact hst.write_end_le j hj

  have htop_d1 : rf_t.val[rg_t.read_len.val - 1]'(read_top_lt ht.refines) =
      { start := e1, cursor := cr_cf, «end» := e2, _pad := 0#u32 } := by
    have index : rg_t.read_len.val - 1 = regs.read_len.val + 1 := by omega
    simpa only [index] using hrf_t_R1
  have hht_ge := ht.rem_ge
  have hhs_ge := hs.rem_ge
  have hht_le := ht.rem_le
  have hhs_le := hs.rem_le
  obtain ⟨ir1, iP1, rem_d1, hir1, hiP1, hrem_d1v, hloop_d1, hst11⟩ :=
    loop_step_drop rem_t ht.refines ht.sl (show P + 1 < cs_t.length by omega)
      (by
        clear * - hrem_cfv hrem_mv hrem1v hfuel hht_ge hhs_ge
        omega)
      ((ht.cs_eq (P + 1) (by omega)).trans ((hs.cs_eq (P + 1) (by omega)).trans hcs6_1))
      hd1 htop_d1 (ht.ct.trans hs.ct).symm
      (fun j hj => by
        dsimp only
        by_cases hjR : j = regs.read_len.val
        · subst hjR
          rw [hrf_t_R]
        · have hjl : j < regs.read_len.val := by omega
          rw [hrf_t_orig j hjl]
          have := hst.read_end_le j hjl
          omega)
      (fun j hj => by
        dsimp only
        have := hwf_t_end j (by omega)
        omega)

  let rg_d1 := { rg_t with cell_top := e1, read_len := ir1, stack_len := iP1 }
  have htop_d2 : rf_t.val[rg_d1.read_len.val - 1]'(read_top_lt hst11) =
      { start := regs.cell_top, cursor := regs.cell_top, «end» := e1, _pad := 0#u32 } := by
    have index : rg_d1.read_len.val - 1 = regs.read_len.val := by
      change ir1.val - 1 = regs.read_len.val
      omega
    simpa only [index] using hrf_t_R
  obtain ⟨ir2, iP0, rem_d2, hir2, hiP0, hrem_d2v, hloop_d2, hst12⟩ :=
    loop_step_drop rem_d1 hst11 (show rg_d1.stack_len.val = P + 1 from hiP1) (show P < cs_t.length by omega)
      (by
        clear * - hrem_d1v hrem_cfv hrem_mv hrem1v hfuel hht_ge hhs_ge
        omega)
      ((ht.cs_eq P (by omega)).trans ((hs.cs_eq P (by omega)).trans hcs6_0))
      hd2 htop_d2 rfl
      (fun j hj => by
        have hjl : j < regs.read_len.val := by
          change j < ir1.val - 1 at hj
          omega
        rw [hrf_t_orig j hjl]
        exact hst.read_end_le j hjl)
      (fun j hj => hwf_t_end j (by
        change j < rg_t.write_len.val at hj
        omega))

  dsimp only at hir2
  have hcw_cf_eq : cw_cf.val = (wf.val[regs.write_len.val - 1]'(write_top_lt hst)).cursor.val + w3.val := by
    simpa only [rg_m, hwf_s_orig_top] using hcw_cf
  have hcw_t_ge : cw_cf.val ≤ cw_t.val := by
    have h := ht.cw_ge
    rw [hwf_cf_top] at h
    exact h
  refine ⟨c_t, rf_t, wf_t, cs_t, { rg_d1 with cell_top := regs.cell_top, read_len := ir2, stack_len := iP0 }, rem_d2, cw_t,
    { loop_eq := hloop_to_t.trans (ht.loop_eq.trans (hloop_d1.trans hloop_d2))
      refines := hst12
      clen := ht.clen.trans (hcl_cf.trans (hs.clen.trans hcl2))
      rflen := hrf_t_len, wflen := hwf_t_len, cslen := hcs_t_len
      ct := rfl
      rl := (u32_eq_iff _ _).mpr (by
        change ir2.val = regs.read_len.val
        omega)
      wl := (u32_eq_iff _ _).mpr hrg_t_wl
      sl := hiP0
      rem_ge := by
        clear * - hrem_d2v hrem_d1v hrem_cfv hrem_mv hrem1v hfuel hht_ge hhs_ge
        omega
      rem_le := by
        clear * - hrem_d2v hrem_d1v hrem_cfv hrem_mv hrem1v hht_le hhs_le
        omega
      rf_eq := hrf_t_orig
      wf_old := hwf_t_old
      wf_top := hwf_t_top
      cw_ge := by
        clear * - hcw_cf_eq hcw_t_ge
        omega
      cs_eq := fun k hk => (ht.cs_eq k (by omega)).trans ((hs.cs_eq k (by omega)).trans (hcs6_old k hk))
      pres := fun q hq1 hq2 => by
        rw [ht.pres q
            (by
              rw [show rg_cf.cell_top = e2 from hs.ct]
              clear * - hq1 he1v he2v
              omega)
            (by
              rw [hwf_cf_top]
              dsimp only
              clear * - hq2 hcw_cf_eq
              omega),
          hpr_cf q (by
            dsimp only [rg_m]
            rw [hwf_s_orig_top]
            clear * - hq2 hcw_cf_eq hcw_t_ge
            omega),
          hs.pres q
            (by
              dsimp only
              clear * - hq1 he1v he2v
              omega)
            (by
              have hiw : lw2.val - 1 = regs.write_len.val := by
                clear * - hlw2
                omega
              dsimp only
              simp only [hiw, hwf4_new]
              clear * - hq1 he1v
              omega),
          hpr_setup q hq1] }⟩

end LoopRefinement

end SimplicityCore.Verification.BitMachine.Internal
