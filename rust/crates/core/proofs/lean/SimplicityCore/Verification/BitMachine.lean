import SimplicityCore.Verification.BitMachineCombinators

/-! Refinement of `simplicity_core::bit_machine` across Core, Bitcoin and Elements.
The induction over the node arena relates `run_loop` to `Simplicity.BitMachine.translate`.
The entry-point proofs compose this result with computed bounds and `Simplicity.eval`. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common
open SimplicityCore.Verification.Sha256
open SimplicityCore.Verification.Types
open SimplicityCore.Verification.Node
open SimplicityCore.Verification.Analysis
open SimplicityCore.Verification.Jets

namespace SimplicityCore.Verification.BitMachine

open simplicity_core
open Internal

section LoopRefinement
variable {profile : bit_machine.Environment}

section Prefix

variable {tys : Slice types.TyEntry} {tl nl : Std.Usize} {nodes : Slice node.Node}
  {roots : Slice node.NodeRoots} {wb wdb cells c₁ : Slice Std.U8}
  {rf wf rf₁ wf₁ : Slice bit_machine.Frame} {cs cs₁ : Slice bit_machine.CallStep}
  {regs rg₁ : bit_machine.Regs} {rem rem₁ : Std.U32} {s s₁ : Simplicity.BitMachine.RunState}
  {P steps childSteps : Nat}

/-- On an abort only the final error matters. The preceding loop transitions
therefore compose without any assumptions on the intermediate buffers. -/
private theorem LoopRefinesOutcome.prepend_abort
    {hst : RefinesState cells rf wf regs s} {hp : P ≤ cs.length}
    {hst₁ : RefinesState c₁ rf₁ wf₁ rg₁ s₁} {depth : Nat} {hp₁ : depth ≤ cs₁.length}
    (loop : bit_machine.run_loop profile tys tl nodes roots nl wb wdb cells rf wf cs regs rem =
      bit_machine.run_loop profile tys tl nodes roots nl wb wdb c₁ rf₁ wf₁ cs₁ rg₁ rem₁)
    (child : LoopRefinesOutcome profile tys tl nodes roots nl wb wdb c₁ rf₁ wf₁ cs₁ rg₁ rem₁
      s₁ hst₁ depth childSteps hp₁ .aborted) :
    LoopRefinesOutcome profile tys tl nodes roots nl wb wdb cells rf wf cs regs rem s hst P steps hp .aborted := by
  obtain ⟨c, r, w, stack, rg, err, run, allowed⟩ := child
  exact ⟨c, r, w, stack, rg, err, loop.trans run, allowed⟩

/-- A prefix may advance the active write cursor and schedule work above P.
The child preserves everything outside its own write interval. Composing
the intervals gives the same guarantee for the whole execution. -/
private theorem LoopRefinesOutcome.prepend_step
    {out : Simplicity.BitMachine.Outcome} {cw : Std.U32}
    {hst : RefinesState cells rf wf regs s} {hp : P ≤ cs.length}
    {hst₁ : RefinesState c₁ rf₁ wf₁ rg₁ s₁} {hp₁ : P ≤ cs₁.length}
    (loop : bit_machine.run_loop profile tys tl nodes roots nl wb wdb cells rf wf cs regs rem =
      bit_machine.run_loop profile tys tl nodes roots nl wb wdb c₁ rf₁ wf₁ cs₁ rg₁ rem₁)
    (child : LoopRefinesOutcome profile tys tl nodes roots nl wb wdb c₁ rf₁ wf₁ cs₁ rg₁ rem₁
      s₁ hst₁ P childSteps hp₁ out)
    (fuel : rem.val - steps ≤ rem₁.val - childSteps) (decr : rem₁.val ≤ rem.val)
    (cl : c₁.length = cells.length) (rl : rf₁.length = rf.length)
    (wl : wf₁.length = wf.length) (sl : cs₁.length = cs.length)
    (ct : rg₁.cell_top = regs.cell_top) (read : rg₁.read_len = regs.read_len)
    (write : rg₁.write_len = regs.write_len)
    (reads : ∀ k (hk : k < regs.read_len.val),
      rf₁.val[k]'(by
        have := hst.read_len_le
        somega) = rf.val[k]'(by have := hst.read_len_le; somega))
    (writes : ∀ k (hk : k < regs.write_len.val - 1),
      wf₁.val[k]'(by
        have := hst.write_len_le
        somega) = wf.val[k]'(by have := hst.write_len_le; somega))
    (top : wf₁.val[regs.write_len.val - 1]'(by
        have := hst.write_len_eq
        have := hst.write_len_le
        somega) =
      { wf.val[regs.write_len.val - 1]'(write_top_lt hst) with cursor := cw, _pad := 0#u32 })
    (advance : (wf.val[regs.write_len.val - 1]'(write_top_lt hst)).cursor.val ≤ cw.val)
    (stack : ∀ k (hk : k < P), cs₁.val[k]'(by somega) = cs.val[k]'(by somega))
    (pres : ∀ q, q < regs.cell_top.val →
      ¬ ((wf.val[regs.write_len.val - 1]'(write_top_lt hst)).cursor.val ≤ q ∧ q < cw.val) → bitAt c₁ q = bitAt cells q) :
    LoopRefinesOutcome profile tys tl nodes roots nl wb wdb cells rf wf cs regs rem s hst P steps hp out := by
  cases out with
  | crashed => exact child
  | aborted => exact LoopRefinesOutcome.prepend_abort loop child
  | running final =>
    obtain ⟨c, r, w, calls, rg, left, cursor, post⟩ := child
    have monotone := post.cw_ge
    simp only [write, top] at monotone
    change cw.val ≤ cursor.val at monotone
    refine ⟨c, r, w, calls, rg, left, cursor,
      { loop_eq := loop.trans post.loop_eq
        refines := post.refines
        clen := post.clen.trans cl
        rflen := post.rflen.trans rl
        wflen := post.wflen.trans wl
        cslen := post.cslen.trans sl
        ct := post.ct.trans ct
        rl := post.rl.trans read
        wl := post.wl.trans write
        sl := post.sl
        rem_ge := fuel.trans post.rem_ge
        rem_le := post.rem_le.trans decr
        rf_eq := fun k hk => (post.rf_eq k (by rwa [read])).trans (reads k hk)
        wf_old := fun k hk => (post.wf_old k (by rwa [write])).trans (writes k hk)
        wf_top := by
          have frame := post.wf_top
          simpa only [write, top, frame_with_cursor_comp] using frame
        cw_ge := advance.trans monotone
        cs_eq := fun k hk => (post.cs_eq k hk).trans (stack k hk)
        pres := fun q hq outside => ?_ }⟩
    refine Eq.trans (post.pres q (by rwa [ct]) ?_) (pres q hq (by omega))
    simp only [write, top]
    omega

end Prefix

/-- The resource and simulation obligations for a single GOTO, uniformly
over the machine state and the stack prefix below the current call. -/
private def RefinesGoto {J : Simplicity.Ty → Simplicity.Ty → Type} {Env : Type}
    (profile : bit_machine.Environment) (js : Simplicity.JetSem J Env) (env : Env)
    (tys : Slice types.TyEntry) (ty_len : Std.Usize) (nodes : Slice node.Node)
    (roots : Slice node.NodeRoots) (node_len : Std.Usize) (witness_bits word_bits : Slice Std.U8)
    (idx : Std.U32) {A B : Simplicity.Ty} (tm : Simplicity.Term J A B) : Prop :=
      ∀ (cells : Slice Std.U8) (rf wf : Slice bit_machine.Frame)
        (cs : Slice bit_machine.CallStep) (regs : bit_machine.Regs) (rem : Std.U32)
        (s : Simplicity.BitMachine.RunState) (P : Nat)
        (hst : RefinesState cells rf wf regs s),
      regs.stack_len.val = P + 1 →
      ∀ (hP_lt : P < cs.length),
      cs.val[P]'hP_lt = { tag := bit_machine.STEP_GOTO, arg := idx } →
      Simplicity.BitMachine.runStateCells s + Simplicity.StaticAnalysis.extraCells tm ≤
        min (8 * cells.length) U32.max →
      Simplicity.BitMachine.runStateFrames s + Simplicity.StaticAnalysis.extraFrames tm ≤
        min (min rf.length wf.length) U32.max →
      P + maxStack tm ≤ min cs.length U32.max →
      execSteps tm ≤ rem.val →
      Simplicity.BitMachine.exec (Simplicity.BitMachine.translate js env tm) s ≠ .crashed →
      LoopRefinesOutcome profile tys ty_len nodes roots node_len witness_bits word_bits
        cells rf wf cs regs rem s hst P (execSteps tm) (by omega)
        (Simplicity.BitMachine.exec (Simplicity.BitMachine.translate js env tm) s)

private theorem exec_goto {tys tl nodes roots nl wb wdb cells rf wf cs regs idx step}
    (top : step = { tag := bit_machine.STEP_GOTO, arg := idx }) :
    bit_machine.exec_step profile tys tl nodes roots nl wb wdb cells rf wf cs regs step =
      bit_machine.exec_node profile tys tl nodes roots nl wb wdb cells rf wf cs regs idx := by
  rw [top]
  unfold bit_machine.exec_step
  simp

local macro "translate_bounds " cc:ident cf:ident stack:ident fuel:ident nc:ident : tactic =>
  `(tactic| simp only [translate_castTerm, extraCells_castTerm, extraFrames_castTerm, maxStack_castTerm,
    execSteps_castTerm, Simplicity.BitMachine.translate, Simplicity.StaticAnalysis.extraCells,
    Simplicity.StaticAnalysis.extraFrames, maxStack, execSteps] at $cc $cf $stack $fuel $nc ⊢)

local macro "dispatch_node " step:ident lookup:ident op:ident : tactic =>
  `(tactic| (rw [exec_goto $step:term]
             unfold bit_machine.exec_node
             rw [$lookup:term, bind_tc_ok]
             dsimp only
             rw [$op:term]
             bm_dispatch))

section NodeSteps

set_option maxHeartbeats 1800000

variable
    {J : Simplicity.Ty → Simplicity.Ty → Type} {Env : Type}
    {js : Simplicity.JetSem J Env} {env : Env}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    {witness_bits word_bits : Slice Std.U8}

local notation "Simulates" => RefinesGoto profile js env tys ty_len nodes roots node_len witness_bits word_bits

private theorem simulate_cast {A A' B B' : Simplicity.Ty} {idx : Std.U32}
    {hA : A = A'} {hB : B = B'} {t : Simplicity.Term J A B}
    (run : Simulates idx t) : Simulates idx (castTerm hA hB t) := by
  simpa only [RefinesGoto, translate_castTerm, extraCells_castTerm, extraFrames_castTerm,
    maxStack_castTerm, execSteps_castTerm] using run

variable
    (hwf : WfNodeArena js.toJetRoot jetId
      tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    {idxNat : Nat} {hi : idxNat < node_len.val} {idx : Std.U32} {nd : node.Node}
    (hna : bit_machine.node_at nodes node_len idx = ok (.Ok nd))
    (ih : ∀ child : Std.U32, ∀ h : child.val < idxNat,
      RefinesGoto profile js env tys ty_len nodes roots node_len witness_bits word_bits child
        (denote ⟨child.val, h.trans hi⟩))
    {hsrc_lt : nd.src_ty.val < ty_len.val} {htgt_lt : nd.tgt_ty.val < ty_len.val}
    (hsrc_den : tyDenote ⟨nd.src_ty.val, hsrc_lt⟩ = tyDenote (srcIdx ⟨idxNat, hi⟩))
    (htgt_den : tyDenote ⟨nd.tgt_ty.val, htgt_lt⟩ = tyDenote (tgtIdx ⟨idxNat, hi⟩))

/-- A selected branch runs one level deeper, with unchanged cell and
frame counts. Only the temporary read cursor and the call stack change. -/
private theorem branch_of_goto {child : Std.U32} {A B : Simplicity.Ty} {tm : Simplicity.Term J A B}
    {cells : Slice Std.U8} {rf wf : Slice bit_machine.Frame} {cs : Slice bit_machine.CallStep}
    {regs s} {P : Nat} {room : P + 2 ≤ min cs.length U32.max}
    (childRun : Simulates child tm)
    (cellBound : Simplicity.BitMachine.runStateCells s + Simplicity.StaticAnalysis.extraCells tm ≤
      min (8 * cells.length) U32.max)
    (frameBound : Simplicity.BitMachine.runStateFrames s + Simplicity.StaticAnalysis.extraFrames tm ≤
      min (min rf.length wf.length) U32.max)
    (stackBound : P + 1 + maxStack tm ≤ min cs.length U32.max) :
    CaseBranchOk profile tys ty_len nodes roots node_len witness_bits word_bits cells rf wf cs regs s
      room child (Simplicity.BitMachine.translate js env tm) (execSteps tm) := by
  intro rf₁ cs₁ height rem s₁ state readLen stackLen cellsEq framesEq depth fuel top safe
  exact childRun cells rf₁ wf cs₁ _ rem s₁ (P + 1) state depth (by omega) (top (by omega))
    (by rwa [cellsEq]) (by rwa [framesEq, readLen]) (by rwa [stackLen]) fuel safe

include hna

include hwf hsrc_den in
private theorem step_iden (hop : nd.op = node.OP_IDEN) :
    Simulates idx (.iden (A := tyDenote (srcIdx ⟨idxNat, hi⟩))) := by
  intro cells rf wf cs regs rem s P hst hsl hPlt htop_step hcc hcf hcs hfuel hnc
  obtain ⟨iP, hiP⟩ := stack_index regs.stack_len P hsl
  have hstP := hst.with_stack_len iP
  simp only [Simplicity.BitMachine.translate, execSteps] at hfuel hnc ⊢
  obtain ⟨s', hcp_abs⟩ := exec_prim_end (prim_ne_aborted_copy _ s) hnc
  rw [hcp_abs]
  obtain ⟨w, hw, hwv⟩ := ty_width_wf hwf.wf_ty hsrc_lt
  have hweq : w.val = (tyDenote (srcIdx ⟨idxNat, hi⟩)).bitSize := by rw [hwv, hsrc_den]
  obtain ⟨c1, idxW, c, hidxW, hcv, hl1, hcp, hst1, hpr⟩ := copy_refines_exec hstP w (by rw [hweq]; exact hcp_abs)
  exact runPost_of_write_step hst hst1 hidxW hcv hl1 hpr hsl hPlt hfuel hiP
    (by dispatch_node htop_step hna hop; simp [hw, hcp])

private theorem step_unit {A : Simplicity.Ty} (hop : nd.op = node.OP_UNIT) :
    Simulates idx (.unit (A := A)) := by
  intro cells rf wf cs regs rem s P hst hsl hPlt htop_step hcc hcf hcs hfuel hnc
  obtain ⟨iP, hiP⟩ := stack_index regs.stack_len P hsl
  have hstP := hst.with_stack_len iP
  simp only [Simplicity.BitMachine.translate, Simplicity.BitMachine.exec, execSteps] at hfuel ⊢
  have hst_ok : bit_machine.exec_step profile tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hPlt) =
      ok (core.result.Result.Ok (), cells, rf, wf, cs, { regs with stack_len := iP }) := by
    dispatch_node htop_step hna hop
  obtain ⟨rem1, _, hloop⟩ := exec_into_loop_step (res := .Ok ()) hsl hPlt hfuel iP hiP hst_ok
  exact ⟨cells, rf, wf, cs, _, rem1, _,
    { loop_eq := hloop, refines := hstP, clen := rfl, rflen := rfl, wflen := rfl, cslen := rfl,
      ct := rfl, rl := rfl, wl := rfl, sl := hiP, rem_ge := by omega, rem_le := by omega,
      rf_eq := fun _ _ => rfl, wf_old := fun _ _ => rfl,
      wf_top := (frame_with_cursor_self _ hst.active_write.pad_zero).symm,
      cw_ge := Nat.le_refl _, cs_eq := fun _ _ => rfl, pres := fun _ _ _ => rfl }⟩

include hwf ih htgt_den in
private theorem step_inj (hlt : nd.left.val < idxNat) :
    (∀ C, .sum (tyDenote (tgtIdx ⟨nd.left.val, hlt.trans hi⟩)) C = tyDenote (tgtIdx ⟨idxNat, hi⟩) →
      nd.op = node.OP_INJL → Simulates idx (.injl (C := C) (denote ⟨nd.left.val, hlt.trans hi⟩))) ∧
    (∀ B, .sum B (tyDenote (tgtIdx ⟨nd.left.val, hlt.trans hi⟩)) = tyDenote (tgtIdx ⟨idxNat, hi⟩) →
      nd.op = node.OP_INJR → Simulates idx (.injr (B := B) (denote ⟨nd.left.val, hlt.trans hi⟩))) := by
  constructor <;> intro other htgt_c hop
  all_goals
    intro cells rf wf cs regs rem s P hst hsl hPlt htop_step hcc hcf hcs hfuel hnc
    obtain ⟨iP, hiP⟩ := stack_index regs.stack_len P hsl
    have hstP := hst.with_stack_len iP
    translate_bounds hcc hcf hcs hfuel hnc
    have hmpos := maxStack_pos (denote ⟨nd.left.val, Nat.lt_trans hlt hi⟩)
    rw [exec_seq_assoc] at hnc ⊢
    obtain ⟨s₁, hwr, heq1, hnc⟩ := exec_prim_seq (prim_ne_aborted_write _ s) hnc
    rw [heq1]
    obtain ⟨s₂, hsk, heq2, hnc⟩ := exec_prim_seq (prim_ne_aborted_skip _ s₁) hnc
    rw [heq2]
    obtain ⟨pl, pr, hsp, hpl, hpr⟩ := sum_pads_wf hwf.wf_ty htgt_lt (by rw [htgt_den, ← htgt_c])
    obtain ⟨c1, idx1, cur1, hidx1, hcur1, hl1, hwb, hst1, hpr1⟩ := write_bit_refines_exec hstP _ hwr
    first
    | (have hsk' : Simplicity.BitMachine.exec (.skip pl.val) s₁ = .running s₂ := by rw [hpl]; exact hsk
       obtain ⟨idx2, cur2, hidx2, hcur2, hsk_ok, hst2⟩ := skip_refines_exec hst1 pl hsk')
    | (have hsk' : Simplicity.BitMachine.exec (.skip pr.val) s₁ = .running s₂ := by rw [hpr]; exact hsk
       obtain ⟨idx2, cur2, hidx2, hcur2, hsk_ok, hst2⟩ := skip_refines_exec hst1 pr hsk')
    obtain ⟨l1, calls, len, height, hp1, keep, goto⟩ :=
      push_at cs { regs with stack_len := iP } bit_machine.STEP_GOTO nd.left hiP (by omega)
    have h10 : (1#u8 : Std.U8) ≠ 0#u8 := by decide
    simp only [Bool.false_eq_true, ↓reduceIte] at hwb
    obtain ⟨rem1, hrem1v, hloop1⟩ := exec_into_loop_step (res := .Ok ())
      (profile := profile) (tys := tys) (tl := ty_len) (roots := roots) (wb := witness_bits) (wdb := word_bits)
      (cells := cells) (rf := rf) (wf := wf)
      (rem := rem) hsl hPlt (by omega) iP hiP
      (by
        dispatch_node htop_step hna hop
        unfold bit_machine.exec_inj
        simp [hsp, hwb, h10, hsk_ok, hp1]
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
    have hst2' := hst2.with_stack_len l1
    have hres := ih nd.left hlt c1 rf _ calls
      { regs with stack_len := l1 } rem1 s₂ P hst2' height (by omega) goto
      (by rw [← hst2'.cell_top_eq, hst.cell_top_eq, hl1]; exact hcc)
      (by rw [← hst2'.frames_eq, hst.frames_eq, Slice.set_length, Slice.set_length]; exact hcf)
      (by rwa [len]) (by omega) hnc
    dsimp only at hidx1 hidx2 hcur1 hcur2 hpr1
    rw [slice_set_get, if_pos hidx1] at hcur2
    dsimp only at hcur2
    refine LoopRefinesOutcome.prepend_step (cw := cur2) hloop1 hres (by omega) (by omega)
      hl1 rfl (by simp only [Slice.set_length]) len
      rfl rfl rfl (fun _ _ => rfl) ?_ ?_ (by omega) keep ?_
    · intro k hk
      rw [slice_set_get, if_neg (by omega), slice_set_get, if_neg (by omega)]
    · simp only [Slice.set_val_eq, List.getElem_set, hidx2, hidx1, ↓reduceIte]
    · exact fun q _ outside => hpr1 q (by omega)

include ih in
private theorem step_take {B : Simplicity.Ty} (hlt : nd.left.val < idxNat) (hop : nd.op = node.OP_TAKE) :
    Simulates idx (.take (B := B) (denote ⟨nd.left.val, hlt.trans hi⟩)) := by
  intro cells rf wf cs regs rem s P hst hsl hPlt htop_step hcc hcf hcs hfuel hnc
  obtain ⟨iP, hiP⟩ := stack_index regs.stack_len P hsl
  translate_bounds hcc hcf hcs hfuel hnc
  have hmpos := maxStack_pos (denote ⟨nd.left.val, Nat.lt_trans hlt hi⟩)
  obtain ⟨l1, calls, len, height, hp1, keep, goto⟩ :=
    push_at cs { regs with stack_len := iP } bit_machine.STEP_GOTO nd.left hiP (by omega)
  have hstep : bit_machine.exec_step profile tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hPlt) =
      ok (core.result.Result.Ok (), cells, rf, wf,
        calls, { regs with stack_len := l1 }) := by
    dispatch_node htop_step hna hop
    simp [hp1]
  obtain ⟨rem1, hrem1v, hloop1⟩ := exec_into_loop_step (res := .Ok ()) (rem := rem) hsl hPlt (by omega) iP hiP hstep
  have hres := ih nd.left hlt cells rf wf calls { regs with stack_len := l1 }
    rem1 s P (hst.with_stack_len l1) height (by omega) goto hcc hcf (by rwa [len]) (by omega) hnc
  exact LoopRefinesOutcome.prepend_step hloop1 hres (by omega) (by omega)
    rfl rfl rfl len rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (frame_with_cursor_self _ hst.active_write.pad_zero).symm le_rfl
    keep (fun _ _ _ => rfl)

include hwf ih hsrc_den in
private theorem step_drop {A : Simplicity.Ty} (hlt : nd.left.val < idxNat)
    (hsrc_c : .prod A (tyDenote (srcIdx ⟨nd.left.val, hlt.trans hi⟩)) = tyDenote (srcIdx ⟨idxNat, hi⟩))
    (hop : nd.op = node.OP_DROP) :
    Simulates idx (.drop (A := A) (denote ⟨nd.left.val, hlt.trans hi⟩)) := by
  intro cells rf wf cs regs rem s P hst hsl hPlt htop_step hcc hcf hcs hfuel hnc
  obtain ⟨iP, hiP⟩ := stack_index regs.stack_len P hsl
  have hstP := hst.with_stack_len iP
  translate_bounds hcc hcf hcs hfuel hnc
  have hmpos := maxStack_pos (denote ⟨nd.left.val, Nat.lt_trans hlt hi⟩)
  obtain ⟨aIdx, _, ha_lt, _, hsp, hA_eq, _⟩ := ty_split_prod_wf hwf.wf_ty hsrc_lt (by rw [hsrc_den, ← hsrc_c])
  obtain ⟨wA, hwA, hwAv⟩ := ty_width_wf hwf.wf_ty ha_lt
  have hwA_eq : wA.val = A.bitSize := by rw [hwAv, hA_eq]
  obtain ⟨s₁, hfwd_abs, _, _⟩ := exec_prim_seq (prim_ne_aborted_fwd A.bitSize s)
    (by rwa [Simplicity.BitMachine.bump, exec_seq_assoc] at hnc)
  obtain ⟨idxR, cr1, hidxR, hcr1, hfwd, hst1⟩ := fwd_refines_exec hstP wA (by rw [hwA_eq]; exact hfwd_abs)
  obtain ⟨l1, cs1, len1, hl1, hp1, keep1, firstCall⟩ :=
    push_at cs { regs with stack_len := iP } bit_machine.STEP_BACK wA hiP (by omega)
  obtain ⟨l2, cs2, len2, hl2, hp2, keep2, goto⟩ :=
    push_at cs1 { regs with stack_len := l1 } bit_machine.STEP_GOTO nd.left hl1 (by omega)
  have hcs2l := len2.trans len1
  obtain ⟨rem1, hrem1v, hloop1⟩ := exec_into_loop_step (res := .Ok ())
      (profile := profile) (tys := tys) (tl := ty_len) (roots := roots) (wb := witness_bits) (wdb := word_bits)
      (cells := cells) (rf := rf) (wf := wf)
    (rem := rem) hsl hPlt (by omega) iP hiP
    (by
      dispatch_node htop_step hna hop
      unfold bit_machine.exec_drop
      simp [hsp, hwA, hfwd, hp1, hp2]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
  rw [← hwA_eq] at hnc ⊢
  let rf1 := rf.set idxR
    { rf.val[regs.read_len.val - 1]'(read_top_lt hst) with
      cursor := cr1, _pad := 0#u32 }
  refine exec_bump_tail (childSteps := execSteps (denote ⟨nd.left.val, Nat.lt_trans hlt hi⟩))
    hst (hst1.with_stack_len l2) hidxR hcr1 (by omega)
    hcs2l (by omega)
    (fun k hk => (keep2 k (by omega)).trans (keep1 k hk))
    ((keep2 P (by omega)).trans firstCall)
    hrem1v (Nat.le_refl _) hfuel hloop1 (by rw [hwA_eq]; exact hfwd_abs) hnc fun hnc_c =>
    ih nd.left hlt cells rf1 wf cs2
      { regs with stack_len := l2 } rem1 s₁ (P + 1) (hst1.with_stack_len l2)
      hl2 (by omega) goto
      (by rw [← (hst1.with_stack_len l2).cell_top_eq, hst.cell_top_eq]; exact hcc)
      (by rw [← (hst1.with_stack_len l2).frames_eq, hst.frames_eq, Slice.set_length]; exact hcf)
      (by omega) (by omega) hnc_c

include hwf ih in
private theorem step_comp (hs_lt : nd.left.val < idxNat) (ht_lt : nd.right.val < idxNat)
    (mid : tgtIdx ⟨nd.left.val, hs_lt.trans hi⟩ = srcIdx ⟨nd.right.val, ht_lt.trans hi⟩)
    (hop : nd.op = node.OP_COMP) :
    Simulates idx (.comp (denote ⟨nd.left.val, hs_lt.trans hi⟩)
      (castTerm (congrArg tyDenote mid.symm) rfl (denote ⟨nd.right.val, ht_lt.trans hi⟩))) := by
  intro cells rf wf cs regs rem s P hst hsl hPlt htop_step hcc hcf hcs hfuel hnc
  obtain ⟨iP, hiP⟩ := stack_index regs.stack_len P hsl
  have hstP := hst.with_stack_len iP
  translate_bounds hcc hcf hcs hfuel hnc

  -- Allocate the intermediate frame at the width of the left output.
  have hsi := Nat.lt_trans hs_lt hi
  have hti := Nat.lt_trans ht_lt hi
  have hmpos_s := maxStack_pos (denote ⟨nd.left.val, hsi⟩)
  set B := tyDenote (tgtIdx ⟨nd.left.val, hsi⟩)
  have hna_s := node_at_ok (nodes := nodes) (node_len := node_len) (idx := nd.left) hsi hwf.len_le_nodes
  have hes := hwf.entry_wf ⟨nd.left.val, hsi⟩
  dsimp only at hes
  have hB_lt : (nodes.val[nd.left.val]'(by have := hwf.len_le_nodes; somega)).tgt_ty.val < ty_len.val := by
    rw [hes.2.1]
    exact (tgtIdx ⟨nd.left.val, hsi⟩).isLt
  obtain ⟨wB, hwB, hwBv⟩ := ty_width_wf hwf.wf_ty hB_lt
  have hwBeq : wB.val = B.bitSize := by rw [hwBv]; exact congrArg Simplicity.Ty.bitSize (congrArg tyDenote (Fin.ext hes.2.1))
  obtain ⟨idxW, e, lw, hidxW, hev, hlw, hnf, hst1⟩ :=
    new_frame_refines_exec hstP wB (by
      rw [hwBeq]
      dsimp only [B]
      omega) (by omega)
  dsimp only at hidxW hev hlw
  have hlw_le : lw.val ≤ wf.length := by
    have := hst1.write_len_le
    dsimp only at this
    rw [Slice.set_length] at this
    exact this
  obtain ⟨wf1, hwf1, hwf1l, hwf1_top, hwf1_old⟩ :=
    slice_set_exists wf idxW ⟨regs.cell_top, regs.cell_top, e, 0#u32⟩
      regs.write_len.val hidxW (by omega)
  rw [hwf1] at hnf hst1
  simp only [show regs.write_len.val = lw.val - 1 by omega] at hwf1_top
  let rg1 := { regs with cell_top := e, write_len := lw, stack_len := iP }
  obtain ⟨l1, cs1, hcs1l, hl1, hp1, hcs1_o, hcs1_n⟩ :=
    push_at cs rg1 bit_machine.STEP_DROP_FRAME 0#u32 hiP (by omega)
  obtain ⟨l2, cs2, hcs2l, hl2, hp2, hcs2_o, hcs2_n⟩ :=
    push_at cs1 { rg1 with stack_len := l1 } bit_machine.STEP_GOTO nd.right hl1 (by omega)
  obtain ⟨l3, cs3, hcs3l, hl3, hp3, hcs3_o, hcs3_n⟩ :=
    push_at cs2 { rg1 with stack_len := l2 } bit_machine.STEP_MOVE_FRAME 0#u32 hl2 (by omega)
  obtain ⟨l4, cs4, hcs4l, hl4, hp4, hcs4_o, hcs4_n⟩ :=
    push_at cs3 { rg1 with stack_len := l3 } bit_machine.STEP_GOTO nd.left hl3 (by omega)
  have hcs4l' : cs4.length = cs.length := by omega
  have hstep1 : bit_machine.exec_step profile tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hPlt) =
      ok (core.result.Result.Ok (), cells, rf, wf1, cs4, { rg1 with stack_len := l4 }) := by
    dispatch_node htop_step hna hop
    unfold bit_machine.exec_comp
    simp [hna_s, hwB, hnf, hp1, hp2, hp3, hp4, rg1]
  obtain ⟨rem1, hrem1v, hloop1⟩ := exec_into_loop_step (res := .Ok ()) (rem := rem) hsl hPlt (by omega) iP hiP hstep1
  repeat rw [exec_seq_assoc] at hnc ⊢
  obtain ⟨s₁, hnf_abs, heq1, hnc⟩ := exec_prim_seq (prim_ne_aborted_newFrame B.bitSize s) hnc
  rw [heq1]
  have hs1eq : s₁ = ⟨s.inactiveReadFrames, s.activeReadFrame, Simplicity.BitMachine.newWriteFrame B.bitSize,
      s.activeWriteFrame :: s.inactiveWriteFrames⟩ := by simp [Simplicity.BitMachine.exec] at hnf_abs; exact hnf_abs.symm
  have hst1' : RefinesState cells rf wf1 { rg1 with stack_len := l4 } s₁ := by
    rw [hs1eq, ← hwBeq]
    exact hst1.with_stack_len l4

  -- The four pushes schedule the left child, MOVE, the right child, then DROP.
  have keepStack (k : Nat) (hk : k < P) : cs4.val[k]'(by somega) = cs.val[k]'(by somega) := by
    rw [hcs4_o k (by omega), hcs3_o k (by omega), hcs2_o k (by omega), hcs1_o k hk]
  have dropFrame : cs4.val[P]'(by somega) = { tag := bit_machine.STEP_DROP_FRAME, arg := 0#u32 } := by
    rw [hcs4_o P (by omega), hcs3_o P (by omega), hcs2_o P (by omega)]
    exact hcs1_n
  have gotoRight : cs4.val[P + 1]'(by somega) = { tag := bit_machine.STEP_GOTO, arg := nd.right } := by
    rw [hcs4_o (P + 1) (by omega), hcs3_o (P + 1) (by omega)]
    exact hcs2_n
  have moveFrame : cs4.val[P + 2]'(by somega) = { tag := bit_machine.STEP_MOVE_FRAME, arg := 0#u32 } := by
    rw [hcs4_o (P + 2) (by omega)]
    exact hcs3_n

  -- The left child writes into the temporary frame.
  have hres := ih nd.left hs_lt cells rf wf1 cs4 { rg1 with stack_len := l4 } rem1 s₁ (P + 3) hst1'
    (by dsimp only [rg1]; omega) (by omega) hcs4_n
    (by
      rw [← hst1'.cell_top_eq]
      dsimp only [rg1, B]
      rw [hev, hwBeq, hst.cell_top_eq]
      dsimp only [B]
      omega)
    (by
      rw [← hst1'.frames_eq, hwf1l]
      dsimp only [rg1]
      rw [hlw]
      have := hst.frames_eq
      omega)
    (by rw [hcs4l']; omega) (by omega) (fun hc => hnc (by simp [Simplicity.BitMachine.exec, hc]))
  cases hp1_res : Simplicity.BitMachine.exec (Simplicity.BitMachine.translate js env (denote ⟨nd.left.val, hsi⟩)) s₁ with
  | crashed => exact False.elim (hnc (by simp [Simplicity.BitMachine.exec, hp1_res]))
  | aborted =>
    rw [hp1_res] at hres
    rw [show Simplicity.BitMachine.exec (.seq _ _) s₁ = .aborted by simp [Simplicity.BitMachine.exec, hp1_res]]
    exact LoopRefinesOutcome.prepend_abort hloop1 hres
  | running s₂ =>
    rw [hp1_res] at hres
    rw [exec_seq_running hp1_res] at hnc ⊢
    obtain ⟨c2, rf2, wf2, cs2', rg2, rem2, cw_s, h2⟩ := hres

    -- MOVE turns that output into the input of the right child.
    obtain ⟨s₃, hmv_abs, heq2, hnc⟩ := exec_prim_seq (prim_ne_aborted_moveFrame s₂) hnc
    rw [heq2]
    have hP2_lt : P + 2 < cs2'.length := by have := h2.cslen; omega
    obtain ⟨iP2, hiP2⟩ := stack_index rg2.stack_len (P + 2) h2.sl
    have hfr := hst.frames_eq
    have hwp : 1 ≤ regs.write_len.val := by have := hst.write_len_eq; omega
    obtain ⟨idxR, lr, iw, hidxR, hlr, hiw, hmv_ok, hst3⟩ :=
      move_frame_refines_exec (h2.refines.with_stack_len iP2)
        (by
          rw [h2.rflen, h2.rl]
          dsimp only [rg1]
          omega) (by
            rw [h2.rl]
            dsimp only [rg1]
            omega) hmv_abs
    dsimp only at hidxR hlr hiw hmv_ok hst3
    let top := wf2.val[rg2.write_len.val - 1]'(write_top_lt h2.refines)
    obtain ⟨rf3, hrf3, hrf3_len, hrf3_new, old3⟩ :=
      slice_set_exists rf2 idxR { top with cursor := top.start, _pad := 0#u32 }
        regs.read_len.val (by rw [hidxR, h2.rl]) (by rw [h2.rflen]; omega)
    rw [hrf3] at hmv_ok hst3
    have hrf3l := hrf3_len.trans h2.rflen
    dsimp only [top] at hrf3_new
    have hrf3_old := fun k hk => (old3 k hk).trans (h2.rf_eq k hk)
    have hstep2 : bit_machine.exec_step profile tys ty_len nodes roots node_len witness_bits word_bits
        c2 rf2 wf2 cs2' { rg2 with stack_len := iP2 } (cs2'.val[P + 2]'hP2_lt) =
        ok (core.result.Result.Ok (), c2, rf3, wf2, cs2', { rg2 with read_len := lr, write_len := iw, stack_len := iP2 }) := by
      rw [h2.cs_eq (P + 2) (by omega), moveFrame]
      exact exec_step_tag_move hmv_ok
    obtain ⟨rem3, hrem3v, hloop3⟩ := exec_into_loop_step (res := .Ok ()) (rem := rem2) h2.sl hP2_lt
      (by have := h2.rem_ge; omega) iP2 hiP2 hstep2
    let rg3 := { rg2 with read_len := lr, write_len := iw, stack_len := iP2 }
    have hwf2_len : wf2.length = wf.length := by rw [h2.wflen, hwf1l]
    have hres2 := ih nd.right ht_lt c2 rf3 wf2 cs2' rg3 rem3 s₃ (P + 1) hst3
      hiP2 (by have := h2.cslen; omega)
      (by rw [h2.cs_eq (P + 1) (by omega)]; exact gotoRight)
      (by
        rw [← hst3.cell_top_eq]
        dsimp only [rg3]
        rw [h2.ct]
        dsimp only [rg1, B]
        rw [hev, hwBeq, hst.cell_top_eq, h2.clen]
        dsimp only [B]
        omega)
      (by
        rw [← hst3.frames_eq, hrf3l, hwf2_len]
        dsimp only [rg3]
        rw [hlr, hiw, h2.rl, h2.wl]
        dsimp only [rg1]
        rw [hlw]
        omega)
      (by rw [h2.cslen, hcs4l']; omega)
      (by have := h2.rem_ge; omega) (fun hc => hnc (by simp [Simplicity.BitMachine.exec, hc]))
    cases hp2_res : Simplicity.BitMachine.exec (Simplicity.BitMachine.translate js env (denote ⟨nd.right.val, hti⟩)) s₃ with
    | crashed => exact False.elim (hnc (by simp [Simplicity.BitMachine.exec, hp2_res]))
    | aborted =>
      rw [hp2_res] at hres2
      rw [show Simplicity.BitMachine.exec (.seq _ _) s₃ = .aborted by simp [Simplicity.BitMachine.exec, hp2_res]]
      exact LoopRefinesOutcome.prepend_abort (hloop1.trans (h2.loop_eq.trans hloop3)) hres2
    | running s₄ =>
      rw [hp2_res] at hres2
      rw [exec_seq_running hp2_res] at hnc ⊢
      obtain ⟨c4, rf4, wf4, cs4', rg4, rem4, cw_t, h4⟩ := hres2

      -- DROP releases the intermediate input. Recover the boundaries of the original frames.
      obtain ⟨s₅, hdrop_abs⟩ := exec_prim_end (prim_ne_aborted_dropFrame s₄) hnc
      rw [hdrop_abs]
      have hrf4_len : rf4.length = rf.length := by rw [h4.rflen, hrf3l]
      have hwf2_top : wf2.val[rg2.write_len.val - 1]'(write_top_lt h2.refines) =
          { start := regs.cell_top, cursor := cw_s, «end» := e, _pad := 0#u32 } := by
        have h := h2.wf_top
        rw [hwf1_top] at h
        simpa only [h2.wl] using h
      have hrf4_top : rf4.val[rg4.read_len.val - 1]'(read_top_lt h4.refines) =
          { start := regs.cell_top, cursor := regs.cell_top, «end» := e, _pad := 0#u32 } := by
        have h := h4.rf_eq regs.read_len.val (by
          dsimp only [rg3]
          rw [hlr, h2.rl]
          dsimp only [rg1]
          omega)
        rw [hrf3_new, hwf2_top] at h
        have hidx : rg4.read_len.val - 1 = regs.read_len.val := by
          rw [h4.rl]
          dsimp only [rg3]
          rw [hlr, h2.rl]
          dsimp only [rg1]
          omega
        simpa only [hidx] using h
      have hwf2_orig : ∀ j (hj : j < regs.write_len.val),
          wf2.val[j]'(by
            rw [slice_val_length, hwf2_len]
            have := hst.write_len_le
            omega) =
            wf.val[j]'(by have := hst.write_len_le; somega) := fun j hj => by
        rw [h2.wf_old j (by dsimp only [rg1]; omega), hwf1_old j hj]
      have hwl3_eq : rg3.write_len.val = regs.write_len.val := by
        dsimp only [rg3]
        rw [hiw, h2.wl]
        dsimp only [rg1]
        omega
      have hP_lt4 : P < cs4'.length := by
        have := h4.cslen
        have := h2.cslen
        omega
      obtain ⟨iP0, hiP0⟩ := stack_index rg4.stack_len P h4.sl
      obtain ⟨ir, hir, hdrop_ok, hst5⟩ := drop_frame_refines_exec (h4.refines.with_stack_len iP0) hdrop_abs
        (by
          rw [hrf4_top]
          dsimp only
          rw [h4.ct]
          dsimp only [rg3]
          rw [h2.ct])
        (fun j hj => by
          dsimp only at hj ⊢
          rw [hrf4_top]
          have hjo : j < regs.read_len.val := by
            rw [h4.rl] at hj
            dsimp only [rg3] at hj
            rw [hlr, h2.rl] at hj
            dsimp only [rg1] at hj
            omega
          rw [h4.rf_eq j (by
            dsimp only [rg3]
            rw [hlr, h2.rl]
            dsimp only [rg1]
            omega), hrf3_old j hjo]
          exact hst.read_end_le j hjo)
        (fun j hj => by
          dsimp only at hj ⊢
          rw [hrf4_top]
          have hjo : j < regs.write_len.val := by rw [h4.wl] at hj; omega
          by_cases hl : j = regs.write_len.val - 1
          · subst hl
            have h := h4.wf_top
            simp only [hwl3_eq] at h
            rw [hwf2_orig _ (by omega)] at h
            rw [h]
            exact hst.write_end_le _ (by omega)
          · rw [h4.wf_old j (by omega), hwf2_orig j hjo]
            exact hst.write_end_le j hjo)
      have hstep3 : bit_machine.exec_step profile tys ty_len nodes roots node_len witness_bits word_bits
          c4 rf4 wf4 cs4' { rg4 with stack_len := iP0 } (cs4'.val[P]'hP_lt4) =
          ok (core.result.Result.Ok (), c4, rf4, wf4, cs4',
            { rg4 with cell_top := regs.cell_top, read_len := ir, stack_len := iP0 }) := by
        rw [h4.cs_eq P (by omega), h2.cs_eq P (by omega), dropFrame]
        simpa only [hrf4_top] using exec_step_tag_drop hdrop_ok
      obtain ⟨rem5, hrem5v, hloop5⟩ := exec_into_loop_step (res := .Ok ()) (rem := rem4) h4.sl hP_lt4
        (by
          have := h4.rem_ge
          have := h2.rem_ge
          omega) iP0 hiP0 hstep3
      have hw0_eq : wf2.val[rg3.write_len.val - 1]'(by
        rw [slice_val_length, hwf2_len]
        have := hst.write_len_le
        omega) =
          wf.val[regs.write_len.val - 1]'(write_top_lt hst) := by
        simpa only [hwl3_eq] using hwf2_orig (regs.write_len.val - 1) (by omega)

      -- Only the right child can have written into the original output interval.
      refine ⟨c4, rf4, wf4, cs4', { rg4 with cell_top := regs.cell_top, read_len := ir, stack_len := iP0 }, rem5, cw_t,
        { loop_eq := hloop1.trans (h2.loop_eq.trans (hloop3.trans (h4.loop_eq.trans hloop5)))
          refines := by simpa only [hrf4_top] using hst5
          clen := by rw [h4.clen, h2.clen], rflen := hrf4_len
          wflen := by rw [h4.wflen, hwf2_len], cslen := by rw [h4.cslen, h2.cslen, hcs4l']
          ct := rfl
          rl := by
            rw [u32_eq_iff]
            dsimp only
            rw [hir, h4.rl]
            dsimp only [rg3]
            rw [hlr, h2.rl]
            dsimp only [rg1]
            omega
          wl := by
            rw [u32_eq_iff]
            dsimp only
            rw [h4.wl]
            omega
          sl := hiP0
          rem_ge := by
            have := h4.rem_ge
            have := h2.rem_ge
            omega
          rem_le := by
            have := h4.rem_le
            have := h2.rem_le
            omega
          rf_eq := fun k hk => by
            rw [h4.rf_eq k (by
              dsimp only [rg3]
              rw [hlr, h2.rl]
              dsimp only [rg1]
              omega), hrf3_old k hk]
          wf_old := fun k hk => by rw [h4.wf_old k (by omega), hwf2_orig k (by omega)]
          wf_top := by
            have h := h4.wf_top
            rw [hw0_eq] at h
            simpa only [hwl3_eq] using h
          cw_ge := by have h := h4.cw_ge; rwa [hw0_eq] at h
          cs_eq := fun k hk => by rw [h4.cs_eq k (by omega), h2.cs_eq k (by omega), keepStack k hk]
          pres := fun q hq1 hq2 => by
            rw [h4.pres q (by
              dsimp only [rg3]
              rw [h2.ct]
              dsimp only [rg1]
              omega) (by rwa [hw0_eq]),
              h2.pres q (by dsimp only [rg1]; omega)
                (by
                  dsimp only [rg1]
                  rw [hwf1_top]
                  dsimp only
                  omega)] }⟩

include hwf ih hsrc_den in
private theorem step_case (hs_lt : nd.left.val < idxNat) (ht_lt : nd.right.val < idxNat)
    {A B C : Simplicity.Ty}
    (hsrc_c : .prod (.sum A B) C = tyDenote (srcIdx ⟨idxNat, hi⟩))
    (ls : tyDenote (srcIdx ⟨nd.left.val, hs_lt.trans hi⟩) = .prod A C)
    (lt : tgtIdx ⟨nd.left.val, hs_lt.trans hi⟩ = tgtIdx ⟨idxNat, hi⟩)
    (rs : tyDenote (srcIdx ⟨nd.right.val, ht_lt.trans hi⟩) = .prod B C)
    (rt : tgtIdx ⟨nd.right.val, ht_lt.trans hi⟩ = tgtIdx ⟨idxNat, hi⟩)
    (hop : nd.op = node.OP_CASE) :
    Simulates idx (.case
      (castTerm ls (congrArg tyDenote lt) (denote ⟨nd.left.val, hs_lt.trans hi⟩))
      (castTerm rs (congrArg tyDenote rt) (denote ⟨nd.right.val, ht_lt.trans hi⟩))) := by
  intro cells rf wf cs regs rem s P hst hsl hPlt htop_step hcc hcf hcs hfuel hnc
  obtain ⟨iP, hiP⟩ := stack_index regs.stack_len P hsl
  translate_bounds hcc hcf hcs hfuel hnc
  have hsi := Nat.lt_trans hs_lt hi
  have hti := Nat.lt_trans ht_lt hi
  have hmpos_s := maxStack_pos (denote ⟨nd.left.val, hsi⟩)
  refine exec_case_unified hwf.wf_ty hst nd hsrc_lt (by rw [hsrc_den, ← hsrc_c]) hsl hPlt (by omega) iP hiP
    (by dispatch_node htop_step hna hop)
    _ _ hnc
    (fun _ => Or.inr ⟨_, execSteps (denote ⟨nd.left.val, hsi⟩), rfl,
      by rw [Ne, hop, u32_eq_iff, op_case_val, op_assertr_val]; decide,
      by omega, by omega, branch_of_goto (ih nd.left hs_lt) (by omega) (by omega) (by omega)⟩)
    (fun _ => Or.inr ⟨_, execSteps (denote ⟨nd.right.val, hti⟩), rfl,
      by rw [Ne, hop, u32_eq_iff, op_case_val, op_assertl_val]; decide,
      by omega, by omega, branch_of_goto (ih nd.right ht_lt) (by omega) (by omega) (by omega)⟩)

include hwf ih hsrc_den in
private theorem step_assertl (hs_lt : nd.left.val < idxNat)
    {A B C : Simplicity.Ty}
    (hsrc_c : .prod (.sum A B) C = tyDenote (srcIdx ⟨idxNat, hi⟩))
    (ls : tyDenote (srcIdx ⟨nd.left.val, hs_lt.trans hi⟩) = .prod A C)
    (lt : tgtIdx ⟨nd.left.val, hs_lt.trans hi⟩ = tgtIdx ⟨idxNat, hi⟩)
    {cmr : Simplicity.Hash256}
    (hop : nd.op = node.OP_ASSERTL) :
    Simulates idx (.assertl (B := B)
      (castTerm ls (congrArg tyDenote lt) (denote ⟨nd.left.val, hs_lt.trans hi⟩)) cmr) := by
  intro cells rf wf cs regs rem s P hst hsl hPlt htop_step hcc hcf hcs hfuel hnc
  obtain ⟨iP, hiP⟩ := stack_index regs.stack_len P hsl
  translate_bounds hcc hcf hcs hfuel hnc
  have hsi := Nat.lt_trans hs_lt hi
  have hmpos := maxStack_pos (denote ⟨nd.left.val, hsi⟩)
  refine exec_case_unified hwf.wf_ty hst nd hsrc_lt (by rw [hsrc_den, ← hsrc_c]) hsl hPlt (by omega) iP hiP
    (by dispatch_node htop_step hna hop)
    _ _ hnc
    (fun _ => Or.inr ⟨_, execSteps (denote ⟨nd.left.val, hsi⟩), rfl,
      by rw [Ne, hop, u32_eq_iff, op_assertl_val, op_assertr_val]; decide,
      by omega, by omega, branch_of_goto (ih nd.left hs_lt) hcc hcf (by omega)⟩)
    (fun _ => Or.inl ⟨rfl, hop, by omega⟩)

include hwf ih hsrc_den in
private theorem step_assertr (ht_lt : nd.right.val < idxNat)
    {A B C : Simplicity.Ty}
    (hsrc_c : .prod (.sum A B) C = tyDenote (srcIdx ⟨idxNat, hi⟩))
    (rs : tyDenote (srcIdx ⟨nd.right.val, ht_lt.trans hi⟩) = .prod B C)
    (rt : tgtIdx ⟨nd.right.val, ht_lt.trans hi⟩ = tgtIdx ⟨idxNat, hi⟩)
    {cmr : Simplicity.Hash256}
    (hop : nd.op = node.OP_ASSERTR) :
    Simulates idx (.assertr (A := A) cmr
      (castTerm rs (congrArg tyDenote rt) (denote ⟨nd.right.val, ht_lt.trans hi⟩))) := by
  intro cells rf wf cs regs rem s P hst hsl hPlt htop_step hcc hcf hcs hfuel hnc
  obtain ⟨iP, hiP⟩ := stack_index regs.stack_len P hsl
  translate_bounds hcc hcf hcs hfuel hnc
  have hti := Nat.lt_trans ht_lt hi
  have hmpos := maxStack_pos (denote ⟨nd.right.val, hti⟩)
  refine exec_case_unified hwf.wf_ty hst nd hsrc_lt (by rw [hsrc_den, ← hsrc_c]) hsl hPlt (by omega) iP hiP
    (by dispatch_node htop_step hna hop)
    _ _ hnc
    (fun _ => Or.inl ⟨rfl, hop, by omega⟩)
    (fun _ => Or.inr ⟨_, execSteps (denote ⟨nd.right.val, hti⟩), rfl,
      by rw [Ne, hop, u32_eq_iff, op_assertr_val, op_assertl_val]; decide,
      by omega, by omega, branch_of_goto (ih nd.right ht_lt) hcc hcf (by omega)⟩)

include ih in
private theorem step_pair (hs_lt : nd.left.val < idxNat) (ht_lt : nd.right.val < idxNat)
    (ls : srcIdx ⟨nd.left.val, hs_lt.trans hi⟩ = srcIdx ⟨idxNat, hi⟩)
    (rs : srcIdx ⟨nd.right.val, ht_lt.trans hi⟩ = srcIdx ⟨idxNat, hi⟩)
    (hop : nd.op = node.OP_PAIR) :
    Simulates idx (.pair (castTerm (congrArg tyDenote ls) rfl (denote ⟨nd.left.val, hs_lt.trans hi⟩))
      (castTerm (congrArg tyDenote rs) rfl (denote ⟨nd.right.val, ht_lt.trans hi⟩))) := by
  intro cells rf wf cs regs rem s P hst hsl hPlt htop_step hcc hcf hcs hfuel hnc
  obtain ⟨iP, hiP⟩ := stack_index regs.stack_len P hsl
  translate_bounds hcc hcf hcs hfuel hnc
  have hsi := Nat.lt_trans hs_lt hi
  have hti := Nat.lt_trans ht_lt hi
  have hmpos_s := maxStack_pos (denote ⟨nd.left.val, hsi⟩)
  obtain ⟨l1, cs1, len1, hl1, hp1, keep1, firstCall⟩ :=
    push_at cs { regs with stack_len := iP } bit_machine.STEP_GOTO nd.right hiP (by omega)
  obtain ⟨l2, cs2, len2, hl2, hp2, keep2, goto⟩ :=
    push_at cs1 { regs with stack_len := l1 } bit_machine.STEP_GOTO nd.left hl1 (by omega)
  have hcs2l := len2.trans len1
  have hstep : bit_machine.exec_step profile tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hPlt) =
      ok (core.result.Result.Ok (), cells, rf, wf, cs2, { regs with stack_len := l2 }) := by
    dispatch_node htop_step hna hop
    simp [hp1, hp2]
  obtain ⟨rem1, hrem1v, hloop1⟩ := exec_into_loop_step (res := .Ok ()) (rem := rem) hsl hPlt (by omega) iP hiP hstep
  have hres := ih nd.left hs_lt cells rf wf cs2 { regs with stack_len := l2 } rem1 s (P + 1)
    (hst.with_stack_len l2) hl2 (by omega) goto (by omega) (by omega) (by omega) (by omega)
    (fun hc => hnc (by simp [Simplicity.BitMachine.exec, hc]))
  cases hp1_res : Simplicity.BitMachine.exec (Simplicity.BitMachine.translate js env (denote ⟨nd.left.val, hsi⟩)) s with
  | crashed => exact False.elim (hnc (by simp [Simplicity.BitMachine.exec, hp1_res]))
  | aborted =>
    rw [hp1_res] at hres
    rw [show Simplicity.BitMachine.exec (.seq _ _) s = .aborted by simp [Simplicity.BitMachine.exec, hp1_res]]
    exact LoopRefinesOutcome.prepend_abort hloop1 hres
  | running s₁ =>
    rw [hp1_res] at hres
    rw [exec_seq_running hp1_res] at hnc ⊢
    obtain ⟨c1, rf1, wf1, cs_s, rg_s, rem_s, cw1, h1⟩ := hres
    have hres2 := ih nd.right ht_lt c1 rf1 wf1 cs_s rg_s rem_s s₁ P h1.refines h1.sl
      (by have := h1.cslen; omega)
      ((h1.cs_eq P (by omega)).trans ((keep2 P (by omega)).trans firstCall))
      (by rw [← h1.refines.cell_top_eq, h1.ct, hst.cell_top_eq, h1.clen]; omega)
      (by rw [← h1.refines.frames_eq, h1.rl, h1.wl, hst.frames_eq, h1.rflen, h1.wflen]; omega)
      (by rw [h1.cslen, hcs2l]; omega)
      (by have := h1.rem_ge; omega) hnc
    have lower := h1.rem_ge
    have upper := h1.rem_le
    refine LoopRefinesOutcome.prepend_step (hloop1.trans h1.loop_eq) hres2 (by omega) (by omega)
      h1.clen h1.rflen h1.wflen (h1.cslen.trans hcs2l) h1.ct h1.rl h1.wl
      h1.rf_eq h1.wf_old h1.wf_top h1.cw_ge ?_ h1.pres
    intro k hk
    exact (h1.cs_eq k (by omega)).trans ((keep2 k (by omega)).trans (keep1 k hk))

include hwf ih hsrc_den in
private theorem step_disconnect (hs_lt : nd.left.val < idxNat) (ht_lt : nd.right.val < idxNat)
    {B C D : Simplicity.Ty}
    (hsSrc : tyDenote (srcIdx ⟨nd.left.val, hs_lt.trans hi⟩) = .prod (.word 8) (tyDenote (srcIdx ⟨idxNat, hi⟩)))
    (hsTgt : tyDenote (tgtIdx ⟨nd.left.val, hs_lt.trans hi⟩) = .prod B C)
    (htSrc : tyDenote (srcIdx ⟨nd.right.val, ht_lt.trans hi⟩) = C)
    (htTgt : tyDenote (tgtIdx ⟨nd.right.val, ht_lt.trans hi⟩) = D)
    (hop : nd.op = node.OP_DISCONNECT) :
    Simulates idx (.disconnect (castTerm hsSrc hsTgt (denote ⟨nd.left.val, hs_lt.trans hi⟩))
      (castTerm htSrc htTgt (denote ⟨nd.right.val, ht_lt.trans hi⟩))) := by
  intro cells rf wf cs regs rem s P hst hsl hPlt htop_step hcc hcf hcs hfuel hnc
  obtain ⟨iP, hiP⟩ := stack_index regs.stack_len P hsl
  simp only [extraCells_castTerm, Simplicity.StaticAnalysis.extraCells] at hcc
  simp only [extraFrames_castTerm, Simplicity.StaticAnalysis.extraFrames] at hcf
  simp only [maxStack_castTerm, maxStack] at hcs
  simp only [execSteps_castTerm, execSteps] at hfuel
  simp only [translate_castTerm, execSteps_castTerm, Simplicity.BitMachine.translate, execSteps, cmr_castTerm] at hnc ⊢
  set A := tyDenote (srcIdx ⟨idxNat, hi⟩)
  rw [show (Simplicity.Ty.prod (.word 8) A).bitSize + (Simplicity.Ty.prod B C).bitSize =
      256 + A.bitSize + (B.bitSize + C.bitSize) by
    simp only [Simplicity.Ty.bitSize, Simplicity.Ty.word_bitSize]] at hcc
  have hsi := Nat.lt_trans hs_lt hi
  have hti := Nat.lt_trans ht_lt hi
  have hmpos_s := maxStack_pos (denote ⟨nd.left.val, hsi⟩)
  set cmrCells := Simplicity.BitMachine.encode
    ((Simplicity.Ty.wordEquiv 8).invFun (Simplicity.Merkle.cmr js.toJetRoot (denote ⟨nd.right.val, hti⟩)).toBitVec)
  rw [exec_disconnect_peel] at hnc ⊢
  -- Peel 5 abstract setup steps
  obtain ⟨s₁, he1, heq1, hnc⟩ := exec_prim_seq (prim_ne_aborted_newFrame _ s) hnc
  rw [heq1]
  obtain ⟨s₂, he2, heq2, hnc⟩ := exec_prim_seq (prim_ne_aborted_writeCells _ s₁) hnc
  rw [heq2]
  obtain ⟨s₃, he3, heq3, hnc⟩ := exec_prim_seq (prim_ne_aborted_copy _ s₂) hnc
  rw [heq3]
  obtain ⟨s₄, he4, heq4, hnc⟩ := exec_prim_seq (prim_ne_aborted_moveFrame s₃) hnc
  rw [heq4]
  obtain ⟨s₅, he5, heq5, hnc⟩ := exec_prim_seq (prim_ne_aborted_newFrame _ s₄) hnc
  rw [heq5]
  -- Concrete setup (`exec_disconnect`)
  have hna_s := node_at_ok (nodes := nodes) (node_len := node_len) (idx := nd.left) hsi hwf.len_le_nodes
  have hes := hwf.entry_wf ⟨nd.left.val, hsi⟩
  have het := hwf.entry_wf ⟨nd.right.val, hti⟩
  dsimp only at hes het
  set ns := nodes.val[nd.left.val]'(Nat.lt_of_lt_of_le hsi hwf.len_le_nodes)
  have ht_cast : (UScalar.cast .Usize nd.right).val = nd.right.val := U32.cast_Usize_val_eq _
  have ht_rlt : nd.right.val < roots.length := Nat.lt_of_lt_of_le hti hwf.len_le_roots
  have hns_src_lt : ns.src_ty.val < ty_len.val := by rw [hes.1]; exact (srcIdx ⟨nd.left.val, hsi⟩).isLt
  have hns_tgt_lt : ns.tgt_ty.val < ty_len.val := by rw [hes.2.1]; exact (tgtIdx ⟨nd.left.val, hsi⟩).isLt
  obtain ⟨w_in, hw_in, hwinv⟩ := ty_width_wf hwf.wf_ty hns_src_lt
  obtain ⟨w1, hw1, hw1v⟩ := ty_width_wf hwf.wf_ty hsrc_lt
  have hns_tgt_eq : tyDenote ⟨ns.tgt_ty.val, hns_tgt_lt⟩ = .prod B C := by
    exact (congrArg tyDenote (Fin.ext hes.2.1)).trans hsTgt
  obtain ⟨bIdx, _, hb_lt, _, hsp_bc, hB_eq, _⟩ := ty_split_prod_wf hwf.wf_ty hns_tgt_lt hns_tgt_eq
  obtain ⟨w2, hw2, hw2v⟩ := ty_width_wf hwf.wf_ty hns_tgt_lt
  obtain ⟨w3, hw3, hw3v⟩ := ty_width_wf hwf.wf_ty hb_lt
  have hwin_eq : w_in.val = 256 + A.bitSize := by
    rw [hwinv, show tyDenote ⟨ns.src_ty.val, hns_src_lt⟩ = .prod (.word 8) A from
      (congrArg tyDenote (Fin.ext hes.1)).trans hsSrc]
    simp [Simplicity.Ty.bitSize, Simplicity.Ty.word_bitSize]
  have hw1_eq : w1.val = A.bitSize := by rw [hw1v, hsrc_den]
  have hw2_eq : w2.val = B.bitSize + C.bitSize := by rw [hw2v, hns_tgt_eq]; rfl
  have hw3_eq : w3.val = B.bitSize := by rw [hw3v, hB_eq]
  obtain ⟨c2, rf1, wf4, cs6, e1, e2, lr1, lw2, l6, rem1, hrf1l, hwf4l, hcs6l', hcl2,
    he1v, he2v, hlr1, hlw2, hl6, hrem1v, ⟨hloop1, hst5⟩,
    hrf1_new, hrf1_old, hwf4_new, hwf4_old, hcs6_old, hcs6_0, hcs6_1, hcs6_2, hcs6_3, hcs6_4, hcs6_5, hpr_setup⟩ :=
    exec_disconnect_setup (profile := profile) (witness_bits := witness_bits) (word_bits := word_bits)
      (rem := rem) hst hsl hPlt iP hiP nd ns bIdx _ w_in w1 w2 w3 A.bitSize B.bitSize C.bitSize cmrCells
      hti ht_rlt hna_s hw_in hw1 hsp_bc hw2 hw3 hwin_eq hw1_eq hw2_eq hw3_eq
      (Simplicity.BitMachine.encode_word_length 8 _)
      (hash256_bytes_match_encode _ _ het.2.2.2.2.2.1)
      (by dispatch_node htop_step hna hop)
      he1 he2 he3 he4 he5 (by omega) (by omega) (by omega) (by omega)
  exact exec_disconnect_tail hst hcl2 hrf1l hwf4l hcs6l' he1v he2v hlr1 hlw2 hl6 hrem1v hw3_eq
    (by omega) (by omega) hfuel hloop1 hst5 hrf1_new hrf1_old hwf4_new hwf4_old
    hcs6_old hcs6_0 hcs6_1 hcs6_2 hcs6_3 hcs6_4 hpr_setup hnc
    (fun hnc1 => ih nd.left hs_lt c2 rf1 wf4 cs6
      { regs with cell_top := e2, read_len := lr1, write_len := lw2, stack_len := l6 } rem1 s₅ (P + 5) hst5
      (by dsimp only; omega) (by omega) hcs6_5
      (by
        rw [← hst5.cell_top_eq]
        dsimp only
        rw [he2v, he1v, hst.cell_top_eq, hcl2]
        omega)
      (by
        rw [← hst5.frames_eq, hrf1l, hwf4l]
        dsimp only
        rw [hlr1, hlw2]
        have := hst.frames_eq
        omega)
      (by rw [hcs6l']; omega) (by omega) hnc1)
    (fun c_cf rf_cf wf_cf cs_s rg_cf rem_cf s₉ hst9 hclc hrfc hwfc hcsc hct hrl hwl hsl_c hcs2 hrem_c hnc2 =>
      ih nd.right ht_lt c_cf rf_cf wf_cf cs_s rg_cf rem_cf s₉ (P + 2) hst9
        hsl_c (by omega) (hcs2 (by omega))
        (by rw [← hst9.cell_top_eq, hct, he2v, he1v, hst.cell_top_eq, hclc]; omega)
        (by
          rw [← hst9.frames_eq, hrfc, hwfc, hrl, hwl]
          have := hst.frames_eq
          omega)
        (by rw [hcsc]; omega) hrem_c hnc2)

include hwf htgt_den in
private theorem step_witness {A : Simplicity.Ty} (b : (tyDenote (tgtIdx ⟨idxNat, hi⟩)).Sem)
    (hop : nd.op = node.OP_WITNESS)
    (payload : nd.right.val = (tyDenote (tgtIdx ⟨idxNat, hi⟩)).bitSize ∧
      nd.left.val + nd.right.val ≤ 8 * witness_bits.length ∧ nd.left.val + nd.right.val ≤ U32.max ∧
      CellsMatch witness_bits nd.left.val (Simplicity.BitMachine.encode b)) :
    Simulates idx (.witness (A := A) b) := by
  intro cells rf wf cs regs rem s P hst hsl hPlt htop_step hcc hcf hcs hfuel hnc
  obtain ⟨iP, hiP⟩ := stack_index regs.stack_len P hsl
  have hstP := hst.with_stack_len iP
  simp only [Simplicity.BitMachine.translate, execSteps] at hfuel hnc ⊢
  obtain ⟨hnd_r, hwb_len, hwb_u32, hwb_match⟩ := payload
  obtain ⟨w, hw, hwv⟩ := ty_width_wf hwf.wf_ty htgt_lt
  have hweq : w.val = (tyDenote (tgtIdx ⟨idxNat, hi⟩)).bitSize := by rw [hwv, htgt_den]
  have hnr : nd.right = w := (u32_eq_iff _ _).mpr (by change nd.right.val = _ at hnd_r; omega)
  obtain ⟨s', hwr_abs⟩ := exec_prim_end (prim_ne_aborted_writeCells _ s) hnc
  rw [hwr_abs]
  obtain ⟨c1, idxW, c, hidxW, hcv, hl1, hwb, hst1, hpr⟩ :=
    write_buf_refines_exec hstP witness_bits nd.left w (Simplicity.BitMachine.encode b)
      (by rw [Simplicity.BitMachine.encode_length, hweq]) (by rw [← hnr]; exact hwb_len)
      (by rw [← hnr]; exact hwb_u32) hwb_match hwr_abs
  exact runPost_of_write_step hst hst1 hidxW hcv hl1 hpr hsl hPlt hfuel hiP
    (by dispatch_node htop_step hna hop; simp [hw, hnr, hwb])

private theorem step_fail {A B : Simplicity.Ty} {h₁ h₂ : Simplicity.Hash256} (hop : nd.op = node.OP_FAIL) :
    Simulates idx (.fail (A := A) (B := B) h₁ h₂) := by
  intro cells rf wf cs regs rem s P hst hsl hPlt htop_step hcc hcf hcs hfuel hnc
  obtain ⟨iP, hiP⟩ := stack_index regs.stack_len P hsl
  simp only [Simplicity.BitMachine.translate, Simplicity.BitMachine.exec, execSteps] at hfuel ⊢
  have hstep : bit_machine.exec_step profile tys ty_len nodes roots node_len witness_bits word_bits
      cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hPlt) =
      ok (core.result.Result.Err bit_machine.ExecError.FailNode, cells, rf, wf, cs, { regs with stack_len := iP }) := by
    dispatch_node htop_step hna hop
  exact ⟨cells, rf, wf, cs, { regs with stack_len := iP }, bit_machine.ExecError.FailNode,
    exec_into_loop_step_err hsl hPlt hfuel iP hiP hstep, Or.inr (Or.inl rfl)⟩

include hwf htgt_den in
private theorem step_word (wval : BitVec (2 ^ nd.aux0.val))
    (htgt_c : .word nd.aux0.val = tyDenote (tgtIdx ⟨idxNat, hi⟩)) (hop : nd.op = node.OP_WORD)
    (payload : nd.left.val + 2 ^ nd.aux0.val ≤ 8 * word_bits.length ∧ nd.left.val + 2 ^ nd.aux0.val ≤ U32.max ∧
      CellsMatch word_bits nd.left.val (Simplicity.BitMachine.encode ((Simplicity.Ty.wordEquiv nd.aux0.val).invFun wval))) :
    Simulates idx (.word nd.aux0.val wval) := by
  intro cells rf wf cs regs rem s P hst hsl hPlt htop_step hcc hcf hcs hfuel hnc
  obtain ⟨iP, hiP⟩ := stack_index regs.stack_len P hsl
  have hstP := hst.with_stack_len iP
  simp only [Simplicity.BitMachine.translate, execSteps] at hfuel hnc ⊢
  obtain ⟨hwb_len, hwb_u32, hwb_match⟩ := payload
  obtain ⟨w, hw, hwv⟩ := ty_width_wf hwf.wf_ty htgt_lt
  have hweq : w.val = 2 ^ nd.aux0.val := by rw [hwv, htgt_den, ← htgt_c, Simplicity.Ty.word_bitSize]
  obtain ⟨s', hwr_abs⟩ := exec_prim_end (prim_ne_aborted_writeCells _ s) hnc
  rw [hwr_abs]
  obtain ⟨c1, idxW, c, hidxW, hcv, hl1, hwb, hst1, hpr⟩ :=
    write_buf_refines_exec hstP word_bits nd.left w
      (Simplicity.BitMachine.encode ((Simplicity.Ty.wordEquiv nd.aux0.val).invFun wval))
      (by rw [Simplicity.BitMachine.encode_word_length, hweq]) (by change nd.left.val + 2 ^ nd.aux0.val ≤ _ at hwb_len; omega)
      (by change nd.left.val + 2 ^ nd.aux0.val ≤ _ at hwb_u32; omega) hwb_match hwr_abs
  exact runPost_of_write_step hst hst1 hidxW hcv hl1 hpr hsl hPlt hfuel hiP
    (by dispatch_node htop_step hna hop; simp [hw, hwb])

include hwf hsrc_den htgt_den in
private theorem step_jet (hjets : JetCompatible profile js env jetId)
    (j : J (tyDenote (srcIdx ⟨idxNat, hi⟩)) (tyDenote (tgtIdx ⟨idxNat, hi⟩)))
    (hop : nd.op = node.OP_JET) (haux : nd.aux0 = jetId j) :
    Simulates idx (.jet j) := by
  intro cells rf wf cs regs rem s P hst hsl hPlt htop_step hcc hcf hcs hfuel hnc
  obtain ⟨iP, hiP⟩ := stack_index regs.stack_len P hsl
  have hstP := hst.with_stack_len iP
  simp only [execSteps] at hfuel ⊢
  have hr_pos : 1 ≤ regs.read_len.val := by have := hst.read_len_eq; omega
  have hw_pos : 1 ≤ regs.write_len.val := by have := hst.write_len_eq; omega
  let r := rf.val[regs.read_len.val - 1]'(by have := hst.read_len_le; somega)
  let w := wf.val[regs.write_len.val - 1]'(write_top_lt hst)
  have hr_m : ReadFrameMatches cells r s.activeReadFrame := hst.active_read
  have hw_m : WriteFrameMatches cells w s.activeWriteFrame := hst.active_write
  have htop_r : bit_machine.top rf regs.read_len = ok (core.result.Result.Ok r) := top_ok hr_pos hst.read_len_le
  have htop_w : bit_machine.top wf regs.write_len = ok (core.result.Result.Ok w) := top_ok hw_pos hst.write_len_le
  simp only [Simplicity.BitMachine.translate, Simplicity.BitMachine.exec] at hnc ⊢
  split at hnc
  swap
  · exact False.elim (hnc rfl)
  rename_i hcond
  rw [if_pos hcond]
  rcases hcond with ⟨hrn, hwe⟩
  cases hdec : Simplicity.BitMachine.decode _ (s.activeReadFrame.nextData.take _) with
  | none =>
    simp only [hdec] at hnc
    exact False.elim (hnc rfl)
  | some a =>
    simp only [hdec] at hnc ⊢
    obtain ⟨n, hn, hnv⟩ := hjets.in_bits j
    obtain ⟨n1, hn1, hn1v⟩ := hjets.out_bits j
    obtain ⟨wIn, hwIn, hwInv⟩ := ty_width_wf hwf.wf_ty hsrc_lt
    obtain ⟨wOut, hwOut, hwOutv⟩ := ty_width_wf hwf.wf_ty htgt_lt
    have hwIneq : wIn = n := (u32_eq_iff _ _).mpr (by rw [hwInv, hsrc_den, hnv])
    have hwOuteq : wOut = n1 := (u32_eq_iff _ _).mpr (by rw [hwOutv, htgt_den, hn1v])
    obtain ⟨r6, hr6, hr6s⟩ := advance_spec r n
    rw [if_pos (by have := hr_m.end_eq; omega)] at hr6s
    obtain ⟨_, rfl, _⟩ := hr6s
    obtain ⟨r7, hr7, hr7s⟩ := advance_spec w n1
    rw [if_pos (by have := hw_m.end_eq; omega)] at hr7s
    obtain ⟨c, rfl, hcv⟩ := hr7s
    have hrb : r.cursor.val + (tyDenote (srcIdx ⟨idxNat, hi⟩)).bitSize ≤ min (8 * cells.length) U32.max := by
      have hre : r.«end».val ≤ regs.cell_top.val := hst.read_end_le _ (by omega)
      have := hst.cell_top_le
      have := u32_val_le_max r.«end»
      have := hr_m.end_eq
      omega
    have hwb : w.cursor.val + (tyDenote (tgtIdx ⟨idxNat, hi⟩)).bitSize ≤ min (8 * cells.length) U32.max := by
      have hwe' : w.«end».val ≤ regs.cell_top.val := hst.write_end_le _ (by omega)
      have := hst.cell_top_le
      have := u32_val_le_max w.«end»
      have := hw_m.end_eq
      omega
    obtain ⟨resJ, c1, hrunJ, hpostJ⟩ := hjets.exec j cells r.cursor w.cursor a hrb hwb ((hr_m.cells_next.take _).of_decode hdec)
    cases hsem : js.sem j env a with
    | none =>
      simp only [hsem] at hpostJ ⊢
      rcases hpostJ with ⟨rfl, hc1⟩
      rw [hc1] at hrunJ
      have hjet : bit_machine.exec_jet profile tys ty_len nd cells rf wf { regs with stack_len := iP } =
          ok (core.result.Result.Err bit_machine.ExecError.JetFailed, cells, wf) := by
        unfold bit_machine.exec_jet
        rw [haux]
        simp [hn, hn1, hwIn, hwOut, hwIneq, hwOuteq, htop_r, htop_w, hr6, hr7, hrunJ, bit_machine.jet_error]
      have hstep : bit_machine.exec_step profile tys ty_len nodes roots node_len witness_bits word_bits
          cells rf wf cs { regs with stack_len := iP } (cs.val[P]'hPlt) =
          ok (core.result.Result.Err bit_machine.ExecError.JetFailed, cells, rf, wf, cs, { regs with stack_len := iP }) := by
        dispatch_node htop_step hna hop
        simp [hjet]
      exact ⟨cells, rf, wf, cs, { regs with stack_len := iP }, bit_machine.ExecError.JetFailed,
        exec_into_loop_step_err hsl hPlt hfuel iP hiP hstep, Or.inr (Or.inr rfl)⟩
    | some b =>
      simp only [hsem] at hpostJ ⊢
      obtain ⟨⟨nRet, rfl, _⟩, hcl1, hcm1, hpr1⟩ := hpostJ
      have hencl : (Simplicity.BitMachine.encode b).length = (tyDenote (tgtIdx ⟨idxNat, hi⟩)).bitSize :=
        Simplicity.BitMachine.encode_length b
      rw [if_pos hencl]
      obtain ⟨idxW, hidxW, hset⟩ := set_top_ok (frames := wf) { w with cursor := c, _pad := 0#u32 } hw_pos hst.write_len_le
      have hjet : bit_machine.exec_jet profile tys ty_len nd cells rf wf { regs with stack_len := iP } =
          ok (core.result.Result.Ok (), c1, wf.set idxW { w with cursor := c, _pad := 0#u32 }) := by
        unfold bit_machine.exec_jet
        rw [haux]
        simp [hn, hn1, hwIn, hwOut, hwIneq, hwOuteq, htop_r, htop_w, hr6, hr7, hrunJ, with_cursor_eq, hset]
      have hst1 := hstP.advance_write (Simplicity.BitMachine.encode b) (by omega) hcl1 c idxW hidxW
        (by change c.val = w.cursor.val + (Simplicity.BitMachine.encode b).length; omega) hcm1
        (fun q hq => hpr1 q (by change ¬ (w.cursor.val ≤ q ∧ q < w.cursor.val + (Simplicity.BitMachine.encode b).length) at hq; omega))
      exact runPost_of_write_step hst (by simpa only [hencl] using hst1) hidxW (by omega) hcl1
        (fun q hq => hpr1 q (by change ¬ (w.cursor.val ≤ q ∧ q < w.cursor.val + _) at hq; omega))
        hsl hPlt hfuel hiP
        (by
          dispatch_node htop_step hna hop
          dsimp only [w] at hjet
          simp [hjet])

end NodeSteps

/-- Strong induction supplies the simulation for all earlier arena rows.
Each opcode then discharges its own resource and execution obligations. -/
private theorem exec_into_loop_goto_refines_translate
    {J : Simplicity.Ty → Simplicity.Ty → Type} {Env : Type}
    {js : Simplicity.JetSem J Env} {env : Env}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    (hjets : JetCompatible profile js env jetId)
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena js.toJetRoot jetId
      tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    {witness_bits word_bits : Slice Std.U8}
    (hpay : PayloadsWf tyDenote nodes node_len.val srcIdx tgtIdx denote witness_bits word_bits) :
    ∀ (idxNat : Nat) (hi : idxNat < node_len.val) (idx : Std.U32), idx.val = idxNat →
      RefinesGoto profile js env tys ty_len nodes roots node_len witness_bits word_bits idx (denote ⟨idxNat, hi⟩) := by
  intro idxNat
  induction idxNat using Nat.strongRecOn with
  | ind idxNat earlier =>
    intro hi idx hidx_eq
    have ih := fun child : Std.U32 => fun h : child.val < idxNat =>
      earlier child.val h (h.trans hi) child rfl
    rcases hwf.entry_wf ⟨idxNat, hi⟩ with ⟨hsrc_ty, htgt_ty, _, _, hop_wf, _, _, _, _⟩
    set nd := nodes.val[idxNat]'(Nat.lt_of_lt_of_le hi hwf.len_le_nodes)
    have hna : bit_machine.node_at nodes node_len idx = ok (core.result.Result.Ok nd) := by
      rw [node_at_ok (by omega) hwf.len_le_nodes]
      congr 2
      simp only [nd, hidx_eq]
    have hsrc_lt : nd.src_ty.val < ty_len.val := by rw [hsrc_ty]; exact (srcIdx ⟨idxNat, hi⟩).isLt
    have htgt_lt : nd.tgt_ty.val < ty_len.val := by rw [htgt_ty]; exact (tgtIdx ⟨idxNat, hi⟩).isLt
    have hsrc_den : tyDenote ⟨nd.src_ty.val, hsrc_lt⟩ = tyDenote (srcIdx ⟨idxNat, hi⟩) := by congr 1; exact Fin.ext hsrc_ty
    have htgt_den : tyDenote ⟨nd.tgt_ty.val, htgt_lt⟩ = tyDenote (tgtIdx ⟨idxNat, hi⟩) := by congr 1; exact Fin.ext htgt_ty
    generalize htm_eq : denote ⟨idxNat, hi⟩ = tm at hop_wf ⊢
    cases hop_wf with
    | iden _ op _ _ _ => exact simulate_cast (step_iden hwf hna hsrc_den op)
    | unit _ op _ _ _ => exact simulate_cast (step_unit hna op)
    | injl h C _ tgt op _ _ => exact simulate_cast ((step_inj hwf hna ih htgt_den h).1 C tgt op)
    | injr h B _ tgt op _ _ => exact simulate_cast ((step_inj hwf hna ih htgt_den h).2 B tgt op)
    | take h _ _ _ op _ _ => exact simulate_cast (step_take (hi := hi) hna ih h op)
    | drop h _ src _ op _ _ => exact simulate_cast (step_drop hwf hna ih hsrc_den h src op)
    | comp l r _ mid _ op _ => exact simulate_cast (step_comp (hi := hi) hwf hna ih l r mid op)
    | case l r _ _ _ src ls rs lt rt op _ =>
      exact simulate_cast (step_case hwf hna ih hsrc_den l r src ls lt rs rt op)
    | assertl l _ _ _ _ src ls lt op _ _ =>
      exact simulate_cast (step_assertl hwf hna ih hsrc_den l src ls lt op)
    | assertr r _ _ _ _ src rs rt op _ _ =>
      exact simulate_cast (step_assertr hwf hna ih hsrc_den r src rs rt op)
    | pair l r ls rs _ op _ => exact simulate_cast (step_pair (hi := hi) hna ih l r ls rs op)
    | disconnect l r _ _ _ ls lt rs rt _ op _ =>
      exact simulate_cast (step_disconnect hwf hna ih hsrc_den l r ls lt rs rt op)
    | witness b op _ =>
      have payload := hpay.witness_wf ⟨idxNat, hi⟩ (hi.trans_le hwf.len_le_nodes) b op htm_eq
      exact step_witness hwf hna htgt_den b op payload
    | fail _ _ op _ _ _ => exact step_fail hna op
    | word v _ src tgt op _ =>
      have payload := hpay.word_wf ⟨idxNat, hi⟩ (hi.trans_le hwf.len_le_nodes) nd.aux0.val v src tgt op htm_eq
      exact simulate_cast (step_word hwf hna htgt_den v tgt op payload)
    | jet j op _ _ aux => exact step_jet hwf hna hsrc_den htgt_den hjets j op aux

/-! ### Headline end-to-end refinement, bounds composition, and non-vacuity -/

-- Expand the common conclusion at each theorem so callers retain the
-- existential and match directly, including the equations on all buffers.
local macro "run_result " run:term:max value:term:max src:term:max tgt:term:max
    cells:ident read_frames:ident write_frames:ident call_stack:ident : term =>
  `(∃ res cells' rf' wf' cs', $run = ok (res, cells', rf', wf', cs') ∧
      match ($value) with
      | some b =>
          ∃ outFrame,
            res = core.result.Result.Ok outFrame ∧
            outFrame.start.val = ($src).bitSize ∧
            outFrame.cursor.val = ($src).bitSize + ($tgt).bitSize ∧
            outFrame.«end».val = ($src).bitSize + ($tgt).bitSize ∧
            outFrame._pad = 0#u32 ∧
            cells'.length = ($cells).length ∧
            rf'.length = ($read_frames).length ∧
            wf'.length = ($write_frames).length ∧
            cs'.length = ($call_stack).length ∧
            CellsMatch cells' ($src).bitSize (Simplicity.BitMachine.encode b) ∧
            (∀ q, q < ($src).bitSize →
              bitAt cells' q = bitAt $cells q)
      | none =>
          res = core.result.Result.Err bit_machine.ExecError.AssertFailed ∨
          res = core.result.Result.Err bit_machine.ExecError.FailNode ∨
          res = core.result.Result.Err bit_machine.ExecError.JetFailed)

theorem exec_into_refines_eval
    {J : Simplicity.Ty → Simplicity.Ty → Type} {Env : Type}
    {js : Simplicity.JetSem J Env} {env : Env}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    (hjets : JetCompatible profile js env jetId)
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
    run_result (bit_machine.run profile tys ty_len nodes roots node_len root_idx witness_bits word_bits
      cells read_frames write_frames call_stack max_steps)
      (Simplicity.eval js env (denote ⟨root_idx.val, hroot⟩) a)
      (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)) (tyDenote (tgtIdx ⟨root_idx.val, hroot⟩))
      cells read_frames write_frames call_stack := by
  let root : Fin node_len.val := ⟨root_idx.val, hroot⟩
  let A := tyDenote (srcIdx root)
  let B := tyDenote (tgtIdx root)
  change A.bitSize + B.bitSize + Simplicity.StaticAnalysis.extraCells (denote root) ≤ min (8 * cells.length) U32.max at hcap_cells
  change 2 + Simplicity.StaticAnalysis.extraFrames (denote root) ≤ min (min read_frames.length write_frames.length) U32.max at hcap_frames
  have hmstack_pos : 1 ≤ maxStack (denote ⟨root_idx.val, hroot⟩) := maxStack_pos _
  have hna := node_at_ok (nodes := nodes) (node_len := node_len) (idx := root_idx) hroot hwf.len_le_nodes
  set nd := nodes.val[root_idx.val]'(Nat.lt_of_lt_of_le hroot hwf.len_le_nodes)
  have he := hwf.entry_wf root
  dsimp only at he
  have hsrc_lt : nd.src_ty.val < ty_len.val := by rw [he.1]; exact (srcIdx root).isLt
  have htgt_lt : nd.tgt_ty.val < ty_len.val := by rw [he.2.1]; exact (tgtIdx root).isLt
  obtain ⟨w, hw, hwv⟩ := ty_width_wf hwf.wf_ty hsrc_lt
  obtain ⟨w1, hw1, hw1v⟩ := ty_width_wf hwf.wf_ty htgt_lt
  have hweq : w.val = A.bitSize := by rw [hwv]; exact congrArg Simplicity.Ty.bitSize (congrArg tyDenote (Fin.ext he.1))
  have hw1eq : w1.val = B.bitSize := by rw [hw1v]; exact congrArg Simplicity.Ty.bitSize (congrArg tyDenote (Fin.ext he.2.1))
  obtain ⟨o, ho, hos⟩ := u32_checked_add_spec w w1
  rw [if_pos (by omega)] at hos
  obtain ⟨w2, rfl, hw2v⟩ := hos
  set fR0 : bit_machine.Frame := { start := 0#u32, cursor := 0#u32, «end» := w, _pad := 0#u32 }
  set fW0 : bit_machine.Frame := { start := w, cursor := w, «end» := w2, _pad := 0#u32 }
  set csStep0 : bit_machine.CallStep := { tag := bit_machine.STEP_GOTO, arg := root_idx }
  set sR := read_frames.set 0#usize fR0
  set sW := write_frames.set 0#usize fW0
  set sCS := call_stack.set 0#usize csStep0
  set regs0 : bit_machine.Regs := { cell_top := w2, read_len := 1#u32, write_len := 1#u32, stack_len := 1#u32 }
  have hsR_0 : sR.val[0]'(by dsimp only [sR]; somega) = fR0 := by simp [sR, Slice.set_val_eq]
  have hsW_0 : sW.val[0]'(by dsimp only [sW]; somega) = fW0 := by simp [sW, Slice.set_val_eq]
  have hsCS_0 : sCS.val[0]'(by dsimp only [sCS]; somega) = csStep0 := by simp [sCS, Slice.set_val_eq]
  set s0 := Simplicity.BitMachine.fillContext Simplicity.BitMachine.emptyCtx (Simplicity.BitMachine.localBegin B a)
  have hs0_cells : Simplicity.BitMachine.runStateCells s0 = A.bitSize + B.bitSize := by
    simp only [s0, Simplicity.BitMachine.fillContext, Simplicity.BitMachine.emptyCtx, Simplicity.BitMachine.localBegin,
      Simplicity.BitMachine.newWriteFrame, Simplicity.BitMachine.runStateCells, Simplicity.BitMachine.natSum,
      Simplicity.BitMachine.readSize, Simplicity.BitMachine.writeSize, Simplicity.BitMachine.setFrame,
      List.map_nil, List.append_nil, List.length_nil, Simplicity.BitMachine.encode_length]
    dsimp only [A, B, root]
    omega
  have hst0 : RefinesState cells sR sW regs0 s0 :=
    { read_len_eq := rfl, write_len_eq := rfl
      read_len_le := by
        dsimp only [sR]
        rw [Slice.set_length]
        change 1 ≤ read_frames.length
        omega
      write_len_le := by
        dsimp only [sW]
        rw [Slice.set_length]
        change 1 ≤ write_frames.length
        omega
      cell_top_eq := by
        change w2.val = _
        rw [hs0_cells]
        omega
      cell_top_le := by change w2.val ≤ 8 * cells.length; omega
      active_read := by
        have hlen_a : (Simplicity.BitMachine.encode a).length = A.bitSize := Simplicity.BitMachine.encode_length a
        simpa only [regs0, s0, fR0, Simplicity.BitMachine.fillContext, Simplicity.BitMachine.emptyCtx,
          Simplicity.BitMachine.localBegin, Simplicity.BitMachine.setFrame,
          show (1#u32).val - 1 = 0 from rfl, hsR_0, List.append_nil] using
          (⟨rfl, by change 0 + (Simplicity.BitMachine.encode a).length = w.val; omega,
            rfl, by
              simpa only [fR0, List.reverse_nil, List.nil_append, show (0#u32).val = 0 from rfl] using hcells_in⟩ :
            ReadFrameMatches cells fR0 ⟨[], Simplicity.BitMachine.encode a⟩)
      inactive_reads := fun _ h => by change _ < 0 at h; omega
      active_write := by
        simpa only [regs0, s0, Simplicity.BitMachine.fillContext, Simplicity.BitMachine.emptyCtx,
          Simplicity.BitMachine.localBegin, Simplicity.BitMachine.newWriteFrame,
          show (1#u32).val - 1 = 0 from rfl, hsW_0, List.nil_append, Nat.add_zero] using
          (⟨rfl, by change w.val + B.bitSize = w2.val; omega, rfl, fun _ h => by simp at h⟩ : WriteFrameMatches cells fW0 ⟨[], B.bitSize⟩)
      inactive_writes := fun _ h => by change _ < 0 at h; omega
      read_end_le := fun j hj => by
        change j < 1 at hj
        obtain rfl : j = 0 := (by omega)
        rw [hsR_0]
        change w.val ≤ w2.val
        omega
      write_end_le := fun j hj => by
        change j < 1 at hj
        obtain rfl : j = 0 := (by omega)
        rw [hsW_0]
      read_disjoint := fun i j hi hj _ => by
        change i < 1 at hi
        change j < 1 at hj
        omega
      write_disjoint := fun i j hi hj _ => by
        change i < 1 at hi
        change j < 1 at hj
        omega
      rw_disjoint := fun i j hi hj => by
        change i < 1 at hi
        change j < 1 at hj
        obtain rfl : i = 0 := (by omega)
        obtain rfl : j = 0 := (by omega)
        left
        rw [hsR_0, hsW_0] }
  have htc := Simplicity.BitMachine.translate_correct js env (denote root) a Simplicity.BitMachine.emptyCtx
  have hno_crash : Simplicity.BitMachine.exec (Simplicity.BitMachine.translate js env (denote root)) s0 ≠ .crashed := by
    change Simplicity.BitMachine.exec _ (Simplicity.BitMachine.fillContext _ _) ≠ _
    rw [htc]
    cases Simplicity.eval js env (denote root) a <;> simp
  have hloop_res := exec_into_loop_goto_refines_translate hjets hwf hpay root_idx.val hroot root_idx rfl
    cells sR sW sCS regs0 max_steps s0 0 hst0 rfl (by
      dsimp only [sCS]
      rw [Slice.set_length]
      omega) hsCS_0
    (by rw [hs0_cells]; omega)
    (by
      dsimp only [sR, sW]
      simp only [s0, Simplicity.BitMachine.fillContext, Simplicity.BitMachine.emptyCtx, Simplicity.BitMachine.localBegin,
        Simplicity.BitMachine.runStateFrames, List.length_nil, Slice.set_length]
      omega)
    (by
      dsimp only [sCS]
      rw [Slice.set_length, Nat.zero_add]
      exact hcap_stack) hfuel hno_crash
  have hrun_eq : bit_machine.run profile tys ty_len nodes roots node_len root_idx witness_bits word_bits
      cells read_frames write_frames call_stack max_steps =
      (do let (c1, rf1, wf1, cs1, rg, res) ←
            bit_machine.run_loop profile tys ty_len nodes roots node_len witness_bits word_bits
              cells sR sW sCS regs0 max_steps
          match res with
          | core.result.Result.Ok _ =>
            if rg.read_len != 1#u32 then ok (core.result.Result.Err bit_machine.ExecError.FrameOrder, c1, rf1, wf1, cs1)
            else if rg.write_len != 1#u32 then ok (core.result.Result.Err bit_machine.ExecError.FrameOrder, c1, rf1, wf1, cs1)
            else
              let r3 ← bit_machine.top wf1 rg.write_len
              match r3 with
              | core.result.Result.Ok out =>
                if out.cursor != out.«end» then ok (core.result.Result.Err bit_machine.ExecError.FrameOrder, c1, rf1, wf1, cs1)
                else ok (r3, c1, rf1, wf1, cs1)
              | core.result.Result.Err _ => ok (r3, c1, rf1, wf1, cs1)
          | core.result.Result.Err e => ok (core.result.Result.Err e, c1, rf1, wf1, cs1)) := by
    unfold bit_machine.run
    dsimp only [sR, sW, sCS, fR0, fW0, csStep0, regs0]
    have h1 : ¬ (ty_len > Slice.len tys) := by
      show ¬ ((Slice.len tys).val < _)
      rw [Slice.len_val]
      exact Nat.not_lt_of_ge hwf.wf_ty.len_le_tys
    have h2 : ¬ (node_len > Slice.len nodes) := by
      show ¬ ((Slice.len nodes).val < _)
      rw [Slice.len_val]
      exact Nat.not_lt_of_ge hwf.len_le_nodes
    have h3 : ¬ (node_len > Slice.len roots) := by
      show ¬ ((Slice.len roots).val < _)
      rw [Slice.len_val]
      exact Nat.not_lt_of_ge hwf.len_le_roots
    have h4 : ¬ (UScalar.cast .Usize root_idx ≥ node_len) := by
      show ¬ (node_len.val ≤ _)
      rw [U32.cast_Usize_val_eq]
      omega
    have h5 : ¬ (Slice.len read_frames < 2#usize) := by
      show ¬ ((Slice.len read_frames).val < (2#usize).val)
      rw [Slice.len_val]
      change ¬ (read_frames.length < 2)
      omega
    have h6 : ¬ (Slice.len write_frames < 2#usize) := by
      show ¬ ((Slice.len write_frames).val < (2#usize).val)
      rw [Slice.len_val]
      change ¬ (write_frames.length < 2)
      omega
    have h7 : Slice.len call_stack ≠ 0#usize := fun h => by
      have := congrArg UScalar.val h
      rw [Slice.len_val] at this
      change call_stack.length = 0 at this
      omega
    simp only [slice_len_ok, bind_tc_ok, h1, h2, h3, ↓reduceIte, lift, h4, hna, hw, hw1, ho, bits_fit_refines,
      show decide (w2.val ≤ 8 * (Slice.len cells).val) = true by rw [Slice.len_val]; exact decide_eq_true (by omega),
      h5, h6, core.slice.Slice.is_empty, h7, decide_false, Bool.false_eq_true,
      slice_update_ok read_frames 0#usize _ (by change 0 < read_frames.length; omega),
      slice_update_ok write_frames 0#usize _ (by change 0 < write_frames.length; omega),
      slice_update_ok call_stack 0#usize _ (by change 0 < call_stack.length; omega)]
    rfl
  cases heval : Simplicity.eval js env (denote ⟨root_idx.val, hroot⟩) a with
  | none =>
    rw [show Simplicity.BitMachine.exec _ s0 = .aborted by
      change Simplicity.BitMachine.exec _ (Simplicity.BitMachine.fillContext _ _) = _
      rw [htc, heval]] at hloop_res
    obtain ⟨c', rf', wf', cs', rg', e, hl, he⟩ := hloop_res
    exact ⟨core.result.Result.Err e, c', rf', wf', cs', by rw [hrun_eq, hl, bind_tc_ok]; rfl,
      he.imp (fun h => by rw [h]) (fun h => h.imp (fun h => by rw [h]) (fun h => by rw [h]))⟩
  | some b =>
    rw [show Simplicity.BitMachine.exec _ s0 =
        .running (Simplicity.BitMachine.fillContext Simplicity.BitMachine.emptyCtx (Simplicity.BitMachine.localEnd a b)) by
      change Simplicity.BitMachine.exec _ (Simplicity.BitMachine.fillContext _ _) = _
      rw [htc, heval]] at hloop_res
    obtain ⟨c', rf', wf', cs', rg', rem', cw', hp⟩ := hloop_res
    have hloop_ok := hp.loop_eq.trans (exec_into_loop_done_empty hp.sl)
    have htop := top_ok (frames := wf') (len := rg'.write_len) (by rw [hp.wl]; exact Nat.le_refl 1)
      (by
        rw [hp.wl, hp.wflen]
        dsimp only [sW]
        rw [Slice.set_length]
        change 1 ≤ write_frames.length
        omega)
    set outFrame := wf'.val[rg'.write_len.val - 1]'(by
      rw [hp.wl, slice_val_length, hp.wflen]
      dsimp only [sW]
      rw [Slice.set_length]
      change 0 < write_frames.length
      omega)
    have hout : outFrame = { start := w, cursor := cw', «end» := w2, _pad := 0#u32 } := by
      dsimp only [outFrame]
      have h := hp.wf_top
      simp only [show regs0.write_len.val - 1 = 0 from rfl, hsW_0] at h
      simpa only [hp.wl, show regs0.write_len.val - 1 = 0 from rfl] using h
    have haw := hp.refines.active_write
    simp only [Simplicity.BitMachine.fillContext, Simplicity.BitMachine.emptyCtx, Simplicity.BitMachine.localEnd,
      Simplicity.BitMachine.fullWriteFrame] at haw
    have hce : outFrame.cursor = outFrame.«end» := (u32_eq_iff _ _).mpr (by
      have := haw.end_eq
      dsimp only at this
      change outFrame.cursor.val + (0 + 0) = _ at this
      omega)
    have hcm : CellsMatch c' A.bitSize (Simplicity.BitMachine.encode b) := by
      have h := haw.cells_match
      dsimp only at h
      change CellsMatch c' outFrame.start.val ((Simplicity.BitMachine.encode b).reverse ++ []).reverse at h
      rw [List.append_nil, List.reverse_reverse, show outFrame.start.val = A.bitSize by rw [hout]; exact hweq] at h
      exact h
    have finish : outFrame.«end».val = A.bitSize + B.bitSize := by
      rw [hout]
      change w2.val = A.bitSize + B.bitSize
      omega
    refine ⟨core.result.Result.Ok outFrame, c', rf', wf', cs', ?_, outFrame, rfl,
      by rw [hout]; exact hweq,
      by rwa [hce], finish, by rw [hout], hp.clen,
      hp.rflen.trans (Slice.set_length _ _ _), hp.wflen.trans (Slice.set_length _ _ _),
      hp.cslen.trans (Slice.set_length _ _ _), hcm,
      fun q hq => hp.pres q (by
        change q < A.bitSize at hq
        change q < w2.val
        omega)
        (by
          have hwcur : (sW.val[regs0.write_len.val - 1]'(by
              dsimp only [regs0, sW]
              rw [slice_val_length, Slice.set_length]
              change 0 < write_frames.length
              omega)).cursor.val = A.bitSize := by
            simp only [show regs0.write_len.val - 1 = 0 from rfl, hsW_0]
            exact hweq
          change q < A.bitSize at hq
          omega)⟩
    rw [hrun_eq, hloop_ok, bind_tc_ok]
    dsimp only [uncurry]
    rw [htop]
    simp only [hp.rl, hp.wl, regs0, hce, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_tc_ok]

private theorem execSteps_mul20_le_costBound {J : Simplicity.Ty → Simplicity.Ty → Type}
    (jc : Simplicity.StaticAnalysis.JetCost J) {A B : Simplicity.Ty} (t : Simplicity.Term J A B) :
    20 * execSteps t ≤ Simplicity.StaticAnalysis.costBound jc t + 20 := by
  have hw8 : (Simplicity.Ty.word 8).bitSize = 256 := by decide
  induction t <;> simp only [execSteps, Simplicity.StaticAnalysis.costBound,
    Simplicity.StaticAnalysis.costOverhead, Simplicity.Ty.bitSize, hw8] at * <;> omega

theorem execSteps_le_costBound_div_20_add_one {J : Simplicity.Ty → Simplicity.Ty → Type}
    (jc : Simplicity.StaticAnalysis.JetCost J) {A B : Simplicity.Ty} (t : Simplicity.Term J A B) :
    execSteps t ≤ Simplicity.StaticAnalysis.costBound jc t / 20 + 1 := by
  have := execSteps_mul20_le_costBound jc t
  omega

section ComputedBounds
variable
    {J : Simplicity.Ty → Simplicity.Ty → Type} {Env : Type}
    {js : Simplicity.JetSem J Env} {env : Env}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {jc : Simplicity.StaticAnalysis.JetCost J}
    (hjets : JetCompatible profile js env jetId)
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

include hjets hwf hpay hjc hbounds hcomp hbRoot_get htc htf hcells_in hsz_cells hsz_frames hsz_stack

theorem exec_into_with_computed_bounds
    (hfuel : execSteps (denote ⟨root_idx.val, hroot⟩) ≤ max_steps.val) :
    run_result (bit_machine.run profile tys ty_len nodes roots node_len root_idx witness_bits word_bits
      cells read_frames write_frames call_stack max_steps)
      (Simplicity.eval js env (denote ⟨root_idx.val, hroot⟩) a)
      (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)) (tyDenote (tgtIdx ⟨root_idx.val, hroot⟩))
      cells read_frames write_frames call_stack := by
  obtain ⟨_, _, hrun0, hlen0, hpost0⟩ := compute_bounds_into_refines hwf hjc bounds hbounds
  rw [hcomp] at hrun0
  injection hrun0 with hp
  injection hp with hr hb
  subst hr hb
  have hb_ref := hpost0 ⟨root_idx.val, hroot⟩
  have hlt : root_idx.val < bounds'.val.length := by simp only [Slice.length] at hlen0 hbounds; omega
  rw [List.getElem?_eq_getElem hlt] at hbRoot_get
  injection hbRoot_get with hb2
  subst hb2
  obtain ⟨_, hrtc, hstc⟩ := total_cells_refines hwf ⟨root_idx.val, hroot⟩ hb_ref
  rw [htc] at hrtc
  injection hrtc with h
  subst h
  obtain ⟨_, hrtf, hstf⟩ := total_frames_refines hb_ref
  rw [htf] at hrtf
  injection hrtf with h
  subst h
  have hms : (bounds'.val[root_idx.val]'hlt).max_stack.val = maxStack (denote ⟨root_idx.val, hroot⟩) := hb_ref.max_stack
  have := u32_val_le_max (bounds'.val[root_idx.val]'hlt).max_stack
  exact exec_into_refines_eval hjets hwf hpay root_idx hroot cells read_frames write_frames call_stack
    max_steps a hcells_in (by omega) (by omega) (by omega) hfuel

theorem exec_into_with_computed_bounds_of_cost
    (hcost_unsat : bRoot.cost.val < U32.max)
    (hfuel_cost : bRoot.cost.val / 20 + 1 ≤ max_steps.val) :
    run_result (bit_machine.run profile tys ty_len nodes roots node_len root_idx witness_bits word_bits
      cells read_frames write_frames call_stack max_steps)
      (Simplicity.eval js env (denote ⟨root_idx.val, hroot⟩) a)
      (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)) (tyDenote (tgtIdx ⟨root_idx.val, hroot⟩))
      cells read_frames write_frames call_stack := by
  obtain ⟨_, _, hrun0, hlen0, hpost0⟩ := compute_bounds_into_refines hwf hjc bounds hbounds
  rw [hcomp] at hrun0
  injection hrun0 with hp
  injection hp with hr hb
  subst hr hb
  have hb_ref := hpost0 ⟨root_idx.val, hroot⟩
  have hlt : root_idx.val < bounds'.val.length := by simp only [Slice.length] at hlen0 hbounds; omega
  rw [List.getElem?_eq_getElem hlt] at hbRoot_get
  injection hbRoot_get with hb2
  subst hb2
  have hc := hb_ref.cost
  simp only [Nat.min_def] at hc
  have := execSteps_le_costBound_div_20_add_one jc (denote ⟨root_idx.val, hroot⟩)
  exact exec_into_with_computed_bounds hjets hwf hpay root_idx hroot jet_costs hjc bounds bounds'
    hbounds hcomp _ (List.getElem?_eq_getElem hlt) tc tf htc htf
    cells read_frames write_frames call_stack max_steps a hcells_in
    hsz_cells hsz_frames hsz_stack (by split at hc <;> omega)

end ComputedBounds
end LoopRefinement

section Examples

private def singletonSlice {α : Type} (a : α) : Slice α :=
  ⟨[a], usize_small_le_max (n := 1) (by decide)⟩
private def doubleSlice {α : Type} (a : α) : Slice α :=
  ⟨[a, a], usize_small_le_max (n := 2) (by decide)⟩
private def zeroHash : Array Std.U8 32#usize := ⟨List.replicate 32 0#u8, by simp⟩
private def nodes0 : Slice node.Node :=
  singletonSlice ⟨0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32⟩
private def roots0 : Slice node.NodeRoots := singletonSlice ⟨zeroHash, zeroHash, zeroHash, zeroHash⟩
private def emp : Slice Std.U8 := ⟨[], Nat.zero_le _⟩
private def rf0 : Slice bit_machine.Frame := doubleSlice ⟨0#u32, 0#u32, 0#u32, 0#u32⟩
private def cs0 : Slice bit_machine.CallStep := singletonSlice ⟨0#u32, 0#u32⟩

-- Both examples start with the unit type and space for one more entry.
private theorem unit_arena :
    ∃ (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (len : Std.Usize)
      (td : Fin len.val → Simplicity.Ty), WfTyArena tys tmrs len.val td ∧
      (∀ i, td i = .unit) ∧ len.val = 1 ∧ tys.length = 2 ∧ tmrs.length = 2 := by
  obtain ⟨(_ | _), _, _, _, _, ht, hm, h⟩ :=
    ty_push_unit_refines (doubleSlice ⟨0#u32, 0#u32, 0#u32, 0#u32⟩) (doubleSlice zeroHash)
      0#usize Fin.elim0 (WfTyArena.empty _ _)
  · obtain ⟨hl, _, _, _, _, _, hwf⟩ := h
    exact ⟨_, _, _, _, hwf, fun _ => by simp [extendDenote], by simpa using hl, ht, hm⟩
  · exact (h.2.1 ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _, Nat.zero_le _⟩).elim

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
  obtain ⟨tys1, tmrs1, tyLen1, tyDen1, hwfTy1', hall, hty1, _, _⟩ := unit_arena
  obtain ⟨resNd, nodes1, roots1, nodeLen1, _, hspecNd⟩ :=
    node_push_iden_refines (J := fun _ _ => PEmpty) (jr := (Simplicity.JetSem.empty (Env := Unit)).toJetRoot)
      (jetId := fun j => nomatch j) tyLen1 0#usize (WfNodeArena.empty _ _ hwfTy1' nodes0 roots0) 0#u32
  cases resNd with
  | Err _ =>
    exact False.elim (hspecNd.1 ⟨by change 0 < tyLen1.val; omega, Nat.zero_lt_succ _, Nat.zero_lt_succ _, Nat.zero_le _⟩)
  | Ok _ =>
    obtain ⟨ha0, hnl1, src1, tgt1, den1, _, ⟨h0lt, hnd0⟩, _, _, _, _, hden0, hwfNd1⟩ := hspecNd
    have hnl1v : nodeLen1.val = 1 := by simpa using hnl1
    have hroot0 : (0#u32).val < nodeLen1.val := by change 0 < nodeLen1.val; omega
    let r0 : Fin nodeLen1.val := ⟨(0#u32).val, hroot0⟩
    have hpay : PayloadsWf tyDen1 nodes1 nodeLen1.val src1 tgt1 den1 emp emp := by
      refine ⟨fun i hi _ hop _ => ?_, fun i hi _ _ _ _ hop _ => ?_⟩
      · have heq : nodes1.val[i.val]'hi = nodes1.val[(0#usize).val]'h0lt := by
          congr 1
          change i.val = 0
          omega
        rw [heq, hnd0] at hop
        have := congrArg UScalar.val hop
        rw [op_iden_val, op_witness_val] at this
        omega
      · have heq : nodes1.val[i.val]'hi = nodes1.val[(0#usize).val]'h0lt := by
          congr 1
          change i.val = 0
          omega
        rw [heq, hnd0] at hop
        have := congrArg UScalar.val hop
        rw [op_iden_val, op_word_val] at this
        omega
    have hA : tyDen1 (src1 r0) = .unit := hall _
    have hB : tyDen1 (tgt1 r0) = .unit := hall _
    have hden_eq : den1 r0 = castTerm hA.symm hB.symm .iden := eq_of_heq <|
      (show HEq (den1 r0) (.iden : Simplicity.Term (fun _ _ => PEmpty) _ _) from hden0).trans
        ((show ∀ {T : Simplicity.Ty} (h : T = .unit), HEq (.iden : Simplicity.Term (fun _ _ => PEmpty) T T)
            (.iden : Simplicity.Term (fun _ _ => PEmpty) .unit .unit) from fun h => by subst h; rfl) (hall _)
          |>.trans (castTerm_heq hA.symm hB.symm .iden).symm)
    let aIn : (tyDen1 (src1 r0)).Sem := hA.symm ▸ ()
    obtain ⟨res, c', rf', wf', cs', hexec, hm⟩ := exec_into_refines_eval (CoreJetCompatible.empty ()) hwfNd1 hpay
      0#u32 hroot0 emp rf0 rf0 cs0 1#u32 aIn
      (fun _ hk => by
        have : (Simplicity.BitMachine.encode aIn).length = 0 :=
          (Simplicity.BitMachine.encode_length aIn).trans (by rw [hA]; rfl)
        omega)
      (by
        rw [hden_eq, totalCells_castTerm]
        simp [Simplicity.StaticAnalysis.totalCells, Simplicity.StaticAnalysis.extraCells, Simplicity.Ty.bitSize])
      (by
        rw [hden_eq, totalFrames_castTerm]
        simp [Simplicity.StaticAnalysis.totalFrames, Simplicity.StaticAnalysis.ioExtraFrames,
          Simplicity.StaticAnalysis.extraFrames, rf0, doubleSlice, Slice.length, u32_max_eq])
      (by rw [hden_eq, maxStack_castTerm]; simp [maxStack, cs0, singletonSlice, Slice.length, u32_max_eq])
      (by rw [hden_eq, execSteps_castTerm]; simp [execSteps])
    have hev : ∃ b, Simplicity.eval (Simplicity.JetSem.empty (Env := Unit)) () (den1 r0) aIn = some b := by
      rw [hden_eq]
      exact ⟨_, (show ∀ {A B : Simplicity.Ty} (hA : .unit = A) (hB : .unit = B) (x : A.Sem),
        Simplicity.eval (Simplicity.JetSem.empty (Env := Unit)) () (castTerm hA hB .iden) x = some (hB ▸ (hA ▸ x)) from
        fun hA hB x => by
          subst hA
          subst hB
          rfl) hA.symm hB.symm aIn⟩
    obtain ⟨_, hbe⟩ := hev
    rw [hbe] at hm
    obtain ⟨out, rfl, hs, hc, he, hp, _⟩ := hm
    have hout : out = { start := 0#u32, cursor := 0#u32, «end» := 0#u32, _pad := 0#u32 } := by
      cases out
      dsimp only at hs hc he hp
      have h1 : _ = 0#u32 := (u32_eq_iff _ _).mpr (by rw [hs, hall]; rfl)
      have h2 : _ = 0#u32 := (u32_eq_iff _ _).mpr (by rw [hc, hall, hall]; rfl)
      have h3 : _ = 0#u32 := (u32_eq_iff _ _).mpr (by rw [he, hall, hall]; rfl)
      subst h1 h2 h3 hp
      rfl
    rw [hout] at hexec
    exact ⟨tys1, tyLen1, nodes1, roots1, nodeLen1, emp, emp, emp, rf0, rf0, cs0, c', rf', wf', cs', hexec⟩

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
  let bounds0 : Slice analysis.NodeBounds := singletonSlice ⟨0#u32, 0#u32, 0#u32, 0#u32⟩
  let cellsOk := singletonSlice 0x80#u8
  let cellsFail := singletonSlice 0x00#u8
  obtain ⟨tys1, tmrs1, tyLen1, td1, hwf1', htd1, hty1v, ht1l, htm1l⟩ := unit_arena
  obtain ⟨resTy2, tys2, tmrs2, tyLen2, _, _, _, hs2⟩ := ty_push_sum_refines tys1 tmrs1 tyLen1 td1 hwf1' 0#u32 0#u32
  cases resTy2 with
  | Err _ =>
    have pos : 0 < tyLen1.val := by omega
    apply False.elim
    apply hs2.1
    refine ⟨pos, pos, ?_, ?_, ?_, by rw [u32_max_eq]; omega⟩
    · rw [htd1]
      show (Simplicity.Ty.sum .unit .unit).bitSize ≤ types.MAX_CELLS.val
      unfold types.MAX_CELLS
      decide
    · rw [ht1l]
      show tyLen1.val < 2
      omega
    · rw [htm1l]
      show tyLen1.val < 2
      omega
  | Ok bit =>
    obtain ⟨_, _, hty2, hbit, _, _, _, _, _, htag, hwf2⟩ := hs2
    obtain rfl : bit = 1#u32 := UScalar.eq_of_val_eq (hbit.trans hty1v)
    have hty2v : tyLen2.val = 2 := by omega
    obtain ⟨td2, hwf2', htd2_0, htd2_1⟩ :
        ∃ td : Fin tyLen2.val → Simplicity.Ty, WfTyArena tys2 tmrs2 tyLen2.val td ∧
          (∀ h : (0#u32).val < tyLen2.val, td ⟨(0#u32).val, h⟩ = .unit) ∧
          (∀ h : (1#u32).val < tyLen2.val, td ⟨(1#u32).val, h⟩ = .word 0) :=
      ⟨_, hwf2, fun _ => by simp [extendDenote, hty1v, htd1],
        fun _ => by simp [extendDenote, hty1v, htd1, Simplicity.Ty.word, Simplicity.Ty.two]⟩
    obtain ⟨resNd, nodes1, roots1, nodeLen1, _, hsn⟩ :=
      node_push_core_jet_refines tyLen2 0#usize
        (WfNodeArena.empty Simplicity.CoreJet.jetRoot coreJetId hwf2' nodes0 roots0) 1#u32 0#u32 0#u32
    cases resNd with
    | Err _ =>
      have hu : (0#u32).val < tyLen2.val := by change 0 < tyLen2.val; omega
      obtain ⟨h, ht, hl, hr⟩ := htag hwf2'.len_le_tys
      have hu' := wfTy_tag_of_unit hwf2' _ (htd2_0 hu)
      exact False.elim (hsn.1 ⟨⟨by decide, .Word 0#u32, .Unit, verify_shapes.1, verify_shapes.2,
        ⟨h, ht, by simp only [hl, hr]; exact ⟨hu, hu, hu', hu'⟩⟩, ⟨hu, htd2_0 hu⟩⟩,
        Nat.zero_lt_succ _, Nat.zero_lt_succ _, Nat.zero_le _⟩)
    | Ok _ =>
      obtain ⟨hsrc1, htgt0, j, hj, _, hnl1, src1, tgt1, den1, _, ⟨h0lt, hnd0⟩, _, _, hsi, hti, hden0, hwfNd1⟩ := hsn
      have hnl1v : nodeLen1.val = 1 := by simpa using hnl1
      have hroot0 : (0#u32).val < nodeLen1.val := by change 0 < nodeLen1.val; omega
      let r0 : Fin nodeLen1.val := ⟨(0#u32).val, hroot0⟩
      have hsrc_r0 : td2 (src1 r0) = .word 0 := (congrArg td2 hsi).trans (htd2_1 hsrc1)
      have htgt_r0 : td2 (tgt1 r0) = .unit := (congrArg td2 hti).trans (htd2_0 htgt0)
      have hden_eq : den1 r0 = castTerm hsrc_r0.symm htgt_r0.symm (.jet Simplicity.CoreJet.verify) := by
        have hv : ∀ {A B} (j : Simplicity.CoreJet A B), j.id = 0 →
            HEq (.jet j : Simplicity.Term Simplicity.CoreJet A B)
              (.jet Simplicity.CoreJet.verify : Simplicity.Term Simplicity.CoreJet _ _) := by
          intro A B j
          cases j with
          | scalar op => exact fun h => ((Simplicity.CoreJet.scalarId_bounds op).1.ne' h).elim
          | window op => cases op <;> simp [Simplicity.CoreJet.windowId]
          | _ => simp
        exact eq_of_heq (hden0.trans ((hv j hj).trans (castTerm_heq _ _ _).symm))
      have hpay : PayloadsWf td2 nodes1 nodeLen1.val src1 tgt1 den1 emp emp := by
        refine ⟨fun i hi _ hop _ => ?_, fun i hi _ _ _ _ hop _ => ?_⟩
        · have heq : nodes1.val[i.val]'hi = nodes1.val[(0#usize).val]'h0lt := by
            congr 1
            change i.val = 0
            omega
          rw [heq, hnd0] at hop
          have := congrArg UScalar.val hop
          rw [op_jet_val, op_witness_val] at this
          omega
        · have heq : nodes1.val[i.val]'hi = nodes1.val[(0#usize).val]'h0lt := by
            congr 1
            change i.val = 0
            omega
          rw [heq, hnd0] at hop
          have := congrArg UScalar.val hop
          rw [op_jet_val, op_word_val] at this
          omega
      have hfit : ∀ i : Fin nodeLen1.val, BoundsFitU32 (den1 i) := fun i => by
        obtain rfl : i = r0 := Fin.ext (by change i.val = 0; omega)
        rw [hden_eq]
        exact ⟨by rw [extraCells_castTerm]; simp [Simplicity.StaticAnalysis.extraCells],
          by rw [extraFrames_castTerm]; simp [Simplicity.StaticAnalysis.extraFrames],
          by rw [maxStack_castTerm]; simp [maxStack, u32_max_eq]⟩
      obtain ⟨bounds', hcomp, hbl', hbp⟩ :=
        compute_bounds_into_ok_of_fit hwfNd1 coreJetCosts_wf bounds0 (by change nodeLen1.val ≤ 1; omega) hfit
      have hblt : (0#u32).val < bounds'.val.length := by
        have : bounds0.length = 1 := rfl
        change _ < bounds'.length
        omega
      set bRoot := bounds'.val[(0#u32).val]'hblt
      have hbref := hbp r0
      obtain ⟨res_tc, htc_r, htc_s⟩ := total_cells_refines hwfNd1 r0 hbref
      have htcv : Simplicity.StaticAnalysis.totalCells (den1 r0) = 1 := by
        rw [hden_eq, totalCells_castTerm]
        simp [Simplicity.StaticAnalysis.totalCells, Simplicity.StaticAnalysis.extraCells,
          Simplicity.Ty.word, Simplicity.Ty.two, Simplicity.Ty.bitSize]
      cases res_tc with
      | Err _ =>
        exfalso
        have := htc_s.2
        rw [htcv, u32_max_eq] at this
        omega
      | Ok tc =>
        obtain ⟨htc_v, _⟩ := htc_s
        obtain ⟨res_tf, htf_r, htf_s⟩ := total_frames_refines hbref
        have htfv : Simplicity.StaticAnalysis.totalFrames (den1 r0) = 2 := by
          rw [hden_eq, totalFrames_castTerm]
          simp [Simplicity.StaticAnalysis.totalFrames, Simplicity.StaticAnalysis.ioExtraFrames,
            Simplicity.StaticAnalysis.extraFrames]
        cases res_tf with
        | Err _ =>
          exfalso
          have := htf_s.2
          rw [htfv, u32_max_eq] at this
          omega
        | Ok tf =>
          obtain ⟨htf_v, _⟩ := htf_s
          have hcv : bRoot.cost.val = 144 := by
            have hc := hbref.cost
            rw [hden_eq, costBound_castTerm] at hc
            have hcb : Simplicity.StaticAnalysis.costBound Simplicity.CoreJet.jetCost (.jet Simplicity.CoreJet.verify) = 144 := by decide
            rw [hcb, u32_max_eq] at hc
            exact hc
          have hmsv : bRoot.max_stack.val = 1 := by
            have hm := hbref.max_stack
            rw [hden_eq, maxStack_castTerm] at hm
            exact hm
          have hev_cast : ∀ {A B : Simplicity.Ty} (hA : Simplicity.Ty.word 0 = A) (hB : Simplicity.Ty.unit = B)
              (x : (Simplicity.Ty.word 0).Sem),
              Simplicity.eval Simplicity.CoreJet.jetSem () (castTerm hA hB (.jet Simplicity.CoreJet.verify))
                (cast (congrArg Simplicity.Ty.Sem hA) x) =
              (Simplicity.CoreJet.verify.eval x).map (fun y => cast (congrArg Simplicity.Ty.Sem hB) y) := by
            intro A B hA hB x
            subst hA
            subst hB
            simp [castTerm, Simplicity.CoreJet.jetSem, cast_eq]
            rfl
          have hcm_bit : ∀ (buf : Slice Std.U8) (b : Bool) (v : (Simplicity.Ty.word 0).Sem),
              Simplicity.BitMachine.encode v = [some b] → bitAt buf 0 = b →
              ∀ {A : Simplicity.Ty} (hA : Simplicity.Ty.word 0 = A),
                CellsMatch buf 0 (Simplicity.BitMachine.encode (A := A) (cast (congrArg Simplicity.Ty.Sem hA) v)) := by
            intro buf b v he hb A hA
            subst hA
            simp only [cast_eq, he]
            exact CellsMatch.singleton buf 0 b hb
          obtain ⟨res1, c1, rf1, wf1, cs1, hex1, hm1⟩ := exec_into_with_computed_bounds_of_cost CoreJetCompatible.coreJet hwfNd1 hpay
            0#u32 hroot0 (Array.to_slice jets.catalog.CORE_JET_COSTS) coreJetCosts_wf bounds0 bounds' (by change nodeLen1.val ≤ 1; omega)
            hcomp bRoot (List.getElem?_eq_getElem hblt) tc tf htc_r htf_r cellsOk rf0 rf0 cs0 8#u32
            (cast (congrArg Simplicity.Ty.Sem hsrc_r0.symm) (Sum.inr () : (Simplicity.Ty.word 0).Sem))
            (hcm_bit cellsOk true (Sum.inr ()) rfl
              (by
                simp only [bitAt, dif_pos (show 0 / 8 < cellsOk.length from Nat.zero_lt_succ _)]
                show (0x80#u8).bv.getLsbD 7 = true; decide)
              hsrc_r0.symm)
            (by change tc.val ≤ 8 * 1; omega)
            (by change tf.val ≤ min 2 2; omega)
            (by change bRoot.max_stack.val ≤ 1; omega)
            (by rw [hcv, u32_max_eq]; omega)
            (by rw [hcv]; decide)
          rw [hden_eq, hev_cast] at hm1
          dsimp only [Simplicity.CoreJet.eval, Option.map] at hm1
          obtain ⟨out, rfl, hs, hc, he, hp, _⟩ := hm1
          have hout : out = { start := 1#u32, cursor := 1#u32, «end» := 1#u32, _pad := 0#u32 } := by
            cases out
            dsimp only at hs hc he hp
            have h1 : _ = 1#u32 := (u32_eq_iff _ _).mpr (by rw [hs, hsrc_r0]; decide)
            have h2 : _ = 1#u32 := (u32_eq_iff _ _).mpr (by rw [hc, hsrc_r0, htgt_r0]; decide)
            have h3 : _ = 1#u32 := (u32_eq_iff _ _).mpr (by rw [he, hsrc_r0, htgt_r0]; decide)
            subst h1 h2 h3 hp
            rfl
          rw [hout] at hex1
          obtain ⟨res2, c2, rf2, wf2, cs2, hex2, hm2⟩ := exec_into_with_computed_bounds_of_cost CoreJetCompatible.coreJet hwfNd1 hpay
            0#u32 hroot0 (Array.to_slice jets.catalog.CORE_JET_COSTS) coreJetCosts_wf bounds0 bounds' (by change nodeLen1.val ≤ 1; omega)
            hcomp bRoot (List.getElem?_eq_getElem hblt) tc tf htc_r htf_r cellsFail rf0 rf0 cs0 8#u32
            (cast (congrArg Simplicity.Ty.Sem hsrc_r0.symm) (Sum.inl () : (Simplicity.Ty.word 0).Sem))
            (hcm_bit cellsFail false (Sum.inl ()) rfl
              (by
                simp only [bitAt, dif_pos (show 0 / 8 < cellsFail.length from Nat.zero_lt_succ _)]
                show (0x00#u8).bv.getLsbD 7 = false; decide)
              hsrc_r0.symm)
            (by change tc.val ≤ 8 * 1; omega)
            (by change tf.val ≤ min 2 2; omega)
            (by change bRoot.max_stack.val ≤ 1; omega)
            (by rw [hcv, u32_max_eq]; omega)
            (by rw [hcv]; decide)
          rw [hden_eq, hev_cast] at hm2
          dsimp only [Simplicity.CoreJet.eval, Option.map] at hm2
          rcases hm2 with rfl | rfl | rfl <;>
            exact ⟨tys2, tyLen2, nodes1, roots1, nodeLen1, emp, emp, cellsOk, cellsFail, rf0, rf0, cs0,
              c1, c2, rf1, rf2, wf1, wf2, cs1, cs2, _, hex1, hex2, by simp⟩

end Examples
end SimplicityCore.Verification.BitMachine
