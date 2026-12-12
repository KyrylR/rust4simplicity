import SimplicityCore.Verification.Consensus
import SimplicityCore.Verification.CodecWire

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common
open SimplicityCore.Verification.Codec
open SimplicityCore.Verification
open simplicity_core

namespace SimplicityCore.Verification.BitMachine

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

open bit_machine (Frame CallStep Regs ExecError)
abbrev Frames := Slice Frame
abbrev Stack := Slice CallStep
abbrev Events := Nat → Nat → Prop

/-- Coordinates 0, 1 and 2 denote a dispatch, a left case and a right case.
For a failed dispatch the branch is observed only if the tag could be read. -/
def flags (n : node.Node) (c : Bytes) (rf : Frames) (len : Std.U32) : Nat :=
  if n.op = node.OP_CASE then
    match bit_machine.top rf len with
    | .ok (.Ok f) =>
      match bit_machine.get_bit c f.cursor with
      | .ok (.Ok b) => if b = 0#u8 then 3 else 5
      | _ => 1
    | _ => 1
  else 1

def visit (ns : Slice node.Node) (idx : Std.U32) (c : Bytes) (rf : Frames)
    (len : Std.U32) : Events := fun i j =>
  i = idx.val ∧ ∃ n, ns.val[idx.val]? = some n ∧ (flags n c rf len).testBit j

/-- The input mask can already contain visits from previous runs. -/
def Reports (m m' : Bytes) (e : Events) : Prop :=
  ∃ h : m'.length = m.length, ∀ i (hi : i < m.length) j,
    (m'.val[i]'(by rw [← Slice.length,h]; exact hi)).val.testBit j =
      true ↔ (m.val[i].val.testBit j = true ∨ e i j)

private theorem Reports.empty (m : Bytes) : Reports m m (fun _ _ => False) :=
  ⟨rfl,fun _ _ _ => by simp⟩

private theorem Reports.append {m n o : Bytes} {e f : Events}
    (a : Reports m n e) (b : Reports n o f) : Reports m o (fun i j => e i j ∨ f i j) := by
  obtain ⟨h,p⟩ := a
  obtain ⟨k,q⟩ := b
  exact ⟨k.trans h,fun i hi j => (q i (by rwa [h]) j).trans
    ((or_congr_left (p i hi j)).trans or_assoc)⟩

variable {ns : Slice node.Node} {m m' c : Bytes} {idx len : Std.U32} {rf : Frames}

/-- Starting from zero, an unset bit excludes the corresponding event
throughout the trace, including every occurrence of a shared node. -/
theorem Reports.exactly {e : Events} (h : Reports m m' e)
    (zero : ∀ i (hi : i < m.length), m.val[i] = 0#u8) (i : Nat) (hi : i < m.length) (j : Nat) :
    (m'.val[i]?.getD 0#u8).val.testBit j = true ↔ e i j := by
  obtain ⟨len,bits⟩ := h
  have hi' : i < m'.length := len ▸ hi
  rw [List.getElem?_eq_getElem hi',Option.getD_some,bits i hi,zero i hi]
  simp only [show (0#u8).val = 0 from rfl,Nat.zero_testBit,Bool.false_eq_true,false_or]

theorem check_coverage_on_trace {e : Events} (h : Reports m m' e)
    (zero : ∀ i (hi : i < m.length), m.val[i] = 0#u8)
    {n : Std.Usize} (hn : n.val ≤ ns.length) (hm : n.val ≤ m.length) :
    admission.check_coverage ns n m' = ok (.Ok ()) ↔
      ∀ i, i < n.val → e i 0 ∧
        ((ns.val[i]?).map node.Node.op = some node.OP_CASE → e i 1 ∧ e i 2) := by
  rw [Admission.check_coverage_refines,Admission.Coverage,and_iff_right hn,
    and_iff_right (hm.trans h.choose.ge)]
  unfold Simplicity.Admission.CheckAll Simplicity.Admission.covered
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  simp only [h.exactly zero i (hi.trans_le hm)]

theorem record_visit_refines (run : bit_machine.record_visit ns idx c rf len m = ok m') :
    Reports m m' (visit ns idx c rf len) := by
  simp only [bit_machine.record_visit,lift,slice_len_ok,bind_tc_ok,ge_iff_le,UScalar.le_equiv,
    Slice.len_val,U32.cast_Usize_val_eq] at run
  split at run
  · rename_i hm
    cases run
    exact ⟨rfl,fun i hi j => by simp [visit,show i ≠ idx.val by omega]⟩
  rename_i hm
  split at run
  · rename_i hn
    cases run
    exact ⟨rfl,fun i hi j => by simp [visit,List.getElem?_eq_none hn]⟩
  rename_i hn
  have hi := Nat.lt_of_not_ge hn
  have hv := Nat.lt_of_not_ge hm
  have hx := U32.cast_Usize_val_eq idx
  simp only [slice_index_eq ns hx hi,slice_index_eq m hx hv,bind_tc_ok] at run
  obtain ⟨v,ev,run⟩ := bind_success run
  have vf : v.val = flags ns.val[idx.val] c rf len := by
    unfold flags
    split at ev <;> rename_i h <;> simp only [h,↓reduceIte]
    · obtain ⟨r,hr⟩ := top_total rf len
      rw [hr,bind_tc_ok] at ev
      rw [hr]
      cases r with
      | Err _ => cases ev; unfold admission.VISIT_EXEC; rfl
      | Ok f =>
        obtain ⟨z,hz⟩ := get_bit_total c f.cursor
        simp only [hz,bind_tc_ok] at ev ⊢
        cases z with
        | Err _ => cases ev; unfold admission.VISIT_EXEC; rfl
        | Ok bit =>
          dsimp only at ev ⊢
          split at ev <;> rename_i hb <;> simp only [hb,↓reduceIte,bind_tc_ok] at ev ⊢ <;>
            cases ev <;> simp only [admission.VISIT_EXEC,admission.VISIT_LEFT,admission.VISIT_RIGHT] <;> rfl
    · cases ev; unfold admission.VISIT_EXEC; rfl
  rw [slice_update_ok m _ _ (hx.symm ▸ hv)] at run
  cases run
  refine ⟨Slice.set_length ..,fun i _ j => ?_⟩
  simp only [visit,Slice.set_val_eq,hx,List.getElem?_eq_getElem hi,Option.some.injEq,exists_eq_left']
  by_cases h : i = idx.val
  · subst i
    simp [UScalar.val_or,vf,Nat.testBit_or]
  · simp [h,Ne.symm h]

abbrev Status := core.result.Result Unit ExecError
abbrev Machine (α : Type) := Bytes × Frames × Frames × Stack × Regs × α
abbrev Body := Machine Std.U32 → RustM (ControlFlow (Machine Std.U32) (Machine Status))

def dispatch (ns : Slice node.Node) (c : Bytes) (rf : Frames) (len : Std.U32)
    (s : CallStep) : Events :=
  if s.tag = bit_machine.STEP_GOTO then visit ns s.arg c rf len else fun _ _ => False

def observed (ns : Slice node.Node) : Machine Std.U32 → Events
  | (c,rf,_,cs,regs,n) =>
    if regs.stack_len > 0#u32 then
      if n = 0#u32 then fun _ _ => False
      else match cs.val[regs.stack_len.val - 1]? with
        | some s => dispatch ns c rf regs.read_len s
        | none => fun _ _ => False
    else fun _ _ => False

/-- A trace of the ordinary driver. No mask or instrumentation occurs in
the transition function or in the definition of an observation. -/
inductive Trace (ns : Slice node.Node) (body : Body) :
    Machine Std.U32 → Machine Status → Events → Prop where
  | stop {s z} : body s = ok (.done z) → Trace ns body s z (observed ns s)
  | next {s t z e} : body s = ok (.cont t) → Trace ns body t z e →
      Trace ns body s z (fun i j => observed ns s i j ∨ e i j)

theorem Trace.erase {body : Body} {s z e} (h : Trace ns body s z e) : loop body s = ok z := by
  induction h with
  | stop h => rw [loop.eq_1,h]
  | next h _ ih => rw [loop.eq_1,h]; exact ih

private theorem dispatch_refines (s : CallStep)
    (h : (if s.tag = bit_machine.STEP_GOTO then bit_machine.record_visit ns s.arg c rf len m
      else ok m) = ok m') : Reports m m' (dispatch ns c rf len s) := by
  unfold dispatch
  split at h <;> rename_i ht <;> simp only [ht,↓reduceIte]
  · exact record_visit_refines h
  · cases h; exact Reports.empty _

variable (profile : bit_machine.Environment) (tys : Slice types.TyEntry) (tl : Std.Usize) (nodes : Slice node.Node)
  (roots : Slice node.NodeRoots) (nl : Std.Usize) (wit word : Bytes)

def driver : Body := fun (c,rf,wf,cs,regs,n) =>
  bit_machine.run_loop.body profile tys tl nodes roots nl wit word c rf wf cs regs n

theorem tracked_loop_trace {wf : Frames} {cs : Stack} {regs : Regs} {n : Std.U32}
    {c' rf' wf' cs' regs' res}
    (run : bit_machine.run_tracked_loop profile tys tl nodes roots nl wit word c rf wf cs m regs n =
      ok (c',rf',wf',cs',m',regs',res)) :
    ∃ e, Trace nodes (driver profile tys tl nodes roots nl wit word)
      (c,rf,wf,cs,regs,n) (c',rf',wf',cs',regs',res) e ∧ Reports m m' e := by
  induction n using WellFounded.induction (measure (fun x : Std.U32 => x.val)).wf
      generalizing c rf wf cs m regs with
  | h n ih =>
    rw [bit_machine.run_tracked_loop,loop.eq_1] at run
    simp only [bit_machine.run_tracked_loop.body.eq_def profile _ _ _ _ _ _ _ c rf wf cs m regs n] at run
    by_cases hs : regs.stack_len > 0#u32
    case neg =>
      rw [if_neg hs] at run
      cases run
      refine ⟨_,.stop ?_,?_⟩
      · simp [driver,bit_machine.run_loop.body,hs]
      · simp only [observed,hs,↓reduceIte]; exact Reports.empty _
    rw [if_pos hs] at run
    by_cases hn : n = 0#u32
    · rw [if_pos hn] at run
      cases run
      refine ⟨_,.stop ?_,?_⟩
      · simp only [driver,bit_machine.run_loop.body,hs,hn,↓reduceIte]
      · simp only [observed,hs,hn,↓reduceIte]; exact Reports.empty _
    have pos : 0 < n.val := Nat.pos_of_ne_zero (fun he => hn (UScalar.eq_of_val_eq he))
    obtain ⟨k,hk,vk⟩ := u32_sub_ok (x := n) (y := 1#u32) pos
    obtain ⟨i,hi,vi⟩ := u32_sub_ok (x := regs.stack_len) (y := 1#u32) hs
    change i.val = regs.stack_len.val-1 at vi
    change k.val = n.val-1 at vk
    simp only [hn,↓reduceIte,hk,hi,bind_tc_ok,lift,slice_len_ok,ge_iff_le,
      UScalar.le_equiv,U32.cast_Usize_val_eq,Slice.len_val] at run
    by_cases h : cs.length ≤ i.val
    · rw [if_pos h] at run
      cases run
      refine ⟨_,.stop ?_,?_⟩
      · simp only [driver,bit_machine.run_loop.body,hs,hn,↓reduceIte,hk,hi,bind_tc_ok,
          lift,slice_len_ok,ge_iff_le,UScalar.le_equiv,U32.cast_Usize_val_eq,Slice.len_val,h]
      · simp only [observed,hs,hn,↓reduceIte,← vi,List.getElem?_eq_none h]
        exact Reports.empty _
    have hit := Nat.lt_of_not_ge h
    have atStep := slice_index_eq cs (U32.cast_Usize_val_eq i) hit
    let s := cs.val[i.val]
    have obs : observed nodes (c,rf,wf,cs,regs,n) = dispatch nodes c rf regs.read_len s := by
      simp only [observed,hs,hn,↓reduceIte,← vi,List.getElem?_eq_getElem hit,s]
    obtain ⟨mid,hm,_⟩ := WP.spec_imp_exists (record_visit_total nodes s.arg c rf regs.read_len m)
    let m1 := if s.tag = bit_machine.STEP_GOTO then mid else m
    have ev : (if s.tag = bit_machine.STEP_GOTO then
        bit_machine.record_visit nodes s.arg c rf regs.read_len m else ok m) = ok m1 := by
      unfold m1; split <;> first | exact hm | rfl
    clear_value m1
    have reports := dispatch_refines s ev
    rw [← obs] at reports
    obtain ⟨r,d,a,b,t,g,step⟩ := exec_step_total profile tys tl nodes roots nl wit word c rf wf cs
      { regs with stack_len := i } s
    dsimp only [s] at ev step
    simp only [h,↓reduceIte,atStep,bind_tc_ok,ev,step,Std.uncurry] at run
    cases r with
    | Err _ =>
      cases run
      refine ⟨_,.stop ?_,reports⟩
      simp only [driver,bit_machine.run_loop.body,hs,hn,↓reduceIte,hk,hi,bind_tc_ok,
        lift,slice_len_ok,ge_iff_le,UScalar.le_equiv,U32.cast_Usize_val_eq,Slice.len_val,h,
        atStep,step,Std.uncurry]
    | Ok _ =>
      obtain ⟨e,trace,rest⟩ := ih k (show k.val < n.val by omega) (c := d) (rf := a)
        (wf := b) (cs := t) (m := m1) (regs := g) run
      refine ⟨_,.next ?_ trace,reports.append rest⟩
      simp only [driver,bit_machine.run_loop.body,hs,hn,↓reduceIte,hk,hi,bind_tc_ok,
        lift,slice_len_ok,ge_iff_le,UScalar.le_equiv,U32.cast_Usize_val_eq,Slice.len_val,h,
        atStep,step,Std.uncurry]

/-- A successful trace starts with the root on the stack and one frame in
each direction. The widths are read from the actual input arena. -/
def Executed (root : Std.U32) (cells : Bytes) (reads writes : Frames) (calls : Stack)
    (fuel : Std.U32) (before after : Bytes) : Prop :=
  ∃ nd src tgt io a b t z e,
    bit_machine.node_at nodes nl root = ok (.Ok nd) ∧
    bit_machine.ty_width tys tl nd.src_ty = ok (.Ok src) ∧
    bit_machine.ty_width tys tl nd.tgt_ty = ok (.Ok tgt) ∧
    core.num.U32.checked_add src tgt = ok (.Some io) ∧
    Slice.update reads 0#usize ⟨0#u32,0#u32,src,0#u32⟩ = ok a ∧
    Slice.update writes 0#usize ⟨src,src,io,0#u32⟩ = ok b ∧
    Slice.update calls 0#usize ⟨bit_machine.STEP_GOTO,root⟩ = ok t ∧
    Trace nodes (driver profile tys tl nodes roots nl wit word)
      (cells,a,b,t,⟨io,1#u32,1#u32,1#u32⟩,fuel) z e ∧ Reports before after e

local macro "reject_if " run:ident c:term : tactic => `(tactic| (
  by_cases bad : $c
  · rw [if_pos bad] at $run ⊢
    cases ($run); exact ⟨rfl,fun _ h => nomatch h⟩
  rw [if_neg bad] at $run ⊢))

/-- Erasure preserves errors as well as successes and every workspace.
The extra capacity check in the tracked driver is essential. -/
theorem run_tracked_erases (root : Std.U32) (cells : Bytes) (reads writes : Frames)
    (calls : Stack) (fuel : Std.U32) (before : Bytes)
    {res c' a' b' t' after}
    (cap : nl.val ≤ before.length)
    (run : bit_machine.run_tracked profile tys tl nodes roots nl root wit word cells reads writes
      calls fuel before = ok (res,c',a',b',t',after)) :
    bit_machine.run profile tys tl nodes roots nl root wit word cells reads writes calls fuel =
      ok (res,c',a',b',t') ∧
    (∀ f, res = .Ok f → Executed profile tys tl nodes roots nl wit word root cells reads writes
      calls fuel before after) := by
  have enough : ¬ nl > Slice.len before := by rw [gt_iff_lt,UScalar.lt_equiv,Slice.len_val]; omega
  simp only [bit_machine.run,bit_machine.run_tracked,lift,slice_len_ok,bind_tc_ok,
    enough,↓reduceIte] at run ⊢
  reject_if run tl > Slice.len tys
  reject_if run nl > Slice.len nodes
  reject_if run nl > Slice.len roots
  reject_if run UScalar.cast .Usize root ≥ nl
  obtain ⟨nd,hnd,run⟩ := bind_success run
  rw [hnd,bind_tc_ok]
  cases nd with
  | Err _ => cases run; exact ⟨rfl,fun _ h => nomatch h⟩
  | Ok nd =>
    dsimp only at run ⊢
    obtain ⟨src,hs,run⟩ := bind_success run
    rw [hs,bind_tc_ok]
    cases src with
    | Err _ => cases run; exact ⟨rfl,fun _ h => nomatch h⟩
    | Ok src =>
      dsimp only at run ⊢
      obtain ⟨tgt,ht,run⟩ := bind_success run
      rw [ht,bind_tc_ok]
      cases tgt with
      | Err _ => cases run; exact ⟨rfl,fun _ h => nomatch h⟩
      | Ok tgt =>
        dsimp only at run ⊢
        obtain ⟨io,hi,run⟩ := bind_success run
        rw [hi,bind_tc_ok]
        cases io with
        | none => cases run; exact ⟨rfl,fun _ h => nomatch h⟩
        | some io =>
          dsimp only at run ⊢
          obtain ⟨fit,hf,run⟩ := bind_success run
          rw [hf,bind_tc_ok]
          cases fit
          · cases run; exact ⟨rfl,fun _ h => nomatch h⟩
          simp only [↓reduceIte] at run ⊢
          reject_if run Slice.len reads < 2#usize
          reject_if run Slice.len writes < 2#usize
          obtain ⟨empty,he,run⟩ := bind_success run
          rw [he,bind_tc_ok]
          reject_if run empty = true
          obtain ⟨a,ha,run⟩ := bind_success run
          obtain ⟨b,hb,run⟩ := bind_success run
          obtain ⟨t,hc,run⟩ := bind_success run
          obtain ⟨⟨d,x,y,u,m1,g,r⟩,hl,run⟩ := bind_success run
          obtain ⟨e,tr,obs⟩ := tracked_loop_trace profile tys tl nodes roots nl wit word hl
          have plain : bit_machine.run_loop profile tys tl nodes roots nl wit word cells a b t
              ⟨io,1#u32,1#u32,1#u32⟩ fuel = ok (d,x,y,u,g,r) := tr.erase
          have seen : Executed profile tys tl nodes roots nl wit word root cells reads writes
              calls fuel before m1 := ⟨_,_,_,_,_,_,_,_,_,hnd,hs,ht,hi,ha,hb,hc,tr,obs⟩
          simp only [ha,hb,hc,plain,bind_tc_ok,Std.uncurry] at run ⊢
          cases r <;> dsimp only at run ⊢
          all_goals repeat' first
            | (cases run; exact ⟨rfl,fun _ _ => seen⟩)
            | (split at run <;> rename_i h <;> simp only [h,Bool.false_eq_true,↓reduceIte])
            | (obtain ⟨v,hv,run⟩ := bind_success run; rw [hv,bind_tc_ok]; cases v <;> dsimp only at run ⊢)

theorem exec_into_tracked_erases (root : Std.U32) (cells : Bytes) (reads writes : Frames)
    (calls : Stack) (fuel : Std.U32) (before : Bytes)
    {res c' a' b' t' after}
    (cap : nl.val ≤ before.length)
    (run : bit_machine.exec_into_tracked tys tl nodes roots nl root wit word cells reads writes
      calls fuel before = ok (res,c',a',b',t',after)) :
    bit_machine.exec_into tys tl nodes roots nl root wit word cells reads writes calls fuel =
      ok (res,c',a',b',t') ∧
    (∀ f, res = .Ok f → Executed .Core tys tl nodes roots nl wit word root cells reads writes
      calls fuel before after) :=
  run_tracked_erases .Core _ _ _ _ _ _ _ _ _ _ _ _ _ _ cap run

theorem exec_into_bitcoin_tracked_erases (btc : jets.bitcoin.BitcoinRun) (root : Std.U32) (cells : Bytes) (reads writes : Frames)
    (calls : Stack) (fuel : Std.U32) (before : Bytes)
    {res c' a' b' t' after}
    (cap : nl.val ≤ before.length)
    (run : bit_machine.exec_into_bitcoin_tracked tys tl nodes roots nl root wit word cells reads writes
      calls fuel before btc = ok (res,c',a',b',t',after)) :
    bit_machine.exec_into_bitcoin tys tl nodes roots nl root wit word cells reads writes calls fuel btc =
      ok (res,c',a',b',t') ∧
    (∀ f, res = .Ok f → Executed (.Bitcoin btc) tys tl nodes roots nl wit word root cells reads writes
      calls fuel before after) :=
  run_tracked_erases (.Bitcoin btc) _ _ _ _ _ _ _ _ _ _ _ _ _ _ cap run

theorem exec_into_elements_tracked_erases (elm : jets.elements.ElementsRun) (root : Std.U32) (cells : Bytes) (reads writes : Frames)
    (calls : Stack) (fuel : Std.U32) (before : Bytes)
    {res c' a' b' t' after}
    (cap : nl.val ≤ before.length)
    (run : bit_machine.exec_into_elements_tracked tys tl nodes roots nl root wit word cells reads writes
      calls fuel before elm = ok (res,c',a',b',t',after)) :
    bit_machine.exec_into_elements tys tl nodes roots nl root wit word cells reads writes calls fuel elm =
      ok (res,c',a',b',t') ∧
    (∀ f, res = .Ok f → Executed (.Elements elm) tys tl nodes roots nl wit word root cells reads writes
      calls fuel before after) :=
  run_tracked_erases (.Elements elm) _ _ _ _ _ _ _ _ _ _ _ _ _ _ cap run

end SimplicityCore.Verification.BitMachine
