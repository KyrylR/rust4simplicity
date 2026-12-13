import SimplicityCore.Verification.CodecWire
import SimplicityCore.Verification.Consensus

/-! Refinement of branch-tracked Bit Machine execution for witness pruning and replay. -/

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

/-! ### Visit masks and single-step recording -/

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
    (m'.val[i]'(hi.trans_eq h.symm)).val.testBit j =
      true ↔ (m.val[i].val.testBit j = true ∨ e i j)

private theorem Reports.empty (m : Bytes) : Reports m m (fun _ _ => False) :=
  ⟨rfl, fun _ _ _ => by simp⟩

private theorem Reports.append {m n o : Bytes} {e f : Events}
    (a : Reports m n e) (b : Reports n o f) : Reports m o (fun i j => e i j ∨ f i j) := by
  obtain ⟨h, p⟩ := a
  obtain ⟨k, q⟩ := b
  exact ⟨k.trans h, fun i hi j => (q i (by rwa [h]) j).trans
    ((or_congr_left (p i hi j)).trans or_assoc)⟩

variable {ns : Slice node.Node} {m m' c : Bytes} {idx len : Std.U32} {rf : Frames}

/-- An unset bit in an initially empty mask excludes every occurrence of that event, even at shared nodes. -/
theorem Reports.exactly {e : Events} (h : Reports m m' e)
    (zero : ∀ i (hi : i < m.length), m.val[i] = 0#u8) (i : Nat) (hi : i < m.length) (j : Nat) :
    (m'.val[i]?.getD 0#u8).val.testBit j = true ↔ e i j := by
  obtain ⟨len, bits⟩ := h
  rw [List.getElem?_eq_getElem (hi.trans_eq len.symm),
    Option.getD_some, bits i hi, zero i hi]
  simp only [show (0#u8).val = 0 from rfl, Nat.zero_testBit, Bool.false_eq_true, false_or]

theorem check_coverage_on_trace {e : Events} (h : Reports m m' e)
    (zero : ∀ i (hi : i < m.length), m.val[i] = 0#u8)
    {n : Std.Usize} (hn : n.val ≤ ns.length) (hm : n.val ≤ m.length) :
    admission.check_coverage ns n m' = ok (.Ok ()) ↔
      ∀ i, i < n.val → e i 0 ∧
        ((ns.val[i]?).map node.Node.op = some node.OP_CASE → e i 1 ∧ e i 2) := by
  rw [Admission.check_coverage_refines, Admission.Coverage, and_iff_right hn,
    and_iff_right (hm.trans h.choose.ge)]
  exact forall_congr' fun i => forall_congr' fun hi => by
    simp only [Simplicity.Admission.covered,
      h.exactly zero i (hi.trans_le hm)]

private theorem visit_exec_val {v : Std.U8} (h : ok admission.VISIT_EXEC = ok v) : v.val = 1 := by
  cases h
  unfold admission.VISIT_EXEC
  decide

theorem record_visit_refines (run : bit_machine.record_visit ns idx c rf len m = ok m') :
    Reports m m' (visit ns idx c rf len) := by
  simp only [bit_machine.record_visit, lift, slice_len_ok, bind_tc_ok, ge_iff_le, UScalar.le_equiv,
    Slice.len_val, U32.cast_Usize_val_eq] at run
  split at run
  · rename_i hm
    cases run
    exact ⟨rfl, fun i hi j => by simp [visit, show i ≠ idx.val by omega]⟩
  rename_i hm
  split at run
  · rename_i hn
    cases run
    exact ⟨rfl, fun i hi j => by simp [visit, List.getElem?_eq_none hn]⟩
  rename_i hn

  have hi := Nat.lt_of_not_ge hn
  have hv := Nat.lt_of_not_ge hm
  have hx := U32.cast_Usize_val_eq idx
  simp only [slice_index_eq ns hx hi, slice_index_eq m hx hv, bind_tc_ok] at run
  obtain ⟨v, ev, run⟩ := bind_success run

  have vf : v.val = flags ns.val[idx.val] c rf len := by
    unfold flags
    split at ev <;> rename_i h <;> simp only [h, ↓reduceIte]
    · obtain ⟨r, hr⟩ := top_total rf len
      simp only [hr, bind_tc_ok] at ev ⊢
      cases r with
      | Err _ => exact visit_exec_val ev
      | Ok f =>
        obtain ⟨z, hz⟩ := get_bit_total c f.cursor
        simp only [hz, bind_tc_ok] at ev ⊢
        cases z with
        | Err _ => exact visit_exec_val ev
        | Ok bit =>
          dsimp only at ev ⊢
          split at ev
          all_goals
            rename_i hb
            simp only [hb, ↓reduceIte, bind_tc_ok] at ev ⊢
            cases ev
          · unfold admission.VISIT_EXEC admission.VISIT_LEFT
            decide
          · unfold admission.VISIT_EXEC admission.VISIT_RIGHT
            decide
    · exact visit_exec_val ev

  rw [slice_update_ok m _ _ (hx.symm ▸ hv)] at run
  cases run
  refine ⟨Slice.set_length .., fun i _ j => ?_⟩
  simp only [visit, Slice.set_val_eq, hx, List.getElem?_eq_getElem hi, Option.some.injEq, exists_eq_left']
  by_cases h : i = idx.val
  · subst i
    simp [UScalar.val_or, vf, Nat.testBit_or]
  · simp [h, Ne.symm h]

/-! ### Traced loop execution -/

abbrev Status := core.result.Result Unit ExecError
abbrev Machine (α : Type) := Bytes × Frames × Frames × Stack × Regs × α
abbrev Body := Machine Std.U32 → RustM (ControlFlow (Machine Std.U32) (Machine Status))

def dispatch (ns : Slice node.Node) (c : Bytes) (rf : Frames) (len : Std.U32)
    (s : CallStep) : Events :=
  if s.tag = bit_machine.STEP_GOTO then visit ns s.arg c rf len else fun _ _ => False

def observed (ns : Slice node.Node) : Machine Std.U32 → Events
  | (c, rf, _, cs, regs, n) =>
    match decide (regs.stack_len > 0#u32), decide (n = 0#u32), cs.val[regs.stack_len.val - 1]? with
    | true, false, some s => dispatch ns c rf regs.read_len s
    | _, _, _ => fun _ _ => False

/-- The ordinary loop records a trace without consulting the visit mask. -/
inductive Trace (ns : Slice node.Node) (body : Body) :
    Machine Std.U32 → Machine Status → Events → Prop where
  | stop {s z} : body s = ok (.done z) → Trace ns body s z (observed ns s)
  | next {s t z e} : body s = ok (.cont t) → Trace ns body t z e →
      Trace ns body s z (fun i j => observed ns s i j ∨ e i j)

theorem Trace.erase {body : Body} {s z e} (h : Trace ns body s z e) : loop body s = ok z := by
  induction h with
  | stop h => exact Internal.loop_done h
  | next h _ ih => exact (Internal.loop_cont h).trans ih

private theorem dispatch_refines (s : CallStep) (m : Bytes) :
    ∃ m', (if s.tag = bit_machine.STEP_GOTO then bit_machine.record_visit ns s.arg c rf len m
      else ok m) = ok m' ∧ Reports m m' (dispatch ns c rf len s) := by
  unfold dispatch
  split
  · obtain ⟨m', h, _⟩ := WP.spec_imp_exists (record_visit_total ns s.arg c rf len m)
    exact ⟨m', h, record_visit_refines h⟩
  · exact ⟨m, rfl, Reports.empty _⟩

variable (profile : bit_machine.Environment) (tys : Slice types.TyEntry) (tl : Std.Usize) (nodes : Slice node.Node)
  (roots : Slice node.NodeRoots) (nl : Std.Usize) (wit word : Bytes)

def driver : Body := fun (c, rf, wf, cs, regs, n) =>
  bit_machine.run_loop.body profile tys tl nodes roots nl wit word c rf wf cs regs n

theorem tracked_loop_trace {wf : Frames} {cs : Stack} {regs : Regs} {n : Std.U32}
    {c' rf' wf' cs' regs' res}
    (run : bit_machine.run_tracked_loop profile tys tl nodes roots nl wit word c rf wf cs m regs n =
      ok (c', rf', wf', cs', m', regs', res)) :
    ∃ e, Trace nodes (driver profile tys tl nodes roots nl wit word)
      (c, rf, wf, cs, regs, n) (c', rf', wf', cs', regs', res) e ∧ Reports m m' e := by
  induction n using WellFounded.induction (measure (fun x : Std.U32 => x.val)).wf
      generalizing c rf wf cs m regs with
  | h n ih =>
    rw [bit_machine.run_tracked_loop, loop.eq_1] at run
    simp only [bit_machine.run_tracked_loop.body.eq_def profile _ _ _ _ _ _ _ c rf wf cs m regs n] at run

    by_cases hs : regs.stack_len > 0#u32
    · rw [if_pos hs] at run
      by_cases hn : n = 0#u32
      · rw [if_pos hn] at run
        cases run
        exact ⟨_, .stop (by simp only [driver, bit_machine.run_loop.body, hs, hn, ↓reduceIte]),
          by simpa only [observed, hs, hn, decide_true] using Reports.empty _⟩

      have hn_pos : 0 < n.val := Nat.pos_of_ne_zero fun he => hn (UScalar.eq_of_val_eq he)
      obtain ⟨k, hk, vk⟩ := u32_sub_ok (x := n) (y := 1#u32) hn_pos
      obtain ⟨i, hi, vi⟩ := u32_sub_ok (x := regs.stack_len) (y := 1#u32) hs
      change i.val = regs.stack_len.val - 1 at vi
      change k.val = n.val - 1 at vk
      simp only [hn, ↓reduceIte, hk, hi, bind_tc_ok, lift, slice_len_ok, ge_iff_le,
        UScalar.le_equiv, U32.cast_Usize_val_eq, Slice.len_val] at run

      by_cases h : cs.length ≤ i.val
      · rw [if_pos h] at run
        cases run
        exact ⟨_, .stop (by simp only [driver, bit_machine.run_loop.body, hs, hn, ↓reduceIte, hk, hi,
            bind_tc_ok, lift, slice_len_ok, ge_iff_le, UScalar.le_equiv, U32.cast_Usize_val_eq, Slice.len_val, h]),
          by simpa only [observed, hs, hn, decide_true, decide_false, ← vi, List.getElem?_eq_none h] using Reports.empty _⟩

      have hit := Nat.lt_of_not_ge h
      have atStep := slice_index_eq cs (U32.cast_Usize_val_eq i) hit
      let s := cs.val[i.val]
      have obs : observed nodes (c, rf, wf, cs, regs, n) = dispatch nodes c rf regs.read_len s := by
        simp only [observed, hs, hn, decide_true, decide_false, ← vi, List.getElem?_eq_getElem hit, s]
      obtain ⟨m1, ev, reports⟩ := dispatch_refines (ns := nodes) (c := c) (rf := rf) (len := regs.read_len) s m
      rw [← obs] at reports

      obtain ⟨r, d, a, b, t, g, step⟩ := exec_step_total profile tys tl nodes roots nl wit word c rf wf cs
        { regs with stack_len := i } s
      dsimp only [s] at ev step
      simp only [h, ↓reduceIte, atStep, bind_tc_ok, ev, step, Std.uncurry] at run
      have plain : driver profile tys tl nodes roots nl wit word (c, rf, wf, cs, regs, n) =
          ok (match r with
            | .Err e => .done (d, a, b, t, g, .Err e)
            | .Ok _ => .cont (d, a, b, t, g, k)) := by
        simp only [driver, bit_machine.run_loop.body, hs, hn, ↓reduceIte, hk, hi, bind_tc_ok,
          lift, slice_len_ok, ge_iff_le, UScalar.le_equiv, U32.cast_Usize_val_eq, Slice.len_val, h,
          atStep, step, Std.uncurry]
        cases r <;> rfl

      cases r with
      | Err e =>
        cases run
        exact ⟨_, .stop plain, reports⟩
      | Ok _ =>
        obtain ⟨e, trace, rest⟩ := ih k (show k.val < n.val by omega)
          (c := d) (rf := a) (wf := b) (cs := t) (m := m1) (regs := g) run
        exact ⟨_, .next plain trace, reports.append rest⟩

    · rw [if_neg hs] at run
      cases run
      exact ⟨_, .stop (by simp [driver, bit_machine.run_loop.body, hs]),
        by simpa only [observed, hs, decide_false] using Reports.empty _⟩

/-! ### Erasure to the plain driver -/

/-- A successful trace starts with the root on the stack and one frame in each direction.
The input arena determines both frame widths. -/
def Executed (root : Std.U32) (cells : Bytes) (reads writes : Frames) (calls : Stack)
    (fuel : Std.U32) (before after : Bytes) : Prop :=
  ∃ nd src tgt io a b t z e,
    bit_machine.node_at nodes nl root = ok (.Ok nd) ∧
    bit_machine.ty_width tys tl nd.src_ty = ok (.Ok src) ∧
    bit_machine.ty_width tys tl nd.tgt_ty = ok (.Ok tgt) ∧
    core.num.U32.checked_add src tgt = ok (.Some io) ∧
    Slice.update reads 0#usize ⟨0#u32, 0#u32, src, 0#u32⟩ = ok a ∧
    Slice.update writes 0#usize ⟨src, src, io, 0#u32⟩ = ok b ∧
    Slice.update calls 0#usize ⟨bit_machine.STEP_GOTO, root⟩ = ok t ∧
    Trace nodes (driver profile tys tl nodes roots nl wit word)
      (cells, a, b, t, ⟨io, 1#u32, 1#u32, 1#u32⟩, fuel) z e ∧ Reports before after e

local macro "reject_if " run:ident c:term : tactic => `(tactic| (
  by_cases bad : $c
  · rw [if_pos bad] at $run ⊢
    cases ($run)
    exact ⟨rfl, fun _ h => nomatch h⟩
  rw [if_neg bad] at $run ⊢))

local macro "step_res " run:ident v:ident h:ident : tactic => `(tactic| (
  obtain ⟨($v | _), $h, $run⟩ := bind_success $run
  swap
  · rw [$h:term, bind_tc_ok]
    dsimp only at $run ⊢
    cases ($run)
    exact ⟨rfl, fun _ h => nomatch h⟩
  rw [$h:term, bind_tc_ok]
  dsimp only at $run ⊢))

section Erasure

variable (btc : jets.bitcoin.BitcoinRun) (elm : jets.elements.ElementsRun)
    (root : Std.U32) (cells : Bytes) (reads writes : Frames) (calls : Stack)
    (fuel : Std.U32) (before : Bytes) {res : core.result.Result Frame ExecError}
    {c' : Slice Std.U8} {a' b' : Slice Frame} {t' : Slice CallStep} {after : Slice Std.U8}
    (cap : nl.val ≤ before.length)
include cap

/-- Erasure preserves errors as well as successes and every workspace.
The extra capacity check in the tracked driver is essential. -/
theorem run_tracked_erases
    (run : bit_machine.run_tracked profile tys tl nodes roots nl root wit word cells reads writes
      calls fuel before = ok (res, c', a', b', t', after)) :
    bit_machine.run profile tys tl nodes roots nl root wit word cells reads writes calls fuel =
      ok (res, c', a', b', t') ∧
    (∀ f, res = .Ok f → Executed profile tys tl nodes roots nl wit word root cells reads writes
      calls fuel before after) := by
  have enough : ¬ nl > Slice.len before := by
    rw [gt_iff_lt, UScalar.lt_equiv, Slice.len_val]
    omega
  simp only [bit_machine.run, bit_machine.run_tracked, lift, slice_len_ok, bind_tc_ok,
    enough, ↓reduceIte] at run ⊢

  reject_if run tl > Slice.len tys
  reject_if run nl > Slice.len nodes
  reject_if run nl > Slice.len roots
  reject_if run UScalar.cast .Usize root ≥ nl
  step_res run nd hnd
  step_res run src hs
  step_res run tgt ht

  obtain ⟨io, hi, run⟩ := bind_success run
  rw [hi, bind_tc_ok]
  cases io with
  | none =>
    cases run
    exact ⟨rfl, fun _ h => nomatch h⟩
  | some io =>
    dsimp only at run ⊢
    obtain ⟨fit, hf, run⟩ := bind_success run
    rw [hf, bind_tc_ok]
    cases fit
    · cases run
      exact ⟨rfl, fun _ h => nomatch h⟩

    simp only [↓reduceIte] at run ⊢
    reject_if run Slice.len reads < 2#usize
    reject_if run Slice.len writes < 2#usize
    obtain ⟨empty, he, run⟩ := bind_success run
    rw [he, bind_tc_ok]
    reject_if run empty = true

    obtain ⟨a, ha, run⟩ := bind_success run
    obtain ⟨b, hb, run⟩ := bind_success run
    obtain ⟨t, hc, run⟩ := bind_success run
    obtain ⟨⟨d, x, y, u, m1, g, r⟩, hl, run⟩ := bind_success run
    obtain ⟨e, tr, obs⟩ := tracked_loop_trace profile tys tl nodes roots nl wit word hl
    have plain : bit_machine.run_loop profile tys tl nodes roots nl wit word cells a b t
        ⟨io, 1#u32, 1#u32, 1#u32⟩ fuel = ok (d, x, y, u, g, r) := tr.erase
    have seen : Executed profile tys tl nodes roots nl wit word root cells reads writes
        calls fuel before m1 := ⟨_, _, _, _, _, _, _, _, _, hnd, hs, ht, hi, ha, hb, hc, tr, obs⟩

    simp only [ha, hb, hc, plain, bind_tc_ok, Std.uncurry] at run ⊢
    cases r <;> dsimp only at run ⊢
    all_goals repeat' first
      | (cases run
         exact ⟨rfl, fun _ _ => seen⟩)
      | (split at run <;> (
          rename_i h
          first | rw [if_pos h] | rw [if_neg h]))
      | (obtain ⟨v, hv, run⟩ := bind_success run
         rw [hv, bind_tc_ok]
         cases v <;> dsimp only at run ⊢)

-- The three public entry points specialize the same erasure result.
local macro "erasure " thm:ident tracked:ident plain:ident
    "(" env:ident* ")" profileArg:term : command => do
  let run := Lean.mkIdent `run
  `(theorem $thm
      ($run : $tracked tys tl nodes roots nl root wit word cells reads writes calls fuel before $env* =
        ok (res, c', a', b', t', after)) :
      $plain tys tl nodes roots nl root wit word cells reads writes calls fuel $env* = ok (res, c', a', b', t') ∧
      (∀ f, res = .Ok f → Executed $profileArg tys tl nodes roots nl wit word root cells reads writes
        calls fuel before after) :=
    run_tracked_erases $profileArg _ _ _ _ _ _ _ _ _ _ _ _ _ _ cap $run)

erasure exec_into_tracked_erases bit_machine.exec_into_tracked bit_machine.exec_into () .Core
erasure exec_into_bitcoin_tracked_erases bit_machine.exec_into_bitcoin_tracked
  bit_machine.exec_into_bitcoin (btc) (.Bitcoin btc)
erasure exec_into_elements_tracked_erases bit_machine.exec_into_elements_tracked
  bit_machine.exec_into_elements (elm) (.Elements elm)

end Erasure

end SimplicityCore.Verification.BitMachine
