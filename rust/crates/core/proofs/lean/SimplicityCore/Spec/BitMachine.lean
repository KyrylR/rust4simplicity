namespace Simplicity

namespace BitMachine

/-! ### Cells, frames, and machine states -/

/-- A single cell on a Bit Machine frame: `some b` is a defined bit and `none`
is an uninitialized (padding/skipped) cell. -/
abbrev Cell := Option Bool

/-- Append-only write frame: `writeData` holds cells already written before the
cursor in reverse order, and `writeEmpty` is the number of remaining empty cells
after the cursor (matching Coq `BitMachine.WriteFrame`). -/
structure WriteFrame where
  writeData : List Cell
  writeEmpty : Nat
  deriving DecidableEq, Repr

/-- Total cell capacity of a write frame. -/
@[simp]
def writeSize (wf : WriteFrame) : Nat :=
  wf.writeData.length + wf.writeEmpty

/-- Fresh empty write frame of `n` cells. -/
@[simp]
def newWriteFrame (n : Nat) : WriteFrame := ⟨[], n⟩

/-- Completely filled write frame storing `l` in forward order (reversed
internally to match the zipper convention). -/
@[simp]
def fullWriteFrame (l : List Cell) : WriteFrame := ⟨l.reverse, 0⟩

theorem fullWriteFrame_size (l : List Cell) : writeSize (fullWriteFrame l) = l.length := by
  simp only [writeSize, fullWriteFrame, List.length_reverse, Nat.add_zero]

/-- Zipper read frame: `prevData` holds cells before the cursor in reverse
order, and `nextData` holds cells from the cursor onward in forward order
(matching Coq `BitMachine.ReadFrame`). -/
structure ReadFrame where
  prevData : List Cell
  nextData : List Cell
  deriving DecidableEq, Repr

/-- Total cell count of a read frame. -/
@[simp]
def readSize (rf : ReadFrame) : Nat :=
  rf.prevData.length + rf.nextData.length

/-- Read frame initialized with cursor at the beginning of `l`. -/
@[simp]
def setFrame (l : List Cell) : ReadFrame := ⟨[], l⟩

theorem setFrame_size (l : List Cell) : readSize (setFrame l) = l.length := by
  simp only [readSize, setFrame, List.length_nil, Nat.zero_add]

/-- Full running state of the Bit Machine with non-empty read and write frame
stacks (matching Coq `BitMachine.RunState`). -/
structure RunState where
  inactiveReadFrames : List ReadFrame
  activeReadFrame : ReadFrame
  activeWriteFrame : WriteFrame
  inactiveWriteFrames : List WriteFrame
  deriving DecidableEq, Repr

/-- Pure-`Init` sum of a list of natural numbers. -/
@[simp]
def natSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + natSum xs

/-- Total number of allocated cells across all read and write frames. -/
def runStateCells (s : RunState) : Nat :=
  natSum (s.inactiveReadFrames.map readSize) +
  readSize s.activeReadFrame +
  writeSize s.activeWriteFrame +
  natSum (s.inactiveWriteFrames.map writeSize)

/-- Total number of live frames across both stacks (at least 2 for the active
read and write frames). -/
def runStateFrames (s : RunState) : Nat :=
  s.inactiveReadFrames.length + 1 + 1 + s.inactiveWriteFrames.length

/-- Frame-size shape of a `RunState`, abstracting away cell contents and cursor
positions (matching Coq `BitMachine.RunStateShape`). -/
structure RunStateShape where
  inactiveReadFrameSizes : List Nat
  activeReadFrameSize : Nat
  activeWriteFrameSize : Nat
  inactiveWriteFrameSizes : List Nat
  deriving DecidableEq, Repr

/-- Extract the frame-size shape of a `RunState`. -/
def runStateShape (s : RunState) : RunStateShape where
  inactiveReadFrameSizes := s.inactiveReadFrames.map readSize
  activeReadFrameSize := readSize s.activeReadFrame
  activeWriteFrameSize := writeSize s.activeWriteFrame
  inactiveWriteFrameSizes := s.inactiveWriteFrames.map writeSize

theorem runStateCells_of_shape_eq {s₁ s₂ : RunState}
    (h : runStateShape s₁ = runStateShape s₂) :
    runStateCells s₁ = runStateCells s₂ := by
  have h1 := congrArg RunStateShape.inactiveReadFrameSizes h
  have h2 := congrArg RunStateShape.activeReadFrameSize h
  have h3 := congrArg RunStateShape.activeWriteFrameSize h
  have h4 := congrArg RunStateShape.inactiveWriteFrameSizes h
  simp only [runStateShape] at h1 h2 h3 h4
  simp only [runStateCells, h1, h2, h3, h4]

theorem runStateFrames_of_shape_eq {s₁ s₂ : RunState}
    (h : runStateShape s₁ = runStateShape s₂) :
    runStateFrames s₁ = runStateFrames s₂ := by
  have h1 := congrArg (List.length ∘ RunStateShape.inactiveReadFrameSizes) h
  have h4 := congrArg (List.length ∘ RunStateShape.inactiveWriteFrameSizes) h
  simp only [Function.comp, runStateShape, List.length_map] at h1 h4
  simp only [runStateFrames, h1, h4]

/-! ### Local state, framing contexts, and read-frame framing -/

/-- Surrounding Bit Machine context outside the focused local slice. -/
abbrev Context := RunState

/-- Minimal initial context with empty active read and write frames and no
inactive frames. -/
def emptyCtx : Context := ⟨[], setFrame [], newWriteFrame 0, []⟩

theorem emptyCtx_cells : runStateCells emptyCtx = 0 := rfl

theorem emptyCtx_frames : runStateFrames emptyCtx = 2 := rfl

/-- Focused local slice of active read input and active write output (matching
Coq `BitMachine.LocalState`). -/
structure LocalState where
  readLocalState : List Cell
  writeLocalState : WriteFrame
  deriving DecidableEq, Repr

/-- Embed a focused `LocalState` into a surrounding `Context`. -/
def fillContext (ctx : Context) (ls : LocalState) : RunState where
  inactiveReadFrames := ctx.inactiveReadFrames
  activeReadFrame :=
    ⟨ctx.activeReadFrame.prevData, ls.readLocalState ++ ctx.activeReadFrame.nextData⟩
  activeWriteFrame :=
    ⟨ls.writeLocalState.writeData ++ ctx.activeWriteFrame.writeData,
     ls.writeLocalState.writeEmpty + ctx.activeWriteFrame.writeEmpty⟩
  inactiveWriteFrames := ctx.inactiveWriteFrames

/-- Monoidal composition of local states (`ls₂` focused inside relative context
`ls₁`, matching Coq `BitMachine.appendLocalState`). -/
def appendLocalState (ls₁ ls₂ : LocalState) : LocalState where
  readLocalState := ls₂.readLocalState ++ ls₁.readLocalState
  writeLocalState :=
    ⟨ls₂.writeLocalState.writeData ++ ls₁.writeLocalState.writeData,
     ls₂.writeLocalState.writeEmpty + ls₁.writeLocalState.writeEmpty⟩

/-- Right monoid action law for `fillContext` and `appendLocalState`. -/
theorem context_action (ctx : Context) (ls₁ ls₂ : LocalState) :
    fillContext (fillContext ctx ls₁) ls₂ = fillContext ctx (appendLocalState ls₁ ls₂) := by
  simp only [fillContext, appendLocalState, List.append_assoc, Nat.add_assoc]

/-- Embed a focused read-frame zipper fragment into a surrounding `Context`
(matching Coq `BitMachine.fillReadFrame`). -/
def fillReadFrame (ctx : Context) (rf : ReadFrame) : RunState where
  inactiveReadFrames := ctx.inactiveReadFrames
  activeReadFrame :=
    ⟨rf.prevData ++ ctx.activeReadFrame.prevData, rf.nextData ++ ctx.activeReadFrame.nextData⟩
  activeWriteFrame := ctx.activeWriteFrame
  inactiveWriteFrames := ctx.inactiveWriteFrames

theorem fillContext_cells (ctx : Context) (ls : LocalState) :
    runStateCells (fillContext ctx ls) =
      runStateCells ctx + ls.readLocalState.length + writeSize ls.writeLocalState := by
  simp only [runStateCells, fillContext, readSize, writeSize, List.length_append]
  omega

theorem fillContext_frames (ctx : Context) (ls : LocalState) :
    runStateFrames (fillContext ctx ls) = runStateFrames ctx := rfl

/-! ### 3-valued execution outcome, instruction set, and semantics -/

/-- Outcome of executing a Bit Machine program from a `RunState`. -/
inductive Outcome where
  | running (s : RunState)
  /-- Clean semantic abort (`fail`, pruned assertion branch, or failing jet). -/
  | aborted
  /-- Invalid or out-of-bounds machine state (unreachable for well-typed
  translated Simplicity programs). -/
  | crashed
  deriving DecidableEq, Repr

/-- Three-way result of a jet evaluator on raw input cells: `ok out` produces
output cells, `abort` signals a semantic jet failure, and `crash` signals a
malformed/ill-typed input encoding (impossible on well-typed runs). -/
inductive JetResult where
  | ok (out : List Cell)
  | abort
  | crash

/-- Bit Machine instruction tree covering Coq's core primitives plus
`writeCells` (for `witness`, `word`, and `disconnect` CMR injection) and
`callJet` (for jet execution). -/
inductive Program where
  | nop
  | write (b : Bool)
  | skip (n : Nat)
  | copy (n : Nat)
  | fwd (n : Nat)
  | bwd (n : Nat)
  | newFrame (n : Nat)
  | moveFrame
  | dropFrame
  | abort
  | writeCells (cs : List Cell)
  | callJet (inBits outBits : Nat) (fn : List Cell → JetResult)
  | seq (p q : Program)
  | branch (p q : Program)

scoped infixl:40 " ;;; " => Program.seq

/-- Temporarily advance the active read-frame cursor by `n` cells while running
`p`, then move it back by `n` cells (matching Coq `BitMachine.bump`). -/
def bump (n : Nat) (p : Program) : Program :=
  .fwd n ;;; p ;;; .bwd n

/-- Deterministic operational semantics of a Bit Machine `Program`. -/
def exec : Program → RunState → Outcome
  | .nop, s => .running s
  | .write b, s =>
      if 1 ≤ s.activeWriteFrame.writeEmpty then
        .running
          { s with activeWriteFrame :=
              ⟨some b :: s.activeWriteFrame.writeData, s.activeWriteFrame.writeEmpty - 1⟩ }
      else
        .crashed
  | .skip n, s =>
      if n ≤ s.activeWriteFrame.writeEmpty then
        .running
          { s with activeWriteFrame :=
              ⟨List.replicate n none ++ s.activeWriteFrame.writeData,
               s.activeWriteFrame.writeEmpty - n⟩ }
      else
        .crashed
  | .copy n, s =>
      if n ≤ s.activeReadFrame.nextData.length ∧ n ≤ s.activeWriteFrame.writeEmpty then
        let bits := s.activeReadFrame.nextData.take n
        .running
          { s with activeWriteFrame :=
              ⟨bits.reverse ++ s.activeWriteFrame.writeData,
               s.activeWriteFrame.writeEmpty - n⟩ }
      else
        .crashed
  | .fwd n, s =>
      if n ≤ s.activeReadFrame.nextData.length then
        let bits := s.activeReadFrame.nextData.take n
        let rest := s.activeReadFrame.nextData.drop n
        .running
          { s with activeReadFrame := ⟨bits.reverse ++ s.activeReadFrame.prevData, rest⟩ }
      else
        .crashed
  | .bwd n, s =>
      if n ≤ s.activeReadFrame.prevData.length then
        let bits := s.activeReadFrame.prevData.take n
        let rest := s.activeReadFrame.prevData.drop n
        .running
          { s with activeReadFrame := ⟨rest, bits.reverse ++ s.activeReadFrame.nextData⟩ }
      else
        .crashed
  | .newFrame n, s =>
      .running ⟨s.inactiveReadFrames, s.activeReadFrame,
        newWriteFrame n, s.activeWriteFrame :: s.inactiveWriteFrames⟩
  | .moveFrame, s =>
      match s.activeWriteFrame, s.inactiveWriteFrames with
      | ⟨wd, 0⟩, awf :: iwf =>
          .running ⟨s.activeReadFrame :: s.inactiveReadFrames, setFrame wd.reverse, awf, iwf⟩
      | _, _ => .crashed
  | .dropFrame, s =>
      match s.inactiveReadFrames with
      | arf :: irf => .running ⟨irf, arf, s.activeWriteFrame, s.inactiveWriteFrames⟩
      | [] => .crashed
  | .abort, _ => .aborted
  | .writeCells cs, s =>
      if cs.length ≤ s.activeWriteFrame.writeEmpty then
        .running
          { s with activeWriteFrame :=
              ⟨cs.reverse ++ s.activeWriteFrame.writeData,
               s.activeWriteFrame.writeEmpty - cs.length⟩ }
      else
        .crashed
  | .callJet inBits outBits fn, s =>
      if inBits ≤ s.activeReadFrame.nextData.length ∧ outBits ≤ s.activeWriteFrame.writeEmpty then
        match fn (s.activeReadFrame.nextData.take inBits) with
        | .abort => .aborted
        | .crash => .crashed
        | .ok out =>
            if out.length = outBits then
              .running
                { s with activeWriteFrame :=
                    ⟨out.reverse ++ s.activeWriteFrame.writeData,
                     s.activeWriteFrame.writeEmpty - outBits⟩ }
            else
              .crashed
      else
        .crashed
  | .seq p q, s =>
      match exec p s with
      | .running s' => exec q s'
      | .aborted => .aborted
      | .crashed => .crashed
  | .branch p q, s =>
      match s.activeReadFrame.nextData with
      | some false :: _ => exec p s
      | some true :: _ => exec q s
      | _ => .crashed

/-! ### Framing and local-correctness lemmas -/

theorem nop_correct (s : RunState) : exec .nop s = .running s := rfl

theorem write_correct (b : Bool) (ctx : Context) :
    exec (.write b) (fillContext ctx ⟨[], newWriteFrame 1⟩) =
      .running (fillContext ctx ⟨[], fullWriteFrame [some b]⟩) := by
  simp only [exec, fillContext, newWriteFrame, fullWriteFrame, List.nil_append, List.reverse_cons,
    List.reverse_nil, List.cons_append, Nat.zero_add, Nat.le_add_right, ite_true,
    Nat.add_sub_cancel_left]

theorem skip_correct (n : Nat) (ctx : Context) :
    exec (.skip n) (fillContext ctx ⟨[], newWriteFrame n⟩) =
      .running (fillContext ctx ⟨[], fullWriteFrame (List.replicate n none)⟩) := by
  simp only [exec, fillContext, newWriteFrame, fullWriteFrame, List.nil_append,
    List.reverse_replicate, Nat.zero_add, Nat.le_add_right, ite_true, Nat.add_sub_cancel_left]

theorem copy_correct (l : List Cell) (ctx : Context) :
    exec (.copy l.length) (fillContext ctx ⟨l, newWriteFrame l.length⟩) =
      .running (fillContext ctx ⟨l, fullWriteFrame l⟩) := by
  simp only [exec, fillContext, newWriteFrame, fullWriteFrame, List.nil_append, List.length_append,
    Nat.zero_add, Nat.le_add_right, and_self, ite_true, List.take_left, Nat.add_sub_cancel_left]

theorem fwd_correct (l : List Cell) (ctx : Context) :
    exec (.fwd l.length) (fillReadFrame ctx ⟨[], l⟩) =
      .running (fillReadFrame ctx ⟨l.reverse, []⟩) := by
  simp only [exec, fillReadFrame, List.nil_append, List.length_append, Nat.le_add_right, ite_true,
    List.take_left, List.drop_left]

theorem bwd_correct (l : List Cell) (ctx : Context) :
    exec (.bwd l.length) (fillReadFrame ctx ⟨l.reverse, []⟩) =
      .running (fillReadFrame ctx ⟨[], l⟩) := by
  have htake : (l.reverse ++ ctx.activeReadFrame.prevData).take l.length = l.reverse := by
    simpa only [List.length_reverse] using
      List.take_left (l₁ := l.reverse) (l₂ := ctx.activeReadFrame.prevData)
  have hdrop : (l.reverse ++ ctx.activeReadFrame.prevData).drop l.length =
      ctx.activeReadFrame.prevData := by
    simpa only [List.length_reverse] using
      List.drop_left (l₁ := l.reverse) (l₂ := ctx.activeReadFrame.prevData)
  simp only [exec, fillReadFrame, List.nil_append, List.length_append, List.length_reverse,
    Nat.le_add_right, ite_true, htake, hdrop, List.reverse_reverse]

theorem newFrame_correct (n : Nat) (s : RunState) :
    exec (.newFrame n) s =
      .running ⟨s.inactiveReadFrames, s.activeReadFrame,
        newWriteFrame n, s.activeWriteFrame :: s.inactiveWriteFrames⟩ := rfl

theorem moveFrame_correct (l : List Cell) (irf : List ReadFrame) (arf : ReadFrame)
    (awf : WriteFrame) (iwf : List WriteFrame) :
    exec .moveFrame ⟨irf, arf, fullWriteFrame l, awf :: iwf⟩ =
      .running ⟨arf :: irf, setFrame l, awf, iwf⟩ := by
  simp only [exec, fullWriteFrame, setFrame, List.reverse_reverse]

theorem dropFrame_correct (rf : ReadFrame) (s : RunState) :
    exec .dropFrame
      ⟨s.activeReadFrame :: s.inactiveReadFrames, rf, s.activeWriteFrame, s.inactiveWriteFrames⟩ =
      .running s := rfl

theorem abort_correct (s : RunState) : exec .abort s = .aborted := rfl

theorem writeCells_correct (cs : List Cell) (ctx : Context) :
    exec (.writeCells cs) (fillContext ctx ⟨[], newWriteFrame cs.length⟩) =
      .running (fillContext ctx ⟨[], fullWriteFrame cs⟩) := by
  simp only [exec, fillContext, newWriteFrame, fullWriteFrame, List.nil_append, Nat.zero_add,
    Nat.le_add_right, ite_true, Nat.add_sub_cancel_left]

theorem callJet_correct (inp out : List Cell) (fn : List Cell → JetResult)
    (ctx : Context) (hfn : fn inp = .ok out) :
    exec (.callJet inp.length out.length fn)
      (fillContext ctx ⟨inp, newWriteFrame out.length⟩) =
      .running (fillContext ctx ⟨inp, fullWriteFrame out⟩) := by
  simp only [exec, fillContext, newWriteFrame, fullWriteFrame, List.nil_append, List.length_append,
    Nat.zero_add, Nat.le_add_right, and_self, ite_true, List.take_left, hfn,
    Nat.add_sub_cancel_left]

theorem callJet_aborted (inp : List Cell) (outBits : Nat) (fn : List Cell → JetResult)
    (ctx : Context) (hfn : fn inp = .abort) :
    exec (.callJet inp.length outBits fn) (fillContext ctx ⟨inp, newWriteFrame outBits⟩) =
      .aborted := by
  simp only [exec, fillContext, newWriteFrame, List.length_append, Nat.le_add_right, and_self,
    ite_true, List.take_left, hfn]

theorem seq_correct {p q : Program} {s₀ s₁ : RunState} {o : Outcome}
    (hp : exec p s₀ = .running s₁) (hq : exec q s₁ = o) :
    exec (p ;;; q) s₀ = o := by
  simp only [exec, hp, hq]

theorem seq_aborted {p q : Program} {s : RunState}
    (hp : exec p s = .aborted) :
    exec (p ;;; q) s = .aborted := by
  simp only [exec, hp]

theorem seq_crashed {p q : Program} {s : RunState}
    (hp : exec p s = .crashed) :
    exec (p ;;; q) s = .crashed := by
  simp only [exec, hp]

theorem branch_false_correct (p q : Program) (s : RunState) (rest : List Cell)
    (h : s.activeReadFrame.nextData = some false :: rest) :
    exec (.branch p q) s = exec p s := by
  simp only [exec, h]

theorem branch_true_correct (p q : Program) (s : RunState) (rest : List Cell)
    (h : s.activeReadFrame.nextData = some true :: rest) :
    exec (.branch p q) s = exec q s := by
  simp only [exec, h]

theorem bump_correct {p : Program} {l : List Cell} {ctx₀ ctx₁ : Context}
    (hp : exec p (fillReadFrame ctx₀ ⟨l.reverse, []⟩) =
      .running (fillReadFrame ctx₁ ⟨l.reverse, []⟩)) :
    exec (bump l.length p) (fillReadFrame ctx₀ ⟨[], l⟩) =
      .running (fillReadFrame ctx₁ ⟨[], l⟩) :=
  seq_correct (seq_correct (fwd_correct l ctx₀) hp) (bwd_correct l ctx₁)

theorem bump_aborted {p : Program} {l : List Cell} {ctx₀ : Context}
    (hp : exec p (fillReadFrame ctx₀ ⟨l.reverse, []⟩) = .aborted) :
    exec (bump l.length p) (fillReadFrame ctx₀ ⟨[], l⟩) = .aborted :=
  seq_aborted (seq_correct (fwd_correct l ctx₀) hp)

/-! ### Execution traces (`Visited`) and frame-shape/resource lemmas -/

/-- `Visited p s u` holds iff `u` is a `RunState` reached at some point during
execution of `p` starting from `s` (including `s` itself, every intermediate
state reached even prior to `.aborted`, and the final `RunState` when `p`
terminates normally). -/
def Visited : Program → RunState → RunState → Prop
  | .seq p q, s, u =>
      Visited p s u ∨ ∃ s', exec p s = .running s' ∧ Visited q s' u
  | .branch p q, s, u =>
      u = s ∨
      match s.activeReadFrame.nextData with
      | some false :: _ => Visited p s u
      | some true :: _ => Visited q s u
      | _ => False
  | p, s, u =>
      u = s ∨ exec p s = .running u

theorem visited_self : ∀ (p : Program) (s : RunState), Visited p s s
  | .seq p _, s => Or.inl (visited_self p s)
  | .branch _ _, _ => Or.inl rfl
  | .nop, _ | .write _, _ | .skip _, _ | .copy _, _ | .fwd _, _ | .bwd _, _
  | .newFrame _, _ | .moveFrame, _ | .dropFrame, _ | .abort, _
  | .writeCells _, _ | .callJet _ _ _, _ => Or.inl rfl

theorem visited_exec : ∀ {p : Program} {s s' : RunState},
    exec p s = .running s' → Visited p s s'
  | .seq p q, s, s', h => by
      rw [exec] at h
      cases hp : exec p s with
      | running sm =>
          rw [hp] at h
          exact Or.inr ⟨sm, hp, visited_exec h⟩
      | aborted => rw [hp] at h; cases h
      | crashed => rw [hp] at h; cases h
  | .branch p q, s, s', h => by
      rw [exec] at h
      simp only [Visited]
      cases hn : s.activeReadFrame.nextData with
      | nil => rw [hn] at h; cases h
      | cons c rest =>
          cases c with
          | none => rw [hn] at h; cases h
          | some b =>
              cases b with
              | false =>
                  rw [hn] at h
                  exact Or.inr (visited_exec h)
              | true =>
                  rw [hn] at h
                  exact Or.inr (visited_exec h)
  | .nop, _, _, h | .write _, _, _, h | .skip _, _, _, h | .copy _, _, _, h
  | .fwd _, _, _, h | .bwd _, _, _, h | .newFrame _, _, _, h | .moveFrame, _, _, h
  | .dropFrame, _, _, h | .abort, _, _, h | .writeCells _, _, _, h
  | .callJet _ _ _, _, _, h => Or.inr h

theorem visited_seq (p q : Program) (s u : RunState) :
    Visited (p ;;; q) s u ↔
      Visited p s u ∨ ∃ s', exec p s = .running s' ∧ Visited q s' u :=
  Iff.rfl

theorem visited_branch_false (p q : Program) (s u : RunState) (rest : List Cell)
    (h : s.activeReadFrame.nextData = some false :: rest) :
    Visited (.branch p q) s u ↔ Visited p s u := by
  simp only [Visited, h]
  exact ⟨fun | .inl rfl => visited_self p _ | .inr hp => hp, Or.inr⟩

theorem visited_branch_true (p q : Program) (s u : RunState) (rest : List Cell)
    (h : s.activeReadFrame.nextData = some true :: rest) :
    Visited (.branch p q) s u ↔ Visited q s u := by
  simp only [Visited, h]
  exact ⟨fun | .inl rfl => visited_self q _ | .inr hq => hq, Or.inr⟩

theorem visited_branch {p q : Program} {s u : RunState}
    (h : Visited (.branch p q) s u) :
    u = s ∨ Visited p s u ∨ Visited q s u := by
  simp only [Visited] at h
  rcases h with rfl | h'
  · exact Or.inl rfl
  · cases hn : s.activeReadFrame.nextData with
    | nil => rw [hn] at h'; exact False.elim h'
    | cons c rest =>
        cases c with
        | none => rw [hn] at h'; exact False.elim h'
        | some b =>
            cases b with
            | false => rw [hn] at h'; exact Or.inr (Or.inl h')
            | true => rw [hn] at h'; exact Or.inr (Or.inr h')

theorem visited_nop (s u : RunState) : Visited .nop s u ↔ u = s := by
  simp only [Visited, exec, Outcome.running.injEq]
  exact ⟨fun | .inl h => h | .inr h => h.symm, Or.inl⟩

theorem visited_abort (s u : RunState) : Visited .abort s u ↔ u = s := by
  simp only [Visited, exec, reduceCtorEq, or_false]

theorem visited_write (b : Bool) (s u : RunState) :
    Visited (.write b) s u ↔ u = s ∨ exec (.write b) s = .running u := Iff.rfl

theorem visited_skip (n : Nat) (s u : RunState) :
    Visited (.skip n) s u ↔ u = s ∨ exec (.skip n) s = .running u := Iff.rfl

theorem visited_copy (n : Nat) (s u : RunState) :
    Visited (.copy n) s u ↔ u = s ∨ exec (.copy n) s = .running u := Iff.rfl

theorem visited_fwd (n : Nat) (s u : RunState) :
    Visited (.fwd n) s u ↔ u = s ∨ exec (.fwd n) s = .running u := Iff.rfl

theorem visited_bwd (n : Nat) (s u : RunState) :
    Visited (.bwd n) s u ↔ u = s ∨ exec (.bwd n) s = .running u := Iff.rfl

theorem visited_newFrame (n : Nat) (s u : RunState) :
    Visited (.newFrame n) s u ↔
      u = s ∨
      u = ⟨s.inactiveReadFrames, s.activeReadFrame,
           newWriteFrame n, s.activeWriteFrame :: s.inactiveWriteFrames⟩ := by
  simp only [Visited, exec, Outcome.running.injEq]
  exact ⟨fun | .inl h => .inl h | .inr h => .inr h.symm,
         fun | .inl h => .inl h | .inr h => .inr h.symm⟩

theorem visited_moveFrame (s u : RunState) :
    Visited .moveFrame s u ↔ u = s ∨ exec .moveFrame s = .running u := Iff.rfl

theorem visited_dropFrame (s u : RunState) :
    Visited .dropFrame s u ↔ u = s ∨ exec .dropFrame s = .running u := Iff.rfl

theorem visited_writeCells (cs : List Cell) (s u : RunState) :
    Visited (.writeCells cs) s u ↔ u = s ∨ exec (.writeCells cs) s = .running u := Iff.rfl

theorem visited_callJet (inBits outBits : Nat) (fn : List Cell → JetResult)
    (s u : RunState) :
    Visited (.callJet inBits outBits fn) s u ↔
      u = s ∨ exec (.callJet inBits outBits fn) s = .running u := Iff.rfl

theorem visited_bump (n : Nat) (p : Program) (s u : RunState)
    (h : Visited (bump n p) s u) :
    u = s ∨
      ∃ s₁, exec (.fwd n) s = .running s₁ ∧
        (Visited p s₁ u ∨
          ∃ s₂, exec p s₁ = .running s₂ ∧ exec (.bwd n) s₂ = .running u) := by
  simp only [bump, Visited] at h
  rcases h with ((rfl | hfwd) | ⟨s₁, hfwd, hp⟩) | ⟨s₂, hfp, (rfl | hbwd)⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨u, hfwd, Or.inl (visited_self p u)⟩
  · exact Or.inr ⟨s₁, hfwd, Or.inl hp⟩
  · rw [exec] at hfp
    cases hfwd : exec (.fwd n) s with
    | running s₁ => rw [hfwd] at hfp; exact Or.inr ⟨s₁, rfl, Or.inl (visited_exec hfp)⟩
    | aborted => rw [hfwd] at hfp; cases hfp
    | crashed => rw [hfwd] at hfp; cases hfp
  · rw [exec] at hfp
    cases hfwd : exec (.fwd n) s with
    | running s₁ => rw [hfwd] at hfp; exact Or.inr ⟨s₁, rfl, Or.inr ⟨s₂, hfp, hbwd⟩⟩
    | aborted => rw [hfwd] at hfp; cases hfp
    | crashed => rw [hfwd] at hfp; cases hfp

/-! ### Single-step frame-shape and resource accounting lemmas -/

theorem exec_nop_shape {s s' : RunState} (h : exec .nop s = .running s') :
    runStateShape s' = runStateShape s := by
  cases h; rfl

theorem exec_write_shape {b : Bool} {s s' : RunState}
    (h : exec (.write b) s = .running s') :
    runStateShape s' = runStateShape s := by
  simp only [exec] at h
  split at h
  · cases h
    simp only [runStateShape, writeSize, List.length_cons, RunStateShape.mk.injEq, true_and,
      and_true]
    omega
  · cases h

theorem exec_skip_shape {n : Nat} {s s' : RunState}
    (h : exec (.skip n) s = .running s') :
    runStateShape s' = runStateShape s := by
  simp only [exec] at h
  split at h
  · cases h
    simp only [runStateShape, writeSize, List.length_append, List.length_replicate,
      RunStateShape.mk.injEq, true_and, and_true]
    omega
  · cases h

theorem exec_copy_shape {n : Nat} {s s' : RunState}
    (h : exec (.copy n) s = .running s') :
    runStateShape s' = runStateShape s := by
  simp only [exec] at h
  split at h
  · cases h
    simp only [runStateShape, writeSize, List.length_append, List.length_reverse,
      List.length_take, RunStateShape.mk.injEq, true_and, and_true]
    omega
  · cases h

theorem exec_fwd_shape {n : Nat} {s s' : RunState}
    (h : exec (.fwd n) s = .running s') :
    runStateShape s' = runStateShape s := by
  simp only [exec] at h
  split at h
  · cases h
    simp only [runStateShape, readSize, List.length_append, List.length_reverse,
      List.length_take, List.length_drop, RunStateShape.mk.injEq, true_and, and_true]
    omega
  · cases h

theorem exec_bwd_shape {n : Nat} {s s' : RunState}
    (h : exec (.bwd n) s = .running s') :
    runStateShape s' = runStateShape s := by
  simp only [exec] at h
  split at h
  · cases h
    simp only [runStateShape, readSize, List.length_append, List.length_reverse,
      List.length_take, List.length_drop, RunStateShape.mk.injEq, true_and, and_true]
    omega
  · cases h

theorem exec_writeCells_shape {cs : List Cell} {s s' : RunState}
    (h : exec (.writeCells cs) s = .running s') :
    runStateShape s' = runStateShape s := by
  simp only [exec] at h
  split at h
  · cases h
    simp only [runStateShape, writeSize, List.length_append, List.length_reverse,
      RunStateShape.mk.injEq, true_and, and_true]
    omega
  · cases h

theorem exec_callJet_shape {inBits outBits : Nat} {fn : List Cell → JetResult}
    {s s' : RunState} (h : exec (.callJet inBits outBits fn) s = .running s') :
    runStateShape s' = runStateShape s := by
  simp only [exec] at h
  split at h
  · cases hfn : fn (s.activeReadFrame.nextData.take inBits) with
    | abort => simp only [hfn, reduceCtorEq] at h
    | crash => simp only [hfn, reduceCtorEq] at h
    | ok out =>
        simp only [hfn] at h
        split at h
        · cases h
          simp only [runStateShape, writeSize, List.length_append, List.length_reverse,
            RunStateShape.mk.injEq, true_and, and_true]
          omega
        · cases h
  · cases h

theorem exec_newFrame_shape {n : Nat} {s s' : RunState}
    (h : exec (.newFrame n) s = .running s') :
    runStateShape s' =
      ⟨s.inactiveReadFrames.map readSize, readSize s.activeReadFrame, n,
       writeSize s.activeWriteFrame :: s.inactiveWriteFrames.map writeSize⟩ := by
  cases h
  simp only [runStateShape, newWriteFrame, writeSize, List.length_nil, Nat.zero_add, List.map_cons]

theorem exec_newFrame_cells {n : Nat} {s s' : RunState}
    (h : exec (.newFrame n) s = .running s') :
    runStateCells s' = runStateCells s + n := by
  cases h
  simp only [runStateCells, newWriteFrame, writeSize, List.map_cons, natSum, List.length_nil]
  omega

theorem exec_newFrame_frames {n : Nat} {s s' : RunState}
    (h : exec (.newFrame n) s = .running s') :
    runStateFrames s' = runStateFrames s + 1 := by
  cases h
  simp only [runStateFrames, List.length_cons]
  omega

theorem exec_moveFrame_shape {s s' : RunState}
    (h : exec .moveFrame s = .running s') :
    ∃ awfSize iwfSizes,
      s.inactiveWriteFrames.map writeSize = awfSize :: iwfSizes ∧
      runStateShape s' =
        ⟨readSize s.activeReadFrame :: s.inactiveReadFrames.map readSize,
         writeSize s.activeWriteFrame, awfSize, iwfSizes⟩ := by
  rcases s with ⟨irf, arf, ⟨wd, we⟩, iwf⟩
  cases we with
  | succ _ => simp only [exec, reduceCtorEq] at h
  | zero =>
      cases iwf with
      | nil => simp only [exec, reduceCtorEq] at h
      | cons awf' iwf' =>
          simp only [exec, Outcome.running.injEq] at h
          subst h
          refine ⟨writeSize awf', iwf'.map writeSize, rfl, ?_⟩
          simp only [runStateShape, setFrame, readSize, writeSize, List.map_cons,
            List.length_nil, List.length_reverse, Nat.zero_add, Nat.add_zero]

theorem exec_moveFrame_cells {s s' : RunState}
    (h : exec .moveFrame s = .running s') :
    runStateCells s' = runStateCells s := by
  rcases s with ⟨irf, arf, ⟨wd, we⟩, iwf⟩
  cases we with
  | succ _ => simp only [exec, reduceCtorEq] at h
  | zero =>
      cases iwf with
      | nil => simp only [exec, reduceCtorEq] at h
      | cons awf' iwf' =>
          simp only [exec, Outcome.running.injEq] at h
          subst h
          simp only [runStateCells, setFrame, readSize, writeSize, List.map_cons, natSum,
            List.length_nil, List.length_reverse]
          omega

theorem exec_moveFrame_frames {s s' : RunState}
    (h : exec .moveFrame s = .running s') :
    runStateFrames s' = runStateFrames s := by
  rcases s with ⟨irf, arf, ⟨wd, we⟩, iwf⟩
  cases we with
  | succ _ => simp only [exec, reduceCtorEq] at h
  | zero =>
      cases iwf with
      | nil => simp only [exec, reduceCtorEq] at h
      | cons awf' iwf' =>
          simp only [exec, Outcome.running.injEq] at h
          subst h
          simp only [runStateFrames, List.length_cons]
          omega

theorem exec_dropFrame_shape {s s' : RunState}
    (h : exec .dropFrame s = .running s') :
    ∃ arfSize irfSizes,
      s.inactiveReadFrames.map readSize = arfSize :: irfSizes ∧
      runStateShape s' =
        ⟨irfSizes, arfSize, writeSize s.activeWriteFrame,
         s.inactiveWriteFrames.map writeSize⟩ := by
  rcases s with ⟨irf, arf, awf, iwf⟩
  cases irf with
  | nil => simp only [exec, reduceCtorEq] at h
  | cons arf' irf' =>
      simp only [exec, Outcome.running.injEq] at h
      subst h
      exact ⟨readSize arf', irf'.map readSize, rfl, rfl⟩

theorem exec_dropFrame_cells {s s' : RunState}
    (h : exec .dropFrame s = .running s') :
    runStateCells s' + readSize s.activeReadFrame = runStateCells s := by
  rcases s with ⟨irf, arf, awf, iwf⟩
  cases irf with
  | nil => simp only [exec, reduceCtorEq] at h
  | cons arf' irf' =>
      simp only [exec, Outcome.running.injEq] at h
      subst h
      simp only [runStateCells, List.map_cons, natSum]
      omega

theorem exec_dropFrame_frames {s s' : RunState}
    (h : exec .dropFrame s = .running s') :
    runStateFrames s' + 1 = runStateFrames s := by
  rcases s with ⟨irf, arf, awf, iwf⟩
  cases irf with
  | nil => simp only [exec, reduceCtorEq] at h
  | cons arf' irf' =>
      simp only [exec, Outcome.running.injEq] at h
      subst h
      simp only [runStateFrames, List.length_cons]
      omega

end BitMachine

end Simplicity
