import SimplicityCore.Spec.Translate

/-! Tail-call-optimized Bit Machine translation for Core Simplicity and its semantic correctness. -/

namespace Simplicity.Paper

open BitMachine

variable {J : Ty → Ty → Type} {A B : Ty}

/-! ## Tail-call translation of the nine core combinators (Appendix C) -/

/-- In tail position the frame is discarded, so the cursor need not move back. -/
def tcoShift : Bool → Nat → Program → Program
  | false, n, p => bump n p
  | true, n, p => .fwd n ;;; p

/-- The flag selects the off and on rules of Figure 4. -/
def tcoTranslate (tail : Bool) : {A B : Ty} → Term J A B → Program
  | A, _, .iden =>
      match tail with
      | false => .copy A.bitSize
      | true => .copy A.bitSize ;;; .dropFrame
  | _, _, .unit =>
      match tail with
      | false => .nop
      | true => .dropFrame
  | _, _, .comp (B := B) s t =>
      .newFrame B.bitSize ;;; tcoTranslate tail s ;;; .moveFrame ;;; tcoTranslate true t
  | _, .sum B C, .injl t => .write false ;;; .skip (Ty.padL B C) ;;; tcoTranslate tail t
  | _, .sum B C, .injr t => .write true ;;; .skip (Ty.padR B C) ;;; tcoTranslate tail t
  | .prod (.sum A B) _, _, .case s t =>
      .branch (tcoShift tail (1 + Ty.padL A B) (tcoTranslate tail s))
              (tcoShift tail (1 + Ty.padR A B) (tcoTranslate tail t))
  | _, _, .pair s t => tcoTranslate false s ;;; tcoTranslate tail t
  | _, _, .take t => tcoTranslate tail t
  | .prod A _, _, .drop t => tcoShift tail A.bitSize (tcoTranslate tail t)
  | _, _, _ => .abort

def translateOff (t : Term J A B) : Program := tcoTranslate false t

def translateOn (t : Term J A B) : Program := tcoTranslate true t

/-! ### Execution in an arbitrary context -/

section

variable {tail : Bool} {p q : Program} {x y z : List Cell}

private def finish : Bool → RunState → Outcome
  | false, s => .running s
  | true, s => exec .dropFrame s

/-- Keep the final drop explicit.
It can fail if the context has no saved read frame. -/
private def Runs (tail : Bool) (p : Program) (x y : List Cell) : Prop :=
  ∀ ctx, exec p (fillContext ctx ⟨x, newWriteFrame y.length⟩) =
    finish tail (fillContext ctx ⟨x, fullWriteFrame y⟩)

private theorem Runs.prepend (hq : Runs tail q x z) (hp : Runs false p x y) :
    Runs tail (p ;;; q) x (y ++ z) := by
  intro ctx
  have left := hp (fillContext ctx ⟨[], newWriteFrame z.length⟩)
  have right := hq (fillContext ctx ⟨[], fullWriteFrame y⟩)
  simp only [context_action, appendLocalState, finish, newWriteFrame, fullWriteFrame, List.append_nil,
    List.nil_append, List.length_append, List.reverse_append, Nat.zero_add, Nat.add_zero] at left right ⊢
  exact seq_correct left right

private theorem Runs.inject (b : Bool) (n : Nat) (h : Runs tail p x y) :
    Runs tail (.write b ;;; .skip n ;;; p) x (some b :: List.replicate n none ++ y) := by
  have tag : Runs false (.write b) x [some b] := by
    intro ctx
    simpa [finish, fillContext] using write_correct b (fillContext ctx ⟨x, newWriteFrame 0⟩)
  have pad : Runs false (.skip n) x (List.replicate n none) := by
    intro ctx
    simpa [finish, fillContext] using skip_correct n (fillContext ctx ⟨x, newWriteFrame 0⟩)
  exact h.prepend (pad.prepend tag)

private theorem Runs.take (h : Runs tail p x y) (r : List Cell) :
    Runs tail p (x ++ r) y := by
  intro ctx
  simpa only [fillContext, fillReadFrame, List.nil_append, List.append_assoc] using
    h (fillReadFrame ctx ⟨[], r⟩)

private theorem Runs.drop (h : Runs tail p x y) (r : List Cell) :
    Runs tail (tcoShift tail r.length p) (r ++ x) y := by
  intro ctx
  have advance := fwd_correct r (fillContext ctx ⟨x, newWriteFrame y.length⟩)
  have body := h (fillReadFrame ctx ⟨r.reverse, []⟩)
  simp only [fillContext, fillReadFrame, List.nil_append, List.append_assoc] at advance body ⊢

  cases tail with
  | false =>
      refine seq_correct (seq_correct advance body) ?_
      simpa [finish, fillContext, fillReadFrame] using bwd_correct r (fillContext ctx ⟨x, fullWriteFrame y⟩)
  | true =>
      refine seq_correct advance ?_
      simpa [finish, exec] using body

private theorem Runs.pad (b : Bool) (n : Nat) (h : Runs tail p x y) :
    Runs tail (tcoShift tail (1 + n) p) (some b :: List.replicate n none ++ x) y := by
  simpa only [List.length_cons, List.length_replicate, Nat.add_comm] using
    h.drop (some b :: List.replicate n none)

/-- The first child writes the intermediate result into a fresh frame.
The second child always drops that frame, restoring whatever the first child left. -/
private theorem Runs.comp (hs : Runs tail p x y) (ht : Runs true q y z) :
    Runs tail (.newFrame y.length ;;; p ;;; .moveFrame ;;; q) x z := by
  intro ctx
  let initial := fillContext ctx ⟨x, newWriteFrame z.length⟩
  let tmp := { ctx with
    activeWriteFrame := newWriteFrame 0
    inactiveWriteFrames := initial.activeWriteFrame :: ctx.inactiveWriteFrames }
  have first := hs tmp

  cases tail with
  | false =>
      let next := { ctx with
        activeReadFrame := setFrame []
        inactiveReadFrames := initial.activeReadFrame :: ctx.inactiveReadFrames }
      have write := seq_correct (newFrame_correct y.length initial) first

      refine seq_correct (seq_correct write ?_) (ht next)
      simp [exec, tmp, initial, next, fillContext]
  | true =>
      -- The first child drops the original input.
      -- With no saved frame, ordinary execution would also fail at the final drop.
      cases saved : ctx.inactiveReadFrames with
      | nil =>
          simp [exec, finish, tmp, initial, fillContext, saved] at first ⊢
          rw [first]
      | cons r rs =>
          have second := ht { ctx with activeReadFrame := setFrame [], inactiveReadFrames := r :: rs }
          simp [exec, finish, tmp, initial, fillContext, saved] at first
          simpa [exec, finish, tmp, initial, fillContext, saved, first] using second

end

private theorem runs (tail : Bool) (t : Term J A B) (h : t.IsCore) (a : A.Sem) :
    Runs tail (tcoTranslate tail t) (encode a) (encode (t.evalCore h a)) := by
  induction t generalizing tail with
  | iden =>
      intro ctx
      simp only [tcoTranslate, Term.evalCore, ← encode_length a]
      have copy := copy_correct (encode a) ctx
      cases tail with
      | false => exact copy
      | true => exact seq_correct copy rfl
  | unit =>
      intro ctx
      cases tail <;> rfl
  | comp s _ hs ht =>
      rw [tcoTranslate, ← encode_length (s.evalCore h.1 a)]
      exact (hs tail h.1 a).comp (ht true h.2 _)
  | injl _ ih | injr _ ih => exact (ih tail h a).inject _ _
  | pair _ _ hs ht => exact (ht tail h.2 a).prepend (hs false h.1 a)
  | take _ ih =>
      obtain ⟨a, b⟩ := a
      exact (ih tail h a).take (encode b)
  | drop _ ih =>
      obtain ⟨a, b⟩ := a
      rw [tcoTranslate, ← encode_length a]
      exact (ih tail h b).drop (encode a)
  | case _ _ hs ht =>
      intro ctx
      rcases a with ⟨a | b, c⟩
      · rw [tcoTranslate, branch_false_correct _ _ _ _ rfl]
        simpa only [Term.evalCore, encode, List.cons_append, List.append_assoc] using
          (hs tail h.1 (a, c)).pad false _ ctx
      · rw [tcoTranslate, branch_true_correct _ _ _ _ rfl]
        simpa only [Term.evalCore, encode, List.cons_append, List.append_assoc] using
          (ht tail h.2 (b, c)).pad true _ ctx
  | _ => exact False.elim h

/-! ### Correctness of both modes -/

variable (t : Term J A B) (h : t.IsCore) (a : A.Sem) (ctx : Context)

theorem translateOff_correct :
    exec (translateOff t) (fillContext ctx (localBegin B a)) =
      .running (fillContext ctx (localEnd a (t.evalCore h a))) := by
  simpa only [translateOff, finish, localBegin, localEnd, encode_length] using runs false t h a ctx

theorem translateOn_correct :
    exec (translateOn t) (fillContext ctx (localBegin B a)) =
      exec .dropFrame (fillContext ctx (localEnd a (t.evalCore h a))) := by
  simpa only [translateOn, finish, localBegin, localEnd, encode_length] using runs true t h a ctx

theorem translateOn_running (rf : ReadFrame) :
    exec (translateOn t)
        (fillContext { ctx with inactiveReadFrames := rf :: ctx.inactiveReadFrames } (localBegin B a)) =
      .running (fillContext { ctx with activeReadFrame := rf } ⟨[], fullWriteFrame (encode (t.evalCore h a))⟩) := by
  rw [translateOn_correct t h]
  rfl

include h in
theorem translateOff_dropFrame :
    exec (translateOff t ;;; .dropFrame) (fillContext ctx (localBegin B a)) =
      exec (translateOn t) (fillContext ctx (localBegin B a)) :=
  seq_correct (translateOff_correct t h a ctx) (translateOn_correct t h a ctx).symm

include h in
theorem translateOff_never_crashes :
    exec (translateOff t) (fillContext ctx (localBegin B a)) ≠ .crashed := by
  rw [translateOff_correct t h]
  exact Outcome.noConfusion

/-- Both stacks start and end with a single frame (Theorem C.1). -/
theorem tco_translate_correct :
    exec (translateOff t) ⟨[], setFrame (encode a), newWriteFrame B.bitSize, []⟩ =
      .running ⟨[], setFrame (encode a), fullWriteFrame (encode (t.evalCore h a)), []⟩ := by
  simpa only [emptyCtx, localBegin, localEnd, fillContext, setFrame, newWriteFrame,
    fullWriteFrame, List.append_nil, Nat.add_zero] using translateOff_correct t h a emptyCtx

end Simplicity.Paper
