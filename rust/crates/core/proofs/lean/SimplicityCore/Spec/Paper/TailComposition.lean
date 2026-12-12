import SimplicityCore.Spec.Translate

namespace Simplicity.Paper

open BitMachine

variable {J : Ty → Ty → Type} {A B : Ty}

/-! ## Appendix C. Only the nine core combinators participate in the translation. -/

def tcoShift : Bool → Nat → Program → Program | false, n, p => bump n p | true, n, p => .fwd n ;;; p
def tcoTranslate (tail : Bool) : {A B : Ty} → Term J A B → Program
  | A, _, .iden => match tail with | false => .copy A.bitSize | true => .copy A.bitSize ;;; .dropFrame
  | _, _, .unit => match tail with | false => .nop | true => .dropFrame
  | _, _, .comp (B := B) s t => .newFrame B.bitSize ;;; tcoTranslate tail s ;;; .moveFrame ;;; tcoTranslate true t
  | _, .sum B C, .injl t => .write false ;;; .skip (Ty.padL B C) ;;; tcoTranslate tail t
  | _, .sum B C, .injr t => .write true ;;; .skip (Ty.padR B C) ;;; tcoTranslate tail t
  | .prod (.sum A B) _, _, .case s t =>
    .branch (tcoShift tail (1 + Ty.padL A B) (tcoTranslate tail s)) (tcoShift tail (1 + Ty.padR A B) (tcoTranslate tail t))
  | _, _, .pair s t => tcoTranslate false s ;;; tcoTranslate tail t
  | _, _, .take t => tcoTranslate tail t
  | .prod A _, _, .drop t => tcoShift tail A.bitSize (tcoTranslate tail t)
  | _, _, _ => .abort
def translateOff (t : Term J A B) : Program := tcoTranslate false t
def translateOn (t : Term J A B) : Program := tcoTranslate true t

section
variable {tail : Bool} {p q : Program} {x y z : List Cell}

private def finish : Bool → RunState → Outcome | false, s => .running s | true, s => exec .dropFrame s
private def Runs (tail : Bool) (p : Program) (x y : List Cell) : Prop :=
  ∀ ctx, exec p (fillContext ctx ⟨x, newWriteFrame y.length⟩) = finish tail (fillContext ctx ⟨x, fullWriteFrame y⟩)
private theorem Runs.prepend (hq : Runs tail q x z) (hp : Runs false p x y) : Runs tail (p ;;; q) x (y ++ z) := fun c => by
  have h1 := hp (fillContext c ⟨[], newWriteFrame z.length⟩); have h2 := hq (fillContext c ⟨[], fullWriteFrame y⟩)
  simp only [context_action, appendLocalState, finish, newWriteFrame, fullWriteFrame, List.append_nil,
    List.nil_append, List.length_append, List.reverse_append, Nat.zero_add, Nat.add_zero] at h1 h2 ⊢
  exact seq_correct h1 h2
private theorem Runs.inject (b : Bool) (n : Nat) (h : Runs tail p x y) :
    Runs tail (.write b ;;; .skip n ;;; p) x (some b :: List.replicate n none ++ y) :=
  h.prepend <| Runs.prepend (y := [some b]) (z := List.replicate n none)
    (fun c => by simpa [finish, fillContext] using skip_correct n (fillContext c ⟨x, newWriteFrame 0⟩))
    (fun c => by simpa [finish, fillContext] using write_correct b (fillContext c ⟨x, newWriteFrame 0⟩))
private theorem Runs.drop (h : Runs tail p x y) (r : List Cell) : Runs tail (tcoShift tail r.length p) (r ++ x) y := fun c => by
  have h₁ := fwd_correct r (fillContext c ⟨x, newWriteFrame y.length⟩); have h₂ := h (fillReadFrame c ⟨r.reverse, []⟩)
  simp only [fillContext, fillReadFrame, List.nil_append, List.append_assoc] at h₁ h₂ ⊢
  cases tail
  · exact seq_correct (seq_correct h₁ h₂) (by simpa [finish, fillContext, fillReadFrame] using bwd_correct r (fillContext c ⟨x, fullWriteFrame y⟩))
  · exact seq_correct h₁ (by simpa [finish, exec] using h₂)
private theorem Runs.pad (b : Bool) (n : Nat) (h : Runs tail p x y) :
    Runs tail (tcoShift tail (1 + n) p) (some b :: List.replicate n none ++ x) y := by
  simpa only [List.length_cons, List.length_replicate, Nat.add_comm] using h.drop (some b :: List.replicate n none)
private theorem Runs.comp (hs : Runs tail p x y) (ht : Runs true q y z) :
    Runs tail (.newFrame y.length ;;; p ;;; .moveFrame ;;; q) x z := fun c => by
  let s := fillContext c ⟨x, newWriteFrame z.length⟩
  let tmp := { c with activeWriteFrame := newWriteFrame 0, inactiveWriteFrames := s.activeWriteFrame :: c.inactiveWriteFrames }
  have e := hs tmp
  cases tail
  · exact seq_correct (seq_correct (seq_correct (newFrame_correct _ _) e) (by simp [exec, tmp, s, fillContext]))
      (ht { c with activeReadFrame := setFrame [], inactiveReadFrames := s.activeReadFrame :: c.inactiveReadFrames })
  · cases hr : c.inactiveReadFrames with
    | nil => simp [exec, finish, tmp, s, fillContext, hr] at e ⊢; rw [e]
    | cons r rs =>
      simp [exec, finish, tmp, s, fillContext, hr] at e ⊢
      simpa [exec, finish, tmp, s, fillContext, hr, e] using ht { c with activeReadFrame := setFrame [], inactiveReadFrames := r :: rs }
end

private theorem runs (tail : Bool) (t : Term J A B) (h : t.IsCore) (a : A.Sem) :
    Runs tail (tcoTranslate tail t) (encode a) (encode (t.evalCore h a)) := by
  induction t generalizing tail with
  | iden => intro c; cases tail <;> simp only [tcoTranslate, finish, Term.evalCore, ← encode_length a]
      <;> first | exact copy_correct _ c | exact seq_correct (copy_correct _ c) rfl
  | unit => intro _; cases tail <;> rfl
  | comp s _ hs ht => rw [tcoTranslate, ← encode_length (s.evalCore h.1 a)]; exact (hs tail h.1 a).comp (ht true h.2 _)
  | injl _ ih => exact (ih tail h a).inject false _
  | injr _ ih => exact (ih tail h a).inject true _
  | pair _ _ hs ht => exact (ht tail h.2 a).prepend (hs false h.1 a)
  | take _ ih =>
    rcases a with ⟨a, b⟩; intro c
    simpa only [tcoTranslate, Term.evalCore, encode, fillContext, List.append_assoc] using
      ih tail h a { c with activeReadFrame := ⟨c.activeReadFrame.prevData, encode b ++ c.activeReadFrame.nextData⟩ }
  | drop _ ih => rcases a with ⟨a, b⟩; rw [tcoTranslate, ← encode_length a]; exact (ih tail h b).drop (encode a)
  | case _ _ hs ht =>
    rcases a with ⟨a | b, c⟩ <;> intro ctx
    · simpa only [tcoTranslate, Term.evalCore, encode, exec, fillContext, List.cons_append, List.append_assoc] using (hs tail h.1 (a, c)).pad false _ ctx
    · simpa only [tcoTranslate, Term.evalCore, encode, exec, fillContext, List.cons_append, List.append_assoc] using (ht tail h.2 (b, c)).pad true _ ctx
  | _ => exact False.elim h

variable (t : Term J A B) (h : t.IsCore) (a : A.Sem) (ctx : Context)

theorem translateOff_correct :
    exec (translateOff t) (fillContext ctx (localBegin B a)) = .running (fillContext ctx (localEnd a (t.evalCore h a))) := by
  simpa only [translateOff, finish, localBegin, localEnd, encode_length] using runs false t h a ctx
theorem translateOn_correct :
    exec (translateOn t) (fillContext ctx (localBegin B a)) = exec .dropFrame (fillContext ctx (localEnd a (t.evalCore h a))) := by
  simpa only [translateOn, finish, localBegin, localEnd, encode_length] using runs true t h a ctx
theorem translateOn_running (rf : ReadFrame) :
    exec (translateOn t) (fillContext { ctx with inactiveReadFrames := rf :: ctx.inactiveReadFrames } (localBegin B a)) =
      .running (fillContext { ctx with activeReadFrame := rf } ⟨[], fullWriteFrame (encode (t.evalCore h a))⟩) := by
  rw [translateOn_correct t h]; rfl
include h in
theorem translateOff_dropFrame :
    exec (translateOff t ;;; .dropFrame) (fillContext ctx (localBegin B a)) = exec (translateOn t) (fillContext ctx (localBegin B a)) :=
  seq_correct (translateOff_correct t h a ctx) (translateOn_correct t h a ctx).symm
include h in
theorem translateOff_never_crashes : exec (translateOff t) (fillContext ctx (localBegin B a)) ≠ .crashed := by
  rw [translateOff_correct t h]; exact Outcome.noConfusion
/-- Theorem C.1. Both stacks start and end with a single frame. -/
theorem tco_translate_correct :
    exec (translateOff t) ⟨[], setFrame (encode a), newWriteFrame B.bitSize, []⟩ =
      .running ⟨[], setFrame (encode a), fullWriteFrame (encode (t.evalCore h a)), []⟩ := by
  simpa only [emptyCtx, localBegin, localEnd, fillContext, setFrame, newWriteFrame,
    fullWriteFrame, List.append_nil, Nat.add_zero] using translateOff_correct t h a emptyCtx

end Simplicity.Paper
