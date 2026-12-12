import SimplicityCore.Spec.Translate

namespace Simplicity.Paper

open BitMachine

variable {J : Ty → Ty → Type} {A B : Ty}

/-! ## Appendix C. Only the nine core combinators participate in the translation. -/

mutual
  def translateOff : {A B : Ty} → Term J A B → Program
    | A, _, .iden => .copy A.bitSize
    | _, _, .unit => .nop
    | _, _, .comp (B := B) s t =>
      .newFrame B.bitSize ;;; translateOff s ;;; .moveFrame ;;; translateOn t
    | _, .sum B C, .injl t => .write false ;;; .skip (Ty.padL B C) ;;; translateOff t
    | _, .sum B C, .injr t => .write true ;;; .skip (Ty.padR B C) ;;; translateOff t
    | .prod (.sum A B) _, _, .case s t =>
      .branch (bump (1 + Ty.padL A B) (translateOff s))
              (bump (1 + Ty.padR A B) (translateOff t))
    | _, _, .pair s t => translateOff s ;;; translateOff t
    | _, _, .take t => translateOff t
    | .prod A _, _, .drop t => bump A.bitSize (translateOff t)
    | _, _, _ => .abort

  def translateOn : {A B : Ty} → Term J A B → Program
    | A, _, .iden => .copy A.bitSize ;;; .dropFrame
    | _, _, .unit => .dropFrame
    | _, _, .comp (B := B) s t =>
      .newFrame B.bitSize ;;; translateOn s ;;; .moveFrame ;;; translateOn t
    | _, .sum B C, .injl t => .write false ;;; .skip (Ty.padL B C) ;;; translateOn t
    | _, .sum B C, .injr t => .write true ;;; .skip (Ty.padR B C) ;;; translateOn t
    | .prod (.sum A B) _, _, .case s t =>
      .branch (.fwd (1 + Ty.padL A B) ;;; translateOn s)
              (.fwd (1 + Ty.padR A B) ;;; translateOn t)
    | _, _, .pair s t => translateOff s ;;; translateOn t
    | _, _, .take t => translateOn t
    | .prod A _, _, .drop t => .fwd A.bitSize ;;; translateOn t
    | _, _, _ => .abort
end

section
variable {p q u v : Program} {x y z : List Cell}

/-- Keep both cursors, all surrounding data and both stacks arbitrary. -/
private def Writes (p : Program) (x y : List Cell) :=
  ∀ ctx, exec p (fillContext ctx ⟨x, newWriteFrame y.length⟩) =
    .running (fillContext ctx ⟨x, fullWriteFrame y⟩)

private structure Runs (p q : Program) (x y : List Cell) : Prop where
  off : Writes p x y
  on : ∀ ctx, exec q (fillContext ctx ⟨x, newWriteFrame y.length⟩) =
    exec .dropFrame (fillContext ctx ⟨x, fullWriteFrame y⟩)

private theorem Runs.prepend (h : Runs u v x z) (hp : Writes p x y) :
    Runs (p ;;; u) (p ;;; v) x (y ++ z) := by
  constructor <;> intro c
  all_goals
    let c₁ := { c with activeWriteFrame :=
      ⟨c.activeWriteFrame.writeData, z.length + c.activeWriteFrame.writeEmpty⟩ }
    let c₂ := { c with activeWriteFrame :=
      ⟨y.reverse ++ c.activeWriteFrame.writeData, c.activeWriteFrame.writeEmpty⟩ }
    have first := hp c₁
    have last := h.off c₂
    have tail := h.on c₂
    simp only [c₁, c₂, fillContext, newWriteFrame, fullWriteFrame, List.nil_append,
      List.length_append, List.reverse_append, List.append_assoc, Nat.add_assoc,
      Nat.zero_add] at first last tail ⊢
    exact seq_correct first (by assumption)

private theorem Runs.inject (b : Bool) (n : Nat) (h : Runs p q x y) :
    Runs (.write b ;;; .skip n ;;; p) (.write b ;;; .skip n ;;; q) x
      (some b :: List.replicate n none ++ y) := by
  apply h.prepend
  intro ctx
  simp only [exec, fillContext, newWriteFrame, fullWriteFrame, List.length_cons,
    List.length_replicate, List.nil_append, List.reverse_cons, List.reverse_replicate,
    List.append_assoc, List.cons_append, Nat.zero_add]
  simp only [show 1 ≤ n + 1 + ctx.activeWriteFrame.writeEmpty by omega, ↓reduceIte]
  simp only [show n + 1 + ctx.activeWriteFrame.writeEmpty - 1 =
      n + ctx.activeWriteFrame.writeEmpty by omega, Nat.le_add_right, ite_true,
      Nat.add_sub_cancel_left]

private theorem Runs.take (h : Runs p q x y) (r : List Cell) : Runs p q (x ++ r) y := by
  constructor <;> intro c
  · simpa only [fillContext, List.append_assoc] using
      h.off { c with activeReadFrame := ⟨c.activeReadFrame.prevData, r ++ c.activeReadFrame.nextData⟩ }
  · simpa only [fillContext, List.append_assoc] using
      h.on { c with activeReadFrame := ⟨c.activeReadFrame.prevData, r ++ c.activeReadFrame.nextData⟩ }

private theorem Runs.drop (h : Runs p q x y) (r : List Cell) :
    Runs (bump r.length p) (.fwd r.length ;;; q) (r ++ x) y := by
  constructor <;> intro c
  · simp only [fillContext, List.append_assoc]
    apply bump_correct (l := r)
      (ctx₀ := fillContext c ⟨x, newWriteFrame y.length⟩)
      (ctx₁ := fillContext c ⟨x, fullWriteFrame y⟩)
    exact h.off (fillReadFrame c ⟨r.reverse, []⟩)
  · simp only [fillContext, List.append_assoc]
    apply seq_correct (fwd_correct r (fillContext c ⟨x, newWriteFrame y.length⟩))
    have e := h.on (fillReadFrame c ⟨r.reverse, []⟩)
    simpa only [exec, fillContext, fillReadFrame, List.nil_append] using e

private theorem Runs.comp (hs : Runs p q x y) (ht : Runs u v y z) :
    Runs (.newFrame y.length ;;; p ;;; .moveFrame ;;; v)
         (.newFrame y.length ;;; q ;;; .moveFrame ;;; v) x z := by
  constructor <;> intro c
  all_goals
    let s := fillContext c ⟨x, newWriteFrame z.length⟩
    let tmp := { c with activeWriteFrame := newWriteFrame 0,
                        inactiveWriteFrames := s.activeWriteFrame :: c.inactiveWriteFrames }
    let next := fun rs => { c with activeReadFrame := setFrame [], inactiveReadFrames := rs }
  · apply seq_correct (seq_correct (seq_correct (newFrame_correct _ _) (hs.off tmp)) ?_)
      (ht.on (next (s.activeReadFrame :: c.inactiveReadFrames)))
    simp only [exec, tmp, next, s, fillContext, setFrame, fullWriteFrame, newWriteFrame,
      List.append_nil, List.reverse_reverse]
  · have e := hs.on tmp
    cases hr : c.inactiveReadFrames with
    | nil =>
      simp only [exec, tmp, fillContext, hr] at e ⊢
      simp only [s, fillContext, newWriteFrame, List.nil_append, Nat.add_zero, hr] at e ⊢
      rw [e]
    | cons r rs =>
      have f := ht.on (next (r :: rs))
      simp only [exec, tmp, next, s, fillContext, setFrame, fullWriteFrame, newWriteFrame,
        hr, List.append_nil, List.nil_append, Nat.add_zero] at e f ⊢
      simp only [e, List.reverse_reverse]
      exact f

end

private theorem runs : {A B : Ty} → (t : Term J A B) → (h : t.IsCore) → (a : A.Sem) →
    Runs (translateOff t) (translateOn t) (encode a) (encode (t.evalCore h a))
  | _, _, .iden, _, a => by
    simp only [translateOff, translateOn, Term.evalCore, ← encode_length a]
    exact ⟨copy_correct _,
      fun c => seq_correct (copy_correct _ c) rfl⟩
  | _, _, .unit, _, _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | _, _, .comp s t, h, a => by
    have e := (runs s h.1 a).comp (runs t h.2 (s.evalCore h.1 a))
    rw [encode_length] at e
    exact e
  | _, _, .injl t, h, a => (runs t h a).inject false _
  | _, _, .injr t, h, a => (runs t h a).inject true _
  | _, _, .pair s t, h, a => (runs t h.2 a).prepend (runs s h.1 a).off
  | _, _, .take t, h, (a, b) => (runs t h a).take (encode b)
  | _, _, .drop t, h, (a, b) => by
    have e := (runs t h b).drop (encode a)
    rw [encode_length] at e
    exact e
  | .prod (.sum A B) _, _, .case s _, h, (.inl a, c) => by
    have e := (runs s h.1 (a, c)).drop (some false :: List.replicate (Ty.padL A B) none)
    rw [List.length_cons, List.length_replicate, Nat.add_comm] at e
    simp only [encode, List.append_assoc, translateOff, translateOn, Term.evalCore] at e ⊢
    exact ⟨fun ctx => (branch_false_correct _ _ _ _ rfl).trans (e.off ctx),
           fun ctx => (branch_false_correct _ _ _ _ rfl).trans (e.on ctx)⟩
  | .prod (.sum A B) _, _, .case _ t, h, (.inr b, c) => by
    have e := (runs t h.2 (b, c)).drop (some true :: List.replicate (Ty.padR A B) none)
    rw [List.length_cons, List.length_replicate, Nat.add_comm] at e
    simp only [encode, List.append_assoc, translateOff, translateOn, Term.evalCore] at e ⊢
    exact ⟨fun ctx => (branch_true_correct _ _ _ _ rfl).trans (e.off ctx),
           fun ctx => (branch_true_correct _ _ _ _ rfl).trans (e.on ctx)⟩
  | _, _, .assertl _ _, h, _ | _, _, .assertr _ _, h, _ | _, _, .fail _ _, h, _
  | _, _, .witness _, h, _ | _, _, .disconnect _ _, h, _ | _, _, .word _ _, h, _
  | _, _, .jet _, h, _ => False.elim h

variable (t : Term J A B) (h : t.IsCore) (a : A.Sem) (ctx : Context)

theorem translateOff_correct :
    exec (translateOff t) (fillContext ctx (localBegin B a)) =
      .running (fillContext ctx (localEnd a (t.evalCore h a))) := by
  simpa only [localBegin, localEnd, encode_length] using (runs t h a).off ctx

/-- On-mode consumes the read frame. With no frame beneath it, the final pop crashes. -/
theorem translateOn_correct :
    exec (translateOn t) (fillContext ctx (localBegin B a)) =
      exec .dropFrame (fillContext ctx (localEnd a (t.evalCore h a))) := by
  simpa only [localBegin, localEnd, encode_length] using (runs t h a).on ctx

/-- With a saved frame, on-mode restores its cursor and finishes normally. -/
theorem translateOn_running (rf : ReadFrame) :
    exec (translateOn t)
      (fillContext { ctx with inactiveReadFrames := rf :: ctx.inactiveReadFrames }
        (localBegin B a)) =
      .running (fillContext { ctx with activeReadFrame := rf }
        ⟨[], fullWriteFrame (encode (t.evalCore h a))⟩) := by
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

/-- Theorem C.1. Both stacks start and end with a single frame. -/
theorem tco_translate_correct :
    exec (translateOff t) ⟨[], setFrame (encode a), newWriteFrame B.bitSize, []⟩ =
      .running ⟨[], setFrame (encode a), fullWriteFrame (encode (t.evalCore h a)), []⟩ := by
  simpa only [emptyCtx, localBegin, localEnd, fillContext, setFrame, newWriteFrame,
    fullWriteFrame, List.append_nil, Nat.add_zero] using translateOff_correct t h a emptyCtx

end Simplicity.Paper
