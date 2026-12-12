import SimplicityCore.Spec.Paper.TailComposition
import SimplicityCore.Spec.Admission

namespace Simplicity.Paper

open BitMachine

variable {J : Ty → Ty → Type} {A B : Ty}

/-! ## Appendix C. Tail-call cell bounds and admission accounting -/

def tcoExtra : {A B : Ty} → Term J A B → Nat × Nat
  | _, _, .comp (B := B) s t => let (a, b) := tcoExtra s; let (c, d) := tcoExtra t; (max (max (B.bitSize + a) c) (B.bitSize + d), B.bitSize + b)
  | _, _, .pair s t => let (a, b) := tcoExtra s; let (c, d) := tcoExtra t; (c, max (max a b) d)
  | _, _, .case s t => let (a, b) := tcoExtra s; let (c, d) := tcoExtra t; (max a c, max b d)
  | _, _, .injl t | _, _, .injr t | _, _, .take t | _, _, .drop t => tcoExtra t
  | _, _, _ => (0, 0)
def tcoTotalCells (t : Term J A B) := A.bitSize + B.bitSize + max (tcoExtra t).1 (tcoExtra t).2

section
variable {p q : Program} {r w r' w' r'' w'' : List Nat} {k b : Nat} {tail : Bool} {n : Nat × Nat}

private def stacks (s : RunState) : List Nat × List Nat :=
  (readSize s.activeReadFrame :: s.inactiveReadFrames.map readSize,
   writeSize s.activeWriteFrame :: s.inactiveWriteFrames.map writeSize)
private theorem cells (s : RunState) : runStateCells s = natSum (stacks s).1 + natSum (stacks s).2 := by
  simp only [runStateCells, stacks, natSum]; omega
private structure Safe (p : Program) (k : Nat) (r w r' w' : List Nat) : Prop where
  peak : ∀ {s u}, stacks s = (r, w) → Visited p s u → runStateCells u ≤ k
  exit : ∀ {s u}, stacks s = (r, w) → exec p s = .running u → stacks u = (r', w')
private theorem Safe.seq (hp : Safe p k r w r' w') (hq : Safe q k r' w' r'' w'') : Safe (p ;;; q) k r w r'' w'' where
  peak h | .inl v => hp.peak h v | .inr ⟨_, e, v⟩ => hq.peak (hp.exit h e) v
  exit h e := by rw [exec] at e; cases h1 : exec p _ <;> rw [h1] at e <;> first | exact hq.exit (hp.exit h h1) e | cases e
private theorem Safe.branch (hp : Safe p k r w r' w') (hq : Safe q k r w r' w') : Safe (.branch p q) k r w r' w' where
  peak h v := match visited_branch v with
    | .inl rfl => hp.peak h (visited_self _ _) | .inr (.inl v) => hp.peak h v | .inr (.inr v) => hq.peak h v
  exit h e := by rw [exec] at e; split at e <;> first | exact hp.exit h e | exact hq.exit h e | cases e

private theorem step (effect : ∀ {s u}, stacks s = (r, w) → exec p s = .running u → stacks u = (r', w'))
    (h₁ : natSum r + natSum w ≤ k) (h₂ : natSum r' + natSum w' ≤ k)
    (visit : ∀ {s u}, Visited p s u → u = s ∨ exec p s = .running u := by exact id) : Safe p k r w r' w' where
  exit := effect
  peak h v := match visit v with | .inl rfl => by rw [cells, h]; exact h₁ | .inr e => by rw [cells, effect h e]; exact h₂
private theorem same (shape : ∀ {s u}, exec p s = .running u → runStateShape u = runStateShape s)
    (h : natSum r + natSum w ≤ k) (visit : ∀ {s u}, Visited p s u → u = s ∨ exec p s = .running u := by exact id) :
    Safe p k r w r w := step (fun h0 e => by
  have s := shape e; simp only [runStateShape, RunStateShape.mk.injEq] at s
  rw [← h0]; simp only [stacks, s.1, s.2.1, s.2.2.1, s.2.2.2]) h h visit
private theorem newSafe (h : natSum r + natSum w + b ≤ k) : Safe (.newFrame b) k r w r (b :: w) :=
  step (fun h0 e => by cases e; simp [stacks] at h0 ⊢; exact ⟨h0.1, by simp [← h0.2]⟩) (by omega) (by rw [natSum]; omega)
private theorem moveSafe (h : natSum r + natSum w + b ≤ k) : Safe .moveFrame k r (b :: w) (b :: r) w :=
  step (fun {s _} h0 e => by rcases s with ⟨_, _, ⟨_, _ | _⟩, _ | ⟨_, _⟩⟩ <;> cases e; simp_all [stacks])
    (by rw [natSum]; omega) (by rw [natSum]; omega)
private theorem dropSafe (h : natSum r + natSum w ≤ k) : Safe .dropFrame k r w r.tail w :=
  step (fun {s _} h0 e => by rcases s with ⟨_ | ⟨_, _⟩, _, _, _⟩ <;> cases e; simp [stacks] at h0 ⊢; rcases h0 with ⟨rfl, rfl⟩; simp)
    h (by cases r <;> simp [natSum] at * <;> omega)

private def pop : Bool → List Nat → List Nat | false, r => r | true, r => r.tail
private def saved : Bool → List Nat → Nat | false, _ => 0 | true, r => r.headD 0
private theorem pop_sum (tail : Bool) (r : List Nat) : natSum (pop tail r) + saved tail r = natSum r := by
  cases tail <;> cases r <;> simp [pop, saved, Nat.add_comm]
private def Bound (tail : Bool) (p : Program) (n : Nat × Nat) :=
  ∀ ⦃r w k⦄, natSum r + natSum w + n.1 ≤ k + saved tail r → natSum r + natSum w + n.2 ≤ k → Safe p k r w (pop tail r) w
private theorem Bound.shift (b : Nat) (hp : Bound tail p n) : Bound tail (tcoShift tail b p) n :=
  fun _ _ _ h₁ h₂ => match tail with
    | false => ((same exec_fwd_shape (by omega)).seq (hp h₁ h₂)).seq (same exec_bwd_shape (by simp [pop]; omega))
    | true => (same exec_fwd_shape (by omega)).seq (hp h₁ h₂)

private theorem bounds (tail : Bool) (t : Term J A B) (h : t.IsCore) :
    Bound tail (tcoTranslate tail t) (tcoExtra t) := by
  induction t generalizing tail with
  | iden => intro _ _ _ _ h; cases tail <;> first | exact same exec_copy_shape h | exact (same exec_copy_shape h).seq (dropSafe h)
  | unit => intro _ _ _ _ h; cases tail <;> first | exact same exec_nop_shape h | exact dropSafe h
  | comp _ _ hs ht =>
    intro r w k h₁ h₂; have := pop_sum tail r; dsimp only [tcoExtra] at h₁ h₂
    exact (((newSafe (by omega)).seq (hs tail h.1 (by rw [natSum]; omega) (by rw [natSum]; omega))).seq
      (moveSafe (by omega))).seq (ht true h.2 (r := _ :: pop tail r) (by simp [saved]; omega) (by rw [natSum]; omega))
  | pair _ _ hs ht => intro r w k h₁ h₂; dsimp only [tcoExtra] at h₁ h₂; exact (hs false h.1 (r := r) (w := w) (k := k) (by omega) (by omega)).seq (ht tail h.2 (r := r) h₁ (by omega))
  | case _ _ hs ht => intro r w k h₁ h₂; dsimp only [tcoExtra] at h₁ h₂; exact ((hs tail h.1).shift _ (r := r) (w := w) (k := k) (by omega) (by omega)).branch ((ht tail h.2).shift _ (by omega) (by omega))
  | injl _ ih | injr _ ih => intro _ _ _ h₁ h₂; exact ((same exec_write_shape (by omega)).seq (same exec_skip_shape (by omega))).seq (ih tail h h₁ h₂)
  | take _ ih => exact ih tail h
  | drop _ ih => exact (ih tail h).shift _
  | _ => exact False.elim h

private theorem Bound.peak (hp : Bound tail p n) {s u : RunState} (h : Visited p s u) :
    runStateCells u ≤ runStateCells s + max (n.1 - saved tail (stacks s).1) n.2 := by
  rw [cells s]; exact (hp (r := (stacks s).1) (w := (stacks s).2) (k := _) (by omega) (by omega)).peak rfl h
end

theorem translateOff_cellBound (t : Term J A B) (ht : t.IsCore) {s u : RunState} (h : Visited (translateOff t) s u) :
    runStateCells u ≤ runStateCells s + max (tcoExtra t).1 (tcoExtra t).2 := (bounds false t ht).peak h
theorem translateOn_cellBound (t : Term J A B) (ht : t.IsCore) {s u : RunState} (h : Visited (translateOn t) s u) :
    runStateCells u ≤ runStateCells s + max ((tcoExtra t).1 - readSize s.activeReadFrame) (tcoExtra t).2 := (bounds true t ht).peak h
/-- Theorem C.2. Every state visited from the initial two frames fits the static budget. -/
theorem tco_cellBound_correct (t : Term J A B) (ht : t.IsCore) (a : A.Sem) {u : RunState}
    (h : Visited (translateOff t) (fillContext emptyCtx (localBegin B a)) u) : runStateCells u ≤ tcoTotalCells t := by
  have e := translateOff_cellBound t ht h; rwa [StaticAnalysis.localBegin_cells] at e

open Admission StaticAnalysis
def coreSpace (add : Nat → Nat → Nat) (size : Nat → Nat) : {A B : Ty} → Term J A B → Extra
  | _, _, .comp (B := B) s t => space add .comp (coreSpace add size s) (coreSpace add size t) 0 (size B.bitSize)
  | _, _, .pair s t => space add .pair (coreSpace add size s) (coreSpace add size t) 0 0
  | _, _, .case s t => space add .other (coreSpace add size s) (coreSpace add size t) 0 0
  | _, _, .injl t | _, _, .injr t | _, _, .take t | _, _, .drop t => coreSpace add size t
  | _, _, _ => ⟨0, 0⟩
theorem tcoExtra_space (t : Term J A B) (h : t.IsCore) : coreSpace (· + ·) id t = ⟨(tcoExtra t).1, (tcoExtra t).2⟩ := by
  induction t <;> first | exact False.elim h | (simp_all [Term.IsCore, coreSpace, tcoExtra, space, peak]; try omega)
theorem admission_space (bits : Nat) (jc : JetCost J) (t : Term J A B) (h : t.IsCore) :
    (fold bits jc t).cells = coreSpace sat id t ∧ (fold bits jc t).uwords = coreSpace wrap (fun n => round n bits) t := by
  induction t <;> first | exact False.elim h | simp_all [Term.IsCore, fold, combine, hidden, coreSpace, space, peak]
theorem tcoExtra_admission (bits : Nat) (jc : JetCost J) (t : Term J A B) (h : t.IsCore) :
    (fold bits jc t).cells = ⟨clip (tcoExtra t).1, clip (tcoExtra t).2⟩ := by
  induction t <;> first | exact False.elim h | (simp_all [Term.IsCore, fold, combine, hidden, tcoExtra, space, peak, sat, clip]; try omega)
theorem tcoTotalCells_admission (bits : Nat) (jc : JetCost J) (t : Term J A B) (h : t.IsCore) :
    (totals bits A.bitSize B.bitSize (fold bits jc t)).cells = clip (tcoTotalCells t) := by
  simp only [totals, tcoExtra_admission bits jc t h, sat, clip, tcoTotalCells]; omega

end Simplicity.Paper
