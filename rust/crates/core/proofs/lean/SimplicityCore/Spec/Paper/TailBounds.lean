import SimplicityCore.Spec.Paper.TailComposition
import SimplicityCore.Spec.Admission

namespace Simplicity.Paper

open BitMachine

variable {J : Ty → Ty → Type} {A B : Ty}

/-! ## Appendix C. Tail-call cell bounds and admission accounting -/

/-- Figure 5. Only the first component can benefit from releasing the input frame. -/
def tcoExtra : {A B : Ty} → Term J A B → Nat × Nat
  | _, _, .comp (B := B) s t =>
      let (n₁, n₂) := tcoExtra s
      let (m₁, m₂) := tcoExtra t
      let b := B.bitSize
      (max (max (b + n₁) m₁) (b + m₂), b + n₂)
  | _, _, .pair s t =>
      let (n₁, n₂) := tcoExtra s
      let (m₁, m₂) := tcoExtra t
      (m₁, max (max n₁ n₂) m₂)
  | _, _, .case s t =>
      let (n₁, n₂) := tcoExtra s
      let (m₁, m₂) := tcoExtra t
      (max n₁ m₁, max n₂ m₂)
  | _, _, .injl t | _, _, .injr t | _, _, .take t | _, _, .drop t => tcoExtra t
  | _, _, _ => (0, 0)

def tcoTotalCells (t : Term J A B) :=
  A.bitSize + B.bitSize + max (tcoExtra t).1 (tcoExtra t).2

/-! ### Frame sizes along an execution -/

section

variable {p q : Program} {r w r' w' r'' w'' : List Nat} {k b : Nat}

/-- Both stacks list the active frame first. -/
private def stacks (s : RunState) : List Nat × List Nat :=
  let shape := runStateShape s
  (shape.activeReadFrameSize :: shape.inactiveReadFrameSizes,
   shape.activeWriteFrameSize :: shape.inactiveWriteFrameSizes)

private theorem cells (s : RunState) :
    runStateCells s = natSum (stacks s).1 + natSum (stacks s).2 := by
  simp only [runStateCells, stacks, runStateShape, natSum]
  omega

/-- Every visit respects the budget. Only a successful exit must have the specified stacks. -/
private structure Safe (p : Program) (k : Nat) (r w r' w' : List Nat) : Prop where
  peak : ∀ {s u}, stacks s = (r, w) → Visited p s u → runStateCells u ≤ k
  exit : ∀ {s u}, stacks s = (r, w) → exec p s = .running u → stacks u = (r', w')

private theorem Safe.seq (hp : Safe p k r w r' w') (hq : Safe q k r' w' r'' w'') :
    Safe (p ;;; q) k r w r'' w'' where
  peak h
    | .inl v => hp.peak h v
    | .inr ⟨_, e, v⟩ => hq.peak (hp.exit h e) v
  exit h e := by
    rw [exec] at e
    split at e
    · next _ run => exact hq.exit (hp.exit h run) e
    · cases e
    · cases e

private theorem Safe.branch (hp : Safe p k r w r' w') (hq : Safe q k r w r' w') :
    Safe (.branch p q) k r w r' w' where
  peak h v := match visited_branch v with
    | .inl rfl => hp.peak h (visited_self _ _)
    | .inr (.inl left) => hp.peak h left
    | .inr (.inr right) => hq.peak h right
  exit h e := by
    rw [exec] at e
    split at e
    · exact hp.exit h e
    · exact hq.exit h e
    · cases e

/-- An individual instruction visits only its entry and (on success) its exit. -/
private theorem step (entry : natSum r + natSum w ≤ k) (exit : natSum r' + natSum w' ≤ k)
    (effect : ∀ {s u}, stacks s = (r, w) → exec p s = .running u → stacks u = (r', w'))
    (visit : ∀ {s u}, Visited p s u → u = s ∨ exec p s = .running u := by exact id) :
    Safe p k r w r' w' where
  exit := effect
  peak h v := by
    rcases visit v with rfl | run
    · rw [cells, h]
      exact entry
    · rw [cells, effect h run]
      exact exit

private theorem same (shape : ∀ {s u}, exec p s = .running u → runStateShape u = runStateShape s)
    (h : natSum r + natSum w ≤ k)
    (visit : ∀ {s u}, Visited p s u → u = s ∨ exec p s = .running u := by exact id) :
    Safe p k r w r w := by
  refine step h h ?_ visit
  intro s u initial run
  rw [← initial, stacks, shape run]
  rfl

private theorem newSafe (h : natSum r + natSum w + b ≤ k) :
    Safe (.newFrame b) k r w r (b :: w) := by
  refine step (by omega) ?_ ?_
  · rw [natSum]
    omega
  · intro s u initial run
    rw [stacks, exec_newFrame_shape run]
    simp only [stacks, runStateShape, Prod.mk.injEq] at initial
    simp only [initial.1, initial.2]

private theorem moveSafe (h : natSum r + natSum w + b ≤ k) :
    Safe .moveFrame k r (b :: w) (b :: r) w := by
  refine step ?_ ?_ ?_
  · rw [natSum]
    omega
  · rw [natSum]
    omega
  · intro s u initial run
    obtain ⟨size, rest, saved, moved⟩ := exec_moveFrame_shape run
    rw [stacks, moved]
    simp only [stacks, runStateShape, saved, Prod.mk.injEq, List.cons.injEq] at initial
    simp only [initial.1, initial.2.1, initial.2.2]

private theorem dropSafe (h : natSum r + natSum w ≤ k) :
    Safe .dropFrame k r w r.tail w := by
  refine step h ?_ ?_
  · cases r <;> simp [natSum] at *
    all_goals omega
  · intro s u initial run
    obtain ⟨size, rest, saved, dropped⟩ := exec_dropFrame_shape run
    rw [stacks, dropped]
    simp only [stacks, runStateShape, saved, Prod.mk.injEq] at initial
    rw [← initial.1, ← initial.2]
    rfl

/-! ### Accounting for the released read frame -/

variable {tail : Bool} {n m : Nat × Nat}

private def pop : Bool → List Nat → List Nat
  | false, r => r
  | true, r => r.tail

private def saved : Bool → List Nat → Nat
  | false, _ => 0
  | true, r => r.headD 0

private theorem pop_sum (tail : Bool) (r : List Nat) :
    natSum (pop tail r) + saved tail r = natSum r := by
  cases tail
  · rfl
  · cases r <;> simp [pop, saved, Nat.add_comm]

/-- The first inequality credits the cells released in tail position. The second
covers the work that must fit even while the input is still live. -/
private def Bound (tail : Bool) (p : Program) (n : Nat × Nat) : Prop :=
  ∀ ⦃r w k⦄,
    natSum r + natSum w + n.1 ≤ k + saved tail r →
    natSum r + natSum w + n.2 ≤ k →
    Safe p k r w (pop tail r) w

private theorem Bound.shift (b : Nat) (hp : Bound tail p n) :
    Bound tail (tcoShift tail b p) n := by
  intro r w k h₁ h₂
  have budget : natSum r + natSum w ≤ k := by omega
  cases tail with
  | false =>
      have run := (same (exec_fwd_shape (n := b)) budget).seq (hp h₁ h₂)
      exact run.seq (same exec_bwd_shape budget)
  | true => exact (same exec_fwd_shape budget).seq (hp h₁ h₂)

private theorem Bound.inject (tag : Bool) (pad : Nat) (hp : Bound tail p n) :
    Bound tail (.write tag ;;; .skip pad ;;; p) n := by
  intro r w k h₁ h₂
  have budget : natSum r + natSum w ≤ k := by omega
  have header := (same (exec_write_shape (b := tag)) budget).seq (same (exec_skip_shape (n := pad)) budget)
  exact header.seq (hp h₁ h₂)

/-- The first child writes into a fresh frame of size b. The second child
runs in tail position with that frame as its input. -/
private theorem Bound.comp (b : Nat) (hp : Bound tail p n) (hq : Bound true q m) :
    Bound tail (.newFrame b ;;; p ;;; .moveFrame ;;; q)
      (max (max (b + n.1) m.1) (b + m.2), b + n.2) := by
  intro r w k h₁ h₂
  have released := pop_sum tail r
  have start : natSum r + natSum w + b ≤ k := by omega
  have first : Safe p k r (b :: w) (pop tail r) (b :: w) := by
    apply hp
    · rw [natSum]
      omega
    · rw [natSum]
      omega
  have move : natSum (pop tail r) + natSum w + b ≤ k := by omega
  have second : Safe q k (b :: pop tail r) w (pop tail r) w := by
    apply hq
    · simp only [natSum, saved, List.headD_cons]
      omega
    · rw [natSum]
      omega
  have write := (newSafe start).seq first
  have read := write.seq (moveSafe move)
  exact read.seq second

/-- The first component must leave the input available for the second. -/
private theorem Bound.pair (hp : Bound false p n) (hq : Bound tail q m) :
    Bound tail (p ;;; q) (m.1, max (max n.1 n.2) m.2) := by
  intro r w k h₁ h₂
  have first : Safe p k r w r w := hp (r := r) (by omega) (by omega)
  exact first.seq (hq h₁ (by omega))

private theorem Bound.branch (hp : Bound tail p n) (hq : Bound tail q m) :
    Bound tail (.branch p q) (max n.1 m.1, max n.2 m.2) := by
  intro r w k h₁ h₂
  apply Safe.branch
  · exact hp (by omega) (by omega)
  · exact hq (by omega) (by omega)

private theorem bounds (tail : Bool) (t : Term J A B) (h : t.IsCore) :
    Bound tail (tcoTranslate tail t) (tcoExtra t) := by
  induction t generalizing tail with
  | iden =>
      intro r w k _ budget
      cases tail with
      | false => exact same exec_copy_shape budget
      | true => exact (same exec_copy_shape budget).seq (dropSafe budget)
  | unit =>
      intro r w k _ budget
      cases tail with
      | false => exact same exec_nop_shape budget
      | true => exact dropSafe budget
  | comp _ _ hs ht =>
      exact (hs tail h.1).comp _ (ht true h.2)
  | pair _ _ hs ht =>
      exact (hs false h.1).pair (ht tail h.2)
  | case _ _ hs ht =>
      exact ((hs tail h.1).shift _).branch ((ht tail h.2).shift _)
  | injl _ ih | injr _ ih =>
      exact (ih tail h).inject _ _
  | take _ ih => exact ih tail h
  | drop _ ih => exact (ih tail h).shift _
  | _ => exact False.elim h

private theorem Bound.peak (hp : Bound tail p n) {s u : RunState} (h : Visited p s u) :
    runStateCells u ≤ runStateCells s + max (n.1 - saved tail (stacks s).1) n.2 := by
  rw [cells s]
  exact (hp (r := (stacks s).1) (w := (stacks s).2) (k := _) (by omega) (by omega)).peak rfl h

end

theorem translateOff_cellBound (t : Term J A B) (ht : t.IsCore) {s u : RunState}
    (h : Visited (translateOff t) s u) :
    runStateCells u ≤ runStateCells s + max (tcoExtra t).1 (tcoExtra t).2 :=
  (bounds false t ht).peak h

theorem translateOn_cellBound (t : Term J A B) (ht : t.IsCore) {s u : RunState}
    (h : Visited (translateOn t) s u) :
    runStateCells u ≤ runStateCells s + max ((tcoExtra t).1 - readSize s.activeReadFrame) (tcoExtra t).2 :=
  (bounds true t ht).peak h

/-- Theorem C.2. Every state visited from the initial two frames fits the static budget. -/
theorem tco_cellBound_correct (t : Term J A B) (ht : t.IsCore) (a : A.Sem) {u : RunState}
    (h : Visited (translateOff t) (fillContext emptyCtx (localBegin B a)) u) :
    runStateCells u ≤ tcoTotalCells t := by
  have bound := translateOff_cellBound t ht h
  rwa [StaticAnalysis.localBegin_cells] at bound

/-! ### Agreement with admission accounting -/

open Admission StaticAnalysis

def coreSpace (add : Nat → Nat → Nat) (size : Nat → Nat) : {A B : Ty} → Term J A B → Extra
  | _, _, .comp (B := B) s t =>
      space add .comp (coreSpace add size s) (coreSpace add size t) 0 (size B.bitSize)
  | _, _, .pair s t => space add .pair (coreSpace add size s) (coreSpace add size t) 0 0
  | _, _, .case s t => space add .other (coreSpace add size s) (coreSpace add size t) 0 0
  | _, _, .injl t | _, _, .injr t | _, _, .take t | _, _, .drop t => coreSpace add size t
  | _, _, _ => ⟨0, 0⟩

theorem tcoExtra_space (t : Term J A B) (h : t.IsCore) :
    coreSpace (· + ·) id t = ⟨(tcoExtra t).1, (tcoExtra t).2⟩ := by
  induction t <;> simp_all [Term.IsCore, coreSpace, tcoExtra, space, peak]
  all_goals omega

theorem admission_space (bits : Nat) (jc : JetCost J) (t : Term J A B) (h : t.IsCore) :
    (fold bits jc t).cells = coreSpace sat id t ∧
    (fold bits jc t).uwords = coreSpace wrap (fun n => round n bits) t := by
  induction t <;> simp_all [Term.IsCore, fold, combine, hidden, coreSpace, space, peak]

theorem tcoExtra_admission (bits : Nat) (jc : JetCost J) (t : Term J A B) (h : t.IsCore) :
    (fold bits jc t).cells = ⟨clip (tcoExtra t).1, clip (tcoExtra t).2⟩ := by
  induction t <;> simp_all [Term.IsCore, fold, combine, hidden, tcoExtra, space, peak, sat, clip]
  all_goals omega

theorem tcoTotalCells_admission (bits : Nat) (jc : JetCost J) (t : Term J A B) (h : t.IsCore) :
    (totals bits A.bitSize B.bitSize (fold bits jc t)).cells = clip (tcoTotalCells t) := by
  simp only [totals, tcoExtra_admission bits jc t h, sat, clip, tcoTotalCells]
  omega

end Simplicity.Paper
