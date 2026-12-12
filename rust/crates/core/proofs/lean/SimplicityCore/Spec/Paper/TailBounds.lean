import SimplicityCore.Spec.Paper.TailComposition
import SimplicityCore.Spec.Admission

namespace Simplicity.Paper

open BitMachine

variable {J : Ty → Ty → Type} {A B : Ty}

/-! ## Appendix C. The first component can benefit from popping the input,
while the second must be budgeted even before the pop. -/

private def compExtra (b : Nat) (n m : Nat × Nat) :=
  (max (max (b + n.1) m.1) (b + m.2), b + n.2)

private def pairExtra (n m : Nat × Nat) := (m.1, max (max n.1 n.2) m.2)

private def caseExtra (n m : Nat × Nat) := (max n.1 m.1, max n.2 m.2)

def tcoExtra : {A B : Ty} → Term J A B → Nat × Nat
  | _, _, .comp (B := B) s t => compExtra B.bitSize (tcoExtra s) (tcoExtra t)
  | _, _, .pair s t => pairExtra (tcoExtra s) (tcoExtra t)
  | _, _, .case s t => caseExtra (tcoExtra s) (tcoExtra t)
  | _, _, .injl t | _, _, .injr t | _, _, .take t | _, _, .drop t => tcoExtra t
  | _, _, _ => (0, 0)

def tcoTotalCells (t : Term J A B) :=
  A.bitSize + B.bitSize + max (tcoExtra t).1 (tcoExtra t).2

/-! Track both stacks by frame widths, top first. No input validity or success
assumption is needed to bound states visited before a crash. -/

section
variable {p q : Program} {r w r' w' r'' w'' : List Nat} {k b : Nat}

private def reads (s : RunState) :=
  readSize s.activeReadFrame :: s.inactiveReadFrames.map readSize

private def writes (s : RunState) :=
  writeSize s.activeWriteFrame :: s.inactiveWriteFrames.map writeSize

private theorem cells (s : RunState) :
    runStateCells s = natSum (reads s) + natSum (writes s) := by
  simp only [runStateCells, reads, writes, natSum]
  omega

private structure Safe (p : Program) (k : Nat) (r w r' w' : List Nat) : Prop where
  peak : ∀ {s u}, reads s = r → writes s = w → Visited p s u → runStateCells u ≤ k
  exit : ∀ {s u}, reads s = r → writes s = w → exec p s = .running u →
    reads u = r' ∧ writes u = w'

private theorem Safe.seq (hp : Safe p k r w r' w') (hq : Safe q k r' w' r'' w'') :
    Safe (p ;;; q) k r w r'' w'' where
  peak hr hw hv := by
    rcases hv with h | ⟨s, hs, h⟩
    · exact hp.peak hr hw h
    · obtain ⟨hr', hw'⟩ := hp.exit hr hw hs
      exact hq.peak hr' hw' h
  exit {s u} hr hw he := by
    rw [exec] at he
    cases e : exec p s <;> rw [e] at he
    · obtain ⟨hr', hw'⟩ := hp.exit hr hw e
      exact hq.exit hr' hw' he
    all_goals cases he

private theorem Safe.branch (hp : Safe p k r w r' w') (hq : Safe q k r w r' w') :
    Safe (.branch p q) k r w r' w' where
  peak hr hw hv := by
    rcases visited_branch hv with rfl | h | h
    · exact hp.peak hr hw (visited_self _ _)
    · exact hp.peak hr hw h
    · exact hq.peak hr hw h
  exit hr hw he := by
    rw [exec] at he
    split at he
    · exact hp.exit hr hw he
    · exact hq.exit hr hw he
    · cases he

private theorem step (visit : ∀ s u, Visited p s u ↔ u = s ∨ exec p s = .running u)
    (effect : ∀ {s u}, reads s = r → writes s = w → exec p s = .running u →
      reads u = r' ∧ writes u = w')
    (before : natSum r + natSum w ≤ k) (after : natSum r' + natSum w' ≤ k) :
    Safe p k r w r' w' where
  exit := effect
  peak {s u} hr hw hv := by
    rw [cells]
    rcases (visit s u).mp hv with rfl | h
    · rwa [hr, hw]
    · obtain ⟨hr', hw'⟩ := effect hr hw h
      rwa [hr', hw']

private theorem same (visit : ∀ s u, Visited p s u ↔ u = s ∨ exec p s = .running u)
    (shape : ∀ {s u}, exec p s = .running u → runStateShape u = runStateShape s)
    (h : natSum r + natSum w ≤ k) : Safe p k r w r w := by
  refine step visit ?_ h h
  intro s u hr hw he
  have e := shape he
  simp only [runStateShape, RunStateShape.mk.injEq] at e
  subst r w
  simp only [reads, writes, e.1, e.2.1, e.2.2.1, e.2.2.2, and_self]

private theorem newSafe (h : natSum r + natSum w + b ≤ k) :
    Safe (.newFrame b) k r w r (b :: w) := by
  refine step (fun _ _ => Iff.rfl) ?_ (by omega) (by rw [natSum]; omega)
  intro s u hr hw he
  cases he
  exact ⟨hr, by simp [writes, ← hw]⟩

private theorem moveSafe (h : natSum r + natSum w + b ≤ k) :
    Safe .moveFrame k r (b :: w) (b :: r) w := by
  refine step visited_moveFrame ?_ (by rw [natSum]; omega) (by rw [natSum]; omega)
  intro s u hr hw he
  obtain ⟨a, as, ha, e⟩ := exec_moveFrame_shape he
  simp only [writes, List.cons.injEq] at hw
  simp only [runStateShape, RunStateShape.mk.injEq] at e
  simp only [reads, writes, e.1, e.2.1, e.2.2.1, e.2.2.2, hw.1, ← ha, hw.2, ← hr, and_self]

private theorem dropSafe (h : natSum r + natSum w ≤ k) :
    Safe .dropFrame k r w r.tail w := by
  refine step visited_dropFrame ?_ h ?_
  · intro s u hr hw he
    obtain ⟨a, as, ha, e⟩ := exec_dropFrame_shape he
    simp only [runStateShape, RunStateShape.mk.injEq] at e
    subst r w
    simp only [reads, writes, e.1, e.2.1, e.2.2.1, e.2.2.2, ha, List.tail_cons, and_self]
  · cases r <;> simp only [natSum, List.tail_cons, List.tail_nil] at * <;> omega

private def pop (tail : Bool) (r : List Nat) := if tail then r.tail else r
private def saved (tail : Bool) (r : List Nat) := if tail then r.headD 0 else 0

private theorem pop_sum (tail : Bool) (r : List Nat) :
    natSum (pop tail r) + saved tail r = natSum r := by
  cases tail <;> cases r <;> simp [pop, saved, Nat.add_comm]

/-- Split the max into two independent inequalities, moving subtraction
to the budget side so the first inequality can use the whole saved frame. -/
private def Bound (tail : Bool) (p : Program) (n : Nat × Nat) :=
  ∀ ⦃r w k⦄, natSum r + natSum w + n.1 ≤ k + saved tail r →
    natSum r + natSum w + n.2 ≤ k → Safe p k r w (pop tail r) w

variable {tail : Bool} {n m : Nat × Nat}

private theorem Bound.comp (b : Nat) (hp : Bound tail p n) (hq : Bound true q m) :
    Bound tail (.newFrame b ;;; p ;;; .moveFrame ;;; q) (compExtra b n m) := by
  intro r w k h₁ h₂
  simp only [compExtra] at h₁ h₂
  have e := pop_sum tail r
  have first : Safe p k r (b :: w) (pop tail r) (b :: w) :=
    hp (by rw [natSum]; omega) (by rw [natSum]; omega)
  have last : Safe q k (b :: pop tail r) w (pop tail r) w := by
    apply hq (r := b :: pop tail r)
    · simp only [natSum, saved, ↓reduceIte, List.headD_cons]; omega
    · rw [natSum]; omega
  exact (((newSafe (by omega)).seq first).seq (moveSafe (by omega))).seq last

private theorem Bound.pair (hp : Bound false p n) (hq : Bound tail q m) :
    Bound tail (p ;;; q) (pairExtra n m) := by
  intro r w k h₁ h₂
  simp only [pairExtra] at h₁ h₂
  exact (hp (r := r) (w := w) (k := k) (by omega) (by omega)).seq
    (hq (r := r) h₁ (by omega))

private theorem Bound.branch (hp : Bound tail p n) (hq : Bound tail q m) :
    Bound tail (.branch p q) (caseExtra n m) := by
  intro r w k h₁ h₂
  simp only [caseExtra] at h₁ h₂
  exact (hp (r := r) (w := w) (k := k) (by omega) (by omega)).branch
    (hq (by omega) (by omega))

private theorem Bound.inject (tag : Bool) (b : Nat) (hp : Bound tail p n) :
    Bound tail (.write tag ;;; .skip b ;;; p) n := by
  intro r w k h₁ h₂
  have h : natSum r + natSum w ≤ k := by omega
  exact ((same (visited_write tag) exec_write_shape h).seq
    (same (visited_skip b) exec_skip_shape h)).seq (hp h₁ h₂)

private theorem Bound.bump (b : Nat) (hp : Bound false p n) :
    Bound false (bump b p) n := by
  intro r w k h₁ h₂
  have h : natSum r + natSum w ≤ k := by omega
  exact ((same (visited_fwd b) exec_fwd_shape h).seq (hp h₁ h₂)).seq
    (same (visited_bwd b) exec_bwd_shape h)

private theorem Bound.fwd (b : Nat) (hp : Bound true p n) :
    Bound true (.fwd b ;;; p) n := by
  intro r w k h₁ h₂
  have h : natSum r + natSum w ≤ k := by omega
  exact (same (visited_fwd b) exec_fwd_shape h).seq (hp h₁ h₂)

private theorem bounds : {A B : Ty} → (t : Term J A B) → t.IsCore →
    Bound false (translateOff t) (tcoExtra t) ∧ Bound true (translateOn t) (tcoExtra t)
  | A, _, .iden, _ => by
    constructor <;> intro r w k _ h
    · exact same (visited_copy A.bitSize) exec_copy_shape h
    · exact (same (visited_copy A.bitSize) exec_copy_shape h).seq (dropSafe h)
  | _, _, .unit, _ => by
    constructor <;> intro r w k _ h
    · exact same (fun _ _ => Iff.rfl) exec_nop_shape h
    · exact dropSafe h
  | _, _, .comp s t, h =>
    ⟨(bounds s h.1).1.comp _ (bounds t h.2).2, (bounds s h.1).2.comp _ (bounds t h.2).2⟩
  | _, _, .pair s t, h =>
    ⟨(bounds s h.1).1.pair (bounds t h.2).1, (bounds s h.1).1.pair (bounds t h.2).2⟩
  | _, _, .case s t, h =>
    ⟨((bounds s h.1).1.bump _).branch ((bounds t h.2).1.bump _),
     ((bounds s h.1).2.fwd _).branch ((bounds t h.2).2.fwd _)⟩
  | _, _, .injl t, h => ⟨(bounds t h).1.inject false _, (bounds t h).2.inject false _⟩
  | _, _, .injr t, h => ⟨(bounds t h).1.inject true _, (bounds t h).2.inject true _⟩
  | _, _, .take t, h => bounds t h
  | _, _, .drop t, h => ⟨(bounds t h).1.bump _, (bounds t h).2.fwd _⟩
  | _, _, .assertl _ _, h | _, _, .assertr _ _, h | _, _, .fail _ _, h
  | _, _, .witness _, h | _, _, .disconnect _ _, h | _, _, .word _ _, h
  | _, _, .jet _, h => False.elim h

private theorem Bound.peak (hp : Bound tail p n) {s u : RunState} (h : Visited p s u) :
    runStateCells u ≤ runStateCells s + max (n.1 - saved tail (reads s)) n.2 := by
  rw [cells s]
  exact (hp (r := reads s) (w := writes s) (k := _) (by omega) (by omega)).peak rfl rfl h

end

theorem translateOff_cellBound (t : Term J A B) (ht : t.IsCore) {s u : RunState}
    (h : Visited (translateOff t) s u) :
    runStateCells u ≤ runStateCells s + max (tcoExtra t).1 (tcoExtra t).2 :=
  (bounds t ht).1.peak h

theorem translateOn_cellBound (t : Term J A B) (ht : t.IsCore) {s u : RunState}
    (h : Visited (translateOn t) s u) :
    runStateCells u ≤ runStateCells s +
      max ((tcoExtra t).1 - readSize s.activeReadFrame) (tcoExtra t).2 :=
  (bounds t ht).2.peak h

/-- Theorem C.2. Every state visited from the initial two frames fits the static budget. -/
theorem tco_cellBound_correct (t : Term J A B) (ht : t.IsCore) (a : A.Sem) {u : RunState}
    (h : Visited (translateOff t) (fillContext emptyCtx (localBegin B a)) u) :
    runStateCells u ≤ tcoTotalCells t := by
  have e := translateOff_cellBound t ht h
  rwa [StaticAnalysis.localBegin_cells] at e

/-! ## Agreement with admission accounting -/

open Admission StaticAnalysis

/-- Use the admission recurrence with a chosen frame unit and addition law. -/
def coreSpace (add : Nat → Nat → Nat) (size : Nat → Nat) :
    {A B : Ty} → Term J A B → Extra
  | _, _, .comp (B := B) s t =>
    space add .comp (coreSpace add size s) (coreSpace add size t) 0 (size B.bitSize)
  | _, _, .pair s t => space add .pair (coreSpace add size s) (coreSpace add size t) 0 0
  | _, _, .case s t => space add .other (coreSpace add size s) (coreSpace add size t) 0 0
  | _, _, .injl t | _, _, .injr t | _, _, .take t | _, _, .drop t => coreSpace add size t
  | _, _, _ => ⟨0, 0⟩

/-- With unbounded addition and unrounded frame widths, the two entries
of the admission recurrence are precisely the paper's two components. -/
theorem tcoExtra_space (t : Term J A B) (h : t.IsCore) :
    coreSpace (· + ·) id t = ⟨(tcoExtra t).1, (tcoExtra t).2⟩ := by
  induction t <;> simp only [Term.IsCore] at h
  all_goals try contradiction
  all_goals
    try obtain ⟨hl, hr⟩ := h
    simp only [coreSpace, tcoExtra, compExtra, pairExtra, caseExtra, space, peak, id, *]
  congr 1
  omega

theorem admission_space (bits : Nat) (jc : JetCost J) (t : Term J A B) (h : t.IsCore) :
    (fold bits jc t).cells = coreSpace sat id t ∧
    (fold bits jc t).uwords = coreSpace wrap (fun n => round n bits) t := by
  induction t <;> simp only [Term.IsCore] at h
  all_goals try contradiction
  all_goals
    try obtain ⟨hl, hr⟩ := h
    simp_all only [fold, combine, hidden, coreSpace, space, peak, Nat.max_zero, id, and_self]

/-- Clipping commutes with this max-plus recurrence, even at saturation. -/
theorem tcoExtra_admission (bits : Nat) (jc : JetCost J) (t : Term J A B) (h : t.IsCore) :
    (fold bits jc t).cells = ⟨clip (tcoExtra t).1, clip (tcoExtra t).2⟩ := by
  rw [(admission_space bits jc t h).1]
  induction t <;> simp only [Term.IsCore] at h
  all_goals try contradiction
  all_goals
    try obtain ⟨hl, hr⟩ := h
    simp only [coreSpace, tcoExtra, compExtra, pairExtra, caseExtra, space, peak, id, *]
  all_goals congr 1 <;> simp only [sat, clip] <;> omega

theorem tcoTotalCells_admission (bits : Nat) (jc : JetCost J) (t : Term J A B) (h : t.IsCore) :
    (totals bits A.bitSize B.bitSize (fold bits jc t)).cells = clip (tcoTotalCells t) := by
  simp only [totals, tcoExtra_admission bits jc t h, sat, clip, tcoTotalCells]
  omega

end Simplicity.Paper
