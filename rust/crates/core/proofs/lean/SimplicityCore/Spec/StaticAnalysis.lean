import SimplicityCore.Spec.Ty
import SimplicityCore.Spec.Term
import SimplicityCore.Spec.MerkleRoot
import SimplicityCore.Spec.Semantics
import SimplicityCore.Spec.BitMachine
import SimplicityCore.Spec.Translate

namespace Simplicity

namespace StaticAnalysis

open BitMachine

/-! ### Bit Machine shape-preservation helpers and theorem -/

private theorem exec_seq_running {p q : Program} {s₀ s₂ : RunState}
    (h : exec (p ;;; q) s₀ = .running s₂) :
    ∃ s₁, exec p s₀ = .running s₁ ∧ exec q s₁ = .running s₂ := by
  rw [exec] at h
  cases hp : exec p s₀ with
  | running s₁ => rw [hp] at h; exact ⟨s₁, rfl, h⟩
  | aborted => rw [hp] at h; cases h
  | crashed => rw [hp] at h; cases h

private theorem exec_branch_running {p q : Program} {s₀ s₁ : RunState}
    (h : exec (.branch p q) s₀ = .running s₁) :
    exec p s₀ = .running s₁ ∨ exec q s₀ = .running s₁ := by
  rw [exec] at h
  cases hn : s₀.activeReadFrame.nextData with
  | nil => rw [hn] at h; cases h
  | cons c _ =>
      cases c with
      | none => rw [hn] at h; cases h
      | some b =>
          cases b with
          | false => rw [hn] at h; exact Or.inl h
          | true => rw [hn] at h; exact Or.inr h

private theorem exec_bump_shape {n : Nat} {p : Program}
    (hp : ∀ {s₀ s₁ : RunState}, exec p s₀ = .running s₁ → runStateShape s₀ = runStateShape s₁)
    {s₀ s₃ : RunState} (h : exec (bump n p) s₀ = .running s₃) :
    runStateShape s₀ = runStateShape s₃ := by
  rcases exec_seq_running h with ⟨s₂, h12, h23⟩
  rcases exec_seq_running h12 with ⟨s₁, h01, h12'⟩
  exact (exec_fwd_shape h01).symm.trans ((hp h12').trans (exec_bwd_shape h23).symm)

private theorem bracket_shape {n : Nat} {s₀ s₁ s₂ s₃ s₄ s₅ : RunState}
    (h1 : exec (.newFrame n) s₀ = .running s₁)
    (h2 : runStateShape s₁ = runStateShape s₂)
    (h3 : exec .moveFrame s₂ = .running s₃)
    (h4 : runStateShape s₃ = runStateShape s₄)
    (h5 : exec .dropFrame s₄ = .running s₅) :
    runStateShape s₀ = runStateShape s₅ := by
  have hs1 := exec_newFrame_shape h1
  have hs2 : runStateShape s₂ =
      ⟨s₀.inactiveReadFrames.map readSize, readSize s₀.activeReadFrame, n,
       writeSize s₀.activeWriteFrame :: s₀.inactiveWriteFrames.map writeSize⟩ :=
    h2.symm.trans hs1
  have h2irf := congrArg RunStateShape.inactiveReadFrameSizes hs2
  have h2arf := congrArg RunStateShape.activeReadFrameSize hs2
  have h2awf := congrArg RunStateShape.activeWriteFrameSize hs2
  have h2iwf := congrArg RunStateShape.inactiveWriteFrameSizes hs2
  simp only [runStateShape] at h2irf h2arf h2awf h2iwf
  rcases exec_moveFrame_shape h3 with ⟨awfSize, iwfSizes, h3iwf, hs3⟩
  rw [h2iwf] at h3iwf
  injection h3iwf with hawf hiwf
  rw [h2irf, h2arf, h2awf, ← hawf, ← hiwf] at hs3
  have hs4 : runStateShape s₄ =
      ⟨readSize s₀.activeReadFrame :: s₀.inactiveReadFrames.map readSize, n,
       writeSize s₀.activeWriteFrame, s₀.inactiveWriteFrames.map writeSize⟩ :=
    h4.symm.trans hs3
  have h4irf := congrArg RunStateShape.inactiveReadFrameSizes hs4
  have h4awf := congrArg RunStateShape.activeWriteFrameSize hs4
  have h4iwf := congrArg RunStateShape.inactiveWriteFrameSizes hs4
  simp only [runStateShape] at h4irf h4awf h4iwf
  rcases exec_dropFrame_shape h5 with ⟨arfSize, irfSizes, h5irf, hs5⟩
  rw [h4irf] at h5irf
  injection h5irf with harf hirf
  rw [h4awf, h4iwf, ← harf, ← hirf] at hs5
  exact hs5.symm

/-- **State-Shape Preservation (all 16 combinators, Coq `StaticAnalysis.StateShape` parity)**:
executing any translated Simplicity term from an arbitrary `RunState` preserves its
frame-size shape whenever execution finishes in `.running`. No framing or typing
precondition on `s₀` is required. -/
theorem translate_preserves_shape {J : Ty → Ty → Type} {Env : Type} (js : JetSem J Env) (env : Env) :
    {A B : Ty} → (t : Term J A B) → {s₀ s₁ : RunState} →
      exec (translate js env t) s₀ = .running s₁ →
      runStateShape s₀ = runStateShape s₁
  | _, _, .iden, _, _, h => (exec_copy_shape h).symm
  | _, _, .comp s t, _, _, h => by
      simp only [translate] at h
      rcases exec_seq_running h with ⟨s₄, h04, h45⟩
      rcases exec_seq_running h04 with ⟨s₃, h03, h34⟩
      rcases exec_seq_running h03 with ⟨s₂, h02, h23⟩
      rcases exec_seq_running h02 with ⟨s₁, h01, h12⟩
      exact bracket_shape h01
        (translate_preserves_shape js env s h12) h23
        (translate_preserves_shape js env t h34) h45
  | _, _, .unit, _, _, h => (exec_nop_shape h).symm
  | _, _, .injl t, _, _, h => by
      simp only [translate] at h
      rcases exec_seq_running h with ⟨s₂, h02, h23⟩
      rcases exec_seq_running h02 with ⟨s₁, h01, h12⟩
      exact (exec_write_shape h01).symm.trans
        ((exec_skip_shape h12).symm.trans (translate_preserves_shape js env t h23))
  | _, _, .injr t, _, _, h => by
      simp only [translate] at h
      rcases exec_seq_running h with ⟨s₂, h02, h23⟩
      rcases exec_seq_running h02 with ⟨s₁, h01, h12⟩
      exact (exec_write_shape h01).symm.trans
        ((exec_skip_shape h12).symm.trans (translate_preserves_shape js env t h23))
  | _, _, .case s t, _, _, h => by
      simp only [translate] at h
      rcases exec_branch_running h with hl | hr
      · exact exec_bump_shape (translate_preserves_shape js env s) hl
      · exact exec_bump_shape (translate_preserves_shape js env t) hr
  | _, _, .pair s t, _, _, h => by
      simp only [translate] at h
      rcases exec_seq_running h with ⟨s₁, h01, h12⟩
      exact (translate_preserves_shape js env s h01).trans
        (translate_preserves_shape js env t h12)
  | _, _, .take t, _, _, h => translate_preserves_shape js env t h
  | _, _, .drop t, _, _, h =>
      exec_bump_shape (translate_preserves_shape js env t) h
  | _, _, .assertl s _, _, _, h => by
      simp only [translate] at h
      rcases exec_branch_running h with hl | hr
      · exact exec_bump_shape (translate_preserves_shape js env s) hl
      · simp only [exec, reduceCtorEq] at hr
  | _, _, .assertr _ t, _, _, h => by
      simp only [translate] at h
      rcases exec_branch_running h with hl | hr
      · simp only [exec, reduceCtorEq] at hl
      · exact exec_bump_shape (translate_preserves_shape js env t) hr
  | _, _, .fail _ _, _, _, h => by
      simp only [translate, exec, reduceCtorEq] at h
  | _, _, .witness _, _, _, h => (exec_writeCells_shape h).symm
  | _, _, .disconnect s t, _, _, h => by
      simp only [translate] at h
      rcases exec_seq_running h with ⟨s₁₁, h011, h1112⟩
      rcases exec_seq_running h011 with ⟨s₁₀, h010, h1011⟩
      rcases exec_seq_running h010 with ⟨s₉, h09, h910⟩
      rcases exec_seq_running h09 with ⟨s₈, h08, h89⟩
      rcases exec_seq_running h08 with ⟨s₇, h07, h78⟩
      rcases exec_seq_running h07 with ⟨s₆, h06, h67⟩
      rcases exec_seq_running h06 with ⟨s₅, h05, h56⟩
      rcases exec_seq_running h05 with ⟨s₄, h04, h45⟩
      rcases exec_seq_running h04 with ⟨s₃, h03, h34⟩
      rcases exec_seq_running h03 with ⟨s₂, h02, h23⟩
      rcases exec_seq_running h02 with ⟨s₁, h01, h12⟩
      have h13 : runStateShape s₁ = runStateShape s₃ :=
        (exec_writeCells_shape h12).symm.trans (exec_copy_shape h23).symm
      have h710 : runStateShape s₇ = runStateShape s₁₀ :=
        (exec_copy_shape h78).symm.trans
          ((exec_fwd_shape h89).symm.trans (translate_preserves_shape js env t h910))
      have h411 : runStateShape s₄ = runStateShape s₁₁ :=
        bracket_shape h45 (translate_preserves_shape js env s h56) h67 h710 h1011
      exact bracket_shape h01 h13 h34 h411 h1112
  | _, _, .word _ _, _, _, h => (exec_writeCells_shape h).symm
  | _, _, .jet _, _, _, h => (exec_callJet_shape h).symm

/-- Corollary: any terminating translated Simplicity term preserves total live cells. -/
theorem translate_preserves_cells {J : Ty → Ty → Type} {Env : Type} (js : JetSem J Env) (env : Env)
    {A B : Ty} (t : Term J A B) {s₀ s₁ : RunState}
    (h : exec (translate js env t) s₀ = .running s₁) :
    runStateCells s₁ = runStateCells s₀ :=
  runStateCells_of_shape_eq (translate_preserves_shape js env t h).symm

/-- Corollary: any terminating translated Simplicity term preserves total live frames. -/
theorem translate_preserves_frames {J : Ty → Ty → Type} {Env : Type} (js : JetSem J Env) (env : Env)
    {A B : Ty} (t : Term J A B) {s₀ s₁ : RunState}
    (h : exec (translate js env t) s₀ = .running s₁) :
    runStateFrames s₁ = runStateFrames s₀ :=
  runStateFrames_of_shape_eq (translate_preserves_shape js env t h).symm

/-! ### Exact consensus static resource bounds (`rust-simplicity/src/analysis.rs` parity) -/

/-- Fixed per-combinator execution overhead in milli weight units (`Cost::OVERHEAD`). -/
def costOverhead : Nat := 100

/-- Number of top-level I/O frames (one active read frame and one active write frame,
matching `analysis::IO_EXTRA_FRAMES`). -/
def ioExtraFrames : Nat := 2

/-- Static CPU cost assignment (in milli weight units) for an abstract jet family `J`. -/
structure JetCost (J : Ty → Ty → Type) where
  cost : {A B : Ty} → J A B → Nat

/-- Empty jet cost assignment for jet-free terms (`J := fun _ _ => PEmpty`). -/
def JetCost.empty : JetCost (fun _ _ => PEmpty) where
  cost j := nomatch j

/-- Static Bit Machine resource bounds for a Simplicity node (matching
`rust-simplicity/src/analysis.rs` `NodeBounds`). -/
structure NodeBounds where
  extraCells : Nat
  extraFrames : Nat
  cost : Nat
  deriving DecidableEq, Repr

/-- Extra Bit Machine cells required beyond the root's source and target I/O frames
(independent of jet costs). -/
def extraCells {J : Ty → Ty → Type} : {A B : Ty} → Term J A B → Nat
  | _, _, .iden => 0
  | _, _, .unit => 0
  | _, _, .injl t => extraCells t
  | _, _, .injr t => extraCells t
  | _, _, .take t => extraCells t
  | _, _, .drop t => extraCells t
  | _, _, .comp (B := B) s t => B.bitSize + max (extraCells s) (extraCells t)
  | _, _, .case s t => max (extraCells s) (extraCells t)
  | _, _, .assertl s _ => extraCells s
  | _, _, .assertr _ t => extraCells t
  | _, _, .pair s t => max (extraCells s) (extraCells t)
  | A, .prod B _, .disconnect (C := C) s t =>
      (Ty.prod (.word 8) A).bitSize + (Ty.prod B C).bitSize + max (extraCells s) (extraCells t)
  | _, B, .witness _ => B.bitSize
  | _, _, .fail _ _ => 0
  | _, _, .word _ _ => 0
  | _, _, .jet _ => 0

/-- Extra Bit Machine frames required beyond the root's two I/O frames
(independent of jet costs). -/
def extraFrames {J : Ty → Ty → Type} : {A B : Ty} → Term J A B → Nat
  | _, _, .iden => 0
  | _, _, .unit => 0
  | _, _, .injl t => extraFrames t
  | _, _, .injr t => extraFrames t
  | _, _, .take t => extraFrames t
  | _, _, .drop t => extraFrames t
  | _, _, .comp s t => 1 + max (extraFrames s) (extraFrames t)
  | _, _, .case s t => max (extraFrames s) (extraFrames t)
  | _, _, .assertl s _ => extraFrames s
  | _, _, .assertr _ t => extraFrames t
  | _, _, .pair s t => max (extraFrames s) (extraFrames t)
  | _, _, .disconnect s t => 2 + max (extraFrames s) (extraFrames t)
  | _, _, .witness _ => 0
  | _, _, .fail _ _ => 0
  | _, _, .word _ _ => 0
  | _, _, .jet _ => 0

/-- Exact worst-case static CPU cost bound in milli weight units over `Nat`,
matching the recurrence in `rust-simplicity/src/analysis.rs` (`NodeBounds`, lines
256–424) across all 16 combinators (a saturating `u32` implementation computes
`min (costBound jc t) u32::MAX`). -/
def costBound {J : Ty → Ty → Type} (jc : JetCost J) : {A B : Ty} → Term J A B → Nat
  | A, _, .iden => costOverhead + A.bitSize
  | _, _, .unit => costOverhead
  | _, _, .injl t => costOverhead + costBound jc t
  | _, _, .injr t => costOverhead + costBound jc t
  | _, _, .take t => costOverhead + costBound jc t
  | _, _, .drop t => costOverhead + costBound jc t
  | _, _, .comp (B := B) s t => costOverhead + B.bitSize + costBound jc s + costBound jc t
  | _, _, .case s t => costOverhead + max (costBound jc s) (costBound jc t)
  | _, _, .assertl s _ => costOverhead + costBound jc s
  | _, _, .assertr _ t => costOverhead + costBound jc t
  | _, _, .pair s t => costOverhead + costBound jc s + costBound jc t
  | A, .prod B _, .disconnect (C := C) s t =>
      let leftSrc := (Ty.prod (.word 8) A).bitSize
      let leftTgt := (Ty.prod B C).bitSize
      costOverhead + leftSrc + leftSrc + leftTgt + B.bitSize + costBound jc s + costBound jc t
  | _, B, .witness _ => costOverhead + B.bitSize
  | _, _, .fail _ _ => 0
  | _, _, .word n _ => costOverhead + (Ty.word n).bitSize
  | _, _, .jet j => costOverhead + jc.cost j

/-- Bundled static resource bounds matching `rust-simplicity/src/analysis.rs::NodeBounds`. -/
def nodeBounds {J : Ty → Ty → Type} (jc : JetCost J) {A B : Ty} (t : Term J A B) : NodeBounds where
  extraCells := extraCells t
  extraFrames := extraFrames t
  cost := costBound jc t

@[simp]
theorem nodeBounds_extraCells {J : Ty → Ty → Type} (jc : JetCost J) {A B : Ty} (t : Term J A B) :
    (nodeBounds jc t).extraCells = extraCells t := rfl

@[simp]
theorem nodeBounds_extraFrames {J : Ty → Ty → Type} (jc : JetCost J) {A B : Ty} (t : Term J A B) :
    (nodeBounds jc t).extraFrames = extraFrames t := rfl

@[simp]
theorem nodeBounds_cost {J : Ty → Ty → Type} (jc : JetCost J) {A B : Ty} (t : Term J A B) :
    (nodeBounds jc t).cost = costBound jc t := rfl

theorem nodeBounds_extraCells_indep {J : Ty → Ty → Type} (jc₁ jc₂ : JetCost J)
    {A B : Ty} (t : Term J A B) :
    (nodeBounds jc₁ t).extraCells = (nodeBounds jc₂ t).extraCells := rfl

theorem nodeBounds_extraFrames_indep {J : Ty → Ty → Type} (jc₁ jc₂ : JetCost J)
    {A B : Ty} (t : Term J A B) :
    (nodeBounds jc₁ t).extraFrames = (nodeBounds jc₂ t).extraFrames := rfl

/-- Total Bit Machine cell bound for a root term `t : A ⊢ B` (input + output + extra cells). -/
def totalCells {J : Ty → Ty → Type} {A B : Ty} (t : Term J A B) : Nat :=
  A.bitSize + B.bitSize + extraCells t

/-- Total Bit Machine frame bound for a root term `t : A ⊢ B` (`ioExtraFrames + extraFrames`). -/
def totalFrames {J : Ty → Ty → Type} {A B : Ty} (t : Term J A B) : Nat :=
  ioExtraFrames + extraFrames t

/-! ### Compositional resource-bound framework for `Visited` traces -/

private structure ShapeMeasure where
  val : RunState → Nat
  newFrameDelta : Nat → Nat
  of_shape : ∀ {s₁ s₂ : RunState}, runStateShape s₁ = runStateShape s₂ → val s₁ = val s₂
  newFrame : ∀ {n : Nat} {s s' : RunState},
    exec (.newFrame n) s = .running s' → val s' = val s + newFrameDelta n
  moveFrame : ∀ {s s' : RunState}, exec .moveFrame s = .running s' → val s' = val s
  dropFrame : ∀ {s s' : RunState}, exec .dropFrame s = .running s' → val s' ≤ val s

private def cellsMeasure : ShapeMeasure where
  val := runStateCells
  newFrameDelta := id
  of_shape := runStateCells_of_shape_eq
  newFrame := exec_newFrame_cells
  moveFrame := exec_moveFrame_cells
  dropFrame h := by have := exec_dropFrame_cells h; omega

private def framesMeasure : ShapeMeasure where
  val := runStateFrames
  newFrameDelta := fun _ => 1
  of_shape := runStateFrames_of_shape_eq
  newFrame := exec_newFrame_frames
  moveFrame := exec_moveFrame_frames
  dropFrame h := by have := exec_dropFrame_frames h; omega

/-- `MeasureBound μ p peak delta` means every state `u` visited by `p` from `s`
satisfies `μ u ≤ μ s + peak`, and any normal exit `s'` satisfies `μ s' ≤ μ s + delta`. -/
private structure MeasureBound (μ : RunState → Nat) (p : Program) (peak delta : Nat) : Prop where
  visited : ∀ {s u : RunState}, Visited p s u → μ u ≤ μ s + peak
  exit : ∀ {s s' : RunState}, exec p s = .running s' → μ s' ≤ μ s + delta

private theorem MeasureBound.weaken {μ : RunState → Nat} {p : Program}
    {peak peak' delta delta' : Nat}
    (h : MeasureBound μ p peak delta) (hp : peak ≤ peak') (hd : delta ≤ delta') :
    MeasureBound μ p peak' delta' where
  visited hv := by have := h.visited hv; omega
  exit he := by have := h.exit he; omega

private theorem MeasureBound.with_exit_zero {μ : RunState → Nat} {p : Program} {peak delta : Nat}
    (h : MeasureBound μ p peak delta)
    (hexit : ∀ {s s' : RunState}, exec p s = .running s' → μ s' = μ s) :
    MeasureBound μ p peak 0 where
  visited := h.visited
  exit he := by rw [hexit he]; exact Nat.le_refl _

private theorem MeasureBound.of_step {μ : RunState → Nat} {p : Program} {d : Nat}
    (hvis : ∀ {s u : RunState}, Visited p s u → u = s ∨ exec p s = .running u)
    (hexec : ∀ {s s' : RunState}, exec p s = .running s' → μ s' ≤ μ s + d) :
    MeasureBound μ p d d where
  visited hv := by
    rcases hvis hv with rfl | he
    · omega
    · exact hexec he
  exit := hexec

private theorem MeasureBound.seq {μ : RunState → Nat} {p q : Program} {pp dp pq dq : Nat}
    (hp : MeasureBound μ p pp dp) (hq : MeasureBound μ q pq dq) :
    MeasureBound μ (p ;;; q) (max pp (dp + pq)) (dp + dq) where
  visited hv := by
    rcases hv with hvp | ⟨s', hpe, hvq⟩
    · have := hp.visited hvp; omega
    · have h1 := hp.exit hpe
      have h2 := hq.visited hvq
      omega
  exit he := by
    rcases exec_seq_running he with ⟨s', hpe, hqe⟩
    have h1 := hp.exit hpe
    have h2 := hq.exit hqe
    omega

private theorem MeasureBound.seq_zero {μ : RunState → Nat} {p q : Program} {pp dp : Nat}
    (hp : MeasureBound μ p pp dp) (hq : MeasureBound μ q 0 0) :
    MeasureBound μ (p ;;; q) pp dp where
  visited hv := by
    rcases hv with hvp | ⟨s', hpe, hvq⟩
    · exact hp.visited hvp
    · have h1 := hp.visited (visited_exec hpe)
      have h2 := hq.visited hvq
      omega
  exit he := by
    rcases exec_seq_running he with ⟨s', hpe, hqe⟩
    have h1 := hp.exit hpe
    have h2 := hq.exit hqe
    omega

private theorem MeasureBound.zero_seq {μ : RunState → Nat} {p q : Program} {pq dq : Nat}
    (hp : MeasureBound μ p 0 0) (hq : MeasureBound μ q pq dq) :
    MeasureBound μ (p ;;; q) pq dq where
  visited hv := by
    rcases hv with hvp | ⟨s', hpe, hvq⟩
    · have := hp.visited hvp; omega
    · have h1 := hp.exit hpe
      have h2 := hq.visited hvq
      omega
  exit he := by
    rcases exec_seq_running he with ⟨s', hpe, hqe⟩
    have h1 := hp.exit hpe
    have h2 := hq.exit hqe
    omega

private theorem MeasureBound.branch {μ : RunState → Nat} {p q : Program} {pp dp pq dq : Nat}
    (hp : MeasureBound μ p pp dp) (hq : MeasureBound μ q pq dq) :
    MeasureBound μ (.branch p q) (max pp pq) (max dp dq) where
  visited hv := by
    rcases visited_branch hv with rfl | hvp | hvq
    · omega
    · have := hp.visited hvp; omega
    · have := hq.visited hvq; omega
  exit he := by
    rcases exec_branch_running he with hep | heq
    · have := hp.exit hep; omega
    · have := hq.exit heq; omega

private theorem MeasureBound.of_shape_step (m : ShapeMeasure) {p : Program}
    (hvis : ∀ {s u : RunState}, Visited p s u → u = s ∨ exec p s = .running u)
    (hshape : ∀ {s s' : RunState}, exec p s = .running s' → runStateShape s' = runStateShape s) :
    MeasureBound m.val p 0 0 :=
  MeasureBound.of_step hvis (fun h => by rw [m.of_shape (hshape h)]; exact Nat.le_refl _)

private theorem MeasureBound.nop (m : ShapeMeasure) : MeasureBound m.val .nop 0 0 :=
  MeasureBound.of_shape_step m (fun h => Or.inl ((visited_nop _ _).mp h)) exec_nop_shape

private theorem MeasureBound.write (m : ShapeMeasure) (b : Bool) :
    MeasureBound m.val (.write b) 0 0 :=
  MeasureBound.of_shape_step m id exec_write_shape

private theorem MeasureBound.skip (m : ShapeMeasure) (n : Nat) :
    MeasureBound m.val (.skip n) 0 0 :=
  MeasureBound.of_shape_step m id exec_skip_shape

private theorem MeasureBound.copy (m : ShapeMeasure) (n : Nat) :
    MeasureBound m.val (.copy n) 0 0 :=
  MeasureBound.of_shape_step m id exec_copy_shape

private theorem MeasureBound.fwd (m : ShapeMeasure) (n : Nat) :
    MeasureBound m.val (.fwd n) 0 0 :=
  MeasureBound.of_shape_step m id exec_fwd_shape

private theorem MeasureBound.bwd (m : ShapeMeasure) (n : Nat) :
    MeasureBound m.val (.bwd n) 0 0 :=
  MeasureBound.of_shape_step m id exec_bwd_shape

private theorem MeasureBound.writeCells (m : ShapeMeasure) (cs : List Cell) :
    MeasureBound m.val (.writeCells cs) 0 0 :=
  MeasureBound.of_shape_step m id exec_writeCells_shape

private theorem MeasureBound.callJet (m : ShapeMeasure) (inBits outBits : Nat)
    (fn : List Cell → JetResult) :
    MeasureBound m.val (.callJet inBits outBits fn) 0 0 :=
  MeasureBound.of_shape_step m id exec_callJet_shape

private theorem MeasureBound.abort (m : ShapeMeasure) : MeasureBound m.val .abort 0 0 :=
  MeasureBound.of_step (fun h => Or.inl ((visited_abort _ _).mp h))
    (fun h => by simp only [exec, reduceCtorEq] at h)

private theorem MeasureBound.newFrame (m : ShapeMeasure) (n : Nat) :
    MeasureBound m.val (.newFrame n) (m.newFrameDelta n) (m.newFrameDelta n) :=
  MeasureBound.of_step id (fun h => by rw [m.newFrame h]; exact Nat.le_refl _)

private theorem MeasureBound.moveFrame (m : ShapeMeasure) : MeasureBound m.val .moveFrame 0 0 :=
  MeasureBound.of_step id (fun h => by rw [m.moveFrame h]; exact Nat.le_refl _)

private theorem MeasureBound.dropFrame (m : ShapeMeasure) : MeasureBound m.val .dropFrame 0 0 :=
  MeasureBound.of_step id (fun h => m.dropFrame h)

private theorem MeasureBound.bump (m : ShapeMeasure) (n : Nat) {p : Program} {ep : Nat}
    (hp : MeasureBound m.val p ep 0) :
    MeasureBound m.val (BitMachine.bump n p) ep 0 :=
  ((MeasureBound.fwd m n).zero_seq hp).seq_zero (MeasureBound.bwd m n)

private theorem MeasureBound.comp_bracket (m : ShapeMeasure) {n : Nat} {p q : Program} {ep eq : Nat}
    (hp : MeasureBound m.val p ep 0) (hq : MeasureBound m.val q eq 0)
    (hexit : ∀ {s s' : RunState},
      exec (.newFrame n ;;; p ;;; .moveFrame ;;; q ;;; .dropFrame) s = .running s' →
      m.val s' = m.val s) :
    MeasureBound m.val (.newFrame n ;;; p ;;; .moveFrame ;;; q ;;; .dropFrame)
      (m.newFrameDelta n + max ep eq) 0 := by
  have h1 := ((MeasureBound.newFrame m n).seq hp).seq_zero (MeasureBound.moveFrame m)
  have h2 := (h1.seq hq).seq_zero (MeasureBound.dropFrame m)
  exact (h2.weaken (by omega) (Nat.le_refl _)).with_exit_zero hexit

private theorem MeasureBound.disconnect_bracket (m : ShapeMeasure)
    {n₁ n₂ nCopyA nCopyB : Nat} {cmrCells : List Cell} {p q : Program} {ep eq : Nat}
    (hp : MeasureBound m.val p ep 0) (hq : MeasureBound m.val q eq 0)
    (hexit : ∀ {s s' : RunState},
      exec (.newFrame n₁ ;;; .writeCells cmrCells ;;; .copy nCopyA ;;; .moveFrame ;;;
            .newFrame n₂ ;;; p ;;; .moveFrame ;;; .copy nCopyB ;;; .fwd nCopyB ;;; q ;;;
            .dropFrame ;;; .dropFrame) s = .running s' →
      m.val s' = m.val s) :
    MeasureBound m.val
      (.newFrame n₁ ;;; .writeCells cmrCells ;;; .copy nCopyA ;;; .moveFrame ;;;
       .newFrame n₂ ;;; p ;;; .moveFrame ;;; .copy nCopyB ;;; .fwd nCopyB ;;; q ;;;
       .dropFrame ;;; .dropFrame)
      (m.newFrameDelta n₁ + m.newFrameDelta n₂ + max ep eq) 0 := by
  have h1 := (((MeasureBound.newFrame m n₁).seq_zero
    (MeasureBound.writeCells m cmrCells)).seq_zero
    (MeasureBound.copy m nCopyA)).seq_zero (MeasureBound.moveFrame m)
  have h2 := (h1.seq (MeasureBound.newFrame m n₂)).seq hp
  have h3 := ((h2.seq_zero (MeasureBound.moveFrame m)).seq_zero
    (MeasureBound.copy m nCopyB)).seq_zero (MeasureBound.fwd m nCopyB)
  have h4 := ((h3.seq hq).seq_zero (MeasureBound.dropFrame m)).seq_zero (MeasureBound.dropFrame m)
  exact (h4.weaken (by omega) (Nat.le_refl _)).with_exit_zero hexit

/-! ### Cell and frame bound soundness (all 16 combinators) -/

private theorem translate_cells_bound {J : Ty → Ty → Type} {Env : Type}
    (js : JetSem J Env) (env : Env) :
    {A B : Ty} → (t : Term J A B) →
      MeasureBound runStateCells (translate js env t) (extraCells t) 0
  | _, _, .iden => MeasureBound.copy cellsMeasure _
  | _, _, .unit => MeasureBound.nop cellsMeasure
  | _, _, .injl t =>
      ((MeasureBound.write cellsMeasure false).zero_seq
        (MeasureBound.skip cellsMeasure _)).zero_seq (translate_cells_bound js env t)
  | _, _, .injr t =>
      ((MeasureBound.write cellsMeasure true).zero_seq
        (MeasureBound.skip cellsMeasure _)).zero_seq (translate_cells_bound js env t)
  | _, _, .take t => translate_cells_bound js env t
  | _, _, .drop t => MeasureBound.bump cellsMeasure _ (translate_cells_bound js env t)
  | _, _, .comp s t =>
      MeasureBound.comp_bracket cellsMeasure
        (translate_cells_bound js env s) (translate_cells_bound js env t)
        (fun h => translate_preserves_cells js env (.comp s t) h)
  | _, _, .case s t =>
      ((MeasureBound.bump cellsMeasure _ (translate_cells_bound js env s)).branch
        (MeasureBound.bump cellsMeasure _ (translate_cells_bound js env t))).weaken
        (Nat.le_refl _) (by omega)
  | _, _, .assertl s _ =>
      ((MeasureBound.bump cellsMeasure _ (translate_cells_bound js env s)).branch
        (MeasureBound.abort cellsMeasure)).weaken
        (by simp only [extraCells]; omega) (by omega)
  | _, _, .assertr _ t =>
      ((MeasureBound.abort cellsMeasure).branch
        (MeasureBound.bump cellsMeasure _ (translate_cells_bound js env t))).weaken
        (by simp only [extraCells]; omega) (by omega)
  | _, _, .pair s t =>
      ((translate_cells_bound js env s).seq (translate_cells_bound js env t)).weaken
        (by simp only [extraCells]; omega) (by omega)
  | A, .prod B _, .disconnect (C := C) s t =>
      (MeasureBound.disconnect_bracket cellsMeasure
        (translate_cells_bound js env s) (translate_cells_bound js env t)
        (fun h => translate_preserves_cells js env (.disconnect s t) h)).weaken
        (by
          simp only [extraCells, cellsMeasure, id, Ty.bitSize, Ty.word_bitSize]
          omega)
        (Nat.le_refl 0)
  | _, _, .witness _ =>
      (MeasureBound.writeCells cellsMeasure _).weaken (Nat.zero_le _) (Nat.le_refl 0)
  | _, _, .fail _ _ => MeasureBound.abort cellsMeasure
  | _, _, .word _ _ => MeasureBound.writeCells cellsMeasure _
  | _, _, .jet _ => MeasureBound.callJet cellsMeasure _ _ _

private theorem translate_frames_bound {J : Ty → Ty → Type} {Env : Type}
    (js : JetSem J Env) (env : Env) :
    {A B : Ty} → (t : Term J A B) →
      MeasureBound runStateFrames (translate js env t) (extraFrames t) 0
  | _, _, .iden => MeasureBound.copy framesMeasure _
  | _, _, .unit => MeasureBound.nop framesMeasure
  | _, _, .injl t =>
      ((MeasureBound.write framesMeasure false).zero_seq
        (MeasureBound.skip framesMeasure _)).zero_seq (translate_frames_bound js env t)
  | _, _, .injr t =>
      ((MeasureBound.write framesMeasure true).zero_seq
        (MeasureBound.skip framesMeasure _)).zero_seq (translate_frames_bound js env t)
  | _, _, .take t => translate_frames_bound js env t
  | _, _, .drop t => MeasureBound.bump framesMeasure _ (translate_frames_bound js env t)
  | _, _, .comp s t =>
      MeasureBound.comp_bracket framesMeasure
        (translate_frames_bound js env s) (translate_frames_bound js env t)
        (fun h => translate_preserves_frames js env (.comp s t) h)
  | _, _, .case s t =>
      ((MeasureBound.bump framesMeasure _ (translate_frames_bound js env s)).branch
        (MeasureBound.bump framesMeasure _ (translate_frames_bound js env t))).weaken
        (Nat.le_refl _) (by omega)
  | _, _, .assertl s _ =>
      ((MeasureBound.bump framesMeasure _ (translate_frames_bound js env s)).branch
        (MeasureBound.abort framesMeasure)).weaken
        (by simp only [extraFrames]; omega) (by omega)
  | _, _, .assertr _ t =>
      ((MeasureBound.abort framesMeasure).branch
        (MeasureBound.bump framesMeasure _ (translate_frames_bound js env t))).weaken
        (by simp only [extraFrames]; omega) (by omega)
  | _, _, .pair s t =>
      ((translate_frames_bound js env s).seq (translate_frames_bound js env t)).weaken
        (by simp only [extraFrames]; omega) (by omega)
  | _, _, .disconnect s t =>
      (MeasureBound.disconnect_bracket framesMeasure
        (translate_frames_bound js env s) (translate_frames_bound js env t)
        (fun h => translate_preserves_frames js env (.disconnect s t) h)).weaken
        (by simp only [extraFrames, framesMeasure]; omega)
        (Nat.le_refl 0)
  | _, _, .witness _ => MeasureBound.writeCells framesMeasure _
  | _, _, .fail _ _ => MeasureBound.abort framesMeasure
  | _, _, .word _ _ => MeasureBound.writeCells framesMeasure _
  | _, _, .jet _ => MeasureBound.callJet framesMeasure _ _ _

/-- **Cell-Bound Soundness (all 16 combinators, Coq `StaticAnalysis.MaximumMemory` parity)**:
every intermediate or final `RunState` visited during execution of `translate js env t` from
any starting state `s` (including aborting runs) allocates at most `runStateCells s + extraCells t`
total cells. -/
theorem cellBound_correct {J : Ty → Ty → Type} {Env : Type} (js : JetSem J Env) (env : Env)
    {A B : Ty} (t : Term J A B) {s u : RunState}
    (h : Visited (translate js env t) s u) :
    runStateCells u ≤ runStateCells s + extraCells t :=
  (translate_cells_bound js env t).visited h

/-- **Frame-Bound Soundness (all 16 combinators)**:
every intermediate or final `RunState` visited during execution of `translate js env t` from
any starting state `s` (including aborting runs) holds at most `runStateFrames s + extraFrames t`
live frames. -/
theorem frameBound_correct {J : Ty → Ty → Type} {Env : Type} (js : JetSem J Env) (env : Env)
    {A B : Ty} (t : Term J A B) {s u : RunState}
    (h : Visited (translate js env t) s u) :
    runStateFrames u ≤ runStateFrames s + extraFrames t :=
  (translate_frames_bound js env t).visited h

/-! ### Dynamic operational cost model and `costBound_correct` -/

/-- Reference dynamic CPU cost model (in milli weight units) for executing `t` on
input `a`: short-circuits on `none` in `comp`/`pair`/`disconnect`, charges only the live
branch in `case`/`assertl`/`assertr`, charges `0` on `fail`, and charges `costOverhead`
plus bit-width or jet costs on visited combinators matching the `NodeBounds` cost model. -/
def execCost {J : Ty → Ty → Type} {Env : Type} (js : JetSem J Env) (env : Env) (jc : JetCost J) :
    {A B : Ty} → Term J A B → A.Sem → Nat
  | A, _, .iden, _ => costOverhead + A.bitSize
  | _, _, .unit, _ => costOverhead
  | _, _, .injl t, a => costOverhead + execCost js env jc t a
  | _, _, .injr t, a => costOverhead + execCost js env jc t a
  | _, _, .take t, (a, _) => costOverhead + execCost js env jc t a
  | _, _, .drop t, (_, b) => costOverhead + execCost js env jc t b
  | _, _, .comp (B := B) s t, a =>
      match eval js env s a with
      | none => costOverhead + B.bitSize + execCost js env jc s a
      | some b => costOverhead + B.bitSize + execCost js env jc s a + execCost js env jc t b
  | _, _, .case s _, (.inl a, c) => costOverhead + execCost js env jc s (a, c)
  | _, _, .case _ t, (.inr b, c) => costOverhead + execCost js env jc t (b, c)
  | _, _, .assertl s _, (.inl a, c) => costOverhead + execCost js env jc s (a, c)
  | _, _, .assertl _ _, (.inr _, _) => costOverhead
  | _, _, .assertr _ _, (.inl _, _) => costOverhead
  | _, _, .assertr _ t, (.inr b, c) => costOverhead + execCost js env jc t (b, c)
  | _, _, .pair s t, a =>
      match eval js env s a with
      | none => costOverhead + execCost js env jc s a
      | some _ => costOverhead + execCost js env jc s a + execCost js env jc t a
  | A, .prod B _, .disconnect (C := C) s t, a =>
      let leftSrc := (Ty.prod (.word 8) A).bitSize
      let leftTgt := (Ty.prod B C).bitSize
      let cmrVal := (Ty.wordEquiv 8).invFun (Merkle.cmr js.toJetRoot t).toBitVec
      match eval js env s (cmrVal, a) with
      | none =>
          costOverhead + leftSrc + leftSrc + leftTgt + execCost js env jc s (cmrVal, a)
      | some (_, mid) =>
          costOverhead + leftSrc + leftSrc + leftTgt + B.bitSize +
            execCost js env jc s (cmrVal, a) + execCost js env jc t mid
  | _, B, .witness _, _ => costOverhead + B.bitSize
  | _, _, .fail _ _, _ => 0
  | _, _, .word n _, _ => costOverhead + (Ty.word n).bitSize
  | _, _, .jet j, _ => costOverhead + jc.cost j

/-- **Cost-Bound Soundness (all 16 combinators)**:
the dynamic execution cost of any Simplicity term `t` on any input `a` never exceeds its
consensus static cost bound `(nodeBounds jc t).cost`. -/
theorem costBound_correct {J : Ty → Ty → Type} {Env : Type}
    (js : JetSem J Env) (env : Env) (jc : JetCost J) :
    {A B : Ty} → (t : Term J A B) → (a : A.Sem) →
      execCost js env jc t a ≤ (nodeBounds jc t).cost
  | _, _, .iden, _ => Nat.le_refl _
  | _, _, .unit, _ => Nat.le_refl _
  | _, _, .injl t, a => Nat.add_le_add_left (costBound_correct js env jc t a) costOverhead
  | _, _, .injr t, a => Nat.add_le_add_left (costBound_correct js env jc t a) costOverhead
  | _, _, .take t, (a, _) => Nat.add_le_add_left (costBound_correct js env jc t a) costOverhead
  | _, _, .drop t, (_, b) => Nat.add_le_add_left (costBound_correct js env jc t b) costOverhead
  | _, _, .comp s t, a => by
      simp only [execCost, nodeBounds, costBound]
      have ihs := costBound_correct js env jc s a
      simp only [nodeBounds] at ihs
      cases eval js env s a with
      | none => dsimp only; omega
      | some b =>
          dsimp only
          have iht := costBound_correct js env jc t b
          simp only [nodeBounds] at iht
          omega
  | _, _, .case s _, (.inl a, c) =>
      Nat.add_le_add_left
        (Nat.le_trans (costBound_correct js env jc s (a, c)) (Nat.le_max_left _ _)) costOverhead
  | _, _, .case _ t, (.inr b, c) =>
      Nat.add_le_add_left
        (Nat.le_trans (costBound_correct js env jc t (b, c)) (Nat.le_max_right _ _)) costOverhead
  | _, _, .assertl s _, (.inl a, c) =>
      Nat.add_le_add_left (costBound_correct js env jc s (a, c)) costOverhead
  | _, _, .assertl _ _, (.inr _, _) => Nat.le_add_right _ _
  | _, _, .assertr _ _, (.inl _, _) => Nat.le_add_right _ _
  | _, _, .assertr _ t, (.inr b, c) =>
      Nat.add_le_add_left (costBound_correct js env jc t (b, c)) costOverhead
  | _, _, .pair s t, a => by
      simp only [execCost, nodeBounds, costBound]
      have ihs := costBound_correct js env jc s a
      have iht := costBound_correct js env jc t a
      simp only [nodeBounds] at ihs iht
      cases eval js env s a with
      | none => dsimp only; omega
      | some _ => dsimp only; omega
  | _, _, .disconnect s t, a => by
      simp only [execCost, nodeBounds, costBound]
      have ihs := costBound_correct js env jc s
        ((Ty.wordEquiv 8).invFun (Merkle.cmr js.toJetRoot t).toBitVec, a)
      simp only [nodeBounds] at ihs
      cases eval js env s ((Ty.wordEquiv 8).invFun (Merkle.cmr js.toJetRoot t).toBitVec, a) with
      | none => dsimp only; omega
      | some bm =>
          rcases bm with ⟨_, mid⟩
          dsimp only
          have iht := costBound_correct js env jc t mid
          simp only [nodeBounds] at iht
          omega
  | _, _, .witness _, _ => Nat.le_refl _
  | _, _, .fail _ _, _ => Nat.le_refl _
  | _, _, .word _ _, _ => Nat.le_refl _
  | _, _, .jet _, _ => Nat.le_refl _

/-! ### Top-level program resource-bound corollaries -/

theorem localBegin_cells {A : Ty} (B : Ty) (a : A.Sem) :
    runStateCells (fillContext emptyCtx (localBegin B a)) = A.bitSize + B.bitSize := by
  rw [fillContext_cells, emptyCtx_cells]
  simp only [localBegin, writeSize, newWriteFrame, List.length_nil, Nat.zero_add, encode_length]

theorem localBegin_frames {A : Ty} (B : Ty) (a : A.Sem) :
    runStateFrames (fillContext emptyCtx (localBegin B a)) = ioExtraFrames := rfl

/-- Top-level program cell-bound soundness (Coq `StaticAnalysis.CellBound_correct` parity):
running `t : A ⊢ B` from `fillContext emptyCtx (localBegin B a)` never allocates more than
`totalCells t = A.bitSize + B.bitSize + extraCells t` cells. -/
theorem program_cellBound_correct {J : Ty → Ty → Type} {Env : Type}
    (js : JetSem J Env) (env : Env) {A B : Ty} (t : Term J A B) (a : A.Sem)
    {u : RunState} (h : Visited (translate js env t) (fillContext emptyCtx (localBegin B a)) u) :
    runStateCells u ≤ totalCells t := by
  have hb := cellBound_correct js env t h
  rwa [localBegin_cells] at hb

/-- Top-level program frame-bound soundness:
running `t : A ⊢ B` from `fillContext emptyCtx (localBegin B a)` never holds more than
`totalFrames t = 2 + extraFrames t` live frames. -/
theorem program_frameBound_correct {J : Ty → Ty → Type} {Env : Type}
    (js : JetSem J Env) (env : Env) {A B : Ty} (t : Term J A B) (a : A.Sem)
    {u : RunState} (h : Visited (translate js env t) (fillContext emptyCtx (localBegin B a)) u) :
    runStateFrames u ≤ totalFrames t := by
  have hb := frameBound_correct js env t h
  rwa [localBegin_frames] at hb

/-- Specialization of `program_cellBound_correct` for top-level `1 ⊢ 1` programs starting
from `emptyCtx`. -/
theorem unit_program_cellBound_correct {J : Ty → Ty → Type} {Env : Type}
    (js : JetSem J Env) (env : Env) (t : Term J .unit .unit)
    {u : RunState} (h : Visited (translate js env t) emptyCtx u) :
    runStateCells u ≤ extraCells t := by
  have hb := program_cellBound_correct js env t () h
  simpa only [totalCells, Ty.bitSize, Nat.zero_add] using hb

/-- Specialization of `program_frameBound_correct` for top-level `1 ⊢ 1` programs starting
from `emptyCtx`. -/
theorem unit_program_frameBound_correct {J : Ty → Ty → Type} {Env : Type}
    (js : JetSem J Env) (env : Env) (t : Term J .unit .unit)
    {u : RunState} (h : Visited (translate js env t) emptyCtx u) :
    runStateFrames u ≤ totalFrames t :=
  program_frameBound_correct js env t () h

/-! ### Pure-kernel `NodeBounds` sanity checks (`rust-simplicity/src/analysis.rs` parity) -/

theorem nodeBounds_comp_word_iden :
    let t : Term (fun _ _ => PEmpty) .unit (.word 3) := .comp (.word 3 0xa5#8) .iden
    nodeBounds JetCost.empty t = { extraCells := 8, extraFrames := 1, cost := 324 } ∧
      totalCells t = 16 ∧ totalFrames t = 3 := by
  decide +kernel

theorem nodeBounds_disconnect_sample :
    let s : Term (fun _ _ => PEmpty) (.prod (.word 8) .unit) (.prod (.word 8) .unit) :=
      .pair (.take .iden) .unit
    let t : Term (fun _ _ => PEmpty) .unit (.word 0) := .injl .unit
    let d : Term (fun _ _ => PEmpty) .unit (.prod (.word 8) (.word 0)) := .disconnect s t
    nodeBounds JetCost.empty d = { extraCells := 512, extraFrames := 2, cost := 1980 } ∧
      totalCells d = 769 ∧ totalFrames d = 4 := by
  decide +kernel

theorem nodeBounds_case_witness_fail :
    let w : Term (fun _ _ => PEmpty) .unit (.word 3) :=
      .witness ((Ty.wordEquiv 3).invFun 0x5a#8)
    let f : Term (fun _ _ => PEmpty) (.prod .unit .unit) (.word 3) :=
      .fail Hash256.zero Hash256.zero
    let c : Term (fun _ _ => PEmpty) (.prod (.sum .unit .unit) .unit) (.word 3) :=
      .case (.drop w) f
    nodeBounds JetCost.empty w = { extraCells := 8, extraFrames := 0, cost := 108 } ∧
      nodeBounds JetCost.empty f = { extraCells := 0, extraFrames := 0, cost := 0 } ∧
      nodeBounds JetCost.empty c = { extraCells := 8, extraFrames := 0, cost := 308 } ∧
      execCost (JetSem.empty (Env := Unit)) () JetCost.empty c (.inl (), ()) = 308 ∧
      execCost (JetSem.empty (Env := Unit)) () JetCost.empty c (.inr (), ()) = 100 := by
  decide +kernel

end StaticAnalysis

end Simplicity
