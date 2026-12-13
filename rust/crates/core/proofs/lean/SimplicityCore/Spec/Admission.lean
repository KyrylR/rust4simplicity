import SimplicityCore.Spec.StaticAnalysis

/-! Consensus admission resource recurrence, budget checks, and maximal sharing predicates. -/

namespace Simplicity.Admission

open StaticAnalysis

/-- The consensus recurrence tracks two modes from `eval.c`.
`off` retains the input frame and `on` discards it on a tail call.
Appendix C relates the core translation to `fold` and `totals`. -/
structure Extra where
  off : Nat
  on : Nat

structure Bounds where
  cells : Extra
  uwords : Extra
  frames : Extra
  cost : Nat

structure Totals where
  cells : Nat
  uwords : Nat
  frames : Nat
  cost : Nat

def clip (n : Nat) := min n 4294967295
def sat (a b : Nat) := clip (a + b)
def wrap (a b : Nat) := (a + b) % 2^32
def round (width bits : Nat) := (width + bits - 1) / bits

def hidden : Bounds := ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, 0⟩
def peak (l r : Extra) : Extra := ⟨max l.off r.off, max l.on r.on⟩

inductive Shape where
  | pair | comp | disconnect | other

/-- Cell and frame counts saturate, while unsigned word counts wrap.
Round each frame separately before adding its word count. -/
def space (add : Nat → Nat → Nat) (op : Shape) (l r : Extra) (x y : Nat) : Extra :=
  match op with
  | .pair => ⟨r.off, max (max l.off l.on) r.on⟩
  | .comp => ⟨max (add y (max l.off r.on)) r.off, add y l.on⟩
  | .disconnect => ⟨max (add y (max (add x l.on) (max l.off r.on))) r.off, x⟩
  | .other => peak l r

def combine (bits : Nat) (op : Shape) (l r : Bounds) (x y b : Nat) : Bounds :=
  let tailFrames := max (sat l.frames.on 1) r.frames.on
  let sum := sat l.cost r.cost
  let (frames, base) : Extra × Nat := match op with
    | .pair => (⟨max l.frames.off r.frames.off, max l.frames.off r.frames.on⟩, sum)
    | .comp => (⟨sat (max l.frames.off r.frames.on) 1, tailFrames⟩, sat sum y)
    | .disconnect => (⟨sat tailFrames 1, tailFrames⟩, sat (sat (sat (sat sum x) x) y) b)
    | .other => (peak l.frames r.frames, max l.cost r.cost)

  ⟨space sat op l.cells r.cells x y,
   space wrap op l.uwords r.uwords (round x bits) (round y bits),
   frames, sat base costOverhead⟩

def totals (bits src tgt : Nat) (root : Bounds) : Totals :=
  ⟨sat (sat src tgt) (max root.cells.off root.cells.on),
   wrap (wrap (round src bits) (round tgt bits)) (max root.uwords.off root.uwords.on),
   sat ioExtraFrames root.frames.off, root.cost⟩

variable {J : Ty → Ty → Type}

/-- Unfold each shared edge once per occurrence.
Redeem decoding excludes `fail`, so it contributes no executable row. -/
def fold (bits : Nat) (jc : JetCost J) : {A B : Ty} → Term J A B → Bounds
  | A, _, .iden => combine bits .other { hidden with cost := A.bitSize } hidden 0 0 0
  | _, _, .unit => combine bits .other hidden hidden 0 0 0
  | _, _, .injl t | _, _, .injr t | _, _, .take t | _, _, .drop t
  | _, _, .assertl t _ => combine bits .other (fold bits jc t) hidden 0 0 0
  | _, _, .assertr _ t => combine bits .other hidden (fold bits jc t) 0 0 0
  | _, _, .case s t => combine bits .other (fold bits jc s) (fold bits jc t) 0 0 0
  | _, _, .pair s t => combine bits .pair (fold bits jc s) (fold bits jc t) 0 0 0
  | _, _, .comp (B := B) s t =>
    combine bits .comp (fold bits jc s) (fold bits jc t) 0 B.bitSize 0
  | A, .prod B _, .disconnect (C := C) s t =>
    combine bits .disconnect (fold bits jc s) (fold bits jc t)
      (Ty.prod (.word 8) A).bitSize (Ty.prod B C).bitSize B.bitSize
  | _, _, .word n _ => combine bits .other { hidden with cost := (Ty.word n).bitSize } hidden 0 0 0
  | _, B, .witness _ =>
    combine bits .other { hidden with cost := B.bitSize } hidden 0 0 0
  | _, _, .jet j => combine bits .other { hidden with cost := jc.cost j } hidden 0 0 0
  | _, _, .fail _ _ => hidden

inductive Rejection where
  | execMemory | execBudget | overweight

def milliweight (wu : Nat) := 1000 * min wu 4000050

/-- Report the first failed check in consensus order, with an exclusive lower cost bound. -/
def check (total : Totals) (minimum budget : Nat) : Option Rejection :=
  if total.cells > 5242880 then some .execMemory
  else if total.cost > milliweight budget then some .execBudget
  else if total.cost ≤ milliweight minimum then some .overweight
  else none

def covered (isCase : Prop) (mask : Nat) : Prop :=
  mask.testBit 0 ∧ (isCase → mask.testBit 1 ∧ mask.testBit 2)

def CheckAll (n : Nat) (isCase : Nat → Prop) (mask : Nat → Nat) : Prop :=
  ∀ i < n, covered (isCase i) (mask i)

inductive Identity where
  | live (ihr : Hash256)
  | hidden (cmr : Hash256)

def Identity.digest : Identity → Hash256
  | .live ihr => ihr
  | .hidden cmr => Merkle.hiddenIdentityHash cmr

def MaximalSharing {n : Nat} (wire : Fin n → Identity) : Prop :=
  ∀ i j, i ≠ j → (wire i).digest ≠ (wire j).digest

theorem fold_cost (bits : Nat) (jc : JetCost J) {A B} (t : Term J A B) :
    (fold bits jc t).cost = clip (costBound jc t) := by
  induction t
  all_goals
    simp only [fold, combine, hidden, costBound, sat, clip, costOverhead, *]
    omega

end Simplicity.Admission
