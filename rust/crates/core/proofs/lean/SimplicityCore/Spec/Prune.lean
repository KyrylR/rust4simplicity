import SimplicityCore.Spec.Codec
import SimplicityCore.Spec.Semantics

/-! Value projection and trace-guided pruning with commitment and evaluation preservation. -/

namespace Simplicity.Prune

open Merkle Codec

/-- Projection consumes the entire source value even when inference erases its destination. -/
inductive ProjectValue : Ty → Ty → List Bool → List Bool → Prop where
  | erase {A : Ty} (v : A.Sem) : ProjectValue A .unit (compactEncode v) []
  | prod : ProjectValue A C x u → ProjectValue B D y v →
      ProjectValue (.prod A B) (.prod C D) (x ++ y) (u ++ v)
  | left : ProjectValue A C x y →
      ProjectValue (.sum A B) (.sum C D) (false :: x) (false :: y)
  | right : ProjectValue B D x y →
      ProjectValue (.sum A B) (.sum C D) (true :: x) (true :: y)

theorem project_value_sound {A B x y} (h : ProjectValue A B x y) :
    ∃ (a : A.Sem) (b : B.Sem), x = compactEncode a ∧ y = compactEncode b ∧
      ∀ tail, decodeCompact A (x ++ tail) = some (a, tail) ∧
              decodeCompact B (y ++ tail) = some (b, tail) := by
  suffices ∃ (a : A.Sem) (b : B.Sem), x = compactEncode a ∧ y = compactEncode b by
    obtain ⟨a, b, rfl, rfl⟩ := this
    exact ⟨a, b, rfl, rfl, fun tail => ⟨decodeCompact_encode a tail, decodeCompact_encode b tail⟩⟩

  induction h with
  | erase v => exact ⟨v, (), rfl, rfl⟩
  | prod _ _ l r =>
    obtain ⟨a, c, rfl, rfl⟩ := l
    obtain ⟨b, d, rfl, rfl⟩ := r
    exact ⟨(a, b), (c, d), rfl, rfl⟩
  | left _ ih =>
    obtain ⟨a, b, rfl, rfl⟩ := ih
    exact ⟨.inl a, .inl b, rfl, rfl⟩
  | right _ ih =>
    obtain ⟨a, b, rfl, rfl⟩ := ih
    exact ⟨.inr a, .inr b, rfl, rfl⟩

def hideBranch (bits : Nat) (right : Bool) :=
  !bits.testBit (if right then 2 else 1)

/-- Only a case can hide a child, and an existing assertion keeps its hidden edge.
A case with no recorded branch cannot be rewritten. -/
def hideEdge (isCase leftHidden rightHidden right : Bool) (bits : Nat) : Option Bool :=
  match isCase, leftHidden || rightHidden, bits.testBit 1 || bits.testBit 2 with
  | false, _, _ => some false
  | true, true, _ => some (if right then rightHidden else leftHidden)
  | true, false, true => some (hideBranch bits right)
  | true, false, false => none

variable {J : Ty → Ty → Type} {Env : Type}

/-- On a shared DAG each occurrence reads the union of visits at its node. -/
abbrev Mask (J : Ty → Ty → Type) := ∀ {A B}, Term J A B → Nat

def prune (jr : JetRoot J) (m : Mask J) : {A B : Ty} → Term J A B → Term J A B
  | _, _, .comp s t => .comp (prune jr m s) (prune jr m t)
  | _, _, .pair s t => .pair (prune jr m s) (prune jr m t)
  | _, _, .disconnect s t => .disconnect (prune jr m s) (prune jr m t)
  | _, _, .injl t => .injl (prune jr m t)
  | _, _, .injr t => .injr (prune jr m t)
  | _, _, .take t => .take (prune jr m t)
  | _, _, .drop t => .drop (prune jr m t)
  | _, _, .assertl s h => .assertl (prune jr m s) h
  | _, _, .assertr h t => .assertr h (prune jr m t)
  | _, _, .case s t =>
    let bits := m (.case s t)
    -- If neither branch was visited, hide the right one first.
    if hideBranch bits true then .assertl (prune jr m s) (cmr jr t)
    else if hideBranch bits false then .assertr (cmr jr s) (prune jr m t)
    else .case (prune jr m s) (prune jr m t)
  | _, _, t => t

theorem prune_preserves_cmr (jr : JetRoot J) (m : Mask J) {A B} (t : Term J A B) :
    cmr jr (prune jr m t) = cmr jr t := by
  induction t <;> simp only [prune, cmr, *]
  repeat' split
  all_goals simp_all only [cmr]

/-- The trace follows the original evaluation.
In particular, the left child of `disconnect` receives the original right child's commitment. -/
def Recorded (js : JetSem J Env) (env : Env) (m : Mask J) :
    {A B : Ty} → (t : Term J A B) → A.Sem → Prop
  | _, _, t, a => (m t).testBit 0 ∧ match t, a with
    | .comp s t, a => Recorded js env m s a ∧
        ∀ b, eval js env s a = some b → Recorded js env m t b
    | .pair s t, a => Recorded js env m s a ∧ Recorded js env m t a
    | .disconnect s t, a =>
      let x := ((Ty.wordEquiv 8).invFun (cmr js.toJetRoot t).toBitVec, a)
      Recorded js env m s x ∧ ∀ b c, eval js env s x = some (b, c) → Recorded js env m t c
    | .injl t, a | .injr t, a => Recorded js env m t a
    | .take t, (a, _) | .drop t, (_, a) => Recorded js env m t a
    | .assertl s _, (.inl a, c) => Recorded js env m s (a, c)
    | .assertr _ t, (.inr b, c) => Recorded js env m t (b, c)
    | .case s t, (.inl a, c) => (m (.case s t)).testBit 1 ∧ Recorded js env m s (a, c)
    | .case s t, (.inr b, c) => (m (.case s t)).testBit 2 ∧ Recorded js env m t (b, c)
    | _, _ => True

theorem prune_preserves_eval_on_trace (js : JetSem J Env) (env : Env) (m : Mask J)
    {A B : Ty} (t : Term J A B) (a : A.Sem) (h : Recorded js env m t a) :
    eval js env (prune js.toJetRoot m t) a = eval js env t a := by
  induction t <;> simp only [prune, eval, prune_preserves_cmr, hideBranch,
    Bool.false_eq_true, ↓reduceIte]

  case «case» ih it =>
    obtain ⟨a, c⟩ := a
    cases a <;> rw [Recorded] at h <;> obtain ⟨_, bit, child⟩ := h
    · simp only [bit, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split <;> simp only [eval, ih _ child]
    · simp only [bit, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split <;> simp only [eval, it _ child]
  case assertl ih | assertr ih =>
    obtain ⟨a, c⟩ := a
    cases a <;> try rfl
    rw [Recorded] at h
    exact ih _ h.2

  all_goals rw [Recorded] at h
  all_goals have recd := h.2

  case comp s t ih it =>
    rw [ih _ recd.1]
    cases e : eval js env s a with
    | none => rfl
    | some b => exact it _ (recd.2 b e)
  case disconnect s t ih it =>
    rw [ih _ recd.1]
    cases e : eval js env s _ with
    | none => rfl
    | some p => simp only [Option.bind_some, it _ (recd.2 _ _ e)]
  case pair ih it => rw [ih _ recd.1, it _ recd.2]
  all_goals
    rename_i ih
    rw [ih _ recd]

end Simplicity.Prune
