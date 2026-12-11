import SimplicityCore.Spec.Ty
import SimplicityCore.Spec.Digest

namespace Simplicity

/-- Intrinsically-typed redeem-time Simplicity terms with all 16 combinators
(witness carries its value, disconnect carries its right child, fail carries
`(h1, h2)` entropy halves, and `word n` covers arbitrary `n : Nat`). -/
inductive Term (J : Ty → Ty → Type) : Ty → Ty → Type where
  -- Core (9)
  | iden {A : Ty} : Term J A A
  | comp {A B C : Ty} (s : Term J A B) (t : Term J B C) : Term J A C
  | unit {A : Ty} : Term J A .unit
  | injl {A B C : Ty} (t : Term J A B) : Term J A (.sum B C)
  | injr {A B C : Ty} (t : Term J A C) : Term J A (.sum B C)
  | case {A B C D : Ty} (s : Term J (.prod A C) D) (t : Term J (.prod B C) D) :
      Term J (.prod (.sum A B) C) D
  | pair {A B C : Ty} (s : Term J A B) (t : Term J A C) : Term J A (.prod B C)
  | take {A B C : Ty} (t : Term J A C) : Term J (.prod A B) C
  | drop {A B C : Ty} (t : Term J B C) : Term J (.prod A B) C
  -- Assertion (3)
  | assertl {A B C D : Ty} (s : Term J (.prod A C) D) (cmrR : Hash256) :
      Term J (.prod (.sum A B) C) D
  | assertr {A B C D : Ty} (cmrL : Hash256) (t : Term J (.prod B C) D) :
      Term J (.prod (.sum A B) C) D
  | fail {A B : Ty} (h1 h2 : Hash256) : Term J A B
  -- Witness (1), Delegation (1), Constant Word (1), Jet (1)
  | witness {A B : Ty} (b : B.Sem) : Term J A B
  | disconnect {A B C D : Ty} (s : Term J (.prod (.word 8) A) (.prod B C)) (t : Term J C D) :
      Term J A (.prod B D)
  | word (n : Nat) (w : BitVec (2 ^ n)) : Term J .unit (.word n)
  | jet {A B : Ty} (j : J A B) : Term J A B

section Core
variable {J : Ty → Ty → Type}

namespace Term

/-- Holds iff a term is built solely from the 9 Core Simplicity combinators. -/
def IsCore : {A B : Ty} → Term J A B → Prop
  | _, _, .iden | _, _, .unit => True
  | _, _, .injl t | _, _, .injr t | _, _, .take t | _, _, .drop t => t.IsCore
  | _, _, .comp s t | _, _, .case s t | _, _, .pair s t => s.IsCore ∧ t.IsCore
  | _, _, .assertl _ _ | _, _, .assertr _ _ | _, _, .fail _ _ | _, _, .witness _
  | _, _, .disconnect _ _ | _, _, .word _ _ | _, _, .jet _ => False

/-- Denotational semantics of the Core Simplicity fragment. -/
def evalCore : {A B : Ty} → (t : Term J A B) → t.IsCore → A.Sem → B.Sem
  | _, _, .iden, _, a => a
  | _, _, .comp s t, h, a => t.evalCore h.2 (s.evalCore h.1 a)
  | _, _, .unit, _, _ => ()
  | _, _, .injl t, h, a => .inl (t.evalCore h a)
  | _, _, .injr t, h, a => .inr (t.evalCore h a)
  | _, _, .case s _, h, (.inl a, c) => s.evalCore h.1 (a, c)
  | _, _, .case _ t, h, (.inr b, c) => t.evalCore h.2 (b, c)
  | _, _, .pair s t, h, a => (s.evalCore h.1 a, t.evalCore h.2 a)
  | _, _, .take t, h, (a, _) => t.evalCore h a
  | _, _, .drop t, h, (_, b) => t.evalCore h b
  | _, _, .assertl _ _, h, _ | _, _, .assertr _ _, h, _ | _, _, .fail _ _, h, _
  | _, _, .witness _, h, _ | _, _, .disconnect _ _, h, _ | _, _, .word _ _, h, _
  | _, _, .jet _, h, _ => False.elim h

end Term

/-- Constant core term producing a fixed semantic value `b : B.Sem`. -/
def scribe {A : Ty} : {B : Ty} → B.Sem → Term J A B
  | .unit, _ => .unit
  | .sum _ _, .inl l => .injl (scribe l)
  | .sum _ _, .inr r => .injr (scribe r)
  | .prod _ _, (b1, b2) => .pair (scribe b1) (scribe b2)

theorem scribe_isCore {A : Ty} : {B : Ty} → (b : B.Sem) → (scribe (J := J) (A := A) b).IsCore
  | .unit, _ => trivial
  | .sum _ _, .inl l => scribe_isCore l
  | .sum _ _, .inr r => scribe_isCore r
  | .prod _ _, (b1, b2) => ⟨scribe_isCore b1, scribe_isCore b2⟩

theorem scribe_correct {A : Ty} :
    {B : Ty} → (b : B.Sem) → (a : A.Sem) →
      (scribe (J := J) (A := A) b).evalCore (scribe_isCore b) a = b
  | .unit, (), _ => rfl
  | .sum _ _, .inl l, a => congrArg Sum.inl (scribe_correct l a)
  | .sum _ _, .inr r, a => congrArg Sum.inr (scribe_correct r a)
  | .prod _ _, (b1, b2), a => Prod.ext (scribe_correct b1 a) (scribe_correct b2 a)

/-- Reify a family of terms indexed by `A.Sem` into a single term from `A × B`. -/
def reifyProd : {A B C : Ty} → (A.Sem → Term J B C) → Term J (.prod A B) C
  | .unit, _, _, f => .drop (f ())
  | .sum _ _, _, _, f =>
      .case (reifyProd fun al => f (.inl al)) (reifyProd fun ar => f (.inr ar))
  | .prod _ _, _, _, f =>
      .comp (.pair (.take (.take .iden)) (.pair (.take (.drop .iden)) (.drop .iden)))
            (reifyProd fun a1 => reifyProd fun a2 => f (a1, a2))

theorem reifyProd_isCore :
    {A B C : Ty} → (f : A.Sem → Term J B C) → (∀ a, (f a).IsCore) → (reifyProd f).IsCore
  | .unit, _, _, _, hf => hf ()
  | .sum _ _, _, _, f, hf =>
      ⟨reifyProd_isCore (fun x => f (.inl x)) (fun x => hf (.inl x)),
       reifyProd_isCore (fun x => f (.inr x)) (fun x => hf (.inr x))⟩
  | .prod _ _, _, _, f, hf =>
      ⟨⟨trivial, ⟨trivial, trivial⟩⟩,
       reifyProd_isCore (fun a1 => reifyProd fun a2 => f (a1, a2))
         (fun a1 => reifyProd_isCore (fun a2 => f (a1, a2)) (fun a2 => hf (a1, a2)))⟩

theorem reifyProd_correct :
    {A B C : Ty} → (f : A.Sem → Term J B C) → (hf : ∀ a, (f a).IsCore) →
      (a : A.Sem) → (b : B.Sem) →
      (reifyProd f).evalCore (reifyProd_isCore f hf) (a, b) = (f a).evalCore (hf a) b
  | .unit, _, _, _, _, (), _ => rfl
  | .sum _ _, _, _, f, hf, .inl al, b =>
      reifyProd_correct (fun x => f (.inl x)) (fun x => hf (.inl x)) al b
  | .sum _ _, _, _, f, hf, .inr ar, b =>
      reifyProd_correct (fun x => f (.inr x)) (fun x => hf (.inr x)) ar b
  | .prod _ _, _, _, f, hf, (a1, a2), b =>
      (reifyProd_correct (fun x => reifyProd fun y => f (x, y))
        (fun x => reifyProd_isCore (fun y => f (x, y)) (fun y => hf (x, y))) a1 (a2, b)).trans
      (reifyProd_correct (fun y => f (a1, y)) (fun y => hf (a1, y)) a2 b)

/-- Reify an arbitrary semantic function `A.Sem → B.Sem` into a Core Simplicity term. -/
def reify : {A B : Ty} → (A.Sem → B.Sem) → Term J A B
  | .unit, _, f => scribe (f ())
  | .sum _ _, _, f =>
      .comp (.pair .iden .unit)
            (.case (.take (reify fun al => f (.inl al))) (.take (reify fun ar => f (.inr ar))))
  | .prod _ _, _, f => reifyProd fun a1 => reify fun a2 => f (a1, a2)

theorem reify_isCore : {A B : Ty} → (f : A.Sem → B.Sem) → (reify (J := J) f).IsCore
  | .unit, _, f => scribe_isCore (f ())
  | .sum _ _, _, f =>
      ⟨⟨trivial, trivial⟩,
       ⟨reify_isCore (fun x => f (.inl x)), reify_isCore (fun x => f (.inr x))⟩⟩
  | .prod _ _, _, f =>
      reifyProd_isCore (fun a1 => reify fun a2 => f (a1, a2))
        (fun a1 => reify_isCore fun a2 => f (a1, a2))

theorem reify_correct :
    {A B : Ty} → (f : A.Sem → B.Sem) → (a : A.Sem) →
      (reify (J := J) f).evalCore (reify_isCore f) a = f a
  | .unit, _, f, () => scribe_correct (A := .unit) (f ()) ()
  | .sum _ _, _, f, .inl al => reify_correct (fun x => f (.inl x)) al
  | .sum _ _, _, f, .inr ar => reify_correct (fun x => f (.inr x)) ar
  | .prod _ _, _, f, (a1, a2) =>
      (reifyProd_correct (fun x => reify fun y => f (x, y))
        (fun x => reify_isCore fun y => f (x, y)) a1 a2).trans
      (reify_correct (fun y => f (a1, y)) a2)

/-- Constructive reification returning a Core Simplicity term bundled with its
`IsCore` witness and soundness proof (matching Coq `Core.v`'s `Simplicity_Completeness`). -/
def reifyCore {A B : Ty} (f : A.Sem → B.Sem) :
    { t : Term J A B // ∃ h : t.IsCore, ∀ a, t.evalCore h a = f a } :=
  ⟨reify f, reify_isCore f, reify_correct f⟩

end Core

/-- **Simplicity Completeness**: every function between semantic denotations of
Simplicity types is computed by a Core Simplicity term. -/
theorem simplicity_completeness {J : Ty → Ty → Type} (A B : Ty) (f : A.Sem → B.Sem) :
    ∃ (t : Term J A B) (h : t.IsCore), ∀ a, t.evalCore h a = f a :=
  let ⟨t, h⟩ := reifyCore f
  ⟨t, h⟩

end Simplicity
