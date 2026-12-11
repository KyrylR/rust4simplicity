import SimplicityCore.Spec.Ty
import SimplicityCore.Spec.Digest
import SimplicityCore.Spec.Term
import SimplicityCore.Spec.MerkleRoot

namespace Simplicity

/-- Denotational semantics for an abstract jet family `J` parameterized by a
transaction environment `Env`, extending its CMR assignment `Merkle.JetRoot J`. -/
structure JetSem (J : Ty → Ty → Type) (Env : Type) extends Merkle.JetRoot J where
  sem : {A B : Ty} → J A B → Env → A.Sem → Option B.Sem

/-- Empty jet semantics for jet-free terms (`J := fun _ _ => PEmpty`). -/
def JetSem.empty {Env : Type} : JetSem (fun _ _ => PEmpty) Env where
  toJetRoot := Merkle.JetRoot.empty
  sem j := nomatch j

/-- Full 16-constructor partial denotational semantics of Simplicity terms
(matching Coq `Alg.v`, `Delegation.v`, and `rust-simplicity/src/bit_machine/mod.rs`). -/
def eval {J : Ty → Ty → Type} {Env : Type} (js : JetSem J Env) (env : Env) :
    {A B : Ty} → Term J A B → A.Sem → Option B.Sem
  -- Core (9)
  | _, _, .iden, a => some a
  | _, _, .comp s t, a => (eval js env s a).bind (eval js env t)
  | _, _, .unit, _ => some ()
  | _, _, .injl t, a => (eval js env t a).bind fun b => some (.inl b)
  | _, _, .injr t, a => (eval js env t a).bind fun c => some (.inr c)
  | _, _, .case s _, (.inl a, c) => eval js env s (a, c)
  | _, _, .case _ t, (.inr b, c) => eval js env t (b, c)
  | _, _, .pair s t, a =>
      (eval js env s a).bind fun b =>
      (eval js env t a).bind fun c => some (b, c)
  | _, _, .take t, (a, _) => eval js env t a
  | _, _, .drop t, (_, b) => eval js env t b
  -- Assertion (3)
  | _, _, .assertl s _, (.inl a, c) => eval js env s (a, c)
  | _, _, .assertl _ _, (.inr _, _) => none
  | _, _, .assertr _ _, (.inl _, _) => none
  | _, _, .assertr _ t, (.inr b, c) => eval js env t (b, c)
  | _, _, .fail _ _, _ => none
  -- Witness (1), Delegation (1), Constant Word (1), Jet (1)
  | _, _, .witness b, _ => some b
  | _, _, .disconnect s t, a =>
      let c := Merkle.cmr js.toJetRoot t
      (eval js env s ((Ty.wordEquiv 8).invFun c.toBitVec, a)).bind fun (b, mid) =>
      (eval js env t mid).bind fun d => some (b, d)
  | _, _, .word n w, _ => some ((Ty.wordEquiv n).invFun w)
  | _, _, .jet j, a => js.sem j env a

/-! ### Core totality and agreement (Coq `Alg.v` parity) -/

/-- On Core Simplicity terms, partial `eval` is total and coincides with `Term.evalCore`. -/
theorem eval_core_eq {J : Ty → Ty → Type} {Env : Type} (js : JetSem J Env) (env : Env) :
    {A B : Ty} → (t : Term J A B) → (h : t.IsCore) → (a : A.Sem) →
      eval js env t a = some (t.evalCore h a)
  | _, _, .iden, _, _ => rfl
  | _, _, .comp s t, h, a => by
      simp only [eval, Term.evalCore, eval_core_eq js env s h.1 a, Option.bind_some,
        eval_core_eq js env t h.2]
  | _, _, .unit, _, _ => rfl
  | _, _, .injl t, h, a => by
      simp only [eval, Term.evalCore, eval_core_eq js env t h a, Option.bind_some]
  | _, _, .injr t, h, a => by
      simp only [eval, Term.evalCore, eval_core_eq js env t h a, Option.bind_some]
  | _, _, .case s _, h, (.inl a, c) => eval_core_eq js env s h.1 (a, c)
  | _, _, .case _ t, h, (.inr b, c) => eval_core_eq js env t h.2 (b, c)
  | _, _, .pair s t, h, a => by
      simp only [eval, Term.evalCore, eval_core_eq js env s h.1 a, eval_core_eq js env t h.2 a,
        Option.bind_some]
  | _, _, .take t, h, (a, _) => eval_core_eq js env t h a
  | _, _, .drop t, h, (_, b) => eval_core_eq js env t h b
  | _, _, .assertl _ _, h, _ | _, _, .assertr _ _, h, _ | _, _, .fail _ _, h, _
  | _, _, .witness _, h, _ | _, _, .disconnect _ _, h, _ | _, _, .word _ _, h, _
  | _, _, .jet _, h, _ => False.elim h

/-- Constant `scribe b` evaluates to `some b` under full partial semantics. -/
theorem eval_scribe {J : Ty → Ty → Type} {Env : Type} (js : JetSem J Env) (env : Env)
    {A B : Ty} (b : B.Sem) (a : A.Sem) :
    eval js env (scribe (J := J) (A := A) b) a = some b := by
  rw [eval_core_eq js env (scribe b) (scribe_isCore b) a, scribe_correct b a]

/-- Constant word jet `word n w` has the same denotation as `scribe (wordEquiv.invFun w)`. -/
theorem eval_word_eq_scribe {J : Ty → Ty → Type} {Env : Type} (js : JetSem J Env) (env : Env)
    (n : Nat) (w : BitVec (2 ^ n)) :
    eval js env (.word n w) () =
      eval js env (scribe (J := J) (A := .unit) ((Ty.wordEquiv n).invFun w)) () := by
  rw [eval_scribe]; rfl

/-- Assertion pruning soundness (left): whenever `assertl s h` succeeds, `case s t`
produces the exact same result for any pruned right branch `t`. -/
theorem eval_assertl_sound {J : Ty → Ty → Type} {Env : Type} (js : JetSem J Env) (env : Env)
    {A B C D : Ty} (s : Term J (.prod A C) D) (t : Term J (.prod B C) D) (h : Hash256)
    (x : (Ty.prod (.sum A B) C).Sem) (y : D.Sem)
    (heval : eval js env (.assertl (B := B) s h) x = some y) :
    eval js env (.case s t) x = some y := by
  rcases x with ⟨a | b, c⟩
  · exact heval
  · simp [eval] at heval

/-- Assertion pruning soundness (right): whenever `assertr h t` succeeds, `case s t`
produces the exact same result for any pruned left branch `s`. -/
theorem eval_assertr_sound {J : Ty → Ty → Type} {Env : Type} (js : JetSem J Env) (env : Env)
    {A B C D : Ty} (s : Term J (.prod A C) D) (t : Term J (.prod B C) D) (h : Hash256)
    (x : (Ty.prod (.sum A B) C).Sem) (y : D.Sem)
    (heval : eval js env (.assertr (A := A) h t) x = some y) :
    eval js env (.case s t) x = some y := by
  rcases x with ⟨a | b, c⟩
  · simp [eval] at heval
  · exact heval

/-! ### Delegation elimination and parity (Coq `Delegation.v`) -/

/-- Recursively eliminate every `disconnect` combinator by injecting `cmr jr t`
via `scribe` (computing `cmr jr t` on the original child `t` before recursing). -/
def elimDisconnect {J : Ty → Ty → Type} (jr : Merkle.JetRoot J) :
    {A B : Ty} → Term J A B → Term J A B
  | _, _, .iden => .iden
  | _, _, .comp s t => .comp (elimDisconnect jr s) (elimDisconnect jr t)
  | _, _, .unit => .unit
  | _, _, .injl t => .injl (elimDisconnect jr t)
  | _, _, .injr t => .injr (elimDisconnect jr t)
  | _, _, .case s t => .case (elimDisconnect jr s) (elimDisconnect jr t)
  | _, _, .pair s t => .pair (elimDisconnect jr s) (elimDisconnect jr t)
  | _, _, .take t => .take (elimDisconnect jr t)
  | _, _, .drop t => .drop (elimDisconnect jr t)
  | _, _, .assertl s cmrR => .assertl (elimDisconnect jr s) cmrR
  | _, _, .assertr cmrL t => .assertr cmrL (elimDisconnect jr t)
  | _, _, .fail h1 h2 => .fail h1 h2
  | _, _, .witness b => .witness b
  | _, _, .disconnect s t =>
      let c := Merkle.cmr jr t
      .comp
        (.pair (scribe ((Ty.wordEquiv 8).invFun c.toBitVec)) .iden)
        (.comp (elimDisconnect jr s) (.pair (.take .iden) (.drop (elimDisconnect jr t))))
  | _, _, .word n w => .word n w
  | _, _, .jet j => .jet j

/-- Predicate asserting that a Simplicity term contains no `disconnect` combinators. -/
def HasNoDisconnect {J : Ty → Ty → Type} : {A B : Ty} → Term J A B → Prop
  | _, _, .iden | _, _, .unit | _, _, .fail _ _ | _, _, .witness _
  | _, _, .word _ _ | _, _, .jet _ => True
  | _, _, .injl t | _, _, .injr t | _, _, .take t | _, _, .drop t
  | _, _, .assertl t _ | _, _, .assertr _ t => HasNoDisconnect t
  | _, _, .comp s t | _, _, .case s t | _, _, .pair s t => HasNoDisconnect s ∧ HasNoDisconnect t
  | _, _, .disconnect _ _ => False

/-- Every Core Simplicity term contains no `disconnect` combinators. -/
theorem hasNoDisconnect_of_isCore {J : Ty → Ty → Type} :
    {A B : Ty} → (t : Term J A B) → t.IsCore → HasNoDisconnect t
  | _, _, .iden, _ | _, _, .unit, _ => trivial
  | _, _, .injl t, h | _, _, .injr t, h | _, _, .take t, h | _, _, .drop t, h =>
      hasNoDisconnect_of_isCore t h
  | _, _, .comp s t, h | _, _, .case s t, h | _, _, .pair s t, h =>
      ⟨hasNoDisconnect_of_isCore s h.1, hasNoDisconnect_of_isCore t h.2⟩
  | _, _, .assertl _ _, h | _, _, .assertr _ _, h | _, _, .fail _ _, h
  | _, _, .witness _, h | _, _, .disconnect _ _, h | _, _, .word _ _, h
  | _, _, .jet _, h => False.elim h

/-- `elimDisconnect` produces a `disconnect`-free term. -/
theorem elimDisconnect_hasNoDisconnect {J : Ty → Ty → Type} (jr : Merkle.JetRoot J) :
    {A B : Ty} → (t : Term J A B) → HasNoDisconnect (elimDisconnect jr t)
  | _, _, .iden | _, _, .unit | _, _, .fail _ _ | _, _, .witness _
  | _, _, .word _ _ | _, _, .jet _ => trivial
  | _, _, .injl t | _, _, .injr t | _, _, .take t | _, _, .drop t
  | _, _, .assertl t _ | _, _, .assertr _ t => elimDisconnect_hasNoDisconnect jr t
  | _, _, .comp s t | _, _, .case s t | _, _, .pair s t =>
      ⟨elimDisconnect_hasNoDisconnect jr s, elimDisconnect_hasNoDisconnect jr t⟩
  | _, _, .disconnect s t =>
      ⟨⟨hasNoDisconnect_of_isCore _ (scribe_isCore _), trivial⟩,
       ⟨elimDisconnect_hasNoDisconnect jr s,
        ⟨trivial, elimDisconnect_hasNoDisconnect jr t⟩⟩⟩

/-- `elimDisconnect` is the identity on terms that already contain no `disconnect`. -/
theorem elimDisconnect_id_of_hasNoDisconnect {J : Ty → Ty → Type} (jr : Merkle.JetRoot J) :
    {A B : Ty} → (t : Term J A B) → HasNoDisconnect t → elimDisconnect jr t = t
  | _, _, .iden, _ | _, _, .unit, _ | _, _, .fail _ _, _ | _, _, .witness _, _
  | _, _, .word _ _, _ | _, _, .jet _, _ => rfl
  | _, _, .injl t, h => congrArg Term.injl (elimDisconnect_id_of_hasNoDisconnect jr t h)
  | _, _, .injr t, h => congrArg Term.injr (elimDisconnect_id_of_hasNoDisconnect jr t h)
  | _, _, .take t, h => congrArg Term.take (elimDisconnect_id_of_hasNoDisconnect jr t h)
  | _, _, .drop t, h => congrArg Term.drop (elimDisconnect_id_of_hasNoDisconnect jr t h)
  | _, _, .assertl s cmrR, h =>
      congrArg (fun x => Term.assertl x cmrR) (elimDisconnect_id_of_hasNoDisconnect jr s h)
  | _, _, .assertr cmrL t, h =>
      congrArg (Term.assertr cmrL) (elimDisconnect_id_of_hasNoDisconnect jr t h)
  | _, _, .comp s t, h => by
      simp only [elimDisconnect, elimDisconnect_id_of_hasNoDisconnect jr s h.1,
        elimDisconnect_id_of_hasNoDisconnect jr t h.2]
  | _, _, .case s t, h => by
      simp only [elimDisconnect, elimDisconnect_id_of_hasNoDisconnect jr s h.1,
        elimDisconnect_id_of_hasNoDisconnect jr t h.2]
  | _, _, .pair s t, h => by
      simp only [elimDisconnect, elimDisconnect_id_of_hasNoDisconnect jr s h.1,
        elimDisconnect_id_of_hasNoDisconnect jr t h.2]
  | _, _, .disconnect _ _, h => False.elim h

/-- Soundness of delegation elimination: `elimDisconnect` preserves full partial semantics. -/
theorem eval_elimDisconnect {J : Ty → Ty → Type} {Env : Type} (js : JetSem J Env) (env : Env) :
    {A B : Ty} → (t : Term J A B) → (a : A.Sem) →
      eval js env (elimDisconnect js.toJetRoot t) a = eval js env t a
  | _, _, .iden, _ => rfl
  | _, _, .comp s t, a => by
      simp only [elimDisconnect, eval, eval_elimDisconnect js env s a]
      cases eval js env s a with
      | none => rfl
      | some b => exact eval_elimDisconnect js env t b
  | _, _, .unit, _ => rfl
  | _, _, .injl t, a => by simp only [elimDisconnect, eval, eval_elimDisconnect js env t a]
  | _, _, .injr t, a => by simp only [elimDisconnect, eval, eval_elimDisconnect js env t a]
  | _, _, .case s _, (.inl a, c) => eval_elimDisconnect js env s (a, c)
  | _, _, .case _ t, (.inr b, c) => eval_elimDisconnect js env t (b, c)
  | _, _, .pair s t, a => by
      simp only [elimDisconnect, eval, eval_elimDisconnect js env s a, eval_elimDisconnect js env t a]
  | _, _, .take t, (a, _) => eval_elimDisconnect js env t a
  | _, _, .drop t, (_, b) => eval_elimDisconnect js env t b
  | _, _, .assertl s _, (.inl a, c) => eval_elimDisconnect js env s (a, c)
  | _, _, .assertl _ _, (.inr _, _) => rfl
  | _, _, .assertr _ _, (.inl _, _) => rfl
  | _, _, .assertr _ t, (.inr b, c) => eval_elimDisconnect js env t (b, c)
  | _, _, .fail _ _, _ => rfl
  | _, _, .witness _, _ => rfl
  | _, _, .disconnect s t, a => by
      simp only [elimDisconnect, eval, eval_scribe, Option.bind_some,
        eval_elimDisconnect js env s]
      cases eval js env s ((Ty.wordEquiv 8).invFun (Merkle.cmr js.toJetRoot t).toBitVec, a) with
      | none => rfl
      | some bm =>
          rcases bm with ⟨b, mid⟩
          simp only [eval, Option.bind_some, eval_elimDisconnect js env t mid]
  | _, _, .word _ _, _ => rfl
  | _, _, .jet _, _ => rfl

/-- Delegation swap theorem: replacing the right child `t₁` of `disconnect s t₁`
with any `t₂ : Term J C D₂` preserves the commitment root (`cmr`) while
evaluating `s` on `cmr t₂` and passing the intermediate `C` output to `t₂`. -/
theorem cmr_disconnect_swap {J : Ty → Ty → Type} {Env : Type} (js : JetSem J Env) (env : Env)
    {A B C D₁ D₂ : Ty} (s : Term J (.prod (.word 8) A) (.prod B C))
    (t₁ : Term J C D₁) (t₂ : Term J C D₂) (a : A.Sem) :
    Merkle.cmr js.toJetRoot (.disconnect s t₁) = Merkle.cmr js.toJetRoot (.disconnect s t₂) ∧
    eval js env (.disconnect s t₂) a =
      (eval js env s ((Ty.wordEquiv 8).invFun (Merkle.cmr js.toJetRoot t₂).toBitVec, a)).bind
        fun (b, mid) => (eval js env t₂ mid).bind fun d => some (b, d) :=
  ⟨Merkle.cmr_disconnect_indep_right js.toJetRoot s t₁ t₂, rfl⟩

/-! ### Pure-kernel sanity checks -/

theorem eval_assertl_left_ok :
    eval (JetSem.empty (Env := Unit)) ()
      (.assertl (A := .unit) (B := .unit) (C := .unit) (D := .unit) .unit Hash256.zero)
      (.inl (), ()) = some () := rfl

theorem eval_assertl_right_none :
    eval (JetSem.empty (Env := Unit)) ()
      (.assertl (A := .unit) (B := .unit) (C := .unit) (D := .unit) .unit Hash256.zero)
      (.inr (), ()) = none := rfl

theorem eval_assertr_left_none :
    eval (JetSem.empty (Env := Unit)) ()
      (.assertr (A := .unit) (B := .unit) (C := .unit) (D := .unit) Hash256.zero .unit)
      (.inl (), ()) = none := rfl

theorem eval_assertr_right_ok :
    eval (JetSem.empty (Env := Unit)) ()
      (.assertr (A := .unit) (B := .unit) (C := .unit) (D := .unit) Hash256.zero .unit)
      (.inr (), ()) = some () := rfl

theorem eval_fail_none :
    eval (JetSem.empty (Env := Unit)) ()
      (.fail (A := .unit) (B := .unit) Hash256.zero Hash256.zero) () = none := rfl

theorem eval_word1_msb_first :
    eval (JetSem.empty (Env := Unit)) () (.word 1 0b10#2) () = some (.inr (), .inl ()) := rfl

theorem eval_word5_deadbeef :
    (eval (JetSem.empty (Env := Unit)) () (.word 5 0xdeadbeef#32) ()).map
      (Ty.wordEquiv 5).toFun = some 0xdeadbeef#32 := by decide +kernel

theorem eval_disconnect_passes_cmr :
    let s : Term (fun _ _ => PEmpty) (.prod (.word 8) .unit) (.prod (.word 8) .unit) :=
      .pair (.take .iden) .unit
    let t : Term (fun _ _ => PEmpty) .unit (.word 0) := .injl .unit
    (eval (JetSem.empty (Env := Unit)) () (.disconnect s t) ()).map
      (fun (w, b) => ((Ty.wordEquiv 8).toFun w, (Ty.wordEquiv 0).toFun b)) =
      some ((Merkle.cmr Merkle.JetRoot.empty t).toBitVec, 0#1) := by decide +kernel

end Simplicity
