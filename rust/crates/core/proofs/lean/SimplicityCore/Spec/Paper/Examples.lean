import SimplicityCore.Spec.Jets.Elements
import SimplicityCore.Spec.Paper.Adders

/-! Paper examples covering finite type cardinalities, degenerate assertions, reader semantics, and signature verification. -/

namespace Simplicity.Paper

/-! ## Finite types (§2) -/

def tyCard : Ty → Nat
  | .unit => 1
  | .sum A B => tyCard A + tyCard B
  | .prod A B => tyCard A * tyCard B

theorem tyCard_pos : (A : Ty) → 0 < tyCard A
  | .unit => Nat.zero_lt_one
  | .sum A _ => Nat.add_pos_left (tyCard_pos A) _
  | .prod A B => Nat.mul_pos (tyCard_pos A) (tyCard_pos B)

theorem tyCard_word : (n : Nat) → tyCard (.word n) = 2 ^ (2 ^ n)
  | 0 => rfl
  | n + 1 => by
      rw [Ty.word, tyCard, tyCard_word n, ← Nat.pow_add, Nat.pow_succ, Nat.mul_two]

/-- Constructive indexing, with the right component varying fastest. -/
def tyCardEquiv : (A : Ty) → Bijection A.Sem (Fin (tyCard A))
  | .unit =>
      { toFun := fun _ => ⟨0, Nat.zero_lt_one⟩
        invFun := fun _ => ()
        left_inv := fun _ => rfl
        right_inv := fun i => (Fin.fin_one_eq_zero i).symm }

  | .sum A B =>
      -- The right summand starts just after the last index of A.
      let f := tyCardEquiv A
      let g := tyCardEquiv B
      { toFun := fun
          | .inl x => ⟨(f.toFun x).1, Nat.lt_add_right _ (f.toFun x).2⟩
          | .inr y => ⟨tyCard A + (g.toFun y).1, Nat.add_lt_add_left (g.toFun y).2 _⟩
        invFun := fun i =>
          if h : i.1 < tyCard A then
            .inl (f.invFun ⟨i.1, h⟩)
          else
            have bound : i.1 - tyCard A < tyCard B :=
              Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (i.2 : i.1 < tyCard A + tyCard B)
            .inr (g.invFun ⟨i.1 - tyCard A, bound⟩)
        left_inv := fun x => by
          cases x <;> simp [f.left_inv, g.left_inv]
        right_inv := fun i => by
          apply Fin.ext
          by_cases h : i.1 < tyCard A
          · simp [h, f.right_inv]
          · simp [h, g.right_inv, Nat.add_sub_of_le (Nat.le_of_not_lt h)] }

  | .prod A B =>
      -- Each value of A occupies a block of size |B|.
      -- The quotient selects the block and the remainder selects the offset.
      let f := tyCardEquiv A
      let g := tyCardEquiv B
      have pos := tyCard_pos B
      { toFun := fun (x, y) =>
          ⟨tyCard B * (f.toFun x).1 + (g.toFun y).1, by
            apply Nat.lt_of_lt_of_le (Nat.add_lt_add_left (g.toFun y).2 _)
            rw [Nat.mul_comm (tyCard B), ← Nat.succ_mul]
            exact Nat.mul_le_mul_right _ (f.toFun x).2⟩
        invFun := fun i =>
          (f.invFun ⟨i.1 / tyCard B, (Nat.div_lt_iff_lt_mul pos).2 i.2⟩,
           g.invFun ⟨i.1 % tyCard B, Nat.mod_lt _ pos⟩)
        left_inv := fun (x, y) => by
          simp [Nat.mul_add_div pos, Nat.div_eq_of_lt (g.toFun y).2,
            Nat.mod_eq_of_lt (g.toFun y).2, f.left_inv, g.left_inv]
        right_inv := fun i => by
          apply Fin.ext
          simp [f.right_inv, g.right_inv, Nat.div_add_mod] }

variable {J : Ty → Ty → Type} {A B C D : Ty}

/-! ## Degenerate assertions (§4.2) -/

def withEntropy (t : Term J A B) (h : Hash256) : Term J A B :=
  .comp (.pair (.injl (C := .unit) .iden) .unit) (.assertl (.take t) h)

def withFail (t : Term J A B) (x y : Hash256) : Term J A B :=
  .comp (.pair (.injl (C := .unit) .iden) .unit) (.case (.take t) (.fail x y))

open Merkle in
theorem withEntropy_cmr (jr : JetRoot J) (t : Term J A B) (h : Hash256) :
    cmr jr (withEntropy t h) =
      cmrComp (cmrPair (cmrInjl cmrIden) cmrUnit) (cmrCase (cmrTake (cmr jr t)) h) := rfl

theorem withFail_cmr (jr : Merkle.JetRoot J) (t : Term J A B) (x y : Hash256) :
    Merkle.cmr jr (withFail t x y) = Merkle.cmr jr (withEntropy t (Merkle.cmrFail x y)) := rfl

section

variable {Env : Type} (js : JetSem J Env) (e : Env)

theorem withEntropy_eval (t : Term J A B) (h : Hash256) (a : A.Sem) :
    eval js e (withEntropy t h) a = eval js e t a := rfl

theorem withFail_eval (t : Term J A B) (x y : Hash256) (a : A.Sem) :
    eval js e (withFail t x y) a = eval js e t a := rfl

/-! ## Reader and option semantics (§4.4) -/

theorem eval_deterministic {t : Term J A B} {a : A.Sem} {x y : B.Sem}
    (hx : eval js e t a = some x) (hy : eval js e t a = some y) : x = y :=
  Option.some.inj (hx.symm.trans hy)

theorem eval_pure (t : Term J A B) (h : t.IsCore) (a : A.Sem) :
    eval js e t a = some (t.evalCore h a) :=
  eval_core_eq js e t h a

theorem eval_comp (s : Term J A B) (t : Term J B C) (a : A.Sem) :
    eval js e (.comp s t) a = (eval js e s a).bind (eval js e t) := rfl

theorem eval_pair (s : Term J A B) (t : Term J A C) (a : A.Sem) :
    eval js e (.pair s t) a = (eval js e s a).bind fun b => (eval js e t a).map (b, ·) := by
  rw [eval]
  cases eval js e t a <;> rfl

theorem eval_pair_comm (s : Term J A B) (t : Term J A C) (a : A.Sem) :
    eval js e (.pair s t) a = (eval js e (.pair t s) a).map Prod.swap := by
  rw [eval_pair, eval_pair]
  cases eval js e s a <;> cases eval js e t a <;> rfl

theorem eval_pair_diag (t : Term J A B) (a : A.Sem) :
    eval js e (.pair t t) a = (eval js e t a).map fun b => (b, b) := by
  rw [eval_pair]
  cases eval js e t a <;> rfl

theorem eval_case (s : Term J (.prod A C) D) (t : Term J (.prod B C) D)
    (x : (Ty.sum A B).Sem) (c : C.Sem) :
    eval js e (.case s t) (x, c) =
      Sum.elim (fun a => eval js e s (a, c)) (fun b => eval js e t (b, c)) x := by
  cases x <;> rfl

theorem eval_take (t : Term J A C) (a : A.Sem) (b : B.Sem) :
    eval js e (.take (B := B) t) (a, b) = eval js e t a := rfl

theorem eval_drop (t : Term J B C) (a : A.Sem) (b : B.Sem) :
    eval js e (.drop (A := A) t) (a, b) = eval js e t b := rfl

end

/-! ## Basic signature program (§4.5) -/

def sigHashRoot := ElementsJet.jetRoot.cmr .sigAllHash

def basicVerify (pk : BitVec 256) (sig : geTy.Sem) : Term ElementsJet .unit .unit :=
  .comp (.pair (.pair (.word 8 pk) (.disconnect .iden (.jet .sigAllHash))) (.witness sig))
        (.jet (.core (.curve .checkSigVerify)))

theorem basicVerify_eval (env : Elements.Run) (pk : BitVec 256) (sig : geTy.Sem) :
    eval ElementsJet.jetSem env (basicVerify pk sig) () =
      CurveJet.verify (Secp.checkSigVerify pk.toNat
        (Secp.be sigHashRoot.toBitVec.toNat ++ Secp.be env.sigAllHash.toBitVec.toNat)
        (SecpJet.read sig.1) (SecpJet.read sig.2)) := by
  dsimp only [basicVerify, eval, ElementsJet.jetSem, ElementsJet.eval,
    CoreJet.eval, CurveJet.eval, Merkle.cmr, Option.bind_some,
    SecpJet.read, CoreJet.ofHash256, sigHashRoot]
  simp only [Bijection.right_inv]

theorem basicVerify_cmr (pk : BitVec 256) (s t : geTy.Sem) :
    Merkle.cmr ElementsJet.jetRoot (basicVerify pk s) = Merkle.cmr ElementsJet.jetRoot (basicVerify pk t) := rfl

end Simplicity.Paper
