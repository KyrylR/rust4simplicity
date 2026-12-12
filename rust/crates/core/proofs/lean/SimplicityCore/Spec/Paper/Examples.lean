import SimplicityCore.Spec.Jets.Elements

namespace Simplicity.Paper

/-! ## Finite types (§2) -/

def tyCard : Ty → Nat
  | .unit => 1
  | .sum A B => tyCard A + tyCard B
  | .prod A B => tyCard A * tyCard B

theorem tyCard_pos (A : Ty) : 0 < tyCard A := by
  induction A with
  | unit => exact Nat.zero_lt_one
  | sum _ _ ha _ => exact Nat.add_pos_left ha _
  | prod _ _ ha hb => exact Nat.mul_pos ha hb

theorem tyCard_word (n : Nat) : tyCard (.word n) = 2 ^ (2 ^ n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Ty.word, tyCard, ih, ← Nat.pow_add, Nat.pow_succ 2 n, Nat.mul_two]

private def sumIndex {α β : Type} {m n : Nat}
    (f : Bijection α (Fin m)) (g : Bijection β (Fin n)) :
    Bijection (Sum α β) (Fin (m + n)) where
  toFun
    | .inl x => ⟨(f.toFun x).val, by omega⟩
    | .inr y => ⟨m + (g.toFun y).val, by omega⟩
  invFun i := if h : i.val < m then .inl (f.invFun ⟨i.val, h⟩)
              else .inr (g.invFun ⟨i.val - m, by omega⟩)
  left_inv := by
    intro x
    cases x <;> simp [f.left_inv, g.left_inv]
  right_inv := by
    intro i
    apply Fin.ext
    by_cases h : i.val < m
    · simp only [h, ↓reduceDIte, f.right_inv]
    · simp only [h, ↓reduceDIte, g.right_inv]; omega

private def prodIndex {α β : Type} {m n : Nat} (hn : 0 < n)
    (f : Bijection α (Fin m)) (g : Bijection β (Fin n)) :
    Bijection (α × β) (Fin (m * n)) where
  toFun p := ⟨n * (f.toFun p.1).val + (g.toFun p.2).val, by
    have h := Nat.mul_le_mul_left n (f.toFun p.1).isLt
    rw [Nat.mul_succ, Nat.mul_comm n m] at h
    omega⟩
  invFun i := (f.invFun ⟨i.val / n, (Nat.div_lt_iff_lt_mul hn).2 i.isLt⟩,
               g.invFun ⟨i.val % n, Nat.mod_lt _ hn⟩)
  left_inv := by
    intro p
    simp [Nat.mul_add_div hn, Nat.div_eq_of_lt (g.toFun p.2).isLt,
      Nat.mod_eq_of_lt (g.toFun p.2).isLt, f.left_inv, g.left_inv]
  right_inv := by
    intro i
    apply Fin.ext
    simp only [f.right_inv, g.right_inv, Nat.div_add_mod]

/-- Constructive indexing, with the right component varying fastest. -/
def tyCardEquiv : (A : Ty) → Bijection A.Sem (Fin (tyCard A))
  | .unit => ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, fun _ => (), fun _ => rfl,
      fun i => Fin.ext (by change 0 = i.val; have : i.val < 1 := i.isLt; omega)⟩
  | .sum A B => sumIndex (tyCardEquiv A) (tyCardEquiv B)
  | .prod A B => prodIndex (tyCard_pos B) (tyCardEquiv A) (tyCardEquiv B)

variable {J : Ty → Ty → Type} {A B C D : Ty}

def notTerm : Term J .two .two :=
  .comp (.pair .iden .unit) (.case (.injr .unit) (.injl .unit))

theorem notTerm_isCore : (notTerm (J := J)).IsCore :=
  ⟨⟨trivial, trivial⟩, trivial, trivial⟩

theorem notTerm_correct (a : Ty.two.Sem) :
    CoreJet.toBit ((notTerm (J := J)).evalCore notTerm_isCore a) = !CoreJet.toBit a := by
  cases a <;> rfl

/-! ## Degenerate assertions (§4.2) and reader/option semantics (§4.4) -/

def withEntropy (t : Term J A B) (h : Hash256) : Term J A B :=
  .comp (.pair (.injl (C := .unit) .iden) .unit) (.assertl (.take t) h)

open Merkle in
theorem withEntropy_cmr (jr : JetRoot J) (t : Term J A B) (h : Hash256) :
    cmr jr (withEntropy t h) =
      cmrComp (cmrPair (cmrInjl cmrIden) cmrUnit) (cmrCase (cmrTake (cmr jr t)) h) := rfl

/-- The same expression before pruning the unreachable failure branch. -/
def withFail (t : Term J A B) (x y : Hash256) : Term J A B :=
  .comp (.pair (.injl (C := .unit) .iden) .unit) (.case (.take t) (.fail x y))

theorem withFail_cmr (jr : Merkle.JetRoot J) (t : Term J A B) (x y : Hash256) :
    Merkle.cmr jr (withFail t x y) =
      Merkle.cmr jr (withEntropy t (Merkle.cmrFail x y)) := rfl

section
variable {Env : Type} (js : JetSem J Env) (e : Env)

theorem withEntropy_eval (t : Term J A B) (h : Hash256) (a : A.Sem) :
    eval js e (withEntropy t h) a = eval js e t a := rfl

theorem withFail_eval (t : Term J A B) (x y : Hash256) (a : A.Sem) :
    eval js e (withFail t x y) a = eval js e t a := rfl

theorem eval_deterministic {t : Term J A B} {a : A.Sem} {x y : B.Sem}
    (hx : eval js e t a = some x) (hy : eval js e t a = some y) : x = y :=
  Option.some.inj (hx.symm.trans hy)

theorem eval_pure (t : Term J A B) (h : t.IsCore) (a : A.Sem) :
    eval js e t a = some (t.evalCore h a) := eval_core_eq js e t h a

theorem eval_comp (s : Term J A B) (t : Term J B C) (a : A.Sem) :
    eval js e (.comp s t) a = (eval js e s a).bind (eval js e t) := rfl

theorem eval_pair (s : Term J A B) (t : Term J A C) (a : A.Sem) :
    eval js e (.pair s t) a =
      (eval js e s a).bind fun b => (eval js e t a).map (b, ·) := by
  rw [eval]; cases eval js e s a <;> cases eval js e t a <;> rfl

theorem eval_pair_comm (s : Term J A B) (t : Term J A C) (a : A.Sem) :
    eval js e (.pair s t) a = (eval js e (.pair t s) a).map Prod.swap := by
  rw [eval_pair, eval_pair]; cases eval js e s a <;> cases eval js e t a <;> rfl

theorem eval_pair_diag (t : Term J A B) (a : A.Sem) :
    eval js e (.pair t t) a = (eval js e t a).map fun b => (b, b) := by
  rw [eval_pair]; cases eval js e t a <;> rfl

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

/-- The two message halves are the hash program's commitment and its result. -/
def basicVerify (pk : BitVec 256) (sig : geTy.Sem) : Term ElementsJet .unit .unit :=
  .comp (.pair (.pair (.word 8 pk) (.disconnect .iden (.jet .sigAllHash)))
               (.witness sig))
        (.jet (.core (.curve .checkSigVerify)))

theorem basicVerify_eval (env : Elements.Run) (pk : BitVec 256) (sig : geTy.Sem) :
    eval ElementsJet.jetSem env (basicVerify pk sig) () =
      CurveJet.verify (Secp.checkSigVerify pk.toNat
        (Secp.be sigHashRoot.toBitVec.toNat ++ Secp.be env.sigAllHash.toBitVec.toNat)
        (SecpJet.read sig.1) (SecpJet.read sig.2)) := by
  change CurveJet.verify (Secp.checkSigVerify (SecpJet.read ((Ty.wordEquiv 8).invFun pk))
    (Secp.be (SecpJet.read (CoreJet.ofHash256 sigHashRoot)) ++
     Secp.be (SecpJet.read (CoreJet.ofHash256 env.sigAllHash)))
    (SecpJet.read sig.1) (SecpJet.read sig.2)) = _
  simp only [SecpJet.read, CoreJet.ofHash256, Bijection.right_inv]

theorem basicVerify_cmr (pk : BitVec 256) (s t : geTy.Sem) :
    Merkle.cmr ElementsJet.jetRoot (basicVerify pk s) =
      Merkle.cmr ElementsJet.jetRoot (basicVerify pk t) := rfl

end Simplicity.Paper
