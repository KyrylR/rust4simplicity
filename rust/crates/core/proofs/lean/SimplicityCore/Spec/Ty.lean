namespace Simplicity

/-- Minimal pure-`Init` bijection so `SimplicityCore.Spec` stays portable across
Lean toolchains (including zero-Mathlib binary-verification packages). -/
structure Bijection (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

/-- Simplicity's finite type system: unit, binary sums, and binary products. -/
inductive Ty : Type where
  | unit : Ty
  | sum (A B : Ty) : Ty
  | prod (A B : Ty) : Ty
  deriving DecidableEq, Repr

namespace Ty

/-- Semantic denotation of a Simplicity type. -/
@[reducible, simp]
def Sem : Ty → Type
  | .unit => Unit
  | .sum A B => Sum A.Sem B.Sem
  | .prod A B => Prod A.Sem B.Sem

/-- Bit-width of a Simplicity type in the Bit Machine encoding. -/
@[simp]
def bitSize : Ty → Nat
  | .unit => 0
  | .sum A B => 1 + max A.bitSize B.bitSize
  | .prod A B => A.bitSize + B.bitSize

/-- Left-branch padding bits for a sum type `A + B`. -/
def padL (A B : Ty) : Nat := max A.bitSize B.bitSize - A.bitSize

/-- Right-branch padding bits for a sum type `A + B`. -/
def padR (A B : Ty) : Nat := max A.bitSize B.bitSize - B.bitSize

theorem padL_bitSize (A B : Ty) : 1 + padL A B + A.bitSize = (Ty.sum A B).bitSize := by
  simp only [padL, bitSize]; omega

theorem padR_bitSize (A B : Ty) : 1 + padR A B + B.bitSize = (Ty.sum A B).bitSize := by
  simp only [padR, bitSize]; omega

/-- Single-bit Simplicity type `2 := 1 + 1`. -/
def two : Ty := .sum .unit .unit

/-- Simplicity `2^n`-bit word type (`Word n` in Coq `Word.v`, `TWO_TWO_N` in `rust-simplicity`). -/
def word : Nat → Ty
  | 0 => .two
  | n + 1 => .prod (word n) (word n)

private theorem pow_add_pow (n : Nat) : 2 ^ n + 2 ^ n = 2 ^ (n + 1) := by
  rw [Nat.pow_succ, Nat.mul_two]

theorem word_bitSize (n : Nat) : (word n).bitSize = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [word, bitSize, ih, pow_add_pow]

/-- MSB-first bijection between `(Ty.word n).Sem` and `BitVec (2 ^ n)`:
`inl () ↦ 0#1`, `inr () ↦ 1#1`, and `(hi, lo) ↦ (hi ++ lo)`. -/
def wordEquiv : (n : Nat) → Bijection (word n).Sem (BitVec (2 ^ n))
  | 0 =>
    { toFun := fun | .inl () => 0#1 | .inr () => 1#1
      invFun := fun b => match b.getLsbD 0 with | false => .inl () | true => .inr ()
      left_inv := fun | .inl () => rfl | .inr () => rfl
      right_inv := fun b => by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        obtain rfl : i = 0 := by omega
        cases h : b.getLsbD 0 <;> rfl }
  | n + 1 =>
    let ih := wordEquiv n
    { toFun := fun (hi, lo) => (ih.toFun hi ++ ih.toFun lo).cast (pow_add_pow n)
      invFun := fun w =>
        (ih.invFun (w.extractLsb' (2 ^ n) (2 ^ n)), ih.invFun (w.extractLsb' 0 (2 ^ n)))
      left_inv := fun (hi, lo) => by
        refine Prod.ext (Eq.trans (congrArg ih.invFun ?_) (ih.left_inv hi))
          (Eq.trans (congrArg ih.invFun ?_) (ih.left_inv lo)) <;>
          (apply BitVec.eq_of_getLsbD_eq; intro i hi'
           simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append,
             decide_eq_true hi', Bool.true_and]
           split <;> first | omega | (congr 1; omega))
      right_inv := fun w => by
        simp only [ih.right_inv]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have := pow_add_pow n
        simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
        split <;>
          (rw [decide_eq_true (by omega), Bool.true_and]
           congr 1
           omega) }

end Ty

end Simplicity
