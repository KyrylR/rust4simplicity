/-! Simplicity's finite type system, bit-width sizing, and `2^n`-bit word bijections. -/

namespace Simplicity

/-- A bijection with both inverse laws, expressed in `Init`. -/
structure Bijection (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

/-- Simplicity's finite type system has unit, sums and products. -/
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
  rw [padL, bitSize, Nat.add_assoc, Nat.sub_add_cancel (Nat.le_max_left ..)]

theorem padR_bitSize (A B : Ty) : 1 + padR A B + B.bitSize = (Ty.sum A B).bitSize := by
  rw [padR, bitSize, Nat.add_assoc, Nat.sub_add_cancel (Nat.le_max_right ..)]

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

/-- Encode the high half first, with `inl ()` for zero and `inr ()` for one. -/
def wordEquiv : (n : Nat) → Bijection (word n).Sem (BitVec (2 ^ n))
  | 0 =>
    { toFun := fun | .inl () => 0#1 | .inr () => 1#1
      invFun := fun b => match b.getLsbD 0 with
        | false => .inl ()
        | true => .inr ()
      left_inv := fun | .inl () => rfl | .inr () => rfl
      right_inv := fun b => by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        obtain rfl : i = 0 := by omega
        cases h : b.getLsbD 0 <;> rfl }

  | n + 1 =>
    let ih := wordEquiv n
    { toFun := fun (hi, lo) => (ih.toFun hi ++ ih.toFun lo).cast (pow_add_pow n)
      invFun := fun w =>
        (ih.invFun (w.extractLsb' (2 ^ n) (2 ^ n)), ih.invFun (w.extractLsb' 0 (2 ^ n)))
      left_inv := fun (hi, lo) => by
        simp only [BitVec.extractLsb'_cast, BitVec.extractLsb'_append_eq_left,
          BitVec.extractLsb'_append_eq_right]
        exact Prod.ext (ih.left_inv hi) (ih.left_inv lo)
      right_inv := fun w => by
        simp only [ih.right_inv]
        rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (Nat.zero_add _).symm,
          ← BitVec.setWidth_eq_extractLsb' (Nat.le_of_eq (pow_add_pow n)),
          BitVec.cast_setWidth, BitVec.setWidth_eq] }

end Ty

end Simplicity
