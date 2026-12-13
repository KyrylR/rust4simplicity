import SimplicityCore.Spec.Jets.Word

/-! Field and scalar arithmetic modulo the secp256k1 prime and group order. -/

namespace Simplicity

def secpP : Nat := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f
def secpN : Nat := 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
def secpBeta : Nat := 0x7ae96a2b657c07106e64479eac3434e99cf0497512f58995c1396c28719501ee
def secpLambda : Nat := 0x5363ad4cc05c30e0a5261c028812645a122e22ea20816678df02967c1b23bd72

/-- Exponentiate by repeated squaring, reducing after every multiplication.
The bit budget must cover the exponent. -/
def powMod (m x : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | bits + 1, e =>
    let half := powMod m x bits (e / 2)
    let square := half * half % m
    if e % 2 = 0 then square else square * x % m

/-! ### Field operations modulo the prime `secpP` -/

def feNorm (x : Nat) := x % secpP
def feNeg (x : Nat) := feNorm (secpP - feNorm x)
def feAdd (x y : Nat) := feNorm (x + y)
def feSqr (x : Nat) := feNorm (x * x)
def feMul (x y : Nat) := feNorm (x * y)
def feMulBeta (x : Nat) := feMul x secpBeta
def feInv (x : Nat) := powMod secpP x 256 (secpP - 2)

def feSqrt (x : Nat) : Option Nat :=
  let r := powMod secpP x 256 ((secpP + 1) / 4)
  if feSqr r == feNorm x then some r else none

def feIsZero (x : Nat) := feNorm x == 0
def feIsOdd (x : Nat) := feNorm x % 2 == 1

/-! ### Scalar operations modulo the group order `secpN` -/

def scNorm (x : Nat) := x % secpN
def scNeg (x : Nat) := scNorm (secpN - scNorm x)
def scAdd (x y : Nat) := scNorm (x + y)
def scSqr (x : Nat) := scNorm (x * x)
def scMul (x y : Nat) := scNorm (x * y)
def scMulLambda (x : Nat) := scMul x secpLambda
def scInv (x : Nat) := powMod secpN x 256 (secpN - 2)
def scIsZero (x : Nat) := scNorm x == 0

/-- Field and scalar jets follow catalog order.
An absent square root is a successful left injection. -/
inductive SecpJet : Ty → Ty → Type where
  | feNormalize : SecpJet (.word 8) (.word 8)
  | feNegate : SecpJet (.word 8) (.word 8)
  | feAdd : SecpJet (.prod (.word 8) (.word 8)) (.word 8)
  | feSquare : SecpJet (.word 8) (.word 8)
  | feMultiply : SecpJet (.prod (.word 8) (.word 8)) (.word 8)
  | feMultiplyBeta : SecpJet (.word 8) (.word 8)
  | feInvert : SecpJet (.word 8) (.word 8)
  | feSquareRoot : SecpJet (.word 8) (.sum .unit (.word 8))
  | feIsZero : SecpJet (.word 8) (.word 0)
  | feIsOdd : SecpJet (.word 8) (.word 0)
  | scalarNormalize : SecpJet (.word 8) (.word 8)
  | scalarNegate : SecpJet (.word 8) (.word 8)
  | scalarAdd : SecpJet (.prod (.word 8) (.word 8)) (.word 8)
  | scalarSquare : SecpJet (.word 8) (.word 8)
  | scalarMultiply : SecpJet (.prod (.word 8) (.word 8)) (.word 8)
  | scalarMultiplyLambda : SecpJet (.word 8) (.word 8)
  | scalarInvert : SecpJet (.word 8) (.word 8)
  | scalarIsZero : SecpJet (.word 8) (.word 0)

namespace SecpJet

def read (x : (Ty.word 8).Sem) := ((Ty.wordEquiv 8).toFun x).toNat
def write (x : Nat) := (Ty.wordEquiv 8).invFun (BitVec.ofNat 256 x)

def root : Option Nat → (Ty.sum .unit (.word 8)).Sem
  | none => .inl ()
  | some x => .inr (write x)

def eval : {A B : Ty} → SecpJet A B → A.Sem → B.Sem
  | _, _, .feNormalize, x => write (feNorm (read x))
  | _, _, .feNegate, x => write (feNeg (read x))
  | _, _, .feAdd, (x, y) => write (Simplicity.feAdd (read x) (read y))
  | _, _, .feSquare, x => write (feSqr (read x))
  | _, _, .feMultiply, (x, y) => write (feMul (read x) (read y))
  | _, _, .feMultiplyBeta, x => write (feMulBeta (read x))
  | _, _, .feInvert, x => write (feInv (read x))
  | _, _, .feSquareRoot, x => root (feSqrt (read x))
  | _, _, .feIsZero, x => CoreJet.ofBit (Simplicity.feIsZero (read x))
  | _, _, .feIsOdd, x => CoreJet.ofBit (Simplicity.feIsOdd (read x))
  | _, _, .scalarNormalize, x => write (scNorm (read x))
  | _, _, .scalarNegate, x => write (scNeg (read x))
  | _, _, .scalarAdd, (x, y) => write (scAdd (read x) (read y))
  | _, _, .scalarSquare, x => write (scSqr (read x))
  | _, _, .scalarMultiply, (x, y) => write (scMul (read x) (read y))
  | _, _, .scalarMultiplyLambda, x => write (scMulLambda (read x))
  | _, _, .scalarInvert, x => write (scInv (read x))
  | _, _, .scalarIsZero, x => CoreJet.ofBit (scIsZero (read x))

end SecpJet

end Simplicity
