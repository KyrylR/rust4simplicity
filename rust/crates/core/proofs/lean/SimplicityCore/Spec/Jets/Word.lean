import SimplicityCore.Spec.Ty

/-! Scalar arithmetic and bitwise logic jets across Core catalog word widths. -/

namespace Simplicity

/-- Scalar logic includes single bits.
Arithmetic and the reduction `all` start at eight bits in the Core catalog. -/
inductive BitWidth where
  | w1 | w8 | w16 | w32 | w64

inductive WordWidth where
  | w8 | w16 | w32 | w64

def WordWidth.bit : WordWidth → BitWidth
  | .w8 => .w8
  | .w16 => .w16
  | .w32 => .w32
  | .w64 => .w64

def BitWidth.exp : BitWidth → Nat
  | .w1 => 0
  | .w8 => 3
  | .w16 => 4
  | .w32 => 5
  | .w64 => 6

abbrev BitWidth.bits (w : BitWidth) := 2 ^ w.exp
abbrev BitWidth.word (w : BitWidth) := Ty.word w.exp
abbrev BitWidth.pair (w : BitWidth) := Ty.word (w.exp + 1)
abbrev BitWidth.tagged (w : BitWidth) := Ty.prod (.word 0) w.word
abbrev BitWidth.Vec (w : BitWidth) := BitVec w.bits

def BitWidth.read (w : BitWidth) := (Ty.wordEquiv w.exp).toFun
def BitWidth.write (w : BitWidth) := (Ty.wordEquiv w.exp).invFun

namespace CoreJet

/-- Interpret a Simplicity 1-bit value (`2`) as `Bool`. -/
@[simp]
def toBit : (Ty.word 0).Sem → Bool
  | .inl () => false
  | .inr () => true

/-- Encode a `Bool` as a Simplicity 1-bit value (`2`). -/
@[simp]
def ofBit : Bool → (Ty.word 0).Sem
  | false => .inl ()
  | true => .inr ()

end CoreJet

/-- Wide division takes `((hi, lo), d)` while ternary logic takes `(x, (y, z))`. -/
inductive Inputs where
  | nullary | unary | binary | ternary | wide | quad | carry1 | carry2

def Inputs.ty (w : BitWidth) : Inputs → Ty
  | .nullary => .unit
  | .unary => w.word
  | .binary => w.pair
  | .ternary => .prod w.word w.pair
  | .wide => .prod w.pair w.word
  | .quad => .prod w.pair w.pair
  | .carry1 => w.tagged
  | .carry2 => .prod (.word 0) w.pair

abbrev Operands (w : BitWidth) := w.Vec × w.Vec × w.Vec × w.Vec

/-- Absent operands are zero, including the two addends of plain multiplication. -/
def Inputs.unpack (w : BitWidth) : (i : Inputs) → (i.ty w).Sem → Bool × Operands w
  | .nullary, _ => (false, 0, 0, 0, 0)
  | .unary, x => (false, w.read x, 0, 0, 0)
  | .binary, (x, y) => (false, w.read x, w.read y, 0, 0)
  | .ternary, (x, y, z) => (false, w.read x, w.read y, w.read z, 0)
  | .wide, ((x, y), z) => (false, w.read x, w.read y, w.read z, 0)
  | .quad, ((x, y), z, t) => (false, w.read x, w.read y, w.read z, w.read t)
  | .carry1, (c, x) => (CoreJet.toBit c, w.read x, 0, 0, 0)
  | .carry2, (c, x, y) => (CoreJet.toBit c, w.read x, w.read y, 0, 0)

abbrev lockTy := Ty.sum (.word 5) (.word 5)
abbrev sequenceTy := Ty.sum .unit (.sum (.word 4) (.word 4))

/-- Each family fixes its permitted widths, input layout and exact result type. -/
inductive WordJet : BitWidth → Inputs → Ty → Type where
  | add (w : WordWidth) : WordJet w.bit .binary w.bit.tagged
  | fullAdd (w : WordWidth) : WordJet w.bit .carry2 w.bit.tagged
  | eq (w : BitWidth) : WordJet w .binary (.word 0)
  | and (w : BitWidth) : WordJet w .binary w.word
  | or (w : BitWidth) : WordJet w .binary w.word
  | xor (w : BitWidth) : WordJet w .binary w.word
  | ch (w : BitWidth) : WordJet w .ternary w.word
  | maj (w : BitWidth) : WordJet w .ternary w.word
  | subtract (w : WordWidth) : WordJet w.bit .binary w.bit.tagged
  | fullSubtract (w : WordWidth) : WordJet w.bit .carry2 w.bit.tagged
  | multiply (w : WordWidth) : WordJet w.bit .binary w.bit.pair
  | fullMultiply (w : WordWidth) : WordJet w.bit .quad w.bit.pair
  | divMod (w : WordWidth) : WordJet w.bit .binary w.bit.pair
  | divide (w : WordWidth) : WordJet w.bit .binary w.bit.word
  | modulo (w : WordWidth) : WordJet w.bit .binary w.bit.word
  | divides (w : WordWidth) : WordJet w.bit .binary (.word 0)
  | negate (w : WordWidth) : WordJet w.bit .unary w.bit.tagged
  | increment (w : WordWidth) : WordJet w.bit .unary w.bit.tagged
  | fullIncrement (w : WordWidth) : WordJet w.bit .carry1 w.bit.tagged
  | decrement (w : WordWidth) : WordJet w.bit .unary w.bit.tagged
  | fullDecrement (w : WordWidth) : WordJet w.bit .carry1 w.bit.tagged
  | one (w : WordWidth) : WordJet w.bit .nullary w.bit.word
  | isZero (w : WordWidth) : WordJet w.bit .unary (.word 0)
  | isOne (w : WordWidth) : WordJet w.bit .unary (.word 0)
  | le (w : WordWidth) : WordJet w.bit .binary (.word 0)
  | lt (w : WordWidth) : WordJet w.bit .binary (.word 0)
  | min (w : WordWidth) : WordJet w.bit .binary w.bit.word
  | max (w : WordWidth) : WordJet w.bit .binary w.bit.word
  | median (w : WordWidth) : WordJet w.bit .ternary w.bit.word
  | divMod128_64 : WordJet .w64 .wide (.word 7)
  | parseLock : WordJet .w32 .unary lockTy
  | parseSequence : WordJet .w32 .unary sequenceTy
  | xorXor (w : BitWidth) : WordJet w .ternary w.word
  | complement (w : BitWidth) : WordJet w .unary w.word
  | low (w : BitWidth) : WordJet w .nullary w.word
  | high (w : BitWidth) : WordJet w .nullary w.word
  | all (w : WordWidth) : WordJet w.bit .unary (.word 0)
  | some (w : BitWidth) : WordJet w .unary (.word 0)

namespace WordJet

open CoreJet (ofBit)

def sum (w : BitWidth) (c : Bool) (x y : w.Vec) : w.tagged.Sem :=
  (ofBit (decide (2 ^ w.bits ≤ x.toNat + y.toNat + c.toNat)),
   w.write (x + y + BitVec.ofNat _ c.toNat))

def difference (w : BitWidth) (c : Bool) (x y : w.Vec) : w.tagged.Sem :=
  (ofBit (decide (x.toNat < y.toNat + c.toNat)),
   w.write (x - y - BitVec.ofNat _ c.toNat))

def limbs (w : BitWidth) (hi lo : Nat) : w.pair.Sem :=
  (w.write (BitVec.ofNat _ hi), w.write (BitVec.ofNat _ lo))

def product (w : BitWidth) (x y z t : w.Vec) : w.pair.Sem :=
  let p := x.toNat * y.toNat + z.toNat + t.toNat
  limbs w (p / 2 ^ w.bits) p

def smaller {n : Nat} (x y : BitVec n) := if x.toNat < y.toNat then x else y
def larger {n : Nat} (x y : BitVec n) := if x.toNat < y.toNat then y else x

def wideDiv (hi lo d : Nat) : Nat × Nat :=
  if d < 2 ^ 63 ∨ hi ≥ d then (2 ^ 64 - 1, 2 ^ 64 - 1)
  else
    let dividend := hi * 2 ^ 64 + lo
    (dividend / d, dividend % d)

/-- At divisor zero, natural division and remainder give `(0, x)`.
Thus `divides 0 y` holds exactly when `y = 0`. -/
def eval : {w : BitWidth} → {i : Inputs} → {B : Ty} → WordJet w i B →
    Bool → Operands w → B.Sem
  | _, _, _, .add w, c, (x, y, _, _) => sum w.bit c x y
  | _, _, _, .fullAdd w, c, (x, y, _, _) => sum w.bit c x y
  | _, _, _, .eq _, _, (x, y, _, _) => ofBit (x == y)
  | _, _, _, .and w, _, (x, y, _, _) => w.write (x &&& y)
  | _, _, _, .or w, _, (x, y, _, _) => w.write (x ||| y)
  | _, _, _, .xor w, _, (x, y, _, _) => w.write (x ^^^ y)
  | _, _, _, .ch w, _, (x, y, z, _) => w.write ((x &&& y) ^^^ (~~~x &&& z))
  | _, _, _, .maj w, _, (x, y, z, _) => w.write ((x &&& y) ^^^ (x &&& z) ^^^ (y &&& z))
  | _, _, _, .subtract w, c, (x, y, _, _) => difference w.bit c x y
  | _, _, _, .fullSubtract w, c, (x, y, _, _) => difference w.bit c x y
  | _, _, _, .multiply w, _, (x, y, z, t) => product w.bit x y z t
  | _, _, _, .fullMultiply w, _, (x, y, z, t) => product w.bit x y z t
  | _, _, _, .divMod w, _, (x, y, _, _) => limbs w.bit (x.toNat / y.toNat) (x.toNat % y.toNat)
  | _, _, _, .divide w, _, (x, y, _, _) => w.bit.write (BitVec.ofNat _ (x.toNat / y.toNat))
  | _, _, _, .modulo w, _, (x, y, _, _) => w.bit.write (BitVec.ofNat _ (x.toNat % y.toNat))
  | _, _, _, .divides _, _, (x, y, _, _) => ofBit (y.toNat % x.toNat == 0)
  | _, _, _, .negate w, _, (x, _, _, _) => difference w.bit false 0 x
  | _, _, _, .increment w, _, (x, _, _, _) => sum w.bit false x 1
  | _, _, _, .fullIncrement w, c, (x, _, _, _) => sum w.bit c x 0
  | _, _, _, .decrement w, _, (x, _, _, _) => difference w.bit false x 1
  | _, _, _, .fullDecrement w, c, (x, _, _, _) => difference w.bit c x 0
  | _, _, _, .one w, _, (_, _, _, _) => w.bit.write 1
  | _, _, _, .isZero _, _, (x, _, _, _) => ofBit (x == 0)
  | _, _, _, .isOne _, _, (x, _, _, _) => ofBit (x == 1)
  | _, _, _, .le _, _, (x, y, _, _) => ofBit (decide (x.toNat ≤ y.toNat))
  | _, _, _, .lt _, _, (x, y, _, _) => ofBit (decide (x.toNat < y.toNat))
  | _, _, _, .min w, _, (x, y, _, _) => w.bit.write (smaller x y)
  | _, _, _, .max w, _, (x, y, _, _) => w.bit.write (larger x y)
  | _, _, _, .median w, _, (x, y, z, _) => w.bit.write (larger (smaller x y) (smaller (larger x y) z))
  | _, _, _, .divMod128_64, _, (x, y, z, _) =>
      let (q, r) := wideDiv x.toNat y.toNat z.toNat
      limbs .w64 q r
  | _, _, _, .parseLock, _, (x, _, _, _) =>
      let v := BitWidth.w32.write x
      if x.toNat ≥ 500_000_000 then .inr v else .inl v
  | _, _, _, .parseSequence, _, (x, _, _, _) =>
      let v := BitWidth.w16.write (x.setWidth 16)
      if x.toNat ≥ 2 ^ 31 then .inl ()
      else .inr (if x.getLsbD 22 then .inr v else .inl v)
  | _, _, _, .xorXor w, _, (x, y, z, _) => w.write (x ^^^ y ^^^ z)
  | _, _, _, .complement w, _, (x, _, _, _) => w.write (~~~x)
  | _, _, _, .low w, _, (_, _, _, _) => w.write 0
  | _, _, _, .high w, _, (_, _, _, _) => w.write (~~~0)
  | _, _, _, .all _, _, (x, _, _, _) => ofBit (x == ~~~0)
  | _, _, _, .some _, _, (x, _, _, _) => ofBit (x != 0)

end WordJet

end Simplicity
