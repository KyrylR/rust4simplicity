import SimplicityCore.Spec.Jets.Word

/-! Word cutting, padding, extension, shifting, and rotation jets in the Core catalog. -/

namespace Simplicity

/-- The catalog permits every smaller power of two for cuts and full shifts. -/
inductive CutSize where
  | w8_1 | w8_2 | w8_4
  | w16_1 | w16_2 | w16_4 | w16_8
  | w32_1 | w32_2 | w32_4 | w32_8 | w32_16
  | w64_1 | w64_2 | w64_4 | w64_8 | w64_16 | w64_32

def CutSize.large : CutSize → Nat
  | .w8_1 | .w8_2 | .w8_4 => 3
  | .w16_1 | .w16_2 | .w16_4 | .w16_8 => 4
  | .w32_1 | .w32_2 | .w32_4 | .w32_8 | .w32_16 => 5
  | _ => 6

def CutSize.small : CutSize → Nat
  | .w8_1 | .w16_1 | .w32_1 | .w64_1 => 0
  | .w8_2 | .w16_2 | .w32_2 | .w64_2 => 1
  | .w8_4 | .w16_4 | .w32_4 | .w64_4 => 2
  | .w16_8 | .w32_8 | .w64_8 => 3
  | .w32_16 | .w64_16 => 4
  | .w64_32 => 5

/-- Only right extension excludes single-bit inputs. -/
inductive PadSize : Bool → Type where
  | w1_8 : PadSize true
  | w1_16 : PadSize true
  | w1_32 : PadSize true
  | w1_64 : PadSize true
  | w8_16 {b} : PadSize b
  | w8_32 {b} : PadSize b
  | w8_64 {b} : PadSize b
  | w16_32 {b} : PadSize b
  | w16_64 {b} : PadSize b
  | w32_64 {b} : PadSize b

def PadSize.small : {b : Bool} → PadSize b → Nat
  | _, .w1_8 | _, .w1_16 | _, .w1_32 | _, .w1_64 => 0
  | _, .w8_16 | _, .w8_32 | _, .w8_64 => 3
  | _, .w16_32 | _, .w16_64 => 4
  | _, .w32_64 => 5

def PadSize.large : {b : Bool} → PadSize b → Nat
  | _, .w1_8 => 3
  | _, .w1_16 | _, .w8_16 => 4
  | _, .w1_32 | _, .w8_32 | _, .w16_32 => 5
  | _, .w1_64 | _, .w8_64 | _, .w16_64 | _, .w32_64 => 6

abbrev wordPair (m n : Nat) := Ty.prod (.word m) (.word n)

inductive WindowJet : Ty → Ty → Type where
  | fullLeftShift (s : CutSize) : WindowJet (wordPair s.large s.small) (wordPair s.small s.large)
  | fullRightShift (s : CutSize) : WindowJet (wordPair s.small s.large) (wordPair s.large s.small)
  | leftmost (s : CutSize) : WindowJet (.word s.large) (.word s.small)
  | rightmost (s : CutSize) : WindowJet (.word s.large) (.word s.small)
  | leftPadLow (s : PadSize true) : WindowJet (.word s.small) (.word s.large)
  | leftPadHigh (s : PadSize true) : WindowJet (.word s.small) (.word s.large)
  | rightPadLow (s : PadSize true) : WindowJet (.word s.small) (.word s.large)
  | rightPadHigh (s : PadSize true) : WindowJet (.word s.small) (.word s.large)
  | leftExtend (s : PadSize true) : WindowJet (.word s.small) (.word s.large)
  | rightExtend (s : PadSize false) : WindowJet (.word s.small) (.word s.large)

namespace WindowJet

/-- Full shifts move the product boundary in the concatenated bit string. -/
def regroup (m n : Nat) (a : (wordPair m n).Sem) : (wordPair n m).Sem :=
  let bits := (Ty.wordEquiv m).toFun a.1 ++ (Ty.wordEquiv n).toFun a.2
  ((Ty.wordEquiv n).invFun (bits.extractLsb' (2^m) (2^n)),
   (Ty.wordEquiv m).invFun (bits.extractLsb' 0 (2^m)))

def cut (m n : Nat) (left : Bool) (x : (Ty.word m).Sem) : (Ty.word n).Sem :=
  let start := if left then 2^m - 2^n else 0
  (Ty.wordEquiv n).invFun (((Ty.wordEquiv m).toFun x).extractLsb' start (2^n))

/-- With no constant fill, repeat the adjacent edge bit. -/
def pad (m n : Nat) (left : Bool) (fill : Option Bool) (x : (Ty.word m).Sem) : (Ty.word n).Sem :=
  let v := (Ty.wordEquiv m).toFun x
  let edge := v.getLsbD (if left then 2^m - 1 else 0)
  let p := BitVec.fill (2^n - 2^m) (fill.getD edge)
  (Ty.wordEquiv n).invFun (if left then (p ++ v).setWidth (2^n) else (v ++ p).setWidth (2^n))

def eval : {A B : Ty} → WindowJet A B → A.Sem → B.Sem
  | _, _, .fullLeftShift s, a => regroup s.large s.small a
  | _, _, .fullRightShift s, a => regroup s.small s.large a
  | _, _, .leftmost s, x => cut s.large s.small true x
  | _, _, .rightmost s, x => cut s.large s.small false x
  | _, _, .leftPadLow s, x => pad s.small s.large true (some false) x
  | _, _, .leftPadHigh s, x => pad s.small s.large true (some true) x
  | _, _, .rightPadLow s, x => pad s.small s.large false (some false) x
  | _, _, .rightPadHigh s, x => pad s.small s.large false (some true) x
  | _, _, .leftExtend s, x => pad s.small s.large true none x
  | _, _, .rightExtend s, x => pad s.small s.large false none x

end WindowJet

inductive ShiftJet where
  | leftShift | leftShiftWith | rightShift | rightShiftWith | leftRotate | rightRotate

namespace ShiftJet

def withFill : ShiftJet → Bool
  | .leftShiftWith | .rightShiftWith => true
  | _ => false

def countExp (v : WordWidth) := if v.bit.bits ≤ 16 then 2 else 3

abbrev args (v : WordWidth) := wordPair (countExp v) v.bit.exp

def input (v : WordWidth) : Bool → Ty
  | false => args v
  | true => .prod (.word 0) (args v)

def unpack (v : WordWidth) : (b : Bool) → (input v b).Sem → Bool × (args v).Sem
  | false, a => (false, a)
  | true, (b, a) => (CoreJet.toBit b, a)

/-- Complementing before and after a shift fills the gap with ones.
Shifts saturate at the word width and rotations reduce modulo it. -/
def apply {n : Nat} (op : ShiftJet) (fill : Bool) (k : Nat) (x : BitVec n) : BitVec n :=
  let mask := BitVec.fill n fill
  match op with
  | .leftShift | .leftShiftWith => ((x ^^^ mask) <<< k) ^^^ mask
  | .rightShift | .rightShiftWith => ((x ^^^ mask) >>> k) ^^^ mask
  | .leftRotate => x.rotateLeft k
  | .rightRotate => x.rotateRight k

def eval (op : ShiftJet) (v : WordWidth) (a : (input v op.withFill).Sem) : v.bit.word.Sem :=
  let (fill, k, x) := unpack v op.withFill a
  let distance := ((Ty.wordEquiv (countExp v)).toFun k).toNat
  v.bit.write (op.apply fill distance (v.bit.read x))

end ShiftJet

end Simplicity
