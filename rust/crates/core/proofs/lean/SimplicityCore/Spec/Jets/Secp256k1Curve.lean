import SimplicityCore.Spec.Jets.Secp256k1Arith
import SimplicityCore.Spec.SHA256

/-! Secp256k1 curve arithmetic, Strauss multi-scalar multiplication, SWU map, and BIP-340 verification jets. -/

namespace Simplicity

abbrev Ge := Nat × Nat
abbrev Gej := Ge × Nat
abbrev Point := Bool × Nat

namespace Secp

/-! Coordinates are reduced at the frame boundary.
The raw Jacobian triple remains observable, including the coordinates at Z = 0 and the scale after addition. -/

def cube (x : Nat) := feMul (feSqr x) x
def rhs (x : Nat) := feAdd (cube x) 7
def gejIsOnCurve (a : Gej) := feSqr a.1.2 == feAdd (cube a.1.1) (feMul 7 (feSqr (cube a.2)))
def geIsOnCurve (p : Ge) := gejIsOnCurve (p, 1)
def gejInfinity : Gej := ((0, 0), 0)
def gejIsInfinity (a : Gej) := a.2 == 0

def liftX (odd : Bool) (x : Nat) : Option Ge :=
  (feSqrt (rhs x)).map fun y => (x, if feIsOdd y == odd then y else feNeg y)

def decompress (p : Point) := liftX p.1 (feNorm p.2)
def geNegate (p : Ge) : Ge := (p.1, feNeg p.2)
def gejNegate (a : Gej) : Gej := (geNegate a.1, a.2)

def scaleXY (p : Ge) (c : Nat) : Ge :=
  if c == 1 then p else (feMul p.1 (feSqr c), feMul p.2 (cube c))

def gejRescale (a : Gej) (c : Nat) : Gej := (scaleXY a.1 c, feMul a.2 c)
def gejNormalize (a : Gej) : Option Ge :=
  if gejIsInfinity a then none else some (scaleXY a.1 (feInv a.2))

def gejDouble (a : Gej) : Gej :=
  if gejIsInfinity a then gejInfinity else
  let l := feMul ((secpP + 3) / 2) (feSqr a.1.1)
  let s := feSqr a.1.2
  let t := feNeg (feMul a.1.1 s)
  let u := feAdd (feSqr l) (feAdd t t)
  ((u, feNeg (feAdd (feMul l (feAdd u t)) (feSqr s))), feMul a.1.2 a.2)

def feSub (x y : Nat) := feNorm (x + secpP - y)

/-- Return the Z ratio and the sum, checking the left point for infinity first. -/
def addEx (a b : Gej) : Nat × Gej :=
  if gejIsInfinity a then (0, b) else
  if gejIsInfinity b then (1, a) else
  let p := scaleXY a.1 b.2
  let q := scaleXY b.1 a.2
  let h := feSub q.1 p.1
  let i := feSub p.2 q.2

  if h == 0 then
    if i == 0 then (a.1.2, gejDouble a) else (0, gejInfinity)
  else
    let h₂ := feSqr h
    let h₃ := feMul h₂ h
    let v := feMul p.1 h₂
    let x := feSub (feSqr i) (feAdd h₃ (feAdd v v))
    let y := feSub (feMul (feSub x v) i) (feMul p.2 h₃)
    let ratio := feMul h b.2

    (ratio, ((x, y), feMul a.2 ratio))

def gejAdd (a b : Gej) := (addEx a b).2
def gejGeAddEx (a : Gej) (p : Ge) := addEx a (p, 1)
def gejGeAdd (a : Gej) (p : Ge) := (gejGeAddEx a p).2
def gejEquiv (a b : Gej) := gejIsInfinity (gejAdd (gejNegate a) b)
def gejGeEquiv (a : Gej) (p : Ge) := gejEquiv a (p, 1)
def gejXEquiv (x : Nat) (a : Gej) := !gejIsInfinity a && feMul x (feSqr a.2) == a.1.1
def gejYIsOdd (a : Gej) := (gejNormalize a).any fun p => feIsOdd p.2

/-! ### Single-point Strauss multiplication -/

def roundedProduct (k g : Nat) := scAdd (k * g / 2^384) (k * g / 2^383 % 2)

def splitLambda (k : Nat) : Nat × Nat :=
  let c₁ := roundedProduct k 0x3086d221a7d46bcde86c90e49284eb153daa8a1471e8ca7fe893209a45dbb031
  let c₂ := roundedProduct k 0xe4437ed6010e88286f547fa90abfe4c4221208ac9df506c61571b4ae8ac47f71
  let w := scAdd (scMul c₁ 0xe4437ed6010e88286f547fa90abfe4c3)
    (scMul c₂ (secpN - 0x3086d221a7d46bcde86c90e49284eb15))
  (scNorm (k + secpN - scMulLambda w), w)

abbrev Digit := Nat × Bool
def width (gen : Bool) : Nat := if gen then 15 else 5

/-- Emit signed digits in little-endian order.
A nonzero digit consumes a full window. -/
def recode (gen neg : Bool) (s : Nat) (out : List Digit) (carry i : Nat) : List Digit :=
  if i < 129 then
    let bits := s / 2^i
    if bits % 2 = carry then recode gen neg s out carry (i + 1)
    else
      let radix := 2 ^ width gen
      let word := bits % radix + carry
      let high := decide (word ≥ radix / 2)
      let mag := if high then radix - word else word
      recode gen neg s (out.set i (mag, neg != high)) high.toNat (i + width gen)
  else out
termination_by 129 - i
decreasing_by
  · omega
  · unfold width
    split <;> omega

def wnaf (k : Nat) (gen : Bool) :=
  let neg := decide (k ≥ 2^255)
  recode gen neg (if neg then scNeg k else k) (List.replicate 129 (0, false)) 0 0

/-- The odd multiples are built on the isomorphic curve where 2a has Z = 1. -/
def buildTable (d : Ge) (q : Gej) (table : List Ge) (ratios : List Nat) (i : Nat) :
    Gej × List Ge × List Nat :=
  if i < 8 then
    let p := gejGeAddEx q d
    buildTable d p.2 (table.set i p.2.1) (ratios.set i p.1) (i + 1)
  else (q, table, ratios)
termination_by 8 - i

def shareZ (ratios : List Nat) (table : List Ge) (suffix : Nat) : Nat → List Ge
  | 0 => table
  | i + 1 =>
    let c := feMul suffix (ratios.getD (i + 1) 0)
    shareZ ratios (table.set i (scaleXY (table.getD i (0, 0)) c)) c i

def oddMultiples (a : Gej) : List Ge × Nat :=
  let d := gejDouble a
  let p := scaleXY a.1 d.2
  let (last, table, ratios) := buildTable d.1 (p, a.2) (List.replicate 8 p) (List.replicate 8 0) 1
  (shareZ ratios table 1 7, feMul last.2 d.2)

def addDigit (r : Gej) (d : Digit) (table : List Ge) (lam : Bool) : Gej :=
  if d.1 = 0 ∨ d.1 / 2 ≥ 8 then r else
  let p := table.getD (d.1 / 2) (0, 0)
  gejGeAdd r (if lam then feMulBeta p.1 else p.1, if d.2 then feNeg p.2 else p.2)

def smallMul (m : Nat) (p : Ge) (q : Gej) : Nat → Gej
  | 0 => q
  | i + 1 =>
    let a := gejDouble q
    smallMul m p (if m / 2^i % 2 = 0 then a else gejGeAdd a p) i

def addGenerator (r : Gej) (d : Digit) (p : Ge) (z : Nat) : Gej :=
  if d.1 = 0 then r else
  let a := smallMul d.1 p gejInfinity 14
  let xy := scaleXY a.1 (feMul (feInv a.2) z)
  gejGeAdd r (if d.2 then geNegate xy else xy)

def G : Ge :=
  (0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798,
   0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8)
def H : Ge :=
  (0x8f68b9d2f63b5f339239c1ad981f162ee88c5678723ea3351b7b444c9ec4c0da,
   0x662a9f2dba063986de1d90c2b6be215dbbea2cfe95510bfdf23cbf79501fff82)

def strauss (table : List Ge) (z : Nat) (a b g h : List Digit) (r : Gej) : Nat → Gej
  | 0 => r
  | i + 1 =>
    let u := addDigit (gejDouble r) (a.getD i (0, false)) table false
    let v := addDigit u (b.getD i (0, false)) table true
    let s := addGenerator v (g.getD i (0, false)) G z
    strauss table z a b g h (addGenerator s (h.getD i (0, false)) H z) i

def ecmult (k : Nat) (a : Gej) (g : Nat) : Gej :=
  let k' := scNorm k
  let g' := scNorm g
  let precomp :=
    if k' == 0 || gejIsInfinity a then ((List.replicate 8 (0, 0), 1), (0, 0))
    else (oddMultiples a, splitLambda k')
  let table := precomp.1
  let scalars := precomp.2

  let r := strauss table.1 table.2 (wnaf scalars.1 false) (wnaf scalars.2 false)
    (wnaf (g' % 2^128) true) (wnaf (g' / 2^128) true) gejInfinity 129
  (r.1, feMul r.2 table.2)

def linearCombination1 (k : Nat) (a : Gej) (g : Nat) :=
  if gejIsOnCurve a then some (ecmult k a g) else none
def scale (k : Nat) (a : Gej) := linearCombination1 k a 0
def generate (g : Nat) := ecmult 0 gejInfinity g
def linearVerify1 (k : Nat) (p : Ge) (g : Nat) (q : Ge) :=
  geIsOnCurve p && geIsOnCurve q && gejGeEquiv (ecmult k (p, 1) g) q
def pointVerify1 (k : Nat) (p : Point) (g : Nat) (q : Point) :=
  (decompress p).any fun a => (decompress q).any fun b => linearVerify1 k a g b

/-! ### Fouque–Tibouchi map and tagged hashes -/

def negC := 0xf5d2d456caf80e20dcc88f3d586869d339e092ea25eb132b8272d850e32a03dd
def swuD := 0x851695d49a83f8ef919bb86153cbcb16630fb68aed0a766a3ec693d68e6afa40

def swu (t : Nat) : Ge :=
  let u := feSqr t
  let w := feAdd u 8
  let v := feNeg (feAdd u (feAdd u u))
  let j := feInv (feMul w v)
  let a := feAdd swuD (feMul (feMul negC u) (feMul v j))
  let b := feNeg (feAdd a 1)

  let xy := match feSqrt (rhs a) with
    | some y => (a, y)
    | none => match feSqrt (rhs b) with
      | some y => (b, y)
      | none =>
        let c := feAdd 1 (feMul (cube w) j)
        (c, powMod secpP (rhs c) 256 ((secpP + 1) / 4))

  if feIsOdd t then geNegate xy else xy

def be (x : Nat) := (Hash256.ofBitVec (BitVec.ofNat 256 x)).toBytes
def generationHash (tag : String) (key : Nat) :=
  (SHA256.hashBytes (SHA256.utf8Bytes tag ++ be key)).toBitVec.toNat

def mapHashes (a b : Nat) : Option Ge :=
  if feNorm a == a && feNorm b == b then
    let p := gejGeAdd (swu a, 1) (swu b)
    some (scaleXY p.1 (feInv p.2))
  else none

def hashToCurve (seed : Nat) :=
  mapHashes (generationHash "1st generation: " seed) (generationHash "2nd generation: " seed)

end Secp

abbrev SHA256.bip340Tag (tag : String) := SHA256.tagBytes (SHA256.utf8Bytes tag)

/-- BIP-340 tagged hashing starts after the doubled tag digest block. -/
def SHA256.taggedHash (tag : String) (msg : List (BitVec 8)) :=
  SHA256.absorb (SHA256.bip340Tag tag) (msg ++ SHA256.padding (64 + msg.length))

theorem SHA256.taggedHash_eq (tag : String) (msg : List (BitVec 8)) :
    let h := (SHA256.hashBytes (SHA256.utf8Bytes tag)).toBytes
    SHA256.taggedHash tag msg = SHA256.hashBytes (h ++ h ++ msg) := by
  let h := (SHA256.hashBytes (SHA256.utf8Bytes tag)).toBytes
  have hl : (h ++ h).length = 64 := by rw [List.length_append, Hash256.toBytes_length]

  change SHA256.taggedHash tag msg = SHA256.absorb SHA256.iv (SHA256.padMessage (h ++ h ++ msg))
  rw [SHA256.padMessage, List.length_append, hl, List.append_assoc,
    SHA256.absorb_block _ _ _ hl, SHA256.taggedHash, SHA256.bip340Tag,
    SHA256.tagBytes, SHA256.compress2x32_eq_compressBytes]

namespace Secp

def signatureHash (msg : List (BitVec 8)) :=
  (SHA256.taggedHash "Simplicity\x1fSignature" msg).toBitVec.toNat

def challenge (r pk msg : Nat) :=
  (SHA256.taggedHash "BIP0340/challenge" (be r ++ be pk ++ be msg)).toBitVec.toNat

def bip0340Verify (pk msg r s : Nat) : Bool :=
  feNorm pk == pk && feNorm r == r && scNorm s == s &&
    (liftX false pk).any fun p =>
      let k := scNeg (challenge r pk msg)
      (gejNormalize (ecmult k (p, 1) s)).any fun q => q.1 == r && !feIsOdd q.2

def checkSigVerify (pk : Nat) (msg : List (BitVec 8)) (r s : Nat) :=
  bip0340Verify pk (signatureHash msg) r s

end Secp

abbrev geTy := Ty.prod (.word 8) (.word 8)
abbrev gejTy := Ty.prod geTy (.word 8)
abbrev pointTy := Ty.prod Ty.two (.word 8)
abbrev linearTy (p : Ty) := Ty.prod (.prod (.prod (.word 8) p) (.word 8)) p

inductive CurveJet : Ty → Ty → Type where
  | gejInfinity : CurveJet .unit gejTy
  | gejRescale : CurveJet (.prod gejTy (.word 8)) gejTy
  | gejNormalize : CurveJet gejTy (.sum .unit geTy)
  | gejNegate : CurveJet gejTy gejTy
  | geNegate : CurveJet geTy geTy
  | gejDouble : CurveJet gejTy gejTy
  | gejAdd : CurveJet (.prod gejTy gejTy) gejTy
  | gejGeAddEx : CurveJet (.prod gejTy geTy) (.prod (.word 8) gejTy)
  | gejGeAdd : CurveJet (.prod gejTy geTy) gejTy
  | gejIsInfinity : CurveJet gejTy Ty.two
  | gejEquiv : CurveJet (.prod gejTy gejTy) Ty.two
  | gejGeEquiv : CurveJet (.prod gejTy geTy) Ty.two
  | gejXEquiv : CurveJet (.prod (.word 8) gejTy) Ty.two
  | gejYIsOdd : CurveJet gejTy Ty.two
  | gejIsOnCurve : CurveJet gejTy Ty.two
  | geIsOnCurve : CurveJet geTy Ty.two
  | decompress : CurveJet pointTy (.sum .unit geTy)
  | scale : CurveJet (.prod (.word 8) gejTy) gejTy
  | generate : CurveJet (.word 8) gejTy
  | swu : CurveJet (.word 8) geTy
  | hashToCurve : CurveJet (.word 8) geTy
  | linearCombination1 : CurveJet (.prod (.prod (.word 8) gejTy) (.word 8)) gejTy
  | linearVerify1 : CurveJet (linearTy geTy) .unit
  | pointVerify1 : CurveJet (linearTy pointTy) .unit
  | bip0340Verify : CurveJet (.prod geTy geTy) .unit
  | checkSigVerify : CurveJet (.prod (.prod (.word 8) geTy) geTy) .unit

namespace CurveJet

open SecpJet (read write)

def field (x : (Ty.word 8).Sem) := feNorm (read x)
def affine (p : geTy.Sem) : Ge := (field p.1, field p.2)
def jacobian (a : gejTy.Sem) : Gej := (affine a.1, field a.2)
def compressed (p : pointTy.Sem) : Point := (CoreJet.toBit p.1, read p.2)
def putGe (p : Ge) : geTy.Sem := (write p.1, write p.2)
def putGej (a : Gej) : gejTy.Sem := (putGe a.1, write a.2)
def optional : Option Ge → (Ty.sum .unit geTy).Sem
  | none => .inl ()
  | some p => .inr (putGe p)
def verify (b : Bool) : Option Unit := if b then some () else none

def eval : {A B : Ty} → CurveJet A B → A.Sem → Option B.Sem
  | _, _, .gejInfinity, _ => some (putGej Secp.gejInfinity)
  | _, _, .gejRescale, (a, c) => some (putGej (Secp.gejRescale (jacobian a) (field c)))
  | _, _, .gejNormalize, a => some (optional (Secp.gejNormalize (jacobian a)))
  | _, _, .gejNegate, a => some (putGej (Secp.gejNegate (jacobian a)))
  | _, _, .geNegate, p => some (putGe (Secp.geNegate (affine p)))
  | _, _, .gejDouble, a => some (putGej (Secp.gejDouble (jacobian a)))
  | _, _, .gejAdd, (a, b) => some (putGej (Secp.gejAdd (jacobian a) (jacobian b)))
  | _, _, .gejGeAddEx, (a, p) =>
    let v := Secp.gejGeAddEx (jacobian a) (affine p)
    some (write v.1, putGej v.2)
  | _, _, .gejGeAdd, (a, p) => some (putGej (Secp.gejGeAdd (jacobian a) (affine p)))
  | _, _, .gejIsInfinity, a => some (CoreJet.ofBit (Secp.gejIsInfinity (jacobian a)))
  | _, _, .gejEquiv, (a, b) => some (CoreJet.ofBit (Secp.gejEquiv (jacobian a) (jacobian b)))
  | _, _, .gejGeEquiv, (a, p) => some (CoreJet.ofBit (Secp.gejGeEquiv (jacobian a) (affine p)))
  | _, _, .gejXEquiv, (x, a) => some (CoreJet.ofBit (Secp.gejXEquiv (field x) (jacobian a)))
  | _, _, .gejYIsOdd, a => some (CoreJet.ofBit (Secp.gejYIsOdd (jacobian a)))
  | _, _, .gejIsOnCurve, a => some (CoreJet.ofBit (Secp.gejIsOnCurve (jacobian a)))
  | _, _, .geIsOnCurve, p => some (CoreJet.ofBit (Secp.geIsOnCurve (affine p)))
  | _, _, .decompress, p => some (optional (Secp.decompress (compressed p)))
  | _, _, .scale, (k, a) => (Secp.scale (read k) (jacobian a)).map putGej
  | _, _, .generate, g => some (putGej (Secp.generate (read g)))
  | _, _, .swu, t => some (putGe (Secp.swu (field t)))
  | _, _, .hashToCurve, k => (Secp.hashToCurve (read k)).map putGe
  | _, _, .linearCombination1, ((k, a), g) =>
    (Secp.linearCombination1 (read k) (jacobian a) (read g)).map putGej
  | _, _, .linearVerify1, (((k, p), g), q) =>
    verify (Secp.linearVerify1 (read k) (affine p) (read g) (affine q))
  | _, _, .pointVerify1, (((k, p), g), q) =>
    verify (Secp.pointVerify1 (read k) (compressed p) (read g) (compressed q))
  | _, _, .bip0340Verify, ((pk, m), (r, s)) =>
    verify (Secp.bip0340Verify (read pk) (read m) (read r) (read s))
  | _, _, .checkSigVerify, ((pk, (l, h)), (r, s)) =>
    verify (Secp.checkSigVerify (read pk) (Secp.be (read l) ++
      Secp.be (read h)) (read r) (read s))

end CurveJet

end Simplicity
