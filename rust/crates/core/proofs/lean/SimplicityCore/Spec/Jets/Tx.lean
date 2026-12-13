import SimplicityCore.Spec.Jets.Core

/-! Transaction commitments use wire-order hashes and big-endian integers.
Taproot starts from a SHA-256 midstate after two copies of the tag digest. -/

namespace Simplicity.Tx

open Ctx8

structure Header where
  version : BitVec 32
  lockTime : BitVec 32
  txid : Hash256

structure BaseInput where
  prevTxid : Hash256
  vout : BitVec 32
  sequence : BitVec 32
  scriptSigHash : Hash256
  annex : Option Hash256
  spentScriptHash : Hash256

structure TapView where
  leafVersion : BitVec 8
  internalKey : Hash256
  scriptCmr : Hash256
  path : List Hash256

structure TapCache where
  tapleafHash : Hash256
  tappathHash : Hash256
  tapEnvHash : Hash256

def ctx8AppendBytes (s : Ctx8State) (xs : Bytes) := xs.foldl Ctx8State.push s

def hashRows {α : Type} (f : α → Bytes) (rows : List α) :=
  ctx8Finalize (ctx8AppendBytes ctx8Init (rows.flatMap f))

def optBytes : Option Hash256 → Bytes
  | none => [0]
  | some h => 1 :: h.toBytes

def outpointBytes (h : Hash256) (n : BitVec 32) := h.toBytes ++ Hash256.wordToBytes n

def extend (x : ctx8Ty.Sem) (xs : Bytes) :=
  ((ctx8Decode x).bind fun s => ctx8Add s xs).map ctx8Encode

def annexHash (x : ctx8Ty.Sem) (h : Option Hash256) := extend x (optBytes h)
def outpointHash (x : ctx8Ty.Sem) (h : Hash256) (n : BitVec 32) :=
  extend x (outpointBytes h n)

private def pairState (a b : Hash256) : Ctx8State :=
  ⟨SHA256.compress2x32 SHA256.iv a b, [], 64⟩

def pair (a b : Hash256) := ctx8Finalize (pairState a b)

def triple (a b c : Hash256) :=
  ctx8Finalize (ctx8AppendBytes (pairState a b) c.toBytes)

def taggedHash (tag a b : Hash256) :=
  ctx8Finalize ⟨SHA256.compress2x32 tag a b, [], 128⟩

def tapleafHash (tag : Hash256) (version : BitVec 8) (cmr : Hash256) :=
  ctx8Finalize (ctx8AppendBytes ⟨tag, [], 64⟩ (version :: 32 :: cmr.toBytes))

def tappathHash (path : List Hash256) := hashRows Hash256.toBytes path
def tapEnvHash (leaf path key : Hash256) := triple leaf path key

def computeTapCache (tag : Hash256) (t : TapView) : TapCache :=
  let leaf := tapleafHash tag t.leafVersion t.scriptCmr
  let path := tappathHash t.path
  ⟨leaf, path, tapEnvHash leaf path t.internalKey⟩

def buildTapleafSimplicity (tag : Hash256) := tapleafHash tag 0xbe

def lexLess : Bytes → Bytes → Bool
  | [], _ :: _ => true
  | x :: xs, y :: ys => if x = y then lexLess xs ys else decide (x < y)
  | _, _ => false

def buildTapbranch (tag a b : Hash256) :=
  if lexLess a.toBytes b.toBytes then taggedHash tag a b else taggedHash tag b a

/-- Tweak an x-only public key.
Reject noncanonical inputs, failed even lifts and the point at infinity. -/
def tweakAdd (key tweak : Hash256) : Option Hash256 := do
  let x := key.toBitVec.toNat
  let t := tweak.toBitVec.toNat
  guard (x == feNorm x && t == scNorm t)

  let p ← Secp.liftX false x
  let q ← Secp.gejNormalize (Secp.ecmult 1 (p, 1) t)
  return Hash256.ofBitVec (BitVec.ofNat 256 q.1)

def buildTaptweak (tag key root : Hash256) := tweakAdd key (taggedHash tag key root)

def txLockHeight (lock : BitVec 32) (isFinal : Bool) : BitVec 32 :=
  if !isFinal && lock < 500_000_000 then lock else 0

def txLockTime (lock : BitVec 32) (isFinal : Bool) : BitVec 32 :=
  if !isFinal && lock ≥ 500_000_000 then lock else 0

def checkLock (x limit : BitVec 32) : Option Unit := if x ≤ limit then some () else none
def checkLockHeight (x lock : BitVec 32) (isFinal : Bool) := checkLock x (txLockHeight lock isFinal)
def checkLockTime (x lock : BitVec 32) (isFinal : Bool) := checkLock x (txLockTime lock isFinal)

abbrev opt (t : Ty) := Ty.sum .unit t
abbrev outpointTy := Ty.prod (.word 8) (.word 5)

def optional {α : Type} {B : Ty} (f : α → B.Sem) : Option α → (opt B).Sem
  | none => .inl ()
  | some x => .inr (f x)

def readOptHash : (opt (.word 8)).Sem → Option Hash256
  | .inl _ => none
  | .inr h => some (CoreJet.toHash256 h)

def outpoint (b : BaseInput) : outpointTy.Sem :=
  (CoreJet.ofHash256 b.prevTxid, CoreJet.ofU32 b.vout)

end Simplicity.Tx
