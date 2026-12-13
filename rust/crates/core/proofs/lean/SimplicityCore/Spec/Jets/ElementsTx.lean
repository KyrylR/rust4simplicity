import SimplicityCore.Spec.Jets.Tx

/-! Elements transaction model, confidential assets, issuances, null data, and commitment caches. -/

namespace Simplicity.Elements

open Tx Ctx8 CoreJet

def leafTag := SHA256.bip340Tag "TapLeaf/elements"
def branchTag := SHA256.bip340Tag "TapBranch/elements"
def tweakTag := SHA256.bip340Tag "TapTweak/elements"
def lbtcAsset := Hash256.ofBitVec 0x6d521c38ec1ea15734ae22b7c46064412829c0d0579f0a713d1c04ede979026f

inductive Confidential where
  | absent
  | explicit (value : Hash256)
  | blinded (odd : Bool) (x : Hash256)

inductive Amount where
  | absent
  | explicit (value : BitVec 64)
  | blinded (odd : Bool) (x : Hash256)

def normalize : Amount → Amount
  | .absent => .explicit 0
  | a => a

def isAbsent : Amount → Bool | .absent => true | _ => false
def isBlinded : Amount → Bool | .blinded .. => true | _ => false
def explicitAmount : Amount → Bool | .explicit _ => true | _ => false
def explicitAsset : Confidential → Bool | .explicit _ => true | _ => false
def blindedAsset : Confidential → Bool | .blinded .. => true | _ => false

def proofHash (blinded : Bool) (p : Bytes) := SHA256.hashBytes (if blinded then p else [])

def confBytes (even : BitVec 8) : Confidential → Bytes
  | .absent => [0]
  | .explicit h => 1 :: h.toBytes
  | .blinded odd h => (even ||| BitVec.ofNat 8 odd.toNat) :: h.toBytes

def amountBytes : Amount → Bytes
  | .absent => [0]
  | .explicit n => 1 :: SHA256.u64ToBeBytes n
  | .blinded odd h => confBytes 8 (.blinded odd h)

def valueBytes (a : Confidential) (v : Amount) := confBytes 10 a ++ amountBytes v

abbrev pointTy := Ty.prod (.word 0) (.word 8)
abbrev confTy := Ty.sum pointTy (.word 8)
abbrev amountTy := Ty.sum pointTy (.word 6)
abbrev valueTy := Ty.prod confTy amountTy
abbrev datumTy := Ty.sum (.prod (.word 1) (.word 8)) (.sum (.word 0) (.word 2))

def conf : Confidential → confTy.Sem
  | .absent => .inl (ofBit false, ofHash256 .zero)
  | .explicit h => .inr (ofHash256 h)
  | .blinded b h => .inl (ofBit b, ofHash256 h)

def nonce : Confidential → (opt confTy).Sem
  | .absent => .inl ()
  | a => .inr (conf a)

def amount : Amount → amountTy.Sem
  | .absent => .inr (BitWidth.w64.write 0)
  | .explicit n => .inr (BitWidth.w64.write n)
  | .blinded b h => .inl (ofBit b, ofHash256 h)

def readConf : confTy.Sem → Confidential
  | .inl (b, h) => .blinded (toBit b) (toHash256 h)
  | .inr h => .explicit (toHash256 h)

def readAmount : amountTy.Sem → Amount
  | .inl (b, h) => .blinded (toBit b) (toHash256 h)
  | .inr n => .explicit (BitWidth.w64.read n)

def readNonce : (opt confTy).Sem → Confidential
  | .inl _ => .absent
  | .inr a => readConf a

/-- Hash the little-endian outpoint twice, then apply one unpadded compression for the entropy.
The first byte of the right half selects the identifier kind. -/
def calculateIssuanceEntropy (txid : Hash256) (vout : BitVec 32) (contract : Hash256) :=
  let h := ctx8Finalize (ctx8AppendBytes ctx8Init (txid.toBytes ++ (Hash256.wordToBytes vout).reverse))
  SHA256.compress2x32 SHA256.iv (SHA256.hashBytes h.toBytes) contract

def identifier (entropy : Hash256) (kind : BitVec 8) :=
  SHA256.compress2x32 SHA256.iv entropy ⟨kind ++ (0 : BitVec 24), 0, 0, 0, 0, 0, 0, 0⟩

structure RawIssuance where
  nonce : Hash256
  field : Hash256
  asset : Amount
  keys : Amount
  assetProof : Bytes
  tokenProof : Bytes

structure Issuance where
  present : Bool
  reissue : Bool
  nonce : Hash256
  field : Hash256
  entropy : Hash256
  assetId : Hash256
  tokenId : Hash256
  asset : Amount
  token : Amount
  assetProof : Hash256
  tokenProof : Hash256

def issuanceFields (b : BaseInput) (present reissue : Bool) (field : Hash256) (asset keys : Amount) :
    Hash256 × Amount × Hash256 × Hash256 :=
  if present then
    let e := if reissue then field else calculateIssuanceEntropy b.prevTxid b.vout field
    (e, if reissue then .explicit 0 else normalize keys, identifier e 0,
      identifier e (if isBlinded asset then 2 else 1))
  else (.zero, .explicit 0, .zero, .zero)

def issuance (b : BaseInput) (r : RawIssuance) : Issuance :=
  let present := !isAbsent r.asset || !isAbsent r.keys
  let reissue := present && decide (r.nonce ≠ .zero)
  let asset := normalize r.asset
  let (entropy, token, assetId, tokenId) := issuanceFields b present reissue r.field asset r.keys
  ⟨present, reissue, r.nonce, r.field, entropy, assetId, tokenId, asset, token,
    proofHash (isBlinded asset) r.assetProof, proofHash (isBlinded token) r.tokenProof⟩

structure Input where
  base : BaseInput
  pegin : Option Hash256
  asset : Confidential
  amount : Amount
  issuance : Issuance

def prepareInput (b : BaseInput) (p : Option Hash256) (a : Confidential) (v : Amount) (r : RawIssuance) :
    Input := ⟨b, p, a, normalize v, issuance b r⟩

structure Datum where
  code : BitVec 8
  hash : Hash256

def twoBits (n : BitVec 8) : (Ty.word 1).Sem := (ofBit (n.getLsbD 1), ofBit (n.getLsbD 0))

def datumValue (d : Datum) : datumTy.Sem :=
  if d.code < 0x4f then .inl (twoBits d.code, ofHash256 d.hash)
  else if d.code < 0x51 then .inr (.inl (ofBit (decide (d.code = 0x50))))
  else
    let n := d.code - 0x51
    .inr (.inr (twoBits (n >>> 2), twoBits n))

def datum (op : BitVec 8) (payload : Bytes) : Datum :=
  if op ≥ 0x4f then ⟨op, .zero⟩
  else ⟨if op < 0x4c then 0 else op - 0x4b, SHA256.hashBytes payload⟩

/-- PUSHDATA1, PUSHDATA2 and PUSHDATA4 encode lengths in little-endian order.
Numeric opcodes consume no payload. -/
def pushLength (s : Bytes) (p : Nat) (op : BitVec 8) : Option (Nat × Nat) := do
  if op < 0x4c then return (p, op.toNat)
  if op > 0x60 then none else
  if op ≥ 0x4f then return (p, 0)

  let a ← s[p]?
  if op < 0x4d then return (p + 1, a.toNat)

  let b ← s[p + 1]?
  let n := a.toNat ||| (b.toNat <<< 8)
  if op ≠ 0x4e then return (p + 2, n)

  let c ← s[p + 2]?
  let d ← s[p + 3]?
  return (p + 4, n ||| (c.toNat <<< 16) ||| (d.toNat <<< 24))

def parseDatum (s : Bytes) (p : Nat) : Option (Datum × Nat) := do
  let op ← s[p]?
  let (start, n) ← pushLength s (p + 1) op
  if start ≤ s.length ∧ n ≤ s.length - start then
    some (datum op ((s.drop start).take n), start + n)
  else none

def parseData (s : Bytes) : Nat → Nat → Option (List Datum)
  | 0, _ => some []
  | k + 1, p => if p ≥ s.length then some [] else do
    let (d, q) ← parseDatum s p
    return d :: (← parseData s k q)

def nullData (s : Bytes) : Option (List Datum) :=
  if s[0]? = some 0x6a then parseData s s.length 1 else none

structure Output where
  asset : Confidential
  amount : Amount
  nonce : Confidential
  script : Hash256
  empty : Bool
  rawFee : Bool
  rangeProof : Hash256
  surjection : Hash256
  data : Option (List Datum)

/-- Fee membership is decided before normalizing a missing amount to zero. -/
def prepareOutput (a : Confidential) (v : Amount) (n : Confidential) (s range surj : Bytes) : Output :=
  ⟨a, normalize v, n, SHA256.hashBytes s, s.isEmpty, s.isEmpty && explicitAsset a && explicitAmount v,
    proofHash (isBlinded v) range, proofHash (blindedAsset a) surj, nullData s⟩

def isFee (o : Output) := o.empty && explicitAsset o.asset && explicitAmount o.amount

abbrev Fee := Hash256 × BitVec 64

def feeRow (o : Output) : Fee :=
  match o.asset, o.amount with
  | .explicit h, .explicit n => (h, n)
  | _, _ => (.zero, 0)

def feeRows (os : List Output) := (os.filter (·.rawFee)).map feeRow

def totalFee (os : List Output) (key : Hash256) :=
  ((feeRows os).map fun f => if f.1 = key then f.2 else 0).sum

/-- The live fee table has exactly one entry per raw asset, even for a zero total. -/
def FeeTable (os : List Output) (fs : List Fee) : Prop :=
  fs.Pairwise (fun a b => lexLess a.1.toBytes b.1.toBytes = true) ∧
  (∀ k, k ∈ fs.map Prod.fst ↔ k ∈ (feeRows os).map Prod.fst) ∧
  ∀ f ∈ fs, f.2 = totalFee os f.1

structure Transaction where
  header : Header
  inputs : List Input
  outputs : List Output

def pointBytes (i : Input) := optBytes i.pegin ++ outpointBytes i.base.prevTxid i.base.vout

def issued (present : Bool) (id : Hash256) (a : Amount) : Bytes :=
  if present then valueBytes (.explicit id) a else [0, 0]

def assetBytes (x : Issuance) := issued x.present x.assetId x.asset
def tokenBytes (x : Issuance) := issued x.present x.tokenId x.token
def proofs (x : Issuance) := x.assetProof.toBytes ++ x.tokenProof.toBytes
def blinding (x : Issuance) : Bytes :=
  BitVec.ofNat 8 x.present.toNat :: (if x.present then x.nonce.toBytes ++ x.field.toBytes else [])

def digest (bs : Bytes) := ctx8Finalize (ctx8AppendBytes ctx8Init bs)
def inputHash (i : Input) :=
  digest (pointBytes i ++ Hash256.wordToBytes i.base.sequence ++ optBytes i.base.annex)
def inputUtxoHash (i : Input) := digest (valueBytes i.asset i.amount ++ i.base.spentScriptHash.toBytes)
def issuanceHash (x : Issuance) := digest (assetBytes x ++ tokenBytes x ++ proofs x ++ blinding x)
def outputHash (o : Output) :=
  digest (valueBytes o.asset o.amount ++ confBytes 2 o.nonce ++ o.script.toBytes ++ o.rangeProof.toBytes)
def four (a b c d : Hash256) := digest (a.toBytes ++ b.toBytes ++ c.toBytes ++ d.toBytes)

/-- Historical BrokenDoNotUse jets take maxima over every enabled input. -/
def relativeStep (v : BitVec 32) (duration : Bool) (acc : BitVec 32) (i : Input) :=
  let s := i.base.sequence
  if v ≥ 2 ∧ s < 0x80000000 ∧ (s &&& 0x00400000 != 0) = duration then
    if s &&& 0xffff > acc then s &&& 0xffff else acc
  else acc

structure Inputs where
  outpoints : Hash256
  sequences : Hash256
  annexes : Hash256
  scriptSigs : Hash256
  amounts : Hash256
  scripts : Hash256
  isFinal : Bool
  distance : BitVec 32
  duration : BitVec 32

structure Issuances where
  assets : Hash256
  tokens : Hash256
  proofs : Hash256
  blinding : Hash256

structure Outputs where
  amounts : Hash256
  nonces : Hash256
  scripts : Hash256
  ranges : Hash256
  surjections : Hash256

def hashInputs (xs : List Input) (v : BitVec 32) : Inputs :=
  ⟨hashRows pointBytes xs, hashRows (fun i => Hash256.wordToBytes i.base.sequence) xs,
   hashRows (fun i => optBytes i.base.annex) xs, hashRows (fun i => i.base.scriptSigHash.toBytes) xs,
   hashRows (fun i => valueBytes i.asset i.amount) xs, hashRows (fun i => i.base.spentScriptHash.toBytes) xs,
   xs.all (·.base.sequence == 0xffffffff), xs.foldl (relativeStep v false) 0, xs.foldl (relativeStep v true) 0⟩

def hashIssuances (xs : List Input) : Issuances :=
  ⟨hashRows (fun i => assetBytes i.issuance) xs, hashRows (fun i => tokenBytes i.issuance) xs,
   hashRows (fun i => proofs i.issuance) xs, hashRows (fun i => blinding i.issuance) xs⟩

def hashOutputs (xs : List Output) : Outputs :=
  ⟨hashRows (fun o => valueBytes o.asset o.amount) xs, hashRows (fun o => confBytes 2 o.nonce) xs,
   hashRows (fun o => o.script.toBytes) xs, hashRows (fun o => o.rangeProof.toBytes) xs,
   hashRows (fun o => o.surjection.toBytes) xs⟩

structure Cache where
  tx : Transaction
  inputs : Inputs
  issuances : Issuances
  outputs : Outputs
  inputsHash : Hash256
  inputUtxosHash : Hash256
  issuancesHash : Hash256
  outputsHash : Hash256
  txHash : Hash256

def txHash (h : Header) (ins outs iss surj utxos : Hash256) :=
  digest (Hash256.wordToBytes h.version ++ Hash256.wordToBytes h.lockTime ++
    ins.toBytes ++ outs.toBytes ++ iss.toBytes ++ surj.toBytes ++ utxos.toBytes)

def prepareCache (tx : Transaction) : Cache :=
  let inputs := hashInputs tx.inputs tx.header.version
  let issuances := hashIssuances tx.inputs
  let outputs := hashOutputs tx.outputs

  let ins := triple inputs.outpoints inputs.sequences inputs.annexes
  let utxos := pair inputs.amounts inputs.scripts
  let iss := four issuances.assets issuances.tokens issuances.proofs issuances.blinding
  let outs := four outputs.amounts outputs.nonces outputs.scripts outputs.ranges

  ⟨tx, inputs, issuances, outputs, ins, utxos, iss, outs,
    txHash tx.header ins outs iss outputs.surjections utxos⟩

structure Run where
  cache : Cache
  tap : TapView
  tapCache : TapCache
  ix : BitVec 32
  genesis : Hash256
  sigAllHash : Hash256

def sigAllHash (genesis tx tap : Hash256) (ix : BitVec 32) :=
  digest (genesis.toBytes ++ genesis.toBytes ++ tx.toBytes ++ tap.toBytes ++ Hash256.wordToBytes ix)

def run (c : Cache) (t : TapView) (g : Hash256) (ix : BitVec 32) : Run :=
  let tc := computeTapCache leafTag t
  ⟨c, t, tc, ix, g, sigAllHash g c.txHash tc.tapEnvHash ix⟩

def current (r : Run) := r.cache.tx.inputs[r.ix.toNat]?

end Simplicity.Elements
