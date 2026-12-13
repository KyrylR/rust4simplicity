import SimplicityCore.Spec.Jets.Tx
import SimplicityCore.Spec.Codec

namespace Simplicity

open Tx

structure BitcoinInput where
  base : BaseInput
  value : BitVec 64

structure BitcoinOutput where
  value : BitVec 64
  scriptHash : Hash256

structure BitcoinTx where
  header : Header
  inputs : List BitcoinInput
  outputs : List BitcoinOutput

structure BitcoinCache where
  tx : BitcoinTx
  inputOutpointsHash : Hash256
  inputSequencesHash : Hash256
  inputAnnexesHash : Hash256
  inputScriptSigsHash : Hash256
  inputScriptsHash : Hash256
  inputValuesHash : Hash256
  inputsHash : Hash256
  inputUtxosHash : Hash256
  outputScriptsHash : Hash256
  outputValuesHash : Hash256
  outputsHash : Hash256
  txHash : Hash256
  totalInputValue : BitVec 64
  totalOutputValue : BitVec 64
  fee : BitVec 64
  txIsFinal : Bool

structure BitcoinRun where
  cache : BitcoinCache
  tap : TapView
  tapCache : TapCache
  ix : BitVec 32
  sigAllHash : Hash256

namespace Bitcoin

def leafTag := SHA256.bip340Tag "TapLeaf"
def branchTag := SHA256.bip340Tag "TapBranch"
def tweakTag := SHA256.bip340Tag "TapTweak"

def inputHash (b : BaseInput) := ctx8Finalize (ctx8AppendBytes ctx8Init
  (outpointBytes b.prevTxid b.vout ++ Hash256.wordToBytes b.sequence ++ optBytes b.annex))

def outputHash (value : BitVec 64) (script : Hash256) :=
  ctx8Finalize (ctx8AppendBytes ctx8Init (SHA256.u64ToBeBytes value ++ script.toBytes))

def txHash (h : Header) (inputs outputs utxos : Hash256) :=
  ctx8Finalize (ctx8AppendBytes ctx8Init (Hash256.wordToBytes h.version ++
    Hash256.wordToBytes h.lockTime ++ inputs.toBytes ++ outputs.toBytes ++ utxos.toBytes))

def sigAllHash (tx tap : Hash256) (ix : BitVec 32) :=
  ctx8Finalize (ctx8AppendBytes ctx8Init (tx.toBytes ++ tap.toBytes ++ Hash256.wordToBytes ix))

/-- All amount arithmetic is modulo 2^64. Script signatures have a separate
commitment and do not enter the aggregate inputs hash. -/
def prepareCache (tx : BitcoinTx) : BitcoinCache :=
  let points := hashRows (fun i : BitcoinInput => outpointBytes i.base.prevTxid i.base.vout) tx.inputs
  let seqs := hashRows (fun i : BitcoinInput => Hash256.wordToBytes i.base.sequence) tx.inputs
  let annexes := hashRows (fun i : BitcoinInput => optBytes i.base.annex) tx.inputs
  let sigs := hashRows (fun i : BitcoinInput => i.base.scriptSigHash.toBytes) tx.inputs
  let scripts := hashRows (fun i : BitcoinInput => i.base.spentScriptHash.toBytes) tx.inputs
  let values := hashRows (fun i : BitcoinInput => SHA256.u64ToBeBytes i.value) tx.inputs
  let ins := triple points seqs annexes
  let utxos := pair values scripts
  let os := hashRows (fun o : BitcoinOutput => o.scriptHash.toBytes) tx.outputs
  let ov := hashRows (fun o : BitcoinOutput => SHA256.u64ToBeBytes o.value) tx.outputs
  let outs := pair ov os
  let ti := tx.inputs.foldl (fun acc i => acc + i.value) (0 : BitVec 64)
  let to := tx.outputs.foldl (fun acc o => acc + o.value) (0 : BitVec 64)
  ⟨tx, points, seqs, annexes, sigs, scripts, values, ins, utxos, os, ov, outs,
    txHash tx.header ins outs utxos, ti, to, ti - to, tx.inputs.all (·.base.sequence == 0xffffffff)⟩

def run (cache : BitcoinCache) (tap : TapView) (ix : BitVec 32) : BitcoinRun :=
  let tc := computeTapCache leafTag tap
  ⟨cache, tap, tc, ix, sigAllHash cache.txHash tc.tapEnvHash ix⟩

def valid (tx : BitcoinTx) (tap : TapView) (ix : BitVec 32) :=
  ix.toNat < tx.inputs.length ∧ tx.inputs.length < 2^32 ∧ tx.outputs.length < 2^32 ∧ tap.path.length ≤ 128

def relative (version seq : BitVec 32) (duration : Bool) : BitVec 32 :=
  if version ≥ 2 && seq < 0x80000000 && ((seq &&& 0x00400000 != 0) == duration)
  then seq &&& 0xffff else 0

def current (r : BitcoinRun) := r.cache.tx.inputs[r.ix.toNat]?

def relativeLock (r : BitcoinRun) (row : BitcoinInput) :=
  relative r.cache.tx.header.version row.base.sequence

end Bitcoin

open Bitcoin CoreJet

inductive BitcoinJet : Ty → Ty → Type where
  | core {A B} (j : CoreJet A B) : BitcoinJet A B
  | sigAllHash : BitcoinJet .unit (.word 8)
  | txHash : BitcoinJet .unit (.word 8)
  | tapEnvHash : BitcoinJet .unit (.word 8)
  | outputsHash : BitcoinJet .unit (.word 8)
  | inputsHash : BitcoinJet .unit (.word 8)
  | inputUtxosHash : BitcoinJet .unit (.word 8)
  | outputHash : BitcoinJet (.word 5) (opt (.word 8))
  | outputValuesHash : BitcoinJet .unit (.word 8)
  | outputScriptsHash : BitcoinJet .unit (.word 8)
  | inputHash : BitcoinJet (.word 5) (opt (.word 8))
  | inputOutpointsHash : BitcoinJet .unit (.word 8)
  | inputSequencesHash : BitcoinJet .unit (.word 8)
  | inputAnnexesHash : BitcoinJet .unit (.word 8)
  | inputScriptSigsHash : BitcoinJet .unit (.word 8)
  | inputUtxoHash : BitcoinJet (.word 5) (opt (.word 8))
  | inputValuesHash : BitcoinJet .unit (.word 8)
  | inputScriptsHash : BitcoinJet .unit (.word 8)
  | tapleafHash : BitcoinJet .unit (.word 8)
  | tappathHash : BitcoinJet .unit (.word 8)
  | outpointHash : BitcoinJet (.prod ctx8Ty outpointTy) ctx8Ty
  | annexHash : BitcoinJet (.prod ctx8Ty (opt (.word 8))) ctx8Ty
  | buildTapleafSimplicity : BitcoinJet (.word 8) (.word 8)
  | buildTapbranch : BitcoinJet (.word 9) (.word 8)
  | buildTaptweak : BitcoinJet (.word 9) (.word 8)
  | checkLockHeight : BitcoinJet (.word 5) .unit
  | checkLockTime : BitcoinJet (.word 5) .unit
  | checkLockDistance : BitcoinJet (.word 4) .unit
  | checkLockDuration : BitcoinJet (.word 4) .unit
  | txLockHeight : BitcoinJet .unit (.word 5)
  | txLockTime : BitcoinJet .unit (.word 5)
  | txLockDistance : BitcoinJet .unit (.word 4)
  | txLockDuration : BitcoinJet .unit (.word 4)
  | txIsFinal : BitcoinJet .unit (.word 0)
  | scriptCmr : BitcoinJet .unit (.word 8)
  | internalKey : BitcoinJet .unit (.word 8)
  | currentIndex : BitcoinJet .unit (.word 5)
  | numInputs : BitcoinJet .unit (.word 5)
  | numOutputs : BitcoinJet .unit (.word 5)
  | lockTime : BitcoinJet .unit (.word 5)
  | fee : BitcoinJet .unit (.word 6)
  | outputValue : BitcoinJet (.word 5) (opt (.word 6))
  | outputScriptHash : BitcoinJet (.word 5) (opt (.word 8))
  | totalOutputValue : BitcoinJet .unit (.word 6)
  | currentPrevOutpoint : BitcoinJet .unit outpointTy
  | currentValue : BitcoinJet .unit (.word 6)
  | currentScriptHash : BitcoinJet .unit (.word 8)
  | currentSequence : BitcoinJet .unit (.word 5)
  | currentAnnexHash : BitcoinJet .unit (opt (.word 8))
  | currentScriptSigHash : BitcoinJet .unit (.word 8)
  | inputPrevOutpoint : BitcoinJet (.word 5) (opt outpointTy)
  | inputValue : BitcoinJet (.word 5) (opt (.word 6))
  | inputScriptHash : BitcoinJet (.word 5) (opt (.word 8))
  | inputSequence : BitcoinJet (.word 5) (opt (.word 5))
  | inputAnnexHash : BitcoinJet (.word 5) (opt (opt (.word 8)))
  | inputScriptSigHash : BitcoinJet (.word 5) (opt (.word 8))
  | totalInputValue : BitcoinJet .unit (.word 6)
  | tapleafVersion : BitcoinJet .unit (.word 3)
  | tappath : BitcoinJet (.word 3) (opt (.word 8))
  | version : BitcoinJet .unit (.word 5)
  | transactionId : BitcoinJet .unit (.word 8)

namespace BitcoinJet

def count := 428

def id {A B} (j : BitcoinJet A B) : Nat :=
  match j with
  | .core op => op.id
  | _ => 367 + j.ctorIdx

theorem id_lt {A B} (j : BitcoinJet A B) : j.id < count := by
  cases j with
  | core op =>
    have h := op.id_lt
    unfold CoreJet.count at h
    change op.id < 428
    omega
  | _ => decide

structure Entry where
  {src tgt : Ty}
  jet : BitcoinJet src tgt
  cost : Nat
  root : BitVec 256

/-- Bitcoin switch order, starting at ID 368. Each constructor fixes its arrow. -/
def extensions : List Entry := [
  ⟨.sigAllHash, 120, 0x0978b9e50b9e8e098b27f2b8b59de54f62ba7c1333df3bed221e26626805bc55⟩,
  ⟨.txHash, 119, 0x54e53c9993abd55d1f8523d2bb217b32e6fe861f84c986b7ee8bdc688106874a⟩,
  ⟨.tapEnvHash, 120, 0x19d9944c4d457c70babc45cccbd573b39a51d0c99115b412783b490082fd0e58⟩,
  ⟨.outputsHash, 117, 0xf2eb6d0f018e6f15e35baa82e57e14fe343796f2196826bed7c7875598d6641d⟩,
  ⟨.inputsHash, 122, 0xabbfe1c7d115c4191f504839f98c3f20422b84e7fa14da1402896c4d98bfa8d8⟩,
  ⟨.inputUtxosHash, 122, 0xd6f90cd104e1a5c61a4b5000ad9aba8d43004bf943df325fa636d1a22beca0cb⟩,
  ⟨.outputHash, 822, 0x91211fc6011a649300c6bee94fdd48a97fa2a9b6f284be015d462d17de664ac3⟩,
  ⟨.outputValuesHash, 119, 0x228993790057066f2016971df55e6f67d252efb6daabd0fc566a8d2156efbbfc⟩,
  ⟨.outputScriptsHash, 123, 0xff20bc4365e71707571c6e1738e1ed326f7c351de13022aea3d6406b8aee8e3b⟩,
  ⟨.inputHash, 832, 0x3ad22231d6b9dff6a0b4dbcff044e11c082e04684e73ce95c205e0c4496e5eca⟩,
  ⟨.inputOutpointsHash, 126, 0x1759c6f470b9aba62a31791ea01056e3608bdf22f5dd43bf7db00ea5823f7cce⟩,
  ⟨.inputSequencesHash, 125, 0x55973d644345747281377364bad2a80b758f456660c18de5c01a3882071d50e8⟩,
  ⟨.inputAnnexesHash, 124, 0x89b6027044141f2065b6f236cfcc13b968485e00746b7859286903c68c7f880d⟩,
  ⟨.inputScriptSigsHash, 127, 0xe729c5f58a9389081a5ca845f76cb980f08599ceb3c7d7eae1145b53a60ae3d5⟩,
  ⟨.inputUtxoHash, 824, 0x931e4e95e0a64760276e91b5dc746780d0697d0af5aaf5bbc81dbeb398596abb⟩,
  ⟨.inputValuesHash, 126, 0x29839ead0eb03fe46542e36d71e9e6afdf969301533d74ee099b1266a250552c⟩,
  ⟨.inputScriptsHash, 129, 0xf177671d60960e463a9a8f7e1f5213aaba9122d2db75fe91f8f1cf91be001907⟩,
  ⟨.tapleafHash, 116, 0x0c0716fe5d978ea8e0c75adc8210d660062e3da06f1a6661317927d3b84b5073⟩,
  ⟨.tappathHash, 123, 0x0211546d0778e787141ece65df6cd1db31388fc1421968c8cfd8d75926db47b3⟩,
  ⟨.outpointHash, 1788, 0x3a1ae90e167fb40d6e13b451ad67410d8dd991c87d6a4a59cc76c63f3b9e5e56⟩,
  ⟨.annexHash, 1491, 0x51fa1913a62973484a700af3ff932694d3890ae0ad87a455daf4906f224a48d5⟩,
  ⟨.buildTapleafSimplicity, 1927, 0x22411909984147de8f5a0428358b4716db087664a728560852b0e616ebc62d30⟩,
  ⟨.buildTapbranch, 2554, 0xef8e92919b2608ea6b5bcdd39c5178e546249553914b0f8d33735d2886e1a5e8⟩,
  ⟨.buildTaptweak, 77780, 0xf192db1706608def165dbdda72a38c8882cb36c6da47070d8a5f5896fbda8434⟩,
  ⟨.checkLockHeight, 108, 0xb90f151f45b4eb37210621f9700a36c8c504bee067771163a8b83a7718e6686a⟩,
  ⟨.checkLockTime, 123, 0xa451ebb225d6b133a5e635397800d487b3968b0de55c96eb82f290ecff9c2590⟩,
  ⟨.checkLockDistance, 84, 0x38fdf7dd28538670fb34c1bfe72f17e2ca5784f87fed88eab584792b3974bd18⟩,
  ⟨.checkLockDuration, 78, 0x775038326eae25c7209b244306eaa9f9204c7ece2dd63b452e10017fa4ea53cf⟩,
  ⟨.txLockHeight, 72, 0x449f61df1a7bad8d9e0a966714227e571007f93c517b805d616510e8ff62172b⟩,
  ⟨.txLockTime, 72, 0x31df363f17b2cfc97a1f9372c14a325864d7cb13aa8d5215fb253d3310917762⟩,
  ⟨.txLockDistance, 72, 0xb6fbaac210a306be8b58d0d7b1563f622336d2aeb56c393d276445a9a22cc4a7⟩,
  ⟨.txLockDuration, 66, 0x53572818e7e5b98f968c9da7df5090d9826f9bcf84b636395eea321b6909ece9⟩,
  ⟨.txIsFinal, 62, 0x7b0e4f4ca8e5af61a1d3454e11ef9ab6887061211c0090eba9553da2e45d8473⟩,
  ⟨.scriptCmr, 122, 0xa8a4a62210b5e4950e2534247c7411d1c8ff22865b5456bbb21638e914f5e528⟩,
  ⟨.internalKey, 124, 0x374836992810022f88e0145bcad77f4a8491fa8083cb51c301fcf7a13478c2cc⟩,
  ⟨.currentIndex, 66, 0x0e8c964c2f2b3490362f3bbc7483dea37fda810b69314ff664fea0e32708ec8f⟩,
  ⟨.numInputs, 74, 0x5c5ac4ff6da56cb372b232666e8334b9e2cfb0dcb418f161bff149e84ec92c3e⟩,
  ⟨.numOutputs, 68, 0x98a1cca705dfcfafd3a69e9adc05ba47e1fefa6a29f342862048e4968648c3d7⟩,
  ⟨.lockTime, 66, 0x9ae0acc37bc2044779b07c3d4602a5fde8bc33f879f66b739b10f01aeb1154ec⟩,
  ⟨.fee, 65, 0xfb9ca93981673d1d23aed24d612c1f5dc7cd49f86d348e67a15bc4a7130ae185⟩,
  ⟨.outputValue, 82, 0x933643b6c5a6220abbca6f3509feff6d13efa6c9fae95924575364f2b164d2bc⟩,
  ⟨.outputScriptHash, 135, 0xbdfdb231f4f1a62c9d7b03931e7f19a4546af234754cbf70059fdd42bbbc4126⟩,
  ⟨.totalOutputValue, 71, 0xba032f3e62f8fcb04b0429a253b5ec57e4c87ae2e951e145d7650e7f0c63e555⟩,
  ⟨.currentPrevOutpoint, 130, 0x6443391b344086846d5a17a62e3e06282ad6962c4dfced2f6a83d0dfbf6a5c54⟩,
  ⟨.currentValue, 85, 0x91b96e829e3b4972b0cb091a0a904ba411338abfc08da786d5a84f049b5ba3b8⟩,
  ⟨.currentScriptHash, 127, 0x23498dd6645ed138b344937cf654aaffa627f85a47caa68954f13f4c6a4dc772⟩,
  ⟨.currentSequence, 66, 0xc49f76ac79f8f15c409ba815c16edcb8d11e9a07565c8e09b63e7fdf3103009f⟩,
  ⟨.currentAnnexHash, 74, 0xced9022edc69241fe70749a7f5d489c3135ee8c96fe64c4464401f9851d7a17d⟩,
  ⟨.currentScriptSigHash, 126, 0x34a3c55d147374d8f3a1761bbab286968455404c2ca03f69393f6339d0f58b59⟩,
  ⟨.inputPrevOutpoint, 140, 0x5d17124209ee052124e55238e0b6a6fe85a48688c1e15e6181de94f78db04018⟩,
  ⟨.inputValue, 81, 0x7d3c3f955b2cf0d0d1280a1bb120469292d1329c83a9c2ff7e7e1eb3f69783a3⟩,
  ⟨.inputScriptHash, 143, 0x0562412f021da4819b019c8cd887d530492b9f942c4ebf21ae39ed32330d7cfe⟩,
  ⟨.inputSequence, 78, 0x5dd17fe1550f48f7baed4d068008d4a1ff98cbebe2541c5dc77ac53ad83fa779⟩,
  ⟨.inputAnnexHash, 77, 0x945b147e5f0edb832d62348caeeac22456eee94465376dbf596b9d62985b01b6⟩,
  ⟨.inputScriptSigHash, 137, 0x1c7efb37cbc4b996d9b8c61708e66573ce87c1f0aa0522d065ba9025056e3f80⟩,
  ⟨.totalInputValue, 69, 0x81287a1589ddc2179926b7065e9b2677b7fb099b95f947a7dd590cdd4ccf4a56⟩,
  ⟨.tapleafVersion, 66, 0xe2ecb1cb0ed4ed93483545fd8a62f8aa10175349ffcc5ad3de7f3484ea1f103f⟩,
  ⟨.tappath, 76, 0x99e8211e8c1be6d9ca98d3d43d9142567e06a84022393303fab0b57d394074e8⟩,
  ⟨.version, 78, 0x8373586400b6790b46ab0410523cf01eb74d10faf48a3acc86c4c51d06a52c49⟩,
  ⟨.transactionId, 122, 0x5c49ea986b328be2a4e0b315b6b3fef23c1f6856bbc3b056c99cf59fbd546e65⟩]

private def extensionEntry (i : Nat) (h : i < count) : Entry :=
  extensions[i - 368]'(by
    change i - 368 < 60
    unfold count at h
    omega)

def entry (i : Nat) (h : i < count) : Entry :=
  match Nat.decLt i CoreJet.count with
  | .isTrue hi =>
    let e := CoreJet.entry i hi
    ⟨.core e.jet, e.cost, e.root⟩
  | .isFalse _ => extensionEntry i h

theorem entry_id (i : Nat) (h : i < count) : (entry i h).jet.id = i := by
  unfold entry
  cases Nat.decLt i CoreJet.count with
  | isTrue hi => exact CoreJet.entry_id i hi
  | isFalse he =>
    have all : ∀ k : Fin 60, (extensions[k.val]'k.isLt).jet.id = k.val + 368 := by decide +kernel
    have hi : 368 ≤ i := Nat.le_of_not_lt he
    have ha := all ⟨i - 368, by unfold count at h; omega⟩
    exact ha.trans (Nat.sub_add_cancel hi)

theorem entry_jet {A B} (j : BitcoinJet A B) :
    let e := entry j.id j.id_lt
    (⟨e.src,e.tgt,e.jet⟩ : Σ A B, BitcoinJet A B) = ⟨A,B,j⟩ := by
  cases j with
  | core op =>
    simp only [entry,id]
    cases Nat.decLt op.id CoreJet.count with
    | isFalse h => exact absurd op.id_lt h
    | isTrue h =>
      exact congrArg (fun p : Σ A B, CoreJet A B =>
        (⟨p.1,p.2.1,.core p.2.2⟩ : Σ A B, BitcoinJet A B)) (CoreJet.entry_jet op)
  | _ => rfl

def cost {A B} (j : BitcoinJet A B) := (entry j.id j.id_lt).cost
def cmr {A B} (j : BitcoinJet A B) := Hash256.ofBitVec (entry j.id j.id_lt).root
def jetRoot : Merkle.JetRoot BitcoinJet := ⟨cmr⟩
def jetCost : StaticAnalysis.JetCost BitcoinJet := ⟨cost⟩

def eval (r : BitcoinRun) : {A B : Ty} → BitcoinJet A B → A.Sem → Option B.Sem
  | _, _, .core op, x => op.eval x
  | _, _, .sigAllHash, () => some (ofHash256 r.sigAllHash)
  | _, _, .txHash, () => some (ofHash256 r.cache.txHash)
  | _, _, .tapEnvHash, () => some (ofHash256 r.tapCache.tapEnvHash)
  | _, _, .outputsHash, () => some (ofHash256 r.cache.outputsHash)
  | _, _, .inputsHash, () => some (ofHash256 r.cache.inputsHash)
  | _, _, .inputUtxosHash, () => some (ofHash256 r.cache.inputUtxosHash)
  | _, _, .outputHash, x =>
      some (optional (fun row : BitcoinOutput => ofHash256 (Bitcoin.outputHash row.value row.scriptHash))
        r.cache.tx.outputs[(toU32 x).toNat]?)
  | _, _, .outputValuesHash, () => some (ofHash256 r.cache.outputValuesHash)
  | _, _, .outputScriptsHash, () => some (ofHash256 r.cache.outputScriptsHash)
  | _, _, .inputHash, x =>
      some (optional (fun row : BitcoinInput => ofHash256 (Bitcoin.inputHash row.base))
        r.cache.tx.inputs[(toU32 x).toNat]?)
  | _, _, .inputOutpointsHash, () => some (ofHash256 r.cache.inputOutpointsHash)
  | _, _, .inputSequencesHash, () => some (ofHash256 r.cache.inputSequencesHash)
  | _, _, .inputAnnexesHash, () => some (ofHash256 r.cache.inputAnnexesHash)
  | _, _, .inputScriptSigsHash, () => some (ofHash256 r.cache.inputScriptSigsHash)
  | _, _, .inputUtxoHash, x =>
      some (optional (fun row : BitcoinInput => ofHash256 (Bitcoin.outputHash row.value row.base.spentScriptHash))
        r.cache.tx.inputs[(toU32 x).toNat]?)
  | _, _, .inputValuesHash, () => some (ofHash256 r.cache.inputValuesHash)
  | _, _, .inputScriptsHash, () => some (ofHash256 r.cache.inputScriptsHash)
  | _, _, .tapleafHash, () => some (ofHash256 r.tapCache.tapleafHash)
  | _, _, .tappathHash, () => some (ofHash256 r.tapCache.tappathHash)
  | _, _, .outpointHash, x => Tx.outpointHash x.1 (toHash256 x.2.1) (toU32 x.2.2)
  | _, _, .annexHash, x => Tx.annexHash x.1 (readOptHash x.2)
  | _, _, .buildTapleafSimplicity, x => some (ofHash256 (Tx.buildTapleafSimplicity leafTag (toHash256 x)))
  | _, _, .buildTapbranch, x =>
      some (ofHash256 (Tx.buildTapbranch branchTag (toHash256 x.1) (toHash256 x.2)))
  | _, _, .buildTaptweak, x => (Tx.buildTaptweak tweakTag (toHash256 x.1) (toHash256 x.2)).map ofHash256
  | _, _, .checkLockHeight, x => Tx.checkLockHeight (toU32 x) r.cache.tx.header.lockTime r.cache.txIsFinal
  | _, _, .checkLockTime, x => Tx.checkLockTime (toU32 x) r.cache.tx.header.lockTime r.cache.txIsFinal
  | _, _, .checkLockDistance, x =>
      (current r).bind fun row => checkLock ((BitWidth.w16.read x).setWidth 32) (relativeLock r row false)
  | _, _, .checkLockDuration, x =>
      (current r).bind fun row => checkLock ((BitWidth.w16.read x).setWidth 32) (relativeLock r row true)
  | _, _, .txLockHeight, () => some (ofU32 (Tx.txLockHeight r.cache.tx.header.lockTime r.cache.txIsFinal))
  | _, _, .txLockTime, () => some (ofU32 (Tx.txLockTime r.cache.tx.header.lockTime r.cache.txIsFinal))
  | _, _, .txLockDistance, () =>
      (current r).map fun row => BitWidth.w16.write ((relativeLock r row false).setWidth 16)
  | _, _, .txLockDuration, () =>
      (current r).map fun row => BitWidth.w16.write ((relativeLock r row true).setWidth 16)
  | _, _, .txIsFinal, () => some (ofBit r.cache.txIsFinal)
  | _, _, .scriptCmr, () => some (ofHash256 r.tap.scriptCmr)
  | _, _, .internalKey, () => some (ofHash256 r.tap.internalKey)
  | _, _, .currentIndex, () => some (ofU32 r.ix)
  | _, _, .numInputs, () => some (ofU32 (BitVec.ofNat 32 r.cache.tx.inputs.length))
  | _, _, .numOutputs, () => some (ofU32 (BitVec.ofNat 32 r.cache.tx.outputs.length))
  | _, _, .lockTime, () => some (ofU32 r.cache.tx.header.lockTime)
  | _, _, .fee, () => some (BitWidth.w64.write r.cache.fee)
  | _, _, .outputValue, x =>
      some (optional (fun row : BitcoinOutput => BitWidth.w64.write row.value) r.cache.tx.outputs[(toU32 x).toNat]?)
  | _, _, .outputScriptHash, x =>
      some (optional (fun row : BitcoinOutput => ofHash256 row.scriptHash) r.cache.tx.outputs[(toU32 x).toNat]?)
  | _, _, .totalOutputValue, () => some (BitWidth.w64.write r.cache.totalOutputValue)
  | _, _, .currentPrevOutpoint, () => (current r).map fun row => outpoint row.base
  | _, _, .currentValue, () => (current r).map fun row => BitWidth.w64.write row.value
  | _, _, .currentScriptHash, () => (current r).map fun row => ofHash256 row.base.spentScriptHash
  | _, _, .currentSequence, () => (current r).map fun row => ofU32 row.base.sequence
  | _, _, .currentAnnexHash, () => (current r).map fun row => optional ofHash256 row.base.annex
  | _, _, .currentScriptSigHash, () => (current r).map fun row => ofHash256 row.base.scriptSigHash
  | _, _, .inputPrevOutpoint, x =>
      some (optional (fun row : BitcoinInput => outpoint row.base) r.cache.tx.inputs[(toU32 x).toNat]?)
  | _, _, .inputValue, x =>
      some (optional (fun row : BitcoinInput => BitWidth.w64.write row.value) r.cache.tx.inputs[(toU32 x).toNat]?)
  | _, _, .inputScriptHash, x =>
      some (optional (fun row : BitcoinInput => ofHash256 row.base.spentScriptHash) r.cache.tx.inputs[(toU32 x).toNat]?)
  | _, _, .inputSequence, x =>
      some (optional (fun row : BitcoinInput => ofU32 row.base.sequence) r.cache.tx.inputs[(toU32 x).toNat]?)
  | _, _, .inputAnnexHash, x =>
      some (optional (fun row : BitcoinInput => optional ofHash256 row.base.annex) r.cache.tx.inputs[(toU32 x).toNat]?)
  | _, _, .inputScriptSigHash, x =>
      some (optional (fun row : BitcoinInput => ofHash256 row.base.scriptSigHash) r.cache.tx.inputs[(toU32 x).toNat]?)
  | _, _, .totalInputValue, () => some (BitWidth.w64.write r.cache.totalInputValue)
  | _, _, .tapleafVersion, () => some (BitWidth.w8.write r.tap.leafVersion)
  | _, _, .tappath, x => some (optional ofHash256 r.tap.path[(BitWidth.w8.read x).toNat]?)
  | _, _, .version, () => some (ofU32 r.cache.tx.header.version)
  | _, _, .transactionId, () => some (ofHash256 r.cache.tx.header.txid)

def jetSem : JetSem BitcoinJet BitcoinRun where
  toJetRoot := jetRoot
  sem j r := eval r j

end BitcoinJet

namespace Codec

abbrev BitcoinId := Fin BitcoinJet.count

def bitcoinChapter (i : Nat) :=
  if i < 392 then (1, 368) else if i < 401 then (2, 392) else (3, 401)

/-- The profile codec starts just after the two-bit jet node tag. -/
def bitcoinJetCode (i : BitcoinId) : List Bool :=
  if h : i.val < CoreJet.count then coreJetWireCode true ⟨i.val,h⟩
  else
    let (c,b) := bitcoinChapter i.val
    true :: (encodeNatural c ++ encodeNatural (i.val - b + 1))

def bitcoinJetWireCode (i : BitcoinId) := [true,true] ++ bitcoinJetCode i

def readBitcoinExtension (bs : List Bool) : Option (Nat × List Bool) := do
  let (c,bs) ← decodeNatural bs
  let (n,bs) ← decodeNatural bs
  let (base,limit) ← match c with
    | 1 => some (368,392)
    | 2 => some (392,401)
    | 3 => some (401,428)
    | _ => none
  if base + n - 1 < limit then some (base + n - 1,bs) else none

def decodeBitcoinJetCode : List Bool → Option (Nat × List Bool)
  | true :: true :: false :: bs => decodeCoreJetCode false bs
  | true :: true :: true :: bs => readBitcoinExtension bs
  | _ => none

theorem decodeBitcoinJetCode_roundtrip (i : BitcoinId) (tail : List Bool) :
    decodeBitcoinJetCode (bitcoinJetWireCode i ++ tail) = some (i.val,tail) := by
  have h : i.val < 428 := i.isLt
  unfold bitcoinJetWireCode bitcoinJetCode
  split
  · rename_i hi; exact decodeCoreJetCode_roundtrip false ⟨_,hi⟩ tail
  · rename_i hi; unfold CoreJet.count at hi
    unfold bitcoinChapter
    by_cases a : i.val < 392
    · simp only [a, ↓reduceIte]
      change readBitcoinExtension ((encodeNatural 1 ++ encodeNatural (i.val-368+1)) ++ tail) = _
      rw [List.append_assoc, readBitcoinExtension, decodeNatural_encodeNatural 1 (by decide) (by decide)]
      simp only [Bind.bind, Option.bind,decodeNatural_encodeNatural (i.val-368+1) (by omega) (by omega)]
      rw [show 368+(i.val-368+1)-1 = i.val by omega]; simp only [a, ↓reduceIte]
    simp only [a, ↓reduceIte]
    by_cases b : i.val < 401
    · simp only [b, ↓reduceIte]
      change readBitcoinExtension ((encodeNatural 2 ++ encodeNatural (i.val-392+1)) ++ tail) = _
      rw [List.append_assoc, readBitcoinExtension, decodeNatural_encodeNatural 2 (by decide) (by decide)]
      simp only [Bind.bind, Option.bind,decodeNatural_encodeNatural (i.val-392+1) (by omega) (by omega)]
      rw [show 392+(i.val-392+1)-1 = i.val by omega]; simp only [b, ↓reduceIte]
    simp only [b, ↓reduceIte]
    change readBitcoinExtension ((encodeNatural 3 ++ encodeNatural (i.val-401+1)) ++ tail) = _
    rw [List.append_assoc, readBitcoinExtension, decodeNatural_encodeNatural 3 (by decide) (by decide)]
    simp only [Bind.bind, Option.bind,decodeNatural_encodeNatural (i.val-401+1) (by omega) (by omega)]
    rw [show 401+(i.val-401+1)-1 = i.val by omega]; simp only [h, ↓reduceIte]

theorem bitcoinJetWireCode_prefix_free {i j : BitcoinId} {xs ys : List Bool}
    (h : bitcoinJetWireCode i ++ xs = bitcoinJetWireCode j ++ ys) :
    i = j ∧ xs = ys := by
  have e := congrArg decodeBitcoinJetCode h
  rw [decodeBitcoinJetCode_roundtrip,decodeBitcoinJetCode_roundtrip,Option.some.injEq,Prod.mk.injEq] at e
  exact ⟨Fin.ext e.1,e.2⟩

end Codec
end Simplicity
