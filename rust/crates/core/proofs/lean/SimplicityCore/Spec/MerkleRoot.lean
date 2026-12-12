import SimplicityCore.Spec.Ty
import SimplicityCore.Spec.Digest
import SimplicityCore.Spec.Term
import SimplicityCore.Spec.SHA256

namespace Simplicity

namespace Merkle

/-! ### BIP-340 tag initial values (34)

Each `*_Iv` is the precomputed BIP-340 tagged midstate
`SHA256.tagBytes (SHA256.utf8Bytes "Simplicity\x1f...")`, accompanied by a
pure-kernel `decide +kernel` equality proof. -/

-- TMR IVs (3)

def tmrUnitIv : Hash256 :=
  ⟨0x50b38cd7#32, 0x6475ff89#32, 0x29288bfc#32, 0xd0d9df0e#32,
   0x4a241c0a#32, 0x5708572a#32, 0xd264192a#32, 0x4fe67bee#32⟩

def tmrSumIv : Hash256 :=
  ⟨0x920cfd83#32, 0xcf96bb32#32, 0x7317360f#32, 0x6d3ad760#32,
   0x1eef0a16#32, 0xdd53146c#32, 0x2e5de35f#32, 0x51ef8da4#32⟩

def tmrProdIv : Hash256 :=
  ⟨0xae992a3e#32, 0xe0713bf6#32, 0x195d3bac#32, 0x1af505a7#32,
   0x29c14d47#32, 0x9558f0d6#32, 0x299630f7#32, 0xfa972ef8#32⟩

-- CMR IVs (13, including `Simplicity\x1fJet`)

def cmrUnitIv : Hash256 :=
  ⟨0xc40a1026#32, 0x3f7436b4#32, 0x160acbef#32, 0x1c36fba4#32,
   0xbe4d95df#32, 0x181a968a#32, 0xfeab5eac#32, 0x247adff7#32⟩

def cmrIdenIv : Hash256 :=
  ⟨0x541a1a69#32, 0xbd4bcbda#32, 0x7f34310e#32, 0x3078f726#32,
   0x443122fb#32, 0xcc1cb536#32, 0x0c7864ec#32, 0x0d323ac0#32⟩

def cmrInjlIv : Hash256 :=
  ⟨0x54e91d18#32, 0xd8f81f6d#32, 0x2986bb58#32, 0x479a54eb#32,
   0x630e9523#32, 0xb69ee853#32, 0x2980d055#32, 0x58194f15#32⟩

def cmrInjrIv : Hash256 :=
  ⟨0xd70ffdce#32, 0x97777b4d#32, 0xfe31fd9f#32, 0xf5d017a6#32,
   0x305d7ec6#32, 0x0df3b1bf#32, 0x6d25e816#32, 0x33ded4bf#32⟩

def cmrTakeIv : Hash256 :=
  ⟨0x505fc081#32, 0xb5ba2acd#32, 0x095067c3#32, 0xdfb8ea12#32,
   0x6fa15d55#32, 0xcb211e6a#32, 0xed34e8d1#32, 0xe37af0fa#32⟩

def cmrDropIv : Hash256 :=
  ⟨0x8a308d38#32, 0xa113a260#32, 0xb4c7145a#32, 0xbdc5224d#32,
   0xeb701379#32, 0x590e0c8c#32, 0x38860bab#32, 0x1271a8a8#32⟩

def cmrCompIv : Hash256 :=
  ⟨0x57ec23a2#32, 0xa4778e01#32, 0x58a6217a#32, 0xea3ef742#32,
   0x8ba09092#32, 0x73b973fa#32, 0x1432a927#32, 0x843e927a#32⟩

def cmrCaseIv : Hash256 :=
  ⟨0x295e2a6d#32, 0xc8c5ce59#32, 0xe4edcfe9#32, 0xb4d8f764#32,
   0x133aa551#32, 0x4bd3ee8b#32, 0x4b75ec8f#32, 0x4deb08be#32⟩

def cmrPairIv : Hash256 :=
  ⟨0x7d5e6dac#32, 0x15b1428a#32, 0x0d260c94#32, 0x29dbe889#32,
   0x6593f31f#32, 0x708627ee#32, 0x75b27eee#32, 0xfdd05005#32⟩

def cmrDisconnectIv : Hash256 :=
  ⟨0x35338b5b#32, 0x81740c6d#32, 0x67dc1ea3#32, 0xc831e4c0#32,
   0xafd86409#32, 0xbc04d0dd#32, 0x4324b7d9#32, 0xd583f4eb#32⟩

def cmrWitnessIv : Hash256 :=
  ⟨0xa0fc8deb#32, 0xd6796917#32, 0xc86b77ad#32, 0xed82e6c6#32,
   0x1649889a#32, 0xe8f2ed65#32, 0xb57b41aa#32, 0x9d90e375#32⟩

def cmrFailIv : Hash256 :=
  ⟨0x2283c181#32, 0x9e692f96#32, 0x85fe9540#32, 0x76c5167c#32,
   0x03bde7cc#32, 0xdaab005e#32, 0x5536122e#32, 0x18f7237a#32⟩

def cmrJetIv : Hash256 :=
  ⟨0x9532ee28#32, 0xcdca69de#32, 0xc8a0a218#32, 0xb79be362#32,
   0xf740ceaf#32, 0x647f15b3#32, 0x8aed9168#32, 0x163f921b#32⟩

-- IMR / IHR and hidden IVs (4)

def hiddenIv : Hash256 :=
  ⟨0x104d6d85#32, 0x2466c4b4#32, 0x18aee81a#32, 0x256f3432#32,
   0x00bead20#32, 0x2c95ccd6#32, 0x8c1ef894#32, 0x956a16d9#32⟩

def identityIv : Hash256 :=
  ⟨0x0c5bc1ce#32, 0xc8f14185#32, 0x0e333e28#32, 0xea01c05a#32,
   0xc642eb30#32, 0xb49e692c#32, 0x56b122bb#32, 0x6949c5cd#32⟩

def imrDisconnectIv : Hash256 :=
  ⟨0x4eb7995f#32, 0xb5dde5d0#32, 0x85f47085#32, 0xcd953d16#32,
   0x845411ed#32, 0xc689e27a#32, 0xf9c3dea2#32, 0xfb1225d5#32⟩

def imrWitnessIv : Hash256 :=
  ⟨0xcb37ff70#32, 0x01c62d94#32, 0x424f987f#32, 0x3023b35e#32,
   0x30d21723#32, 0x96276f89#32, 0xd09f07aa#32, 0x67b62196#32⟩

-- AMR IVs (14)

def amrUnitIv : Hash256 :=
  ⟨0xdbfee784#32, 0x3b591e8f#32, 0x7ce485dc#32, 0xb5d66bcc#32,
   0x23984810#32, 0xbd6be52a#32, 0xa76eaf2b#32, 0x25cb4423#32⟩

def amrIdenIv : Hash256 :=
  ⟨0x451f688c#32, 0x41509968#32, 0x3a8d36a7#32, 0x09ba4249#32,
   0xe6def71b#32, 0x3529b4c1#32, 0xf2e4d563#32, 0x855491af#32⟩

def amrInjlIv : Hash256 :=
  ⟨0xbacb6356#32, 0x6980dcac#32, 0x45591f5a#32, 0xef0d91d4#32,
   0x9ea4c1e0#32, 0x072b1ce3#32, 0xdd207521#32, 0xc9ead808#32⟩

def amrInjrIv : Hash256 :=
  ⟨0x7b116ebc#32, 0x3f909eef#32, 0x13879871#32, 0x99844b91#32,
   0xbcc7402c#32, 0x2430c485#32, 0x2975d48f#32, 0x490c547a#32⟩

def amrTakeIv : Hash256 :=
  ⟨0x4175a134#32, 0xe6b4d15b#32, 0xb48ac582#32, 0xd9bc83a2#32,
   0x9484c7ec#32, 0x27004dff#32, 0x94aae4cb#32, 0x5d876fb6#32⟩

def amrDropIv : Hash256 :=
  ⟨0x3b3293ab#32, 0xbcc9b9db#32, 0xe1bd70a3#32, 0x315f38ff#32,
   0x2605fb30#32, 0xe31f3cee#32, 0x7b251a88#32, 0x31c15689#32⟩

def amrCompIv : Hash256 :=
  ⟨0x737fd053#32, 0x08d60500#32, 0x3bde8eb2#32, 0x0a3b9397#32,
   0xc1daaae5#32, 0x43d8a4e4#32, 0xfeef4838#32, 0x76859384#32⟩

def amrCaseIv : Hash256 :=
  ⟨0x595814f9#32, 0xe0c889b4#32, 0x847aba1d#32, 0x51e14e04#32,
   0x8f95344b#32, 0x2a432091#32, 0xf81bd3b8#32, 0x36ec3504#32⟩

def amrAssertlIv : Hash256 :=
  ⟨0xd5ddd741#32, 0xd727e220#32, 0x3556b0f8#32, 0xba4f7fd0#32,
   0xb48f8dbf#32, 0x7a858487#32, 0x9baba8d6#32, 0xecaa43ef#32⟩

def amrAssertrIv : Hash256 :=
  ⟨0xc5fecd9c#32, 0xadc16a7a#32, 0x08cf215a#32, 0xe75840f6#32,
   0xd205e7aa#32, 0x27f6fff2#32, 0x6bfa1e6b#32, 0x3a0f76fa#32⟩

def amrPairIv : Hash256 :=
  ⟨0x7996b3bf#32, 0xa6033673#32, 0x2515a124#32, 0x3f6b3c23#32,
   0x6bff0eb0#32, 0x662f8add#32, 0x54af0c98#32, 0xd1fddda7#32⟩

def amrDisconnectIv : Hash256 :=
  ⟨0x27ebbcaa#32, 0x5a537c25#32, 0xd8bb4340#32, 0x37bb2fff#32,
   0x6b881535#32, 0x435e6d60#32, 0xa5f85cd0#32, 0xf05a6147#32⟩

def amrWitnessIv : Hash256 :=
  ⟨0x6bc620cb#32, 0x52f90c63#32, 0x0ef8c80d#32, 0x5f690db4#32,
   0xe9930ad0#32, 0xfa707136#32, 0x5b5c93e0#32, 0x391bd796#32⟩

def amrFailIv : Hash256 :=
  ⟨0x369cdd29#32, 0x3fd58a85#32, 0xa590380f#32, 0x12207e18#32,
   0x10020d39#32, 0x1c46d1ab#32, 0xbeb2122e#32, 0xa2fd55ec#32⟩

/-! ### Pure-kernel BIP-340 IV correctness proofs (34) -/

theorem tmrUnitIv_eq_tag :
    tmrUnitIv = SHA256.tagBytes (SHA256.utf8Bytes "Simplicity\x1fType\x1funit") := by decide +kernel
theorem tmrSumIv_eq_tag :
    tmrSumIv = SHA256.tagBytes (SHA256.utf8Bytes "Simplicity\x1fType\x1fsum") := by decide +kernel
theorem tmrProdIv_eq_tag :
    tmrProdIv = SHA256.tagBytes (SHA256.utf8Bytes "Simplicity\x1fType\x1fprod") := by decide +kernel

theorem cmrUnitIv_eq_tag :
    cmrUnitIv = SHA256.tagBytes (SHA256.utf8Bytes "Simplicity\x1fCommitment\x1funit") := by decide +kernel
theorem cmrIdenIv_eq_tag :
    cmrIdenIv = SHA256.tagBytes (SHA256.utf8Bytes "Simplicity\x1fCommitment\x1fiden") := by decide +kernel
theorem cmrInjlIv_eq_tag :
    cmrInjlIv = SHA256.tagBytes (SHA256.utf8Bytes "Simplicity\x1fCommitment\x1finjl") := by decide +kernel
theorem cmrInjrIv_eq_tag :
    cmrInjrIv = SHA256.tagBytes (SHA256.utf8Bytes "Simplicity\x1fCommitment\x1finjr") := by decide +kernel
theorem cmrTakeIv_eq_tag :
    cmrTakeIv = SHA256.tagBytes (SHA256.utf8Bytes "Simplicity\x1fCommitment\x1ftake") := by decide +kernel
theorem cmrDropIv_eq_tag :
    cmrDropIv = SHA256.tagBytes (SHA256.utf8Bytes "Simplicity\x1fCommitment\x1fdrop") := by decide +kernel
theorem cmrCompIv_eq_tag :
    cmrCompIv = SHA256.tagBytes (SHA256.utf8Bytes "Simplicity\x1fCommitment\x1fcomp") := by decide +kernel
theorem cmrCaseIv_eq_tag :
    cmrCaseIv = SHA256.tagBytes (SHA256.utf8Bytes "Simplicity\x1fCommitment\x1fcase") := by decide +kernel
theorem cmrPairIv_eq_tag :
    cmrPairIv = SHA256.tagBytes (SHA256.utf8Bytes "Simplicity\x1fCommitment\x1fpair") := by decide +kernel
theorem cmrDisconnectIv_eq_tag :
    cmrDisconnectIv = SHA256.tagBytes (SHA256.utf8Bytes "Simplicity\x1fCommitment\x1fdisconnect") := by decide +kernel
theorem cmrWitnessIv_eq_tag :
    cmrWitnessIv = SHA256.tagBytes (SHA256.utf8Bytes "Simplicity\x1fCommitment\x1fwitness") := by decide +kernel
theorem cmrFailIv_eq_tag :
    cmrFailIv = SHA256.tagBytes (SHA256.utf8Bytes "Simplicity\x1fCommitment\x1ffail") := by decide +kernel
theorem cmrJetIv_eq_tag :
    cmrJetIv = SHA256.tagBytes (SHA256.utf8Bytes "Simplicity\x1fJet") := by decide +kernel

theorem hiddenIv_eq_tag :
    hiddenIv = SHA256.tagBytes (SHA256.utf8Bytes "Simplicity\x1fHidden") := by decide +kernel
theorem identityIv_eq_tag :
    identityIv = SHA256.tagBytes (SHA256.utf8Bytes "Simplicity\x1fIdentity") := by decide +kernel
theorem imrDisconnectIv_eq_tag :
    imrDisconnectIv = SHA256.tagBytes (SHA256.utf8Bytes "Simplicity\x1fIdentity\x1fdisconnect") := by decide +kernel
theorem imrWitnessIv_eq_tag :
    imrWitnessIv = SHA256.tagBytes (SHA256.utf8Bytes "Simplicity\x1fIdentity\x1fwitness") := by decide +kernel

theorem amrUnitIv_eq_tag :
    amrUnitIv = SHA256.tagBytes (SHA256.utf8Bytes "Simplicity\x1fAnnotated\x1funit") := by decide +kernel
theorem amrIdenIv_eq_tag :
    amrIdenIv = SHA256.tagBytes (SHA256.utf8Bytes "Simplicity\x1fAnnotated\x1fiden") := by decide +kernel
theorem amrInjlIv_eq_tag :
    amrInjlIv = SHA256.tagBytes (SHA256.utf8Bytes "Simplicity\x1fAnnotated\x1finjl") := by decide +kernel
theorem amrInjrIv_eq_tag :
    amrInjrIv = SHA256.tagBytes (SHA256.utf8Bytes "Simplicity\x1fAnnotated\x1finjr") := by decide +kernel
theorem amrTakeIv_eq_tag :
    amrTakeIv = SHA256.tagBytes (SHA256.utf8Bytes "Simplicity\x1fAnnotated\x1ftake") := by decide +kernel
theorem amrDropIv_eq_tag :
    amrDropIv = SHA256.tagBytes (SHA256.utf8Bytes "Simplicity\x1fAnnotated\x1fdrop") := by decide +kernel
theorem amrCompIv_eq_tag :
    amrCompIv = SHA256.tagBytes (SHA256.utf8Bytes "Simplicity\x1fAnnotated\x1fcomp") := by decide +kernel
theorem amrCaseIv_eq_tag :
    amrCaseIv = SHA256.tagBytes (SHA256.utf8Bytes "Simplicity\x1fAnnotated\x1fcase") := by decide +kernel
theorem amrAssertlIv_eq_tag :
    amrAssertlIv = SHA256.tagBytes (SHA256.utf8Bytes "Simplicity\x1fAnnotated\x1fassertl") := by decide +kernel
theorem amrAssertrIv_eq_tag :
    amrAssertrIv = SHA256.tagBytes (SHA256.utf8Bytes "Simplicity\x1fAnnotated\x1fassertr") := by decide +kernel
theorem amrPairIv_eq_tag :
    amrPairIv = SHA256.tagBytes (SHA256.utf8Bytes "Simplicity\x1fAnnotated\x1fpair") := by decide +kernel
theorem amrDisconnectIv_eq_tag :
    amrDisconnectIv = SHA256.tagBytes (SHA256.utf8Bytes "Simplicity\x1fAnnotated\x1fdisconnect") := by decide +kernel
theorem amrWitnessIv_eq_tag :
    amrWitnessIv = SHA256.tagBytes (SHA256.utf8Bytes "Simplicity\x1fAnnotated\x1fwitness") := by decide +kernel
theorem amrFailIv_eq_tag :
    amrFailIv = SHA256.tagBytes (SHA256.utf8Bytes "Simplicity\x1fAnnotated\x1ffail") := by decide +kernel

/-! ### Merkle node constructors (34, matching `simplicity_core::merkle` 1:1) -/

-- TMR (3)
def tmrUnit : Hash256 := tmrUnitIv
def tmrSum (a b : Hash256) : Hash256 := SHA256.compress2x32 tmrSumIv a b
def tmrProd (a b : Hash256) : Hash256 := SHA256.compress2x32 tmrProdIv a b

-- CMR (13)
def cmrUnit : Hash256 := cmrUnitIv
def cmrIden : Hash256 := cmrIdenIv
def cmrInjl (child : Hash256) : Hash256 := SHA256.compressHalf cmrInjlIv child
def cmrInjr (child : Hash256) : Hash256 := SHA256.compressHalf cmrInjrIv child
def cmrTake (child : Hash256) : Hash256 := SHA256.compressHalf cmrTakeIv child
def cmrDrop (child : Hash256) : Hash256 := SHA256.compressHalf cmrDropIv child
def cmrComp (left right : Hash256) : Hash256 := SHA256.compress2x32 cmrCompIv left right
def cmrCase (left right : Hash256) : Hash256 := SHA256.compress2x32 cmrCaseIv left right
def cmrPair (left right : Hash256) : Hash256 := SHA256.compress2x32 cmrPairIv left right
def cmrDisconnect (left : Hash256) : Hash256 := SHA256.compressHalf cmrDisconnectIv left
def cmrWitness : Hash256 := cmrWitnessIv
def cmrFail (h1 h2 : Hash256) : Hash256 := SHA256.compress2x32 cmrFailIv h1 h2
def cmrJet (weightMilli : BitVec 64) (ihr : Hash256) : Hash256 :=
  SHA256.compressWeightThen32 cmrJetIv weightMilli ihr

-- IMR / IHR and hidden identity (4)
def imrDisconnect (left right : Hash256) : Hash256 := SHA256.compress2x32 imrDisconnectIv left right
def imrWitness (valueHash tgtTmr : Hash256) : Hash256 :=
  SHA256.compress2x32 imrWitnessIv valueHash tgtTmr
def hiddenIdentityHash (cmr : Hash256) : Hash256 := SHA256.compressHalf hiddenIv cmr
def ihrFinalize (imr srcTmr tgtTmr : Hash256) : Hash256 :=
  SHA256.compress2x32 (SHA256.compressHalf identityIv imr) srcTmr tgtTmr

-- AMR (14)
def amrIden (a : Hash256) : Hash256 := SHA256.compressHalf amrIdenIv a
def amrUnit (a : Hash256) : Hash256 := SHA256.compressHalf amrUnitIv a
def amrInjl (a b c child : Hash256) : Hash256 :=
  SHA256.compress2x32 (SHA256.compress2x32 amrInjlIv a b) c child
def amrInjr (a b c child : Hash256) : Hash256 :=
  SHA256.compress2x32 (SHA256.compress2x32 amrInjrIv a b) c child
def amrTake (a b c child : Hash256) : Hash256 :=
  SHA256.compress2x32 (SHA256.compress2x32 amrTakeIv a b) c child
def amrDrop (a b c child : Hash256) : Hash256 :=
  SHA256.compress2x32 (SHA256.compress2x32 amrDropIv a b) c child
def amrComp (a b c left right : Hash256) : Hash256 :=
  SHA256.compress2x32 (SHA256.compress2x32 (SHA256.compressHalf amrCompIv a) b c) left right
def amrCase (a b c d left right : Hash256) : Hash256 :=
  SHA256.compress2x32 (SHA256.compress2x32 (SHA256.compress2x32 amrCaseIv a b) c d) left right
def amrAssertl (a b c d left right : Hash256) : Hash256 :=
  SHA256.compress2x32 (SHA256.compress2x32 (SHA256.compress2x32 amrAssertlIv a b) c d) left right
def amrAssertr (a b c d left right : Hash256) : Hash256 :=
  SHA256.compress2x32 (SHA256.compress2x32 (SHA256.compress2x32 amrAssertrIv a b) c d) left right
def amrPair (a b c left right : Hash256) : Hash256 :=
  SHA256.compress2x32 (SHA256.compress2x32 (SHA256.compressHalf amrPairIv a) b c) left right
def amrDisconnect (a b c d left right : Hash256) : Hash256 :=
  SHA256.compress2x32 (SHA256.compress2x32 (SHA256.compress2x32 amrDisconnectIv a b) c d) left right
def amrWitness (a b valueHash : Hash256) : Hash256 :=
  SHA256.compress2x32 (SHA256.compressHalf amrWitnessIv a) b valueHash
def amrFail (h1 h2 : Hash256) : Hash256 := SHA256.compress2x32 amrFailIv h1 h2

/-! ### Type Merkle Root (`TMR`) -/

/-- Type Merkle Root fold over `Ty`. -/
def typeRoot : Ty → Hash256
  | .unit => tmrUnit
  | .sum A B => tmrSum (typeRoot A) (typeRoot B)
  | .prod A B => tmrProd (typeRoot A) (typeRoot B)

/-! ### Compact value bit-hashing (`valueHash`) -/

/-- Compact bit encoding of a Simplicity semantic value: MSB-first sum tags,
no bits for `unit`, no padding inside sums (matches Haskell `putValue` and
`rust-simplicity` `Value::iter_compact`). -/
def compactBits : {A : Ty} → A.Sem → List Bool
  | .unit, () => []
  | .sum _ _, .inl l => false :: compactBits l
  | .sum _ _, .inr r => true :: compactBits r
  | .prod _ _, (l, r) => compactBits l ++ compactBits r

/-- Pack 8 bits (MSB first) into a byte. -/
def packByte (b7 b6 b5 b4 b3 b2 b1 b0 : Bool) : BitVec 8 :=
  BitVec.ofNat 8
    ((if b7 then 128 else 0) + (if b6 then 64 else 0) +
     (if b5 then 32 else 0) + (if b4 then 16 else 0) +
     (if b3 then 8 else 0) + (if b2 then 4 else 0) +
     (if b1 then 2 else 0) + (if b0 then 1 else 0))

/-- Pack a bit list whose length is a multiple of 8 into bytes (MSB first). -/
def bitsToBytes : List Bool → List (BitVec 8)
  | b7 :: b6 :: b5 :: b4 :: b3 :: b2 :: b1 :: b0 :: rest =>
    packByte b7 b6 b5 b4 b3 b2 b1 b0 :: bitsToBytes rest
  | _ => []

theorem bitsToBytes_length : ∀ bs : List Bool, (bitsToBytes bs).length = bs.length / 8
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest => by
      simp only [bitsToBytes, List.length_cons, bitsToBytes_length rest]; omega
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] => by simp [bitsToBytes]

/-- FIPS 180-4 §5.1.1 bit-level SHA-256 padding: append a single `1` bit,
zero-pad to `≡ 448 (mod 512)` bits, and append the 64-bit big-endian bit length. -/
def padBits (bits : List Bool) : List (BitVec 8) :=
  let bitLen := bits.length
  let bytes := bitsToBytes (bits ++ [true] ++ List.replicate (7 - bitLen % 8) false)
  let zeroPadBytes := (119 - (bitLen / 8) % 64) % 64
  bytes ++ List.replicate zeroPadBytes 0#8 ++ SHA256.u64ToBeBytes (BitVec.ofNat 64 bitLen)

theorem padBits_length_mod (bits : List Bool) : (padBits bits).length % 64 = 0 := by
  simp only [padBits, List.length_append, bitsToBytes_length, List.length_cons,
    List.length_nil, List.length_replicate, SHA256.u64ToBeBytes]
  omega

/-- Full FIPS 180-4 SHA-256 hash of an arbitrary bit string (`bitStringHash` in
Haskell Simplicity, `compact_value` in `rust-simplicity`). -/
def hashBits (bits : List Bool) : Hash256 :=
  SHA256.compressWords SHA256.iv (SHA256.bytesToWords (padBits bits))

/-- Expand a byte into 8 bits in MSB-first order. -/
def byteToBits (b : BitVec 8) : List Bool :=
  [b.getLsbD 7, b.getLsbD 6, b.getLsbD 5, b.getLsbD 4,
   b.getLsbD 3, b.getLsbD 2, b.getLsbD 1, b.getLsbD 0]

private theorem packByte_byteToBits (b : BitVec 8) :
    packByte (b.getLsbD 7) (b.getLsbD 6) (b.getLsbD 5) (b.getLsbD 4)
             (b.getLsbD 3) (b.getLsbD 2) (b.getLsbD 1) (b.getLsbD 0) = b := by
  have h : ∀ n (hn : n < 256),
      packByte ((BitVec.ofNat 8 n).getLsbD 7) ((BitVec.ofNat 8 n).getLsbD 6)
               ((BitVec.ofNat 8 n).getLsbD 5) ((BitVec.ofNat 8 n).getLsbD 4)
               ((BitVec.ofNat 8 n).getLsbD 3) ((BitVec.ofNat 8 n).getLsbD 2)
               ((BitVec.ofNat 8 n).getLsbD 1) ((BitVec.ofNat 8 n).getLsbD 0) =
        BitVec.ofNat 8 n := by
    decide +kernel
  have hb : BitVec.ofNat 8 b.toNat = b := BitVec.eq_of_toNat_eq (by simp)
  simpa only [hb] using h b.toNat b.isLt

theorem bitsToBytes_flatMap_append (bs : List (BitVec 8)) (tail : List Bool) :
    bitsToBytes (bs.flatMap byteToBits ++ tail) = bs ++ bitsToBytes tail := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
      simp only [List.flatMap_cons, byteToBits, List.cons_append, List.nil_append,
        bitsToBytes, packByte_byteToBits, ih]

private theorem length_flatMap_byteToBits (bs : List (BitVec 8)) :
    (bs.flatMap byteToBits).length = bs.length * 8 := by
  induction bs with
  | nil => rfl
  | cons b rest ih => simp only [List.flatMap_cons, byteToBits, List.length_append,
      List.length_cons, List.length_nil, ih]; omega

/-- Bit-level `padBits` agrees with byte-level `SHA256.padMessage` on byte-aligned inputs. -/
theorem padBits_flatMap_byteToBits (bs : List (BitVec 8)) :
    padBits (bs.flatMap byteToBits) = SHA256.padMessage bs := by
  have hlen := length_flatMap_byteToBits bs
  have hmod : (bs.length * 8) % 8 = 0 := by omega
  have hdiv : (bs.length * 8) / 8 = bs.length := by omega
  have htail :
      bitsToBytes ([true] ++ List.replicate (7 - 0) false) = [0x80#8] := rfl
  simp only [padBits, SHA256.padMessage, SHA256.padding, hlen, hmod, hdiv, List.append_assoc,
    bitsToBytes_flatMap_append, htail]

/-- Bit-level `hashBits` agrees with byte-level `SHA256.hashBytes` on byte-aligned inputs. -/
theorem hashBits_flatMap_byteToBits (bs : List (BitVec 8)) :
    hashBits (bs.flatMap byteToBits) = SHA256.hashBytes bs := by
  simp only [hashBits, SHA256.hashBytes, padBits_flatMap_byteToBits]

/-- Compact-value SHA-256 hash of a Simplicity witness value `b : B.Sem`. -/
def valueHash {B : Ty} (b : B.Sem) : Hash256 := hashBits (compactBits b)

/-! ### Jets and constant word jets -/

/-- Assignment of CMRs to an abstract jet family `J`.
In Simplicity, a jet's IMR and AMR both equal its CMR. -/
structure JetRoot (J : Ty → Ty → Type) where
  cmr : {A B : Ty} → J A B → Hash256

/-- Empty jet-root assignment for jet-free terms (`J := fun _ _ => PEmpty`). -/
def JetRoot.empty : JetRoot (fun _ _ => PEmpty) where
  cmr j := nomatch j

/-- CMR (and IMR) of the Core `scribe` term corresponding to `w : BitVec (2 ^ n)`. -/
def scribeWordCmr : (n : Nat) → BitVec (2 ^ n) → Hash256
  | 0, w => if w.getLsbD 0 then cmrInjr cmrUnit else cmrInjl cmrUnit
  | n + 1, w =>
    cmrPair
      (scribeWordCmr n (w.extractLsb' (2 ^ n) (2 ^ n)))
      (scribeWordCmr n (w.extractLsb' 0 (2 ^ n)))

/-- CMR (and IMR, AMR) of a constant word jet `word n w : 1 ⊢ 2^(2^n)`:
the IHR of `scribe (wordEquiv.invFun w)` wrapped as a jet of cost `2^n` milliweight
(exact for all protocol word exponents `n < 32`, encoded as a 64-bit milliweight). -/
def wordCmr (n : Nat) (w : BitVec (2 ^ n)) : Hash256 :=
  cmrJet (BitVec.ofNat 64 (2 ^ n))
    (ihrFinalize (scribeWordCmr n w) (typeRoot .unit) (typeRoot (.word n)))

/-! ### Term Merkle Roots (`CMR`, `IMR`, `IHR`, `AMR`) -/

/-- Commitment Merkle Root (`CMR`) over all 16 `Term` constructors. -/
def cmr {J : Ty → Ty → Type} (jr : JetRoot J) : {A B : Ty} → Term J A B → Hash256
  | _, _, .iden => cmrIden
  | _, _, .comp s t => cmrComp (cmr jr s) (cmr jr t)
  | _, _, .unit => cmrUnit
  | _, _, .injl t => cmrInjl (cmr jr t)
  | _, _, .injr t => cmrInjr (cmr jr t)
  | _, _, .case s t => cmrCase (cmr jr s) (cmr jr t)
  | _, _, .pair s t => cmrPair (cmr jr s) (cmr jr t)
  | _, _, .take t => cmrTake (cmr jr t)
  | _, _, .drop t => cmrDrop (cmr jr t)
  | _, _, .assertl s cmrR => cmrCase (cmr jr s) cmrR
  | _, _, .assertr cmrL t => cmrCase cmrL (cmr jr t)
  | _, _, .fail h1 h2 => cmrFail h1 h2
  | _, _, .witness _ => cmrWitness
  | _, _, .disconnect s _ => cmrDisconnect (cmr jr s)
  | _, _, .word n w => wordCmr n w
  | _, _, .jet j => jr.cmr j

/-- First-pass Identity Merkle Root (`IMR`) over all 16 `Term` constructors. -/
def imr {J : Ty → Ty → Type} (jr : JetRoot J) : {A B : Ty} → Term J A B → Hash256
  | _, _, .iden => cmrIden
  | _, _, .comp s t => cmrComp (imr jr s) (imr jr t)
  | _, _, .unit => cmrUnit
  | _, _, .injl t => cmrInjl (imr jr t)
  | _, _, .injr t => cmrInjr (imr jr t)
  | _, _, .case s t => cmrCase (imr jr s) (imr jr t)
  | _, _, .pair s t => cmrPair (imr jr s) (imr jr t)
  | _, _, .take t => cmrTake (imr jr t)
  | _, _, .drop t => cmrDrop (imr jr t)
  | _, _, .assertl s cmrR => cmrCase (imr jr s) cmrR
  | _, _, .assertr cmrL t => cmrCase cmrL (imr jr t)
  | _, _, .fail h1 h2 => cmrFail h1 h2
  | _, B, .witness b => imrWitness (valueHash b) (typeRoot B)
  | _, _, .disconnect s t => imrDisconnect (imr jr s) (imr jr t)
  | _, _, .word n w => wordCmr n w
  | _, _, .jet j => jr.cmr j

/-- Second-pass Identity Hash Root (`IHR`): `ihrFinalize (imr jr t) (typeRoot A) (typeRoot B)`. -/
def ihr {J : Ty → Ty → Type} (jr : JetRoot J) {A B : Ty} (t : Term J A B) : Hash256 :=
  ihrFinalize (imr jr t) (typeRoot A) (typeRoot B)

/-- Annotated Merkle Root (`AMR`) over all 16 `Term` constructors. -/
def amr {J : Ty → Ty → Type} (jr : JetRoot J) : {A B : Ty} → Term J A B → Hash256
  | A, _, .iden => amrIden (typeRoot A)
  | A, C, .comp (B := B) s t =>
      amrComp (typeRoot A) (typeRoot B) (typeRoot C) (amr jr s) (amr jr t)
  | A, _, .unit => amrUnit (typeRoot A)
  | A, .sum B C, .injl t =>
      amrInjl (typeRoot A) (typeRoot B) (typeRoot C) (amr jr t)
  | A, .sum B C, .injr t =>
      amrInjr (typeRoot A) (typeRoot B) (typeRoot C) (amr jr t)
  | .prod (.sum A B) C, D, .case s t =>
      amrCase (typeRoot A) (typeRoot B) (typeRoot C) (typeRoot D) (amr jr s) (amr jr t)
  | A, .prod B C, .pair s t =>
      amrPair (typeRoot A) (typeRoot B) (typeRoot C) (amr jr s) (amr jr t)
  | .prod A B, C, .take t =>
      amrTake (typeRoot A) (typeRoot B) (typeRoot C) (amr jr t)
  | .prod A B, C, .drop t =>
      amrDrop (typeRoot A) (typeRoot B) (typeRoot C) (amr jr t)
  | .prod (.sum A B) C, D, .assertl s cmrR =>
      amrAssertl (typeRoot A) (typeRoot B) (typeRoot C) (typeRoot D) (amr jr s) cmrR
  | .prod (.sum A B) C, D, .assertr cmrL t =>
      amrAssertr (typeRoot A) (typeRoot B) (typeRoot C) (typeRoot D) cmrL (amr jr t)
  | _, _, .fail h1 h2 => amrFail h1 h2
  | A, B, .witness b => amrWitness (typeRoot A) (typeRoot B) (valueHash b)
  | A, .prod B D, .disconnect (C := C) s t =>
      amrDisconnect (typeRoot A) (typeRoot B) (typeRoot C) (typeRoot D) (amr jr s) (amr jr t)
  | _, _, .word n w => wordCmr n w
  | _, _, .jet j => jr.cmr j

/-! ### Core Simplicity Merkle invariance theorems -/

/-- Delegation malleability: the CMR of `disconnect s t` is independent of `t`. -/
theorem cmr_disconnect_indep_right {J : Ty → Ty → Type} (jr : JetRoot J)
    {A B C D₁ D₂ : Ty} (s : Term J (.prod (.word 8) A) (.prod B C))
    (t₁ : Term J C D₁) (t₂ : Term J C D₂) :
    cmr jr (.disconnect s t₁) = cmr jr (.disconnect s t₂) := rfl

/-- Witness malleability (SegWit): the CMR of `witness b` is independent of `b`. -/
theorem cmr_witness_indep_value {J : Ty → Ty → Type} (jr : JetRoot J)
    {A B : Ty} (b₁ b₂ : B.Sem) :
    cmr jr (.witness (A := A) b₁) = cmr jr (.witness (A := A) b₂) := rfl

/-- Left-branch pruning preserves CMR when `h = cmr jr t`. -/
theorem cmr_assertl_eq_case {J : Ty → Ty → Type} (jr : JetRoot J)
    {A B C D : Ty} (s : Term J (.prod A C) D) (t : Term J (.prod B C) D) {h : Hash256}
    (ht : cmr jr t = h) :
    cmr jr (.assertl (B := B) s h) = cmr jr (.case s t) := by
  simp only [cmr, ht]

/-- Right-branch pruning preserves CMR when `h = cmr jr s`. -/
theorem cmr_assertr_eq_case {J : Ty → Ty → Type} (jr : JetRoot J)
    {A B C D : Ty} (s : Term J (.prod A C) D) (t : Term J (.prod B C) D) {h : Hash256}
    (hs : cmr jr s = h) :
    cmr jr (.assertr (A := A) h t) = cmr jr (.case s t) := by
  simp only [cmr, hs]

/-- On Core Simplicity terms, IMR coincides with CMR. -/
theorem imr_eq_cmr_of_isCore {J : Ty → Ty → Type} (jr : JetRoot J) :
    {A B : Ty} → (t : Term J A B) → t.IsCore → imr jr t = cmr jr t
  | _, _, .iden, _ | _, _, .unit, _ => rfl
  | _, _, .injl t, h => congrArg cmrInjl (imr_eq_cmr_of_isCore jr t h)
  | _, _, .injr t, h => congrArg cmrInjr (imr_eq_cmr_of_isCore jr t h)
  | _, _, .take t, h => congrArg cmrTake (imr_eq_cmr_of_isCore jr t h)
  | _, _, .drop t, h => congrArg cmrDrop (imr_eq_cmr_of_isCore jr t h)
  | _, _, .comp s t, h => by
      simp only [imr, cmr, imr_eq_cmr_of_isCore jr s h.1, imr_eq_cmr_of_isCore jr t h.2]
  | _, _, .case s t, h => by
      simp only [imr, cmr, imr_eq_cmr_of_isCore jr s h.1, imr_eq_cmr_of_isCore jr t h.2]
  | _, _, .pair s t, h => by
      simp only [imr, cmr, imr_eq_cmr_of_isCore jr s h.1, imr_eq_cmr_of_isCore jr t h.2]
  | _, _, .assertl _ _, h | _, _, .assertr _ _, h | _, _, .fail _ _, h
  | _, _, .witness _, h | _, _, .disconnect _ _, h | _, _, .word _ _, h
  | _, _, .jet _, h => False.elim h

/-- `scribeWordCmr` agrees with `cmr` of the Core `scribe` term for `w`. -/
theorem scribeWordCmr_eq_cmr_scribe {J : Ty → Ty → Type} (jr : JetRoot J) :
    (n : Nat) → (w : BitVec (2 ^ n)) →
      scribeWordCmr n w = cmr jr (scribe (J := J) (A := .unit) ((Ty.wordEquiv n).invFun w))
  | 0, w => by
      simp only [scribeWordCmr, Ty.wordEquiv]
      cases w.getLsbD 0 <;> rfl
  | n + 1, w => by
      simp only [scribeWordCmr, Ty.wordEquiv, Ty.word, scribe, cmr,
        scribeWordCmr_eq_cmr_scribe jr n]

/-- `wordCmr n w` equals wrapping the `ihr` of `scribe (wordEquiv.invFun w)` as a jet
of weight `2^n` milliweight. -/
theorem wordCmr_eq_jet_ihr_scribe {J : Ty → Ty → Type} (jr : JetRoot J) (n : Nat)
    (w : BitVec (2 ^ n)) :
    wordCmr n w =
      cmrJet (BitVec.ofNat 64 (2 ^ n))
        (ihr jr (scribe (J := J) (A := .unit) ((Ty.wordEquiv n).invFun w))) := by
  simp only [wordCmr, ihr, imr_eq_cmr_of_isCore jr _ (scribe_isCore _),
    scribeWordCmr_eq_cmr_scribe jr n w]

/-! ### Pure-kernel upstream consensus vector checks -/

theorem typeRoot_word0 :
    typeRoot (.word 0) =
      ⟨0x885a22de#32, 0x3edb3f40#32, 0xdb0609c2#32, 0x4023303f#32,
       0xec6787be#32, 0x4d4921e4#32, 0x5ee9d983#32, 0xacb5d89d#32⟩ := by decide +kernel

theorem cmr_injl_unit :
    cmr JetRoot.empty (.injl (.unit (A := .unit)) : Term _ .unit .two) =
      ⟨0x8881aff5#32, 0x160cc0c9#32, 0xf8ecead8#32, 0xb401fa97#32,
       0xeef5fc60#32, 0x752e98d2#32, 0x47561a4d#32, 0xa6ce965e#32⟩ := by decide +kernel

theorem cmr_injr_unit :
    cmr JetRoot.empty (.injr (.unit (A := .unit)) : Term _ .unit .two) =
      ⟨0xa0438b72#32, 0x3648727b#32, 0x3f2d185f#32, 0xcd9569e0#32,
       0x22a4478e#32, 0xb25fdfa5#32, 0x38eac59d#32, 0x817c311c#32⟩ := by decide +kernel

theorem cmr_word0_zero :
    cmr JetRoot.empty (.word 0 0#1) =
      ⟨0xa51cfd79#32, 0x9d0bc368#32, 0xf4820803#32, 0x2fc38819#32,
       0x53f35aa7#32, 0xfd2b985c#32, 0xb237cbad#32, 0x143e30d2#32⟩ := by decide +kernel

theorem valueHash_deadbeef :
    valueHash (B := .word 5) ((Ty.wordEquiv 5).invFun 0xdeadbeef#32) =
      SHA256.hashBytes [0xde#8, 0xad#8, 0xbe#8, 0xef#8] := by decide +kernel

theorem padBits_bit0 :
    padBits (compactBits (A := .two) (.inl ())) =
      [0x40#8] ++ List.replicate 55 0#8 ++ SHA256.u64ToBeBytes 1#64 := rfl

theorem imr_witness_bit1 :
    imr JetRoot.empty (.witness (A := .unit) (B := .two) (.inr ())) =
      ⟨0xb8b8652f#32, 0x201ef4d7#32, 0x2282b184#32, 0x0bfbb936#32,
       0xe9389bd5#32, 0xe234f789#32, 0xba113b41#32, 0xa8307cd3#32⟩ := by decide +kernel

theorem imr_witness_sum_unit_u8 :
    imr JetRoot.empty (.witness (A := .unit) (B := .sum .unit (.word 3)) (.inl ())) =
      ⟨0x075a57e8#32, 0x2e0c9037#32, 0xd6c65b31#32, 0x8e5e51b3#32,
       0x2a600b3c#32, 0xd30aade4#32, 0x77299e4e#32, 0xbcc7f041#32⟩ := by decide +kernel

theorem cmr_word5_deadbeef :
    cmr JetRoot.empty (.word 5 0xdeadbeef#32) =
      ⟨0xa6517b51#32, 0x57bbbe8b#32, 0x42128a90#32, 0x881ce929#32,
       0xbe4b0f73#32, 0xf5ea9d9f#32, 0xfba6a9c3#32, 0x0f3db5ad#32⟩ := by decide +kernel

private def assertlProgram : Term (fun _ _ => PEmpty) .unit .unit :=
  let h : Hash256 :=
    ⟨0xdeadbeef#32, 0xdeadbeef#32, 0xdeadbeef#32, 0xdeadbeef#32,
     0xdeadbeef#32, 0xdeadbeef#32, 0xdeadbeef#32, 0xdeadbeef#32⟩
  let bit0 : Term (fun _ _ => PEmpty) .unit .two := .injl .unit
  .comp (.pair bit0 bit0) (.assertl (B := .unit) .unit h)

theorem cmr_assertlProgram :
    cmr JetRoot.empty assertlProgram =
      ⟨0xabdd773f#32, 0xc7a50390#32, 0x8739b4a6#32, 0x3198416f#32,
       0xdd470948#32, 0x830cb5a6#32, 0x516b98fe#32, 0x0a3bfa85#32⟩ := by decide +kernel

theorem amr_assertlProgram :
    amr JetRoot.empty assertlProgram =
      ⟨0x1362ee53#32, 0xae75218e#32, 0xd51dc4bd#32, 0x46cdbfa5#32,
       0x85f934ac#32, 0x6c6c3ff7#32, 0x87e27dce#32, 0x91ccd80b#32⟩ := by decide +kernel

theorem ihr_assertlProgram :
    ihr JetRoot.empty assertlProgram =
      ⟨0x251c6778#32, 0x129e0f12#32, 0xda3f2388#32, 0xab30184e#32,
       0x815e9d94#32, 0x56b5931e#32, 0x54802a67#32, 0x15d9ca42#32⟩ := by decide +kernel

end Merkle

end Simplicity
