import SimplicityCore.Spec.Ty
import SimplicityCore.Spec.Digest
import SimplicityCore.Spec.SHA256
import SimplicityCore.Spec.MerkleRoot
import SimplicityCore.Spec.Semantics
import SimplicityCore.Spec.StaticAnalysis

namespace Simplicity

/-- The initial eleven Simplicity Core jets matching `simplicity_core::jets::core`
and `rust-simplicity/src/jet/init/core.rs`. -/
inductive CoreJet : Ty → Ty → Type where
  | verify      : CoreJet (.word 0) .unit
  | add32       : CoreJet (.word 6) (.prod (.word 0) (.word 5))
  | fullAdd32   : CoreJet (.prod (.word 0) (.word 6)) (.prod (.word 0) (.word 5))
  | eq32        : CoreJet (.word 6) (.word 0)
  | and32       : CoreJet (.word 6) (.word 5)
  | or32        : CoreJet (.word 6) (.word 5)
  | xor32       : CoreJet (.word 6) (.word 5)
  | ch32        : CoreJet (.prod (.word 5) (.word 6)) (.word 5)
  | maj32       : CoreJet (.prod (.word 5) (.word 6)) (.word 5)
  | sha256Iv    : CoreJet .unit (.word 8)
  | sha256Block : CoreJet (.prod (.word 8) (.word 9)) (.word 8)

namespace CoreJet

/-- Number of core jets (`CORE_JET_COUNT`). -/
def count : Nat := 11

/-- Concrete table index (`0..10`) matching `JET_*` constants in `jets/core.rs`. -/
@[simp]
def id : {A B : Ty} → CoreJet A B → Nat
  | _, _, .verify      => 0
  | _, _, .add32       => 1
  | _, _, .fullAdd32   => 2
  | _, _, .eq32        => 3
  | _, _, .and32       => 4
  | _, _, .or32        => 5
  | _, _, .xor32       => 6
  | _, _, .ch32        => 7
  | _, _, .maj32       => 8
  | _, _, .sha256Iv    => 9
  | _, _, .sha256Block => 10

/-- Consensus cost in milliweight (`Core::cost` / `CORE_JET_COSTS`). -/
@[simp]
def cost : {A B : Ty} → CoreJet A B → Nat
  | _, _, .verify      => 44
  | _, _, .add32       => 92
  | _, _, .fullAdd32   => 96
  | _, _, .eq32        => 74
  | _, _, .and32       => 77
  | _, _, .or32        => 80
  | _, _, .xor32       => 77
  | _, _, .ch32        => 69
  | _, _, .maj32       => 73
  | _, _, .sha256Iv    => 92
  | _, _, .sha256Block => 765

/-- Consensus Commitment Merkle Root (`Core::cmr` / `CORE_JET_CMRS`). -/
def cmr : {A B : Ty} → CoreJet A B → Hash256
  | _, _, .verify =>
      ⟨0xcdca2a05#32, 0xe52cefa5#32, 0x9dc7a5b0#32, 0xdae22098#32,
       0xfb896e39#32, 0x13bfdd44#32, 0x6b594e1f#32, 0x9250783e#32⟩
  | _, _, .add32 =>
      ⟨0x4668cd55#32, 0xe8d15919#32, 0x53327014#32, 0xec64c8e7#32,
       0xd52b86b5#32, 0x3e11c014#32, 0x57eaf2c3#32, 0xd3cebf9f#32⟩
  | _, _, .fullAdd32 =>
      ⟨0xa7afd040#32, 0xfcb0b2f2#32, 0x7190781a#32, 0xe53a6cca#32,
       0x00e9fe59#32, 0x531115c2#32, 0x58ccb69d#32, 0x3be5a213#32⟩
  | _, _, .eq32 =>
      ⟨0xf5d6edc8#32, 0xb6164e12#32, 0x5bbbef08#32, 0xc9e08a1e#32,
       0x6fd492f5#32, 0xbdca6fdc#32, 0x8b5f5a6f#32, 0x05c5ab96#32⟩
  | _, _, .and32 =>
      ⟨0x13b02c4c#32, 0x60ae6ea4#32, 0x91161649#32, 0xacf9a47a#32,
       0x7025af84#32, 0x7d5f581e#32, 0x6f1cccfb#32, 0x21d3001d#32⟩
  | _, _, .or32 =>
      ⟨0x3552383a#32, 0x57ffb48d#32, 0x63a0337a#32, 0xf0dd6efa#32,
       0xb6b46c5d#32, 0xe1720e42#32, 0x0bdd1c82#32, 0x276bc9a9#32⟩
  | _, _, .xor32 =>
      ⟨0xd5ae2712#32, 0xedeaf676#32, 0x520fa3ba#32, 0x0f40bf4a#32,
       0x1657437e#32, 0xffbd9986#32, 0xd06ae81b#32, 0x29a4f98c#32⟩
  | _, _, .ch32 =>
      ⟨0xed93bef1#32, 0xf66e3a75#32, 0xe6120602#32, 0xecee6740#32,
       0x653e7bd4#32, 0x6e07eb77#32, 0x144ef1bb#32, 0x2c9de53d#32⟩
  | _, _, .maj32 =>
      ⟨0x5554349b#32, 0x584f5c38#32, 0x72c7f4f2#32, 0x57829e2a#32,
       0xe822d823#32, 0x424ceb95#32, 0x98f08318#32, 0x586a8807#32⟩
  | _, _, .sha256Iv =>
      ⟨0x12e45937#32, 0x51c9463b#32, 0x562503c1#32, 0x40d78b3b#32,
       0x757a1f4f#32, 0x16321d28#32, 0x62d32543#32, 0x8538971b#32⟩
  | _, _, .sha256Block =>
      ⟨0x4535f3e1#32, 0xab9f1b75#32, 0x7a069137#32, 0xe1d5b1ca#32,
       0xad8e31f7#32, 0x8dc5fbd0#32, 0x734649f9#32, 0x40a7fc96#32⟩

/-- Merkle-root assignment for `CoreJet`. -/
def jetRoot : Merkle.JetRoot CoreJet where
  cmr j := j.cmr

/-- Static-analysis cost assignment for `CoreJet`. -/
def jetCost : StaticAnalysis.JetCost CoreJet where
  cost j := j.cost

/-! ### Value-level helpers and denotational semantics -/

/-- Interpret a Simplicity 1-bit value (`2`) as `Bool`. -/
@[simp]
def toBit : (Ty.word 0).Sem → Bool
  | .inl () => false
  | .inr () => true

/-- Encode a `Bool` as a Simplicity 1-bit value (`2`). -/
@[simp]
def ofBit : Bool → (Ty.word 0).Sem
  | false => .inl ()
  | true  => .inr ()

/-- Interpret a Simplicity 32-bit word (`2^32`) as `BitVec 32`. -/
def toU32 (x : (Ty.word 5).Sem) : BitVec 32 := (Ty.wordEquiv 5).toFun x

/-- Encode a `BitVec 32` as a Simplicity 32-bit word (`2^32`). -/
def ofU32 (x : BitVec 32) : (Ty.word 5).Sem := (Ty.wordEquiv 5).invFun x

/-- Interpret a Simplicity 256-bit word (`2^256`) as a `Hash256`. -/
def toHash256 (x : (Ty.word 8).Sem) : Hash256 := Hash256.ofBitVec ((Ty.wordEquiv 8).toFun x)

/-- Encode a `Hash256` as a Simplicity 256-bit word (`2^256`). -/
def ofHash256 (h : Hash256) : (Ty.word 8).Sem := (Ty.wordEquiv 8).invFun h.toBitVec

/-- Exact partial denotational semantics of the eleven core jets. -/
def eval : {A B : Ty} → CoreJet A B → A.Sem → Option B.Sem
  | _, _, .verify, .inl () => none
  | _, _, .verify, .inr () => some ()
  | _, _, .add32, (x, y) =>
      let xv := toU32 x; let yv := toU32 y
      some (ofBit (decide (2 ^ 32 ≤ xv.toNat + yv.toNat)), ofU32 (xv + yv))
  | _, _, .fullAdd32, (c, (x, y)) =>
      let cb := toBit c; let xv := toU32 x; let yv := toU32 y
      some (ofBit (decide (2 ^ 32 ≤ xv.toNat + yv.toNat + if cb then 1 else 0)),
            ofU32 (xv + yv + if cb then 1#32 else 0#32))
  | _, _, .eq32, (x, y) => some (ofBit (toU32 x == toU32 y))
  | _, _, .and32, (x, y) => some (ofU32 (toU32 x &&& toU32 y))
  | _, _, .or32, (x, y) => some (ofU32 (toU32 x ||| toU32 y))
  | _, _, .xor32, (x, y) => some (ofU32 (toU32 x ^^^ toU32 y))
  | _, _, .ch32, (x, (y, z)) => some (ofU32 (SHA256.ch (toU32 x) (toU32 y) (toU32 z)))
  | _, _, .maj32, (x, (y, z)) => some (ofU32 (SHA256.maj (toU32 x) (toU32 y) (toU32 z)))
  | _, _, .sha256Iv, () => some (ofHash256 SHA256.iv)
  | _, _, .sha256Block, (h, (bl, br)) =>
      some (ofHash256 (SHA256.compress2x32 (toHash256 h) (toHash256 bl) (toHash256 br)))

/-- Bundled `JetSem` for `CoreJet` (environment-independent, `Env := Unit`). -/
def jetSem : JetSem CoreJet Unit where
  toJetRoot := jetRoot
  sem j _ a := eval j a

/-! ### Metadata table lemmas -/

/-- Source bit widths indexed by `CoreJet.id` (`CORE_JET_IN_BITS`). -/
def inBitsTable : List Nat := [1, 64, 65, 64, 64, 64, 64, 96, 96, 0, 768]

/-- Target bit widths indexed by `CoreJet.id` (`CORE_JET_OUT_BITS`). -/
def outBitsTable : List Nat := [0, 33, 33, 1, 32, 32, 32, 32, 32, 256, 256]

/-- Costs indexed by `CoreJet.id` (`CORE_JET_COSTS`). -/
def costTable : List Nat := [44, 92, 96, 74, 77, 80, 77, 69, 73, 92, 765]

theorem id_lt {A B : Ty} (j : CoreJet A B) : j.id < count := by
  cases j <;> decide

theorem inBits_eq {A B : Ty} (j : CoreJet A B) :
    A.bitSize = inBitsTable[j.id]'(by have := j.id_lt; exact this) := by
  cases j <;> decide

theorem outBits_eq {A B : Ty} (j : CoreJet A B) :
    B.bitSize = outBitsTable[j.id]'(by have := j.id_lt; exact this) := by
  cases j <;> decide

theorem cost_eq {A B : Ty} (j : CoreJet A B) :
    j.cost = costTable[j.id]'(by have := j.id_lt; exact this) := by
  cases j <;> decide

/-! ### Pure-kernel sanity checks -/

theorem eval_verify_false : eval .verify (.inl ()) = none := rfl

theorem eval_verify_true : eval .verify (.inr ()) = some () := rfl

theorem eval_add32_carry :
    (eval .add32 (ofU32 0xffffffff#32, ofU32 1#32)).map (fun (c, s) => (toBit c, toU32 s)) =
      some (true, 0#32) := by
  decide +kernel

theorem eval_sha256Block_abc :
    let bl : Hash256 := ⟨0x61626380#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩
    let br : Hash256 := ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 24#32⟩
    (eval .sha256Block (ofHash256 SHA256.iv, (ofHash256 bl, ofHash256 br))).map toHash256 =
      some ⟨0xba7816bf#32, 0x8f01cfea#32, 0x414140de#32, 0x5dae2223#32,
            0xb00361a3#32, 0x96177a9c#32, 0xb410ff61#32, 0xf20015ad#32⟩ := by
  decide +kernel

end CoreJet

end Simplicity
