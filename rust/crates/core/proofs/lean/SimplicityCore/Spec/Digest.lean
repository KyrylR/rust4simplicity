/-! 256-bit digests represented as eight big-endian 32-bit words. -/

namespace Simplicity

/-- The eight SHA-256 registers in big-endian order, from `w0` (most significant) to `w7`. -/
structure Hash256 where
  w0 : BitVec 32
  w1 : BitVec 32
  w2 : BitVec 32
  w3 : BitVec 32
  w4 : BitVec 32
  w5 : BitVec 32
  w6 : BitVec 32
  w7 : BitVec 32
  deriving DecidableEq, Repr

namespace Hash256

/-- The all-zero 256-bit digest. -/
def zero : Hash256 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Pack the eight big-endian 32-bit words into a `BitVec 256`. -/
def toBitVec (h : Hash256) : BitVec 256 :=
  h.w0 ++ h.w1 ++ h.w2 ++ h.w3 ++ h.w4 ++ h.w5 ++ h.w6 ++ h.w7

/-- Unpack a `BitVec 256` into eight big-endian 32-bit words. -/
def ofBitVec (v : BitVec 256) : Hash256 where
  w0 := v.extractLsb' 224 32
  w1 := v.extractLsb' 192 32
  w2 := v.extractLsb' 160 32
  w3 := v.extractLsb' 128 32
  w4 := v.extractLsb' 96 32
  w5 := v.extractLsb' 64 32
  w6 := v.extractLsb' 32 32
  w7 := v.extractLsb' 0 32

/-- Serialize a 32-bit word into 4 big-endian bytes. -/
def wordToBytes (w : BitVec 32) : List (BitVec 8) :=
  [w.extractLsb' 24 8, w.extractLsb' 16 8, w.extractLsb' 8 8, w.extractLsb' 0 8]

/-- Serialize a digest into 32 bytes in big-endian order. -/
def toBytes (h : Hash256) : List (BitVec 8) :=
  wordToBytes h.w0 ++ wordToBytes h.w1 ++ wordToBytes h.w2 ++ wordToBytes h.w3 ++
  wordToBytes h.w4 ++ wordToBytes h.w5 ++ wordToBytes h.w6 ++ wordToBytes h.w7

theorem ofBitVec_toBitVec (h : Hash256) : ofBitVec h.toBitVec = h := by
  simp (disch := decide) only [ofBitVec, toBitVec, BitVec.extractLsb'_append_eq_of_le,
    Nat.reduceSub, BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_eq_self]

theorem toBitVec_ofBitVec (v : BitVec 256) : (ofBitVec v).toBitVec = v := by
  unfold ofBitVec toBitVec
  repeat rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  exact BitVec.extractLsb'_eq_self

theorem wordToBytes_roundtrip (w : BitVec 32) :
    w.extractLsb' 24 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 0 8 = w := by
  repeat rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  exact BitVec.extractLsb'_eq_self

theorem wordToBytes_concat (b0 b1 b2 b3 : BitVec 8) :
    wordToBytes (b0 ++ b1 ++ b2 ++ b3) = [b0, b1, b2, b3] := by
  simp (disch := decide) only [wordToBytes, BitVec.extractLsb'_append_eq_of_le,
    Nat.reduceSub, BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_eq_self]

theorem toBytes_length (h : Hash256) : h.toBytes.length = 32 := rfl

end Hash256

end Simplicity
