import SimplicityCore.Spec.SHA256
import SimplicityCore.Spec.Ty

/-! Incremental SHA-256 (`ctx8`) buffer encodings, state transitions, and FIPS hash equivalence. -/

namespace Simplicity

/-- The fixed additions take 2^k bytes in big-endian order. -/
inductive Ctx8AddSize where
  | b1 | b2 | b4 | b8 | b16 | b32 | b64 | b128 | b256 | b512

abbrev byteWord (k : Nat) := Ty.word (3 + k)
abbrev chunkTy (k : Nat) := Ty.sum .unit (byteWord k)

/-- A buffer stores optional chunks in descending powers of two, ending with a single byte. -/
def bufferTy : Nat → Ty
  | 0 => chunkTy 0
  | k + 1 => .prod (chunkTy (k + 1)) (bufferTy k)

abbrev buffer63Ty := bufferTy 5
abbrev buffer511Ty := bufferTy 8
abbrev ctx8Ty := Ty.prod buffer63Ty (.prod (.word 6) (.word 8))

theorem ctx8Ty_bitSize : ctx8Ty.bitSize = 830 := by decide +kernel
theorem buffer511Ty_bitSize : buffer511Ty.bitSize = 4097 := by decide +kernel

namespace CoreJet

/-- Interpret a Simplicity 256-bit word as a digest. -/
def toHash256 (x : (Ty.word 8).Sem) : Hash256 := Hash256.ofBitVec ((Ty.wordEquiv 8).toFun x)

/-- Encode a digest as a Simplicity 256-bit word. -/
def ofHash256 (h : Hash256) : (Ty.word 8).Sem := (Ty.wordEquiv 8).invFun h.toBitVec

end CoreJet

namespace Ctx8

abbrev Bytes := List (BitVec 8)

def wordBytes : (k : Nat) → (byteWord k).Sem → Bytes
  | 0, x => [(Ty.wordEquiv 3).toFun x]
  | k + 1, (l, r) => wordBytes k l ++ wordBytes k r

def bytesWord : (k : Nat) → Bytes → (byteWord k).Sem
  | 0, xs => (Ty.wordEquiv 3).invFun (xs.headD 0)
  | k + 1, xs => (bytesWord k (xs.take (2^k)), bytesWord k (xs.drop (2^k)))

theorem wordBytes_length (k : Nat) (x : (byteWord k).Sem) : (wordBytes k x).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases x
    simp only [wordBytes, List.length_append, ih, Nat.pow_succ, Nat.mul_two]

theorem wordBytes_bytesWord (k : Nat) (xs : Bytes) (h : xs.length = 2^k) :
    wordBytes k (bytesWord k xs) = xs := by
  induction k generalizing xs with
  | zero =>
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp h
    exact congrArg (fun b => [b]) ((Ty.wordEquiv 3).right_inv x)
  | succ k ih =>
    rw [Nat.pow_succ] at h
    have take : (xs.take (2^k)).length = 2^k := by
      rw [List.length_take, Nat.min_eq_left (by omega)]
    have drop : (xs.drop (2^k)).length = 2^k := by
      rw [List.length_drop]
      omega

    rw [bytesWord, wordBytes, ih _ take, ih _ drop, List.take_append_drop]

theorem bytesWord_wordBytes (k : Nat) (x : (byteWord k).Sem) :
    bytesWord k (wordBytes k x) = x := by
  induction k with
  | zero => exact (Ty.wordEquiv 3).left_inv x
  | succ k ih =>
    rcases x with ⟨l, r⟩
    rw [wordBytes, bytesWord, ← wordBytes_length k l, List.take_left, List.drop_left, ih, ih]

def chunkBytes (k : Nat) : (chunkTy k).Sem → Bytes
  | .inl () => []
  | .inr x => wordBytes k x

def bufferBytes : (k : Nat) → (bufferTy k).Sem → Bytes
  | 0, x => chunkBytes 0 x
  | k + 1, (x, xs) => chunkBytes (k + 1) x ++ bufferBytes k xs

def bytesChunk (k : Nat) (xs : Bytes) : (chunkTy k).Sem :=
  if 2^k ≤ xs.length then .inr (bytesWord k (xs.take (2^k))) else .inl ()

def remaining (k : Nat) (xs : Bytes) : Bytes :=
  if 2^k ≤ xs.length then xs.drop (2^k) else xs

theorem remaining_length (k : Nat) (xs : Bytes) (h : xs.length < 2^(k+1)) :
    (remaining k xs).length = xs.length % 2^k := by
  rw [Nat.pow_succ] at h
  unfold remaining
  split
  · rw [List.length_drop, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  · exact (Nat.mod_eq_of_lt (by omega)).symm

def bytesBuffer : (k : Nat) → Bytes → (bufferTy k).Sem
  | 0, xs => bytesChunk 0 xs
  | k + 1, xs => (bytesChunk (k + 1) xs, bytesBuffer k (remaining (k + 1) xs))

theorem bufferBytes_lt (k : Nat) (x : (bufferTy k).Sem) : (bufferBytes k x).length < 2^(k+1) := by
  induction k with
  | zero => cases x <;> simp [bufferBytes, chunkBytes, wordBytes_length]
  | succ k ih =>
    rcases x with ⟨a, b⟩
    have := ih b
    cases a <;> simp only [bufferBytes, chunkBytes, List.length_append, List.length_nil,
      wordBytes_length, Nat.pow_succ _ (k+1)] <;> omega

theorem bufferBytes_bytesBuffer (k : Nat) (xs : Bytes) (h : xs.length < 2^(k+1)) :
    bufferBytes k (bytesBuffer k xs) = xs := by
  induction k generalizing xs with
  | zero =>
    rw [bufferBytes, bytesBuffer, bytesChunk]
    split
    · rw [chunkBytes, List.take_of_length_le (by omega), wordBytes_bytesWord _ _ (by omega)]
    · exact (List.length_eq_zero_iff.mp (by omega : xs.length = 0)).symm
  | succ k ih =>
    have short : (remaining (k + 1) xs).length < 2^(k + 1) := by
      rw [remaining_length _ _ h]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)

    rw [bytesBuffer, bufferBytes, ih _ short]
    unfold bytesChunk remaining
    split
    · next enough =>
      rw [chunkBytes, wordBytes_bytesWord _ _ (by simp [Nat.min_eq_left enough]), List.take_append_drop]
    · rfl

theorem bytesBuffer_bufferBytes (k : Nat) (x : (bufferTy k).Sem) :
    bytesBuffer k (bufferBytes k x) = x := by
  induction k with
  | zero =>
    cases x with
    | inl _ => rfl
    | inr w => exact congrArg Sum.inr ((Ty.wordEquiv 3).left_inv w)
  | succ k ih =>
    rcases x with ⟨a, b⟩
    have h := bufferBytes_lt k b

    cases a with
    | inl u =>
      cases u
      simp only [bufferBytes, chunkBytes, List.nil_append, bytesBuffer, bytesChunk, remaining,
        Nat.not_le.mpr h, ↓reduceIte, ih] <;> rfl
    | inr w =>
      simp only [bufferBytes, chunkBytes, bytesBuffer, bytesChunk, remaining, List.length_append,
        wordBytes_length, Nat.le_add_right, ↓reduceIte]
      rw [← wordBytes_length (k+1) w, List.take_left, List.drop_left, bytesWord_wordBytes, ih]

end Ctx8

open Ctx8

/-- The byte count includes the uncompressed suffix, while the frame counts only complete blocks. -/
structure Ctx8State where
  h : Hash256
  pending : Bytes
  bytes : Nat

def Ctx8State.Valid (s : Ctx8State) := s.pending.length = s.bytes % 64 ∧ s.bytes < 2^61

def ctx8Init : Ctx8State := ⟨SHA256.iv, [], 0⟩
def tapdataInit : Ctx8State := ⟨SHA256.tagBytes (SHA256.utf8Bytes "TapData"), [], 64⟩

def ctx8Decode (x : ctx8Ty.Sem) : Option Ctx8State :=
  let n := ((Ty.wordEquiv 6).toFun x.2.1).toNat
  let tail := bufferBytes 5 x.1
  if n < 2^55 then some ⟨CoreJet.toHash256 x.2.2, tail, n * 64 + tail.length⟩ else none

def ctx8Encode (s : Ctx8State) : ctx8Ty.Sem :=
  (bytesBuffer 5 s.pending, (Ty.wordEquiv 6).invFun (BitVec.ofNat 64 (s.bytes / 64)),
    CoreJet.ofHash256 s.h)

theorem ctx8Decode_encode (s : Ctx8State) (h : s.Valid) : ctx8Decode (ctx8Encode s) = some s := by
  obtain ⟨ht, hn⟩ := h
  simp only [ctx8Decode, ctx8Encode, (Ty.wordEquiv 6).right_inv, BitVec.toNat_ofNat,
    bufferBytes_bytesBuffer _ _ (by omega : s.pending.length < 2^(5+1)),
    CoreJet.toHash256, CoreJet.ofHash256, (Ty.wordEquiv 8).right_inv, Hash256.ofBitVec_toBitVec]
  split
  · rw [show s.bytes / 64 % 2^64 * 64 + s.pending.length = s.bytes by omega]
  · omega

theorem ctx8Encode_decode (x : ctx8Ty.Sem) {s : Ctx8State} (h : ctx8Decode x = some s) :
    ctx8Encode s = x := by
  have ht := bufferBytes_lt 5 x.1
  dsimp only [ctx8Decode] at h

  split at h
  · cases h
    simp only [ctx8Encode, bytesBuffer_bufferBytes, CoreJet.ofHash256, CoreJet.toHash256,
      Hash256.toBitVec_ofBitVec, (Ty.wordEquiv 8).left_inv]
    rw [show (((Ty.wordEquiv 6).toFun x.2.1).toNat * 64 + (bufferBytes 5 x.1).length) / 64 =
      ((Ty.wordEquiv 6).toFun x.2.1).toNat by omega, BitVec.ofNat_toNat, BitVec.setWidth_eq, (Ty.wordEquiv 6).left_inv]
  · contradiction

def Ctx8State.push (s : Ctx8State) (x : BitVec 8) : Ctx8State :=
  let block := s.pending ++ [x]
  if s.pending.length = 63 then ⟨SHA256.compressBytes s.h block, [], s.bytes + 1⟩
  else ⟨s.h, block, s.bytes + 1⟩

def ctx8Add (s : Ctx8State) (xs : Bytes) : Option Ctx8State :=
  if s.bytes + xs.length < 2^61 then some (xs.foldl Ctx8State.push s) else none

def ctx8Finalize (s : Ctx8State) : Hash256 :=
  SHA256.absorb s.h (s.pending ++ SHA256.padding s.bytes)

theorem Ctx8State.fold_bytes (s : Ctx8State) (xs : Bytes) :
    (xs.foldl push s).bytes = s.bytes + xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    unfold push
    split <;> simp <;> omega

theorem ctx8Add_valid {s t : Ctx8State} {xs : Bytes} (hs : s.Valid) (h : ctx8Add s xs = some t) :
    t.Valid := by
  unfold ctx8Add at h

  split at h
  · cases h
    rename_i hlt
    induction xs generalizing s with
    | nil => exact hs
    | cons x xs ih =>
      rw [List.length_cons] at hlt
      have := hs.1
      apply ih (s := s.push x)
      · unfold Ctx8State.Valid Ctx8State.push
        split <;> simp <;> constructor <;> omega
      · unfold Ctx8State.push
        split <;> simp <;> omega
  · contradiction

theorem ctx8Add_append (s : Ctx8State) (xs ys : Bytes) :
    ctx8Add s (xs ++ ys) = (ctx8Add s xs).bind (fun t => ctx8Add t ys) := by
  by_cases h : s.bytes + xs.length < 2^61
  · simp only [ctx8Add, List.length_append, List.foldl_append, h, ↓reduceIte, Option.bind_some,
      Ctx8State.fold_bytes, Nat.add_assoc]
  · have h' : ¬ s.bytes + (xs ++ ys).length < 2^61 := by
      rw [List.length_append]
      omega
    simp only [ctx8Add, h, h', ↓reduceIte, Option.bind_none]

theorem Ctx8State.fold_short (s : Ctx8State) (xs : Bytes) (h : s.pending.length + xs.length < 64) :
    xs.foldl push s = ⟨s.h, s.pending ++ xs, s.bytes + xs.length⟩ := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons] at h
    have short : s.pending.length ≠ 63 := by omega
    rw [List.foldl_cons, ih]
    · simp [push, short, Nat.add_assoc, Nat.add_comm 1]
    · simp [push, short]
      omega

/-- Starting at the IV gives the whole-message FIPS hash.
By `ctx8Add_append`, the result is independent of the chunk boundaries. -/
theorem ctx8Finalize_hashBytes (xs : Bytes) (h : xs.length < 2^61) :
    (ctx8Add ctx8Init xs).map ctx8Finalize = some (SHA256.hashBytes xs) := by
  have cont (s : Ctx8State) (hs : s.pending.length < 64) (ys rest : Bytes) :
      SHA256.absorb (ys.foldl Ctx8State.push s).h ((ys.foldl Ctx8State.push s).pending ++ rest) =
        SHA256.absorb s.h (s.pending ++ (ys ++ rest)) := by
    induction ys generalizing s with
    | nil => rfl
    | cons y ys ih =>
      rw [List.foldl_cons, ih _ (by
        unfold Ctx8State.push
        split <;> simp <;> omega)]
      unfold Ctx8State.push
      split
      · next full =>
        rw [List.nil_append, ← SHA256.absorb_block _ _ _ (by simp [full]), List.append_assoc]
        rfl
      · rw [List.append_assoc]
        rfl

  simp only [ctx8Add, ctx8Init, Nat.zero_add, h, ↓reduceIte, Option.map_some, ctx8Finalize,
    Ctx8State.fold_bytes]
  exact congrArg some (cont ctx8Init (by decide) xs (SHA256.padding xs.length))

end Simplicity
