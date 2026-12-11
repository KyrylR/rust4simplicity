/- Shared MSB-first cell semantics, bit and block I/O, and frame preservation. -/
import SimplicityCore.Verification.Common
import SimplicityCore.Spec.Translate
import SimplicityCore.Spec.Jets.Core
import SimplicityCore.Verification.Sha256

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common
open SimplicityCore.Verification.Sha256

namespace SimplicityCore.Verification.Jets

open simplicity_core

/-! ### 1. Scalar & array helpers -/

private theorem u32_shl_ok (x s : Std.U32) (hs : s.val < 32) :
    (x <<< s) = ok ⟨x.bv.shiftLeft s.val⟩ := by
  show UScalar.shiftLeft_UScalar _ s = _
  unfold UScalar.shiftLeft_UScalar UScalar.shiftLeft; simp [UScalarTy.numBits, hs]

private theorem u32_shr_ok (x s : Std.U32) (hs : s.val < 32) :
    (x >>> s) = ok ⟨x.bv.ushiftRight s.val⟩ := by
  show UScalar.shiftRight_UScalar _ s = _
  unfold UScalar.shiftRight_UScalar UScalar.shiftRight; simp [UScalarTy.numBits, hs]

theorem wrapping_add_no_wrap {x y : Std.U32} (h : x.val + y.val ≤ U32.max) :
    ∃ z, core.num.U32.wrapping_add x y = ok z ∧ z.val = x.val + y.val := by
  obtain ⟨z, hz, hbv⟩ := wrapping_add_bv x y
  refine ⟨z, hz, ?_⟩
  have hlt : x.val + y.val < 2 ^ 32 := by rw [u32_max_eq] at h; omega
  change z.bv.toNat = x.val + y.val
  rw [hbv, BitVec.toNat_add]; exact Nat.mod_eq_of_lt hlt

/-! ### 2. Shared MSB-first cell-array semantics (`bitAt`, `CellsMatch`) -/

/-- MSB-first bit accessor on a caller-owned byte slice: bit `pos` is bit
`7 - pos % 8` of byte `pos / 8` (and `false` out of bounds). -/
def bitAt (buf : Slice Std.U8) (pos : Nat) : Bool :=
  if h : pos / 8 < buf.length then (buf.val[pos / 8]'h).bv.getLsbD (7 - pos % 8) else false

/-- Agreement between a concrete MSB-first byte slice `buf` starting at bit
offset `start` and an abstract Bit Machine cell list `cs`: every defined cell
`some b` matches `bitAt buf (start + k)`, while undefined (`none`) padding
cells are unconstrained. -/
def CellsMatch (buf : Slice Std.U8) (start : Nat) (cs : List Simplicity.BitMachine.Cell) : Prop :=
  ∀ (k : Nat), k < cs.length → ∀ (b : Bool),
    cs[k]? = some (some b) → bitAt buf (start + k) = b

theorem CellsMatch.nil (buf : Slice Std.U8) (start : Nat) : CellsMatch buf start [] := by
  intro k hk; cases hk

theorem CellsMatch.replicate_none (buf : Slice Std.U8) (start n : Nat) :
    CellsMatch buf start (List.replicate n none) := by
  intro k hk b hget; rw [List.getElem?_eq_getElem hk, List.getElem_replicate] at hget; cases hget

theorem CellsMatch.singleton (buf : Slice Std.U8) (start : Nat) (b : Bool)
    (h : bitAt buf start = b) : CellsMatch buf start [some b] := by
  intro k hk b' hget
  obtain rfl : k = 0 := by simp at hk; omega
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
  cases hget; simpa only [Nat.add_zero] using h

theorem CellsMatch.append {buf : Slice Std.U8} {start : Nat}
    {cs₁ cs₂ : List Simplicity.BitMachine.Cell}
    (h₁ : CellsMatch buf start cs₁) (h₂ : CellsMatch buf (start + cs₁.length) cs₂) :
    CellsMatch buf start (cs₁ ++ cs₂) := by
  intro k hk b hget
  rw [List.getElem?_append] at hget
  split at hget
  · exact h₁ k ‹_› b hget
  · have h := h₂ (k - cs₁.length) (by rw [List.length_append] at hk; omega) b hget
    rwa [show start + cs₁.length + (k - cs₁.length) = start + k by omega] at h

theorem CellsMatch.append_left {buf : Slice Std.U8} {start : Nat}
    {cs₁ cs₂ : List Simplicity.BitMachine.Cell}
    (h : CellsMatch buf start (cs₁ ++ cs₂)) : CellsMatch buf start cs₁ := by
  intro k hk b hget
  exact h k (by rw [List.length_append]; omega) b (by rwa [List.getElem?_append_left hk])

theorem CellsMatch.append_right {buf : Slice Std.U8} {start : Nat}
    {cs₁ cs₂ : List Simplicity.BitMachine.Cell}
    (h : CellsMatch buf start (cs₁ ++ cs₂)) : CellsMatch buf (start + cs₁.length) cs₂ := by
  intro k hk b hget
  have h1 := h (cs₁.length + k) (by rw [List.length_append]; omega) b
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h1
  rw [Nat.add_assoc]; exact h1 hget

theorem CellsMatch.take {buf : Slice Std.U8} {start : Nat}
    {cs : List Simplicity.BitMachine.Cell} (n : Nat) (h : CellsMatch buf start cs) :
    CellsMatch buf start (cs.take n) := by
  intro k hk b hget
  rw [List.length_take] at hk
  rw [List.getElem?_take_of_lt (by omega)] at hget
  exact h k (by omega) b hget

theorem CellsMatch.congr_range {buf buf' : Slice Std.U8} {start : Nat}
    {cs : List Simplicity.BitMachine.Cell}
    (heq : ∀ k, k < cs.length → bitAt buf' (start + k) = bitAt buf (start + k))
    (h : CellsMatch buf start cs) : CellsMatch buf' start cs := by
  intro k hk b hget; rw [heq k hk]; exact h k hk b hget

theorem CellsMatch.copy_range {src_buf dst_buf : Slice Std.U8} {src dst : Nat}
    {cs : List Simplicity.BitMachine.Cell}
    (heq : ∀ k, k < cs.length → bitAt dst_buf (dst + k) = bitAt src_buf (src + k))
    (h : CellsMatch src_buf src cs) : CellsMatch dst_buf dst cs := by
  intro k hk b hget; rw [heq k hk]; exact h k hk b hget

private theorem decodePrefix_sum_step {X : Simplicity.Ty} {tag : Bool} {pad total : Nat}
    {rest tail : List Simplicity.BitMachine.Cell} {x : X.Sem}
    (htot : 1 + pad + X.bitSize = total)
    (htail : tail = (rest.drop pad).drop X.bitSize)
    (hbits : ∀ k b, k < X.bitSize →
      (Simplicity.BitMachine.encode x)[k]? = some (some b) → (rest.drop pad)[k]? = some (some b)) :
    tail = (some tag :: rest).drop total ∧
    ∀ k b, k < total →
      (some tag :: List.replicate pad none ++ Simplicity.BitMachine.encode x)[k]? = some (some b) →
      (some tag :: rest)[k]? = some (some b) := by
  refine ⟨?_, ?_⟩
  · rw [htail, List.drop_drop, show total = (pad + X.bitSize) + 1 by omega]; rfl
  · intro k b hk hget
    cases k with
    | zero => exact hget
    | succ k' =>
      simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_append,
        List.length_replicate] at hget ⊢
      split at hget
      · rw [List.getElem?_replicate] at hget; simp [‹k' < pad›] at hget
      · have h1 := hbits (k' - pad) b (by omega) hget
        rw [List.getElem?_drop] at h1
        rwa [show pad + (k' - pad) = k' by omega] at h1

private theorem decodePrefix_spec :
    ∀ {A : Simplicity.Ty} {cs : List Simplicity.BitMachine.Cell} {a : A.Sem}
      {tail : List Simplicity.BitMachine.Cell},
      Simplicity.BitMachine.decodePrefix A cs = some (a, tail) →
      tail = cs.drop A.bitSize ∧
      ∀ (k : Nat) (b : Bool), k < A.bitSize →
        (Simplicity.BitMachine.encode a)[k]? = some (some b) → cs[k]? = some (some b)
  | .unit, _, (), _, h => by cases h; exact ⟨rfl, fun _ _ hk => by simp at hk⟩
  | .sum A B, cs, _, _, h => by
      cases cs with
      | nil => simp [Simplicity.BitMachine.decodePrefix] at h
      | cons c rest =>
        cases c with
        | none => simp [Simplicity.BitMachine.decodePrefix] at h
        | some tag =>
          cases tag with
          | false =>
            simp only [Simplicity.BitMachine.decodePrefix] at h
            split at h
            · cases hd : Simplicity.BitMachine.decodePrefix A (rest.drop (Simplicity.Ty.padL A B)) with
              | none => simp [hd] at h
              | some p =>
                rcases p with ⟨v, t'⟩
                simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                obtain ⟨ht, hb⟩ := decodePrefix_spec hd
                exact decodePrefix_sum_step (Simplicity.Ty.padL_bitSize A B) ht hb
            · cases h
          | true =>
            simp only [Simplicity.BitMachine.decodePrefix] at h
            split at h
            · cases hd : Simplicity.BitMachine.decodePrefix B (rest.drop (Simplicity.Ty.padR A B)) with
              | none => simp [hd] at h
              | some p =>
                rcases p with ⟨v, t'⟩
                simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                obtain ⟨ht, hb⟩ := decodePrefix_spec hd
                exact decodePrefix_sum_step (Simplicity.Ty.padR_bitSize A B) ht hb
            · cases h
  | .prod A B, cs, _, _, h => by
      simp only [Simplicity.BitMachine.decodePrefix] at h
      cases ha : Simplicity.BitMachine.decodePrefix A cs with
      | none => simp [ha] at h
      | some p =>
        rcases p with ⟨a, rest⟩; simp only [ha, Option.bind_some] at h
        cases hb : Simplicity.BitMachine.decodePrefix B rest with
        | none => simp [hb] at h
        | some q =>
          rcases q with ⟨b, t'⟩
          simp only [hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          obtain ⟨hrest, hbitsA⟩ := decodePrefix_spec ha
          obtain ⟨htail, hbitsB⟩ := decodePrefix_spec hb
          refine ⟨by rw [htail, hrest, List.drop_drop]; rfl, fun k x hk hget => ?_⟩
          simp only [Simplicity.BitMachine.encode, List.getElem?_append,
            Simplicity.BitMachine.encode_length] at hget
          split at hget
          · exact hbitsA k x ‹_› hget
          · have h1 := hbitsB (k - A.bitSize) x (by simp [Simplicity.Ty.bitSize] at hk; omega) hget
            rw [hrest, List.getElem?_drop] at h1
            rwa [show A.bitSize + (k - A.bitSize) = k by omega] at h1

/-- If a concrete cell slice matches `cs` and `decode A cs = some a`, then the
same slice matches the canonical Bit Machine encoding `encode a`. -/
theorem CellsMatch.of_decode {buf : Slice Std.U8} {start : Nat} {A : Simplicity.Ty}
    {cs : List Simplicity.BitMachine.Cell} {a : A.Sem}
    (hmatch : CellsMatch buf start cs) (hdec : Simplicity.BitMachine.decode A cs = some a) :
    CellsMatch buf start (Simplicity.BitMachine.encode a) := by
  simp only [Simplicity.BitMachine.decode] at hdec
  cases hd : Simplicity.BitMachine.decodePrefix A cs with
  | none => simp [hd] at hdec
  | some p =>
    rcases p with ⟨a', tail⟩
    cases tail with
    | cons _ _ => simp [hd] at hdec
    | nil =>
      simp only [hd, Option.some.injEq] at hdec; subst hdec
      have hlen := Simplicity.BitMachine.decodePrefix_length hd
      simp only [List.length_nil, Nat.add_zero] at hlen
      intro k hk b hget
      rw [Simplicity.BitMachine.encode_length] at hk
      exact hmatch k (by omega) b ((decodePrefix_spec hd).2 k b hk hget)

/-! ### 3. Pure byte bit-manipulation and word/Hash256 encoding bridges -/

theorem u8_getLsbD_0_eq_mod (x : Std.U8) : x.bv.getLsbD 0 = (x.val % 2 == 1) := by
  change Nat.testBit x.val 0 = (x.val % 2 == 1)
  by_cases h : x.val % 2 = 1 <;> simp [Nat.testBit_zero, h]

theorem u8_and_1_eq (x : Std.U8) :
    (x &&& 1#u8) = if x.bv.getLsbD 0 then 1#u8 else 0#u8 := by
  rw [u8_eq_iff]; apply BitVec.eq_of_getLsbD_eq; intro j hj
  change (x.bv &&& 1#8).getLsbD j = _; rw [BitVec.getLsbD_and]
  cases j with
  | zero => cases x.bv.getLsbD 0 <;> simp
  | succ j' =>
    have h1 : (1#8 : BitVec 8).getLsbD (j' + 1) = false := by simp [BitVec.getLsbD, Nat.testBit_succ]
    cases x.bv.getLsbD 0 <;> simp [h1]

/-- Pure-kernel bit-update lemma: updating bit `s < 8` of byte `x` via
`(x &&& ~~~(1 <<< s)) ||| ((bit &&& 1) <<< s)` sets bit `s` to `bit.val % 2 == 1`
and leaves every other bit `j < 8` (`j ≠ s`) unchanged. -/
theorem set_bit_byte_getLsbD (x bit : Std.U8) (s j : Nat) (hs : s < 8) (hj : j < 8) :
    (((x &&& ~~~ (⟨(1#u8).bv.shiftLeft s⟩ : Std.U8)) |||
      (⟨(bit &&& 1#u8).bv.shiftLeft s⟩ : Std.U8)).bv).getLsbD j =
      if j = s then (bit.val % 2 == 1) else x.bv.getLsbD j := by
  change ((x.bv &&& ~~~((1#8) <<< s)) ||| ((bit.bv &&& 1#8) <<< s)).getLsbD j = _
  rw [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and]
  simp only [hj, decide_true, Bool.true_and]
  have h1_pos : ∀ k, 0 < k → (1#8 : BitVec 8).getLsbD k = false := by
    intro k hk; cases k with | zero => omega | succ k' => simp [BitVec.getLsbD, Nat.testBit_succ]
  by_cases hjs : j = s
  · subst hjs
    simp only [Nat.lt_irrefl, decide_false, Nat.sub_self, show (1#8 : BitVec 8).getLsbD 0 = true from rfl,
      Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_or, Bool.true_and, Bool.and_true, ↓reduceIte]
    exact u8_getLsbD_0_eq_mod bit
  · simp only [hjs, ↓reduceIte]
    by_cases hlt : j < s
    · simp [hlt]
    · simp [hlt, h1_pos (j - s) (by omega)]

/-- Universal MSB-first bridge between `CellsMatch` and `encode ((Ty.wordEquiv n).invFun w)`. -/
theorem cellsMatch_word_iff (buf : Slice Std.U8) (start n : Nat) (w : BitVec (2 ^ n)) :
    CellsMatch buf start (Simplicity.BitMachine.encode ((Simplicity.Ty.wordEquiv n).invFun w)) ↔
      ∀ k, k < 2 ^ n → bitAt buf (start + k) = w.getLsbD (2 ^ n - 1 - k) := by
  constructor
  · intro h k hk
    have hget : (Simplicity.BitMachine.encode ((Simplicity.Ty.wordEquiv n).invFun w))[k]? =
        some (some (w.getLsbD (2 ^ n - 1 - k))) := by
      rw [List.getElem?_eq_getElem (by rw [Simplicity.BitMachine.encode_word_length]; exact hk),
        Simplicity.BitMachine.encode_wordEquiv_bit n w k hk]
    exact h k (by rw [Simplicity.BitMachine.encode_word_length]; exact hk) _ hget
  · intro h k hk b hget
    rw [Simplicity.BitMachine.encode_word_length] at hk
    rw [List.getElem?_eq_getElem (by rw [Simplicity.BitMachine.encode_word_length]; exact hk),
      Simplicity.BitMachine.encode_wordEquiv_bit n w k hk] at hget
    cases hget; exact h k hk

theorem cellsMatch_bit_iff (buf : Slice Std.U8) (start : Nat)
    (x : (Simplicity.Ty.word 0).Sem) :
    CellsMatch buf start (Simplicity.BitMachine.encode x) ↔
      bitAt buf start = Simplicity.CoreJet.toBit x := by
  cases x with
  | inl u => cases u; exact ⟨fun h => h 0 (by decide) false rfl, CellsMatch.singleton _ _ _⟩
  | inr u => cases u; exact ⟨fun h => h 0 (by decide) true rfl, CellsMatch.singleton _ _ _⟩

private def hash256Words (h : Simplicity.Hash256) : List (BitVec 32) :=
  [h.w0, h.w1, h.w2, h.w3, h.w4, h.w5, h.w6, h.w7]

private theorem hash256_toBitVec_word (h : Simplicity.Hash256) (i : Nat) (hi : i < 8)
    (k : Nat) (hk : k < 32) :
    h.toBitVec.getLsbD (255 - (32 * i + k)) =
      ((hash256Words h)[i]'(by simp [hash256Words]; exact hi)).getLsbD (31 - k) := by
  conv_rhs => rw [← Simplicity.Hash256.ofBitVec_toBitVec h]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    simp only [hash256Words, Simplicity.Hash256.ofBitVec, List.getElem_cons_zero,
      List.getElem_cons_succ, BitVec.getLsbD_extractLsb',
      decide_eq_true (show 31 - k < 32 by omega), Bool.true_and]
    congr 1; omega

private theorem hash256_toBytes_getElem (h : Simplicity.Hash256) (i : Nat) (hi : i < 32) :
    h.toBytes[i]'(by rw [Simplicity.Hash256.toBytes_length]; exact hi) =
      ((hash256Words h)[i / 4]'(by simp [hash256Words]; omega)).extractLsb' (8 * (3 - i % 4)) 8 := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => rfl
  | _ + 32 => omega

theorem hash256_toBitVec_byte (h : Simplicity.Hash256) (i : Nat) (hi : i < 32)
    (k : Nat) (hk : k < 8) :
    h.toBitVec.getLsbD (255 - (8 * i + k)) =
      (h.toBytes[i]'(by rw [Simplicity.Hash256.toBytes_length]; exact hi)).getLsbD (7 - k) := by
  rw [hash256_toBytes_getElem h i hi, BitVec.getLsbD_extractLsb',
    decide_eq_true (by omega), Bool.true_and]
  have hw := hash256_toBitVec_word h (i / 4) (by omega) (8 * (i % 4) + k) (by omega)
  rw [show 32 * (i / 4) + (8 * (i % 4) + k) = 8 * i + k by omega,
      show 31 - (8 * (i % 4) + k) = 8 * (3 - i % 4) + (7 - k) by omega] at hw
  exact hw

private theorem hash256Words_toHash256 (arr : Array Std.U32 8#usize) (i : Nat) (hi : i < 8) :
    (hash256Words (toHash256 arr))[i]'(by simp [hash256Words]; exact hi) =
      (arr.val[i]'(by rw [arr.property]; exact hi)).bv := by
  match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl

private theorem hash256_eq_of_words {h₁ h₂ : Simplicity.Hash256}
    (hw : ∀ i (hi : i < 8),
      (hash256Words h₁)[i]'(by simp [hash256Words]; exact hi) =
      (hash256Words h₂)[i]'(by simp [hash256Words]; exact hi)) :
    h₁ = h₂ := by
  cases h₁; cases h₂
  have h0 := hw 0 (by decide); have h1 := hw 1 (by decide)
  have h2 := hw 2 (by decide); have h3 := hw 3 (by decide)
  have h4 := hw 4 (by decide); have h5 := hw 5 (by decide)
  have h6 := hw 6 (by decide); have h7 := hw 7 (by decide)
  simp only [hash256Words, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4 h5 h6 h7
  subst h0 h1 h2 h3 h4 h5 h6 h7; rfl

/-! ### 4. Cell I/O refinement and panic-freedom -/

/-- Exact refinement of `bits_fit`: returns `true` iff `e ≤ 8 * len`. -/
theorem bits_fit_refines (len : Std.Usize) (e : Std.U32) :
    jets.bits_fit len e = ok (decide (e.val ≤ 8 * len.val)) := by
  unfold jets.bits_fit
  by_cases h0 : e = 0#u32
  · subst h0; simp only [↓reduceIte, ok.injEq]; exact (decide_eq_true (Nat.zero_le _)).symm
  · simp only [h0, ↓reduceIte]
    have hpos : 0 < e.val := by
      by_contra h; apply h0; rw [u32_eq_iff]; change e.val = 0; omega
    obtain ⟨i, hi, hi_val⟩ := u32_sub_ok (x := e) (y := 1#u32) (by change 1 ≤ e.val; omega)
    obtain ⟨i1, hi1, hi1_val⟩ := u32_div_ok i (y := 8#u32) (by decide)
    rw [hi, bind_tc_ok, hi1, bind_tc_ok]; simp only [lift, bind_tc_ok, ok.injEq, decide_eq_decide]
    show (UScalar.cast .Usize i1).val < len.val ↔ e.val ≤ 8 * len.val
    rw [U32.cast_Usize_val_eq, hi1_val, hi_val]
    change (e.val - 1) / 8 < len.val ↔ e.val ≤ 8 * len.val; omega

theorem bits_fit_total (len : Std.Usize) (e : Std.U32) : ∃ b, jets.bits_fit len e = ok b :=
  ⟨_, bits_fit_refines len e⟩

/-- Exact refinement of `range_fits`: returns `true` iff `pos + n ≤ min (8 * len) U32.max`. -/
theorem range_fits_refines (len : Std.Usize) (pos n : Std.U32) :
    jets.range_fits len pos n = ok (decide (pos.val + n.val ≤ min (8 * len.val) U32.max)) := by
  unfold jets.range_fits
  obtain ⟨o, ho, ho_spec⟩ := u32_checked_add_spec pos n
  rw [ho, bind_tc_ok]
  by_cases hle : pos.val + n.val ≤ U32.max
  · rw [if_pos hle] at ho_spec; obtain ⟨e, rfl, he⟩ := ho_spec; dsimp only
    rw [bits_fit_refines, he]; congr 1; simp only [decide_eq_decide]; omega
  · rw [if_neg hle] at ho_spec; subst ho_spec; dsimp only
    simp only [ok.injEq]; exact (decide_eq_false (by omega)).symm

theorem range_fits_total (len : Std.Usize) (pos n : Std.U32) :
    ∃ b, jets.range_fits len pos n = ok b := ⟨_, range_fits_refines len pos n⟩

/-- Exact refinement of `read_bit`. -/
theorem read_bit_refines (cells : Slice Std.U8) (pos : Std.U32) :
    jets.read_bit cells pos =
      if pos.val < 8 * cells.length then
        ok (core.result.Result.Ok (if bitAt cells pos.val then 1#u8 else 0#u8))
      else
        ok (core.result.Result.Err jets.JetError.OutOfBounds) := by
  unfold jets.read_bit
  obtain ⟨i, hi, hi_val⟩ := u32_div_ok pos (y := 8#u32) (by decide)
  rw [hi, bind_tc_ok]; simp only [lift, slice_len_ok, bind_tc_ok]
  have hcast : (UScalar.cast .Usize i).val = pos.val / 8 := by rw [U32.cast_Usize_val_eq, hi_val]; rfl
  by_cases hlt : pos.val < 8 * cells.length
  · have hdiv : pos.val / 8 < cells.length := by omega
    have hnotge : ¬ (UScalar.cast .Usize i ≥ Slice.len cells) := by
      show ¬ ((Slice.len cells).val ≤ (UScalar.cast .Usize i).val); rw [Slice.len_val, hcast]; omega
    simp only [hlt, hnotge, ↓reduceIte]
    have hget := slice_index_eq cells hcast hdiv
    obtain ⟨i3, hi3, hi3_val⟩ := u32_rem_ok pos (y := 8#u32) (by decide)
    obtain ⟨i4, hi4, hi4_val⟩ := u32_sub_ok (x := 7#u32) (y := i3) (by
      change i3.val ≤ 7; rw [hi3_val]; change pos.val % 8 ≤ 7; omega)
    have hi4_eq : i4.val = 7 - pos.val % 8 := by rw [hi4_val, hi3_val]; rfl
    have hshr : (cells.val[pos.val / 8]'hdiv >>> i4) =
        ok ⟨(cells.val[pos.val / 8]'hdiv).bv.ushiftRight i4.val⟩ := by
      show UScalar.shiftRight_UScalar _ i4 = _
      unfold UScalar.shiftRight_UScalar UScalar.shiftRight
      simp [UScalarTy.numBits, show i4.val < 8 by omega]
    rw [hget, bind_tc_ok, hi3, bind_tc_ok, hi4, bind_tc_ok, hshr, bind_tc_ok]
    congr 2; rw [u8_and_1_eq]
    have hbit : (⟨(cells.val[pos.val / 8]'hdiv).bv.ushiftRight i4.val⟩ : Std.U8).bv.getLsbD 0 =
        bitAt cells pos.val := by
      simp only [bitAt, hdiv, ↓reduceDIte]
      change ((cells.val[pos.val / 8]'hdiv).bv >>> i4.val).getLsbD 0 = _
      rw [BitVec.getLsbD_ushiftRight, hi4_eq, Nat.add_zero]
    rw [hbit]
  · have hge : UScalar.cast .Usize i ≥ Slice.len cells := by
      show (Slice.len cells).val ≤ (UScalar.cast .Usize i).val; rw [Slice.len_val, hcast]; omega
    simp [hlt, hge]

theorem read_bit_total (cells : Slice Std.U8) (pos : Std.U32) :
    ∃ res, jets.read_bit cells pos = ok res := by rw [read_bit_refines]; split <;> exact ⟨_, rfl⟩

/-- Exact refinement of `write_bit` with single-bit frame preservation. -/
theorem write_bit_refines (cells : Slice Std.U8) (pos : Std.U32) (bit : Std.U8) :
    ∃ res cells', jets.write_bit cells pos bit = ok (res, cells') ∧
      if pos.val < 8 * cells.length then
        res = core.result.Result.Ok () ∧ cells'.length = cells.length ∧
        bitAt cells' pos.val = (bit.val % 2 == 1) ∧
        ∀ q, q ≠ pos.val → bitAt cells' q = bitAt cells q
      else
        res = core.result.Result.Err jets.JetError.OutOfBounds ∧ cells' = cells := by
  unfold jets.write_bit
  obtain ⟨i, hi, hi_val⟩ := u32_div_ok pos (y := 8#u32) (by decide)
  rw [hi, bind_tc_ok]; simp only [lift, slice_len_ok, bind_tc_ok]
  have hcast : (UScalar.cast .Usize i).val = pos.val / 8 := by rw [U32.cast_Usize_val_eq, hi_val]; rfl
  by_cases hlt : pos.val < 8 * cells.length
  · have hdiv : pos.val / 8 < cells.length := by omega
    have hnotge : ¬ (UScalar.cast .Usize i ≥ Slice.len cells) := by
      show ¬ ((Slice.len cells).val ≤ (UScalar.cast .Usize i).val); rw [Slice.len_val, hcast]; omega
    simp only [hnotge, ↓reduceIte]
    obtain ⟨i2, hi2, hi2_val⟩ := u32_rem_ok pos (y := 8#u32) (by decide)
    obtain ⟨shift, hshift, hshift_val⟩ := u32_sub_ok (x := 7#u32) (y := i2) (by
      change i2.val ≤ 7; rw [hi2_val]; change pos.val % 8 ≤ 7; omega)
    have hshift_eq : shift.val = 7 - pos.val % 8 := by rw [hshift_val, hi2_val]; rfl
    have hshift_lt : shift.val < 8 := by omega
    have hshl1 : (1#u8 <<< shift) = ok ⟨(1#u8).bv.shiftLeft shift.val⟩ := by
      show UScalar.shiftLeft_UScalar _ shift = _
      unfold UScalar.shiftLeft_UScalar UScalar.shiftLeft; simp [UScalarTy.numBits, hshift_lt]
    have hshl2 : ((bit &&& 1#u8) <<< shift) = ok ⟨(bit &&& 1#u8).bv.shiftLeft shift.val⟩ := by
      show UScalar.shiftLeft_UScalar _ shift = _
      unfold UScalar.shiftLeft_UScalar UScalar.shiftLeft; simp [UScalarTy.numBits, hshift_lt]
    have hget := slice_index_eq cells hcast hdiv
    set newByte : Std.U8 :=
      (cells.val[pos.val / 8]'hdiv &&& ~~~ (⟨(1#u8).bv.shiftLeft shift.val⟩ : Std.U8)) |||
      (⟨(bit &&& 1#u8).bv.shiftLeft shift.val⟩ : Std.U8)
    have hupd : Slice.update cells (UScalar.cast .Usize i) newByte =
        ok (cells.set (UScalar.cast .Usize i) newByte) := by
      simp only [Slice.update, hcast, List.getElem?_eq_getElem hdiv, Slice.set, Slice.setAtNat]
    rw [hi2, bind_tc_ok, hshift, bind_tc_ok, hshl1, bind_tc_ok, hget, bind_tc_ok,
        hshl2, bind_tc_ok, hupd, bind_tc_ok]
    refine ⟨core.result.Result.Ok (), cells.set (UScalar.cast .Usize i) newByte, rfl, ?_⟩
    rw [if_pos hlt]
    have hlen' : (cells.set (UScalar.cast .Usize i) newByte).length = cells.length :=
      Slice.set_length _ _ _
    refine ⟨rfl, hlen', ?_, ?_⟩
    · have hdiv' : pos.val / 8 < (cells.set (UScalar.cast .Usize i) newByte).length := by omega
      simp only [bitAt, hdiv', ↓reduceDIte]
      have hsel : (cells.set (UScalar.cast .Usize i) newByte).val[pos.val / 8]'hdiv' = newByte := by
        simp [Slice.set_val_eq, hcast]
      rw [hsel, ← hshift_eq]
      simpa only [↓reduceIte] using
        set_bit_byte_getLsbD (cells.val[pos.val / 8]'hdiv) bit shift.val shift.val hshift_lt hshift_lt
    · intro q hq
      by_cases hqdiv : q / 8 < cells.length
      · have hqdiv' : q / 8 < (cells.set (UScalar.cast .Usize i) newByte).length := by omega
        simp only [bitAt, hqdiv, hqdiv', ↓reduceDIte]
        by_cases hsame : q / 8 = pos.val / 8
        · have hsel : (cells.set (UScalar.cast .Usize i) newByte).val[q / 8]'hqdiv' = newByte := by
            simp [Slice.set_val_eq, hcast, hsame]
          rw [hsel, set_bit_byte_getLsbD _ _ _ _ hshift_lt (by omega),
            if_neg (by rw [hshift_eq]; omega)]
          congr 2; simp [hsame]
        · simp [Slice.set_val_eq, hcast, Ne.symm hsame]
      · have hqdiv' : ¬ (q / 8 < (cells.set (UScalar.cast .Usize i) newByte).length) := by omega
        simp only [bitAt, hqdiv, hqdiv', ↓reduceDIte]
  · have hge : UScalar.cast .Usize i ≥ Slice.len cells := by
      show (Slice.len cells).val ≤ (UScalar.cast .Usize i).val; rw [Slice.len_val, hcast]; omega
    exact ⟨core.result.Result.Err jets.JetError.OutOfBounds, cells,
      by simp [hge], by rw [if_neg hlt]; exact ⟨rfl, rfl⟩⟩

theorem write_bit_total (cells : Slice Std.U8) (pos : Std.U32) (bit : Std.U8) :
    ∃ res cells', jets.write_bit cells pos bit = ok (res, cells') :=
  let ⟨res, cells', h, _⟩ := write_bit_refines cells pos bit; ⟨res, cells', h⟩

private theorem shl1_or_bit_getLsbD (acc : BitVec 32) (b : Bool) (j : Nat) (hj : j < 32) :
    ((acc <<< 1) ||| (UScalar.cast .U32 (if b then 1#u8 else 0#u8)).bv).getLsbD j =
      if j = 0 then b else acc.getLsbD (j - 1) := by
  have hcast : (UScalar.cast .U32 (if b then 1#u8 else 0#u8)).bv = if b then 1#32 else 0#32 := by
    cases b <;> decide
  rw [hcast, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  cases j with
  | zero => cases b <;> simp
  | succ j' => cases b <;> simp [hj]

/-- Exact refinement of `read_be` for any `n ≤ 32` (reused by `read_u32` and `read_bytes_64`). -/
theorem read_be_refines (cells : Slice Std.U8) (pos n : Std.U32) (hn : n.val ≤ 32) :
    ∃ res, jets.read_be cells pos n = ok res ∧
      if pos.val + n.val ≤ min (8 * cells.length) U32.max then
        ∃ v, res = core.result.Result.Ok v ∧
          ∀ j, j < 32 → v.bv.getLsbD j =
            if j < n.val then bitAt cells (pos.val + n.val - 1 - j) else false
      else
        res = core.result.Result.Err jets.JetError.OutOfBounds := by
  unfold jets.read_be
  obtain ⟨o, ho, ho_spec⟩ := u32_checked_add_spec pos n
  rw [ho, bind_tc_ok]
  by_cases hu32 : pos.val + n.val ≤ U32.max
  · rw [if_pos hu32] at ho_spec; obtain ⟨e, rfl, he⟩ := ho_spec; dsimp only
    simp only [slice_len_ok, bind_tc_ok, bits_fit_refines, Slice.len_val]
    by_cases hfit : e.val ≤ 8 * cells.length
    · have hok : pos.val + n.val ≤ min (8 * cells.length) U32.max := by omega
      simp only [decide_eq_true hfit, ↓reduceIte, hok]
      have hloop :
          jets.read_be_loop cells e 0#u32 pos ⦃ fun (res, acc') =>
            res = core.result.Result.Ok () ∧
            ∀ j, j < 32 → acc'.bv.getLsbD j =
              if j < n.val then bitAt cells (pos.val + n.val - 1 - j) else false ⦄ := by
        unfold jets.read_be_loop
        apply loop.spec_decr_nat
          (measure := fun (_, pK) => e.val - pK.val)
          (inv := fun (accK, pK) =>
            pos.val ≤ pK.val ∧ pK.val ≤ e.val ∧
            ∀ j, j < 32 → accK.bv.getLsbD j =
              if j < pK.val - pos.val then bitAt cells (pK.val - 1 - j) else false)
        · rintro ⟨accK, pK⟩ ⟨hp_ge, hp_le, hacc⟩
          unfold jets.read_be_loop.body
          by_cases hlt : pK < e
          · have hlt' : pK.val < e.val := by simpa using hlt
            simp only [hlt, ↓reduceIte]
            rw [read_bit_refines, if_pos (by omega), bind_tc_ok]
            obtain ⟨p1, hp1, hp1_val⟩ := u32_add_ok (x := pK) (y := 1#u32) (by
              have := u32_val_le_max e; change pK.val + 1 ≤ U32.max; omega)
            change p1.val = pK.val + 1 at hp1_val
            simp only [u32_shl_ok accK 1#u32 (by decide), lift, hp1, bind_tc_ok, WP.spec_ok]
            refine ⟨⟨by omega, by omega, fun j hj => ?_⟩, by omega⟩
            change ((accK.bv <<< 1) ||| (UScalar.cast .U32 (if bitAt cells pK.val then 1#u8 else 0#u8)).bv).getLsbD j = _
            rw [shl1_or_bit_getLsbD accK.bv _ j hj]
            by_cases hj0 : j = 0
            · subst hj0; simp [show 0 < p1.val - pos.val by omega, show p1.val - 1 = pK.val by omega]
            · rw [if_neg hj0, hacc (j - 1) (by omega)]
              by_cases hjk : j < p1.val - pos.val
              · rw [if_pos (by omega), if_pos hjk]; congr 1; omega
              · rw [if_neg (by omega), if_neg hjk]
          · have hpeq : pK.val = e.val := by simp at hlt; omega
            simp only [hlt, ↓reduceIte, WP.spec_ok]
            exact ⟨trivial, fun j hj => by rw [hacc j hj, hpeq, he]; simp⟩
        · exact ⟨Nat.le_refl _, by omega, fun j hj => by simp⟩
      obtain ⟨⟨res, acc'⟩, hloop_eq, rfl, hacc'⟩ := WP.spec_imp_exists hloop
      rw [hloop_eq, bind_tc_ok]
      exact ⟨core.result.Result.Ok acc', rfl, acc', rfl, hacc'⟩
    · exact ⟨core.result.Result.Err jets.JetError.OutOfBounds,
        by simp [decide_eq_false hfit], by rw [if_neg (by omega)]⟩
  · rw [if_neg hu32] at ho_spec; subst ho_spec
    exact ⟨_, rfl, by rw [if_neg (by omega)]⟩

/-- Exact refinement of `read_u32`. -/
theorem read_u32_refines (cells : Slice Std.U8) (pos : Std.U32) :
    ∃ res, jets.read_u32 cells pos = ok res ∧
      if pos.val + 32 ≤ min (8 * cells.length) U32.max then
        ∃ v, res = core.result.Result.Ok v ∧
          ∀ k, k < 32 → v.bv.getLsbD (31 - k) = bitAt cells (pos.val + k)
      else
        res = core.result.Result.Err jets.JetError.OutOfBounds := by
  unfold jets.read_u32
  obtain ⟨res, hrun, hspec⟩ := read_be_refines cells pos 32#u32 (by decide)
  refine ⟨res, hrun, ?_⟩
  have h32 : (32#u32).val = 32 := rfl
  simp only [h32] at hspec
  split at hspec
  · rw [if_pos ‹_›]; obtain ⟨v, rfl, hv⟩ := hspec
    refine ⟨v, rfl, fun k hk => ?_⟩
    have h1 := hv (31 - k) (by omega); rw [if_pos (by omega)] at h1
    rwa [show pos.val + 32 - 1 - (31 - k) = pos.val + k by omega] at h1
  · rw [if_neg ‹_›]; exact hspec

theorem read_u32_total (cells : Slice Std.U8) (pos : Std.U32) :
    ∃ res, jets.read_u32 cells pos = ok res :=
  let ⟨res, h, _⟩ := read_u32_refines cells pos; ⟨res, h⟩

private theorem cast_u8_shr31_mod2 (v : Std.U32) :
    ((UScalar.cast .U8 (⟨v.bv.ushiftRight (31#u32).val⟩ : Std.U32)).val % 2 == 1) = v.bv.getLsbD 31 := by
  rw [← u8_getLsbD_0_eq_mod]
  change (BitVec.setWidth 8 (v.bv >>> 31)).getLsbD 0 = v.bv.getLsbD 31
  rw [BitVec.getLsbD_setWidth, decide_eq_true (by decide), Bool.true_and,
    BitVec.getLsbD_ushiftRight, Nat.add_zero]

/-- Exact refinement of `write_u32` with range preservation outside `[pos, pos + 32)`. -/
theorem write_u32_refines (cells : Slice Std.U8) (pos val : Std.U32) :
    ∃ res cells', jets.write_u32 cells pos val = ok (res, cells') ∧
      if pos.val + 32 ≤ min (8 * cells.length) U32.max then
        res = core.result.Result.Ok () ∧ cells'.length = cells.length ∧
        (∀ k, k < 32 → bitAt cells' (pos.val + k) = val.bv.getLsbD (31 - k)) ∧
        (∀ q, (q < pos.val ∨ pos.val + 32 ≤ q) → bitAt cells' q = bitAt cells q)
      else
        res = core.result.Result.Err jets.JetError.OutOfBounds ∧ cells' = cells := by
  unfold jets.write_u32
  obtain ⟨o, ho, ho_spec⟩ := u32_checked_add_spec pos 32#u32
  rw [ho, bind_tc_ok]
  change (if pos.val + 32 ≤ U32.max then _ else _) at ho_spec
  by_cases hu32 : pos.val + 32 ≤ U32.max
  · rw [if_pos hu32] at ho_spec; obtain ⟨e, rfl, he⟩ := ho_spec; dsimp only
    change e.val = pos.val + 32 at he
    simp only [slice_len_ok, bind_tc_ok, bits_fit_refines, Slice.len_val]
    by_cases hfit : e.val ≤ 8 * cells.length
    · have hok : pos.val + 32 ≤ min (8 * cells.length) U32.max := by omega
      simp only [decide_eq_true hfit, ↓reduceIte]
      have hloop :
          jets.write_u32_loop cells e pos val ⦃ fun (res, cells') =>
            res = core.result.Result.Ok () ∧ cells'.length = cells.length ∧
            (∀ k, k < 32 → bitAt cells' (pos.val + k) = val.bv.getLsbD (31 - k)) ∧
            (∀ q, (q < pos.val ∨ pos.val + 32 ≤ q) → bitAt cells' q = bitAt cells q) ⦄ := by
        unfold jets.write_u32_loop
        apply loop.spec_decr_nat
          (measure := fun (_, pK, _) => e.val - pK.val)
          (inv := fun (cellsK, pK, vK) =>
            pos.val ≤ pK.val ∧ pK.val ≤ e.val ∧ cellsK.length = cells.length ∧
            vK.bv = val.bv <<< (pK.val - pos.val) ∧
            (∀ k, k < pK.val - pos.val → bitAt cellsK (pos.val + k) = val.bv.getLsbD (31 - k)) ∧
            (∀ q, (q < pos.val ∨ pK.val ≤ q) → bitAt cellsK q = bitAt cells q))
        · rintro ⟨cellsK, pK, vK⟩ ⟨hp_ge, hp_le, hlenK, hvK, hwr, hpres⟩
          unfold jets.write_u32_loop.body
          by_cases hlt : pK < e
          · have hlt' : pK.val < e.val := by simpa using hlt
            simp only [hlt, ↓reduceIte, u32_shr_ok vK 31#u32 (by decide), lift, bind_tc_ok]
            obtain ⟨r, cells1, hwb, hwb_spec⟩ :=
              write_bit_refines cellsK pK (UScalar.cast .U8 (⟨vK.bv.ushiftRight (31#u32).val⟩ : Std.U32))
            rw [if_pos (by omega)] at hwb_spec
            obtain ⟨rfl, hlen1, hbit1, hpres1⟩ := hwb_spec
            rw [hwb, bind_tc_ok]; simp only [uncurry]
            obtain ⟨p1, hp1, hp1_val⟩ := u32_add_ok (x := pK) (y := 1#u32) (by
              have := u32_val_le_max e; change pK.val + 1 ≤ U32.max; omega)
            change p1.val = pK.val + 1 at hp1_val
            simp only [u32_shl_ok vK 1#u32 (by decide), hp1, bind_tc_ok, WP.spec_ok]
            refine ⟨⟨by omega, by omega, hlen1.trans hlenK, ?_, ?_, ?_⟩, by omega⟩
            · apply BitVec.eq_of_getLsbD_eq; intro j hj
              change (vK.bv <<< 1).getLsbD j = (val.bv <<< (p1.val - pos.val)).getLsbD j
              rw [hvK, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
              by_cases hj1 : j < 1
              · simp [hj1, show j < p1.val - pos.val by omega]
              · by_cases hjp : j - 1 < pK.val - pos.val
                · simp [hj1, hjp, show j < p1.val - pos.val by omega]
                · simp [hj, hj1, hjp, show j - 1 < 32 by omega, show ¬ (j < p1.val - pos.val) by omega,
                    show j - 1 - (pK.val - pos.val) = j - (p1.val - pos.val) by omega]
            · intro k hk
              by_cases hkeq : k = pK.val - pos.val
              · rw [show pos.val + k = pK.val by omega, hbit1, cast_u8_shr31_mod2, hvK,
                  BitVec.getLsbD_shiftLeft]
                simp [show ¬ (31 < pK.val - pos.val) by omega, hkeq]
              · rw [hpres1 _ (by omega)]; exact hwr k (by omega)
            · intro q hq; rw [hpres1 q (by omega), hpres q (by omega)]
          · have hpeq : pK.val = e.val := by simp at hlt; omega
            simp only [hlt, ↓reduceIte, WP.spec_ok]
            exact ⟨trivial, hlenK, fun k hk => hwr k (by omega), fun q hq => hpres q (by omega)⟩
        · exact ⟨Nat.le_refl _, by omega, rfl, by simp, fun k hk => by omega, fun _ _ => rfl⟩
      obtain ⟨⟨res, cells'⟩, hloop_eq, hpost⟩ := WP.spec_imp_exists hloop
      exact ⟨res, cells', hloop_eq, by rw [if_pos hok]; exact hpost⟩
    · exact ⟨core.result.Result.Err jets.JetError.OutOfBounds, cells,
        by simp [decide_eq_false hfit], by rw [if_neg (by omega)]; exact ⟨rfl, rfl⟩⟩
  · rw [if_neg hu32] at ho_spec; subst ho_spec
    exact ⟨core.result.Result.Err jets.JetError.OutOfBounds, cells, rfl,
      by rw [if_neg (by omega)]; exact ⟨rfl, rfl⟩⟩

theorem write_u32_total (cells : Slice Std.U8) (pos val : Std.U32) :
    ∃ res cells', jets.write_u32 cells pos val = ok (res, cells') :=
  let ⟨res, cells', h, _⟩ := write_u32_refines cells pos val; ⟨res, cells', h⟩

/-- Exact refinement of `read_u32s_8`. -/
theorem read_u32s_8_refines (cells : Slice Std.U8) (pos : Std.U32) :
    ∃ res, jets.read_u32s_8 cells pos = ok res ∧
      if pos.val + 256 ≤ min (8 * cells.length) U32.max then
        ∃ arr, res = core.result.Result.Ok arr ∧
          ∀ m (hm : m < 8) k, k < 32 →
            (arr.val[m]'(by rw [arr.property]; exact hm)).bv.getLsbD (31 - k) =
              bitAt cells (pos.val + 32 * m + k)
      else
        res = core.result.Result.Err jets.JetError.OutOfBounds := by
  unfold jets.read_u32s_8
  simp only [slice_len_ok, bind_tc_ok, range_fits_refines, Slice.len_val, show (256#u32).val = 256 from rfl]
  by_cases hok : pos.val + 256 ≤ min (8 * cells.length) U32.max
  · simp only [↓reduceIte, hok]
    have hloop :
        jets.read_u32s_8_loop cells (Array.repeat 8#usize 0#u32) 0#usize pos ⦃ fun (res, out') =>
          res = core.result.Result.Ok () ∧
          ∀ m (hm : m < 8) k, k < 32 →
            (out'.val[m]'(by rw [out'.property]; exact hm)).bv.getLsbD (31 - k) =
              bitAt cells (pos.val + 32 * m + k) ⦄ := by
      unfold jets.read_u32s_8_loop
      apply loop.spec_decr_nat
        (measure := fun (_, iK, _) => 8 - iK.val)
        (inv := fun (outK, iK, pK) =>
          iK.val ≤ 8 ∧ pK.val = pos.val + 32 * iK.val ∧
          ∀ m (hm : m < 8), m < iK.val → ∀ k, k < 32 →
            (outK.val[m]'(by rw [outK.property]; exact hm)).bv.getLsbD (31 - k) =
              bitAt cells (pos.val + 32 * m + k))
      · rintro ⟨outK, iK, pK⟩ ⟨hi_le, hp_eq, hout⟩
        unfold jets.read_u32s_8_loop.body
        by_cases hi : iK < 8#usize
        · have hi_lt : iK.val < 8 := by simpa using hi
          simp only [hi, ↓reduceIte]
          obtain ⟨r, hr, hr_spec⟩ := read_u32_refines cells pK
          rw [if_pos (by omega)] at hr_spec; obtain ⟨w, rfl, hw⟩ := hr_spec
          obtain ⟨p1, hp1, hp1_val⟩ := wrapping_add_no_wrap (x := pK) (y := 32#u32) (by
            change pK.val + 32 ≤ U32.max; omega)
          obtain ⟨i1, hi1, hi1_val⟩ := usize_add_ok (x := iK) (y := 1#usize)
            (usize_small_le_max (by change iK.val + 1 ≤ 4294967295; omega))
          change p1.val = pK.val + 32 at hp1_val; change i1.val = iK.val + 1 at hi1_val
          simp only [hr, array_update_eq outK iK w (by change iK.val < 8; omega),
            hp1, hi1, bind_tc_ok, WP.spec_ok]
          refine ⟨⟨by omega, by omega, fun m hm hmi k hk => ?_⟩, by omega⟩
          by_cases hmeq : m = iK.val
          · subst hmeq; simp only [Array.set_val_eq, List.getElem_set_self]; rw [hw k hk, hp_eq]
          · simp only [Array.set_val_eq, List.getElem_set_ne (Ne.symm hmeq)]; exact hout m hm (by omega) k hk
        · have hieq : iK.val = 8 := by simp at hi; omega
          simp only [hi, ↓reduceIte, WP.spec_ok]
          exact ⟨trivial, fun m hm k hk => hout m hm (by omega) k hk⟩
      · exact ⟨Nat.zero_le _, by simp, fun _ _ h => by simp at h⟩
    obtain ⟨⟨res, out'⟩, hloop_eq, rfl, hout'⟩ := WP.spec_imp_exists hloop
    rw [hloop_eq, bind_tc_ok]; exact ⟨core.result.Result.Ok out', rfl, out', rfl, hout'⟩
  · simp only [↓reduceIte, hok]; exact ⟨_, rfl, rfl⟩

theorem read_u32s_8_total (cells : Slice Std.U8) (pos : Std.U32) :
    ∃ res, jets.read_u32s_8 cells pos = ok res :=
  let ⟨res, h, _⟩ := read_u32s_8_refines cells pos; ⟨res, h⟩

/-- Exact refinement of `write_u32s_8` with range preservation outside `[pos, pos + 256)`. -/
theorem write_u32s_8_refines (cells : Slice Std.U8) (pos : Std.U32)
    (words : Array Std.U32 8#usize) :
    ∃ res cells', jets.write_u32s_8 cells pos words = ok (res, cells') ∧
      if pos.val + 256 ≤ min (8 * cells.length) U32.max then
        res = core.result.Result.Ok () ∧ cells'.length = cells.length ∧
        (∀ m (hm : m < 8) k, k < 32 →
          bitAt cells' (pos.val + 32 * m + k) =
            (words.val[m]'(by rw [words.property]; exact hm)).bv.getLsbD (31 - k)) ∧
        (∀ q, (q < pos.val ∨ pos.val + 256 ≤ q) → bitAt cells' q = bitAt cells q)
      else
        res = core.result.Result.Err jets.JetError.OutOfBounds ∧ cells' = cells := by
  unfold jets.write_u32s_8
  simp only [slice_len_ok, bind_tc_ok, range_fits_refines, Slice.len_val, show (256#u32).val = 256 from rfl]
  by_cases hok : pos.val + 256 ≤ min (8 * cells.length) U32.max
  · simp only [decide_eq_true hok, ↓reduceIte]
    have hloop :
        jets.write_u32s_8_loop cells words 0#usize pos ⦃ fun (res, cells') =>
          res = core.result.Result.Ok () ∧ cells'.length = cells.length ∧
          (∀ m (hm : m < 8) k, k < 32 →
            bitAt cells' (pos.val + 32 * m + k) =
              (words.val[m]'(by rw [words.property]; exact hm)).bv.getLsbD (31 - k)) ∧
          (∀ q, (q < pos.val ∨ pos.val + 256 ≤ q) → bitAt cells' q = bitAt cells q) ⦄ := by
      unfold jets.write_u32s_8_loop
      apply loop.spec_decr_nat
        (measure := fun (_, iK, _) => 8 - iK.val)
        (inv := fun (cellsK, iK, pK) =>
          iK.val ≤ 8 ∧ pK.val = pos.val + 32 * iK.val ∧ cellsK.length = cells.length ∧
          (∀ m (hm : m < 8), m < iK.val → ∀ k, k < 32 →
            bitAt cellsK (pos.val + 32 * m + k) =
              (words.val[m]'(by rw [words.property]; exact hm)).bv.getLsbD (31 - k)) ∧
          (∀ q, (q < pos.val ∨ pos.val + 32 * iK.val ≤ q) → bitAt cellsK q = bitAt cells q))
      · rintro ⟨cellsK, iK, pK⟩ ⟨hi_le, hp_eq, hlenK, hwr, hpres⟩
        unfold jets.write_u32s_8_loop.body
        by_cases hi : iK < 8#usize
        · have hi_lt : iK.val < 8 := by simpa using hi
          simp only [hi, ↓reduceIte, array_index_eq words iK (by change iK.val < 8; omega), bind_tc_ok]
          obtain ⟨r, cells1, hwu, hwu_spec⟩ :=
            write_u32_refines cellsK pK (words.val[iK.val]'(by rw [words.property]; exact hi_lt))
          rw [if_pos (by omega)] at hwu_spec
          obtain ⟨rfl, hlen1, hbits1, hpres1⟩ := hwu_spec
          obtain ⟨p1, hp1, hp1_val⟩ := wrapping_add_no_wrap (x := pK) (y := 32#u32) (by
            change pK.val + 32 ≤ U32.max; omega)
          obtain ⟨i1, hi1, hi1_val⟩ := usize_add_ok (x := iK) (y := 1#usize)
            (usize_small_le_max (by change iK.val + 1 ≤ 4294967295; omega))
          change p1.val = pK.val + 32 at hp1_val; change i1.val = iK.val + 1 at hi1_val
          simp only [hwu, hp1, hi1, bind_tc_ok, uncurry, WP.spec_ok]
          refine ⟨⟨by omega, by omega, hlen1.trans hlenK, ?_, ?_⟩, by omega⟩
          · intro m hm hmi k hk
            by_cases hmeq : m = iK.val
            · subst hmeq; rw [← hp_eq]; exact hbits1 k hk
            · rw [hpres1 _ (by omega)]; exact hwr m hm (by omega) k hk
          · intro q hq; rw [hpres1 q (by omega), hpres q (by omega)]
        · have hieq : iK.val = 8 := by simp at hi; omega
          simp only [hi, ↓reduceIte, WP.spec_ok]
          exact ⟨trivial, hlenK, fun m hm k hk => hwr m hm (by omega) k hk, fun q hq => hpres q (by omega)⟩
      · exact ⟨Nat.zero_le _, by simp, rfl, fun _ _ h => by simp at h, fun _ _ => rfl⟩
    obtain ⟨⟨res, cells'⟩, hloop_eq, hpost⟩ := WP.spec_imp_exists hloop
    exact ⟨res, cells', hloop_eq, by rw [if_pos hok]; exact hpost⟩
  · exact ⟨core.result.Result.Err jets.JetError.OutOfBounds, cells,
      by rw [if_neg (by simpa using hok)], by rw [if_neg hok]; exact ⟨rfl, rfl⟩⟩

theorem write_u32s_8_total (cells : Slice Std.U8) (pos : Std.U32)
    (words : Array Std.U32 8#usize) :
    ∃ res cells', jets.write_u32s_8 cells pos words = ok (res, cells') :=
  let ⟨res, cells', h, _⟩ := write_u32s_8_refines cells pos words; ⟨res, cells', h⟩

/-- Exact refinement of `read_bytes_64`. -/
theorem read_bytes_64_refines (cells : Slice Std.U8) (pos : Std.U32) :
    ∃ res, jets.read_bytes_64 cells pos = ok res ∧
      if pos.val + 512 ≤ min (8 * cells.length) U32.max then
        ∃ arr, res = core.result.Result.Ok arr ∧
          ∀ m (hm : m < 64) k, k < 8 →
            (arr.val[m]'(by rw [arr.property]; exact hm)).bv.getLsbD (7 - k) =
              bitAt cells (pos.val + 8 * m + k)
      else
        res = core.result.Result.Err jets.JetError.OutOfBounds := by
  unfold jets.read_bytes_64
  simp only [slice_len_ok, bind_tc_ok, range_fits_refines, Slice.len_val, show (512#u32).val = 512 from rfl]
  by_cases hok : pos.val + 512 ≤ min (8 * cells.length) U32.max
  · simp only [↓reduceIte, hok]
    have hloop :
        jets.read_bytes_64_loop cells (Array.repeat 64#usize 0#u8) 0#usize pos ⦃ fun (res, out') =>
          res = core.result.Result.Ok () ∧
          ∀ m (hm : m < 64) k, k < 8 →
            (out'.val[m]'(by rw [out'.property]; exact hm)).bv.getLsbD (7 - k) =
              bitAt cells (pos.val + 8 * m + k) ⦄ := by
      unfold jets.read_bytes_64_loop
      apply loop.spec_decr_nat
        (measure := fun (_, iK, _) => 64 - iK.val)
        (inv := fun (outK, iK, pK) =>
          iK.val ≤ 64 ∧ pK.val = pos.val + 8 * iK.val ∧
          ∀ m (hm : m < 64), m < iK.val → ∀ k, k < 8 →
            (outK.val[m]'(by rw [outK.property]; exact hm)).bv.getLsbD (7 - k) =
              bitAt cells (pos.val + 8 * m + k))
      · rintro ⟨outK, iK, pK⟩ ⟨hi_le, hp_eq, hout⟩
        unfold jets.read_bytes_64_loop.body
        by_cases hi : iK < 64#usize
        · have hi_lt : iK.val < 64 := by simpa using hi
          simp only [hi, ↓reduceIte]
          obtain ⟨r, hr, hr_spec⟩ := read_be_refines cells pK 8#u32 (by decide)
          rw [if_pos (by change pK.val + 8 ≤ _; omega)] at hr_spec
          obtain ⟨b, rfl, hb⟩ := hr_spec
          obtain ⟨p1, hp1, hp1_val⟩ := wrapping_add_no_wrap (x := pK) (y := 8#u32) (by
            change pK.val + 8 ≤ U32.max; omega)
          obtain ⟨i1, hi1, hi1_val⟩ := usize_add_ok (x := iK) (y := 1#usize)
            (usize_small_le_max (by change iK.val + 1 ≤ 4294967295; omega))
          change p1.val = pK.val + 8 at hp1_val; change i1.val = iK.val + 1 at hi1_val
          simp only [hr, lift, array_update_eq outK iK (UScalar.cast .U8 b) (by change iK.val < 64; omega),
            hp1, hi1, bind_tc_ok, WP.spec_ok]
          refine ⟨⟨by omega, by omega, fun m hm hmi k hk => ?_⟩, by omega⟩
          by_cases hmeq : m = iK.val
          · subst hmeq; simp only [Array.set_val_eq, List.getElem_set_self]
            change (BitVec.setWidth 8 b.bv).getLsbD (7 - k) = _
            rw [BitVec.getLsbD_setWidth, decide_eq_true (by omega), Bool.true_and,
              hb (7 - k) (by omega), if_pos (by change 7 - k < 8; omega)]
            congr 1; change pK.val + 8 - 1 - (7 - k) = pos.val + 8 * iK.val + k; omega
          · simp only [Array.set_val_eq, List.getElem_set_ne (Ne.symm hmeq)]; exact hout m hm (by omega) k hk
        · have hieq : iK.val = 64 := by simp at hi; omega
          simp only [hi, ↓reduceIte, WP.spec_ok]
          exact ⟨trivial, fun m hm k hk => hout m hm (by omega) k hk⟩
      · exact ⟨Nat.zero_le _, by simp, fun _ _ h => by simp at h⟩
    obtain ⟨⟨res, out'⟩, hloop_eq, rfl, hout'⟩ := WP.spec_imp_exists hloop
    rw [hloop_eq, bind_tc_ok]; exact ⟨core.result.Result.Ok out', rfl, out', rfl, hout'⟩
  · simp only [↓reduceIte, hok]; exact ⟨_, rfl, rfl⟩

theorem read_bytes_64_total (cells : Slice Std.U8) (pos : Std.U32) :
    ∃ res, jets.read_bytes_64 cells pos = ok res :=
  let ⟨res, h, _⟩ := read_bytes_64_refines cells pos; ⟨res, h⟩

theorem write_bit_of_bool {cells : Slice Std.U8} {w : Std.U32} (b : Bool)
    (hw : w.val + 1 ≤ min (8 * cells.length) U32.max) :
    ∃ cells', jets.write_bit cells w (if b then 1#u8 else 0#u8) =
        ok (core.result.Result.Ok (), cells') ∧
      cells'.length = cells.length ∧
      CellsMatch cells' w.val (Simplicity.BitMachine.encode (Simplicity.CoreJet.ofBit b)) ∧
      ∀ q, (q < w.val ∨ w.val + 1 ≤ q) → bitAt cells' q = bitAt cells q := by
  obtain ⟨res, cells', hrun, hspec⟩ := write_bit_refines cells w (if b then 1#u8 else 0#u8)
  rw [if_pos (by omega)] at hspec; obtain ⟨rfl, hlen, hbit, hpres⟩ := hspec
  rw [show ((if b then (1#u8 : Std.U8) else 0#u8).val % 2 == 1) = b by cases b <;> decide] at hbit
  have hcm : CellsMatch cells' w.val (Simplicity.BitMachine.encode (Simplicity.CoreJet.ofBit b)) := by
    rw [cellsMatch_bit_iff]; cases b <;> exact hbit
  exact ⟨cells', hrun, hlen, hcm, fun q hq => hpres q (by omega)⟩

theorem write_u32s_8_of_arr {cells : Slice Std.U8} {w : Std.U32}
    (arr : Array Std.U32 8#usize) (hw : w.val + 256 ≤ min (8 * cells.length) U32.max) :
    ∃ cells', jets.write_u32s_8 cells w arr = ok (core.result.Result.Ok (), cells') ∧
      cells'.length = cells.length ∧
      CellsMatch cells' w.val
        (Simplicity.BitMachine.encode (Simplicity.CoreJet.ofHash256 (toHash256 arr))) ∧
      ∀ q, (q < w.val ∨ w.val + 256 ≤ q) → bitAt cells' q = bitAt cells q := by
  obtain ⟨res, cells', hrun, hspec⟩ := write_u32s_8_refines cells w arr
  rw [if_pos hw] at hspec; obtain ⟨rfl, hlen, hbits, hpres⟩ := hspec
  refine ⟨cells', hrun, hlen, ?_, hpres⟩
  rw [Simplicity.CoreJet.ofHash256, cellsMatch_word_iff]
  intro k hk
  have h1 := hbits (k / 32) (by omega) (k % 32) (by omega)
  rw [show w.val + 32 * (k / 32) + k % 32 = w.val + k by omega] at h1
  rw [h1, ← hash256Words_toHash256 arr (k / 32) (by omega),
    ← hash256_toBitVec_word (toHash256 arr) (k / 32) (by omega) (k % 32) (by omega)]
  congr 1; omega

theorem read_u32s_8_of_match {cells : Slice Std.U8} {r : Std.U32}
    {hVal : (Simplicity.Ty.word 8).Sem}
    (hr : r.val + 256 ≤ min (8 * cells.length) U32.max)
    (hin : CellsMatch cells r.val (Simplicity.BitMachine.encode hVal)) :
    ∃ arr, jets.read_u32s_8 cells r = ok (core.result.Result.Ok arr) ∧
      toHash256 arr = Simplicity.CoreJet.toHash256 hVal := by
  obtain ⟨res, hrun, hspec⟩ := read_u32s_8_refines cells r
  rw [if_pos hr] at hspec; obtain ⟨arr, rfl, harr⟩ := hspec
  have hin' : CellsMatch cells r.val
      (Simplicity.BitMachine.encode
        ((Simplicity.Ty.wordEquiv 8).invFun (Simplicity.CoreJet.toHash256 hVal).toBitVec)) := by
    rwa [Simplicity.CoreJet.toHash256, Simplicity.Hash256.toBitVec_ofBitVec,
      (Simplicity.Ty.wordEquiv 8).left_inv]
  have hbits := (cellsMatch_word_iff cells r.val 8 _).mp hin'
  refine ⟨arr, hrun, hash256_eq_of_words fun i hi => ?_⟩
  rw [hash256Words_toHash256 arr i hi]
  apply BitVec.eq_of_getLsbD_eq; intro j hj; change j < 32 at hj
  have h1 := harr i hi (31 - j) (by omega)
  rw [show 31 - (31 - j) = j by omega] at h1
  rw [h1, show r.val + 32 * i + (31 - j) = r.val + (32 * i + (31 - j)) by omega,
    hbits (32 * i + (31 - j)) (by omega)]
  change (Simplicity.CoreJet.toHash256 hVal).toBitVec.getLsbD (255 - (32 * i + (31 - j))) = _
  rw [hash256_toBitVec_word (Simplicity.CoreJet.toHash256 hVal) i hi (31 - j) (by omega),
    show 31 - (31 - j) = j by omega]

theorem read_bytes_64_of_match {cells : Slice Std.U8} {r : Std.U32}
    {bl br : (Simplicity.Ty.word 8).Sem}
    (hr : r.val + 512 ≤ min (8 * cells.length) U32.max)
    (hin : CellsMatch cells r.val (Simplicity.BitMachine.encode (A := .word 9) (bl, br))) :
    ∃ arr, jets.read_bytes_64 cells r = ok (core.result.Result.Ok arr) ∧
      toBytesList arr =
        (Simplicity.CoreJet.toHash256 bl).toBytes ++ (Simplicity.CoreJet.toHash256 br).toBytes := by
  obtain ⟨res, hrun, hspec⟩ := read_bytes_64_refines cells r
  rw [if_pos hr] at hspec; obtain ⟨arr, rfl, harr⟩ := hspec
  have hword : ∀ (start : Nat) (v : (Simplicity.Ty.word 8).Sem),
      CellsMatch cells start (Simplicity.BitMachine.encode v) →
      ∀ k, k < 256 →
        bitAt cells (start + k) = (Simplicity.CoreJet.toHash256 v).toBitVec.getLsbD (255 - k) := by
    intro start v hv k hk
    have hv' : CellsMatch cells start
        (Simplicity.BitMachine.encode
          ((Simplicity.Ty.wordEquiv 8).invFun (Simplicity.CoreJet.toHash256 v).toBitVec)) := by
      rwa [Simplicity.CoreJet.toHash256, Simplicity.Hash256.toBitVec_ofBitVec,
        (Simplicity.Ty.wordEquiv 8).left_inv]
    exact (cellsMatch_word_iff cells start 8 _).mp hv' k hk
  have hbl := hword r.val bl hin.append_left
  have hbr := hword (r.val + 256) br (by
    have h := hin.append_right; rwa [Simplicity.BitMachine.encode_length, Simplicity.Ty.word_bitSize] at h)
  refine ⟨arr, hrun, List.ext_getElem (by simp [Simplicity.Hash256.toBytes_length]) fun m hm _ => ?_⟩
  have hm64 : m < 64 := by simpa using hm
  simp only [toBytesList, List.getElem_map]
  apply BitVec.eq_of_getLsbD_eq; intro j hj; change j < 8 at hj
  have h1 := harr m hm64 (7 - j) (by omega)
  rw [show 7 - (7 - j) = j by omega] at h1
  rw [h1, List.getElem_append]
  split
  · rename_i hm32; rw [Simplicity.Hash256.toBytes_length] at hm32
    rw [show r.val + 8 * m + (7 - j) = r.val + (8 * m + (7 - j)) by omega,
      hbl (8 * m + (7 - j)) (by omega),
      hash256_toBitVec_byte (Simplicity.CoreJet.toHash256 bl) m hm32 (7 - j) (by omega),
      show 7 - (7 - j) = j by omega]
  · rename_i hm32; rw [Simplicity.Hash256.toBytes_length] at hm32
    simp only [show m - (Simplicity.CoreJet.toHash256 bl).toBytes.length = m - 32 by
      rw [Simplicity.Hash256.toBytes_length]]
    rw [show r.val + 8 * m + (7 - j) = r.val + 256 + (8 * (m - 32) + (7 - j)) by omega,
      hbr (8 * (m - 32) + (7 - j)) (by omega),
      hash256_toBitVec_byte (Simplicity.CoreJet.toHash256 br) (m - 32) (by omega) (7 - j) (by omega),
      show 7 - (7 - j) = j by omega]

end SimplicityCore.Verification.Jets
