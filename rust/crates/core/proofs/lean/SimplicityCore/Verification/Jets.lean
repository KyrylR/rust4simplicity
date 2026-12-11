/- Panic freedom of all 157 supported Core jets and functional refinement
of the eleven jets in the current mathematical specification against
`Simplicity.CoreJet`, `Simplicity.BitMachine.encode`, and `Simplicity.SHA256`.

Provides:
- shared MSB-first cell-array semantics (`bitAt`, `CellsMatch`, `CellsMatch.of_decode`,
  word/Hash256 encoding bridges, and pure byte bit-update lemmas reused by
  `Verification.BitMachine`);
- exact functional refinement (`*_refines`) and unconditional panic-freedom (`*_total`)
  for all cell I/O helpers (`bits_fit`, `range_fits`, `read_bit`, `write_bit`,
  `read_u32`, `write_u32`, `read_u32s_8`, `write_u32s_8`, `read_bytes_64`),
  including frame preservation outside the written bit range;
- exact metadata refinement (`core_jet_in_bits`, `core_jet_out_bits`,
  `core_jet_cost`, `core_jet_cmr`) and table consistency (`core_jet_costs_getElem`,
  `core_jet_cmrs_getElem`);
- unconditional totality of the scalar kernels, dispatcher and checked constructor,
  plus structural arrow and arena preservation for the specified jets;
- exact refinement for all 9 pure leaf functions (`jet_add_32`, `jet_full_add_32`,
  `jet_eq_32`, `jet_and_32`, `jet_or_32`, `jet_xor_32`, `jet_ch_32`, `jet_maj_32`,
  `jet_sha_256_block`), reusing `Verification.Sha256` directly;
- headline `exec_core_jet_refines` covering the 11 specified jets (both succeeding and
  aborting runs, with exact output encoding and frame preservation) plus
  unconditional `exec_core_jet_total`. -/
import SimplicityCore.Verification.Common
import SimplicityCore.Spec.Translate
import SimplicityCore.Spec.Jets.Core
import SimplicityCore.Verification.Node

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

private theorem wrapping_add_no_wrap {x y : Std.U32} (h : x.val + y.val ≤ U32.max) :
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

private theorem cellsMatch_bit_iff (buf : Slice Std.U8) (start : Nat)
    (x : (Simplicity.Ty.word 0).Sem) :
    CellsMatch buf start (Simplicity.BitMachine.encode x) ↔
      bitAt buf start = Simplicity.CoreJet.toBit x := by
  cases x with
  | inl u => cases u; exact ⟨fun h => h 0 (by decide) false rfl, CellsMatch.singleton _ _ _⟩
  | inr u => cases u; exact ⟨fun h => h 0 (by decide) true rfl, CellsMatch.singleton _ _ _⟩

private theorem cellsMatch_u32_iff (buf : Slice Std.U8) (start : Nat)
    (x : (Simplicity.Ty.word 5).Sem) :
    CellsMatch buf start (Simplicity.BitMachine.encode x) ↔
      ∀ k, k < 32 → bitAt buf (start + k) = (Simplicity.CoreJet.toU32 x).getLsbD (31 - k) := by
  have hx := ((Simplicity.Ty.wordEquiv 5).left_inv x).symm
  conv_lhs => rw [hx]
  exact cellsMatch_word_iff buf start 5 (Simplicity.CoreJet.toU32 x)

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
private theorem read_be_refines (cells : Slice Std.U8) (pos n : Std.U32) (hn : n.val ≤ 32) :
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

/-! ### 5. Core jet metadata refinement and panic-freedom -/

/-- Concrete `u32` identifier (`0..10`) for a `Simplicity.CoreJet`. -/
abbrev coreJetId {A B : Simplicity.Ty} (j : Simplicity.CoreJet A B) : Std.U32 :=
  UScalar.ofNat j.id (by cases j <;> decide)

theorem coreJetId_val {A B : Simplicity.Ty} (j : Simplicity.CoreJet A B) :
    (coreJetId j).val = j.id := by cases j <;> decide

theorem coreJet_inBits_cMax {A B : Simplicity.Ty} (j : Simplicity.CoreJet A B) :
    A.bitSize ≤ UScalar.cMax .U32 := by cases j <;> decide

theorem coreJet_outBits_cMax {A B : Simplicity.Ty} (j : Simplicity.CoreJet A B) :
    B.bitSize ≤ UScalar.cMax .U32 := by cases j <;> decide

theorem coreJet_cost_cMax {A B : Simplicity.Ty} (j : Simplicity.CoreJet A B) :
    j.cost ≤ UScalar.cMax .U32 := by cases j <;> decide

theorem coreJet_lt {A B : Simplicity.Ty} (j : Simplicity.CoreJet A B) : j.id < 157 :=
  Nat.lt_trans j.id_lt (by decide)

private theorem core_jet_count_val : jets.catalog.CORE_JET_COUNT.val = 157 := by
  unfold jets.catalog.CORE_JET_COUNT; rfl

private theorem core_index_refines (jet_id : Std.U32) :
    jets.core.core_index jet_id =
      if jet_id.val < 157 then ok (core.result.Result.Ok (UScalar.cast .Usize jet_id))
      else ok (core.result.Result.Err jets.JetError.Unsupported) := by
  unfold jets.core.core_index; simp only [lift, bind_tc_ok]
  have hcast : (UScalar.cast .Usize jet_id).val = jet_id.val := U32.cast_Usize_val_eq jet_id
  by_cases hlt : jet_id.val < 157
  · have hnotge : ¬ (UScalar.cast .Usize jet_id ≥ jets.catalog.CORE_JET_COUNT) := by
      show ¬ (jets.catalog.CORE_JET_COUNT.val ≤ (UScalar.cast .Usize jet_id).val)
      rw [core_jet_count_val, hcast]; omega
    simp [hlt, hnotge]
  · have hge : UScalar.cast .Usize jet_id ≥ jets.catalog.CORE_JET_COUNT := by
      show jets.catalog.CORE_JET_COUNT.val ≤ (UScalar.cast .Usize jet_id).val
      rw [core_jet_count_val, hcast]; omega
    simp [hlt, hge]

theorem core_index_total (id : Std.U32) : ∃ res, jets.core.core_index id = ok res := by
  rw [core_index_refines]; split <;> exact ⟨_, rfl⟩

private theorem core_table_total {α : Type} (tbl : Array α 157#usize) (jet_id : Std.U32) :
    ∃ res, (do
      let r ← jets.core.core_index jet_id
      match r with
      | core.result.Result.Ok i => let x ← Array.index_usize tbl i; ok (core.result.Result.Ok x)
      | core.result.Result.Err e => ok (core.result.Result.Err e)) = ok res := by
  rw [core_index_refines]; split
  · rw [bind_tc_ok]; dsimp only
    rw [array_index_eq tbl (UScalar.cast .Usize jet_id) (by rw [U32.cast_Usize_val_eq]; exact ‹_›),
      bind_tc_ok]; exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

private theorem core_table_refines {α : Type} (tbl : Array α 157#usize)
    {A B : Simplicity.Ty} (j : Simplicity.CoreJet A B) :
    (do
      let r ← jets.core.core_index (coreJetId j)
      match r with
      | core.result.Result.Ok i => let x ← Array.index_usize tbl i; ok (core.result.Result.Ok x)
      | core.result.Result.Err e => ok (core.result.Result.Err e)) =
    ok (core.result.Result.Ok (tbl.val[j.id]'(by rw [tbl.property]; exact coreJet_lt j))) := by
  have hid := coreJetId_val j
  have hlt : (coreJetId j).val < 157 := by rw [hid]; exact coreJet_lt j
  rw [core_index_refines, if_pos hlt, bind_tc_ok]; dsimp only
  rw [array_index_eq tbl (UScalar.cast .Usize (coreJetId j)) (by rw [U32.cast_Usize_val_eq]; exact hlt),
    bind_tc_ok]
  congr 2; simp only [U32.cast_Usize_val_eq, hid]

theorem core_jet_in_bits_total (jet_id : Std.U32) :
    ∃ res, jets.core.core_jet_in_bits jet_id = ok res :=
  core_table_total jets.catalog.CORE_JET_IN_BITS jet_id

theorem core_jet_out_bits_total (jet_id : Std.U32) :
    ∃ res, jets.core.core_jet_out_bits jet_id = ok res :=
  core_table_total jets.catalog.CORE_JET_OUT_BITS jet_id

theorem core_jet_cost_total (jet_id : Std.U32) :
    ∃ res, jets.core.core_jet_cost jet_id = ok res :=
  core_table_total jets.catalog.CORE_JET_COSTS jet_id

theorem core_jet_cmr_total (jet_id : Std.U32) :
    ∃ res, jets.core.core_jet_cmr jet_id = ok res :=
  core_table_total jets.catalog.CORE_JET_CMRS jet_id

theorem core_jet_in_bits_refines {A B : Simplicity.Ty} (j : Simplicity.CoreJet A B) :
    jets.core.core_jet_in_bits (coreJetId j) =
      ok (core.result.Result.Ok (UScalar.ofNat A.bitSize (coreJet_inBits_cMax j))) := by
  refine (core_table_refines jets.catalog.CORE_JET_IN_BITS j).trans ?_
  congr 2; cases j <;> (unfold jets.catalog.CORE_JET_IN_BITS; decide)

theorem core_jet_out_bits_refines {A B : Simplicity.Ty} (j : Simplicity.CoreJet A B) :
    jets.core.core_jet_out_bits (coreJetId j) =
      ok (core.result.Result.Ok (UScalar.ofNat B.bitSize (coreJet_outBits_cMax j))) := by
  refine (core_table_refines jets.catalog.CORE_JET_OUT_BITS j).trans ?_
  congr 2; cases j <;> (unfold jets.catalog.CORE_JET_OUT_BITS; decide)

theorem core_jet_costs_getElem {A B : Simplicity.Ty} (j : Simplicity.CoreJet A B) :
    (jets.catalog.CORE_JET_COSTS.val[j.id]'(by
      rw [jets.catalog.CORE_JET_COSTS.property]; exact coreJet_lt j)).val = j.cost := by
  cases j <;> (unfold jets.catalog.CORE_JET_COSTS; decide)

theorem core_jet_cost_refines {A B : Simplicity.Ty} (j : Simplicity.CoreJet A B) :
    jets.core.core_jet_cost (coreJetId j) =
      ok (core.result.Result.Ok (UScalar.ofNat j.cost (coreJet_cost_cMax j))) := by
  refine (core_table_refines jets.catalog.CORE_JET_COSTS j).trans ?_
  congr 2; cases j <;> (unfold jets.catalog.CORE_JET_COSTS; decide)

theorem core_jet_cmrs_getElem {A B : Simplicity.Ty} (j : Simplicity.CoreJet A B) :
    toBytesList (jets.catalog.CORE_JET_CMRS.val[j.id]'(by
      rw [jets.catalog.CORE_JET_CMRS.property]; exact coreJet_lt j)) = j.cmr.toBytes := by
  cases j <;> (unfold jets.catalog.CORE_JET_CMRS Simplicity.CoreJet.cmr toBytesList; decide +kernel)

theorem core_jet_cmr_refines {A B : Simplicity.Ty} (j : Simplicity.CoreJet A B) :
    ∃ arr, jets.core.core_jet_cmr (coreJetId j) = ok (core.result.Result.Ok arr) ∧
      toBytesList arr = j.cmr.toBytes :=
  ⟨_, core_table_refines jets.catalog.CORE_JET_CMRS j, core_jet_cmrs_getElem j⟩

theorem descriptor_total (id : Std.U32) : ∃ res, jets.core.descriptor id = ok res :=
  core_table_total jets.catalog.DESCS id

def descAt (i : Nat) (hi : i < 157) :=
  jets.catalog.DESCS.val[i]'(by rw [jets.catalog.DESCS.property]; exact hi)

private theorem descriptor_refines {A B : Simplicity.Ty} (j : Simplicity.CoreJet A B) :
    jets.core.descriptor (coreJetId j) = ok (core.result.Result.Ok (descAt j.id (coreJet_lt j))) :=
  core_table_refines jets.catalog.DESCS j

/-! ### Checked core jet construction -/

section CoreNodes

open SimplicityCore.Verification.Types SimplicityCore.Verification.Node
open Simplicity (CoreJet Ty)

def shapeAt (key : Std.U16) := jets.catalog.SHAPES.val[key.val]?

theorem shape_eq (key : Std.U16) : jets.core.shape key = ok (shapeAt key) := by
  unfold jets.core.shape shapeAt
  simp only [lift, bind_tc_ok, slice_len_ok, UScalar.lt_equiv, Slice.len_val,
    Array.to_slice, Slice.length, U16.cast_Usize_val_eq]
  split
  · rename_i hi
    have h : (UScalar.cast .Usize key).val < (26#usize).val := by
      rw [U16.cast_Usize_val_eq]; rwa [jets.catalog.SHAPES.property] at hi
    rw [array_index_eq _ _ h, bind_tc_ok, List.getElem?_eq_getElem hi]
    simp only [U16.cast_Usize_val_eq]
  · rename_i hi
    rw [List.getElem?_eq_none (Nat.le_of_not_gt hi)]

theorem shape_total (key : Std.U16) : ∃ t, jets.core.shape key = ok t :=
  ⟨_, shape_eq key⟩

theorem matches_leaf_total (tys : Slice types.TyEntry) (len : Std.Usize)
    (idx : Std.U32) (key : Std.U16) :
    ∃ b, jets.core.matches_leaf tys len idx key = ok b := by
  obtain ⟨t, ht⟩ := shape_total key
  simp only [jets.core.matches_leaf, ht, bind_tc_ok]
  cases t with
  | none => exact ⟨_, rfl⟩
  | some t =>
    cases t with
    | Unit => exact ty_is_unit_total _ _ _
    | Word n => exact ty_is_word_total _ _ _ n
    | _ => exact ⟨_, rfl⟩

theorem matches_type_total (tys : Slice types.TyEntry) (len : Std.Usize)
    (idx : Std.U32) (key : Std.U16) :
    ∃ b, jets.core.matches_type tys len idx key = ok b := by
  have hspec : jets.core.matches_type tys len idx key ⦃ fun _ => True ⦄ := by
    unfold jets.core.matches_type jets.core.matches_type_loop
    apply loop.spec_decr_nat (measure := fun (k, _) => k.val) (inv := fun _ => True)
    · rintro ⟨k, i⟩ _
      obtain ⟨t, ht⟩ := shape_total k
      obtain ⟨_, hl⟩ := matches_leaf_total tys len i k
      simp only [jets.core.matches_type_loop.body, ht, bind_tc_ok]
      rcases t with _ | t
      · simp [hl]
      cases t with
      | Unit | Word _ => simp [hl]
      | Prod a b | Sum a b =>
        dsimp only
        split
        · simp
        · rename_i hlt
          obtain ⟨p, hp⟩ := ty_split_total tys len i types.TY_PROD node.NodeError.InvalidType
          obtain ⟨q, hq⟩ := ty_split_total tys len i types.TY_SUM node.NodeError.InvalidType
          first | rw [hp, bind_tc_ok] | (rw [hq, bind_tc_ok]; clear hp p; rename' q => p)
          rcases p with ⟨l, r⟩ | _
          · obtain ⟨v, hv⟩ := matches_leaf_total tys len l a
            cases v <;> simp [hv]; exact Nat.lt_of_not_ge hlt
          · simp
    · trivial
  obtain ⟨b, hb, _⟩ := WP.spec_imp_exists hspec
  exact ⟨b, hb⟩

-- Structural witnesses for the arrows in the mathematical CoreJet specification.
inductive JetType where
  | Unit
  | Word (n : Std.U32)
  | Pair (m n : Std.U32)

private def jetTy : JetType → Ty
  | .Unit => .unit
  | .Word n => .word n.val
  | .Pair m n => .prod (.word m.val) (.word n.val)

def Represents (key : Std.U16) : JetType → Prop
  | .Unit => shapeAt key = some .Unit
  | .Word n => shapeAt key = some (.Word n)
  | .Pair m n => ∃ l r, shapeAt key = some (.Prod l r) ∧ r < key ∧
      shapeAt l = some (.Word m) ∧ shapeAt r = some (.Word n)

private theorem catalog (i : Nat) (hi : i < 157) (hs : i < CoreJet.count) :
    ∃ s t, Represents (descAt i hi).src s ∧ Represents (descAt i hi).tgt t ∧
      ∃ j : CoreJet (jetTy s) (jetTy t), j.id = i := by
  unfold CoreJet.count at hs
  unfold descAt jets.catalog.DESCS
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  case succ => omega
  all_goals
    first
    | refine ⟨.Word 0#u32, .Unit, ?_, ?_, .verify, rfl⟩
    | refine ⟨.Word 6#u32, .Pair 0#u32 5#u32, ?_, ?_, .add32, rfl⟩
    | refine ⟨.Pair 0#u32 6#u32, .Pair 0#u32 5#u32, ?_, ?_, .fullAdd32, rfl⟩
    | refine ⟨.Word 6#u32, .Word 0#u32, ?_, ?_, .eq32, rfl⟩
    | refine ⟨.Word 6#u32, .Word 5#u32, ?_, ?_, .and32, rfl⟩
    | refine ⟨.Word 6#u32, .Word 5#u32, ?_, ?_, .or32, rfl⟩
    | refine ⟨.Word 6#u32, .Word 5#u32, ?_, ?_, .xor32, rfl⟩
    | refine ⟨.Pair 5#u32 6#u32, .Word 5#u32, ?_, ?_, .ch32, rfl⟩
    | refine ⟨.Pair 5#u32 6#u32, .Word 5#u32, ?_, ?_, .maj32, rfl⟩
    | refine ⟨.Unit, .Word 8#u32, ?_, ?_, .sha256Iv, rfl⟩
    | refine ⟨.Pair 8#u32 9#u32, .Word 8#u32, ?_, ?_, .sha256Block, rfl⟩
  all_goals
    unfold Represents shapeAt jets.catalog.SHAPES
    first | rfl | refine ⟨_, _, rfl, ?_, rfl, rfl⟩; decide +revert

variable {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
  {ty_len : Std.Usize} {d : Fin ty_len.val → Ty}

/-- Required arena representation, including the shared halves of word types. -/
def IsJetType (wf : WfTyArena tys tmrs ty_len.val d) (idx : Std.U32) :
    JetType → Prop
  | .Unit => ∃ h : idx.val < ty_len.val, d ⟨idx.val, h⟩ = .unit
  | .Word n => TyIsWord tys ty_len.val wf.len_le_tys idx n.val
  | .Pair m n => ∃ l r, IsTyTag tys ty_len.val wf.len_le_tys idx types.TY_PROD l r ∧
      TyIsWord tys ty_len.val wf.len_le_tys l m.val ∧ TyIsWord tys ty_len.val wf.len_le_tys r n.val

private theorem matches_word (tys : Slice types.TyEntry) (len : Std.Usize) (idx : Std.U32)
    {k : Std.U16} {n : Std.U32} (hk : shapeAt k = some (.Word n)) :
    jets.core.matches_type tys len idx k = node.ty_is_word tys len idx n := by
  unfold jets.core.matches_type jets.core.matches_type_loop
  rw [loop.eq_def]
  obtain ⟨_, h⟩ := ty_is_word_total tys len idx n
  simp only [jets.core.matches_type_loop.body, shape_eq, hk, bind_tc_ok, jets.core.matches_leaf, h]

private theorem matches_type_iff (wf : WfTyArena tys tmrs ty_len.val d)
    (idx : Std.U32) {k : Std.U16} {t : JetType} (rep : Represents k t) :
    jets.core.matches_type tys ty_len idx k = ok true ↔ IsJetType wf idx t := by
  cases t with
  | Unit =>
    obtain ⟨b, hb, hs⟩ := ty_is_unit_wf wf idx
    unfold jets.core.matches_type jets.core.matches_type_loop
    rw [loop.eq_def]
    unfold Represents at rep
    simpa only [jets.core.matches_type_loop.body, shape_eq, rep, bind_tc_ok, jets.core.matches_leaf, hb,
      ok.injEq, IsJetType] using hs
  | Word n =>
    obtain ⟨b, hb, hs, _⟩ := ty_is_word_refines wf idx n
    rw [matches_word tys ty_len idx (n := n) rep, hb, ok.injEq]
    exact hs
  | Pair m n =>
    obtain ⟨a, b, hk, hlt, ha, hb⟩ := rep
    obtain ⟨r, hr, hs⟩ := ty_split_wf wf idx types.TY_PROD node.NodeError.InvalidType
    unfold jets.core.matches_type jets.core.matches_type_loop
    rw [loop.eq_def]
    dsimp only
    rw [jets.core.matches_type_loop.body, shape_eq, hk, bind_tc_ok]
    simp only [if_neg (not_le_of_gt hlt), hr, bind_tc_ok, IsJetType]
    rcases r with ⟨l, r⟩ | _
    · obtain ⟨u, hu, hl, _⟩ := ty_is_word_refines wf l m
      obtain ⟨v, hv, hr, _⟩ := ty_is_word_refines wf r n
      have ht : IsTyTag tys ty_len.val wf.len_le_tys idx types.TY_PROD l r := hs
      have hright := matches_word tys ty_len r hb
      unfold jets.core.matches_type jets.core.matches_type_loop at hright
      have hiff : (∃ l' r', IsTyTag tys ty_len.val wf.len_le_tys idx types.TY_PROD l' r' ∧
          TyIsWord tys ty_len.val wf.len_le_tys l' m.val ∧
          TyIsWord tys ty_len.val wf.len_le_tys r' n.val) ↔ u = true ∧ v = true := by
        constructor
        · rintro ⟨_, _, ht', hl', hr'⟩
          obtain ⟨rfl, rfl⟩ := ht.unique ht'
          exact ⟨hl.mpr hl', hr.mpr hr'⟩
        · rintro ⟨h1, h2⟩; exact ⟨l, r, ht, hl.mp h1, hr.mp h2⟩
      rw [hiff]
      have hleft : jets.core.matches_leaf tys ty_len l a = ok u := by
        simp only [jets.core.matches_leaf, shape_eq, ha, hu, bind_tc_ok]
      simp only [uncurry] at hright ⊢
      cases u <;> simp only [hleft, bind_tc_ok, Bool.false_eq_true, ↓reduceIte, hright, hv,
        ok.injEq, false_and, true_and]
    · change ok false = ok true ↔ _
      exact ⟨(by intro h; cases h), fun ⟨l, r, ht, _⟩ => False.elim (hs l r ht)⟩

private theorem IsJetType.denote {wf : WfTyArena tys tmrs ty_len.val d} {idx : Std.U32}
    {t : JetType} (ht : IsJetType wf idx t) :
    ∃ h : idx.val < ty_len.val, d ⟨idx.val, h⟩ = jetTy t := by
  cases t with
  | Unit => exact ht
  | Word n => exact TyIsWord.denote_eq wf _ _ ht
  | Pair m n =>
    obtain ⟨l, r, hp, hl, hr⟩ := ht
    obtain ⟨h, _, _, hd⟩ := hp.prod_denote wf
    obtain ⟨_, ha⟩ := TyIsWord.denote_eq wf _ _ hl
    obtain ⟨_, hb⟩ := TyIsWord.denote_eq wf _ _ hr
    exact ⟨h, by rw [hd, ha, hb]; rfl⟩

private def cmrAt (i : Nat) (hi : i < 157) :=
  jets.catalog.CORE_JET_CMRS.val[i]'(by rw [jets.catalog.CORE_JET_CMRS.property]; exact hi)

private theorem push_cases (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (len : Std.Usize) (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (n : Std.Usize) (src tgt id : Std.U32) :
    let call := jets.core.node_push_core_jet tys tmrs len nodes roots n src tgt id
    let valid := fun hi : id.val < 157 =>
      jets.core.matches_type tys len src (descAt _ hi).src = ok true ∧
      jets.core.matches_type tys len tgt (descAt _ hi).tgt = ok true
    (call = ok (core.result.Result.Err node.NodeError.InvalidType, nodes, roots, n) ∧
      ∀ hi, ¬ valid hi) ∨
    ∃ hi, valid hi ∧ call = node.node_push_jet tys tmrs len nodes roots n src tgt id (cmrAt _ hi) := by
  dsimp only
  unfold jets.core.node_push_core_jet
  rw [core_index_refines]
  split
  · rename_i hi
    have hidx : (UScalar.cast .Usize id).val < (157#usize).val := by
      rw [U32.cast_Usize_val_eq]; exact hi
    simp only [bind_tc_ok, array_index_eq _ _ hidx, U32.cast_Usize_val_eq]
    obtain ⟨bs, hs⟩ := matches_type_total tys len src (descAt _ hi).src
    obtain ⟨bt, ht⟩ := matches_type_total tys len tgt (descAt _ hi).tgt
    unfold descAt at hs ht ⊢
    cases bs <;> cases bt <;> simp [hs, ht, cmrAt, hi]
  · rename_i hi
    exact .inl ⟨rfl, fun h => (hi h).elim⟩

/-- Even malformed arenas cannot cause a panic or a partial update on failure. -/
theorem node_push_core_jet_total
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (src tgt id : Std.U32) :
    ∃ res ns rs n, jets.core.node_push_core_jet tys tmrs ty_len nodes roots node_len src tgt id =
      ok (res, ns, rs, n) ∧
      (∀ e, res = core.result.Result.Err e → ns = nodes ∧ rs = roots ∧ n = node_len) := by
  rcases push_cases tys tmrs ty_len nodes roots node_len src tgt id with
    ⟨he, _⟩ | ⟨hi, _, he⟩
  · exact ⟨_, _, _, _, he, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
  · rw [he]
    exact node_push_jet_total _ _ _ _ _ _ _ _ _ _

/-- Both concrete type indices match the catalog entry at this ID. -/
def HasCoreArrow (wf : WfTyArena tys tmrs ty_len.val d) (src tgt id : Std.U32) : Prop :=
  ∃ (hi : id.val < 157) (s t : JetType),
    Represents (descAt _ hi).src s ∧ Represents (descAt _ hi).tgt t ∧
    IsJetType wf src s ∧ IsJetType wf tgt t

/-- For IDs in the current specification or outside the Rust catalog, a
successful push identifies the typed jet and binds its ID and CMR to the new
node. Failure means an invalid arrow, an unsupported ID or insufficient
capacity. The intervening scalar IDs are covered by `node_push_core_jet_total`. -/
theorem node_push_core_jet_refines (ty_len node_len : Std.Usize)
    {d : Fin ty_len.val → Ty} {nodes : Slice node.Node} {roots : Slice node.NodeRoots}
    {si ti : Fin node_len.val → Fin ty_len.val}
    {terms : (i : Fin node_len.val) → Simplicity.Term CoreJet (d (si i)) (d (ti i))}
    (wf : WfNodeArena CoreJet.jetRoot coreJetId tys tmrs ty_len.val d nodes roots node_len.val si ti terms)
    (src tgt id : Std.U32) (known : id.val < CoreJet.count ∨ 157 ≤ id.val) :
    ∃ res ns rs n, jets.core.node_push_core_jet tys tmrs ty_len nodes roots node_len src tgt id =
      ok (res, ns, rs, n) ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (hs : src.val < ty_len.val) (ht : tgt.val < ty_len.val)
          (j : CoreJet (d ⟨src.val, hs⟩) (d ⟨tgt.val, ht⟩)),
          j.id = id.val ∧
          (∃ h : idx.val < rs.length, toBytesList (rs.val[idx.val]'h).cmr = j.cmr.toBytes) ∧
          PushOk CoreJet.jetRoot coreJetId tys tmrs ty_len.val d nodes roots node_len.val si ti terms
            idx ns rs n
            { op := node.OP_JET, left := 0#u32, right := 0#u32,
              src_ty := src, tgt_ty := tgt, aux0 := id, aux1 := 0#u32, aux2 := 0#u32 }
            ⟨src.val, hs⟩ ⟨tgt.val, ht⟩ (.jet j)
      | core.result.Result.Err _ =>
        ¬ (HasCoreArrow wf.wf_ty src tgt id ∧ HasCapacity nodes roots node_len) ∧
        PushErr CoreJet.jetRoot coreJetId tys tmrs ty_len.val d nodes roots node_len si ti terms
          ns rs n := by
  rcases push_cases tys tmrs ty_len nodes roots node_len src tgt id with
    ⟨he, hn⟩ | ⟨hi, ⟨hs, ht⟩, he⟩
  · refine ⟨_, _, _, _, he, ?_, PushErr.of_hwf wf⟩
    rintro ⟨⟨hi, _, _, rs, rt, hs, ht⟩, _⟩
    exact hn hi ⟨(matches_type_iff wf.wf_ty _ rs).mpr hs, (matches_type_iff wf.wf_ty _ rt).mpr ht⟩
  obtain ⟨s, t, rs, rt, j₀, hj₀⟩ := catalog id.val hi (known.resolve_right (Nat.not_le_of_lt hi))
  obtain ⟨hsrc, ha⟩ := ((matches_type_iff wf.wf_ty _ rs).mp hs).denote
  obtain ⟨htgt, hb⟩ := ((matches_type_iff wf.wf_ty _ rt).mp ht).denote
  obtain ⟨j, hj⟩ : ∃ j : CoreJet (d ⟨src.val, hsrc⟩) (d ⟨tgt.val, htgt⟩), j.id = id.val := by
    rw [ha, hb]; exact ⟨j₀, hj₀⟩
  have hc : toBytesList (cmrAt id.val hi) = j.cmr.toBytes := by
    simpa only [cmrAt, hj] using core_jet_cmrs_getElem j
  obtain ⟨res, ns, rs, n, hp, hp'⟩ := node_push_jet_refines ty_len node_len wf src tgt id
    (cmrAt _ hi) (fun _ _ => j) (fun _ _ => hc)
    (fun _ _ => UScalar.eq_of_val_eq ((coreJetId_val j).trans hj).symm)
  refine ⟨res, ns, rs, n, he.trans hp, ?_⟩
  cases res with
  | Err _ => exact ⟨fun ⟨_, h⟩ => hp'.1 ⟨hsrc, htgt, h⟩, hp'.2⟩
  | Ok idx =>
    obtain ⟨_, _, push⟩ := hp'
    refine ⟨hsrc, htgt, j, hj, ?_, push⟩
    obtain ⟨hlen, si', ti', terms', hidx, _, _, _, hsi, hti, hterm, hwf⟩ := push
    have hlt : node_len.val < n.val := by omega
    have hr := (hwf.entry_wf ⟨node_len.val, hlt⟩).2.2.2.2.2.1
    rw [hidx]
    refine ⟨Nat.lt_of_lt_of_le hlt hwf.len_le_roots, hr.trans ?_⟩
    have ht' : terms' ⟨node_len.val, hlt⟩ =
        castTerm (congrArg d hsi.symm) (congrArg d hti.symm) (.jet j) :=
      eq_of_heq (hterm.trans (castTerm_heq _ _ _).symm)
    rw [ht', cmr_castTerm]; rfl

end CoreNodes

/-! ### Panic freedom of the scalar kernels and cell codec -/

section Word

open jets.word jets.catalog

theorem valid_width_total (w : Std.U32) :
    ∃ b, valid_width w = ok b ∧ (b = true → w = 64#u32 ∨ w.val ≤ 32) := by
  unfold valid_width
  split <;> exact ⟨_, rfl, by first | decide | simp⟩

theorem read_uint_total (cells : Slice Std.U8) (r w : Std.U32) :
    ∃ v, read_uint cells r w = ok v := by
  obtain ⟨b, hb, hw⟩ := valid_width_total w
  unfold read_uint; rw [hb, bind_tc_ok]
  split
  · rename_i h
    split
    · obtain ⟨v, hv⟩ := read_u32_total cells r
      rw [hv, bind_tc_ok]
      cases v with
      | Err _ => exact ⟨_, rfl⟩
      | Ok hi =>
        obtain ⟨v, hv⟩ := read_u32_total cells ⟨r.bv + (32#u32).bv⟩
        simp only [u32_wrap_add, hv, bind_tc_ok]
        cases v <;> exact ⟨_, rfl⟩
    · rename_i hne
      obtain ⟨v, hv, _⟩ := read_be_refines cells r w ((hw h).resolve_left hne)
      rw [hv, bind_tc_ok]; cases v <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem read_words_total (cells : Slice Std.U8) (r w n : Std.U32) :
    ∃ v, read_words cells r w n = ok v := by
  unfold read_words
  simp only [u32_wrap_add, bind_tc_ok]
  let a : Std.U32 := ⟨r.bv + w.bv⟩
  let b : Std.U32 := ⟨a.bv + w.bv⟩
  obtain ⟨x, hx⟩ := read_uint_total cells r w
  obtain ⟨y, hy⟩ := read_uint_total cells a w
  obtain ⟨z, hz⟩ := read_uint_total cells b w
  obtain ⟨t, ht⟩ := read_uint_total cells ⟨b.bv + w.bv⟩ w
  unfold b a at *
  simp only [hx, hy, hz, ht, bind_tc_ok]
  split_ifs <;> repeat' first | exact ⟨_, rfl⟩ | split

theorem write_uint_loop_total (cells : Slice Std.U8) (pos left : Std.U32) (v : Std.U64) :
    ∃ p, write_uint_loop cells pos left v = ok p := by
  have hspec : write_uint_loop cells pos left v ⦃ fun _ => True ⦄ := by
    unfold write_uint_loop
    apply loop.spec_decr_nat (measure := fun (_, n, _) => n.val) (inv := fun _ => True)
    · rintro ⟨buf, n, x⟩ _
      unfold write_uint_loop.body
      dsimp only
      split
      · rename_i hn
        obtain ⟨k, hk, he⟩ := u32_sub_ok (x := n) (y := 1#u32) hn
        obtain ⟨res, out, hout⟩ := write_bit_total buf ⟨pos.bv + k.bv⟩ (UScalar.cast .U8 x)
        simp only [hk, u32_wrap_add, lift, hout, bind_tc_ok]
        cases res <;> simp [u64_shr_ok x 1#u32 (by decide)]
        change k.val = n.val - 1 at he
        change 0 < n.val at hn
        omega
      · simp
    · trivial
  obtain ⟨_, h, _⟩ := WP.spec_imp_exists hspec; exact ⟨_, h⟩

theorem write_uint_total (cells : Slice Std.U8) (pos w : Std.U32) (v : Std.U64) :
    ∃ p, write_uint cells pos w v = ok p := by
  obtain ⟨b, hb, _⟩ := valid_width_total w
  obtain ⟨_, _, hu⟩ := write_u32_total cells pos (UScalar.cast .U32 v)
  obtain ⟨_, hl⟩ := write_uint_loop_total cells pos w v
  simp only [write_uint, hb, slice_len_ok, range_fits_refines, bind_tc_ok, lift, hu, hl]
  split_ifs <;> exact ⟨_, rfl⟩

theorem width_mask_total (w : Std.U32) : ∃ v, width_mask w = ok v := by
  unfold width_mask; split
  · exact ⟨_, rfl⟩
  · rename_i h
    rw [u64_shl_ok _ w (Nat.lt_of_not_ge h), bind_tc_ok, u64_wrap_sub]; exact ⟨_, rfl⟩

theorem mul_u64_wide_total (x y : Std.U64) : ∃ p, mul_u64_wide x y = ok p := ⟨_, rfl⟩

theorem multiply_total (w : Std.U32) (x y z t : Std.U64) : ∃ p, multiply w x y z t = ok p := by
  unfold multiply
  split
  · obtain ⟨⟨hi, lo⟩, h⟩ := mul_u64_wide_total x y
    simp only [h, bind_tc_ok, u64_wrap_add, uncurry]
    split_ifs <;> exact ⟨_, rfl⟩
  · rename_i h
    simp only [u64_wrap_mul, u64_wrap_add, bind_tc_ok, u64_shr_ok _ w (Nat.lt_of_not_ge h)]
    exact ⟨_, rfl⟩

theorem less_total (x y : Std.U64) : ∃ b, less x y = ok b := ⟨_, rfl⟩

theorem add_total (mask x y : Std.U64) (c : Bool) : ∃ o, jets.word.add mask x y c = ok o := by
  simp only [jets.word.add, u64_wrap_add, u64_wrap_sub, bind_tc_ok, less]
  split_ifs <;> exact ⟨_, rfl⟩

theorem subtract_total (x y : Std.U64) (c : Bool) : ∃ o, subtract x y c = ok o := by
  simp only [subtract, u64_wrap_sub, bind_tc_ok, less]
  split_ifs <;> exact ⟨_, rfl⟩

theorem min_total (x y : Std.U64) : ∃ z, jets.word.min x y = ok z := by
  unfold jets.word.min; split <;> exact ⟨_, rfl⟩

theorem max_total (x y : Std.U64) : ∃ z, jets.word.max x y = ok z := by
  unfold jets.word.max; split <;> exact ⟨_, rfl⟩

theorem div_mod_total (x y : Std.U64) : ∃ p, div_mod x y = ok p := by
  unfold div_mod; split
  · exact ⟨_, rfl⟩
  · rename_i h
    have hy : 0 < y.val := Nat.pos_of_ne_zero fun he => h (UScalar.eq_of_val_eq he)
    obtain ⟨a, ha, _⟩ : ∃ z, (x / y) = ok z ∧ z.val = x.val / y.val :=
      WP.spec_imp_exists (by step as ⟨z, hz⟩; exact hz)
    obtain ⟨b, hb, _⟩ : ∃ z, (x % y) = ok z ∧ z.val = x.val % y.val :=
      WP.spec_imp_exists (by step as ⟨z, hz⟩; exact hz)
    rw [ha, bind_tc_ok, hb, bind_tc_ok]; exact ⟨_, rfl⟩

theorem div_mod_128_64_loop_total (d r q : Std.U64) (n : Std.U32) :
    ∃ p, div_mod_128_64_loop d r q n = ok p := by
  have hspec : div_mod_128_64_loop d r q n ⦃ fun _ => True ⦄ := by
    unfold div_mod_128_64_loop
    apply loop.spec_decr_nat (measure := fun (_, _, left) => left.val) (inv := fun _ => True)
    · rintro ⟨x, y, left⟩ _
      unfold div_mod_128_64_loop.body
      dsimp only
      split
      · rename_i hn
        obtain ⟨k, hk, he⟩ := u32_sub_ok (x := left) (y := 1#u32) hn
        have hlt : k.val < left.val := by
          change k.val = left.val - 1 at he; change 0 < left.val at hn; omega
        simp only [u64_shr_ok _ 63#u32 (by decide), u64_shl_ok _ 1#u32 (by decide),
          u64_wrap_sub, bind_tc_ok, lift, hk]
        split_ifs <;> simp [hlt]
      · simp
    · trivial
  obtain ⟨_, h, _⟩ := WP.spec_imp_exists hspec; exact ⟨_, h⟩

theorem div_mod_128_64_total (hi lo d : Std.U64) :
    ∃ p, div_mod_128_64 hi lo d = ok p := by
  unfold div_mod_128_64
  split_ifs <;> first | exact ⟨_, rfl⟩ | exact div_mod_128_64_loop_total _ _ _ _

theorem eval_total (op : WordOp) (w : Std.U32) (c : Bool) (words : Std.U64 × Std.U64 × Std.U64 × Std.U64) :
    ∃ o, jets.word.eval op w c words = ok o := by
  rcases words with ⟨x, y, z, t⟩
  obtain ⟨mask, hm⟩ := width_mask_total w
  obtain ⟨⟨_, _⟩, hd⟩ := div_mod_total x y
  obtain ⟨⟨_, _⟩, hd'⟩ := div_mod_total y x
  obtain ⟨⟨_, _⟩, hw⟩ := div_mod_128_64_total x y z
  obtain ⟨a, ha⟩ := min_total x y
  obtain ⟨b, hb⟩ := max_total x y
  obtain ⟨d, hd''⟩ := min_total b z
  obtain ⟨_, he⟩ := max_total a d
  simp only [jets.word.eval, hm, bind_tc_ok, hd, hd', hw, ha, hb, hd'', he, uncurry]
  cases op <;> first
    | exact ⟨_, rfl⟩
    | exact add_total _ _ _ _
    | exact subtract_total _ _ _
    | exact multiply_total _ _ _ _ _
    | (dsimp only; split <;> exact ⟨_, rfl⟩)

private theorem bit_of_eq (b : Bool) : bit_of b = ok (if b then 1#u8 else 0#u8) := by
  cases b <;> rfl

theorem bit_of_total (b : Bool) : ∃ v, bit_of b = ok v := ⟨_, bit_of_eq b⟩

theorem write_tagged_total (buf : Slice Std.U8) (pos w : Std.U32) (b : Bool) (v : Std.U64) :
    ∃ p, write_tagged buf pos w b v = ok p := by
  obtain ⟨r, buf', hr⟩ := write_bit_total buf pos (if b then 1#u8 else 0#u8)
  simp only [write_tagged, bit_of_eq, hr, bind_tc_ok, u32_wrap_add]
  cases r with
  | Ok _ => exact write_uint_total _ _ _ _
  | Err _ => exact ⟨_, rfl⟩

theorem write_output_total (buf : Slice Std.U8) (pos w : Std.U32) (o : Output) :
    ∃ p, write_output buf pos w o = ok p := by
  cases o with
  | Word _ => exact write_uint_total _ _ _ _
  | Tagged _ _ => exact write_tagged_total _ _ _ _ _
  | Bit b =>
    obtain ⟨v, hv⟩ := bit_of_total b
    obtain ⟨_, _, h⟩ := write_bit_total buf pos v
    simp only [write_output, hv, bind_tc_ok]; exact ⟨_, h⟩
  | Pair x y =>
    obtain ⟨⟨r, _⟩, h⟩ := write_uint_total buf pos w x
    simp only [write_output, h, bind_tc_ok, uncurry, u32_wrap_add]
    cases r <;> first | exact ⟨_, rfl⟩ | exact write_uint_total _ _ _ _
  | Sequence b x =>
    obtain ⟨r, _, h⟩ := write_bit_total buf pos 1#u8
    simp only [write_output, h, bind_tc_ok, uncurry, u32_wrap_add]
    cases r <;> first | exact ⟨_, rfl⟩ | exact write_tagged_total _ _ _ _ _
  | Disabled =>
    obtain ⟨_, _, h⟩ := write_bit_total buf pos 0#u8; exact ⟨_, h⟩

theorem has_carry_total (op : WordOp) : ∃ b, has_carry op = ok b := by
  cases op <;> exact ⟨_, rfl⟩

theorem exec_word_jet_total (op : WordOp) (w n : Std.U32)
    (buf : Slice Std.U8) (r dst : Std.U32) :
    ∃ p, exec_word_jet op w n buf r dst = ok p := by
  have run (start bits : Std.U32) (c : Bool) :
      ∃ p, (do
        let args ← read_words buf start w bits
        match args with
        | core.result.Result.Ok v =>
          let out ← jets.word.eval op w c v
          write_output buf dst w out
        | core.result.Result.Err e => ok (core.result.Result.Err e, buf)) = ok p := by
    obtain ⟨res, h⟩ := read_words_total buf start w bits
    rw [h, bind_tc_ok]
    cases res with
    | Err _ => exact ⟨_, rfl⟩
    | Ok v =>
      obtain ⟨_, hv⟩ := eval_total op w c v
      simp only [hv, bind_tc_ok]; exact write_output_total _ _ _ _
  obtain ⟨b, hb⟩ := has_carry_total op
  unfold exec_word_jet; rw [hb, bind_tc_ok]; split
  · obtain ⟨v, hv⟩ := read_bit_total buf r
    simp only [hv, bind_tc_ok, u32_wrap_add, u32_wrap_sub]
    cases v with
    | Err _ => exact ⟨_, rfl⟩
    | Ok x => exact run _ _ (decide (x = 1#u8))
  · exact run _ _ false

end Word

/-! ### 6. Pure leaf jet functions: refinement and panic-freedom -/

private theorem add_carries_refines (x y : Std.U32) :
    jets.core.add_carries x y = ok (decide (2 ^ 32 ≤ x.bv.toNat + y.bv.toNat)) := by
  unfold jets.core.add_carries
  have hy := u32_val_le_max y; rw [u32_max_eq] at hy
  obtain ⟨z, hz, hz_val⟩ := u32_sub_ok (x := core.num.U32.MAX) (y := y) (by rw [u32_max_val]; exact hy)
  rw [hz, bind_tc_ok]; congr 1; rw [decide_eq_decide]
  show z.val < x.val ↔ 2 ^ 32 ≤ x.bv.toNat + y.bv.toNat
  rw [hz_val, u32_max_val]; change 4294967295 - y.val < x.val ↔ 4294967296 ≤ x.val + y.val; omega

theorem add_carries_total (x y : Std.U32) : ∃ b, jets.core.add_carries x y = ok b :=
  ⟨_, add_carries_refines x y⟩

theorem jet_add_32_refines (x y : Std.U32) :
    jets.core.jet_add_32 x y =
      ok (decide (2 ^ 32 ≤ x.bv.toNat + y.bv.toNat), ⟨x.bv + y.bv⟩) := by
  unfold jets.core.jet_add_32
  obtain ⟨s, hs, hsbv⟩ := wrapping_add_bv x y
  rw [add_carries_refines, bind_tc_ok, hs, bind_tc_ok]
  have hs_eq : s = ⟨x.bv + y.bv⟩ := by cases s; subst hsbv; rfl
  rw [hs_eq]

theorem jet_add_32_total (x y : Std.U32) : ∃ res, jets.core.jet_add_32 x y = ok res :=
  ⟨_, jet_add_32_refines x y⟩

theorem jet_full_add_32_refines (c : Bool) (x y : Std.U32) :
    jets.core.jet_full_add_32 c x y =
      ok (decide (2 ^ 32 ≤ x.bv.toNat + y.bv.toNat + if c then 1 else 0),
          ⟨x.bv + y.bv + if c then 1#32 else 0#32⟩) := by
  unfold jets.core.jet_full_add_32
  set z : Std.U32 := if c then 1#u32 else 0#u32
  have hz : (if c then ok 1#u32 else ok 0#u32 : RustM Std.U32) = ok z := by cases c <;> rfl
  have hz_bv : z.bv = if c then 1#32 else 0#32 := by cases c <;> rfl
  have hz_nat : z.bv.toNat = if c then 1 else 0 := by cases c <;> decide
  obtain ⟨s, hs, hsbv⟩ := wrapping_add_bv x y
  obtain ⟨t, ht, htbv⟩ := wrapping_add_bv s z
  have ht_eq : t = ⟨x.bv + y.bv + if c then 1#32 else 0#32⟩ := by
    cases t; exact congrArg UScalar.mk (by simpa [hsbv, hz_bv] using htbv)
  rw [hz, bind_tc_ok, hs, bind_tc_ok, add_carries_refines, bind_tc_ok]
  have hcarry :
      (if decide (2 ^ 32 ≤ x.bv.toNat + y.bv.toNat) = true then ok true
       else jets.core.add_carries s z) =
      ok (decide (2 ^ 32 ≤ x.bv.toNat + y.bv.toNat + if c then 1 else 0)) := by
    by_cases h1 : 2 ^ 32 ≤ x.bv.toNat + y.bv.toNat
    · simp only [decide_eq_true h1, ↓reduceIte, ok.injEq]; exact (decide_eq_true (by omega)).symm
    · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte, add_carries_refines, ok.injEq]
      rw [hsbv, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega), hz_nat]
  rw [hcarry, bind_tc_ok, ht, bind_tc_ok, ht_eq]

theorem jet_full_add_32_total (c : Bool) (x y : Std.U32) :
    ∃ res, jets.core.jet_full_add_32 c x y = ok res := ⟨_, jet_full_add_32_refines c x y⟩

theorem jet_eq_32_refines (x y : Std.U32) : jets.core.jet_eq_32 x y = ok (x.bv == y.bv) := by
  unfold jets.core.jet_eq_32; congr 1
  cases x with | mk xb => cases y with | mk yb => by_cases h : xb = yb <;> simp [h]

theorem jet_eq_32_total (x y : Std.U32) : ∃ res, jets.core.jet_eq_32 x y = ok res := ⟨_, rfl⟩
theorem jet_and_32_refines (x y : Std.U32) : jets.core.jet_and_32 x y = ok ⟨x.bv &&& y.bv⟩ := rfl
theorem jet_and_32_total (x y : Std.U32) : ∃ res, jets.core.jet_and_32 x y = ok res := ⟨_, rfl⟩
theorem jet_or_32_refines (x y : Std.U32) : jets.core.jet_or_32 x y = ok ⟨x.bv ||| y.bv⟩ := rfl
theorem jet_or_32_total (x y : Std.U32) : ∃ res, jets.core.jet_or_32 x y = ok res := ⟨_, rfl⟩
theorem jet_xor_32_refines (x y : Std.U32) : jets.core.jet_xor_32 x y = ok ⟨x.bv ^^^ y.bv⟩ := rfl
theorem jet_xor_32_total (x y : Std.U32) : ∃ res, jets.core.jet_xor_32 x y = ok res := ⟨_, rfl⟩

theorem jet_ch_32_refines (x y z : Std.U32) :
    ∃ r, jets.core.jet_ch_32 x y z = ok r ∧ r.bv = Simplicity.SHA256.ch x.bv y.bv z.bv :=
  ch_refines x y z

theorem jet_ch_32_total (x y z : Std.U32) : ∃ res, jets.core.jet_ch_32 x y z = ok res :=
  let ⟨r, hr, _⟩ := jet_ch_32_refines x y z; ⟨r, hr⟩

theorem jet_maj_32_refines (x y z : Std.U32) :
    ∃ r, jets.core.jet_maj_32 x y z = ok r ∧ r.bv = Simplicity.SHA256.maj x.bv y.bv z.bv :=
  maj_refines x y z

theorem jet_maj_32_total (x y z : Std.U32) : ∃ res, jets.core.jet_maj_32 x y z = ok res :=
  let ⟨r, hr, _⟩ := jet_maj_32_refines x y z; ⟨r, hr⟩

theorem jet_sha_256_block_refines (h : Array Std.U32 8#usize) (block : Array Std.U8 64#usize) :
    ∃ r, jets.core.jet_sha_256_block h block = ok r ∧
      toHash256 r = Simplicity.SHA256.compressBytes (toHash256 h) (toBytesList block) :=
  compress_refines h block

theorem jet_sha_256_block_total (h : Array Std.U32 8#usize) (block : Array Std.U8 64#usize) :
    ∃ res, jets.core.jet_sha_256_block h block = ok res :=
  let ⟨r, hr, _⟩ := jet_sha_256_block_refines h block; ⟨r, hr⟩

/-! ### 7. Composite I/O helpers & headline `exec_core_jet_refines` -/

private theorem read_u32_of_match {cells : Slice Std.U8} {r : Std.U32}
    {x : (Simplicity.Ty.word 5).Sem}
    (hr : r.val + 32 ≤ min (8 * cells.length) U32.max)
    (hin : CellsMatch cells r.val (Simplicity.BitMachine.encode x)) :
    jets.read_u32 cells r = ok (core.result.Result.Ok ⟨Simplicity.CoreJet.toU32 x⟩) := by
  obtain ⟨res, hrun, hspec⟩ := read_u32_refines cells r
  rw [if_pos hr] at hspec; obtain ⟨v, rfl, hv⟩ := hspec
  have hbits := (cellsMatch_u32_iff cells r.val x).mp hin
  have hveq : v = ⟨Simplicity.CoreJet.toU32 x⟩ := by
    cases v; congr 1; apply BitVec.eq_of_getLsbD_eq; intro j hj; change j < 32 at hj
    have h1 := hv (31 - j) (by omega)
    rw [show 31 - (31 - j) = j by omega] at h1
    rw [h1, hbits (31 - j) (by omega), show 31 - (31 - j) = j by omega]
  rwa [hveq] at hrun

open jets.word jets.catalog

private def widen (x : BitVec 32) : Std.U64 := ⟨x.setWidth 64⟩

private theorem read_uint32_of_match {cells : Slice Std.U8} {r : Std.U32}
    {x : (Simplicity.Ty.word 5).Sem}
    (hr : r.val + 32 ≤ min (8 * cells.length) U32.max)
    (hin : CellsMatch cells r.val (Simplicity.BitMachine.encode x)) :
    read_uint cells r 32#u32 = ok (.Ok (widen (Simplicity.CoreJet.toU32 x))) := by
  change (do
    let v ← jets.read_u32 cells r
    match v with
    | core.result.Result.Ok a => ok (core.result.Result.Ok (UScalar.cast .U64 a))
    | core.result.Result.Err e => ok (core.result.Result.Err e)) = _
  rw [read_u32_of_match hr hin, bind_tc_ok]; rfl

private theorem read_pair_of_match {cells : Slice Std.U8} {r : Std.U32}
    {x y : (Simplicity.Ty.word 5).Sem}
    (hr : r.val + 64 ≤ min (8 * cells.length) U32.max)
    (hin : CellsMatch cells r.val (Simplicity.BitMachine.encode (A := .word 6) (x, y))) :
    read_words cells r 32#u32 64#u32 =
      ok (.Ok (widen (Simplicity.CoreJet.toU32 x), widen (Simplicity.CoreJet.toU32 y), 0#u64, 0#u64)) := by
  obtain ⟨p, hp, he⟩ := wrapping_add_no_wrap (x := r) (y := 32#u32)
    (by change r.val + 32 ≤ U32.max; omega)
  change p.val = r.val + 32 at he
  have hy : CellsMatch cells p.val (Simplicity.BitMachine.encode y) := by
    have h := hin.append_right
    rwa [Simplicity.BitMachine.encode_length, Simplicity.Ty.word_bitSize, ← he] at h
  simp only [read_words, read_uint32_of_match (by omega) hin.append_left, hp,
    read_uint32_of_match (by omega) hy, bind_tc_ok]
  rfl

private theorem read_triple_of_match {cells : Slice Std.U8} {r : Std.U32}
    {x y z : (Simplicity.Ty.word 5).Sem}
    (hr : r.val + 96 ≤ min (8 * cells.length) U32.max)
    (hin : CellsMatch cells r.val
      (Simplicity.BitMachine.encode (A := .prod (.word 5) (.word 6)) (x, (y, z)))) :
    read_words cells r 32#u32 96#u32 =
      ok (.Ok (widen (Simplicity.CoreJet.toU32 x), widen (Simplicity.CoreJet.toU32 y),
        widen (Simplicity.CoreJet.toU32 z), 0#u64)) := by
  obtain ⟨p, hp, he⟩ := wrapping_add_no_wrap (x := r) (y := 32#u32)
    (by change r.val + 32 ≤ U32.max; omega)
  change p.val = r.val + 32 at he
  obtain ⟨q, hq, hf⟩ := wrapping_add_no_wrap (x := p) (y := 32#u32)
    (by change p.val + 32 ≤ U32.max; omega)
  change q.val = p.val + 32 at hf
  have hyz : CellsMatch cells p.val (Simplicity.BitMachine.encode (A := .word 6) (y, z)) := by
    have h := hin.append_right
    rwa [Simplicity.BitMachine.encode_length, Simplicity.Ty.word_bitSize, ← he] at h
  have hz : CellsMatch cells q.val (Simplicity.BitMachine.encode z) := by
    have h := hyz.append_right
    rwa [Simplicity.BitMachine.encode_length, Simplicity.Ty.word_bitSize, ← hf] at h
  simp only [read_words, read_uint32_of_match (by omega) hin.append_left, hp,
    read_uint32_of_match (by omega) hyz.append_left, hq, read_uint32_of_match (by omega) hz, bind_tc_ok]
  rfl

private theorem narrow_widen (x : BitVec 32) : (widen x).bv.setWidth 32 = x := by
  change (x.setWidth 64).setWidth 32 = x
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

private theorem narrow_ch (x y z : BitVec 32) :
    ((widen x &&& widen y) ^^^ (~~~(widen x) &&& widen z)).bv.setWidth 32 =
      Simplicity.SHA256.ch x y z := by
  change ((x.setWidth 64 &&& y.setWidth 64) ^^^ (~~~(x.setWidth 64) &&& z.setWidth 64)).setWidth 32 = _
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [Simplicity.SHA256.ch, hi]

private theorem narrow_maj (x y z : BitVec 32) :
    ((widen x &&& widen y) ^^^ (widen x &&& widen z) ^^^ (widen y &&& widen z)).bv.setWidth 32 =
      Simplicity.SHA256.maj x y z := by
  simp only [UScalar.bv_xor, BitVec.setWidth_xor, UScalar.bv_and, BitVec.setWidth_and,
    narrow_widen, Simplicity.SHA256.maj]

private theorem widen_eq (x y : BitVec 32) : decide (widen x = widen y) = (x == y) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]
  constructor
  · intro h; rw [← narrow_widen x, h, narrow_widen]
  · intro h; rw [h]

-- The sum of two zero-extended 32-bit words fits 64 bits even with carry.
private theorem add32_wide (x y : BitVec 32) (c : Bool) :
    jets.word.add 4294967295#u64 (widen x) (widen y) c =
      ok (.Tagged (decide (2 ^ 32 ≤ x.toNat + y.toNat + if c then 1 else 0))
        ⟨(widen x).bv + (widen y).bv + (if c then 1#64 else 0#64)⟩) := by
  have hx := x.isLt
  have hy := y.isLt
  have hs : (widen x).bv.toNat = x.toNat := BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)
  have ht : (widen y).bv.toNat = y.toNat := BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)
  have hsum : ((widen x).bv + (widen y).bv).toNat = x.toNat + y.toNat := by
    rw [BitVec.toNat_add, hs, ht, Nat.mod_eq_of_lt (by omega)]
  have hdiff : ((4294967295#u64).bv - (widen y).bv).toNat = 4294967295 - y.toNat := by
    rw [BitVec.toNat_sub_of_le (by show (widen y).bv.toNat ≤ 4294967295; omega), ht]; rfl
  have hc0 : ((4294967295#u64).bv - (0#u64).bv).toNat = 4294967295 := rfl
  have hc1 : ((4294967295#u64).bv - (1#u64).bv).toNat = 4294967294 := rfl
  cases c <;> simp only [jets.word.add, less, u64_wrap_add, u64_wrap_sub, bind_tc_ok,
    Bool.false_eq_true, ↓reduceIte, UScalar.lt_equiv, UScalar.val, hs, hsum, hdiff, hc0, hc1]
  all_goals
    split
    · simp only [bind_tc_ok, ok.injEq, Output.Tagged.injEq, true_eq_decide_iff]
      exact ⟨by omega, rfl⟩
    · simp only [bind_tc_ok, ok.injEq, Output.Tagged.injEq, decide_eq_decide]
      exact ⟨by omega, rfl⟩

private theorem mask32 : width_mask 32#u32 = ok 4294967295#u64 := rfl

private theorem write_word32 (cells : Slice Std.U8) (w : Std.U32) (v : Std.U64) :
    write_output cells w 32#u32 (.Word v) = jets.write_u32 cells w ⟨v.bv.setWidth 32⟩ := rfl

private theorem write_bit32 (cells : Slice Std.U8) (w : Std.U32) (b : Bool) :
    write_output cells w 32#u32 (.Bit b) = jets.write_bit cells w (if b then 1#u8 else 0#u8) := by
  cases b <;> rfl

private theorem narrow_sum (x y : BitVec 32) (c : Bool) :
    (⟨(widen x).bv + (widen y).bv + (if c then 1#64 else 0#64)⟩ : Std.U64).bv.setWidth 32 =
      x + y + (if c then 1#32 else 0#32) := by
  change ((widen x).bv + (widen y).bv + (if c then 1#64 else 0#64)).setWidth 32 = _
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide),
    narrow_widen, narrow_widen]
  cases c <;> rfl

private theorem pair_bits (h : (Simplicity.Ty.word 6).bitSize ≤ UScalar.cMax .U32) :
    (UScalar.ofNat (Simplicity.Ty.word 6).bitSize h : Std.U32) = 64#u32 := rfl

private theorem triple_bits
    (h : (Simplicity.Ty.prod (.word 5) (.word 6)).bitSize ≤ UScalar.cMax .U32) :
    (UScalar.ofNat (Simplicity.Ty.prod (.word 5) (.word 6)).bitSize h : Std.U32) = 96#u32 := rfl

private theorem write_u32_of_bv {cells : Slice Std.U8} {w : Std.U32} (v : BitVec 32)
    (hw : w.val + 32 ≤ min (8 * cells.length) U32.max) :
    ∃ cells', jets.write_u32 cells w ⟨v⟩ = ok (core.result.Result.Ok (), cells') ∧
      cells'.length = cells.length ∧
      CellsMatch cells' w.val (Simplicity.BitMachine.encode (Simplicity.CoreJet.ofU32 v)) ∧
      ∀ q, (q < w.val ∨ w.val + 32 ≤ q) → bitAt cells' q = bitAt cells q := by
  obtain ⟨res, cells', hrun, hspec⟩ := write_u32_refines cells w ⟨v⟩
  rw [if_pos hw] at hspec; obtain ⟨rfl, hlen, hbits, hpres⟩ := hspec
  exact ⟨cells', hrun, hlen, (cellsMatch_word_iff cells' w.val 5 v).mpr hbits, hpres⟩

private theorem write_bit_of_bool {cells : Slice Std.U8} {w : Std.U32} (b : Bool)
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

private theorem write_carry_u32_refines {cells : Slice Std.U8} {w : Std.U32}
    (c : Bool) (s : Std.U64) (hw : w.val + 33 ≤ min (8 * cells.length) U32.max) :
    ∃ cells', write_output cells w 32#u32 (.Tagged c s) = ok (core.result.Result.Ok (), cells') ∧
      cells'.length = cells.length ∧
      CellsMatch cells' w.val
        (Simplicity.BitMachine.encode (A := .prod (.word 0) (.word 5))
          (Simplicity.CoreJet.ofBit c, Simplicity.CoreJet.ofU32 (s.bv.setWidth 32))) ∧
      ∀ q, (q < w.val ∨ w.val + 33 ≤ q) → bitAt cells' q = bitAt cells q := by
  obtain ⟨p, hp', hp⟩ := wrapping_add_no_wrap (x := w) (y := 1#u32)
    (by change w.val + 1 ≤ U32.max; omega)
  change p.val = w.val + 1 at hp
  obtain ⟨cells1, hwb, hlen1, hcm1, hpres1⟩ := write_bit_of_bool c (cells := cells) (w := w) (by omega)
  obtain ⟨cells2, hwu, hlen2, hcm2, hpres2⟩ :=
    write_u32_of_bv (s.bv.setWidth 32) (cells := cells1) (w := p) (by rw [hlen1, hp]; omega)
  simp only [write_output, write_tagged, bit_of_eq, bind_tc_ok, hwb, uncurry, hp']
  change ∃ cells', jets.write_u32 cells1 p ⟨s.bv.setWidth 32⟩ = _ ∧ _
  rw [hwu]
  refine ⟨cells2, rfl, hlen2.trans hlen1, ?_, fun q hq => by rw [hpres2 q (by omega), hpres1 q (by omega)]⟩
  have hcm1' : CellsMatch cells2 w.val (Simplicity.BitMachine.encode (Simplicity.CoreJet.ofBit c)) :=
    hcm1.congr_range fun k hk => by
      rw [Simplicity.BitMachine.encode_length] at hk; exact hpres2 (w.val + k) (by change k < 1 at hk; omega)
  refine hcm1'.append ?_
  rwa [Simplicity.BitMachine.encode_length, show w.val + (Simplicity.Ty.word 0).bitSize = p.val by
    change w.val + 1 = p.val; omega]

private theorem write_u32s_8_of_arr {cells : Slice Std.U8} {w : Std.U32}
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

private theorem read_u32s_8_of_match {cells : Slice Std.U8} {r : Std.U32}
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

private theorem read_bytes_64_of_match {cells : Slice Std.U8} {r : Std.U32}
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

-- The word-valued logic jets all finish with exactly the same frame update.
private theorem finish_word32 {cells : Slice Std.U8} {w : Std.U32} (v : BitVec 32)
    (n : Std.U32) (hw : w.val + 32 ≤ min (8 * cells.length) U32.max) :
    ∃ res cells', (do
      let (cells1, res) ← do
        let (res, cells2) ← jets.write_u32 cells w ⟨v⟩
        ok (cells2, res)
      match res with
      | core.result.Result.Ok _ => ok (core.result.Result.Ok n, cells1)
      | core.result.Result.Err e => ok (core.result.Result.Err e, cells1)) = ok (res, cells') ∧
      res = core.result.Result.Ok n ∧ cells'.length = cells.length ∧
      CellsMatch cells' w.val (Simplicity.BitMachine.encode (Simplicity.CoreJet.ofU32 v)) ∧
      ∀ q, (q < w.val ∨ w.val + 32 ≤ q) → bitAt cells' q = bitAt cells q := by
  obtain ⟨cells', hwu, hlen, hcm, hpres⟩ := write_u32_of_bv v hw
  rw [hwu, bind_tc_ok]; exact ⟨_, cells', rfl, rfl, hlen, hcm, hpres⟩

-- Reduce the shared dispatcher once, before specializing the width and inputs.
private theorem scalar_equations {w : Std.U32} {m : Std.U64} (hm : width_mask w = ok m)
    (c : Bool) (x y z t : Std.U64) :
    jets.word.eval .Add w c (x, y, z, t) = jets.word.add m x y c ∧
    jets.word.eval .FullAdd w c (x, y, z, t) = jets.word.add m x y c ∧
    jets.word.eval .Eq w c (x, y, z, t) = ok (.Bit (decide (x = y))) ∧
    jets.word.eval .And w c (x, y, z, t) = ok (.Word (x &&& y)) ∧
    jets.word.eval .Or w c (x, y, z, t) = ok (.Word (x ||| y)) ∧
    jets.word.eval .Xor w c (x, y, z, t) = ok (.Word (x ^^^ y)) ∧
    jets.word.eval .Ch w c (x, y, z, t) = ok (.Word ((x &&& y) ^^^ (~~~x &&& z))) ∧
    jets.word.eval .Maj w c (x, y, z, t) = ok (.Word ((x &&& y) ^^^ (x &&& z) ^^^ (y &&& z))) := by
  simp only [jets.word.eval, uncurry, hm, bind_tc_ok, lift, and_self]

private def operation : {A B : Simplicity.Ty} → Simplicity.CoreJet A B → Op × Std.U32
  | _, _, .verify => (.Verify, 0#u32)
  | _, _, .sha256Iv => (.Sha256Iv, 0#u32)
  | _, _, .sha256Block => (.Sha256Block, 0#u32)
  | _, _, .add32 => (.Word .Add, 32#u32)
  | _, _, .fullAdd32 => (.Word .FullAdd, 32#u32)
  | _, _, .eq32 => (.Word .Eq, 32#u32)
  | _, _, .and32 => (.Word .And, 32#u32)
  | _, _, .or32 => (.Word .Or, 32#u32)
  | _, _, .xor32 => (.Word .Xor, 32#u32)
  | _, _, .ch32 => (.Word .Ch, 32#u32)
  | _, _, .maj32 => (.Word .Maj, 32#u32)

private theorem descriptor_op {A B : Simplicity.Ty} (j : Simplicity.CoreJet A B) :
    ((descAt j.id (coreJet_lt j)).op, (descAt j.id (coreJet_lt j)).width) = operation j := by
  cases j <;> unfold descAt jets.catalog.DESCS <;> rfl

/-- **Headline Core-Jet Functional Refinement**:
for any core jet `j : CoreJet A B` and semantic input `a : A.Sem` encoded MSB-first
at `[r, r + A.bitSize)` with valid read/write cell bounds (ranges may overlap):
- if `j.eval a = none` (i.e. `verify false`), `exec_core_jet` returns
  `Err JetError.Failed` leaving `cells` untouched;
- if `j.eval a = some b`, `exec_core_jet` returns `Ok B.bitSize` preserving
  `cells.length`, writing `BitMachine.encode b` to `[w, w + B.bitSize)`, and
  preserving every bit cell outside `[w, w + B.bitSize)`. -/
theorem exec_core_jet_refines {A B : Simplicity.Ty} (j : Simplicity.CoreJet A B)
    (cells : Slice Std.U8) (r w : Std.U32) (a : A.Sem)
    (hr : r.val + A.bitSize ≤ min (8 * cells.length) U32.max)
    (hw : w.val + B.bitSize ≤ min (8 * cells.length) U32.max)
    (hin : CellsMatch cells r.val (Simplicity.BitMachine.encode a)) :
    ∃ res cells',
      jets.core.exec_core_jet (coreJetId j) cells r w = ok (res, cells') ∧
      match j.eval a with
      | none =>
          res = core.result.Result.Err jets.JetError.Failed ∧ cells' = cells
      | some b =>
          res = core.result.Result.Ok (UScalar.ofNat B.bitSize (coreJet_outBits_cMax j)) ∧
          cells'.length = cells.length ∧
          CellsMatch cells' w.val (Simplicity.BitMachine.encode b) ∧
          ∀ q, (q < w.val ∨ w.val + B.bitSize ≤ q) → bitAt cells' q = bitAt cells q := by
  have hin_val : (UScalar.ofNat A.bitSize (coreJet_inBits_cMax j)).val = A.bitSize := by
    cases j <;> decide
  have hout_val : (UScalar.ofNat B.bitSize (coreJet_outBits_cMax j)).val = B.bitSize := by
    cases j <;> decide
  obtain ⟨hop, hwidth⟩ := Prod.mk.inj (descriptor_op j)
  unfold jets.core.exec_core_jet
  simp only [core_jet_in_bits_refines j, core_jet_out_bits_refines j, slice_len_ok,
    range_fits_refines, Slice.len_val, hin_val, hout_val, decide_eq_true hr, decide_eq_true hw,
    descriptor_refines j, hop, hwidth, bind_tc_ok, ↓reduceIte]
  clear hop hwidth hin_val hout_val
  cases j with
  | verify =>
    have hr1 : r.val < 8 * cells.length := by change r.val + 1 ≤ _ at hr; omega
    simp only [jets.core.exec_verify, read_bit_refines, if_pos hr1, bind_tc_ok]
    have hbit := (cellsMatch_bit_iff cells r.val a).mp hin
    cases a with
    | inl u =>
      cases u; simp only [Simplicity.CoreJet.toBit] at hbit
      simp only [hbit, Bool.false_eq_true, ↓reduceIte, Simplicity.CoreJet.eval]
      exact ⟨_, cells, rfl, rfl, rfl⟩
    | inr u =>
      cases u; simp only [Simplicity.CoreJet.toBit] at hbit
      simp only [hbit, ↓reduceIte, Simplicity.CoreJet.eval]
      exact ⟨_, cells, rfl, rfl, rfl, CellsMatch.nil _ _, fun _ _ => rfl⟩
  | add32 =>
    rcases a with ⟨x, y⟩
    simp only [exec_word_jet, has_carry, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
    change r.val + 64 ≤ _ at hr
    rw [pair_bits, read_pair_of_match hr hin, bind_tc_ok]
    simp only [scalar_equations mask32, add32_wide, bind_tc_ok]
    obtain ⟨cells', hwc, hlen, hcm, hpres⟩ :=
      write_carry_u32_refines (decide (2 ^ 32 ≤ (Simplicity.CoreJet.toU32 x).toNat +
        (Simplicity.CoreJet.toU32 y).toNat + if false then 1 else 0))
        ⟨(widen (Simplicity.CoreJet.toU32 x)).bv + (widen (Simplicity.CoreJet.toU32 y)).bv +
          (if false then 1#64 else 0#64)⟩
        (by change w.val + 33 ≤ _ at hw; exact hw)
    rw [hwc, bind_tc_ok]
    rw [narrow_sum] at hcm
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, Nat.add_zero] at hcm
    exact ⟨_, cells', rfl, rfl, hlen, hcm, hpres⟩
  | fullAdd32 =>
    rcases a with ⟨c, x, y⟩
    simp only [exec_word_jet, has_carry, bind_tc_ok, ↓reduceIte]
    have hbit := (cellsMatch_bit_iff cells r.val c).mp hin.append_left
    change r.val + 65 ≤ _ at hr
    obtain ⟨p, ho, hp⟩ := wrapping_add_no_wrap (x := r) (y := 1#u32)
      (by change r.val + 1 ≤ U32.max; omega)
    change p.val = r.val + 1 at hp
    have hin_xy : CellsMatch cells p.val (Simplicity.BitMachine.encode (A := .word 6) (x, y)) := by
      have h := hin.append_right
      rwa [Simplicity.BitMachine.encode_length, show r.val + (Simplicity.Ty.word 0).bitSize = p.val by
        change r.val + 1 = p.val; omega] at h
    have hcb : (decide ((if Simplicity.CoreJet.toBit c then 1#u8 else 0#u8) = 1#u8)) =
        Simplicity.CoreJet.toBit c := by cases Simplicity.CoreJet.toBit c <;> decide
    rw [read_bit_refines, if_pos (by omega), hbit, bind_tc_ok]
    dsimp only
    rw [ho, bind_tc_ok, show core.num.U32.wrapping_sub
        (UScalar.ofNat _ (coreJet_inBits_cMax .fullAdd32)) 1#u32 = ok 64#u32 from rfl, bind_tc_ok]
    rw [read_pair_of_match (by omega) hin_xy, bind_tc_ok]
    simp only [hcb, scalar_equations mask32, add32_wide, bind_tc_ok]
    obtain ⟨cells', hwc, hlen, hcm, hpres⟩ :=
      write_carry_u32_refines (decide (2 ^ 32 ≤ (Simplicity.CoreJet.toU32 x).toNat +
        (Simplicity.CoreJet.toU32 y).toNat + if (Simplicity.CoreJet.toBit c) then 1 else 0))
        ⟨(widen (Simplicity.CoreJet.toU32 x)).bv + (widen (Simplicity.CoreJet.toU32 y)).bv +
          (if (Simplicity.CoreJet.toBit c) then 1#64 else 0#64)⟩
        (by change w.val + 33 ≤ _ at hw; exact hw)
    rw [hwc, bind_tc_ok]
    simp only [narrow_sum] at hcm
    exact ⟨_, cells', rfl, rfl, hlen, hcm, hpres⟩
  | eq32 =>
    rcases a with ⟨x, y⟩
    simp only [exec_word_jet, has_carry, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
    change r.val + 64 ≤ _ at hr
    rw [pair_bits, read_pair_of_match hr hin, bind_tc_ok]
    simp only [scalar_equations mask32, bind_tc_ok, widen_eq, write_bit32]
    obtain ⟨cells', hwb, hlen, hcm, hpres⟩ :=
      write_bit_of_bool (Simplicity.CoreJet.toU32 x == Simplicity.CoreJet.toU32 y)
        (cells := cells) (w := w) (by change w.val + 1 ≤ _ at hw; exact hw)
    rw [hwb, bind_tc_ok]; exact ⟨_, cells', rfl, rfl, hlen, hcm, hpres⟩
  | and32 | or32 | xor32 =>
    rcases a with ⟨x, y⟩
    simp only [exec_word_jet, has_carry, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
    change r.val + 64 ≤ _ at hr
    rw [pair_bits, read_pair_of_match hr hin, bind_tc_ok]
    simp only [scalar_equations mask32, bind_tc_ok, write_word32, Simplicity.CoreJet.eval,
      UScalar.bv_and, BitVec.setWidth_and, UScalar.bv_or, BitVec.setWidth_or,
      UScalar.bv_xor, BitVec.setWidth_xor, narrow_widen]
    exact finish_word32 _ _ hw
  | ch32 | maj32 =>
    rcases a with ⟨x, y, z⟩
    simp only [exec_word_jet, has_carry, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
    change r.val + 96 ≤ _ at hr
    rw [triple_bits, read_triple_of_match hr hin, bind_tc_ok]
    simp only [scalar_equations mask32, bind_tc_ok, write_word32, Simplicity.CoreJet.eval,
      narrow_ch, narrow_maj]
    exact finish_word32 _ _ hw
  | sha256Iv =>
    cases a
    simp only [jets.core.exec_sha_256_iv]
    obtain ⟨cells', hwu, hlen, hcm, hpres⟩ :=
      write_u32s_8_of_arr sha256.IV (by change w.val + 256 ≤ _ at hw; exact hw)
    rw [hwu, bind_tc_ok]; rw [iv_refines] at hcm
    exact ⟨_, cells', rfl, rfl, hlen, hcm, hpres⟩
  | sha256Block =>
    rcases a with ⟨hVal, bl, br⟩
    dsimp only
    unfold jets.core.exec_sha_256_block
    obtain ⟨o, ho, ho_spec⟩ := u32_checked_add_spec r 256#u32
    rw [if_pos (by change r.val + 768 ≤ _ at hr; change r.val + 256 ≤ U32.max; omega)] at ho_spec
    obtain ⟨p, rfl, hp⟩ := ho_spec; change p.val = r.val + 256 at hp
    have hin_blk : CellsMatch cells p.val (Simplicity.BitMachine.encode (A := .word 9) (bl, br)) := by
      have h := hin.append_right
      rwa [Simplicity.BitMachine.encode_length, Simplicity.Ty.word_bitSize, ← hp] at h
    obtain ⟨hArr, hh_run, hh_eq⟩ :=
      read_u32s_8_of_match (by change r.val + 768 ≤ _ at hr; omega) hin.append_left
    obtain ⟨bArr, hb_run, hb_eq⟩ :=
      read_bytes_64_of_match (by change r.val + 768 ≤ _ at hr; omega) hin_blk
    obtain ⟨outArr, hout_run, hout_eq⟩ := jet_sha_256_block_refines hArr bArr
    obtain ⟨cells', hwu, hlen, hcm, hpres⟩ :=
      write_u32s_8_of_arr outArr (by change w.val + 256 ≤ _ at hw; exact hw)
    rw [ho, bind_tc_ok]; dsimp only
    rw [hh_run, bind_tc_ok]; dsimp only
    rw [hb_run, bind_tc_ok]; dsimp only
    rw [hout_run, bind_tc_ok, hwu, bind_tc_ok]
    rw [hout_eq, hh_eq, hb_eq, ← Simplicity.SHA256.compress2x32_eq_compressBytes] at hcm
    exact ⟨_, cells', rfl, rfl, hlen, hcm, hpres⟩

/-! ### 8. Unconditional `exec_core_jet_total` -/

private theorem exec_sha_256_block_total (cells : Slice Std.U8) (r w : Std.U32) :
    ∃ res cells', jets.core.exec_sha_256_block cells r w = ok (res, cells') := by
  unfold jets.core.exec_sha_256_block
  obtain ⟨o, ho, _⟩ := u32_checked_add_spec r 256#u32; rw [ho, bind_tc_ok]
  cases o with
  | none => exact ⟨_, _, rfl⟩
  | some p =>
    dsimp only; obtain ⟨rh, hrh⟩ := read_u32s_8_total cells r; rw [hrh, bind_tc_ok]
    cases rh with
    | Err _ => exact ⟨_, _, rfl⟩
    | Ok h =>
      dsimp only; obtain ⟨rb, hrb⟩ := read_bytes_64_total cells p; rw [hrb, bind_tc_ok]
      cases rb with
      | Err _ => exact ⟨_, _, rfl⟩
      | Ok b =>
        dsimp only; obtain ⟨a, ha⟩ := jet_sha_256_block_total h b; rw [ha, bind_tc_ok]
        exact write_u32s_8_total cells w a

theorem exec_sha_256_iv_total (cells : Slice Std.U8) (w : Std.U32) :
    ∃ res cells', jets.core.exec_sha_256_iv cells w = ok (res, cells') :=
  write_u32s_8_total _ _ _

theorem exec_verify_total (cells : Slice Std.U8) (r : Std.U32) :
    ∃ res, jets.core.exec_verify cells r = ok res := by
  obtain ⟨v, hv⟩ := read_bit_total cells r
  unfold jets.core.exec_verify; rw [hv, bind_tc_ok]
  cases v with
  | Err _ => exact ⟨_, rfl⟩
  | Ok b => by_cases h : b = 0#u8 <;> simp [h]

private theorem bind_dispatch_total {m : RustM ((Slice Std.U8) × core.result.Result Unit jets.JetError)}
    {r1 : core.result.Result Std.U32 jets.JetError}
    (hm : ∃ p, m = ok p) :
    ∃ res cells', (do
      let (cells1, res) ← m
      match res with
      | core.result.Result.Ok _ => ok (r1, cells1)
      | core.result.Result.Err e => ok (core.result.Result.Err e, cells1)) = ok (res, cells') := by
  obtain ⟨⟨c, r⟩, hm⟩ := hm; rw [hm, bind_tc_ok]; cases r <;> exact ⟨_, _, rfl⟩

/-- `exec_core_jet` never panics on any inputs (including unknown jet ids and
out-of-bounds cursors). -/
theorem exec_core_jet_total (jet_id : Std.U32) (cells : Slice Std.U8) (r_cursor w_cursor : Std.U32) :
    ∃ res cells', jets.core.exec_core_jet jet_id cells r_cursor w_cursor = ok (res, cells') := by
  unfold jets.core.exec_core_jet
  obtain ⟨r, hr⟩ := core_jet_in_bits_total jet_id; rw [hr, bind_tc_ok]
  cases r with
  | Err _ => exact ⟨_, _, rfl⟩
  | Ok n =>
    dsimp only; obtain ⟨r1, hr1⟩ := core_jet_out_bits_total jet_id; rw [hr1, bind_tc_ok]
    cases r1 with
    | Err _ => exact ⟨_, _, rfl⟩
    | Ok n1 =>
      simp only [slice_len_ok, range_fits_refines, Slice.len_val, bind_tc_ok]
      by_cases h1 : decide (r_cursor.val + n.val ≤ min (8 * cells.length) U32.max) = true
      · rw [if_pos h1]
        by_cases h2 : decide (w_cursor.val + n1.val ≤ min (8 * cells.length) U32.max) = true
        · rw [if_pos h2]
          obtain ⟨d, hd⟩ := descriptor_total jet_id
          rw [hd, bind_tc_ok]
          cases d with
          | Err _ => exact ⟨_, _, rfl⟩
          | Ok d =>
            dsimp only
            refine bind_dispatch_total ?_
            cases d.op with
            | Verify =>
              obtain ⟨_, h⟩ := exec_verify_total cells r_cursor
              rw [h, bind_tc_ok]; exact ⟨_, rfl⟩
            | Sha256Iv =>
              obtain ⟨_, _, h⟩ := exec_sha_256_iv_total cells w_cursor
              rw [h, bind_tc_ok]; exact ⟨_, rfl⟩
            | Sha256Block =>
              obtain ⟨_, _, h⟩ := exec_sha_256_block_total cells r_cursor w_cursor
              rw [h, bind_tc_ok]; exact ⟨_, rfl⟩
            | Word op =>
              dsimp only
              obtain ⟨⟨_, _⟩, h⟩ := exec_word_jet_total op d.width n cells r_cursor w_cursor
              rw [h, bind_tc_ok]; exact ⟨_, rfl⟩
        · rw [if_neg h2]; exact ⟨_, _, rfl⟩
      · rw [if_neg h1]; exact ⟨_, _, rfl⟩

end SimplicityCore.Verification.Jets
