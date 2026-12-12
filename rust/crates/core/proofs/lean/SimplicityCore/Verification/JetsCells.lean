/- Shared MSB-first cell semantics, bit and block I/O, and frame preservation. -/
import SimplicityCore.Verification.Common
import SimplicityCore.Spec.Translate
import SimplicityCore.Spec.Jets.Core
import SimplicityCore.Verification.Sha256

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common SimplicityCore.Verification.Sha256

namespace SimplicityCore.Verification.Jets

open simplicity_core

/-! ### 1. Scalar & array helpers -/

private theorem u32_shl_ok (x s : Std.U32) (hs : s.val < 32) :
    (x <<< s) = ok ⟨x.bv.shiftLeft s.val⟩ := by
  show UScalar.shiftLeft_UScalar _ s = _; unfold UScalar.shiftLeft_UScalar UScalar.shiftLeft
  simp [UScalarTy.numBits, hs]

theorem u32_shr_ok (x s : Std.U32) (hs : s.val < 32) :
    (x >>> s) = ok ⟨x.bv.ushiftRight s.val⟩ := by
  show UScalar.shiftRight_UScalar _ s = _; unfold UScalar.shiftRight_UScalar UScalar.shiftRight
  simp [UScalarTy.numBits, hs]

theorem wrapping_add_no_wrap {x y : Std.U32} (h : x.val + y.val ≤ U32.max) :
    ∃ z, core.num.U32.wrapping_add x y = ok z ∧ z.val = x.val + y.val := by
  obtain ⟨z, hz, hbv⟩ := wrapping_add_bv x y; rw [u32_max_eq] at h
  exact ⟨z, hz, by change z.bv.toNat = _; rw [hbv, BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by change x.val + y.val < 2 ^ 32; omega)⟩

/-! ### 2. Shared MSB-first cell-array semantics (`bitAt`, `CellsMatch`) -/

def bitAt (buf : Slice Std.U8) (pos : Nat) : Bool :=
  if h : pos / 8 < buf.length then (buf.val[pos / 8]'h).bv.getLsbD (7 - pos % 8) else false

def CellsMatch (buf : Slice Std.U8) (start : Nat) (cs : List Simplicity.BitMachine.Cell) : Prop :=
  ∀ (k : Nat), k < cs.length → ∀ (b : Bool), cs[k]? = some (some b) → bitAt buf (start + k) = b

theorem CellsMatch.nil (buf : Slice Std.U8) (start : Nat) : CellsMatch buf start [] :=
  fun _ hk => nomatch hk

theorem CellsMatch.replicate_none (buf : Slice Std.U8) (start n : Nat) :
    CellsMatch buf start (List.replicate n none) := by
  intro k hk b hget; simp [List.getElem?_eq_getElem hk] at hget

theorem CellsMatch.singleton (buf : Slice Std.U8) (start : Nat) (b : Bool)
    (h : bitAt buf start = b) : CellsMatch buf start [some b] := by
  intro k hk b' hg; obtain rfl : k = 0 := by simp at hk; omega
  cases hg; simpa using h

theorem CellsMatch.append {buf : Slice Std.U8} {start : Nat}
    {cs₁ cs₂ : List Simplicity.BitMachine.Cell}
    (h₁ : CellsMatch buf start cs₁) (h₂ : CellsMatch buf (start + cs₁.length) cs₂) :
    CellsMatch buf start (cs₁ ++ cs₂) := by
  intro k hk b hg; rw [List.getElem?_append] at hg; split at hg
  · exact h₁ k ‹_› b hg
  · have h := h₂ (k - cs₁.length) (by rw [List.length_append] at hk; omega) b hg
    rwa [show start + cs₁.length + (k - cs₁.length) = start + k by omega] at h

theorem CellsMatch.append_left {buf : Slice Std.U8} {start : Nat}
    {cs₁ cs₂ : List Simplicity.BitMachine.Cell}
    (h : CellsMatch buf start (cs₁ ++ cs₂)) : CellsMatch buf start cs₁ :=
  fun k hk b hg => h k (by rw [List.length_append]; omega) b (by rwa [List.getElem?_append_left hk])

theorem CellsMatch.append_right {buf : Slice Std.U8} {start : Nat}
    {cs₁ cs₂ : List Simplicity.BitMachine.Cell}
    (h : CellsMatch buf start (cs₁ ++ cs₂)) : CellsMatch buf (start + cs₁.length) cs₂ := by
  intro k hk b hg; rw [Nat.add_assoc]
  exact h (cs₁.length + k) (by rw [List.length_append]; omega) b
    (by rwa [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left])

theorem CellsMatch.take {buf : Slice Std.U8} {start : Nat}
    {cs : List Simplicity.BitMachine.Cell} (n : Nat) (h : CellsMatch buf start cs) :
    CellsMatch buf start (cs.take n) := by
  intro k hk b hg; rw [List.length_take] at hk
  rw [List.getElem?_take_of_lt (by omega)] at hg; exact h k (by omega) b hg

theorem CellsMatch.copy_range {src_buf dst_buf : Slice Std.U8} {src dst : Nat}
    {cs : List Simplicity.BitMachine.Cell}
    (heq : ∀ k, k < cs.length → bitAt dst_buf (dst + k) = bitAt src_buf (src + k))
    (h : CellsMatch src_buf src cs) : CellsMatch dst_buf dst cs :=
  fun k hk b hg => (heq k hk).trans (h k hk b hg)

theorem CellsMatch.congr_range {buf buf' : Slice Std.U8} {start : Nat}
    {cs : List Simplicity.BitMachine.Cell}
    (heq : ∀ k, k < cs.length → bitAt buf' (start + k) = bitAt buf (start + k))
    (h : CellsMatch buf start cs) : CellsMatch buf' start cs :=
  h.copy_range heq

private theorem decodePrefix_sum_step {X : Simplicity.Ty} {tag : Bool} {pad total : Nat}
    {rest tail : List Simplicity.BitMachine.Cell} {x : X.Sem}
    (htot : 1 + pad + X.bitSize = total) (htail : tail = (rest.drop pad).drop X.bitSize)
    (hbits : ∀ k b, k < X.bitSize →
      (Simplicity.BitMachine.encode x)[k]? = some (some b) → (rest.drop pad)[k]? = some (some b)) :
    tail = (some tag :: rest).drop total ∧
    ∀ k b, k < total →
      (some tag :: List.replicate pad none ++ Simplicity.BitMachine.encode x)[k]? = some (some b) →
      (some tag :: rest)[k]? = some (some b) := by
  refine ⟨by rw [htail, List.drop_drop, show total = (pad + X.bitSize) + 1 by omega]; rfl, ?_⟩
  · rintro (_ | k') b hk hg
    · exact hg
    · simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_append,
        List.length_replicate] at hg ⊢
      split at hg
      · simp [‹k' < pad›] at hg
      · have h1 := hbits (k' - pad) b (by omega) hg
        rwa [List.getElem?_drop, show pad + (k' - pad) = k' by omega] at h1

private theorem decodePrefix_spec :
    ∀ {A : Simplicity.Ty} {cs : List Simplicity.BitMachine.Cell} {a : A.Sem}
      {tail : List Simplicity.BitMachine.Cell},
      Simplicity.BitMachine.decodePrefix A cs = some (a, tail) →
      tail = cs.drop A.bitSize ∧
      ∀ (k : Nat) (b : Bool), k < A.bitSize →
        (Simplicity.BitMachine.encode a)[k]? = some (some b) → cs[k]? = some (some b)
  | .unit, _, (), _, h => by cases h; exact ⟨rfl, fun _ _ hk => by simp at hk⟩
  | .sum A B, cs, _, _, h => by
    rcases cs with _ | ⟨_ | tag, rest⟩ <;> try simp [Simplicity.BitMachine.decodePrefix] at h
    cases tag <;> simp only [Simplicity.BitMachine.decodePrefix] at h <;>
      split at h <;> try cases h
    · cases hd : Simplicity.BitMachine.decodePrefix A (rest.drop (Simplicity.Ty.padL A B)) with
      | none => simp [hd] at h
      | some p =>
        rcases p with ⟨v, t'⟩; simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; obtain ⟨ht, hb⟩ := decodePrefix_spec hd
        exact decodePrefix_sum_step (Simplicity.Ty.padL_bitSize A B) ht hb
    · cases hd : Simplicity.BitMachine.decodePrefix B (rest.drop (Simplicity.Ty.padR A B)) with
      | none => simp [hd] at h
      | some p =>
        rcases p with ⟨v, t'⟩; simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; obtain ⟨ht, hb⟩ := decodePrefix_spec hd
        exact decodePrefix_sum_step (Simplicity.Ty.padR_bitSize A B) ht hb
  | .prod A B, cs, _, _, h => by
    simp only [Simplicity.BitMachine.decodePrefix] at h
    cases ha : Simplicity.BitMachine.decodePrefix A cs with
    | none => simp [ha] at h
    | some p =>
      rcases p with ⟨a, rest⟩; simp only [ha, Option.bind_some] at h
      cases hb : Simplicity.BitMachine.decodePrefix B rest with
      | none => simp [hb] at h
      | some q =>
        rcases q with ⟨b, t'⟩; simp only [hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨hrest, hbitsA⟩ := decodePrefix_spec ha; obtain ⟨htail, hbitsB⟩ := decodePrefix_spec hb
        refine ⟨by rw [htail, hrest, List.drop_drop]; rfl, fun k x hk hg => ?_⟩
        simp only [Simplicity.BitMachine.encode, List.getElem?_append,
          Simplicity.BitMachine.encode_length] at hg
        split at hg
        · exact hbitsA k x ‹_› hg
        · have h1 := hbitsB (k - A.bitSize) x (by simp [Simplicity.Ty.bitSize] at hk; omega) hg
          rwa [hrest, List.getElem?_drop, show A.bitSize + (k - A.bitSize) = k by omega] at h1

theorem CellsMatch.of_decode {buf : Slice Std.U8} {start : Nat} {A : Simplicity.Ty}
    {cs : List Simplicity.BitMachine.Cell} {a : A.Sem}
    (hmatch : CellsMatch buf start cs) (hdec : Simplicity.BitMachine.decode A cs = some a) :
    CellsMatch buf start (Simplicity.BitMachine.encode a) := by
  simp only [Simplicity.BitMachine.decode] at hdec
  cases hd : Simplicity.BitMachine.decodePrefix A cs with
  | none => simp [hd] at hdec
  | some p =>
    rcases p with ⟨a', _ | _⟩ <;> simp only [hd] at hdec <;> try cases hdec
    have hlen := Simplicity.BitMachine.decodePrefix_length hd; simp at hlen
    intro k hk b hg; rw [Simplicity.BitMachine.encode_length] at hk
    exact hmatch k (by omega) b ((decodePrefix_spec hd).2 k b hk hg)

/-! ### 3. Pure byte bit-manipulation and word/Hash256 encoding bridges -/

theorem u8_getLsbD_0_eq_mod (x : Std.U8) : x.bv.getLsbD 0 = (x.val % 2 == 1) := by
  change Nat.testBit x.val 0 = _; by_cases h : x.val % 2 = 1 <;> simp [Nat.testBit_zero, h]

theorem u8_and_1_eq (x : Std.U8) :
    (x &&& 1#u8) = if x.bv.getLsbD 0 then 1#u8 else 0#u8 := by
  rw [u8_eq_iff]; apply BitVec.eq_of_getLsbD_eq; intro j hj
  change (x.bv &&& 1#8).getLsbD j = _; rw [BitVec.getLsbD_and]
  cases j <;> cases x.bv.getLsbD 0 <;> simp [BitVec.getLsbD, Nat.testBit_succ]

theorem set_bit_byte_getLsbD (x bit : Std.U8) (s j : Nat) (hs : s < 8) (hj : j < 8) :
    (((x &&& ~~~ (⟨(1#u8).bv.shiftLeft s⟩ : Std.U8)) |||
      (⟨(bit &&& 1#u8).bv.shiftLeft s⟩ : Std.U8)).bv).getLsbD j =
      if j = s then (bit.val % 2 == 1) else x.bv.getLsbD j := by
  change ((x.bv &&& ~~~((1#8) <<< s)) ||| ((bit.bv &&& 1#8) <<< s)).getLsbD j = _
  rw [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and]
  simp only [hj, decide_true, Bool.true_and]
  by_cases hjs : j = s
  · subst hjs; simpa [show (1#8 : BitVec 8).getLsbD 0 = true from rfl] using u8_getLsbD_0_eq_mod bit
  · rw [if_neg hjs]; by_cases hlt : j < s
    · simp [hlt]
    · have h1 : (1#8 : BitVec 8).getLsbD (j - s) = false := by
        cases h : j - s with | zero => omega | succ _ => simp [BitVec.getLsbD, Nat.testBit_succ]
      simp [hlt, h1]

theorem cellsMatch_word_iff (buf : Slice Std.U8) (start n : Nat) (w : BitVec (2 ^ n)) :
    CellsMatch buf start (Simplicity.BitMachine.encode ((Simplicity.Ty.wordEquiv n).invFun w)) ↔
      ∀ k, k < 2 ^ n → bitAt buf (start + k) = w.getLsbD (2 ^ n - 1 - k) := by
  constructor <;> intro h k hk
  · exact h k (by rw [Simplicity.BitMachine.encode_word_length]; exact hk) _
      (by rw [List.getElem?_eq_getElem (by rw [Simplicity.BitMachine.encode_word_length]; exact hk),
              Simplicity.BitMachine.encode_wordEquiv_bit n w k hk])
  · intro b hg; rw [Simplicity.BitMachine.encode_word_length] at hk
    rw [List.getElem?_eq_getElem (by rw [Simplicity.BitMachine.encode_word_length]; exact hk),
        Simplicity.BitMachine.encode_wordEquiv_bit n w k hk] at hg
    cases hg; exact h k hk

theorem cellsMatch_bit_iff (buf : Slice Std.U8) (start : Nat) (x : (Simplicity.Ty.word 0).Sem) :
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
  rwa [show 32 * (i / 4) + (8 * (i % 4) + k) = 8 * i + k by omega,
       show 31 - (8 * (i % 4) + k) = 8 * (3 - i % 4) + (7 - k) by omega] at hw

private theorem hash256Words_toHash256 (arr : Array Std.U32 8#usize) (i : Nat) (hi : i < 8) :
    (hash256Words (toHash256 arr))[i]'(by simp [hash256Words]; exact hi) =
      (arr.val[i]'(by rw [arr.property]; exact hi)).bv := by
  match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl

private theorem hash256_eq_of_words {h₁ h₂ : Simplicity.Hash256}
    (hw : ∀ i (hi : i < 8),
      (hash256Words h₁)[i]'(by simp [hash256Words]; exact hi) =
      (hash256Words h₂)[i]'(by simp [hash256Words]; exact hi)) : h₁ = h₂ := by
  cases h₁; cases h₂; simp only [Simplicity.Hash256.mk.injEq]
  exact ⟨hw 0 (by decide), hw 1 (by decide), hw 2 (by decide), hw 3 (by decide),
    hw 4 (by decide), hw 5 (by decide), hw 6 (by decide), hw 7 (by decide)⟩

/-! ### 4. Cell I/O refinement and panic-freedom -/

theorem bits_fit_refines (len : Std.Usize) (e : Std.U32) :
    jets.bits_fit len e = ok (decide (e.val ≤ 8 * len.val)) := by
  unfold jets.bits_fit; by_cases h0 : e = 0#u32
  · subst h0; simp
  · have hpos : 0 < e.val := Nat.pos_of_ne_zero fun h => h0 ((u32_eq_iff _ _).mpr h)
    obtain ⟨i, hi, hiv⟩ := u32_sub_ok (x := e) (y := 1#u32) hpos
    obtain ⟨i1, hi1, hi1v⟩ := u32_div_ok i (y := 8#u32) (by decide)
    simp only [h0, ↓reduceIte, hi, hi1, lift, bind_tc_ok, ok.injEq, decide_eq_decide]
    show (UScalar.cast .Usize i1).val < len.val ↔ _; rw [U32.cast_Usize_val_eq, hi1v, hiv]
    change (e.val - 1) / 8 < len.val ↔ _; omega

theorem bits_fit_total (len : Std.Usize) (e : Std.U32) : ∃ b, jets.bits_fit len e = ok b :=
  ⟨_, bits_fit_refines len e⟩

theorem range_fits_refines (len : Std.Usize) (pos n : Std.U32) :
    jets.range_fits len pos n = ok (decide (pos.val + n.val ≤ min (8 * len.val) U32.max)) := by
  unfold jets.range_fits; obtain ⟨o, ho, hs⟩ := u32_checked_add_spec pos n; rw [ho, bind_tc_ok]
  by_cases hle : pos.val + n.val ≤ U32.max
  · rw [if_pos hle] at hs; obtain ⟨e, rfl, he⟩ := hs
    simp only [bits_fit_refines, he, ok.injEq, decide_eq_decide]; omega
  · rw [if_neg hle] at hs; subst hs; simp [show ¬(pos.val + n.val ≤ min (8 * len.val) U32.max) by omega]

theorem range_fits_total (len : Std.Usize) (pos n : Std.U32) :
    ∃ b, jets.range_fits len pos n = ok b := ⟨_, range_fits_refines len pos n⟩

private theorem u8_shl_ok (x : Std.U8) (s : Std.U32) (hs : s.val < 8) :
    (x <<< s) = ok ⟨x.bv.shiftLeft s.val⟩ := by
  show UScalar.shiftLeft_UScalar _ s = _; unfold UScalar.shiftLeft_UScalar UScalar.shiftLeft
  simp [UScalarTy.numBits, hs]

private theorem u8_shr_ok (x : Std.U8) (s : Std.U32) (hs : s.val < 8) :
    (x >>> s) = ok ⟨x.bv.ushiftRight s.val⟩ := by
  show UScalar.shiftRight_UScalar _ s = _; unfold UScalar.shiftRight_UScalar UScalar.shiftRight
  simp [UScalarTy.numBits, hs]

private theorem byte_pos_ops (pos : Std.U32) :
    ∃ (i i3 s : Std.U32), pos / 8#u32 = ok i ∧ pos % 8#u32 = ok i3 ∧ 7#u32 - i3 = ok s ∧
      (UScalar.cast .Usize i).val = pos.val / 8 ∧ s.val = 7 - pos.val % 8 := by
  obtain ⟨i, hi, hiv⟩ := u32_div_ok pos (y := 8#u32) (by decide)
  obtain ⟨i3, hi3, hi3v⟩ := u32_rem_ok pos (y := 8#u32) (by decide)
  obtain ⟨s, hs, hsv⟩ := u32_sub_ok (x := 7#u32) (y := i3) (by change i3.val ≤ 7; rw [hi3v]; change pos.val % 8 ≤ 7; omega)
  exact ⟨i, i3, s, hi, hi3, hs, by rw [U32.cast_Usize_val_eq, hiv]; rfl, by rw [hsv, hi3v]; rfl⟩

theorem read_bit_refines (cells : Slice Std.U8) (pos : Std.U32) :
    jets.read_bit cells pos =
      if pos.val < 8 * cells.length then
        ok (core.result.Result.Ok (if bitAt cells pos.val then 1#u8 else 0#u8))
      else ok (core.result.Result.Err jets.JetError.OutOfBounds) := by
  obtain ⟨i, i3, s, hi, hi3, hs, hcast, hsv⟩ := byte_pos_ops pos
  simp only [jets.read_bit, hi, lift, slice_len_ok, bind_tc_ok, ge_iff_le, UScalar.le_equiv,
    Slice.len_val, hcast]
  by_cases hlt : pos.val < 8 * cells.length
  · have hdiv : pos.val / 8 < cells.length := by omega
    simp only [hlt, show ¬ cells.length ≤ pos.val / 8 by omega, ↓reduceIte,
      slice_index_eq cells hcast hdiv, hi3, hs, u8_shr_ok _ s (by omega), bind_tc_ok, u8_and_1_eq]
    congr 2; rw [show (⟨(cells.val[pos.val / 8]'hdiv).bv.ushiftRight s.val⟩ : Std.U8).bv.getLsbD 0 =
        bitAt cells pos.val by
      simp only [bitAt, hdiv, ↓reduceDIte]; change ((cells.val[pos.val / 8]'hdiv).bv >>> s.val).getLsbD 0 = _
      rw [BitVec.getLsbD_ushiftRight, hsv, Nat.add_zero]]
  · simp [hlt, show cells.length ≤ pos.val / 8 by omega]

theorem read_bit_total (cells : Slice Std.U8) (pos : Std.U32) :
    ∃ res, jets.read_bit cells pos = ok res := by rw [read_bit_refines]; split <;> exact ⟨_, rfl⟩

theorem write_bit_refines (cells : Slice Std.U8) (pos : Std.U32) (bit : Std.U8) :
    ∃ res cells', jets.write_bit cells pos bit = ok (res, cells') ∧
      if pos.val < 8 * cells.length then
        res = core.result.Result.Ok () ∧ cells'.length = cells.length ∧
        bitAt cells' pos.val = (bit.val % 2 == 1) ∧
        ∀ q, q ≠ pos.val → bitAt cells' q = bitAt cells q
      else res = core.result.Result.Err jets.JetError.OutOfBounds ∧ cells' = cells := by
  obtain ⟨i, i2, s, hi, hi2, hs, hcast, hsv⟩ := byte_pos_ops pos
  simp only [jets.write_bit, hi, lift, slice_len_ok, bind_tc_ok, ge_iff_le, UScalar.le_equiv,
    Slice.len_val, hcast]
  by_cases hlt : pos.val < 8 * cells.length
  · have hdiv : pos.val / 8 < cells.length := by omega
    have hslt : s.val < 8 := by omega
    set nb : Std.U8 := (cells.val[pos.val / 8]'hdiv &&& ~~~(⟨(1#u8).bv.shiftLeft s.val⟩ : Std.U8)) |||
      (⟨(bit &&& 1#u8).bv.shiftLeft s.val⟩ : Std.U8)
    have hlen' : (cells.set (UScalar.cast .Usize i) nb).length = cells.length := Slice.set_length ..
    simp only [show ¬ cells.length ≤ pos.val / 8 by omega, ↓reduceIte, hi2, hs,
      u8_shl_ok _ s hslt, slice_index_eq cells hcast hdiv, bind_tc_ok]
    rw [slice_update_ok cells (UScalar.cast .Usize i) nb (hcast.symm ▸ hdiv), bind_tc_ok]
    refine ⟨.Ok (), cells.set (UScalar.cast .Usize i) nb, rfl, ?_⟩
    rw [if_pos hlt]; refine ⟨rfl, hlen', ?_, ?_⟩
    · simp only [bitAt, show pos.val / 8 < (cells.set (UScalar.cast .Usize i) nb).length by omega,
        ↓reduceDIte, Slice.set_val_eq, hcast, List.getElem_set_self, ← hsv]
      simpa only [↓reduceIte] using set_bit_byte_getLsbD (cells.val[pos.val / 8]'hdiv) bit s.val s.val hslt hslt
    · intro q hq; by_cases hqd : q / 8 < cells.length
      · simp only [bitAt, hqd, show q / 8 < (cells.set (UScalar.cast .Usize i) nb).length by omega,
          ↓reduceDIte, Slice.set_val_eq, hcast]
        by_cases hsame : q / 8 = pos.val / 8
        · simp only [hsame, List.getElem_set_self]
          rw [set_bit_byte_getLsbD _ _ _ _ hslt (by omega), if_neg (by omega)]
        · rw [List.getElem_set_ne (Ne.symm hsame)]
      · simp only [bitAt, hqd, show ¬ q / 8 < (cells.set (UScalar.cast .Usize i) nb).length by omega, ↓reduceDIte]
  · exact ⟨.Err .OutOfBounds, cells, by simp [show cells.length ≤ pos.val / 8 by omega],
      by rw [if_neg hlt]; exact ⟨rfl, rfl⟩⟩

theorem write_bit_total (cells : Slice Std.U8) (pos : Std.U32) (bit : Std.U8) :
    ∃ res cells', jets.write_bit cells pos bit = ok (res, cells') :=
  let ⟨res, cells', h, _⟩ := write_bit_refines cells pos bit; ⟨res, cells', h⟩

private theorem shl1_or_bit_getLsbD (acc : BitVec 32) (b : Bool) (j : Nat) (hj : j < 32) :
    ((acc <<< 1) ||| (UScalar.cast .U32 (if b then 1#u8 else 0#u8)).bv).getLsbD j =
      if j = 0 then b else acc.getLsbD (j - 1) := by
  have hc : (UScalar.cast .U32 (if b then 1#u8 else 0#u8)).bv = if b then 1#32 else 0#32 := by cases b <;> decide
  rw [hc, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]; cases j <;> cases b <;> simp [hj]

theorem read_be_refines (cells : Slice Std.U8) (pos n : Std.U32) (hn : n.val ≤ 32) :
    ∃ res, jets.read_be cells pos n = ok res ∧
      if pos.val + n.val ≤ min (8 * cells.length) U32.max then
        ∃ v, res = core.result.Result.Ok v ∧
          ∀ j, j < 32 → v.bv.getLsbD j =
            if j < n.val then bitAt cells (pos.val + n.val - 1 - j) else false
      else res = core.result.Result.Err jets.JetError.OutOfBounds := by
  unfold jets.read_be; obtain ⟨o, ho, hs⟩ := u32_checked_add_spec pos n; rw [ho, bind_tc_ok]
  by_cases hu : pos.val + n.val ≤ U32.max
  · rw [if_pos hu] at hs; obtain ⟨e, rfl, he⟩ := hs
    simp only [slice_len_ok, bind_tc_ok, bits_fit_refines, Slice.len_val]
    by_cases hfit : e.val ≤ 8 * cells.length
    · have hok : pos.val + n.val ≤ min (8 * cells.length) U32.max := by omega
      simp only [decide_eq_true hfit, ↓reduceIte, hok]
      have hloop : jets.read_be_loop cells e 0#u32 pos ⦃ fun (res, acc') =>
          res = .Ok () ∧ ∀ j, j < 32 → acc'.bv.getLsbD j =
            if j < n.val then bitAt cells (pos.val + n.val - 1 - j) else false ⦄ := by
        unfold jets.read_be_loop
        apply loop.spec_decr_nat (measure := fun (_, p) => e.val - p.val)
          (inv := fun (a, p) => pos.val ≤ p.val ∧ p.val ≤ e.val ∧
            ∀ j, j < 32 → a.bv.getLsbD j = if j < p.val - pos.val then bitAt cells (p.val - 1 - j) else false)
        · rintro ⟨a, p⟩ ⟨hge, hle, ha⟩; unfold jets.read_be_loop.body; by_cases hlt : p < e
          · have hlt' : p.val < e.val := hlt
            obtain ⟨p1, hp1, hp1v⟩ := u32_add_ok (x := p) (y := 1#u32) (by have := u32_val_le_max e; change p.val + 1 ≤ U32.max; omega)
            change p1.val = p.val + 1 at hp1v
            simp only [hlt, ↓reduceIte, read_bit_refines, if_pos (by omega : p.val < 8 * cells.length),
              u32_shl_ok a 1#u32 (by decide), lift, hp1, bind_tc_ok, WP.spec_ok]
            refine ⟨⟨by omega, by omega, fun j hj => ?_⟩, by omega⟩
            change ((a.bv <<< 1) ||| (UScalar.cast .U32 (if bitAt cells p.val then 1#u8 else 0#u8)).bv).getLsbD j = _
            rw [shl1_or_bit_getLsbD a.bv _ j hj]; cases j with
            | zero => simp [show 0 < p1.val - pos.val by omega, show p1.val - 1 = p.val by omega]
            | succ j' =>
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, ha j' (by omega)]
              by_cases hjk : j' + 1 < p1.val - pos.val
              · rw [if_pos (by omega), if_pos hjk]; congr 1; omega
              · rw [if_neg (by omega), if_neg hjk]
          · simp only [hlt, ↓reduceIte, WP.spec_ok]
            exact ⟨trivial, fun j hj => by rw [ha j hj, show p.val = e.val by change ¬p.val < e.val at hlt; omega, he]; simp⟩
        · exact ⟨le_rfl, by omega, fun _ _ => by simp⟩
      obtain ⟨⟨_, acc'⟩, heq, rfl, ha⟩ := WP.spec_imp_exists hloop
      rw [heq, bind_tc_ok]; exact ⟨.Ok acc', rfl, acc', rfl, ha⟩
    · exact ⟨.Err .OutOfBounds, by simp [decide_eq_false hfit], by rw [if_neg (by omega)]⟩
  · rw [if_neg hu] at hs; subst hs; exact ⟨_, rfl, by rw [if_neg (by omega)]⟩

theorem read_u32_refines (cells : Slice Std.U8) (pos : Std.U32) :
    ∃ res, jets.read_u32 cells pos = ok res ∧
      if pos.val + 32 ≤ min (8 * cells.length) U32.max then
        ∃ v, res = core.result.Result.Ok v ∧
          ∀ k, k < 32 → v.bv.getLsbD (31 - k) = bitAt cells (pos.val + k)
      else res = core.result.Result.Err jets.JetError.OutOfBounds := by
  obtain ⟨res, hrun, hs⟩ := read_be_refines cells pos 32#u32 (by decide)
  refine ⟨res, hrun, ?_⟩; simp only [show (32#u32).val = 32 from rfl] at hs; split at hs
  · rw [if_pos ‹_›]; obtain ⟨v, rfl, hv⟩ := hs
    refine ⟨v, rfl, fun k hk => ?_⟩
    have h1 := hv (31 - k) (by omega); rw [if_pos (by omega)] at h1
    rwa [show pos.val + 32 - 1 - (31 - k) = pos.val + k by omega] at h1
  · rwa [if_neg ‹_›]

theorem read_u32_total (cells : Slice Std.U8) (pos : Std.U32) :
    ∃ res, jets.read_u32 cells pos = ok res :=
  let ⟨res, h, _⟩ := read_u32_refines cells pos; ⟨res, h⟩

private theorem cast_u8_shr31_mod2 (v : Std.U32) :
    ((UScalar.cast .U8 (⟨v.bv.ushiftRight (31#u32).val⟩ : Std.U32)).val % 2 == 1) = v.bv.getLsbD 31 := by
  rw [← u8_getLsbD_0_eq_mod]; change (BitVec.setWidth 8 (v.bv >>> 31)).getLsbD 0 = _; simp

theorem write_u32_refines (cells : Slice Std.U8) (pos val : Std.U32) :
    ∃ res cells', jets.write_u32 cells pos val = ok (res, cells') ∧
      if pos.val + 32 ≤ min (8 * cells.length) U32.max then
        res = core.result.Result.Ok () ∧ cells'.length = cells.length ∧
        (∀ k, k < 32 → bitAt cells' (pos.val + k) = val.bv.getLsbD (31 - k)) ∧
        (∀ q, (q < pos.val ∨ pos.val + 32 ≤ q) → bitAt cells' q = bitAt cells q)
      else res = core.result.Result.Err jets.JetError.OutOfBounds ∧ cells' = cells := by
  unfold jets.write_u32; obtain ⟨o, ho, hs⟩ := u32_checked_add_spec pos 32#u32; rw [ho, bind_tc_ok]
  change (if pos.val + 32 ≤ U32.max then _ else _) at hs
  by_cases hu : pos.val + 32 ≤ U32.max
  · rw [if_pos hu] at hs; obtain ⟨e, rfl, he⟩ := hs; change e.val = pos.val + 32 at he
    simp only [slice_len_ok, bind_tc_ok, bits_fit_refines, Slice.len_val]
    by_cases hfit : e.val ≤ 8 * cells.length
    · have hok : pos.val + 32 ≤ min (8 * cells.length) U32.max := by omega
      simp only [decide_eq_true hfit, ↓reduceIte]
      have hloop : jets.write_u32_loop cells e pos val ⦃ fun (res, cells') =>
          res = .Ok () ∧ cells'.length = cells.length ∧
          (∀ k, k < 32 → bitAt cells' (pos.val + k) = val.bv.getLsbD (31 - k)) ∧
          (∀ q, (q < pos.val ∨ pos.val + 32 ≤ q) → bitAt cells' q = bitAt cells q) ⦄ := by
        unfold jets.write_u32_loop
        apply loop.spec_decr_nat (measure := fun (_, p, _) => e.val - p.val)
          (inv := fun (c, p, v) => pos.val ≤ p.val ∧ p.val ≤ e.val ∧ c.length = cells.length ∧
            v.bv = val.bv <<< (p.val - pos.val) ∧
            (∀ k, k < p.val - pos.val → bitAt c (pos.val + k) = val.bv.getLsbD (31 - k)) ∧
            (∀ q, (q < pos.val ∨ p.val ≤ q) → bitAt c q = bitAt cells q))
        · rintro ⟨c, p, v⟩ ⟨hge, hle, hlen, hv, hwr, hpr⟩; unfold jets.write_u32_loop.body
          by_cases hlt : p < e
          · have hlt' : p.val < e.val := hlt
            obtain ⟨_, c1, hwb, hwbs⟩ := write_bit_refines c p (UScalar.cast .U8 (⟨v.bv.ushiftRight (31#u32).val⟩ : Std.U32))
            rw [if_pos (by omega)] at hwbs; obtain ⟨rfl, hl1, hb1, hp1⟩ := hwbs
            obtain ⟨p1, hp, hpv⟩ := u32_add_ok (x := p) (y := 1#u32) (by have := u32_val_le_max e; change p.val + 1 ≤ U32.max; omega)
            change p1.val = p.val + 1 at hpv
            simp only [hlt, ↓reduceIte, u32_shr_ok v 31#u32 (by decide), lift, hwb, uncurry,
              u32_shl_ok v 1#u32 (by decide), hp, bind_tc_ok, WP.spec_ok]
            refine ⟨⟨by omega, by omega, hl1.trans hlen, ?_, ?_, fun q hq => by rw [hp1 q (by omega), hpr q (by omega)]⟩, by omega⟩
            · apply BitVec.eq_of_getLsbD_eq; intro j hj; change (v.bv <<< 1).getLsbD j = _
              rw [hv, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
              by_cases h1 : j < 1
              · simp [h1, show j < p1.val - pos.val by omega]
              · by_cases h2 : j - 1 < p.val - pos.val
                · simp [h1, h2, show j < p1.val - pos.val by omega]
                · simp [hj, h1, h2, show j - 1 < 32 by omega, show ¬j < p1.val - pos.val by omega,
                    show j - 1 - (p.val - pos.val) = j - (p1.val - pos.val) by omega]
            · intro k hk; by_cases hkeq : k = p.val - pos.val
              · rw [show pos.val + k = p.val by omega, hb1, cast_u8_shr31_mod2, hv, BitVec.getLsbD_shiftLeft]
                simp [show ¬31 < p.val - pos.val by omega, hkeq]
              · rw [hp1 _ (by omega)]; exact hwr k (by omega)
          · have hpeq : p.val = e.val := by change ¬p.val < e.val at hlt; omega
            simp only [hlt, ↓reduceIte, WP.spec_ok]
            exact ⟨trivial, hlen, fun k hk => hwr k (by omega), fun q hq => hpr q (by omega)⟩
        · exact ⟨le_rfl, by omega, rfl, by simp, fun _ h => by omega, fun _ _ => rfl⟩
      obtain ⟨⟨res, cells'⟩, heq, hp⟩ := WP.spec_imp_exists hloop
      exact ⟨res, cells', heq, by rwa [if_pos hok]⟩
    · exact ⟨.Err .OutOfBounds, cells, by simp [decide_eq_false hfit], by rw [if_neg (by omega)]; exact ⟨rfl, rfl⟩⟩
  · rw [if_neg hu] at hs; subst hs
    exact ⟨.Err .OutOfBounds, cells, rfl, by rw [if_neg (by omega)]; exact ⟨rfl, rfl⟩⟩

theorem write_u32_total (cells : Slice Std.U8) (pos val : Std.U32) :
    ∃ res cells', jets.write_u32 cells pos val = ok (res, cells') :=
  let ⟨res, cells', h, _⟩ := write_u32_refines cells pos val; ⟨res, cells', h⟩

private def readPrefix {α : Type} {n : Std.Usize} (cells : Slice Std.U8) (pos width : Std.U32)
    (bit : α → Nat → Bool) (a : Array α n) (i : Nat) :=
  ∀ m (hm : m < n.val), m < i → ∀ k, k < width.val →
    bit (a.val[m]'(by rw [a.property]; exact hm)) (width.val - 1 - k) =
      bitAt cells (pos.val + width.val * m + k)

open ControlFlow in
private theorem read_array {α : Type} {n : Std.Usize} (init : Array α n)
    (cells : Slice Std.U8) (pos width : Std.U32) (hw : width.val ≤ 32)
    (cast : Std.U32 → α) (bit : α → Nat → Bool)
    (keep : ∀ x k, k < width.val → bit (cast x) k = x.bv.getLsbD k)
    (fits : pos.val + width.val * n.val ≤ min (8 * cells.length) U32.max) :
    loop (fun ((out, i, p) : Array α n × Std.Usize × Std.U32) => do
        if i < n then
          let r ← jets.read_be cells p width
          match r with
          | .Ok x =>
            let a ← Array.update out i (cast x); let q ← core.num.U32.wrapping_add p width
            let j ← i + 1#usize; ok (cont (a, j, q))
          | .Err e => ok (done (core.result.Result.Err e, out))
        else ok (done (core.result.Result.Ok (), out)))
      (init, 0#usize, pos) ⦃ fun (res, a) => res = .Ok () ∧ readPrefix cells pos width bit a n.val ⦄ := by
  apply loop.spec_decr_nat (measure := fun (_, i, _) => n.val - i.val)
    (inv := fun (a, i, p) => i.val ≤ n.val ∧ p.val = pos.val + width.val * i.val ∧ readPrefix cells pos width bit a i.val)
  · rintro ⟨a, i, p⟩ ⟨le, hp, prev⟩; dsimp only; split
    · rename_i hi; have lt : i.val < n.val := hi
      have bd := Nat.mul_le_mul_left width.val (show i.val + 1 ≤ n.val from lt); rw [Nat.mul_succ] at bd
      obtain ⟨_, hr, sp⟩ := read_be_refines cells p width hw; rw [if_pos (by omega)] at sp
      obtain ⟨x, rfl, hx⟩ := sp; obtain ⟨q, eq, hq⟩ := wrapping_add_no_wrap (x := p) (y := width) (by omega)
      obtain ⟨j, ej, hj⟩ := usize_add_ok (x := i) (y := 1#usize) (Nat.le_trans lt (show n.val ≤ Usize.max by scalar_tac))
      change j.val = i.val + 1 at hj
      simp only [hr, array_update_eq a i _ lt, eq, ej, bind_tc_ok, WP.spec_ok]
      refine ⟨⟨by omega, by rw [hj, Nat.mul_succ]; omega, fun m hm hmi k hk => ?_⟩, by omega⟩
      by_cases same : m = i.val
      · subst m; simp only [Array.set_val_eq, List.getElem_set_self]
        rw [keep _ _ (by omega), hx _ (by omega), if_pos (by omega)]; congr 1; omega
      · simp only [Array.set_val_eq, List.getElem_set_ne (Ne.symm same)]; exact prev m hm (by omega) k hk
    · exact (WP.spec_ok _).mpr ⟨rfl, le.antisymm (Nat.le_of_not_lt ‹_›) ▸ prev⟩
  · exact ⟨Nat.zero_le _, by simp, fun _ _ h => by simp at h⟩

theorem read_u32s_8_refines (cells : Slice Std.U8) (pos : Std.U32) :
    ∃ res, jets.read_u32s_8 cells pos = ok res ∧
      if pos.val + 256 ≤ min (8 * cells.length) U32.max then
        ∃ arr, res = core.result.Result.Ok arr ∧
          ∀ m (hm : m < 8) k, k < 32 →
            (arr.val[m]'(by rw [arr.property]; exact hm)).bv.getLsbD (31 - k) =
              bitAt cells (pos.val + 32 * m + k)
      else res = core.result.Result.Err jets.JetError.OutOfBounds := by
  simp only [jets.read_u32s_8, slice_len_ok, bind_tc_ok, range_fits_refines, Slice.len_val,
    show (256#u32).val = 256 from rfl]
  by_cases hok : pos.val + 256 ≤ min (8 * cells.length) U32.max
  · simp only [↓reduceIte, hok]
    obtain ⟨⟨_, arr⟩, eq, rfl, bits⟩ := WP.spec_imp_exists
      (read_array (Array.repeat 8#usize 0#u32) cells pos 32#u32 (by decide) id (fun x => x.bv.getLsbD) (by intros; rfl) hok)
    change jets.read_u32s_8_loop cells (Array.repeat 8#usize 0#u32) 0#usize pos = ok (.Ok (), arr) at eq
    rw [eq, bind_tc_ok]; exact ⟨_, rfl, arr, rfl, fun m hm => bits m hm hm⟩
  · simp only [↓reduceIte, hok]; exact ⟨_, rfl, rfl⟩

theorem read_u32s_8_total (cells : Slice Std.U8) (pos : Std.U32) :
    ∃ res, jets.read_u32s_8 cells pos = ok res :=
  let ⟨res, h, _⟩ := read_u32s_8_refines cells pos; ⟨res, h⟩

theorem write_u32s_8_refines (cells : Slice Std.U8) (pos : Std.U32) (words : Array Std.U32 8#usize) :
    ∃ res cells', jets.write_u32s_8 cells pos words = ok (res, cells') ∧
      if pos.val + 256 ≤ min (8 * cells.length) U32.max then
        res = core.result.Result.Ok () ∧ cells'.length = cells.length ∧
        (∀ m (hm : m < 8) k, k < 32 →
          bitAt cells' (pos.val + 32 * m + k) =
            (words.val[m]'(by rw [words.property]; exact hm)).bv.getLsbD (31 - k)) ∧
        (∀ q, (q < pos.val ∨ pos.val + 256 ≤ q) → bitAt cells' q = bitAt cells q)
      else res = core.result.Result.Err jets.JetError.OutOfBounds ∧ cells' = cells := by
  simp only [jets.write_u32s_8, slice_len_ok, bind_tc_ok, range_fits_refines, Slice.len_val,
    show (256#u32).val = 256 from rfl]
  by_cases hok : pos.val + 256 ≤ min (8 * cells.length) U32.max
  · simp only [decide_eq_true hok, ↓reduceIte]
    have hloop : jets.write_u32s_8_loop cells words 0#usize pos ⦃ fun (res, c') =>
        res = .Ok () ∧ c'.length = cells.length ∧
        (∀ m (hm : m < 8) k, k < 32 → bitAt c' (pos.val + 32 * m + k) = (words.val[m]'(by rw [words.property]; exact hm)).bv.getLsbD (31 - k)) ∧
        (∀ q, (q < pos.val ∨ pos.val + 256 ≤ q) → bitAt c' q = bitAt cells q) ⦄ := by
      unfold jets.write_u32s_8_loop
      apply loop.spec_decr_nat (measure := fun (_, i, _) => 8 - i.val)
        (inv := fun (c, i, p) => i.val ≤ 8 ∧ p.val = pos.val + 32 * i.val ∧ c.length = cells.length ∧
          (∀ m (hm : m < 8), m < i.val → ∀ k, k < 32 → bitAt c (pos.val + 32 * m + k) = (words.val[m]'(by rw [words.property]; exact hm)).bv.getLsbD (31 - k)) ∧
          (∀ q, (q < pos.val ∨ pos.val + 32 * i.val ≤ q) → bitAt c q = bitAt cells q))
      · rintro ⟨c, i, p⟩ ⟨hile, hpeq, hlen, hwr, hpr⟩; unfold jets.write_u32s_8_loop.body
        by_cases hi : i < 8#usize
        · have hilt : i.val < 8 := hi
          obtain ⟨_, c1, hwu, hwus⟩ := write_u32_refines c p (words.val[i.val]'(by rw [words.property]; exact hilt))
          rw [if_pos (by omega)] at hwus; obtain ⟨rfl, hl1, hb1, hp1⟩ := hwus
          obtain ⟨p1, hp, hpv⟩ := wrapping_add_no_wrap (x := p) (y := 32#u32) (by change p.val + 32 ≤ U32.max; omega)
          obtain ⟨i1, hi1, hiv⟩ := usize_add_ok (x := i) (y := 1#usize) (usize_small_le_max (by change i.val + 1 ≤ 4294967295; omega))
          change p1.val = p.val + 32 at hpv; change i1.val = i.val + 1 at hiv
          simp only [hi, ↓reduceIte, array_index_eq words i hilt, hwu, hp, hi1, bind_tc_ok, uncurry, WP.spec_ok]
          refine ⟨⟨by omega, by omega, hl1.trans hlen, fun m hm hmi k hk => ?_, fun q hq => by rw [hp1 q (by omega), hpr q (by omega)]⟩, by omega⟩
          by_cases hmeq : m = i.val
          · subst hmeq; rw [← hpeq]; exact hb1 k hk
          · rw [hp1 _ (by omega)]; exact hwr m hm (by omega) k hk
        · have hieq : i.val = 8 := by change ¬i.val < 8 at hi; omega
          simp only [hi, ↓reduceIte, WP.spec_ok]
          exact ⟨trivial, hlen, fun m hm => hwr m hm (by omega), fun q hq => hpr q (by omega)⟩
      · exact ⟨Nat.zero_le _, by simp, rfl, fun _ _ h => by simp at h, fun _ _ => rfl⟩
    obtain ⟨⟨res, c'⟩, heq, hp⟩ := WP.spec_imp_exists hloop; exact ⟨res, c', heq, by rwa [if_pos hok]⟩
  · exact ⟨.Err .OutOfBounds, cells, by rw [if_neg (by simpa using hok)], by rw [if_neg hok]; exact ⟨rfl, rfl⟩⟩

theorem write_u32s_8_total (cells : Slice Std.U8) (pos : Std.U32) (words : Array Std.U32 8#usize) :
    ∃ res cells', jets.write_u32s_8 cells pos words = ok (res, cells') :=
  let ⟨res, cells', h, _⟩ := write_u32s_8_refines cells pos words; ⟨res, cells', h⟩

theorem read_bytes_64_refines (cells : Slice Std.U8) (pos : Std.U32) :
    ∃ res, jets.read_bytes_64 cells pos = ok res ∧
      if pos.val + 512 ≤ min (8 * cells.length) U32.max then
        ∃ arr, res = core.result.Result.Ok arr ∧
          ∀ m (hm : m < 64) k, k < 8 →
            (arr.val[m]'(by rw [arr.property]; exact hm)).bv.getLsbD (7 - k) =
              bitAt cells (pos.val + 8 * m + k)
      else res = core.result.Result.Err jets.JetError.OutOfBounds := by
  simp only [jets.read_bytes_64, slice_len_ok, bind_tc_ok, range_fits_refines, Slice.len_val,
    show (512#u32).val = 512 from rfl]
  by_cases hok : pos.val + 512 ≤ min (8 * cells.length) U32.max
  · simp only [↓reduceIte, hok]
    obtain ⟨⟨_, arr⟩, eq, rfl, bits⟩ := WP.spec_imp_exists
      (read_array (Array.repeat 64#usize 0#u8) cells pos 8#u32 (by decide) (UScalar.cast .U8)
        (fun x => x.bv.getLsbD) (fun x k hk => by
          change (BitVec.setWidth 8 x.bv).getLsbD k = _; simp [show k < 8 from hk]) hok)
    change jets.read_bytes_64_loop cells (Array.repeat 64#usize 0#u8) 0#usize pos = ok (.Ok (), arr) at eq
    rw [eq, bind_tc_ok]; exact ⟨_, rfl, arr, rfl, fun m hm => bits m hm hm⟩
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
  obtain ⟨_, c', hrun, hs⟩ := write_bit_refines cells w (if b then 1#u8 else 0#u8)
  rw [if_pos (by omega)] at hs; obtain ⟨rfl, hlen, hbit, hpr⟩ := hs
  rw [show ((if b then (1#u8 : Std.U8) else 0#u8).val % 2 == 1) = b by cases b <;> decide] at hbit
  exact ⟨c', hrun, hlen, (cellsMatch_bit_iff ..).mpr (by cases b <;> exact hbit), fun q hq => hpr q (by omega)⟩

theorem write_u32s_8_of_arr {cells : Slice Std.U8} {w : Std.U32}
    (arr : Array Std.U32 8#usize) (hw : w.val + 256 ≤ min (8 * cells.length) U32.max) :
    ∃ cells', jets.write_u32s_8 cells w arr = ok (core.result.Result.Ok (), cells') ∧
      cells'.length = cells.length ∧
      CellsMatch cells' w.val (Simplicity.BitMachine.encode (Simplicity.CoreJet.ofHash256 (toHash256 arr))) ∧
      ∀ q, (q < w.val ∨ w.val + 256 ≤ q) → bitAt cells' q = bitAt cells q := by
  obtain ⟨_, c', hrun, hs⟩ := write_u32s_8_refines cells w arr; rw [if_pos hw] at hs
  obtain ⟨rfl, hlen, hbits, hpr⟩ := hs
  refine ⟨c', hrun, hlen, (cellsMatch_word_iff ..).mpr fun k hk => ?_, hpr⟩
  have h1 := hbits (k / 32) (by omega) (k % 32) (by omega)
  rw [show w.val + 32 * (k / 32) + k % 32 = w.val + k by omega] at h1
  rw [h1, ← hash256Words_toHash256 arr (k / 32) (by omega),
      ← hash256_toBitVec_word (toHash256 arr) (k / 32) (by omega) (k % 32) (by omega)]
  congr 1; omega

private theorem cellsMatch_hash256_bits {cells : Slice Std.U8} {start : Nat}
    {v : (Simplicity.Ty.word 8).Sem} (h : CellsMatch cells start (Simplicity.BitMachine.encode v)) :
    ∀ k, k < 256 → bitAt cells (start + k) = (Simplicity.CoreJet.toHash256 v).toBitVec.getLsbD (255 - k) :=
  (cellsMatch_word_iff cells start 8 _).mp <| by
    rwa [Simplicity.CoreJet.toHash256, Simplicity.Hash256.toBitVec_ofBitVec, (Simplicity.Ty.wordEquiv 8).left_inv]

theorem read_u32s_8_of_match {cells : Slice Std.U8} {r : Std.U32} {hVal : (Simplicity.Ty.word 8).Sem}
    (hr : r.val + 256 ≤ min (8 * cells.length) U32.max)
    (hin : CellsMatch cells r.val (Simplicity.BitMachine.encode hVal)) :
    ∃ arr, jets.read_u32s_8 cells r = ok (core.result.Result.Ok arr) ∧
      toHash256 arr = Simplicity.CoreJet.toHash256 hVal := by
  obtain ⟨_, hrun, hs⟩ := read_u32s_8_refines cells r; rw [if_pos hr] at hs; obtain ⟨arr, rfl, harr⟩ := hs
  refine ⟨arr, hrun, hash256_eq_of_words fun i hi => ?_⟩
  rw [hash256Words_toHash256 arr i hi]; apply BitVec.eq_of_getLsbD_eq; intro j hj; change j < 32 at hj
  have h1 := harr i hi (31 - j) (by omega)
  rw [show 31 - (31 - j) = j by omega, show r.val + 32 * i + (31 - j) = r.val + (32 * i + (31 - j)) by omega,
    cellsMatch_hash256_bits hin _ (by omega), hash256_toBitVec_word _ i hi (31 - j) (by omega),
    show 31 - (31 - j) = j by omega] at h1
  exact h1

theorem read_bytes_64_of_match {cells : Slice Std.U8} {r : Std.U32} {bl br : (Simplicity.Ty.word 8).Sem}
    (hr : r.val + 512 ≤ min (8 * cells.length) U32.max)
    (hin : CellsMatch cells r.val (Simplicity.BitMachine.encode (A := .word 9) (bl, br))) :
    ∃ arr, jets.read_bytes_64 cells r = ok (core.result.Result.Ok arr) ∧
      toBytesList arr = (Simplicity.CoreJet.toHash256 bl).toBytes ++ (Simplicity.CoreJet.toHash256 br).toBytes := by
  obtain ⟨_, hrun, hs⟩ := read_bytes_64_refines cells r; rw [if_pos hr] at hs; obtain ⟨arr, rfl, harr⟩ := hs
  have hbl := cellsMatch_hash256_bits hin.append_left
  have hbr := cellsMatch_hash256_bits (by
    have h := hin.append_right; rwa [Simplicity.BitMachine.encode_length, Simplicity.Ty.word_bitSize] at h)
  refine ⟨arr, hrun, List.ext_getElem (by simp [Simplicity.Hash256.toBytes_length]) fun m hm _ => ?_⟩
  have hm64 : m < 64 := by simpa using hm
  simp only [toBytesList, List.getElem_map]; apply BitVec.eq_of_getLsbD_eq; intro j hj; change j < 8 at hj
  have h1 := harr m hm64 (7 - j) (by omega); rw [show 7 - (7 - j) = j by omega] at h1
  rw [h1, List.getElem_append]; split
  · rename_i hm32; rw [Simplicity.Hash256.toBytes_length] at hm32
    rw [show r.val + 8 * m + (7 - j) = r.val + (8 * m + (7 - j)) by omega, hbl _ (by omega),
        hash256_toBitVec_byte _ m hm32 (7 - j) (by omega), show 7 - (7 - j) = j by omega]
  · rename_i hm32; rw [Simplicity.Hash256.toBytes_length] at hm32
    simp only [show m - (Simplicity.CoreJet.toHash256 bl).toBytes.length = m - 32 by rw [Simplicity.Hash256.toBytes_length]]
    rw [show r.val + 8 * m + (7 - j) = r.val + 256 + (8 * (m - 32) + (7 - j)) by omega, hbr _ (by omega),
        hash256_toBitVec_byte _ (m - 32) (by omega) (7 - j) (by omega), show 7 - (7 - j) = j by omega]

end SimplicityCore.Verification.Jets
