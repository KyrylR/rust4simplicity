/- Total-correctness refinement proofs for `simplicity_core::sha256`
against the pure-kernel specification `Simplicity.SHA256`.

Every refinement theorem has the form `∃ res, f args = ok res ∧ ...`,
simultaneously establishing termination, panic-freedom, and bit-exact
equality with `Simplicity.SHA256`. -/
import SimplicityCore.Spec.SHA256
import SimplicityCore.Verification.Common

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace SimplicityCore.Verification.Sha256

open simplicity_core
open SimplicityCore.Verification.Common

/-! ### Abstraction maps -/

/-- Interpret an extracted 8-word SHA-256 state as a `Simplicity.Hash256`. -/
def toHash256 (s : Array Std.U32 8#usize) : Simplicity.Hash256 where
  w0 := (s.val[0]'(by rw [s.property]; decide)).bv
  w1 := (s.val[1]'(by rw [s.property]; decide)).bv
  w2 := (s.val[2]'(by rw [s.property]; decide)).bv
  w3 := (s.val[3]'(by rw [s.property]; decide)).bv
  w4 := (s.val[4]'(by rw [s.property]; decide)).bv
  w5 := (s.val[5]'(by rw [s.property]; decide)).bv
  w6 := (s.val[6]'(by rw [s.property]; decide)).bv
  w7 := (s.val[7]'(by rw [s.property]; decide)).bv

/-- Interpret an extracted byte array as a list of `BitVec 8`. -/
def toBytesList {n : Std.Usize} (a : Array Std.U8 n) : List (BitVec 8) :=
  a.val.map (·.bv)

/-- Interpret an extracted 32-bit word array as a list of `BitVec 32`. -/
def toWordsList {n : Std.Usize} (a : Array Std.U32 n) : List (BitVec 32) :=
  a.val.map (·.bv)

@[simp] theorem toBytesList_length {n : Std.Usize} (a : Array Std.U8 n) :
    (toBytesList a).length = n.val := by simp [toBytesList, a.property]

@[simp] theorem toWordsList_length {n : Std.Usize} (a : Array Std.U32 n) :
    (toWordsList a).length = n.val := by simp [toWordsList, a.property]

@[simp] theorem toBytesList_set {n : Std.Usize} (a : Array Std.U8 n) (i : Std.Usize) (x : Std.U8) :
    toBytesList (a.set i x) = (toBytesList a).set i.val x.bv := by simp [toBytesList, List.map_set]

@[simp] theorem toWordsList_set {n : Std.Usize} (a : Array Std.U32 n) (i : Std.Usize) (x : Std.U32) :
    toWordsList (a.set i x) = (toWordsList a).set i.val x.bv := by simp [toWordsList, List.map_set]

@[simp] theorem toBytesList_repeat (n : Std.Usize) (x : Std.U8) :
    toBytesList (Array.repeat n x) = List.replicate n.val x.bv := by
  simp [toBytesList, Array.repeat_val]

/-! ### Core primitive bridges -/

theorem wrapping_add_bv (x y : Std.U32) :
    ∃ r, core.num.U32.wrapping_add x y = ok r ∧ r.bv = x.bv + y.bv :=
  ⟨⟨x.bv + y.bv⟩, rfl, rfl⟩

@[step] theorem wrapping_add_spec (x y : Std.U32) :
    core.num.U32.wrapping_add x y ⦃ r => r.bv = x.bv + y.bv ⦄ :=
  WP.exists_imp_spec (wrapping_add_bv x y)

theorem rotate_right_bv (x n : Std.U32) :
    ∃ r, core.num.U32.rotate_right x n = ok r ∧
      r.bv = Simplicity.SHA256.rotr x.bv n.val := by
  apply WP.spec_imp_exists
  unfold core.num.U32.rotate_right
  step as ⟨m, hm_val⟩
  have hm_lt : m.val < 32 := by omega
  split
  · rename_i hzero
    have hm0 : n.val % 32 = 0 := by subst hzero; simpa using hm_val.symm
    simp only [WP.spec_ok, Simplicity.SHA256.rotr]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_rotateRight]; simp [hm0, hj]
  · rename_i hne
    have hm_pos : 0 < m.val := by
      by_contra h0; apply hne; apply UScalar.eq_of_val_eq; change m.val = 0; omega
    step as ⟨i, _, hi_bv⟩
    step as ⟨i1, hi1_val⟩
    step as ⟨i2, _, hi2_bv⟩
    simp only [Simplicity.SHA256.rotr]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_rotateRight]
    simp only [UScalar.bv_xor, BitVec.getLsbD_xor, decide_eq_true hj, Bool.true_and,
      hi_bv, hi2_bv, hi1_val, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, hm_val]
    by_cases hjm : j < 32 - n.val % 32
    · simp [hjm]
    · rw [BitVec.getLsbD_of_ge x.bv (n.val % 32 + j) (by omega)]; simp [hjm]

@[step] theorem rotate_right_spec (x n : Std.U32) :
    core.num.U32.rotate_right x n ⦃ r => r.bv = Simplicity.SHA256.rotr x.bv n.val ⦄ :=
  WP.exists_imp_spec (rotate_right_bv x n)

theorem from_be_bytes_bv (b0 b1 b2 b3 : Std.U8) :
    ∃ r, core.num.U32.from_be_bytes (Array.make 4#usize [b0, b1, b2, b3]) = ok r ∧
      r.bv = b0.bv ++ b1.bv ++ b2.bv ++ b3.bv := by
  refine ⟨Aeneas.Std.core.num.U32.from_be_bytes (Array.make 4#usize [b0, b1, b2, b3]), rfl, ?_⟩
  change (BitVec.fromBEBytes [b0.bv, b1.bv, b2.bv, b3.bv]).cast (by simp) = _
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change i < 32 at hi
  simp only [BitVec.fromBEBytes, BitVec.getLsbD_cast, BitVec.getLsbD_append]
  rw [BitVec.getLsbD_eq_getElem (by simp; omega), BitVec.fromLEBytes_getElem]
  have hrev : [b0.bv, b1.bv, b2.bv, b3.bv].reverse = [b3.bv, b2.bv, b1.bv, b0.bv] := rfl
  simp only [hrev, Byte.testBit, BitVec.getLsbD]
  split_ifs
  · simp [show i / 8 = 0 by omega, show i % 8 = i by omega]
  · simp [show i / 8 = 1 by omega, show i % 8 = i - 8 by omega]
  · simp [show i / 8 = 2 by omega, show i % 8 = i - 8 - 8 by omega]
  · simp [show i / 8 = 3 by omega, show i % 8 = i - 8 - 8 - 8 by omega]

@[step] theorem from_be_bytes_spec (b0 b1 b2 b3 : Std.U8) :
    core.num.U32.from_be_bytes (Array.make 4#usize [b0, b1, b2, b3])
      ⦃ r => r.bv = b0.bv ++ b1.bv ++ b2.bv ++ b3.bv ⦄ :=
  WP.exists_imp_spec (from_be_bytes_bv b0 b1 b2 b3)

private theorem bitvec_toBEBytes_getElem {n : Nat} (v : BitVec (8 * n)) (i : Nat) (hi : i < n) :
    v.toBEBytes[i]'(by rw [BitVec.toBEBytes_length]; omega) =
      v.extractLsb' (8 * (n - 1 - i)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.toBEBytes, List.getElem_reverse, BitVec.getLsbD_extractLsb',
    decide_eq_true hj, Bool.true_and]
  have hle : v.toLEBytes.length = n := by rw [BitVec.toLEBytes_length]; omega
  rw [BitVec.getLsbD_eq_getElem hj,
    BitVec.getElem_toLEBytes_eq_getElem _ _ _ (by omega) hj (by omega),
    BitVec.getLsbD_eq_getElem (by omega)]
  congr 1; omega

theorem to_be_bytes_bv (w : Std.U32) :
    ∃ b, core.num.U32.to_be_bytes w = ok b ∧
      toBytesList b = Simplicity.Hash256.wordToBytes w.bv := by
  refine ⟨Aeneas.Std.core.num.U32.to_be_bytes w, rfl, ?_⟩
  simp only [toBytesList, Aeneas.Std.core.num.U32.to_be_bytes, List.map_map, Function.comp_def,
    List.map_id']
  apply List.ext_getElem (by simp [BitVec.toBEBytes_length, Simplicity.Hash256.wordToBytes])
  intro i hi _
  have hi4 : i < 4 := by simpa [BitVec.toBEBytes_length] using hi
  rw [bitvec_toBEBytes_getElem (n := 4) w.bv i hi4]
  match i with | 0 | 1 | 2 | 3 => rfl

@[step] theorem to_be_bytes_spec (w : Std.U32) :
    core.num.U32.to_be_bytes w ⦃ b => toBytesList b = Simplicity.Hash256.wordToBytes w.bv ⦄ :=
  WP.exists_imp_spec (to_be_bytes_bv w)

theorem u64_to_be_bytes_bv (w : Std.U64) :
    ∃ b, core.num.U64.to_be_bytes w = ok b ∧
      toBytesList b = Simplicity.SHA256.u64ToBeBytes w.bv := by
  refine ⟨Aeneas.Std.core.num.U64.to_be_bytes w, rfl, ?_⟩
  simp only [toBytesList, Aeneas.Std.core.num.U64.to_be_bytes, List.map_map, Function.comp_def,
    List.map_id']
  apply List.ext_getElem (by simp [BitVec.toBEBytes_length, Simplicity.SHA256.u64ToBeBytes])
  intro i hi _
  have hi8 : i < 8 := by simpa [BitVec.toBEBytes_length] using hi
  rw [bitvec_toBEBytes_getElem (n := 8) w.bv i hi8]
  match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl

@[step] theorem u64_to_be_bytes_spec (w : Std.U64) :
    core.num.U64.to_be_bytes w ⦃ b => toBytesList b = Simplicity.SHA256.u64ToBeBytes w.bv ⦄ :=
  WP.exists_imp_spec (u64_to_be_bytes_bv w)

/-! ### Constants -/

theorem iv_refines : toHash256 sha256.IV = Simplicity.SHA256.iv := by
  unfold toHash256 sha256.IV Simplicity.SHA256.iv; decide +kernel

theorem k_refines : toWordsList sha256.K = Simplicity.SHA256.kList := by
  unfold toWordsList sha256.K Simplicity.SHA256.kList; decide +kernel

/-! ### Round primitives -/

theorem ch_refines (x y z : Std.U32) :
    ∃ r, sha256.ch x y z = ok r ∧ r.bv = Simplicity.SHA256.ch x.bv y.bv z.bv := ⟨_, rfl, rfl⟩

theorem maj_refines (x y z : Std.U32) :
    ∃ r, sha256.maj x y z = ok r ∧ r.bv = Simplicity.SHA256.maj x.bv y.bv z.bv := ⟨_, rfl, rfl⟩

theorem bsig0_refines (x : Std.U32) :
    ∃ r, sha256.bsig0 x = ok r ∧ r.bv = Simplicity.SHA256.bsig0 x.bv :=
  WP.spec_imp_exists <| by unfold sha256.bsig0; step*; simp [Simplicity.SHA256.bsig0, *]

theorem bsig1_refines (x : Std.U32) :
    ∃ r, sha256.bsig1 x = ok r ∧ r.bv = Simplicity.SHA256.bsig1 x.bv :=
  WP.spec_imp_exists <| by unfold sha256.bsig1; step*; simp [Simplicity.SHA256.bsig1, *]

theorem ssig0_refines (x : Std.U32) :
    ∃ r, sha256.ssig0 x = ok r ∧ r.bv = Simplicity.SHA256.ssig0 x.bv :=
  WP.spec_imp_exists <| by unfold sha256.ssig0; step*; simp [Simplicity.SHA256.ssig0, *]

theorem ssig1_refines (x : Std.U32) :
    ∃ r, sha256.ssig1 x = ok r ∧ r.bv = Simplicity.SHA256.ssig1 x.bv :=
  WP.spec_imp_exists <| by unfold sha256.ssig1; step*; simp [Simplicity.SHA256.ssig1, *]

@[step] private theorem ch_spec (x y z : Std.U32) :
    sha256.ch x y z ⦃ r => r.bv = Simplicity.SHA256.ch x.bv y.bv z.bv ⦄ := WP.exists_imp_spec (ch_refines x y z)
@[step] private theorem maj_spec (x y z : Std.U32) :
    sha256.maj x y z ⦃ r => r.bv = Simplicity.SHA256.maj x.bv y.bv z.bv ⦄ := WP.exists_imp_spec (maj_refines x y z)
@[step] private theorem bsig0_spec (x : Std.U32) :
    sha256.bsig0 x ⦃ r => r.bv = Simplicity.SHA256.bsig0 x.bv ⦄ := WP.exists_imp_spec (bsig0_refines x)
@[step] private theorem bsig1_spec (x : Std.U32) :
    sha256.bsig1 x ⦃ r => r.bv = Simplicity.SHA256.bsig1 x.bv ⦄ := WP.exists_imp_spec (bsig1_refines x)
@[step] private theorem ssig0_spec (x : Std.U32) :
    sha256.ssig0 x ⦃ r => r.bv = Simplicity.SHA256.ssig0 x.bv ⦄ := WP.exists_imp_spec (ssig0_refines x)
@[step] private theorem ssig1_spec (x : Std.U32) :
    sha256.ssig1 x ⦃ r => r.bv = Simplicity.SHA256.ssig1 x.bv ⦄ := WP.exists_imp_spec (ssig1_refines x)

/-! ### Single compression round -/

theorem round_refines (s : Array Std.U32 8#usize) (k w : Std.U32) :
    ∃ s', sha256.round s k w = ok s' ∧
      toHash256 s' = Simplicity.SHA256.round (toHash256 s) k.bv w.bv :=
  WP.spec_imp_exists <| by
    unfold sha256.round; step*
    simp only [toHash256, Simplicity.SHA256.round, Array.make, List.getElem_cons_zero,
      List.getElem_cons_succ, *]

@[step] theorem round_spec (s : Array Std.U32 8#usize) (k w : Std.U32) :
    sha256.round s k w ⦃ s' => toHash256 s' = Simplicity.SHA256.round (toHash256 s) k.bv w.bv ⦄ :=
  WP.exists_imp_spec (round_refines s k w)

/-! ### Message schedule expansion -/

private theorem bytesToWords_getElem (bs : List (BitVec 8)) (i : Nat)
    (hi : i < (Simplicity.SHA256.bytesToWords bs).length) :
    (Simplicity.SHA256.bytesToWords bs)[i] =
      bs[4 * i]'(by rw [Simplicity.SHA256.bytesToWords_length] at hi; omega) ++
      bs[4 * i + 1]'(by rw [Simplicity.SHA256.bytesToWords_length] at hi; omega) ++
      bs[4 * i + 2]'(by rw [Simplicity.SHA256.bytesToWords_length] at hi; omega) ++
      bs[4 * i + 3]'(by rw [Simplicity.SHA256.bytesToWords_length] at hi; omega) := by
  induction i generalizing bs with
  | zero =>
    match bs with
    | _ :: _ :: _ :: _ :: _ => rfl
    | [] | [_] | [_, _] | [_, _, _] => simp [Simplicity.SHA256.bytesToWords] at hi
  | succ i ih =>
    match bs with
    | _ :: _ :: _ :: _ :: rest =>
      simp only [Simplicity.SHA256.bytesToWords, List.getElem_cons_succ]
      rw [ih rest (by simpa [Simplicity.SHA256.bytesToWords] using hi)]
      simp only [show 4 * (i + 1) = 4 * i + 4 by omega, List.getElem_cons_succ]
    | [] | [_] | [_, _] | [_, _, _] => simp [Simplicity.SHA256.bytesToWords] at hi

private theorem list_take_succ_set {α : Type*} (l : List α) (t : Nat) (x : α) (ht : t < l.length) :
    (l.set t x).take (t + 1) = l.take t ++ [x] := by
  apply List.ext_getElem (by simp; omega); intro k hk1 _
  simp only [List.getElem_take, List.getElem_set]
  by_cases hkt : k < t
  · rw [if_neg (by omega), List.getElem_append_left (by simp; omega), List.getElem_take]
  · obtain rfl : t = k := by simp at hk1; omega
    rw [if_pos rfl, List.getElem_append_right (by simp)]
    simp [Nat.min_eq_left (by omega : t ≤ l.length)]

private theorem expand_schedule_loop0_spec (block : Array Std.U8 64#usize)
    (w : Array Std.U32 64#usize) :
    sha256.expand_schedule_loop0 block w 0#usize ⦃ w1 =>
      (toWordsList w1).take 16 = Simplicity.SHA256.bytesToWords (toBytesList block) ⦄ := by
  let words := Simplicity.SHA256.bytesToWords (toBytesList block)
  have hwords_len : words.length = 16 := by simp [words, Simplicity.SHA256.bytesToWords_length]
  unfold sha256.expand_schedule_loop0
  apply loop.spec_decr_nat
    (measure := fun (_, i) => 16 - i.val)
    (inv := fun (w, i) => i.val ≤ 16 ∧ (toWordsList w).take i.val = words.take i.val)
  · intro ⟨w, i⟩ ⟨hi_le, htake⟩
    unfold sha256.expand_schedule_loop0.body
    by_cases hlt : i < 16#usize
    · simp only [hlt, ↓reduceIte]
      have hi_lt : i.val < 16 := by simpa using hlt
      step*
      refine ⟨by omega, ?_, by omega⟩
      rw [a_post, i9_post, toWordsList_set, list_take_succ_set _ _ _ (by simp; omega), htake]
      have hi8_eq : i8.bv = words[i.val]'(by omega) := by
        rw [bytesToWords_getElem (toBytesList block) i.val
          (by rw [Simplicity.SHA256.bytesToWords_length]; simp; omega)]
        simp only [toBytesList, List.getElem_map, *]
      rw [hi8_eq, List.take_succ_eq_append_getElem (by omega)]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hge : ¬ (i.val < 16) := by simpa using hlt
      have hi_eq : i.val = 16 := by omega
      rw [hi_eq] at htake
      rw [htake, List.take_of_length_le (by omega)]
  · simp

private theorem expand_schedule_loop1_spec (words : List (BitVec 32)) (hwords : words.length = 16)
    (w1 : Array Std.U32 64#usize) (hinit : (toWordsList w1).take 16 = words) :
    sha256.expand_schedule_loop1 w1 16#usize ⦃ w =>
      toWordsList w = Simplicity.SHA256.expandSchedule words ⦄ := by
  unfold sha256.expand_schedule_loop1
  apply loop.spec_decr_nat
    (measure := fun (_, t) => 64 - t.val)
    (inv := fun (w, t) =>
      16 ≤ t.val ∧ t.val ≤ 64 ∧
      (toWordsList w).take t.val = Simplicity.SHA256.expandScheduleAux (t.val - 16) words)
  · intro ⟨w, t⟩ ⟨ht_ge, ht_le, htake⟩
    unfold sha256.expand_schedule_loop1.body
    by_cases hlt : t < 64#usize
    · simp only [hlt, ↓reduceIte]
      have ht_lt : t.val < 64 := by simpa using hlt
      step*
      refine ⟨by omega, by omega, ?_, by omega⟩
      set ws := Simplicity.SHA256.expandScheduleAux (t.val - 16) words
      have hws_len : ws.length = t.val := by
        simp only [ws, Simplicity.SHA256.expandScheduleAux_length, hwords]; omega
      have hget (idx : Nat) (hidx : idx < t.val) :
          (w.val[idx]'(by have : w.val.length = 64 := w.property; omega)).bv = ws.getD idx 0#32 := by
        have hidx_ws : idx < ws.length := by omega
        have h1 : ((toWordsList w).take t.val)[idx]'(by simp; omega) = ws[idx]'hidx_ws := by
          simp [htake]
        simp only [List.getElem_take, toWordsList, List.getElem_map] at h1
        rw [h1, List.getD, List.getElem?_eq_getElem hidx_ws, Option.getD_some]
      rw [a_post, t1_post, toWordsList_set, list_take_succ_set _ _ _ (by simp; omega), htake,
        show t.val + 1 - 16 = (t.val - 16) + 1 by omega,
        Simplicity.SHA256.expandScheduleAux, Simplicity.SHA256.scheduleStep, hws_len]
      congr 2
      simp only [*, hget (t.val - 2) (by omega), hget (t.val - 7) (by omega),
        hget (t.val - 15) (by omega), hget (t.val - 16) (by omega)]
      rfl
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hge : ¬ (t.val < 64) := by simpa using hlt
      have ht_eq : t.val = 64 := by omega
      rw [ht_eq] at htake
      simpa [Simplicity.SHA256.expandSchedule, List.take_of_length_le] using htake
  · refine ⟨by decide, by decide, ?_⟩
    simpa [Simplicity.SHA256.expandScheduleAux] using hinit

theorem expand_schedule_refines (block : Array Std.U8 64#usize) :
    ∃ w, sha256.expand_schedule block = ok w ∧
      toWordsList w =
        Simplicity.SHA256.expandSchedule (Simplicity.SHA256.bytesToWords (toBytesList block)) :=
  WP.spec_imp_exists <| by
    unfold sha256.expand_schedule
    apply WP.spec_bind (expand_schedule_loop0_spec block (Array.repeat 64#usize 0#u32))
    intro w1 hw1
    exact expand_schedule_loop1_spec _ (by simp [Simplicity.SHA256.bytesToWords_length]) w1 hw1

@[step] theorem expand_schedule_spec (block : Array Std.U8 64#usize) :
    sha256.expand_schedule block ⦃ w =>
      toWordsList w =
        Simplicity.SHA256.expandSchedule (Simplicity.SHA256.bytesToWords (toBytesList block)) ⦄ :=
  WP.exists_imp_spec (expand_schedule_refines block)

/-! ### 64-round compression -/

private theorem compress_loop0_spec (w : Array Std.U32 64#usize) (state : Array Std.U32 8#usize) :
    sha256.compress_loop0 w state 0#usize ⦃ s =>
      toHash256 s =
        (Simplicity.SHA256.kList.zip (toWordsList w)).foldl
          (fun acc (ki, wi) => Simplicity.SHA256.round acc ki wi) (toHash256 state) ⦄ := by
  let pairs := Simplicity.SHA256.kList.zip (toWordsList w)
  have hpairs_len : pairs.length = 64 := by simp [pairs, Simplicity.SHA256.kList_length]
  unfold sha256.compress_loop0
  apply loop.spec_decr_nat
    (measure := fun (_, i) => 64 - i.val)
    (inv := fun (s, i) =>
      i.val ≤ 64 ∧
      toHash256 s = (pairs.take i.val).foldl
        (fun acc (ki, wi) => Simplicity.SHA256.round acc ki wi) (toHash256 state))
  · intro ⟨s, i⟩ ⟨hi_le, hs⟩
    unfold sha256.compress_loop0.body
    by_cases hlt : i < 64#usize
    · simp only [hlt, ↓reduceIte]
      have hi_lt : i.val < 64 := by simpa using hlt
      step*
      refine ⟨by omega, ?_, by omega⟩
      have hk_eq : (sha256.K.val[i.val]'(by rw [sha256.K.property]; exact hi_lt)).bv =
          Simplicity.SHA256.kList[i.val]'(by rw [Simplicity.SHA256.kList_length]; exact hi_lt) := by
        simp only [← k_refines, toWordsList, List.getElem_map]
      rw [i3_post, List.take_succ_eq_append_getElem (by omega), List.foldl_append,
        List.foldl_cons, List.foldl_nil, ← hs]
      clear hs
      simp only [pairs, List.getElem_zip, toWordsList, List.getElem_map, *]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have : i.val = 64 := by simp at hlt; omega
      simpa [this, List.take_of_length_le, hpairs_len] using hs
  · simp

private theorem compress_loop1_spec (state s out : Array Std.U32 8#usize) :
    sha256.compress_loop1 state s out 0#usize ⦃ res =>
      toHash256 res = Simplicity.SHA256.addState (toHash256 state) (toHash256 s) ⦄ := by
  unfold sha256.compress_loop1
  apply loop.spec_decr_nat
    (measure := fun (_, j) => 8 - j.val)
    (inv := fun (res, j) =>
      ∃ hj : j.val ≤ 8,
      ∀ k (hk : k < j.val),
        (toWordsList res)[k]'(by simp; omega) =
          (toWordsList state)[k]'(by simp; omega) + (toWordsList s)[k]'(by simp; omega))
  · intro ⟨res, j⟩ ⟨hj_le, hres⟩
    unfold sha256.compress_loop1.body
    by_cases hlt : j < 8#usize
    · simp only [hlt, ↓reduceIte]
      have hj_lt : j.val < 8 := by simpa using hlt
      step*
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro k hk
      simp only [a_post, toWordsList_set, List.getElem_set]
      by_cases hkj : j.val = k
      · subst hkj; simp only [↓reduceIte, toWordsList, List.getElem_map, *]
      · simp only [hkj, ↓reduceIte]; exact hres k (by omega)
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hj_eq : j.val = 8 := by simp at hlt; omega
      have hget (k : Nat) (hk : k < 8) := hres k (by omega)
      simp only [toWordsList, List.getElem_map] at hget
      simp only [toHash256, Simplicity.SHA256.addState]
      congr 1 <;> exact hget _ (by decide)
  · exact ⟨by decide, fun _ hk => by simp at hk⟩

theorem compress_refines (state : Array Std.U32 8#usize) (block : Array Std.U8 64#usize) :
    ∃ out, sha256.compress state block = ok out ∧
      toHash256 out = Simplicity.SHA256.compressBytes (toHash256 state) (toBytesList block) :=
  WP.spec_imp_exists <| by
    unfold sha256.compress
    step as ⟨w, hw⟩
    apply WP.spec_bind (compress_loop0_spec w state)
    intro s hs
    apply WP.spec_mono (compress_loop1_spec state s (Array.repeat 8#usize 0#u32))
    intro res hres
    rw [hres, hs, hw, Simplicity.SHA256.compressBytes,
      Simplicity.SHA256.compress_eq_schedule_fold _ _
        (by rw [Simplicity.SHA256.bytesToWords_length, toBytesList_length]; rfl)]

@[step] theorem compress_spec (state : Array Std.U32 8#usize) (block : Array Std.U8 64#usize) :
    sha256.compress state block ⦃ out =>
      toHash256 out = Simplicity.SHA256.compressBytes (toHash256 state) (toBytesList block) ⦄ :=
  WP.exists_imp_spec (compress_refines state block)

/-! ### State and byte serialization -/

private theorem toHash256_toBytes (state : Array Std.U32 8#usize) :
    (toHash256 state).toBytes =
      (toWordsList state).flatMap Simplicity.Hash256.wordToBytes := by
  obtain ⟨l, hl⟩ := state
  match l, hl with
  | [x0, x1, x2, x3, x4, x5, x6, x7], _ =>
    simp [toHash256, Simplicity.Hash256.toBytes, toWordsList]

private theorem flatMap_wordToBytes_bytesToWords :
    ∀ (bs : List (BitVec 8)), bs.length % 4 = 0 →
      (Simplicity.SHA256.bytesToWords bs).flatMap Simplicity.Hash256.wordToBytes = bs
  | [], _ => rfl
  | b0 :: b1 :: b2 :: b3 :: rest, h => by
    simp only [Simplicity.SHA256.bytesToWords, List.flatMap_cons, Simplicity.Hash256.wordToBytes_concat,
      List.cons_append, List.nil_append, List.cons.injEq, true_and]
    exact flatMap_wordToBytes_bytesToWords rest (by simp at h; omega)
  | [_], h | [_, _], h | [_, _, _], h => by simp at h

private theorem state_to_bytes_loop_spec (state : Array Std.U32 8#usize)
    (out : Array Std.U8 32#usize) :
    sha256.state_to_bytes_loop state out 0#usize ⦃ res =>
      toBytesList res = (toHash256 state).toBytes ⦄ := by
  unfold sha256.state_to_bytes_loop
  apply loop.spec_decr_nat
    (measure := fun (_, i) => 8 - i.val)
    (inv := fun (res, i) =>
      i.val ≤ 8 ∧
      (toBytesList res).take (4 * i.val) =
        ((toWordsList state).take i.val).flatMap Simplicity.Hash256.wordToBytes)
  · intro ⟨res, i⟩ ⟨hi_le, htake⟩
    unfold sha256.state_to_bytes_loop.body
    by_cases hlt : i < 8#usize
    · simp only [hlt, ↓reduceIte]
      have hi_lt : i.val < 8 := by simpa using hlt
      step*
      refine ⟨by omega, ?_, by omega⟩
      have hb_list : [(b.val[0]'(by simp [b.property])).bv, (b.val[1]'(by simp [b.property])).bv,
          (b.val[2]'(by simp [b.property])).bv, (b.val[3]'(by simp [b.property])).bv] = toBytesList b := by
        obtain ⟨l, hl⟩ := b; match l, hl with | [_, _, _, _], _ => rfl
      rw [a_post, out3_post, out2_post, out1_post, i9_post,
        toBytesList_set, toBytesList_set, toBytesList_set, toBytesList_set,
        show 4 * (i.val + 1) = i8.val + 1 by omega, list_take_succ_set _ _ _ (by simp; omega),
        show i8.val = i6.val + 1 by omega, list_take_succ_set _ _ _ (by simp; omega),
        show i6.val = i4.val + 1 by omega, list_take_succ_set _ _ _ (by simp; omega),
        show i4.val = j.val + 1 by omega, list_take_succ_set _ _ _ (by simp; omega),
        show j.val = 4 * i.val by omega, htake,
        List.take_succ_eq_append_getElem (by simp; omega), List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
      simp only [List.append_assoc, List.cons_append, List.nil_append, toWordsList,
        List.getElem_map, *]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have : i.val = 8 := by simp at hlt; omega
      rw [toHash256_toBytes]
      simpa [this, List.take_of_length_le] using htake
  · simp

theorem state_to_bytes_refines (state : Array Std.U32 8#usize) :
    ∃ out, sha256.state_to_bytes state = ok out ∧
      toBytesList out = (toHash256 state).toBytes :=
  WP.spec_imp_exists <| by
    unfold sha256.state_to_bytes
    exact state_to_bytes_loop_spec state (Array.repeat 32#usize 0#u8)

@[step] theorem state_to_bytes_spec (state : Array Std.U32 8#usize) :
    sha256.state_to_bytes state ⦃ out => toBytesList out = (toHash256 state).toBytes ⦄ :=
  WP.exists_imp_spec (state_to_bytes_refines state)

private theorem bytes_to_state_loop_spec (bytes : Array Std.U8 32#usize)
    (out : Array Std.U32 8#usize) :
    sha256.bytes_to_state_loop bytes out 0#usize ⦃ res =>
      toWordsList res = Simplicity.SHA256.bytesToWords (toBytesList bytes) ⦄ := by
  let words := Simplicity.SHA256.bytesToWords (toBytesList bytes)
  have hwords_len : words.length = 8 := by simp [words, Simplicity.SHA256.bytesToWords_length]
  unfold sha256.bytes_to_state_loop
  apply loop.spec_decr_nat
    (measure := fun (_, i) => 8 - i.val)
    (inv := fun (res, i) => i.val ≤ 8 ∧ (toWordsList res).take i.val = words.take i.val)
  · intro ⟨res, i⟩ ⟨hi_le, htake⟩
    unfold sha256.bytes_to_state_loop.body
    by_cases hlt : i < 8#usize
    · simp only [hlt, ↓reduceIte]
      have hi_lt : i.val < 8 := by simpa using hlt
      step*
      refine ⟨by omega, ?_, by omega⟩
      rw [a_post, i9_post, toWordsList_set, list_take_succ_set _ _ _ (by simp; omega), htake]
      have hi8_eq : i8.bv = words[i.val]'(by omega) := by
        rw [bytesToWords_getElem (toBytesList bytes) i.val
          (by rw [Simplicity.SHA256.bytesToWords_length]; simp; omega)]
        simp only [toBytesList, List.getElem_map, *]
      rw [hi8_eq, List.take_succ_eq_append_getElem (by omega)]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hge : ¬ (i.val < 8) := by simpa using hlt
      have hi_eq : i.val = 8 := by omega
      rw [hi_eq] at htake
      simpa [List.take_of_length_le, hwords_len] using htake
  · simp

theorem bytes_to_state_words_refines (bytes : Array Std.U8 32#usize) :
    ∃ out, sha256.bytes_to_state bytes = ok out ∧
      toWordsList out = Simplicity.SHA256.bytesToWords (toBytesList bytes) :=
  WP.spec_imp_exists <| by
    unfold sha256.bytes_to_state
    exact bytes_to_state_loop_spec bytes (Array.repeat 8#usize 0#u32)

theorem bytes_to_state_refines (bytes : Array Std.U8 32#usize) :
    ∃ out, sha256.bytes_to_state bytes = ok out ∧
      (toHash256 out).toBytes = toBytesList bytes := by
  obtain ⟨out, hout, hwords⟩ := bytes_to_state_words_refines bytes
  refine ⟨out, hout, ?_⟩
  rw [toHash256_toBytes, hwords, flatMap_wordToBytes_bytesToWords _ (by simp)]

@[step] theorem bytes_to_state_spec (bytes : Array Std.U8 32#usize) :
    sha256.bytes_to_state bytes ⦃ out =>
      (toHash256 out).toBytes = toBytesList bytes ∧
      toWordsList out = Simplicity.SHA256.bytesToWords (toBytesList bytes) ⦄ := by
  obtain ⟨out, hout, hwords⟩ := bytes_to_state_words_refines bytes
  rw [hout, WP.spec_ok]
  exact ⟨by rw [toHash256_toBytes, hwords, flatMap_wordToBytes_bytesToWords _ (by simp)], hwords⟩

/-! ### Simplicity Merkle compression helpers -/

private theorem compress_2x32_loop_spec (left right : Array Std.U8 32#usize)
    (block : Array Std.U8 64#usize) :
    sha256.compress_2x32_loop left right block 0#usize ⦃ res =>
      toBytesList res = toBytesList left ++ toBytesList right ⦄ := by
  unfold sha256.compress_2x32_loop
  apply loop.spec_decr_nat
    (measure := fun (_, i) => 32 - i.val)
    (inv := fun (res, i) =>
      ∃ hi : i.val ≤ 32,
      (∀ k (hk : k < i.val),
        (toBytesList res)[k]'(by simp; omega) = (toBytesList left)[k]'(by simp; omega) ∧
        (toBytesList res)[32 + k]'(by simp; omega) = (toBytesList right)[k]'(by simp; omega)))
  · intro ⟨res, i⟩ ⟨hi_le, hres⟩
    unfold sha256.compress_2x32_loop.body
    by_cases hlt : i < 32#usize
    · simp only [hlt, ↓reduceIte]
      have hi_lt : i.val < 32 := by simpa using hlt
      step*
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro k hk
      simp only [a_post, block1_post, toBytesList_set, List.getElem_set]
      constructor
      · rw [if_neg (by omega)]
        by_cases hki : i.val = k
        · subst hki; simp only [↓reduceIte, toBytesList, List.getElem_map, *]
        · rw [if_neg hki]; exact (hres k (by omega)).1
      · by_cases hki : i.val = k
        · subst hki; rw [if_pos (by omega)]; simp only [toBytesList, List.getElem_map, *]
        · rw [if_neg (by omega), if_neg (by omega)]; exact (hres k (by omega)).2
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hge : ¬ (i.val < 32) := by simpa using hlt
      have hi_eq : i.val = 32 := by omega
      apply List.ext_getElem (by simp)
      intro k hk _
      by_cases hk32 : k < 32
      · rw [List.getElem_append_left (by simp; omega)]
        exact (hres k (by omega)).1
      · rw [List.getElem_append_right (by simp; omega)]
        have h := (hres (k - 32) (by simp at hk; omega)).2
        have heq : 32 + (k - 32) = k := by omega
        simpa [heq] using h
  · exact ⟨by decide, fun _ hk => by simp at hk⟩

theorem compress_2x32_bytes_refines (iv : Array Std.U32 8#usize)
    (left right : Array Std.U8 32#usize) :
    ∃ out, sha256.compress_2x32 iv left right = ok out ∧
      toHash256 out =
        Simplicity.SHA256.compressBytes (toHash256 iv) (toBytesList left ++ toBytesList right) :=
  WP.spec_imp_exists <| by
    unfold sha256.compress_2x32
    apply WP.spec_bind (compress_2x32_loop_spec left right (Array.repeat 64#usize 0#u8))
    intro block1 hblock1
    apply WP.spec_mono (compress_spec iv block1)
    intro out hout
    rw [hout, hblock1]

@[step] theorem compress_2x32_spec (iv : Array Std.U32 8#usize)
    (left right : Array Std.U8 32#usize) :
    sha256.compress_2x32 iv left right ⦃ out =>
      toHash256 out =
        Simplicity.SHA256.compressBytes (toHash256 iv) (toBytesList left ++ toBytesList right) ⦄ :=
  WP.exists_imp_spec (compress_2x32_bytes_refines iv left right)

theorem compress_2x32_refines (iv : Array Std.U32 8#usize)
    (left right : Array Std.U8 32#usize) (l r : Simplicity.Hash256)
    (hl : toBytesList left = l.toBytes) (hr : toBytesList right = r.toBytes) :
    ∃ out, sha256.compress_2x32 iv left right = ok out ∧
      toHash256 out = Simplicity.SHA256.compress2x32 (toHash256 iv) l r := by
  obtain ⟨out, hout, hres⟩ := compress_2x32_bytes_refines iv left right
  refine ⟨out, hout, ?_⟩
  rw [hres, hl, hr, Simplicity.SHA256.compress2x32_eq_compressBytes]

theorem compress_half_bytes_refines (iv : Array Std.U32 8#usize)
    (right : Array Std.U8 32#usize) :
    ∃ out, sha256.compress_half iv right = ok out ∧
      toHash256 out =
        Simplicity.SHA256.compressBytes (toHash256 iv) (List.replicate 32 0#8 ++ toBytesList right) :=
  WP.spec_imp_exists <| by
    unfold sha256.compress_half
    step as ⟨out, hout⟩
    simpa using hout

@[step] theorem compress_half_spec (iv : Array Std.U32 8#usize)
    (right : Array Std.U8 32#usize) :
    sha256.compress_half iv right ⦃ out =>
      toHash256 out =
        Simplicity.SHA256.compressBytes (toHash256 iv) (List.replicate 32 0#8 ++ toBytesList right) ⦄ :=
  WP.exists_imp_spec (compress_half_bytes_refines iv right)

theorem compress_half_refines (iv : Array Std.U32 8#usize)
    (right : Array Std.U8 32#usize) (r : Simplicity.Hash256)
    (hr : toBytesList right = r.toBytes) :
    ∃ out, sha256.compress_half iv right = ok out ∧
      toHash256 out = Simplicity.SHA256.compressHalf (toHash256 iv) r := by
  obtain ⟨out, hout, hres⟩ := compress_half_bytes_refines iv right
  refine ⟨out, hout, ?_⟩
  rw [hres, hr, Simplicity.SHA256.compressHalf_eq_compressBytes]

/-- Both SHA length and jet weight occupy the last eight bytes of their buffer. -/
private theorem write_be64_spec {n : Std.Usize} (start : Std.Usize) (hn : n.val = start.val + 8)
    (b : Array Std.U8 n) (bytes : Array Std.U8 8#usize) :
    loop (fun (buf, i) => do
      if i < 8#usize then
        let x ← Array.index_usize bytes i
        let pos ← start + i
        let buf' ← Array.update buf pos x
        let j ← i + 1#usize
        ok (.cont (buf', j))
      else ok (.done buf)) (b, 0#usize)
      ⦃ out => toBytesList out = (toBytesList b).take start.val ++ toBytesList bytes ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun (_, i) => 8 - i.val)
    (inv := fun (buf, i) => i.val ≤ 8 ∧
      (toBytesList buf).take (start.val + i.val) =
        (toBytesList b).take start.val ++ (toBytesList bytes).take i.val)
  · rintro ⟨buf, i⟩ ⟨hi, hp⟩
    by_cases h : i < 8#usize
    · have hlt : i.val < 8 := by simpa using h
      simp only [h, ↓reduceIte]
      step as ⟨_, x, hx⟩
      step as ⟨pos, hpos⟩
      step as ⟨buf', hb⟩
      step as ⟨j, hj⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hb, toBytesList_set, hj, ← Nat.add_assoc, ← hpos,
          List.take_succ_eq_append_getElem (by simp; omega), List.take_set_of_le (Nat.le_refl _),
          List.getElem_set_self, hpos, hp,
          List.take_succ_eq_append_getElem (by simp; omega), List.append_assoc]
      simp only [toBytesList, List.getElem_map, hx]
    · have he : i.val = 8 := by simp at h; omega
      simp only [h, ↓reduceIte, WP.spec_ok]
      rw [he, ← hn, List.take_of_length_le (by simp), List.take_of_length_le
        (show (toBytesList bytes).length ≤ 8 by simp)] at hp
      exact hp
  · simp

theorem compress_weight_then_32_bytes_refines (iv : Array Std.U32 8#usize)
    (weight : Std.U64) (right : Array Std.U8 32#usize) :
    ∃ out, sha256.compress_weight_then_32 iv weight right = ok out ∧
      toHash256 out =
        Simplicity.SHA256.compressBytes (toHash256 iv)
          (List.replicate 24 0#8 ++ Simplicity.SHA256.u64ToBeBytes weight.bv ++ toBytesList right) :=
  WP.spec_imp_exists <| by
    unfold sha256.compress_weight_then_32
    step as ⟨wb, hwb⟩
    apply WP.spec_bind (write_be64_spec 24#usize rfl (Array.repeat 32#usize 0#u8) wb)
    intro left1 hleft1
    step as ⟨out, hout⟩
    rw [hout, hleft1, hwb, toBytesList_repeat, List.take_replicate]; rfl

@[step] theorem compress_weight_then_32_spec (iv : Array Std.U32 8#usize)
    (weight : Std.U64) (right : Array Std.U8 32#usize) :
    sha256.compress_weight_then_32 iv weight right ⦃ out =>
      toHash256 out =
        Simplicity.SHA256.compressBytes (toHash256 iv)
          (List.replicate 24 0#8 ++ Simplicity.SHA256.u64ToBeBytes weight.bv ++ toBytesList right) ⦄ :=
  WP.exists_imp_spec (compress_weight_then_32_bytes_refines iv weight right)

theorem compress_weight_then_32_refines (iv : Array Std.U32 8#usize)
    (weight : Std.U64) (right : Array Std.U8 32#usize) (r : Simplicity.Hash256)
    (hr : toBytesList right = r.toBytes) :
    ∃ out, sha256.compress_weight_then_32 iv weight right = ok out ∧
      toHash256 out = Simplicity.SHA256.compressWeightThen32 (toHash256 iv) weight.bv r := by
  obtain ⟨out, hout, hres⟩ := compress_weight_then_32_bytes_refines iv weight right
  refine ⟨out, hout, ?_⟩
  rw [hres, hr, Simplicity.SHA256.compressWeightThen32_eq_compressBytes]

/-! ### Streaming SHA-256 and BIP-340 tag midstates -/

open Simplicity.SHA256

private abbrev absorb (s : Simplicity.Hash256) (bs : List (BitVec 8)) :=
  compressWords s (bytesToWords bs)

private theorem absorb_block (s : Simplicity.Hash256) (b rest : List (BitVec 8))
    (hb : b.length = 64) :
    absorb s (b ++ rest) = absorb (compressBytes s b) rest := by
  have hwords (xs : List (BitVec 8)) (h : xs.length % 4 = 0) :
      bytesToWords (xs ++ rest) = bytesToWords xs ++ bytesToWords rest := by
    induction xs using bytesToWords.induct with
    | case1 _ _ _ _ _ ih =>
      simp only [List.length_cons] at h
      simp only [List.cons_append, bytesToWords, ih (by omega)]
    | case2 xs hn =>
      match xs with
      | [] => rfl
      | [_] | [_, _] | [_, _, _] => simp at h
      | _ :: _ :: _ :: _ :: _ => exact absurd rfl (hn _ _ _ _ _)
  unfold absorb compressBytes
  rw [hwords b (by omega)]
  have h : (bytesToWords b).length = 16 := by rw [bytesToWords_length, hb]
  generalize bytesToWords b = ws at h ⊢
  iterate 16
    rw [List.length_eq_succ_iff] at h
    obtain ⟨_, _, rfl, h⟩ := h
  rw [List.length_eq_zero_iff.mp h]
  rfl

private theorem fill_byte (xs : List (BitVec 8)) (x : BitVec 8) (h : xs.length < 64) :
    (xs ++ List.replicate (64 - xs.length) 0#8).set xs.length x =
      (xs ++ [x]) ++ List.replicate (63 - xs.length) 0#8 := by
  rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self,
      show 64 - xs.length = (63 - xs.length) + 1 by omega, List.replicate_succ]
  simp

/-- The uncompressed suffix occupies the front of the zeroed block. Absorbing any
continuation from this state is equivalent to starting from the IV. -/
private def Buffered (msg : List (BitVec 8)) (off : Nat)
    (s : Array Std.U32 8#usize) (b : Array Std.U8 64#usize) : Prop :=
  ∃ tail : List (BitVec 8), tail.length = off % 64 ∧
    toBytesList b = tail ++ List.replicate (64 - tail.length) 0#8 ∧
    ∀ rest, absorb iv (msg.take off ++ rest) = absorb (toHash256 s) (tail ++ rest)

private theorem hash_loop (msg : Slice Std.U8) :
    sha256.hash_bytes_loop msg (Slice.len msg) sha256.IV 0#usize (Array.repeat 64#usize 0#u8)
      ⦃ res => Buffered (msg.val.map (·.bv)) msg.length res.1 res.2 ⦄ := by
  unfold sha256.hash_bytes_loop
  apply loop.spec_decr_nat
    (measure := fun (_, i, _) => msg.length - i.val)
    (inv := fun (s, i, b) => i.val ≤ msg.length ∧ Buffered (msg.val.map (·.bv)) i.val s b)
  · rintro ⟨s, i, b⟩ ⟨hi, hb⟩
    unfold sha256.hash_bytes_loop.body
    by_cases h : i < Slice.len msg
    · simp only [h, ↓reduceIte]
      have hlt : i.val < msg.length := by simpa using h
      obtain ⟨tail, ht, hb, he⟩ := hb
      unfold Array.index_mut_usize
      step as ⟨_, x, hx⟩
      step as ⟨r, hr⟩
      step as ⟨_, _, _⟩
      step as ⟨j, hj⟩
      step as ⟨rem, hrem⟩
      have hfill : toBytesList (b.set r x) =
          (tail ++ [x.bv]) ++ List.replicate (63 - tail.length) 0#8 := by
        rw [toBytesList_set, hb, hr, ← ht, fill_byte _ _ (by omega)]
      have hmore (rest : List (BitVec 8)) :
          absorb iv ((msg.val.map (·.bv)).take j.val ++ rest) =
          absorb (toHash256 s) ((tail ++ [x.bv]) ++ rest) := by
        rw [hj, List.take_succ_eq_append_getElem (by simpa using hlt), List.getElem_map,
            List.append_assoc, he, List.append_assoc, hx]
      by_cases hz : rem = 0#usize
      · simp only [hz, ↓reduceIte]
        step as ⟨s', hs'⟩
        have hzero : j.val % 64 = 0 := by rw [← hrem, hz]; rfl
        refine ⟨by omega, ⟨[], hzero.symm, by rw [toBytesList_repeat]; rfl, ?_⟩, by omega⟩
        intro rest
        rw [hmore, absorb_block _ _ _ (by simp; omega), hs', hfill,
          show 63 - tail.length = 0 by omega, List.replicate_zero, List.append_nil, List.nil_append]
      · simp only [hz, ↓reduceIte, WP.spec_ok]
        have hn : j.val % 64 ≠ 0 := fun heq => hz (UScalar.eq_of_val_eq (hrem.trans heq))
        refine ⟨by omega, ⟨tail ++ [x.bv], by simp; omega, ?_, hmore⟩, by omega⟩
        rw [hfill, List.length_append, show 64 - (tail.length + [x.bv].length) =
          63 - tail.length by simp]
    · simp only [h, ↓reduceIte, WP.spec_ok]
      have he : i.val = msg.length := le_antisymm hi (Nat.le_of_not_gt (by simpa using h))
      simpa [he] using hb
  · refine ⟨Nat.zero_le _, [], rfl, ?_, ?_⟩
    · rw [toBytesList_repeat]; rfl
    · intro rest; rw [iv_refines]; rfl

private theorem bit_length (len : Std.Usize) :
    core.num.U64.wrapping_mul (UScalar.cast .U64 len) 8#u64 =
      ok ⟨BitVec.ofNat 64 (len.val * 8)⟩ := by
  have hc : (UScalar.cast .U64 len).bv = BitVec.ofNat 64 len.val := by
    rw [UScalar.cast_bv_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, UScalar.bv_toNat]; exact (BitVec.toNat_ofNat ..).symm
  rw [BitVec.ofNat_mul, ← hc]; rfl

private theorem pad_tail (msg : List (BitVec 8)) (s : Array Std.U32 8#usize)
    (b : Array Std.U8 64#usize) (r : Std.Usize) (hr : r.val = msg.length % 64)
    (hb : Buffered msg msg.length s b) :
    (if r ≥ 56#usize then do
       let s' ← sha256.compress s (b.set r 128#u8)
       ok (s', Array.repeat 64#usize 0#u8)
     else ok (s, b.set r 128#u8)) ⦃ res =>
       hashBytes msg = absorb (toHash256 res.1)
         ((toBytesList res.2).take 56 ++ u64ToBeBytes (BitVec.ofNat 64 (msg.length * 8))) ⦄ := by
  obtain ⟨tail, ht, hb, he⟩ := hb
  simp only [List.take_length] at he
  have hfill : toBytesList (b.set r 128#u8) =
      (tail ++ [128#8]) ++ List.replicate (63 - tail.length) 0#8 := by
    rw [toBytesList_set, hb, hr, ← ht, fill_byte _ _ (by omega)]; rfl
  have hh : hashBytes msg = absorb (toHash256 s)
      ((tail ++ [128#8]) ++ List.replicate ((119 - tail.length) % 64) 0#8 ++
        u64ToBeBytes (BitVec.ofNat 64 (msg.length * 8))) := by
    simp only [hashBytes, padMessage, ht, List.append_assoc]
    exact he _
  by_cases h : r ≥ 56#usize
  · rw [if_pos h]
    step as ⟨s', hs⟩
    have hge : 56 ≤ r.val := h
    rw [hh, hs, hfill, show (119 - tail.length) % 64 = (63 - tail.length) + 56 by omega,
        List.replicate_add, ← List.append_assoc, List.append_assoc _ (List.replicate 56 _),
        absorb_block _ _ _ (by simp; omega), toBytesList_repeat, List.take_replicate]
    rfl
  · have hlt : r.val < 56 := Nat.lt_of_not_ge h
    rw [if_neg h, WP.spec_ok]
    simp only [hh, hfill, List.take_append,
      List.take_of_length_le (show (tail ++ [128#8]).length ≤ 56 by simp; omega),
      List.take_replicate, List.length_append, List.length_singleton]
    rw [show (119 - tail.length) % 64 = min (56 - (tail.length + 1)) (63 - tail.length) by omega]

/-- Index of the pending byte, including on a 32-bit target. -/
theorem block_index (len : Std.U64) :
    (do let i ← len % 64#u64; lift (UScalar.cast .Usize i))
      ⦃ r => r.val = len.val % 64 ⦄ := by
  step as ⟨i, hi⟩
  step as ⟨r, hr⟩
  rw [hr, UScalar.cast_val_mod_pow_of_inBounds_eq, hi]
  cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *] <;> omega

theorem finalize_total (s : Array Std.U32 8#usize) (b : Array Std.U8 64#usize) (len : Std.U64) :
    ∃ out, sha256.finalize s b len = ok out := by
  have h : sha256.finalize s b len ⦃ fun _ => True ⦄ := by
    unfold sha256.finalize Array.index_mut_usize
    rw [← bind_assoc]
    apply WP.spec_bind (block_index len)
    intro r hr
    step
    split <;> try step
    all_goals
      simp only [bind_tc_ok, uncurry, u64_wrap_mul]
      step as ⟨lb, _⟩
      apply WP.spec_bind (write_be64_spec 56#usize rfl _ lb)
      intro b' _
      step
  obtain ⟨_, he, _⟩ := WP.spec_imp_exists h
  exact ⟨_, he⟩

/-- SHA-256 with FIPS padding. The 64-bit bit count agrees with the specification
even when reduced modulo 2^64, so no slice-length precondition is needed. -/
theorem hash_bytes_refines (msg : Slice Std.U8) :
    ∃ out, sha256.hash_bytes msg = ok out ∧
      toBytesList out = (hashBytes (msg.val.map (·.bv))).toBytes := by
  apply WP.spec_imp_exists
  unfold sha256.hash_bytes
  rw [slice_len_ok, bind_tc_ok]
  apply WP.spec_bind (hash_loop msg)
  rintro ⟨s, b⟩ hb
  simp only [lift, bind_tc_ok]
  unfold sha256.finalize Array.index_mut_usize
  have hc : (UScalar.cast .U64 (Slice.len msg)).val = msg.length := by
    rw [UScalar.cast_val_mod_pow_greater_numBits_eq, Slice.len_val]
    cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
  simp only [bind_assoc, bind_tc_ok, uncurry]
  rw [← bind_assoc]
  apply WP.spec_bind (block_index _)
  intro r hr
  rw [hc] at hr
  step as ⟨_, _, _⟩
  have hlen : (msg.val.map (·.bv)).length = msg.length := List.length_map _
  apply WP.spec_bind (pad_tail (msg.val.map (·.bv)) s b r
    (by rw [hlen]; exact hr) (by rw [hlen]; exact hb))
  rintro ⟨s', b'⟩ hp
  rw [bit_length]
  step as ⟨lb, hbytes⟩
  apply WP.spec_bind (write_be64_spec 56#usize rfl b' lb)
  intro b'' hb''
  step as ⟨s'', hs''⟩
  step as ⟨out, hout⟩
  rw [hout, hs'', hb'', hbytes, hp, hlen]
  have h64 : ((toBytesList b').take 56 ++ u64ToBeBytes (BitVec.ofNat 64 (msg.length * 8))).length = 64 := by
    simp [u64ToBeBytes]
  rw [← List.append_nil ((toBytesList b').take 56 ++ _), absorb_block _ _ _ h64]
  rfl

/-- BIP-340 tag midstate for any byte string. -/
theorem bip340_tag_refines (tag : Slice Std.U8) :
    ∃ out, sha256.bip340_tag tag = ok out ∧
      toHash256 out = tagBytes (tag.val.map (·.bv)) := by
  obtain ⟨h, hh, he⟩ := hash_bytes_refines tag
  unfold sha256.bip340_tag
  rw [hh, bind_tc_ok, tagBytes, ← iv_refines]
  exact compress_2x32_refines _ h h _ _ he he

end SimplicityCore.Verification.Sha256
