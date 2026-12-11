/- Total-correctness refinement proofs for `simplicity_core::sha256`
against the pure-kernel specification `Simplicity.SHA256`.

Every refinement theorem has the form `∃ res, f args = ok res ∧ ...`,
simultaneously establishing termination, panic-freedom, and bit-exact
equality with `Simplicity.SHA256`. -/
import SimplicityCore.Spec.SHA256
import SimplicityCore.Extraction

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace SimplicityCore.Verification.Sha256

open simplicity_core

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

@[simp] theorem toWordsList_set {n : Std.Usize} (a : Array Std.U32 n) (i : Std.Usize) (x : Std.U32) :
    toWordsList (a.set i x) = (toWordsList a).set i.val x.bv := by simp [toWordsList, List.map_set]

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

private theorem expandScheduleAux_length (n : Nat) (words : List (BitVec 32)) :
    (Simplicity.SHA256.expandScheduleAux n words).length = words.length + n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Simplicity.SHA256.expandScheduleAux, Simplicity.SHA256.scheduleStep, ih]; omega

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
      have hws_len : ws.length = t.val := by simp [ws, expandScheduleAux_length, hwords]; omega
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

end SimplicityCore.Verification.Sha256
