/- Bit cursors share the Bit Machine's MSB-first byte interpretation. -/
import SimplicityCore.Spec.Codec
import SimplicityCore.Verification.Codec
import SimplicityCore.Verification.JetsCells

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common
open SimplicityCore.Verification.Jets
open Simplicity.Codec
open simplicity_core

namespace SimplicityCore.Verification.Codec

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

abbrev Bytes := Slice Std.U8

def u32 (n : Nat) : Std.U32 := ⟨BitVec.ofNat 32 n⟩
def u64 (n : Nat) : Std.U64 := ⟨BitVec.ofNat 64 n⟩

theorem val32 {n : Nat} (h : n < 2^32) : (u32 n).val = n := Nat.mod_eq_of_lt h
theorem val64 {n : Nat} (h : n < 2^64) : (u64 n).val = n := Nat.mod_eq_of_lt h

theorem eq32 {x : Std.U32} {n : Nat} (h : x.val = n) : x = u32 n := by
  subst n
  exact UScalar.eq_of_val_eq (val32 x.hBounds).symm

def reader (p : Nat) : codec.BitReader := ⟨u64 p, .None⟩
def writer (p : Nat) : codec.BitWriter := ⟨u64 p, false⟩

def Room (d : Bytes) (p n : Nat) := p + n ≤ 8 * d.length ∧ p + n < 2^64

structure Reads (d : Bytes) (p : Nat) (bs : List Bool) : Prop where
  room : Room d p bs.length
  bits : ∀ j (h : j < bs.length), bitAt d (p+j) = bs[j]

structure Writes (d : Bytes) (p : Nat) (bs : List Bool) (out : Bytes) : Prop where
  len : out.length = d.length
  reads : Reads out p bs
  frame : ∀ q, q < p ∨ p + bs.length ≤ q → bitAt out q = bitAt d q

variable {d e f : Bytes} {p n : Nat} {xs ys : List Bool}

theorem Reads.split (h : Reads d p (xs ++ ys)) :
    Reads d p xs ∧ Reads d (p + xs.length) ys := by
  obtain ⟨⟨ha,hb⟩, h⟩ := h
  rw [List.length_append] at ha hb
  refine ⟨⟨⟨by omega, by omega⟩, fun j hj => ?_⟩, ⟨⟨by omega, by omega⟩, fun j hj => ?_⟩⟩
  · rw [h j (by rw [List.length_append]; omega), List.getElem_append_left hj]
  · rw [Nat.add_assoc, h _ (by simpa using hj), List.getElem_append_right (by omega)]
    simp

theorem Writes.append (h : Writes d p xs e) (g : Writes e (p + xs.length) ys f) :
    Writes d p (xs ++ ys) f := by
  obtain ⟨⟨ha,hb⟩, hbits⟩ := g.reads
  refine ⟨g.len.trans h.len, ⟨by simp only [Room, List.length_append, ← Nat.add_assoc]; exact ⟨ha,hb⟩,
    fun j hj => ?_⟩, fun q hq => ?_⟩
  · rw [List.length_append] at hj
    by_cases hlt : j < xs.length
    · rw [g.frame _ (by omega), h.reads.bits j hlt, List.getElem_append_left hlt]
    · rw [List.getElem_append_right (by omega), ← hbits, show p + xs.length + (j-xs.length) = p+j by omega]
  · rw [List.length_append] at hq
    rw [g.frame _ (by omega), h.frame _ (by omega)]

theorem Writes.nil (h : Room d p 0) : Writes d p [] d :=
  ⟨rfl, ⟨h, fun _ hj => by cases hj⟩, fun _ _ => rfl⟩

private def idx (p : Nat) := UScalar.cast .Usize (⟨(u64 p).bv.ushiftRight (3#u32).val⟩ : Std.U64)
def mask (p : Nat) : Std.U8 := ⟨(128#8) >>> (p % 8)⟩

theorem mask_ok (p : Nat) : codec.mask (u64 p) = ok (mask p) := by
  have h : (UScalar.cast .U32 (u64 p) &&& 7#u32).val = p % 8 := by
    rw [UScalar.val_and, UScalar.cast_val_eq]
    change (p % 2^64 % 2^32) &&& (2^3 - 1) = p % 8
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  unfold codec.mask
  simp only [lift, bind_tc_ok]
  show UScalar.shiftRight_UScalar _ _ = _
  unfold UScalar.shiftRight_UScalar UScalar.shiftRight
  simp [UScalarTy.numBits, h, mask, Nat.mod_lt _ (by decide : 0 < 8)]

private theorem address (h : Room d p (n+1)) :
    (idx p).val = p / 8 ∧
    ¬ idx p ≥ Slice.len d ∧
    UScalar.cast .U64 (idx p) = ⟨(u64 p).bv.ushiftRight (3#u32).val⟩ ∧
    u64 p ≠ core.num.U64.MAX := by
  obtain ⟨ha,hb⟩ := h
  have hp : (u64 p).val = p := val64 (by omega)
  have hdiv : (⟨(u64 p).bv.ushiftRight (3#u32).val⟩ : Std.U64).val = p / 8 := by
    change ((u64 p).bv >>> 3).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, UScalar.bv_toNat, hp]
  have hi : (idx p).val = p / 8 := by
    unfold idx
    rw [UScalar.cast_val_eq, hdiv, Nat.mod_eq_of_lt]
    have hm := d.length_ineq
    simp only [Usize.max, Usize.numBits] at hm
    change d.length ≤ 2 ^ UScalarTy.Usize.numBits - 1 at hm
    omega
  refine ⟨hi, ?_, UScalar.eq_of_val_eq ?_, fun he => ?_⟩
  · change ¬ (Slice.len d).val ≤ _
    rw [Slice.len_val, hi]; omega
  · rw [UScalar.cast_val_eq, hi, hdiv]; exact Nat.mod_eq_of_lt (by change p / 8 < 2^64; omega)
  · have : (u64 p).val = 18446744073709551615 := by rw [he]; decide
    omega

theorem dec32 {n : Nat} (h' : n + 1 < 2^32) :
    (u32 (n+1) - 1#u32) = ok (u32 n) := by
  obtain ⟨x,hx,hv⟩ := u32_sub_ok (x := u32 (n+1)) (y := 1#u32) (by rw [val32 h']; exact Nat.le_add_left _ _)
  rw [hx, eq32 (x := x) (n := n) (by rw [hv, val32 h']; rfl)]

private theorem advance (p : Nat) : core.num.U64.wrapping_add (u64 p) 1#u64 = ok (u64 (p+1)) := by
  rw [u64_wrap_add]
  congr 2
  exact (BitVec.ofNat_add p 1).symm

private theorem masked (x : Std.U8) (p : Nat) :
    (x &&& mask p != 0#u8) = x.bv.getLsbD (7 - p % 8) := by
  have h : ∀ (b : Fin 256) (k : Fin 8),
      (decide ((BitVec.ofNat 8 b.val &&& (128#8 >>> k.val)) ≠ 0#8)) =
        (BitVec.ofNat 8 b.val).getLsbD (7-k.val) := by decide +kernel
  have he := h ⟨x.val,x.hBounds⟩ ⟨p%8,by omega⟩
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne, ne_eq, u8_eq_iff]
  change (decide ((BitVec.ofNat 8 x.bv.toNat &&& (128#8 >>> (p % 8))) ≠ 0#8)) =
    (BitVec.ofNat 8 x.bv.toNat).getLsbD (7-p%8) at he
  rw [show BitVec.ofNat 8 x.bv.toNat = x.bv from BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt x.hBounds)] at he
  rw [← he]
  exact decide_eq_true_iff.symm

theorem shl32 (x s : Std.U32) (h : s.val < 32) :
    (x <<< s) = ok ⟨x.bv.shiftLeft s.val⟩ := by
  show UScalar.shiftLeft_UScalar _ _ = _
  unfold UScalar.shiftLeft_UScalar UScalar.shiftLeft
  simp [UScalarTy.numBits,h]

private theorem push_bit {v k : Nat} (hv : v < 2^32) :
    (⟨(u32 (v / 2^(k+1))).bv.shiftLeft (1#u32).val⟩ : Std.U32) |||
      UScalar.cast_fromBool .U32 (v.testBit k) = u32 (v / 2^k) := by
  have h : (UScalar.cast_fromBool .U32 (v.testBit k)).val = v / 2^k % 2 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases he : v / 2^k % 2 = 1
    · rw [decide_eq_true he, he]; rfl
    · rw [decide_eq_false he, show v / 2^k % 2 = 0 by omega]; rfl
  apply eq32
  rw [UScalar.val_or,h]
  change ((u32 (v / 2^(k+1))).bv <<< 1).toNat ||| _ = _
  rw [BitVec.toNat_shiftLeft, UScalar.bv_toNat,
    val32 (lt_of_le_of_lt (Nat.div_le_self ..) hv),
    Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.shiftLeft_eq, Nat.mul_comm]
  have hlt := lt_of_le_of_lt (Nat.div_le_self v (2^k)) hv
  change (2 * (v / 2^k / 2)) % 2^32 ||| v / 2^k % 2 = _
  rw [Nat.mod_eq_of_lt (by omega), ← Nat.two_pow_add_eq_or_of_lt (i := 1) (by omega)]
  exact Nat.div_add_mod _ _

theorem positive32 (h : n+1 < 2^32) : u32 (n+1) > 0#u32 := by
  change 0 < (u32 _).val
  rw [val32 h]; omega

private theorem read_loop {v : Nat} (hv : v < 2^32) (hn : n ≤ 32)
    (h : Reads d p (field v n)) :
    codec.BitReader.read_loop (u64 p) d (u32 n) (u32 (v / 2^n)) = ok (reader (p+n), u32 v) := by
  induction n generalizing p with
  | zero =>
    rw [Nat.pow_zero, Nat.div_one, codec.BitReader.read_loop, loop.eq_1]
    rfl
  | succ n ih =>
    obtain ⟨hroom, hbits⟩ := h
    rw [field_length] at hroom
    obtain ⟨hi,hge,hcast,hmax⟩ := address hroom
    have hb : p / 8 < d.length := by have := hroom.1; omega
    have he : (d.val[p/8]'hb).bv.getLsbD (7 - p % 8) = v.testBit n := by
      simpa only [bitAt, hb, ↓reduceDIte, Nat.add_zero, field, List.getElem_cons_zero]
        using hbits 0 (by rw [field_length]; omega)
    have ht : Reads d (p+1) (field v n) := by
      refine ⟨by rw [field_length]; unfold Room at *; constructor <;> omega, fun j hj => ?_⟩
      rw [show p+1+j = p+(j+1) by omega, hbits _ (by simpa only [field, List.length_cons,
        Nat.succ_lt_succ_iff] using hj)]
      rfl
    rw [codec.BitReader.read_loop, loop.eq_1]
    simp only [codec.BitReader.read_loop.body, positive32 (show n+1 < 2^32 by omega),
      ↓reduceIte, dec32 (show n+1 < 2^32 by omega), bind_tc_ok,
      u64_shr_ok _ 3#u32 (by decide), lift, slice_len_ok]
    change ¬ (UScalar.cast .Usize (⟨(u64 p).bv.ushiftRight (3#u32).val⟩ : Std.U64) ≥ Slice.len d) at hge
    unfold idx at hi hcast
    simp only [hge, ↓reduceIte, hcast, bne_self_eq_false, Bool.false_eq_true, hmax,
      shl32 _ 1#u32 (by decide), bind_tc_ok, slice_index_eq d hi hb, mask_ok,
      masked, he, advance, push_bit hv]
    rw [show p + (n+1) = p+1+n by omega]
    exact ih (by omega) ht

theorem read_field {v : Nat} (hn : n ≤ 32) (hv : v < 2^n)
    (h : Reads d p (field v n)) :
    codec.BitReader.read (reader p) d (u32 n) = ok (.Ok (u32 v), reader (p+n)) := by
  have hle : ¬ u32 n > 32#u32 := by
    change ¬ (u32 n).val > 32
    rw [val32 (by omega)]; omega
  have hr := read_loop (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hn)) hn h
  rw [Nat.div_eq_of_lt hv] at hr
  simp only [codec.BitReader.read, hle, ↓reduceIte, reader, bind_tc_ok]
  rw [show (0#u32) = u32 0 from rfl,hr]
  rfl

theorem bits_field {v : Nat} (hn : n ≤ 32) (hv : v < 2^n)
    (h : Reads d p (field v n)) :
    codec.BitReader.bits (reader p) d (u32 n) = ok (u32 v, reader (p+n)) := by
  rw [codec.BitReader.bits,read_field hn hv h]
  rfl

theorem and31 {x : Std.U32} (h : x.val < 32) : x &&& 31#u32 = x := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 5) h

private theorem output_bit (v : Std.U32) (n p : Nat) (hn : n < 32) :
    (if ((⟨v.bv.ushiftRight (u32 n).val⟩ : Std.U32) &&& 1#u32) = 0#u32
     then ok 0#u8 else ok (mask p)) =
      ok (if v.val.testBit n then mask p else 0#u8) := by
  have h : ((⟨v.bv.ushiftRight (u32 n).val⟩ : Std.U32) &&& 1#u32).val = v.val / 2^n % 2 := by
    rw [UScalar.val_and, val32 (by omega)]
    change (v.bv >>> n).toNat &&& (2^1-1) = _
    rw [BitVec.toNat_ushiftRight, Nat.and_two_pow_sub_one_eq_mod, UScalar.bv_toNat,
      Nat.shiftRight_eq_div_pow]
  simp only [u32_eq_iff, h, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq,
    show (0#u32).val = 0 from rfl]
  split <;> split <;> first | rfl | omega

private def update (x : Std.U8) (p : Nat) (b : Bool) :=
  x &&& ~~~mask p ||| (if b then mask p else 0#u8)

private theorem update_bit (x : Std.U8) (b : Bool) (p j : Nat) (hj : j < 8) :
    (update x p b).bv.getLsbD j =
      if j = 7 - p % 8 then b else x.bv.getLsbD j := by
  have hm : (mask p).bv.getLsbD j = decide (j = 7 - p % 8) := by
    have hh : ∀ k j : Fin 8,
        (128#8 >>> k.val).getLsbD j.val = decide (j.val = 7 - k.val) := by decide +kernel
    exact hh ⟨p%8,by omega⟩ ⟨j,hj⟩
  change ((x.bv &&& ~~~(mask p).bv) ||| (if b then mask p else 0#u8).bv).getLsbD j = _
  rw [BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, hm, hj,
    show (0#u8).bv.getLsbD j = false by simp] <;> split <;> simp_all

private theorem write_step (b : Bool) (h : Room d p (n+1)) (hi : (idx p).val = p/8)
    (hb : p/8 < d.length) :
    Writes d p [b] (d.set (idx p) (update (d.val[p/8]'hb) p b)) := by
  let e := d.set (idx p) (update (d.val[p/8]'hb) p b)
  have hl : e.length = d.length := Slice.set_length ..
  have hbit (q : Nat) : bitAt e q = if q = p then b else bitAt d q := by
    unfold bitAt
    by_cases hq : q/8 < d.length
    · rw [dif_pos (by omega), dif_pos hq]
      by_cases he : q/8 = p/8
      · have hsel : e.val[q/8]'(show q/8 < e.length by omega) = update (d.val[p/8]'hb) p b := by
          simp [e, Slice.set_val_eq, hi, he]
        rw [hsel, update_bit _ _ _ _ (by omega)]
        split <;> split <;> first | rfl | omega | (congr 2; simp [he])
      · simp [e, Slice.set_val_eq, hi, Ne.symm he, show q ≠ p by omega]
    · rw [dif_neg (by omega), dif_neg hq, if_neg (by omega)]
  refine ⟨hl, ⟨?_, fun j hj => ?_⟩, fun q hq => ?_⟩
  · change Room e p 1
    unfold Room at *; rw [hl]; constructor <;> omega
  · obtain rfl : j = 0 := by simp at hj; omega
    exact (hbit p).trans (if_pos rfl)
  · exact (hbit q).trans (if_neg (by simp at hq; omega))

private theorem put_loop (v : Std.U32) (hn : n ≤ 32) (h : Room d p n) :
    ∃ e, codec.BitWriter.put_loop (u64 p) d v (u32 n) = ok (u64 (p+n), false, e) ∧
      Writes d p (field v.val n) e := by
  induction n generalizing d p with
  | zero =>
    refine ⟨d, ?_, Writes.nil h⟩
    rw [codec.BitWriter.put_loop, loop.eq_1]
    rfl
  | succ n ih =>
    obtain ⟨hi,hge,hcast,hmax⟩ := address h
    have hb : p/8 < d.length := by have := h.1; omega
    have hw := write_step (v.val.testBit n) h hi hb
    obtain ⟨e,he,ho⟩ := ih (by omega) (p := p+1) (d := d.set (idx p) (update (d.val[p/8]'hb) p
      (v.val.testBit n))) (by unfold Room at *; rw [hw.len]; constructor <;> omega)
    refine ⟨e, ?_, hw.append ho⟩
    rw [codec.BitWriter.put_loop, loop.eq_1]
    unfold idx at hi hge hcast
    have hn' : (u32 n).val < 32 := by rw [val32 (by omega)]; omega
    simp only [codec.BitWriter.put_loop.body, positive32 (show n+1 < 2^32 by omega),
      ↓reduceIte, dec32 (show n+1 < 2^32 by omega), bind_tc_ok,
      u64_shr_ok _ 3#u32 (by decide), lift, slice_len_ok, hge, hcast, bne_self_eq_false,
      Bool.false_eq_true, hmax, mask_ok, and31 hn', u32_shr_ok v _ hn',
      output_bit v n p (by omega), slice_index_eq d hi hb, advance,
      slice_update_ok d _ _ (show _ < d.length from hi.symm ▸ hb)]
    rw [show p + (n+1) = p+1+n by omega]
    exact he

theorem put_field (v : Std.U32) (hn : n ≤ 32) (h : Room d p n) :
    ∃ e, codec.BitWriter.put (writer p) d v (u32 n) = ok (writer (p+n), e) ∧
      Writes d p (field v.val n) e := by
  obtain ⟨e,he,hw⟩ := put_loop v hn h
  have hle : ¬ u32 n > 32#u32 := by
    change ¬ (u32 n).val > 32
    rw [val32 (by omega)]; omega
  exact ⟨e, by simp only [codec.BitWriter.put, writer, Bool.false_eq_true, ↓reduceIte,
    hle, he, bind_tc_ok]; rfl, hw⟩

end SimplicityCore.Verification.Codec
