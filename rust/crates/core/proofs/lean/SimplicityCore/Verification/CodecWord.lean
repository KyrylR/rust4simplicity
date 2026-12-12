/- Bit cursors, Elias-like naturals, and streaming word CMRs. -/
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

section -- CodecBits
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
end

section -- CodecNatural
variable {d : Bytes} {p v n : Nat}

theorem read_bit {b : Bool} (h : Reads d p [b]) :
    codec.BitReader.bits (reader p) d 1#u32 = ok (u32 b.toNat, reader (p+1)) := by
  cases b
  · exact bits_field (n := 1) (v := 0) (by decide) (by decide) h
  · exact bits_field (n := 1) (v := 1) (by decide) (by decide) h

theorem suffix_refines {bound : Nat} (hv : v ≠ 0)
    (hl : v.log2 ≤ bound) (hb : bound ≤ 30)
    (h : Reads d p (field v v.log2)) :
    codec.suffix (reader p) d (u32 v.log2) (u32 bound) = ok (u32 v, reader (p+v.log2)) := by
  let m := v % 2^v.log2
  have hm : m < 2^v.log2 := Nat.mod_lt _ (by positivity)
  have hp : 2^v.log2 ≤ 2^30 := Nat.pow_le_pow_right (by decide) (by omega)
  have he : field m v.log2 = field v v.log2 := by
    suffices ∀ k, k ≤ v.log2 → field m k = field v k from this _ (Nat.le_refl _)
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih => rw [field,field,ih (by omega),show m.testBit k = v.testBit k by
        simp [m,Nat.testBit_mod_two_pow,show k < v.log2 by omega]]
  have hr := bits_field (d := d) (p := p) (by omega) hm (by rwa [he])
  have hs : (u32 v.log2).val = v.log2 := val32 (by omega)
  have hle : ¬ u32 v.log2 > u32 bound := by
    change ¬ (u32 _).val > (u32 _).val
    rw [hs,val32 (by omega)]; omega
  simp only [codec.suffix, hle, ↓reduceIte, lift, bind_tc_ok,
    and31 (show (u32 v.log2).val < 32 by omega),
    shl32 _ (u32 v.log2) (by omega), hr, hs]
  refine congrArg (fun x => ok (x, reader (p+v.log2))) ?_
  apply eq32
  rw [UScalar.val_or,val32 (by omega)]
  change (1#32 <<< v.log2).toNat ||| m = _
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  change 1 * 2^v.log2 % 2^32 ||| m = _
  rw [Nat.one_mul, Nat.mod_eq_of_lt (by omega), ← Nat.mul_one (2^v.log2),
    ← Nat.two_pow_add_eq_or_of_lt hm, Nat.mul_one]
  exact highBit v hv

abbrev Next := Std.U32 → codec.BitReader → RustM (Std.U32 × codec.BitReader)

/-- Factor the unrolled length ladder through a continuation for the
remaining suffixes. No assumption on the bits following the field. -/
def ladder (d : Bytes) : List Nat → codec.BitReader → Next → RustM (Std.U32 × codec.BitReader)
  | [], r, k => do
    let p ← codec.BitReader.bits r d 1#u32
    if p.1 != 0#u32 then
      let r ← codec.BitReader.fail p.2 .Range
      ok (0#u32, r)
    else k 1#u32 p.2
  | limit :: more, r, k => do
    let p ← codec.BitReader.bits r d 1#u32
    if p.1 != 0#u32 then
      ladder d more p.2 fun n r => do
        let z ← codec.suffix r d n (u32 limit)
        k z.1 z.2
    else k 1#u32 p.2

theorem ladder_eq (r : codec.BitReader) :
    codec.natural r d = ladder d [30,15,3,1] r (fun v r => ok (v,r)) := by
  have he (x : RustM (Std.U32 × codec.BitReader)) :
      (do let p ← x; ok (p.1,p.2)) = x := by cases x <;> rfl
  simp only [codec.natural, ladder, bne_iff_ne, ite_not, he]
  rfl

private def Parses (limits : List Nat) (v : Nat) :=
  ∀ (d p) (k : Next), Reads d p (encodeLevels limits.length v) →
    ladder d limits (reader p) k = k (u32 v) (reader (p+(encodeLevels limits.length v).length))

private theorem parses_one (limits : List Nat) : Parses limits 1 := by
  intro d p k h
  cases limits <;> change Reads d p [false] at h <;>
    rw [ladder, read_bit h, bind_tc_ok] <;> rfl

private theorem parses_rung {limits : List Nat} {bound : Nat} (hb : bound ≤ 30)
    (ih : ∀ v, 1 ≤ v → v ≤ bound → Parses limits v) :
    ∀ v, 1 ≤ v → v ≤ 2^(bound+1)-1 → Parses (bound :: limits) v := by
  intro v hv hu
  by_cases he : v = 1
  · subst v; exact parses_one _
  have hl : 1 ≤ v.log2 := (Nat.le_log2 (by omega)).2 (by omega)
  have hh : v.log2 ≤ bound := Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).2 (by omega))
  intro d p k h
  rw [List.length_cons,encodeLevels,if_neg (by omega),← @List.singleton_append Bool true] at h ⊢
  obtain ⟨h1,hrest⟩ := h.split
  obtain ⟨h2,h3⟩ := hrest.split
  rw [ladder, read_bit h1, bind_tc_ok]
  let next : Next := fun n r => do
    let (w,r) ← codec.suffix r d n (u32 bound)
    k w r
  change ladder d limits (reader (p+[true].length)) next = _
  rw [ih _ hl hh _ _ next h2]
  unfold next
  rw [suffix_refines (by omega) hh hb h3, bind_tc_ok]
  simp only [List.length_append, field_length, Nat.add_assoc]
  rfl

theorem natural_refines (hv : 1 ≤ v) (hu : v ≤ 2^31 - 1) (h : Reads d p (encodeNatural v)) :
    codec.natural (reader p) d = ok (u32 v, reader (p+(encodeNatural v).length)) := by
  have hp : Parses [30,15,3,1] v := by
    apply parses_rung (bound := 30) (by decide) _ v hv hu
    intro a ha h'
    apply parses_rung (bound := 15) (by decide) _ a ha (by omega)
    apply parses_rung (bound := 3) (by decide)
    apply parses_rung (bound := 1) (by decide)
    intro b hb hb'
    obtain rfl : b = 1 := by omega
    exact parses_one _
  rw [ladder_eq]
  exact hp _ _ _ h

theorem decode_natural_refines (hv : 1 ≤ v) (hu : v ≤ 2^31 - 1) (h : Reads d p (encodeNatural v)) :
    codec.decode_natural (reader p) d =
      ok (.Ok (u32 v), reader (p+(encodeNatural v).length)) := by
  rw [codec.decode_natural, natural_refines hv hu h]
  rfl

theorem shr32 {x : Std.U32} {k : Std.U32} (h : k.val < 32) :
    (x >>> k) = ok (u32 (x.val >>> k.val)) := by
  rw [u32_shr_ok x k h, eq32 (x := ⟨x.bv.ushiftRight k.val⟩) (n := x.val >>> k.val)
    (BitVec.toNat_ushiftRight ..)]

theorem add32 (x y : Std.U32) :
    core.num.U32.wrapping_add x y = ok (u32 (x.val+y.val)) := by
  rw [u32_wrap_add]
  exact congrArg ok (UScalar.eq_of_val_eq (BitVec.toNat_add ..))

theorem inc32 (x : Std.U32) : core.num.U32.wrapping_add x 1#u32 = ok (u32 (x.val+1)) :=
  add32 x 1#u32

theorem sub32 {x y : Std.U32} (h : y.val ≤ x.val) :
    core.num.U32.wrapping_sub x y = ok (u32 (x.val-y.val)) := by
  rw [u32_wrap_sub]
  congr 1
  apply eq32
  change (x.bv-y.bv).toNat = _
  rw [BitVec.toNat_sub, UScalar.bv_toNat, UScalar.bv_toNat]
  have h' : x.val < 2^32 := x.hBounds
  change (2^32 - _ + _) % 2^32 = _
  omega

private theorem log_loop (x : Std.U32) (hl : n ≤ 31) (hb : x.val.log2 ≤ n) :
    codec.log2_loop x (u32 n) = ok (u32 (n - x.val.log2)) := by
  induction n generalizing x with
  | zero =>
    rw [codec.log2_loop, loop.eq_1,Nat.zero_sub]
    rfl
  | succ n ih =>
    rw [codec.log2_loop, loop.eq_1]
    have hlt : n+1 < 2^32 := by omega
    rw [Nat.log2_def] at hb ⊢
    by_cases he : x < 2#u32
    · have hn : ¬2 ≤ x.val := Nat.not_le.mpr he
      simp only [codec.log2_loop.body, positive32 hlt, he, hn, ↓reduceIte, Nat.sub_zero]
    · have hn : 2 ≤ x.val := Nat.le_of_not_lt he
      have hd : (⟨x.bv.ushiftRight (1#u32).val⟩ : Std.U32).val = x.val / 2 :=
        by change (x.bv >>> 1).toNat = _; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
      rw [if_pos hn] at hb ⊢
      simp only [codec.log2_loop.body, positive32 hlt, he, ↓reduceIte, u32_shr_ok _ 1#u32 (by decide),
        dec32 hlt, bind_tc_ok, Nat.succ_sub_succ_eq_sub]
      have h := ih (⟨x.bv.ushiftRight (1#u32).val⟩ : Std.U32) (by omega) (by rw [hd]; omega)
      rw [hd] at h
      exact h

theorem log2_refines (x : Std.U32) : codec.log2 x = ok (u32 x.val.log2) := by
  have h : x.val.log2 ≤ 31 := by
    by_cases he : x.val = 0
    · rw [he]; decide
    exact Nat.le_of_lt_succ ((Nat.log2_lt he).2 x.hBounds)
  have he : (u32 (31 - x.val.log2)).val = 31 - x.val.log2 := val32 (by omega)
  rw [codec.log2,show 31#u32 = u32 31 from rfl, log_loop x (by decide) h, bind_tc_ok,
      sub32 (by rw [he,val32 (by decide)]; omega), he, val32 (by decide), Nat.sub_sub_self h]

abbrev Put := codec.BitWriter → Bytes → RustM (codec.BitWriter × Bytes)

def Emits (bs : List Bool) (m : Put) : Prop :=
  ∀ d p, Room d p bs.length →
    ∃ e, m (writer p) d = ok (writer (p+bs.length), e) ∧ Writes d p bs e

theorem Emits.seq {xs ys : List Bool} {f g : Put} (h : Emits xs f) (h' : Emits ys g) :
    Emits (xs ++ ys) (fun w d => do
      let (w,d) ← f w d
      g w d) := by
  intro d p room
  rw [List.length_append] at room
  unfold Room at room
  obtain ⟨e,he,we⟩ := h d p ⟨by omega, by omega⟩
  obtain ⟨out,ho,wo⟩ := h' e (p+xs.length) (by unfold Room; rw [we.len]; constructor <;> omega)
  refine ⟨out, ?_, we.append wo⟩
  dsimp only
  rw [he, bind_tc_ok, List.length_append, ← Nat.add_assoc]
  exact ho

theorem emit_nil : Emits [] (fun w d => ok (w,d)) :=
  fun d _ h => ⟨d,rfl,Writes.nil h⟩

theorem emit_field (v : Std.U32) (hn : n ≤ 32) :
    Emits (field v.val n) (fun w d => codec.BitWriter.put w d v (u32 n)) := by
  intro d p
  rw [field_length]
  exact put_field v hn

theorem emit_bit (b : Bool) : Emits [b] (fun w d => codec.BitWriter.put w d (u32 b.toNat) 1#u32) := by
  cases b
  · exact emit_field 0#u32 (n := 1) (by decide)
  · exact emit_field 1#u32 (n := 1) (by decide)

private def flag (n : Nat) := if n = 0 then [] else [true]

private theorem emit_flag (hn : n ≤ 31) :
    Emits (flag n) (fun w d => if u32 n != 0#u32 then codec.BitWriter.put w d 1#u32 1#u32
      else ok (w,d)) := by
  have he : u32 n = 0#u32 ↔ n = 0 := by rw [u32_eq_iff,val32 (by omega)]; rfl
  simp only [flag,bne_iff_ne, ne_eq,he]
  by_cases h : n = 0
  · simp only [h,not_true_eq_false,↓reduceIte]; exact emit_nil
  · simp only [h,not_false_eq_true,↓reduceIte]; exact emit_bit true

private theorem unroll (k v : Nat) :
    encodeLevels (k+1) v = flag v.log2 ++ encodeLevels k v.log2 ++ field v v.log2 := by
  rw [encodeLevels,flag]
  split
  · have he : v.log2 = 0 := by rw [Nat.log2_def,if_neg (by omega)]
    rw [he]
    cases k <;> rfl
  · have he : 1 ≤ v.log2 := (Nat.le_log2 (by omega)).2 (by omega)
    rw [if_neg (by omega)]
    rfl

theorem emit_nat_refines (x : Std.U32) :
    Emits (encodeNatural x.val) (fun w d => codec.emit_nat w d x) := by
  have small (z : Std.U32) : z.val.log2 ≤ 31 := by
    by_cases he : z.val = 0
    · rw [he]; decide
    exact Nat.le_of_lt_succ ((Nat.log2_lt he).2 z.hBounds)
  let a := x.val.log2
  let b := a.log2
  let c := b.log2
  let t := c.log2
  have ha : a ≤ 31 := small x
  have hb : b ≤ 31 := (Nat.log2_le_self _).trans ha
  have hc : c ≤ 31 := (Nat.log2_le_self _).trans hb
  have ht : t ≤ 31 := (Nat.log2_le_self _).trans hc
  have ea : (u32 a).val = a := val32 (by omega)
  have eb : (u32 b).val = b := val32 (by omega)
  have ec : (u32 c).val = c := val32 (by omega)
  have h := (emit_flag ha).seq ((emit_flag hb).seq ((emit_flag hc).seq ((emit_flag ht).seq
    ((emit_bit false).seq ((emit_field (u32 c) (n := t) (by omega)).seq
    ((emit_field (u32 b) (n := c) (by omega)).seq ((emit_field (u32 a) (n := b) (by omega)).seq
    (emit_field x (n := a) (by omega)))))))))
  simp only [ea, eb, ec] at h
  simp only [codec.emit_nat, log2_refines, bind_tc_ok, show (u32 x.val.log2).val = a from ea,
    show (u32 a.log2).val = b from eb, show (u32 b.log2).val = c from ec,
    encodeNatural, unroll, List.append_assoc]
  exact h

theorem encode_natural_refines (x : Std.U32) (hv : 1 ≤ x.val) (hu : x.val ≤ 2^31 - 1)
    (room : Room d p (encodeNatural x.val).length) :
    ∃ out, codec.encode_natural (writer p) d x =
      ok (.Ok (), writer (p+(encodeNatural x.val).length), out) ∧
      Writes d p (encodeNatural x.val) out := by
  have h0 : x ≠ 0#u32 := fun e => (by rw [e] at hv; contradiction)
  have hmax : ¬ x > 2147483647#u32 := Nat.not_lt.mpr hu
  obtain ⟨e,he,hw⟩ := emit_nat_refines x d p room
  refine ⟨e, ?_, hw⟩
  dsimp only at he
  rw [codec.encode_natural, if_neg h0,if_neg hmax,he]
  rfl

theorem natural_roundtrip (x : Std.U32) (hv : 1 ≤ x.val) (hu : x.val ≤ 2^31 - 1)
    (room : Room d p (encodeNatural x.val).length) :
    ∃ out q, codec.encode_natural (writer p) d x = ok (.Ok (), writer q, out) ∧
      codec.decode_natural (reader p) out = ok (.Ok x, reader q) := by
  obtain ⟨out,he,hw⟩ := encode_natural_refines x hv hu room
  refine ⟨out,_,he,?_⟩
  rw [decode_natural_refines hv hu hw.reads, ← eq32 (x := x) rfl]
end

section -- CodecWord
open SimplicityCore.Verification.Merkle
open SimplicityCore.Verification.Sha256
open Simplicity (Hash256 Ty)
open Simplicity.Merkle

theorem fits_iff {n : Std.Usize} {p : Std.U64} :
    codec.fits n p = ok true ↔ p.val ≤ 8 * n.val := by
  have hn : (UScalar.cast .U64 n).val = n.val := by
    apply UScalar.cast_val_mod_pow_of_inBounds_eq
    have hm : n.val < Usize.max+1 := by have := n.hBounds; simp only [Usize.max, Usize.numBits]; omega
    rcases Usize.bounds_eq with he | he <;> rw [he] at hm
    · rw [u32_max_eq] at hm; change n.val < 2^64; omega
    · rw [U64.max_eq] at hm; exact hm
  have he : (⟨p.bv.ushiftRight (3#u32).val⟩ : Std.U64).val = p.val / 8 := by
    change (p.bv >>> 3).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl
  simp only [codec.fits, u64_shr_ok _ 3#u32 (by decide), lift, bind_tc_ok]
  have hv {x y : Std.U64} : x = y ↔ x.val = y.val :=
    ⟨congrArg UScalar.val,UScalar.eq_of_val_eq⟩
  have hz : p &&& 7#u64 = 0#u64 ↔ p.val % 8 = 0 := by
    rw [hv,UScalar.val_and]
    change p.val &&& (2^3-1) = 0 ↔ _
    rw [Nat.and_two_pow_sub_one_eq_mod]
  split_ifs with h h'
  · rw [UScalar.lt_equiv,he,hn] at h; exact iff_of_true rfl (by omega)
  · rw [hv,he,hn] at h'
    rw [ok.injEq,decide_eq_true_eq,hz]; omega
  · rw [UScalar.lt_equiv,he,hn] at h
    rw [hv,he,hn] at h'
    exact iff_of_false (by intro h; cases h) (by omega)

theorem fits_ok {n : Std.Usize} {p : Std.U64} (h : p.val ≤ 8 * n.val) :
    codec.fits n p = ok true := fits_iff.mpr h

theorem reserve_ok {d : Bytes} {p : Nat} {w : Std.U32} (h : Room d p w.val) :
    codec.BitReader.reserve (reader p) w d = ok (true,reader p) := by
  obtain ⟨ha,hb⟩ := h
  have he : (⟨(u64 p).bv + (UScalar.cast .U64 w).bv⟩ : Std.U64).val = p+w.val := by
    change ((u64 p).bv + (UScalar.cast .U64 w).bv).toNat = _
    rw [BitVec.toNat_add,UScalar.bv_toNat,UScalar.bv_toNat,U32.cast_U64_val_eq,val64 (by omega)]
    exact Nat.mod_eq_of_lt hb
  have hle : ¬ (⟨(u64 p).bv + (UScalar.cast .U64 w).bv⟩ : Std.U64) < u64 p := by
    rw [UScalar.lt_equiv,he,val64 (by omega)]; omega
  simp only [codec.BitReader.reserve,reader,lift,bind_tc_ok,u64_wrap_add,hle,↓reduceIte,
    slice_len_ok,fits_ok (n := Slice.len d) (p := ⟨(u64 p).bv + (UScalar.cast .U64 w).bv⟩)
      (by rw [he,Slice.len_val]; exact ha)]

abbrev Digest := Array Std.U8 32#usize
private abbrev Tree := Array Digest 32#usize

private def slot (t : Tree) (k : Nat) : Hash256 :=
  bytesToHash256 (t.val[k]?.getD (Array.repeat 32#usize 0#u8))

/-- Insert a subtree of height k at index i. An odd index consumes
its left sibling and carries the new parent to the next level. -/
private inductive Insert (t : Tree) : Nat → Nat → Hash256 → Tree → Prop where
  | stop {k i h out} : i % 2 = 0 → slot out k = h →
      (∀ j, k < j → slot out j = slot t j) → Insert t k i h out
  | merge {k i h out} : i % 2 ≠ 0 →
      Insert t (k+1) (i/2) (cmrPair (slot t k) h) out → Insert t k i h out

private theorem Insert.congr {k i h out t u} (a : Insert t k i h out)
    (eq : ∀ j, k ≤ j → slot u j = slot t j) : Insert u k i h out := by
  induction a with
  | stop hi he h => exact .stop hi he (fun j hj => (h j hj).trans (eq j (by omega)).symm)
  | merge hi _ ih =>
    apply Insert.merge hi
    rw [eq _ (Nat.le_refl _)]
    exact ih (fun j hj => eq j (by omega))

private theorem combine {k i l r t u out} (a : Insert t k (2*i) l u)
    (b : Insert u k (2*i+1) r out) : Insert t (k+1) i (cmrPair l r) out := by
  cases a with
  | merge => omega
  | stop _ he hp =>
    cases b with
    | stop => omega
    | merge _ hb =>
      rw [show (2*i+1)/2 = i by omega, he] at hb
      exact hb.congr (fun j hj => (hp j hj).symm)

private def ix (k : Nat) := UScalar.cast .Usize (u32 k)

private theorem ix_val {k : Nat} (hk : k < 32) : (ix k).val = k := by
  rw [ix, U32.cast_Usize_val_eq, val32 (by omega)]

private theorem get_slot (t : Tree) {k : Nat} (hk : k < 32) :
    ∃ a, Array.index_usize t (ix k) = ok a ∧ bytesToHash256 a = slot t k := by
  have hi : (ix k).val < (32#usize).val := by rw [ix_val hk]; exact hk
  rw [array_index_eq _ _ hi,slot,List.getElem?_eq_getElem (by rw [t.property]; exact hk)]
  simp only [ix_val hk,Option.getD_some]
  exact ⟨_,rfl,rfl⟩

private theorem set_slot (t : Tree) {k : Nat} (hk : k < 32) (a : Digest) :
    slot (t.set (ix k) a) k = bytesToHash256 a ∧
    ∀ j, k < j → slot (t.set (ix k) a) j = slot t j := by
  have ht : k < t.val.length := by rw [t.property]; exact hk
  simp only [slot,Array.set_val_eq,ix_val hk,List.getElem?_set]
  constructor
  · simp only [↓reduceIte, ht, Option.getD_some]
  · intro j hj; rw [if_neg (Nat.ne_of_lt hj)]

private def carry (t : Tree) (left : Nat) (i : Std.U32) (h : Digest) :=
  codec.word_cmr_loop0_loop0 t i h (u32 left)

private theorem carry_spec (t : Tree) (left : Nat) (i : Std.U32) (h : Digest)
    (hl : left ≤ 31) (hs : i.val < 2^left) :
    ∃ a j, carry t left i h = ok (a,u32 (31-j)) ∧ j < 32 ∧
      Insert t (31-left) i.val (bytesToHash256 h) (t.set (ix j) a) := by
  induction left generalizing i h with
  | zero =>
    have he : i.val = 0 := by omega
    have hw := set_slot t (k := 31) (by decide) h
    refine ⟨h,31,?_,by decide,.stop (by omega) hw.1 hw.2⟩
    rw [carry,codec.word_cmr_loop0_loop0,loop.eq_1]
    rfl
  | succ left ih =>
    have hb : left+1 < 2^32 := by omega
    have hk : 31-(left+1) < 32 := by omega
    have hv : (i &&& 1#u32).val = i.val % 2 := by
      rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 1
    rw [carry, codec.word_cmr_loop0_loop0,loop.eq_1]
    simp only [codec.word_cmr_loop0_loop0.body.eq_def t i h (u32 (left+1)),
      positive32 hb,↓reduceIte,lift,bind_tc_ok]
    split_ifs with he
    · have hw := set_slot t hk h
      refine ⟨h,_,?_,hk,.stop ?_ hw.1 hw.2⟩
      · rw [Nat.sub_sub_self hl]
      · rw [← hv,he]; rfl
    · have hx : i.val % 2 ≠ 0 := fun e => he (UScalar.eq_of_val_eq (hv.trans e))
      have hlev : core.num.U32.wrapping_sub 30#u32 (u32 left) = ok (u32 (31-(left+1))) := by
        have hv' := val32 (n := left) (by omega)
        rw [sub32 (by rw [hv']; change left ≤ 30; omega),hv',
          show (30#u32).val-left = 31-(left+1) by change 30-left = _; omega]
      have hj : ix (31-(left+1)) < 32#usize := by
        rw [UScalar.lt_equiv,ix_val hk]; exact hk
      obtain ⟨b,hget,heq⟩ := get_slot t hk
      obtain ⟨c,hc,hc'⟩ := cmr_pair_refines b h
      have hi' : (u32 (i.val >>> (1#u32).val)).val = i.val / 2 :=
        val32 (lt_of_le_of_lt (Nat.div_le_self i.val 2) i.hBounds)
      rw [Nat.pow_succ] at hs
      obtain ⟨a,j,ha,hj',ha'⟩ := ih (u32 (i.val >>> (1#u32).val)) c (by omega)
        (by rw [hi']; omega)
      rw [hi',bytesToHash256_of_toBytesList hc',heq,show 31-left = 31-(left+1)+1 by omega] at ha'
      refine ⟨a,j,?_,hj',.merge hx ha'⟩
      unfold ix at hget hj
      simp only [dec32 hb,bind_tc_ok,hlev,hj,↓reduceIte,hget,hc,shr32 (k := 1#u32) (by decide)]
      exact ha

private def run (d : Bytes) (off width : Nat) (z o : Digest) (t : Tree) (b : Nat) :=
  codec.word_cmr_loop0 d (u32 width) (reader (off+b)) z o t (u32 (width-b))

variable {d : Bytes} {off width : Nat} {z o : Digest}

private theorem run_bit (t : Tree) {b : Nat} (hb : b < width) (hw : width ≤ 2^31)
    {bit : Bool} (hr : Reads d (off+b) [bit]) :
    ∃ out, run d off width z o t b = run d off width z o out (b+1) ∧
      Insert t 0 b (bytesToHash256 (if bit then o else z)) out := by
  let a := if bit then o else z
  have hv : (u32 b).val = b := val32 (by omega)
  obtain ⟨v,j,hc,hj,ho⟩ := carry_spec t 31 (u32 b) a (by decide) (by rw [hv]; omega)
  rw [hv] at ho
  refine ⟨t.set (ix j) v, ?_, ho⟩
  let left := width-(b+1)
  have hl : width-b = left+1 := by unfold left; omega
  have hsmall : left+1 < 2^32 := by omega
  have hsub : core.num.U32.wrapping_sub (u32 width) (u32 (left+1)) = ok (u32 b) := by
    rw [sub32 (by rw [val32 hsmall,val32 (by omega)]; omega),val32 hsmall,
      val32 (by omega),show width-(left+1) = b by omega]
  have hix : core.num.U32.wrapping_sub 31#u32 (u32 (31-j)) = ok (u32 j) := by
    rw [sub32 (by rw [val32 (by omega)]; change 31-j ≤ 31; omega),
        val32 (by omega),show (31#u32).val = 31 from rfl,Nat.sub_sub_self (by omega)]
  have hsel : (if u32 bit.toNat = 0#u32 then ok z else ok o) = ok a := by cases bit <;> rfl
  have hlt : ix j < 32#usize := by rw [UScalar.lt_equiv,ix_val hj]; exact hj
  have ht := array_update_eq t _ v hlt
  unfold ix at hlt ht
  unfold carry at hc
  rw [show u32 31 = 31#u32 from rfl] at hc
  rw [run,hl,codec.word_cmr_loop0,loop.eq_1]
  simp only [codec.word_cmr_loop0.body.eq_def _ _ _ _ _ t (u32 (left+1)),positive32 hsmall,
    ↓reduceIte,hsub,bind_tc_ok,dec32 hsmall,read_bit hr,Std.uncurry,hsel,hc,hix,lift,hlt,ht,
    Nat.add_assoc]
  rfl

/-- Consume any aligned dyadic block. Its left half stops at the free
slot just below this height and its right half carries through it. -/
private theorem run_block (room : Room d off width) (hw : width ≤ 2^31)
    (hz : bytesToHash256 z = cmrInjl cmrUnit) (ho : bytesToHash256 o = cmrInjr cmrUnit)
    (k i : Nat) (w : BitVec (2^k)) (t : Tree)
    (hb : i*2^k + 2^k ≤ width)
    (hr : ∀ j, j < 2^k → bitAt d (off+i*2^k+j) = w.getLsbD (2^k-1-j)) :
    ∃ out, run d off width z o t (i*2^k) = run d off width z o out (i*2^k+2^k) ∧
      Insert t k i (scribeWordCmr k w) out := by
  induction k generalizing i t with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at hb hr ⊢
    have hr' : Reads d (off+i) [w.getLsbD 0] := by
      refine ⟨?_,fun j hj => ?_⟩
      · change Room d (off+i) 1; unfold Room at *; constructor <;> omega
      · obtain rfl : j = 0 := by simp at hj; omega
        exact hr 0 (by decide)
    obtain ⟨out,he,hi⟩ := run_bit (z := z) (o := o) t hb hw hr'
    refine ⟨out,he,?_⟩
    rw [scribeWordCmr]
    split_ifs at hi ⊢ <;> first | (rw [ho] at hi; exact hi) | (rw [hz] at hi; exact hi)
  | succ k ih =>
    have hp : i*2^(k+1) = 2*i*2^k := by rw [Nat.pow_succ]; ring
    have hq : (2*i+1)*2^k = i*2^(k+1) + 2^k := by rw [hp,Nat.add_mul,Nat.one_mul]
    have hw' : 2^(k+1) = 2^k + 2^k := by rw [Nat.pow_succ,Nat.mul_two]
    obtain ⟨u,h1,a⟩ := ih (2*i) (w.extractLsb' (2^k) (2^k)) t (by
      rw [←hp]
      exact le_trans (Nat.add_le_add_left (by rw [hw']; exact Nat.le_add_right _ _) _) hb) (by
      intro j hj
      rw [← hp,hr _ (by rw [hw']; omega),BitVec.getLsbD_extractLsb',decide_eq_true (by omega),Bool.true_and]
      congr 1; rw [hw']; omega)
    obtain ⟨out,h2,b⟩ := ih (2*i+1) (w.extractLsb' 0 (2^k)) u (by
      rw [hq, Nat.add_assoc, ← hw']; exact hb) (by
      intro j hj
      rw [hq,show off+(i*2^(k+1)+2^k)+j = off+i*2^(k+1)+(2^k+j) by omega,
        hr _ (by rw [hw']; omega),BitVec.getLsbD_extractLsb',decide_eq_true (by omega),Bool.true_and]
      congr 1; rw [hw']; omega)
    refine ⟨out,?_,combine a b⟩
    rw [← hp] at h1
    rw [hq,show i*2^(k+1)+2^k+2^k = i*2^(k+1)+2^(k+1) by rw [Nat.add_assoc, ← hw']] at h2
    exact h1.trans h2

private theorem word_type (n k : Nat) (a : Digest) (ht : bytesToHash256 a = typeRoot (.word k))
    (hn : n < 32) :
    ∃ out, codec.word_cmr_loop1 a (u32 n) = ok out ∧
      bytesToHash256 out = typeRoot (.word (k+n)) := by
  induction n generalizing k a with
  | zero =>
    refine ⟨a,?_,ht⟩
    rw [codec.word_cmr_loop1,loop.eq_1]; rfl
  | succ n ih =>
    obtain ⟨b,hb,hb'⟩ := tmr_prod_refines a a
    have he : bytesToHash256 b = typeRoot (.word (k+1)) := by
      rw [bytesToHash256_of_toBytesList hb',ht,Ty.word,typeRoot]
    obtain ⟨out,ho,hs⟩ := ih (k+1) b he (by omega)
    refine ⟨out,?_,by rw [hs,show k+1+n = k+(n+1) by omega]⟩
    rw [codec.word_cmr_loop1,loop.eq_1]
    have h : n+1 < 2^32 := by omega
    simp only [codec.word_cmr_loop1.body.eq_def a (u32 (n+1)),positive32 h,↓reduceIte,
      dec32 h,bind_tc_ok,hb]
    exact ho

private theorem stream_word {k : Nat} (w : BitVec (2^k)) (t : Tree)
    (hk : k < 32) (room : Room d off (2^k))
    (hz : bytesToHash256 z = cmrInjl cmrUnit) (ho : bytesToHash256 o = cmrInjr cmrUnit)
    (hr : ∀ j, j < 2^k → bitAt d (off+j) = w.getLsbD (2^k-1-j)) :
    ∃ out a, codec.word_cmr_loop0 d (u32 (2^k)) (reader off) z o t (u32 (2^k)) = ok out ∧
      Array.index_usize out (ix k) = ok a ∧ bytesToHash256 a = scribeWordCmr k w := by
  obtain ⟨out,he,hi⟩ := run_block room (Nat.pow_le_pow_right (by decide) (by omega)) hz ho k 0 w t
    (by simp) (by simpa)
  obtain ⟨a,ha,hs⟩ := get_slot out hk
  refine ⟨out,a,?_,ha,hs.trans ?_⟩
  · simp only [run,Nat.zero_mul,Nat.add_zero,Nat.zero_add,Nat.sub_zero,Nat.sub_self] at he
    rw [he,codec.word_cmr_loop0,loop.eq_1]; rfl
  · cases hi with
    | stop _ he => exact he
    | merge => contradiction

theorem cast64 (x : Std.U32) : UScalar.cast .U64 x = u64 x.val := by
  apply UScalar.eq_of_val_eq
  rw [U32.cast_U64_val_eq,val64 (lt_trans x.hBounds (by decide))]

theorem pow32 {n : Std.U32} (h : n.val < 32) :
    (1#u32 <<< n) = ok (u32 (2^n.val)) := by
  rw [shl32 _ _ h]
  congr 1
  apply eq32
  change (1#32 <<< n.val).toNat = _
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  change 1 * 2^n.val % 2^32 = _
  rw [Nat.one_mul,Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)]

/-- All 32 exponents, including 31. The bit offset need not be byte aligned. -/
theorem word_cmr_refines (n pos : Std.U32) (w : BitVec (2^n.val))
    (hn : n.val < 32) (hfit : pos.val + 2^n.val ≤ 8 * d.length)
    (hr : CellsMatch d pos.val (Simplicity.BitMachine.encode ((Ty.wordEquiv n.val).invFun w))) :
    ∃ out, codec.word_cmr n d pos = ok (.Ok out) ∧ toBytesList out = (wordCmr n.val w).toBytes := by
  have hw : 2^n.val < 2^32 := Nat.pow_lt_pow_right (by decide) hn
  have room : Room d pos.val (2^n.val) := ⟨hfit,by have : pos.val < 2^32 := pos.hBounds; omega⟩
  obtain ⟨u,hu,hu'⟩ := tmr_unit_refines
  obtain ⟨t,ht,ht'⟩ := tmr_sum_refines u u
  obtain ⟨a,ha,ha'⟩ := cmr_unit_refines
  obtain ⟨z,hz,hz'⟩ := cmr_injl_refines a
  obtain ⟨o,ho,ho'⟩ := cmr_injr_refines a
  rw [bytesToHash256_of_toBytesList ha'] at hz' ho'
  rw [bytesToHash256_of_toBytesList hu'] at ht'
  obtain ⟨out,s,he,hs,hs'⟩ := stream_word w (Array.repeat _ (Array.repeat _ 0#u8)) hn room
    (bytesToHash256_of_toBytesList hz') (bytesToHash256_of_toBytesList ho')
    ((cellsMatch_word_iff ..).mp hr)
  obtain ⟨t',ht1,ht2⟩ := word_type n.val 0 t (bytesToHash256_of_toBytesList ht') hn
  obtain ⟨h,hh,hh'⟩ := ihr_finalize_refines s u t'
  obtain ⟨v,hv,hv'⟩ := cmr_jet_refines (u64 (2^n.val)) h
  have hres := reserve_ok (w := u32 (2^n.val)) (d := d) (p := pos.val) (by rw [val32 hw]; exact room)
  rw [reader] at hres
  unfold ix at hs
  rw [← eq32 (x := n) rfl] at ht1 hs
  refine ⟨v,?_,?_⟩
  · have hn' : ¬ n ≥ 32#u32 := Nat.not_le.mpr hn
    simp only [codec.word_cmr, hn', ↓reduceIte, lift, bind_tc_ok, and31 hn, pow32 hn,
      cast64,codec.BitReader.new,hres,Std.uncurry,hu,ht,ha,hz,ho,val32 hw]
    unfold reader at he
    rw [he,bind_tc_ok,ht1,bind_tc_ok,hs,bind_tc_ok,hh,bind_tc_ok,hv,bind_tc_ok]
  · rw [hs', bytesToHash256_of_toBytesList hu',ht2,Nat.zero_add] at hh'
    rw [hv', bytesToHash256_of_toBytesList hh']
    rfl
end

end SimplicityCore.Verification.Codec
