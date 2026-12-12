import SimplicityCore.Verification.CodecBits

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

end SimplicityCore.Verification.Codec
