/- The converse direction on successful reads, including sticky failures. -/
import SimplicityCore.Verification.CodecWire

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

section
variable {d : Bytes} {r s t : codec.BitReader} {x n : Std.U32} {xs ys : List Bool}

structure Consumes (d : Bytes) (r : codec.BitReader) (xs : List Bool) (s : codec.BitReader) : Prop where
  clean : r.error = .None
  reads : Reads d r.pos.val xs
  next : s = reader (r.pos.val + xs.length)

theorem Consumes.pos (h : Consumes d r xs s) : s.pos.val = r.pos.val + xs.length := by
  rw [h.next]; exact val64 h.reads.room.2

theorem Consumes.append (a : Consumes d r xs s) (b : Consumes d s ys t) :
    Consumes d r (xs ++ ys) t := by
  refine ⟨a.clean,⟨?_,fun i hi => ?_⟩,?_⟩
  · have h := b.reads.room
    rw [a.pos] at h
    rw [List.length_append]
    unfold Room at *; omega
  · by_cases h : i < xs.length
    · rw [List.getElem_append_left h,a.reads.bits i h]
    · rw [List.length_append] at hi
      rw [List.getElem_append_right (by omega),← b.reads.bits,a.pos,
        show r.pos.val+xs.length+(i-xs.length) = r.pos.val+i by omega]
  · rw [b.next,a.pos,Nat.add_assoc,List.length_append]

theorem clean_reader (h : r.error = .None) : reader r.pos.val = r := by
  cases r with
  | mk p e =>
    have he : u64 p.val = p := UScalar.eq_of_val_eq (val64 p.hBounds)
    simp only [reader,he] at *
    rw [h]

private theorem read_room (i : Std.U64) (w v : Std.U32)
    (run : codec.BitReader.read_loop i d w v = ok (s,x)) (hs : s.error = .None)
    (hp : w.val = 0 → i.val ≤ 8*d.length) : Room d i.val w.val := by
  induction w using WellFounded.induction (measure (fun z : Std.U32 => z.val)).wf generalizing i v with
  | h w ih =>
    rw [codec.BitReader.read_loop,loop.eq_1] at run
    by_cases h : 0 < w.val
    · obtain ⟨z,hz,hw⟩ := u32_sub_ok (x := w) (y := 1#u32) h
      change z.val = w.val-1 at hw
      let j : Std.U64 := ⟨i.bv.ushiftRight (3#u32).val⟩
      let a := UScalar.cast .Usize j
      have hj : j.val = i.val / 8 := by
        change (i.bv >>> 3).toNat = _
        rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl
      simp only [codec.BitReader.read_loop.body.eq_def d i w v,show w > 0#u32 from h,↓reduceIte,
        hz,bind_tc_ok,u64_shr_ok _ 3#u32 (by decide),lift,slice_len_ok,
        shl32 _ 1#u32 (by decide),u64_wrap_add,codec.BitReader.fail] at run
      by_cases hlen : a ≥ Slice.len d
      · rw [if_pos hlen] at run; cases run; cases hs
      rw [if_neg hlen] at run
      by_cases he : (UScalar.cast .U64 a != j) = true
      · rw [if_pos he] at run; cases run; cases hs
      rw [if_neg he] at run
      have ha : a.val = i.val / 8 := by
        have hh : UScalar.cast .U64 a = j := by simpa only [bne_iff_ne,ne_eq,not_not] using he
        have hcast := congrArg UScalar.val hh
        rw [UScalar.cast_val_eq,hj] at hcast
        have hb : a.val < 2^64 := by
          unfold a; rw [UScalar.cast_val_eq]; exact lt_of_le_of_lt (Nat.mod_le ..) j.hBounds
        change a.val % 2^64 = i.val/8 at hcast
        rwa [Nat.mod_eq_of_lt hb] at hcast
      have hlo : a.val < d.length := by
        rw [ge_iff_le,UScalar.le_equiv,Slice.len_val] at hlen; exact Nat.lt_of_not_ge hlen
      by_cases hmax : i = core.num.U64.MAX
      · rw [if_pos hmax] at run; cases run; cases hs
      rw [if_neg hmax] at run
      have hlt : i.val < 2^64 := i.hBounds
      have hne : i.val ≠ 2^64-1 := fun e => hmax (UScalar.eq_of_val_eq e)
      have hv : (⟨i.bv + (1#u64).bv⟩ : Std.U64).val = i.val+1 := by
        change (i.bv + 1#64).toNat = _
        rw [BitVec.toNat_add,UScalar.bv_toNat]; exact Nat.mod_eq_of_lt (by change i.val+1 < 2^64; omega)
      obtain ⟨m,hm,_⟩ := WP.spec_imp_exists (mask_total i)
      rw [slice_index_eq d (show a.val = a.val from rfl) hlo,bind_tc_ok,hm,bind_tc_ok] at run
      have rr := ih z (show z.val < w.val by omega) _ _ run (fun _ => by rw [hv]; omega)
      rw [hv] at rr
      unfold Room at *
      omega
    · have := hp (by omega)
      have : i.val < 2^64 := i.hBounds
      unfold Room; omega

theorem field_exists {p k : Nat} (h : Room d p k) :
    ∃ v, v < 2^k ∧ Reads d p (field v k) := by
  let w := BitVec.ofFn (fun i : Fin k => bitAt d (p + (k-1-i.val)))
  refine ⟨w.toNat,w.isLt,by rw [field_length]; exact h,fun j hj => ?_⟩
  have get (n : Nat) (hn : j < (field w.toNat n).length) :
      (field w.toNat n)[j] = w.toNat.testBit (n-1-j) := by
    clear hj
    induction n generalizing j with
    | zero => cases hn
    | succ n ih =>
      cases j with
      | zero => rfl
      | succ j =>
        have hj' : j < (field w.toNat n).length := Nat.lt_of_succ_lt_succ hn
        change (field w.toNat n)[j] = _
        rw [ih j hj',show n+1-1-(j+1) = n-1-j by omega]
  have hj' := hj
  rw [field_length] at hj'
  rw [get]
  change _ = w.getLsbD _
  rw [BitVec.getLsbD_eq_getElem (by omega)]
  simp only [w,BitVec.getElem_ofFn,show k-1-(k-1-j) = j by omega]

theorem bits_facts (he : codec.BitReader.bits r d n = ok (x,s)) (hs : s.error = .None)
    : n.val ≤ 32 ∧ r.error = .None ∧ (0 < n.val → Room d r.pos.val n.val) := by
    obtain ⟨⟨res,t⟩,hrun,ha⟩ := bind_success he
    unfold codec.BitReader.read at hrun
    split at hrun
    · obtain ⟨rr,hf,hrun⟩ := bind_success hrun
      have hh := fail_error hf
      split at hrun
      · contradiction
      · cases hrun; cases ha; contradiction
    rename_i hw
    rw [bind_tc_ok] at hrun
    split at hrun
    · rename_i hr
      obtain ⟨⟨u,v⟩,hl,hrun⟩ := bind_success hrun
      dsimp only [Std.uncurry] at hrun
      split at hrun <;> cases hrun <;> cases ha
      all_goals exact ⟨Nat.le_of_not_lt hw,hr,fun h => read_room r.pos n 0#u32 hl hs (by omega)⟩
    · rename_i hh
      cases hrun; cases ha; rw [hh] at hs; cases hs

theorem bits_consumed (he : codec.BitReader.bits r d n = ok (x,s)) (hs : s.error = .None)
    (hp : n.val = 0 → r.pos.val ≤ 8*d.length := by intro h; contradiction) :
    x.val < 2^n.val ∧ Consumes d r (field x.val n.val) s := by
  obtain ⟨hb,hr,h⟩ := bits_facts he hs
  have room : Room d r.pos.val n.val := by
    by_cases hz : n.val = 0
    · rw [hz]; exact ⟨hp hz,r.pos.hBounds⟩
    exact h (by omega)
  obtain ⟨u,hu,hh⟩ := field_exists room
  have hx := bits_field hb hu hh
  rw [clean_reader hr,← eq32 (x := n) rfl,he] at hx
  cases hx
  rw [val32 (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) hb))]
  exact ⟨hu,hr,hh,by rw [field_length]⟩

end

section
/- An accepted positive integer has exactly one spelling. -/
variable {d : Bytes} {r s t : codec.BitReader} {x n : Std.U32} {cap : Nat}

private theorem suffix_consumed (hb : cap ≤ 30)
    (he : codec.suffix r d n (u32 cap) = ok (x,s)) (hs : s.error = .None) :
    r.error = .None ∧ (0 < n.val → 2 ≤ x.val ∧ x.val < 2^31 ∧
      x.val.log2 = n.val ∧ Consumes d r (field x.val n.val) s) := by
  have eq := he
  unfold codec.suffix at he
  split at he
  · obtain ⟨_,hf,he⟩ := bind_success he
    cases he; exact (fail_error hf hs).elim
  rename_i hn
  have hle : n.val ≤ cap := (Nat.le_of_not_gt (show ¬ n.val > (u32 cap).val from hn)).trans_eq
    (val32 (by omega))
  simp only [lift,bind_tc_ok,and31 (show n.val < 32 by omega),shl32 _ n (by omega)] at he
  obtain ⟨⟨v,rr⟩,hv,he⟩ := bind_success he
  cases he
  have hc := (bits_facts hv hs).2.1
  refine ⟨hc,fun hp => ?_⟩
  obtain ⟨hlo,hh⟩ := bits_consumed hv hs (by omega)
  let y := 2^n.val + v.val
  have h1 : 2 ≤ 2^n.val := Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) hp
  have h2 : y < 2^(n.val+1) := by rw [Nat.pow_succ]; unfold y; omega
  have h3 : y < 2^31 := h2.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have h4 : y ≥ 2 := by unfold y; omega
  have hy : y.log2 = n.val := Nat.le_antisymm
    (Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).2 h2))
    ((Nat.le_log2 (by omega)).2 (Nat.le_add_right ..))
  have hf : field y n.val = field v.val n.val := by
    suffices ∀ k, k ≤ n.val → field y k = field v.val k from this _ le_rfl
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [field,field,ih (by omega),show y.testBit k = v.val.testBit k from
        Nat.testBit_two_pow_add_gt (by omega) _]
  have hrun := suffix_refines (v := y) (d := d) (p := r.pos.val) (by omega)
    (by omega : y.log2 ≤ cap) hb (by rw [hy,hf]; exact hh.reads)
  rw [hy,← eq32 (x := n) rfl,clean_reader hc,eq] at hrun
  have hval := congrArg (fun z => (z.1 : Std.U32).val) (RustM.ok.inj hrun)
  dsimp only at hval
  rw [val32 (by omega)] at hval
  rw [hval,hy,hf]
  exact ⟨h4,h3,rfl,hh⟩

private theorem control {i : Std.U32} (he : codec.BitReader.bits r d 1#u32 = ok (i,s))
    (hs : s.error = .None) : Consumes d r [i != 0#u32] s := by
  obtain ⟨hi,h⟩ := bits_consumed he hs (by intro h; contradiction)
  change i.val < 2 at hi
  rcases show i.val = 0 ∨ i.val = 1 by omega with h0 | h1
  · rw [eq32 h0] at h ⊢; exact h
  · rw [eq32 h1] at h ⊢; exact h

private theorem ladder_consumed {ls : List Nat} (hls : ∀ a ∈ ls, a ≤ 30) (k : Next)
    (he : ladder d ls r k = ok (x,s)) (hs : s.error = .None) :
    ∃ v t, k v t = ok (x,s) ∧ (t.error = .None → 0 < v.val ∧ v.val < 2^31 ∧
      Consumes d r (encodeLevels ls.length v.val) t) := by
  induction ls generalizing r k with
  | nil =>
    obtain ⟨⟨i,t⟩,hi,_⟩ := WP.spec_imp_exists (BitReader.bits_total r d 1#u32)
    by_cases hz : (i != 0#u32) = true <;> simp only [ladder,hi,bind_tc_ok,hz,↓reduceIte] at he
    · obtain ⟨_,hf,he⟩ := bind_success he
      cases he; exact (fail_error hf hs).elim
    refine ⟨_,_,he,fun ht => ⟨by decide,by decide,?_⟩⟩
    have hh := control hi ht
    rw [Bool.eq_false_iff.mpr hz] at hh
    exact hh
  | cons a ls ih =>
    obtain ⟨⟨i,t⟩,hi,_⟩ := WP.spec_imp_exists (BitReader.bits_total r d 1#u32)
    by_cases hz : (i != 0#u32) = true <;> simp only [ladder,hi,bind_tc_ok,hz,↓reduceIte] at he
    · obtain ⟨v,u,hk,hh⟩ := ih (fun b h => hls b (List.mem_cons_of_mem a h)) _ he
      obtain ⟨⟨y,z⟩,hy,hk⟩ := bind_success hk
      refine ⟨y,z,hk,fun hclean => ?_⟩
      obtain ⟨hu,hv⟩ := suffix_consumed (hls a (by simp)) hy hclean
      obtain ⟨hp,_,hc⟩ := hh hu
      obtain ⟨h2,h3,hl,ha⟩ := hv hp
      have hb := control hi hc.clean
      rw [hz] at hb
      rw [List.length_cons,encodeLevels,if_neg (by omega),hl]
      exact ⟨by omega,h3,hb.append (hc.append ha)⟩
    · refine ⟨_,_,he,fun ht => ⟨by decide,by decide,?_⟩⟩
      have hh := control hi ht
      rw [Bool.eq_false_iff.mpr hz] at hh
      exact hh

theorem natural_consumed (he : codec.natural r d = ok (x,s)) (hs : s.error = .None) :
    0 < x.val ∧ x.val < 2^31 ∧ Consumes d r (encodeNatural x.val) s := by
  rw [ladder_eq] at he
  obtain ⟨_,_,h,hh⟩ := ladder_consumed (by simp) _ he hs
  cases h
  exact hh hs

theorem decode_natural_sound (he : codec.decode_natural r d = ok (.Ok x,s)) :
    0 < x.val ∧ x.val < 2^31 ∧ Consumes d r (encodeNatural x.val) s := by
  obtain ⟨⟨v,t⟩,hv,he⟩ := bind_success he
  dsimp only [Std.uncurry] at he
  split at he <;> cases he
  exact natural_consumed hv (by assumption)

end

end SimplicityCore.Verification.Codec
