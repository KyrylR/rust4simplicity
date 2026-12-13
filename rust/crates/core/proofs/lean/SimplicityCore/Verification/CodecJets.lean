/- Bit/natural consumption, Core jet table search, and Bitcoin/Elements jet codes. -/
import SimplicityCore.Spec.Jets.Bitcoin
import SimplicityCore.Spec.Jets.Elements
import SimplicityCore.Verification.CodecWire

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common SimplicityCore.Verification.Jets
open Simplicity.Codec
open simplicity_core

namespace SimplicityCore.Verification.Codec

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

section -- Bitstream consumption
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
  refine ⟨a.clean, ⟨?_, fun i hi => ?_⟩, by rw [b.next, a.pos, Nat.add_assoc, List.length_append]⟩
  · have h := b.reads.room; rw [a.pos] at h
    rw [List.length_append]; unfold Room at *
    omega
  · by_cases h : i < xs.length
    · rw [List.getElem_append_left h, a.reads.bits i h]
    · rw [List.length_append] at hi
      rw [List.getElem_append_right (by omega), ← b.reads.bits, a.pos, show r.pos.val + xs.length + (i - xs.length) = r.pos.val + i by
          omega]

theorem clean_reader (h : r.error = .None) : reader r.pos.val = r := by
  cases r with | mk p e =>
    have he : u64 p.val = p := UScalar.eq_of_val_eq (val64 p.hBounds)
    simp only [reader, he] at *; rw [h]

private theorem read_room (i : Std.U64) (w v : Std.U32)
    (run : codec.BitReader.read_loop i d w v = ok (s, x)) (hs : s.error = .None)
    (hp : w.val = 0 → i.val ≤ 8 * d.length) : Room d i.val w.val := by
  induction w using WellFounded.induction (measure (fun z : Std.U32 => z.val)).wf generalizing i v with
  | h w ih =>
    rw [codec.BitReader.read_loop, loop.eq_1] at run
    by_cases h : 0 < w.val
    · obtain ⟨z, hz, hw⟩ := u32_sub_ok (x := w) (y := 1#u32) h; change z.val = w.val - 1 at hw
      let j : Std.U64 := ⟨i.bv.ushiftRight (3#u32).val⟩; let a := UScalar.cast .Usize j
      have hj : j.val = i.val / 8 := by
        change (i.bv >>> 3).toNat = _
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
      simp only [codec.BitReader.read_loop.body.eq_def d i w v, show w > 0#u32 from h, ↓reduceIte,
        hz, bind_tc_ok, u64_shr_ok _ 3#u32 (by decide), lift, slice_len_ok,
        shl32 _ 1#u32 (by decide), u64_wrap_add, codec.BitReader.fail] at run
      by_cases hlen : a ≥ Slice.len d
      · rw [if_pos hlen] at run
        cases run; cases hs
      rw [if_neg hlen] at run
      by_cases he : (UScalar.cast .U64 a != j) = true
      · rw [if_pos he] at run
        cases run; cases hs
      rw [if_neg he] at run
      have ha : a.val = i.val / 8 := by
        have hcast := congrArg UScalar.val (by simpa only [bne_iff_ne, ne_eq, not_not] using he : UScalar.cast .U64 a = j)
        rw [UScalar.cast_val_eq, hj] at hcast
        have hb : a.val < 2^64 := by
          unfold a; rw [UScalar.cast_val_eq]
          exact lt_of_le_of_lt (Nat.mod_le ..) j.hBounds
        change a.val % 2^64 = i.val / 8 at hcast; rwa [Nat.mod_eq_of_lt hb] at hcast
      have hlo : a.val < d.length := by rw [ge_iff_le, UScalar.le_equiv, Slice.len_val] at hlen; exact Nat.lt_of_not_ge hlen
      by_cases hmax : i = core.num.U64.MAX
      · rw [if_pos hmax] at run
        cases run; cases hs
      rw [if_neg hmax] at run
      have hlt : i.val < 2^64 := i.hBounds; have hne : i.val ≠ 2^64 - 1 := fun e => hmax (UScalar.eq_of_val_eq e)
      have hv : (⟨i.bv + (1#u64).bv⟩ : Std.U64).val = i.val + 1 := by
        change (i.bv + 1#64).toNat = _
        rw [BitVec.toNat_add, UScalar.bv_toNat]
        exact Nat.mod_eq_of_lt (by change i.val + 1 < 2^64; omega)
      obtain ⟨m, hm, _⟩ := WP.spec_imp_exists (mask_total i)
      rw [slice_index_eq d rfl hlo, bind_tc_ok, hm, bind_tc_ok] at run
      have rr := ih z (show z.val < w.val by omega) _ _ run (fun _ => by rw [hv]; omega)
      rw [hv] at rr; unfold Room at *
      omega
    · have := hp (by omega); have : i.val < 2^64 := i.hBounds
      unfold Room; omega

theorem field_exists {p k : Nat} (h : Room d p k) :
    ∃ v, v < 2^k ∧ Reads d p (field v k) := by
  let w := BitVec.ofFn (fun i : Fin k => bitAt d (p + (k - 1 - i.val)))
  refine ⟨w.toNat, w.isLt, by rw [field_length]; exact h, fun j hj => ?_⟩
  have get (n : Nat) (hn : j < (field w.toNat n).length) : (field w.toNat n)[j] = w.toNat.testBit (n - 1 - j) := by
    clear hj; induction n generalizing j with
    | zero => cases hn
    | succ n ih => cases j with | zero => rfl | succ j =>
      have hj' : j < (field w.toNat n).length := Nat.lt_of_succ_lt_succ hn
      change (field w.toNat n)[j] = _; rw [ih j hj', show n + 1 - 1 - (j + 1) = n - 1 - j by omega]
  have hj' := hj; rw [field_length] at hj'
  rw [get]; change _ = w.getLsbD _
  rw [BitVec.getLsbD_eq_getElem (by omega)]; simp only [w, BitVec.getElem_ofFn, show k - 1 - (k - 1 - j) = j by omega]

theorem bits_facts (he : codec.BitReader.bits r d n = ok (x, s)) (hs : s.error = .None)
    : n.val ≤ 32 ∧ r.error = .None ∧ (0 < n.val → Room d r.pos.val n.val) := by
  obtain ⟨⟨res, t⟩, hrun, ha⟩ := bind_success he; unfold codec.BitReader.read at hrun
  split at hrun
  · obtain ⟨rr, hf, hrun⟩ := bind_success hrun; have hh := fail_error hf
    split at hrun
    · contradiction
    · cases hrun; cases ha
      contradiction
  rename_i hw; rw [bind_tc_ok] at hrun
  split at hrun
  · rename_i hr
    obtain ⟨⟨u, v⟩, hl, hrun⟩ := bind_success hrun; dsimp only [Std.uncurry] at hrun
    split at hrun <;> cases hrun <;> cases ha <;> exact ⟨Nat.le_of_not_lt hw, hr, fun h => read_room r.pos n 0#u32 hl hs (by omega)⟩
  · rename_i hh
    cases hrun; cases ha
    rw [hh] at hs; cases hs

theorem bits_consumed (he : codec.BitReader.bits r d n = ok (x, s)) (hs : s.error = .None)
    (hp : n.val = 0 → r.pos.val ≤ 8 * d.length := by intro h; contradiction) :
    x.val < 2^n.val ∧ Consumes d r (field x.val n.val) s := by
  obtain ⟨hb, hr, h⟩ := bits_facts he hs
  have room : Room d r.pos.val n.val := if hz : n.val = 0 then hz ▸ ⟨hp hz, r.pos.hBounds⟩ else h (by omega)
  obtain ⟨u, hu, hh⟩ := field_exists room
  have hx := bits_field hb hu hh
  rw [clean_reader hr, ← eq32 (x := n) rfl, he] at hx; cases hx
  rw [val32 (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) hb))]; exact ⟨hu, hr, hh, by rw [field_length]⟩

end

section
variable {d : Bytes} {r s t : codec.BitReader} {x n : Std.U32} {cap : Nat}

private theorem suffix_consumed (hb : cap ≤ 30)
    (he : codec.suffix r d n (u32 cap) = ok (x, s)) (hs : s.error = .None) :
    r.error = .None ∧ (0 < n.val → 2 ≤ x.val ∧ x.val < 2^31 ∧
      x.val.log2 = n.val ∧ Consumes d r (field x.val n.val) s) := by
  have eq := he; unfold codec.suffix at he
  split at he
  · obtain ⟨_, hf, he⟩ := bind_success he
    cases he; exact (fail_error hf hs).elim
  rename_i hn
  have hle : n.val ≤ cap := (Nat.le_of_not_gt (show ¬ n.val > (u32 cap).val from hn)).trans_eq (val32 (by omega))
  simp only [lift, bind_tc_ok, and31 (show n.val < 32 by omega), shl32 _ n (by omega)] at he
  obtain ⟨⟨v, rr⟩, hv, he⟩ := bind_success he; cases he
  have hc := (bits_facts hv hs).2.1; refine ⟨hc, fun hp => ?_⟩
  obtain ⟨hlo, hh⟩ := bits_consumed hv hs (by omega)
  let y := 2^n.val + v.val
  have h1 : 2 ≤ 2^n.val := Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) hp
  have h2 : y < 2^(n.val + 1) := by
    rw [Nat.pow_succ]; unfold y
    omega
  have h3 : y < 2^31 := h2.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have h4 : y ≥ 2 := by unfold y; omega
  have hy : y.log2 = n.val :=
    Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).2 h2)) ((Nat.le_log2 (by omega)).2 (Nat.le_add_right ..))
  have hf : field y n.val = field v.val n.val := by
    suffices ∀ k, k ≤ n.val → field y k = field v.val k from this _ le_rfl
    intro k hk; induction k with
    | zero => rfl
    | succ k ih => rw [field, field, ih (by omega), show y.testBit k = v.val.testBit k from Nat.testBit_two_pow_add_gt (by omega) _]
  have hrun := suffix_refines (v := y) (d := d) (p := r.pos.val) (by omega) (by omega : y.log2 ≤ cap) hb
    (by rw [hy, hf]; exact hh.reads)
  rw [hy, ← eq32 (x := n) rfl, clean_reader hc, eq] at hrun
  have hval := congrArg (fun z => (z.1 : Std.U32).val) (RustM.ok.inj hrun)
  dsimp only at hval; rw [val32 (by omega)] at hval
  rw [hval, hy, hf]; exact ⟨h4, h3, rfl, hh⟩

private theorem control {i : Std.U32} (he : codec.BitReader.bits r d 1#u32 = ok (i, s))
    (hs : s.error = .None) : Consumes d r [i != 0#u32] s := by
  obtain ⟨hi, h⟩ := bits_consumed he hs
  change i.val < 2 at hi
  rcases show i.val = 0 ∨ i.val = 1 by omega with h0 | h1 <;> [rw [eq32 h0] at h ⊢; rw [eq32 h1] at h ⊢] <;> exact h

private theorem ladder_consumed {ls : List Nat} (hls : ∀ a ∈ ls, a ≤ 30) (k : Next)
    (he : ladder d ls r k = ok (x, s)) (hs : s.error = .None) :
    ∃ v t, k v t = ok (x, s) ∧ (t.error = .None → 0 < v.val ∧ v.val < 2^31 ∧
      Consumes d r (encodeLevels ls.length v.val) t) := by
  induction ls generalizing r k with
  | nil =>
    obtain ⟨⟨i, t⟩, hi, _⟩ := WP.spec_imp_exists (BitReader.bits_total r d 1#u32)
    by_cases hz : (i != 0#u32) = true <;> simp only [ladder, hi, bind_tc_ok, hz, ↓reduceIte] at he
    · obtain ⟨_, hf, he⟩ := bind_success he
      cases he; exact (fail_error hf hs).elim
    refine ⟨_, _, he, fun ht => ⟨by decide, by decide, by have hh := control hi ht; rwa [Bool.eq_false_iff.mpr hz] at hh⟩⟩
  | cons a ls ih =>
    obtain ⟨⟨i, t⟩, hi, _⟩ := WP.spec_imp_exists (BitReader.bits_total r d 1#u32)
    by_cases hz : (i != 0#u32) = true <;> simp only [ladder, hi, bind_tc_ok, hz, ↓reduceIte] at he
    · obtain ⟨v, u, hk, hh⟩ := ih (fun b h => hls b (List.mem_cons_of_mem a h)) _ he
      obtain ⟨⟨y, z⟩, hy, hk⟩ := bind_success hk
      refine ⟨y, z, hk, fun hclean => ?_⟩
      obtain ⟨hu, hv⟩ := suffix_consumed (hls a (by simp)) hy hclean
      obtain ⟨hp, _, hc⟩ := hh hu; obtain ⟨h2, h3, hl, ha⟩ := hv hp
      have hb := control hi hc.clean; rw [hz] at hb
      rw [List.length_cons, encodeLevels, if_neg (by omega), hl]; exact ⟨by omega, h3, hb.append (hc.append ha)⟩
    · refine ⟨_, _, he, fun ht => ⟨by decide, by decide, by have hh := control hi ht; rwa [Bool.eq_false_iff.mpr hz] at hh⟩⟩

theorem natural_consumed (he : codec.natural r d = ok (x, s)) (hs : s.error = .None) :
    0 < x.val ∧ x.val < 2^31 ∧ Consumes d r (encodeNatural x.val) s := by
  rw [ladder_eq] at he
  obtain ⟨_, _, h, hh⟩ := ladder_consumed (by simp) _ he hs
  cases h; exact hh hs

theorem decode_natural_sound (he : codec.decode_natural r d = ok (.Ok x, s)) :
    0 < x.val ∧ x.val < 2^31 ∧ Consumes d r (encodeNatural x.val) s := by
  obtain ⟨⟨v, t⟩, hv, he⟩ := bind_success he
  dsimp only [Std.uncurry] at he; split at he <;> cases he
  exact natural_consumed hv (by assumption)
end
end

section -- Core jet table search
private def atRow (i : Std.U32) : Std.U32 := codec.PATHS.val[i.val]?.getD core.num.U32.MAX
private def row (i : JetId) := atRow (UScalar.cast .U32 (codec.BY_ID.val[i.val]'(by rw [codec.BY_ID.property]; exact i.isLt)))
private def mid (lo hi : Std.U32) : Std.U32 := ⟨(lo.bv + hi.bv).ushiftRight 1⟩
private def inc (i : Std.U32) : Std.U32 := ⟨i.bv + 1⟩

private def search (key : Std.U32) : Nat → Std.U32 → Std.U32 → Std.U32
  | 0, lo, _ => lo
  | k + 1, lo, hi =>
    if lo ≥ hi then lo else
    let m := mid lo hi; if atRow m < key then search key k (inc m) hi else search key k lo m

private def lower (key : Std.U32) := atRow (search key 9 0#u32 368#u32)
private def shift (k : Nat) : Std.U32 := (⟨(u32 k).bv * (6#u32).bv + (9#u32).bv⟩ : Std.U32) &&& 31#u32
private def label (a : Std.U32) (k : Nat) : Std.U32 := (⟨a.bv.ushiftRight (shift k).val⟩ : Std.U32) &&& 63#u32
private def insertLabel (a n : Std.U32) (k : Nat) : Std.U32 := a ||| (⟨n.bv.shiftLeft (shift k).val⟩ : Std.U32)

private def follows (i : JetId) : Nat → Std.U32 → List Nat → Bool
  | k + 1, key, n :: ns =>
    let x := insertLabel key (u32 n) k; let y := lower x
    0 < n && n ≤ 63 && (k != 3 || n ≤ 7) && label (row i) k == u32 n &&
      y.bv.ushiftRight (shift k).val == x.bv.ushiftRight (shift k).val &&
      if y &&& ~~~511#u32 = x then
        y &&& 511#u32 == u32 i.val && ns.isEmpty && (k == 0 || label (row i) (k - 1) == 0#u32)
      else follows i k x ns
  | _, _, _ => false

private theorem path_at (i : Std.U32) : codec.path_at i = ok (atRow i) := by
  unfold codec.path_at atRow
  simp only [lift, bind_tc_ok, slice_len_ok, UScalar.lt_equiv, Slice.len_val, Array.to_slice, Slice.length, U32.cast_Usize_val_eq]
  split
  · rename_i hi
    have h : (UScalar.cast .Usize i).val < (368#usize).val := by
      rw [U32.cast_Usize_val_eq]; rwa [codec.PATHS.property] at hi
    rw [array_index_eq _ _ h, List.getElem?_eq_getElem hi]; simp only [U32.cast_Usize_val_eq, Option.getD_some]
  · rename_i hi
    rw [List.getElem?_eq_none (Nat.le_of_not_gt hi)]; rfl

private theorem search_eq (key lo hi : Std.U32) {n : Nat} (hn : n ≤ 9) :
    codec.lower_bound_loop key lo hi (u32 n) = ok (search key n lo hi) := by
  induction n generalizing lo hi with
  | zero => rw [codec.lower_bound_loop, loop.eq_1]; rfl
  | succ n ih =>
    have hb : n + 1 < 2^32 := by omega
    rw [codec.lower_bound_loop, loop.eq_1, search]
    by_cases h : lo ≥ hi
    · simp only [codec.lower_bound_loop.body, positive32 hb, ↓reduceIte, dec32 hb, bind_tc_ok, h]
    · have hm : (⟨(lo.bv + hi.bv).ushiftRight (1#u32).val⟩ : Std.U32) = mid lo hi := rfl
      simp only [positive32 hb, h, ↓reduceIte, dec32 hb, bind_tc_ok, u32_wrap_add,
        u32_shr_ok _ 1#u32 (by decide), hm, path_at, codec.lower_bound_loop.body.eq_def key lo hi (u32 (n + 1))]
      by_cases he : atRow (mid lo hi) < key <;> simp only [he, ↓reduceIte] <;> exact ih _ _ (by omega)

private theorem lower_eq (key : Std.U32) : codec.lower_bound key = ok (lower key) := by
  rw [codec.lower_bound, show 9#u32 = u32 9 from rfl, search_eq _ _ _ (by decide), bind_tc_ok, path_at]; rfl

private theorem shift_lt (k : Nat) : (shift k).val < 32 := lt_of_le_of_lt (masked_lt _ _) (by decide)

private theorem encode_step (a : Std.U32) (w : codec.BitWriter) (d : Bytes) {k : Nat} (hk : k < 4) :
    codec.encode_core_jet_code_loop w d a (u32 (k + 1)) =
      (if label a k = 0#u32 then ok (w, d) else do
        let (w, d) ← codec.emit_nat w d (label a k); codec.encode_core_jet_code_loop w d a (u32 k)) := by
  have hb : k + 1 < 2^32 := by omega
  rw [codec.encode_core_jet_code_loop, loop.eq_1]
  have hs := u32_shr_ok a (shift k) (shift_lt k); unfold shift at hs
  simp only [codec.encode_core_jet_code_loop.body.eq_def a w d (u32 (k + 1)), positive32 hb, ↓reduceIte, dec32 hb,
    bind_tc_ok, u32_wrap_mul, u32_wrap_add, lift, hs]
  unfold label shift; split_ifs
  · rfl
  · obtain ⟨⟨_, _⟩, e, _⟩ := WP.spec_imp_exists (emit_nat_total w d (label a k))
    unfold label shift at e
    rw [e]; rfl

variable {p k n : Nat} {d : Bytes} {key : Std.U32} {i : JetId} {ns : List Nat}

private theorem decode_step (hk : k < 4) (h1 : 0 < n) (h2 : n ≤ 63) (h3 : k ≠ 3 ∨ n ≤ 7)
    (h : Reads d p (encodeNatural n))
    (he : (lower (insertLabel key (u32 n) k)).bv.ushiftRight (shift k).val =
      (insertLabel key (u32 n) k).bv.ushiftRight (shift k).val) :
    codec.decode_core_jet_code_loop (reader p) d key (u32 (k + 1)) =
      let x := insertLabel key (u32 n) k; let r := reader (p + (encodeNatural n).length)
      if lower x &&& ~~~511#u32 = x then ok (r, lower x &&& 511#u32)
      else codec.decode_core_jet_code_loop r d x (u32 k) := by
  have hb : k + 1 < 2^32 := by omega
  have hn : (u32 n).val = n := val32 (by omega)
  have hn' : ¬ u32 n > 63#u32 := by change ¬(u32 n).val > 63; omega
  have he' : (⟨(lower (insertLabel key (u32 n) k)).bv.ushiftRight (shift k).val⟩ : Std.U32) =
      ⟨(insertLabel key (u32 n) k).bv.ushiftRight (shift k).val⟩ := by rw [he]
  have hw := shl32 (u32 n) (shift k) (shift_lt k); have hr (x : Std.U32) := u32_shr_ok x (shift k) (shift_lt k)
  unfold insertLabel shift at he'; unfold shift at hw hr
  rw [codec.decode_core_jet_code_loop, loop.eq_1]
  simp only [codec.decode_core_jet_code_loop.body.eq_def d (reader p) key (u32 (k + 1)),
    positive32 hb, ↓reduceIte, dec32 hb, bind_tc_ok, Std.uncurry, natural_refines h1 (by omega) h, hn',
    u32_wrap_mul, u32_wrap_add, lift, hw, hr, lower_eq, he', bne_self_eq_false, Bool.false_eq_true, insertLabel, shift]
  by_cases hK : u32 k = 3#u32
  · have : k = 3 := (val32 (n := k) (by omega)).symm.trans (congrArg UScalar.val hK)
    have h7 : ¬ u32 n > 7#u32 := by change ¬ (u32 n).val > 7; omega
    rw [if_pos hK, if_neg h7]; split_ifs <;> rfl
  · rw [if_neg hK]; split_ifs <;> rfl

private theorem end_encode (a : Std.U32) (hk : k < 4) (h : k = 0 ∨ label a (k - 1) = 0#u32) :
    Emits [] (fun w d => codec.encode_core_jet_code_loop w d a (u32 k)) := by
  intro d p hroom
  refine ⟨d, ?_, Writes.nil hroom⟩
  dsimp only
  cases k with
  | zero => rw [codec.encode_core_jet_code_loop, loop.eq_1]; rfl
  | succ k => rw [encode_step _ _ _ (by omega), if_pos (show label a k = 0#u32 from h.resolve_left (by omega))]; rfl

private theorem path_refines (hk : k ≤ 4) (h : follows i k key ns = true) :
    Emits (ns.flatMap encodeNatural) (fun w d => codec.encode_core_jet_code_loop w d (row i) (u32 k)) ∧
    ∀ d p, Reads d p (ns.flatMap encodeNatural) →
      codec.decode_core_jet_code_loop (reader p) d key (u32 k) =
        ok (reader (p + (ns.flatMap encodeNatural).length), u32 i.val) := by
  induction k generalizing key ns with
  | zero => cases ns <;> contradiction
  | succ k ih =>
    cases ns with
    | nil => contradiction
    | cons n ns =>
      simp only [follows, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hl⟩, he⟩, h⟩ := h
      have hn : (u32 n).val = n := val32 (by omega)
      have hn' : u32 n ≠ 0#u32 := fun e => by
        rw [e] at hn; change 0 = n at hn
        omega
      have htail : Emits (ns.flatMap encodeNatural) (fun w d => codec.encode_core_jet_code_loop w d (row i) (u32 k)) := by
        split at h
        · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff] at h
          obtain ⟨⟨_, rfl⟩, hs⟩ := h; exact end_encode _ (by omega) hs
        · exact (ih (by omega) h).1
      rw [List.flatMap_cons]; constructor
      · have ha := emit_nat_refines (u32 n); rw [hn] at ha
        simp only [encode_step _ _ _ (show k < 4 by omega), hl, hn', ↓reduceIte]; exact ha.seq htail
      · intro d p hread
        obtain ⟨ha, hb⟩ := hread.split; rw [decode_step (by omega) h1 h2 h3 ha he]
        split at h <;> rename_i hx
        · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff] at h
          obtain ⟨⟨hj, rfl⟩, _⟩ := h; simp only [hx, ↓reduceIte, hj, List.flatMap_nil, List.append_nil]
        · simp only [hx, ↓reduceIte, List.length_append, ← Nat.add_assoc]; exact (ih (by omega) h).2 _ _ hb

private theorem selected (i : JetId) (w : codec.BitWriter) (d : Bytes) (network : Bool) :
    codec.encode_core_jet_code w d network (u32 i.val) = (do
      let (w, d) ← if network then w.put d 0#u32 1#u32 else ok (w, d)
      let (w, d) ← codec.encode_core_jet_code_loop w d (row i) 4#u32
      if w.full then ok (.Err .Workspace, w, d) else ok (.Ok (), w, d)) := by
  have h : (u32 i.val).val = i.val := val32 (lt_trans i.isLt (by decide))
  have hi : (UScalar.cast .Usize (u32 i.val)).val < (368#usize).val := by rw [U32.cast_Usize_val_eq, h]; exact i.isLt
  have hn : ¬ UScalar.cast .Usize (u32 i.val) ≥ Slice.len codec.BY_ID.to_slice := by
    change ¬ (Slice.len _).val ≤ _; rw [Slice.len_val]
    have hlen : (UScalar.cast .Usize (u32 i.val)).val < codec.BY_ID.val.length := by rw [codec.BY_ID.property]; exact hi
    exact Nat.not_le_of_lt hlen
  simp only [codec.encode_core_jet_code, lift, bind_tc_ok, slice_len_ok, hn, ↓reduceIte,
    array_index_eq _ _ hi, U32.cast_Usize_val_eq, h, path_at, row]

private theorem catalog : ∀ i : JetId, follows i 4 0#u32 (path i) = true := by decide +kernel

theorem encode_core_jet_code_refines (network : Bool) (i : JetId)
    (room : Room d p (coreJetWireCode network i).length) :
    ∃ out, codec.encode_core_jet_code (writer p) d network (u32 i.val) =
      ok (.Ok (), writer (p + (coreJetWireCode network i).length), out) ∧
      Writes d p (coreJetWireCode network i) out := by
  have hf : Emits (selector network) (fun w d => if network then w.put d 0#u32 1#u32 else ok (w, d)) := by
    cases network
    · exact emit_nil
    · exact emit_bit false
  obtain ⟨out, he, hw⟩ := hf.seq (path_refines (by decide) (catalog i)).1 d p room
  refine ⟨out, ?_, hw⟩
  rw [selected]; dsimp only at he
  rw [show u32 4 = 4#u32 from rfl] at he
  obtain ⟨⟨w', d'⟩, h, he⟩ := bind_success he
  simp only [h, bind_tc_ok, Std.uncurry] at he ⊢
  rw [he]; rfl

theorem decode_core_jet_code_refines (network : Bool) (i : JetId)
    (h : Reads d p (coreJetWireCode network i)) :
    codec.decode_core_jet_code (reader p) d network =
      ok (.Ok (u32 i.val), reader (p + (coreJetWireCode network i).length)) := by
  obtain ⟨ha, hb⟩ := h.split
  have hr := (path_refines (by decide) (catalog i)).2 d _ hb; rw [show u32 4 = 4#u32 from rfl] at hr
  cases network
  · change codec.decode_core_jet_code_loop (reader p) d 0#u32 4#u32 = _ at hr
    simp only [codec.decode_core_jet_code, Bool.false_eq_true, ↓reduceIte, bind_tc_ok, hr]; rfl
  · change codec.decode_core_jet_code_loop (reader (p + 1)) d 0#u32 4#u32 = _ at hr
    simp only [codec.decode_core_jet_code, ↓reduceIte, read_bit (b := false) ha, bind_tc_ok, Std.uncurry,
      show (u32 false.toNat != 0#u32) = false from rfl, Bool.false_eq_true, hr, coreJetWireCode,
      List.length_append, ← Nat.add_assoc]
    rfl

theorem core_jet_code_roundtrip (network : Bool) (i : JetId)
    (room : Room d p (coreJetWireCode network i).length) :
    ∃ out q, codec.encode_core_jet_code (writer p) d network (u32 i.val) = ok (.Ok (), writer q, out) ∧
      codec.decode_core_jet_code (reader p) out network = ok (.Ok (u32 i.val), reader q) :=
  let ⟨out, he, hw⟩ := encode_core_jet_code_refines network i room; ⟨out, _, he, decode_core_jet_code_refines network i hw.reads⟩

def digit (n : Nat) := if n = 0 then [] else [n]
def labels (a : Nat) := digit (a / 2^27 % 64) ++ digit (a / 2^21 % 64) ++ digit (a / 2^15 % 64) ++ digit (a / 2^9 % 64)
def RowSpec (x : Std.U32) : Prop := ∃ i : JetId, (x &&& 511#u32).val = i.val ∧ labels (x &&& ~~~511#u32).val = path i

private theorem row_ids : ∀ i : Fin 368,
    let x := codec.PATHS.val[i.val]'(by rw [codec.PATHS.property]; exact i.isLt)
    if h : (x &&& 511#u32).val < Simplicity.CoreJet.count then labels (x &&& ~~~511#u32).val = path ⟨_, h⟩ else False := by
  decide +kernel

theorem lower_bound_row (key : Std.U32) :
    ∃ x, codec.lower_bound key = ok x ∧ (RowSpec x ∨ x = core.num.U32.MAX) := by
  refine ⟨_, lower_eq key, ?_⟩
  unfold lower atRow; generalize search key 9 0#u32 368#u32 = idx
  by_cases h : idx.val < codec.PATHS.val.length
  · rw [List.getElem?_eq_getElem h]
    have hh := row_ids ⟨_, by rw [codec.PATHS.property] at h; exact h⟩
    dsimp only at hh
    split at hh
    · exact .inl ⟨⟨_, ‹_›⟩, rfl, hh⟩
    · contradiction
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt h)]; exact .inr rfl

private def Aligned (a : Std.U32) (k : Nat) := a.val < 2^30 ∧ ∃ v, a.val = 2^(9 + 6 * k) * v

private theorem advance_path {a n : Std.U32} (hk : k < 4) (ha : Aligned a (k + 1))
    (hn : n.val ≤ 63) (ht : k = 3 → n.val ≤ 7) :
    Aligned (insertLabel a n k) k ∧ (0 < n.val → labels (insertLabel a n k).val = labels a.val ++ [n.val]) := by
  obtain ⟨hb, v, hv⟩ := ha
  have hs : (shift k).val = 9 + 6 * k := by rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl|rfl|rfl|rfl <;> rfl
  have hx : n.val * 2^(9 + 6 * k) < 2^(9 + 6 * (k + 1)) := by
    rw [show 9 + 6 * (k + 1) = 6 + (9 + 6 * k) by omega, Nat.pow_add 2 6 (9 + 6 * k)]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  have hl : n.val * 2^(9 + 6 * k) < 2^32 := by rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl|rfl|rfl|rfl <;> omega
  have he : (insertLabel a n k).val = a.val + n.val * 2^(9 + 6 * k) := by
    unfold insertLabel; rw [UScalar.val_or]
    change _ ||| (n.bv <<< (shift k).val).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, UScalar.bv_toNat, hs, Nat.mod_eq_of_lt hl, hv, ← Nat.two_pow_add_eq_or_of_lt hx]
  rw [Aligned, he]; refine ⟨⟨?_, 64 * v + n.val, ?_⟩, fun hp => ?_⟩
  · rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl|rfl|rfl|rfl <;> omega
  · rw [hv, show 9 + 6 * (k + 1) = 6 + (9 + 6 * k) by omega, Nat.pow_add 2 6 (9 + 6 * k)]
    simp only [Nat.reducePow]; ring
  · unfold labels; rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl|rfl|rfl|rfl
    all_goals
      simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reducePow]
      repeat' first
        | rw [show (a.val + n.val * _) / 134217728 % 64 = a.val / 134217728 % 64 by omega]
        | rw [show (a.val + n.val * _) / 2097152 % 64 = a.val / 2097152 % 64 by omega]
        | rw [show (a.val + n.val * _) / 32768 % 64 = a.val / 32768 % 64 by omega]
        | rw [show (a.val + n.val * _) / 512 % 64 = a.val / 512 % 64 by omega]
        | rw [show (a.val + n.val * _) / _ % 64 = n.val by omega]
      simp only [digit, if_neg hp.ne']; split_ifs <;> first | rfl | omega

private theorem last_label {row key : Std.U32} (h : Aligned key 0)
    (he : (⟨row.bv.ushiftRight (shift 0).val⟩ : Std.U32) = ⟨key.bv.ushiftRight (shift 0).val⟩) : row &&& ~~~511#u32 = key := by
  have hm : (row &&& ~~~511#u32).bv = (row.bv >>> 9) <<< 9 := by
    change row.bv &&& ~~~(511#32) = _
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hmask : ∀ i : Fin 32, (~~~(511#32)).getLsbD i.val = decide (9 ≤ i.val) := by decide
    rw [BitVec.getLsbD_and, hmask ⟨i, hi⟩, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases hh : 9 ≤ i <;> simp [hh, hi]
  have hs : row.bv >>> 9 = key.bv >>> 9 := congrArg UScalar.bv he
  apply UScalar.eq_of_val_eq; change (row &&& ~~~511#u32).bv.toNat = _
  rw [hm, hs, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, UScalar.bv_toNat]
  obtain ⟨hb, v, hv⟩ := h
  change key.val / 512 * 512 % 2^32 = _; omega

private theorem next_step {r s : codec.BitReader} {a id : Std.U32} (hk : k < 4)
    (he : codec.decode_core_jet_code_loop r d a (u32 (k + 1)) = ok (s, id)) (hs : s.error = .None) :
    ∃ n t row, codec.natural r d = ok (n, t) ∧ n.val ≤ 63 ∧ (k = 3 → n.val ≤ 7) ∧
      (RowSpec row ∨ row = core.num.U32.MAX) ∧
      (⟨row.bv.ushiftRight (shift k).val⟩ : Std.U32) = ⟨(insertLabel a n k).bv.ushiftRight (shift k).val⟩ ∧
      (if row &&& ~~~511#u32 = insertLabel a n k then ok (t, row &&& 511#u32)
       else codec.decode_core_jet_code_loop t d (insertLabel a n k) (u32 k)) = ok (s, id) := by
  obtain ⟨⟨n, t⟩, hn, _⟩ := WP.spec_imp_exists (natural_total r d)
  obtain ⟨row, hr, hrow⟩ := lower_bound_row (insertLabel a n k)
  obtain ⟨u, hf, _⟩ := WP.spec_imp_exists (BitReader.fail_total t .Jet); have bad := fail_error hf
  have hb : k + 1 < 2^32 := by omega
  have sh := shl32 n (shift k) (shift_lt k); have us (x : Std.U32) := u32_shr_ok x (shift k) (shift_lt k)
  unfold insertLabel at hr; unfold shift at hr sh us
  rw [codec.decode_core_jet_code_loop, loop.eq_1] at he
  simp only [codec.decode_core_jet_code_loop.body.eq_def d r a (u32 (k + 1)), positive32 hb,
    ↓reduceIte, dec32 hb, hn, hf, bind_tc_ok, Std.uncurry, lift, u32_wrap_mul, u32_wrap_add, sh, us, hr] at he
  by_cases h63 : n > 63#u32
  · rw [if_pos h63] at he
    cases he; contradiction
  rw [if_neg h63] at he
  have ht : k = 3 → n.val ≤ 7 := by
    rintro rfl; by_contra! h
    rw [if_pos (show u32 3 = 3#u32 from rfl), if_pos (show n > 7#u32 from h)] at he
    cases he; contradiction
  refine ⟨n, t, row, hn, Nat.le_of_not_lt h63, ht, hrow, ?_⟩
  by_cases h3 : u32 k = 3#u32
  all_goals try
    have hk3 : k = 3 := (val32 (n := k) (by omega)).symm.trans (congrArg UScalar.val h3)
    rw [if_pos h3, if_neg (show ¬n > 7#u32 from Nat.not_lt.mpr (ht hk3))] at he
  all_goals try rw [if_neg h3] at he
  all_goals
    unfold insertLabel shift; split_ifs at he
    · cases he; contradiction
    all_goals
      rename_i hh heq
      simp only [bne_iff_ne, ne_eq, not_not] at hh
      simp only [heq, ↓reduceIte]; exact ⟨hh, he⟩

private theorem path_consumed {r s : codec.BitReader} {a id : Std.U32} (hk : k ≤ 4) (hp : 0 < k) (ha : Aligned a k)
    (run : codec.decode_core_jet_code_loop r d a (u32 k) = ok (s, id)) (hs : s.error = .None) :
    ∃ (i : JetId) (bs : List Bool), id = u32 i.val ∧ Consumes d r bs s ∧
      (labels a.val).flatMap encodeNatural ++ bs = (path i).flatMap encodeNatural := by
  induction k generalizing a r with
  | zero => cases hp
  | succ k ih =>
    obtain ⟨n, t, row, hn, hu, ht, hr, he, hx⟩ := next_step (Nat.lt_of_succ_le hk) run hs
    obtain ⟨ha', had⟩ := advance_path (Nat.lt_of_succ_le hk) ha hu ht
    split at hx <;> rename_i hrow
    · cases hx; obtain ⟨hpos, _, hh⟩ := natural_consumed hn hs
      rcases hr with ⟨i, hi, hspec⟩ | rfl
      · rw [hrow, had hpos] at hspec
        refine ⟨i, _, eq32 hi, hh, by simp only [← hspec, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]⟩
      · have hh := ha'.1
        rw [← hrow] at hh; exact absurd hh (by decide)
    · have hk' : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; exact hrow (last_label ha' he))
      obtain ⟨i, bs, hi, hb, hc⟩ := ih (by omega) hk' ha' hx
      obtain ⟨hpos, _, hh⟩ := natural_consumed hn hb.clean
      refine ⟨i, _, hi, hh.append hb, ?_⟩
      simpa only [had hpos, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] using hc

theorem decode_core_jet_code_sound {r s : codec.BitReader} {id : Std.U32} {network : Bool}
    (he : codec.decode_core_jet_code r d network = ok (.Ok id, s)) :
    ∃ i : JetId, id = u32 i.val ∧ Consumes d r (coreJetWireCode network i) s := by
  unfold codec.decode_core_jet_code at he
  obtain ⟨rr, h0, he⟩ := bind_success he; obtain ⟨⟨t, x⟩, ht, he⟩ := bind_success he
  dsimp only [Std.uncurry] at he
  split at he <;> cases he
  rename_i hs
  obtain ⟨i, bs, hi, hb, hp⟩ := path_consumed (k := 4) (a := 0#u32) (by decide) (by decide) ⟨by decide, 0, rfl⟩ ht hs
  change bs = (path i).flatMap encodeNatural at hp; subst bs
  refine ⟨i, hi, ?_⟩
  cases network
  · cases h0; exact hb
  · simp only [↓reduceIte] at h0
    obtain ⟨⟨v, u⟩, hv, h0⟩ := bind_success h0; dsimp only [Std.uncurry] at h0
    split at h0; · exact (fail_error h0 hb.clean).elim
    rename_i hz; cases h0
    have hh := (bits_consumed hv hb.clean).2
    simp only [bne_iff_ne, ne_eq, not_not] at hz
    rw [hz] at hh; exact hh.append hb

/-- Network chapters encode one-based offsets from a fixed catalog base. -/
theorem recover_network_id (base last : Std.U32) {i : Nat}
    (h : base.val ≤ i) (hl : i < last.val) (hi : i < 2^31) (q : Nat) :
    (do
      let u ← core.num.U32.wrapping_add base (u32 (i - base.val + 1))
      let k ← core.num.U32.wrapping_sub u 1#u32
      if k < last then ok (core.result.Result.Ok k, reader q)
      else ok (core.result.Result.Err codec.CodecError.Jet, reader q)) = ok (.Ok (u32 i), reader q) := by
  have h1 : (1#u32).val ≤ (u32 (i + 1)).val := by
    rw [val32 (by omega)]
    change 1 ≤ _; omega
  rw [add32, val32 (by omega), show base.val + (i - base.val + 1) = i + 1 by omega, bind_tc_ok,
    sub32 h1, val32 (by omega), bind_tc_ok]
  exact if_pos (show u32 i < last from (val32 (by omega)).trans_lt hl)

theorem network_id_bounds {r s : codec.BitReader} {id : Std.U32} (base last : Std.U32) {n : Std.U32}
    (hb : base.val < 2^31) (hn : 0 < n.val) (hu : n.val < 2^31)
    (e : (do
      let u ← core.num.U32.wrapping_add base n
      let k ← core.num.U32.wrapping_sub u 1#u32
      if k < last then ok (core.result.Result.Ok k, r)
      else ok (core.result.Result.Err codec.CodecError.Jet, r)) = ok (.Ok id, s)) :
    r = s ∧ id.val = base.val + n.val - 1 ∧ id.val < last.val := by
  have h1 : (1#u32).val ≤ (u32 (base.val + n.val)).val := by
    rw [val32 (by omega)]
    change 1 ≤ _; omega
  rw [add32, bind_tc_ok, sub32 h1, val32 (by omega), bind_tc_ok] at e
  split at e <;> cases e; exact ⟨rfl, val32 (by omega), by assumption⟩
end

section -- NetworkCodes (unified Elements & Bitcoin jet codes)
variable {d : Bytes} {p : Nat} {r s : codec.BitReader} {id : Std.U32}

private def netCount : Bool → Nat | true => Simplicity.ElementsJet.count | false => Simplicity.BitcoinJet.count
private def netChapter : Bool → Nat → Nat × Nat | true => elementsChapter | false => bitcoinChapter
private def netCode : (e : Bool) → Fin (netCount e) → List Bool | true => elementsJetCode | false => bitcoinJetCode
private def chapters : Bool → Std.U32 × Std.U32 × Std.U32 × Std.U32 × Std.U32
  | true => (368#u32, 403#u32, 412#u32, 421#u32, 471#u32)
  | false => (368#u32, 392#u32, 401#u32, 428#u32, 428#u32)

private theorem chapters_eq (e : Bool) : codec.network_chapters e = ok (chapters e) := by
  have he : UScalar.cast .U32 jets.elements.ELEMENTS_JET_COUNT = 471#u32 := by
    apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]
    unfold jets.elements.ELEMENTS_JET_COUNT; rfl
  have hb : UScalar.cast .U32 jets.bitcoin.BITCOIN_JET_COUNT = 428#u32 := by
    apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]
    unfold jets.bitcoin.BITCOIN_JET_COUNT; rfl
  cases e <;> simp only [codec.network_chapters, chapters, lift, bind_tc_ok, he, hb,
    jets.catalog.elements.JET_SIG_ALL_HASH, jets.catalog.elements.JET_CHECK_LOCK_HEIGHT,
    jets.catalog.elements.JET_ISSUANCE, jets.catalog.elements.JET_SCRIPT_CMR,
    jets.catalog.bitcoin.JET_SIG_ALL_HASH, jets.catalog.bitcoin.JET_CHECK_LOCK_HEIGHT,
    jets.catalog.bitcoin.JET_SCRIPT_CMR, ↓reduceIte, Bool.false_eq_true]

private theorem net_code_eq (e : Bool) (i : Fin (netCount e)) :
    netCode e i = if h : i.val < Simplicity.CoreJet.count then coreJetWireCode true ⟨i.val, h⟩
      else let (c, b) := netChapter e i.val; true :: (encodeNatural c ++ encodeNatural (i.val - b + 1)) := by
  cases e <;> rfl

private theorem net_select (e : Bool) (i : Fin (netCount e)) :
    (u32 i.val < (chapters e).1 ↔ i.val < Simplicity.CoreJet.count) ∧ ¬ u32 i.val ≥ (chapters e).2.2.2.2 ∧
    (if u32 i.val < (chapters e).2.1 then (1#u32, (chapters e).1)
     else if u32 i.val < (chapters e).2.2.1 then (2#u32, (chapters e).2.1)
     else if u32 i.val < (chapters e).2.2.2.1 then (3#u32, (chapters e).2.2.1)
     else (4#u32, (chapters e).2.2.2.1)) =
      (u32 (netChapter e i.val).1, u32 (netChapter e i.val).2) := by
  cases e <;> decide +revert +kernel

private theorem net_bounds (e : Bool) (i : Fin (netCount e)) (h : ¬ i.val < Simplicity.CoreJet.count) :
    let (c, b) := netChapter e i.val; 1 ≤ c ∧ c ≤ 4 ∧ b ≤ i.val ∧ i.val - b < 50 := by
  cases e <;> decide +revert +kernel

private theorem chapter_ite (p : Prop) [Decidable p] (x y : Std.U32 × Std.U32) :
    (if p then ok x else ok y : RustM _) = ok (if p then x else y) := by split <;> rfl

private theorem encode_net_refines (e : Bool) (i : Fin (netCount e)) (room : Room d p (netCode e i).length) :
    ∃ out, codec.encode_network_code (writer p) d (u32 i.val) e =
      ok (.Ok (), writer (p + (netCode e i).length), out) ∧ Writes d p (netCode e i) out := by
  obtain ⟨sel, hi, hs⟩ := net_select e i
  rw [net_code_eq] at room ⊢
  simp only [codec.encode_network_code, chapters_eq, bind_tc_ok, Std.uncurry]
  by_cases h : i.val < Simplicity.CoreJet.count
  · rw [dif_pos h] at room ⊢
    rw [if_pos (sel.mpr h)]; exact encode_core_jet_code_refines true ⟨_, h⟩ room
  rw [dif_neg h] at room ⊢; rw [if_neg (mt sel.mp h), if_neg hi]
  have hb := net_bounds e i h; obtain ⟨c, b, eq⟩ : ∃ c b, netChapter e i.val = (c, b) := ⟨_, _, rfl⟩
  rw [eq] at hs hb room ⊢; obtain ⟨_, hc, hl, hn⟩ := hb
  have hv : i.val < 471 := by cases e <;> exact lt_of_lt_of_le i.isLt (by decide)
  simp only [chapter_ite, hs, bind_tc_ok, Std.uncurry]
  have sub := sub32 (x := u32 i.val) (y := u32 b) (by rw [val32 (by omega), val32 (by omega)]; omega)
  rw [val32 (by omega), val32 (by omega)] at sub
  have inc := inc32 (u32 (i.val - b)); rw [val32 (by omega)] at inc
  have a := emit_nat_refines (u32 c); rw [val32 (by omega)] at a
  have z := emit_nat_refines (u32 (i.val - b + 1)); rw [val32 (by omega)] at z
  obtain ⟨out, he, hw⟩ := (emit_bit true).seq (a.seq z) d p room
  refine ⟨out, ?_, hw⟩
  dsimp only at he; rw [show u32 true.toNat = 1#u32 from rfl] at he
  obtain ⟨⟨_, _⟩, e1, he⟩ := bind_success he; obtain ⟨⟨_, _⟩, e2, he⟩ := bind_success he
  simp only [Std.uncurry, bind_tc_ok, sub, inc, e1, e2] at he ⊢
  rw [he]; rfl

private theorem decode_net_refines (e : Bool) (i : Fin (netCount e)) (h : Reads d p (netCode e i)) :
    codec.decode_network_code (reader p) d e = ok (.Ok (u32 i.val), reader (p + (netCode e i).length)) := by
  suffices he : codec.network_code (reader p) d e = ok (.Ok (u32 i.val), reader (p + (netCode e i).length)) by
    simp only [codec.decode_network_code, show (reader p).error = .None from rfl, he, bind_tc_ok, Std.uncurry]
  rw [net_code_eq] at h ⊢
  by_cases hi : i.val < Simplicity.CoreJet.count
  · rw [dif_pos hi] at h ⊢; obtain ⟨hf, ht⟩ := h.split
    simp only [codec.network_code, read_bit (b := false) hf, bind_tc_ok, Std.uncurry,
      show u32 false.toNat = 0#u32 from rfl, ↓reduceIte, coreJetWireCode, List.length_append, ← Nat.add_assoc]
    exact decode_core_jet_code_refines false ⟨i.val, hi⟩ ht
  have hb := net_bounds e i hi; obtain ⟨c, b, eq⟩ : ∃ c b, netChapter e i.val = (c, b) := ⟨_, _, rfl⟩
  rw [dif_neg hi, eq] at h ⊢
  rw [eq] at hb; obtain ⟨hc, hu, _, hn⟩ := hb
  obtain ⟨hf, ha⟩ := (show Reads d p ([true] ++ (encodeNatural c ++ encodeNatural (i.val - b + 1))) from h).split
  obtain ⟨ha, hz⟩ := ha.split
  have h1 := read_bit (b := true) hf; rw [show u32 true.toNat = 1#u32 from rfl] at h1
  simp only [List.length_singleton] at ha hz
  simp only [codec.network_code, chapters_eq, h1, natural_refines hc (by omega) ha,
    natural_refines (by omega : 1 ≤ i.val - b + 1) (by omega) hz, Std.uncurry, bind_tc_ok,
    if_neg (show 1#u32 ≠ 0#u32 by decide), List.length_cons, List.length_append]
  rw [show p + ((encodeNatural c).length + (encodeNatural (i.val - b + 1)).length + 1) =
    p + 1 + (encodeNatural c).length + (encodeNatural (i.val - b + 1)).length by omega]
  have hlt := i.isLt; unfold Simplicity.CoreJet.count at hi
  cases e
  all_goals
    dsimp only [netCount, Simplicity.ElementsJet.count, Simplicity.BitcoinJet.count] at hlt
    dsimp only [netChapter, elementsChapter, bitcoinChapter] at eq
    simp only [chapters] at *
    split_ifs at eq <;> cases eq
  all_goals
    apply recover_network_id
    all_goals first | omega | (simp only [show (368#u32).val = 368 from rfl, show (392#u32).val = 392 from rfl,
      show (401#u32).val = 401 from rfl, show (403#u32).val = 403 from rfl,
      show (412#u32).val = 412 from rfl, show (421#u32).val = 421 from rfl,
      show (428#u32).val = 428 from rfl, show (471#u32).val = 471 from rfl]; omega)

private theorem net_code_sound (e : Bool) (he : codec.network_code r d e = ok (.Ok id, s)) :
    ∃ i : Fin (netCount e), id = u32 i.val ∧ Consumes d r (netCode e i) s := by
  unfold codec.network_code at he
  obtain ⟨⟨v, t⟩, hv, he⟩ := bind_success he; dsimp only [Std.uncurry] at he
  split at he
  · subst v; obtain ⟨j, hi, hc⟩ := decode_core_jet_code_sound he
    refine ⟨⟨j.val, lt_trans j.isLt (by cases e <;> decide)⟩, hi, ?_⟩
    rw [net_code_eq, dif_pos j.isLt]; exact (bits_consumed hv hc.clean).2.append hc
  rename_i nz
  obtain ⟨⟨c, u⟩, hc, he⟩ := bind_success he; obtain ⟨⟨n, z⟩, hn, he⟩ := bind_success he
  simp only [chapters_eq, Std.uncurry, bind_tc_ok] at he
  have clean : z.error = .None := by
    cases hz : z.error with
    | none => rfl
    | some _ => simp only [hz] at he; split at he <;> (try split at he) <;> cases he
  obtain ⟨np, nu, nb⟩ := natural_consumed hn clean; obtain ⟨_, _, cb⟩ := natural_consumed hc nb.clean
  obtain ⟨vb, tag⟩ := bits_consumed hv cb.clean
  have one : v.val = 1 := by
    change v.val < 2 at vb
    have hnz : v.val ≠ 0 := fun e => nz (UScalar.eq_of_val_eq e)
    omega
  rw [one] at tag; have cons := tag.append (cb.append nb)
  have hx : z = s ∧ 368 ≤ id.val ∧ id.val < netCount e ∧ netChapter e id.val = (c.val, id.val + 1 - n.val) := by
    simp only [clean] at he
    cases e <;> (
      simp only [chapters, netCount, netChapter, Simplicity.ElementsJet.count, Simplicity.BitcoinJet.count] at he ⊢
      split at he)
    all_goals first
      | cases he
      | (obtain ⟨e', h1, h2⟩ := network_id_bounds _ _ (by decide) np nu he
         simp only [show (368#u32).val = 368 from rfl, show (403#u32).val = 403 from rfl, show (412#u32).val = 412 from rfl,
           show (421#u32).val = 421 from rfl, show (471#u32).val = 471 from rfl, show (392#u32).val = 392 from rfl,
           show (401#u32).val = 401 from rfl, show (428#u32).val = 428 from rfl] at h1 h2
         dsimp only [elementsChapter, bitcoinChapter]
         split_ifs <;> first | exact ⟨e', by omega, by omega, Prod.ext rfl (by dsimp; omega)⟩ | omega)
  obtain ⟨rfl, lo, hi, eq⟩ := hx; refine ⟨⟨id.val, hi⟩, eq32 rfl, ?_⟩
  have lower : 368 ≤ (netChapter e id.val).2 := by
    cases e <;> (dsimp only [netChapter, elementsChapter, bitcoinChapter]; split_ifs <;> decide)
  rw [eq] at lower; simp only [net_code_eq, Simplicity.CoreJet.count, dif_neg (Nat.not_lt.mpr lo), eq]
  rwa [show id.val - (id.val + 1 - n.val) + 1 = n.val by omega]

private theorem decode_net_sound (e : Bool) (he : codec.decode_network_code r d e = ok (.Ok id, s)) :
    ∃ i : Fin (netCount e), id = u32 i.val ∧ Consumes d r (netCode e i) s := by
  unfold codec.decode_network_code at he; split at he
  · obtain ⟨⟨res, _⟩, hb, he⟩ := bind_success he; dsimp only [Std.uncurry] at he
    cases res with
    | Ok _ => cases he; exact net_code_sound e hb
    | Err _ =>
      unfold codec.reject_network_code at he
      repeat' (obtain ⟨_, _, he⟩ := bind_success he; try dsimp only [Std.uncurry] at he)
      split at he <;> cases he
  · cases he

theorem encode_elements_jet_code_refines (i : ElementsId) (room : Room d p (elementsJetCode i).length) :
    ∃ out, codec.encode_elements_jet_code (writer p) d (u32 i.val) =
      ok (.Ok (), writer (p + (elementsJetCode i).length), out) ∧ Writes d p (elementsJetCode i) out :=
  encode_net_refines true i room

theorem encode_bitcoin_jet_code_refines (i : BitcoinId) (room : Room d p (bitcoinJetCode i).length) :
    ∃ out, codec.encode_bitcoin_jet_code (writer p) d (u32 i.val) =
      ok (.Ok (), writer (p + (bitcoinJetCode i).length), out) ∧ Writes d p (bitcoinJetCode i) out :=
  encode_net_refines false i room

theorem decode_elements_jet_code_refines (i : ElementsId) (h : Reads d p (elementsJetCode i)) :
    codec.decode_elements_jet_code (reader p) d = ok (.Ok (u32 i.val), reader (p + (elementsJetCode i).length)) :=
  decode_net_refines true i h

theorem decode_bitcoin_jet_code_refines (i : BitcoinId) (h : Reads d p (bitcoinJetCode i)) :
    codec.decode_bitcoin_jet_code (reader p) d = ok (.Ok (u32 i.val), reader (p + (bitcoinJetCode i).length)) :=
  decode_net_refines false i h

theorem elements_jet_code_roundtrip (i : ElementsId) (room : Room d p (elementsJetCode i).length) :
    ∃ out q, codec.encode_elements_jet_code (writer p) d (u32 i.val) = ok (.Ok (), writer q, out) ∧
      codec.decode_elements_jet_code (reader p) out = ok (.Ok (u32 i.val), reader q) :=
  let ⟨out, he, hw⟩ := encode_elements_jet_code_refines i room; ⟨out, _, he, decode_elements_jet_code_refines i hw.reads⟩

theorem bitcoin_jet_code_roundtrip (i : BitcoinId) (room : Room d p (bitcoinJetCode i).length) :
    ∃ out q, codec.encode_bitcoin_jet_code (writer p) d (u32 i.val) = ok (.Ok (), writer q, out) ∧
      codec.decode_bitcoin_jet_code (reader p) out = ok (.Ok (u32 i.val), reader q) :=
  let ⟨out, he, hw⟩ := encode_bitcoin_jet_code_refines i room; ⟨out, _, he, decode_bitcoin_jet_code_refines i hw.reads⟩

theorem decode_elements_jet_code_sound (he : codec.decode_elements_jet_code r d = ok (.Ok id, s)) :
    ∃ i : ElementsId, id = u32 i.val ∧ Consumes d r (elementsJetCode i) s :=
  decode_net_sound true he

theorem decode_bitcoin_jet_code_sound (he : codec.decode_bitcoin_jet_code r d = ok (.Ok id, s)) :
    ∃ i : BitcoinId, id = u32 i.val ∧ Consumes d r (bitcoinJetCode i) s :=
  decode_net_sound false he

def jetCount : codec.Profile → Nat
  | .Core _ => Simplicity.CoreJet.count | .Bitcoin => Simplicity.BitcoinJet.count | .Elements => 471

def jetCode : (p : codec.Profile) → Fin (jetCount p) → List Bool
  | .Core net => coreJetWireCode net | .Bitcoin => bitcoinJetCode | .Elements => elementsJetCode

theorem decode_jet_sound {profile : codec.Profile} (he : codec.decode_jet r d profile = ok (.Ok id, s)) :
    ∃ i : Fin (jetCount profile), id = u32 i.val ∧ Consumes d r (jetCode profile i) s := by
  cases profile with
  | Core net => exact decode_core_jet_code_sound (network := net) he
  | Bitcoin => exact decode_bitcoin_jet_code_sound he
  | Elements => exact decode_elements_jet_code_sound he

theorem encode_jet_refines (profile : codec.Profile) (i : Fin (jetCount profile))
    (room : Room d p (jetCode profile i).length) :
    ∃ out, codec.encode_jet (writer p) d profile (u32 i.val) =
      ok (.Ok (), writer (p + (jetCode profile i).length), out) ∧ Writes d p (jetCode profile i) out := by
  cases profile with
  | Core net => exact encode_core_jet_code_refines net i room
  | Bitcoin => exact encode_bitcoin_jet_code_refines i room
  | Elements => exact encode_elements_jet_code_refines i room

end

end SimplicityCore.Verification.Codec
