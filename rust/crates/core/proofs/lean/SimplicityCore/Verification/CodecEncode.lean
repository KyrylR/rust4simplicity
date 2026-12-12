/- Closing validates both the byte length and every final padding bit. -/
import SimplicityCore.Verification.CodecOrder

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
variable {d out : Bytes} {r : codec.BitReader}

private theorem matched_eq (h : Matched d out (8*d.length)) : out = d := by
  apply Subtype.ext
  apply List.ext_getElem h.len
  intro j hj hk
  apply UScalar.eq_of_val_eq
  apply congrArg BitVec.toNat
  apply BitVec.eq_of_getLsbD_eq
  intro k hlt
  change k < 8 at hlt
  have hh := h.bits (8*j+(7-k)) (by change j < d.length at hk; omega)
  simpa only [bitAt,show (8*j+(7-k))/8 = j by omega,show 7-(8*j+(7-k))%8 = k by omega,
    show j < out.length from hj,show j < d.length from hk,↓reduceDIte] using hh

private def pad (p : Std.U64) :=
  (⟨(0#u32).bv - (UScalar.cast .U32 p).bv⟩ : Std.U32) &&& 7#u32

private theorem pad_val (p : Std.U64) : (pad p).val = (8-p.val%8)%8 := by
  unfold pad
  rw [UScalar.val_and]
  change (0#32 - (UScalar.cast .U32 p).bv).toNat &&& (2^3-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_sub,UScalar.bv_toNat,UScalar.cast_val_eq]
  change (2^32 - p.val%2^32 + 0) % 2^32 % 8 = _
  omega

private theorem close_field (hsize : r.pos.val + 8 < 2^64)
    (he : codec.BitReader.close r d = ok (.Ok ())) :
    r.pos.val + (pad r.pos).val = 8*d.length ∧ Reads d r.pos.val (field 0 (pad r.pos).val) := by
  have hpad := pad_val r.pos
  have hmax : (core.num.U64.MAX - 8#u64) = ok (u64 (2^64-9)) := rfl
  simp only [codec.BitReader.close,slice_len_ok,bind_tc_ok,hmax,lift,u32_wrap_sub] at he
  split at he
  case h_2 => cases he
  rename_i hr
  obtain ⟨b,hb,he⟩ := bind_success he
  cases b
  · cases he
  have hf := fits_iff.mp hb
  rw [Slice.len_val] at hf
  have read (hp : 8*d.length < r.pos.val+8) :
      r.pos.val + (pad r.pos).val = 8*d.length ∧
      (∀ t, codec.BitReader.read r d (pad r.pos) = ok (.Ok 0#u32,t) →
        Reads d r.pos.val (field 0 (pad r.pos).val)) := by
    have hx : r.pos.val + (pad r.pos).val = 8*d.length := by omega
    refine ⟨hx,fun t ht => ?_⟩
    obtain ⟨v,hv,hh⟩ := field_exists (d := d) (p := r.pos.val) (k := (pad r.pos).val)
      ⟨by omega,by omega⟩
    have h := read_field (by omega) hv hh
    rw [clean_reader hr,← eq32 (x := pad r.pos) rfl,ht] at h
    have eq : 0#u32 = u32 v := core.result.Result.Ok.inj (congrArg Prod.fst (RustM.ok.inj h))
    have hz := congrArg UScalar.val eq
    have hlt : v < 2^32 := hv.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hv0 : v = 0 := (val32 hlt).symm.trans hz.symm
    rwa [hv0] at hh
  have hl : r.pos ≤ u64 (2^64-9) := by rw [UScalar.le_equiv,val64 (by decide)]; omega
  simp only [hl,↓reduceIte] at he
  obtain ⟨p,hp,he⟩ := bind_success he
  obtain ⟨b,hh,he⟩ := bind_success he
  cases b
  case true => cases he
  have hv : p.val = r.pos.val+8 := by
    rw [u64_wrap_add,ok.injEq] at hp
    rw [← hp]
    change (r.pos.bv+8#64).toNat = _
    rw [BitVec.toNat_add,UScalar.bv_toNat]; exact Nat.mod_eq_of_lt (by change r.pos.val+8 < 2^64; omega)
  have hne : 8*d.length < r.pos.val+8 := by
    by_contra! h
    rw [fits_ok (by rw [Slice.len_val,hv]; exact h)] at hh; cases hh
  specialize read hne
  obtain ⟨⟨res,t⟩,ht,he⟩ := bind_success he
  cases res with
  | Err _ => cases he
  | Ok v =>
    dsimp only [Std.uncurry] at he
    split at he <;> cases he
    subst v
    exact ⟨read.1,read.2 _ ht⟩

theorem close_length (hsize : r.pos.val + 8 < 2^64)
    (he : codec.BitReader.close r d = ok (.Ok ())) :
    r.pos.val ≤ 8*d.length ∧ 8*d.length < r.pos.val+8 := by
  have hl := (close_field hsize he).1
  have hp := pad_val r.pos
  omega

theorem finish_after_close (hsize : r.pos.val + 8 < 2^64)
    (he : codec.BitReader.close r d = ok (.Ok ())) (hm : Matched d out r.pos.val) :
    codec.BitWriter.finish (writer r.pos.val) out = ok (.Ok r.pos,d) := by
  obtain ⟨hl,hh⟩ := close_field hsize he
  have hsize : 8*d.length < 2^64 := by rw [← hl]; have := pad_val r.pos; omega
  let k := (pad r.pos).val
  have hk : k < 8 := by unfold k; rw [pad_val]; omega
  have hp : u64 r.pos.val = r.pos := UScalar.eq_of_val_eq (val64 r.pos.hBounds)
  have hroom : Room out r.pos.val k := by
    unfold Room k
    rw [hm.len,hl]
    exact ⟨le_rfl,hsize⟩
  obtain ⟨e,hput,hw⟩ := put_field 0#u32 (by omega : k ≤ 32) hroom
  have hc : Consumes d r (field 0 k) (reader (8*d.length)) := by
    refine ⟨?_,hh,by rw [field_length,hl]⟩
    unfold codec.BitReader.close at he
    split at he
    · assumption
    · cases he
  have hh' := hm.advance hc hw
  change Matched d e (u64 (8*d.length)).val at hh'
  rw [val64 hsize] at hh'
  have hout := matched_eq hh'
  subst e
  unfold k at hput
  rw [← eq32 (x := pad r.pos) rfl,hl] at hput
  have hf := fits_ok (n := Slice.len d) (p := u64 (8*d.length)) (by rw [Slice.len_val,val64 hsize])
  unfold pad writer at hput
  rw [hp] at hput
  simp only [codec.BitWriter.finish,writer,hp,lift,u32_wrap_sub,hput,
    bind_tc_ok,Std.uncurry,Bool.false_eq_true,↓reduceIte,slice_len_ok,hf]

end

section
/- The encoder independently checks the same structural rules on the exact wire slice. -/
variable {w : Wire} {d out out' : Bytes} {mode : codec.Mode} {network : Bool}
  {hidden : Slice Digest} {r r' : codec.BitWriter} {count left : Std.U32}
  {stack stack' : Slice Std.U32}

private theorem encode_tag {i n}
    (run : codec.encode_record r out d hidden mode (.Core network) i n = ok (.Ok (),r',out')) :
    ValidTag (.Core network) (record n) := by
  rw [codec.encode_record.eq_def,if_pos (show 0#u32 ≤ n.tag from Nat.zero_le _)] at run
  split at run
  · rename_i h
    exact .inl (le_trans (show n.tag.val ≤ 9 from h) (by decide))
  simp only [ValidTag,record]
  split at run
  · rename_i h; rw [h]; exact .inr (.inl rfl)
  · rename_i h; rw [h]; exact .inr (.inr (.inl rfl))
  · rename_i h
    obtain ⟨⟨_,_⟩,_,run⟩ := bind_success run
    simp only [Std.uncurry,codec.encode_jet,codec.encode_core_jet_code,lift,bind_tc_ok,slice_len_ok] at run
    split at run
    · cases run
    rename_i hlt
    rw [ge_iff_le,UScalar.le_equiv,U32.cast_Usize_val_eq,Slice.len_val] at hlt
    simp only [Array.to_slice,Slice.length,codec.BY_ID.property] at hlt
    exact .inr (.inr (.inr (.inr ⟨by rw [h]; rfl,Nat.lt_of_not_ge hlt⟩)))
  · rename_i h
    split at run
    · cases run
    rename_i hlt
    exact .inr (.inr (.inr (.inl ⟨by rw [h]; rfl,Nat.lt_of_not_ge hlt⟩)))
  · rename_i h; rw [h]; exact .inl le_rfl
  · cases run

private theorem encode_rows (hc : count.val = w.length) (hle : left.val ≤ count.val)
    (run : codec.encode_profile_loop w hidden d mode (.Core network) out count r left = ok (out',r',.Ok ())) :
    ∀ j (hj : j < w.length), count.val-left.val ≤ j →
      let n := record (w.val[j]'hj)
      ValidTag (.Core network) n ∧ ValidEdges (records w count.val) j n := by
  induction left using WellFounded.induction (measure (fun x : Std.U32 => x.val)).wf
      generalizing out r with
  | h left ih =>
    intro j hj hge
    have hp : 0 < left.val := by omega
    obtain ⟨next,hs,hn⟩ := u32_sub_ok (x := left) (y := 1#u32) hp
    change next.val = left.val-1 at hn
    let i := count.val-left.val
    have hi : i < w.length := by unfold i; omega
    have hv := val32 (n := i) (by have : count.val < 2^32 := count.hBounds; unfold i; omega)
    have hl : ¬ UScalar.cast .Usize (u32 i) ≥ Slice.len w := by
      rw [ge_iff_le,UScalar.le_equiv,U32.cast_Usize_val_eq,Slice.len_val,hv]; omega
    let n := w.val[i]'hi
    have hg : Slice.index_usize w (UScalar.cast .Usize (u32 i)) = ok n :=
      slice_index_eq w ((U32.cast_Usize_val_eq _).trans hv) hi
    obtain ⟨status,he,_⟩ := WP.spec_imp_exists (check_edges_total w (u32 i) n)
    obtain ⟨⟨res,r1,out1⟩,hr,_⟩ := WP.spec_imp_exists (encode_record_total r out d hidden mode (.Core network) (u32 i) n)
    rw [codec.encode_profile_loop,loop.eq_1] at run
    unfold i at hg hl he hr
    simp only [codec.encode_profile_loop.body.eq_def w hidden d mode (.Core network) count out r left,
      show left > 0#u32 from hp,↓reduceIte,hs,sub32 hle,lift,bind_tc_ok,slice_len_ok,
      hl,hg,he,hr,Std.uncurry] at run
    cases status with
    | Err _ => cases run
    | Ok _ =>
      cases res with
      | Err _ => cases run
      | Ok _ =>
        by_cases h : j = i
        · subst j
          refine ⟨encode_tag hr,?_⟩
          have hcheck := @check_edges_sound w (records w count.val) (u32 i) n he
          rw [hv] at hcheck
          exact hcheck (fun k hk => records_extends w count.val k (by omega))
        · exact ih next (show next.val < left.val by omega) (by omega) run j hj (by unfold i at h; omega)

theorem encode_wire_dag_sound {size}
    (run : codec.encode_wire_dag w hidden d mode network stack out = ok (.Ok size,stack',out')) :
    ValidWireDag (records w w.length) := by
  simp only [codec.encode_wire_dag, codec.encode_profile,slice_len_ok,lift,bind_tc_ok] at run
  split at run
  · cases run
  rename_i hb
  rw [gt_iff_lt,UScalar.lt_equiv,U32.cast_Usize_val_eq,Slice.len_val,
    show codec.DAG_LEN_MAX.val = 8000000 by unfold codec.DAG_LEN_MAX; decide] at hb
  let c := UScalar.cast .U32 (Slice.len w)
  have hc : c.val = w.length := by
    unfold c; rw [UScalar.cast_val_eq,Slice.len_val]
    exact Nat.mod_eq_of_lt (by change w.length < 2^32; omega)
  obtain ⟨⟨res,_⟩,hcan,run⟩ := bind_success run
  cases res with
  | Err _ => cases run
  | Ok _ =>
    obtain ⟨_,_,run⟩ := bind_success run
    obtain ⟨⟨_,_⟩,_,run⟩ := bind_success run
    obtain ⟨⟨_,_,st⟩,hl,run⟩ := bind_success run
    cases st with
    | Err _ => cases run
    | Ok _ =>
      obtain ⟨hp,hm,_,hroot,ho⟩ := canonical_sound hcan
      have rows := encode_rows hc le_rfl hl
      unfold c at hc
      rw [hc] at hp hm hroot ho rows
      have per (i n) (he : (records w w.length)[i]? = some n) :
          ValidTag (.Core network) n ∧ ValidEdges (records w w.length) i n := by
        have hi := (List.getElem?_eq_some_iff.mp he).choose
        rw [records_length le_rfl] at hi
        rw [records_extends w w.length i hi hi,Option.some.injEq] at he
        rw [← he]; exact rows i hi (by omega)
      refine ⟨?_,?_,fun i n he => (per i n he).2,?_,?_⟩
      · rw [records_length le_rfl]; exact ⟨hp,hm⟩
      · rwa [records_length le_rfl]
      · intro n hn
        obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hn
        exact (per i n ((List.getElem?_eq_getElem hi).trans (congrArg some he))).1
      · rwa [records_length le_rfl]

/-- A decoder can be given more scratch rows than it needs. Only its live
prefix is a program for the encoder, which takes an exact slice. -/
def liveWire (w : Wire) (count : Std.U32) : Wire :=
  ⟨w.val.take count.val,by rw [List.length_take]; exact (Nat.min_le_right ..).trans w.property⟩

/-- An output buffer of the original byte length may contain arbitrary data.
Re-encoding the live records reconstructs every byte, including final padding.
The bit length excludes that padding. -/
theorem profile_roundtrip {profile : codec.Profile} {wire : Wire} {h : Slice Digest} {used}
    (run : codec.decode_profile d mode profile wire h stack =
      ok (.Ok (count,used),w,hidden,stack'))
    (hout : out.length = d.length) :
    ∃ size, codec.encode_profile (liveWire w count) hidden d mode profile stack out =
      ok (.Ok size,stack',d) ∧ size.val ≤ 8*d.length ∧ 8*d.length < size.val+8 := by
  obtain ⟨_,hc,r1,s,hn,rows,hclose⟩ := decoded_rows run
  let z := liveWire w count
  have hag : Agrees w z count.val := fun _ hi => List.getElem?_take_of_lt hi
  obtain ⟨_,hmax,hw,_,_,hcan⟩ := canonical_replay hag hc
  have hz : z.length = count.val := by
    change (w.val.take count.val).length = _
    rw [List.length_take,Nat.min_eq_left hw]
  have hcast : UScalar.cast .U32 (Slice.len z) = count := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq,Slice.len_val,hz]
    exact Nat.mod_eq_of_lt count.hBounds
  have hle : ¬ Slice.len z > UScalar.cast .Usize codec.DAG_LEN_MAX := by
    rw [gt_iff_lt,UScalar.lt_equiv,Slice.len_val,hz,U32.cast_Usize_val_eq]
    unfold codec.DAG_LEN_MAX; exact Nat.not_lt.mpr hmax
  have hnat := (decode_natural_sound hn).2.2
  have hm : Matched d out (reader 0).pos.val :=
    ⟨hout,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  obtain ⟨a,ha,hw'⟩ := emit_nat_refines count out _ (hm.room hnat)
  obtain ⟨b,hb,hm'⟩ := (rows.2.2 z hag).2 a (hm.advance hnat hw')
  have hsize : s.pos.val + 8 < 2^64 := by
    have hp := rows.1
    rw [hnat.pos,show (reader 0).pos.val = 0 from rfl] at hp
    have := nat_size count
    omega
  have hf := finish_after_close hsize hclose hm'
  dsimp only at ha
  rw [← hnat.pos] at ha
  refine ⟨s.pos,?_,?_⟩
  · change codec.encode_profile z _ _ _ _ _ _ = _
    simp only [codec.encode_profile,lift,bind_tc_ok,slice_len_ok,hle,↓reduceIte,hcast,hcan,
      Std.uncurry,show codec.BitWriter.new 0#u64 = ok (writer (reader 0).pos.val) from rfl,ha,hb,hf]
  · exact close_length hsize hclose

theorem wire_dag_roundtrip {wire : Wire} {h : Slice Digest} {used}
    (run : codec.decode_wire_dag d mode network wire h stack =
      ok (.Ok (count,used),w,hidden,stack'))
    (hout : out.length = d.length) :
    ∃ size, codec.encode_wire_dag (liveWire w count) hidden d mode network stack out =
      ok (.Ok size,stack',d) ∧ size.val ≤ 8*d.length ∧ 8*d.length < size.val+8 :=
  profile_roundtrip (profile := .Core network) run hout

end

end SimplicityCore.Verification.Codec
