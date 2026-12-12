/- Replaying a prefix only depends on the rows and hidden digests
already written. Each record extends an equal prefix of the output. -/
import SimplicityCore.Verification.CodecRecord
import SimplicityCore.Verification.CodecTags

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
structure Matched (d out : Bytes) (p : Nat) : Prop where
  len : out.length = d.length
  bits : ∀ j, j < p → bitAt out j = bitAt d j

variable {d out e : Bytes} {r s : codec.BitReader} {xs : List Bool}
  {w z : Wire} {i : Std.U32} {n : codec.WireNode}

theorem Matched.room (h : Matched d out r.pos.val) (hc : Consumes d r xs s) :
    Room out r.pos.val xs.length := by
  unfold Room; rw [h.len]; exact hc.reads.room

theorem Matched.advance (h : Matched d out r.pos.val) (hc : Consumes d r xs s)
    (hw : Writes out r.pos.val xs e) : Matched d e s.pos.val := by
  refine ⟨hw.len.trans h.len,fun j hj => ?_⟩
  by_cases hlt : j < r.pos.val
  · rw [hw.frame _ (.inl hlt),h.bits j hlt]
  rw [hc.pos] at hj
  have hidx : j - r.pos.val < xs.length := by omega
  have hh := (hw.reads.bits _ hidx).trans (hc.reads.bits _ hidx).symm
  rwa [Nat.add_sub_of_le (by omega)] at hh

private theorem recheck (h : Agrees w z i.val)
    (he : codec.check_edges w i n = ok (.Ok ())) :
    codec.check_edges z i n = ok (.Ok ()) := by
  have child (c : Std.U32) (hc : ¬ c ≥ i) (hw : ¬ UScalar.cast .Usize c ≥ Slice.len w) :
      ¬ UScalar.cast .Usize c ≥ Slice.len z ∧
      Slice.index_usize w (UScalar.cast .Usize c) = Slice.index_usize z (UScalar.cast .Usize c) := by
    rw [ge_iff_le,UScalar.le_equiv,U32.cast_Usize_val_eq,Slice.len_val] at hw ⊢
    have hi : c.val < w.length := Nat.lt_of_not_ge hw
    have hh := h c.val (Nat.lt_of_not_ge hc)
    rw [List.getElem?_eq_getElem hi] at hh
    obtain ⟨hz,hv⟩ := List.getElem?_eq_some_iff.mp hh
    exact ⟨Nat.not_le_of_lt hz,by
      rw [slice_index_eq w (U32.cast_Usize_val_eq c) hi,
        slice_index_eq z (U32.cast_Usize_val_eq c) hz,hv]⟩
  simp only [codec.check_edges,lift,bind_tc_ok,slice_len_ok] at he ⊢
  split at he
  · rename_i ht; rw [if_pos ht]
  rename_i ht
  split at he
  · cases he
  rename_i hl
  split at he
  · cases he
  rename_i hwl
  obtain ⟨hzl,el⟩ := child n.left hl hwl
  rw [if_neg ht,if_neg hl,if_neg hzl,← el]
  obtain ⟨a,ha,he⟩ := bind_success he
  rw [ha,bind_tc_ok]
  split at he
  · rename_i hbin
    split at he
    · cases he
    rename_i hr
    split at he
    · cases he
    rename_i hwr
    obtain ⟨hzr,er⟩ := child n.right hr hwr
    rw [if_pos hbin,if_neg hr,if_neg hzr,← er]
    exact he
  · rename_i hbin; rw [if_neg hbin]; exact he

def ReplayRows (d : Bytes) (mode : codec.Mode) (net : codec.Profile) (count left u : Std.U32)
    (w w' : Wire) (h h' : Slice Digest) (r s : codec.BitReader) : Prop :=
  s.pos.val ≤ r.pos.val + 2^33 * left.val ∧ Agrees h h' u.val ∧ ∀ z, Agrees w' z count.val →
    Agrees w z (count.val-left.val) ∧
    ∀ out, Matched d out r.pos.val → ∃ e,
      codec.encode_profile_loop z h' d mode net out count (writer r.pos.val) left =
        ok (e,writer s.pos.val,.Ok ()) ∧ Matched d e s.pos.val

theorem ReplayRows.step {mode net count left u u' w' h h' h1 t idx next}
    (hle : left.val ≤ count.val) (hn : 0 < left.val)
    (he : left - 1#u32 = ok next) (hv : next.val = left.val-1)
    (hidx : idx.val = count.val-left.val)
    (hw : idx.val < w.length)
    (hr : Replays d r t mode net (u32 (count.val-left.val)) n h h1 u u')
    (hc : codec.check_edges w (u32 (count.val-left.val)) n = ok (.Ok ()))
    (tail : ReplayRows d mode net count next u' (w.set idx n) w' h1 h' t s) :
    ReplayRows d mode net count left u w w' h h' r s := by
  obtain ⟨_,bs,hs,hbs,hh⟩ := hr
  obtain ⟨size,pref,tail⟩ := tail
  obtain ⟨hpre,emit⟩ := hh h' pref
  refine ⟨by rw [hs.pos] at size; omega,hpre,fun z hz => ?_⟩
  obtain ⟨hz',rest⟩ := tail z hz
  let k := count.val-left.val
  have hk : k < 2^32 := by have : count.val < 2^32 := count.hBounds; unfold k; omega
  have hag : Agrees w z k := by
    intro j hj
    rw [hz' _ (by unfold k at hj; omega),Slice.set_val_eq,List.getElem?_set,
      if_neg (show idx.val ≠ j by unfold k at hj; omega)]
  refine ⟨hag,fun out ho => ?_⟩
  have hget := hz' k (by unfold k; omega)
  rw [Slice.set_val_eq,List.getElem?_set,if_pos hidx,if_pos hw] at hget
  obtain ⟨hi,hni⟩ := List.getElem?_eq_some_iff.mp hget
  have hge : ¬ UScalar.cast .Usize (u32 k) ≥ Slice.len z := by
    rw [ge_iff_le,UScalar.le_equiv,U32.cast_Usize_val_eq,Slice.len_val,val32 hk]
    exact Nat.not_le_of_lt hi
  have hed := recheck (z := z) (by rw [val32 hk]; exact hag) hc
  have hget' : Slice.index_usize z (UScalar.cast .Usize (u32 k)) = ok n := by
    rw [slice_index_eq z ((U32.cast_Usize_val_eq _).trans (val32 hk)) hi,hni]
  obtain ⟨e,hem,hw'⟩ := emit out _ (ho.room hs)
  obtain ⟨b,hb,hm⟩ := rest e (ho.advance hs hw')
  dsimp only at hem
  rw [← hs.pos] at hem
  refine ⟨b,?_,hm⟩
  rw [codec.encode_profile_loop,loop.eq_1]
  unfold k at hget' hge
  simp only [codec.encode_profile_loop.body.eq_def z h' d mode net count out (writer r.pos.val) left,
    show left > 0#u32 from hn,↓reduceIte,sub32 hle,he,lift,slice_len_ok,bind_tc_ok,hge,
    hget',hed,hem,Std.uncurry]
  exact hb

end

section
/- Successful decoding checks every live row before advancing. -/
variable {d : Bytes} {wire wire' : Wire} {mode : codec.Mode} {network : codec.Profile}
  {hidden hidden' : Slice Digest} {r r' : codec.BitReader} {count left used used' : Std.U32}
  {stack stack' : Slice Std.U32}

private theorem decode_rows (hle : left.val ≤ count.val) (hmax : count.val ≤ U32.max)
    (hu : used.val ≤ count.val-left.val)
    (h : Checked network d wire (count.val - left.val))
    (run : codec.decode_profile_loop d mode network wire hidden r count left used =
      ok (wire',hidden',r',used')) (hr : r'.error = .None) :
    Checked network d wire' count.val ∧ ReplayRows d mode network count left used wire wire' hidden hidden' r r' := by
  induction left using WellFounded.induction (measure (fun x : Std.U32 => x.val)).wf
      generalizing wire hidden r used with
  | h left ih =>
    rw [codec.decode_profile_loop,loop.eq_1] at run
    by_cases hn : left > 0#u32
    · obtain ⟨next,he,hv⟩ := u32_sub_ok (x := left) (y := 1#u32) hn
      change next.val = left.val-1 at hv
      change 0 < left.val at hn
      let i := count.val-left.val
      have hi : i < 2^32 := by have : count.val < 2^32 := count.hBounds; unfold i; omega
      obtain ⟨⟨res,r1,hs,u⟩,hd,_⟩ := WP.spec_imp_exists (decode_record_total r d mode network (u32 i) hidden used)
      unfold i at hd
      simp only [codec.decode_profile_loop.body.eq_def d mode network count wire hidden r left used,
        show left > 0#u32 from hn,↓reduceIte,sub32 hle,he,bind_tc_ok,hd,Std.uncurry] at run
      cases res with
      | Err err =>
        obtain ⟨_,hf,_⟩ := WP.spec_imp_exists (BitReader.fail_total r1 err)
        simp only [hf,bind_tc_ok] at run; cases run; exact (fail_error hf hr).elim
      | Ok n =>
        obtain ⟨res,hc,_⟩ := WP.spec_imp_exists (check_edges_total wire (u32 i) n)
        unfold i at hc
        simp only [hc,bind_tc_ok] at run
        cases res with
        | Err err =>
          obtain ⟨_,hf,_⟩ := WP.spec_imp_exists (BitReader.fail_total r1 err)
          simp only [hf,bind_tc_ok] at run; cases run; exact (fail_error hf hr).elim
        | Ok _ =>
          simp only [lift,bind_tc_ok,slice_len_ok] at run
          let idx := UScalar.cast .Usize (u32 i)
          have hidx : idx.val = i := (U32.cast_Usize_val_eq _).trans (val32 hi)
          by_cases hbad : idx ≥ Slice.len wire
          · obtain ⟨_,hf,_⟩ := WP.spec_imp_exists (BitReader.fail_total r1 .Workspace)
            rw [if_pos hbad] at run
            simp only [hf,bind_tc_ok] at run; cases run; exact (fail_error hf hr).elim
          have hw : idx.val < wire.length := by
            rw [ge_iff_le,UScalar.le_equiv,Slice.len_val] at hbad; omega
          rw [if_neg hbad,slice_update_ok wire idx n hw,bind_tc_ok] at run
          have hh := h.set hidx (hidx.symm.trans_lt hw) (decode_record_span hd) (decode_record_tag hd) hc hi
          have hstep : count.val - left.val + 1 = count.val - next.val := by omega
          rw [hstep] at hh
          have hp := record_replay (by omega) hd
          have bound := hp.1
          obtain ⟨h1,h2⟩ := ih next (show next.val < left.val by omega) (by omega) (by omega) hh run
          exact ⟨h1,ReplayRows.step hle hn he hv hidx hw hp hc h2⟩
    · simp only [codec.decode_profile_loop.body.eq_def d mode network count wire hidden r left used,
        hn,↓reduceIte] at run
      cases run
      change ¬ 0 < left.val at hn
      rw [show count.val-left.val = count.val by omega] at h
      refine ⟨h,Nat.le_add_right ..,fun _ _ => rfl,fun z hz => ⟨?_,fun out ho => ⟨out,?_,ho⟩⟩⟩
      · rwa [show count.val-left.val = count.val by omega]
      · rw [codec.encode_profile_loop,loop.eq_1]
        simp only [codec.encode_profile_loop.body.eq_def _ _ _ _ _ _ _ _ left,
          if_neg (show ¬left > 0#u32 from hn)]

theorem decoded_rows
    (run : codec.decode_profile d mode network wire hidden stack =
      ok (.Ok (count,used),wire',hidden',stack')) :
    Checked network d wire' count.val ∧ codec.canonical wire' count stack = ok (.Ok (),stack') ∧
    ∃ r s, codec.decode_natural (reader 0) d = ok (.Ok count,r) ∧
      ReplayRows d mode network count count 0#u32 wire wire' hidden hidden' r s ∧
      codec.BitReader.close s d = ok (.Ok ()) := by
  unfold codec.decode_profile at run
  rw [show codec.BitReader.new 0#u64 = ok (reader 0) from rfl,bind_tc_ok] at run
  obtain ⟨⟨res,rr⟩,hn,run⟩ := bind_success run
  cases res with
  | Err _ => cases run
  | Ok n =>
    dsimp only [Std.uncurry] at run
    split at run
    · cases run
    split at run
    · cases run
    obtain ⟨_,_,run⟩ := bind_success run
    obtain ⟨⟨b,r⟩,hres,run⟩ := bind_success run
    cases b
    · cases run
    simp only [Std.uncurry,↓reduceIte,lift,slice_len_ok,bind_tc_ok] at run
    split at run
    · cases run
    split at run
    · cases run
    obtain ⟨⟨w,h,r1,u⟩,hl,run⟩ := bind_success run
    dsimp only [Std.uncurry] at run
    split at run
    · rename_i hr
      obtain ⟨⟨status,s⟩,hc,run⟩ := bind_success run
      cases status with
      | Err _ => cases run
      | Ok _ =>
        obtain ⟨status,hclose,run⟩ := bind_success run
        cases status <;> cases run
        have hp : r.error = .None := by
          simp only [codec.BitReader.reserve,lift,u64_wrap_add,bind_tc_ok] at hres
          obtain ⟨_,_,hres⟩ := bind_success hres
          split at hres <;> cases hres
          assumption
        have hs := (reserve_sound hres hp).2.1
        subst rr
        have hz : Checked network d wire (count.val-count.val) := by intro j _ hj; omega
        have h := decode_rows le_rfl (show count.val ≤ U32.max by rw [u32_max_eq]; exact Nat.le_of_lt_succ count.hBounds)
          (Nat.zero_le _) hz hl hr
        exact ⟨h.1,hc,_,_,hn,h.2,hclose⟩
    · cases run

theorem decode_profile_checked
    (run : codec.decode_profile d mode network wire hidden stack =
      ok (.Ok (count,used),wire',hidden',stack')) :
    Checked network d wire' count.val ∧ codec.canonical wire' count stack = ok (.Ok (),stack') :=
  ⟨(decoded_rows run).1,(decoded_rows run).2.1⟩

theorem decode_wire_dag_checked {net : Bool}
    (run : codec.decode_wire_dag d mode net wire hidden stack =
      ok (.Ok (count,used),wire',hidden',stack')) :
    Checked (.Core net) d wire' count.val ∧ codec.canonical wire' count stack = ok (.Ok (),stack') :=
  decode_profile_checked (network := .Core net) run

end

end SimplicityCore.Verification.Codec
