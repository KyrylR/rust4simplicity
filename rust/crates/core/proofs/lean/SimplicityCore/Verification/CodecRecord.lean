/- Local reversibility. A hidden record is replayed against any later
table that retains its digest. All other records use the program itself. -/
import SimplicityCore.Verification.CodecSpan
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

def Agrees {α} (a b : Slice α) (n : Nat) :=
  ∀ j, j < n → b.val[j]? = a.val[j]?

def Replays (d : Bytes) (r s : codec.BitReader) (mode : codec.Mode) (net : codec.Profile)
    (i : Std.U32) (n : codec.WireNode) (h h' : Slice Digest) (u u' : Std.U32) : Prop :=
  u'.val ≤ u.val + 1 ∧ ∃ xs, Consumes d r xs s ∧ xs.length ≤ 2^33 ∧
    ∀ z, Agrees h' z u'.val → Agrees h z u.val ∧
      EmitsOk xs (fun w o => codec.encode_record w o d z mode net i n)

variable {d : Bytes} {r s t : codec.BitReader} {i l a u u' width : Std.U32}
  {h h' : Slice Digest} {mode : codec.Mode} {net : codec.Profile} {n : codec.WireNode}

/-- A deliberately loose bound suffices to exclude cursor overflow even
for the maximum record count. Each suffix uses fewer than 32 bits. -/
theorem nat_size (x : Std.U32) : (encodeNatural x.val).length ≤ 129 := by
  suffices ∀ k v, v < 2^32 → (encodeLevels k v).length ≤ k*32 + 1 from this 4 x.val x.hBounds
  intro k
  induction k with
  | zero => intros; simp [encodeLevels]
  | succ k ih =>
    intro v hv
    rw [encodeLevels]
    split
    · simp
    have hl := (Nat.log2_lt (n := v) (by omega)).2 hv
    have := ih v.log2 (by omega)
    rw [List.length_cons,List.length_append,field_length]; omega

set_option maxRecDepth 4096 in
private theorem jet_size (net : codec.Profile) (j : Fin (jetCount net)) :
    (jetCode net j).length ≤ 512 := by
  cases net with
  | Bitcoin | Elements => decide +revert +kernel
  | Core net =>
    have h : ∀ i : JetId, ((path i).flatMap encodeNatural).length ≤ 511 := by decide +kernel
    have hs : (selector net).length ≤ 1 := by cases net <;> decide
    change (coreJetWireCode net j).length ≤ 512
    rw [coreJetWireCode,List.length_append]; exact Nat.add_le_add hs (h j)

private theorem tag_size (a : Nat) : (tagBits a).length ≤ 5 := by
  unfold tagBits; split_ifs <;> rw [field_length] <;> decide

private theorem tagged_size {a : Nat} {xs : List Bool} (h : xs.length ≤ 2^32 + 129) :
    (tagBits a ++ xs).length ≤ 2^33 := by
  rw [List.length_append]; have := tag_size a; omega

private theorem child_consumed (he : codec.child r d i = ok (l,s)) (hs : s.error = .None) :
    ∃ x, core.num.U32.wrapping_sub i l = ok x ∧ Consumes d r (encodeNatural x.val) s := by
  obtain ⟨⟨x,z⟩,hx,he⟩ := bind_success he
  obtain ⟨y,hy,he⟩ := bind_success he
  obtain ⟨b,hb,he⟩ := bind_success he
  cases he
  split at hy
  · exact (fail_error hy hs).elim
  rename_i h
  cases hy
  have hle : x.val ≤ i.val := Nat.le_of_not_lt h
  rw [sub32 hle,ok.injEq] at hb
  have hi : i.val < 2^32 := i.hBounds
  refine ⟨x,?_,(natural_consumed hx hs).2.2⟩
  rw [← hb,sub32 (by rw [val32 (by omega)]; omega),val32 (by omega),Nat.sub_sub_self hle,
    ← eq32 (x := x) rfl]

private theorem tag5 (ha : a.val ≤ 11) : tagBits a.val = field a.val 5 := by
  rw [tagBits,if_pos (by omega)]

private theorem short_record (ha : a ≤ 7#u32)
    (ht : t.error = .None → Consumes d r (tagBits a.val) t)
    {v : codec.BitReader} (hl : codec.child t d i = ok (l,v)) {b : Std.U32}
    (hr : (if a ≤ codec.DISCONNECT then do
        let (q,z) ← codec.child v d i
        ok (z,q)
      else ok (v,0#u32)) = ok (s,b))
    (hs : s.error = .None) :
    Replays d r s mode net i ⟨a,l,b⟩ h h u u := by
  have h9 : a ≤ 9#u32 := le_trans ha (by decide)
  have h8 : a < codec.IDEN := lt_of_le_of_lt ha (by unfold codec.IDEN; decide)
  rw [tag5 (a := a) (show a.val ≤ 11 from le_trans (show a.val ≤ 7 from ha) (by decide))] at ht
  refine ⟨by omega,?_⟩
  split at hr
  · rename_i hy
    obtain ⟨⟨q,z⟩,hq,hr⟩ := bind_success hr
    cases hr
    obtain ⟨y,he,hb⟩ := child_consumed hq hs
    obtain ⟨x,hx,hc⟩ := child_consumed hl hb.clean
    refine ⟨_,(ht hc.clean).append (hc.append hb),?_,fun w hw => ⟨hw,?_⟩⟩
    · simp only [List.length_append,field_length]
      have := nat_size x
      have := nat_size y
      omega
    simp only [codec.encode_record,show 0#u32 ≤ a from Nat.zero_le _,h9,h8,hy,↓reduceIte,
      hx,he,bind_tc_ok]
    exact (emit_field a (n := 5) (by decide)).thenOk
      ((emit_nat_refines x).thenOk (emit_nat_refines y).checked)
  · rename_i hy
    cases hr
    obtain ⟨x,hx,hc⟩ := child_consumed hl hs
    refine ⟨_,(ht hc.clean).append hc,?_,fun w hw => ⟨hw,?_⟩⟩
    · rw [List.length_append,field_length]; have := nat_size x; omega
    simp only [codec.encode_record,show 0#u32 ≤ a from Nat.zero_le _,h9,h8,hy,↓reduceIte,hx,
      bind_tc_ok,Std.uncurry]
    exact (emit_field a (n := 5) (by decide)).thenOk (emit_nat_refines x).checked

private theorem span_consumed {b : Bool}
    (hres : codec.BitReader.reserve r width d = ok (b,t))
    (hpos : (if b then do
        let left ← lift (UScalar.cast .U32 t.pos)
        let step ← lift (UScalar.cast .U64 width)
        let p ← core.num.U64.wrapping_add t.pos step
        let max ← lift (UScalar.cast .U64 core.num.U32.MAX)
        let z ← if p > max then codec.BitReader.fail {t with pos := p} .Offset
          else ok {t with pos := p}
        ok (z,left)
      else ok (t,0#u32)) = ok (s,l)) (hs : s.error = .None) :
    ∃ xs, Consumes d r xs s ∧ xs.length < 2^32 ∧ EmitsOk xs (fun w o => codec.copy_span w o d l width) := by
  cases b
  · cases hpos; exact (Bool.false_ne_true (reserve_sound hres hs).1).elim
  simp only [↓reduceIte,bind_tc_ok,u64_wrap_add,lift] at hpos
  obtain ⟨rr,hend,hpos⟩ := bind_success hpos
  cases hpos
  split at hend
  · exact (fail_error hend hs).elim
  rename_i hoff
  cases hend
  obtain ⟨_,rfl,hfit,hv⟩ := reserve_sound hres hs
  rw [gt_iff_lt,UScalar.lt_equiv,U32.cast_U64_val_eq,u32_max_val,hv] at hoff
  have hlt : t.pos.val + width.val < 2^32 := by omega
  have hl : (UScalar.cast .U32 t.pos).val = t.pos.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by change t.pos.val < 2^32; omega)
  let xs := List.ofFn fun j : Fin width.val => bitAt d (t.pos.val+j.val)
  have hlen : xs.length = width.val := List.length_ofFn
  have hread : Reads d t.pos.val xs := by
    refine ⟨by rw [hlen]; exact ⟨hfit,by omega⟩,fun j hj => ?_⟩
    simp [xs]
  refine ⟨xs,⟨hs,hread,?_⟩,by rw [hlen]; exact width.hBounds,copy_span_refines (by rwa [hl]) hlen⟩
  rw [hlen]
  have ep : (⟨t.pos.bv + (UScalar.cast .U64 width).bv⟩ : Std.U64) = u64 (t.pos.val+width.val) :=
    UScalar.eq_of_val_eq (hv.trans (val64 (by omega)).symm)
  change t.error = .None at hs
  unfold reader; rw [ep,hs]

private theorem hidden_record {a : Digest} (hc : Consumes d r (tagBits 12) t)
    (hd : Consumes d t (digestBits a) s) (hi : u.val < h.length) (hv : u'.val = u.val+1) :
    Replays d r s mode net i ⟨12#u32,u,0#u32⟩ h (h.set (UScalar.cast .Usize u) a) u u' := by
  refine ⟨hv.le,_,hc.append hd,tagged_size ?_,fun z hz => ⟨fun j hj => ?_,?_⟩⟩
  · rw [digest_length]; decide
  · rw [hz j (by omega),Slice.set_val_eq,List.getElem?_set,U32.cast_Usize_val_eq,if_neg (by omega)]
  · have hget := hz u.val (by omega)
    rw [Slice.set_val_eq,List.getElem?_set,U32.cast_Usize_val_eq,if_pos rfl,if_pos hi] at hget
    obtain ⟨hj,he⟩ := List.getElem?_eq_some_iff.mp hget
    have hge : ¬ UScalar.cast .Usize u ≥ Slice.len z := by
      rw [ge_iff_le,UScalar.le_equiv,U32.cast_Usize_val_eq,Slice.len_val]; exact Nat.not_le_of_lt hj
    simp only [codec.encode_record,if_pos (show 0#u32 ≤ 12#u32 by decide),
      if_neg (show ¬12#u32 ≤ 9#u32 by decide),lift,slice_len_ok,hge,↓reduceIte,bind_tc_ok,
      slice_index_eq z (U32.cast_Usize_val_eq u) hj,he]
    exact (emit_field 6#u32 (n := 4) (by decide)).thenOk (emit_digest a)

theorem record_replay (hu : u.val < U32.max)
    (run : codec.decode_record r d mode net i h u = ok (.Ok n,s,h',u')) :
    Replays d r s mode net i n h h' u u' := by
  obtain ⟨tag,t,he,ha,ht⟩ := tag_bound r d
  simp only [codec.decode_record,he,bind_tc_ok,Std.uncurry,
    show 0#u32 ≤ tag from Nat.zero_le _,↓reduceIte] at run
  split at run
  · rename_i h7
    obtain ⟨⟨l,v⟩,hl,run⟩ := bind_success run
    obtain ⟨⟨y,b⟩,hr,run⟩ := bind_success run
    dsimp only [Std.uncurry] at run
    split at run <;> cases run
    exact short_record h7 ht hl hr (by assumption)
  rename_i h7
  split at run
  · rename_i htag
    obtain ⟨⟨res,v⟩,hj,run⟩ := bind_success run
    cases res with
    | Err _ => cases run
    | Ok id =>
      dsimp only [Std.uncurry] at run
      split at run <;> cases run
      obtain ⟨j,rfl,hc⟩ := decode_jet_sound hj
      refine ⟨by omega,_,(ht hc.clean).append hc,tagged_size ?_,fun z hz => ⟨hz,?_⟩⟩
      · exact (jet_size net j).trans (by decide)
      simp only [codec.encode_record,if_pos (show 0#u32 ≤ 24#u32 by decide),
        if_neg (show ¬24#u32 ≤ 9#u32 by decide)]
      have ej : EmitsOk (jetCode net j) (fun w o => codec.encode_jet w o net (u32 j.val)) :=
        fun _ _ => encode_jet_refines net j
      exact (emit_field 3#u32 (n := 2) (by decide)).thenOk ej
  · rename_i htag
    obtain ⟨⟨res,v⟩,hd,run⟩ := bind_success run
    cases res with
    | Err _ => cases run
    | Ok a =>
      simp only [Std.uncurry,lift,bind_tc_ok,slice_len_ok] at run
      split at run
      · rename_i hi
        rw [UScalar.lt_equiv,U32.cast_Usize_val_eq,Slice.len_val] at hi
        obtain ⟨z,hz,hv⟩ := wrapping_add_no_wrap (x := u) (y := 1#u32) hu
        simp only [Slice.index_mut_usize,slice_index_eq h (U32.cast_Usize_val_eq u) hi,
          hz,bind_tc_ok,Std.uncurry] at run
        split at run <;> cases run
        have hc := digest_consumed hd
        exact hidden_record (ht hc.clean) hc hi hv
      · cases run
  · rename_i htag
    simp only [if_neg (show 16#u32 ≠ codec.FAIL by unfold codec.FAIL; decide)] at run
    obtain ⟨⟨rr,right,width⟩,hw,run⟩ := bind_success run
    obtain ⟨⟨b,t'⟩,hres,run⟩ := bind_success run
    obtain ⟨⟨v,left⟩,hpos,run⟩ := bind_success run
    dsimp only [Std.uncurry] at run
    split at run <;> cases run
    obtain ⟨xs,hc,hxs,hcopy⟩ := span_consumed hres hpos (by assumption)
    obtain ⟨⟨x,p⟩,hx,hw⟩ := bind_success hw
    obtain ⟨y,hy,hw⟩ := bind_success hw
    obtain ⟨z,hz,hw⟩ := bind_success hw
    simp only [lift,bind_tc_ok] at hw
    obtain ⟨_,hwidth,hw⟩ := bind_success hw
    cases hw
    split at hz
    · exact (fail_error hz hc.clean).elim
    rename_i h32
    cases hz
    obtain ⟨hp,_,hn⟩ := natural_consumed hx hc.clean
    have hinc : core.num.U32.wrapping_add right 1#u32 = ok x := by
      rw [sub32 (show (1#u32).val ≤ x.val from hp),ok.injEq] at hy
      rw [← hy,u32_wrap_add]
      congr 2
      change BitVec.ofNat 32 (x.val-1) + BitVec.ofNat 32 1 = _
      rw [← BitVec.ofNat_add,Nat.sub_add_cancel hp]
      exact congrArg UScalar.bv (eq32 (x := x) rfl).symm
    refine ⟨by omega,_,(ht hn.clean).append (hn.append hc),tagged_size ?_,fun z hz => ⟨hz,?_⟩⟩
    · rw [List.length_append]; have := nat_size x; omega
    simp only [codec.encode_record,if_pos (show 0#u32 ≤ 16#u32 by decide),
      if_neg (show ¬16#u32 ≤ 9#u32 by decide),h32,↓reduceIte,hinc,bind_tc_ok,lift,hwidth]
    exact (emit_field 2#u32 (n := 2) (by decide)).thenOk ((emit_nat_refines x).thenOk hcopy)
  · rename_i htag
    simp only [if_pos (show 10#u32 = codec.FAIL by unfold codec.FAIL; rfl)] at run
    obtain ⟨⟨rr,right,width⟩,hw,run⟩ := bind_success run
    obtain ⟨⟨b,t'⟩,hres,run⟩ := bind_success run
    obtain ⟨⟨v,left⟩,hpos,run⟩ := bind_success run
    dsimp only [Std.uncurry] at run
    split at run <;> cases run
    obtain ⟨xs,hc,hxs,hcopy⟩ := span_consumed hres hpos (by assumption)
    obtain ⟨z,hz,hw⟩ := bind_success hw
    cases hw
    cases mode
    · exact (fail_error hz hc.clean).elim
    · cases hz
      refine ⟨by omega,_,(ht hc.clean).append hc,tagged_size (by omega),fun z hz => ⟨hz,?_⟩⟩
      simp only [codec.encode_record,if_pos (show 0#u32 ≤ 10#u32 by decide),
        if_neg (show ¬10#u32 ≤ 9#u32 by decide),codec.FAIL]
      exact (emit_field 10#u32 (n := 5) (by decide)).thenOk hcopy
  · obtain ⟨_,hf,run⟩ := bind_success run
    split at run <;> cases run
    exact (fail_error hf (by assumption)).elim
  · rename_i h24 h12 h16 h10 h11
    split at run <;> cases run
    have hh : tag = 8#u32 ∨ tag = 9#u32 ∨ tag = 14#u32 := by
      have h8 : ¬ tag.val ≤ 7 := h7
      have a : tag.val ≠ 24 := fun e => h24 (UScalar.eq_of_val_eq e)
      have b : tag.val ≠ 12 := fun e => h12 (UScalar.eq_of_val_eq e)
      have c : tag.val ≠ 16 := fun e => h16 (UScalar.eq_of_val_eq e)
      have f : tag.val ≠ 10 := fun e => h10 (UScalar.eq_of_val_eq e)
      have g : tag.val ≠ 11 := fun e => h11 (UScalar.eq_of_val_eq e)
      rcases show tag.val = 8 ∨ tag.val = 9 ∨ tag.val = 14 by omega with v|v|v
      · exact .inl (UScalar.eq_of_val_eq v)
      · exact .inr (.inl (UScalar.eq_of_val_eq v))
      · exact .inr (.inr (UScalar.eq_of_val_eq v))
    refine ⟨by omega,_,ht (by assumption),le_trans (tag_size _) (by decide),fun z hz => ⟨hz,?_⟩⟩
    rcases hh with rfl|rfl|rfl
    · simp (config := {decide := true}) only [codec.encode_record,codec.IDEN,codec.DISCONNECT,
        ↓reduceIte,bind_tc_ok,Std.uncurry]
      exact (emit_field 8#u32 (n := 5) (by decide)).checked
    · simp (config := {decide := true}) only [codec.encode_record,codec.IDEN,codec.DISCONNECT,
        ↓reduceIte,bind_tc_ok,Std.uncurry]
      exact (emit_field 9#u32 (n := 5) (by decide)).checked
    · exact (emit_field 7#u32 (n := 4) (by decide)).checked

end SimplicityCore.Verification.Codec
