/- Every accepted sequence of switch labels is exactly a catalog path. -/
import SimplicityCore.Verification.CodecInput
import SimplicityCore.Verification.CodecJets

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

variable {d : Bytes} {r s : codec.BitReader} {a n id : Std.U32} {k : Nat}

private def shiftBy (k : Nat) : Std.U32 :=
  (⟨(u32 k).bv * (6#u32).bv + (9#u32).bv⟩ : Std.U32) &&& 31#u32

private def insertLabel (a n : Std.U32) (k : Nat) :=
  a ||| (⟨n.bv.shiftLeft (shiftBy k).val⟩ : Std.U32)

private def Aligned (a : Std.U32) (k : Nat) :=
  a.val < 2^30 ∧ ∃ v, a.val = 2^(9+6*k)*v

private theorem advance_path (hk : k < 4) (ha : Aligned a (k+1))
    (hn : n.val ≤ 63) (ht : k = 3 → n.val ≤ 7) :
    Aligned (insertLabel a n k) k ∧
      (0 < n.val → labels (insertLabel a n k).val = labels a.val ++ [n.val]) := by
  obtain ⟨hb,v,hv⟩ := ha
  have hs : (shiftBy k).val = 9+6*k := by
    rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl|rfl|rfl|rfl <;> rfl
  have hx : n.val * 2^(9+6*k) < 2^(9+6*(k+1)) := by
    rw [show 9+6*(k+1) = 6+(9+6*k) by omega,Nat.pow_add 2 6 (9+6*k)]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (show 0 < 2^(9+6*k) by positivity)
  have hl : n.val * 2^(9+6*k) < 2^32 := by
    rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl|rfl|rfl|rfl <;> omega
  have he : (insertLabel a n k).val = a.val + n.val * 2^(9+6*k) := by
    unfold insertLabel
    rw [UScalar.val_or]
    change _ ||| (n.bv <<< (shiftBy k).val).toNat = _
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,UScalar.bv_toNat,hs,
      Nat.mod_eq_of_lt hl,hv,← Nat.two_pow_add_eq_or_of_lt hx]
  rw [Aligned,he]
  refine ⟨⟨?_,64*v+n.val,?_⟩,fun hp => ?_⟩
  · rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl|rfl|rfl|rfl <;> omega
  · rw [hv,show 9+6*(k+1) = 6+(9+6*k) by omega,Nat.pow_add 2 6 (9+6*k)]
    simp only [Nat.reducePow]; ring
  · unfold labels
    rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl|rfl|rfl|rfl
    all_goals
      simp only [Nat.reduceMul,Nat.reduceAdd,Nat.reducePow]
      repeat' first
        | rw [show (a.val + n.val * _) / 134217728 % 64 = a.val / 134217728 % 64 by omega]
        | rw [show (a.val + n.val * _) / 2097152 % 64 = a.val / 2097152 % 64 by omega]
        | rw [show (a.val + n.val * _) / 32768 % 64 = a.val / 32768 % 64 by omega]

        | rw [show (a.val + n.val * _) / 512 % 64 = a.val / 512 % 64 by omega]
        | rw [show (a.val + n.val * _) / _ % 64 = n.val by omega]
      simp only [digit,if_neg hp.ne']
      split_ifs <;> first | rfl | omega

private theorem last_label {row key : Std.U32} (h : Aligned key 0)
    (he : (⟨row.bv.ushiftRight (shiftBy 0).val⟩ : Std.U32) =
      ⟨key.bv.ushiftRight (shiftBy 0).val⟩) : row &&& ~~~511#u32 = key := by
  have hm : (row &&& ~~~511#u32).bv = (row.bv >>> 9) <<< 9 := by
    change row.bv &&& ~~~(511#32) = _
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hmask : ∀ i : Fin 32, (~~~(511#32)).getLsbD i.val = decide (9 ≤ i.val) := by decide
    rw [BitVec.getLsbD_and, hmask ⟨i,hi⟩,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight]
    by_cases hh : 9 ≤ i
    · simp [hh,hi,Nat.add_sub_of_le hh]
    · simp [hh]
  have hs : row.bv >>> 9 = key.bv >>> 9 := congrArg UScalar.bv he
  apply UScalar.eq_of_val_eq
  change (row &&& ~~~511#u32).bv.toNat = _
  rw [hm,hs,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq,UScalar.bv_toNat]
  obtain ⟨hb,v,hv⟩ := h
  change key.val / 512 * 512 % 2^32 = _
  omega

private theorem next_step (hk : k < 4)
    (he : codec.decode_core_jet_code_loop r d a (u32 (k+1)) = ok (s,id)) (hs : s.error = .None) :
    ∃ n t row, codec.natural r d = ok (n,t) ∧ n.val ≤ 63 ∧ (k = 3 → n.val ≤ 7) ∧
      (RowSpec row ∨ row = core.num.U32.MAX) ∧
      (⟨row.bv.ushiftRight (shiftBy k).val⟩ : Std.U32) =
        ⟨(insertLabel a n k).bv.ushiftRight (shiftBy k).val⟩ ∧
      (if row &&& ~~~511#u32 = insertLabel a n k then ok (t,row &&& 511#u32)
       else codec.decode_core_jet_code_loop t d (insertLabel a n k) (u32 k)) = ok (s,id) := by
  obtain ⟨⟨n,t⟩,hn,_⟩ := WP.spec_imp_exists (natural_total r d)
  obtain ⟨row,hr,hrow⟩ := lower_bound_row (insertLabel a n k)
  obtain ⟨u,hf,_⟩ := WP.spec_imp_exists (BitReader.fail_total t .Jet)
  have bad := fail_error hf
  have hb : k+1 < 2^32 := by omega
  have hw : (shiftBy k).val < 32 := lt_of_le_of_lt (masked_lt _ _) (by decide)
  have sh := shl32 n (shiftBy k) hw
  have us (x : Std.U32) := u32_shr_ok x (shiftBy k) hw
  unfold insertLabel at hr
  unfold shiftBy at hr sh us
  rw [codec.decode_core_jet_code_loop,loop.eq_1] at he
  simp only [codec.decode_core_jet_code_loop.body.eq_def d r a (u32 (k+1)),positive32 hb,
    ↓reduceIte,dec32 hb,hn,hf,bind_tc_ok,Std.uncurry,lift,u32_wrap_mul,u32_wrap_add,sh,us,hr] at he
  by_cases h63 : n > 63#u32
  · rw [if_pos h63] at he; cases he; contradiction
  rw [if_neg h63] at he
  have ht : k = 3 → n.val ≤ 7 := by
    rintro rfl
    by_contra! h
    rw [if_pos (show u32 3 = 3#u32 from rfl),if_pos (show n > 7#u32 from h)] at he
    cases he; contradiction
  refine ⟨n,t,row,hn,Nat.le_of_not_lt h63,ht,hrow,?_⟩
  by_cases h3 : u32 k = 3#u32
  all_goals try
    have hk3 : k = 3 := (val32 (n := k) (by omega)).symm.trans (congrArg UScalar.val h3)
    rw [if_pos h3,if_neg (show ¬n > 7#u32 from Nat.not_lt.mpr (ht hk3))] at he
  all_goals try rw [if_neg h3] at he
  all_goals
    unfold insertLabel shiftBy
    split_ifs at he
    · cases he; contradiction
    all_goals
      rename_i hh heq
      simp only [bne_iff_ne,ne_eq,not_not] at hh
      simp only [heq,↓reduceIte]; exact ⟨hh,he⟩

private theorem path_consumed (hk : k ≤ 4) (hp : 0 < k) (ha : Aligned a k)
    (run : codec.decode_core_jet_code_loop r d a (u32 k) = ok (s,id)) (hs : s.error = .None) :
    ∃ (i : JetId) (bs : List Bool), id = u32 i.val ∧ Consumes d r bs s ∧
      (labels a.val).flatMap encodeNatural ++ bs = (path i).flatMap encodeNatural := by
  induction k generalizing a r with
  | zero => cases hp
  | succ k ih =>
    obtain ⟨n,t,row,hn,hu,ht,hr,he,hx⟩ := next_step (Nat.lt_of_succ_le hk) run hs
    obtain ⟨ha',had⟩ := advance_path (Nat.lt_of_succ_le hk) ha hu ht
    split at hx
    · rename_i hrow
      cases hx
      obtain ⟨hpos,_,hh⟩ := natural_consumed hn hs
      rcases hr with ⟨i,hi,hspec⟩ | rfl
      · rw [hrow,had hpos] at hspec
        refine ⟨i,_,eq32 hi,hh,?_⟩
        simp only [← hspec,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      · have hh := ha'.1
        rw [← hrow] at hh
        exact (absurd hh (by decide))
    · rename_i hrow
      have hk' : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; exact hrow (last_label ha' he))
      obtain ⟨i,bs,hi,hb,hc⟩ := ih (by omega) hk' ha' hx
      obtain ⟨hpos,_,hh⟩ := natural_consumed hn hb.clean
      refine ⟨i,_,hi,hh.append hb,?_⟩
      simpa only [had hpos,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        List.append_assoc] using hc

theorem decode_core_jet_code_sound {network : Bool}
    (he : codec.decode_core_jet_code r d network = ok (.Ok id,s)) :
    ∃ i : JetId, id = u32 i.val ∧ Consumes d r (coreJetWireCode network i) s := by
  unfold codec.decode_core_jet_code at he
  obtain ⟨rr,h0,he⟩ := bind_success he
  obtain ⟨⟨t,x⟩,ht,he⟩ := bind_success he
  dsimp only [Std.uncurry] at he
  split at he <;> cases he
  rename_i hs
  obtain ⟨i,bs,hi,hb,hp⟩ := path_consumed (k := 4) (a := 0#u32) (by decide) (by decide)
    ⟨by decide,0,rfl⟩ ht hs
  change bs = (path i).flatMap encodeNatural at hp
  subst bs
  refine ⟨i,hi,?_⟩
  cases network
  · cases h0; exact hb
  · simp only [↓reduceIte] at h0
    obtain ⟨⟨v,u⟩,hv,h0⟩ := bind_success h0
    dsimp only [Std.uncurry] at h0
    split at h0
    · exact (fail_error h0 hb.clean).elim
    rename_i hz
    cases h0
    have hh := (bits_consumed hv hb.clean (by intro h; contradiction)).2
    simp only [bne_iff_ne,ne_eq,not_not] at hz
    rw [hz] at hh
    exact hh.append hb

/-- Network chapters encode one-based offsets from a fixed catalog base. -/
theorem recover_network_id (base last : Std.U32) {i : Nat}
    (h : base.val ≤ i) (hl : i < last.val) (hi : i < 2^31) (q : Nat) :
    (do
      let u ← core.num.U32.wrapping_add base (u32 (i-base.val+1))
      let k ← core.num.U32.wrapping_sub u 1#u32
      if k < last then ok (core.result.Result.Ok k,reader q)
      else ok (core.result.Result.Err codec.CodecError.Jet,reader q)) =
      ok (.Ok (u32 i),reader q) := by
  rw [add32,val32 (by omega),show base.val+(i-base.val+1) = i+1 by omega,bind_tc_ok,
    sub32 (by rw [val32 (by omega)]; change 1 ≤ _; omega),val32 (by omega),bind_tc_ok]
  exact if_pos (show u32 i < last from (val32 (by omega)).trans_lt hl)

theorem network_id_bounds (base last : Std.U32) {n : Std.U32} (hb : base.val < 2^31)
    (hn : 0 < n.val) (hu : n.val < 2^31)
    (e : (do
      let u ← core.num.U32.wrapping_add base n
      let k ← core.num.U32.wrapping_sub u 1#u32
      if k < last then ok (core.result.Result.Ok k,r)
      else ok (core.result.Result.Err codec.CodecError.Jet,r)) = ok (.Ok id,s)) :
    r = s ∧ id.val = base.val+n.val-1 ∧ id.val < last.val := by
  rw [add32,bind_tc_ok,sub32 (by rw [val32 (by omega)]; change 1 ≤ _; omega),
    val32 (by omega),bind_tc_ok] at e
  split at e <;> cases e
  exact ⟨rfl,val32 (by omega),by assumption⟩

end SimplicityCore.Verification.Codec
