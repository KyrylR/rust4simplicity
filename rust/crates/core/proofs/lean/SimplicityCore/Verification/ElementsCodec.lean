import SimplicityCore.Verification.CodecJetInput

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common
open Simplicity.Codec
open simplicity_core jets.catalog.elements

namespace SimplicityCore.Verification.Codec

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

abbrev ElementsId := Fin 471

def elementsChapter (i : Nat) :=
  if i < 403 then (1,368) else if i < 412 then (2,403)
  else if i < 421 then (3,412) else (4,421)

def elementsJetCode (i : ElementsId) : List Bool :=
  if h : i.val < Simplicity.CoreJet.count then coreJetWireCode true ⟨i.val,h⟩
  else
    let (c,b) := elementsChapter i.val
    true :: (encodeNatural c ++ encodeNatural (i.val - b + 1))

variable {d : Bytes} {p : Nat}

private theorem cutoff : UScalar.cast .U32 jets.elements.ELEMENTS_JET_COUNT = 471#u32 := by
  apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]; unfold jets.elements.ELEMENTS_JET_COUNT; rfl

private theorem select (i : ElementsId) :
    (u32 i.val < JET_SIG_ALL_HASH ↔ i.val < Simplicity.CoreJet.count) ∧
    ¬ u32 i.val ≥ 471#u32 ∧
    (if u32 i.val < JET_CHECK_LOCK_HEIGHT then (1#u32,JET_SIG_ALL_HASH)
     else if u32 i.val < JET_ISSUANCE then (2#u32,JET_CHECK_LOCK_HEIGHT)
      else if u32 i.val < JET_SCRIPT_CMR then (3#u32,JET_ISSUANCE)
     else (4#u32,JET_SCRIPT_CMR)) =
      (u32 (elementsChapter i.val).1,u32 (elementsChapter i.val).2) := by
  decide +revert +kernel

private theorem chapter_bounds (i : ElementsId) (h : ¬ i.val < Simplicity.CoreJet.count) :
    let (c,b) := elementsChapter i.val
    1 ≤ c ∧ c ≤ 4 ∧ b ≤ i.val ∧ i.val-b < 50 := by
  decide +revert +kernel

theorem encode_elements_jet_code_refines (i : ElementsId) (room : Room d p (elementsJetCode i).length) :
    ∃ out, codec.encode_elements_jet_code (writer p) d (u32 i.val) =
      ok (.Ok (),writer (p+(elementsJetCode i).length),out) ∧ Writes d p (elementsJetCode i) out := by
  obtain ⟨sel,hi,hs⟩ := select i
  unfold elementsJetCode at room ⊢
  unfold codec.encode_elements_jet_code
  by_cases h : i.val < Simplicity.CoreJet.count
  · rw [dif_pos h] at room ⊢
    rw [if_pos (sel.mpr h)]
    exact encode_core_jet_code_refines true ⟨_,h⟩ room
  rw [dif_neg h] at room ⊢
  rw [if_neg (mt sel.mp h)]
  have hb := chapter_bounds i h
  obtain ⟨c,b,eq⟩ : ∃ c b, elementsChapter i.val = (c,b) := ⟨_,_,rfl⟩
  rw [eq] at hs hb room ⊢
  obtain ⟨_,hc,hl,hn⟩ := hb
  have hv : i.val < 471 := i.isLt
  have sub := sub32 (x := u32 i.val) (y := u32 b) (by rw [val32 (by omega),val32 (by omega)]; omega)
  rw [val32 (by omega),val32 (by omega)] at sub
  have inc := inc32 (u32 (i.val-b))
  rw [val32 (by omega)] at inc
  have a := emit_nat_refines (u32 c)
  have z := emit_nat_refines (u32 (i.val-b+1))
  rw [val32 (by omega)] at a
  rw [val32 (by omega)] at z
  obtain ⟨out,he,hw⟩ := (emit_bit true).seq (a.seq z) d p room
  refine ⟨out,?_,hw⟩
  have pick : (if u32 i.val < JET_CHECK_LOCK_HEIGHT then ok (1#u32,JET_SIG_ALL_HASH)
      else if u32 i.val < JET_ISSUANCE then ok (2#u32,JET_CHECK_LOCK_HEIGHT)
      else if u32 i.val < JET_SCRIPT_CMR then ok (3#u32,JET_ISSUANCE)
      else ok (4#u32,JET_SCRIPT_CMR)) = (ok (u32 c,u32 b) : RustM _) := by
    split_ifs at hs ⊢ <;> exact congrArg ok hs
  dsimp only at he
  rw [show u32 true.toNat = 1#u32 from rfl] at he
  obtain ⟨⟨_,_⟩,e1,he⟩ := bind_success he
  obtain ⟨⟨_,_⟩,e2,he⟩ := bind_success he
  dsimp only [Std.uncurry] at he
  simp only [lift,cutoff,bind_tc_ok,if_neg hi,pick,Std.uncurry,sub,inc,e1,e2,he]
  rfl

variable {r s : codec.BitReader} {id : Std.U32}

private theorem bounded_id (base last : Std.U32) {n : Std.U32} (hb : base.val ≤ 421)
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

private theorem elements_code_sound (he : codec.elements_code r d = ok (.Ok id,s)) :
    ∃ i : ElementsId, id = u32 i.val ∧ Consumes d r (elementsJetCode i) s := by
  unfold codec.elements_code at he
  obtain ⟨⟨v,t⟩,hv,he⟩ := bind_success he
  dsimp only [Std.uncurry] at he
  split at he
  · rename_i h
    subst v
    obtain ⟨j,hi,hc⟩ := decode_core_jet_code_sound he
    have hh := (bits_consumed hv hc.clean).2
    refine ⟨⟨j.val,lt_trans j.isLt (by decide)⟩,hi,?_⟩
    rw [elementsJetCode,dif_pos j.isLt]; exact hh.append hc
  rename_i nz
  obtain ⟨⟨c,u⟩,hc,he⟩ := bind_success he
  obtain ⟨⟨n,z⟩,hn,he⟩ := bind_success he
  simp only [Std.uncurry,lift,cutoff,bind_tc_ok,JET_SIG_ALL_HASH,JET_CHECK_LOCK_HEIGHT,
    JET_ISSUANCE,JET_SCRIPT_CMR] at he
  have clean : z.error = .None := by
    cases hz : z.error
    · rfl
    · simp only [hz] at he; split at he <;> cases he
  obtain ⟨np,nu,nb⟩ := natural_consumed hn clean
  obtain ⟨_,_,cb⟩ := natural_consumed hc nb.clean
  obtain ⟨vb,tag⟩ := bits_consumed hv cb.clean
  have one : v.val = 1 := by
    change v.val < 2 at vb
    have : v.val ≠ 0 := fun e => nz (UScalar.eq_of_val_eq e)
    omega
  rw [one] at tag
  have hx : z = s ∧ 368 ≤ id.val ∧ id.val < 471 ∧
      elementsChapter id.val = (c.val,id.val+1-n.val) := by
    simp only [clean] at he
    split at he
    · obtain ⟨e,h1,h2⟩ := bounded_id 368#u32 403#u32 (by decide) np nu he
      change id.val = 368+n.val-1 at h1
      change id.val < 403 at h2
      rw [elementsChapter,if_pos h2]
      exact ⟨e,by omega,by omega,Prod.ext rfl (by dsimp; omega)⟩
    · obtain ⟨e,h1,h2⟩ := bounded_id 403#u32 412#u32 (by decide) np nu he
      change id.val = 403+n.val-1 at h1
      change id.val < 412 at h2
      rw [elementsChapter,if_neg (by omega),if_pos h2]
      exact ⟨e,by omega,by omega,Prod.ext rfl (by dsimp; omega)⟩
    · obtain ⟨e,h1,h2⟩ := bounded_id 412#u32 421#u32 (by decide) np nu he
      change id.val = 412+n.val-1 at h1
      change id.val < 421 at h2
      rw [elementsChapter,if_neg (by omega),if_neg (by omega),if_pos h2]
      exact ⟨e,by omega,by omega,Prod.ext rfl (by dsimp; omega)⟩
    · obtain ⟨e,h1,h2⟩ := bounded_id 421#u32 471#u32 (by decide) np nu he
      change id.val = 421+n.val-1 at h1
      change id.val < 471 at h2
      rw [elementsChapter,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
      exact ⟨e,by omega,h2,Prod.ext rfl (by dsimp; omega)⟩
    · cases he
  obtain ⟨rfl,lo,hi,eq⟩ := hx
  refine ⟨⟨id.val,hi⟩,eq32 rfl,?_⟩
  simp only [elementsJetCode,Simplicity.CoreJet.count,dif_neg (Nat.not_lt.mpr lo),eq]
  have lower : 368 ≤ (elementsChapter id.val).2 := by unfold elementsChapter; split_ifs <;> decide
  rw [eq] at lower
  dsimp only at lower ⊢
  rw [show id.val-(id.val+1-n.val)+1 = n.val by omega]
  exact tag.append (cb.append nb)

theorem decode_elements_jet_code_sound
    (he : codec.decode_elements_jet_code r d = ok (.Ok id,s)) :
    ∃ i : ElementsId, id = u32 i.val ∧ Consumes d r (elementsJetCode i) s := by
  unfold codec.decode_elements_jet_code at he
  split at he
  · obtain ⟨⟨res,t⟩,hb,he⟩ := bind_success he
    cases res with
    | Ok _ => cases he; exact elements_code_sound hb
    | Err _ =>
      dsimp only [Std.uncurry] at he
      unfold codec.reject_network_code at he
      repeat' obtain ⟨_,_,he⟩ := bind_success he
      split at he <;> cases he
  · cases he

end SimplicityCore.Verification.Codec
