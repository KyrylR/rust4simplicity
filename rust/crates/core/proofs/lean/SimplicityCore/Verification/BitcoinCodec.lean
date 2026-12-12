import SimplicityCore.Spec.Jets.Bitcoin
import SimplicityCore.Verification.ElementsCodec

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common
open Simplicity.Codec
open simplicity_core jets.catalog.bitcoin

namespace SimplicityCore.Verification.Codec

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {d : Bytes} {p : Nat}

private theorem cutoff : UScalar.cast .U32 jets.bitcoin.BITCOIN_JET_COUNT = 428#u32 := by
  apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]; unfold jets.bitcoin.BITCOIN_JET_COUNT; rfl

private theorem select (i : BitcoinId) :
    (u32 i.val < JET_SIG_ALL_HASH ↔ i.val < Simplicity.CoreJet.count) ∧
    ¬ u32 i.val ≥ 428#u32 ∧
    (if u32 i.val < JET_CHECK_LOCK_HEIGHT then (1#u32,JET_SIG_ALL_HASH)
     else if u32 i.val < JET_SCRIPT_CMR then (2#u32,JET_CHECK_LOCK_HEIGHT)
     else (3#u32,JET_SCRIPT_CMR)) =
      (u32 (bitcoinChapter i.val).1,u32 (bitcoinChapter i.val).2) := by
  decide +revert +kernel

private theorem chapter_bounds (i : BitcoinId) (h : ¬ i.val < Simplicity.CoreJet.count) :
    let (c,b) := bitcoinChapter i.val
    1 ≤ c ∧ c ≤ 3 ∧ b ≤ i.val ∧ i.val-b < 27 := by
  decide +revert +kernel

theorem encode_bitcoin_jet_code_refines (i : BitcoinId) (room : Room d p (bitcoinJetCode i).length) :
    ∃ out, codec.encode_bitcoin_jet_code (writer p) d (u32 i.val) =
      ok (.Ok (),writer (p+(bitcoinJetCode i).length),out) ∧ Writes d p (bitcoinJetCode i) out := by
  obtain ⟨sel,hi,hs⟩ := select i
  unfold bitcoinJetCode at room ⊢
  unfold codec.encode_bitcoin_jet_code
  by_cases h : i.val < Simplicity.CoreJet.count
  · rw [dif_pos h] at room ⊢
    rw [if_pos (sel.mpr h)]
    exact encode_core_jet_code_refines true ⟨_,h⟩ room
  rw [dif_neg h] at room ⊢
  rw [if_neg (mt sel.mp h)]
  have hb := chapter_bounds i h
  obtain ⟨c,b,eq⟩ : ∃ c b, bitcoinChapter i.val = (c,b) := ⟨_,_,rfl⟩
  rw [eq] at hs hb room ⊢
  obtain ⟨_,hc,hl,hn⟩ := hb
  have hv : i.val < 428 := i.isLt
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
      else if u32 i.val < JET_SCRIPT_CMR then ok (2#u32,JET_CHECK_LOCK_HEIGHT)
      else ok (3#u32,JET_SCRIPT_CMR)) = (ok (u32 c,u32 b) : RustM _) := by
    split_ifs at hs ⊢ <;> exact congrArg ok hs
  dsimp only at he
  rw [show u32 true.toNat = 1#u32 from rfl] at he
  obtain ⟨⟨_,_⟩,e1,he⟩ := bind_success he
  obtain ⟨⟨_,_⟩,e2,he⟩ := bind_success he
  dsimp only [Std.uncurry] at he
  simp only [lift,cutoff,bind_tc_ok,if_neg hi,pick,Std.uncurry,sub,inc,e1,e2,he]
  rfl

private theorem recover (base last : Std.U32) {i : Nat}
    (h : base.val ≤ i) (hl : i < last.val) (hi : i < 428) (q : Nat) :
    (do
      let u ← core.num.U32.wrapping_add base (u32 (i-base.val+1))
      let k ← core.num.U32.wrapping_sub u 1#u32
      if k < last then ok (core.result.Result.Ok k,reader q)
      else ok (core.result.Result.Err codec.CodecError.Jet,reader q)) =
      ok (.Ok (u32 i),reader q) := by
  rw [add32,val32 (by omega),show base.val+(i-base.val+1) = i+1 by omega,bind_tc_ok,
    sub32 (by rw [val32 (by omega)]; change 1 ≤ _; omega),val32 (by omega),bind_tc_ok]
  exact if_pos (show u32 i < last from (val32 (by omega)).trans_lt hl)

private theorem bitcoin_code_ext (i : BitcoinId) (h : ¬ i.val < Simplicity.CoreJet.count)
    (bits : Reads d p (bitcoinJetCode i)) :
    codec.bitcoin_code (reader p) d = ok (.Ok (u32 i.val),reader (p+(bitcoinJetCode i).length)) := by
  have hb := chapter_bounds i h
  obtain ⟨c,b,eq⟩ : ∃ c b, bitcoinChapter i.val = (c,b) := ⟨_,_,rfl⟩
  rw [bitcoinJetCode,dif_neg h,eq] at bits ⊢
  rw [eq] at hb
  obtain ⟨hc,hu,_,hn⟩ := hb
  change Reads d p ([true] ++ (encodeNatural c ++ encodeNatural (i.val-b+1))) at bits
  obtain ⟨hf,ha⟩ := bits.split
  obtain ⟨ha,hz⟩ := ha.split
  have first := read_bit (b := true) hf
  have chapter := natural_refines hc (by omega) ha
  have index := natural_refines (by omega) (by omega) hz
  rw [show [true].length = 1 from rfl] at chapter index
  simp only [codec.bitcoin_code,first,Std.uncurry,bind_tc_ok,
    if_neg (show u32 true.toNat ≠ 0#u32 by decide),chapter,index,cutoff,lift,JET_SIG_ALL_HASH,JET_CHECK_LOCK_HEIGHT,JET_SCRIPT_CMR,List.length_cons,
    List.length_append]
  rw [show p + ((encodeNatural c).length + (encodeNatural (i.val-b+1)).length + 1) =
    p + 1 + (encodeNatural c).length + (encodeNatural (i.val-b+1)).length by omega]
  have hi : i.val < 428 := i.isLt
  unfold Simplicity.CoreJet.count at h
  unfold bitcoinChapter at eq
  split_ifs at eq <;> cases eq
  · exact recover 368#u32 392#u32 (Nat.le_of_not_lt h) (by assumption) hi _
  · exact recover 392#u32 401#u32 (Nat.le_of_not_lt (by assumption)) (by assumption) hi _
  · exact recover 401#u32 428#u32 (Nat.le_of_not_lt (by assumption)) hi hi _

theorem decode_bitcoin_jet_code_refines (i : BitcoinId) (h : Reads d p (bitcoinJetCode i)) :
    codec.decode_bitcoin_jet_code (reader p) d =
      ok (.Ok (u32 i.val),reader (p+(bitcoinJetCode i).length)) := by
  have he : codec.bitcoin_code (reader p) d =
      ok (.Ok (u32 i.val),reader (p+(bitcoinJetCode i).length)) := by
    by_cases hi : i.val < Simplicity.CoreJet.count
    · rw [bitcoinJetCode,dif_pos hi] at h ⊢
      obtain ⟨hf,ht⟩ := h.split
      have start := read_bit (b := false) hf
      simp only [codec.bitcoin_code,start,bind_tc_ok,Std.uncurry,
        show u32 false.toNat = 0#u32 from rfl,↓reduceIte]
      have tail := decode_core_jet_code_refines false ⟨i.val,hi⟩ ht
      rw [coreJetWireCode,List.length_append,← Nat.add_assoc]
      exact tail
    exact bitcoin_code_ext i hi h
  simp only [codec.decode_bitcoin_jet_code,show (reader p).error = .None from rfl,he,bind_tc_ok,
    Std.uncurry]

theorem bitcoin_jet_code_roundtrip (i : BitcoinId) (room : Room d p (bitcoinJetCode i).length) :
    ∃ out q, codec.encode_bitcoin_jet_code (writer p) d (u32 i.val) = ok (.Ok (),writer q,out) ∧
      codec.decode_bitcoin_jet_code (reader p) out = ok (.Ok (u32 i.val),reader q) := by
  obtain ⟨out,he,hw⟩ := encode_bitcoin_jet_code_refines i room
  exact ⟨out,_,he,decode_bitcoin_jet_code_refines i hw.reads⟩

variable {r s : codec.BitReader} {id : Std.U32}

private theorem bounded_id (base last : Std.U32) {n : Std.U32} (hb : base.val ≤ 401)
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

private theorem bitcoin_code_sound (he : codec.bitcoin_code r d = ok (.Ok id,s)) :
    ∃ i : BitcoinId, id = u32 i.val ∧ Consumes d r (bitcoinJetCode i) s := by
  unfold codec.bitcoin_code at he
  obtain ⟨⟨v,t⟩,hv,he⟩ := bind_success he
  dsimp only [Std.uncurry] at he
  split at he
  · rename_i h
    subst v
    obtain ⟨j,hi,hc⟩ := decode_core_jet_code_sound he
    have hh := (bits_consumed hv hc.clean).2
    refine ⟨⟨j.val,lt_trans j.isLt (by decide)⟩,hi,?_⟩
    rw [bitcoinJetCode,dif_pos j.isLt]; exact hh.append hc
  rename_i nz
  obtain ⟨⟨c,u⟩,hc,he⟩ := bind_success he
  obtain ⟨⟨n,z⟩,hn,he⟩ := bind_success he
  simp only [Std.uncurry,lift,cutoff,bind_tc_ok,JET_SIG_ALL_HASH,JET_CHECK_LOCK_HEIGHT,
    JET_SCRIPT_CMR] at he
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
  have hx : z = s ∧ 368 ≤ id.val ∧ id.val < 428 ∧
      bitcoinChapter id.val = (c.val,id.val+1-n.val) := by
    simp only [clean] at he
    split at he
    · obtain ⟨e,h1,h2⟩ := bounded_id 368#u32 392#u32 (by decide) np nu he
      change id.val = 368+n.val-1 at h1
      change id.val < 392 at h2
      rw [bitcoinChapter,if_pos h2]
      exact ⟨e,by omega,by omega,Prod.ext rfl (by dsimp; omega)⟩
    · obtain ⟨e,h1,h2⟩ := bounded_id 392#u32 401#u32 (by decide) np nu he
      change id.val = 392+n.val-1 at h1
      change id.val < 401 at h2
      rw [bitcoinChapter,if_neg (by omega),if_pos h2]
      exact ⟨e,by omega,by omega,Prod.ext rfl (by dsimp; omega)⟩
    · obtain ⟨e,h1,h2⟩ := bounded_id 401#u32 428#u32 (by decide) np nu he
      change id.val = 401+n.val-1 at h1
      change id.val < 428 at h2
      rw [bitcoinChapter,if_neg (by omega),if_neg (by omega)]
      exact ⟨e,by omega,h2,Prod.ext rfl (by dsimp; omega)⟩
    · cases he
  obtain ⟨rfl,lo,hi,eq⟩ := hx
  refine ⟨⟨id.val,hi⟩,eq32 rfl,?_⟩
  simp only [bitcoinJetCode,Simplicity.CoreJet.count,dif_neg (Nat.not_lt.mpr lo),eq]
  have lower : 368 ≤ (bitcoinChapter id.val).2 := by unfold bitcoinChapter; split_ifs <;> decide
  rw [eq] at lower
  dsimp only at lower ⊢
  rw [show id.val-(id.val+1-n.val)+1 = n.val by omega]
  exact tag.append (cb.append nb)

theorem decode_bitcoin_jet_code_sound
    (he : codec.decode_bitcoin_jet_code r d = ok (.Ok id,s)) :
    ∃ i : BitcoinId, id = u32 i.val ∧ Consumes d r (bitcoinJetCode i) s := by
  unfold codec.decode_bitcoin_jet_code at he
  split at he
  · obtain ⟨⟨res,t⟩,hb,he⟩ := bind_success he
    cases res with
    | Ok _ => cases he; exact bitcoin_code_sound hb
    | Err _ =>
      dsimp only [Std.uncurry] at he
      unfold codec.reject_network_code at he
      repeat' obtain ⟨_,_,he⟩ := bind_success he
      split at he <;> cases he
  · cases he

def jetCount : codec.Profile → Nat
  | .Core _ => Simplicity.CoreJet.count
  | .Bitcoin => Simplicity.BitcoinJet.count
  | .Elements => 471

def jetCode : (p : codec.Profile) → Fin (jetCount p) → List Bool
  | .Core net => coreJetWireCode net
  | .Bitcoin => bitcoinJetCode
  | .Elements => elementsJetCode

theorem decode_jet_sound {profile : codec.Profile}
    (he : codec.decode_jet r d profile = ok (.Ok id,s)) :
    ∃ i : Fin (jetCount profile), id = u32 i.val ∧ Consumes d r (jetCode profile i) s := by
  cases profile with
  | Core net => exact decode_core_jet_code_sound (network := net) he
  | Bitcoin => exact decode_bitcoin_jet_code_sound he
  | Elements => exact decode_elements_jet_code_sound he

theorem encode_jet_refines (profile : codec.Profile) (i : Fin (jetCount profile))
    (room : Room d p (jetCode profile i).length) :
    ∃ out, codec.encode_jet (writer p) d profile (u32 i.val) =
      ok (.Ok (),writer (p+(jetCode profile i).length),out) ∧ Writes d p (jetCode profile i) out := by
  cases profile with
  | Core net => exact encode_core_jet_code_refines net i room
  | Bitcoin => exact encode_bitcoin_jet_code_refines i room
  | Elements => exact encode_elements_jet_code_refines i room

end SimplicityCore.Verification.Codec
