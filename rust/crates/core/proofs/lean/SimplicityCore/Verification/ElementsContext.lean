import SimplicityCore.Verification.ElementsCells

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common SimplicityCore.Verification.Sha256
open SimplicityCore.Verification.Merkle SimplicityCore.Verification.Jets
open SimplicityCore.Verification.Tx
open Simplicity (Ty ElementsJet CoreJet BitWidth Hash256 ctx8Ty)
open Simplicity.Tx Simplicity.Elements
open Simplicity.BitMachine (encode encode_length Cell)
open simplicity_core jets.elements jets.catalog.elements

namespace SimplicityCore.Verification.Elements

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {c : Cells} {r w : Std.U32} {env : ElementsRun}

open Simplicity (ctx8Decode ctx8Ty_bitSize)

private theorem blinded {b : (Ty.word 0).Sem} {x : (Ty.word 8).Sem}
    (hr : Fits c r 258) (hin : CellsMatch c r.val ([some false] ++ (encode b ++ encode x))) :
    ∃ a, read_conf c r = ok (.Ok (.Blinded (CoreJet.toBit b) a)) ∧
      read_amount c r = ok (.Ok (.Blinded (CoreJet.toBit b) a)) ∧
      bytesToHash256 a = CoreJet.toHash256 x := by
  unfold Fits at hr
  obtain ⟨p,ep,vp⟩ := wrapping_add_no_wrap (x := r) (y := 1#u32) (by change r.val+1 ≤ _; omega)
  obtain ⟨q,eq,vq⟩ := wrapping_add_no_wrap (x := r) (y := 2#u32) (by change r.val+2 ≤ _; omega)
  change p.val = r.val+1 at vp
  change q.val = r.val+2 at vq
  have tag : bitAt c r.val = false := hin 0 (by simp) false rfl
  have rest := hin.append_right
  rw [show r.val+[some false].length = p.val from vp.symm] at rest
  have bit := (cellsMatch_bit_iff _ _ _).mp rest.append_left
  have tail := rest.append_right
  rw [encode_length,Ty.word_bitSize,show p.val+2^0 = q.val by omega] at tail
  obtain ⟨a,ea,ha⟩ := read_hash_refines (r := q) (by unfold Fits; omega) tail
  have parity : ∀ t : Bool, ((if t then 1#u8 else 0#u8) != 0#u8) = t := by intro t; cases t <;> decide
  refine ⟨a,?_,?_,ha⟩ <;>
    simp only [read_conf,read_amount,read_bit_refines,if_pos (show r.val < 8*c.length by omega),
      if_pos (show p.val < 8*c.length by omega),bind_tc_ok,ep,eq,ea,bit,tag,parity,
      Bool.false_eq_true,↓reduceIte,show (0#u8 != 0#u8) = false by decide]

private theorem read_conf_refines (x : confTy.Sem) (hr : Fits c r 258)
    (hin : CellsMatch c r.val (encode x)) :
    ∃ a, read_conf c r = ok (.Ok a) ∧ confidential a = readConf x := by
  cases x with
  | inl t =>
    obtain ⟨a,ea,_,ha⟩ := blinded (b := t.1) (x := t.2) hr hin
    exact ⟨_,ea,by simp only [confidential,readConf,ha]⟩
  | inr x =>
    unfold Fits at hr
    obtain ⟨p,ep,vp⟩ := wrapping_add_no_wrap (x := r) (y := 1#u32) (by change r.val+1 ≤ _; omega)
    obtain ⟨q,eq,vq⟩ := wrapping_add_no_wrap (x := r) (y := 2#u32) (by change r.val+2 ≤ _; omega)
    change p.val = r.val+1 at vp
    change q.val = r.val+2 at vq
    change CellsMatch c r.val ([some true,none] ++ encode x) at hin
    have tag : bitAt c r.val = true := hin 0 (by simp) true rfl
    have tail := hin.append_right
    rw [show r.val+[some true,none].length = q.val from vq.symm] at tail
    obtain ⟨a,ea,ha⟩ := read_hash_refines (r := q) (by unfold Fits; omega) tail
    refine ⟨.Explicit a,?_,by simp only [confidential,readConf,ha]⟩
    simp only [read_conf,read_bit_refines,if_pos (show r.val < 8*c.length by omega),
      if_pos (show p.val < 8*c.length by omega),bind_tc_ok,ep,eq,ea,tag,↓reduceIte,
      show (1#u8 != 0#u8) = true by decide]

private theorem read_amount_refines (x : amountTy.Sem) (hr : Fits c r 258)
    (hin : CellsMatch c r.val (encode x)) :
    ∃ v, read_amount c r = ok (.Ok v) ∧ value v = readAmount x := by
  cases x with
  | inl t =>
    obtain ⟨a,_,ea,ha⟩ := blinded (b := t.1) (x := t.2) hr hin
    exact ⟨_,ea,by simp only [value,readAmount,ha]⟩
  | inr n =>
    unfold Fits at hr
    obtain ⟨p,ep,vp⟩ := wrapping_add_no_wrap (x := r) (y := 194#u32) (by change r.val+194 ≤ _; omega)
    change p.val = r.val+194 at vp
    change CellsMatch c r.val ((some true :: List.replicate 193 none) ++ encode n) at hin
    have tag : bitAt c r.val = true := hin 0 (by simp) true rfl
    have tail := hin.append_right
    rw [show r.val+(some true :: List.replicate 193 none).length = p.val from vp.symm] at tail
    have en := read_uint_refines .w64 n (r := p) (by change p.val+64 ≤ _; omega) tail
    refine ⟨.Explicit (widen (BitWidth.w64.read n)),?_,?_⟩
    · simp only [read_amount,read_bit_refines,if_pos (show r.val < 8*c.length by omega),
        bind_tc_ok,ep,tag,↓reduceIte,show (1#u8 != 0#u8) = true by decide]
      rw [show 64#u32 = width .w64 from rfl,en,bind_tc_ok]
    · exact congrArg Simplicity.Elements.Amount.explicit (BitVec.eq_of_toNat_eq (widen_val _))

/-- Even an absent peg-in has 256 readable padding cells. No bit of that
padding contributes to the digest. -/
private theorem word_at (c : Cells) (k n : Nat) :
    ∃ x : (Ty.word n).Sem, CellsMatch c k (encode x) := by
  induction n generalizing k with
  | zero =>
    refine ⟨CoreJet.ofBit (bitAt c k),(cellsMatch_bit_iff ..).mpr ?_⟩
    cases bitAt c k <;> rfl
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih k
    obtain ⟨b,hb⟩ := ih (k+(encode a).length)
    exact ⟨(a,b),ha.append hb⟩

private theorem pegin (x : (opt (.word 8)).Sem) (hr : Fits c r 257)
    (hin : CellsMatch c r.val (encode x)) :
    ∃ b p a, jets.read_bit c r = ok (.Ok b) ∧ core.num.U32.wrapping_add r 1#u32 = ok p ∧
      jets.tx.read_hash c p = ok (.Ok a) ∧ optHash ⟨b != 0#u8,a⟩ = readOptHash x := by
  unfold Fits at hr
  obtain ⟨p,ep,vp⟩ := wrapping_add_no_wrap (x := r) (y := 1#u32) (by change r.val+1 ≤ _; omega)
  change p.val = r.val+1 at vp
  rw [read_bit_refines,if_pos (show r.val < 8*c.length by omega)]
  cases x with
  | inl _ =>
    have tag : bitAt c r.val = false := hin 0 (by rw [encode_length]; decide) false rfl
    obtain ⟨y,hy⟩ := word_at c p.val 8
    obtain ⟨a,ea,_⟩ := read_hash_refines (r := p) (by unfold Fits; omega) hy
    rw [tag]
    exact ⟨_,_,_,rfl,ep,ea,rfl⟩
  | inr y =>
    change CellsMatch c r.val ([some true] ++ encode y) at hin
    have tag : bitAt c r.val = true := hin 0 (by simp) true rfl
    have tail := hin.append_right
    rw [show r.val+[some true].length = p.val from vp.symm] at tail
    obtain ⟨a,ea,ha⟩ := read_hash_refines (r := p) (by unfold Fits; omega) tail
    rw [tag]
    exact ⟨_,_,_,rfl,ep,ea,congrArg some ha⟩

theorem point_context (x : ctx8Ty.Sem) (a : (opt (.word 8)).Sem) (t : (Ty.word 8).Sem)
    (v : (Ty.word 5).Sem) (hr : Fits c r 1375) (hw : Fits c w 830)
    (hin : CellsMatch c r.val (encode x ++ (encode a ++ (encode t ++ encode v)))) :
    JetResult c w (update_context 396#u32 c r w)
      (extend x (optBytes (readOptHash a) ++ outpointBytes (CoreJet.toHash256 t) (CoreJet.toU32 v))) := by
  unfold Fits at hr
  have h := read_ctx8_refines x (by omega) hin.append_left
  unfold update_context extend
  cases e : ctx8Decode x <;> rw [e] at h
  · rw [h,bind_tc_ok]; rfl
  obtain ⟨ctx,ec,hc⟩ := h
  obtain ⟨p,ep,vp⟩ := wrapping_add_no_wrap (x := r) (y := 830#u32) (by change r.val+830 ≤ _; omega)
  change p.val = r.val+830 at vp
  obtain ⟨q,eq,vq⟩ := wrapping_add_no_wrap (x := p) (y := 257#u32) (by change p.val+257 ≤ _; omega)
  obtain ⟨u,eu,vu⟩ := wrapping_add_no_wrap (x := p) (y := 513#u32) (by change p.val+513 ≤ _; omega)
  change q.val = p.val+257 at vq
  change u.val = p.val+513 at vu
  have tail := hin.append_right
  rw [encode_length,ctx8Ty_bitSize,← vp] at tail
  obtain ⟨b,s,d,eb,es,ed,hd⟩ := pegin a (by unfold Fits; omega) tail.append_left
  have pt := tail.append_right
  rw [encode_length,show (opt (.word 8)).bitSize = 257 from rfl,← vq] at pt
  obtain ⟨t',et,ht⟩ := read_hash_refines (r := q) (by unfold Fits; omega) pt.append_left
  have num := pt.append_right
  rw [encode_length,Ty.word_bitSize,show q.val+2^8 = u.val by omega] at num
  obtain ⟨n,en,hn⟩ := read32 (r := u) (by unfold Fits; omega) num
  obtain ⟨z,ez,hz⟩ := WP.spec_imp_exists (append_opt_refines (start hc) ⟨b != 0#u8,d⟩)
  obtain ⟨k,ek,hk⟩ := WP.spec_imp_exists (append_outpoint_refines hz t' n)
  rw [← append_bytes,hd,ht,hn] at hk
  simp only [ec,ep,eb,es,ed,eq,et,eu,en,ez,ek,bind_tc_ok,Option.bind_some]
  refine publish hc.valid ?_ hk hw
  cases readOptHash a <;> simp only [optBytes,outpointBytes,List.length_append,List.length_cons,
    List.length_nil,Hash256.toBytes_length,Hash256.wordToBytes] <;> decide

theorem value_context (x : ctx8Ty.Sem) (a : confTy.Sem) (v : amountTy.Sem)
    (hr : Fits c r 1346) (hw : Fits c w 830)
    (hin : CellsMatch c r.val (encode x ++ (encode a ++ encode v))) :
    JetResult c w (update_context 397#u32 c r w) (extend x (valueBytes (readConf a) (readAmount v))) := by
  unfold Fits at hr
  have h := read_ctx8_refines x (by omega) hin.append_left
  unfold update_context extend
  cases e : ctx8Decode x <;> rw [e] at h
  · rw [h,bind_tc_ok]; rfl
  obtain ⟨ctx,ec,hc⟩ := h
  obtain ⟨p,ep,vp⟩ := wrapping_add_no_wrap (x := r) (y := 830#u32) (by change r.val+830 ≤ _; omega)
  change p.val = r.val+830 at vp
  obtain ⟨q,eq,vq⟩ := wrapping_add_no_wrap (x := p) (y := 258#u32) (by change p.val+258 ≤ _; omega)
  change q.val = p.val+258 at vq
  have tail := hin.append_right
  rw [encode_length,ctx8Ty_bitSize,← vp] at tail
  obtain ⟨a',ea,ha⟩ := read_conf_refines a (by unfold Fits; omega) tail.append_left
  have rest := tail.append_right
  rw [encode_length,show confTy.bitSize = 258 from rfl,← vq] at rest
  obtain ⟨v',ev,hv⟩ := read_amount_refines v (r := q) (by unfold Fits; omega) rest
  obtain ⟨z,ez,hz⟩ := WP.spec_imp_exists (append_value_refines (start hc) a' v')
  rw [ha,hv] at hz
  simp only [ec,ep,ea,eq,ev,ez,bind_tc_ok,Option.bind_some]
  refine publish hc.valid ?_ hz hw
  cases readConf a <;> cases readAmount v <;>
    simp [valueBytes,amountBytes,confBytes,Hash256.toBytes_length,Simplicity.SHA256.u64ToBeBytes]

theorem nonce_context (x : ctx8Ty.Sem) (a : (opt confTy).Sem)
    (hr : Fits c r 1089) (hw : Fits c w 830)
    (hin : CellsMatch c r.val (encode x ++ encode a)) :
    JetResult c w (update_context 398#u32 c r w) (extend x (confBytes 2 (readNonce a))) := by
  unfold Fits at hr
  have h := read_ctx8_refines x (by omega) hin.append_left
  unfold update_context extend
  cases e : ctx8Decode x <;> rw [e] at h
  · rw [h,bind_tc_ok]; rfl
  obtain ⟨ctx,ec,hc⟩ := h
  obtain ⟨p,ep,vp⟩ := wrapping_add_no_wrap (x := r) (y := 830#u32) (by change r.val+830 ≤ _; omega)
  change p.val = r.val+830 at vp
  have tail := hin.append_right
  rw [encode_length,ctx8Ty_bitSize,← vp] at tail
  simp only [ec,ep,bind_tc_ok,read_bit_refines,if_pos (show p.val < 8*c.length by omega),
    Option.bind_some]
  cases a with
  | inl _ =>
    have tag : bitAt c p.val = false := tail 0 (by rw [encode_length]; decide) false rfl
    obtain ⟨z,ez,hz⟩ := WP.spec_imp_exists (append_conf_refines (start hc) .None 2#u8)
    simp only [tag,Bool.false_eq_true,↓reduceIte,ez,bind_tc_ok]
    exact publish hc.valid (by change 1 ≤ 69; decide) hz hw
  | inr a =>
    change CellsMatch c p.val ([some true] ++ encode a) at tail
    have tag : bitAt c p.val = true := tail 0 (by simp) true rfl
    obtain ⟨q,eq,vq⟩ := wrapping_add_no_wrap (x := p) (y := 1#u32) (by change p.val+1 ≤ _; omega)
    change q.val = p.val+1 at vq
    have bits := tail.append_right
    rw [show p.val+[some true].length = q.val from vq.symm] at bits
    obtain ⟨a',ea,ha⟩ := read_conf_refines a (r := q) (by unfold Fits; omega) bits
    obtain ⟨z,ez,hz⟩ := WP.spec_imp_exists (append_conf_refines (start hc) a' 2#u8)
    rw [ha] at hz
    simp only [tag,↓reduceIte,show (1#u8 = 0#u8) = False by decide,eq,ea,ez,bind_tc_ok]
    refine publish hc.valid ?_ hz hw
    cases readNonce (.inr a) <;> simp [confBytes,Hash256.toBytes_length]

end SimplicityCore.Verification.Elements
