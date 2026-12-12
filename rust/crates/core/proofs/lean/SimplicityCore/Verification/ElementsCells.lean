import SimplicityCore.Verification.ElementsCache
import SimplicityCore.Verification.ElementsCatalog
import SimplicityCore.Verification.JetsTxCells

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

private theorem put_bit (n : Std.U8) (hw : Fits c w 1) :
    Fills c w (jets.write_bit c w n) (CoreJet.ofBit (n.bv.getLsbD 0)) := by
  obtain ⟨_,d,he,h⟩ := write_bit_refines c w n
  rw [if_pos (by unfold Fits at hw; omega)] at h
  obtain ⟨rfl,hl,hb,hp⟩ := h
  refine ⟨d,he,hl,(cellsMatch_bit_iff _ _ _).mpr ?_,fun q hq => hp _ (by change q < w.val ∨ w.val+1 ≤ q at hq; omega)⟩
  rw [hb,show ∀ b, CoreJet.toBit (CoreJet.ofBit b) = b by intro b; cases b <;> rfl]
  exact show (n.bv.toNat % 2 == 1) = n.bv.getLsbD 0 from
    (show ∀ x : BitVec 8, (x.toNat % 2 == 1) = x.getLsbD 0 by decide +kernel) _

theorem write_pair_refines (n : Std.U8) (hw : Fits c w 2) :
    Fills c w (write_pair c w n) (twoBits n.bv) := by
  have e : n >>> 1#u32 = ok (⟨n.bv >>> 1⟩ : Std.U8) := rfl
  rw [write_pair,e,bind_tc_ok]
  have bit : (n.bv >>> 1).getLsbD 0 = n.bv.getLsbD 1 := by simp
  unfold twoBits
  rw [← bit]
  exact write_two (fun c w => jets.write_bit c w ⟨n.bv >>> 1⟩) (fun c w => jets.write_bit c w n)
    1#u32 (n := 1) (a := encode (CoreJet.ofBit ((n.bv >>> 1).getLsbD 0)))
    (b := encode (CoreJet.ofBit (n.bv.getLsbD 0))) hw (by rw [encode_length]; rfl)
    (put_bit _ (by unfold Fits at *; omega)) (put_bit _)

theorem padded (b : Bool) (n : Nat) (hw : Fits c w (1+n)) :
    Writes c w (jets.write_bit c w (if b then 1#u8 else 0#u8)) (1+n)
      (some b :: List.replicate n none) := by
  obtain ⟨d,e,l,h,p⟩ := write_bit_of_bool (cells := c) (w := w) b (by unfold Fits at hw; omega)
  refine ⟨d,e,l,?_,fun i hi => p _ (by omega)⟩
  have bit : encode (CoreJet.ofBit b) = [some b] := by cases b <;> rfl
  rw [bit] at h
  exact h.append (.replicate_none _ _ _)

theorem write_conf_refines (a : jets.elements.Confidential) (hw : Fits c w 258) :
    Fills c w (write_conf c w a) (conf (confidential a)) := by
  unfold Fits at hw
  induction a with
  | None =>
    have h := write_two (fun c w => write_pair c w 0#u8)
      (fun c w => jets.tx.write_hash c w (Array.repeat 32#usize 0#u8)) 2#u32 (n := 256)
      hw (by rw [encode_length]; rfl) (write_pair_refines 0#u8 (by unfold Fits; omega)) (write_hash_refines _)
    rw [zero_hash] at h
    exact h
  | Explicit x =>
    exact write_two (fun c w => jets.write_bit c w 1#u8) (fun c w => jets.tx.write_hash c w x)
      2#u32 (n := 256) hw rfl (padded true 1 (by unfold Fits; omega)) (write_hash_refines _)
  | Blinded odd x =>
    have h := write_two (fun c w => write_pair c w (UScalar.cast_fromBool .U8 odd))
      (fun c w => jets.tx.write_hash c w x) 2#u32 (n := 256) hw (by rw [encode_length]; rfl)
      (write_pair_refines _ (by unfold Fits; omega)) (write_hash_refines _)
    cases odd <;> exact h

theorem write_amount_refines (a : jets.elements.Amount) (ha : a ≠ .None) (hw : Fits c w 258) :
    Fills c w (write_amount c w a) (amount (value a)) := by
  unfold Fits at hw
  induction a with
  | None => contradiction
  | Explicit n =>
    exact write_two (fun c w => jets.write_bit c w 1#u8) (fun c w => jets.word.write_uint c w 64#u32 n)
      194#u32 (n := 64) hw rfl (padded true 193 (by unfold Fits; omega)) (write64 _)
  | Blinded odd x => exact write_conf_refines (.Blinded odd x) hw

theorem write_value_refines (a : jets.elements.Confidential) (v : jets.elements.Amount) (hv : v ≠ .None)
    (hw : Fits c w 516) :
    Fills (A := valueTy) c w (write_value c w a v) (conf (confidential a),amount (value v)) :=
  write_two (fun c w => write_conf c w a) (fun c w => write_amount c w v)
    258#u32 (n := 258) hw (by rw [encode_length]; rfl)
    (write_conf_refines a (by unfold Fits at *; omega)) (write_amount_refines v hv)

theorem write_nonce_refines (ds : Data) (o : ElementsOutputView) (hw : Fits c w 259) :
    Fills c w (write_output 429#u32 c w o) (nonce (output ds o).nonce) := by
  rcases o with ⟨a,v,n,s,e,r,p,q,f,i,k⟩
  induction n
  · exact write_none (B := confTy) hw
  all_goals
    simp only [write_output,output,nonce,confidential]
    first
      | rename_i x
        obtain ⟨d,z,ed,ez,hz,next⟩ := write_some (conf (confidential (.Explicit x))) hw
        simp only [ed,uncurry,bind_tc_ok,ez]
        exact next _ (write_conf_refines _ hz)
      | rename_i b x
        obtain ⟨d,z,ed,ez,hz,next⟩ := write_some (conf (confidential (.Blinded b x))) hw
        simp only [ed,uncurry,bind_tc_ok,ez]
        exact next _ (write_conf_refines _ hz)

theorem write_fee_refines (ds : Data) (o : ElementsOutputView) (hw : Fits c w 1) :
    Fills c w (write_output 432#u32 c w o) (CoreJet.ofBit (isFee (output ds o))) := by
  simp only [write_output,explicit_asset_eq,explicit_amount_eq,bind_tc_ok,lift,isFee,output]
  split_ifs <;> simp_all only [Bool.and_self,Bool.false_and,Bool.true_and,Bool.not_eq_true,
    bind_tc_ok] <;> exact writeBool _ hw

end SimplicityCore.Verification.Elements
