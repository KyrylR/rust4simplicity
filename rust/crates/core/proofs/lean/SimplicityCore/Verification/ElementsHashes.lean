import SimplicityCore.Verification.ElementsInput

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common SimplicityCore.Verification.Sha256
open SimplicityCore.Verification.Merkle SimplicityCore.Verification.Tx
open Simplicity (Hash256 ctx8Init ctx8Finalize)
open Simplicity.Tx Simplicity.Elements
open simplicity_core jets.elements jets.ctx8

namespace SimplicityCore.Verification.Elements

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {s : Simplicity.Ctx8State} {c : Sha256Ctx8}

private theorem cons_bytes (s : Simplicity.Ctx8State) (x : BitVec 8) (xs : Simplicity.Ctx8.Bytes) :
    ctx8AppendBytes s (x :: xs) = ctx8AppendBytes (ctx8AppendBytes s [x]) xs := rfl

theorem append_conf_refines (h : Rep s c) (a : jets.elements.Confidential) (tag : Std.U8) :
    append_conf c a tag ⦃ Rep (ctx8AppendBytes s (confBytes tag.bv (confidential a))) ⦄ := by
  induction a <;> simp only [append_conf,confidential,confBytes,lift,bind_tc_ok]
  · exact append_array h _
  · rw [cons_bytes]
    apply WP.spec_bind (append_array h _); intro _ h1
    exact append_hash h1 _
  · rename_i b x
    rw [cons_bytes]
    apply WP.spec_bind (append_array h _); intro _ h1
    induction b <;> exact append_hash h1 _

theorem append_amount_refines (h : Rep s c) (a : jets.elements.Amount) :
    append_amount c a ⦃ Rep (ctx8AppendBytes s (amountBytes (value a))) ⦄ := by
  induction a <;> simp only [append_amount,value,amountBytes,lift,bind_tc_ok]
  · exact append_array h _
  · rename_i n
    obtain ⟨b,eb,hb⟩ := u64_to_be_bytes_bv n
    rw [cons_bytes,← hb]; simp only [eb,bind_tc_ok]
    apply WP.spec_bind (append_array h _); intro _ h1
    exact append_array h1 _
  · exact append_conf_refines h _ _

theorem append_value_refines (h : Rep s c) (a : jets.elements.Confidential) (v : jets.elements.Amount) :
    append_value c a v ⦃ Rep (ctx8AppendBytes s (valueBytes (confidential a) (value v))) ⦄ := by
  rw [append_value,valueBytes,append_bytes]
  apply WP.spec_bind (append_conf_refines h _ _); intro _ h1
  exact append_amount_refines h1 _

theorem append_point_refines (h : Rep s c) (i : ElementsInputView) :
    append_point c i ⦃ Rep (ctx8AppendBytes s (pointBytes (input i))) ⦄ := by
  rw [append_point,pointBytes,append_bytes]
  apply WP.spec_bind (append_opt_refines h _); intro _ h1
  exact append_outpoint_refines h1 _ _

theorem append_issued_refines (h : Rep s c) (p : Bool) (id : Hash) (v : jets.elements.Amount) :
    append_issued c p id v ⦃ Rep (ctx8AppendBytes s (issued p (bytesToHash256 id) (value v))) ⦄ := by
  simp only [append_issued,issued,lift,bind_tc_ok]
  split
  · exact append_value_refines h _ _
  · exact append_array h _

theorem append_proofs_refines (h : Rep s c) (x : jets.elements.Issuance) :
    append_proofs c x ⦃ Rep (ctx8AppendBytes s (proofs (issue x))) ⦄ := by
  simp only [append_proofs,proofs,append_bytes,lift,bind_tc_ok]
  apply WP.spec_bind (append_hash h _); intro _ h1
  exact append_hash h1 _

theorem append_blinding_refines (h : Rep s c) (x : jets.elements.Issuance) :
    append_blinding c x ⦃ Rep (ctx8AppendBytes s (blinding (issue x))) ⦄ := by
  simp only [append_blinding,blinding,issue,lift,bind_tc_ok]
  rw [cons_bytes]
  apply WP.spec_bind (append_array h _); intro _ h1
  have eq : (UScalar.cast_fromBool .U8 x.present).bv = BitVec.ofNat 8 x.present.toNat := by
    cases x.present <;> rfl
  rw [← eq]
  split
  · rw [append_bytes]
    apply WP.spec_bind (append_hash h1 _); intro _ h2
    exact append_hash h2 _
  · exact (WP.spec_ok _).mpr h1

theorem input_hash_refines (i : ElementsInputView) :
    input_hash i ⦃ fun a => bytesToHash256 a = inputHash (input i) ⦄ := by
  obtain ⟨_,ex,hx⟩ := to_be_bytes_bv i.base.sequence
  simp only [input_hash,lift,bind_tc_ok,ex,inputHash,digest,append_bytes]
  apply WP.spec_bind stream_refines; intro _ h
  apply WP.spec_bind (append_point_refines h _); intro _ h1
  apply WP.spec_bind (append_array h1 _); intro _ h2
  rw [hx] at h2
  apply WP.spec_bind (append_opt_refines h2 _); intro _ h3
  exact finish_refines h3

theorem input_utxo_hash_refines (i : ElementsInputView) :
    input_utxo_hash i ⦃ fun a => bytesToHash256 a = inputUtxoHash (input i) ⦄ := by
  simp only [input_utxo_hash,lift,bind_tc_ok,inputUtxoHash,digest,append_bytes]
  apply WP.spec_bind stream_refines; intro _ h
  apply WP.spec_bind (append_value_refines h _ _); intro _ h1
  apply WP.spec_bind (append_hash h1 _); intro _ h2
  exact finish_refines h2

theorem issuance_hash_refines (i : jets.elements.Issuance) :
    issuance_hash i ⦃ fun a => bytesToHash256 a = issuanceHash (issue i) ⦄ := by
  simp only [issuance_hash,issuanceHash,digest,append_bytes]
  apply WP.spec_bind stream_refines; intro _ h
  apply WP.spec_bind (append_issued_refines h _ _ _); intro _ h1
  apply WP.spec_bind (append_issued_refines h1 _ _ _); intro _ h2
  apply WP.spec_bind (append_proofs_refines h2 _); intro _ h3
  apply WP.spec_bind (append_blinding_refines h3 _); intro _ h4
  exact finish_refines h4

theorem output_hash_refines (ds : Slice jets.elements.Datum) (o : ElementsOutputView) :
    output_hash o ⦃ fun a => bytesToHash256 a = outputHash (output ds o) ⦄ := by
  simp only [output_hash,lift,bind_tc_ok,outputHash,digest,append_bytes]
  apply WP.spec_bind stream_refines; intro _ h
  apply WP.spec_bind (append_value_refines h _ _); intro _ h1
  apply WP.spec_bind (append_conf_refines h1 _ _); intro _ h2
  apply WP.spec_bind (append_hash h2 _); intro _ h3
  apply WP.spec_bind (append_hash h3 _); intro _ h4
  exact finish_refines h4

theorem four_refines (a b c d : Hash) :
    jets.elements.four a b c d ⦃ fun x => bytesToHash256 x = Simplicity.Elements.four
      (bytesToHash256 a) (bytesToHash256 b) (bytesToHash256 c) (bytesToHash256 d) ⦄ := by
  simp only [jets.elements.four,lift,bind_tc_ok,Simplicity.Elements.four,digest,append_bytes]
  apply WP.spec_bind stream_refines; intro _ h
  apply WP.spec_bind (append_hash h _); intro _ h1
  apply WP.spec_bind (append_hash h1 _); intro _ h2
  apply WP.spec_bind (append_hash h2 _); intro _ h3
  apply WP.spec_bind (append_hash h3 _); intro _ h4
  exact finish_refines h4

end SimplicityCore.Verification.Elements
