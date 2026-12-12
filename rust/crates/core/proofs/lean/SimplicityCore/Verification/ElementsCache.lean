/- Elements stream hashing, null-data parsing, cache and run preparation. -/
import SimplicityCore.Verification.ElementsFees

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common SimplicityCore.Verification.Sha256
open SimplicityCore.Verification.Merkle SimplicityCore.Verification.Tx
open Simplicity (Hash256 ctx8Init ctx8Finalize)
open Simplicity.Tx Simplicity.Elements
open simplicity_core jets.elements jets.ctx8

namespace SimplicityCore.Verification.Elements

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

section -- ElementsHashes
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
end

section -- ElementsStreams
private theorem final_step (x : Std.U32) (z : Bool) :
    (if x != core.num.U32.MAX then ok false else ok z) =
      ok (z && x.bv == 0xffffffff) := by
  have eq : (x == core.num.U32.MAX) = (x.bv == 0xffffffff) := by rfl
  rw [bne_eq,eq]; cases x.bv == 0xffffffff <;> cases z <;> rfl


private theorem relative_step (v : Std.U32) (i : ElementsInputView) (d t : Std.U32) :
    let s := i.base.sequence
    (if v ≥ 2#u32 then
      if s < 2147483648#u32 then do
        let n := s &&& 65535#u32
        let k ← 1#u32 <<< 22#i32
        if s &&& k != 0#u32 then
          let y ← if n > t then ok n else ok t
          ok (d,y)
        else
          let y ← if n > d then ok n else ok d
          ok (y,t)
      else ok (d,t)
    else ok (d,t)) =
      ok (⟨relativeStep v.bv false d.bv (input i)⟩,⟨relativeStep v.bv true t.bv (input i)⟩) := by
  have flag (x : Std.U32) : (x &&& 4194304#u32 != 0#u32) = (x.bv &&& 4194304 != 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne,Ne]
    exact not_congr ⟨fun h => congrArg UScalar.bv h,fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)⟩
  have sh : (1#u32 <<< 22#i32) = ok 4194304#u32 := rfl
  have ge : v ≥ 2#u32 ↔ v.bv ≥ 2 := Iff.rfl
  have lt : i.base.sequence < 2147483648#u32 ↔ i.base.sequence.bv < 2147483648 := Iff.rfl
  have gt (x : Std.U32) : i.base.sequence &&& 65535#u32 > x ↔ i.base.sequence.bv &&& 65535 > x.bv := Iff.rfl
  simp only [relativeStep,input,baseInput,ge,lt,sh,bind_tc_ok,flag,gt]
  cases i.base.sequence.bv &&& 4194304 != 0 <;>
    simp only [Bool.false_eq_true,Bool.true_eq_false,and_false,and_true,↓reduceIte] <;>
    split_ifs <;> first | rfl | tauto

def viewInputs (x : jets.elements.Inputs) : Simplicity.Elements.Inputs :=
  ⟨bytesToHash256 x.outpoints,
    bytesToHash256 x.sequences,
    bytesToHash256 x.annexes,
    bytesToHash256 x.script_sigs,
    bytesToHash256 x.amounts,
    bytesToHash256 x.scripts,x.is_final,x.distance.bv,x.duration.bv⟩

private def InputsRep (v : Std.U32) (xs : List Input) (a b c d e f : Sha256Ctx8) (z : Bool) (d₀ t : Std.U32) :=
  Rep (ctx8AppendBytes ctx8Init (xs.flatMap fun i => pointBytes i)) a ∧
  Rep (ctx8AppendBytes ctx8Init (xs.flatMap fun i => Hash256.wordToBytes i.base.sequence)) b ∧
  Rep (ctx8AppendBytes ctx8Init (xs.flatMap fun i => optBytes i.base.annex)) c ∧
  Rep (ctx8AppendBytes ctx8Init (xs.flatMap fun i => i.base.scriptSigHash.toBytes)) d ∧
  Rep (ctx8AppendBytes ctx8Init (xs.flatMap fun i => i.base.spentScriptHash.toBytes)) e ∧
  Rep (ctx8AppendBytes ctx8Init (xs.flatMap fun i => valueBytes i.asset i.amount)) f ∧
  z = xs.all (·.base.sequence == 0xffffffff) ∧
  d₀.bv = xs.foldl (relativeStep v.bv false) 0 ∧ t.bv = xs.foldl (relativeStep v.bv true) 0

theorem hash_inputs_refines (rows : Slice ElementsInputView) (v : Std.U32) :
    hash_inputs rows v ⦃ fun x => viewInputs x = hashInputs (rows.val.map input) v.bv ⦄ := by
  obtain ⟨init,start,hi⟩ := WP.spec_imp_exists stream_refines
  have loop_ok : hash_inputs_loop rows v init init init init init init true 0#u32 0#u32 0#usize
      ⦃ fun (a,b,c,d,e,f,z,d₀,t) => InputsRep v (rows.val.map input) a b c d e f z d₀ t ⦄ := by
    unfold hash_inputs_loop
    apply loop.spec_decr_nat (measure := fun (_, _, _, _, _, _, _, _, _, i) => rows.length-i.val)
      (inv := fun (a,b,c,d,e,f,z,d₀,t,i) => InputsRep v ((rows.val.take i.val).map input) a b c d e f z d₀ t)
    · rintro ⟨a,b,c,d,e,f,z,d₀,t,i⟩ h
      dsimp only at h
      simp only [hash_inputs_loop.body,slice_len_ok,bind_tc_ok,
        show i < rows.len ↔ i.val < rows.length by rw [UScalar.lt_equiv,Slice.len_val]]
      split
      · rename_i lt
        obtain ⟨ha,hb,hc,hd,he,hf,hz,hd₀,ht⟩ := h
        obtain ⟨j,ej,vj⟩ := usize_succ_of_index rows i lt
        obtain ⟨x,ex,hx⟩ := to_be_bytes_bv rows.val[i.val].base.sequence
        simp only [slice_index_usize_ok rows i lt,lift,bind_tc_ok,ej,ex,final_step,relative_step,uncurry]
        apply WP.spec_bind (append_point_refines ha _); intro _ h1
        apply WP.spec_bind (append_array hb _); intro _ h2
        apply WP.spec_bind (append_opt_refines hc _); intro _ h3
        apply WP.spec_bind (append_hash hd _); intro _ h4
        apply WP.spec_bind (append_hash he _); intro _ h5
        apply WP.spec_bind (append_value_refines hf _ _); intro _ h6
        rw [hx] at h2
        simp only [WP.spec_ok,InputsRep,vj,List.take_succ_eq_append_getElem lt,List.map_append,
          List.map_singleton,List.flatMap_append,List.flatMap_singleton,append_bytes,
          List.foldl_append,List.foldl_cons,List.foldl_nil,List.all_append,List.all_cons,
          List.all_nil,Bool.and_true,hz,hd₀,ht]
        exact ⟨⟨h1,h2,h3,h4,h5,h6,rfl,trivial,trivial⟩,by omega⟩
      · rename_i lt
        rw [List.take_of_length_le (Nat.le_of_not_lt lt)] at h
        exact (WP.spec_ok _).mpr h
    · exact ⟨hi,hi,hi,hi,hi,hi,rfl,rfl,rfl⟩
  obtain ⟨⟨a,b,c,d,e,f,z,d₀,t⟩,el,ha,hb,hc,hd,he,hf,hz,hd₀,ht⟩ := WP.spec_imp_exists loop_ok
  obtain ⟨_,ea,ra⟩ := WP.spec_imp_exists (finish_refines ha)
  obtain ⟨_,eb,rb⟩ := WP.spec_imp_exists (finish_refines hb)
  obtain ⟨_,ec,rc⟩ := WP.spec_imp_exists (finish_refines hc)
  obtain ⟨_,ed,rd⟩ := WP.spec_imp_exists (finish_refines hd)
  obtain ⟨_,ee,re⟩ := WP.spec_imp_exists (finish_refines he)
  obtain ⟨_,ef,rf⟩ := WP.spec_imp_exists (finish_refines hf)
  simp only [hash_inputs,start,el,bind_tc_ok,uncurry,ea,eb,ec,ed,ee,ef,WP.spec_ok,
    viewInputs,hashInputs,hashRows,ra,rb,rc,rd,re,rf,hz,hd₀,ht]

def viewIssuances (x : jets.elements.Issuances) : Simplicity.Elements.Issuances :=
  ⟨bytesToHash256 x.assets,
    bytesToHash256 x.tokens,
    bytesToHash256 x.proofs,
    bytesToHash256 x.blinding⟩

private def IssuancesRep (xs : List Input) (a b c d : Sha256Ctx8) :=
  Rep (ctx8AppendBytes ctx8Init (xs.flatMap fun i => assetBytes i.issuance)) a ∧
  Rep (ctx8AppendBytes ctx8Init (xs.flatMap fun i => tokenBytes i.issuance)) b ∧
  Rep (ctx8AppendBytes ctx8Init (xs.flatMap fun i => proofs i.issuance)) c ∧
  Rep (ctx8AppendBytes ctx8Init (xs.flatMap fun i => blinding i.issuance)) d

theorem hash_issuances_refines (rows : Slice ElementsInputView) :
    hash_issuances rows ⦃ fun x => viewIssuances x = hashIssuances (rows.val.map input) ⦄ := by
  obtain ⟨init,start,hi⟩ := WP.spec_imp_exists stream_refines
  have loop_ok : hash_issuances_loop rows init init init init 0#usize
      ⦃ fun (a,b,c,d) => IssuancesRep (rows.val.map input) a b c d ⦄ := by
    unfold hash_issuances_loop
    apply loop.spec_decr_nat (measure := fun (_, _, _, _, i) => rows.length-i.val)
      (inv := fun (a,b,c,d,i) => IssuancesRep ((rows.val.take i.val).map input) a b c d)
    · rintro ⟨a,b,c,d,i⟩ h
      dsimp only at h
      simp only [hash_issuances_loop.body,slice_len_ok,bind_tc_ok,UScalar.lt_equiv,Slice.len_val]
      split
      · rename_i lt
        obtain ⟨ha,hb,hc,hd⟩ := h
        obtain ⟨j,ej,vj⟩ := usize_succ_of_index rows i lt
        simp only [slice_index_usize_ok rows i lt,bind_tc_ok,ej]
        apply WP.spec_bind (append_issued_refines ha _ _ _); intro _ h1
        apply WP.spec_bind (append_issued_refines hb _ _ _); intro _ h2
        apply WP.spec_bind (append_proofs_refines hc _); intro _ h3
        apply WP.spec_bind (append_blinding_refines hd _); intro _ h4
        simp only [WP.spec_ok,IssuancesRep,vj,List.take_succ_eq_append_getElem lt,List.map_append,
          List.map_singleton,List.flatMap_append,List.flatMap_singleton,append_bytes]
        exact ⟨⟨h1,h2,h3,h4⟩,by omega⟩
      · rename_i lt
        rw [List.take_of_length_le (Nat.le_of_not_lt lt)] at h
        exact (WP.spec_ok _).mpr h
    · exact ⟨hi,hi,hi,hi⟩
  obtain ⟨⟨a,b,c,d⟩,el,ha,hb,hc,hd⟩ := WP.spec_imp_exists loop_ok
  obtain ⟨_,ea,ra⟩ := WP.spec_imp_exists (finish_refines ha)
  obtain ⟨_,eb,rb⟩ := WP.spec_imp_exists (finish_refines hb)
  obtain ⟨_,ec,rc⟩ := WP.spec_imp_exists (finish_refines hc)
  obtain ⟨_,ed,rd⟩ := WP.spec_imp_exists (finish_refines hd)
  simp only [hash_issuances,start,el,bind_tc_ok,uncurry,ea,eb,ec,ed,WP.spec_ok,
    viewIssuances,hashIssuances,hashRows,ra,rb,rc,rd]

def viewOutputs (x : jets.elements.Outputs) : Simplicity.Elements.Outputs :=
  ⟨bytesToHash256 x.amounts,
    bytesToHash256 x.nonces,
    bytesToHash256 x.scripts,
    bytesToHash256 x.ranges,
    bytesToHash256 x.surjections⟩

private def OutputsRep (xs : List Output) (a b c d e : Sha256Ctx8) :=
  Rep (ctx8AppendBytes ctx8Init (xs.flatMap fun i => valueBytes i.asset i.amount)) a ∧
  Rep (ctx8AppendBytes ctx8Init (xs.flatMap fun i => confBytes 2 i.nonce)) b ∧
  Rep (ctx8AppendBytes ctx8Init (xs.flatMap fun i => i.script.toBytes)) c ∧
  Rep (ctx8AppendBytes ctx8Init (xs.flatMap fun i => i.rangeProof.toBytes)) d ∧
  Rep (ctx8AppendBytes ctx8Init (xs.flatMap fun i => i.surjection.toBytes)) e

theorem hash_outputs_refines (ds : Slice jets.elements.Datum) (rows : Slice ElementsOutputView) :
    hash_outputs rows ⦃ fun x => viewOutputs x = hashOutputs (rows.val.map (output ds)) ⦄ := by
  obtain ⟨init,start,hi⟩ := WP.spec_imp_exists stream_refines
  have loop_ok : hash_outputs_loop rows init init init init init 0#usize
      ⦃ fun (a,b,c,d,e) => OutputsRep (rows.val.map (output ds)) a b c d e ⦄ := by
    unfold hash_outputs_loop
    apply loop.spec_decr_nat (measure := fun (_, _, _, _, _, i) => rows.length-i.val)
      (inv := fun (a,b,c,d,e,i) => OutputsRep ((rows.val.take i.val).map (output ds)) a b c d e)
    · rintro ⟨a,b,c,d,e,i⟩ h
      dsimp only at h
      simp only [hash_outputs_loop.body,slice_len_ok,bind_tc_ok,UScalar.lt_equiv,Slice.len_val]
      split
      · rename_i lt
        obtain ⟨ha,hb,hc,hd,he⟩ := h
        obtain ⟨j,ej,vj⟩ := usize_succ_of_index rows i lt
        simp only [slice_index_usize_ok rows i lt,lift,bind_tc_ok,ej]
        apply WP.spec_bind (append_value_refines ha _ _); intro _ h1
        apply WP.spec_bind (append_conf_refines hb _ _); intro _ h2
        apply WP.spec_bind (append_hash hc _); intro _ h3
        apply WP.spec_bind (append_hash hd _); intro _ h4
        apply WP.spec_bind (append_hash he _); intro _ h5
        simp only [WP.spec_ok,OutputsRep,vj,List.take_succ_eq_append_getElem lt,List.map_append,
          List.map_singleton,List.flatMap_append,List.flatMap_singleton,append_bytes]
        exact ⟨⟨h1,h2,h3,h4,h5⟩,by omega⟩
      · rename_i lt
        rw [List.take_of_length_le (Nat.le_of_not_lt lt)] at h
        exact (WP.spec_ok _).mpr h
    · exact ⟨hi,hi,hi,hi,hi⟩
  obtain ⟨⟨a,b,c,d,e⟩,el,ha,hb,hc,hd,he⟩ := WP.spec_imp_exists loop_ok
  obtain ⟨_,ea,ra⟩ := WP.spec_imp_exists (finish_refines ha)
  obtain ⟨_,eb,rb⟩ := WP.spec_imp_exists (finish_refines hb)
  obtain ⟨_,ec,rc⟩ := WP.spec_imp_exists (finish_refines hc)
  obtain ⟨_,ed,rd⟩ := WP.spec_imp_exists (finish_refines hd)
  obtain ⟨_,ee,re⟩ := WP.spec_imp_exists (finish_refines he)
  simp only [hash_outputs,start,el,bind_tc_ok,uncurry,ea,eb,ec,ed,ee,WP.spec_ok,
    viewOutputs,hashOutputs,hashRows,ra,rb,rc,rd,re]
end

section -- ElementsData
abbrev Script := Slice Std.U8
abbrev Data := Slice jets.elements.Datum
def bytes (s : Script) := s.val.map UScalar.bv

private theorem shift (x : Std.U8) (j : Std.U32) (hj : j.val ≤ 24) :
    ∃ z, (UScalar.cast .Usize x <<< j) = ok z ∧ z.val = x.val <<< j.val := by
  have bits : 32 ≤ UScalarTy.Usize.numBits := by
    simp only [UScalarTy.numBits]; rcases System.Platform.numBits_eq with e|e <;> omega
  let y := UScalar.cast .Usize x
  refine ⟨⟨y.bv <<< j.val⟩,?_,?_⟩
  · change UScalar.shiftLeft y j.val = _
    rw [UScalar.shiftLeft,if_pos (by omega)]; rfl
  · change (y.bv <<< j.val).toNat = _
    rw [BitVec.toNat_shiftLeft,UScalar.bv_toNat,U8.cast_Usize_val_eq]
    apply Nat.mod_eq_of_lt
    rw [Nat.shiftLeft_eq]
    have hx : x.val < 2^8 := x.bv.isLt
    exact (Nat.mul_lt_mul_of_pos_right hx (by positivity)).trans_le
      (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))

private theorem or_val (x y : Std.Usize) : (x ||| y).val = x.val ||| y.val := BitVec.toNat_or _ _

private def LengthResult (s : Script) (p : Std.Usize) (o : Std.U8) :
    core.option.Option (Std.Usize × Std.Usize) → Prop
  | .None => pushLength (bytes s) p.val o.bv = none
  | .Some (i,n) => pushLength (bytes s) p.val o.bv = some (i.val,n.val)

private theorem push_length_refines (s : Script) (p : Std.Usize) (o : Std.U8) :
    push_length s p o ⦃ LengthResult s p o ⦄ := by
  simp only [push_length,lift,bind_tc_ok,slice_len_ok]
  by_cases a : o < 76#u8
  · have ha : o.bv < 76 := a
    simp only [a,↓reduceIte,WP.spec_ok,LengthResult,pushLength,ha,U8.cast_Usize_val_eq,UScalar.bv_toNat]
    rfl
  have ha : ¬o.bv < 76 := a
  rw [if_neg a]
  split
  · rename_i b
    have hb : o.bv > 96 := b
    simp only [WP.spec_ok,LengthResult,pushLength,ha,hb,↓reduceIte]; rfl
  rename_i b
  have hb : ¬o.bv > 96 := b
  split
  · rename_i c
    have hc : o.bv ≥ 79 := c
    simp only [WP.spec_ok,LengthResult,pushLength,ha,hb,hc,↓reduceIte]; rfl
  rename_i c
  have hc : ¬o.bv ≥ 79 := c
  simp only [ge_iff_le,UScalar.le_equiv,Slice.len_val]
  split
  · rename_i he
    simp only [WP.spec_ok,LengthResult,pushLength,ha,hb,hc,↓reduceIte,bytes,List.getElem?_map,
      List.getElem?_eq_none he]; rfl
  rename_i h
  have hp := Nat.lt_of_not_le h
  obtain ⟨q,eq,vq⟩ := size_add p 1#usize (hp.trans_le s.length_ineq)
  change q.val = p.val+1 at vq
  simp only [slice_index_usize_ok s p hp,eq,bind_tc_ok]
  by_cases d : o.bv < 77
  · have od : ¬(77#u8).val ≤ o.val := Nat.not_le_of_lt d
    have ne : o ≠ 78#u8 := by intro e; subst o; exact absurd d (by decide)
    simp only [od,ne,↓reduceIte,WP.spec_ok,LengthResult,pushLength,ha,hb,hc,d,bytes,List.getElem?_map,
      List.getElem?_eq_getElem hp,vq,U8.cast_Usize_val_eq]
    rfl
  rw [if_pos (show (77#u8).val ≤ o.val from Nat.le_of_not_lt d)]
  split
  · rename_i he
    simp only [WP.spec_ok,LengthResult,pushLength,ha,hb,hc,d,↓reduceIte,bytes,List.getElem?_map,
      List.getElem?_eq_getElem hp,← vq,List.getElem?_eq_none he]; rfl
  rename_i hq
  have hq' := Nat.lt_of_not_le hq
  obtain ⟨t,et,vt⟩ := size_add q 1#usize (hq'.trans_le s.length_ineq)
  change t.val = q.val+1 at vt
  have t2 : p.val+2 = t.val := by omega
  obtain ⟨y,ey,vy⟩ := shift s.val[q.val] 8#u32 (by decide)
  simp only [slice_index_usize_ok s q hq',ey,et,bind_tc_ok]
  split
  case isFalse =>
    rename_i ne
    have neq : o.bv ≠ 78 := mt (u8_eq_iff o 78#u8).mpr ne
    simp only [WP.spec_ok,LengthResult,pushLength,ha,hb,hc,d,if_pos neq,↓reduceIte,bytes,List.getElem?_map,
      List.getElem?_eq_getElem hp,← vq,List.getElem?_eq_getElem hq',or_val,vy,U8.cast_Usize_val_eq,t2]
    rfl
  rename_i e
  have oe : ¬o.bv ≠ 78 := by rw [e]; decide
  split
  · rename_i he
    simp only [WP.spec_ok,LengthResult,pushLength,ha,hb,hc,d,oe,↓reduceIte,bytes,List.getElem?_map,
      List.getElem?_eq_getElem hp,← vq,List.getElem?_eq_getElem hq',t2,List.getElem?_eq_none he]
    rfl
  rename_i ht
  have ht' := Nat.lt_of_not_le ht
  obtain ⟨u,eu,vu⟩ := size_add t 1#usize (ht'.trans_le s.length_ineq)
  change u.val = t.val+1 at vu
  have u3 : p.val+3 = u.val := by omega
  obtain ⟨z,ez,vz⟩ := shift s.val[t.val] 16#u32 (by decide)
  simp only [slice_index_usize_ok s t ht',ez,eu,bind_tc_ok]
  split
  · rename_i he
    simp only [WP.spec_ok,LengthResult,pushLength,ha,hb,hc,d,oe,↓reduceIte,bytes,List.getElem?_map,
      List.getElem?_eq_getElem hp,← vq,List.getElem?_eq_getElem hq',t2,List.getElem?_eq_getElem ht',
      u3,List.getElem?_eq_none he]
    rfl
  rename_i hu
  have hu' := Nat.lt_of_not_le hu
  obtain ⟨v,ev,vv⟩ := size_add u 1#usize (hu'.trans_le s.length_ineq)
  change v.val = u.val+1 at vv
  obtain ⟨w,ew,vw⟩ := shift s.val[u.val] 24#u32 (by decide)
  simp only [slice_index_usize_ok s u hu',ew,ev,bind_tc_ok,WP.spec_ok,LengthResult,pushLength,
    ha,hb,hc,d,oe,↓reduceIte,bytes,List.getElem?_map,List.getElem?_eq_getElem hp,← vq,
    List.getElem?_eq_getElem hq',t2,List.getElem?_eq_getElem ht',u3,List.getElem?_eq_getElem hu',
    or_val,vy,vz,vw,U8.cast_Usize_val_eq,show p.val+4=v.val by omega]
  rfl

private theorem split_at (s : Script) (i : Std.Usize) (h : i.val ≤ s.length) :
    ∃ a b, core.slice.Slice.split_at s i = ok (a,b) ∧ a.val = s.val.take i.val ∧ b.val = s.val.drop i.val := by
  simp only [core.slice.Slice.split_at,rust_primitives.slice.slice_split_at,
    Aeneas.Std.core.slice.Slice.split_at,h,↓reduceDIte]
  exact ⟨_,_,rfl,by simp,by simp⟩

private theorem datum_refines (op : Std.U8) (s : Script) :
    jets.elements.datum op s ⦃ fun x => instruction x = Simplicity.Elements.datum op.bv (bytes s) ⦄ := by
  unfold jets.elements.datum Simplicity.Elements.datum
  by_cases a : op ≥ 79#u8
  · rw [if_pos a,if_pos (show op.bv ≥ 79 from a),WP.spec_ok,instruction,zero_hash]
  rw [if_neg a,if_neg (show ¬op.bv ≥ 79 from a)]
  have e : (if op < 76#u8 then ok 0#u8 else core.num.U8.wrapping_sub op 75#u8) =
      ok (⟨if op.bv < 76 then 0 else op.bv - 75⟩ : Std.U8) := by
    split <;> rename_i h
    · rw [if_pos (show op.bv < 76 from h)]; rfl
    · rw [if_neg (show ¬op.bv < 76 from h)]; rfl
  rw [e,bind_tc_ok]
  apply WP.spec_bind (hash_bytes _); intro _ hx
  simp only [WP.spec_ok,instruction,hx,bytes]

private def Parsed (s : Script) (p : Std.Usize) :
    core.option.Option (jets.elements.Datum × Std.Usize) → Prop
  | .None => parseDatum (bytes s) p.val = none
  | .Some (d,q) => parseDatum (bytes s) p.val = some (instruction d,q.val)

private theorem parse_datum_refines (s : Script) (p : Std.Usize) (hp : p.val < s.length) :
    parse_datum s p ⦃ Parsed s p ⦄ := by
  obtain ⟨q,eq,hq⟩ := size_add p 1#usize (hp.trans_le s.length_ineq)
  change q.val = p.val+1 at hq
  have e : (bytes s)[p.val]? = some s.val[p.val].bv := by
    rw [bytes,List.getElem?_map,List.getElem?_eq_getElem hp]; rfl
  simp only [parse_datum,slice_len_ok,bind_tc_ok,ge_iff_le,UScalar.le_equiv,Slice.len_val,
    not_le.mpr hp,↓reduceIte,slice_index_usize_ok s p hp,eq]
  apply WP.spec_bind (push_length_refines _ _ _); intro r hr
  cases r with
  | none =>
    dsimp only [LengthResult] at hr
    simp only [WP.spec_ok,Parsed,parseDatum,e,← hq,hr,Bind.bind,Option.bind]
  | some pair =>
    obtain ⟨i,n⟩ := pair
    dsimp only [LengthResult] at hr
    have len : (bytes s).length = s.length := List.length_map _
    simp only [uncurry,gt_iff_lt,UScalar.lt_equiv,Slice.len_val]
    split
    · rename_i h; simp only [WP.spec_ok,Parsed,parseDatum,e,← hq,hr,Bind.bind,Option.bind,len,not_le.mpr h,false_and,↓reduceIte]
    rename_i h
    obtain ⟨_,tail,es,_,ht⟩ := split_at s i (Nat.le_of_not_lt h)
    have tl : tail.length = s.length-i.val := by rw [Slice.length,ht,List.length_drop]
    simp only [es,bind_tc_ok,uncurry,tl]
    split
    · rename_i hn; simp only [WP.spec_ok,Parsed,parseDatum,e,← hq,hr,Bind.bind,Option.bind,len,not_le.mpr hn,and_false,↓reduceIte]
    rename_i hn
    obtain ⟨buf,_,eb,hb,_⟩ := split_at tail n (by omega)
    have max : s.length ≤ Usize.max := s.length_ineq
    obtain ⟨v,ev,vv⟩ := size_add i n (by omega)
    simp only [eb,bind_tc_ok,uncurry,ev]
    apply WP.spec_bind (datum_refines _ _); intro _ hd
    simp only [WP.spec_ok,Parsed,parseDatum,e,← hq,hr,Bind.bind,Option.bind,len,hd,vv,
      if_pos (show i.val ≤ s.length ∧ n.val ≤ s.length - i.val by omega)]
    simp only [bytes,hb,ht,List.map_drop,List.map_take]

abbrev Instructions := List Simplicity.Elements.Datum

private structure Saved (a b : Data) (base n : Nat) (xs : Instructions) : Prop where
  len : b.length = a.length
  prior : b.val.take base = a.val.take base
  count : xs.length = n
  stored : base+n ≤ b.length → ((b.val.drop base).take n).map instruction = xs

private theorem save {a b : Data} {base n : Std.Usize} {xs} (h : Saved a b base.val n.val xs)
    (d : jets.elements.Datum) :
    (do
      let i ← core.num.Usize.wrapping_add base n
      if i ≥ base then do
        let len ← core.slice.Slice.len b
        if i < len then Slice.update b i d else ok b
      else ok b) ⦃ fun c => Saved a c base.val (n.val+1) (xs ++ [instruction d]) ⦄ := by
  let i : Std.Usize := ⟨base.bv+n.bv⟩
  have e : core.num.Usize.wrapping_add base n = ok i := rfl
  have vi : i.val = (base.val+n.val) % (Usize.max+1) := by
    rw [size_bound]; exact BitVec.toNat_add _ _
  have cnt : (xs ++ [instruction d]).length = n.val+1 := by simp [h.count]
  simp only [e,bind_tc_ok,slice_len_ok,ge_iff_le,UScalar.lt_equiv,UScalar.le_equiv,Slice.len_val]
  by_cases fit : base.val+n.val ≤ Usize.max
  · rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_le fit)] at vi
    rw [if_pos (show base.val ≤ i.val by omega)]
    split
    · rename_i room
      rw [slice_update_ok _ _ _ room,WP.spec_ok]
      refine ⟨by rw [Slice.set_length,h.len],?_,cnt,fun _ => ?_⟩
      · simpa only [Slice.set,Slice.setAtNat,List.take_set_of_le (show base.val ≤ i.val by omega)] using h.prior
      have before := h.stored (by omega)
      rw [List.take_drop,← Nat.add_assoc,← vi,List.take_succ_eq_append_getElem
        (show i.val < (b.set i d).val.length by rw [← Slice.length,Slice.set_length]; exact room)]
      simp only [Slice.set,Slice.setAtNat,List.take_set_of_le (le_refl _),List.getElem_set,↓reduceIte]
      have le : base.val ≤ (b.val.take i.val).length := by
        rw [List.length_take,min_eq_left room.le]; omega
      rw [List.drop_append_of_le_length le,List.map_append,List.map_singleton,
        vi,← List.take_drop,before]
    · exact (WP.spec_ok _).mpr ⟨h.len,h.prior,cnt,by intro; omega⟩
  · have bound : n.val ≤ Usize.max := by scalar_tac
    have max : b.length ≤ Usize.max := b.length_ineq
    have lt : i.val < base.val := by
      rw [vi,Nat.mod_eq_sub_mod (by omega)]
      exact (Nat.mod_le _ _).trans_lt (by omega)
    rw [if_neg (not_le.mpr lt)]
    exact (WP.spec_ok _).mpr ⟨h.len,h.prior,cnt,by intro; omega⟩

private def DataResult (a : Data) (base : Nat) (result : Option Instructions)
    (r : core.option.Option Std.Usize × Data) : Prop :=
  match r.1 with
  | .None => result = none ∧ Saved a r.2 base 0 []
  | .Some n => ∃ xs, result = some xs ∧ Saved a r.2 base n.val xs

private theorem initial (a : Data) (b : Nat) : Saved a a b 0 [] :=
  ⟨rfl,rfl,rfl,by simp⟩

private theorem parser (s : Script) (a : Data) (b : Std.Usize) :
    parse_null_data_loop s a b 1#usize 0#usize ⦃
      DataResult a b.val (parseData (bytes s) s.length 1) ⦄ := by
  unfold parse_null_data_loop
  apply loop.spec_decr_nat (measure := fun (_,_,n) => s.length-n.val)
    (inv := fun (g,p,n) => ∃ xs, Saved a g b.val n.val xs ∧
      parseData (bytes s) s.length 1 =
        (parseData (bytes s) (s.length-n.val) p.val).map (xs ++ ·))
  · rintro ⟨g,p,n⟩ ⟨xs,h,e⟩
    simp only [parse_null_data_loop.body,slice_len_ok,bind_tc_ok,UScalar.lt_equiv,
      ge_iff_le,UScalar.le_equiv,Slice.len_val]
    split
    case isFalse =>
      rename_i stop
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_lt stop),parseData,Option.map_some,List.append_nil] at e
      exact (WP.spec_ok _).mpr ⟨xs,e,h⟩
    rename_i lt
    obtain ⟨m,em,vm⟩ := usize_succ_of_index s n lt
    rw [show s.length-n.val = s.length-m.val+1 by omega,parseData,
      show (bytes s).length = s.length from List.length_map _] at e
    split
    · rename_i stop
      rw [if_pos stop,Option.map_some,List.append_nil] at e
      exact (WP.spec_ok _).mpr ⟨xs,e,h⟩
    rename_i hp
    rw [if_neg hp] at e
    apply WP.spec_bind (parse_datum_refines _ _ (Nat.lt_of_not_le hp))
    intro r hr
    cases r with
    | none =>
      dsimp only [Parsed] at hr
      rw [hr] at e
      exact (WP.spec_ok _).mpr ⟨e,h.len,h.prior,rfl,by simp⟩
    | some pair =>
      obtain ⟨d,q⟩ := pair
      dsimp only [Parsed] at hr
      rw [hr] at e
      obtain ⟨z,ez,hz⟩ := WP.spec_imp_exists (save h d)
      simp only [slice_len_ok,bind_tc_ok,ge_iff_le,UScalar.lt_equiv,UScalar.le_equiv,Slice.len_val] at ez
      simp only [uncurry,em,bind_tc_ok]
      have ei : core.num.Usize.wrapping_add b n = ok ⟨b.bv+n.bv⟩ := rfl
      rw [ei,bind_tc_ok] at ez
      simp only [ei,bind_tc_ok,ez,WP.spec_ok]
      refine ⟨⟨_,vm.symm ▸ hz,?_⟩,by omega⟩
      rw [e]
      dsimp only [Bind.bind,Option.bind]
      cases parseData (bytes s) (s.length-m.val) q.val <;> simp [List.append_assoc]
  · refine ⟨[],initial _ _,?_⟩
    simp only [show (0#usize).val = 0 from rfl,show (1#usize).val = 1 from rfl,
      Nat.sub_zero,List.nil_append,Option.map_id_fun',id_eq]

theorem empty_script (s : Script) : core.slice.Slice.is_empty s = ok (bytes s).isEmpty := by
  simp only [core.slice.Slice.is_empty,slice_len_ok,bind_tc_ok]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,UScalar.eq_equiv,Slice.len_val,List.isEmpty_iff_length_eq_zero,
    bytes,List.length_map]; rfl

private theorem parse_null_data_refines (s : Script) (a : Data) (b : Std.Usize) :
    parse_null_data s a b ⦃ DataResult a b.val (nullData (bytes s)) ⦄ := by
  rw [parse_null_data,empty_script,bind_tc_ok,nullData]
  split
  · rename_i he
    have z := List.isEmpty_iff_length_eq_zero.mp he
    rw [List.getElem?_eq_none z.le,if_neg (by decide)]
    exact (WP.spec_ok _).mpr ⟨rfl,initial a _⟩
  rename_i he
  have pos : 0 < s.length := by
    simp only [List.isEmpty_iff_length_eq_zero,bytes,List.length_map] at he
    exact Nat.pos_of_ne_zero he
  have first : (bytes s)[0]? = some s.val[0].bv := by
    rw [bytes,List.getElem?_map,List.getElem?_eq_getElem pos]; rfl
  simp only [slice_index_usize_ok s 0#usize pos,bind_tc_ok,bne_iff_ne,first,Option.some.injEq]
  split
  · rename_i ne
    rw [if_neg (show s.val[0].bv ≠ 106 from mt (u8_eq_iff _ _).mpr ne)]
    exact (WP.spec_ok _).mpr ⟨rfl,initial _ _⟩
  · rename_i eq
    rw [if_pos (show s.val[0].bv = 106 from (u8_eq_iff _ _).mp (not_not.mp eq)),show (bytes s).length = s.length from List.length_map _]
    exact parser s a b

theorem explicit_asset_eq (a : jets.elements.Confidential) :
    explicit_asset a = ok (explicitAsset (confidential a)) := by cases a <;> rfl

theorem explicit_amount_eq (v : jets.elements.Amount) :
    explicit_amount v = ok (explicitAmount (value v)) := by cases v <;> rfl

private theorem blinded_asset_eq (a : jets.elements.Confidential) :
    blinded_asset a = ok (blindedAsset (confidential a)) := by cases a <;> rfl

private theorem parsed_rows (s : Script) (a : Data) (b : Std.Usize) :
    ∃ r g flag n xs, parse_null_data s a b = ok (r,g) ∧
      (match r with
      | core.option.Option.None => ok (false,0#usize)
      | core.option.Option.Some j => ok (true,j)) = (ok (flag,n) : RustM _) ∧
      nullData (bytes s) = (if flag then some xs else none) ∧ Saved a g b.val n.val xs ∧
      (nullData (bytes s)).getD [] = xs := by
  obtain ⟨⟨r,g⟩,e,h⟩ := WP.spec_imp_exists (parse_null_data_refines s a b)
  cases r with
  | none =>
    obtain ⟨eq,h⟩ := h
    exact ⟨_,_,false,0#usize,[],e,rfl,eq,h,by rw [eq]; rfl⟩
  | some n =>
    obtain ⟨xs,eq,h⟩ := h
    exact ⟨_,_,true,n,xs,e,rfl,eq,h,by rw [eq]; rfl⟩

/-- The used prefix survives even if a later script is malformed. The caller
only needs space for complete, valid null-data scripts. -/
theorem prepare_output_refines (a : jets.elements.Confidential) (v : jets.elements.Amount)
    (nonce : jets.elements.Confidential) (s range surj : Script) (ds : Data) (b : Std.Usize) :
    prepare_output a v nonce s range surj ds b ⦃ fun (r,g,u) =>
      g.length = ds.length ∧ g.val.take b.val = ds.val.take b.val ∧
      match r with
      | .Err e => e = .OutOfBounds ∧ u = b ∧ ds.length < b.val + ((nullData (bytes s)).getD []).length
      | .Ok o => u.val = b.val + ((nullData (bytes s)).getD []).length ∧ u.val ≤ g.length ∧
        o.start.val + o.count.val = u.val ∧
        output g o = prepareOutput (confidential a) (value v) (confidential nonce)
          (bytes s) (bytes range) (bytes surj) ⦄ := by
  simp only [prepare_output,slice_len_ok,bind_tc_ok,gt_iff_lt,UScalar.lt_equiv,Slice.len_val]
  split
  · rename_i big; exact (WP.spec_ok _).mpr ⟨rfl,rfl,rfl,rfl,by omega⟩
  rename_i fit
  obtain ⟨r,g,flag,n,xs,er,en,ex,h,hx⟩ := parsed_rows s ds b
  obtain ⟨d,ed,vd⟩ := size_sub g.len b (by rw [Slice.len_val,h.len]; exact Nat.le_of_not_lt fit)
  rw [Slice.len_val] at vd
  simp only [er,bind_tc_ok,uncurry,ed,hx,h.count]
  apply WP.spec_bind (Pₘ := fun y => y = (flag,n))
  · apply WP.exists_imp_spec; exact ⟨_,by cases r <;> exact en,rfl⟩
  intro y hy
  simp only [hy,uncurry]
  split
  · rename_i big
    exact (WP.spec_ok _).mpr ⟨h.len,h.prior,rfl,rfl,by have := h.len; omega⟩
  rename_i small
  have bound : b.val+n.val ≤ g.length := by have := h.len; omega
  obtain ⟨u,eu,vu⟩ := size_add b n (bound.trans g.length_ineq)
  obtain ⟨w,ew,vw⟩ := normalized v
  simp only [eu,ew,empty_script,explicit_asset_eq,explicit_amount_eq,blind,blinded_asset_eq,bind_tc_ok]
  apply WP.spec_bind (hash_bytes _); intro _ hs
  apply WP.spec_bind (proof_refines _ _); intro _ hr
  apply WP.spec_bind (proof_refines _ _); intro _ hp
  simp only [WP.spec_ok,output,prepareOutput,h.stored bound,vu,vw,ex]
  exact ⟨h.len,h.prior,trivial,bound,trivial,by rw [hs,hr,hp]; rfl⟩

theorem output_preserved {a g : Data} {n : Nat} (p : g.val.take n = a.val.take n)
    (o : ElementsOutputView) (h : o.start.val + o.count.val ≤ n) :
    output g o = output a o := by
  have eq := congrArg (List.take (o.start.val + o.count.val)) p
  simp only [List.take_take,min_eq_left h] at eq
  simp only [output,List.take_drop,eq]
end

section -- ElementsCache
/-- Each input comes from its own outpoint and raw issuance. The data for
every output is read from the common, live instruction buffer. -/
def InputReady (i : ElementsInputView) :=
  ∃ b p a v r, input i = prepareInput b p a v r

def OutputReady (ds : Data) (o : ElementsOutputView) :=
  o.start.val + o.count.val ≤ ds.length ∧
  ∃ a v n s r p, output ds o = prepareOutput a v n s r p

theorem prepare_input_ready (b : jets.tx.BaseInputView) (p : jets.tx.OptHash)
    (a : jets.elements.Confidential) (v : jets.elements.Amount) (r : jets.elements.RawIssuance) :
    prepare_input b p a v r ⦃ InputReady ⦄ := by
  obtain ⟨i,ei,hi⟩ := WP.spec_imp_exists (prepare_input_refines b p a v r)
  rw [ei]
  exact (WP.spec_ok _).mpr ⟨_,_,_,_,_,hi⟩

/-- Appending a script establishes readiness of its row and preserves every
earlier row whose data lies in the occupied prefix. -/
theorem prepare_output_ready (a : jets.elements.Confidential) (v : jets.elements.Amount)
    (n : jets.elements.Confidential) (s range surj : Script) (ds : Data) (b : Std.Usize)
    {o g u} (he : prepare_output a v n s range surj ds b = ok (.Ok o,g,u)) :
    OutputReady g o ∧ o.start.val + o.count.val = u.val ∧
    ∀ old, OutputReady ds old → old.start.val + old.count.val ≤ b.val → OutputReady g old := by
  obtain ⟨⟨_,_,_⟩,e,h⟩ := WP.spec_imp_exists (prepare_output_refines a v n s range surj ds b)
  rw [he] at e
  cases e
  obtain ⟨len,prefixEq,_,bound,endEq,view⟩ := h
  refine ⟨⟨endEq.trans_le bound,_,_,_,_,_,_,view⟩,endEq,?_⟩
  intro old ready earlier
  exact ⟨len.symm ▸ ready.1,by rw [output_preserved prefixEq old earlier]; exact ready.2⟩

structure RowsWf (tx : ElementsTxView) : Prop where
  inputs : ∀ i ∈ tx.inputs.val, InputReady i
  outputs : ∀ o ∈ tx.outputs.val, OutputReady tx.data o

private theorem normal (a : Simplicity.Elements.Amount) : Simplicity.Elements.normalize a ≠ .absent := by
  cases a <;> simp [Simplicity.Elements.normalize]

theorem input_amounts {i : ElementsInputView} (h : InputReady i) :
    i.amount ≠ .None ∧ i.issuance.asset ≠ .None ∧ i.issuance.token ≠ .None := by
  obtain ⟨b,p,a,v,r,e⟩ := h
  have hv := congrArg Input.amount e
  have hi := congrArg Input.issuance e
  have ha := congrArg Simplicity.Elements.Issuance.asset hi
  have ht := congrArg Simplicity.Elements.Issuance.token hi
  refine ⟨fun z => normal v (hv.symm.trans (by simp only [input,z,value])),
    fun z => normal r.asset (ha.symm.trans (by simp only [input,issue,z,value])),?_⟩
  intro z
  have ne : (Simplicity.Elements.issuance b r).token ≠ .absent := by
    simp only [Simplicity.Elements.issuance,issuanceFields]
    split_ifs <;> first | exact normal _ | contradiction | simp
  exact ne (ht.symm.trans (by simp only [input,issue,z,value]))

theorem output_amount {ds o} (h : OutputReady ds o) : o.amount ≠ .None := by
  obtain ⟨_,a,v,n,s,r,p,e⟩ := h
  have hv := congrArg Output.amount e
  intro z
  exact normal v (hv.symm.trans (by simp only [output,z,value]))

def cacheView (c : ElementsCache) : Cache :=
  ⟨transaction c.tx,viewInputs c.inputs,viewIssuances c.issuances,viewOutputs c.outputs,
    bytesToHash256 c.inputs_hash,bytesToHash256 c.input_utxos_hash,bytesToHash256 c.issuances_hash,
    bytesToHash256 c.outputs_hash,bytesToHash256 c.tx_hash⟩

def runView (r : ElementsRun) : Run :=
  ⟨cacheView r.cache,tapView r.tap,tapCache r.tap_cache,r.ix.bv,bytesToHash256 r.genesis,
    bytesToHash256 r.sig_all_hash⟩

structure PreparedElementsWf (c : ElementsCache) : Prop where
  rows : RowsWf c.tx
  counts : c.tx.inputs.length < 2^32 ∧ c.tx.outputs.length < 2^32
  hashes : cacheView c = prepareCache (transaction c.tx)
  capacity : c.num_fees.val ≤ c.fees.length
  table : FeeTable (transaction c.tx).outputs (live c.fees c.num_fees.val)

structure ElementsRunWf (r : ElementsRun) : Prop where
  prepared : PreparedElementsWf r.cache
  current : r.ix.val < r.cache.tx.inputs.length
  path : r.tap.path.length ≤ 128
  computed : runView r = run (cacheView r.cache) (tapView r.tap) (bytesToHash256 r.genesis) r.ix.bv

theorem output_ranges_fit_refines (os : Slice ElementsOutputView) (len : Std.Usize) :
    output_ranges_fit os len ⦃ fun b => b = true ↔
      ∀ i (hi : i < os.length), os.val[i].start.val + os.val[i].count.val ≤ len.val ⦄ := by
  rw [output_ranges_fit,slice_len_ok,bind_tc_ok,output_ranges_fit_loop]
  apply loop.spec_decr_nat (measure := fun n => n.val)
    (inv := fun n => n.val ≤ os.length ∧ ∀ i (hi : i < os.length), n.val ≤ i →
      os.val[i].start.val + os.val[i].count.val ≤ len.val)
  · rintro n ⟨hn,prev⟩
    unfold output_ranges_fit_loop.body
    split
    · rename_i pos
      change 0 < n.val at pos
      obtain ⟨k,ek,vk⟩ := size_dec n pos
      have hk : k.val < os.length := by omega
      simp only [ek,bind_tc_ok,slice_index_usize_ok os k hk,gt_iff_lt,UScalar.lt_equiv]
      split
      · exact (WP.spec_ok _).mpr ⟨(by intro he; cases he),fun h => by have := h _ hk; omega⟩
      rename_i fits
      obtain ⟨d,ed,vd,_⟩ := WP.spec_imp_exists (UScalar.sub_bv_spec (x := len) (y := os.val[k.val].start) (Nat.le_of_not_lt fits))
      simp only [ed,bind_tc_ok]
      split
      · exact (WP.spec_ok _).mpr ⟨(by intro he; cases he),fun h => by have := h _ hk; omega⟩
      refine (WP.spec_ok _).mpr ⟨⟨hk.le,?_⟩,by omega⟩
      intro i hi h
      rcases h.eq_or_lt with rfl | lt
      · omega
      · exact prev _ hi (by omega)
    · rename_i stop
      change ¬ 0 < n.val at stop
      exact (WP.spec_ok _).mpr ⟨fun _ i hi => prev i hi (by omega),fun _ => rfl⟩
  · simp only [Slice.len_val]
    exact ⟨le_rfl,fun _ hi h => False.elim (Nat.not_le_of_lt hi h)⟩

theorem prepare_elements_cache_refines (t : ElementsTxView) (f : Fees) (h : RowsWf t) :
    prepare_elements_cache t f ⦃ fun (res,g) => match res with
      | .Err e => (e = .Failed ∧ (2^32 ≤ t.inputs.length ∨ 2^32 ≤ t.outputs.length)) ∨
          (e = .OutOfBounds ∧ f.length < (feeRows (transaction t).outputs).length)
      | .Ok c => c.tx = t ∧ c.fees = g ∧ PreparedElementsWf c ⦄ := by
  simp only [prepare_elements_cache,lift,slice_len_ok,bind_tc_ok,gt_iff_lt,UScalar.lt_equiv,
    U32.cast_Usize_val_eq,Slice.len_val,u32_max_val]
  split
  · exact (WP.spec_ok _).mpr (.inl ⟨rfl,Or.inl (by omega)⟩)
  split
  · exact (WP.spec_ok _).mpr (.inl ⟨rfl,Or.inr (by omega)⟩)
  obtain ⟨b,eb,hb⟩ := WP.spec_imp_exists (output_ranges_fit_refines t.outputs t.data.len)
  have valid : b = true := hb.mpr fun i hi => by
    rw [Slice.len_val]
    exact (h.outputs _ (List.getElem_mem hi)).1
  simp only [eb,valid,bind_tc_ok,↓reduceIte]
  apply WP.spec_bind (prepare_fees_refines t.data _ _)
  rintro ⟨res,g⟩ fees
  cases res with
  | Err e => exact (WP.spec_ok _).mpr (.inr fees)
  | Ok n =>
    obtain ⟨cap,table⟩ := fees
    obtain ⟨_,ev,hv⟩ := to_be_bytes_bv t.header.version
    obtain ⟨_,el,hl⟩ := to_be_bytes_bv t.header.lock_time
    simp only [uncurry,ev,el,bind_tc_ok]
    apply WP.spec_bind (hash_inputs_refines _ _); intro i hi
    apply WP.spec_bind (hash_issuances_refines _); intro j hj
    apply WP.spec_bind (hash_outputs_refines t.data _); intro o ho
    apply WP.spec_bind (triple_refines _ _ _); intro _ ins
    apply WP.spec_bind (pair_refines _ _); intro _ utxos
    apply WP.spec_bind (four_refines _ _ _ _); intro _ iss
    apply WP.spec_bind (four_refines _ _ _ _); intro _ outs
    apply WP.spec_bind stream_refines; intro _ init
    apply WP.spec_bind (append_array init _); intro _ h1
    apply WP.spec_bind (append_array h1 _); intro _ h2
    apply WP.spec_bind (append_hash h2 _); intro _ h3
    apply WP.spec_bind (append_hash h3 _); intro _ h4
    apply WP.spec_bind (append_hash h4 _); intro _ h5
    apply WP.spec_bind (append_hash h5 _); intro _ h6
    apply WP.spec_bind (append_hash h6 _); intro _ h7
    apply WP.spec_bind (finish_refines h7); intro _ ht
    refine (WP.spec_ok _).mpr ⟨rfl,rfl,h,?_,?_,cap,table⟩
    · change t.inputs.length < 2^32 ∧ t.outputs.length < 2^32; omega
    · simp only [cacheView,transaction,prepareCache,header,← hi,← hj,← ho,txHash,digest,
        append_bytes,ht,hv,hl,ins,utxos,iss,outs,viewInputs,viewIssuances,viewOutputs]

theorem leaf_tag : toHash256 TAPLEAF_MIDSTATE = leafTag := by decide +kernel
theorem branch_tag : toHash256 TAPBRANCH_MIDSTATE = branchTag := by decide +kernel
theorem tweak_tag : toHash256 TAPTWEAK_MIDSTATE = tweakTag := by decide +kernel
theorem lbtc_asset : bytesToHash256 LBTC_ASSET = lbtcAsset := by decide +kernel

theorem prepare_elements_run_refines {c : ElementsCache} (hc : PreparedElementsWf c)
    (t : jets.tx.TapView) (g : Hash) (ix : Std.U32) :
    ElementsCache.run c t g ix ⦃ fun res => match res with
      | .Err e => e = .Failed ∧ (c.tx.inputs.length ≤ ix.val ∨ 128 < t.path.length)
      | .Ok r => r.cache = c ∧ r.tap = t ∧ r.ix = ix ∧ r.genesis = g ∧ ElementsRunWf r ⦄ := by
  simp only [ElementsCache.run,lift,slice_len_ok,bind_tc_ok,ge_iff_le,gt_iff_lt,
    UScalar.lt_equiv,UScalar.le_equiv,U32.cast_Usize_val_eq,Slice.len_val,show (128#usize).val = 128 from rfl]
  split
  · rename_i e; exact (WP.spec_ok _).mpr ⟨rfl,Or.inl e⟩
  rename_i hi
  split
  · rename_i e; exact (WP.spec_ok _).mpr ⟨rfl,Or.inr e⟩
  rename_i hp
  apply WP.spec_bind (compute_tap_cache_refines _ _); intro tc ht
  rw [leaf_tag] at ht
  apply WP.spec_bind stream_refines; intro _ init
  apply WP.spec_bind (append_hash init _); intro _ h1
  apply WP.spec_bind (append_hash h1 _); intro _ h2
  apply WP.spec_bind (append_hash h2 _); intro _ h3
  apply WP.spec_bind (append_hash h3 _); intro _ h4
  obtain ⟨b,eb,hb⟩ := to_be_bytes_bv ix
  rw [eb,bind_tc_ok]
  apply WP.spec_bind (append_array h4 b); intro _ h5
  apply WP.spec_bind (finish_refines h5); intro _ h6
  refine (WP.spec_ok _).mpr ⟨rfl,rfl,rfl,rfl,hc,Nat.lt_of_not_le hi,Nat.le_of_not_lt hp,?_⟩
  simp only [runView,run,h6,← ht,sigAllHash,digest,append_bytes,hb,cacheView,tapCache]
end

end SimplicityCore.Verification.Elements
