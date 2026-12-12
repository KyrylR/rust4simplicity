import SimplicityCore.Verification.ElementsHashes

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

end SimplicityCore.Verification.Elements
