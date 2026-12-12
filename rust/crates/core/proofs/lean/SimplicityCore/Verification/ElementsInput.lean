import SimplicityCore.Spec.Jets.ElementsTx
import SimplicityCore.Verification.JetsTx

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

def confidential : jets.elements.Confidential → Simplicity.Elements.Confidential
  | .None => .absent
  | .Explicit x => .explicit (bytesToHash256 x)
  | .Blinded b x => .blinded b (bytesToHash256 x)

def value : jets.elements.Amount → Simplicity.Elements.Amount
  | .None => .absent
  | .Explicit n => .explicit n.bv
  | .Blinded b x => .blinded b (bytesToHash256 x)

def rawView (r : jets.elements.RawIssuance) : Simplicity.Elements.RawIssuance :=
  ⟨bytesToHash256 r.blinding_nonce,bytesToHash256 r.asset_entropy,value r.amount,value r.inflation_keys,
    r.amount_range_proof.val.map UScalar.bv,r.inflation_keys_range_proof.val.map UScalar.bv⟩

def issue (x : jets.elements.Issuance) : Simplicity.Elements.Issuance :=
  ⟨x.present,x.reissue,bytesToHash256 x.nonce,bytesToHash256 x.field,bytesToHash256 x.entropy,
    bytesToHash256 x.asset_id,bytesToHash256 x.token_id,value x.asset,value x.token,
    bytesToHash256 x.asset_proof,bytesToHash256 x.token_proof⟩

def input (i : ElementsInputView) : Input :=
  ⟨baseInput i.base,optHash i.pegin,confidential i.asset,value i.amount,issue i.issuance⟩

def instruction (d : jets.elements.Datum) : Simplicity.Elements.Datum :=
  ⟨d.code.bv,bytesToHash256 d.hash⟩

def output (data : Slice jets.elements.Datum) (o : ElementsOutputView) : Output :=
  ⟨confidential o.asset,value o.amount,confidential o.nonce,bytesToHash256 o.script,
   o.empty_script,o.raw_fee,bytesToHash256 o.range,bytesToHash256 o.surjection,
   if o.null_data then some (((data.val.drop o.start.val).take o.count.val).map instruction) else none⟩

def transaction (t : ElementsTxView) : Transaction :=
  ⟨header t.header,t.inputs.val.map input,t.outputs.val.map (output t.data)⟩

theorem hash_injective : Function.Injective bytesToHash256 := by
  intro a b h
  rw [bytesToHash256_eq_iff,bytesToHash256_toBytes] at h
  exact Subtype.ext (List.map_injective_iff.mpr (fun x y e =>
    UScalar.eq_of_val_eq (congrArg BitVec.toNat e)) h)

theorem hash_bytes (xs : Slice Std.U8) :
    sha256.hash_bytes xs ⦃ fun h => bytesToHash256 h = Simplicity.SHA256.hashBytes (xs.val.map UScalar.bv) ⦄ := by
  obtain ⟨h,e,v⟩ := hash_bytes_refines xs
  exact WP.exists_imp_spec ⟨h,e,bytesToHash256_of_toBytesList v⟩

theorem proof_refines (b : Bool) (xs : Slice Std.U8) :
    jets.elements.proof b xs ⦃ fun h => bytesToHash256 h = proofHash b (xs.val.map UScalar.bv) ⦄ := by
  unfold jets.elements.proof proofHash
  split
  · exact hash_bytes _
  · exact hash_bytes _

theorem normalized (a : jets.elements.Amount) :
    ∃ v, jets.elements.normalize a = ok v ∧ value v = Simplicity.Elements.normalize (value a) := by
  cases a <;> exact ⟨_,rfl,rfl⟩

theorem blind (a : jets.elements.Amount) : blinded a = ok (isBlinded (value a)) := by cases a <;> rfl

private theorem little (v : Std.U32) :
    ∃ a, core.num.U32.to_le_bytes v = ok a ∧ toBytesList a = (Hash256.wordToBytes v.bv).reverse := by
  unfold core.num.U32.to_le_bytes rust_primitives.slice.array_from_fn
  simp only [show (4#usize).val = 4 from rfl, rust_primitives.slice.array_from_fn_go,
    core.num.U32.to_le_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8,
    core.num.U32.to_le_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut,lift,bind_tc_ok]
  have cast (n : Nat) : UScalar.cast .U32 (⟨BitVec.ofNat _ n⟩ : Std.Usize) =
      (⟨BitVec.ofNat _ n⟩ : Std.U32) := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]; simp only [UScalar.val,BitVec.toNat_ofNat,UScalarTy.numBits]
    exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by rcases System.Platform.numBits_eq with h|h <;> omega))
  simp only [cast]
  refine ⟨_,by rfl,?_⟩
  rfl

private theorem compress (a b : Hash) :
    (do
      let z ← sha256.compress_2x32 sha256.IV a b
      sha256.state_to_bytes z) ⦃ fun h => bytesToHash256 h =
        Simplicity.SHA256.compress2x32 Simplicity.SHA256.iv (bytesToHash256 a) (bytesToHash256 b) ⦄ := by
  obtain ⟨s,es,hs⟩ := compress_2x32_refines sha256.IV a b _ _
    (bytesToHash256_toBytes a).symm (bytesToHash256_toBytes b).symm
  obtain ⟨z,ez,hz⟩ := state_to_bytes_refines s
  rw [es,bind_tc_ok,ez,WP.spec_ok,← iv_refines,← hs]
  exact bytesToHash256_of_toBytesList hz

theorem entropy_refines (a : Hash) (v : Std.U32) (b : Hash) :
    calculate_issuance_entropy a v b ⦃ fun h => bytesToHash256 h =
      calculateIssuanceEntropy (bytesToHash256 a) v.bv (bytesToHash256 b) ⦄ := by
  obtain ⟨l,el,hl⟩ := little v
  simp only [calculate_issuance_entropy,lift,bind_tc_ok,el,calculateIssuanceEntropy,append_bytes,← hl]
  apply WP.spec_bind stream_refines; intro _ h
  apply WP.spec_bind (append_hash h _); intro _ h1
  apply WP.spec_bind (append_array h1 _); intro _ h2
  apply WP.spec_bind (finish_refines h2); intro z hz
  apply WP.spec_bind (hash_bytes _); intro p hp
  rw [← hz,bytesToHash256_toBytes]
  change bytesToHash256 p = Simplicity.SHA256.hashBytes (toBytesList z) at hp
  rw [← hp]; exact compress p b

theorem identifier_refines (h : Hash) (k : Std.U8) :
    jets.elements.identifier h k ⦃ fun z => bytesToHash256 z =
      Simplicity.Elements.identifier (bytesToHash256 h) k.bv ⦄ := by
  let a := Array.repeat 32#usize 0#u8
  have ha : Array.update a 0#usize k = ok (a.set 0#usize k) := rfl
  rw [jets.elements.identifier,ha,bind_tc_ok]
  have e : bytesToHash256 (a.set 0#usize k) = ⟨k.bv ++ (0 : BitVec 24),0,0,0,0,0,0,0⟩ := by
    rw [bytesToHash256_eq_iff,toBytesList_set,toBytesList_repeat]
    have e : Hash256.wordToBytes (k.bv ++ (0 : BitVec 24)) = [k.bv,0,0,0] := by
      unfold Hash256.wordToBytes
      simp only [List.cons.injEq, and_true]
      repeat' constructor
      all_goals apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]; grind
    rw [Hash256.toBytes,e,show (32#usize).val = 32 from rfl,show (0#usize).val = 0 from rfl]
    change k.bv :: List.replicate 31 0#8 = k.bv :: _
    congr 1
    dsimp only
    decide +kernel
  unfold Simplicity.Elements.identifier
  rw [← e]; exact compress _ _

theorem zero_hash : bytesToHash256 (Array.repeat 32#usize 0#u8) = .zero := by decide +kernel

private theorem fields_refines (b : jets.tx.BaseInputView) (p r : Bool) (f : Hash)
    (a k : jets.elements.Amount) :
    issuance_fields b p r f a k ⦃ fun (e,t,i,j) =>
      (bytesToHash256 e,value t,bytesToHash256 i,bytesToHash256 j) =
        issuanceFields (baseInput b) p r (bytesToHash256 f) (value a) (value k) ⦄ := by
  simp only [issuance_fields,issuanceFields,blind,bind_tc_ok]
  split
  · have kind : (if isBlinded (value a) then ok 2#u8 else ok 1#u8) =
        (ok (if isBlinded (value a) then 2#u8 else 1#u8) : RustM _) := by split <;> rfl
    rw [kind,bind_tc_ok]
    split
    · apply WP.spec_bind (identifier_refines _ _); intro _ h
      apply WP.spec_bind (identifier_refines _ _); intro _ h'
      simp only [WP.spec_ok,h,h']; split <;> rfl
    · obtain ⟨v,ev,hv⟩ := normalized k
      simp only [ev,bind_tc_ok]
      apply WP.spec_bind (entropy_refines _ _ _); intro _ he
      apply WP.spec_bind (identifier_refines _ _); intro _ h
      apply WP.spec_bind (identifier_refines _ _); intro _ h'
      simp only [WP.spec_ok,h,h',he,hv]; split <;> rfl
  · simp only [WP.spec_ok,zero_hash]; rfl

theorem issuance_refines (b : jets.tx.BaseInputView) (r : jets.elements.RawIssuance) :
    jets.elements.issuance b r ⦃ fun x => issue x = Simplicity.Elements.issuance (baseInput b) (rawView r) ⦄ := by
  obtain ⟨i,ei,_,hi⟩ := WP.spec_imp_exists (compare_refines r.blinding_nonce (Array.repeat 32#usize 0#u8))
  have nz : (i != 0#i8) = decide (bytesToHash256 r.blinding_nonce ≠ .zero) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne,decide_eq_true_eq,Ne,← zero_hash,hash_injective.eq_iff,hi]
  have abs (a : jets.elements.Amount) : absent a = ok (isAbsent (value a)) := by cases a <;> rfl
  obtain ⟨v,ev,hv⟩ := normalized r.amount
  have neg (z : Bool) : decide (¬z = true) = !z := by cases z <;> rfl
  simp only [jets.elements.issuance,abs,ei,nz,ev,neg,bind_tc_ok,blind]
  apply WP.spec_bind (fields_refines _ _ _ _ _ _)
  rintro ⟨e,t,a,k⟩ hf
  dsimp only [uncurry] at hf ⊢
  apply WP.spec_bind (proof_refines _ _); intro _ ha
  apply WP.spec_bind (proof_refines _ _); intro _ ht
  rw [hv] at hf
  simp only [WP.spec_ok,issue,Simplicity.Elements.issuance,rawView,ha,ht,hv]
  erw [← hf]; rfl

theorem prepare_input_refines (b : jets.tx.BaseInputView) (p : jets.tx.OptHash)
    (a : jets.elements.Confidential) (v : jets.elements.Amount) (r : jets.elements.RawIssuance) :
    prepare_input b p a v r ⦃ fun i =>
      input i = prepareInput (baseInput b) (optHash p) (confidential a) (value v) (rawView r) ⦄ := by
  obtain ⟨_,ev,hv⟩ := normalized v
  rw [prepare_input,ev,bind_tc_ok]
  apply WP.spec_bind (issuance_refines b r); intro _ he
  simp only [WP.spec_ok,input,prepareInput,hv,he]

end SimplicityCore.Verification.Elements
