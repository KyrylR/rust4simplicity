/- Totality of transaction preparation and the Elements jet dispatcher.
The statements quantify over arbitrary slices and environments, including
exhausted scratch storage, invalid indices and malformed contexts. -/
import SimplicityCore.Verification.JetsBitcoin

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common SimplicityCore.Verification.Sha256
open SimplicityCore.Verification.Codec
open simplicity_core

namespace SimplicityCore.Verification.Elements

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

open scoped SimplicityCore.Verification.Bitcoin

@[local step] private theorem hash_bytes_total (msg : Slice Std.U8) :
    sha256.hash_bytes msg ⦃ fun _ => True ⦄ := by
  obtain ⟨_,h,_⟩ := hash_bytes_refines msg
  exact WP.exists_imp_spec ⟨_,h,trivial⟩

@[local step] private theorem split_total (s : Slice Std.U8) (n : Std.Usize)
    (h : ¬ n > Slice.len s) :
    core.slice.Slice.split_at s n ⦃ fun _ => True ⦄ := by
  have hn : n.val ≤ s.length := by rw [← Slice.len_val]; exact le_of_not_gt h
  simp only [core.slice.Slice.split_at, rust_primitives.slice.slice_split_at,
    Aeneas.Std.core.slice.Slice.split_at, hn, ↓reduceDIte, WP.spec_ok]

@[step] theorem extension_total
    (id : Std.U32) :
    jets.elements.extension id ⦃ fun _ => True ⦄ := by
  unfold jets.elements.extension
  wire_steps

@[step] theorem elements_jet_in_bits_total
    (id : Std.U32) :
    jets.elements.elements_jet_in_bits id ⦃ fun _ => True ⦄ := by
  unfold jets.elements.elements_jet_in_bits
  wire_steps

@[step] theorem elements_jet_out_bits_total
    (id : Std.U32) :
    jets.elements.elements_jet_out_bits id ⦃ fun _ => True ⦄ := by
  unfold jets.elements.elements_jet_out_bits
  wire_steps

@[step] theorem cached_hash_total
    (id : Std.U32) (run : jets.elements.ElementsRun) :
    jets.elements.cached_hash id run ⦃ fun _ => True ⦄ := by
  rcases id with ⟨id⟩
  unfold jets.elements.cached_hash
  wire_steps

@[step] theorem scalar_total
    (id : Std.U32) (cells : Slice Std.U8) (w : Std.U32) (x : Std.U32)
    (run : jets.elements.ElementsRun) :
    jets.elements.scalar id cells w x run ⦃ fun _ => True ⦄ := by
  rcases id with ⟨id⟩
  unfold jets.elements.scalar
  wire_steps

@[step] theorem write_pair_total
    (cells : Slice Std.U8) (w : Std.U32) (n : Std.U8) :
    jets.elements.write_pair cells w n ⦃ fun _ => True ⦄ := by
  unfold jets.elements.write_pair
  wire_steps

@[step] theorem write_conf_total
    (cells : Slice Std.U8) (w : Std.U32) (conf : jets.elements.Confidential) :
    jets.elements.write_conf cells w conf ⦃ fun _ => True ⦄ := by
  unfold jets.elements.write_conf
  induction conf <;> wire_steps

@[step] theorem write_amount_total
    (cells : Slice Std.U8) (w : Std.U32) (amt : jets.elements.Amount) :
    jets.elements.write_amount cells w amt ⦃ fun _ => True ⦄ := by
  unfold jets.elements.write_amount
  induction amt <;> wire_steps

@[step] theorem write_value_total
    (cells : Slice Std.U8) (w : Std.U32) (asset : jets.elements.Confidential)
    (amt : jets.elements.Amount) :
    jets.elements.write_value cells w asset amt ⦃ fun _ => True ⦄ := by
  unfold jets.elements.write_value
  wire_steps

@[step] theorem append_conf_total
    (ctx : jets.ctx8.Sha256Ctx8) (value : jets.elements.Confidential)
    (even : Std.U8) :
    jets.elements.append_conf ctx value even ⦃ fun _ => True ⦄ := by
  unfold jets.elements.append_conf
  induction value <;> wire_steps

@[step] theorem append_amount_total
    (ctx : jets.ctx8.Sha256Ctx8) (value : jets.elements.Amount) :
    jets.elements.append_amount ctx value ⦃ fun _ => True ⦄ := by
  unfold jets.elements.append_amount
  induction value <;> wire_steps

@[step] theorem append_value_total
    (ctx : jets.ctx8.Sha256Ctx8) (asset : jets.elements.Confidential)
    (amount : jets.elements.Amount) :
    jets.elements.append_value ctx asset amount ⦃ fun _ => True ⦄ := by
  unfold jets.elements.append_value
  wire_steps

@[step] theorem output_hash_total
    (o : jets.elements.ElementsOutputView) :
    jets.elements.output_hash o ⦃ fun _ => True ⦄ := by
  unfold jets.elements.output_hash
  wire_steps

@[step] theorem explicit_amount_total
    (a : jets.elements.Amount) :
    jets.elements.explicit_amount a ⦃ fun _ => True ⦄ := by
  unfold jets.elements.explicit_amount
  induction a <;> wire_steps

@[step] theorem explicit_asset_total
    (a : jets.elements.Confidential) :
    jets.elements.explicit_asset a ⦃ fun _ => True ⦄ := by
  unfold jets.elements.explicit_asset
  induction a <;> wire_steps

@[step] theorem write_output_total
    (id : Std.U32) (cells : Slice Std.U8) (w : Std.U32)
    (o : jets.elements.ElementsOutputView) :
    jets.elements.write_output id cells w o ⦃ fun _ => True ⦄ := by
  rcases id with ⟨id⟩
  unfold jets.elements.write_output
  wire_steps

@[step] theorem write_datum_total
    (cells : Slice Std.U8) (w : Std.U32) (o : jets.elements.ElementsOutputView)
    (data : Slice jets.elements.Datum) (j : Std.Usize) :
    jets.elements.write_datum cells w o data j ⦃ fun _ => True ⦄ := by
  unfold jets.elements.write_datum
  wire_steps

@[step] theorem append_blinding_total
    (ctx : jets.ctx8.Sha256Ctx8) (x : jets.elements.Issuance) :
    jets.elements.append_blinding ctx x ⦃ fun _ => True ⦄ := by
  unfold jets.elements.append_blinding
  wire_steps

@[step] theorem append_proofs_total
    (ctx : jets.ctx8.Sha256Ctx8) (x : jets.elements.Issuance) :
    jets.elements.append_proofs ctx x ⦃ fun _ => True ⦄ := by
  unfold jets.elements.append_proofs
  wire_steps

@[step] theorem append_issued_total
    (ctx : jets.ctx8.Sha256Ctx8) (present : Bool) (id : Array Std.U8 32#usize)
    (amount : jets.elements.Amount) :
    jets.elements.append_issued ctx present id amount ⦃ fun _ => True ⦄ := by
  unfold jets.elements.append_issued
  wire_steps

@[step] theorem issuance_hash_total
    (x : jets.elements.Issuance) :
    jets.elements.issuance_hash x ⦃ fun _ => True ⦄ := by
  unfold jets.elements.issuance_hash
  wire_steps

@[step] theorem write_issuance_total
    (id : Std.U32) (cells : Slice Std.U8) (w : Std.U32)
    (x : jets.elements.Issuance) :
    jets.elements.write_issuance id cells w x ⦃ fun _ => True ⦄ := by
  rcases id with ⟨id⟩
  unfold jets.elements.write_issuance
  wire_steps

@[step] theorem input_utxo_hash_total
    (row : jets.elements.ElementsInputView) :
    jets.elements.input_utxo_hash row ⦃ fun _ => True ⦄ := by
  unfold jets.elements.input_utxo_hash
  wire_steps

@[step] theorem append_point_total
    (ctx : jets.ctx8.Sha256Ctx8) (row : jets.elements.ElementsInputView) :
    jets.elements.append_point ctx row ⦃ fun _ => True ⦄ := by
  unfold jets.elements.append_point
  wire_steps

@[step] theorem input_hash_total
    (row : jets.elements.ElementsInputView) :
    jets.elements.input_hash row ⦃ fun _ => True ⦄ := by
  unfold jets.elements.input_hash
  wire_steps

@[step] theorem write_input_total
    (id : Std.U32) (cells : Slice Std.U8) (w : Std.U32)
    (row : jets.elements.ElementsInputView) :
    jets.elements.write_input id cells w row ⦃ fun _ => True ⦄ := by
  rcases id with ⟨id⟩
  unfold jets.elements.write_input
  wire_steps

@[step] theorem indexed_total
    (id : Std.U32) (cells : Slice Std.U8) (w : Std.U32)
    (run : jets.elements.ElementsRun) (i : Std.Usize) (j : Std.Usize) :
    jets.elements.indexed id cells w run i j ⦃ fun _ => True ⦄ := by
  rcases id with ⟨id⟩
  unfold jets.elements.indexed
  wire_steps

@[step] theorem identifier_total
    (entropy : Array Std.U8 32#usize) (kind : Std.U8) :
    jets.elements.identifier entropy kind ⦃ fun _ => True ⦄ := by
  unfold jets.elements.identifier
  wire_steps

@[step] theorem calculate_issuance_entropy_total
    (txid : Array Std.U8 32#usize) (vout : Std.U32)
    (contract : Array Std.U8 32#usize) :
    jets.elements.calculate_issuance_entropy txid vout contract ⦃ fun _ => True ⦄ := by
  unfold jets.elements.calculate_issuance_entropy
  wire_steps
  unfold core.num.U32.to_le_bytes rust_primitives.slice.array_from_fn
  simp only [show (4#usize).val = 4 from rfl, rust_primitives.slice.array_from_fn_go,
    core.num.U32.to_le_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8,
    core.num.U32.to_le_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut,
    lift, bind_tc_ok]
  wire_steps
  all_goals
    rw [UScalar.cast_val_eq, show (8#u32).val = 8 by simp]
    simp only [UScalar.val, UScalarTy.numBits, BitVec.toNat_ofNat, U32.max]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> norm_num [U32.numBits]

@[step] theorem build_hash_total
    (id : Std.U32) (cells : Slice Std.U8) (r : Std.U32) :
    jets.elements.build_hash id cells r ⦃ fun _ => True ⦄ := by
  rcases id with ⟨id⟩
  unfold jets.elements.build_hash
  wire_steps

@[step] theorem read_amount_total
    (cells : Slice Std.U8) (r : Std.U32) :
    jets.elements.read_amount cells r ⦃ fun _ => True ⦄ := by
  unfold jets.elements.read_amount
  wire_steps

@[step] theorem read_conf_total
    (cells : Slice Std.U8) (r : Std.U32) :
    jets.elements.read_conf cells r ⦃ fun _ => True ⦄ := by
  unfold jets.elements.read_conf
  wire_steps

@[step] theorem update_context_total
    (id : Std.U32) (cells : Slice Std.U8) (r : Std.U32) (w : Std.U32) :
    jets.elements.update_context id cells r w ⦃ fun _ => True ⦄ := by
  rcases id with ⟨id⟩
  unfold jets.elements.update_context
  wire_steps

@[step] theorem total_fee_loop_total
    (fees : Slice jets.elements.Fee) (asset : Array Std.U8 32#usize)
    (lo : Std.Usize) (hi : Std.Usize) (steps : Std.U32) :
    jets.elements.total_fee_loop fees asset lo hi steps ⦃ fun _ => True ⦄ := by
  unfold jets.elements.total_fee_loop
  apply loop.spec_decr_nat (measure := fun (_, _, n) => n.val) (inv := fun _ => True)
  · rintro ⟨lo, hi, steps⟩ _
    unfold jets.elements.total_fee_loop.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem total_fee_total
    (fees : Slice jets.elements.Fee) (count : Std.Usize)
    (asset : Array Std.U8 32#usize) :
    jets.elements.total_fee fees count asset ⦃ fun _ => True ⦄ := by
  unfold jets.elements.total_fee
  wire_steps

@[step] theorem execute_total
    (id : Std.U32) (d : jets.catalog.Extension) (cells : Slice Std.U8)
    (r : Std.U32) (w : Std.U32) (run : jets.elements.ElementsRun) :
    jets.elements.execute id d cells r w run ⦃ fun _ => True ⦄ := by
  rcases id with ⟨id⟩
  unfold jets.elements.execute
  wire_steps
  decide +kernel

@[step] theorem exec_elements_jet_total
    (id : Std.U32) (cells : Slice Std.U8) (r : Std.U32) (w : Std.U32)
    (run : jets.elements.ElementsRun) :
    jets.elements.exec_elements_jet id cells r w run ⦃ fun _ => True ⦄ := by
  unfold jets.elements.exec_elements_jet
  wire_steps

@[step] theorem Confidential.Insts.CoreCloneClone.clone_total
    (self : jets.elements.Confidential) :
    jets.elements.Confidential.Insts.CoreCloneClone.clone self ⦃ fun _ => True ⦄ := by
  exact WP.exists_imp_spec ⟨_, rfl, trivial⟩

@[step] theorem Amount.Insts.CoreCloneClone.clone_total
    (self : jets.elements.Amount) :
    jets.elements.Amount.Insts.CoreCloneClone.clone self ⦃ fun _ => True ⦄ := by
  exact WP.exists_imp_spec ⟨_, rfl, trivial⟩

@[step] theorem normalize_total
    (a : jets.elements.Amount) :
    jets.elements.normalize a ⦃ fun _ => True ⦄ := by
  unfold jets.elements.normalize
  induction a <;> wire_steps

@[step] theorem blinded_asset_total
    (a : jets.elements.Confidential) :
    jets.elements.blinded_asset a ⦃ fun _ => True ⦄ := by
  unfold jets.elements.blinded_asset
  induction a <;> wire_steps

@[step] theorem absent_total
    (a : jets.elements.Amount) :
    jets.elements.absent a ⦃ fun _ => True ⦄ := by
  unfold jets.elements.absent
  induction a <;> wire_steps

@[step] theorem blinded_total
    (a : jets.elements.Amount) :
    jets.elements.blinded a ⦃ fun _ => True ⦄ := by
  unfold jets.elements.blinded
  induction a <;> wire_steps

@[step] theorem proof_total
    (confidential : Bool) (bytes : Slice Std.U8) :
    jets.elements.proof confidential bytes ⦃ fun _ => True ⦄ := by
  unfold jets.elements.proof
  wire_steps

@[step] theorem Issuance.Insts.CoreCloneClone.clone_total
    (self : jets.elements.Issuance) :
    jets.elements.Issuance.Insts.CoreCloneClone.clone self ⦃ fun _ => True ⦄ := by
  exact WP.exists_imp_spec ⟨_, rfl, trivial⟩

@[step] theorem issuance_fields_total
    (base : jets.tx.BaseInputView) (present : Bool) (reissue : Bool)
    (field : Array Std.U8 32#usize) (asset : jets.elements.Amount)
    (keys : jets.elements.Amount) :
    jets.elements.issuance_fields base present reissue field asset keys ⦃ fun _ => True ⦄ := by
  unfold jets.elements.issuance_fields
  wire_steps

@[step] theorem issuance_total
    (base : jets.tx.BaseInputView) (raw : jets.elements.RawIssuance) :
    jets.elements.issuance base raw ⦃ fun _ => True ⦄ := by
  unfold jets.elements.issuance
  wire_steps

@[step] theorem ElementsInputView.Insts.CoreCloneClone.clone_total
    (self : jets.elements.ElementsInputView) :
    jets.elements.ElementsInputView.Insts.CoreCloneClone.clone self ⦃ fun _ => True ⦄ := by
  exact WP.exists_imp_spec ⟨_, rfl, trivial⟩

@[step] theorem prepare_input_total
    (base : jets.tx.BaseInputView) (pegin : jets.tx.OptHash)
    (asset : jets.elements.Confidential) (amount : jets.elements.Amount)
    (raw : jets.elements.RawIssuance) :
    jets.elements.prepare_input base pegin asset amount raw ⦃ fun _ => True ⦄ := by
  unfold jets.elements.prepare_input
  wire_steps

@[step] theorem Datum.Insts.CoreCloneClone.clone_total
    (self : jets.elements.Datum) :
    jets.elements.Datum.Insts.CoreCloneClone.clone self ⦃ fun _ => True ⦄ := by
  exact WP.exists_imp_spec ⟨_, rfl, trivial⟩

@[step] theorem push_length_total
    (script : Slice Std.U8) (pos : Std.Usize) (op : Std.U8) :
    jets.elements.push_length script pos op ⦃ fun _ => True ⦄ := by
  unfold jets.elements.push_length
  wire_steps
  all_goals cases System.Platform.numBits_eq <;> simp [*]

@[step] theorem datum_total
    (op : Std.U8) (bytes : Slice Std.U8) :
    jets.elements.datum op bytes ⦃ fun _ => True ⦄ := by
  unfold jets.elements.datum
  wire_steps

@[step] theorem parse_datum_total
    (script : Slice Std.U8) (pos : Std.Usize) :
    jets.elements.parse_datum script pos ⦃ fun _ => True ⦄ := by
  unfold jets.elements.parse_datum
  wire_steps
  all_goals casesm core.option.Option _ <;> wire_steps

@[step] theorem parse_null_data_loop_total
    (script : Slice Std.U8) (data : Slice jets.elements.Datum) (base : Std.Usize)
    (pos : Std.Usize) (count : Std.Usize) :
    jets.elements.parse_null_data_loop script data base pos count ⦃ fun _ => True ⦄ := by
  unfold jets.elements.parse_null_data_loop
  apply loop.spec_decr_nat (measure := fun (_, _, n) => script.length - n.val) (inv := fun _ => True)
  · rintro ⟨data, pos, count⟩ _
    unfold jets.elements.parse_null_data_loop.body
    dsimp only
    wire_steps
    all_goals casesm core.option.Option _ <;> wire_steps
  · trivial

@[step] theorem parse_null_data_total
    (script : Slice Std.U8) (data : Slice jets.elements.Datum) (base : Std.Usize) :
    jets.elements.parse_null_data script data base ⦃ fun _ => True ⦄ := by
  unfold jets.elements.parse_null_data
  wire_steps

@[step] theorem ElementsOutputView.Insts.CoreCloneClone.clone_total
    (self : jets.elements.ElementsOutputView) :
    jets.elements.ElementsOutputView.Insts.CoreCloneClone.clone self ⦃ fun _ => True ⦄ := by
  exact WP.exists_imp_spec ⟨_, rfl, trivial⟩

@[step] theorem prepare_output_total
    (asset : jets.elements.Confidential) (amount : jets.elements.Amount)
    (nonce : jets.elements.Confidential) (script : Slice Std.U8)
    (range_proof : Slice Std.U8) (surjection_proof : Slice Std.U8)
    (data : Slice jets.elements.Datum) (used : Std.Usize) :
    jets.elements.prepare_output asset amount nonce script range_proof surjection_proof data used ⦃ fun _ => True ⦄ := by
  unfold jets.elements.prepare_output
  wire_steps
  all_goals casesm core.option.Option _ <;> wire_steps

@[step] theorem Fee.Insts.CoreCloneClone.clone_total
    (self : jets.elements.Fee) :
    jets.elements.Fee.Insts.CoreCloneClone.clone self ⦃ fun _ => True ⦄ := by
  exact WP.exists_imp_spec ⟨_, rfl, trivial⟩

@[step] theorem swap_fees_total
    (fees : Slice jets.elements.Fee) (a : Std.Usize) (b : Std.Usize) :
    jets.elements.swap_fees fees a b ⦃ fun _ => True ⦄ := by
  unfold jets.elements.swap_fees
  wire_steps

@[step] theorem larger_child_total
    (fees : Slice jets.elements.Fee) (left : Std.Usize) («end» : Std.Usize) :
    jets.elements.larger_child fees left «end» ⦃ fun _ => True ⦄ := by
  unfold jets.elements.larger_child
  wire_steps

@[step] theorem sift_loop_total
    (fees : Slice jets.elements.Fee) (root : Std.Usize) («end» : Std.Usize)
    (levels : Std.U32) :
    jets.elements.sift_loop fees root «end» levels ⦃ fun _ => True ⦄ := by
  unfold jets.elements.sift_loop
  apply loop.spec_decr_nat (measure := fun (_, _, n) => n.val) (inv := fun _ => True)
  · rintro ⟨fees, root, levels⟩ _
    unfold jets.elements.sift_loop.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem sift_total
    (fees : Slice jets.elements.Fee) (root : Std.Usize) («end» : Std.Usize) :
    jets.elements.sift fees root «end» ⦃ fun _ => True ⦄ := by
  unfold jets.elements.sift
  wire_steps

@[step] theorem sort_fees_loop0_total
    (fees : Slice jets.elements.Fee) (count : Std.Usize) (parent : Std.Usize) :
    jets.elements.sort_fees_loop0 fees count parent ⦃ fun _ => True ⦄ := by
  unfold jets.elements.sort_fees_loop0
  apply loop.spec_decr_nat (measure := fun (_, n) => n.val) (inv := fun _ => True)
  · rintro ⟨fees, parent⟩ _
    unfold jets.elements.sort_fees_loop0.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem sort_fees_loop1_total
    (fees : Slice jets.elements.Fee) («end» : Std.Usize) :
    jets.elements.sort_fees_loop1 fees «end» ⦃ fun _ => True ⦄ := by
  unfold jets.elements.sort_fees_loop1
  apply loop.spec_decr_nat (measure := fun (_, n) => n.val) (inv := fun _ => True)
  · rintro ⟨fees, «end»⟩ _
    unfold jets.elements.sort_fees_loop1.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem sort_fees_total
    (fees : Slice jets.elements.Fee) (count : Std.Usize) :
    jets.elements.sort_fees fees count ⦃ fun _ => True ⦄ := by
  unfold jets.elements.sort_fees
  wire_steps

@[step] theorem aggregate_loop_total
    (fees : Slice jets.elements.Fee) (count : Std.Usize) (used : Std.Usize)
    (i : Std.Usize) :
    jets.elements.aggregate_loop fees count used i ⦃ fun _ => True ⦄ := by
  unfold jets.elements.aggregate_loop
  apply loop.spec_decr_nat (measure := fun (_, _, n) => count.val - n.val) (inv := fun _ => True)
  · rintro ⟨fees, used, i⟩ _
    unfold jets.elements.aggregate_loop.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem aggregate_total
    (fees : Slice jets.elements.Fee) (count : Std.Usize) :
    jets.elements.aggregate fees count ⦃ fun _ => True ⦄ := by
  unfold jets.elements.aggregate
  wire_steps

@[step] theorem fee_row_total
    (o : jets.elements.ElementsOutputView) :
    jets.elements.fee_row o ⦃ fun _ => True ⦄ := by
  unfold jets.elements.fee_row
  wire_steps

@[step] theorem prepare_fees_loop_total
    (outputs : Slice jets.elements.ElementsOutputView)
    (fees : Slice jets.elements.Fee) (count : Std.Usize) (i : Std.Usize) :
    jets.elements.prepare_fees_loop outputs fees count i ⦃ fun _ => True ⦄ := by
  unfold jets.elements.prepare_fees_loop
  apply loop.spec_decr_nat (measure := fun (_, _, n) => outputs.length - n.val) (inv := fun _ => True)
  · rintro ⟨fees, count, i⟩ _
    unfold jets.elements.prepare_fees_loop.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem prepare_fees_total
    (outputs : Slice jets.elements.ElementsOutputView)
    (fees : Slice jets.elements.Fee) :
    jets.elements.prepare_fees outputs fees ⦃ fun _ => True ⦄ := by
  unfold jets.elements.prepare_fees
  wire_steps

@[step] theorem ElementsTxView.Insts.CoreCloneClone.clone_total
    (self : jets.elements.ElementsTxView) :
    jets.elements.ElementsTxView.Insts.CoreCloneClone.clone self ⦃ fun _ => True ⦄ := by
  exact WP.exists_imp_spec ⟨_, rfl, trivial⟩

@[step] theorem hash_inputs_loop_total
    (rows : Slice jets.elements.ElementsInputView) (version : Std.U32)
    (points : jets.ctx8.Sha256Ctx8) (sequences : jets.ctx8.Sha256Ctx8)
    (annexes : jets.ctx8.Sha256Ctx8) (sigs : jets.ctx8.Sha256Ctx8)
    (scripts : jets.ctx8.Sha256Ctx8) (amounts : jets.ctx8.Sha256Ctx8)
    (is_final : Bool) (distance : Std.U32) (duration : Std.U32) (i : Std.Usize) :
    jets.elements.hash_inputs_loop rows version points sequences annexes sigs scripts amounts is_final distance duration i ⦃ fun _ => True ⦄ := by
  unfold jets.elements.hash_inputs_loop
  apply loop.spec_decr_nat (measure := fun (_, _, _, _, _, _, _, _, _, n) => rows.length - n.val) (inv := fun _ => True)
  · rintro ⟨points, sequences, annexes, sigs, scripts, amounts, is_final, distance, duration, i⟩ _
    unfold jets.elements.hash_inputs_loop.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem hash_inputs_total
    (rows : Slice jets.elements.ElementsInputView) (version : Std.U32) :
    jets.elements.hash_inputs rows version ⦃ fun _ => True ⦄ := by
  unfold jets.elements.hash_inputs
  wire_steps

@[step] theorem hash_issuances_loop_total
    (rows : Slice jets.elements.ElementsInputView)
    (assets : jets.ctx8.Sha256Ctx8) (tokens : jets.ctx8.Sha256Ctx8)
    (proofs : jets.ctx8.Sha256Ctx8) (blinding : jets.ctx8.Sha256Ctx8)
    (i : Std.Usize) :
    jets.elements.hash_issuances_loop rows assets tokens proofs blinding i ⦃ fun _ => True ⦄ := by
  unfold jets.elements.hash_issuances_loop
  apply loop.spec_decr_nat (measure := fun (_, _, _, _, n) => rows.length - n.val) (inv := fun _ => True)
  · rintro ⟨assets, tokens, proofs, blinding, i⟩ _
    unfold jets.elements.hash_issuances_loop.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem hash_issuances_total
    (rows : Slice jets.elements.ElementsInputView) :
    jets.elements.hash_issuances rows ⦃ fun _ => True ⦄ := by
  unfold jets.elements.hash_issuances
  wire_steps

@[step] theorem hash_outputs_loop_total
    (rows : Slice jets.elements.ElementsOutputView)
    (amounts : jets.ctx8.Sha256Ctx8) (nonces : jets.ctx8.Sha256Ctx8)
    (scripts : jets.ctx8.Sha256Ctx8) (ranges : jets.ctx8.Sha256Ctx8)
    (surjections : jets.ctx8.Sha256Ctx8) (i : Std.Usize) :
    jets.elements.hash_outputs_loop rows amounts nonces scripts ranges surjections i ⦃ fun _ => True ⦄ := by
  unfold jets.elements.hash_outputs_loop
  apply loop.spec_decr_nat (measure := fun (_, _, _, _, _, n) => rows.length - n.val) (inv := fun _ => True)
  · rintro ⟨amounts, nonces, scripts, ranges, surjections, i⟩ _
    unfold jets.elements.hash_outputs_loop.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem hash_outputs_total
    (rows : Slice jets.elements.ElementsOutputView) :
    jets.elements.hash_outputs rows ⦃ fun _ => True ⦄ := by
  unfold jets.elements.hash_outputs
  wire_steps

@[step] theorem four_total
    (a : Array Std.U8 32#usize) (b : Array Std.U8 32#usize)
    (c : Array Std.U8 32#usize) (d : Array Std.U8 32#usize) :
    jets.elements.four a b c d ⦃ fun _ => True ⦄ := by
  unfold jets.elements.four
  wire_steps

@[step] theorem output_ranges_fit_total
    (outputs : Slice jets.elements.ElementsOutputView) (len : Std.Usize) :
    jets.elements.output_ranges_fit outputs len ⦃ fun _ => True ⦄ := by
  rw [jets.elements.output_ranges_fit, slice_len_ok, bind_tc_ok]
  unfold jets.elements.output_ranges_fit_loop
  apply loop.spec_decr_nat (measure := fun n => n.val) (inv := fun n => n.val ≤ outputs.length)
  · intro n hn
    unfold jets.elements.output_ranges_fit_loop.body
    wire_steps
  · exact (Slice.len_val _).le

@[step] theorem prepare_elements_cache_total
    (tx : jets.elements.ElementsTxView) (fees : Slice jets.elements.Fee) :
    jets.elements.prepare_elements_cache tx fees ⦃ fun _ => True ⦄ := by
  unfold jets.elements.prepare_elements_cache
  wire_steps

@[step] theorem ElementsCache.run_total
    (self : jets.elements.ElementsCache) (tap : jets.tx.TapView)
    (genesis : Array Std.U8 32#usize) (ix : Std.U32) :
    jets.elements.ElementsCache.run self tap genesis ix ⦃ fun _ => True ⦄ := by
  unfold jets.elements.ElementsCache.run
  wire_steps

end SimplicityCore.Verification.Elements

namespace SimplicityCore.Verification.Bitcoin

@[step] theorem input_width_total
    (env : bit_machine.Environment) (id : Std.U32) :
    bit_machine.input_width env id ⦃ fun _ => True ⦄ := by
  exact bit_machine.Environment.rec
    (motive := fun e => bit_machine.input_width e id ⦃ fun _ => True ⦄)
    (core_jet_in_bits_wp_total id) (fun _ => bitcoin_jet_in_bits_total id)
    (fun _ => Elements.elements_jet_in_bits_total id) env

@[step] theorem output_width_total
    (env : bit_machine.Environment) (id : Std.U32) :
    bit_machine.output_width env id ⦃ fun _ => True ⦄ := by
  exact bit_machine.Environment.rec
    (motive := fun e => bit_machine.output_width e id ⦃ fun _ => True ⦄)
    (core_jet_out_bits_wp_total id) (fun _ => bitcoin_jet_out_bits_total id)
    (fun _ => Elements.elements_jet_out_bits_total id) env

@[step] theorem dispatch_total
    (env : bit_machine.Environment) (id : Std.U32) (cells : Slice Std.U8)
    (r : Std.U32) (w : Std.U32) :
    bit_machine.dispatch env id cells r w ⦃ fun _ => True ⦄ := by
  exact bit_machine.Environment.rec
    (motive := fun e => bit_machine.dispatch e id cells r w ⦃ fun _ => True ⦄)
    (exec_core_jet_wp_total id cells r w) (fun run => exec_bitcoin_jet_total id cells r w run)
    (fun run => Elements.exec_elements_jet_total id cells r w run) env

end SimplicityCore.Verification.Bitcoin
