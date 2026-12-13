/- Totality of shared transaction kernels, Bitcoin and Elements preparation,
   and network jet dispatchers, including arbitrary unprepared inputs. -/
import SimplicityCore.Verification.Jets
import SimplicityCore.Verification.Codec

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common SimplicityCore.Verification.Sha256
open SimplicityCore.Verification.Codec SimplicityCore.Verification.Jets
open SimplicityCore.Verification.Jets.Secp
open simplicity_core

private theorem wp2 {α β : Type} {m : RustM (α × β)} (h : ∃ a b, m = ok (a, b)) :
    m ⦃ fun _ => True ⦄ := let ⟨_, _, hx⟩ := h; wp_of_ok hx

local macro "id_total " n:ident id:ident xs:ident* " => " fn:ident : command =>
  `(@[step] theorem $n $id $xs* : $fn $id $xs* ⦃ fun _ => True ⦄ := by
    revert $id; rintro ⟨_⟩
    unfold $fn; wire_steps)

namespace SimplicityCore.Verification.Bitcoin

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

@[local step] private theorem decompress_wp_total o x : jets.secp256k1_curve.decompress o x ⦃ fun _ => True ⦄ := decompress_total o x
@[local step] private theorem normalize_wp_total j : jets.secp256k1_curve.normalize j ⦃ fun _ => True ⦄ := normalize_total j
@[local step] private theorem ecmult_wp_total k a g : jets.secp256k1_curve.ecmult k a g ⦃ fun _ => True ⦄ := ecmult_total k a g
@[local step] private theorem bytes_wp_total x : jets.secp256k1_curve.bytes x ⦃ fun _ => True ⦄ := bytes_total x
@[local step] private theorem finalize_wp s b n : sha256.finalize s b n ⦃ fun _ => True ⦄ := wp_of_exists (finalize_total s b n)
@[scoped step] theorem range_fits_wp_total l p n : jets.range_fits l p n ⦃ fun _ => True ⦄ := wp_of_exists (range_fits_total l p n)
@[scoped step] theorem read_bit_wp_total c p : jets.read_bit c p ⦃ fun _ => True ⦄ := wp_of_exists (read_bit_total c p)
@[scoped step] theorem read_u32_wp_total c p : jets.read_u32 c p ⦃ fun _ => True ⦄ := wp_of_exists (read_u32_total c p)
@[local step] private theorem read_u32s_8_wp_total c p : jets.read_u32s_8 c p ⦃ fun _ => True ⦄ := wp_of_exists (read_u32s_8_total c p)
@[scoped step] theorem write_bit_wp_total c p b : jets.write_bit c p b ⦃ fun _ => True ⦄ := wp2 (write_bit_total c p b)
@[scoped step] theorem write_u32_wp_total c p v : jets.write_u32 c p v ⦃ fun _ => True ⦄ := wp2 (write_u32_total c p v)
@[local step] private theorem write_u32s_8_wp_total c p w : jets.write_u32s_8 c p w ⦃ fun _ => True ⦄ := wp2 (write_u32s_8_total c p w)
@[scoped step] theorem read_uint_wp_total c p w : jets.word.read_uint c p w ⦃ fun _ => True ⦄ := wp_of_exists (read_uint_total c p w)
@[scoped step] theorem write_uint_wp_total c p w v : jets.word.write_uint c p w v ⦃ fun _ => True ⦄ :=
  wp_of_exists (write_uint_total c p w v)
@[scoped step] theorem read_ctx8_wp_total c r : jets.ctx8.read_ctx8 c r ⦃ fun _ => True ⦄ := wp_of_exists (read_ctx8_total c r)
@[local step] private theorem write_ctx8_wp_total c w ctx : jets.ctx8.write_ctx8 c w ctx ⦃ fun _ => True ⦄ :=
  wp_of_exists (write_ctx8_total c w ctx)
@[scoped step] theorem core_jet_in_bits_wp_total id : jets.core.core_jet_in_bits id ⦃ fun _ => True ⦄ :=
  wp_of_exists (core_jet_in_bits_total id)
@[scoped step] theorem core_jet_out_bits_wp_total id : jets.core.core_jet_out_bits id ⦃ fun _ => True ⦄ :=
  wp_of_exists (core_jet_out_bits_total id)
@[scoped step] theorem exec_core_jet_wp_total id c r w : jets.core.exec_core_jet id c r w ⦃ fun _ => True ⦄ :=
  wp2 (exec_core_jet_total id c r w)

clone_total Environment.Insts.CoreCloneClone.clone_total => bit_machine.Environment.Insts.CoreCloneClone.clone
wire_total extension_at_total rows id => jets.catalog.extension_at
wire_total network_in_bits_total rows id => jets.catalog.network_in_bits
wire_total network_out_bits_total rows id => jets.catalog.network_out_bits
wire_total in_group_total id first last => jets.catalog.in_group
wire_total extension_total id => jets.bitcoin.extension
wire_total bitcoin_jet_in_bits_total id => jets.bitcoin.bitcoin_jet_in_bits
wire_total bitcoin_jet_out_bits_total id => jets.bitcoin.bitcoin_jet_out_bits
wire_total publish_ctx8_total a b c => jets.tx.publish_ctx8
wire_total read_hash_total a b => jets.tx.read_hash
wire_loop ctx8_append_bytes_loop_total ctx data i => jets.tx.ctx8_append_bytes_loop jets.tx.ctx8_append_bytes_loop.body
  | (fun (_, n) => data.length - n.val) then (
    rw [UScalar.cast_val_eq, Array.length, Array.length_eq]
    apply Nat.lt_of_le_of_lt (Nat.mod_le _ _)
    rw [UScalar.val_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide))
wire_total ctx8_append_bytes_total a b => jets.tx.ctx8_append_bytes
wire_total append_outpoint_total a b c => jets.tx.append_outpoint
wire_total outpoint_hash_total a b c => jets.tx.outpoint_hash
wire_total append_opt_total a b => jets.tx.append_opt
wire_total annex_hash_total a b c => jets.tx.annex_hash
wire_total write_hash_total a b c => jets.tx.write_hash
wire_total check_lock_total a b => jets.tx.check_lock
wire_total tx_lock_time_total a b => jets.tx.tx_lock_time
wire_total check_lock_time_total a b c => jets.tx.check_lock_time
wire_total tx_lock_height_total a b => jets.tx.tx_lock_height
wire_total check_lock_height_total a b c => jets.tx.check_lock_height
wire_total write_opt_total a b c => jets.tx.write_opt
wire_total finish_total a => jets.tx.finish
wire_total stream_total => jets.tx.stream
wire_total output_hash_total a b => jets.bitcoin.output_hash
wire_total input_hash_total a => jets.bitcoin.input_hash
id_total write_input_total id a b c => jets.bitcoin.write_input
wire_total relative_total a b c => jets.bitcoin.relative
id_total scalar_total id a b c d => jets.bitcoin.scalar
wire_total tagged_hash_total a b c => jets.tx.tagged_hash
wire_total tweak_add_total a b => jets.secp256k1_curve.tweak_add by
  unfold jets.secp256k1_curve.tweak_add; wire_steps
  all_goals repeat' (casesm core.option.Option _ <;> wire_steps)
wire_total build_taptweak_total a b c => jets.tx.build_taptweak
wire_loop compare_loop_total a b i => jets.tx.compare_loop jets.tx.compare_loop.body | (fun n => 32 - n.val)
wire_total compare_total a b => jets.tx.compare
wire_total build_tapbranch_total a b c => jets.tx.build_tapbranch
wire_total leaf_total a b c => jets.tx.leaf
wire_total build_tapleaf_simplicity_total a b => jets.tx.build_tapleaf_simplicity
wire_total tap_builder_total a b c => jets.bitcoin.tap_builder
id_total cached_hash_total id a => jets.bitcoin.cached_hash
id_total indexed_total id a b c d => jets.bitcoin.indexed
wire_total execute_total id a b c d e => jets.bitcoin.execute
wire_total exec_bitcoin_jet_total a b c d e => jets.bitcoin.exec_bitcoin_jet
clone_total Extension.Insts.CoreCloneClone.clone_total => jets.catalog.Extension.Insts.CoreCloneClone.clone
clone_total BitcoinInputView.Insts.CoreCloneClone.clone_total => jets.bitcoin.BitcoinInputView.Insts.CoreCloneClone.clone
clone_total BitcoinOutputView.Insts.CoreCloneClone.clone_total => jets.bitcoin.BitcoinOutputView.Insts.CoreCloneClone.clone
clone_total BitcoinTxView.Insts.CoreCloneClone.clone_total => jets.bitcoin.BitcoinTxView.Insts.CoreCloneClone.clone
wire_loop hash_inputs_loop_total rows a b c d e f g h i => jets.bitcoin.hash_inputs_loop jets.bitcoin.hash_inputs_loop.body
  | (fun (_, _, _, _, _, _, _, _, n) => rows.length - n.val)
wire_total hash_inputs_total a => jets.bitcoin.hash_inputs
wire_loop hash_outputs_loop_total rows a b c i => jets.bitcoin.hash_outputs_loop jets.bitcoin.hash_outputs_loop.body
  | (fun (_, _, _, n) => rows.length - n.val)
wire_total hash_outputs_total a => jets.bitcoin.hash_outputs
wire_total triple_total a b c => jets.tx.triple
wire_total pair_total a b => jets.tx.pair
wire_total prepare_bitcoin_cache_total a => jets.bitcoin.prepare_bitcoin_cache
wire_total same_input_total a b => jets.bitcoin.same_input
wire_loop same_inputs_loop_total a b i =>
  jets.bitcoin.same_inputs_loop jets.bitcoin.same_inputs_loop.body | (fun n => a.length - n.val)
wire_total same_inputs_total a b => jets.bitcoin.same_inputs
wire_loop same_outputs_loop_total a b i =>
  jets.bitcoin.same_outputs_loop jets.bitcoin.same_outputs_loop.body | (fun n => a.length - n.val)
wire_total same_outputs_total a b => jets.bitcoin.same_outputs
wire_loop path_hash_loop_total hs p i => jets.tx.path_hash_loop jets.tx.path_hash_loop.body | (fun (_, n) => hs.length - n.val)
wire_total path_hash_total a => jets.tx.path_hash
wire_total compute_tap_cache_total a b => jets.tx.compute_tap_cache
wire_total BitcoinCache.run_total a b c => jets.bitcoin.BitcoinCache.run
wire_total prepare_bitcoin_run_total a b c d => jets.bitcoin.prepare_bitcoin_run
clone_total HeaderView.Insts.CoreCloneClone.clone_total => jets.tx.HeaderView.Insts.CoreCloneClone.clone
clone_total OptHash.Insts.CoreCloneClone.clone_total => jets.tx.OptHash.Insts.CoreCloneClone.clone
clone_total BaseInputView.Insts.CoreCloneClone.clone_total => jets.tx.BaseInputView.Insts.CoreCloneClone.clone
clone_total TapView.Insts.CoreCloneClone.clone_total => jets.tx.TapView.Insts.CoreCloneClone.clone
clone_total TapCache.Insts.CoreCloneClone.clone_total => jets.tx.TapCache.Insts.CoreCloneClone.clone
wire_loop copy_hash_loop_total a b c i => jets.tx.copy_hash_loop jets.tx.copy_hash_loop.body | (fun (_, n) => 32 - n.val)
wire_total copy_hash_total a b => jets.tx.copy_hash
wire_loop parse_control_block_loop_total a b depth i => jets.tx.parse_control_block_loop jets.tx.parse_control_block_loop.body
  | (fun (_, n) => depth.val - n.val)
wire_total parse_control_block_total a b => jets.tx.parse_control_block

end SimplicityCore.Verification.Bitcoin

namespace SimplicityCore.Verification.Elements

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

open scoped SimplicityCore.Verification.Bitcoin

@[local step] private theorem hash_bytes_total msg : sha256.hash_bytes msg ⦃ fun _ => True ⦄ :=
  let ⟨_, h, _⟩ := hash_bytes_refines msg; wp_of_ok h

@[local step] private theorem split_total (s : Slice Std.U8) (n : Std.Usize) (h : ¬ n > Slice.len s) :
    core.slice.Slice.split_at s n ⦃ fun _ => True ⦄ := by
  have hn : n.val ≤ s.length := by rw [← Slice.len_val]; exact le_of_not_gt h
  simp only [core.slice.Slice.split_at, rust_primitives.slice.slice_split_at,
    Aeneas.Std.core.slice.Slice.split_at, hn, ↓reduceDIte, WP.spec_ok]

wire_total extension_total id => jets.elements.extension
wire_total elements_jet_in_bits_total id => jets.elements.elements_jet_in_bits
wire_total elements_jet_out_bits_total id => jets.elements.elements_jet_out_bits
id_total cached_hash_total id a => jets.elements.cached_hash
id_total scalar_total id a b c d => jets.elements.scalar
wire_total write_pair_total a b c => jets.elements.write_pair
wire_total write_conf_total a b c => jets.elements.write_conf by unfold jets.elements.write_conf; induction c <;> wire_steps
wire_total write_amount_total a b c => jets.elements.write_amount by unfold jets.elements.write_amount; induction c <;> wire_steps
wire_total write_value_total a b c d => jets.elements.write_value
wire_total append_conf_total a b c => jets.elements.append_conf by unfold jets.elements.append_conf; induction b <;> wire_steps
wire_total append_amount_total a b => jets.elements.append_amount by unfold jets.elements.append_amount; induction b <;> wire_steps
wire_total append_value_total a b c => jets.elements.append_value
wire_total output_hash_total a => jets.elements.output_hash
wire_total explicit_amount_total a => jets.elements.explicit_amount by unfold jets.elements.explicit_amount; induction a <;> wire_steps
wire_total explicit_asset_total a => jets.elements.explicit_asset by unfold jets.elements.explicit_asset; induction a <;> wire_steps
id_total write_output_total id a b c => jets.elements.write_output
wire_total write_datum_total a b c d e => jets.elements.write_datum
wire_total append_blinding_total a b => jets.elements.append_blinding
wire_total append_proofs_total a b => jets.elements.append_proofs
wire_total append_issued_total a b c d => jets.elements.append_issued
wire_total issuance_hash_total a => jets.elements.issuance_hash
id_total write_issuance_total id a b c => jets.elements.write_issuance
wire_total input_utxo_hash_total a => jets.elements.input_utxo_hash
wire_total append_point_total a b => jets.elements.append_point
wire_total input_hash_total a => jets.elements.input_hash
id_total write_input_total id a b c => jets.elements.write_input
id_total indexed_total id a b c d e => jets.elements.indexed
wire_total identifier_total a b => jets.elements.identifier
wire_total calculate_issuance_entropy_total a b c => jets.elements.calculate_issuance_entropy by
  unfold jets.elements.calculate_issuance_entropy; wire_steps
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
id_total build_hash_total id a b => jets.elements.build_hash
wire_total read_amount_total a b => jets.elements.read_amount
wire_total read_conf_total a b => jets.elements.read_conf
id_total update_context_total id a b c => jets.elements.update_context
wire_loop total_fee_loop_total a b c d e => jets.elements.total_fee_loop jets.elements.total_fee_loop.body | (fun (_, _, n) => n.val)
wire_total total_fee_total a b c => jets.elements.total_fee
wire_total execute_total id a b c d e => jets.elements.execute by
  unfold jets.elements.execute; wire_steps
  decide +kernel
wire_total exec_elements_jet_total a b c d e => jets.elements.exec_elements_jet
clone_total Confidential.Insts.CoreCloneClone.clone_total => jets.elements.Confidential.Insts.CoreCloneClone.clone
clone_total Amount.Insts.CoreCloneClone.clone_total => jets.elements.Amount.Insts.CoreCloneClone.clone
wire_total normalize_total a => jets.elements.normalize by unfold jets.elements.normalize; induction a <;> wire_steps
wire_total blinded_asset_total a => jets.elements.blinded_asset by unfold jets.elements.blinded_asset; induction a <;> wire_steps
wire_total absent_total a => jets.elements.absent by unfold jets.elements.absent; induction a <;> wire_steps
wire_total blinded_total a => jets.elements.blinded by unfold jets.elements.blinded; induction a <;> wire_steps
wire_total proof_total a b => jets.elements.proof
clone_total Issuance.Insts.CoreCloneClone.clone_total => jets.elements.Issuance.Insts.CoreCloneClone.clone
wire_total issuance_fields_total a b c d e f => jets.elements.issuance_fields
wire_total issuance_total a b => jets.elements.issuance
clone_total ElementsInputView.Insts.CoreCloneClone.clone_total => jets.elements.ElementsInputView.Insts.CoreCloneClone.clone
wire_total prepare_input_total a b c d e => jets.elements.prepare_input
clone_total Datum.Insts.CoreCloneClone.clone_total => jets.elements.Datum.Insts.CoreCloneClone.clone
wire_total push_length_total a b c => jets.elements.push_length by
  unfold jets.elements.push_length; wire_steps
  all_goals cases System.Platform.numBits_eq <;> simp [*]
wire_total datum_total a b => jets.elements.datum
wire_total parse_datum_total a b => jets.elements.parse_datum by
  unfold jets.elements.parse_datum; wire_steps
  all_goals casesm core.option.Option _ <;> wire_steps
wire_loop parse_null_data_loop_total s a b c d => jets.elements.parse_null_data_loop jets.elements.parse_null_data_loop.body
  | (fun (_, _, n) => s.length - n.val) then (all_goals casesm core.option.Option _ <;> wire_steps)
wire_total parse_null_data_total a b c => jets.elements.parse_null_data
clone_total ElementsOutputView.Insts.CoreCloneClone.clone_total => jets.elements.ElementsOutputView.Insts.CoreCloneClone.clone
wire_total prepare_output_total a b c d e f g h => jets.elements.prepare_output by
  unfold jets.elements.prepare_output; wire_steps
  all_goals casesm core.option.Option _ <;> wire_steps
clone_total Fee.Insts.CoreCloneClone.clone_total => jets.elements.Fee.Insts.CoreCloneClone.clone
wire_total swap_fees_total a b c => jets.elements.swap_fees
wire_total larger_child_total a b c => jets.elements.larger_child
wire_loop sift_loop_total a b c d => jets.elements.sift_loop jets.elements.sift_loop.body | (fun (_, _, n) => n.val)
wire_total sift_total a b c => jets.elements.sift
wire_loop sort_fees_loop0_total a b c => jets.elements.sort_fees_loop0 jets.elements.sort_fees_loop0.body | (fun (_, n) => n.val)
wire_loop sort_fees_loop1_total a b => jets.elements.sort_fees_loop1 jets.elements.sort_fees_loop1.body | (fun (_, n) => n.val)
wire_total sort_fees_total a b => jets.elements.sort_fees
wire_loop aggregate_loop_total a count b c => jets.elements.aggregate_loop jets.elements.aggregate_loop.body
  | (fun (_, _, n) => count.val - n.val)
wire_total aggregate_total a b => jets.elements.aggregate
wire_total fee_row_total a => jets.elements.fee_row
wire_loop prepare_fees_loop_total outputs a b c => jets.elements.prepare_fees_loop jets.elements.prepare_fees_loop.body
  | (fun (_, _, n) => outputs.length - n.val)
wire_total prepare_fees_total a b => jets.elements.prepare_fees
clone_total ElementsTxView.Insts.CoreCloneClone.clone_total => jets.elements.ElementsTxView.Insts.CoreCloneClone.clone
wire_loop hash_inputs_loop_total rows a b c d e f g h i j k => jets.elements.hash_inputs_loop jets.elements.hash_inputs_loop.body
  | (fun (_, _, _, _, _, _, _, _, _, n) => rows.length - n.val)
wire_total hash_inputs_total a b => jets.elements.hash_inputs
wire_loop hash_issuances_loop_total rows a b c d e => jets.elements.hash_issuances_loop jets.elements.hash_issuances_loop.body
  | (fun (_, _, _, _, n) => rows.length - n.val)
wire_total hash_issuances_total a => jets.elements.hash_issuances
wire_loop hash_outputs_loop_total rows a b c d e f => jets.elements.hash_outputs_loop jets.elements.hash_outputs_loop.body
  | (fun (_, _, _, _, _, n) => rows.length - n.val)
wire_total hash_outputs_total a => jets.elements.hash_outputs
wire_total four_total a b c d => jets.elements.four
wire_total output_ranges_fit_total outputs len => jets.elements.output_ranges_fit by
  rw [jets.elements.output_ranges_fit, slice_len_ok, bind_tc_ok]; unfold jets.elements.output_ranges_fit_loop
  apply loop.spec_decr_nat (measure := fun n => n.val) (inv := fun n => n.val ≤ outputs.length)
  · intro n hn
    unfold jets.elements.output_ranges_fit_loop.body; wire_steps
  · exact (Slice.len_val _).le
wire_total prepare_elements_cache_total a b => jets.elements.prepare_elements_cache
wire_total ElementsCache.run_total a b c d => jets.elements.ElementsCache.run

end SimplicityCore.Verification.Elements

namespace SimplicityCore.Verification.Bitcoin

@[step] theorem input_width_total env id : bit_machine.input_width env id ⦃ fun _ => True ⦄ :=
  bit_machine.Environment.rec (motive := fun e => bit_machine.input_width e id ⦃ fun _ => True ⦄)
    (core_jet_in_bits_wp_total id) (fun _ => bitcoin_jet_in_bits_total id) (fun _ => Elements.elements_jet_in_bits_total id) env

@[step] theorem output_width_total env id : bit_machine.output_width env id ⦃ fun _ => True ⦄ :=
  bit_machine.Environment.rec (motive := fun e => bit_machine.output_width e id ⦃ fun _ => True ⦄)
    (core_jet_out_bits_wp_total id) (fun _ => bitcoin_jet_out_bits_total id) (fun _ => Elements.elements_jet_out_bits_total id) env

@[step] theorem dispatch_total env id c r w : bit_machine.dispatch env id c r w ⦃ fun _ => True ⦄ :=
  bit_machine.Environment.rec (motive := fun e => bit_machine.dispatch e id c r w ⦃ fun _ => True ⦄)
    (exec_core_jet_wp_total id c r w) (fun run => exec_bitcoin_jet_total id c r w run)
    (fun run => Elements.exec_elements_jet_total id c r w run) env

end SimplicityCore.Verification.Bitcoin
