/- Progress for the shared transaction kernels and the Bitcoin profile.
A checked rejection (including a bad index, lock or tweak) is a normal
Rust result. Every theorem here also covers arbitrary unprepared inputs. -/
import SimplicityCore.Verification.Jets
import SimplicityCore.Verification.Codec

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common SimplicityCore.Verification.Sha256
open SimplicityCore.Verification.Codec SimplicityCore.Verification.Jets
open SimplicityCore.Verification.Jets.Secp
open simplicity_core

namespace SimplicityCore.Verification.Bitcoin

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

@[local step] private theorem decompress_wp_total
    (odd : Bool) (x : Array Std.U32 8#usize) :
    jets.secp256k1_curve.decompress odd x ⦃ fun _ => True ⦄ := by
  exact decompress_total odd x

@[local step] private theorem normalize_wp_total
    (j : jets.secp256k1_curve.Jacobian) :
    jets.secp256k1_curve.normalize j ⦃ fun _ => True ⦄ := by
  exact normalize_total j

@[local step] private theorem ecmult_wp_total
    (k : Array Std.U32 8#usize) (a : jets.secp256k1_curve.Jacobian)
    (g : Array Std.U32 8#usize) :
    jets.secp256k1_curve.ecmult k a g ⦃ fun _ => True ⦄ := by
  exact ecmult_total k a g

@[local step] private theorem bytes_wp_total
    (x : Array Std.U32 8#usize) :
    jets.secp256k1_curve.bytes x ⦃ fun _ => True ⦄ := by
  exact bytes_total x

@[local step] private theorem finalize_wp (s : Array Std.U32 8#usize)
    (b : Array Std.U8 64#usize) (n : Std.U64) :
    sha256.finalize s b n ⦃ fun _ => True ⦄ :=
  WP.exists_imp_spec (let ⟨_, h⟩ := finalize_total s b n; ⟨_, h, trivial⟩)

@[local step] private theorem range_fits_wp_total
    (len : Std.Usize) (pos : Std.U32) (n : Std.U32) :
    jets.range_fits len pos n ⦃ fun _ => True ⦄ := by
  obtain ⟨_, h⟩ := range_fits_total len pos n
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[local step] private theorem read_bit_wp_total
    (cells : Slice Std.U8) (pos : Std.U32) :
    jets.read_bit cells pos ⦃ fun _ => True ⦄ := by
  obtain ⟨_, h⟩ := read_bit_total cells pos
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[local step] private theorem read_u32_wp_total
    (cells : Slice Std.U8) (pos : Std.U32) :
    jets.read_u32 cells pos ⦃ fun _ => True ⦄ := by
  obtain ⟨_, h⟩ := read_u32_total cells pos
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[local step] private theorem read_u32s_8_wp_total
    (cells : Slice Std.U8) (pos : Std.U32) :
    jets.read_u32s_8 cells pos ⦃ fun _ => True ⦄ := by
  obtain ⟨_, h⟩ := read_u32s_8_total cells pos
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[local step] private theorem write_bit_wp_total
    (cells : Slice Std.U8) (pos : Std.U32) (bit : Std.U8) :
    jets.write_bit cells pos bit ⦃ fun _ => True ⦄ := by
  obtain ⟨_, _, h⟩ := write_bit_total cells pos bit
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[local step] private theorem write_u32_wp_total
    (cells : Slice Std.U8) (pos : Std.U32) (val : Std.U32) :
    jets.write_u32 cells pos val ⦃ fun _ => True ⦄ := by
  obtain ⟨_, _, h⟩ := write_u32_total cells pos val
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[local step] private theorem write_u32s_8_wp_total
    (cells : Slice Std.U8) (pos : Std.U32) (words : Array Std.U32 8#usize) :
    jets.write_u32s_8 cells pos words ⦃ fun _ => True ⦄ := by
  obtain ⟨_, _, h⟩ := write_u32s_8_total cells pos words
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[local step] private theorem read_uint_wp_total
    (cells : Slice Std.U8) (pos : Std.U32) (width : Std.U32) :
    jets.word.read_uint cells pos width ⦃ fun _ => True ⦄ := by
  obtain ⟨_, h⟩ := read_uint_total cells pos width
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[local step] private theorem write_uint_wp_total
    (cells : Slice Std.U8) (pos : Std.U32) (width : Std.U32) (val : Std.U64) :
    jets.word.write_uint cells pos width val ⦃ fun _ => True ⦄ := by
  obtain ⟨_, h⟩ := write_uint_total cells pos width val
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[local step] private theorem read_ctx8_wp_total
    (cells : Slice Std.U8) (r : Std.U32) :
    jets.ctx8.read_ctx8 cells r ⦃ fun _ => True ⦄ := by
  obtain ⟨_, h⟩ := read_ctx8_total cells r
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[local step] private theorem write_ctx8_wp_total
    (cells : Slice Std.U8) (w : Std.U32) (ctx : jets.ctx8.Sha256Ctx8) :
    jets.ctx8.write_ctx8 cells w ctx ⦃ fun _ => True ⦄ := by
  obtain ⟨_, h⟩ := write_ctx8_total cells w ctx
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[local step] private theorem core_jet_in_bits_wp_total
    (jet_id : Std.U32) :
    jets.core.core_jet_in_bits jet_id ⦃ fun _ => True ⦄ := by
  obtain ⟨_, h⟩ := core_jet_in_bits_total jet_id
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[local step] private theorem core_jet_out_bits_wp_total
    (jet_id : Std.U32) :
    jets.core.core_jet_out_bits jet_id ⦃ fun _ => True ⦄ := by
  obtain ⟨_, h⟩ := core_jet_out_bits_total jet_id
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[local step] private theorem exec_core_jet_wp_total
    (jet_id : Std.U32) (cells : Slice Std.U8) (r_cursor : Std.U32)
    (w_cursor : Std.U32) :
    jets.core.exec_core_jet jet_id cells r_cursor w_cursor ⦃ fun _ => True ⦄ := by
  obtain ⟨_, _, h⟩ := exec_core_jet_total jet_id cells r_cursor w_cursor
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[step] theorem Environment.Insts.CoreCloneClone.clone_total
    (self : bit_machine.Environment) :
    bit_machine.Environment.Insts.CoreCloneClone.clone self ⦃ fun _ => True ⦄ := by
  exact WP.exists_imp_spec ⟨_, rfl, trivial⟩

@[step] theorem extension_total
    (id : Std.U32) :
    jets.bitcoin.extension id ⦃ fun _ => True ⦄ := by
  unfold jets.bitcoin.extension
  wire_steps

@[step] theorem bitcoin_jet_in_bits_total
    (id : Std.U32) :
    jets.bitcoin.bitcoin_jet_in_bits id ⦃ fun _ => True ⦄ := by
  unfold jets.bitcoin.bitcoin_jet_in_bits
  wire_steps

@[step] theorem input_width_total
    (env : bit_machine.Environment) (id : Std.U32) :
    bit_machine.input_width env id ⦃ fun _ => True ⦄ := by
  exact bit_machine.Environment.rec
    (motive := fun e => bit_machine.input_width e id ⦃ fun _ => True ⦄)
    (core_jet_in_bits_wp_total id) (fun _ => bitcoin_jet_in_bits_total id) env

@[step] theorem bitcoin_jet_out_bits_total
    (id : Std.U32) :
    jets.bitcoin.bitcoin_jet_out_bits id ⦃ fun _ => True ⦄ := by
  unfold jets.bitcoin.bitcoin_jet_out_bits
  wire_steps

@[step] theorem output_width_total
    (env : bit_machine.Environment) (id : Std.U32) :
    bit_machine.output_width env id ⦃ fun _ => True ⦄ := by
  exact bit_machine.Environment.rec
    (motive := fun e => bit_machine.output_width e id ⦃ fun _ => True ⦄)
    (core_jet_out_bits_wp_total id) (fun _ => bitcoin_jet_out_bits_total id) env

@[step] theorem publish_ctx8_total
    (cells : Slice Std.U8) (w : Std.U32) (ctx : jets.ctx8.Sha256Ctx8) :
    jets.tx.publish_ctx8 cells w ctx ⦃ fun _ => True ⦄ := by
  unfold jets.tx.publish_ctx8
  wire_steps

@[step] theorem read_hash_total
    (cells : Slice Std.U8) (r : Std.U32) :
    jets.tx.read_hash cells r ⦃ fun _ => True ⦄ := by
  unfold jets.tx.read_hash
  wire_steps

@[step] theorem ctx8_append_bytes_loop_total
    (ctx : jets.ctx8.Sha256Ctx8) (data : Slice Std.U8) (i : Std.Usize) :
    jets.tx.ctx8_append_bytes_loop ctx data i ⦃ fun _ => True ⦄ := by
  unfold jets.tx.ctx8_append_bytes_loop
  apply loop.spec_decr_nat (measure := fun (_, n) => data.length - n.val) (inv := fun _ => True)
  · rintro ⟨ctx, i⟩ _
    unfold jets.tx.ctx8_append_bytes_loop.body
    dsimp only
    wire_steps
    rw [UScalar.cast_val_eq, Array.length, Array.length_eq]
    apply Nat.lt_of_le_of_lt (Nat.mod_le _ _)
    change (ctx.bytes.bv &&& (63#u64).bv).toNat < 64
    rw [BitVec.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  · trivial

@[step] theorem ctx8_append_bytes_total
    (ctx : jets.ctx8.Sha256Ctx8) (data : Slice Std.U8) :
    jets.tx.ctx8_append_bytes ctx data ⦃ fun _ => True ⦄ := by
  unfold jets.tx.ctx8_append_bytes
  wire_steps

@[step] theorem append_outpoint_total
    (ctx : jets.ctx8.Sha256Ctx8) (txid : Array Std.U8 32#usize) (vout : Std.U32) :
    jets.tx.append_outpoint ctx txid vout ⦃ fun _ => True ⦄ := by
  unfold jets.tx.append_outpoint
  wire_steps

@[step] theorem outpoint_hash_total
    (cells : Slice Std.U8) (r : Std.U32) (w : Std.U32) :
    jets.tx.outpoint_hash cells r w ⦃ fun _ => True ⦄ := by
  unfold jets.tx.outpoint_hash
  wire_steps

@[step] theorem append_opt_total
    (ctx : jets.ctx8.Sha256Ctx8) (h : jets.tx.OptHash) :
    jets.tx.append_opt ctx h ⦃ fun _ => True ⦄ := by
  unfold jets.tx.append_opt
  wire_steps

@[step] theorem annex_hash_total
    (cells : Slice Std.U8) (r : Std.U32) (w : Std.U32) :
    jets.tx.annex_hash cells r w ⦃ fun _ => True ⦄ := by
  unfold jets.tx.annex_hash
  wire_steps

@[step] theorem write_hash_total
    (cells : Slice Std.U8) (w : Std.U32) (hash : Array Std.U8 32#usize) :
    jets.tx.write_hash cells w hash ⦃ fun _ => True ⦄ := by
  unfold jets.tx.write_hash
  wire_steps

@[step] theorem check_lock_total
    (x : Std.U32) (limit : Std.U32) :
    jets.tx.check_lock x limit ⦃ fun _ => True ⦄ := by
  unfold jets.tx.check_lock
  wire_steps

@[step] theorem tx_lock_time_total
    (lock : Std.U32) (is_final : Bool) :
    jets.tx.tx_lock_time lock is_final ⦃ fun _ => True ⦄ := by
  unfold jets.tx.tx_lock_time
  wire_steps

@[step] theorem check_lock_time_total
    (x : Std.U32) (lock : Std.U32) (is_final : Bool) :
    jets.tx.check_lock_time x lock is_final ⦃ fun _ => True ⦄ := by
  unfold jets.tx.check_lock_time
  wire_steps

@[step] theorem tx_lock_height_total
    (lock : Std.U32) (is_final : Bool) :
    jets.tx.tx_lock_height lock is_final ⦃ fun _ => True ⦄ := by
  unfold jets.tx.tx_lock_height
  wire_steps

@[step] theorem check_lock_height_total
    (x : Std.U32) (lock : Std.U32) (is_final : Bool) :
    jets.tx.check_lock_height x lock is_final ⦃ fun _ => True ⦄ := by
  unfold jets.tx.check_lock_height
  wire_steps

@[step] theorem write_opt_total
    (cells : Slice Std.U8) (w : Std.U32) (hash : jets.tx.OptHash) :
    jets.tx.write_opt cells w hash ⦃ fun _ => True ⦄ := by
  unfold jets.tx.write_opt
  wire_steps

@[step] theorem finish_total
    (ctx : jets.ctx8.Sha256Ctx8) :
    jets.tx.finish ctx ⦃ fun _ => True ⦄ := by
  unfold jets.tx.finish
  wire_steps

@[step] theorem stream_total :
    jets.tx.stream ⦃ fun _ => True ⦄ := by
  unfold jets.tx.stream
  wire_steps

@[step] theorem output_hash_total
    (value : Std.U64) (script : Array Std.U8 32#usize) :
    jets.bitcoin.output_hash value script ⦃ fun _ => True ⦄ := by
  unfold jets.bitcoin.output_hash
  wire_steps

@[step] theorem input_hash_total
    (b : jets.tx.BaseInputView) :
    jets.bitcoin.input_hash b ⦃ fun _ => True ⦄ := by
  unfold jets.bitcoin.input_hash
  wire_steps

@[step] theorem write_input_total
    (id : Std.U32) (cells : Slice Std.U8) (w : Std.U32)
    (row : jets.bitcoin.BitcoinInputView) :
    jets.bitcoin.write_input id cells w row ⦃ fun _ => True ⦄ := by
  rcases id with ⟨id⟩
  unfold jets.bitcoin.write_input
  wire_steps

@[step] theorem relative_total
    (version : Std.U32) (sequence : Std.U32) (duration : Bool) :
    jets.bitcoin.relative version sequence duration ⦃ fun _ => True ⦄ := by
  unfold jets.bitcoin.relative
  wire_steps

@[step] theorem scalar_total
    (id : Std.U32) (cells : Slice Std.U8) (w : Std.U32) (x : Std.U32)
    (run : jets.bitcoin.BitcoinRun) :
    jets.bitcoin.scalar id cells w x run ⦃ fun _ => True ⦄ := by
  rcases id with ⟨id⟩
  unfold jets.bitcoin.scalar
  wire_steps

@[step] theorem tagged_hash_total
    (tag : Array Std.U32 8#usize) (a : Array Std.U8 32#usize)
    (b : Array Std.U8 32#usize) :
    jets.tx.tagged_hash tag a b ⦃ fun _ => True ⦄ := by
  unfold jets.tx.tagged_hash
  wire_steps

@[step] theorem tweak_add_total
    (key : Array Std.U8 32#usize) (tweak : Array Std.U8 32#usize) :
    jets.secp256k1_curve.tweak_add key tweak ⦃ fun _ => True ⦄ := by
  unfold jets.secp256k1_curve.tweak_add
  wire_steps
  all_goals repeat' (casesm core.option.Option _ <;> wire_steps)

@[step] theorem build_taptweak_total
    (tag : Array Std.U32 8#usize) (key : Array Std.U8 32#usize)
    (root : Array Std.U8 32#usize) :
    jets.tx.build_taptweak tag key root ⦃ fun _ => True ⦄ := by
  unfold jets.tx.build_taptweak
  wire_steps

@[step] theorem compare_loop_total
    (a : Array Std.U8 32#usize) (b : Array Std.U8 32#usize) (i : Std.Usize) :
    jets.tx.compare_loop a b i ⦃ fun _ => True ⦄ := by
  unfold jets.tx.compare_loop
  apply loop.spec_decr_nat (measure := fun n => 32 - n.val) (inv := fun _ => True)
  · rintro i _
    unfold jets.tx.compare_loop.body
    wire_steps
  · trivial

@[step] theorem compare_total
    (a : Array Std.U8 32#usize) (b : Array Std.U8 32#usize) :
    jets.tx.compare a b ⦃ fun _ => True ⦄ := by
  unfold jets.tx.compare
  wire_steps

@[step] theorem build_tapbranch_total
    (tag : Array Std.U32 8#usize) (a : Array Std.U8 32#usize)
    (b : Array Std.U8 32#usize) :
    jets.tx.build_tapbranch tag a b ⦃ fun _ => True ⦄ := by
  unfold jets.tx.build_tapbranch
  wire_steps

@[step] theorem leaf_total
    (tag : Array Std.U32 8#usize) (version : Std.U8)
    (cmr : Array Std.U8 32#usize) :
    jets.tx.leaf tag version cmr ⦃ fun _ => True ⦄ := by
  unfold jets.tx.leaf
  wire_steps

@[step] theorem build_tapleaf_simplicity_total
    (tag : Array Std.U32 8#usize) (cmr : Array Std.U8 32#usize) :
    jets.tx.build_tapleaf_simplicity tag cmr ⦃ fun _ => True ⦄ := by
  unfold jets.tx.build_tapleaf_simplicity
  wire_steps

@[step] theorem tap_builder_total
    (id : Std.U32) (cells : Slice Std.U8) (r : Std.U32) :
    jets.bitcoin.tap_builder id cells r ⦃ fun _ => True ⦄ := by
  unfold jets.bitcoin.tap_builder
  wire_steps

@[step] theorem cached_hash_total
    (id : Std.U32) (run : jets.bitcoin.BitcoinRun) :
    jets.bitcoin.cached_hash id run ⦃ fun _ => True ⦄ := by
  rcases id with ⟨id⟩
  unfold jets.bitcoin.cached_hash
  wire_steps

@[step] theorem indexed_total
    (id : Std.U32) (cells : Slice Std.U8) (w : Std.U32)
    (run : jets.bitcoin.BitcoinRun) (i : Std.Usize) :
    jets.bitcoin.indexed id cells w run i ⦃ fun _ => True ⦄ := by
  rcases id with ⟨id⟩
  unfold jets.bitcoin.indexed
  wire_steps

@[step] theorem execute_total
    (id : Std.U32) (d : jets.bitcoin.Extension) (cells : Slice Std.U8)
    (r : Std.U32) (w : Std.U32) (run : jets.bitcoin.BitcoinRun) :
    jets.bitcoin.execute id d cells r w run ⦃ fun _ => True ⦄ := by
  rcases id with ⟨id⟩
  unfold jets.bitcoin.execute
  wire_steps

@[step] theorem exec_bitcoin_jet_total
    (id : Std.U32) (cells : Slice Std.U8) (r : Std.U32) (w : Std.U32)
    (run : jets.bitcoin.BitcoinRun) :
    jets.bitcoin.exec_bitcoin_jet id cells r w run ⦃ fun _ => True ⦄ := by
  unfold jets.bitcoin.exec_bitcoin_jet
  wire_steps

@[step] theorem dispatch_total
    (env : bit_machine.Environment) (id : Std.U32) (cells : Slice Std.U8)
    (r : Std.U32) (w : Std.U32) :
    bit_machine.dispatch env id cells r w ⦃ fun _ => True ⦄ := by
  exact bit_machine.Environment.rec
    (motive := fun e => bit_machine.dispatch e id cells r w ⦃ fun _ => True ⦄)
    (exec_core_jet_wp_total id cells r w) (fun run => exec_bitcoin_jet_total id cells r w run) env

@[step] theorem Extension.Insts.CoreCloneClone.clone_total
    (self : jets.bitcoin.Extension) :
    jets.bitcoin.Extension.Insts.CoreCloneClone.clone self ⦃ fun _ => True ⦄ := by
  exact WP.exists_imp_spec ⟨_, rfl, trivial⟩

@[step] theorem BitcoinInputView.Insts.CoreCloneClone.clone_total
    (self : jets.bitcoin.BitcoinInputView) :
    jets.bitcoin.BitcoinInputView.Insts.CoreCloneClone.clone self ⦃ fun _ => True ⦄ := by
  exact WP.exists_imp_spec ⟨_, rfl, trivial⟩

@[step] theorem BitcoinOutputView.Insts.CoreCloneClone.clone_total
    (self : jets.bitcoin.BitcoinOutputView) :
    jets.bitcoin.BitcoinOutputView.Insts.CoreCloneClone.clone self ⦃ fun _ => True ⦄ := by
  exact WP.exists_imp_spec ⟨_, rfl, trivial⟩

@[step] theorem BitcoinTxView.Insts.CoreCloneClone.clone_total
    (self : jets.bitcoin.BitcoinTxView) :
    jets.bitcoin.BitcoinTxView.Insts.CoreCloneClone.clone self ⦃ fun _ => True ⦄ := by
  exact WP.exists_imp_spec ⟨_, rfl, trivial⟩

@[step] theorem hash_inputs_loop_total
    (rows : Slice jets.bitcoin.BitcoinInputView) (points : jets.ctx8.Sha256Ctx8)
    (sequences : jets.ctx8.Sha256Ctx8) (annexes : jets.ctx8.Sha256Ctx8)
    (sigs : jets.ctx8.Sha256Ctx8) (scripts : jets.ctx8.Sha256Ctx8)
    (values : jets.ctx8.Sha256Ctx8) (total : Std.U64) (is_final : Bool)
    (i : Std.Usize) :
    jets.bitcoin.hash_inputs_loop rows points sequences annexes sigs scripts values total is_final i ⦃ fun _ => True ⦄ := by
  unfold jets.bitcoin.hash_inputs_loop
  apply loop.spec_decr_nat (measure := fun (_, _, _, _, _, _, _, _, n) => rows.length - n.val) (inv := fun _ => True)
  · rintro ⟨points, sequences, annexes, sigs, scripts, values, total, is_final, i⟩ _
    unfold jets.bitcoin.hash_inputs_loop.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem hash_inputs_total
    (rows : Slice jets.bitcoin.BitcoinInputView) :
    jets.bitcoin.hash_inputs rows ⦃ fun _ => True ⦄ := by
  unfold jets.bitcoin.hash_inputs
  wire_steps

@[step] theorem hash_outputs_loop_total
    (rows : Slice jets.bitcoin.BitcoinOutputView)
    (scripts : jets.ctx8.Sha256Ctx8) (values : jets.ctx8.Sha256Ctx8)
    (total : Std.U64) (i : Std.Usize) :
    jets.bitcoin.hash_outputs_loop rows scripts values total i ⦃ fun _ => True ⦄ := by
  unfold jets.bitcoin.hash_outputs_loop
  apply loop.spec_decr_nat (measure := fun (_, _, _, n) => rows.length - n.val) (inv := fun _ => True)
  · rintro ⟨scripts, values, total, i⟩ _
    unfold jets.bitcoin.hash_outputs_loop.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem hash_outputs_total
    (rows : Slice jets.bitcoin.BitcoinOutputView) :
    jets.bitcoin.hash_outputs rows ⦃ fun _ => True ⦄ := by
  unfold jets.bitcoin.hash_outputs
  wire_steps

@[step] theorem triple_total
    (a : Array Std.U8 32#usize) (b : Array Std.U8 32#usize)
    (c : Array Std.U8 32#usize) :
    jets.tx.triple a b c ⦃ fun _ => True ⦄ := by
  unfold jets.tx.triple
  wire_steps

@[step] theorem pair_total
    (a : Array Std.U8 32#usize) (b : Array Std.U8 32#usize) :
    jets.tx.pair a b ⦃ fun _ => True ⦄ := by
  unfold jets.tx.pair
  wire_steps

@[step] theorem prepare_bitcoin_cache_total
    (tx : jets.bitcoin.BitcoinTxView) :
    jets.bitcoin.prepare_bitcoin_cache tx ⦃ fun _ => True ⦄ := by
  unfold jets.bitcoin.prepare_bitcoin_cache
  wire_steps

@[step] theorem same_input_total
    (x : jets.bitcoin.BitcoinInputView) (y : jets.bitcoin.BitcoinInputView) :
    jets.bitcoin.same_input x y ⦃ fun _ => True ⦄ := by
  unfold jets.bitcoin.same_input
  wire_steps

@[step] theorem same_inputs_loop_total
    (a : Slice jets.bitcoin.BitcoinInputView)
    (b : Slice jets.bitcoin.BitcoinInputView) (i : Std.Usize) :
    jets.bitcoin.same_inputs_loop a b i ⦃ fun _ => True ⦄ := by
  unfold jets.bitcoin.same_inputs_loop
  apply loop.spec_decr_nat (measure := fun n => a.length - n.val) (inv := fun _ => True)
  · rintro i _
    unfold jets.bitcoin.same_inputs_loop.body
    wire_steps
  · trivial

@[step] theorem same_inputs_total
    (a : Slice jets.bitcoin.BitcoinInputView)
    (b : Slice jets.bitcoin.BitcoinInputView) :
    jets.bitcoin.same_inputs a b ⦃ fun _ => True ⦄ := by
  unfold jets.bitcoin.same_inputs
  wire_steps

@[step] theorem same_outputs_loop_total
    (a : Slice jets.bitcoin.BitcoinOutputView)
    (b : Slice jets.bitcoin.BitcoinOutputView) (i : Std.Usize) :
    jets.bitcoin.same_outputs_loop a b i ⦃ fun _ => True ⦄ := by
  unfold jets.bitcoin.same_outputs_loop
  apply loop.spec_decr_nat (measure := fun n => a.length - n.val) (inv := fun _ => True)
  · rintro i _
    unfold jets.bitcoin.same_outputs_loop.body
    wire_steps
  · trivial

@[step] theorem same_outputs_total
    (a : Slice jets.bitcoin.BitcoinOutputView)
    (b : Slice jets.bitcoin.BitcoinOutputView) :
    jets.bitcoin.same_outputs a b ⦃ fun _ => True ⦄ := by
  unfold jets.bitcoin.same_outputs
  wire_steps

@[step] theorem path_hash_loop_total
    (hashes : Slice (Array Std.U8 32#usize)) (path : jets.ctx8.Sha256Ctx8)
    (i : Std.Usize) :
    jets.tx.path_hash_loop hashes path i ⦃ fun _ => True ⦄ := by
  unfold jets.tx.path_hash_loop
  apply loop.spec_decr_nat (measure := fun (_, n) => hashes.length - n.val) (inv := fun _ => True)
  · rintro ⟨path, i⟩ _
    unfold jets.tx.path_hash_loop.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem path_hash_total
    (hashes : Slice (Array Std.U8 32#usize)) :
    jets.tx.path_hash hashes ⦃ fun _ => True ⦄ := by
  unfold jets.tx.path_hash
  wire_steps

@[step] theorem compute_tap_cache_total
    (tap : jets.tx.TapView) (leaf_tag_midstate : Array Std.U32 8#usize) :
    jets.tx.compute_tap_cache tap leaf_tag_midstate ⦃ fun _ => True ⦄ := by
  unfold jets.tx.compute_tap_cache
  wire_steps

@[step] theorem BitcoinCache.run_total
    (self : jets.bitcoin.BitcoinCache) (tap : jets.tx.TapView) (ix : Std.U32) :
    jets.bitcoin.BitcoinCache.run self tap ix ⦃ fun _ => True ⦄ := by
  unfold jets.bitcoin.BitcoinCache.run
  wire_steps

@[step] theorem prepare_bitcoin_run_total
    (tx : jets.bitcoin.BitcoinTxView) (cache : jets.bitcoin.BitcoinCache)
    (tap : jets.tx.TapView) (ix : Std.U32) :
    jets.bitcoin.prepare_bitcoin_run tx cache tap ix ⦃ fun _ => True ⦄ := by
  unfold jets.bitcoin.prepare_bitcoin_run
  wire_steps

@[step] theorem HeaderView.Insts.CoreCloneClone.clone_total
    (self : jets.tx.HeaderView) :
    jets.tx.HeaderView.Insts.CoreCloneClone.clone self ⦃ fun _ => True ⦄ := by
  exact WP.exists_imp_spec ⟨_, rfl, trivial⟩

@[step] theorem OptHash.Insts.CoreCloneClone.clone_total
    (self : jets.tx.OptHash) :
    jets.tx.OptHash.Insts.CoreCloneClone.clone self ⦃ fun _ => True ⦄ := by
  exact WP.exists_imp_spec ⟨_, rfl, trivial⟩

@[step] theorem BaseInputView.Insts.CoreCloneClone.clone_total
    (self : jets.tx.BaseInputView) :
    jets.tx.BaseInputView.Insts.CoreCloneClone.clone self ⦃ fun _ => True ⦄ := by
  exact WP.exists_imp_spec ⟨_, rfl, trivial⟩

@[step] theorem TapView.Insts.CoreCloneClone.clone_total
    (self : jets.tx.TapView) :
    jets.tx.TapView.Insts.CoreCloneClone.clone self ⦃ fun _ => True ⦄ := by
  exact WP.exists_imp_spec ⟨_, rfl, trivial⟩

@[step] theorem TapCache.Insts.CoreCloneClone.clone_total
    (self : jets.tx.TapCache) :
    jets.tx.TapCache.Insts.CoreCloneClone.clone self ⦃ fun _ => True ⦄ := by
  exact WP.exists_imp_spec ⟨_, rfl, trivial⟩

@[step] theorem copy_hash_loop_total
    (data : Slice Std.U8) (start : Std.Usize) (out : Array Std.U8 32#usize)
    (i : Std.Usize) :
    jets.tx.copy_hash_loop data start out i ⦃ fun _ => True ⦄ := by
  unfold jets.tx.copy_hash_loop
  apply loop.spec_decr_nat (measure := fun (_, n) => 32 - n.val) (inv := fun _ => True)
  · rintro ⟨out, i⟩ _
    unfold jets.tx.copy_hash_loop.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem copy_hash_total
    (data : Slice Std.U8) (start : Std.Usize) :
    jets.tx.copy_hash data start ⦃ fun _ => True ⦄ := by
  unfold jets.tx.copy_hash
  wire_steps

@[step] theorem parse_control_block_loop_total
    (control : Slice Std.U8) (path : Slice (Array Std.U8 32#usize))
    (depth : Std.Usize) (i : Std.Usize) :
    jets.tx.parse_control_block_loop control path depth i ⦃ fun _ => True ⦄ := by
  unfold jets.tx.parse_control_block_loop
  apply loop.spec_decr_nat (measure := fun (_, n) => depth.val - n.val) (inv := fun _ => True)
  · rintro ⟨path, i⟩ _
    unfold jets.tx.parse_control_block_loop.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem parse_control_block_total
    (control : Slice Std.U8) (path : Slice (Array Std.U8 32#usize)) :
    jets.tx.parse_control_block control path ⦃ fun _ => True ⦄ := by
  unfold jets.tx.parse_control_block
  wire_steps

end SimplicityCore.Verification.Bitcoin
