import SimplicityCore.Verification.BitcoinCache
import SimplicityCore.Verification.BitcoinCatalog
import SimplicityCore.Verification.JetsTxCells

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common SimplicityCore.Verification.Sha256
open SimplicityCore.Verification.Merkle SimplicityCore.Verification.Jets
open SimplicityCore.Verification.Tx
open Simplicity (Ty BitcoinJet CoreJet BitWidth)
open Simplicity.Tx Simplicity.Bitcoin
open Simplicity.BitMachine (encode encode_length)
open simplicity_core jets.bitcoin jets.catalog.bitcoin

namespace SimplicityCore.Verification.Bitcoin

set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

variable {c : Cells} {r w : Std.U32} {env : BitcoinRun}

private theorem relative_refines (v s : Std.U32) (b : Bool) :
    jets.bitcoin.relative v s b = ok ⟨Simplicity.Bitcoin.relative v.bv s.bv b⟩ := by
  simp only [jets.bitcoin.relative,lift,bind_tc_ok,Simplicity.Bitcoin.relative,
    Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  by_cases hv : v ≥ 2#u32
  · rw [if_pos hv]
    have hv' : v.bv ≥ 2 := hv
    by_cases hs : s < 2147483648#u32
    · rw [if_pos hs]
      have hs' : s.bv < 2147483648 := hs
      simp only [hv',hs',true_and]
      have eq : (s &&& 4194304#u32 != 0#u32) = (s.bv &&& 4194304 != 0) := by
        apply Bool.eq_iff_iff.mpr; rw [bne_iff_ne,bne_iff_ne]; exact not_congr ⟨fun h => congrArg UScalar.bv h,fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)⟩
      rw [eq]; split <;> rfl
    · rw [if_neg hs,if_neg (fun h => hs h.1.2)]; rfl
  · rw [if_neg hv,if_neg (fun h => hv h.1.1)]; rfl

theorem execute_refines {A B} (j : BitcoinJet A B) (ext : 368 ≤ j.id)
    (d : jets.catalog.Extension) (hd : d.input.val = A.bitSize) (h : BitcoinRunWf env) (x : A.Sem)
    (hr : Fits c r A.bitSize) (hw : Fits c w B.bitSize) (hin : CellsMatch c r.val (encode x)) :
    JetResult c w (execute (bitcoinJetId j) d c r w env) (BitcoinJet.eval (runView env) j x) := by
  have hv : env.ix.val < env.cache.tx.inputs.length := by
    simpa only [transaction,List.length_map,UScalar.bv_toNat] using h.valid.1
  have cur : current (runView env) = some (input (env.cache.tx.inputs.val[env.ix.val]'hv)) := by
    simp only [current,runView,cacheView,transaction,UScalar.bv_toNat,List.getElem?_map,
      List.getElem?_eq_getElem hv,Option.map_some]
  cases j
  case core op => exact absurd ext (Nat.not_le_of_lt op.id_lt)
  case sigAllHash => exact write_hash_refines env.sig_all_hash hw
  case txHash => exact write_hash_refines env.cache.tx_hash hw
  case tapEnvHash => exact write_hash_refines env.tap_cache.tap_env_hash hw
  case outputsHash => exact write_hash_refines env.cache.outputs_hash hw
  case inputsHash => exact write_hash_refines env.cache.inputs_hash hw
  case inputUtxosHash => exact write_hash_refines env.cache.input_utxos_hash hw
  case outputValuesHash => exact write_hash_refines env.cache.output_values_hash hw
  case outputScriptsHash => exact write_hash_refines env.cache.output_scripts_hash hw
  case inputOutpointsHash => exact write_hash_refines env.cache.input_outpoints_hash hw
  case inputSequencesHash => exact write_hash_refines env.cache.input_sequences_hash hw
  case inputAnnexesHash => exact write_hash_refines env.cache.input_annexes_hash hw
  case inputScriptSigsHash => exact write_hash_refines env.cache.input_script_sigs_hash hw
  case inputValuesHash => exact write_hash_refines env.cache.input_values_hash hw
  case inputScriptsHash => exact write_hash_refines env.cache.input_scripts_hash hw
  case tapleafHash => exact write_hash_refines env.tap_cache.tapleaf_hash hw
  case tappathHash => exact write_hash_refines env.tap_cache.tappath_hash hw
  case scriptCmr => exact write_hash_refines env.tap.script_cmr hw
  case internalKey => exact write_hash_refines env.tap.internal_key hw
  case transactionId => exact write_hash_refines env.cache.tx.header.txid hw
  case outpointHash => exact outpoint_hash_refines x.1 x.2.1 x.2.2 hr hw hin
  case annexHash => exact annex_hash_refines x.1 x.2 hr hw hin
  case buildTapleafSimplicity =>
    obtain ⟨a,ea,ha⟩ := read_hash_refines (x := x) hr hin
    obtain ⟨z,ez,hz⟩ := WP.spec_imp_exists (build_tapleaf_simplicity_refines TAPLEAF_MIDSTATE a)
    rw [leaf_tag,ha] at hz
    change JetResult c w (writeTap c w (tap_builder 389#u32 c r)) _
    simp only [writeTap,tap_builder,ea,bind_tc_ok,JET_BUILD_TAPLEAF_SIMPLICITY,↓reduceIte,
      ez,BitcoinJet.eval,← hz]
    exact write_hash_refines z hw
  case buildTapbranch =>
    obtain ⟨a,b,p,ea,ep,eb,ha,hb⟩ := read_pair (x := x.1) (y := x.2) hr hin
    obtain ⟨z,ez,hz⟩ := WP.spec_imp_exists (build_tapbranch_refines TAPBRANCH_MIDSTATE a b)
    rw [branch_tag,ha,hb] at hz
    change JetResult c w (writeTap c w (tap_builder 390#u32 c r)) _
    simp only [writeTap,tap_builder,ea,ep,eb,bind_tc_ok,if_neg (show 390#u32 ≠
      JET_BUILD_TAPLEAF_SIMPLICITY by decide +kernel),JET_BUILD_TAPBRANCH,↓reduceIte,ez,BitcoinJet.eval,← hz]
    exact write_hash_refines z hw
  case buildTaptweak =>
    obtain ⟨a,b,p,ea,ep,eb,ha,hb⟩ := read_pair (x := x.1) (y := x.2) hr hin
    obtain ⟨z,ez,hz⟩ := WP.spec_imp_exists (build_taptweak_refines TAPTWEAK_MIDSTATE a b)
    rw [tweak_tag,ha,hb] at hz
    change JetResult c w (writeTap c w (tap_builder 391#u32 c r)) _
    simp only [writeTap,tap_builder,ea,ep,eb,bind_tc_ok,if_neg (show 391#u32 ≠
      JET_BUILD_TAPLEAF_SIMPLICITY by decide +kernel),if_neg (show 391#u32 ≠ JET_BUILD_TAPBRANCH by decide +kernel),
      ez,BitcoinJet.eval]
    cases z with
    | Ok z => rw [show _ = some _ from hz]; exact write_hash_refines z hw
    | Err e => obtain ⟨he,rfl⟩ := hz; rw [he]; rfl
  case' checkLockHeight =>
    change JetResult c w (withWord c r d.input (fun y => scalar 392#u32 c w (UScalar.cast .U32 y) env)) _
  case' checkLockTime =>
    change JetResult c w (withWord c r d.input (fun y => scalar 393#u32 c w (UScalar.cast .U32 y) env)) _
  case' checkLockDistance =>
    change JetResult c w (withWord c r d.input (fun y => scalar 394#u32 c w (UScalar.cast .U32 y) env)) _
  case' checkLockDuration =>
    change JetResult c w (withWord c r d.input (fun y => scalar 395#u32 c w (UScalar.cast .U32 y) env)) _
  case checkLockHeight | checkLockTime | checkLockDistance | checkLockDuration =>
    first | rw [withWord_eq .w32 x hd hr hin] | rw [withWord_eq .w16 x hd hr hin]
    simp only [scalar,lift,slice_len_ok,bind_tc_ok,ge_iff_le,UScalar.le_equiv,U32.cast_Usize_val_eq,
      Slice.len_val,if_neg (Nat.not_le_of_lt hv),slice_index_eq _ (U32.cast_Usize_val_eq _) hv,
      check_lock_height_refines,check_lock_time_refines,relative_refines,check_lock_refines,
      BitcoinJet.eval,cur,Option.bind_some,narrow]
    exact lock _
  case' txLockHeight => change JetResult c w (scalar 396#u32 c w 0#u32 env) _
  case' txLockTime => change JetResult c w (scalar 397#u32 c w 0#u32 env) _
  case' txLockDistance => change JetResult c w (scalar 398#u32 c w 0#u32 env) _
  case' txLockDuration => change JetResult c w (scalar 399#u32 c w 0#u32 env) _
  case' txIsFinal => change JetResult c w (scalar 400#u32 c w 0#u32 env) _
  case' currentIndex => change JetResult c w (scalar 403#u32 c w 0#u32 env) _
  case' numInputs => change JetResult c w (scalar 404#u32 c w 0#u32 env) _
  case' numOutputs => change JetResult c w (scalar 405#u32 c w 0#u32 env) _
  case' lockTime => change JetResult c w (scalar 406#u32 c w 0#u32 env) _
  case' fee => change JetResult c w (scalar 407#u32 c w 0#u32 env) _
  case' totalOutputValue => change JetResult c w (scalar 410#u32 c w 0#u32 env) _
  case' currentPrevOutpoint => change JetResult c w (scalar 411#u32 c w 0#u32 env) _
  case' currentValue => change JetResult c w (scalar 412#u32 c w 0#u32 env) _
  case' currentScriptHash => change JetResult c w (scalar 413#u32 c w 0#u32 env) _
  case' currentScriptSigHash => change JetResult c w (scalar 416#u32 c w 0#u32 env) _
  case' currentSequence => change JetResult c w (scalar 414#u32 c w 0#u32 env) _
  case' currentAnnexHash => change JetResult c w (scalar 415#u32 c w 0#u32 env) _
  case' totalInputValue => change JetResult c w (scalar 423#u32 c w 0#u32 env) _
  case' tapleafVersion => change JetResult c w (scalar 424#u32 c w 0#u32 env) _
  case' version => change JetResult c w (scalar 426#u32 c w 0#u32 env) _
  case' outputHash =>
    change JetResult c w (withWord c r d.input (fun y => indexed 374#u32 c w env (UScalar.cast .Usize y))) _
  case' inputHash =>
    change JetResult c w (withWord c r d.input (fun y => indexed 377#u32 c w env (UScalar.cast .Usize y))) _
  case' inputUtxoHash =>
    change JetResult c w (withWord c r d.input (fun y => indexed 382#u32 c w env (UScalar.cast .Usize y))) _
  case' outputValue =>
    change JetResult c w (withWord c r d.input (fun y => indexed 408#u32 c w env (UScalar.cast .Usize y))) _
  case' outputScriptHash =>
    change JetResult c w (withWord c r d.input (fun y => indexed 409#u32 c w env (UScalar.cast .Usize y))) _
  case' inputPrevOutpoint =>
    change JetResult c w (withWord c r d.input (fun y => indexed 417#u32 c w env (UScalar.cast .Usize y))) _
  case' inputValue =>
    change JetResult c w (withWord c r d.input (fun y => indexed 418#u32 c w env (UScalar.cast .Usize y))) _
  case' inputScriptHash =>
    change JetResult c w (withWord c r d.input (fun y => indexed 419#u32 c w env (UScalar.cast .Usize y))) _
  case' inputSequence =>
    change JetResult c w (withWord c r d.input (fun y => indexed 420#u32 c w env (UScalar.cast .Usize y))) _
  case' inputAnnexHash =>
    change JetResult c w (withWord c r d.input (fun y => indexed 421#u32 c w env (UScalar.cast .Usize y))) _
  case' inputScriptSigHash =>
    change JetResult c w (withWord c r d.input (fun y => indexed 422#u32 c w env (UScalar.cast .Usize y))) _
  case' tappath =>
    change JetResult c w (withWord c r d.input (fun y => indexed 425#u32 c w env (UScalar.cast .Usize y))) _
  all_goals
    try
      simp only [scalar,lift,slice_len_ok,bind_tc_ok,ge_iff_le,UScalar.le_equiv,U32.cast_Usize_val_eq,
        Slice.len_val,if_neg (Nat.not_le_of_lt hv),slice_index_eq _ (U32.cast_Usize_val_eq _) hv,
        tx_lock_height_refines,tx_lock_time_refines,relative_refines,BitcoinJet.eval,cur,Option.map_some]
  case currentPrevOutpoint => exact write_outpoint _ hw
  case currentScriptHash | currentScriptSigHash => exact write_hash_refines _ hw
  case currentValue | fee | totalOutputValue | totalInputValue => exact write64 _ hw
  case currentIndex | currentSequence | lockTime | version | txLockHeight | txLockTime => exact write32 _ hw
  case currentAnnexHash => exact write_opt_refines _ hw
  case txIsFinal => exact writeBool _ hw
  case txLockDistance | txLockDuration => exact write_small .w16 _ (by decide) hw
  case numInputs =>
    simp only [runView,cacheView,transaction,List.length_map]
    exact write_count env.cache.tx.inputs hw
  case numOutputs =>
    simp only [runView,cacheView,transaction,List.length_map]
    exact write_count env.cache.tx.outputs hw
  case tapleafVersion =>
    have h8 := write_small .w8 env.tap.leaf_version (by decide) hw
    rw [show env.tap.leaf_version.bv.setWidth BitWidth.w8.bits = env.tap.leaf_version.bv from
      BitVec.setWidth_eq ..] at h8
    exact h8
  all_goals
    first | rw [withWord_eq .w32 x hd hr hin] | rw [withWord_eq .w8 x hd hr hin]
    simp only [runView,cacheView,transaction,tapView,JetResult]
    first
      | rw [show (CoreJet.toU32 x).toNat = _ from (index_val .w32 (BitWidth.w32.read x) (by decide)).symm]
      | rw [← index_val .w8 (BitWidth.w8.read x) (by decide)]
    apply write_indexed _ _ _ _ _ hw
    · intro miss
      simp only [indexed,u32_wrap_add,bind_tc_ok,slice_len_ok,ge_iff_le,UScalar.le_equiv,Slice.len_val,
        if_pos miss]
      rfl
    intro hh d p ed ep hp
    simp only [indexed,ep,bind_tc_ok,slice_len_ok,ge_iff_le,UScalar.le_equiv,Slice.len_val,
        if_neg (Nat.not_le_of_lt hh),ed,uncurry,slice_index_usize_ok _ _ hh]
  case inputValue | outputValue => exact write64 _ hp
  case inputScriptHash | inputScriptSigHash | outputScriptHash | tappath => exact write_hash_refines _ hp
  case inputPrevOutpoint => exact write_outpoint _ hp
  case inputSequence => exact write32 _ hp
  case inputAnnexHash => exact write_opt_refines _ hp
  case inputHash => exact hashed (input_hash_refines _) hp
  case outputHash | inputUtxoHash => exact hashed (output_hash_refines _ _) hp

end SimplicityCore.Verification.Bitcoin
