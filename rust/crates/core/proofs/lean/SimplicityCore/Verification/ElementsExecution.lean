import SimplicityCore.Verification.BitMachine
import SimplicityCore.Verification.ElementsFields
import SimplicityCore.Verification.ElementsContext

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

set_option maxHeartbeats 6500000
set_option maxRecDepth 4096

variable {c : Cells} {r w : Std.U32} {env : ElementsRun}

private def currentField (id : Std.U32) (c : Cells) (w : Std.U32) (env : ElementsRun) : Action := do
  let i ← lift (UScalar.cast .Usize env.ix)
  let len ← core.slice.Slice.len env.cache.tx.inputs
  if i >= len then ok (.Err .Failed,c)
  else
    let delta ← JET_INPUT_PEGIN - JET_CURRENT_PEGIN
    let field ← core.num.U32.wrapping_add id delta
    let row ← Slice.index_usize env.cache.tx.inputs i
    write_input field c w row

private theorem current_eq (id : Std.U32) (hv : env.ix.val < env.cache.tx.inputs.length) :
    currentField id c w env =
      write_input ⟨id.bv+15⟩ c w env.cache.tx.inputs.val[env.ix.val] := by
  simp only [currentField,lift,slice_len_ok,bind_tc_ok,ge_iff_le,UScalar.le_equiv,
    U32.cast_Usize_val_eq,Slice.len_val,if_neg (Nat.not_le_of_lt hv),
    slice_index_eq _ (U32.cast_Usize_val_eq _) hv,JET_INPUT_PEGIN,JET_CURRENT_PEGIN,
    show 451#u32 - 436#u32 = ok 15#u32 from rfl,u32_wrap_add]
  rfl

theorem execute_refines {A B} (j : ElementsJet A B) (ext : 368 ≤ j.id)
    (d : jets.catalog.Extension) (hd : d.input.val = A.bitSize) (h : ElementsRunWf env) (x : A.Sem)
    (hr : Fits c r A.bitSize) (hw : Fits c w B.bitSize) (hin : CellsMatch c r.val (encode x)) :
    JetResult c w (execute (elementsJetId j) d c r w env) (ElementsJet.eval (runView env) j x) := by
  have hv := h.current
  have cur : current (runView env) = some (input (env.cache.tx.inputs.val[env.ix.val]'hv)) := by
    simp only [current,runView,cacheView,transaction,UScalar.bv_toNat,List.getElem?_map,
      List.getElem?_eq_getElem hv,Option.map_some]
  have ready := input_amounts (h.prepared.rows.inputs _ (List.getElem_mem hv))
  rcases d with ⟨src,tgt,n,m⟩
  change n.val = A.bitSize at hd
  cases j
  case core op => exact absurd ext (Nat.not_le_of_lt op.id_lt)
  case' sigAllHash | txHash | tapEnvHash | outputsHash | inputsHash | issuancesHash |
      inputUtxosHash | outputAmountsHash | outputScriptsHash | outputNoncesHash |
      outputRangeProofsHash | outputSurjectionProofsHash | inputOutpointsHash |
      inputSequencesHash | inputAnnexesHash | inputScriptSigsHash | issuanceAssetAmountsHash |
      issuanceTokenAmountsHash | issuanceRangeProofsHash | issuanceBlindingEntropyHash |
      inputAmountsHash | inputScriptsHash | tapleafHash | tappathHash | lbtcAsset |
      scriptCmr | internalKey | genesisBlockHash | transactionId =>
    have en : n = 0#u32 := UScalar.eq_of_val_eq hd
    subst n
  case sigAllHash => exact write_hash_refines env.sig_all_hash hw
  case txHash => exact write_hash_refines env.cache.tx_hash hw
  case tapEnvHash => exact write_hash_refines env.tap_cache.tap_env_hash hw
  case outputsHash => exact write_hash_refines env.cache.outputs_hash hw
  case inputsHash => exact write_hash_refines env.cache.inputs_hash hw
  case issuancesHash => exact write_hash_refines env.cache.issuances_hash hw
  case inputUtxosHash => exact write_hash_refines env.cache.input_utxos_hash hw
  case outputAmountsHash => exact write_hash_refines env.cache.outputs.amounts hw
  case outputScriptsHash => exact write_hash_refines env.cache.outputs.scripts hw
  case outputNoncesHash => exact write_hash_refines env.cache.outputs.nonces hw
  case outputRangeProofsHash => exact write_hash_refines env.cache.outputs.ranges hw
  case outputSurjectionProofsHash => exact write_hash_refines env.cache.outputs.surjections hw
  case inputOutpointsHash => exact write_hash_refines env.cache.inputs.outpoints hw
  case inputSequencesHash => exact write_hash_refines env.cache.inputs.sequences hw
  case inputAnnexesHash => exact write_hash_refines env.cache.inputs.annexes hw
  case inputScriptSigsHash => exact write_hash_refines env.cache.inputs.script_sigs hw
  case issuanceAssetAmountsHash => exact write_hash_refines env.cache.issuances.assets hw
  case issuanceTokenAmountsHash => exact write_hash_refines env.cache.issuances.tokens hw
  case issuanceRangeProofsHash => exact write_hash_refines env.cache.issuances.proofs hw
  case issuanceBlindingEntropyHash => exact write_hash_refines env.cache.issuances.blinding hw
  case inputAmountsHash => exact write_hash_refines env.cache.inputs.amounts hw
  case inputScriptsHash => exact write_hash_refines env.cache.inputs.scripts hw
  case tapleafHash => exact write_hash_refines env.tap_cache.tapleaf_hash hw
  case tappathHash => exact write_hash_refines env.tap_cache.tappath_hash hw
  case lbtcAsset =>
    have out := write_hash_refines LBTC_ASSET hw
    rw [lbtc_asset] at out
    exact out
  case scriptCmr => exact write_hash_refines env.tap.script_cmr hw
  case internalKey => exact write_hash_refines env.tap.internal_key hw
  case genesisBlockHash => exact write_hash_refines env.genesis hw
  case transactionId => exact write_hash_refines env.cache.tx.header.txid hw
  case outpointHash => exact point_context x.1 x.2.1 x.2.2.1 x.2.2.2 hr hw hin
  case assetAmountHash => exact value_context x.1 x.2.1 x.2.2 hr hw hin
  case nonceHash => exact nonce_context x.1 x.2 hr hw hin
  case annexHash => exact annex_hash_refines x.1 x.2 hr hw hin
  case outputNullDatum => exact datum_result _ h x.1 x.2 hr hw hin
  case totalFee => exact fee_result _ h x hr hw hin
  case calculateIssuanceEntropy => exact entropy_result (env := env) x.1.1 x.1.2 x.2 hr hw hin
  case buildTapleafSimplicity =>
    obtain ⟨a,ea,ha⟩ := read_hash_refines (x := x) hr hin
    obtain ⟨z,ez,hz⟩ := WP.spec_imp_exists (build_tapleaf_simplicity_refines TAPLEAF_MIDSTATE a)
    rw [leaf_tag,ha] at hz
    change JetResult c w (writeTap c w (build_hash 400#u32 c r)) _
    simp only [writeTap,build_hash,ea,u32_wrap_add,bind_tc_ok,ez,ElementsJet.eval]
    have out := write_hash_refines z hw
    rw [hz] at out
    exact out
  case buildTapbranch =>
    obtain ⟨a,b,p,ea,ep,eb,ha,hb⟩ := read_pair (x := x.1) (y := x.2) hr hin
    obtain ⟨z,ez,hz⟩ := WP.spec_imp_exists (build_tapbranch_refines TAPBRANCH_MIDSTATE a b)
    rw [branch_tag,ha,hb] at hz
    change JetResult c w (writeTap c w (build_hash 401#u32 c r)) _
    simp only [writeTap,build_hash,ea,ep,eb,bind_tc_ok,ez,ElementsJet.eval]
    have out := write_hash_refines z hw
    rw [hz] at out
    exact out
  case buildTaptweak =>
    obtain ⟨a,b,p,ea,ep,eb,ha,hb⟩ := read_pair (x := x.1) (y := x.2) hr hin
    obtain ⟨z,ez,hz⟩ := WP.spec_imp_exists (build_taptweak_refines TAPTWEAK_MIDSTATE a b)
    rw [tweak_tag,ha,hb] at hz
    change JetResult c w (writeTap c w (build_hash 402#u32 c r)) _
    simp only [writeTap,build_hash,ea,ep,eb,bind_tc_ok,ez,ElementsJet.eval]
    cases z with
    | Ok z => rw [show _ = some _ from hz]; exact write_hash_refines z hw
    | Err e => obtain ⟨he,rfl⟩ := hz; rw [he]; rfl
  case calculateAsset =>
    obtain ⟨a,ea,ha⟩ := read_hash_refines (x := x) hr hin
    obtain ⟨z,ez,hz⟩ := WP.spec_imp_exists (identifier_refines a 0#u8)
    rw [ha] at hz
    change JetResult c w (writeTap c w (build_hash 417#u32 c r)) _
    simp only [writeTap,build_hash,ea,u32_wrap_add,bind_tc_ok,ez,ElementsJet.eval]
    have out := write_hash_refines z hw
    rw [hz] at out
    exact out
  case calculateExplicitToken =>
    obtain ⟨a,ea,ha⟩ := read_hash_refines (x := x) hr hin
    obtain ⟨z,ez,hz⟩ := WP.spec_imp_exists (identifier_refines a 1#u8)
    rw [ha] at hz
    change JetResult c w (writeTap c w (build_hash 418#u32 c r)) _
    simp only [writeTap,build_hash,ea,u32_wrap_add,bind_tc_ok,ez,ElementsJet.eval]
    have out := write_hash_refines z hw
    rw [hz] at out
    exact out
  case calculateConfidentialToken =>
    obtain ⟨a,ea,ha⟩ := read_hash_refines (x := x) hr hin
    obtain ⟨z,ez,hz⟩ := WP.spec_imp_exists (identifier_refines a 2#u8)
    rw [ha] at hz
    change JetResult c w (writeTap c w (build_hash 419#u32 c r)) _
    simp only [writeTap,build_hash,ea,u32_wrap_add,bind_tc_ok,ez,ElementsJet.eval]
    have out := write_hash_refines z hw
    rw [hz] at out
    exact out
  case' checkLockHeight =>
    change JetResult c w (withWord c r n (fun y => scalar 403#u32 c w (UScalar.cast .U32 y) env)) _
  case' checkLockTime =>
    change JetResult c w (withWord c r n (fun y => scalar 404#u32 c w (UScalar.cast .U32 y) env)) _
  case' brokenDoNotUseCheckLockDistance =>
    change JetResult c w (withWord c r n (fun y => scalar 405#u32 c w (UScalar.cast .U32 y) env)) _
  case' brokenDoNotUseCheckLockDuration =>
    change JetResult c w (withWord c r n (fun y => scalar 406#u32 c w (UScalar.cast .U32 y) env)) _
  case checkLockHeight | checkLockTime | brokenDoNotUseCheckLockDistance | brokenDoNotUseCheckLockDuration =>
    first | rw [withWord_eq .w32 x hd hr hin] | rw [withWord_eq .w16 x hd hr hin]
    simp only [scalar,bind_tc_ok,check_lock_height_refines,check_lock_time_refines,check_lock_refines,
      ElementsJet.eval,narrow]
    exact lock _
  case txLockHeight =>
    change JetResult c w (scalar 407#u32 c w 0#u32 env) _
    simp only [scalar,tx_lock_height_refines,bind_tc_ok]
    exact write32 _ hw
  case txLockTime =>
    change JetResult c w (scalar 408#u32 c w 0#u32 env) _
    simp only [scalar,tx_lock_time_refines,bind_tc_ok]
    exact write32 _ hw
  case numInputs =>
    change JetResult c w (scalar 424#u32 c w 0#u32 env) _
    simp only [scalar,lift,slice_len_ok,bind_tc_ok,ElementsJet.eval,runView,cacheView,transaction,List.length_map]
    exact write_count env.cache.tx.inputs hw
  case numOutputs =>
    change JetResult c w (scalar 425#u32 c w 0#u32 env) _
    simp only [scalar,lift,slice_len_ok,bind_tc_ok,ElementsJet.eval,runView,cacheView,transaction,List.length_map]
    exact write_count env.cache.tx.outputs hw
  case currentIndex | lockTime | version => exact write32 _ hw
  case txIsFinal => exact writeBool _ hw
  case brokenDoNotUseTxLockDistance | brokenDoNotUseTxLockDuration => exact write_small .w16 _ (by decide) hw
  case tapleafVersion =>
    have h8 := write_small .w8 env.tap.leaf_version (by decide) hw
    rw [show env.tap.leaf_version.bv.setWidth BitWidth.w8.bits = env.tap.leaf_version.bv from
      BitVec.setWidth_eq ..] at h8
    exact h8
  case' currentPegin => change JetResult c w (currentField 436#u32 c w env) _
  case' currentPrevOutpoint => change JetResult c w (currentField 437#u32 c w env) _
  case' currentAsset => change JetResult c w (currentField 438#u32 c w env) _
  case' currentAmount => change JetResult c w (currentField 439#u32 c w env) _
  case' currentScriptHash => change JetResult c w (currentField 440#u32 c w env) _
  case' currentSequence => change JetResult c w (currentField 441#u32 c w env) _
  case' currentAnnexHash => change JetResult c w (currentField 442#u32 c w env) _
  case' currentScriptSigHash => change JetResult c w (currentField 443#u32 c w env) _
  case' currentReissuanceBlinding => change JetResult c w (currentField 444#u32 c w env) _
  case' currentNewIssuanceContract => change JetResult c w (currentField 445#u32 c w env) _
  case' currentReissuanceEntropy => change JetResult c w (currentField 446#u32 c w env) _
  case' currentIssuanceAssetAmount => change JetResult c w (currentField 447#u32 c w env) _
  case' currentIssuanceTokenAmount => change JetResult c w (currentField 448#u32 c w env) _
  case' currentIssuanceAssetProof => change JetResult c w (currentField 449#u32 c w env) _
  case' currentIssuanceTokenProof => change JetResult c w (currentField 450#u32 c w env) _
  case' outputHash | inputHash | issuanceHash | inputUtxoHash | issuance | issuanceAsset |
      issuanceToken | issuanceEntropy | outputAsset | outputAmount | outputNonce |
      outputScriptHash | outputIsFee | outputSurjectionProof | outputRangeProof | inputPegin |
      inputPrevOutpoint | inputAsset | inputAmount | inputScriptHash | inputSequence |
      inputAnnexHash | inputScriptSigHash | reissuanceBlinding | newIssuanceContract |
      reissuanceEntropy | issuanceAssetAmount | issuanceTokenAmount | issuanceAssetProof |
      issuanceTokenProof =>
    have en : n = 32#u32 := UScalar.eq_of_val_eq hd
    subst n
  case' tappath =>
    have en : n = 8#u32 := UScalar.eq_of_val_eq hd
    subst n
  case' outputHash =>
    change JetResult c w (withWord c r 32#u32 (fun y => indexed 375#u32 c w env (UScalar.cast .Usize y) 0#usize)) _
  case' inputHash =>
    change JetResult c w (withWord c r 32#u32 (fun y => indexed 381#u32 c w env (UScalar.cast .Usize y) 0#usize)) _
  case' issuanceHash =>
    change JetResult c w (withWord c r 32#u32 (fun y => indexed 386#u32 c w env (UScalar.cast .Usize y) 0#usize)) _
  case' inputUtxoHash =>
    change JetResult c w (withWord c r 32#u32 (fun y => indexed 391#u32 c w env (UScalar.cast .Usize y) 0#usize)) _
  case' issuance =>
    change JetResult c w (withWord c r 32#u32 (fun y => indexed 412#u32 c w env (UScalar.cast .Usize y) 0#usize)) _
  case' issuanceAsset =>
    change JetResult c w (withWord c r 32#u32 (fun y => indexed 413#u32 c w env (UScalar.cast .Usize y) 0#usize)) _
  case' issuanceToken =>
    change JetResult c w (withWord c r 32#u32 (fun y => indexed 414#u32 c w env (UScalar.cast .Usize y) 0#usize)) _
  case' issuanceEntropy =>
    change JetResult c w (withWord c r 32#u32 (fun y => indexed 415#u32 c w env (UScalar.cast .Usize y) 0#usize)) _
  case' outputAsset =>
    change JetResult c w (withWord c r 32#u32 (fun y => indexed 427#u32 c w env (UScalar.cast .Usize y) 0#usize)) _
  case' outputAmount =>
    change JetResult c w (withWord c r 32#u32 (fun y => indexed 428#u32 c w env (UScalar.cast .Usize y) 0#usize)) _
  case' outputNonce =>
    change JetResult c w (withWord c r 32#u32 (fun y => indexed 429#u32 c w env (UScalar.cast .Usize y) 0#usize)) _
  case' outputScriptHash =>
    change JetResult c w (withWord c r 32#u32 (fun y => indexed 430#u32 c w env (UScalar.cast .Usize y) 0#usize)) _
  case' outputIsFee =>
    change JetResult c w (withWord c r 32#u32 (fun y => indexed 432#u32 c w env (UScalar.cast .Usize y) 0#usize)) _
  case' outputSurjectionProof =>
    change JetResult c w (withWord c r 32#u32 (fun y => indexed 433#u32 c w env (UScalar.cast .Usize y) 0#usize)) _
  case' outputRangeProof =>
    change JetResult c w (withWord c r 32#u32 (fun y => indexed 434#u32 c w env (UScalar.cast .Usize y) 0#usize)) _
  case' inputPegin =>
    change JetResult c w (withWord c r 32#u32 (fun y => indexed 451#u32 c w env (UScalar.cast .Usize y) 0#usize)) _
  case' inputPrevOutpoint =>
    change JetResult c w (withWord c r 32#u32 (fun y => indexed 452#u32 c w env (UScalar.cast .Usize y) 0#usize)) _
  case' inputAsset =>
    change JetResult c w (withWord c r 32#u32 (fun y => indexed 453#u32 c w env (UScalar.cast .Usize y) 0#usize)) _
  case' inputAmount =>
    change JetResult c w (withWord c r 32#u32 (fun y => indexed 454#u32 c w env (UScalar.cast .Usize y) 0#usize)) _
  case' inputScriptHash =>
    change JetResult c w (withWord c r 32#u32 (fun y => indexed 455#u32 c w env (UScalar.cast .Usize y) 0#usize)) _
  case' inputSequence =>
    change JetResult c w (withWord c r 32#u32 (fun y => indexed 456#u32 c w env (UScalar.cast .Usize y) 0#usize)) _
  case' inputAnnexHash =>
    change JetResult c w (withWord c r 32#u32 (fun y => indexed 457#u32 c w env (UScalar.cast .Usize y) 0#usize)) _
  case' inputScriptSigHash =>
    change JetResult c w (withWord c r 32#u32 (fun y => indexed 458#u32 c w env (UScalar.cast .Usize y) 0#usize)) _
  case' reissuanceBlinding =>
    change JetResult c w (withWord c r 32#u32 (fun y => indexed 459#u32 c w env (UScalar.cast .Usize y) 0#usize)) _
  case' newIssuanceContract =>
    change JetResult c w (withWord c r 32#u32 (fun y => indexed 460#u32 c w env (UScalar.cast .Usize y) 0#usize)) _
  case' reissuanceEntropy =>
    change JetResult c w (withWord c r 32#u32 (fun y => indexed 461#u32 c w env (UScalar.cast .Usize y) 0#usize)) _
  case' issuanceAssetAmount =>
    change JetResult c w (withWord c r 32#u32 (fun y => indexed 462#u32 c w env (UScalar.cast .Usize y) 0#usize)) _
  case' issuanceTokenAmount =>
    change JetResult c w (withWord c r 32#u32 (fun y => indexed 463#u32 c w env (UScalar.cast .Usize y) 0#usize)) _
  case' issuanceAssetProof =>
    change JetResult c w (withWord c r 32#u32 (fun y => indexed 464#u32 c w env (UScalar.cast .Usize y) 0#usize)) _
  case' issuanceTokenProof =>
    change JetResult c w (withWord c r 32#u32 (fun y => indexed 465#u32 c w env (UScalar.cast .Usize y) 0#usize)) _
  case' tappath =>
    change JetResult c w (withWord c r 8#u32 (fun y => indexed 467#u32 c w env (UScalar.cast .Usize y) 0#usize)) _
  all_goals simp only [ElementsJet.eval,cur,Option.map_some,current_eq _ hv]
  case currentPegin => exact write_opt_refines _ hw
  case currentPrevOutpoint => exact write_outpoint _ hw
  case currentAsset => exact write_conf_refines _ hw
  case currentAmount => exact write_value_refines _ _ ready.1 hw
  case currentScriptHash => exact write_hash_refines _ hw
  case currentSequence => exact write32 _ hw
  case currentAnnexHash => exact write_opt_refines _ hw
  case currentScriptSigHash => exact write_hash_refines _ hw
  case currentReissuanceBlinding => exact blinding_nonce _ hw
  case currentNewIssuanceContract => exact issuance_contract _ hw
  case currentReissuanceEntropy => exact reissuance_entropy _ hw
  case currentIssuanceAssetAmount => exact issued_asset _ ready.2.1 hw
  case currentIssuanceTokenAmount => exact issued_token _ ready.2.2 hw
  case currentIssuanceAssetProof => exact write_hash_refines _ hw
  case currentIssuanceTokenProof => exact write_hash_refines _ hw
  all_goals
    first | rw [withWord_eq .w32 x rfl hr hin] | rw [withWord_eq .w8 x rfl hr hin]
    simp only [runView,cacheView,transaction,tapView,JetResult]
    first
      | rw [show (CoreJet.toU32 x).toNat = _ from (index_val .w32 (BitWidth.w32.read x) (by decide)).symm]
      | rw [← index_val .w8 (BitWidth.w8.read x) (by decide)]
    apply write_indexed _ _ _ _ _ hw
    · intro miss
      simp (config := { decide := true }) only [indexed,u32_wrap_add,bind_tc_ok,slice_len_ok,
        ge_iff_le,UScalar.le_equiv,Slice.len_val,if_pos miss,↓reduceIte]
      try rfl
    intro hh d p ed ep hp
    simp (config := { decide := true }) only [indexed,ep,bind_tc_ok,slice_len_ok,ge_iff_le,
      UScalar.le_equiv,Slice.len_val,if_neg (Nat.not_le_of_lt hh),ed,uncurry,
      slice_index_usize_ok _ _ hh,JET_OUTPUT_NULL_DATUM,↓reduceIte]
  case outputHash => exact hashed (output_hash_refines env.cache.tx.data _) hp
  case inputHash => exact hashed (input_hash_refines _) hp
  case issuanceHash => exact hashed (issuance_hash_refines _) hp
  case inputUtxoHash => exact hashed (input_utxo_hash_refines _) hp
  case issuance => exact issuance_flag _ hp
  case issuanceAsset => exact issuance_asset _ hp
  case issuanceToken => exact issuance_token _ hp
  case issuanceEntropy => exact issuance_entropy _ hp
  case outputAsset => exact write_conf_refines _ hp
  case outputAmount => exact write_value_refines _ _ (output_amount (h.prepared.rows.outputs _ (List.getElem_mem hh))) hp
  case outputNonce => exact write_nonce_refines env.cache.tx.data _ hp
  case outputScriptHash => exact write_hash_refines _ hp
  case outputIsFee => exact write_fee_refines env.cache.tx.data _ hp
  case outputSurjectionProof => exact write_hash_refines _ hp
  case outputRangeProof => exact write_hash_refines _ hp
  case inputPegin => exact write_opt_refines _ hp
  case inputPrevOutpoint => exact write_outpoint _ hp
  case inputAsset => exact write_conf_refines _ hp
  case inputAmount => exact write_value_refines _ _ (input_amounts (h.prepared.rows.inputs _ (List.getElem_mem hh))).1 hp
  case inputScriptHash => exact write_hash_refines _ hp
  case inputSequence => exact write32 _ hp
  case inputAnnexHash => exact write_opt_refines _ hp
  case inputScriptSigHash => exact write_hash_refines _ hp
  case reissuanceBlinding => exact blinding_nonce _ hp
  case newIssuanceContract => exact issuance_contract _ hp
  case reissuanceEntropy => exact reissuance_entropy _ hp
  case issuanceAssetAmount => exact issued_asset _ (input_amounts (h.prepared.rows.inputs _ (List.getElem_mem hh))).2.1 hp
  case issuanceTokenAmount => exact issued_token _ (input_amounts (h.prepared.rows.inputs _ (List.getElem_mem hh))).2.2 hp
  case issuanceAssetProof => exact write_hash_refines _ hp
  case issuanceTokenProof => exact write_hash_refines _ hp
  case tappath => exact write_hash_refines _ hp

/-- Dispatch reads the original cells, even when the ranges overlap. A failed
jet leaves the entire buffer untouched. -/
theorem exec_elements_jet_refines {elm : ElementsRun} (h : ElementsRunWf elm)
    {A B : Simplicity.Ty} (j : ElementsJet A B) (c : Slice Std.U8) (r w : Std.U32) (x : A.Sem)
    (hr : r.val + A.bitSize ≤ min (8 * c.length) U32.max)
    (hw : w.val + B.bitSize ≤ min (8 * c.length) U32.max)
    (hin : CellsMatch c r.val (Simplicity.BitMachine.encode x)) :
    ∃ res d, exec_elements_jet (elementsJetId j) c r w elm = ok (res,d) ∧
      match ElementsJet.eval (runView elm) j x with
      | none => res = core.result.Result.Err jets.JetError.Failed ∧ d = c
      | some y =>
          (∃ n : Std.U32, res = core.result.Result.Ok n ∧ n.val = B.bitSize) ∧
          d.length = c.length ∧ CellsMatch d w.val (Simplicity.BitMachine.encode y) ∧
          ∀ q, (q < w.val ∨ w.val + B.bitSize ≤ q) → bitAt d q = bitAt c q := by
  simp only [exec_elements_jet,lift,core_cutoff,bind_tc_ok]
  by_cases hc : elementsJetId j < 368#u32
  · rw [if_pos hc]
    cases j with
    | core op => exact BitMachine.CoreJetCompatible.coreJet.exec op c r w x hr hw hin
    | _ => exact absurd hc (by decide)
  obtain ⟨d,ed,hi,ho⟩ := extension_refines j (Nat.le_of_not_lt hc)
  have he := execute_refines j (Nat.le_of_not_lt hc) d hi h x hr hw hin
  simp only [if_neg hc,ed,bind_tc_ok,slice_len_ok,range_fits_refines,Slice.len_val,hi,ho,
    decide_eq_true hr,decide_eq_true hw,↓reduceIte]
  cases e : ElementsJet.eval (runView elm) j x <;> rw [e,JetResult] at he
  · simp only [he,bind_tc_ok,Std.uncurry]
    exact ⟨_,_,rfl,rfl,rfl⟩
  · obtain ⟨buf,eb,hl,hb,hp⟩ := he
    simp only [eb,bind_tc_ok,Std.uncurry]
    exact ⟨_,_,rfl,⟨_,rfl,ho⟩,hl,hb,hp⟩

end SimplicityCore.Verification.Elements
