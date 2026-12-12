/- Elements jet execution refinement and BitMachine compatibility. -/
import SimplicityCore.Verification.BitMachine
import SimplicityCore.Verification.ElementsCells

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
  case lbtcAsset =>
    have out := write_hash_refines LBTC_ASSET hw; rw [lbtc_asset] at out; exact out
  case sigAllHash | txHash | tapEnvHash | outputsHash | inputsHash | issuancesHash |
      inputUtxosHash | outputAmountsHash | outputScriptsHash | outputNoncesHash |
      outputRangeProofsHash | outputSurjectionProofsHash | inputOutpointsHash |
      inputSequencesHash | inputAnnexesHash | inputScriptSigsHash | issuanceAssetAmountsHash |
      issuanceTokenAmountsHash | issuanceRangeProofsHash | issuanceBlindingEntropyHash |
      inputAmountsHash | inputScriptsHash | tapleafHash | tappathHash |
      scriptCmr | internalKey | genesisBlockHash | transactionId =>
    exact write_hash_refines _ hw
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
  case' calculateAsset =>
    change JetResult c w (writeTap c w (build_hash 417#u32 c r)) _
    let tag := 0#u8
  case' calculateExplicitToken =>
    change JetResult c w (writeTap c w (build_hash 418#u32 c r)) _
    let tag := 1#u8
  case' calculateConfidentialToken =>
    change JetResult c w (writeTap c w (build_hash 419#u32 c r)) _
    let tag := 2#u8
  case calculateAsset | calculateExplicitToken | calculateConfidentialToken =>
    obtain ⟨a,ea,ha⟩ := read_hash_refines (x := x) hr hin
    obtain ⟨z,ez,hz⟩ := WP.spec_imp_exists (identifier_refines a tag)
    dsimp only [tag] at ez hz
    rw [ha] at hz
    simp only [writeTap,build_hash,ea,u32_wrap_add,bind_tc_ok,ez,ElementsJet.eval]
    have out := write_hash_refines z hw; rw [hz] at out; exact out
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
  case currentPegin | currentAnnexHash => exact write_opt_refines _ hw
  case currentPrevOutpoint => exact write_outpoint _ hw
  case currentAsset => exact write_conf_refines _ hw
  case currentAmount => exact write_value_refines _ _ ready.1 hw
  case currentSequence => exact write32 _ hw
  case currentReissuanceBlinding => exact blinding_nonce _ hw
  case currentNewIssuanceContract => exact issuance_contract _ hw
  case currentReissuanceEntropy => exact reissuance_entropy _ hw
  case currentIssuanceAssetAmount => exact issued_asset _ ready.2.1 hw
  case currentIssuanceTokenAmount => exact issued_token _ ready.2.2 hw
  case currentScriptHash | currentScriptSigHash | currentIssuanceAssetProof | currentIssuanceTokenProof =>
    exact write_hash_refines _ hw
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
  case outputIsFee => exact write_fee_refines env.cache.tx.data _ hp
  case inputPegin | inputAnnexHash => exact write_opt_refines _ hp
  case inputPrevOutpoint => exact write_outpoint _ hp
  case inputAsset => exact write_conf_refines _ hp
  case inputAmount => exact write_value_refines _ _ (input_amounts (h.prepared.rows.inputs _ (List.getElem_mem hh))).1 hp
  case inputSequence => exact write32 _ hp
  case reissuanceBlinding => exact blinding_nonce _ hp
  case newIssuanceContract => exact issuance_contract _ hp
  case reissuanceEntropy => exact reissuance_entropy _ hp
  case issuanceAssetAmount => exact issued_asset _ (input_amounts (h.prepared.rows.inputs _ (List.getElem_mem hh))).2.1 hp
  case issuanceTokenAmount => exact issued_token _ (input_amounts (h.prepared.rows.inputs _ (List.getElem_mem hh))).2.2 hp
  case outputScriptHash | outputSurjectionProof | outputRangeProof | inputScriptHash |
      inputScriptSigHash | issuanceAssetProof | issuanceTokenProof | tappath =>
    exact write_hash_refines _ hp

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

namespace SimplicityCore.Verification.BitMachine

open SimplicityCore.Verification.Analysis SimplicityCore.Verification.Node SimplicityCore.Verification.Elements

set_option maxRecDepth 4096

theorem elementsJetCompatible {elm : ElementsRun} (h : ElementsRunWf elm) :
    JetCompatible (.Elements elm) ElementsJet.jetSem (runView elm) elementsJetId where
  in_bits j := (elements_widths j).1
  out_bits j := (elements_widths j).2
  exec j := exec_elements_jet_refines h j

/-- The same single-loop simulation covers all combinators and both catalog branches. -/
theorem exec_into_elements_refines_eval {elm : ElementsRun} (h : ElementsRunWf elm)
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) →
      Simplicity.Term ElementsJet (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena ElementsJet.jetRoot elementsJetId
      tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    {witness_bits word_bits : Slice Std.U8}
    (hpay : PayloadsWf tyDenote nodes node_len.val srcIdx tgtIdx denote
      witness_bits word_bits)
    (root_idx : Std.U32) (hroot : root_idx.val < node_len.val)
    (cells : Slice Std.U8) (read_frames write_frames : Slice bit_machine.Frame)
    (call_stack : Slice bit_machine.CallStep) (max_steps : Std.U32)
    (a : (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).Sem)
    (hcells_in : CellsMatch cells 0 (Simplicity.BitMachine.encode a))
    (hcap_cells :
      Simplicity.StaticAnalysis.totalCells (denote ⟨root_idx.val, hroot⟩) ≤
        min (8 * cells.length) U32.max)
    (hcap_frames :
      Simplicity.StaticAnalysis.totalFrames (denote ⟨root_idx.val, hroot⟩) ≤
        min (min read_frames.length write_frames.length) U32.max)
    (hcap_stack :
      maxStack (denote ⟨root_idx.val, hroot⟩) ≤ min call_stack.length U32.max)
    (hfuel : execSteps (denote ⟨root_idx.val, hroot⟩) ≤ max_steps.val) :
    ∃ res cells' rf' wf' cs',
      bit_machine.exec_into_elements tys ty_len nodes roots node_len root_idx witness_bits word_bits
        cells read_frames write_frames call_stack max_steps elm =
        ok (res, cells', rf', wf', cs') ∧
      match Simplicity.eval ElementsJet.jetSem (runView elm) (denote ⟨root_idx.val, hroot⟩) a with
      | some b =>
          ∃ outFrame,
            res = core.result.Result.Ok outFrame ∧
            outFrame.start.val = (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize ∧
            outFrame.cursor.val =
              (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize +
              (tyDenote (tgtIdx ⟨root_idx.val, hroot⟩)).bitSize ∧
            outFrame.«end».val =
              (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize +
              (tyDenote (tgtIdx ⟨root_idx.val, hroot⟩)).bitSize ∧
            outFrame._pad = 0#u32 ∧
            cells'.length = cells.length ∧
            rf'.length = read_frames.length ∧
            wf'.length = write_frames.length ∧
            cs'.length = call_stack.length ∧
            CellsMatch cells' (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize
              (Simplicity.BitMachine.encode b) ∧
            (∀ q, q < (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize →
              bitAt cells' q = bitAt cells q)
      | none =>
          res = core.result.Result.Err bit_machine.ExecError.AssertFailed ∨
          res = core.result.Result.Err bit_machine.ExecError.FailNode ∨
          res = core.result.Result.Err bit_machine.ExecError.JetFailed :=
  exec_into_refines_eval (elementsJetCompatible h) hwf hpay root_idx hroot cells read_frames
    write_frames call_stack max_steps a hcells_in hcap_cells hcap_frames hcap_stack hfuel

end SimplicityCore.Verification.BitMachine
