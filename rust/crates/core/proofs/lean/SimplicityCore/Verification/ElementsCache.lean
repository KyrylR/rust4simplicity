import SimplicityCore.Verification.ElementsData
import SimplicityCore.Verification.ElementsStreams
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

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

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

end SimplicityCore.Verification.Elements
