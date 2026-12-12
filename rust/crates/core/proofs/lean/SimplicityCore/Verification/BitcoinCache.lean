/- The six input streams and the two output streams each traverse their rows
once. The invariant relates each stream to the corresponding byte projection. -/
import SimplicityCore.Spec.Jets.Bitcoin
import SimplicityCore.Verification.JetsTx

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common SimplicityCore.Verification.Sha256
open SimplicityCore.Verification.Merkle SimplicityCore.Verification.Tx
open Simplicity (BitcoinInput BitcoinOutput ctx8Init ctx8Finalize)
open Simplicity.Tx Simplicity.Bitcoin
open simplicity_core jets.bitcoin jets.ctx8

namespace SimplicityCore.Verification.Bitcoin

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

def input (x : BitcoinInputView) : BitcoinInput := ⟨baseInput x.base,x.value.bv⟩
def output (x : BitcoinOutputView) : BitcoinOutput := ⟨x.value.bv,bytesToHash256 x.script_hash⟩
def transaction (x : BitcoinTxView) : Simplicity.BitcoinTx :=
  ⟨header x.header,x.inputs.val.map input,x.outputs.val.map output⟩

def cacheView (x : BitcoinCache) : Simplicity.BitcoinCache :=
  ⟨transaction x.tx,bytesToHash256 x.input_outpoints_hash,bytesToHash256 x.input_sequences_hash,
    bytesToHash256 x.input_annexes_hash,bytesToHash256 x.input_script_sigs_hash,
    bytesToHash256 x.input_scripts_hash,bytesToHash256 x.input_values_hash,
    bytesToHash256 x.inputs_hash,bytesToHash256 x.input_utxos_hash,
    bytesToHash256 x.output_scripts_hash,bytesToHash256 x.output_values_hash,
    bytesToHash256 x.outputs_hash,bytesToHash256 x.tx_hash,
    x.total_input_value.bv,x.total_output_value.bv,x.fee.bv,x.tx_is_final⟩

def runView (r : BitcoinRun) : Simplicity.BitcoinRun :=
  ⟨cacheView r.cache,tapView r.tap,tapCache r.tap_cache,r.ix.bv,bytesToHash256 r.sig_all_hash⟩

def PreparedBitcoinWf (c : BitcoinCache) := cacheView c = prepareCache (transaction c.tx)

structure BitcoinRunWf (r : BitcoinRun) : Prop where
  prepared : PreparedBitcoinWf r.cache
  valid : valid (transaction r.cache.tx) (tapView r.tap) r.ix.bv
  computed : runView r = run (cacheView r.cache) (tapView r.tap) r.ix.bv

private def InputsRep (xs : List BitcoinInput) (a b c d e f : Sha256Ctx8) (n : Std.U64) (z : Bool) :=
  Rep (ctx8AppendBytes ctx8Init (xs.flatMap fun i => outpointBytes i.base.prevTxid i.base.vout)) a ∧
  Rep (ctx8AppendBytes ctx8Init (xs.flatMap fun i => Simplicity.Hash256.wordToBytes i.base.sequence)) b ∧
  Rep (ctx8AppendBytes ctx8Init (xs.flatMap fun i => optBytes i.base.annex)) c ∧
  Rep (ctx8AppendBytes ctx8Init (xs.flatMap fun i => i.base.scriptSigHash.toBytes)) d ∧
  Rep (ctx8AppendBytes ctx8Init (xs.flatMap fun i => i.base.spentScriptHash.toBytes)) e ∧
  Rep (ctx8AppendBytes ctx8Init (xs.flatMap fun i => Simplicity.SHA256.u64ToBeBytes i.value)) f ∧
  n.bv = xs.foldl (fun acc i => acc+i.value) (0 : BitVec 64) ∧ z = xs.all (·.base.sequence == 0xffffffff)

private theorem final_step (x : Std.U32) (z : Bool) :
    (if x != core.num.U32.MAX then ok false else ok z) =
      ok (z && x.bv == 0xffffffff) := by
  have eq : (x == core.num.U32.MAX) = (x.bv == 0xffffffff) := by rfl
  rw [bne_eq,eq]; cases x.bv == 0xffffffff <;> cases z <;> rfl

private theorem input_loop (rows : Slice BitcoinInputView) {init} (hi : Rep ctx8Init init) :
    hash_inputs_loop rows init init init init init init 0#u64 true 0#usize
    ⦃ fun (a,b,c,d,e,f,n,z) => InputsRep (rows.val.map input) a b c d e f n z ⦄ := by
  unfold hash_inputs_loop
  apply loop.spec_decr_nat (measure := fun (_,_,_,_,_,_,_,_,i) => rows.length-i.val)
    (inv := fun (a,b,c,d,e,f,n,z,i) => InputsRep ((rows.val.take i.val).map input) a b c d e f n z)
  · rintro ⟨a,b,c,d,e,f,n,z,i⟩ h
    dsimp only at h
    simp only [hash_inputs_loop.body,slice_len_ok,bind_tc_ok,UScalar.lt_equiv,Slice.len_val]
    split
    · rename_i lt
      obtain ⟨ha,hb,hc,hd,he,hf,hn,hz⟩ := h
      obtain ⟨j,ej,vj⟩ := usize_succ_of_index rows i lt
      obtain ⟨x,ex,hx⟩ := to_be_bytes_bv rows.val[i.val].base.sequence
      obtain ⟨y,ey,hy⟩ := u64_to_be_bytes_bv rows.val[i.val].value
      simp only [slice_index_usize_ok rows i lt,lift,bind_tc_ok,ex,ey,ej,u64_wrap_add,final_step]
      apply WP.spec_bind (append_outpoint_refines ha _ _); intro _ h1
      apply WP.spec_bind (append_array hb _); intro _ h2
      apply WP.spec_bind (append_opt_refines hc _); intro _ h3
      apply WP.spec_bind (append_hash hd _); intro _ h4
      apply WP.spec_bind (append_hash he _); intro _ h5
      apply WP.spec_bind (append_array hf _); intro _ h6
      rw [hx] at h2; rw [hy] at h6
      simp only [WP.spec_ok,InputsRep,vj,List.take_succ_eq_append_getElem lt,List.map_append,
        List.map_singleton,List.flatMap_append,List.flatMap_singleton,append_bytes,List.foldl_append,
        List.foldl_cons,List.foldl_nil,List.all_append,List.all_cons,List.all_nil,Bool.and_true,hn,hz]
      exact ⟨⟨h1,h2,h3,h4,h5,h6,rfl,rfl⟩,by omega⟩
    · rename_i lt
      rw [List.take_of_length_le (Nat.le_of_not_lt lt)] at h
      exact (WP.spec_ok _).mpr h
  · exact ⟨hi,hi,hi,hi,hi,hi,rfl,rfl⟩

private def OutputsRep (xs : List BitcoinOutput) (a b : Sha256Ctx8) (n : Std.U64) :=
  Rep (ctx8AppendBytes ctx8Init (xs.flatMap fun o => o.scriptHash.toBytes)) a ∧
  Rep (ctx8AppendBytes ctx8Init (xs.flatMap fun o => Simplicity.SHA256.u64ToBeBytes o.value)) b ∧
  n.bv = xs.foldl (fun acc o => acc+o.value) (0 : BitVec 64)

private theorem output_loop (rows : Slice BitcoinOutputView) {init} (hi : Rep ctx8Init init) :
    hash_outputs_loop rows init init 0#u64 0#usize
      ⦃ fun (a,b,n) => OutputsRep (rows.val.map output) a b n ⦄ := by
  unfold hash_outputs_loop
  apply loop.spec_decr_nat (measure := fun (_,_,_,i) => rows.length-i.val)
    (inv := fun (a,b,n,i) => OutputsRep ((rows.val.take i.val).map output) a b n)
  · rintro ⟨a,b,n,i⟩ h
    dsimp only at h
    simp only [hash_outputs_loop.body,slice_len_ok,bind_tc_ok,UScalar.lt_equiv,Slice.len_val]
    split
    · rename_i lt
      obtain ⟨ha,hb,hn⟩ := h
      obtain ⟨j,ej,vj⟩ := usize_succ_of_index rows i lt
      obtain ⟨y,ey,hy⟩ := u64_to_be_bytes_bv rows.val[i.val].value
      simp only [slice_index_usize_ok rows i lt,lift,bind_tc_ok,ey,ej,u64_wrap_add]
      apply WP.spec_bind (append_hash ha _); intro _ h1
      apply WP.spec_bind (append_array hb _); intro _ h2
      rw [hy] at h2
      simp only [WP.spec_ok,OutputsRep,vj,List.take_succ_eq_append_getElem lt,List.map_append,
        List.map_singleton,List.flatMap_append,List.flatMap_singleton,append_bytes,List.foldl_append,
        List.foldl_cons,List.foldl_nil,hn]
      exact ⟨⟨h1,h2,rfl⟩,by omega⟩
    · rename_i lt
      rw [List.take_of_length_le (Nat.le_of_not_lt lt)] at h
      exact (WP.spec_ok _).mpr h
  · exact ⟨hi,hi,rfl⟩

theorem prepare_bitcoin_cache_refines (tx : BitcoinTxView) :
    prepare_bitcoin_cache tx ⦃ fun c => c.tx = tx ∧ PreparedBitcoinWf c ⦄ := by
  obtain ⟨init,start,hi⟩ := WP.spec_imp_exists stream_refines
  obtain ⟨⟨a,b,c,d,e,f,n,z⟩,ein,ha,hb,hc,hd,he,hf,hn,hz⟩ := WP.spec_imp_exists (input_loop tx.inputs hi)
  obtain ⟨⟨g,j,m⟩,eout,hg,hj,hm⟩ := WP.spec_imp_exists (output_loop tx.outputs hi)
  obtain ⟨_,e1,h1⟩ := WP.spec_imp_exists (finish_refines ha)
  obtain ⟨_,e2,h2⟩ := WP.spec_imp_exists (finish_refines hb)
  obtain ⟨_,e3,h3⟩ := WP.spec_imp_exists (finish_refines hc)
  obtain ⟨_,e4,h4⟩ := WP.spec_imp_exists (finish_refines hd)
  obtain ⟨_,e5,h5⟩ := WP.spec_imp_exists (finish_refines he)
  obtain ⟨_,e6,h6⟩ := WP.spec_imp_exists (finish_refines hf)
  obtain ⟨_,e7,h7⟩ := WP.spec_imp_exists (finish_refines hg)
  obtain ⟨_,e8,h8⟩ := WP.spec_imp_exists (finish_refines hj)
  obtain ⟨_,ev,hv⟩ := to_be_bytes_bv tx.header.version
  obtain ⟨_,el,hl⟩ := to_be_bytes_bv tx.header.lock_time
  simp only [prepare_bitcoin_cache,hash_inputs,hash_outputs,start,ein,eout,bind_tc_ok,
    uncurry,e1,e2,e3,e4,e5,e6,e7,e8,lift,ev,el,u64_wrap_sub]
  apply WP.spec_bind (triple_refines _ _ _); intro _ ins
  apply WP.spec_bind (pair_refines _ _); intro _ utxos
  apply WP.spec_bind (pair_refines _ _); intro _ outs
  apply WP.spec_bind (append_array hi _); intro _ p1
  apply WP.spec_bind (append_array p1 _); intro _ p2
  apply WP.spec_bind (append_hash p2 _); intro _ p3
  apply WP.spec_bind (append_hash p3 _); intro _ p4
  apply WP.spec_bind (append_hash p4 _); intro _ p5
  apply WP.spec_bind (finish_refines p5); intro _ htx
  simp only [WP.spec_ok,PreparedBitcoinWf,cacheView,prepareCache,transaction,txHash,header,
    hashRows,append_bytes,htx,hv,hl,ins,utxos,outs,h1,h2,h3,h4,h5,h6,h7,h8,hn,hz,hm,and_self]

theorem input_hash_refines (b : jets.tx.BaseInputView) :
    input_hash b ⦃ fun a => bytesToHash256 a = inputHash (baseInput b) ⦄ := by
  obtain ⟨_,ex,hx⟩ := to_be_bytes_bv b.sequence
  simp only [input_hash,lift,bind_tc_ok,ex,inputHash,baseInput,append_bytes,← hx]
  apply WP.spec_bind stream_refines; intro _ h
  apply WP.spec_bind (append_outpoint_refines h _ _); intro _ h1
  apply WP.spec_bind (append_array h1 _); intro _ h2
  apply WP.spec_bind (append_opt_refines h2 _); intro _ h3
  exact finish_refines h3

theorem output_hash_refines (v : Std.U64) (s : Hash) :
    output_hash v s ⦃ fun a => bytesToHash256 a = outputHash v.bv (bytesToHash256 s) ⦄ := by
  obtain ⟨_,ex,hx⟩ := u64_to_be_bytes_bv v
  simp only [output_hash,lift,bind_tc_ok,ex,outputHash,append_bytes,← hx]
  apply WP.spec_bind stream_refines; intro _ h
  apply WP.spec_bind (append_array h _); intro _ h1
  apply WP.spec_bind (append_hash h1 _); intro _ h2
  exact finish_refines h2

theorem leaf_tag : toHash256 TAPLEAF_MIDSTATE = leafTag := by decide +kernel
theorem branch_tag : toHash256 TAPBRANCH_MIDSTATE = branchTag := by decide +kernel
theorem tweak_tag : toHash256 TAPTWEAK_MIDSTATE = tweakTag := by decide +kernel

private theorem same_input_refines (a b : BitcoinInputView) :
    same_input a b ⦃ fun z => z = true ↔ a = b ⦄ := by
  obtain ⟨_,e1,_,p⟩ := WP.spec_imp_exists (compare_refines a.base.prev_txid b.base.prev_txid)
  obtain ⟨_,e2,_,q⟩ := WP.spec_imp_exists (compare_refines a.base.script_sig_hash b.base.script_sig_hash)
  obtain ⟨_,e3,_,r⟩ := WP.spec_imp_exists (compare_refines a.base.spent_script_hash b.base.spent_script_hash)
  obtain ⟨_,e4,_,s⟩ := WP.spec_imp_exists (compare_refines a.base.annex_hash.digest b.base.annex_hash.digest)
  simp only [same_input,e1,e2,e3,e4,bind_tc_ok,p,q,r]
  split_ifs <;> simp only [WP.spec_ok,decide_eq_true_eq,s]
  · rcases a with ⟨⟨_,_,_,_,⟨_,_⟩,_⟩,_⟩
    rcases b with ⟨⟨_,_,_,_,⟨_,_⟩,_⟩,_⟩
    simp_all only [BitcoinInputView.mk.injEq,jets.tx.BaseInputView.mk.injEq,
      jets.tx.OptHash.mk.injEq,true_and,and_true]
  all_goals exact ⟨by simp,fun e => by subst b; first | contradiction | simp_all only [not_true_eq_false]⟩

private theorem rows_eq {α : Type} {a b : Slice α} (len : a.length = b.length)
    (body : Std.Usize → RustM (ControlFlow Std.Usize Bool))
    (step : ∀ i : Std.Usize, ∀ (ha : i.val < a.length) (hb : i.val < b.length),
      body i ⦃ fun res => match res with
      | .done z => z = false ∧ a.val[i.val] ≠ b.val[i.val]
      | .cont j => j.val = i.val+1 ∧ a.val[i.val] = b.val[i.val] ⦄)
    (stop : ∀ i : Std.Usize, a.length ≤ i.val → body i = ok (.done true)) :
    loop body 0#usize ⦃ fun z => z = true ↔ a = b ⦄ := by
  apply loop.spec_decr_nat (measure := fun i => a.length-i.val)
    (inv := fun i => a.val.take i.val = b.val.take i.val)
  · intro i eq
    by_cases ha : i.val < a.length
    · have hb := ha.trans_eq len
      obtain ⟨res,er,h⟩ := WP.spec_imp_exists (step i ha hb)
      rw [er,WP.spec_ok]
      cases res with
      | done z =>
        obtain ⟨rfl,ne⟩ := h
        exact ⟨by simp,fun e => by subst b; contradiction⟩
      | cont j =>
        obtain ⟨vj,hj⟩ := h
        simp only [vj,List.take_succ_eq_append_getElem ha,List.take_succ_eq_append_getElem hb,
          eq,hj,true_and]
        omega
    · rw [stop _ (Nat.le_of_not_gt ha),WP.spec_ok]
      rw [List.take_of_length_le (Nat.le_of_not_gt ha),
        List.take_of_length_le (show b.val.length ≤ i.val from len.symm.trans_le (Nat.le_of_not_gt ha))] at eq
      exact ⟨fun _ => Subtype.ext eq,fun _ => rfl⟩
  · rfl

private theorem same_inputs_refines (a b : Slice BitcoinInputView) :
    same_inputs a b ⦃ fun z => z = true ↔ a = b ⦄ := by
  simp only [same_inputs,slice_len_ok,bind_tc_ok,bne_iff_ne]
  split
  · rename_i h; exact (WP.spec_ok _).mpr ⟨by simp,fun e => by subst b; contradiction⟩
  rename_i h
  have len : a.length = b.length := by simpa using congrArg UScalar.val (not_not.mp h)
  apply rows_eq len (same_inputs_loop.body a b)
  · intro i ha hb
    obtain ⟨j,ej,vj⟩ := usize_succ_of_index a i ha
    simp only [same_inputs_loop.body,slice_len_ok,bind_tc_ok,UScalar.lt_equiv,Slice.len_val,
      ha,ge_iff_le,UScalar.le_equiv,not_le.mpr hb,↓reduceIte,
      slice_index_usize_ok a i ha,slice_index_usize_ok b i hb,ej]
    apply WP.spec_bind (same_input_refines _ _); intro z eq
    split <;> rename_i h
    · exact (WP.spec_ok _).mpr ⟨vj,eq.mp h⟩
    · exact (WP.spec_ok _).mpr ⟨rfl,mt eq.mpr h⟩
  · intro i hi
    simp only [same_inputs_loop.body,slice_len_ok,bind_tc_ok,UScalar.lt_equiv,Slice.len_val,
      not_lt.mpr hi,↓reduceIte]

private theorem same_outputs_refines (a b : Slice BitcoinOutputView) :
    same_outputs a b ⦃ fun z => z = true ↔ a = b ⦄ := by
  simp only [same_outputs,slice_len_ok,bind_tc_ok,bne_iff_ne]
  split
  · rename_i h; exact (WP.spec_ok _).mpr ⟨by simp,fun e => by subst b; contradiction⟩
  rename_i h
  have len : a.length = b.length := by simpa using congrArg UScalar.val (not_not.mp h)
  apply rows_eq len (same_outputs_loop.body a b)
  · intro i ha hb
    obtain ⟨j,ej,vj⟩ := usize_succ_of_index a i ha
    simp only [same_outputs_loop.body,slice_len_ok,bind_tc_ok,UScalar.lt_equiv,Slice.len_val,
      ha,ge_iff_le,UScalar.le_equiv,not_le.mpr hb,↓reduceIte,
      slice_index_usize_ok a i ha,slice_index_usize_ok b i hb,ej,bne_iff_ne]
    split
    · rename_i ne; exact (WP.spec_ok _).mpr ⟨rfl,fun e => ne (congrArg BitcoinOutputView.value e)⟩
    rename_i v
    apply WP.spec_bind (compare_refines _ _); rintro z ⟨_,eq⟩
    split
    · rename_i ne
      exact (WP.spec_ok _).mpr ⟨rfl,fun e => ne (eq.mpr (congrArg BitcoinOutputView.script_hash e))⟩
    · rename_i m
      have k := eq.mp (not_not.mp m)
      have t := not_not.mp v
      exact (WP.spec_ok _).mpr ⟨vj,by
        generalize a.val[i.val] = x, b.val[i.val] = y at k t ⊢
        cases x; cases y; congr⟩
  · intro i hi
    simp only [same_outputs_loop.body,slice_len_ok,bind_tc_ok,UScalar.lt_equiv,Slice.len_val,
      not_lt.mpr hi,↓reduceIte]

def RunResult (t : BitcoinTxView) (c : BitcoinCache) (tap : jets.tx.TapView) (ix : Std.U32) :
    core.result.Result BitcoinRun jets.JetError → Prop
  | .Err err => err = .Failed ∧ ¬ (t = c.tx ∧ valid (transaction t) (tapView tap) ix.bv)
  | .Ok r => t = c.tx ∧ r.cache = c ∧ r.tap = tap ∧ r.ix = ix ∧ BitcoinRunWf r

theorem cache_run_refines {c : BitcoinCache} (hc : PreparedBitcoinWf c)
    (t : jets.tx.TapView) (ix : Std.U32) :
    BitcoinCache.run c t ix ⦃ RunResult c.tx c t ix ⦄ := by
  have mx : core.num.U32.MAX.val = 4294967295 := by rfl
  simp only [BitcoinCache.run,lift,slice_len_ok,bind_tc_ok,ge_iff_le,gt_iff_lt,
    UScalar.lt_equiv,UScalar.le_equiv,U32.cast_Usize_val_eq,Slice.len_val,Slice.length,mx,
    show (128#usize).val = 128 from rfl]
  repeat' first
    | (split; · exact (WP.spec_ok _).mpr ⟨rfl,by
        simp only [valid,transaction,tapView,List.length_map,UScalar.bv_toNat]; omega⟩)
  apply WP.spec_bind (compute_tap_cache_refines _ _); intro tc ht
  rw [leaf_tag] at ht
  apply WP.spec_bind stream_refines; intro _ hi
  apply WP.spec_bind (append_hash hi _); intro _ h1
  apply WP.spec_bind (append_hash h1 _); intro _ h2
  obtain ⟨b,eb,hb⟩ := to_be_bytes_bv ix
  rw [eb,bind_tc_ok]
  apply WP.spec_bind (append_array h2 b); intro _ h3
  apply WP.spec_bind (finish_refines h3); intro _ h4
  apply (WP.spec_ok _).mpr
  refine ⟨rfl,rfl,rfl,rfl,hc,?_,?_⟩
  · simp only [valid,transaction,tapView,List.length_map,UScalar.bv_toNat]; omega
  · simp only [runView,run,h4,← ht,sigAllHash,append_bytes,hb,cacheView,tapCache]

/-- The comparison includes the inactive digest of an absent annex. -/
theorem prepare_bitcoin_run_refines (t : BitcoinTxView) {c : BitcoinCache} (hc : PreparedBitcoinWf c)
    (tap : jets.tx.TapView) (ix : Std.U32) :
    prepare_bitcoin_run t c tap ix ⦃ RunResult t c tap ix ⦄ := by
  simp only [prepare_bitcoin_run,bne_iff_ne]
  split
  · rename_i e; exact (WP.spec_ok _).mpr ⟨rfl,fun h => e (congrArg (·.header.version) h.1)⟩
  rename_i ver
  split
  · rename_i e; exact (WP.spec_ok _).mpr ⟨rfl,fun h => e (congrArg (·.header.lock_time) h.1)⟩
  rename_i lock
  apply WP.spec_bind (compare_refines _ _); rintro z ⟨_,ez⟩
  split
  · rename_i e; exact (WP.spec_ok _).mpr ⟨rfl,fun h => e (ez.mpr (congrArg (·.header.txid) h.1))⟩
  rename_i hh
  apply WP.spec_bind (same_inputs_refines _ _); intro _ hi
  split
  case isFalse =>
    rename_i e; exact (WP.spec_ok _).mpr ⟨rfl,fun h => e (hi.mpr (congrArg (·.inputs) h.1))⟩
  rename_i ei
  apply WP.spec_bind (same_outputs_refines _ _); intro _ ho
  split
  case isFalse =>
    rename_i e; exact (WP.spec_ok _).mpr ⟨rfl,fun h => e (ho.mpr (congrArg (·.outputs) h.1))⟩
  rename_i eo
  have eq : t = c.tx := by
    have a := not_not.mp ver
    have b := not_not.mp lock
    have d := ez.mp (not_not.mp hh)
    show BitcoinTxView.mk (jets.tx.HeaderView.mk t.header.version t.header.lock_time t.header.txid)
      t.inputs t.outputs = c.tx
    rw [a,b,d,hi.mp ei,ho.mp eo]
  rw [eq]; exact cache_run_refines hc tap ix

end SimplicityCore.Verification.Bitcoin
