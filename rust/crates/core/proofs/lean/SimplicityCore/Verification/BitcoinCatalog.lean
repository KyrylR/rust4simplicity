import SimplicityCore.Spec.Jets.Bitcoin
import SimplicityCore.Verification.Jets
import SimplicityCore.Verification.Analysis
import SimplicityCore.Verification.CodecNatural

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common SimplicityCore.Verification.Sha256
open SimplicityCore.Verification.Codec SimplicityCore.Verification.Jets
open SimplicityCore.Verification.Analysis
open Simplicity (Ty BitcoinJet CoreJet)
open Simplicity.Codec (BitcoinId)
open simplicity_core jets.bitcoin jets.catalog.bitcoin

namespace SimplicityCore.Verification.Bitcoin

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

abbrev bitcoinJetId {A B : Ty} (j : BitcoinJet A B) : Std.U32 :=
  UScalar.ofNat j.id (Nat.le_trans (Nat.le_of_lt j.id_lt) (by decide))

theorem core_id {A B} (j : CoreJet A B) :
    bitcoinJetId (.core j) = coreJetId j := rfl

theorem core_cutoff : UScalar.cast .U32 jets.catalog.CORE_JET_COUNT = 368#u32 := by
  apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]; unfold jets.catalog.CORE_JET_COUNT; rfl

def extDesc (i : BitcoinId) :=
  EXTENSIONS.val[i.val-368]'(by
    rw [EXTENSIONS.property]; have h : i.val < 428 := i.isLt; change i.val-368 < 60; omega)

/-- The seven extra shapes in infer::bind_shape. Lower codes are shared. -/
def shape (k : Std.U16) : Option Ty :=
  match k.val with
  | 90 => some Simplicity.Tx.outpointTy
  | 91 => some (.sum .unit Simplicity.Tx.outpointTy)
  | 92 => some (.sum .unit (.word 5))
  | 93 => some (.sum .unit (.word 6))
  | 94 => some (.sum .unit (.sum .unit (.word 8)))
  | 95 => some (.prod Simplicity.ctx8Ty (.sum .unit (.word 8)))
  | 96 => some (.prod Simplicity.ctx8Ty Simplicity.Tx.outpointTy)
  | _ => (treeAt 3 k).map jetTy

def arrow (i : BitcoinId) :=
  if h : i.val < 368 then
    let d := descAt i.val h
    (shape d.src,shape d.tgt)
  else
    let d := extDesc i
    (shape d.src,shape d.tgt)

theorem catalog_arrows (i : BitcoinId) :
    let e := BitcoinJet.entry i.val i.isLt
    arrow i = (some e.src,some e.tgt) := by
  decide +revert +kernel

theorem catalog_commitments (i : BitcoinId) :
    let e := BitcoinJet.entry i.val i.isLt
    (BITCOIN_JET_COSTS.val[i.val]'(by rw [BITCOIN_JET_COSTS.property]; exact i.isLt)).val = e.cost ∧
    toBytesList (BITCOIN_JET_CMRS.val[i.val]'(by rw [BITCOIN_JET_CMRS.property]; exact i.isLt)) =
      (Simplicity.Hash256.ofBitVec e.root).toBytes := by
  decide +revert +kernel

theorem bitcoinJetCosts_wf :
    JetCostsWf bitcoinJetId BitcoinJet.jetCost (Array.to_slice BITCOIN_JET_COSTS) := by
  intro A B j
  refine ⟨?_,(catalog_commitments ⟨j.id,j.id_lt⟩).1⟩
  change j.id < BITCOIN_JET_COSTS.val.length
  rw [BITCOIN_JET_COSTS.property]; exact j.id_lt

theorem extension_widths (i : BitcoinId) :
    368 ≤ i.val →
    let e := BitcoinJet.entry i.val i.isLt
    (extDesc i).input.val = e.src.bitSize ∧ (extDesc i).output.val = e.tgt.bitSize := by
  decide +revert +kernel

theorem extension_refines {A B} (j : BitcoinJet A B) (h : 368 ≤ j.id) :
    ∃ d, extension (bitcoinJetId j) = ok (.Ok d) ∧ d.input.val = A.bitSize ∧ d.output.val = B.bitSize := by
  let i : BitcoinId := ⟨j.id,j.id_lt⟩
  have hv : j.id < 428 := j.id_lt
  have hi : (bitcoinJetId j).val = j.id := rfl
  have bound : 368 ≤ (bitcoinJetId j).val := h
  have sub := sub32 (x := bitcoinJetId j) (y := 368#u32) bound
  have small : j.id-368 < 60 := by omega
  have idx : (UScalar.cast .Usize (u32 (j.id-368))).val = j.id-368 :=
    (U32.cast_Usize_val_eq _).trans (val32 (by omega))
  have len : EXTENSIONS.to_slice.length = 60 := by
    change EXTENSIONS.val.length = 60; rw [EXTENSIONS.property]; rfl
  have e := BitcoinJet.entry_jet j
  have hs := congrArg (fun p => p.1) e
  have ht := congrArg (fun p => p.2.1) e
  obtain ⟨x,y⟩ := extension_widths i h
  refine ⟨extDesc i,?_,x.trans (congrArg Ty.bitSize hs),y.trans (congrArg Ty.bitSize ht)⟩
  simp only [extension,lift,core_cutoff,bind_tc_ok,sub,hi,show (368#u32).val = 368 from rfl,
    slice_len_ok,UScalar.lt_equiv,Slice.len_val,len,idx,small,↓reduceIte,
    array_index_eq EXTENSIONS _ (show (UScalar.cast .Usize (u32 (j.id-368))).val < (60#usize).val
      from idx.trans_lt small)]
  rfl

theorem bitcoin_widths {A B} (j : BitcoinJet A B) :
    (∃ n, bitcoin_jet_in_bits (bitcoinJetId j) = ok (.Ok n) ∧ n.val = A.bitSize) ∧
    (∃ n, bitcoin_jet_out_bits (bitcoinJetId j) = ok (.Ok n) ∧ n.val = B.bitSize) := by
  simp only [bitcoin_jet_in_bits,bitcoin_jet_out_bits,lift,core_cutoff,bind_tc_ok]
  by_cases h : bitcoinJetId j < 368#u32
  · rw [if_pos h,if_pos h]
    cases j with
    | core op => exact ⟨⟨_,core_jet_in_bits_refines op,rfl⟩,⟨_,core_jet_out_bits_refines op,rfl⟩⟩
    | _ => exact (absurd h (by decide))
  · obtain ⟨d,ed,hi,ho⟩ := extension_refines j (Nat.le_of_not_lt h)
    simp only [if_neg h,ed,bind_tc_ok]
    exact ⟨⟨_,rfl,hi⟩,⟨_,rfl,ho⟩⟩

end SimplicityCore.Verification.Bitcoin
