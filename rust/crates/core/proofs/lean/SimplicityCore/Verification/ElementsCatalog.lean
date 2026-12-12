import SimplicityCore.Spec.Jets.Elements
import SimplicityCore.Verification.Jets
import SimplicityCore.Verification.Analysis
import SimplicityCore.Verification.CodecNatural

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common SimplicityCore.Verification.Sha256
open SimplicityCore.Verification.Codec SimplicityCore.Verification.Jets
open SimplicityCore.Verification.Analysis
open Simplicity (Ty ElementsJet CoreJet)
open Simplicity.Codec (ElementsId)
open Simplicity (ctx8Ty)
open Simplicity.Tx Simplicity.Elements
open simplicity_core jets.elements jets.catalog.elements

namespace SimplicityCore.Verification.Elements

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

abbrev elementsJetId {A B : Ty} (j : ElementsJet A B) : Std.U32 :=
  UScalar.ofNat j.id (Nat.le_trans (Nat.le_of_lt j.id_lt) (by decide))

theorem core_id {A B} (j : CoreJet A B) :
    elementsJetId (.core j) = coreJetId j := rfl

theorem core_cutoff : UScalar.cast .U32 jets.catalog.CORE_JET_COUNT = 368#u32 := by
  apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]; unfold jets.catalog.CORE_JET_COUNT; rfl

def extDesc (i : ElementsId) :=
  EXTENSIONS.val[i.val-368]'(by
    rw [EXTENSIONS.property]; have h : i.val < 471 := i.isLt; change i.val-368 < 103; omega)

/-- The additional shapes in infer::bind_shape. Lower codes are shared. -/
def shape (k : Std.U16) : Option Ty :=
  match k.val with
  | 90 => some outpointTy
  | 91 => some (opt outpointTy)
  | 92 => some (opt (.word 5))
  | 93 => some (opt (.word 6))
  | 94 => some (opt (opt (.word 8)))
  | 95 => some (.prod ctx8Ty (opt (.word 8)))
  | 96 => some (.prod ctx8Ty outpointTy)
  | 97 => some (opt (.word 0))
  | 98 => some (opt (opt (.word 0)))
  | 99 => some confTy
  | 100 => some (opt confTy)
  | 101 => some (opt (opt confTy))
  | 102 => some (opt amountTy)
  | 103 => some (opt (opt amountTy))
  | 104 => some valueTy
  | 105 => some (opt valueTy)
  | 106 => some (opt (opt datumTy))
  | 107 => some (.prod outpointTy (.word 8))
  | 108 => some (.prod ctx8Ty (.prod (opt (.word 8)) outpointTy))
  | 109 => some (.prod ctx8Ty valueTy)
  | 110 => some (.prod ctx8Ty (opt confTy))
  | _ => (treeAt 3 k).map jetTy

def arrow (i : ElementsId) :=
  if h : i.val < 368 then
    let d := descAt i.val h
    (shape d.src,shape d.tgt)
  else
    let d := extDesc i
    (shape d.src,shape d.tgt)

theorem catalog_arrows (i : ElementsId) :
    let e := ElementsJet.entry i.val i.isLt
    arrow i = (some e.src,some e.tgt) := by
  decide +revert +kernel

theorem catalog_commitments (i : ElementsId) :
    let e := ElementsJet.entry i.val i.isLt
    (ELEMENTS_JET_COSTS.val[i.val]'(by rw [ELEMENTS_JET_COSTS.property]; exact i.isLt)).val = e.cost ∧
    toBytesList (ELEMENTS_JET_CMRS.val[i.val]'(by rw [ELEMENTS_JET_CMRS.property]; exact i.isLt)) =
      (Simplicity.Hash256.ofBitVec e.root).toBytes := by
  decide +revert +kernel

theorem elementsJetCosts_wf :
    JetCostsWf elementsJetId ElementsJet.jetCost (Array.to_slice ELEMENTS_JET_COSTS) := by
  intro A B j
  refine ⟨?_,(catalog_commitments ⟨j.id,j.id_lt⟩).1⟩
  change j.id < ELEMENTS_JET_COSTS.val.length
  rw [ELEMENTS_JET_COSTS.property]; exact j.id_lt

theorem extension_widths (i : ElementsId) :
    368 ≤ i.val →
    let e := ElementsJet.entry i.val i.isLt
    (extDesc i).input.val = e.src.bitSize ∧ (extDesc i).output.val = e.tgt.bitSize := by
  decide +revert +kernel

theorem extension_refines {A B} (j : ElementsJet A B) (h : 368 ≤ j.id) :
    ∃ d, extension (elementsJetId j) = ok (.Ok d) ∧ d.input.val = A.bitSize ∧ d.output.val = B.bitSize := by
  let i : ElementsId := ⟨j.id,j.id_lt⟩
  have hv : j.id < 471 := j.id_lt
  have hi : (elementsJetId j).val = j.id := rfl
  have bound : 368 ≤ (elementsJetId j).val := h
  have sub := sub32 (x := elementsJetId j) (y := 368#u32) bound
  have small : j.id-368 < 103 := by omega
  have idx : (UScalar.cast .Usize (u32 (j.id-368))).val = j.id-368 :=
    (U32.cast_Usize_val_eq _).trans (val32 (by omega))
  have len : EXTENSIONS.to_slice.length = 103 := by
    change EXTENSIONS.val.length = 103; rw [EXTENSIONS.property]; rfl
  have e := ElementsJet.entry_jet j
  have hs := congrArg (fun p => p.1) e
  have ht := congrArg (fun p => p.2.1) e
  obtain ⟨x,y⟩ := extension_widths i h
  refine ⟨extDesc i,?_,x.trans (congrArg Ty.bitSize hs),y.trans (congrArg Ty.bitSize ht)⟩
  simp only [extension,lift,core_cutoff,bind_tc_ok,sub,hi,show (368#u32).val = 368 from rfl,
    slice_len_ok,UScalar.lt_equiv,Slice.len_val,len,idx,small,↓reduceIte,
    array_index_eq EXTENSIONS _ (show (UScalar.cast .Usize (u32 (j.id-368))).val < (103#usize).val
      from idx.trans_lt small)]
  rfl

theorem elements_widths {A B} (j : ElementsJet A B) :
    (∃ n, elements_jet_in_bits (elementsJetId j) = ok (.Ok n) ∧ n.val = A.bitSize) ∧
    (∃ n, elements_jet_out_bits (elementsJetId j) = ok (.Ok n) ∧ n.val = B.bitSize) := by
  simp only [elements_jet_in_bits,elements_jet_out_bits,lift,core_cutoff,bind_tc_ok]
  by_cases h : elementsJetId j < 368#u32
  · rw [if_pos h,if_pos h]
    cases j with
    | core op => exact ⟨⟨_,core_jet_in_bits_refines op,rfl⟩,⟨_,core_jet_out_bits_refines op,rfl⟩⟩
    | _ => exact (absurd h (by decide))
  · obtain ⟨d,ed,hi,ho⟩ := extension_refines j (Nat.le_of_not_lt h)
    simp only [if_neg h,ed,bind_tc_ok]
    exact ⟨⟨_,rfl,hi⟩,⟨_,rfl,ho⟩⟩

end SimplicityCore.Verification.Elements
