/- The empty catalog selects the checked Core push. A network catalog
supplies opaque CMRs to the generic push. Check its two inferred endpoints
against the structural arrow, independently of widths and hash equality. -/
import SimplicityCore.Verification.BitcoinCatalog
import SimplicityCore.Verification.ElementsCatalog
import SimplicityCore.Verification.InferCanonical

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common SimplicityCore.Verification.Sha256
open SimplicityCore.Verification.Jets SimplicityCore.Verification.Types
open SimplicityCore.Verification.Codec SimplicityCore.Verification.Bitcoin
open Simplicity (Ty CoreJet BitcoinJet ElementsJet)
open SimplicityCore.Verification.Elements (elementsJetId)
open simplicity_core

namespace SimplicityCore.Verification.Infer

inductive Catalog where
  | core
  | bitcoin
  | elements

def Catalog.J : Catalog → Ty → Ty → Type
  | .core => CoreJet
  | .bitcoin => BitcoinJet
  | .elements => ElementsJet

def Catalog.root : (cat : Catalog) → Simplicity.Merkle.JetRoot cat.J
  | .core => CoreJet.jetRoot
  | .bitcoin => BitcoinJet.jetRoot
  | .elements => ElementsJet.jetRoot

def Catalog.id : (cat : Catalog) → ∀ {A B}, cat.J A B → Std.U32
  | .core => coreJetId
  | .bitcoin => bitcoinJetId
  | .elements => elementsJetId

abbrev bitcoinTable := Array.to_slice jets.catalog.bitcoin.BITCOIN_JET_CMRS
abbrev elementsTable := Array.to_slice jets.catalog.elements.ELEMENTS_JET_CMRS

def Catalog.table (cat : Catalog) (network : Slice Digest) : Prop :=
  match cat with
  | .core => core.slice.Slice.is_empty network = ok true
  | .bitcoin => network = bitcoinTable
  | .elements => network = elementsTable

theorem bitcoinTable_size : bitcoinTable.length = 428 := by
  change jets.catalog.bitcoin.BITCOIN_JET_CMRS.val.length = _
  rw [jets.catalog.bitcoin.BITCOIN_JET_CMRS.property]; rfl

theorem bitcoinTable_live : core.slice.Slice.is_empty bitcoinTable = ok false := by
  simp only [core.slice.Slice.is_empty,slice_len_ok,bind_tc_ok,
    UScalar.eq_equiv,Slice.len_val,bitcoinTable_size]
  rfl

theorem elementsTable_size : elementsTable.length = 471 := by
  change jets.catalog.elements.ELEMENTS_JET_CMRS.val.length = _
  rw [jets.catalog.elements.ELEMENTS_JET_CMRS.property]; rfl

theorem elementsTable_live : core.slice.Slice.is_empty elementsTable = ok false := by
  simp only [core.slice.Slice.is_empty,slice_len_ok,bind_tc_ok,
    UScalar.eq_equiv,Slice.len_val,elementsTable_size]
  rfl

def hasType (ys : Slice types.TyEntry) : Ty → Nat → Bool
  | .unit, i => ys.val[i]?.any fun e => e.tag == types.TY_UNIT
  | .sum a b, i => ys.val[i]?.any fun e =>
      e.tag == types.TY_SUM && hasType ys a e.left.val && hasType ys b e.right.val
  | .prod a b, i => ys.val[i]?.any fun e =>
      e.tag == types.TY_PROD && hasType ys a e.left.val && hasType ys b e.right.val

theorem hasType_sound {ys ms n} {τ : Fin n → Ty} (h : WfTyArena ys ms n τ)
    (a : Ty) (i : Fin n) (he : hasType ys a i.val = true) : τ i = a := by
  induction a generalizing i <;>
    simp only [hasType,List.getElem?_eq_getElem (i.isLt.trans_le h.len_le_tys),Option.any_some,
      Bool.and_eq_true,beq_iff_eq] at he
  · rcases (h.entry_wf i).2.2.2 with ⟨_,e⟩ | ⟨_,_,t,_⟩ | ⟨_,_,t,_⟩
    · exact e
    · exact absurd (he.symm.trans t) ty_unit_ne_sum
    · exact absurd (he.symm.trans t) ty_unit_ne_prod
  · rename_i a b ia ib
    obtain ⟨_,_,e⟩ := wfTy_sum_of_tag h i he.1.1
    rw [e,ia _ he.1.2,ib _ he.2]
  · rename_i a b ia ib
    obtain ⟨_,_,e⟩ := wfTy_prod_of_tag h i he.1.1
    rw [e,ia _ he.1.2,ib _ he.2]

def checkArrow (ys : Slice types.TyEntry) (id s t : Std.U32) : Bool :=
  if hi : id.val < BitcoinJet.count then
    let e := BitcoinJet.entry id.val hi
    hasType ys e.src s.val && hasType ys e.tgt t.val
  else false

def checkElementsArrow (ys : Slice types.TyEntry) (id s t : Std.U32) : Bool :=
  if hi : id.val < ElementsJet.count then
    let e := ElementsJet.entry id.val hi
    hasType ys e.src s.val && hasType ys e.tgt t.val
  else false

def Catalog.accepts (cat : Catalog) (ys : Slice types.TyEntry) (n : codec.WireNode)
    (s t : Std.U32) : Prop :=
  match cat with
  | .core => True
  | .bitcoin => n.tag = codec.JET → checkArrow ys n.left s t = true
  | .elements => n.tag = codec.JET → checkElementsArrow ys n.left s t = true

/-- Finite check on the returned wire, variable marks and type entries.
No constraints on unused scratch, intermediate unifiers or execution. -/
def ArrowChecks (cat : Catalog) (wire : Wire) (count : Nat) (vs : Slice infer.Var)
    (ys : Slice types.TyEntry) : Prop :=
  ∀ i (hi : i < wire.length), i < count → ∀ src tgt a b,
    infer.src (u32 i) = ok src → infer.tgt (u32 i) = ok tgt →
    infer.get vs src = ok a → infer.get vs tgt = ok b →
    cat.accepts ys wire.val[i] a.mark b.mark

theorem core_checks {wire count vs ys} : ArrowChecks .core wire count vs ys := by
  unfold ArrowChecks; intros; exact trivial

theorem checked_jet {ys ms n} {τ : Fin n → Ty} (h : WfTyArena ys ms n τ)
    {id s t : Std.U32} (hc : checkArrow ys id s t = true) :
    ∃ (hi : id.val < bitcoinTable.length)
      (j : ∀ (hs : s.val < n) (ht : t.val < n), BitcoinJet (τ ⟨_,hs⟩) (τ ⟨_,ht⟩)),
      (∀ hs ht, toBytesList (bitcoinTable.val[id.val]'hi) =
        (BitcoinJet.jetRoot.cmr (j hs ht)).toBytes) ∧
      ∀ hs ht, id = bitcoinJetId (j hs ht) := by
  unfold checkArrow at hc
  split at hc
  · rename_i hi
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    let e := BitcoinJet.entry id.val hi
    have cmr : toBytesList (bitcoinTable.val[id.val]'(by change id.val < bitcoinTable.length; rw [bitcoinTable_size]; exact hi)) =
        (BitcoinJet.jetRoot.cmr e.jet).toBytes := by
      change _ = (Simplicity.Hash256.ofBitVec
        (BitcoinJet.entry (BitcoinJet.entry id.val hi).jet.id _).root).toBytes
      simp only [BitcoinJet.entry_id]
      exact (catalog_commitments ⟨_,hi⟩).2
    have hid : id = bitcoinJetId e.jet := UScalar.eq_of_val_eq (BitcoinJet.entry_id _ _).symm
    have pack (A B : Ty) (ha : A = e.src) (hb : B = e.tgt) :
        ∃ j : BitcoinJet A B, BitcoinJet.jetRoot.cmr j = BitcoinJet.jetRoot.cmr e.jet ∧
          id = bitcoinJetId j := by
      subst A B; exact ⟨e.jet,rfl,hid⟩
    have jets (hs : s.val < n) (ht : t.val < n) :=
      pack _ _ (hasType_sound h e.src ⟨_,hs⟩ ha) (hasType_sound h e.tgt ⟨_,ht⟩ hb)
    refine ⟨by rw [bitcoinTable_size]; exact hi,fun hs ht => (jets hs ht).choose,?_,?_⟩
    · intro hs ht; rw [(jets hs ht).choose_spec.1]; exact cmr
    · exact fun hs ht => (jets hs ht).choose_spec.2
  · contradiction

theorem checked_elements_jet {ys ms n} {τ : Fin n → Ty} (h : WfTyArena ys ms n τ)
    {id s t : Std.U32} (hc : checkElementsArrow ys id s t = true) :
    ∃ (hi : id.val < elementsTable.length)
      (j : ∀ (hs : s.val < n) (ht : t.val < n), ElementsJet (τ ⟨_,hs⟩) (τ ⟨_,ht⟩)),
      (∀ hs ht, toBytesList (elementsTable.val[id.val]'hi) =
        (ElementsJet.jetRoot.cmr (j hs ht)).toBytes) ∧
      ∀ hs ht, id = elementsJetId (j hs ht) := by
  unfold checkElementsArrow at hc
  split at hc
  · rename_i hi
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    let e := ElementsJet.entry id.val hi
    have cmr : toBytesList (elementsTable.val[id.val]'(by change id.val < elementsTable.length; rw [elementsTable_size]; exact hi)) =
        (ElementsJet.jetRoot.cmr e.jet).toBytes := by
      change _ = (Simplicity.Hash256.ofBitVec
        (ElementsJet.entry (ElementsJet.entry id.val hi).jet.id _).root).toBytes
      simp only [ElementsJet.entry_id]
      exact (Elements.catalog_commitments ⟨_,hi⟩).2
    have hid : id = elementsJetId e.jet := UScalar.eq_of_val_eq (ElementsJet.entry_id _ _).symm
    have pack (A B : Ty) (ha : A = e.src) (hb : B = e.tgt) :
        ∃ j : ElementsJet A B, ElementsJet.jetRoot.cmr j = ElementsJet.jetRoot.cmr e.jet ∧
          id = elementsJetId j := by
      subst A B; exact ⟨e.jet,rfl,hid⟩
    have jets (hs : s.val < n) (ht : t.val < n) :=
      pack _ _ (hasType_sound h e.src ⟨_,hs⟩ ha) (hasType_sound h e.tgt ⟨_,ht⟩ hb)
    refine ⟨by rw [elementsTable_size]; exact hi,fun hs ht => (jets hs ht).choose,?_,?_⟩
    · intro hs ht; rw [(jets hs ht).choose_spec.1]; exact cmr
    · exact fun hs ht => (jets hs ht).choose_spec.2
  · contradiction

end SimplicityCore.Verification.Infer
