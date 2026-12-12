/- Checked network pushes bind the inferred endpoints, executable ID and
commitment to a single typed catalog entry. -/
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
open SimplicityCore.Verification.Node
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

theorem elementsTable_size : elementsTable.length = 471 := by
  change jets.catalog.elements.ELEMENTS_JET_CMRS.val.length = _
  rw [jets.catalog.elements.ELEMENTS_JET_CMRS.property]; rfl


set_option maxRecDepth 4096

variable {ys : Slice types.TyEntry} {ms : Slice Digest} {ns : Slice node.Node}
  {rs : Slice node.NodeRoots} {len used : Std.Usize} {d : Fin len.val → Ty}
  {si ti : Fin used.val → Fin len.val} {cat : Catalog}
  {terms : ∀ i, Simplicity.Term cat.J (d (si i)) (d (ti i))}

/-- Success appends the typed jet at the requested ID. Failure leaves the
original arena and its well-formedness proof intact. -/
def CheckedPush
    (_wf : WfNodeArena cat.root cat.id ys ms len.val d ns rs used.val si ti terms)
    (s t id : Std.U32) (call : RustM (core.result.Result Std.U32 node.NodeError ×
      Slice node.Node × Slice node.NodeRoots × Std.Usize)) : Prop :=
  ∃ res ns' rs' n, call = ok (res,ns',rs',n) ∧
    match res with
    | .Ok idx =>
      ∃ (hs : s.val < len.val) (ht : t.val < len.val) (j : cat.J (d ⟨_,hs⟩) (d ⟨_,ht⟩)),
        id = cat.id j ∧
        PushOk cat.root cat.id ys ms len.val d ns rs used.val si ti terms idx ns' rs' n
          { op := node.OP_JET, left := 0#u32, right := 0#u32, src_ty := s, tgt_ty := t,
            aux0 := id, aux1 := 0#u32, aux2 := 0#u32 }
          ⟨_,hs⟩ ⟨_,ht⟩ (.jet j)
    | .Err _ => PushErr cat.root cat.id ys ms len.val d ns rs used si ti terms ns' rs' n

private theorem checked_push
    (wf : WfNodeArena cat.root cat.id ys ms len.val d ns rs used.val si ti terms)
    (s t id : Std.U32) (ext : Slice jets.catalog.Extension) (cmrs : Slice Digest)
    (row : ∀ hi : id.val < cmrs.length, ∃ (A B : Ty) (j : cat.J A B),
      networkArrow ext id.val = (some A,some B) ∧ id = cat.id j ∧
      toBytesList (cmrs.val[id.val]'hi) = (cat.root.cmr j).toBytes) :
    CheckedPush wf s t id (jets.core.node_push_network_jet ys ms len ns rs used s t id ext cmrs) := by
  rcases network_push_cases ys ms len ns rs used s t id ext cmrs with
    he | ⟨hi,a,b,ea,hs,ht,he⟩
  · exact ⟨_,_,_,_,he,PushErr.of_hwf wf⟩
  obtain ⟨A,B,j,ha,hid,hcmr⟩ := row hi
  simp only [networkArrow,ea,Prod.mk.injEq] at ha
  obtain ⟨hsrc,rfl⟩ := network_type_sound wf.wf_ty ha.1 hs
  obtain ⟨htgt,rfl⟩ := network_type_sound wf.wf_ty ha.2 ht
  obtain ⟨res,_,_,_,e,post⟩ := node_push_jet_refines len used wf s t id (cmrs.val[id.val]'hi)
    (fun _ _ => j) (fun _ _ => hcmr) (fun _ _ => hid)
  refine ⟨res,_,_,_,he.trans e,?_⟩
  cases res with
  | Err _ => exact post.2
  | Ok _ => exact ⟨hsrc,htgt,j,hid,post.choose_spec.choose_spec⟩

theorem node_push_bitcoin_jet_refines (len used : Std.Usize)
    {d : Fin len.val → Ty} {si ti : Fin used.val → Fin len.val}
    {terms : ∀ i, Simplicity.Term BitcoinJet (d (si i)) (d (ti i))}
    (wf : WfNodeArena BitcoinJet.jetRoot bitcoinJetId ys ms len.val d ns rs used.val si ti terms)
    (s t id : Std.U32) :
    CheckedPush (cat := .bitcoin) wf s t id
      (jets.bitcoin.node_push_bitcoin_jet ys ms len ns rs used s t id) := by
  apply checked_push (cat := .bitcoin) wf s t id jets.catalog.bitcoin.EXTENSIONS.to_slice bitcoinTable
  intro hi
  have h : id.val < BitcoinJet.count := by rw [bitcoinTable_size] at hi; exact hi
  let e := BitcoinJet.entry id.val h
  refine ⟨e.src,e.tgt,e.jet,?_,UScalar.eq_of_val_eq (BitcoinJet.entry_id _ _).symm,?_⟩
  · have ar := Bitcoin.catalog_arrows ⟨id.val,h⟩
    unfold Bitcoin.arrow at ar
    exact ar
  · change _ = (Simplicity.Hash256.ofBitVec
      (BitcoinJet.entry (BitcoinJet.entry id.val h).jet.id _).root).toBytes
    simp only [BitcoinJet.entry_id]
    exact (Bitcoin.catalog_commitments ⟨_,h⟩).2

theorem node_push_elements_jet_refines (len used : Std.Usize)
    {d : Fin len.val → Ty} {si ti : Fin used.val → Fin len.val}
    {terms : ∀ i, Simplicity.Term ElementsJet (d (si i)) (d (ti i))}
    (wf : WfNodeArena ElementsJet.jetRoot elementsJetId ys ms len.val d ns rs used.val si ti terms)
    (s t id : Std.U32) :
    CheckedPush (cat := .elements) wf s t id
      (jets.elements.node_push_elements_jet ys ms len ns rs used s t id) := by
  apply checked_push (cat := .elements) wf s t id jets.catalog.elements.EXTENSIONS.to_slice elementsTable
  intro hi
  have h : id.val < ElementsJet.count := by rw [elementsTable_size] at hi; exact hi
  let e := ElementsJet.entry id.val h
  refine ⟨e.src,e.tgt,e.jet,?_,UScalar.eq_of_val_eq (ElementsJet.entry_id _ _).symm,?_⟩
  · have ar := Elements.catalog_arrows ⟨id.val,h⟩
    unfold Elements.arrow at ar
    exact ar
  · change _ = (Simplicity.Hash256.ofBitVec
      (ElementsJet.entry (ElementsJet.entry id.val h).jet.id _).root).toBytes
    simp only [ElementsJet.entry_id]
    exact (Elements.catalog_commitments ⟨_,h⟩).2

end SimplicityCore.Verification.Infer
