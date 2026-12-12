/- The network catalogs extend the Core shape language with four bounded
levels of sums and products. Interpret the extracted branches directly. -/
import SimplicityCore.Spec.Jets.Bitcoin
import SimplicityCore.Spec.Jets.Elements
import SimplicityCore.Verification.Jets
import SimplicityCore.Verification.Codec
import SimplicityCore.Verification.Analysis
import SimplicityCore.Verification.CodecWord

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common SimplicityCore.Verification.Sha256
open SimplicityCore.Verification.Node SimplicityCore.Verification.Types
open SimplicityCore.Verification.Codec
open Simplicity (Ty)
open simplicity_core

namespace SimplicityCore.Verification.Jets

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def networkTree : Nat → Std.U16 → Option JetType
  | 0, k => treeAt 3 k
  | n+1, k =>
    match jets.core.network_branch k with
    | .ok (.Some (s,a,b)) =>
      (networkTree n a).bind fun l => (networkTree n b).map (.Branch s l)
    | _ => treeAt 3 k

def networkKeys (ext : Slice jets.catalog.Extension) (i : Nat) : Option (Std.U16 × Std.U16) :=
  if h : i < 368 then
    let d := descAt i h
    some (d.src,d.tgt)
  else if h : i-368 < ext.length then
    let d := ext.val[i-368]
    some (d.src,d.tgt)
  else none

def networkArrow (ext : Slice jets.catalog.Extension) (i : Nat) :=
  match networkKeys ext i with
  | some (s,t) => ((networkTree 4 s).map jetTy, (networkTree 4 t).map jetTy)
  | none => (none, none)

theorem network_arrow_eq (ext : Slice jets.catalog.Extension) (i : Std.Usize) :
    jets.core.network_arrow ext i = ok (networkKeys ext i.val) := by
  have count : jets.catalog.CORE_JET_COUNT.val = 368 := by
    unfold jets.catalog.CORE_JET_COUNT; rfl
  simp only [jets.core.network_arrow,UScalar.lt_equiv,count,networkKeys]
  by_cases hi : i.val < 368
  · simp only [hi,↓reduceIte,↓reduceDIte,array_index_eq jets.catalog.DESCS i hi,bind_tc_ok,descAt]
  · obtain ⟨j,ej,vj,_⟩ := WP.spec_imp_exists (UScalar.sub_bv_spec (x := i)
      (y := jets.catalog.CORE_JET_COUNT) (by rw [count]; omega))
    rw [count] at vj
    simp only [hi,↓reduceIte,ej,bind_tc_ok,slice_len_ok,ge_iff_le,UScalar.le_equiv,Slice.len_val,vj]
    by_cases h : i.val-368 < ext.length
    · simp only [if_neg (Nat.not_le_of_lt h),h,↓reduceDIte,slice_index_eq ext vj h,bind_tc_ok]
    · simp only [if_pos (Nat.le_of_not_lt h),h,↓reduceDIte]

private abbrev Matcher := Slice types.TyEntry → Std.Usize → Std.U32 → Std.U16 → RustM Bool

private def matchLevel (child : Matcher) : Matcher := fun tys len idx key => do
  let o ← jets.core.network_branch key
  match o with
  | core.option.Option.None => jets.core.matches_type tys len idx key
  | core.option.Option.Some branch =>
    let (sum, a, b) := branch
    let tag ← if sum
                then ok types.TY_SUM
                else ok types.TY_PROD
    let r ← node.ty_split tys len idx tag node.NodeError.InvalidType
    match r with
    | core.result.Result.Ok p =>
      let (l, r1) := p
      let b1 ← child tys len l a
      if b1
      then child tys len r1 b
      else ok false
    | core.result.Result.Err _ => ok false

private structure ShapeMatcher (f : Matcher) (n : Nat) : Prop where
  total : ∀ ys len i k, ∃ b, f ys len i k = ok b
  exactType : ∀ {ys ms} {len : Std.Usize} {d : Fin len.val → Ty}
    (wf : WfTyArena ys ms len.val d) (i : Std.U32) {k t}, networkTree n k = some t →
    (f ys len i k = ok true ↔ IsJetType wf i t)

private theorem branch_total (k : Std.U16) : ∃ b, jets.core.network_branch k = ok b := by
  unfold jets.core.network_branch
  split <;> exact ⟨_, rfl⟩

private theorem ShapeMatcher.next {f n} (h : ShapeMatcher f n) : ShapeMatcher (matchLevel f) (n+1) := by
  constructor
  · intro ys len i k
    obtain ⟨o,e⟩ := branch_total k
    rw [matchLevel,e,bind_tc_ok]
    cases o with
    | none => exact matches_type_total ..
    | some p =>
      obtain ⟨s,a,b⟩ := p
      obtain ⟨q,hq⟩ := ty_split_total ys len i (branchTag s) .InvalidType
      have tag : (if s then ok types.TY_SUM else ok types.TY_PROD) = ok (branchTag s) := by
        cases s <;> rfl
      simp only [Std.uncurry,tag,hq,bind_tc_ok]
      rcases q with ⟨l,r⟩ | _
      · obtain ⟨v,hv⟩ := h.total ys len l a
        cases v <;> simp only [hv,bind_tc_ok,Bool.false_eq_true,↓reduceIte]
        · exact ⟨_,rfl⟩
        · exact h.total ..
      · exact ⟨_,rfl⟩
  · intro ys ms len d wf i k t ht
    obtain ⟨o,e⟩ := branch_total k
    rw [networkTree,e] at ht
    rw [matchLevel,e,bind_tc_ok]
    cases o with
    | none => exact ty_matches_shape wf i ht
    | some p =>
      obtain ⟨s,a,b⟩ := p
      simp only [Option.bind_eq_some_iff,Option.map_eq_some_iff] at ht
      obtain ⟨l,hl,r,hr,rfl⟩ := ht
      have tag : (if s then ok types.TY_SUM else ok types.TY_PROD) = ok (branchTag s) := by
        cases s <;> rfl
      rcases split_shape wf i s l r with ⟨_,eq,hn⟩ | ⟨x,y,eq,he⟩
      · simp [tag,eq,hn]
      · obtain ⟨v,hv⟩ := h.total ys len x a
        rw [he,← h.exactType wf x hl,← h.exactType wf y hr]
        cases v <;> simp [tag,eq,hv]

private theorem network_matches : ShapeMatcher jets.core.matches_network_type 4 := by
  have base : ShapeMatcher jets.core.matches_type 0 :=
    ⟨matches_type_total,by intro ys ms len d wf i k t ht; exact ty_matches_shape wf i ht⟩
  exact base.next.next.next.next

/-- Only a live catalog row and two successful structural checks reach the
generic push. All earlier errors preserve both buffers and their cursor. -/
theorem network_push_cases
    (ys : Slice types.TyEntry) (ms : Slice (Array Std.U8 32#usize)) (len : Std.Usize)
    (ns : Slice node.Node) (rs : Slice node.NodeRoots) (used : Std.Usize)
    (s t id : Std.U32) (ext : Slice jets.catalog.Extension) (cmrs : Slice (Array Std.U8 32#usize)) :
    let call := jets.core.node_push_network_jet ys ms len ns rs used s t id ext cmrs
    call = ok (core.result.Result.Err node.NodeError.InvalidType,ns,rs,used) ∨
    ∃ (hi : id.val < cmrs.length) (a b : Std.U16),
      networkKeys ext id.val = some (a,b) ∧
      jets.core.matches_network_type ys len s a = ok true ∧
      jets.core.matches_network_type ys len t b = ok true ∧
      call = node.node_push_jet ys ms len ns rs used s t id (cmrs.val[id.val]'hi) := by
  simp only [jets.core.node_push_network_jet,lift,slice_len_ok,bind_tc_ok,
    ge_iff_le,UScalar.le_equiv,Slice.len_val,U32.cast_Usize_val_eq]
  split
  · exact .inl rfl
  rename_i hin
  have hi := Nat.lt_of_not_ge hin
  rw [network_arrow_eq,U32.cast_Usize_val_eq,bind_tc_ok]
  cases networkKeys ext id.val with
  | none => exact .inl rfl
  | some p =>
    obtain ⟨a,b⟩ := p
    obtain ⟨x,hx⟩ := network_matches.total ys len s a
    obtain ⟨y,hy⟩ := network_matches.total ys len t b
    cases x <;> cases y <;>
      simp only [Std.uncurry,hx,hy,bind_tc_ok,Bool.false_eq_true,↓reduceIte,
        slice_index_eq cmrs (U32.cast_Usize_val_eq _) hi]
    all_goals first | exact .inl trivial | exact .inr ⟨hi,a,b,rfl,hx,hy,trivial⟩

theorem network_type_sound {ys ms} {len : Std.Usize} {d : Fin len.val → Ty}
    (wf : WfTyArena ys ms len.val d) {i k a}
    (ht : (networkTree 4 k).map jetTy = some a)
    (h : jets.core.matches_network_type ys len i k = ok true) :
    ∃ hi : i.val < len.val, d ⟨_,hi⟩ = a := by
  obtain ⟨t,he,rfl⟩ := Option.map_eq_some_iff.mp ht
  exact ((network_matches.exactType wf i he).mp h).denote

variable (ys : Slice types.TyEntry) (ms : Slice (Array Std.U8 32#usize)) (len : Std.Usize)
    (ns : Slice node.Node) (rs : Slice node.NodeRoots) (used : Std.Usize) (s t id : Std.U32)

private theorem network_push_total (ext : Slice jets.catalog.Extension)
    (cmrs : Slice (Array Std.U8 32#usize)) :
    jets.core.node_push_network_jet ys ms len ns rs used s t id ext cmrs ⦃ fun _ => True ⦄ := by
  rcases network_push_cases ys ms len ns rs used s t id ext cmrs with he | ⟨hi,_,_,_,_,_,he⟩
  · exact WP.exists_imp_spec ⟨_,he,trivial⟩
  rw [he]
  obtain ⟨_,_,_,_,e,_⟩ := node_push_jet_total ys ms len ns rs used s t id (cmrs.val[id.val]'hi)
  exact WP.exists_imp_spec ⟨_,e,trivial⟩

@[step] theorem node_push_bitcoin_jet_total :
    jets.bitcoin.node_push_bitcoin_jet ys ms len ns rs used s t id ⦃ fun _ => True ⦄ :=
  network_push_total ys ms len ns rs used s t id jets.catalog.bitcoin.EXTENSIONS.to_slice
    jets.catalog.bitcoin.BITCOIN_JET_CMRS.to_slice

@[step] theorem node_push_elements_jet_total :
    jets.elements.node_push_elements_jet ys ms len ns rs used s t id ⦃ fun _ => True ⦄ :=
  network_push_total ys ms len ns rs used s t id jets.catalog.elements.EXTENSIONS.to_slice
    jets.catalog.elements.ELEMENTS_JET_CMRS.to_slice

private theorem core_count_cast : UScalar.cast .U32 jets.catalog.CORE_JET_COUNT = 368#u32 := by
  apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]; unfold jets.catalog.CORE_JET_COUNT; rfl

theorem ext_index_ok {n : Std.Usize} (exts : Array jets.catalog.Extension n) {id : Std.U32}
    (hlo : 368 ≤ id.val) (hhi : id.val - 368 < n.val) :
    jets.catalog.extension_at exts.to_slice id =
      ok (.Ok (exts.val[id.val - 368]'(by rw [exts.property]; exact hhi))) := by
  have sub := sub32 (x := id) (y := 368#u32) hlo
  have small : id.val - 368 < 2^32 := by have hi : id.val < 2^32 := id.hBounds; omega
  have idx : (UScalar.cast .Usize (u32 (id.val - 368))).val = id.val - 368 :=
    (U32.cast_Usize_val_eq _).trans (val32 small)
  have len : exts.to_slice.length = n.val := by change exts.val.length = _; exact exts.property
  simp only [jets.catalog.extension_at,lift,core_count_cast,bind_tc_ok,sub,show (368#u32).val = 368 from rfl,slice_len_ok,
    UScalar.lt_equiv,Slice.len_val,len,idx,hhi,↓reduceIte,
    slice_index_eq exts.to_slice idx (by rw [len]; exact hhi)]
  rfl

theorem network_widths {A B : Ty} (rows : Slice jets.catalog.Extension) (id : Std.U32)
    (base : id < 368#u32 → ∃ j : Simplicity.CoreJet A B, id = coreJetId j)
    (ext : 368 ≤ id.val → ∃ d, jets.catalog.extension_at rows id = ok (.Ok d) ∧
      d.input.val = A.bitSize ∧ d.output.val = B.bitSize) :
    (∃ n, jets.catalog.network_in_bits rows id = ok (.Ok n) ∧ n.val = A.bitSize) ∧
    (∃ n, jets.catalog.network_out_bits rows id = ok (.Ok n) ∧ n.val = B.bitSize) := by
  simp only [jets.catalog.network_in_bits,jets.catalog.network_out_bits,lift,core_count_cast,bind_tc_ok]
  by_cases h : id < 368#u32
  · rw [if_pos h,if_pos h]
    obtain ⟨j,rfl⟩ := base h
    exact ⟨⟨_,core_jet_in_bits_refines j,rfl⟩,⟨_,core_jet_out_bits_refines j,rfl⟩⟩
  · obtain ⟨d,ed,hi,ho⟩ := ext (Nat.le_of_not_lt h)
    simp only [if_neg h,ed,bind_tc_ok]; exact ⟨⟨_,rfl,hi⟩,⟨_,rfl,ho⟩⟩

end SimplicityCore.Verification.Jets

namespace SimplicityCore.Verification.Bitcoin

open SimplicityCore.Verification.Common SimplicityCore.Verification.Sha256
open SimplicityCore.Verification.Codec SimplicityCore.Verification.Jets
open SimplicityCore.Verification.Analysis
open Simplicity (Ty BitcoinJet CoreJet)
open Simplicity.Codec (BitcoinId)
open simplicity_core jets.bitcoin jets.catalog.bitcoin

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

abbrev bitcoinJetId {A B : Ty} (j : BitcoinJet A B) : Std.U32 :=
  UScalar.ofNat j.id (Nat.le_trans (Nat.le_of_lt j.id_lt) (by decide))

theorem core_id {A B} (j : CoreJet A B) : bitcoinJetId (.core j) = coreJetId j := rfl
theorem core_cutoff : UScalar.cast .U32 jets.catalog.CORE_JET_COUNT = 368#u32 := Jets.core_count_cast

def extDesc (i : BitcoinId) :=
  EXTENSIONS.val[i.val-368]'(by rw [EXTENSIONS.property]; have h : i.val < 428 := i.isLt; change i.val-368 < 60; omega)

def arrow (i : BitcoinId) := networkArrow EXTENSIONS.to_slice i.val

theorem catalog_arrows (i : BitcoinId) :
    let e := BitcoinJet.entry i.val i.isLt; arrow i = (some e.src,some e.tgt) := by decide +revert +kernel

theorem catalog_commitments (i : BitcoinId) :
    let e := BitcoinJet.entry i.val i.isLt
    (BITCOIN_JET_COSTS.val[i.val]'(by rw [BITCOIN_JET_COSTS.property]; exact i.isLt)).val = e.cost ∧
    toBytesList (BITCOIN_JET_CMRS.val[i.val]'(by rw [BITCOIN_JET_CMRS.property]; exact i.isLt)) =
      (Simplicity.Hash256.ofBitVec e.root).toBytes := by decide +revert +kernel

theorem bitcoinJetCosts_wf : JetCostsWf bitcoinJetId BitcoinJet.jetCost (Array.to_slice BITCOIN_JET_COSTS) :=
  fun j => ⟨by change j.id < BITCOIN_JET_COSTS.val.length; rw [BITCOIN_JET_COSTS.property]; exact j.id_lt,
    (catalog_commitments ⟨j.id,j.id_lt⟩).1⟩

theorem extension_widths (i : BitcoinId) :
    368 ≤ i.val → let e := BitcoinJet.entry i.val i.isLt
    (extDesc i).input.val = e.src.bitSize ∧ (extDesc i).output.val = e.tgt.bitSize := by decide +revert +kernel

theorem extension_refines {A B} (j : BitcoinJet A B) (h : 368 ≤ j.id) :
    ∃ d, extension (bitcoinJetId j) = ok (.Ok d) ∧ d.input.val = A.bitSize ∧ d.output.val = B.bitSize := by
  let i : BitcoinId := ⟨j.id,j.id_lt⟩; have hv : j.id < 428 := j.id_lt
  have e := BitcoinJet.entry_jet j; obtain ⟨x,y⟩ := extension_widths i h
  exact ⟨extDesc i,ext_index_ok EXTENSIONS (id := bitcoinJetId j) h (by change j.id - 368 < 60; omega),
    x.trans (congrArg Ty.bitSize (congrArg (fun p => p.1) e)),
    y.trans (congrArg Ty.bitSize (congrArg (fun p => p.2.1) e))⟩

theorem bitcoin_widths {A B} (j : BitcoinJet A B) :
    (∃ n, bitcoin_jet_in_bits (bitcoinJetId j) = ok (.Ok n) ∧ n.val = A.bitSize) ∧
    (∃ n, bitcoin_jet_out_bits (bitcoinJetId j) = ok (.Ok n) ∧ n.val = B.bitSize) := by
  refine network_widths (A := A) (B := B) EXTENSIONS.to_slice (bitcoinJetId j) ?_ (extension_refines j)
  intro h
  cases j with
  | core op => exact ⟨op,rfl⟩
  | _ => exact absurd h (by decide)

end SimplicityCore.Verification.Bitcoin

namespace SimplicityCore.Verification.Elements

open SimplicityCore.Verification.Common SimplicityCore.Verification.Sha256
open SimplicityCore.Verification.Codec SimplicityCore.Verification.Jets
open SimplicityCore.Verification.Analysis
open Simplicity (Ty ElementsJet CoreJet)
open Simplicity.Codec (ElementsId)
open simplicity_core jets.elements jets.catalog.elements

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

abbrev elementsJetId {A B : Ty} (j : ElementsJet A B) : Std.U32 :=
  UScalar.ofNat j.id (Nat.le_trans (Nat.le_of_lt j.id_lt) (by decide))

theorem core_id {A B} (j : CoreJet A B) : elementsJetId (.core j) = coreJetId j := rfl
theorem core_cutoff : UScalar.cast .U32 jets.catalog.CORE_JET_COUNT = 368#u32 := Jets.core_count_cast

def extDesc (i : ElementsId) :=
  EXTENSIONS.val[i.val-368]'(by rw [EXTENSIONS.property]; have h : i.val < 471 := i.isLt; change i.val-368 < 103; omega)

def arrow (i : ElementsId) := networkArrow EXTENSIONS.to_slice i.val

theorem catalog_arrows (i : ElementsId) :
    let e := ElementsJet.entry i.val i.isLt; arrow i = (some e.src,some e.tgt) := by decide +revert +kernel

theorem catalog_commitments (i : ElementsId) :
    let e := ElementsJet.entry i.val i.isLt
    (ELEMENTS_JET_COSTS.val[i.val]'(by rw [ELEMENTS_JET_COSTS.property]; exact i.isLt)).val = e.cost ∧
    toBytesList (ELEMENTS_JET_CMRS.val[i.val]'(by rw [ELEMENTS_JET_CMRS.property]; exact i.isLt)) =
      (Simplicity.Hash256.ofBitVec e.root).toBytes := by decide +revert +kernel

theorem elementsJetCosts_wf : JetCostsWf elementsJetId ElementsJet.jetCost (Array.to_slice ELEMENTS_JET_COSTS) :=
  fun j => ⟨by change j.id < ELEMENTS_JET_COSTS.val.length; rw [ELEMENTS_JET_COSTS.property]; exact j.id_lt,
    (catalog_commitments ⟨j.id,j.id_lt⟩).1⟩

theorem extension_widths (i : ElementsId) :
    368 ≤ i.val → let e := ElementsJet.entry i.val i.isLt
    (extDesc i).input.val = e.src.bitSize ∧ (extDesc i).output.val = e.tgt.bitSize := by decide +revert +kernel

theorem extension_refines {A B} (j : ElementsJet A B) (h : 368 ≤ j.id) :
    ∃ d, extension (elementsJetId j) = ok (.Ok d) ∧ d.input.val = A.bitSize ∧ d.output.val = B.bitSize := by
  let i : ElementsId := ⟨j.id,j.id_lt⟩; have hv : j.id < 471 := j.id_lt
  have e := ElementsJet.entry_jet j; obtain ⟨x,y⟩ := extension_widths i h
  exact ⟨extDesc i,ext_index_ok EXTENSIONS (id := elementsJetId j) h (by change j.id - 368 < 103; omega),
    x.trans (congrArg Ty.bitSize (congrArg (fun p => p.1) e)),
    y.trans (congrArg Ty.bitSize (congrArg (fun p => p.2.1) e))⟩

theorem elements_widths {A B} (j : ElementsJet A B) :
    (∃ n, elements_jet_in_bits (elementsJetId j) = ok (.Ok n) ∧ n.val = A.bitSize) ∧
    (∃ n, elements_jet_out_bits (elementsJetId j) = ok (.Ok n) ∧ n.val = B.bitSize) := by
  refine network_widths (A := A) (B := B) EXTENSIONS.to_slice (elementsJetId j) ?_ (extension_refines j)
  intro h
  cases j with
  | core op => exact ⟨op,rfl⟩
  | _ => exact absurd h (by decide)

end SimplicityCore.Verification.Elements
