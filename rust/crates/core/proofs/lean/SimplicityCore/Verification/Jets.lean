/- Panic freedom of all 368 Core jets and functional refinement of the first 342. -/
import SimplicityCore.Verification.JetsCtx8
import SimplicityCore.Verification.JetsWindow
import SimplicityCore.Verification.JetsSecp256k1Arith
import SimplicityCore.Verification.Secp256k1Curve
import SimplicityCore.Verification.Node

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common
open SimplicityCore.Verification.Sha256

namespace SimplicityCore.Verification.Jets

open simplicity_core

open Simplicity (CoreJet Ty)
open jets.catalog

/-! ### Catalog lookup -/

-- The typed specification covers the initial segment of the executable catalog.
private theorem implemented {i : Nat} (h : i < CoreJet.count) : i < 368 :=
  Nat.lt_of_lt_of_le h (by decide)

private def valueAt (t : Array Std.U32 368#usize) (i : Fin CoreJet.count) :=
  (t.val[i.val]'(by rw [t.property]; exact implemented i.isLt)).val

private theorem metadata (i : Fin CoreJet.count) :
    let e := CoreJet.entry i.val i.isLt
    valueAt CORE_JET_IN_BITS i = e.src.bitSize ∧
    valueAt CORE_JET_OUT_BITS i = e.tgt.bitSize ∧
    valueAt CORE_JET_COSTS i = e.cost := by
  decide +revert +kernel

private theorem metadata_jet {A B : Ty} (j : CoreJet A B) :
    let i : Fin CoreJet.count := ⟨j.id, j.id_lt⟩
    valueAt CORE_JET_IN_BITS i = A.bitSize ∧ valueAt CORE_JET_OUT_BITS i = B.bitSize ∧
    valueAt CORE_JET_COSTS i = j.cost := by
  obtain ⟨hs, ht⟩ := CoreJet.entry_arrow j
  obtain ⟨h1, h2, h3⟩ := metadata ⟨j.id, j.id_lt⟩
  exact ⟨h1.trans (congrArg Ty.bitSize hs), h2.trans (congrArg Ty.bitSize ht), h3⟩

private theorem value_bound (t : Array Std.U32 368#usize) (i : Fin CoreJet.count) :
    valueAt t i ≤ UScalar.cMax .U32 := by
  unfold valueAt; rw [show UScalar.cMax .U32 = U32.max by rw [u32_max_eq]; decide]; apply u32_val_le_max

/-- Concrete `u32` identifier (`0..341`) for a `Simplicity.CoreJet`. -/
abbrev coreJetId {A B : Simplicity.Ty} (j : Simplicity.CoreJet A B) : Std.U32 :=
  UScalar.ofNat j.id (Nat.le_trans (Nat.le_of_lt j.id_lt) (by decide))

theorem coreJetId_val {A B : Simplicity.Ty} (j : Simplicity.CoreJet A B) :
    (coreJetId j).val = j.id := rfl

theorem coreJet_inBits_cMax {A B : Simplicity.Ty} (j : Simplicity.CoreJet A B) :
    A.bitSize ≤ UScalar.cMax .U32 := by
  exact (metadata_jet j).1.symm.trans_le (value_bound CORE_JET_IN_BITS _)

theorem coreJet_outBits_cMax {A B : Simplicity.Ty} (j : Simplicity.CoreJet A B) :
    B.bitSize ≤ UScalar.cMax .U32 := by
  exact (metadata_jet j).2.1.symm.trans_le (value_bound CORE_JET_OUT_BITS _)

theorem coreJet_cost_cMax {A B : Simplicity.Ty} (j : Simplicity.CoreJet A B) :
    j.cost ≤ UScalar.cMax .U32 := by
  exact (metadata_jet j).2.2.symm.trans_le (value_bound CORE_JET_COSTS _)

theorem coreJet_lt {A B : Simplicity.Ty} (j : Simplicity.CoreJet A B) : j.id < 342 :=
  j.id_lt

private theorem core_jet_count_val : jets.catalog.CORE_JET_COUNT.val = 368 := by
  unfold jets.catalog.CORE_JET_COUNT; rfl

private theorem core_index_refines (jet_id : Std.U32) :
    jets.core.core_index jet_id =
      if jet_id.val < 368 then ok (core.result.Result.Ok (UScalar.cast .Usize jet_id))
      else ok (core.result.Result.Err jets.JetError.Unsupported) := by
  unfold jets.core.core_index; simp only [lift, bind_tc_ok]
  have hcast : (UScalar.cast .Usize jet_id).val = jet_id.val := U32.cast_Usize_val_eq jet_id
  by_cases hlt : jet_id.val < 368
  · have hnotge : ¬ (UScalar.cast .Usize jet_id ≥ jets.catalog.CORE_JET_COUNT) := by
      show ¬ (jets.catalog.CORE_JET_COUNT.val ≤ (UScalar.cast .Usize jet_id).val)
      rw [core_jet_count_val, hcast]; omega
    simp [hlt, hnotge]
  · have hge : UScalar.cast .Usize jet_id ≥ jets.catalog.CORE_JET_COUNT := by
      show jets.catalog.CORE_JET_COUNT.val ≤ (UScalar.cast .Usize jet_id).val
      rw [core_jet_count_val, hcast]; omega
    simp [hlt, hge]

theorem core_index_total (id : Std.U32) : ∃ res, jets.core.core_index id = ok res := by
  rw [core_index_refines]; split <;> exact ⟨_, rfl⟩

private theorem core_table_total {α : Type} (tbl : Array α 368#usize) (jet_id : Std.U32) :
    ∃ res, (do
      let r ← jets.core.core_index jet_id
      match r with
      | core.result.Result.Ok i => let x ← Array.index_usize tbl i; ok (core.result.Result.Ok x)
      | core.result.Result.Err e => ok (core.result.Result.Err e)) = ok res := by
  rw [core_index_refines]; split
  · rw [bind_tc_ok]; dsimp only
    rw [array_index_eq tbl (UScalar.cast .Usize jet_id) (by rw [U32.cast_Usize_val_eq]; exact ‹_›),
      bind_tc_ok]; exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

private theorem core_table_refines {α : Type} (tbl : Array α 368#usize)
    {A B : Simplicity.Ty} (j : Simplicity.CoreJet A B) :
    (do
      let r ← jets.core.core_index (coreJetId j)
      match r with
      | core.result.Result.Ok i => let x ← Array.index_usize tbl i; ok (core.result.Result.Ok x)
      | core.result.Result.Err e => ok (core.result.Result.Err e)) =
    ok (core.result.Result.Ok (tbl.val[j.id]'(by rw [tbl.property]; exact implemented j.id_lt))) := by
  have hid := coreJetId_val j
  have hlt : (coreJetId j).val < 368 := by rw [hid]; exact implemented j.id_lt
  rw [core_index_refines, if_pos hlt, bind_tc_ok]; dsimp only
  rw [array_index_eq tbl (UScalar.cast .Usize (coreJetId j)) (by rw [U32.cast_Usize_val_eq]; exact hlt),
    bind_tc_ok]
  congr 2; simp only [U32.cast_Usize_val_eq, hid]

theorem core_jet_in_bits_total (jet_id : Std.U32) :
    ∃ res, jets.core.core_jet_in_bits jet_id = ok res :=
  core_table_total jets.catalog.CORE_JET_IN_BITS jet_id

theorem core_jet_out_bits_total (jet_id : Std.U32) :
    ∃ res, jets.core.core_jet_out_bits jet_id = ok res :=
  core_table_total jets.catalog.CORE_JET_OUT_BITS jet_id

theorem core_jet_cost_total (jet_id : Std.U32) :
    ∃ res, jets.core.core_jet_cost jet_id = ok res :=
  core_table_total jets.catalog.CORE_JET_COSTS jet_id

theorem core_jet_cmr_total (jet_id : Std.U32) :
    ∃ res, jets.core.core_jet_cmr jet_id = ok res :=
  core_table_total jets.catalog.CORE_JET_CMRS jet_id

theorem core_jet_in_bits_refines {A B : Simplicity.Ty} (j : Simplicity.CoreJet A B) :
    jets.core.core_jet_in_bits (coreJetId j) =
      ok (core.result.Result.Ok (UScalar.ofNat A.bitSize (coreJet_inBits_cMax j))) := by
  refine (core_table_refines jets.catalog.CORE_JET_IN_BITS j).trans ?_
  congr 2; exact UScalar.eq_of_val_eq (metadata_jet j).1

theorem core_jet_out_bits_refines {A B : Simplicity.Ty} (j : Simplicity.CoreJet A B) :
    jets.core.core_jet_out_bits (coreJetId j) =
      ok (core.result.Result.Ok (UScalar.ofNat B.bitSize (coreJet_outBits_cMax j))) := by
  refine (core_table_refines jets.catalog.CORE_JET_OUT_BITS j).trans ?_
  congr 2; exact UScalar.eq_of_val_eq (metadata_jet j).2.1

theorem core_jet_costs_getElem {A B : Simplicity.Ty} (j : Simplicity.CoreJet A B) :
    (jets.catalog.CORE_JET_COSTS.val[j.id]'(by
      rw [jets.catalog.CORE_JET_COSTS.property]; exact implemented j.id_lt)).val = j.cost :=
  (metadata_jet j).2.2

theorem core_jet_cost_refines {A B : Simplicity.Ty} (j : Simplicity.CoreJet A B) :
    jets.core.core_jet_cost (coreJetId j) =
      ok (core.result.Result.Ok (UScalar.ofNat j.cost (coreJet_cost_cMax j))) := by
  refine (core_table_refines jets.catalog.CORE_JET_COSTS j).trans ?_
  congr 2; exact UScalar.eq_of_val_eq (core_jet_costs_getElem j)

private theorem roots (i : Fin CoreJet.count) :
    toBytesList (CORE_JET_CMRS.val[i.val]'(by rw [CORE_JET_CMRS.property]; exact implemented i.isLt)) =
      (Simplicity.Hash256.ofBitVec (CoreJet.entry i.val i.isLt).root).toBytes := by
  decide +revert +kernel

theorem core_jet_cmrs_getElem {A B : Simplicity.Ty} (j : Simplicity.CoreJet A B) :
    toBytesList (jets.catalog.CORE_JET_CMRS.val[j.id]'(by
      rw [jets.catalog.CORE_JET_CMRS.property]; exact implemented j.id_lt)) = j.cmr.toBytes :=
  roots ⟨j.id, j.id_lt⟩

theorem core_jet_cmr_refines {A B : Simplicity.Ty} (j : Simplicity.CoreJet A B) :
    ∃ arr, jets.core.core_jet_cmr (coreJetId j) = ok (core.result.Result.Ok arr) ∧
      toBytesList arr = j.cmr.toBytes :=
  ⟨_, core_table_refines jets.catalog.CORE_JET_CMRS j, core_jet_cmrs_getElem j⟩

theorem descriptor_total (id : Std.U32) : ∃ res, jets.core.descriptor id = ok res :=
  core_table_total jets.catalog.DESCS id

def descAt (i : Nat) (hi : i < 368) :=
  jets.catalog.DESCS.val[i]'(by rw [jets.catalog.DESCS.property]; exact hi)

private theorem descriptor_refines {A B : Simplicity.Ty} (j : Simplicity.CoreJet A B) :
    jets.core.descriptor (coreJetId j) = ok (core.result.Result.Ok (descAt j.id (implemented j.id_lt))) :=
  core_table_refines jets.catalog.DESCS j

private def operation : {A B : Simplicity.Ty} → Simplicity.CoreJet A B → Op × Std.U32
  | _, _, .verify => (.Verify, 0#u32)
  | _, _, .sha256Iv => (.Sha256Iv, 0#u32)
  | _, _, .sha256Block => (.Sha256Block, 0#u32)
  | _, _, .scalar (w := v) op => (.Word (wordOp op), width v)
  | _, _, .window op => (.Window (windowOp op), 0#u32)
  | _, _, .shift op v => (.Shift (shiftOp op), width v.bit)
  | _, _, .eq256 => (.Eq256, 0#u32)
  | _, _, .sha256Ctx8Init => (.Ctx8 .Init, 0#u32)
  | _, _, .sha256Ctx8Add size => (.Ctx8 (.Add (addSize size)), 0#u32)
  | _, _, .sha256Ctx8AddBuffer511 => (.Ctx8 .AddBuffer511, 0#u32)
  | _, _, .sha256Ctx8Finalize => (.Ctx8 .Finalize, 0#u32)
  | _, _, .tapdataInit => (.Ctx8 .TapdataInit, 0#u32)
  | _, _, .secp op => (.Secp (Secp.secpOp op), 0#u32)

private theorem descriptor_op {A B : Simplicity.Ty} (j : Simplicity.CoreJet A B) :
    ((descAt j.id (implemented j.id_lt)).op, (descAt j.id (implemented j.id_lt)).width) = operation j := by
  unfold descAt jets.catalog.DESCS
  cases j with
  | scalar op => cases op <;> first | rfl | (rename_i v; cases v <;> rfl)
  | window op => cases op <;> rename_i s <;> cases s <;> rfl
  | shift op v => cases op <;> cases v <;> rfl
  | sha256Ctx8Add size => cases size <;> rfl
  | secp op => cases op <;> rfl
  | _ => rfl

/-! ### Checked core jet construction -/

section CoreNodes

open SimplicityCore.Verification.Types SimplicityCore.Verification.Node

def shapeAt (key : Std.U16) := jets.catalog.SHAPES.val[key.val]?

theorem shape_eq (key : Std.U16) : jets.core.shape key = ok (shapeAt key) := by
  unfold jets.core.shape shapeAt
  simp only [lift, bind_tc_ok, slice_len_ok, UScalar.lt_equiv, Slice.len_val,
    Array.to_slice, Slice.length, U16.cast_Usize_val_eq]
  split
  · rename_i hi
    have h : (UScalar.cast .Usize key).val < (90#usize).val := by
      rw [U16.cast_Usize_val_eq]; rwa [jets.catalog.SHAPES.property] at hi
    rw [array_index_eq _ _ h, bind_tc_ok, List.getElem?_eq_getElem hi]
    simp only [U16.cast_Usize_val_eq]
  · rename_i hi
    rw [List.getElem?_eq_none (Nat.le_of_not_gt hi)]

theorem shape_total (key : Std.U16) : ∃ t, jets.core.shape key = ok t :=
  ⟨_, shape_eq key⟩

theorem matches_buffer_total (tys : Slice types.TyEntry) (len : Std.Usize)
    (idx exp : Std.U32) : ∃ b, jets.core.matches_buffer tys len idx exp = ok b := by
  have h : jets.core.matches_buffer tys len idx exp ⦃ fun _ => True ⦄ := by
    unfold jets.core.matches_buffer jets.core.matches_buffer_loop
    apply loop.spec_decr_nat (measure := fun (_, n) => n.val) (inv := fun _ => True)
    · rintro ⟨i, n⟩ _
      unfold jets.core.matches_buffer_loop.body
      dsimp only [uncurry]
      split
      case' isTrue =>
        obtain ⟨p, hp⟩ := ty_split_total tys len i types.TY_PROD node.NodeError.InvalidType
        rw [hp, bind_tc_ok]
        rcases p with ⟨l, r⟩ | _
        case Err => simp
        dsimp only [uncurry]
        let head := l
      case' isFalse => let head := i
      all_goals
        obtain ⟨q, hq⟩ := ty_split_total tys len head types.TY_SUM node.NodeError.InvalidType
        rw [hq, bind_tc_ok]
        rcases q with ⟨u, w⟩ | _
        case Err => simp
        obtain ⟨a, ha⟩ := ty_is_unit_total tys len u
        obtain ⟨b, hb⟩ := ty_is_word_total tys len w n
        cases a <;> cases b <;> simp [ha, hb]
        split
        · simp
        · rename_i hn
          obtain ⟨k, hk, he⟩ := u32_sub_ok (x := n) (y := 1#u32) (by change 1 ≤ n.val; omega)
          change k.val = n.val - 1 at he
          simp [hk]; omega
    · trivial
  obtain ⟨_, he, _⟩ := WP.spec_imp_exists h
  exact ⟨_, he⟩

theorem matches_ctx8_total (tys : Slice types.TyEntry) (len : Std.Usize)
    (idx : Std.U32) : ∃ b, jets.core.matches_ctx8 tys len idx = ok b := by
  unfold jets.core.matches_ctx8
  obtain ⟨p, hp⟩ := ty_split_total tys len idx types.TY_PROD node.NodeError.InvalidType
  rw [hp, bind_tc_ok]
  rcases p with ⟨buf, rest⟩ | _
  case Err => exact ⟨_, rfl⟩
  obtain ⟨q, hq⟩ := ty_split_total tys len rest types.TY_PROD node.NodeError.InvalidType
  dsimp only [uncurry]; rw [hq, bind_tc_ok]
  rcases q with ⟨blocks, state⟩ | _
  case Err => exact ⟨_, rfl⟩
  obtain ⟨a, ha⟩ := matches_buffer_total tys len buf 8#u32
  obtain ⟨b, hb⟩ := ty_is_word_total tys len blocks 6#u32
  obtain ⟨_, hc⟩ := ty_is_word_total tys len state 8#u32
  cases a <;> cases b <;> simp [ha, hb, hc]

theorem matches_leaf_total (tys : Slice types.TyEntry) (len : Std.Usize)
    (idx : Std.U32) (key : Std.U16) :
    ∃ b, jets.core.matches_leaf tys len idx key = ok b := by
  obtain ⟨t, ht⟩ := shape_total key
  simp only [jets.core.matches_leaf, ht, bind_tc_ok]
  cases t with
  | none => exact ⟨_, rfl⟩
  | some t =>
    cases t with
    | Unit => exact ty_is_unit_total _ _ _
    | Word n => exact ty_is_word_total _ _ _ n
    | Ctx8 => exact matches_ctx8_total _ _ _
    | Buffer511 => exact matches_buffer_total _ _ _ _
    | _ => exact ⟨_, rfl⟩

theorem matches_right_total (tys : Slice types.TyEntry) (len : Std.Usize)
    (idx : Std.U32) (key : Std.U16) :
    ∃ b, jets.core.matches_right tys len idx key = ok b := by
  obtain ⟨t, ht⟩ := shape_total key
  simp only [jets.core.matches_right, ht, bind_tc_ok]
  rcases t with _ | t
  · exact matches_leaf_total _ _ _ _
  cases t with
  | Prod a b | Sum a b =>
    dsimp only
    obtain ⟨p, hp⟩ := ty_split_total tys len idx types.TY_PROD node.NodeError.InvalidType
    obtain ⟨q, hq⟩ := ty_split_total tys len idx types.TY_SUM node.NodeError.InvalidType
    first | rw [hp, bind_tc_ok] | (rw [hq, bind_tc_ok]; clear hp p; rename' q => p)
    rcases p with ⟨l, r⟩ | _
    · obtain ⟨v, hv⟩ := matches_leaf_total tys len l a
      obtain ⟨u, hu⟩ := matches_leaf_total tys len r b
      cases v <;> simp [hv, hu]
    · exact ⟨_, rfl⟩
  | _ => exact matches_leaf_total _ _ _ _

theorem matches_type_total (tys : Slice types.TyEntry) (len : Std.Usize)
    (idx : Std.U32) (key : Std.U16) :
    ∃ b, jets.core.matches_type tys len idx key = ok b := by
  have hspec : jets.core.matches_type tys len idx key ⦃ fun _ => True ⦄ := by
    unfold jets.core.matches_type jets.core.matches_type_loop
    apply loop.spec_decr_nat (measure := fun (k, _) => k.val) (inv := fun _ => True)
    · rintro ⟨k, i⟩ _
      obtain ⟨t, ht⟩ := shape_total k
      obtain ⟨_, hl⟩ := matches_leaf_total tys len i k
      simp only [jets.core.matches_type_loop.body, ht, bind_tc_ok]
      rcases t with _ | t
      · simp [hl]
      cases t with
      | Unit | Word _ | Ctx8 | Buffer511 => simp [hl]
      | Prod a b | Sum a b =>
        dsimp only
        split
        · simp
        · rename_i hlt
          obtain ⟨p, hp⟩ := ty_split_total tys len i types.TY_PROD node.NodeError.InvalidType
          obtain ⟨q, hq⟩ := ty_split_total tys len i types.TY_SUM node.NodeError.InvalidType
          first | rw [hp, bind_tc_ok] | (rw [hq, bind_tc_ok]; clear hp p; rename' q => p)
          rcases p with ⟨l, r⟩ | _
          · obtain ⟨v, hv⟩ := matches_right_total tys len r b
            cases v <;> simp [hv]; exact Nat.lt_of_not_ge hlt
          · simp
    · trivial
  obtain ⟨b, hb, _⟩ := WP.spec_imp_exists hspec
  exact ⟨b, hb⟩

/-- Preserve the distinction between a word (whose halves must be shared)
and a pair, even when their denotations are definitionally equal. -/
inductive JetType where
  | Unit
  | Word (n : Std.U32)
  | Branch (isSum : Bool) (left right : JetType)

private def jetTy : JetType → Ty
  | .Unit => .unit
  | .Word n => .word n.val
  | .Branch s a b => if s then .sum (jetTy a) (jetTy b) else .prod (jetTy a) (jetTy b)

private def chunkShape (k : Nat) : JetType :=
  .Branch true .Unit (.Word ⟨BitVec.ofNat 32 (3 + k)⟩)

private def bufferShape : Nat → JetType
  | 0 => chunkShape 0
  | k+1 => .Branch false (chunkShape (k+1)) (bufferShape k)

private def ctx8Shape : JetType :=
  .Branch false (bufferShape 5) (.Branch false (.Word 6#u32) (.Word 8#u32))

private def leafAt (k : Std.U16) : Option JetType :=
  match shapeAt k with
  | some .Unit => some .Unit
  | some (.Word n) => some (.Word n)
  | some .Buffer511 => some (bufferShape 8)
  | some .Ctx8 => some ctx8Shape
  | _ => none

private def rightAt (k : Std.U16) : Option JetType :=
  match shapeAt k with
  | some (.Prod a b) => (leafAt a).bind fun l => (leafAt b).map (.Branch false l)
  | some (.Sum a b) => (leafAt a).bind fun l => (leafAt b).map (.Branch true l)
  | _ => leafAt k

private def branchAt (s : Bool) (key a b : Std.U16) (left : Option JetType) : Option JetType :=
  if a < key then left.bind fun l => (rightAt b).map (.Branch s l)
  else none

-- The longest left spine is the input of point_verify_1.
private def treeAt : Nat → Std.U16 → Option JetType
  | 0, k => leafAt k
  | depth + 1, k =>
    match shapeAt k with
    | some (.Prod a b) => branchAt false k a b (treeAt depth a)
    | some (.Sum a b) => branchAt true k a b (treeAt depth a)
    | _ => leafAt k

def Represents (key : Std.U16) (t : JetType) := treeAt 3 key = some t

/-- Both descriptor shapes resolve and have the published widths. -/
theorem catalog_widths (i : Fin 368) :
    let d := descAt i.val i.isLt
    let size := fun k => (treeAt 3 k).map fun t => (jetTy t).bitSize
    size d.src = some (CORE_JET_IN_BITS.val[i.val]'(by rw [CORE_JET_IN_BITS.property]; exact i.isLt)).val ∧
    size d.tgt = some (CORE_JET_OUT_BITS.val[i.val]'(by rw [CORE_JET_OUT_BITS.property]; exact i.isLt)).val := by
  decide +revert +kernel

-- The streaming kernels use fixed frame offsets, even for an absent chunk.
private def ctx8Widths : Op → Option (Nat × Nat)
  | .Ctx8 .Init | .Ctx8 .TapdataInit => some (0, 830)
  | .Ctx8 (.Add n) => some (830 + 8 * n.val, 830)
  | .Ctx8 .AddBuffer511 => some (830 + 4097, 830)
  | .Ctx8 .Finalize => some (830, 256)
  | _ => none

theorem ctx8_widths (i : Fin 14) :
    let j := 310 + i.val
    have hj : j < 368 := by dsimp [j]; omega
    ctx8Widths (descAt j hj).op = some
      ((CORE_JET_IN_BITS.val[j]'(by rw [CORE_JET_IN_BITS.property]; exact hj)).val,
       (CORE_JET_OUT_BITS.val[j]'(by rw [CORE_JET_OUT_BITS.property]; exact hj)).val) := by
  decide +revert +kernel

theorem verify_shapes :
    Represents (descAt 0 (by decide)).src (.Word 0#u32) ∧
    Represents (descAt 0 (by decide)).tgt .Unit := by
  constructor <;> with_unfolding_all rfl

private theorem arrows (i : Fin CoreJet.count) :
    let e := CoreJet.entry i.val i.isLt
    let desc := descAt i.val (implemented i.isLt)
    (treeAt 3 desc.src).map jetTy = some e.src ∧
    (treeAt 3 desc.tgt).map jetTy = some e.tgt := by
  decide +revert +kernel

-- Independent wire-format check. The square root has a unit left arm.
private def secpArrow : Op → Option (Nat × Ty × Ty)
  | .Secp op =>
    let w := Ty.word 8
    let (src, tgt) := match op with
      | .FeAdd | .FeMultiply | .ScalarAdd | .ScalarMultiply => (Ty.prod w w, w)
      | .FeIsZero | .FeIsOdd | .ScalarIsZero => (w, Ty.two)
      | .FeSquareRoot => (w, Ty.sum .unit w)
      | _ => (w, w)
    some (op.ctorIdx, src, tgt)
  | _ => none

theorem secp_arrows (i : Fin 18) :
    let d := descAt (324 + i.val) (by omega)
    secpArrow d.op = (treeAt 3 d.src).bind fun s =>
      (treeAt 3 d.tgt).map fun t => (i.val, jetTy s, jetTy t) := by
  decide +revert +kernel

-- The same-width Jacobian and message products have different associations.
private def curveArrow : Op → Option (Nat × Ty × Ty)
  | .Curve op =>
    let w := Ty.word 8
    let a := Ty.prod w w
    let j := Ty.prod a w
    let c := Ty.prod Ty.two w
    let linear := fun p => Ty.prod (Ty.prod (Ty.prod w p) w) p
    let (src, tgt) := match op with
      | .GejInfinity => (Ty.unit, j)
      | .GejRescale => (Ty.prod j w, j)
      | .GejNormalize => (j, Ty.sum .unit a)
      | .GejNegate | .GejDouble => (j, j)
      | .GeNegate => (a, a)
      | .GejAdd => (Ty.prod j j, j)
      | .GejGeAddEx => (Ty.prod j a, Ty.prod w j)
      | .GejGeAdd => (Ty.prod j a, j)
      | .GejIsInfinity | .GejYIsOdd | .GejIsOnCurve => (j, Ty.two)
      | .GejEquiv => (Ty.prod j j, Ty.two)
      | .GejGeEquiv => (Ty.prod j a, Ty.two)
      | .GejXEquiv => (Ty.prod w j, Ty.two)
      | .GeIsOnCurve => (a, Ty.two)
      | .Decompress => (c, Ty.sum .unit a)
      | .Scale => (Ty.prod w j, j)
      | .Generate => (w, j)
      | .Swu | .HashToCurve => (w, a)
      | .LinearCombination1 => (Ty.prod (Ty.prod w j) w, j)
      | .LinearVerify1 => (linear a, Ty.unit)
      | .PointVerify1 => (linear c, Ty.unit)
      | .Bip0340Verify => (Ty.prod a a, Ty.unit)
      | .CheckSigVerify => (Ty.prod (Ty.prod w a) a, Ty.unit)
    some (op.ctorIdx, src, tgt)
  | _ => none

theorem curve_arrows (i : Fin 26) :
    let d := descAt (342 + i.val) (by omega)
    curveArrow d.op = (treeAt 3 d.src).bind fun s =>
      (treeAt 3 d.tgt).map fun t => (i.val, jetTy s, jetTy t) := by
  decide +revert +kernel

variable {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
  {ty_len : Std.Usize} {d : Fin ty_len.val → Ty}

private def branchTag (s : Bool) := if s then types.TY_SUM else types.TY_PROD

def IsJetType (wf : WfTyArena tys tmrs ty_len.val d) (idx : Std.U32) : JetType → Prop
  | .Unit => ∃ h : idx.val < ty_len.val, d ⟨idx.val, h⟩ = .unit
  | .Word n => TyIsWord tys ty_len.val wf.len_le_tys idx n.val
  | .Branch s a b => ∃ l r, IsTyTag tys ty_len.val wf.len_le_tys idx (branchTag s) l r ∧
      IsJetType wf l a ∧ IsJetType wf r b

private theorem split_shape (wf : WfTyArena tys tmrs ty_len.val d) (idx : Std.U32)
    (s : Bool) (a b : JetType) :
    (∃ e, node.ty_split tys ty_len idx (branchTag s) node.NodeError.InvalidType =
      ok (core.result.Result.Err e) ∧ ¬IsJetType wf idx (.Branch s a b)) ∨
    ∃ l r, node.ty_split tys ty_len idx (branchTag s) node.NodeError.InvalidType =
      ok (core.result.Result.Ok (l, r)) ∧
      (IsJetType wf idx (.Branch s a b) ↔ IsJetType wf l a ∧ IsJetType wf r b) := by
  obtain ⟨res, he, hs⟩ := ty_split_wf wf idx (branchTag s) node.NodeError.InvalidType
  rcases res with ⟨l, r⟩ | e
  · have ht : IsTyTag tys ty_len.val wf.len_le_tys idx (branchTag s) l r := hs
    refine .inr ⟨l, r, he, ?_, fun ⟨hl, hr⟩ => ⟨l, r, ht, hl, hr⟩⟩
    rintro ⟨_, _, ht', hl, hr⟩
    obtain ⟨rfl, rfl⟩ := ht.unique ht'
    exact ⟨hl, hr⟩
  · exact .inl ⟨e, he, fun ⟨l, r, h, _⟩ => hs l r h⟩

private theorem buffer_iff (wf : WfTyArena tys tmrs ty_len.val d) (idx exp : Std.U32)
    (k : Nat) (hk : exp.val = 3 + k) :
    jets.core.matches_buffer tys ty_len idx exp = ok true ↔ IsJetType wf idx (bufferShape k) := by
  have hc (k : Nat) (exp : Std.U32) (hk : exp.val = 3 + k) :
      chunkShape k = .Branch true .Unit (.Word exp) := by
    unfold chunkShape
    rw [← hk]
    congr 2
    exact UScalar.eq_of_val_eq (Nat.mod_eq_of_lt exp.hBounds)
  induction k generalizing idx exp with
  | zero =>
    have he : exp = 3#u32 := UScalar.eq_of_val_eq hk
    unfold jets.core.matches_buffer jets.core.matches_buffer_loop
    rw [loop.eq_def]
    dsimp only
    rw [jets.core.matches_buffer_loop.body, bufferShape, hc _ _ hk, he]
    rcases split_shape wf idx true .Unit (.Word 3#u32) with ⟨_, hp, hs⟩ | ⟨u, w, hp, hs⟩
    · simp only [branchTag, ↓reduceIte] at hp
      simp [hp, hs]
    · obtain ⟨a, hu, hu'⟩ := ty_is_unit_wf wf u
      obtain ⟨b, hw, hw', _⟩ := ty_is_word_refines wf w 3#u32
      simp only [branchTag, ↓reduceIte] at hp
      rw [hs]
      simp only [IsJetType, ← hu', ← hw']
      cases a <;> cases b <;> simp [hp, hu, hw]
  | succ k ih =>
    have hg : exp > 3#u32 := show 3 < exp.val by omega
    obtain ⟨next, he, he'⟩ := u32_sub_ok (x := exp) (y := 1#u32) (by change 1 ≤ exp.val; omega)
    change next.val = exp.val - 1 at he'
    unfold jets.core.matches_buffer jets.core.matches_buffer_loop
    rw [loop.eq_def]
    dsimp only
    rw [jets.core.matches_buffer_loop.body, if_pos hg, bufferShape, hc _ _ hk]
    rcases split_shape wf idx false (.Branch true .Unit (.Word exp)) (bufferShape k) with
      ⟨_, hp, hs⟩ | ⟨l, r, hp, hs⟩
    · change node.ty_split _ _ _ types.TY_PROD _ = _ at hp
      simp only [hp, bind_tc_ok, ok.injEq, Bool.false_eq_true, hs]
    change node.ty_split _ _ _ types.TY_PROD _ = _ at hp
    rw [hs, hp, bind_tc_ok]
    dsimp only [uncurry]
    rcases split_shape wf l true .Unit (.Word exp) with ⟨_, hq, hq'⟩ | ⟨u, w, hq, hq'⟩
    · change node.ty_split _ _ _ types.TY_SUM _ = _ at hq
      simp only [hq, bind_tc_ok, ok.injEq, Bool.false_eq_true, hq', false_and]
    change node.ty_split _ _ _ types.TY_SUM _ = _ at hq
    obtain ⟨a, hu, hu'⟩ := ty_is_unit_wf wf u
    obtain ⟨b, hw, hw', _⟩ := ty_is_word_refines wf w exp
    have hi := ih r next (by omega)
    rw [hq']
    simp only [← hi]
    simp only [IsJetType, ← hu', ← hw']
    cases a <;> cases b <;>
      simp only [hq, hu, hw, bind_tc_ok, Bool.false_eq_true, ↓reduceIte,
        if_neg (not_le_of_gt hg), he, ok.injEq, false_and, true_and]
    rfl

private theorem ctx8_iff (wf : WfTyArena tys tmrs ty_len.val d) (idx : Std.U32) :
    jets.core.matches_ctx8 tys ty_len idx = ok true ↔ IsJetType wf idx ctx8Shape := by
  unfold jets.core.matches_ctx8 ctx8Shape
  rcases split_shape wf idx false (bufferShape 5) (.Branch false (.Word 6#u32) (.Word 8#u32)) with
    ⟨_, hp, hs⟩ | ⟨l, r, hp, hs⟩
  · change node.ty_split _ _ _ types.TY_PROD _ = _ at hp
    simp only [hp, bind_tc_ok, ok.injEq, Bool.false_eq_true, hs]
  change node.ty_split _ _ _ types.TY_PROD _ = _ at hp
  rw [hs, hp, bind_tc_ok]
  dsimp only [uncurry]
  rcases split_shape wf r false (.Word 6#u32) (.Word 8#u32) with
    ⟨_, hq, hq'⟩ | ⟨i, j, hq, hq'⟩
  · change node.ty_split _ _ _ types.TY_PROD _ = _ at hq
    simp only [hq, bind_tc_ok, ok.injEq, Bool.false_eq_true, hq', and_false]
  change node.ty_split _ _ _ types.TY_PROD _ = _ at hq
  obtain ⟨a, ha⟩ := matches_buffer_total tys ty_len l 8#u32
  obtain ⟨b, hb, hb', _⟩ := ty_is_word_refines wf i 6#u32
  obtain ⟨c, hc, hc', _⟩ := ty_is_word_refines wf j 8#u32
  rw [hq', ← buffer_iff wf l 8#u32 5 rfl, ha]
  simp only [IsJetType, ← hb', ← hc']
  cases a <;> cases b <;> simp only [hq, hb, hc, bind_tc_ok, Bool.false_eq_true,
    ↓reduceIte, ok.injEq, false_and, true_and]

private theorem leaf_iff (wf : WfTyArena tys tmrs ty_len.val d) (idx : Std.U32)
    {k : Std.U16} {t : JetType} (rep : leafAt k = some t) :
    ∃ b, jets.core.matches_leaf tys ty_len idx k = ok b ∧
      jets.core.matches_type tys ty_len idx k = ok b ∧ (b = true ↔ IsJetType wf idx t) := by
  unfold jets.core.matches_type jets.core.matches_type_loop
  rw [loop.eq_def]
  unfold leafAt at rep
  split at rep
  · rename_i hk
    cases rep
    obtain ⟨b, hb, hs⟩ := ty_is_unit_wf wf idx
    refine ⟨b, ?_, ?_, hs⟩ <;>
      simp only [jets.core.matches_type_loop.body, shape_eq, hk, bind_tc_ok, jets.core.matches_leaf, hb]
  · rename_i n hk
    cases rep
    obtain ⟨b, hb, hs, _⟩ := ty_is_word_refines wf idx n
    refine ⟨b, ?_, ?_, hs⟩ <;>
      simp only [jets.core.matches_type_loop.body, shape_eq, hk, bind_tc_ok, jets.core.matches_leaf, hb]
  · rename_i hk
    cases rep
    obtain ⟨b, hb⟩ := matches_buffer_total tys ty_len idx 11#u32
    have h := buffer_iff wf idx 11#u32 8 rfl
    rw [hb, ok.injEq] at h
    refine ⟨b, ?_, ?_, h⟩ <;>
      simp only [jets.core.matches_type_loop.body, shape_eq, hk, bind_tc_ok, jets.core.matches_leaf, hb]
  · rename_i hk
    cases rep
    obtain ⟨b, hb⟩ := matches_ctx8_total tys ty_len idx
    have h := ctx8_iff wf idx
    rw [hb, ok.injEq] at h
    refine ⟨b, ?_, ?_, h⟩ <;>
      simp only [jets.core.matches_type_loop.body, shape_eq, hk, bind_tc_ok, jets.core.matches_leaf, hb]
  · contradiction

private theorem right_iff (wf : WfTyArena tys tmrs ty_len.val d) (idx : Std.U32)
    {k : Std.U16} {t : JetType} (rep : rightAt k = some t) :
    ∃ b, jets.core.matches_right tys ty_len idx k = ok b ∧ (b = true ↔ IsJetType wf idx t) := by
  unfold jets.core.matches_right
  rw [shape_eq, bind_tc_ok]
  unfold rightAt at rep
  split at rep
  case' h_1 => let s := false
  case' h_2 => let s := true
  case' h_3 =>
    obtain ⟨b, hb, _, hs⟩ := leaf_iff wf idx rep
    refine ⟨b, ?_, hs⟩
    cases h : shapeAt k with
    | none => exact hb
    | some sh => cases sh <;> first | exact hb | grind
  all_goals
    rename_i a b hk
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at rep
    obtain ⟨u, hu, v, hv, rfl⟩ := rep
    rw [hk]
    rcases split_shape wf idx s u v with ⟨_, hr, hs⟩ | ⟨l, r, hr, hs⟩
    · refine ⟨false, ?_, by simpa only [Bool.false_eq_true, false_iff] using hs⟩
      simp only [s, branchTag, Bool.false_eq_true, ↓reduceIte] at hr
      simp only [hr, bind_tc_ok]
    · obtain ⟨x, hx, _, hx'⟩ := leaf_iff wf l hu
      obtain ⟨y, hy, _, hy'⟩ := leaf_iff wf r hv
      simp only [s, branchTag, Bool.false_eq_true, ↓reduceIte] at hr
      refine ⟨x && y, ?_, ?_⟩
      · cases x <;> simp [hr, hx, hy]
      · rw [Bool.and_eq_true, hx', hy']; exact hs.symm

private theorem branch_iff (wf : WfTyArena tys tmrs ty_len.val d) (idx : Std.U32)
    (s : Bool) {k a b : Std.U16} {t : JetType} {left : Option JetType}
    (hk : shapeAt k = some (if s then TyShape.Sum a b else TyShape.Prod a b))
    (rep : branchAt s k a b left = some t)
    (ih : ∀ i u, left = some u →
      (jets.core.matches_type tys ty_len i a = ok true ↔ IsJetType wf i u)) :
    jets.core.matches_type tys ty_len idx k = ok true ↔ IsJetType wf idx t := by
  unfold branchAt at rep
  split at rep
  case isFalse => contradiction
  rename_i hlt
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at rep
  obtain ⟨u, hu, v, hv, rfl⟩ := rep
  unfold jets.core.matches_type jets.core.matches_type_loop
  rw [loop.eq_def]
  dsimp only
  rw [jets.core.matches_type_loop.body, shape_eq, hk, bind_tc_ok]
  rcases split_shape wf idx s u v with ⟨_, hr, hs⟩ | ⟨l, r, hr, hs⟩
  · rw [iff_false_intro hs]
    cases s <;> simp only [branchTag, Bool.false_eq_true, ↓reduceIte] at hr <;>
      simp only [Bool.false_eq_true, ↓reduceIte, if_neg (not_le_of_gt hlt), hr, bind_tc_ok, ok.injEq]
  · obtain ⟨z, hz, hrz⟩ := right_iff wf r hv
    have hleft := ih l u hu
    unfold jets.core.matches_type jets.core.matches_type_loop at hleft
    rw [hs, ← hleft, ← hrz]
    cases s <;> cases z <;>
      simp only [branchTag, Bool.false_eq_true, ↓reduceIte] at hr <;>
      simp only [Bool.false_eq_true, ↓reduceIte, if_neg (not_le_of_gt hlt),
        hr, bind_tc_ok, uncurry, hz, ok.injEq, and_false, and_true]

theorem ty_matches_shape (wf : WfTyArena tys tmrs ty_len.val d) (idx : Std.U32)
    {k : Std.U16} {t : JetType} (rep : Represents k t) :
    jets.core.matches_type tys ty_len idx k = ok true ↔ IsJetType wf idx t := by
  unfold Represents at rep
  generalize 3 = depth at rep
  induction depth generalizing idx k t with
  | zero =>
    obtain ⟨_, _, he, hs⟩ := leaf_iff wf idx rep
    rwa [he, ok.injEq]
  | succ depth ih =>
    rw [treeAt] at rep
    split at rep
    · exact branch_iff wf idx false ‹_› rep (fun i u h => ih i h)
    · exact branch_iff wf idx true ‹_› rep (fun i u h => ih i h)
    · obtain ⟨_, _, he, hs⟩ := leaf_iff wf idx rep
      rwa [he, ok.injEq]

private theorem IsJetType.denote {wf : WfTyArena tys tmrs ty_len.val d} {idx : Std.U32}
    {t : JetType} (ht : IsJetType wf idx t) :
    ∃ h : idx.val < ty_len.val, d ⟨idx.val, h⟩ = jetTy t := by
  induction t generalizing idx with
  | Unit => exact ht
  | Word n => exact TyIsWord.denote_eq wf _ _ ht
  | Branch s a b iha ihb =>
    obtain ⟨l, r, hp, hl, hr⟩ := ht
    obtain ⟨_, ha⟩ := iha hl
    obtain ⟨_, hb⟩ := ihb hr
    cases s
    · change IsTyTag _ _ _ _ types.TY_PROD _ _ at hp
      obtain ⟨h, _, _, hd⟩ := hp.prod_denote wf
      exact ⟨h, by rw [hd, ha, hb]; rfl⟩
    · change IsTyTag _ _ _ _ types.TY_SUM _ _ at hp
      obtain ⟨h, _, _, hd⟩ := hp.sum_denote wf
      exact ⟨h, by rw [hd, ha, hb]; rfl⟩

def cmrAt (i : Nat) (hi : i < 368) :=
  jets.catalog.CORE_JET_CMRS.val[i]'(by rw [jets.catalog.CORE_JET_CMRS.property]; exact hi)

private theorem push_cases (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (len : Std.Usize) (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (n : Std.Usize) (src tgt id : Std.U32) :
    let call := jets.core.node_push_core_jet tys tmrs len nodes roots n src tgt id
    let valid := fun hi : id.val < 368 =>
      jets.core.matches_type tys len src (descAt _ hi).src = ok true ∧
      jets.core.matches_type tys len tgt (descAt _ hi).tgt = ok true
    (call = ok (core.result.Result.Err node.NodeError.InvalidType, nodes, roots, n) ∧
      ∀ hi, ¬ valid hi) ∨
    ∃ hi, valid hi ∧ call = node.node_push_jet tys tmrs len nodes roots n src tgt id (cmrAt id.val hi) := by
  dsimp only
  unfold jets.core.node_push_core_jet
  rw [core_index_refines]
  split
  · rename_i hi
    have hidx : (UScalar.cast .Usize id).val < (368#usize).val := by
      rw [U32.cast_Usize_val_eq]; exact hi
    simp only [bind_tc_ok, array_index_eq _ _ hidx, U32.cast_Usize_val_eq]
    obtain ⟨bs, hs⟩ := matches_type_total tys len src (descAt _ hi).src
    obtain ⟨bt, ht⟩ := matches_type_total tys len tgt (descAt _ hi).tgt
    unfold descAt at hs ht ⊢
    cases bs <;> cases bt <;> simp [hs, ht, cmrAt, hi]
  · rename_i hi
    exact .inl ⟨rfl, fun h => (hi h).elim⟩

/-- Even malformed arenas cannot cause a panic or a partial update on failure. -/
theorem node_push_core_jet_total
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (src tgt id : Std.U32) :
    ∃ res ns rs n, jets.core.node_push_core_jet tys tmrs ty_len nodes roots node_len src tgt id =
      ok (res, ns, rs, n) ∧
      (∀ e, res = core.result.Result.Err e → ns = nodes ∧ rs = roots ∧ n = node_len) := by
  rcases push_cases tys tmrs ty_len nodes roots node_len src tgt id with
    ⟨he, _⟩ | ⟨hi, _, he⟩
  · exact ⟨_, _, _, _, he, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
  · rw [he]
    exact node_push_jet_total _ _ _ _ _ _ _ _ _ _

/-- Both concrete type indices match the catalog entry at this ID. -/
def HasCoreArrow (wf : WfTyArena tys tmrs ty_len.val d) (src tgt id : Std.U32) : Prop :=
  ∃ (hi : id.val < 368) (s t : JetType),
    Represents (descAt _ hi).src s ∧ Represents (descAt _ hi).tgt t ∧
    IsJetType wf src s ∧ IsJetType wf tgt t

/-- Across the entire executable catalog, exactly the matching arrows reach
the generic constructor with the indexed CMR. Rejection leaves the arena intact. -/
theorem node_push_core_jet_checked (wf : WfTyArena tys tmrs ty_len.val d)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (n : Std.Usize)
    (src tgt id : Std.U32) :
    let call := jets.core.node_push_core_jet tys tmrs ty_len nodes roots n src tgt id
    (¬ HasCoreArrow wf src tgt id ∧
      call = ok (core.result.Result.Err node.NodeError.InvalidType, nodes, roots, n)) ∨
    ∃ hi, HasCoreArrow wf src tgt id ∧
      call = node.node_push_jet tys tmrs ty_len nodes roots n src tgt id (cmrAt id.val hi) := by
  rcases push_cases tys tmrs ty_len nodes roots n src tgt id with
    ⟨he, hn⟩ | ⟨hi, ⟨hs, ht⟩, he⟩
  · refine .inl ⟨?_, he⟩
    rintro ⟨hi, _, _, rs, rt, hs, ht⟩
    exact hn hi ⟨(ty_matches_shape wf _ rs).mpr hs, (ty_matches_shape wf _ rt).mpr ht⟩
  · obtain ⟨a, b⟩ := catalog_widths ⟨id.val, hi⟩
    obtain ⟨s, rs, _⟩ := Option.map_eq_some_iff.mp a
    obtain ⟨t, rt, _⟩ := Option.map_eq_some_iff.mp b
    exact .inr ⟨hi, ⟨hi, s, t, rs, rt, (ty_matches_shape wf _ rs).mp hs,
      (ty_matches_shape wf _ rt).mp ht⟩, he⟩

/-- Lift a checked push to the typed specification for every specified jet.
The executable catalog also rejects every out-of-range ID. -/
theorem node_push_core_jet_refines (ty_len node_len : Std.Usize)
    {d : Fin ty_len.val → Ty} {nodes : Slice node.Node} {roots : Slice node.NodeRoots}
    {si ti : Fin node_len.val → Fin ty_len.val}
    {terms : (i : Fin node_len.val) → Simplicity.Term CoreJet (d (si i)) (d (ti i))}
    (wf : WfNodeArena CoreJet.jetRoot coreJetId tys tmrs ty_len.val d nodes roots node_len.val si ti terms)
    (src tgt id : Std.U32) (specified : id.val < 368 → id.val < CoreJet.count) :
    ∃ res ns rs n, jets.core.node_push_core_jet tys tmrs ty_len nodes roots node_len src tgt id =
      ok (res, ns, rs, n) ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (hs : src.val < ty_len.val) (ht : tgt.val < ty_len.val)
          (j : CoreJet (d ⟨src.val, hs⟩) (d ⟨tgt.val, ht⟩)),
          j.id = id.val ∧
          (∃ h : idx.val < rs.length, toBytesList (rs.val[idx.val]'h).cmr = j.cmr.toBytes) ∧
          PushOk CoreJet.jetRoot coreJetId tys tmrs ty_len.val d nodes roots node_len.val si ti terms
            idx ns rs n
            { op := node.OP_JET, left := 0#u32, right := 0#u32,
              src_ty := src, tgt_ty := tgt, aux0 := id, aux1 := 0#u32, aux2 := 0#u32 }
            ⟨src.val, hs⟩ ⟨tgt.val, ht⟩ (.jet j)
      | core.result.Result.Err _ =>
        ¬ (HasCoreArrow wf.wf_ty src tgt id ∧ HasCapacity nodes roots node_len) ∧
        PushErr CoreJet.jetRoot coreJetId tys tmrs ty_len.val d nodes roots node_len si ti terms
          ns rs n := by
  rcases node_push_core_jet_checked wf.wf_ty nodes roots node_len src tgt id with
    ⟨hn, he⟩ | ⟨hi, ⟨_, s, t, rs, rt, hs, ht⟩, he⟩
  · exact ⟨_, _, _, _, he, fun h => hn h.1, PushErr.of_hwf wf⟩
  obtain ⟨ha, hb⟩ := arrows ⟨id.val, specified hi⟩
  unfold Represents at rs rt
  simp only [rs, rt, Option.map_some, Option.some.injEq] at ha hb
  obtain ⟨hsrc, hsa⟩ := hs.denote
  obtain ⟨htgt, htb⟩ := ht.denote
  obtain ⟨j, hj⟩ : ∃ j : CoreJet (d ⟨src.val, hsrc⟩) (d ⟨tgt.val, htgt⟩), j.id = id.val := by
    rw [hsa, htb, ha, hb]; exact ⟨_, CoreJet.entry_id id.val (specified hi)⟩
  have hc : toBytesList (cmrAt id.val hi) = j.cmr.toBytes := by
    simpa only [cmrAt, hj] using core_jet_cmrs_getElem j
  obtain ⟨res, ns, rs, n, hp, hp'⟩ := node_push_jet_refines ty_len node_len wf src tgt id
    (cmrAt id.val hi) (fun _ _ => j) (fun _ _ => hc)
    (fun _ _ => UScalar.eq_of_val_eq ((coreJetId_val j).trans hj).symm)
  refine ⟨res, ns, rs, n, he.trans hp, ?_⟩
  cases res with
  | Err _ => exact ⟨fun ⟨_, h⟩ => hp'.1 ⟨hsrc, htgt, h⟩, hp'.2⟩
  | Ok idx =>
    obtain ⟨_, _, push⟩ := hp'
    refine ⟨hsrc, htgt, j, hj, ?_, push⟩
    obtain ⟨hlen, si', ti', terms', hidx, _, _, _, hsi, hti, hterm, hwf⟩ := push
    have hlt : node_len.val < n.val := by omega
    have hr := (hwf.entry_wf ⟨node_len.val, hlt⟩).2.2.2.2.2.1
    rw [hidx]
    refine ⟨Nat.lt_of_lt_of_le hlt hwf.len_le_roots, hr.trans ?_⟩
    have ht' : terms' ⟨node_len.val, hlt⟩ =
        castTerm (congrArg d hsi.symm) (congrArg d hti.symm) (.jet j) :=
      eq_of_heq (hterm.trans (castTerm_heq _ _ _).symm)
    rw [ht', cmr_castTerm]; rfl

end CoreNodes

/-! ### Panic freedom of the scalar kernels and cell codec -/

section Word

open jets.word jets.catalog

theorem valid_width_total (w : Std.U32) :
    ∃ b, valid_width w = ok b ∧ (b = true → w = 64#u32 ∨ w.val ≤ 32) := by
  unfold valid_width
  split <;> exact ⟨_, rfl, by first | decide | simp⟩

theorem read_uint_total (cells : Slice Std.U8) (r w : Std.U32) :
    ∃ v, read_uint cells r w = ok v := by
  obtain ⟨b, hb, hw⟩ := valid_width_total w
  unfold read_uint; rw [hb, bind_tc_ok]
  split
  · rename_i h
    split
    · obtain ⟨v, hv⟩ := read_u32_total cells r
      rw [hv, bind_tc_ok]
      cases v with
      | Err _ => exact ⟨_, rfl⟩
      | Ok hi =>
        obtain ⟨v, hv⟩ := read_u32_total cells ⟨r.bv + (32#u32).bv⟩
        simp only [u32_wrap_add, hv, bind_tc_ok]
        cases v <;> exact ⟨_, rfl⟩
    · rename_i hne
      obtain ⟨v, hv, _⟩ := read_be_refines cells r w ((hw h).resolve_left hne)
      rw [hv, bind_tc_ok]; cases v <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem read_words_total (cells : Slice Std.U8) (r w n : Std.U32) :
    ∃ v, read_words cells r w n = ok v := by
  unfold read_words
  simp only [u32_wrap_add, bind_tc_ok]
  let a : Std.U32 := ⟨r.bv + w.bv⟩
  let b : Std.U32 := ⟨a.bv + w.bv⟩
  obtain ⟨x, hx⟩ := read_uint_total cells r w
  obtain ⟨y, hy⟩ := read_uint_total cells a w
  obtain ⟨z, hz⟩ := read_uint_total cells b w
  obtain ⟨t, ht⟩ := read_uint_total cells ⟨b.bv + w.bv⟩ w
  unfold b a at *
  simp only [hx, hy, hz, ht, bind_tc_ok]
  split_ifs <;> repeat' first | exact ⟨_, rfl⟩ | split

theorem write_uint_loop_total (cells : Slice Std.U8) (pos left : Std.U32) (v : Std.U64) :
    ∃ p, write_uint_loop cells pos left v = ok p := by
  have hspec : write_uint_loop cells pos left v ⦃ fun _ => True ⦄ := by
    unfold write_uint_loop
    apply loop.spec_decr_nat (measure := fun (_, n, _) => n.val) (inv := fun _ => True)
    · rintro ⟨buf, n, x⟩ _
      unfold write_uint_loop.body
      dsimp only
      split
      · rename_i hn
        obtain ⟨k, hk, he⟩ := u32_sub_ok (x := n) (y := 1#u32) hn
        obtain ⟨res, out, hout⟩ := write_bit_total buf ⟨pos.bv + k.bv⟩ (UScalar.cast .U8 x)
        simp only [hk, u32_wrap_add, lift, hout, bind_tc_ok]
        cases res <;> simp [u64_shr_ok x 1#u32 (by decide)]
        change k.val = n.val - 1 at he
        change 0 < n.val at hn
        omega
      · simp
    · trivial
  obtain ⟨_, h, _⟩ := WP.spec_imp_exists hspec; exact ⟨_, h⟩

theorem write_uint_total (cells : Slice Std.U8) (pos w : Std.U32) (v : Std.U64) :
    ∃ p, write_uint cells pos w v = ok p := by
  obtain ⟨b, hb, _⟩ := valid_width_total w
  obtain ⟨_, _, hu⟩ := write_u32_total cells pos (UScalar.cast .U32 v)
  obtain ⟨_, hl⟩ := write_uint_loop_total cells pos w v
  simp only [write_uint, hb, slice_len_ok, range_fits_refines, bind_tc_ok, lift, hu, hl]
  split_ifs <;> exact ⟨_, rfl⟩

theorem width_mask_total (w : Std.U32) : ∃ v, width_mask w = ok v := by
  unfold width_mask; split
  · exact ⟨_, rfl⟩
  · rename_i h
    rw [u64_shl_ok _ w (Nat.lt_of_not_ge h), bind_tc_ok, u64_wrap_sub]; exact ⟨_, rfl⟩

theorem mul_u64_wide_total (x y : Std.U64) : ∃ p, mul_u64_wide x y = ok p := ⟨_, rfl⟩

theorem multiply_total (w : Std.U32) (x y z t : Std.U64) : ∃ p, multiply w x y z t = ok p := by
  unfold multiply
  split
  · obtain ⟨⟨hi, lo⟩, h⟩ := mul_u64_wide_total x y
    simp only [h, bind_tc_ok, u64_wrap_add, uncurry]
    split_ifs <;> exact ⟨_, rfl⟩
  · rename_i h
    simp only [u64_wrap_mul, u64_wrap_add, bind_tc_ok, u64_shr_ok _ w (Nat.lt_of_not_ge h)]
    exact ⟨_, rfl⟩

theorem less_total (x y : Std.U64) : ∃ b, less x y = ok b := ⟨_, rfl⟩

theorem add_total (mask x y : Std.U64) (c : Bool) : ∃ o, jets.word.add mask x y c = ok o := by
  simp only [jets.word.add, u64_wrap_add, u64_wrap_sub, bind_tc_ok, less]
  split_ifs <;> exact ⟨_, rfl⟩

theorem subtract_total (x y : Std.U64) (c : Bool) : ∃ o, subtract x y c = ok o := by
  simp only [subtract, u64_wrap_sub, bind_tc_ok, less]
  split_ifs <;> exact ⟨_, rfl⟩

theorem min_total (x y : Std.U64) : ∃ z, jets.word.min x y = ok z := by
  unfold jets.word.min; split <;> exact ⟨_, rfl⟩

theorem max_total (x y : Std.U64) : ∃ z, jets.word.max x y = ok z := by
  unfold jets.word.max; split <;> exact ⟨_, rfl⟩

theorem div_mod_total (x y : Std.U64) : ∃ p, div_mod x y = ok p := by
  obtain ⟨q, r, h, _⟩ := div_mod_refines x y
  exact ⟨(q, r), h⟩

theorem div_mod_128_64_loop_total (d r q : Std.U64) (n : Std.U32) :
    ∃ p, div_mod_128_64_loop d r q n = ok p := by
  have hspec : div_mod_128_64_loop d r q n ⦃ fun _ => True ⦄ := by
    unfold div_mod_128_64_loop
    apply loop.spec_decr_nat (measure := fun (_, _, left) => left.val) (inv := fun _ => True)
    · rintro ⟨x, y, left⟩ _
      unfold div_mod_128_64_loop.body
      dsimp only
      split
      · rename_i hn
        obtain ⟨k, hk, he⟩ := u32_sub_ok (x := left) (y := 1#u32) hn
        have hlt : k.val < left.val := by
          change k.val = left.val - 1 at he; change 0 < left.val at hn; omega
        simp only [u64_shr_ok _ 63#u32 (by decide), u64_shl_ok _ 1#u32 (by decide),
          u64_wrap_sub, bind_tc_ok, lift, hk]
        split_ifs <;> simp [hlt]
      · simp
    · trivial
  obtain ⟨_, h, _⟩ := WP.spec_imp_exists hspec; exact ⟨_, h⟩

theorem div_mod_128_64_total (hi lo d : Std.U64) :
    ∃ p, div_mod_128_64 hi lo d = ok p := by
  unfold div_mod_128_64
  split_ifs <;> first | exact ⟨_, rfl⟩ | exact div_mod_128_64_loop_total _ _ _ _

theorem eval_total (op : WordOp) (w : Std.U32) (c : Bool) (words : Std.U64 × Std.U64 × Std.U64 × Std.U64) :
    ∃ o, jets.word.eval op w c words = ok o := by
  rcases words with ⟨x, y, z, t⟩
  obtain ⟨mask, hm⟩ := width_mask_total w
  obtain ⟨⟨_, _⟩, hd⟩ := div_mod_total x y
  obtain ⟨⟨_, _⟩, hd'⟩ := div_mod_total y x
  obtain ⟨⟨_, _⟩, hw⟩ := div_mod_128_64_total x y z
  obtain ⟨a, ha⟩ := min_total x y
  obtain ⟨b, hb⟩ := max_total x y
  obtain ⟨d, hd''⟩ := min_total b z
  obtain ⟨_, he⟩ := max_total a d
  simp only [jets.word.eval, hm, bind_tc_ok, hd, hd', hw, ha, hb, hd'', he, uncurry]
  cases op <;> first
    | exact ⟨_, rfl⟩
    | exact add_total _ _ _ _
    | exact subtract_total _ _ _
    | exact multiply_total _ _ _ _ _
    | (dsimp only; split <;> exact ⟨_, rfl⟩)

private theorem bit_of_eq (b : Bool) : bit_of b = ok (if b then 1#u8 else 0#u8) := by
  cases b <;> rfl

theorem bit_of_total (b : Bool) : ∃ v, bit_of b = ok v := ⟨_, bit_of_eq b⟩

theorem write_tagged_total (buf : Slice Std.U8) (pos w : Std.U32) (b : Bool) (v : Std.U64) :
    ∃ p, write_tagged buf pos w b v = ok p := by
  obtain ⟨r, buf', hr⟩ := write_bit_total buf pos (if b then 1#u8 else 0#u8)
  simp only [write_tagged, bit_of_eq, hr, bind_tc_ok, u32_wrap_add]
  cases r with
  | Ok _ => exact write_uint_total _ _ _ _
  | Err _ => exact ⟨_, rfl⟩

theorem write_output_total (buf : Slice Std.U8) (pos w : Std.U32) (o : Output) :
    ∃ p, write_output buf pos w o = ok p := by
  cases o with
  | Word _ => exact write_uint_total _ _ _ _
  | Tagged _ _ => exact write_tagged_total _ _ _ _ _
  | Bit b =>
    obtain ⟨v, hv⟩ := bit_of_total b
    obtain ⟨_, _, h⟩ := write_bit_total buf pos v
    simp only [write_output, hv, bind_tc_ok]; exact ⟨_, h⟩
  | Pair x y =>
    obtain ⟨⟨r, _⟩, h⟩ := write_uint_total buf pos w x
    simp only [write_output, h, bind_tc_ok, uncurry, u32_wrap_add]
    cases r <;> first | exact ⟨_, rfl⟩ | exact write_uint_total _ _ _ _
  | Sequence b x =>
    obtain ⟨r, _, h⟩ := write_bit_total buf pos 1#u8
    simp only [write_output, h, bind_tc_ok, uncurry, u32_wrap_add]
    cases r <;> first | exact ⟨_, rfl⟩ | exact write_tagged_total _ _ _ _ _
  | Disabled =>
    obtain ⟨_, _, h⟩ := write_bit_total buf pos 0#u8; exact ⟨_, h⟩

theorem has_carry_total (op : WordOp) : ∃ b, has_carry op = ok b := by
  cases op <;> exact ⟨_, rfl⟩

theorem exec_word_jet_total (op : WordOp) (w n : Std.U32)
    (buf : Slice Std.U8) (r dst : Std.U32) :
    ∃ p, exec_word_jet op w n buf r dst = ok p := by
  have run (start bits : Std.U32) (c : Bool) :
      ∃ p, (do
        let args ← read_words buf start w bits
        match args with
        | core.result.Result.Ok v =>
          let out ← jets.word.eval op w c v
          write_output buf dst w out
        | core.result.Result.Err e => ok (core.result.Result.Err e, buf)) = ok p := by
    obtain ⟨res, h⟩ := read_words_total buf start w bits
    rw [h, bind_tc_ok]
    cases res with
    | Err _ => exact ⟨_, rfl⟩
    | Ok v =>
      obtain ⟨_, hv⟩ := eval_total op w c v
      simp only [hv, bind_tc_ok]; exact write_output_total _ _ _ _
  obtain ⟨b, hb⟩ := has_carry_total op
  unfold exec_word_jet; rw [hb, bind_tc_ok]; split
  · obtain ⟨v, hv⟩ := read_bit_total buf r
    simp only [hv, bind_tc_ok, u32_wrap_add, u32_wrap_sub]
    cases v with
    | Err _ => exact ⟨_, rfl⟩
    | Ok x => exact run _ _ (decide (x = 1#u8))
  · exact run _ _ false

end Word

/-! ### Panic freedom of the streaming SHA-256 jets -/

section Ctx8

open jets.ctx8

private theorem total_of_spec {α : Type} {f : RustM α} (h : f ⦃ fun _ => True ⦄) :
    ∃ v, f = ok v :=
  let ⟨_, he, _⟩ := WP.spec_imp_exists h; ⟨_, he⟩

theorem add_n_loop_total (s : Array Std.U32 8#usize) (b : Array Std.U8 64#usize)
    (count : Std.U64) (cells : Slice Std.U8) (pos n : Std.U32) :
    ∃ p, add_n_loop s b count cells pos n = ok p := by
  apply total_of_spec
  unfold add_n_loop
  apply loop.spec_decr_nat (measure := fun (_, _, _, _, k) => k.val) (inv := fun _ => True)
  · rintro ⟨h, block, len, r, k⟩ _
    unfold add_n_loop.body
    dsimp only
    split
    case isFalse => simp
    obtain ⟨v, hv, _⟩ := read_be_refines cells r 8#u32 (by decide)
    rw [hv, bind_tc_ok]
    cases v with
    | Err _ => simp
    | Ok byte =>
      dsimp only
      rw [show lift (UScalar.cast .U8 byte) = ok _ from rfl, bind_tc_ok, ← bind_assoc]
      apply WP.spec_bind (block_index len)
      intro off hoff
      unfold Array.index_mut_usize
      step
      simp only [u64_wrap_add, bind_tc_ok]
      obtain ⟨j, hj, he⟩ := u32_sub_ok (x := k) (y := 1#u32) ‹k > 0#u32›
      change j.val = k.val - 1 at he
      have hk : 0 < k.val := ‹k > 0#u32›
      split
      case' isTrue => step
      all_goals
        simp [hj, u32_wrap_add]; omega
  · trivial

theorem add_n_total (ctx : Sha256Ctx8) (cells : Slice Std.U8) (pos n : Std.U32) :
    ∃ p, add_n ctx cells pos n = ok p := by
  obtain ⟨⟨_, _, _, _⟩, h⟩ := add_n_loop_total ctx.h ctx.block ctx.bytes cells pos n
  have hs : (1#u64 <<< 61#i32) = ok (2305843009213693952#u64) := rfl
  simp only [add_n, lift, u64_wrap_add, hs, h, bind_tc_ok]
  split <;> exact ⟨_, rfl⟩

private theorem chunk_step (n : Std.U32) (hn : n > 0#u32) :
    ∃ width half, (n <<< 3#u32) = ok width ∧ (n / 2#u32) = ok half ∧ half.val < n.val := by
  obtain ⟨k, hk, he⟩ := u32_div_ok n (y := 2#u32) (by decide)
  refine ⟨⟨n.bv.shiftLeft 3⟩, k, rfl, hk, ?_⟩
  change k.val = n.val / 2 at he
  change 0 < n.val at hn
  omega

theorem add_buffer_total (ctx : Sha256Ctx8) (cells : Slice Std.U8) (pos chunk : Std.U32) :
    ∃ p, add_buffer ctx cells pos chunk = ok p := by
  apply total_of_spec
  unfold add_buffer add_buffer_loop
  apply loop.spec_decr_nat (measure := fun (_, _, n) => n.val) (inv := fun _ => True)
  · rintro ⟨c, r, n⟩ _
    unfold add_buffer_loop.body
    dsimp only
    split
    case isFalse => simp
    obtain ⟨_, _, hw, hd, hlt⟩ := chunk_step n ‹_›
    obtain ⟨tag, ht⟩ := read_bit_total cells r
    obtain ⟨⟨res, _⟩, ha⟩ := add_n_total c cells ⟨r.bv + (1#u32).bv⟩ n
    cases tag <;> simp only [ht, u32_wrap_add, bind_tc_ok]
    · simp only [ha, bind_tc_ok, uncurry]
      split <;> cases res <;> simp [hw, hd, hlt]
    · simp
  · trivial

theorem read_ctx8_total (cells : Slice Std.U8) (r : Std.U32) :
    ∃ res, read_ctx8 cells r = ok res := by
  obtain ⟨v, hv⟩ := read_uint_total cells ⟨r.bv + (510#u32).bv⟩ 64#u32
  obtain ⟨h, hh⟩ := read_u32s_8_total cells ⟨r.bv + (574#u32).bv⟩
  have hs : (1#u64 <<< 55#i32) = ok (36028797018963968#u64) := rfl
  simp only [read_ctx8, u32_wrap_add, hv, hs, hh, bind_tc_ok]
  rcases v with blocks | _
  case Err => exact ⟨_, rfl⟩
  dsimp only
  split
  · exact ⟨_, rfl⟩
  rcases h with state | _
  case Err => exact ⟨_, rfl⟩
  obtain ⟨⟨res, _⟩, ha⟩ := add_buffer_total
    ⟨state, Array.repeat 64#usize 0#u8, ⟨blocks.bv.shiftLeft (6#u32).val⟩⟩ cells r 32#u32
  simp only [u64_shl_ok _ 6#u32 (by decide), ha, bind_tc_ok, uncurry]
  cases res <;> exact ⟨_, rfl⟩

theorem write_chunk_total (cells : Slice Std.U8) (pos : Std.U32) (block : Array Std.U8 64#usize)
    (off n : Std.U32) : ∃ p, write_chunk cells pos block off n = ok p := by
  apply total_of_spec
  unfold write_chunk write_chunk_loop
  apply loop.spec_decr_nat (measure := fun (_, _, _, k) => k.val) (inv := fun _ => True)
  · rintro ⟨buf, w, i, k⟩ _
    unfold write_chunk_loop.body
    dsimp only
    split
    case isFalse => simp
    rename_i hk
    obtain ⟨j, hj, he⟩ := u32_sub_ok (x := k) (y := 1#u32) hk
    change 0 < k.val at hk
    change j.val = k.val - 1 at he
    step as ⟨idx, hidx⟩
    simp only [lift, bind_tc_ok]
    step as ⟨_, byte, _⟩
    obtain ⟨⟨res, _⟩, hw⟩ := write_uint_total buf w 8#u32 (UScalar.cast .U64 byte)
    cases res <;> simp [hw, u32_wrap_add, hj]
    omega
  · trivial

theorem write_ctx8_total (cells : Slice Std.U8) (w : Std.U32) (ctx : Sha256Ctx8) :
    ∃ p, write_ctx8 cells w ctx = ok p := by
  apply total_of_spec
  unfold write_ctx8 write_ctx8_loop
  apply loop.spec_decr_nat (measure := fun (_, _, _, n) => n.val) (inv := fun _ => True)
  · rintro ⟨buf, pos, off, n⟩ _
    simp only [write_ctx8_loop.body, lift, bind_tc_ok]
    split
    · obtain ⟨_, _, hw, hd, hlt⟩ := chunk_step n ‹_›
      obtain ⟨yes, next, hy⟩ := write_bit_total buf pos 1#u8
      obtain ⟨no, _, hn⟩ := write_bit_total buf pos 0#u8
      obtain ⟨⟨res, _⟩, hc⟩ := write_chunk_total next ⟨pos.bv + (1#u32).bv⟩ ctx.block off n
      split
      · cases yes <;> simp only [hy, u32_wrap_add, bind_tc_ok, uncurry, hc]
        · cases res <;> simp [hw, hd, hlt]
        · simp
      · cases no <;> simp [hn, hw, hd, hlt, u32_wrap_add]
    · simp only [u64_shr_ok _ 6#u32 (by decide), bind_tc_ok]
      obtain ⟨⟨res, next⟩, hc⟩ := write_uint_total buf pos 64#u32
        ⟨ctx.bytes.bv.ushiftRight (6#u32).val⟩
      obtain ⟨_, _, hh⟩ := write_u32s_8_total next ⟨pos.bv + (64#u32).bv⟩ ctx.h
      cases res <;> simp only [hc, u32_wrap_add, bind_tc_ok, uncurry, hh] <;> simp
  · trivial

private theorem write_after_add_total (cells : Slice Std.U8) (w : Std.U32)
    {add : RustM (core.result.Result Unit jets.JetError × Sha256Ctx8)} (h : ∃ p, add = ok p) :
    ∃ p, (do
      let (res, ctx) ← add
      match res with
      | .Ok _ => write_ctx8 cells w ctx
      | .Err _ => ok (res, cells)) = ok p := by
  obtain ⟨⟨res, _⟩, he⟩ := h
  cases res <;> rw [he, bind_tc_ok]
  · exact write_ctx8_total _ _ _
  · exact ⟨_, rfl⟩

theorem exec_ctx8_total (op : Ctx8Op) (cells : Slice Std.U8) (r w : Std.U32) :
    ∃ p, exec_ctx8 op cells r w = ok p := by
  obtain ⟨v, hv⟩ := read_ctx8_total cells r
  cases op with
  | Init => exact write_ctx8_total _ _ _
  | TapdataInit =>
    simp only [exec_ctx8, lift, bind_tc_ok]
    apply total_of_spec
    apply WP.spec_bind (WP.exists_imp_spec (bip340_tag_refines _))
    intro state _
    obtain ⟨_, h⟩ := write_ctx8_total cells w ⟨state, Array.repeat 64#usize 0#u8, 64#u64⟩
    simp [h]
  | Add n | AddBuffer511 | Finalize =>
    simp only [exec_ctx8, hv, bind_tc_ok, u32_wrap_add]
    rcases v with c | _
    case Err => exact ⟨_, rfl⟩
    dsimp only
    first
    | exact write_after_add_total cells w (add_n_total _ _ _ _)
    | exact write_after_add_total cells w (add_buffer_total _ _ _ _)
    | obtain ⟨out, hf⟩ := finalize_total c.h c.block c.bytes
      obtain ⟨_, _, hw⟩ := write_u32s_8_total cells w out
      rw [hf, bind_tc_ok]
      exact ⟨_, hw⟩

end Ctx8

/-! ### Panic freedom of bit windows, shifts and wide equality -/

section Window

open jets.window

theorem copy_loop_total (src : Slice Std.U8) (r : Std.U32) (dst : Slice Std.U8)
    (w n i : Std.U32) : ∃ p, copy_loop src r dst w n i = ok p := by
  have hspec : copy_loop src r dst w n i ⦃ fun _ => True ⦄ := by
    unfold copy_loop
    apply loop.spec_decr_nat (measure := fun (_, j) => n.val - j.val) (inv := fun _ => True)
    · rintro ⟨buf, j⟩ _
      unfold copy_loop.body
      dsimp only
      split
      · rename_i hj
        obtain ⟨next, hn, he⟩ := u32_succ_of_lt hj
        obtain ⟨bit, hb⟩ := read_bit_total src ⟨r.bv + j.bv⟩
        simp only [u32_wrap_add, hb, bind_tc_ok]
        cases bit with
        | Err _ => simp
        | Ok b =>
          obtain ⟨res, _, hw⟩ := write_bit_total buf ⟨w.bv + j.bv⟩ b
          simp only [hw, bind_tc_ok, uncurry]
          cases res <;> simp [hn]
          change j.val < n.val at hj
          omega
      · simp
    · trivial
  obtain ⟨_, h, _⟩ := WP.spec_imp_exists hspec; exact ⟨_, h⟩

theorem copy_total (src : Slice Std.U8) (r : Std.U32) (dst : Slice Std.U8) (w n : Std.U32) :
    ∃ p, jets.window.copy src r dst w n = ok p :=
  copy_loop_total src r dst w n 0#u32

theorem layout_total (op : WindowOp) (n m : Std.U32) (buf : Slice Std.U8) (r : Std.U32) :
    ∃ p, layout op n m buf r = ok p := by
  cases op <;> simp only [layout, u32_wrap_sub, u32_wrap_add, bind_tc_ok] <;> try exact ⟨_, rfl⟩
  all_goals
    rw [read_bit_refines]
    split <;> simp only [bind_tc_ok] <;> first | exact ⟨_, rfl⟩ | split <;> exact ⟨_, rfl⟩

theorem exec_window_total (op : WindowOp) (n m : Std.U32) (buf : Slice Std.U8) (r w : Std.U32) :
    ∃ p, exec_window op n m buf r w = ok p := by
  obtain ⟨params, hp⟩ := layout_total op n m buf r
  unfold exec_window; rw [hp, bind_tc_ok]
  rcases params with ⟨start, skip, fill⟩ | _
  · obtain ⟨⟨res, _⟩, h⟩ := copy_total buf r (Array.to_slice (Array.repeat 12#usize fill)) start n
    simp only [lift, Array.to_slice_mut, bind_tc_ok, uncurry, h]
    cases res <;> first | exact ⟨_, rfl⟩ | exact copy_total _ _ _ _ _
  · exact ⟨_, rfl⟩

theorem shift_total (op : ShiftOp) (width count : Std.U32) (x : Std.U64) (fill : Bool) :
    ∃ v, jets.window.shift op width count x fill = ok v := by
  unfold jets.window.shift
  split
  · exact ⟨_, rfl⟩
  rename_i hn
  split
  · exact ⟨_, rfl⟩
  rename_i hw
  have hw' : width.val ≤ 64 := Nat.le_of_not_gt hw
  have hp : 0 < width.val := Nat.pos_of_ne_zero (fun h => hn ((u32_eq_iff _ _).mpr h))
  obtain ⟨k, hk, hkval⟩ := u32_rem_ok count hp
  have hlt : k.val < width.val := hkval.trans_lt (Nat.mod_lt _ hp)
  obtain ⟨d, hd, _⟩ := u32_sub_ok hlt.le
  obtain ⟨s, hs, hval⟩ := u32_rem_ok d (y := 64#u32) (by decide)
  have hs64 : s.val < 64 := hval.trans_lt (Nat.mod_lt _ (by decide))
  have hk64 := Nat.lt_of_lt_of_le hlt hw'
  obtain ⟨mask, hm⟩ := width_mask_total width
  cases op <;> simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte, hk, hd, hs,
    u64_shl_ok x k hk64, u64_shr_ok x k hk64, u64_shl_ok x s hs64, u64_shr_ok x s hs64, hm]
  all_goals
    first
    | split <;> exact ⟨_, rfl⟩
    | cases fill <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok, lift] <;> split
      all_goals
        first
        | exact ⟨_, rfl⟩
        | have hc : count.val < 64 := Nat.lt_of_lt_of_le (Nat.lt_of_not_ge ‹¬count ≥ width›) hw'
          simp only [u64_shl_ok _ count hc, u64_shr_ok _ count hc, bind_tc_ok]
          exact ⟨_, rfl⟩

theorem exec_shift_total (op : ShiftOp) (width : Std.U32) (buf : Slice Std.U8) (r w : Std.U32) :
    ∃ p, exec_shift op width buf r w = ok p := by
  have run (pos : Std.U32) (fill : Bool) :
      ∃ p, (do
        let bits ← if width ≤ 16#u32 then ok 4#u32 else ok 8#u32
        let amt ← jets.read_be buf pos bits
        match amt with
        | core.result.Result.Ok k =>
          let start ← core.num.U32.wrapping_add pos bits
          let arg ← jets.word.read_uint buf start width
          match arg with
          | core.result.Result.Ok v =>
            let out ← jets.window.shift op width k v fill
            jets.word.write_uint buf w width out
          | core.result.Result.Err e => ok (core.result.Result.Err e, buf)
        | core.result.Result.Err e => ok (core.result.Result.Err e, buf)) = ok p := by
    let bits := if width ≤ 16#u32 then 4#u32 else 8#u32
    have hb : (if width ≤ 16#u32 then ok 4#u32 else ok 8#u32) = ok bits := by
      unfold bits; split <;> rfl
    obtain ⟨a, ha, _⟩ := read_be_refines buf pos bits (by unfold bits; split <;> decide)
    obtain ⟨b, h⟩ := read_uint_total buf ⟨pos.bv + bits.bv⟩ width
    simp only [hb, ha, u32_wrap_add, h, bind_tc_ok]
    cases a with
    | Err _ => exact ⟨_, rfl⟩
    | Ok k =>
      cases b with
      | Err _ => exact ⟨_, rfl⟩
      | Ok v =>
        obtain ⟨_, hv⟩ := shift_total op width k v fill
        simp only [hv, bind_tc_ok]; exact write_uint_total _ _ _ _
  cases op <;> simp only [exec_shift, bind_tc_ok, Bool.false_eq_true, ↓reduceIte] <;>
    try exact run r false
  all_goals
    obtain ⟨b, h⟩ := read_bit_total buf r
    rw [h, bind_tc_ok]
    cases b with
    | Err _ => exact ⟨_, rfl⟩
    | Ok v =>
      simp only [u32_wrap_add, bind_tc_ok]
      exact run _ (decide (v = 1#u8))

theorem exec_eq_256_loop_total (x y : Array Std.U32 8#usize) (diff : Std.U32) (i : Std.Usize) :
    ∃ v, exec_eq_256_loop x y diff i = ok v := by
  have hspec : exec_eq_256_loop x y diff i ⦃ fun _ => True ⦄ := by
    unfold exec_eq_256_loop
    apply loop.spec_decr_nat (measure := fun (_, j) => 8 - j.val) (inv := fun _ => True)
    · rintro ⟨d, j⟩ _
      unfold exec_eq_256_loop.body
      dsimp only
      split
      · rename_i hj
        have hlt : j.val < 8 := hj
        obtain ⟨next, hn, he⟩ := usize_add_ok (x := j) (y := 1#usize)
          (usize_small_le_max (by change j.val + 1 ≤ 4294967295; omega))
        change next.val = j.val + 1 at he
        simp only [array_index_eq x j hj, array_index_eq y j hj, hn, lift, bind_tc_ok, WP.spec_ok]
        exact ⟨trivial, by omega⟩
      · simp
    · trivial
  obtain ⟨_, h, _⟩ := WP.spec_imp_exists hspec; exact ⟨_, h⟩

theorem exec_eq_256_total (buf : Slice Std.U8) (r w : Std.U32) :
    ∃ p, exec_eq_256 buf r w = ok p := by
  obtain ⟨a, ha⟩ := read_u32s_8_total buf r
  obtain ⟨b, hb⟩ := read_u32s_8_total buf ⟨r.bv + (256#u32).bv⟩
  simp only [exec_eq_256, ha, hb, u32_wrap_add, bind_tc_ok]
  rcases a with x | _
  · rcases b with y | _
    · obtain ⟨_, hd⟩ := exec_eq_256_loop_total x y 0#u32 0#usize
      simp only [hd, bind_tc_ok]
      split <;> exact let ⟨_, _, h⟩ := write_bit_total _ _ _; ⟨_, h⟩
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

end Window

/-! ### 6. Pure leaf jet functions: refinement and panic-freedom -/

private theorem add_carries_refines (x y : Std.U32) :
    jets.core.add_carries x y = ok (decide (2 ^ 32 ≤ x.bv.toNat + y.bv.toNat)) := by
  unfold jets.core.add_carries
  have hy := u32_val_le_max y; rw [u32_max_eq] at hy
  obtain ⟨z, hz, hz_val⟩ := u32_sub_ok (x := core.num.U32.MAX) (y := y) (by rw [u32_max_val]; exact hy)
  rw [hz, bind_tc_ok]; congr 1; rw [decide_eq_decide]
  show z.val < x.val ↔ 2 ^ 32 ≤ x.bv.toNat + y.bv.toNat
  rw [hz_val, u32_max_val]; change 4294967295 - y.val < x.val ↔ 4294967296 ≤ x.val + y.val; omega

theorem add_carries_total (x y : Std.U32) : ∃ b, jets.core.add_carries x y = ok b :=
  ⟨_, add_carries_refines x y⟩

theorem jet_add_32_refines (x y : Std.U32) :
    jets.core.jet_add_32 x y =
      ok (decide (2 ^ 32 ≤ x.bv.toNat + y.bv.toNat), ⟨x.bv + y.bv⟩) := by
  unfold jets.core.jet_add_32
  obtain ⟨s, hs, hsbv⟩ := wrapping_add_bv x y
  rw [add_carries_refines, bind_tc_ok, hs, bind_tc_ok]
  have hs_eq : s = ⟨x.bv + y.bv⟩ := by cases s; subst hsbv; rfl
  rw [hs_eq]

theorem jet_add_32_total (x y : Std.U32) : ∃ res, jets.core.jet_add_32 x y = ok res :=
  ⟨_, jet_add_32_refines x y⟩

theorem jet_full_add_32_refines (c : Bool) (x y : Std.U32) :
    jets.core.jet_full_add_32 c x y =
      ok (decide (2 ^ 32 ≤ x.bv.toNat + y.bv.toNat + if c then 1 else 0),
          ⟨x.bv + y.bv + if c then 1#32 else 0#32⟩) := by
  unfold jets.core.jet_full_add_32
  set z : Std.U32 := if c then 1#u32 else 0#u32
  have hz : (if c then ok 1#u32 else ok 0#u32 : RustM Std.U32) = ok z := by cases c <;> rfl
  have hz_bv : z.bv = if c then 1#32 else 0#32 := by cases c <;> rfl
  have hz_nat : z.bv.toNat = if c then 1 else 0 := by cases c <;> decide
  obtain ⟨s, hs, hsbv⟩ := wrapping_add_bv x y
  obtain ⟨t, ht, htbv⟩ := wrapping_add_bv s z
  have ht_eq : t = ⟨x.bv + y.bv + if c then 1#32 else 0#32⟩ := by
    cases t; exact congrArg UScalar.mk (by simpa [hsbv, hz_bv] using htbv)
  rw [hz, bind_tc_ok, hs, bind_tc_ok, add_carries_refines, bind_tc_ok]
  have hcarry :
      (if decide (2 ^ 32 ≤ x.bv.toNat + y.bv.toNat) = true then ok true
       else jets.core.add_carries s z) =
      ok (decide (2 ^ 32 ≤ x.bv.toNat + y.bv.toNat + if c then 1 else 0)) := by
    by_cases h1 : 2 ^ 32 ≤ x.bv.toNat + y.bv.toNat
    · simp only [decide_eq_true h1, ↓reduceIte, ok.injEq]; exact (decide_eq_true (by omega)).symm
    · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte, add_carries_refines, ok.injEq]
      rw [hsbv, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega), hz_nat]
  rw [hcarry, bind_tc_ok, ht, bind_tc_ok, ht_eq]

theorem jet_full_add_32_total (c : Bool) (x y : Std.U32) :
    ∃ res, jets.core.jet_full_add_32 c x y = ok res := ⟨_, jet_full_add_32_refines c x y⟩

theorem jet_eq_32_refines (x y : Std.U32) : jets.core.jet_eq_32 x y = ok (x.bv == y.bv) := by
  unfold jets.core.jet_eq_32; congr 1
  cases x with | mk xb => cases y with | mk yb => by_cases h : xb = yb <;> simp [h]

theorem jet_eq_32_total (x y : Std.U32) : ∃ res, jets.core.jet_eq_32 x y = ok res := ⟨_, rfl⟩
theorem jet_and_32_refines (x y : Std.U32) : jets.core.jet_and_32 x y = ok ⟨x.bv &&& y.bv⟩ := rfl
theorem jet_and_32_total (x y : Std.U32) : ∃ res, jets.core.jet_and_32 x y = ok res := ⟨_, rfl⟩
theorem jet_or_32_refines (x y : Std.U32) : jets.core.jet_or_32 x y = ok ⟨x.bv ||| y.bv⟩ := rfl
theorem jet_or_32_total (x y : Std.U32) : ∃ res, jets.core.jet_or_32 x y = ok res := ⟨_, rfl⟩
theorem jet_xor_32_refines (x y : Std.U32) : jets.core.jet_xor_32 x y = ok ⟨x.bv ^^^ y.bv⟩ := rfl
theorem jet_xor_32_total (x y : Std.U32) : ∃ res, jets.core.jet_xor_32 x y = ok res := ⟨_, rfl⟩

theorem jet_ch_32_refines (x y z : Std.U32) :
    ∃ r, jets.core.jet_ch_32 x y z = ok r ∧ r.bv = Simplicity.SHA256.ch x.bv y.bv z.bv :=
  ch_refines x y z

theorem jet_ch_32_total (x y z : Std.U32) : ∃ res, jets.core.jet_ch_32 x y z = ok res :=
  let ⟨r, hr, _⟩ := jet_ch_32_refines x y z; ⟨r, hr⟩

theorem jet_maj_32_refines (x y z : Std.U32) :
    ∃ r, jets.core.jet_maj_32 x y z = ok r ∧ r.bv = Simplicity.SHA256.maj x.bv y.bv z.bv :=
  maj_refines x y z

theorem jet_maj_32_total (x y z : Std.U32) : ∃ res, jets.core.jet_maj_32 x y z = ok res :=
  let ⟨r, hr, _⟩ := jet_maj_32_refines x y z; ⟨r, hr⟩

theorem jet_sha_256_block_refines (h : Array Std.U32 8#usize) (block : Array Std.U8 64#usize) :
    ∃ r, jets.core.jet_sha_256_block h block = ok r ∧
      toHash256 r = Simplicity.SHA256.compressBytes (toHash256 h) (toBytesList block) :=
  compress_refines h block

theorem jet_sha_256_block_total (h : Array Std.U32 8#usize) (block : Array Std.U8 64#usize) :
    ∃ res, jets.core.jet_sha_256_block h block = ok res :=
  let ⟨r, hr, _⟩ := jet_sha_256_block_refines h block; ⟨r, hr⟩

/-! ### 7. Composite I/O helpers & headline `exec_core_jet_refines` -/

open jets.word

private theorem ctx8_dispatch {B : Ty} {cells : Slice Std.U8} {w : Std.U32}
    {act : RustM (core.result.Result Unit jets.JetError × Slice Std.U8)}
    {value : Option B.Sem} (h : Ctx8Result cells w act value) (bits : Std.U32) :
    ∃ res cells', (do
        let (buf, result) ← (do let (result, buf) ← act; ok (buf, result))
        match result with
        | .Ok _ => ok (core.result.Result.Ok bits, buf)
        | .Err e => ok (core.result.Result.Err e, buf)) = ok (res, cells') ∧
      match (generalizing := false) value with
      | none => res = core.result.Result.Err jets.JetError.Failed ∧ cells' = cells
      | some b => res = core.result.Result.Ok bits ∧ cells'.length = cells.length ∧
          CellsMatch cells' w.val (Simplicity.BitMachine.encode b) ∧
          ∀ q, (q < w.val ∨ w.val + B.bitSize ≤ q) → bitAt cells' q = bitAt cells q := by
  cases value with
  | none =>
    rw [Ctx8Result] at h
    rw [h]; exact ⟨_, _, rfl, rfl, rfl⟩
  | some b =>
    obtain ⟨buf, he, hl, hc, hf⟩ := h
    rw [he]; exact ⟨_, _, rfl, rfl, hl, hc, hf⟩

/-- **Headline Core-Jet Functional Refinement**:
for any core jet `j : CoreJet A B` and semantic input `a : A.Sem` encoded MSB-first
at `[r, r + A.bitSize)` with valid read/write cell bounds (ranges may overlap):
- if `j.eval a = none` (false assertion or counter overflow), `exec_core_jet` returns
  `Err JetError.Failed` leaving `cells` untouched;
- if `j.eval a = some b`, `exec_core_jet` returns `Ok B.bitSize` preserving
  `cells.length`, writing `BitMachine.encode b` to `[w, w + B.bitSize)`, and
  preserving every bit cell outside `[w, w + B.bitSize)`. -/
theorem exec_core_jet_refines {A B : Simplicity.Ty} (j : Simplicity.CoreJet A B)
    (cells : Slice Std.U8) (r w : Std.U32) (a : A.Sem)
    (hr : r.val + A.bitSize ≤ min (8 * cells.length) U32.max)
    (hw : w.val + B.bitSize ≤ min (8 * cells.length) U32.max)
    (hin : CellsMatch cells r.val (Simplicity.BitMachine.encode a)) :
    ∃ res cells',
      jets.core.exec_core_jet (coreJetId j) cells r w = ok (res, cells') ∧
      match j.eval a with
      | none =>
          res = core.result.Result.Err jets.JetError.Failed ∧ cells' = cells
      | some b =>
          res = core.result.Result.Ok (UScalar.ofNat B.bitSize (coreJet_outBits_cMax j)) ∧
          cells'.length = cells.length ∧
          CellsMatch cells' w.val (Simplicity.BitMachine.encode b) ∧
          ∀ q, (q < w.val ∨ w.val + B.bitSize ≤ q) → bitAt cells' q = bitAt cells q := by
  have hin_val : (UScalar.ofNat A.bitSize (coreJet_inBits_cMax j)).val = A.bitSize := rfl
  have hout_val : (UScalar.ofNat B.bitSize (coreJet_outBits_cMax j)).val = B.bitSize := rfl
  obtain ⟨hop, hwidth⟩ := Prod.mk.inj (descriptor_op j)
  unfold jets.core.exec_core_jet
  simp only [core_jet_in_bits_refines j, core_jet_out_bits_refines j, slice_len_ok,
    range_fits_refines, Slice.len_val, hin_val, hout_val, decide_eq_true hr, decide_eq_true hw,
    descriptor_refines j, hop, hwidth, bind_tc_ok, ↓reduceIte]
  clear hop hwidth hin_val hout_val
  cases j with
  | verify =>
    have hr1 : r.val < 8 * cells.length := by change r.val + 1 ≤ _ at hr; omega
    simp only [jets.core.exec_verify, read_bit_refines, if_pos hr1, bind_tc_ok]
    have hbit := (cellsMatch_bit_iff cells r.val a).mp hin
    cases a with
    | inl u =>
      cases u; simp only [Simplicity.CoreJet.toBit] at hbit
      simp only [hbit, Bool.false_eq_true, ↓reduceIte, Simplicity.CoreJet.eval]
      exact ⟨_, cells, rfl, rfl, rfl⟩
    | inr u =>
      cases u; simp only [Simplicity.CoreJet.toBit] at hbit
      simp only [hbit, ↓reduceIte, Simplicity.CoreJet.eval]
      exact ⟨_, cells, rfl, rfl, rfl, CellsMatch.nil _ _, fun _ _ => rfl⟩
  | scalar op =>
    have he := exec_word_jet_refines op a
      (UScalar.ofNat _ (coreJet_inBits_cMax (.scalar op))) rfl hr hw hin
    dsimp only at he
    obtain ⟨buf, hrun, hlen, hcm, hframe⟩ := he
    simp only [hrun, bind_tc_ok]
    exact ⟨_, buf, rfl, rfl, hlen, hcm, hframe⟩
  | window op =>
    obtain ⟨buf, hrun, hlen, hcm, hframe⟩ := exec_window_refines op a
      (UScalar.ofNat _ (coreJet_inBits_cMax (.window op)))
      (UScalar.ofNat _ (coreJet_outBits_cMax (.window op))) rfl rfl hr hw hin
    simp only [hrun, bind_tc_ok]
    exact ⟨_, buf, rfl, rfl, hlen, hcm, hframe⟩
  | shift op v =>
    obtain ⟨buf, hrun, hlen, hcm, hframe⟩ := exec_shift_refines op v a hr hw hin
    simp only [hrun, bind_tc_ok]
    exact ⟨_, buf, rfl, rfl, hlen, hcm, hframe⟩
  | secp op =>
    obtain ⟨buf, hrun, hlen, hcm, hframe⟩ := Secp.exec_secp_refines op a
      (UScalar.ofNat _ (coreJet_inBits_cMax (.secp op))) rfl hr hw hin
    simp only [hrun, bind_tc_ok]
    exact ⟨_, buf, rfl, rfl, hlen, hcm, hframe⟩
  | eq256 =>
    rcases a with ⟨x, y⟩
    obtain ⟨buf, hrun, hlen, hcm, hframe⟩ := exec_eq_256_refines x y hr hw hin
    simp only [hrun, bind_tc_ok]
    exact ⟨_, buf, rfl, rfl, hlen, hcm, hframe⟩
  | sha256Ctx8Init =>
    cases a
    exact ctx8_dispatch (exec_ctx8_init_refines r hw) _
  | tapdataInit =>
    cases a
    exact ctx8_dispatch (exec_tapdata_init_refines r hw) _
  | sha256Ctx8Add size =>
    rcases a with ⟨x, bytes⟩
    exact ctx8_dispatch (exec_ctx8_add_refines size x bytes hr hw hin) _
  | sha256Ctx8AddBuffer511 =>
    rcases a with ⟨x, buf⟩
    exact ctx8_dispatch (exec_ctx8_buffer_refines x buf hr hw hin) _
  | sha256Ctx8Finalize =>
    exact ctx8_dispatch (exec_ctx8_finalize_refines a hr hw hin) _
  | sha256Iv =>
    cases a
    simp only [jets.core.exec_sha_256_iv]
    obtain ⟨cells', hwu, hlen, hcm, hpres⟩ :=
      write_u32s_8_of_arr sha256.IV (by change w.val + 256 ≤ _ at hw; exact hw)
    rw [hwu, bind_tc_ok]; rw [iv_refines] at hcm
    exact ⟨_, cells', rfl, rfl, hlen, hcm, hpres⟩
  | sha256Block =>
    rcases a with ⟨hVal, bl, br⟩
    dsimp only
    unfold jets.core.exec_sha_256_block
    obtain ⟨o, ho, ho_spec⟩ := u32_checked_add_spec r 256#u32
    rw [if_pos (by change r.val + 768 ≤ _ at hr; change r.val + 256 ≤ U32.max; omega)] at ho_spec
    obtain ⟨p, rfl, hp⟩ := ho_spec; change p.val = r.val + 256 at hp
    have hin_blk : CellsMatch cells p.val (Simplicity.BitMachine.encode (A := .word 9) (bl, br)) := by
      have h := hin.append_right
      rwa [Simplicity.BitMachine.encode_length, Simplicity.Ty.word_bitSize, ← hp] at h
    obtain ⟨hArr, hh_run, hh_eq⟩ :=
      read_u32s_8_of_match (by change r.val + 768 ≤ _ at hr; omega) hin.append_left
    obtain ⟨bArr, hb_run, hb_eq⟩ :=
      read_bytes_64_of_match (by change r.val + 768 ≤ _ at hr; omega) hin_blk
    obtain ⟨outArr, hout_run, hout_eq⟩ := jet_sha_256_block_refines hArr bArr
    obtain ⟨cells', hwu, hlen, hcm, hpres⟩ :=
      write_u32s_8_of_arr outArr (by change w.val + 256 ≤ _ at hw; exact hw)
    rw [ho, bind_tc_ok]; dsimp only
    rw [hh_run, bind_tc_ok]; dsimp only
    rw [hb_run, bind_tc_ok]; dsimp only
    rw [hout_run, bind_tc_ok, hwu, bind_tc_ok]
    rw [hout_eq, hh_eq, hb_eq, ← Simplicity.SHA256.compress2x32_eq_compressBytes] at hcm
    exact ⟨_, cells', rfl, rfl, hlen, hcm, hpres⟩

/-! ### 8. Unconditional `exec_core_jet_total` -/

private theorem exec_sha_256_block_total (cells : Slice Std.U8) (r w : Std.U32) :
    ∃ res cells', jets.core.exec_sha_256_block cells r w = ok (res, cells') := by
  unfold jets.core.exec_sha_256_block
  obtain ⟨o, ho, _⟩ := u32_checked_add_spec r 256#u32; rw [ho, bind_tc_ok]
  cases o with
  | none => exact ⟨_, _, rfl⟩
  | some p =>
    dsimp only; obtain ⟨rh, hrh⟩ := read_u32s_8_total cells r; rw [hrh, bind_tc_ok]
    cases rh with
    | Err _ => exact ⟨_, _, rfl⟩
    | Ok h =>
      dsimp only; obtain ⟨rb, hrb⟩ := read_bytes_64_total cells p; rw [hrb, bind_tc_ok]
      cases rb with
      | Err _ => exact ⟨_, _, rfl⟩
      | Ok b =>
        dsimp only; obtain ⟨a, ha⟩ := jet_sha_256_block_total h b; rw [ha, bind_tc_ok]
        exact write_u32s_8_total cells w a

theorem exec_sha_256_iv_total (cells : Slice Std.U8) (w : Std.U32) :
    ∃ res cells', jets.core.exec_sha_256_iv cells w = ok (res, cells') :=
  write_u32s_8_total _ _ _

theorem exec_verify_total (cells : Slice Std.U8) (r : Std.U32) :
    ∃ res, jets.core.exec_verify cells r = ok res := by
  obtain ⟨v, hv⟩ := read_bit_total cells r
  unfold jets.core.exec_verify; rw [hv, bind_tc_ok]
  cases v with
  | Err _ => exact ⟨_, rfl⟩
  | Ok b => by_cases h : b = 0#u8 <;> simp [h]

private theorem bind_dispatch_total {m : RustM ((Slice Std.U8) × core.result.Result Unit jets.JetError)}
    {r1 : core.result.Result Std.U32 jets.JetError}
    (hm : ∃ p, m = ok p) :
    ∃ res cells', (do
      let (cells1, res) ← m
      match res with
      | core.result.Result.Ok _ => ok (r1, cells1)
      | core.result.Result.Err e => ok (core.result.Result.Err e, cells1)) = ok (res, cells') := by
  obtain ⟨⟨c, r⟩, hm⟩ := hm; rw [hm, bind_tc_ok]; cases r <;> exact ⟨_, _, rfl⟩

/-- `exec_core_jet` never panics on any inputs (including unknown jet ids and
out-of-bounds cursors). -/
theorem exec_core_jet_total (jet_id : Std.U32) (cells : Slice Std.U8) (r_cursor w_cursor : Std.U32) :
    ∃ res cells', jets.core.exec_core_jet jet_id cells r_cursor w_cursor = ok (res, cells') := by
  unfold jets.core.exec_core_jet
  obtain ⟨r, hr⟩ := core_jet_in_bits_total jet_id; rw [hr, bind_tc_ok]
  cases r with
  | Err _ => exact ⟨_, _, rfl⟩
  | Ok n =>
    dsimp only; obtain ⟨r1, hr1⟩ := core_jet_out_bits_total jet_id; rw [hr1, bind_tc_ok]
    cases r1 with
    | Err _ => exact ⟨_, _, rfl⟩
    | Ok n1 =>
      simp only [slice_len_ok, range_fits_refines, Slice.len_val, bind_tc_ok]
      by_cases h1 : decide (r_cursor.val + n.val ≤ min (8 * cells.length) U32.max) = true
      · rw [if_pos h1]
        by_cases h2 : decide (w_cursor.val + n1.val ≤ min (8 * cells.length) U32.max) = true
        · rw [if_pos h2]
          obtain ⟨d, hd⟩ := descriptor_total jet_id
          rw [hd, bind_tc_ok]
          cases d with
          | Err _ => exact ⟨_, _, rfl⟩
          | Ok d =>
            dsimp only
            refine bind_dispatch_total ?_
            cases d.op with
            | Verify =>
              obtain ⟨_, h⟩ := exec_verify_total cells r_cursor
              rw [h, bind_tc_ok]; exact ⟨_, rfl⟩
            | Sha256Iv =>
              obtain ⟨_, _, h⟩ := exec_sha_256_iv_total cells w_cursor
              rw [h, bind_tc_ok]; exact ⟨_, rfl⟩
            | Sha256Block =>
              obtain ⟨_, _, h⟩ := exec_sha_256_block_total cells r_cursor w_cursor
              rw [h, bind_tc_ok]; exact ⟨_, rfl⟩
            | Word op =>
              dsimp only
              obtain ⟨⟨_, _⟩, h⟩ := exec_word_jet_total op d.width n cells r_cursor w_cursor
              rw [h, bind_tc_ok]; exact ⟨_, rfl⟩
            | Window op =>
              dsimp only
              obtain ⟨⟨_, _⟩, h⟩ := exec_window_total op n n1 cells r_cursor w_cursor
              rw [h, bind_tc_ok]; exact ⟨_, rfl⟩
            | Shift op =>
              dsimp only
              obtain ⟨⟨_, _⟩, h⟩ := exec_shift_total op d.width cells r_cursor w_cursor
              rw [h, bind_tc_ok]; exact ⟨_, rfl⟩
            | Ctx8 op =>
              dsimp only
              obtain ⟨⟨_, _⟩, h⟩ := exec_ctx8_total op cells r_cursor w_cursor
              rw [h, bind_tc_ok]; exact ⟨_, rfl⟩
            | Curve op =>
              dsimp only
              obtain ⟨⟨_, _⟩, h⟩ := Secp.exec_curve_total cells r_cursor w_cursor op
              rw [h, bind_tc_ok]; exact ⟨_, rfl⟩
            | Secp op =>
              dsimp only
              obtain ⟨⟨_, _⟩, h⟩ := Secp.exec_secp_total op n cells r_cursor w_cursor
              rw [h, bind_tc_ok]; exact ⟨_, rfl⟩
            | Eq256 =>
              obtain ⟨⟨_, _⟩, h⟩ := exec_eq_256_total cells r_cursor w_cursor
              rw [h, bind_tc_ok]; exact ⟨_, rfl⟩
        · rw [if_neg h2]; exact ⟨_, _, rfl⟩
      · rw [if_neg h1]; exact ⟨_, _, rfl⟩

end SimplicityCore.Verification.Jets
