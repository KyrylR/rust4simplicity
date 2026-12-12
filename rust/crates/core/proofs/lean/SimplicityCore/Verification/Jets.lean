/- Panic freedom and functional refinement of all 368 Core jets. -/
import SimplicityCore.Verification.JetsCtx8
import SimplicityCore.Verification.JetsWindow
import SimplicityCore.Verification.JetsSecp256k1Arith
import SimplicityCore.Verification.JetsSecp256k1Curve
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

private theorem wp_of_ok {α : Type} {m : RustM α} {x : α} (h : m = ok x) : m ⦃ fun _ => True ⦄ :=
  WP.exists_imp_spec ⟨x, h, trivial⟩
private theorem wp_of_ex {α : Type} {m : RustM α} (h : ∃ x, m = ok x) : m ⦃ fun _ => True ⦄ :=
  let ⟨_, hx⟩ := h; wp_of_ok hx
private theorem wp_of_ex2 {α β : Type} {m : RustM (α × β)} (h : ∃ a b, m = ok (a, b)) : m ⦃ fun _ => True ⦄ :=
  let ⟨_, _, hx⟩ := h; wp_of_ok hx
private theorem ex_of_wp {α : Type} {m : RustM α} (h : m ⦃ fun _ => True ⦄) : ∃ x, m = ok x :=
  let ⟨_, hx, _⟩ := WP.spec_imp_exists h; ⟨_, hx⟩
private theorem ex2_of_wp {α β : Type} {m : RustM (α × β)} (h : m ⦃ fun _ => True ⦄) : ∃ a b, m = ok (a, b) :=
  let ⟨⟨_, _⟩, hx, _⟩ := WP.spec_imp_exists h; ⟨_, _, hx⟩
private theorem bind_tot {α β : Type} {m : RustM α} {k : α → RustM β} {Q : WP.Post β}
    (h : m ⦃ fun _ => True ⦄) (next : ∀ x, k x ⦃ Q ⦄) : (m >>= k) ⦃ Q ⦄ := by
  obtain ⟨x, hx, _⟩ := WP.spec_imp_exists h; rw [hx, bind_tc_ok]; exact next x
private theorem branch_tot {α : Type} {Q : WP.Post α} {c : Prop} [Decidable c] {l r : RustM α}
    (yes : c → l ⦃ Q ⦄) (no : ¬ c → r ⦃ Q ⦄) : (if c then l else r) ⦃ Q ⦄ := by split <;> simp_all

local macro "jet_steps" : tactic => `(tactic|
  (repeat' first
    | trivial
    | simp only [lift, bind_tc_ok, slice_len_ok, Std.uncurry, WP.spec_ok, true_and,
        u32_wrap_add, u32_wrap_sub, u64_wrap_add, u64_wrap_sub, u64_wrap_mul,
        Array.to_slice_mut, range_fits_refines]
    | step
    | (with_reducible apply branch_tot <;> intro)
    | split
    | casesm core.result.Result _ _
    | casesm core.option.Option _
    | (with_reducible apply bind_tot <;> [skip; intro])
    | casesm Prod _ _
    | solve | scalar_tac
    | omega))

/-! ### Catalog lookup -/

private def valueAt (t : Array Std.U32 368#usize) (i : Fin CoreJet.count) :=
  (t.val[i.val]'(by rw [t.property]; exact i.isLt)).val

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

/-- Concrete `u32` identifier (`0..367`) for a `Simplicity.CoreJet`. -/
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

theorem coreJet_lt {A B : Simplicity.Ty} (j : Simplicity.CoreJet A B) : j.id < 368 :=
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
    ok (core.result.Result.Ok (tbl.val[j.id]'(by rw [tbl.property]; exact j.id_lt))) := by
  have hid := coreJetId_val j
  have hlt : (coreJetId j).val < 368 := by rw [hid]; exact j.id_lt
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
      rw [jets.catalog.CORE_JET_COSTS.property]; exact j.id_lt)).val = j.cost :=
  (metadata_jet j).2.2

theorem core_jet_cost_refines {A B : Simplicity.Ty} (j : Simplicity.CoreJet A B) :
    jets.core.core_jet_cost (coreJetId j) =
      ok (core.result.Result.Ok (UScalar.ofNat j.cost (coreJet_cost_cMax j))) := by
  refine (core_table_refines jets.catalog.CORE_JET_COSTS j).trans ?_
  congr 2; exact UScalar.eq_of_val_eq (core_jet_costs_getElem j)

private theorem roots (i : Fin CoreJet.count) :
    toBytesList (CORE_JET_CMRS.val[i.val]'(by rw [CORE_JET_CMRS.property]; exact i.isLt)) =
      (Simplicity.Hash256.ofBitVec (CoreJet.entry i.val i.isLt).root).toBytes := by
  decide +revert +kernel

theorem core_jet_cmrs_getElem {A B : Simplicity.Ty} (j : Simplicity.CoreJet A B) :
    toBytesList (jets.catalog.CORE_JET_CMRS.val[j.id]'(by
      rw [jets.catalog.CORE_JET_CMRS.property]; exact j.id_lt)) = j.cmr.toBytes :=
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
    jets.core.descriptor (coreJetId j) = ok (core.result.Result.Ok (descAt j.id j.id_lt)) :=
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
  | _, _, .curve op => (.Curve (Secp.curveOp op), 0#u32)

private theorem descriptor_op {A B : Simplicity.Ty} (j : Simplicity.CoreJet A B) :
    ((descAt j.id j.id_lt).op, (descAt j.id j.id_lt).width) = operation j := by
  unfold descAt jets.catalog.DESCS
  cases j with
  | scalar op => cases op <;> first | rfl | (rename_i v; cases v <;> rfl)
  | window op => cases op <;> rename_i s <;> cases s <;> rfl
  | shift op v => cases op <;> cases v <;> rfl
  | sha256Ctx8Add size => cases size <;> rfl
  | secp op => cases op <;> rfl
  | curve op => cases op <;> rfl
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

@[local step] private theorem shape_wp k : jets.core.shape k ⦃ fun _ => True ⦄ := wp_of_ok (shape_eq k)
@[local step] private theorem ty_split_wp t l i tag e : node.ty_split t l i tag e ⦃ fun _ => True ⦄ := wp_of_ex (ty_split_total t l i tag e)
@[local step] private theorem ty_is_unit_wp t l i : node.ty_is_unit t l i ⦃ fun _ => True ⦄ := wp_of_ex (ty_is_unit_total t l i)
@[local step] private theorem ty_is_word_wp t l i n : node.ty_is_word t l i n ⦃ fun _ => True ⦄ := wp_of_ex (ty_is_word_total t l i n)

theorem shape_total (key : Std.U16) : ∃ t, jets.core.shape key = ok t := ⟨_, shape_eq key⟩

@[local step] private theorem matches_buffer_wp tys len idx exp :
    jets.core.matches_buffer tys len idx exp ⦃ fun _ => True ⦄ := by
  unfold jets.core.matches_buffer jets.core.matches_buffer_loop
  apply loop.spec_decr_nat (measure := fun (_, n) => n.val) (inv := fun _ => True)
  · rintro ⟨_, _⟩ _; unfold jets.core.matches_buffer_loop.body; dsimp only; jet_steps
  · trivial
theorem matches_buffer_total tys len idx exp : ∃ b, jets.core.matches_buffer tys len idx exp = ok b :=
  ex_of_wp (matches_buffer_wp tys len idx exp)

@[local step] private theorem matches_ctx8_wp tys len idx : jets.core.matches_ctx8 tys len idx ⦃ fun _ => True ⦄ := by
  unfold jets.core.matches_ctx8; jet_steps
theorem matches_ctx8_total tys len idx : ∃ b, jets.core.matches_ctx8 tys len idx = ok b :=
  ex_of_wp (matches_ctx8_wp tys len idx)

@[local step] private theorem matches_leaf_wp tys len idx key : jets.core.matches_leaf tys len idx key ⦃ fun _ => True ⦄ := by
  unfold jets.core.matches_leaf; jet_steps; all_goals (casesm jets.catalog.TyShape <;> jet_steps)
theorem matches_leaf_total tys len idx key : ∃ b, jets.core.matches_leaf tys len idx key = ok b :=
  ex_of_wp (matches_leaf_wp tys len idx key)

@[local step] private theorem matches_right_wp tys len idx key : jets.core.matches_right tys len idx key ⦃ fun _ => True ⦄ := by
  unfold jets.core.matches_right; jet_steps; all_goals (casesm jets.catalog.TyShape <;> jet_steps)
theorem matches_right_total tys len idx key : ∃ b, jets.core.matches_right tys len idx key = ok b :=
  ex_of_wp (matches_right_wp tys len idx key)

theorem matches_type_total (tys : Slice types.TyEntry) (len : Std.Usize) (idx : Std.U32) (key : Std.U16) :
    ∃ b, jets.core.matches_type tys len idx key = ok b := ex_of_wp <| by
  unfold jets.core.matches_type jets.core.matches_type_loop
  apply loop.spec_decr_nat (measure := fun (k, _) => k.val) (inv := fun _ => True)
  · rintro ⟨_, _⟩ _; unfold jets.core.matches_type_loop.body; dsimp only; jet_steps
    all_goals (casesm jets.catalog.TyShape <;> jet_steps)
  · trivial

/-- Preserve the distinction between a word (whose halves must be shared)
and a pair, even when their denotations are definitionally equal. -/
inductive JetType where
  | Unit
  | Word (n : Std.U32)
  | Branch (isSum : Bool) (left right : JetType)

def jetTy : JetType → Ty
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
def treeAt : Nat → Std.U16 → Option JetType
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
    let desc := descAt i.val i.isLt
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

def branchTag (s : Bool) := if s then types.TY_SUM else types.TY_PROD

def IsJetType (wf : WfTyArena tys tmrs ty_len.val d) (idx : Std.U32) : JetType → Prop
  | .Unit => ∃ h : idx.val < ty_len.val, d ⟨idx.val, h⟩ = .unit
  | .Word n => TyIsWord tys ty_len.val wf.len_le_tys idx n.val
  | .Branch s a b => ∃ l r, IsTyTag tys ty_len.val wf.len_le_tys idx (branchTag s) l r ∧
      IsJetType wf l a ∧ IsJetType wf r b

theorem split_shape (wf : WfTyArena tys tmrs ty_len.val d) (idx : Std.U32)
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

theorem IsJetType.denote {wf : WfTyArena tys tmrs ty_len.val d} {idx : Std.U32}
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

/-- Lift a checked push to the typed specification for every Core jet.
The executable catalog also rejects every out-of-range ID. -/
theorem node_push_core_jet_refines (ty_len node_len : Std.Usize)
    {d : Fin ty_len.val → Ty} {nodes : Slice node.Node} {roots : Slice node.NodeRoots}
    {si ti : Fin node_len.val → Fin ty_len.val}
    {terms : (i : Fin node_len.val) → Simplicity.Term CoreJet (d (si i)) (d (ti i))}
    (wf : WfNodeArena CoreJet.jetRoot coreJetId tys tmrs ty_len.val d nodes roots node_len.val si ti terms)
    (src tgt id : Std.U32) :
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
  obtain ⟨ha, hb⟩ := arrows ⟨id.val, hi⟩
  unfold Represents at rs rt
  simp only [rs, rt, Option.map_some, Option.some.injEq] at ha hb
  obtain ⟨hsrc, hsa⟩ := hs.denote
  obtain ⟨htgt, htb⟩ := ht.denote
  obtain ⟨j, hj⟩ : ∃ j : CoreJet (d ⟨src.val, hsrc⟩) (d ⟨tgt.val, htgt⟩), j.id = id.val := by
    rw [hsa, htb, ha, hb]; exact ⟨_, CoreJet.entry_id id.val hi⟩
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

/-! ### Panic freedom of the scalar kernels, streaming SHA-256, and window jets -/

set_option maxRecDepth 2048

@[local step] private theorem read_bit_wp c r : jets.read_bit c r ⦃ fun _ => True ⦄ := wp_of_ex (read_bit_total c r)
@[local step] private theorem read_u32_wp c r : jets.read_u32 c r ⦃ fun _ => True ⦄ := wp_of_ex (read_u32_total c r)
@[local step] private theorem read_u32s_8_wp c r : jets.read_u32s_8 c r ⦃ fun _ => True ⦄ := wp_of_ex (read_u32s_8_total c r)
@[local step] private theorem read_bytes_64_wp c r : jets.read_bytes_64 c r ⦃ fun _ => True ⦄ := wp_of_ex (read_bytes_64_total c r)
@[local step] private theorem write_bit_wp c w b : jets.write_bit c w b ⦃ fun _ => True ⦄ := wp_of_ex2 (write_bit_total c w b)
@[local step] private theorem write_u32_wp c w v : jets.write_u32 c w v ⦃ fun _ => True ⦄ := wp_of_ex2 (write_u32_total c w v)
@[local step] private theorem write_u32s_8_wp c w v : jets.write_u32s_8 c w v ⦃ fun _ => True ⦄ := wp_of_ex2 (write_u32s_8_total c w v)
@[local step] private theorem read_be_wp c r w (hw : w.val ≤ 32) : jets.read_be c r w ⦃ fun _ => True ⦄ :=
  let ⟨_, h, _⟩ := read_be_refines c r w hw; wp_of_ok h

/-- Keep the step rule local and export the corresponding existence theorem. -/
local macro "jet_total " n:ident wp:ident xs:ident* " => " fn:ident " by " proof:tacticSeq : command => do
  let rule ← `(@[local step] private theorem $wp $xs* : $fn $xs* ⦃ fun _ => True ⦄ := by $proof)
  let result ← `(theorem $n $xs* : ∃ x, $fn $xs* = ok x := ex_of_wp ($wp $xs*))
  return ⟨Lean.mkNullNode #[rule.raw, result.raw]⟩

local macro "jet_total " n:ident wp:ident xs:ident* " => " fn:ident : command =>
  `(jet_total $n $wp $xs* => $fn by unfold $fn; jet_steps)

local macro "jet_loop " bd:ident " decreasing " m:term : tactic =>
  `(tactic| (
    apply loop.spec_decr_nat (measure := $m) (inv := fun _ => True)
    · intro _ _; casesm* Prod _ _; unfold $bd; dsimp only; jet_steps
    · trivial))

open jets.word

theorem valid_width_total (w : Std.U32) :
    ∃ b, valid_width w = ok b ∧ (b = true → w = 64#u32 ∨ w.val ≤ 32) := by
  unfold valid_width; split <;> exact ⟨_, rfl, by first | decide | simp⟩

@[local step] private theorem valid_width_wp (w : Std.U32) :
    valid_width w ⦃ fun b => b = true → w = 64#u32 ∨ w.val ≤ 32 ⦄ :=
  let ⟨b, hb, h⟩ := valid_width_total w; WP.exists_imp_spec ⟨b, hb, h⟩

jet_total read_uint_total read_uint_wp c r w => read_uint
jet_total read_words_total read_words_wp c r w n => read_words
jet_total write_uint_loop_total write_uint_loop_wp c p l v => write_uint_loop by
  unfold write_uint_loop
  jet_loop write_uint_loop.body decreasing fun (_, n, _) => n.val

jet_total write_uint_total write_uint_wp c p w v => write_uint
jet_total width_mask_total width_mask_wp w => width_mask
jet_total mul_u64_wide_total mul_u64_wide_wp x y => mul_u64_wide by exact wp_of_ok rfl
jet_total multiply_total multiply_wp w x y z t => multiply
jet_total less_total less_wp x y => less by exact wp_of_ok rfl
jet_total add_total add_wp m x y c => jets.word.add
jet_total subtract_total subtract_wp x y c => subtract
jet_total min_total min_wp x y => jets.word.min
jet_total max_total max_wp x y => jets.word.max
jet_total div_mod_total div_mod_wp x y => div_mod by
  let ⟨_, _, h, _⟩ := div_mod_refines x y; exact wp_of_ok h

jet_total div_mod_128_64_loop_total div_mod_128_64_loop_wp d r q n => div_mod_128_64_loop by
  unfold div_mod_128_64_loop
  jet_loop div_mod_128_64_loop.body decreasing fun (_, _, left) => left.val

jet_total div_mod_128_64_total div_mod_128_64_wp hi lo d => div_mod_128_64
jet_total eval_total eval_wp op w c words => jets.word.eval by
  rcases words with ⟨x, y, z, t⟩; unfold jets.word.eval; step
  induction op <;> dsimp only <;> first | exact wp_of_ok rfl | jet_steps

jet_total bit_of_total bit_of_wp b => bit_of by induction b <;> exact wp_of_ok rfl
jet_total write_tagged_total write_tagged_wp buf pos w b v => write_tagged
jet_total write_output_total write_output_wp buf pos w o => write_output by
  induction o <;> unfold write_output <;> jet_steps

jet_total has_carry_total has_carry_wp op => has_carry by induction op <;> exact wp_of_ok rfl
jet_total exec_word_jet_total exec_word_jet_wp op w n buf r dst => exec_word_jet

open jets.ctx8

@[local step] private theorem finalize_wp s b n : sha256.finalize s b n ⦃ fun _ => True ⦄ := wp_of_ex (finalize_total s b n)
@[local step] private theorem bip340_tag_wp t : sha256.bip340_tag t ⦃ fun _ => True ⦄ := let ⟨_, h, _⟩ := bip340_tag_refines t; wp_of_ok h

jet_total add_n_loop_total add_n_loop_wp s b c cells pos n => add_n_loop by
  unfold add_n_loop
  apply loop.spec_decr_nat (measure := fun (_, _, _, _, k) => k.val) (inv := fun _ => True)
  · rintro ⟨h, block, len, r, k⟩ _; unfold add_n_loop.body; dsimp only; jet_steps
    rw [UScalar.cast_val_eq, Array.length, Array.length_eq]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by change _ < 64; omega)
  · trivial

jet_total add_n_total add_n_wp ctx cells pos n => add_n by
  have hs : (1#u64 <<< 61#i32) = ok 2305843009213693952#u64 := rfl
  unfold add_n; rw [hs]; jet_steps

jet_total add_buffer_total add_buffer_wp ctx cells pos chunk => add_buffer by
  unfold add_buffer add_buffer_loop
  jet_loop add_buffer_loop.body decreasing fun (_, _, n) => n.val

jet_total read_ctx8_total read_ctx8_wp cells r => read_ctx8 by
  have hs : (1#u64 <<< 55#i32) = ok 36028797018963968#u64 := rfl
  unfold read_ctx8; simp only [hs]; jet_steps

jet_total write_chunk_total write_chunk_wp cells pos block off n => write_chunk by
  unfold write_chunk write_chunk_loop
  jet_loop write_chunk_loop.body decreasing fun (_, _, _, k) => k.val

jet_total write_ctx8_total write_ctx8_wp cells w ctx => write_ctx8 by
  unfold write_ctx8 write_ctx8_loop
  jet_loop write_ctx8_loop.body decreasing fun (_, _, _, n) => n.val

jet_total exec_ctx8_total exec_ctx8_wp op cells r w => exec_ctx8 by
  induction op <;> unfold exec_ctx8 <;> jet_steps

open jets.window

jet_total copy_loop_total copy_loop_wp src r dst w n i => copy_loop by
  unfold copy_loop
  jet_loop copy_loop.body decreasing fun (_, j) => n.val - j.val

jet_total copy_total copy_wp src r dst w n => jets.window.copy by exact copy_loop_wp src r dst w n 0#u32
jet_total layout_total layout_wp op n m buf r => layout by
  induction op <;> unfold layout <;> jet_steps

jet_total exec_window_total exec_window_wp op n m buf r w => exec_window
jet_total shift_total shift_wp op width count x fill => jets.window.shift by
  unfold jets.window.shift
  apply branch_tot; · intro _; exact wp_of_ok rfl
  intro hn; apply branch_tot; · intro _; exact wp_of_ok rfl
  intro hw
  have hw' : width.val ≤ 64 := Nat.le_of_not_gt hw
  have hp : 0 < width.val := Nat.pos_of_ne_zero (fun h => hn ((u32_eq_iff _ _).mpr h))
  induction op <;> jet_steps

jet_total exec_shift_total exec_shift_wp op width buf r w => exec_shift by
  induction op <;> unfold exec_shift <;> jet_steps

jet_total exec_eq_256_loop_total exec_eq_256_loop_wp x y diff i => exec_eq_256_loop by
  unfold exec_eq_256_loop
  jet_loop exec_eq_256_loop.body decreasing fun (_, j) => 8 - j.val

jet_total exec_eq_256_total exec_eq_256_wp buf r w => exec_eq_256

/-! ### Refinement and panic freedom of leaf jets -/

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

/-! ### Composite I/O and core jet execution -/

private theorem dispatch_result {B : Ty} {cells : Slice Std.U8} {w : Std.U32}
    {act : RustM (core.result.Result Unit jets.JetError × Slice Std.U8)}
    {value : Option B.Sem} (h : JetResult cells w act value) (bits : Std.U32) :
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
    rw [JetResult] at h
    rw [h]; exact ⟨_, _, rfl, rfl, rfl⟩
  | some b =>
    obtain ⟨buf, he, hl, hc, hf⟩ := h
    rw [he]; exact ⟨_, _, rfl, rfl, hl, hc, hf⟩

/-- **Headline Core-Jet Functional Refinement**:
for any core jet `j : CoreJet A B` and semantic input `a : A.Sem` encoded MSB-first
at `[r, r + A.bitSize)` with valid read/write cell bounds (ranges may overlap):
- if `j.eval a = none` (failed check or counter overflow), `exec_core_jet` returns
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
    exact dispatch_result (value := some _)
      (exec_word_jet_refines op a (UScalar.ofNat _ (coreJet_inBits_cMax (.scalar op))) rfl hr hw hin) _
  | window op =>
    exact dispatch_result (value := some _)
      (exec_window_refines op a (UScalar.ofNat _ (coreJet_inBits_cMax (.window op)))
        (UScalar.ofNat _ (coreJet_outBits_cMax (.window op))) rfl rfl hr hw hin) _
  | shift op v =>
    exact dispatch_result (value := some _) (exec_shift_refines op v a hr hw hin) _
  | curve op => exact dispatch_result (Secp.exec_curve_refines op a hr hw hin) _
  | secp op =>
    exact dispatch_result (value := some _)
      (Secp.exec_secp_refines op a (UScalar.ofNat _ (coreJet_inBits_cMax (.secp op))) rfl hr hw hin) _
  | eq256 =>
    rcases a with ⟨x, y⟩
    exact dispatch_result (value := some _) (exec_eq_256_refines x y hr hw hin) _
  | sha256Ctx8Init =>
    cases a
    exact dispatch_result (exec_ctx8_init_refines r hw) _
  | tapdataInit =>
    cases a
    exact dispatch_result (exec_tapdata_init_refines r hw) _
  | sha256Ctx8Add size =>
    rcases a with ⟨x, bytes⟩
    exact dispatch_result (exec_ctx8_add_refines size x bytes hr hw hin) _
  | sha256Ctx8AddBuffer511 =>
    rcases a with ⟨x, buf⟩
    exact dispatch_result (exec_ctx8_buffer_refines x buf hr hw hin) _
  | sha256Ctx8Finalize =>
    exact dispatch_result (exec_ctx8_finalize_refines a hr hw hin) _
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

/-! ### Unconditional `exec_core_jet_total` -/

@[local step] private theorem core_in_wp id : jets.core.core_jet_in_bits id ⦃ fun _ => True ⦄ := wp_of_ex (core_jet_in_bits_total id)
@[local step] private theorem core_out_wp id : jets.core.core_jet_out_bits id ⦃ fun _ => True ⦄ := wp_of_ex (core_jet_out_bits_total id)
@[local step] private theorem desc_wp id : jets.core.descriptor id ⦃ fun _ => True ⦄ := wp_of_ex (descriptor_total id)
@[local step] private theorem checked_add_wp a b : core.num.U32.checked_add a b ⦃ fun _ => True ⦄ := let ⟨_, h, _⟩ := u32_checked_add_spec a b; wp_of_ok h
@[local step] private theorem sha_block_wp h b : jets.core.jet_sha_256_block h b ⦃ fun _ => True ⦄ := wp_of_ex (jet_sha_256_block_total h b)
@[local step] private theorem secp_wp op n c r w : jets.secp256k1_arith.exec_secp op n c r w ⦃ fun _ => True ⦄ := wp_of_ex (Secp.exec_secp_total op n c r w)
@[local step] private theorem curve_wp op c r w : jets.secp256k1_curve.exec_curve op c r w ⦃ fun _ => True ⦄ := wp_of_ex (Secp.exec_curve_total c r w op)

@[local step] private theorem exec_sha_256_block_wp c r w : jets.core.exec_sha_256_block c r w ⦃ fun _ => True ⦄ := by
  unfold jets.core.exec_sha_256_block; jet_steps
@[local step] private theorem exec_sha_256_iv_wp c w : jets.core.exec_sha_256_iv c w ⦃ fun _ => True ⦄ := wp_of_ex2 (write_u32s_8_total _ _ _)
theorem exec_sha_256_iv_total c w : ∃ res cells', jets.core.exec_sha_256_iv c w = ok (res, cells') := write_u32s_8_total _ _ _
@[local step] private theorem exec_verify_wp c r : jets.core.exec_verify c r ⦃ fun _ => True ⦄ := by unfold jets.core.exec_verify; jet_steps
theorem exec_verify_total c r : ∃ res, jets.core.exec_verify c r = ok res := ex_of_wp (exec_verify_wp c r)

/-- `exec_core_jet` never panics on any inputs (including unknown jet ids and
out-of-bounds cursors). -/
theorem exec_core_jet_total (jet_id : Std.U32) (cells : Slice Std.U8) (r_cursor w_cursor : Std.U32) :
    ∃ res cells', jets.core.exec_core_jet jet_id cells r_cursor w_cursor = ok (res, cells') := ex2_of_wp <| by
  unfold jets.core.exec_core_jet; jet_steps

end SimplicityCore.Verification.Jets
