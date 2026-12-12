import SimplicityCore.Verification.NodeArena

/-! Panic freedom and refinement of all 16 `simplicity_core::node` constructors
against the `WfNodeArena` invariant from `NodeArena`. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common
open SimplicityCore.Verification.Sha256
open SimplicityCore.Verification.Merkle
open SimplicityCore.Verification.Types

namespace SimplicityCore.Verification.Node

open simplicity_core
open Internal

/-! ### Unconditional panic-freedom & refinement for all 16 `node_push_*` functions -/

section PushCombinators

variable {J : Simplicity.Ty → Simplicity.Ty → Type} {jr : Simplicity.Merkle.JetRoot J}
variable {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
variable {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
variable {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
variable {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
variable {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
variable {denote : (i : Fin node_len.val) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}

private theorem child_wf
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (idx : Std.U32) :
    node.child nodes roots node_len idx =
      if h : idx.val < node_len.val then
        ok (core.result.Result.Ok
          (nodes.val[idx.val]'(Nat.lt_of_lt_of_le h hwf.len_le_nodes),
           roots.val[idx.val]'(Nat.lt_of_lt_of_le h hwf.len_le_roots)))
      else ok (core.result.Result.Err node.NodeError.InvalidChild) := by
  rw [child_eq, dif_neg (by have := hwf.len_le_nodes; have := hwf.len_le_roots; omega)]
  by_cases h : idx.val < node_len.val
  · rw [dif_neg (by omega), dif_pos h]
  · rw [dif_pos (by omega), dif_neg h]

private theorem ty_tmrs_err (hwf : WfTyArena tys tmrs ty_len.val tyDenote)
    {x y : Std.U32} (h : ¬ (x.val < ty_len.val ∧ y.val < ty_len.val)) :
    node.ty_tmrs tys tmrs ty_len x y = ok (core.result.Result.Err node.NodeError.InvalidType) := by
  rw [ty_tmrs_eq, dif_neg (by have := hwf.len_le_tys; have := hwf.len_le_tmrs; omega), dif_pos (by omega)]

private theorem node_src_tmr_bytes
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (i : Fin node_len.val) :
    let nd := nodes.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_nodes)
    toBytesList (tmrs.val[nd.src_ty.val]'(Nat.lt_of_lt_of_le (hwf.src_ty_lt i) hwf.wf_ty.len_le_tmrs)) =
      (Simplicity.Merkle.typeRoot (tyDenote (srcIdx i))).toBytes := by
  simpa only [(hwf.entry_wf i).1] using wfTy_tmr_bytes hwf.wf_ty (srcIdx i)

private theorem node_src_tmr_hash
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (i : Fin node_len.val) :
    let nd := nodes.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_nodes)
    bytesToHash256 (tmrs.val[nd.src_ty.val]'(Nat.lt_of_lt_of_le (hwf.src_ty_lt i) hwf.wf_ty.len_le_tmrs)) =
      Simplicity.Merkle.typeRoot (tyDenote (srcIdx i)) := bytesToHash256_of_toBytesList (node_src_tmr_bytes hwf i)

private theorem node_tgt_tmr_bytes
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (i : Fin node_len.val) :
    let nd := nodes.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_nodes)
    toBytesList (tmrs.val[nd.tgt_ty.val]'(Nat.lt_of_lt_of_le (hwf.tgt_ty_lt i) hwf.wf_ty.len_le_tmrs)) =
      (Simplicity.Merkle.typeRoot (tyDenote (tgtIdx i))).toBytes := by
  simpa only [(hwf.entry_wf i).2.1] using wfTy_tmr_bytes hwf.wf_ty (tgtIdx i)

private theorem node_tgt_tmr_hash
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    (i : Fin node_len.val) :
    let nd := nodes.val[i.val]'(Nat.lt_of_lt_of_le i.isLt hwf.len_le_nodes)
    bytesToHash256 (tmrs.val[nd.tgt_ty.val]'(Nat.lt_of_lt_of_le (hwf.tgt_ty_lt i) hwf.wf_ty.len_le_tmrs)) =
      Simplicity.Merkle.typeRoot (tyDenote (tgtIdx i)) := bytesToHash256_of_toBytesList (node_tgt_tmr_bytes hwf i)

private theorem total_push_of_wp
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {m : RustM (core.result.Result Std.U32 node.NodeError × Slice node.Node × Slice node.NodeRoots × Std.Usize)}
    (h : m ⦃ fun p => ∀ e, p.1 = core.result.Result.Err e → p.2.1 = nodes ∧ p.2.2.1 = roots ∧ p.2.2.2 = node_len ⦄) :
    ∃ res nodes' roots' node_len', m = ok (res, nodes', roots', node_len') ∧
      (∀ e, res = core.result.Result.Err e → nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len) :=
  let ⟨⟨res, n', r', l'⟩, hm, hrb⟩ := WP.spec_imp_exists h; ⟨res, n', r', l', hm, hrb⟩

@[local step] private theorem ty_tmrs_wp (tys : Slice types.TyEntry)
    (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize) (x y : Std.U32) :
    node.ty_tmrs tys tmrs ty_len x y ⦃ fun _ => True ⦄ :=
  wp_of_exists (ty_tmrs_total tys tmrs ty_len x y)
@[local step] private theorem tmrs_abcd_wp (tys : Slice types.TyEntry)
    (tmrs : Slice (Array Std.U8 32#usize)) (ty_len : Std.Usize) (a b c d p : Std.U32) :
    node.tmrs_abcd tys tmrs ty_len a b c d p ⦃ fun _ => True ⦄ :=
  wp_of_exists (tmrs_abcd_total tys tmrs ty_len a b c d p)
@[local step] private theorem ty_split_wp (tys : Slice types.TyEntry)
    (ty_len : Std.Usize) (idx tag : Std.U32) (err : node.NodeError) :
    node.ty_split tys ty_len idx tag err ⦃ fun _ => True ⦄ :=
  wp_of_exists (ty_split_total tys ty_len idx tag err)
@[local step] private theorem ty_expect_prod_wp (tys : Slice types.TyEntry)
    (ty_len : Std.Usize) (idx left right : Std.U32) :
    node.ty_expect_prod tys ty_len idx left right ⦃ fun _ => True ⦄ :=
  wp_of_exists (ty_expect_prod_total tys ty_len idx left right)
@[local step] private theorem ty_case_split_wp (tys : Slice types.TyEntry)
    (ty_len : Std.Usize) (idx : Std.U32) :
    node.ty_case_split tys ty_len idx ⦃ fun _ => True ⦄ :=
  wp_of_exists (ty_case_split_total tys ty_len idx)
@[local step] private theorem ty_is_unit_wp (tys : Slice types.TyEntry)
    (ty_len : Std.Usize) (idx : Std.U32) :
    node.ty_is_unit tys ty_len idx ⦃ fun _ => True ⦄ :=
  wp_of_exists (ty_is_unit_total tys ty_len idx)
@[local step] private theorem ty_is_word_wp (tys : Slice types.TyEntry)
    (ty_len : Std.Usize) (idx n : Std.U32) :
    node.ty_is_word tys ty_len idx n ⦃ fun _ => True ⦄ :=
  wp_of_exists (ty_is_word_total tys ty_len idx n)
@[local step] private theorem child_wp (nodes : Slice node.Node)
    (roots : Slice node.NodeRoots) (node_len : Std.Usize) (idx : Std.U32) :
    node.child nodes roots node_len idx ⦃ fun _ => True ⦄ :=
  wp_of_exists (child_total nodes roots node_len idx)
@[local step] private theorem mk_node_wp (op left right src_ty tgt_ty aux0 : Std.U32) :
    node.mk_node op left right src_ty tgt_ty aux0 ⦃ fun _ => True ⦄ :=
  wp_of_ok (mk_node_eq ..)
@[local step] private theorem mk_roots_wp (cmr imr amr a b : Array Std.U8 32#usize) :
    node.mk_roots cmr imr amr a b ⦃ fun _ => True ⦄ :=
  wp_of_exists (let ⟨r, hr, _⟩ := mk_roots_spec cmr imr amr a b; ⟨r, hr⟩)

@[local step] private theorem store_node_wp (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (node_len : Std.Usize) (nd : node.Node) (r : node.NodeRoots) :
    node.store_node nodes roots node_len nd r
      ⦃ fun p => ∀ e, p.1 = core.result.Result.Err e → p.2.1 = nodes ∧ p.2.2.1 = roots ∧ p.2.2.2 = node_len ⦄ := by
  obtain ⟨res, n', r', l', h, hs⟩ := store_node_spec nodes roots node_len nd r
  refine WP.exists_imp_spec ⟨(res, n', r', l'), h, fun e he => ?_⟩
  by_cases hcap : HasCapacity nodes roots node_len
  · rw [if_pos hcap] at hs; obtain ⟨_, hok, _⟩ := hs; rw [hok] at he; cases he
  · rw [if_neg hcap] at hs; exact hs.2

variable (tys tmrs ty_len nodes roots node_len)

-- Each constructor returns the unchanged arena on error. Unpack the
-- products exposed by child and type lookups before continuing with step.
local syntax "push_total " ident "(" ident* ")" : command
macro_rules
  | `(push_total $fn:ident ($args:ident*)) => do
    let thm := Lean.mkIdentFrom fn (fn.getId.appendAfter "_total")
    let f := Lean.mkIdent (`node ++ fn.getId)
    `(theorem $thm $[($args : _)]* :
        ∃ res nodes' roots' node_len',
          $f tys tmrs ty_len nodes roots node_len $args* = ok (res, nodes', roots', node_len') ∧
          (∀ e, res = core.result.Result.Err e → nodes' = nodes ∧ roots' = roots ∧ node_len' = node_len) :=
      total_push_of_wp (by
        unfold $f
        step*
        all_goals repeat' (casesm* _ × _; step*)))

push_total node_push_iden (a)
push_total node_push_unit (a unit_ty)
push_total node_push_injl (t sum_ty)
push_total node_push_injr (t sum_ty)
push_total node_push_take (t prod_ty)
push_total node_push_drop (t prod_ty)
push_total node_push_comp (s t)
push_total node_push_case (s t prod_ab_c)
push_total node_push_assertl (s cmr_r prod_ab_c)
push_total node_push_assertr (cmr_l t prod_ab_c)
push_total node_push_pair (s t prod_bc)
push_total node_push_disconnect (s t prod_bd)
push_total node_push_witness (src_ty tgt_ty val_offset val_len value_hash)
push_total node_push_fail (src_ty tgt_ty h1 h2)
push_total node_push_word (unit_ty word_ty n bit_offset word_cmr)
push_total node_push_jet (src_ty tgt_ty jet_id jet_cmr)

end PushCombinators

section Refinements
-- Assemble the four roots and store the node. Only the constructor
-- witnesses vary on success. Every error rules out available capacity.
local macro "finish_push " wf:ident nd:ident roots:term:max
    "(" src:term:max tgt:term:max tm:term:max hs:term:max ht:term:max op:term:max ")"
    "[" eqs:term,* "]" " => " "[" witnesses:term,* "]" : tactic =>
  `(tactic| (
    obtain ⟨r, hr, hc, hi, hh, ha⟩ := $roots
    obtain ⟨res, ns, rs, len, hstore, post⟩ :=
      store_node_push_refines $wf $nd r $src $tgt $tm $hs $ht rfl rfl $op hc hi hh ha
    refine ⟨res, ns, rs, len, by simp [hr, mk_node_eq, $[$eqs:term],*]; exact hstore, ?_⟩
    cases res with
    | Ok _ => exact ⟨$witnesses,*, post.2⟩
    | Err _ =>
      refine ⟨fun h => post.2.1 ?_, post.2.2⟩
      repeat' first | assumption | rcases h with ⟨_, h⟩))

variable {J : Simplicity.Ty → Simplicity.Ty → Type} {jr : Simplicity.Merkle.JetRoot J}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots}
    (ty_len node_len : Std.Usize)
    {tyDenote : Fin ty_len.val → Simplicity.Ty} {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
include hwf

-- A successful push exposes the new index and arena. An error excludes
-- the constructor's precondition and preserves the original prefix.
local notation "StoredNode" => PushOk jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote
local macro "push_result " call:term:max " as " idx:ident ns:ident rs:ident len:ident
    " => " success:term " requires " pre:term : term => do
  let nsB : Lean.TSyntax `Lean.binderIdent := ⟨Lean.mkNode `Lean.binderIdent #[ns.raw]⟩
  let rsB : Lean.TSyntax `Lean.binderIdent := ⟨Lean.mkNode `Lean.binderIdent #[rs.raw]⟩
  let lenB : Lean.TSyntax `Lean.binderIdent := ⟨Lean.mkNode `Lean.binderIdent #[len.raw]⟩
  `(∃ res $nsB $rsB $lenB, $call = ok (res, $ns, $rs, $len) ∧
    match res with
    | core.result.Result.Ok $idx => $success
    | core.result.Result.Err _ => ¬ $pre ∧
      PushErr jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len srcIdx tgtIdx denote $ns $rs $len)

-- (1) iden

theorem node_push_iden_refines (a : Std.U32) :
    push_result (node.node_push_iden tys tmrs ty_len nodes roots node_len a)
        as idx nodes' roots' node_len' =>
      ∃ (ha : a.val < ty_len.val),
        StoredNode idx nodes' roots' node_len'
          { op := node.OP_IDEN, left := 0#u32, right := 0#u32, src_ty := a, tgt_ty := a,
            aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
          ⟨a.val, ha⟩ ⟨a.val, ha⟩ .iden
    requires (a.val < ty_len.val ∧ HasCapacity nodes roots node_len) := by
  unfold node.node_push_iden
  by_cases ha : a.val < ty_len.val
  · rw [ty_tmrs_ok hwf.wf_ty ha ha, bind_tc_ok]
    set aIdx : Fin ty_len.val := ⟨a.val, ha⟩
    set ta := tmrs.val[a.val]'(Nat.lt_of_lt_of_le ha hwf.wf_ty.len_le_tmrs)
    obtain ⟨imr, himr, himr_b⟩ := cmr_iden_refines
    obtain ⟨amr, hamr, hamr_b⟩ := amr_iden_refines ta
    let nd : node.Node := {
      op := node.OP_IDEN, left := 0#u32, right := 0#u32, src_ty := a, tgt_ty := a,
      aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32
    }
    finish_push hwf nd
      (mk_roots_for_term (jr := jr)
        (Simplicity.Term.iden : Simplicity.Term J (tyDenote aIdx) (tyDenote aIdx))
        imr imr amr ta ta himr_b himr_b (by rw [hamr_b, wfTy_tmr_hash hwf.wf_ty aIdx]; rfl)
        (wfTy_tmr_bytes hwf.wf_ty aIdx) (wfTy_tmr_bytes hwf.wf_ty aIdx))
      (aIdx aIdx .iden rfl rfl (NodeOpWf.iden rfl rfl rfl rfl rfl))
      [himr, hamr] => [ha]
  · rw [ty_tmrs_err hwf.wf_ty (by omega), bind_tc_ok]
    exact ⟨_, _, _, _, rfl, fun ⟨h, _⟩ => ha h, PushErr.of_hwf hwf⟩

-- (2) unit

theorem node_push_unit_refines (a unit_ty : Std.U32) :
    push_result (node.node_push_unit tys tmrs ty_len nodes roots node_len a unit_ty)
        as idx nodes' roots' node_len' =>
      ∃ (ha : a.val < ty_len.val) (hu : unit_ty.val < ty_len.val)
        (hU : .unit = tyDenote ⟨unit_ty.val, hu⟩),
        StoredNode idx nodes' roots' node_len'
          { op := node.OP_UNIT, left := 0#u32, right := 0#u32, src_ty := a, tgt_ty := unit_ty,
            aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
          ⟨a.val, ha⟩ ⟨unit_ty.val, hu⟩ (castTerm rfl hU .unit)
    requires (∃ (_ : a.val < ty_len.val) (hu : unit_ty.val < ty_len.val),
      tyDenote ⟨unit_ty.val, hu⟩ = .unit ∧ HasCapacity nodes roots node_len) := by
  unfold node.node_push_unit
  by_cases hab : a.val < ty_len.val ∧ unit_ty.val < ty_len.val
  · obtain ⟨ha, hu⟩ := hab; rw [ty_tmrs_ok hwf.wf_ty ha hu, bind_tc_ok]
    set aIdx : Fin ty_len.val := ⟨a.val, ha⟩; set uIdx : Fin ty_len.val := ⟨unit_ty.val, hu⟩
    set ta := tmrs.val[a.val]'(Nat.lt_of_lt_of_le ha hwf.wf_ty.len_le_tmrs)
    set tu := tmrs.val[unit_ty.val]'(Nat.lt_of_lt_of_le hu hwf.wf_ty.len_le_tmrs)
    obtain ⟨b, hb, hb_iff⟩ := ty_is_unit_wf hwf.wf_ty unit_ty
    cases b with
    | false =>
      refine ⟨core.result.Result.Err node.NodeError.InvalidType, nodes, roots, node_len,
        by simp [hb], ?_, PushErr.of_hwf hwf⟩
      exact fun ⟨_, hu', hU, _⟩ => absurd (hb_iff.mpr ⟨hu', hU⟩) Bool.false_ne_true
    | true =>
      obtain ⟨_, hU⟩ := hb_iff.mp rfl
      obtain ⟨imr, himr, himr_b⟩ := cmr_unit_refines
      obtain ⟨amr, hamr, hamr_b⟩ := amr_unit_refines ta
      let tm : Simplicity.Term J (tyDenote aIdx) (tyDenote uIdx) := castTerm rfl hU.symm .unit
      let nd : node.Node := {
        op := node.OP_UNIT, left := 0#u32, right := 0#u32, src_ty := a, tgt_ty := unit_ty,
        aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32
      }
      finish_push hwf nd (mk_roots_for_term (jr := jr) tm imr imr amr ta tu
        (by simp only [tm, cmr_castTerm]; exact himr_b)
        (by simp only [tm, imr_castTerm]; exact himr_b)
        (by simp only [tm, amr_castTerm, Simplicity.Merkle.amr]; rw [hamr_b, wfTy_tmr_hash hwf.wf_ty aIdx])
        (wfTy_tmr_bytes hwf.wf_ty aIdx) (wfTy_tmr_bytes hwf.wf_ty uIdx))
        (aIdx uIdx tm rfl rfl (NodeOpWf.unit hU.symm rfl rfl rfl rfl))
        [hb, himr, hamr] => [ha, hu, hU.symm]
  · rw [ty_tmrs_err hwf.wf_ty hab, bind_tc_ok]
    exact ⟨_, _, _, _, rfl, fun ⟨ha, hu, _⟩ => hab ⟨ha, hu⟩, PushErr.of_hwf hwf⟩

-- (3–4) injl & injr

private theorem node_push_inj_refines (isLeft : Bool) (t sum_ty : Std.U32) :
    push_result ((if isLeft then node.node_push_injl else node.node_push_injr)
        tys tmrs ty_len nodes roots node_len t sum_ty) as idx nodes' roots' node_len' =>
      ∃ (ht : t.val < node_len.val) (hsum : sum_ty.val < ty_len.val) (X : Simplicity.Ty)
        (hSum : (if isLeft then .sum (tyDenote (tgtIdx ⟨t.val, ht⟩)) X
          else .sum X (tyDenote (tgtIdx ⟨t.val, ht⟩))) = tyDenote ⟨sum_ty.val, hsum⟩),
        StoredNode idx nodes' roots' node_len'
          { op := if isLeft then node.OP_INJL else node.OP_INJR, left := t, right := 0#u32,
            src_ty := (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)).src_ty,
            tgt_ty := sum_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
          (srcIdx ⟨t.val, ht⟩) ⟨sum_ty.val, hsum⟩
          (castTerm rfl hSum
            (if hL : isLeft then castTerm rfl (by simp [hL]) (.injl (C := X) (denote ⟨t.val, ht⟩))
             else castTerm rfl (by simp [hL]) (.injr (B := X) (denote ⟨t.val, ht⟩))))
    requires (∃ (ht : t.val < node_len.val) (b c : Std.U32),
      IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys sum_ty types.TY_SUM b c ∧
      (if isLeft then b.val else c.val) = (tgtIdx ⟨t.val, ht⟩).val ∧
      HasCapacity nodes roots node_len) := by
  by_cases ht : t.val < node_len.val
  · set tFin : Fin node_len.val := ⟨t.val, ht⟩
    set nt := nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes) with hnt_def
    set rt := roots.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_roots) with hrt_def
    obtain ⟨r1, hr1, hr1_s⟩ := ty_split_wf hwf.wf_ty sum_ty types.TY_SUM node.NodeError.InvalidType
    cases r1 with
    | Err e =>
      refine ⟨core.result.Result.Err e, nodes, roots, node_len, ?_, ?_, PushErr.of_hwf hwf⟩
      · cases isLeft <;>
          simp [node.node_push_injl, node.node_push_injr, child_wf hwf t, ht, hr1]
      · exact fun ⟨_, b, c, htag, _⟩ => hr1_s b c htag
    | Ok bc =>
      rcases bc with ⟨b, c⟩
      by_cases hmeq : (if isLeft then b.val else c.val) = nt.tgt_ty.val
      · obtain ⟨hsum, hb, hc, hSum0⟩ := hr1_s.sum_denote hwf.wf_ty
        have hsrc_lt := hwf.src_ty_lt tFin; have hrt := hwf.child_roots_hash tFin
        set ta := tmrs.val[nt.src_ty.val]'(Nat.lt_of_lt_of_le hsrc_lt hwf.wf_ty.len_le_tmrs)
        set ts := tmrs.val[sum_ty.val]'(Nat.lt_of_lt_of_le hsum hwf.wf_ty.len_le_tmrs)
        set tb := tmrs.val[b.val]'(Nat.lt_of_lt_of_le hb hwf.wf_ty.len_le_tmrs)
        set tc := tmrs.val[c.val]'(Nat.lt_of_lt_of_le hc hwf.wf_ty.len_le_tmrs)
        have htm1 : node.ty_tmrs tys tmrs ty_len nt.src_ty sum_ty =
            ok (core.result.Result.Ok (ta, ts)) := ty_tmrs_ok hwf.wf_ty hsrc_lt hsum
        have htm2 : node.ty_tmrs tys tmrs ty_len b c =
            ok (core.result.Result.Ok (tb, tc)) := ty_tmrs_ok hwf.wf_ty hb hc
        cases isLeft
        case' false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hmeq
          have hcomponent : (⟨c.val, hc⟩ : Fin ty_len.val) = tgtIdx tFin :=
            Fin.ext (hmeq.trans (hwf.entry_wf tFin).2.1)
          have hSum : .sum (tyDenote ⟨b.val, hb⟩) (tyDenote (tgtIdx tFin)) =
              tyDenote ⟨sum_ty.val, hsum⟩ := by rw [← hcomponent, hSum0]
          obtain ⟨imr, himr, himr_b⟩ := cmr_injr_refines rt.imr
          obtain ⟨amr, hamr, hamr_b⟩ := amr_injr_refines ta tb tc rt.amr
          obtain ⟨cmr, hcmr, hcmr_b⟩ := cmr_injr_refines rt.cmr
          let tm : Simplicity.Term J (tyDenote (srcIdx tFin)) (tyDenote ⟨sum_ty.val, hsum⟩) :=
            castTerm rfl hSum (.injr (B := tyDenote ⟨b.val, hb⟩) (denote tFin))
          set nd : node.Node := {
            op := node.OP_INJR, left := t, right := 0#u32, src_ty := nt.src_ty,
            tgt_ty := sum_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32
          }
        case' true =>
          simp only [↓reduceIte] at hmeq
          have hcomponent : (⟨b.val, hb⟩ : Fin ty_len.val) = tgtIdx tFin :=
            Fin.ext (hmeq.trans (hwf.entry_wf tFin).2.1)
          have hSum : .sum (tyDenote (tgtIdx tFin)) (tyDenote ⟨c.val, hc⟩) =
              tyDenote ⟨sum_ty.val, hsum⟩ := by rw [← hcomponent, hSum0]
          obtain ⟨imr, himr, himr_b⟩ := cmr_injl_refines rt.imr
          obtain ⟨amr, hamr, hamr_b⟩ := amr_injl_refines ta tb tc rt.amr
          obtain ⟨cmr, hcmr, hcmr_b⟩ := cmr_injl_refines rt.cmr
          let tm : Simplicity.Term J (tyDenote (srcIdx tFin)) (tyDenote ⟨sum_ty.val, hsum⟩) :=
            castTerm rfl hSum (.injl (C := tyDenote ⟨c.val, hc⟩) (denote tFin))
          set nd : node.Node := {
            op := node.OP_INJL, left := t, right := 0#u32, src_ty := nt.src_ty,
            tgt_ty := sum_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32
          }
        all_goals
          finish_push hwf nd (mk_roots_for_term (jr := jr) tm cmr imr amr ta ts
            (by simp only [tm, cmr_castTerm, Simplicity.Merkle.cmr]; rw [hcmr_b, hrt.1])
            (by simp only [tm, imr_castTerm, Simplicity.Merkle.imr]; rw [himr_b, hrt.2.1])
            (by
              simp only [tm, amr_castTerm, Simplicity.Merkle.amr]
              rw [hamr_b, node_src_tmr_hash hwf tFin, wfTy_tmr_hash hwf.wf_ty ⟨b.val, hb⟩,
                wfTy_tmr_hash hwf.wf_ty ⟨c.val, hc⟩, hcomponent, hrt.2.2.2])
            (node_src_tmr_bytes hwf tFin) (wfTy_tmr_bytes hwf.wf_ty ⟨sum_ty.val, hsum⟩))
            ((srcIdx tFin) ⟨sum_ty.val, hsum⟩ tm
            (hwf.entry_wf tFin).1 rfl (by first
              | exact NodeOpWf.injr ht (tyDenote ⟨b.val, hb⟩) rfl hSum rfl rfl rfl
              | exact NodeOpWf.injl ht (tyDenote ⟨c.val, hc⟩) rfl hSum rfl rfl rfl))
            [node.node_push_injl, node.node_push_injr, child_wf hwf t, ht,
              hnt_def.symm, hrt_def.symm, hr1, hmeq, htm1, htm2, himr, hamr, hcmr] =>
            [ht, hsum, _, hSum]
      · refine ⟨core.result.Result.Err node.NodeError.TypeMismatch, nodes, roots, node_len,
          by cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hmeq <;>
            simp [node.node_push_injl, node.node_push_injr, child_wf hwf t, ht,
              hnt_def.symm, hrt_def.symm, hr1, u32_eq_iff, hmeq],
          ?_, PushErr.of_hwf hwf⟩
        rintro ⟨_, b', c', htag', heq', _⟩; obtain ⟨rfl, rfl⟩ := hr1_s.unique htag'
        exact hmeq (heq'.trans (hwf.entry_wf tFin).2.1.symm)
  · exact ⟨core.result.Result.Err node.NodeError.InvalidChild, nodes, roots, node_len,
      by cases isLeft <;> simp [node.node_push_injl, node.node_push_injr, child_wf hwf t, ht],
      fun ⟨h, _⟩ => ht h, PushErr.of_hwf hwf⟩

theorem node_push_injl_refines (t sum_ty : Std.U32) :
    push_result (node.node_push_injl tys tmrs ty_len nodes roots node_len t sum_ty)
        as idx nodes' roots' node_len' =>
      ∃ (ht : t.val < node_len.val) (hsum : sum_ty.val < ty_len.val) (C : Simplicity.Ty)
        (hSum : .sum (tyDenote (tgtIdx ⟨t.val, ht⟩)) C = tyDenote ⟨sum_ty.val, hsum⟩),
        StoredNode idx nodes' roots' node_len'
          { op := node.OP_INJL, left := t, right := 0#u32,
            src_ty := (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)).src_ty,
            tgt_ty := sum_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
          (srcIdx ⟨t.val, ht⟩) ⟨sum_ty.val, hsum⟩
          (castTerm rfl hSum (.injl (C := C) (denote ⟨t.val, ht⟩)))
    requires (∃ (ht : t.val < node_len.val) (b c : Std.U32),
      IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys sum_ty types.TY_SUM b c ∧
      b.val = (tgtIdx ⟨t.val, ht⟩).val ∧ HasCapacity nodes roots node_len) :=
  node_push_inj_refines ty_len node_len hwf true t sum_ty

theorem node_push_injr_refines (t sum_ty : Std.U32) :
    push_result (node.node_push_injr tys tmrs ty_len nodes roots node_len t sum_ty)
        as idx nodes' roots' node_len' =>
      ∃ (ht : t.val < node_len.val) (hsum : sum_ty.val < ty_len.val) (B : Simplicity.Ty)
        (hSum : .sum B (tyDenote (tgtIdx ⟨t.val, ht⟩)) = tyDenote ⟨sum_ty.val, hsum⟩),
        StoredNode idx nodes' roots' node_len'
          { op := node.OP_INJR, left := t, right := 0#u32,
            src_ty := (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)).src_ty,
            tgt_ty := sum_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
          (srcIdx ⟨t.val, ht⟩) ⟨sum_ty.val, hsum⟩
          (castTerm rfl hSum (.injr (B := B) (denote ⟨t.val, ht⟩)))
    requires (∃ (ht : t.val < node_len.val) (b c : Std.U32),
      IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys sum_ty types.TY_SUM b c ∧
      c.val = (tgtIdx ⟨t.val, ht⟩).val ∧ HasCapacity nodes roots node_len) :=
  node_push_inj_refines ty_len node_len hwf false t sum_ty

-- (5–6) take & drop

private theorem node_push_proj_refines (isTake : Bool) (t prod_ty : Std.U32) :
    push_result ((if isTake then node.node_push_take else node.node_push_drop)
        tys tmrs ty_len nodes roots node_len t prod_ty) as idx nodes' roots' node_len' =>
      ∃ (ht : t.val < node_len.val) (hprod : prod_ty.val < ty_len.val) (X : Simplicity.Ty)
        (hProd : (if isTake then .prod (tyDenote (srcIdx ⟨t.val, ht⟩)) X
          else .prod X (tyDenote (srcIdx ⟨t.val, ht⟩))) = tyDenote ⟨prod_ty.val, hprod⟩),
        StoredNode idx nodes' roots' node_len'
          { op := if isTake then node.OP_TAKE else node.OP_DROP, left := t, right := 0#u32,
            src_ty := prod_ty,
            tgt_ty := (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)).tgt_ty,
            aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
          ⟨prod_ty.val, hprod⟩ (tgtIdx ⟨t.val, ht⟩)
          (castTerm hProd rfl
            (if hT : isTake then castTerm (by simp [hT]) rfl (.take (B := X) (denote ⟨t.val, ht⟩))
             else castTerm (by simp [hT]) rfl (.drop (A := X) (denote ⟨t.val, ht⟩))))
    requires (∃ (ht : t.val < node_len.val) (a b : Std.U32),
      IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys prod_ty types.TY_PROD a b ∧
      (if isTake then a.val else b.val) = (srcIdx ⟨t.val, ht⟩).val ∧
      HasCapacity nodes roots node_len) := by
  by_cases ht : t.val < node_len.val
  · set tFin : Fin node_len.val := ⟨t.val, ht⟩
    set nt := nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes) with hnt_def
    set rt := roots.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_roots) with hrt_def
    obtain ⟨r1, hr1, hr1_s⟩ :=
      ty_split_wf hwf.wf_ty prod_ty types.TY_PROD node.NodeError.InvalidType
    cases r1 with
    | Err e =>
      refine ⟨core.result.Result.Err e, nodes, roots, node_len, ?_, ?_, PushErr.of_hwf hwf⟩
      · cases isTake <;>
          simp [node.node_push_take, node.node_push_drop, child_wf hwf t, ht, hr1]
      · exact fun ⟨_, a, b, htag, _⟩ => hr1_s a b htag
    | Ok ab =>
      rcases ab with ⟨a, b⟩
      by_cases hmeq : (if isTake then a.val else b.val) = nt.src_ty.val
      · obtain ⟨hprod, ha, hb, hProd0⟩ := hr1_s.prod_denote hwf.wf_ty
        have htgt_lt := hwf.tgt_ty_lt tFin; have hrt := hwf.child_roots_hash tFin
        set tp := tmrs.val[prod_ty.val]'(Nat.lt_of_lt_of_le hprod hwf.wf_ty.len_le_tmrs)
        set tc := tmrs.val[nt.tgt_ty.val]'(Nat.lt_of_lt_of_le htgt_lt hwf.wf_ty.len_le_tmrs)
        set ta := tmrs.val[a.val]'(Nat.lt_of_lt_of_le ha hwf.wf_ty.len_le_tmrs)
        set tb := tmrs.val[b.val]'(Nat.lt_of_lt_of_le hb hwf.wf_ty.len_le_tmrs)
        have htm1 : node.ty_tmrs tys tmrs ty_len prod_ty nt.tgt_ty =
            ok (core.result.Result.Ok (tp, tc)) := ty_tmrs_ok hwf.wf_ty hprod htgt_lt
        have htm2 : node.ty_tmrs tys tmrs ty_len a b =
            ok (core.result.Result.Ok (ta, tb)) := ty_tmrs_ok hwf.wf_ty ha hb
        cases isTake
        case' false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hmeq
          have hcomponent : (⟨b.val, hb⟩ : Fin ty_len.val) = srcIdx tFin :=
            Fin.ext (hmeq.trans (hwf.entry_wf tFin).1)
          have hProd : .prod (tyDenote ⟨a.val, ha⟩) (tyDenote (srcIdx tFin)) =
              tyDenote ⟨prod_ty.val, hprod⟩ := by rw [← hcomponent, hProd0]
          obtain ⟨imr, himr, himr_b⟩ := cmr_drop_refines rt.imr
          obtain ⟨amr, hamr, hamr_b⟩ := amr_drop_refines ta tb tc rt.amr
          obtain ⟨cmr, hcmr, hcmr_b⟩ := cmr_drop_refines rt.cmr
          let tm : Simplicity.Term J (tyDenote ⟨prod_ty.val, hprod⟩) (tyDenote (tgtIdx tFin)) :=
            castTerm hProd rfl (.drop (A := tyDenote ⟨a.val, ha⟩) (denote tFin))
          set nd : node.Node := {
            op := node.OP_DROP, left := t, right := 0#u32, src_ty := prod_ty,
            tgt_ty := nt.tgt_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32
          }
        case' true =>
          simp only [↓reduceIte] at hmeq
          have hcomponent : (⟨a.val, ha⟩ : Fin ty_len.val) = srcIdx tFin :=
            Fin.ext (hmeq.trans (hwf.entry_wf tFin).1)
          have hProd : .prod (tyDenote (srcIdx tFin)) (tyDenote ⟨b.val, hb⟩) =
              tyDenote ⟨prod_ty.val, hprod⟩ := by rw [← hcomponent, hProd0]
          obtain ⟨imr, himr, himr_b⟩ := cmr_take_refines rt.imr
          obtain ⟨amr, hamr, hamr_b⟩ := amr_take_refines ta tb tc rt.amr
          obtain ⟨cmr, hcmr, hcmr_b⟩ := cmr_take_refines rt.cmr
          let tm : Simplicity.Term J (tyDenote ⟨prod_ty.val, hprod⟩) (tyDenote (tgtIdx tFin)) :=
            castTerm hProd rfl (.take (B := tyDenote ⟨b.val, hb⟩) (denote tFin))
          set nd : node.Node := {
            op := node.OP_TAKE, left := t, right := 0#u32, src_ty := prod_ty,
            tgt_ty := nt.tgt_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32
          }
        all_goals
          finish_push hwf nd (mk_roots_for_term (jr := jr) tm cmr imr amr tp tc
            (by simp only [tm, cmr_castTerm, Simplicity.Merkle.cmr]; rw [hcmr_b, hrt.1])
            (by simp only [tm, imr_castTerm, Simplicity.Merkle.imr]; rw [himr_b, hrt.2.1])
            (by
              simp only [tm, amr_castTerm, Simplicity.Merkle.amr]
              rw [hamr_b, wfTy_tmr_hash hwf.wf_ty ⟨a.val, ha⟩, wfTy_tmr_hash hwf.wf_ty ⟨b.val, hb⟩,
                hcomponent, node_tgt_tmr_hash hwf tFin, hrt.2.2.2])
            (wfTy_tmr_bytes hwf.wf_ty ⟨prod_ty.val, hprod⟩) (node_tgt_tmr_bytes hwf tFin))
            (⟨prod_ty.val, hprod⟩ (tgtIdx tFin) tm
            rfl (hwf.entry_wf tFin).2.1 (by first
              | exact NodeOpWf.drop ht (tyDenote ⟨a.val, ha⟩) hProd rfl rfl rfl rfl
              | exact NodeOpWf.take ht (tyDenote ⟨b.val, hb⟩) hProd rfl rfl rfl rfl))
            [node.node_push_take, node.node_push_drop, child_wf hwf t, ht,
              hnt_def.symm, hrt_def.symm, hr1, hmeq, htm1, htm2, himr, hamr, hcmr] =>
            [ht, hprod, _, hProd]
      · refine ⟨core.result.Result.Err node.NodeError.TypeMismatch, nodes, roots, node_len,
          by cases isTake <;> simp only [Bool.false_eq_true, ↓reduceIte] at hmeq <;>
            simp [node.node_push_take, node.node_push_drop, child_wf hwf t, ht,
              hnt_def.symm, hrt_def.symm, hr1, u32_eq_iff, hmeq],
          ?_, PushErr.of_hwf hwf⟩
        rintro ⟨_, a', b', htag', heq', _⟩; obtain ⟨rfl, rfl⟩ := hr1_s.unique htag'
        exact hmeq (heq'.trans (hwf.entry_wf tFin).1.symm)
  · exact ⟨core.result.Result.Err node.NodeError.InvalidChild, nodes, roots, node_len,
      by cases isTake <;> simp [node.node_push_take, node.node_push_drop, child_wf hwf t, ht],
      fun ⟨h, _⟩ => ht h, PushErr.of_hwf hwf⟩

theorem node_push_take_refines (t prod_ty : Std.U32) :
    push_result (node.node_push_take tys tmrs ty_len nodes roots node_len t prod_ty)
        as idx nodes' roots' node_len' =>
      ∃ (ht : t.val < node_len.val) (hprod : prod_ty.val < ty_len.val) (B : Simplicity.Ty)
        (hProd : .prod (tyDenote (srcIdx ⟨t.val, ht⟩)) B = tyDenote ⟨prod_ty.val, hprod⟩),
        StoredNode idx nodes' roots' node_len'
          { op := node.OP_TAKE, left := t, right := 0#u32, src_ty := prod_ty,
            tgt_ty := (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)).tgt_ty,
            aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
          ⟨prod_ty.val, hprod⟩ (tgtIdx ⟨t.val, ht⟩)
          (castTerm hProd rfl (.take (B := B) (denote ⟨t.val, ht⟩)))
    requires (∃ (ht : t.val < node_len.val) (a b : Std.U32),
      IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys prod_ty types.TY_PROD a b ∧
      a.val = (srcIdx ⟨t.val, ht⟩).val ∧ HasCapacity nodes roots node_len) :=
  node_push_proj_refines ty_len node_len hwf true t prod_ty

theorem node_push_drop_refines (t prod_ty : Std.U32) :
    push_result (node.node_push_drop tys tmrs ty_len nodes roots node_len t prod_ty)
        as idx nodes' roots' node_len' =>
      ∃ (ht : t.val < node_len.val) (hprod : prod_ty.val < ty_len.val) (A : Simplicity.Ty)
        (hProd : .prod A (tyDenote (srcIdx ⟨t.val, ht⟩)) = tyDenote ⟨prod_ty.val, hprod⟩),
        StoredNode idx nodes' roots' node_len'
          { op := node.OP_DROP, left := t, right := 0#u32, src_ty := prod_ty,
            tgt_ty := (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)).tgt_ty,
            aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
          ⟨prod_ty.val, hprod⟩ (tgtIdx ⟨t.val, ht⟩)
          (castTerm hProd rfl (.drop (A := A) (denote ⟨t.val, ht⟩)))
    requires (∃ (ht : t.val < node_len.val) (a b : Std.U32),
      IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys prod_ty types.TY_PROD a b ∧
      b.val = (srcIdx ⟨t.val, ht⟩).val ∧ HasCapacity nodes roots node_len) :=
  node_push_proj_refines ty_len node_len hwf false t prod_ty

-- (7) comp

theorem node_push_comp_refines (s t : Std.U32) :
    push_result (node.node_push_comp tys tmrs ty_len nodes roots node_len s t)
        as idx nodes' roots' node_len' =>
      ∃ (hs : s.val < node_len.val) (ht : t.val < node_len.val)
        (hmid : tgtIdx ⟨s.val, hs⟩ = srcIdx ⟨t.val, ht⟩),
        StoredNode idx nodes' roots' node_len'
          { op := node.OP_COMP, left := s, right := t,
            src_ty := (nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes)).src_ty,
            tgt_ty := (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)).tgt_ty,
            aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
          (srcIdx ⟨s.val, hs⟩) (tgtIdx ⟨t.val, ht⟩)
          (.comp (denote ⟨s.val, hs⟩)
            (castTerm (congrArg tyDenote hmid.symm) rfl (denote ⟨t.val, ht⟩)))
    requires (∃ (hs : s.val < node_len.val) (ht : t.val < node_len.val),
      tgtIdx ⟨s.val, hs⟩ = srcIdx ⟨t.val, ht⟩ ∧ HasCapacity nodes roots node_len) := by
  unfold node.node_push_comp
  by_cases hs : s.val < node_len.val
  · rw [child_wf hwf s, dif_pos hs, bind_tc_ok]
    set sFin : Fin node_len.val := ⟨s.val, hs⟩
    set ns := nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes)
    set rs := roots.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_roots)
    by_cases ht : t.val < node_len.val
    · have hct : node.child nodes roots node_len t =
          ok (.Ok (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes),
                   roots.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_roots))) := by
        rw [child_wf hwf t, dif_pos ht]
      set tFin : Fin node_len.val := ⟨t.val, ht⟩
      set nt := nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)
      set rt := roots.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_roots)
      by_cases hmeq : ns.tgt_ty.val = nt.src_ty.val
      · have hmid : tgtIdx sFin = srcIdx tFin :=
          Fin.ext (by rw [← (hwf.entry_wf sFin).2.1, hmeq, (hwf.entry_wf tFin).1])
        have hsrc_lt := hwf.src_ty_lt sFin; have htgt_lt := hwf.tgt_ty_lt tFin
        have hmid_lt := hwf.tgt_ty_lt sFin
        set ta := tmrs.val[ns.src_ty.val]'(Nat.lt_of_lt_of_le hsrc_lt hwf.wf_ty.len_le_tmrs)
        set tc := tmrs.val[nt.tgt_ty.val]'(Nat.lt_of_lt_of_le htgt_lt hwf.wf_ty.len_le_tmrs)
        set tb := tmrs.val[ns.tgt_ty.val]'(Nat.lt_of_lt_of_le hmid_lt hwf.wf_ty.len_le_tmrs)
        obtain ⟨imr, himr, himr_b⟩ := cmr_comp_refines rs.imr rt.imr
        obtain ⟨amr, hamr, hamr_b⟩ := amr_comp_refines ta tb tc rs.amr rt.amr
        obtain ⟨cmr, hcmr, hcmr_b⟩ := cmr_comp_refines rs.cmr rt.cmr
        have hrs := hwf.child_roots_hash sFin; have hrt := hwf.child_roots_hash tFin
        let tm : Simplicity.Term J (tyDenote (srcIdx sFin)) (tyDenote (tgtIdx tFin)) :=
          .comp (denote sFin) (castTerm (congrArg tyDenote hmid.symm) rfl (denote tFin))
        set nd : node.Node := {
          op := node.OP_COMP, left := s, right := t, src_ty := ns.src_ty, tgt_ty := nt.tgt_ty,
          aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32
        }
        have htm1 : node.ty_tmrs tys tmrs ty_len ns.src_ty nt.tgt_ty =
            ok (core.result.Result.Ok (ta, tc)) := ty_tmrs_ok hwf.wf_ty hsrc_lt htgt_lt
        have htm2 : node.ty_tmrs tys tmrs ty_len ns.tgt_ty ns.tgt_ty =
            ok (core.result.Result.Ok (tb, tb)) := ty_tmrs_ok hwf.wf_ty hmid_lt hmid_lt
        finish_push hwf nd (mk_roots_for_term (jr := jr) tm cmr imr amr ta tc
          (by simp only [tm, Simplicity.Merkle.cmr, cmr_castTerm]; rw [hcmr_b, hrs.1, hrt.1])
          (by simp only [tm, Simplicity.Merkle.imr, imr_castTerm]; rw [himr_b, hrs.2.1, hrt.2.1])
          (by
            simp only [tm, Simplicity.Merkle.amr, amr_castTerm]
            rw [hamr_b, node_src_tmr_hash hwf sFin, node_tgt_tmr_hash hwf sFin,
              node_tgt_tmr_hash hwf tFin, hrs.2.2.2, hrt.2.2.2])
          (node_src_tmr_bytes hwf sFin) (node_tgt_tmr_bytes hwf tFin))
          ((srcIdx sFin) (tgtIdx tFin) tm
          (hwf.entry_wf sFin).1 (hwf.entry_wf tFin).2.1
          (NodeOpWf.comp (nd := nd) hs ht rfl hmid rfl rfl rfl))
          [hct, hmeq, htm1, htm2, himr, hamr, hcmr] => [hs, ht, hmid]
      · refine ⟨core.result.Result.Err node.NodeError.TypeMismatch, nodes, roots, node_len,
          by simp [hct, u32_eq_iff, hmeq], ?_, PushErr.of_hwf hwf⟩
        exact fun ⟨_, _, hmid, _⟩ =>
          hmeq ((hwf.entry_wf sFin).2.1.trans ((congrArg Fin.val hmid).trans (hwf.entry_wf tFin).1.symm))
    · exact ⟨core.result.Result.Err node.NodeError.InvalidChild, nodes, roots, node_len,
        by simp [child_wf hwf t, ht], fun ⟨_, h, _⟩ => ht h, PushErr.of_hwf hwf⟩
  · rw [child_wf hwf s, dif_neg hs, bind_tc_ok]
    exact ⟨_, _, _, _, rfl, fun ⟨h, _⟩ => hs h, PushErr.of_hwf hwf⟩

-- (8) case

theorem node_push_case_refines (s t prod_ab_c : Std.U32) :
    push_result (node.node_push_case tys tmrs ty_len nodes roots node_len s t prod_ab_c)
        as idx nodes' roots' node_len' =>
      ∃ (hs : s.val < node_len.val) (ht : t.val < node_len.val) (hp : prod_ab_c.val < ty_len.val)
        (A B C : Simplicity.Ty)
        (hP : .prod (.sum A B) C = tyDenote ⟨prod_ab_c.val, hp⟩)
        (hsSrc : tyDenote (srcIdx ⟨s.val, hs⟩) = .prod A C)
        (htSrc : tyDenote (srcIdx ⟨t.val, ht⟩) = .prod B C)
        (htTgt : tgtIdx ⟨t.val, ht⟩ = tgtIdx ⟨s.val, hs⟩),
        StoredNode idx nodes' roots' node_len'
          { op := node.OP_CASE, left := s, right := t, src_ty := prod_ab_c,
            tgt_ty := (nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes)).tgt_ty,
            aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
          ⟨prod_ab_c.val, hp⟩ (tgtIdx ⟨s.val, hs⟩)
          (castTerm hP rfl (.case (castTerm hsSrc rfl (denote ⟨s.val, hs⟩))
            (castTerm htSrc (congrArg tyDenote htTgt) (denote ⟨t.val, ht⟩))))
    requires (∃ (hs : s.val < node_len.val) (ht : t.val < node_len.val) (a b c : Std.U32),
      IsCaseSrc tys ty_len.val hwf.wf_ty.len_le_tys prod_ab_c a b c ∧
      IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys
        (nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes)).src_ty types.TY_PROD a c ∧
      IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys
        (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)).src_ty types.TY_PROD b c ∧
      tgtIdx ⟨s.val, hs⟩ = tgtIdx ⟨t.val, ht⟩ ∧ HasCapacity nodes roots node_len) := by
  unfold node.node_push_case
  by_cases hs : s.val < node_len.val
  · rw [child_wf hwf s, dif_pos hs, bind_tc_ok]
    set sFin : Fin node_len.val := ⟨s.val, hs⟩
    set ns := nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes)
    set rs := roots.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_roots)
    by_cases ht : t.val < node_len.val
    · have hct : node.child nodes roots node_len t =
          ok (.Ok (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes),
                   roots.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_roots))) := by
        rw [child_wf hwf t, dif_pos ht]
      set tFin : Fin node_len.val := ⟨t.val, ht⟩
      set nt := nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)
      set rt := roots.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_roots)
      obtain ⟨r2, hr2, hr2_s⟩ := ty_case_split_wf hwf.wf_ty prod_ab_c
      cases r2 with
      | Err e =>
        exact ⟨core.result.Result.Err e, nodes, roots, node_len, by simp [hct, hr2],
          fun ⟨_, _, a, b, c, hcs, _⟩ => hr2_s a b c hcs, PushErr.of_hwf hwf⟩
      | Ok abc =>
        rcases abc with ⟨a, b, c⟩
        obtain ⟨r3, hr3, hr3_s⟩ := ty_expect_prod_wf hwf.wf_ty ns.src_ty a c
        cases r3 with
        | Err e =>
          refine ⟨core.result.Result.Err e, nodes, roots, node_len,
            by simp [hct, hr2, hr3], ?_, PushErr.of_hwf hwf⟩
          rintro ⟨_, _, _, _, _, hcs', hsp', _⟩
          obtain ⟨rfl, rfl, rfl⟩ := hr2_s.unique hcs'; exact hr3_s hsp'
        | Ok _ =>
          obtain ⟨r4, hr4, hr4_s⟩ := ty_expect_prod_wf hwf.wf_ty nt.src_ty b c
          cases r4 with
          | Err e =>
            refine ⟨core.result.Result.Err e, nodes, roots, node_len,
              by simp [hct, hr2, hr3, hr4], ?_, PushErr.of_hwf hwf⟩
            rintro ⟨_, _, _, _, _, hcs', _, htp', _⟩
            obtain ⟨rfl, rfl, rfl⟩ := hr2_s.unique hcs'; exact hr4_s htp'
          | Ok _ =>
            by_cases hdeq : ns.tgt_ty.val = nt.tgt_ty.val
            · obtain ⟨hp, ha, hb, hc, hP0⟩ := hr2_s.denote hwf.wf_ty
              obtain ⟨hsSrcLt, _, _, hsSrc0⟩ := hr3_s.prod_denote hwf.wf_ty
              obtain ⟨htSrcLt, _, _, htSrc0⟩ := hr4_s.prod_denote hwf.wf_ty
              have hsSrc : tyDenote (srcIdx sFin) =
                  .prod (tyDenote ⟨a.val, ha⟩) (tyDenote ⟨c.val, hc⟩) := by
                rw [← (Fin.ext (hwf.entry_wf sFin).1 : (⟨ns.src_ty.val, hsSrcLt⟩ : Fin ty_len.val) = srcIdx sFin), hsSrc0]
              have htSrc : tyDenote (srcIdx tFin) =
                  .prod (tyDenote ⟨b.val, hb⟩) (tyDenote ⟨c.val, hc⟩) := by
                rw [← (Fin.ext (hwf.entry_wf tFin).1 : (⟨nt.src_ty.val, htSrcLt⟩ : Fin ty_len.val) = srcIdx tFin), htSrc0]
              have htTgt : tgtIdx tFin = tgtIdx sFin :=
                Fin.ext (by rw [← (hwf.entry_wf tFin).2.1, ← hdeq, (hwf.entry_wf sFin).2.1])
              have hdLt := hwf.tgt_ty_lt sFin
              have hrs := hwf.child_roots_hash sFin; have hrt := hwf.child_roots_hash tFin
              set ta := tmrs.val[a.val]'(Nat.lt_of_lt_of_le ha hwf.wf_ty.len_le_tmrs)
              set tb := tmrs.val[b.val]'(Nat.lt_of_lt_of_le hb hwf.wf_ty.len_le_tmrs)
              set tc := tmrs.val[c.val]'(Nat.lt_of_lt_of_le hc hwf.wf_ty.len_le_tmrs)
              set td := tmrs.val[ns.tgt_ty.val]'(Nat.lt_of_lt_of_le hdLt hwf.wf_ty.len_le_tmrs)
              set tp := tmrs.val[prod_ab_c.val]'(Nat.lt_of_lt_of_le hp hwf.wf_ty.len_le_tmrs)
              obtain ⟨imr, himr, himr_b⟩ := cmr_case_refines rs.imr rt.imr
              obtain ⟨amr, hamr, hamr_b⟩ := amr_case_refines ta tb tc td rs.amr rt.amr
              obtain ⟨cmr, hcmr, hcmr_b⟩ := cmr_case_refines rs.cmr rt.cmr
              let tm : Simplicity.Term J (tyDenote ⟨prod_ab_c.val, hp⟩) (tyDenote (tgtIdx sFin)) :=
                castTerm hP0.symm rfl (.case (castTerm hsSrc rfl (denote sFin))
                  (castTerm htSrc (congrArg tyDenote htTgt) (denote tFin)))
              set nd : node.Node := {
                op := node.OP_CASE, left := s, right := t, src_ty := prod_ab_c,
                tgt_ty := ns.tgt_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32
              }
              have htm : node.tmrs_abcd tys tmrs ty_len a b c ns.tgt_ty prod_ab_c =
                  ok (core.result.Result.Ok (ta, tb, tc, td, tp)) :=
                tmrs_abcd_ok hwf.wf_ty ha hb hc hdLt hp
              finish_push hwf nd (mk_roots_for_term (jr := jr) tm cmr imr amr tp td
                (by simp only [tm, cmr_castTerm, Simplicity.Merkle.cmr]; rw [hcmr_b, hrs.1, hrt.1])
                (by simp only [tm, imr_castTerm, Simplicity.Merkle.imr]; rw [himr_b, hrs.2.1, hrt.2.1])
                (by
                  simp only [tm, amr_castTerm, Simplicity.Merkle.amr]
                  rw [hamr_b, wfTy_tmr_hash hwf.wf_ty ⟨a.val, ha⟩,
                    wfTy_tmr_hash hwf.wf_ty ⟨b.val, hb⟩, wfTy_tmr_hash hwf.wf_ty ⟨c.val, hc⟩,
                    node_tgt_tmr_hash hwf sFin, hrs.2.2.2, hrt.2.2.2])
                (wfTy_tmr_bytes hwf.wf_ty ⟨prod_ab_c.val, hp⟩) (node_tgt_tmr_bytes hwf sFin))
                (⟨prod_ab_c.val, hp⟩ (tgtIdx sFin) tm
                rfl (hwf.entry_wf sFin).2.1
                (NodeOpWf.case (nd := nd) hs ht (tyDenote ⟨a.val, ha⟩) (tyDenote ⟨b.val, hb⟩)
                  (tyDenote ⟨c.val, hc⟩) hP0.symm hsSrc htSrc rfl htTgt rfl rfl))
                [hct, hr2, hr3, hr4, hdeq, htm, himr, hamr, hcmr] =>
                [hs, ht, hp, _, _, _, hP0.symm, hsSrc, htSrc, htTgt]
            · refine ⟨core.result.Result.Err node.NodeError.TypeMismatch, nodes, roots, node_len,
                by simp [hct, hr2, hr3, hr4, u32_eq_iff, hdeq], ?_, PushErr.of_hwf hwf⟩
              exact fun ⟨_, _, _, _, _, _, _, _, hteq, _⟩ =>
                hdeq ((hwf.entry_wf sFin).2.1.trans ((congrArg Fin.val hteq).trans (hwf.entry_wf tFin).2.1.symm))
    · exact ⟨core.result.Result.Err node.NodeError.InvalidChild, nodes, roots, node_len,
        by simp [child_wf hwf t, ht], fun ⟨_, h, _⟩ => ht h, PushErr.of_hwf hwf⟩
  · rw [child_wf hwf s, dif_neg hs, bind_tc_ok]
    exact ⟨_, _, _, _, rfl, fun ⟨h, _⟩ => hs h, PushErr.of_hwf hwf⟩

-- (9–10) assertl & assertr

private theorem node_push_assert_refines (isLeft : Bool)
    (ch : Std.U32) (cmrH : Array Std.U8 32#usize) (prod_ab_c : Std.U32) :
    push_result
        ((if isLeft then node.node_push_assertl tys tmrs ty_len nodes roots node_len ch cmrH prod_ab_c
          else node.node_push_assertr tys tmrs ty_len nodes roots node_len cmrH ch prod_ab_c))
        as idx nodes' roots' node_len' =>
      ∃ (hch : ch.val < node_len.val) (hp : prod_ab_c.val < ty_len.val) (A B C : Simplicity.Ty)
        (hP : .prod (.sum A B) C = tyDenote ⟨prod_ab_c.val, hp⟩)
        (hSrc : tyDenote (srcIdx ⟨ch.val, hch⟩) = .prod (if isLeft then A else B) C),
        StoredNode idx nodes' roots' node_len'
          { op := if isLeft then node.OP_ASSERTL else node.OP_ASSERTR,
            left := if isLeft then ch else 0#u32, right := if isLeft then 0#u32 else ch,
            src_ty := prod_ab_c,
            tgt_ty := (nodes.val[ch.val]'(Nat.lt_of_lt_of_le hch hwf.len_le_nodes)).tgt_ty,
            aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
          ⟨prod_ab_c.val, hp⟩ (tgtIdx ⟨ch.val, hch⟩)
          (castTerm hP rfl
            (if hL : isLeft then
               .assertl (B := B)
                 (castTerm (by simpa [hL] using hSrc) rfl (denote ⟨ch.val, hch⟩))
                 (bytesToHash256 cmrH)
             else
               .assertr (A := A) (bytesToHash256 cmrH)
                 (castTerm (by simpa [hL] using hSrc) rfl (denote ⟨ch.val, hch⟩))))
    requires (∃ (hch : ch.val < node_len.val) (a b c : Std.U32),
      IsCaseSrc tys ty_len.val hwf.wf_ty.len_le_tys prod_ab_c a b c ∧
      IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys
        (nodes.val[ch.val]'(Nat.lt_of_lt_of_le hch hwf.len_le_nodes)).src_ty
        types.TY_PROD (if isLeft then a else b) c ∧ HasCapacity nodes roots node_len) := by
  by_cases hch : ch.val < node_len.val
  · set cFin : Fin node_len.val := ⟨ch.val, hch⟩
    set nc := nodes.val[ch.val]'(Nat.lt_of_lt_of_le hch hwf.len_le_nodes) with hnc_def
    set rc := roots.val[ch.val]'(Nat.lt_of_lt_of_le hch hwf.len_le_roots) with hrc_def
    obtain ⟨r1, hr1, hr1_s⟩ := ty_case_split_wf hwf.wf_ty prod_ab_c
    cases r1 with
    | Err e =>
      refine ⟨core.result.Result.Err e, nodes, roots, node_len, ?_, ?_, PushErr.of_hwf hwf⟩
      · cases isLeft <;>
          simp [node.node_push_assertl, node.node_push_assertr, child_wf hwf ch, hch, hr1]
      · exact fun ⟨_, a, b, c, hcs, _⟩ => hr1_s a b c hcs
    | Ok abc =>
      rcases abc with ⟨a, b, c⟩
      obtain ⟨r2, hr2, hr2_s⟩ := ty_expect_prod_wf hwf.wf_ty nc.src_ty (if isLeft then a else b) c
      cases r2 with
      | Err e =>
        refine ⟨core.result.Result.Err e, nodes, roots, node_len, ?_, ?_, PushErr.of_hwf hwf⟩
        · cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hr2 <;>
            simp [node.node_push_assertl, node.node_push_assertr, child_wf hwf ch, hch,
              hnc_def.symm, hrc_def.symm, hr1, hr2]
        · rintro ⟨_, _, _, _, hcs', hp', _⟩
          obtain ⟨rfl, rfl, rfl⟩ := hr1_s.unique hcs'; exact hr2_s hp'
      | Ok _ =>
        obtain ⟨hp, ha, hb, hc, hP0⟩ := hr1_s.denote hwf.wf_ty
        obtain ⟨hSrcLt, _, _, hSrc0⟩ := hr2_s.prod_denote hwf.wf_ty
        have hdLt := hwf.tgt_ty_lt cFin; have hrc_h := hwf.child_roots_hash cFin
        set ta := tmrs.val[a.val]'(Nat.lt_of_lt_of_le ha hwf.wf_ty.len_le_tmrs)
        set tb := tmrs.val[b.val]'(Nat.lt_of_lt_of_le hb hwf.wf_ty.len_le_tmrs)
        set tc := tmrs.val[c.val]'(Nat.lt_of_lt_of_le hc hwf.wf_ty.len_le_tmrs)
        set td := tmrs.val[nc.tgt_ty.val]'(Nat.lt_of_lt_of_le hdLt hwf.wf_ty.len_le_tmrs)
        set tp := tmrs.val[prod_ab_c.val]'(Nat.lt_of_lt_of_le hp hwf.wf_ty.len_le_tmrs)
        have htmrs : node.tmrs_abcd tys tmrs ty_len a b c nc.tgt_ty prod_ab_c =
            ok (core.result.Result.Ok (ta, tb, tc, td, tp)) :=
          tmrs_abcd_ok hwf.wf_ty ha hb hc hdLt hp
        cases isLeft
        case' false =>
          have hSrc : tyDenote (srcIdx cFin) =
              .prod (tyDenote ⟨b.val, hb⟩) (tyDenote ⟨c.val, hc⟩) := by
            rw [← (Fin.ext (hwf.entry_wf cFin).1 : (⟨nc.src_ty.val, hSrcLt⟩ : Fin ty_len.val) = srcIdx cFin)]
            exact hSrc0
          obtain ⟨imr, himr, himr_b⟩ := cmr_case_refines cmrH rc.imr
          obtain ⟨amr, hamr, hamr_b⟩ := amr_assertr_refines ta tb tc td cmrH rc.amr
          obtain ⟨cmr, hcmr, hcmr_b⟩ := cmr_case_refines cmrH rc.cmr
          let tm : Simplicity.Term J (tyDenote ⟨prod_ab_c.val, hp⟩) (tyDenote (tgtIdx cFin)) :=
            castTerm hP0.symm rfl
              (.assertr (A := tyDenote ⟨a.val, ha⟩) (bytesToHash256 cmrH)
                (castTerm hSrc rfl (denote cFin)))
          set nd : node.Node := {
            op := node.OP_ASSERTR, left := 0#u32, right := ch, src_ty := prod_ab_c,
            tgt_ty := nc.tgt_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32
          }
        case' true =>
          have hSrc : tyDenote (srcIdx cFin) =
              .prod (tyDenote ⟨a.val, ha⟩) (tyDenote ⟨c.val, hc⟩) := by
            rw [← (Fin.ext (hwf.entry_wf cFin).1 : (⟨nc.src_ty.val, hSrcLt⟩ : Fin ty_len.val) = srcIdx cFin)]
            exact hSrc0
          obtain ⟨imr, himr, himr_b⟩ := cmr_case_refines rc.imr cmrH
          obtain ⟨amr, hamr, hamr_b⟩ := amr_assertl_refines ta tb tc td rc.amr cmrH
          obtain ⟨cmr, hcmr, hcmr_b⟩ := cmr_case_refines rc.cmr cmrH
          let tm : Simplicity.Term J (tyDenote ⟨prod_ab_c.val, hp⟩) (tyDenote (tgtIdx cFin)) :=
            castTerm hP0.symm rfl
              (.assertl (B := tyDenote ⟨b.val, hb⟩)
                (castTerm hSrc rfl (denote cFin)) (bytesToHash256 cmrH))
          set nd : node.Node := {
            op := node.OP_ASSERTL, left := ch, right := 0#u32, src_ty := prod_ab_c,
            tgt_ty := nc.tgt_ty, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32
          }
        all_goals
          simp at hr2
          finish_push hwf nd (mk_roots_for_term (jr := jr) tm cmr imr amr tp td
            (by simp only [tm, cmr_castTerm, Simplicity.Merkle.cmr]; rw [hcmr_b, hrc_h.1])
            (by simp only [tm, imr_castTerm, Simplicity.Merkle.imr]; rw [himr_b, hrc_h.2.1])
            (by
              simp only [tm, amr_castTerm, Simplicity.Merkle.amr]
              rw [hamr_b, wfTy_tmr_hash hwf.wf_ty ⟨a.val, ha⟩, wfTy_tmr_hash hwf.wf_ty ⟨b.val, hb⟩,
                wfTy_tmr_hash hwf.wf_ty ⟨c.val, hc⟩, node_tgt_tmr_hash hwf cFin, hrc_h.2.2.2])
            (wfTy_tmr_bytes hwf.wf_ty ⟨prod_ab_c.val, hp⟩) (node_tgt_tmr_bytes hwf cFin))
            (⟨prod_ab_c.val, hp⟩ (tgtIdx cFin) tm
            rfl (hwf.entry_wf cFin).2.1 (by first
              | exact NodeOpWf.assertr (nd := nd) hch (tyDenote ⟨a.val, ha⟩)
                  (tyDenote ⟨b.val, hb⟩) (tyDenote ⟨c.val, hc⟩) (bytesToHash256 cmrH)
                  hP0.symm hSrc rfl rfl rfl rfl
              | exact NodeOpWf.assertl (nd := nd) hch (tyDenote ⟨a.val, ha⟩)
                  (tyDenote ⟨b.val, hb⟩) (tyDenote ⟨c.val, hc⟩) (bytesToHash256 cmrH)
                  hP0.symm hSrc rfl rfl rfl rfl))
            [node.node_push_assertl, node.node_push_assertr, child_wf hwf ch, hch,
              hnc_def.symm, hrc_def.symm, hr1, hr2, htmrs, himr, hamr, hcmr] =>
            [hch, hp, _, _, _, hP0.symm, hSrc]
  · refine ⟨core.result.Result.Err node.NodeError.InvalidChild, nodes, roots, node_len,
      by cases isLeft <;> simp [node.node_push_assertl, node.node_push_assertr, child_wf hwf ch, hch],
      fun ⟨h, _⟩ => hch h, PushErr.of_hwf hwf⟩

theorem node_push_assertl_refines
    (s : Std.U32) (cmr_r : Array Std.U8 32#usize) (prod_ab_c : Std.U32) :
    push_result (node.node_push_assertl tys tmrs ty_len nodes roots node_len s cmr_r prod_ab_c)
        as idx nodes' roots' node_len' =>
      ∃ (hs : s.val < node_len.val) (hp : prod_ab_c.val < ty_len.val) (A B C : Simplicity.Ty)
        (hP : .prod (.sum A B) C = tyDenote ⟨prod_ab_c.val, hp⟩)
        (hsSrc : tyDenote (srcIdx ⟨s.val, hs⟩) = .prod A C),
        StoredNode idx nodes' roots' node_len'
          { op := node.OP_ASSERTL, left := s, right := 0#u32, src_ty := prod_ab_c,
            tgt_ty := (nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes)).tgt_ty,
            aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
          ⟨prod_ab_c.val, hp⟩ (tgtIdx ⟨s.val, hs⟩)
          (castTerm hP rfl
            (.assertl (B := B) (castTerm hsSrc rfl (denote ⟨s.val, hs⟩)) (bytesToHash256 cmr_r)))
    requires (∃ (hs : s.val < node_len.val) (a b c : Std.U32),
      IsCaseSrc tys ty_len.val hwf.wf_ty.len_le_tys prod_ab_c a b c ∧
      IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys
        (nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes)).src_ty types.TY_PROD a c ∧
      HasCapacity nodes roots node_len) :=
  node_push_assert_refines ty_len node_len hwf true s cmr_r prod_ab_c

theorem node_push_assertr_refines
    (cmr_l : Array Std.U8 32#usize) (t prod_ab_c : Std.U32) :
    push_result (node.node_push_assertr tys tmrs ty_len nodes roots node_len cmr_l t prod_ab_c)
        as idx nodes' roots' node_len' =>
      ∃ (ht : t.val < node_len.val) (hp : prod_ab_c.val < ty_len.val) (A B C : Simplicity.Ty)
        (hP : .prod (.sum A B) C = tyDenote ⟨prod_ab_c.val, hp⟩)
        (htSrc : tyDenote (srcIdx ⟨t.val, ht⟩) = .prod B C),
        StoredNode idx nodes' roots' node_len'
          { op := node.OP_ASSERTR, left := 0#u32, right := t, src_ty := prod_ab_c,
            tgt_ty := (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)).tgt_ty,
            aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
          ⟨prod_ab_c.val, hp⟩ (tgtIdx ⟨t.val, ht⟩)
          (castTerm hP rfl
            (.assertr (A := A) (bytesToHash256 cmr_l) (castTerm htSrc rfl (denote ⟨t.val, ht⟩))))
    requires (∃ (ht : t.val < node_len.val) (a b c : Std.U32),
      IsCaseSrc tys ty_len.val hwf.wf_ty.len_le_tys prod_ab_c a b c ∧
      IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys
        (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)).src_ty types.TY_PROD b c ∧
      HasCapacity nodes roots node_len) :=
  node_push_assert_refines ty_len node_len hwf false t cmr_l prod_ab_c

-- (11) pair

theorem node_push_pair_refines (s t prod_bc : Std.U32) :
    push_result (node.node_push_pair tys tmrs ty_len nodes roots node_len s t prod_bc)
        as idx nodes' roots' node_len' =>
      ∃ (hs : s.val < node_len.val) (ht : t.val < node_len.val) (hp : prod_bc.val < ty_len.val)
        (htSrc : srcIdx ⟨t.val, ht⟩ = srcIdx ⟨s.val, hs⟩)
        (hP : .prod (tyDenote (tgtIdx ⟨s.val, hs⟩)) (tyDenote (tgtIdx ⟨t.val, ht⟩)) =
          tyDenote ⟨prod_bc.val, hp⟩),
        StoredNode idx nodes' roots' node_len'
          { op := node.OP_PAIR, left := s, right := t,
            src_ty := (nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes)).src_ty,
            tgt_ty := prod_bc, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
          (srcIdx ⟨s.val, hs⟩) ⟨prod_bc.val, hp⟩
          (castTerm rfl hP
            (.pair (denote ⟨s.val, hs⟩)
              (castTerm (congrArg tyDenote htSrc) rfl (denote ⟨t.val, ht⟩))))
    requires (∃ (hs : s.val < node_len.val) (ht : t.val < node_len.val) (b c : Std.U32),
      IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys prod_bc types.TY_PROD b c ∧
      srcIdx ⟨s.val, hs⟩ = srcIdx ⟨t.val, ht⟩ ∧
      b.val = (tgtIdx ⟨s.val, hs⟩).val ∧ c.val = (tgtIdx ⟨t.val, ht⟩).val ∧
      HasCapacity nodes roots node_len) := by
  unfold node.node_push_pair
  by_cases hs : s.val < node_len.val
  · rw [child_wf hwf s, dif_pos hs, bind_tc_ok]
    set sFin : Fin node_len.val := ⟨s.val, hs⟩
    set ns := nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes)
    set rs := roots.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_roots)
    by_cases ht : t.val < node_len.val
    · have hct : node.child nodes roots node_len t =
          ok (.Ok (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes),
                   roots.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_roots))) := by
        rw [child_wf hwf t, dif_pos ht]
      set tFin : Fin node_len.val := ⟨t.val, ht⟩
      set nt := nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)
      set rt := roots.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_roots)
      obtain ⟨r2, hr2, hr2_s⟩ :=
        ty_split_wf hwf.wf_ty prod_bc types.TY_PROD node.NodeError.InvalidType
      cases r2 with
      | Err e =>
        exact ⟨core.result.Result.Err e, nodes, roots, node_len, by simp [hct, hr2],
          fun ⟨_, _, b, c, htag, _⟩ => hr2_s b c htag, PushErr.of_hwf hwf⟩
      | Ok bc =>
        rcases bc with ⟨b, c⟩
        by_cases h1 : ns.src_ty.val = nt.src_ty.val
        · by_cases h2 : b.val = ns.tgt_ty.val
          · by_cases h3 : c.val = nt.tgt_ty.val
            · obtain ⟨hp, hb, hc, hP0⟩ := hr2_s.prod_denote hwf.wf_ty
              have htSrc : srcIdx tFin = srcIdx sFin :=
                Fin.ext (by rw [← (hwf.entry_wf tFin).1, ← h1, (hwf.entry_wf sFin).1])
              have hbFin : (⟨b.val, hb⟩ : Fin ty_len.val) = tgtIdx sFin :=
                Fin.ext (h2.trans (hwf.entry_wf sFin).2.1)
              have hcFin : (⟨c.val, hc⟩ : Fin ty_len.val) = tgtIdx tFin :=
                Fin.ext (h3.trans (hwf.entry_wf tFin).2.1)
              have hP : .prod (tyDenote (tgtIdx sFin)) (tyDenote (tgtIdx tFin)) =
                  tyDenote ⟨prod_bc.val, hp⟩ := by rw [← hbFin, ← hcFin, hP0]
              have hsrcLt := hwf.src_ty_lt sFin
              have hrs := hwf.child_roots_hash sFin; have hrt := hwf.child_roots_hash tFin
              set ta := tmrs.val[ns.src_ty.val]'(Nat.lt_of_lt_of_le hsrcLt hwf.wf_ty.len_le_tmrs)
              set tp := tmrs.val[prod_bc.val]'(Nat.lt_of_lt_of_le hp hwf.wf_ty.len_le_tmrs)
              set tb := tmrs.val[b.val]'(Nat.lt_of_lt_of_le hb hwf.wf_ty.len_le_tmrs)
              set tc := tmrs.val[c.val]'(Nat.lt_of_lt_of_le hc hwf.wf_ty.len_le_tmrs)
              obtain ⟨imr, himr, himr_b⟩ := cmr_pair_refines rs.imr rt.imr
              obtain ⟨amr, hamr, hamr_b⟩ := amr_pair_refines ta tb tc rs.amr rt.amr
              obtain ⟨cmr, hcmr, hcmr_b⟩ := cmr_pair_refines rs.cmr rt.cmr
              let tm : Simplicity.Term J (tyDenote (srcIdx sFin)) (tyDenote ⟨prod_bc.val, hp⟩) :=
                castTerm rfl hP
                  (.pair (denote sFin) (castTerm (congrArg tyDenote htSrc) rfl (denote tFin)))
              set nd : node.Node := {
                op := node.OP_PAIR, left := s, right := t, src_ty := ns.src_ty, tgt_ty := prod_bc,
                aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32
              }
              have htm1 : node.ty_tmrs tys tmrs ty_len ns.src_ty prod_bc =
                  ok (core.result.Result.Ok (ta, tp)) := ty_tmrs_ok hwf.wf_ty hsrcLt hp
              have htm2 : node.ty_tmrs tys tmrs ty_len b c =
                  ok (core.result.Result.Ok (tb, tc)) := ty_tmrs_ok hwf.wf_ty hb hc
              finish_push hwf nd (mk_roots_for_term (jr := jr) tm cmr imr amr ta tp
                (by simp only [tm, cmr_castTerm, Simplicity.Merkle.cmr]; rw [hcmr_b, hrs.1, hrt.1])
                (by simp only [tm, imr_castTerm, Simplicity.Merkle.imr]; rw [himr_b, hrs.2.1, hrt.2.1])
                (by
                  simp only [tm, amr_castTerm, Simplicity.Merkle.amr]
                  rw [hamr_b, node_src_tmr_hash hwf sFin, wfTy_tmr_hash hwf.wf_ty ⟨b.val, hb⟩,
                    hbFin, wfTy_tmr_hash hwf.wf_ty ⟨c.val, hc⟩, hcFin, hrs.2.2.2, hrt.2.2.2])
                (node_src_tmr_bytes hwf sFin) (wfTy_tmr_bytes hwf.wf_ty ⟨prod_bc.val, hp⟩))
                ((srcIdx sFin) ⟨prod_bc.val, hp⟩ tm
                (hwf.entry_wf sFin).1 rfl (NodeOpWf.pair (nd := nd) hs ht rfl htSrc hP rfl rfl))
                [hct, hr2, h1, h2, h3, htm1, htm2, himr, hamr, hcmr] => [hs, ht, hp, htSrc, hP]
            · refine ⟨core.result.Result.Err node.NodeError.TypeMismatch, nodes, roots, node_len,
                by simp [hct, hr2, u32_eq_iff, h2, h3], ?_, PushErr.of_hwf hwf⟩
              rintro ⟨_, _, _, _, htag', _, _, hc', _⟩
              obtain ⟨_, rfl⟩ := hr2_s.unique htag'
              exact h3 (hc'.trans (hwf.entry_wf tFin).2.1.symm)
          · refine ⟨core.result.Result.Err node.NodeError.TypeMismatch, nodes, roots, node_len,
              by simp [hct, hr2, u32_eq_iff, h1, h2], ?_, PushErr.of_hwf hwf⟩
            rintro ⟨_, _, _, _, htag', _, hb', _, _⟩
            obtain ⟨rfl, _⟩ := hr2_s.unique htag'
            exact h2 (hb'.trans (hwf.entry_wf sFin).2.1.symm)
        · refine ⟨core.result.Result.Err node.NodeError.TypeMismatch, nodes, roots, node_len,
            by simp [hct, hr2, u32_eq_iff, h1], ?_, PushErr.of_hwf hwf⟩
          exact fun ⟨_, _, _, _, _, hseq, _⟩ =>
            h1 ((hwf.entry_wf sFin).1.trans ((congrArg Fin.val hseq).trans (hwf.entry_wf tFin).1.symm))
    · exact ⟨core.result.Result.Err node.NodeError.InvalidChild, nodes, roots, node_len,
        by simp [child_wf hwf t, ht], fun ⟨_, h, _⟩ => ht h, PushErr.of_hwf hwf⟩
  · rw [child_wf hwf s, dif_neg hs, bind_tc_ok]
    exact ⟨_, _, _, _, rfl, fun ⟨h, _⟩ => hs h, PushErr.of_hwf hwf⟩

-- (12) disconnect

theorem node_push_disconnect_refines (s t prod_bd : Std.U32) :
    push_result (node.node_push_disconnect tys tmrs ty_len nodes roots node_len s t prod_bd)
        as idx nodes' roots' node_len' =>
      ∃ (hs : s.val < node_len.val) (ht : t.val < node_len.val)
        (ha : (tys.val[(srcIdx ⟨s.val, hs⟩).val]'(Nat.lt_of_lt_of_le (srcIdx ⟨s.val, hs⟩).isLt
          hwf.wf_ty.len_le_tys)).right.val < ty_len.val)
        (hp : prod_bd.val < ty_len.val) (B C D : Simplicity.Ty)
        (hsSrc : tyDenote (srcIdx ⟨s.val, hs⟩) = .prod (.word 8) (tyDenote ⟨_, ha⟩))
        (hsTgt : tyDenote (tgtIdx ⟨s.val, hs⟩) = .prod B C)
        (htSrc : tyDenote (srcIdx ⟨t.val, ht⟩) = C) (htTgt : tyDenote (tgtIdx ⟨t.val, ht⟩) = D)
        (hBD : .prod B D = tyDenote ⟨prod_bd.val, hp⟩),
        StoredNode idx nodes' roots' node_len'
          { op := node.OP_DISCONNECT, left := s, right := t,
            src_ty := (tys.val[(srcIdx ⟨s.val, hs⟩).val]'(Nat.lt_of_lt_of_le
              (srcIdx ⟨s.val, hs⟩).isLt hwf.wf_ty.len_le_tys)).right,
            tgt_ty := prod_bd, aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
          ⟨_, ha⟩ ⟨prod_bd.val, hp⟩
          (castTerm rfl hBD (.disconnect (castTerm hsSrc hsTgt (denote ⟨s.val, hs⟩))
            (castTerm htSrc htTgt (denote ⟨t.val, ht⟩))))
    requires (∃ (hs : s.val < node_len.val) (ht : t.val < node_len.val) (b d w a : Std.U32),
      IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys prod_bd types.TY_PROD b d ∧
      IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys
        (nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes)).src_ty types.TY_PROD w a ∧
      TyIsWord tys ty_len.val hwf.wf_ty.len_le_tys w 8 ∧
      IsTyTag tys ty_len.val hwf.wf_ty.len_le_tys
        (nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes)).tgt_ty types.TY_PROD b
        (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)).src_ty ∧
      d.val = (tgtIdx ⟨t.val, ht⟩).val ∧ HasCapacity nodes roots node_len) := by
  unfold node.node_push_disconnect
  by_cases hs : s.val < node_len.val
  · rw [child_wf hwf s, dif_pos hs, bind_tc_ok]
    set sFin : Fin node_len.val := ⟨s.val, hs⟩
    set ns := nodes.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_nodes)
    set rs := roots.val[s.val]'(Nat.lt_of_lt_of_le hs hwf.len_le_roots)
    by_cases ht : t.val < node_len.val
    · have hct : node.child nodes roots node_len t =
          ok (.Ok (nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes),
                   roots.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_roots))) := by
        rw [child_wf hwf t, dif_pos ht]
      set tFin : Fin node_len.val := ⟨t.val, ht⟩
      set nt := nodes.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_nodes)
      set rt := roots.val[t.val]'(Nat.lt_of_lt_of_le ht hwf.len_le_roots)
      obtain ⟨r2, hr2, hr2_s⟩ :=
        ty_split_wf hwf.wf_ty prod_bd types.TY_PROD node.NodeError.InvalidType
      cases r2 with
      | Err e =>
        exact ⟨core.result.Result.Err e, nodes, roots, node_len, by simp [hct, hr2],
          fun ⟨_, _, b, d, _, _, hbd, _⟩ => hr2_s b d hbd, PushErr.of_hwf hwf⟩
      | Ok bd =>
        rcases bd with ⟨b, d⟩
        obtain ⟨r3, hr3, hr3_s⟩ :=
          ty_split_wf hwf.wf_ty ns.src_ty types.TY_PROD node.NodeError.TypeMismatch
        cases r3 with
        | Err e =>
          exact ⟨core.result.Result.Err e, nodes, roots, node_len, by simp [hct, hr2, hr3],
            fun ⟨_, _, _, _, w, a, _, hwa, _⟩ => hr3_s w a hwa, PushErr.of_hwf hwf⟩
        | Ok wa =>
          rcases wa with ⟨w, a⟩
          obtain ⟨b1, hb1, hb1_i, hb1_w⟩ := ty_is_word_refines hwf.wf_ty w 8#u32
          cases b1 with
          | false =>
            refine ⟨core.result.Result.Err node.NodeError.TypeMismatch, nodes, roots, node_len,
              by simp [hct, hr2, hr3, hb1], ?_, PushErr.of_hwf hwf⟩
            rintro ⟨_, _, _, _, _, _, _, hwa', hw8', _⟩
            obtain ⟨rfl, rfl⟩ := hr3_s.unique hwa'
            exact absurd (hb1_i.mpr hw8') Bool.false_ne_true
          | true =>
            obtain ⟨r4, hr4, hr4_s⟩ := ty_expect_prod_wf hwf.wf_ty ns.tgt_ty b nt.src_ty
            cases r4 with
            | Err e =>
              refine ⟨core.result.Result.Err e, nodes, roots, node_len,
                by simp [hct, hr2, hr3, hb1, hr4], ?_, PushErr.of_hwf hwf⟩
              rintro ⟨_, _, _, _, _, _, hbd', _, _, hbc', _⟩
              obtain ⟨rfl, rfl⟩ := hr2_s.unique hbd'; exact hr4_s hbc'
            | Ok _ =>
              by_cases hdeq : d.val = nt.tgt_ty.val
              · obtain ⟨hp, hb, hd, hBD0⟩ := hr2_s.prod_denote hwf.wf_ty
                obtain ⟨hsSrcLt, _, ha, hsSrc0⟩ := hr3_s.prod_denote hwf.wf_ty
                obtain ⟨_, hW8⟩ := hb1_w rfl
                obtain ⟨hsTgtLt, _, hc, hsTgt0⟩ := hr4_s.prod_denote hwf.wf_ty
                have ha_eq : a = (tys.val[(srcIdx sFin).val]'(Nat.lt_of_lt_of_le
                    (srcIdx sFin).isLt hwf.wf_ty.len_le_tys)).right := by
                  rcases hr3_s with ⟨_, _, _, har⟩
                  have hseq : ns.src_ty.val = (srcIdx sFin).val := (hwf.entry_wf sFin).1
                  simpa only [hseq] using har.symm
                have ha' : (tys.val[(srcIdx sFin).val]'(Nat.lt_of_lt_of_le
                    (srcIdx sFin).isLt hwf.wf_ty.len_le_tys)).right.val < ty_len.val := by
                  rw [← congrArg UScalar.val ha_eq]; exact ha
                have haFin : (⟨a.val, ha⟩ : Fin ty_len.val) = ⟨_, ha'⟩ :=
                  Fin.ext (congrArg UScalar.val ha_eq)
                have hsSrc : tyDenote (srcIdx sFin) = .prod (.word 8) (tyDenote ⟨_, ha'⟩) := by
                  rw [← haFin,
                    ← (Fin.ext (hwf.entry_wf sFin).1 : (⟨ns.src_ty.val, hsSrcLt⟩ : Fin ty_len.val) = srcIdx sFin),
                    hsSrc0]
                  simpa using congrArg (fun x => Simplicity.Ty.prod x (tyDenote ⟨a.val, ha⟩)) hW8
                have hsTgt : tyDenote (tgtIdx sFin) =
                    .prod (tyDenote ⟨b.val, hb⟩) (tyDenote (srcIdx tFin)) := by
                  rw [← (Fin.ext (hwf.entry_wf sFin).2.1 : (⟨ns.tgt_ty.val, hsTgtLt⟩ : Fin ty_len.val) = tgtIdx sFin),
                    hsTgt0, (Fin.ext (hwf.entry_wf tFin).1 : (⟨nt.src_ty.val, hc⟩ : Fin ty_len.val) = srcIdx tFin)]
                have htTgt : tyDenote (tgtIdx tFin) = tyDenote ⟨d.val, hd⟩ := by
                  rw [(Fin.ext (hdeq.trans (hwf.entry_wf tFin).2.1) : (⟨d.val, hd⟩ : Fin ty_len.val) = tgtIdx tFin)]
                set ta := tmrs.val[a.val]'(Nat.lt_of_lt_of_le ha hwf.wf_ty.len_le_tmrs)
                set tb := tmrs.val[b.val]'(Nat.lt_of_lt_of_le hb hwf.wf_ty.len_le_tmrs)
                set tc := tmrs.val[nt.src_ty.val]'(Nat.lt_of_lt_of_le hc hwf.wf_ty.len_le_tmrs)
                set td := tmrs.val[d.val]'(Nat.lt_of_lt_of_le hd hwf.wf_ty.len_le_tmrs)
                set tp := tmrs.val[prod_bd.val]'(Nat.lt_of_lt_of_le hp hwf.wf_ty.len_le_tmrs)
                obtain ⟨imr, himr, himr_b⟩ := imr_disconnect_refines rs.imr rt.imr
                obtain ⟨amr, hamr, hamr_b⟩ := amr_disconnect_refines ta tb tc td rs.amr rt.amr
                obtain ⟨cmr, hcmr, hcmr_b⟩ := cmr_disconnect_refines rs.cmr
                have hrs := hwf.child_roots_hash sFin; have hrt := hwf.child_roots_hash tFin
                let tm : Simplicity.Term J (tyDenote ⟨_, ha'⟩) (tyDenote ⟨prod_bd.val, hp⟩) :=
                  castTerm rfl hBD0.symm (.disconnect (castTerm hsSrc hsTgt (denote sFin))
                    (castTerm rfl htTgt (denote tFin)))
                obtain ⟨r6, hr6, hrc, hri, hrihr, hra⟩ :=
                  mk_roots_for_term (jr := jr) tm cmr imr amr ta tp
                    (by simp only [tm, cmr_castTerm, Simplicity.Merkle.cmr]; rw [hcmr_b, hrs.1])
                    (by simp only [tm, imr_castTerm, Simplicity.Merkle.imr]; rw [himr_b, hrs.2.1, hrt.2.1])
                    (by
                      simp only [tm, amr_castTerm, Simplicity.Merkle.amr]
                      rw [hamr_b, wfTy_tmr_hash hwf.wf_ty ⟨a.val, ha⟩, haFin,
                        wfTy_tmr_hash hwf.wf_ty ⟨b.val, hb⟩, node_src_tmr_hash hwf tFin,
                        wfTy_tmr_hash hwf.wf_ty ⟨d.val, hd⟩, hrs.2.2.2, hrt.2.2.2])
                    (by rw [← haFin]; exact wfTy_tmr_bytes hwf.wf_ty ⟨a.val, ha⟩)
                    (wfTy_tmr_bytes hwf.wf_ty ⟨prod_bd.val, hp⟩)
                set nd : node.Node := {
                  op := node.OP_DISCONNECT, left := s, right := t, src_ty := a, tgt_ty := prod_bd,
                  aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32
                }
                obtain ⟨res, n', r', l', hst, hsp⟩ :=
                  store_node_push_refines hwf nd r6 ⟨_, ha'⟩ ⟨prod_bd.val, hp⟩ tm
                    (congrArg UScalar.val ha_eq) rfl rfl rfl
                    (NodeOpWf.disconnect (nd := nd) hs ht (tyDenote ⟨b.val, hb⟩)
                      (tyDenote (srcIdx tFin)) (tyDenote ⟨d.val, hd⟩)
                      hsSrc hsTgt rfl htTgt hBD0.symm rfl rfl)
                    hrc hri hrihr hra
                have htm : node.tmrs_abcd tys tmrs ty_len a b nt.src_ty d prod_bd =
                    ok (core.result.Result.Ok (ta, tb, tc, td, tp)) :=
                  tmrs_abcd_ok hwf.wf_ty ha hb hc hd hp
                refine ⟨res, n', r', l', ?_, ?_⟩
                · simp [hct, hr2, hr3, hb1, hr4, hdeq, htm, himr, hamr, hcmr, hr6, mk_node_eq]
                  exact hst
                · cases res with
                  | Ok _ =>
                    have hpok := hsp.2; simp only [nd, ha_eq] at hpok
                    exact ⟨hs, ht, ha', hp, _, _, _, hsSrc, hsTgt, rfl, htTgt, hBD0.symm, hpok⟩
                  | Err _ =>
                    exact ⟨fun ⟨_, _, _, _, _, _, _, _, _, _, _, hc⟩ => hsp.2.1 hc, hsp.2.2⟩
              · refine ⟨core.result.Result.Err node.NodeError.TypeMismatch, nodes, roots, node_len,
                  by simp [hct, hr2, hr3, hb1, hr4, u32_eq_iff, hdeq], ?_, PushErr.of_hwf hwf⟩
                rintro ⟨_, _, _, _, _, _, hbd', _, _, _, hd', _⟩
                obtain ⟨_, rfl⟩ := hr2_s.unique hbd'
                exact hdeq (hd'.trans (hwf.entry_wf tFin).2.1.symm)
    · exact ⟨core.result.Result.Err node.NodeError.InvalidChild, nodes, roots, node_len,
        by simp [child_wf hwf t, ht], fun ⟨_, h, _⟩ => ht h, PushErr.of_hwf hwf⟩
  · rw [child_wf hwf s, dif_neg hs, bind_tc_ok]
    exact ⟨_, _, _, _, rfl, fun ⟨h, _⟩ => hs h, PushErr.of_hwf hwf⟩

-- (13) witness

theorem node_push_witness_refines
    (src_ty tgt_ty val_offset val_len : Std.U32) (value_hash : Array Std.U8 32#usize)
    (b : (htgt : tgt_ty.val < ty_len.val) → (tyDenote ⟨tgt_ty.val, htgt⟩).Sem)
    (hval : ∀ (htgt : tgt_ty.val < ty_len.val),
      toBytesList value_hash = (Simplicity.Merkle.valueHash (b htgt)).toBytes) :
    push_result (node.node_push_witness tys tmrs ty_len nodes roots node_len
        src_ty tgt_ty val_offset val_len value_hash) as idx nodes' roots' node_len' =>
      ∃ (hsrc : src_ty.val < ty_len.val) (htgt : tgt_ty.val < ty_len.val),
        StoredNode idx nodes' roots' node_len'
          { op := node.OP_WITNESS, left := val_offset, right := val_len, src_ty, tgt_ty,
            aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
          ⟨src_ty.val, hsrc⟩ ⟨tgt_ty.val, htgt⟩ (.witness (b htgt))
    requires (src_ty.val < ty_len.val ∧ tgt_ty.val < ty_len.val ∧
      HasCapacity nodes roots node_len) := by
  unfold node.node_push_witness
  by_cases hst : src_ty.val < ty_len.val ∧ tgt_ty.val < ty_len.val
  · obtain ⟨hsrc, htgt⟩ := hst; rw [ty_tmrs_ok hwf.wf_ty hsrc htgt, bind_tc_ok]
    set sIdx : Fin ty_len.val := ⟨src_ty.val, hsrc⟩; set tIdx : Fin ty_len.val := ⟨tgt_ty.val, htgt⟩
    set ta := tmrs.val[src_ty.val]'(Nat.lt_of_lt_of_le hsrc hwf.wf_ty.len_le_tmrs)
    set tb := tmrs.val[tgt_ty.val]'(Nat.lt_of_lt_of_le htgt hwf.wf_ty.len_le_tmrs)
    obtain ⟨imr, himr, himr_b⟩ := imr_witness_refines value_hash tb
    obtain ⟨cmr, hcmr, hcmr_b⟩ := cmr_witness_refines
    obtain ⟨amr, hamr, hamr_b⟩ := amr_witness_refines ta tb value_hash
    have hvh := bytesToHash256_of_toBytesList (hval htgt)
    let tm : Simplicity.Term J (tyDenote sIdx) (tyDenote tIdx) := .witness (b htgt)
    let nd : node.Node := {
      op := node.OP_WITNESS, left := val_offset, right := val_len, src_ty, tgt_ty,
      aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32
    }
    finish_push hwf nd (mk_roots_for_term (jr := jr) tm cmr imr amr ta tb hcmr_b
      (by rw [himr_b, hvh, wfTy_tmr_hash hwf.wf_ty tIdx]; rfl)
      (by rw [hamr_b, wfTy_tmr_hash hwf.wf_ty sIdx, wfTy_tmr_hash hwf.wf_ty tIdx, hvh]; rfl)
      (wfTy_tmr_bytes hwf.wf_ty sIdx) (wfTy_tmr_bytes hwf.wf_ty tIdx))
      (sIdx tIdx tm rfl rfl (NodeOpWf.witness (b htgt) rfl rfl))
      [himr, hcmr, hamr] => [hsrc, htgt]
  · rw [ty_tmrs_err hwf.wf_ty hst, bind_tc_ok]
    exact ⟨_, _, _, _, rfl, fun ⟨h1, h2, _⟩ => hst ⟨h1, h2⟩, PushErr.of_hwf hwf⟩

-- (14) fail

theorem node_push_fail_refines
    (src_ty tgt_ty : Std.U32) (h1 h2 : Array Std.U8 32#usize) :
    push_result (node.node_push_fail tys tmrs ty_len nodes roots node_len src_ty tgt_ty h1 h2)
        as idx nodes' roots' node_len' =>
      ∃ (hsrc : src_ty.val < ty_len.val) (htgt : tgt_ty.val < ty_len.val),
        StoredNode idx nodes' roots' node_len'
          { op := node.OP_FAIL, left := 0#u32, right := 0#u32, src_ty, tgt_ty,
            aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32 }
          ⟨src_ty.val, hsrc⟩ ⟨tgt_ty.val, htgt⟩ (.fail (bytesToHash256 h1) (bytesToHash256 h2))
    requires (src_ty.val < ty_len.val ∧ tgt_ty.val < ty_len.val ∧
      HasCapacity nodes roots node_len) := by
  unfold node.node_push_fail
  by_cases hst : src_ty.val < ty_len.val ∧ tgt_ty.val < ty_len.val
  · obtain ⟨hsrc, htgt⟩ := hst; rw [ty_tmrs_ok hwf.wf_ty hsrc htgt, bind_tc_ok]
    set sIdx : Fin ty_len.val := ⟨src_ty.val, hsrc⟩; set tIdx : Fin ty_len.val := ⟨tgt_ty.val, htgt⟩
    set ta := tmrs.val[src_ty.val]'(Nat.lt_of_lt_of_le hsrc hwf.wf_ty.len_le_tmrs)
    set tb := tmrs.val[tgt_ty.val]'(Nat.lt_of_lt_of_le htgt hwf.wf_ty.len_le_tmrs)
    obtain ⟨imr, himr, himr_b⟩ := cmr_fail_refines h1 h2
    obtain ⟨amr, hamr, hamr_b⟩ := amr_fail_refines h1 h2
    let tm : Simplicity.Term J (tyDenote sIdx) (tyDenote tIdx) :=
      .fail (bytesToHash256 h1) (bytesToHash256 h2)
    let nd : node.Node := {
      op := node.OP_FAIL, left := 0#u32, right := 0#u32, src_ty, tgt_ty,
      aux0 := 0#u32, aux1 := 0#u32, aux2 := 0#u32
    }
    finish_push hwf nd (mk_roots_for_term (jr := jr) tm imr imr amr ta tb himr_b himr_b hamr_b
      (wfTy_tmr_bytes hwf.wf_ty sIdx) (wfTy_tmr_bytes hwf.wf_ty tIdx))
      (sIdx tIdx tm rfl rfl (NodeOpWf.fail (bytesToHash256 h1) (bytesToHash256 h2) rfl rfl rfl rfl))
      [himr, hamr] => [hsrc, htgt]
  · rw [ty_tmrs_err hwf.wf_ty hst, bind_tc_ok]
    exact ⟨_, _, _, _, rfl, fun ⟨h1, h2, _⟩ => hst ⟨h1, h2⟩, PushErr.of_hwf hwf⟩

-- (15) word

theorem node_push_word_refines
    (unit_ty word_ty n bit_offset : Std.U32) (word_cmr : Array Std.U8 32#usize)
    (w : BitVec (2 ^ n.val))
    (hw_cmr : toBytesList word_cmr = (Simplicity.Merkle.wordCmr n.val w).toBytes) :
    push_result (node.node_push_word tys tmrs ty_len nodes roots node_len
        unit_ty word_ty n bit_offset word_cmr) as idx nodes' roots' node_len' =>
      ∃ (hu : unit_ty.val < ty_len.val) (hw : word_ty.val < ty_len.val) (_ : n.val < 32)
        (hU : .unit = tyDenote ⟨unit_ty.val, hu⟩) (hW : .word n.val = tyDenote ⟨word_ty.val, hw⟩),
        StoredNode idx nodes' roots' node_len'
          { op := node.OP_WORD, left := bit_offset, right := 0#u32, src_ty := unit_ty,
            tgt_ty := word_ty, aux0 := n, aux1 := 0#u32, aux2 := 0#u32 }
          ⟨unit_ty.val, hu⟩ ⟨word_ty.val, hw⟩ (castTerm hU hW (.word n.val w))
    requires (∃ (hu : unit_ty.val < ty_len.val) (_ : word_ty.val < ty_len.val),
      n.val < 32 ∧ tyDenote ⟨unit_ty.val, hu⟩ = .unit ∧
      TyIsWord tys ty_len.val hwf.wf_ty.len_le_tys word_ty n.val ∧
      HasCapacity nodes roots node_len) := by
  unfold node.node_push_word
  by_cases huw : unit_ty.val < ty_len.val ∧ word_ty.val < ty_len.val
  · obtain ⟨hu, hw⟩ := huw; rw [ty_tmrs_ok hwf.wf_ty hu hw, bind_tc_ok]
    set uIdx : Fin ty_len.val := ⟨unit_ty.val, hu⟩; set wIdx : Fin ty_len.val := ⟨word_ty.val, hw⟩
    set tu := tmrs.val[unit_ty.val]'(Nat.lt_of_lt_of_le hu hwf.wf_ty.len_le_tmrs)
    set tw := tmrs.val[word_ty.val]'(Nat.lt_of_lt_of_le hw hwf.wf_ty.len_le_tmrs)
    by_cases hn : n ≥ 32#u32
    · refine ⟨core.result.Result.Err node.NodeError.InvalidType, nodes, roots, node_len,
        by simp [hn], ?_, PushErr.of_hwf hwf⟩
      exact fun ⟨_, _, hlt, _⟩ => by have : 32 ≤ n.val := hn; omega
    · have hn_lt : n.val < 32 := by have : ¬ (32 ≤ n.val) := hn; omega
      obtain ⟨b, hb, hb_i⟩ := ty_is_unit_wf hwf.wf_ty unit_ty
      cases b with
      | false =>
        refine ⟨core.result.Result.Err node.NodeError.InvalidType, nodes, roots, node_len,
          by simp [hn, hb], ?_, PushErr.of_hwf hwf⟩
        exact fun ⟨hu', _, _, hU, _⟩ => absurd (hb_i.mpr ⟨hu', hU⟩) Bool.false_ne_true
      | true =>
        obtain ⟨_, hU⟩ := hb_i.mp rfl
        obtain ⟨b1, hb1, hb1_i, hb1_w⟩ := ty_is_word_refines hwf.wf_ty word_ty n
        cases b1 with
        | false =>
          refine ⟨core.result.Result.Err node.NodeError.InvalidType, nodes, roots, node_len,
            by simp [hn, hb, hb1], ?_, PushErr.of_hwf hwf⟩
          exact fun ⟨_, _, _, _, hW, _⟩ => absurd (hb1_i.mpr hW) Bool.false_ne_true
        | true =>
          obtain ⟨_, hW⟩ := hb1_w rfl
          let tm : Simplicity.Term J (tyDenote uIdx) (tyDenote wIdx) :=
            castTerm hU.symm hW.symm (.word n.val w)
          set nd : node.Node := {
            op := node.OP_WORD, left := bit_offset, right := 0#u32, src_ty := unit_ty,
            tgt_ty := word_ty, aux0 := n, aux1 := 0#u32, aux2 := 0#u32
          }
          finish_push hwf nd (mk_roots_for_term (jr := jr) tm word_cmr word_cmr word_cmr tu tw
            (by simp only [tm, cmr_castTerm, Simplicity.Merkle.cmr]; exact hw_cmr)
            (by simp only [tm, imr_castTerm, Simplicity.Merkle.imr]; exact hw_cmr)
            (by simp only [tm, amr_castTerm, Simplicity.Merkle.amr]; exact hw_cmr)
            (wfTy_tmr_bytes hwf.wf_ty uIdx) (wfTy_tmr_bytes hwf.wf_ty wIdx))
            (uIdx wIdx tm
            rfl rfl (NodeOpWf.word (nd := nd) w hn_lt hU.symm hW.symm rfl rfl))
            [hn, hb, hb1] => [hu, hw, hn_lt, hU.symm, hW.symm]
  · rw [ty_tmrs_err hwf.wf_ty huw, bind_tc_ok]
    exact ⟨_, _, _, _, rfl, fun ⟨hu, hw, _⟩ => huw ⟨hu, hw⟩, PushErr.of_hwf hwf⟩

-- (16) jet

theorem node_push_jet_refines
    (src_ty tgt_ty jet_id : Std.U32) (jet_cmr : Array Std.U8 32#usize)
    (j : (hsrc : src_ty.val < ty_len.val) → (htgt : tgt_ty.val < ty_len.val) →
      J (tyDenote ⟨src_ty.val, hsrc⟩) (tyDenote ⟨tgt_ty.val, htgt⟩))
    (hjet : ∀ (hsrc : src_ty.val < ty_len.val) (htgt : tgt_ty.val < ty_len.val),
      toBytesList jet_cmr = (jr.cmr (j hsrc htgt)).toBytes)
    (hjet_id : ∀ (hsrc : src_ty.val < ty_len.val) (htgt : tgt_ty.val < ty_len.val),
      jet_id = jetId (j hsrc htgt)) :
    push_result (node.node_push_jet tys tmrs ty_len nodes roots node_len
        src_ty tgt_ty jet_id jet_cmr) as idx nodes' roots' node_len' =>
      ∃ (hsrc : src_ty.val < ty_len.val) (htgt : tgt_ty.val < ty_len.val),
        StoredNode idx nodes' roots' node_len'
          { op := node.OP_JET, left := 0#u32, right := 0#u32, src_ty, tgt_ty,
            aux0 := jet_id, aux1 := 0#u32, aux2 := 0#u32 }
          ⟨src_ty.val, hsrc⟩ ⟨tgt_ty.val, htgt⟩ (.jet (j hsrc htgt))
    requires (src_ty.val < ty_len.val ∧ tgt_ty.val < ty_len.val ∧
      HasCapacity nodes roots node_len) := by
  unfold node.node_push_jet
  by_cases hst : src_ty.val < ty_len.val ∧ tgt_ty.val < ty_len.val
  · obtain ⟨hsrc, htgt⟩ := hst; rw [ty_tmrs_ok hwf.wf_ty hsrc htgt, bind_tc_ok]
    set sIdx : Fin ty_len.val := ⟨src_ty.val, hsrc⟩; set tIdx : Fin ty_len.val := ⟨tgt_ty.val, htgt⟩
    set ta := tmrs.val[src_ty.val]'(Nat.lt_of_lt_of_le hsrc hwf.wf_ty.len_le_tmrs)
    set tb := tmrs.val[tgt_ty.val]'(Nat.lt_of_lt_of_le htgt hwf.wf_ty.len_le_tmrs)
    let tm : Simplicity.Term J (tyDenote sIdx) (tyDenote tIdx) := .jet (j hsrc htgt)
    let nd : node.Node := {
      op := node.OP_JET, left := 0#u32, right := 0#u32, src_ty, tgt_ty,
      aux0 := jet_id, aux1 := 0#u32, aux2 := 0#u32
    }
    finish_push hwf nd (mk_roots_for_term (jr := jr) tm jet_cmr jet_cmr jet_cmr ta tb
      (hjet hsrc htgt) (hjet hsrc htgt) (hjet hsrc htgt)
      (wfTy_tmr_bytes hwf.wf_ty sIdx) (wfTy_tmr_bytes hwf.wf_ty tIdx))
      (sIdx tIdx tm rfl rfl (NodeOpWf.jet (j hsrc htgt) rfl rfl rfl (hjet_id hsrc htgt)))
      [] => [hsrc, htgt]
  · rw [ty_tmrs_err hwf.wf_ty hst, bind_tc_ok]
    exact ⟨_, _, _, _, rfl, fun ⟨h1, h2, _⟩ => hst ⟨h1, h2⟩, PushErr.of_hwf hwf⟩

end Refinements

end SimplicityCore.Verification.Node
