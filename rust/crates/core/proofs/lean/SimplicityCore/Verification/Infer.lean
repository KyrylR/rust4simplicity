/- Totality of the union-find solver, the occurs check, type interning,
   the wire-to-live fold and maximal sharing, including exhausted workspaces. -/
import SimplicityCore.Verification.Codec
import SimplicityCore.Verification.JetsElements

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common
open SimplicityCore.Verification.Codec
open SimplicityCore.Verification
open simplicity_core

namespace SimplicityCore.Verification.Infer

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

@[step] private theorem ty_push_prod_spec
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (len : Std.Usize) (left : Std.U32) (right : Std.U32) :
    types.ty_push_prod tys tmrs len left right ⦃ fun _ => True ⦄ := by
  obtain ⟨_, _, _, _, h⟩ := Types.ty_push_prod_total tys tmrs len left right
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[step] private theorem ty_push_sum_spec
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (len : Std.Usize) (left : Std.U32) (right : Std.U32) :
    types.ty_push_sum tys tmrs len left right ⦃ fun _ => True ⦄ := by
  obtain ⟨_, _, _, _, h⟩ := Types.ty_push_sum_total tys tmrs len left right
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[step] private theorem ty_push_unit_spec
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (len : Std.Usize) :
    types.ty_push_unit tys tmrs len ⦃ fun _ => True ⦄ := by
  obtain ⟨_, _, _, _, h⟩ := Types.ty_push_unit_total tys tmrs len
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[step] private theorem node_push_jet_spec
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (ty_len : Std.Usize) (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (node_len : Std.Usize) (src_ty : Std.U32) (tgt_ty : Std.U32)
    (jet_id : Std.U32) (jet_cmr : Array Std.U8 32#usize) :
    node.node_push_jet tys tmrs ty_len nodes roots node_len src_ty tgt_ty jet_id jet_cmr ⦃ fun _ => True ⦄ := by
  obtain ⟨_, _, _, _, h, _⟩ := Node.node_push_jet_total tys tmrs ty_len nodes roots node_len src_ty tgt_ty jet_id jet_cmr
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[step] private theorem node_push_word_spec
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (ty_len : Std.Usize) (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (node_len : Std.Usize) (unit_ty : Std.U32) (word_ty : Std.U32) (n : Std.U32)
    (bit_offset : Std.U32) (word_cmr : Array Std.U8 32#usize) :
    node.node_push_word tys tmrs ty_len nodes roots node_len unit_ty word_ty n bit_offset word_cmr ⦃ fun _ => True ⦄ := by
  obtain ⟨_, _, _, _, h, _⟩ := Node.node_push_word_total tys tmrs ty_len nodes roots node_len unit_ty word_ty n bit_offset word_cmr
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[step] private theorem node_push_fail_spec
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (ty_len : Std.Usize) (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (node_len : Std.Usize) (src_ty : Std.U32) (tgt_ty : Std.U32)
    (h1 : Array Std.U8 32#usize) (h2 : Array Std.U8 32#usize) :
    node.node_push_fail tys tmrs ty_len nodes roots node_len src_ty tgt_ty h1 h2 ⦃ fun _ => True ⦄ := by
  obtain ⟨_, _, _, _, h, _⟩ := Node.node_push_fail_total tys tmrs ty_len nodes roots node_len src_ty tgt_ty h1 h2
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[step] private theorem node_push_witness_spec
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (ty_len : Std.Usize) (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (node_len : Std.Usize) (src_ty : Std.U32) (tgt_ty : Std.U32)
    (val_offset : Std.U32) (val_len : Std.U32)
    (value_hash : Array Std.U8 32#usize) :
    node.node_push_witness tys tmrs ty_len nodes roots node_len src_ty tgt_ty val_offset val_len value_hash ⦃ fun _ => True ⦄ := by
  obtain ⟨_, _, _, _, h, _⟩ := Node.node_push_witness_total tys tmrs ty_len nodes roots node_len src_ty tgt_ty val_offset val_len value_hash
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[step] private theorem node_push_disconnect_spec
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (ty_len : Std.Usize) (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (node_len : Std.Usize) (s : Std.U32) (t : Std.U32) (prod_bd : Std.U32) :
    node.node_push_disconnect tys tmrs ty_len nodes roots node_len s t prod_bd ⦃ fun _ => True ⦄ := by
  obtain ⟨_, _, _, _, h, _⟩ := Node.node_push_disconnect_total tys tmrs ty_len nodes roots node_len s t prod_bd
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[step] private theorem node_push_pair_spec
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (ty_len : Std.Usize) (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (node_len : Std.Usize) (s : Std.U32) (t : Std.U32) (prod_bc : Std.U32) :
    node.node_push_pair tys tmrs ty_len nodes roots node_len s t prod_bc ⦃ fun _ => True ⦄ := by
  obtain ⟨_, _, _, _, h, _⟩ := Node.node_push_pair_total tys tmrs ty_len nodes roots node_len s t prod_bc
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[step] private theorem node_push_assertr_spec
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (ty_len : Std.Usize) (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (node_len : Std.Usize) (cmr_l : Array Std.U8 32#usize) (t : Std.U32)
    (prod_ab_c : Std.U32) :
    node.node_push_assertr tys tmrs ty_len nodes roots node_len cmr_l t prod_ab_c ⦃ fun _ => True ⦄ := by
  obtain ⟨_, _, _, _, h, _⟩ := Node.node_push_assertr_total tys tmrs ty_len nodes roots node_len cmr_l t prod_ab_c
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[step] private theorem node_push_assertl_spec
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (ty_len : Std.Usize) (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (node_len : Std.Usize) (s : Std.U32) (cmr_r : Array Std.U8 32#usize)
    (prod_ab_c : Std.U32) :
    node.node_push_assertl tys tmrs ty_len nodes roots node_len s cmr_r prod_ab_c ⦃ fun _ => True ⦄ := by
  obtain ⟨_, _, _, _, h, _⟩ := Node.node_push_assertl_total tys tmrs ty_len nodes roots node_len s cmr_r prod_ab_c
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[step] private theorem node_push_case_spec
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (ty_len : Std.Usize) (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (node_len : Std.Usize) (s : Std.U32) (t : Std.U32) (prod_ab_c : Std.U32) :
    node.node_push_case tys tmrs ty_len nodes roots node_len s t prod_ab_c ⦃ fun _ => True ⦄ := by
  obtain ⟨_, _, _, _, h, _⟩ := Node.node_push_case_total tys tmrs ty_len nodes roots node_len s t prod_ab_c
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[step] private theorem node_push_comp_spec
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (ty_len : Std.Usize) (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (node_len : Std.Usize) (s : Std.U32) (t : Std.U32) :
    node.node_push_comp tys tmrs ty_len nodes roots node_len s t ⦃ fun _ => True ⦄ := by
  obtain ⟨_, _, _, _, h, _⟩ := Node.node_push_comp_total tys tmrs ty_len nodes roots node_len s t
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[step] private theorem node_push_drop_spec
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (ty_len : Std.Usize) (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (node_len : Std.Usize) (t : Std.U32) (prod_ty : Std.U32) :
    node.node_push_drop tys tmrs ty_len nodes roots node_len t prod_ty ⦃ fun _ => True ⦄ := by
  obtain ⟨_, _, _, _, h, _⟩ := Node.node_push_drop_total tys tmrs ty_len nodes roots node_len t prod_ty
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[step] private theorem node_push_take_spec
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (ty_len : Std.Usize) (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (node_len : Std.Usize) (t : Std.U32) (prod_ty : Std.U32) :
    node.node_push_take tys tmrs ty_len nodes roots node_len t prod_ty ⦃ fun _ => True ⦄ := by
  obtain ⟨_, _, _, _, h, _⟩ := Node.node_push_take_total tys tmrs ty_len nodes roots node_len t prod_ty
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[step] private theorem node_push_injr_spec
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (ty_len : Std.Usize) (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (node_len : Std.Usize) (t : Std.U32) (sum_ty : Std.U32) :
    node.node_push_injr tys tmrs ty_len nodes roots node_len t sum_ty ⦃ fun _ => True ⦄ := by
  obtain ⟨_, _, _, _, h, _⟩ := Node.node_push_injr_total tys tmrs ty_len nodes roots node_len t sum_ty
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[step] private theorem node_push_injl_spec
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (ty_len : Std.Usize) (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (node_len : Std.Usize) (t : Std.U32) (sum_ty : Std.U32) :
    node.node_push_injl tys tmrs ty_len nodes roots node_len t sum_ty ⦃ fun _ => True ⦄ := by
  obtain ⟨_, _, _, _, h, _⟩ := Node.node_push_injl_total tys tmrs ty_len nodes roots node_len t sum_ty
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[step] private theorem node_push_unit_spec
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (ty_len : Std.Usize) (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (node_len : Std.Usize) (a : Std.U32) (unit_ty : Std.U32) :
    node.node_push_unit tys tmrs ty_len nodes roots node_len a unit_ty ⦃ fun _ => True ⦄ := by
  obtain ⟨_, _, _, _, h, _⟩ := Node.node_push_unit_total tys tmrs ty_len nodes roots node_len a unit_ty
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[step] private theorem node_push_iden_spec
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (ty_len : Std.Usize) (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (node_len : Std.Usize) (a : Std.U32) :
    node.node_push_iden tys tmrs ty_len nodes roots node_len a ⦃ fun _ => True ⦄ := by
  obtain ⟨_, _, _, _, h, _⟩ := Node.node_push_iden_total tys tmrs ty_len nodes roots node_len a
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[step] private theorem node_push_core_jet_spec
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (ty_len : Std.Usize) (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (node_len : Std.Usize) (src_ty : Std.U32) (tgt_ty : Std.U32)
    (jet_id : Std.U32) :
    jets.core.node_push_core_jet tys tmrs ty_len nodes roots node_len src_ty tgt_ty jet_id ⦃ fun _ => True ⦄ := by
  obtain ⟨_, _, _, _, h, _⟩ := Jets.node_push_core_jet_total tys tmrs ty_len nodes roots node_len src_ty tgt_ty jet_id
  exact WP.exists_imp_spec ⟨_, h, trivial⟩

@[step] theorem LEAF_total : infer.LEAF ⦃ fun _ => True ⦄ := by
  unfold infer.LEAF
  exact WP.exists_imp_spec ⟨2147483648#u32, rfl, trivial⟩

@[step] theorem GRAY_total : infer.GRAY ⦃ fun _ => True ⦄ := by
  unfold infer.GRAY
  wire_steps

@[step] theorem get_total
    (vars : Slice infer.Var) (i : Std.U32) :
    infer.get vars i ⦃ fun _ => True ⦄ := by
  unfold infer.get
  wire_steps

@[step] theorem set_total
    (vars : Slice infer.Var) (i : Std.U32) (v : infer.Var) :
    infer.set vars i v ⦃ fun vs => vs.length = vars.length ⦄ := by
  unfold infer.set
  wire_steps

@[step] theorem init_total
    (vars : Slice infer.Var) (i : Std.U32) (kind : Std.U32) (a : Std.U32)
    (b : Std.U32) :
    infer.init vars i kind a b ⦃ fun vs => vs.length = vars.length ⦄ := by
  unfold infer.init
  wire_steps

@[step] theorem find_loop_total
    (vars : Slice infer.Var) (x : Std.U32) (levels : Std.U32) :
    infer.find_loop vars x levels ⦃ fun vs => vs.2.length = vars.length ⦄ := by
  unfold infer.find_loop
  apply loop.spec_decr_nat (measure := fun (_, _, n) => n.val) (inv := fun x => x.1.length = vars.length)
  · rintro ⟨vars, x, levels⟩ hlen
    unfold infer.find_loop.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem find_total
    (vars : Slice infer.Var) (x : Std.U32) :
    infer.find vars x ⦃ fun vs => vs.2.length = vars.length ⦄ := by
  unfold infer.find
  wire_steps

@[step] theorem alias_total
    (vars : Slice infer.Var) (i : Std.U32) (p : Std.U32) :
    infer.alias vars i p ⦃ fun vs => vs.length = vars.length ⦄ := by
  unfold infer.alias
  wire_steps

@[step] theorem seed_shape_total
    (vars : Slice infer.Var) (i : Std.U32) (sh : jets.catalog.TyShape) :
    infer.seed_shape vars i sh ⦃ fun vs => vs.length = vars.length ⦄ := by
  induction sh <;> unfold infer.seed_shape <;> wire_steps

@[step] theorem seed_loop0_total
    (vars : Slice infer.Var) (left : Std.U32) :
    infer.seed_loop0 vars left ⦃ fun vs => vs.length = vars.length ⦄ := by
  unfold infer.seed_loop0
  apply loop.spec_decr_nat (measure := fun (_, n) => n.val) (inv := fun x => x.1.length = vars.length)
  · rintro ⟨vars, left⟩ hlen
    unfold infer.seed_loop0.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem seed_loop1_total
    (vars : Slice infer.Var) (n : Std.U32) :
    infer.seed_loop1 vars n ⦃ fun vs => vs.length = vars.length ⦄ := by
  unfold infer.seed_loop1
  apply loop.spec_decr_nat (measure := fun (_, n) => n.val) (inv := fun x => x.1.length = vars.length)
  · rintro ⟨vars, n⟩ hlen
    unfold infer.seed_loop1.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem seed_loop2_total
    (vars : Slice infer.Var) (rem : Std.U32) :
    infer.seed_loop2 vars rem ⦃ fun vs => vs.length = vars.length ⦄ := by
  unfold infer.seed_loop2
  apply loop.spec_decr_nat (measure := fun (_, n) => n.val) (inv := fun x => x.1.length = vars.length)
  · rintro ⟨vars, rem⟩ hlen
    unfold infer.seed_loop2.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem seed_total
    (vars : Slice infer.Var) :
    infer.seed vars ⦃ fun vs => vs.length = vars.length ⦄ := by
  unfold infer.seed
  wire_steps

@[step] theorem link_total (vars : Slice infer.Var) (winner loser : infer.Var) :
    infer.link vars winner loser ⦃ fun _ => True ⦄ := by
  unfold infer.link
  wire_steps

@[step] theorem merge_total
    (vars : Slice infer.Var) (x : Std.U32) (y : Std.U32) (kind : Std.U32)
    (b : Std.U32) :
    infer.merge vars x y kind b ⦃ fun _ => True ⦄ := by
  unfold infer.merge
  wire_steps

@[step] theorem equation_loop_total
    (vars : Slice infer.Var) (work : Slice Std.U32) (x : Std.U32) (y : Std.U32)
    (kind : Std.U32) (b : Std.U32) (steps : Std.U32) (sp : Std.U32) :
    infer.equation_loop vars work x y kind b steps sp ⦃ fun _ => True ⦄ := by
  unfold infer.equation_loop
  apply loop.spec_decr_nat (measure := fun (_, _, _, _, _, n, _) => n.val) (inv := fun _ => True)
  · rintro ⟨vars, work, x, y, kind, steps, sp⟩ _
    unfold infer.equation_loop.body
    dsimp only
    wire_steps
    casesm core.option.Option _ <;> wire_steps
  · trivial

@[step] theorem equation_total
    (vars : Slice infer.Var) (work : Slice Std.U32) (x : Std.U32) (y : Std.U32)
    (kind : Std.U32) (b : Std.U32) :
    infer.equation vars work x y kind b ⦃ fun _ => True ⦄ := by
  unfold infer.equation
  wire_steps

@[step] theorem src_total
    (i : Std.U32) :
    infer.src i ⦃ fun _ => True ⦄ := by
  unfold infer.src
  wire_steps

@[step] theorem tgt_total
    (i : Std.U32) :
    infer.tgt i ⦃ fun _ => True ⦄ := by
  unfold infer.tgt
  wire_steps

@[step] theorem bind_shape_total
    (vars : Slice infer.Var) (dst : Std.U32) (tmp : Std.U32) (shape : Std.U16) :
    infer.bind_shape vars dst tmp shape ⦃ fun _ => True ⦄ := by
  rcases shape with ⟨shape⟩
  unfold infer.bind_shape
  wire_steps

@[step] theorem extension_total (profile : codec.Profile) (id : Std.U32) :
    infer.extension profile id ⦃ fun _ => True ⦄ := by
  induction profile <;> unfold infer.extension <;> wire_steps

@[step] theorem constrain_total (profile : codec.Profile)
    (vars : Slice infer.Var) (work : Slice Std.U32) (wire : Slice codec.WireNode)
    (i : Std.U32) (n : codec.WireNode) :
    infer.constrain profile vars work wire i n ⦃ fun _ => True ⦄ := by
  unfold infer.constrain
  wire_steps

@[step] theorem key_bit_total
    (kind : Std.U32) (a : Std.U32) (b : Std.U32) (bit : Std.U32) :
    infer.key_bit kind a b bit ⦃ fun _ => True ⦄ := by
  unfold infer.key_bit
  wire_steps

@[step] theorem descend_loop_total
    (parent : Std.U32) (tree : Slice infer.Branch) (kind : Std.U32) (a : Std.U32)
    (b : Std.U32) (stop : Std.U32) (edge : Std.U32) (parent1 : Std.U32)
    (steps : Std.U32) :
    infer.descend_loop parent tree kind a b stop edge parent1 steps ⦃ fun _ => True ⦄ := by
  unfold infer.descend_loop
  apply loop.spec_decr_nat (measure := fun (_, _, n) => n.val) (inv := fun _ => True)
  · rintro ⟨edge, parent1, steps⟩ _
    unfold infer.descend_loop.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem descend_total
    (tree : Slice infer.Branch) (root : Std.U32) (kind : Std.U32) (a : Std.U32)
    (b : Std.U32) (stop : Std.U32) :
    infer.descend tree root kind a b stop ⦃ fun _ => True ⦄ := by
  unfold infer.descend
  wire_steps

@[step] theorem intern_total
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (len : Std.Usize) (tree : Slice infer.Branch) (root : Std.U32)
    (kind : Std.U32) (a : Std.U32) (b : Std.U32) :
    infer.intern tys tmrs len tree root kind a b ⦃ fun _ => True ⦄ := by
  unfold infer.intern
  wire_steps

@[step] theorem visit_total
    (vars : Slice infer.Var) (tys : Slice types.TyEntry)
    (tmrs : Slice (Array Std.U8 32#usize)) (len : Std.Usize)
    (tree : Slice infer.Branch) (root : Std.U32) (x : Std.U32) :
    infer.visit vars tys tmrs len tree root x ⦃ fun _ => True ⦄ := by
  unfold infer.visit
  wire_steps

@[step] theorem freeze_loop_total
    (vars : Slice infer.Var) (work : Slice Std.U32) (tys : Slice types.TyEntry)
    (tmrs : Slice (Array Std.U8 32#usize)) (len : Std.Usize)
    (tree : Slice infer.Branch) (root : Std.U32) (start : Std.U32) (sp : Std.U32)
    (steps : Std.U32) :
    infer.freeze_loop vars work tys tmrs len tree root start sp steps ⦃ fun _ => True ⦄ := by
  unfold infer.freeze_loop
  apply loop.spec_decr_nat (measure := fun (_, _, _, _, _, _, _, _, n) => n.val) (inv := fun _ => True)
  · rintro ⟨vars, work, tys, tmrs, len, tree, root, sp, steps⟩ _
    unfold infer.freeze_loop.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem freeze_total
    (vars : Slice infer.Var) (work : Slice Std.U32) (tys : Slice types.TyEntry)
    (tmrs : Slice (Array Std.U8 32#usize)) (len : Std.Usize)
    (tree : Slice infer.Branch) (root : Std.U32) (start : Std.U32) :
    infer.freeze vars work tys tmrs len tree root start ⦃ fun _ => True ⦄ := by
  unfold infer.freeze
  wire_steps

@[step] theorem infer_types_for_loop0_total (profile : codec.Profile)
    (wire : Slice codec.WireNode) (count : Std.U32) (vars : Slice infer.Var)
    (work : Slice Std.U32) (left : Std.U32) :
    infer.infer_types_for_loop0 profile wire count vars work left ⦃ fun _ => True ⦄ := by
  unfold infer.infer_types_for_loop0
  apply loop.spec_decr_nat (measure := fun (_, _, n) => n.val) (inv := fun _ => True)
  · rintro ⟨vars, work, left⟩ _
    unfold infer.infer_types_for_loop0.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem infer_types_for_loop1_total
    (vars : Slice infer.Var) (work : Slice Std.U32) (tree : Slice infer.Branch)
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (len : Std.Usize) (root : Std.U32) (endpoints : Std.U32) (rest : Std.U32) :
    infer.infer_types_for_loop1 vars work tree tys tmrs len root endpoints rest ⦃ fun _ => True ⦄ := by
  unfold infer.infer_types_for_loop1
  apply loop.spec_decr_nat (measure := fun (_, _, _, _, _, _, _, n) => n.val) (inv := fun _ => True)
  · rintro ⟨vars, work, tree, tys, tmrs, len, root, rest⟩ _
    unfold infer.infer_types_for_loop1.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem infer_types_for_total (profile : codec.Profile)
    (wire : Slice codec.WireNode) (count : Std.U32) (vars : Slice infer.Var)
    (work : Slice Std.U32) (tree : Slice infer.Branch)
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) :
    infer.infer_types_for profile wire count vars work tree tys tmrs ⦃ fun _ => True ⦄ := by
  unfold infer.infer_types_for
  wire_steps

@[step] theorem infer_types_total
    (wire : Slice codec.WireNode) (count : Std.U32) (vars : Slice infer.Var)
    (work : Slice Std.U32) (tree : Slice infer.Branch)
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize)) :
    infer.infer_types wire count vars work tree tys tmrs ⦃ fun _ => True ⦄ := by
  unfold infer.infer_types
  wire_steps

@[step] theorem arrow_total
    (vars : Slice infer.Var) (i : Std.U32) :
    infer.arrow vars i ⦃ fun _ => True ⦄ := by
  unfold infer.arrow
  wire_steps

@[step] theorem live_total
    (map : Slice Std.U32) (i : Std.U32) :
    infer.live map i ⦃ fun _ => True ⦄ := by
  unfold infer.live
  wire_steps

@[step] theorem append_total
    (n : codec.WireNode) (s : Std.U32) (t : Std.U32)
    (wire : Slice codec.WireNode) (hidden : Slice (Array Std.U8 32#usize))
    (network_cmrs : Slice (Array Std.U8 32#usize)) (map : Slice Std.U32)
    (program : Slice Std.U8) (compact : Slice Std.U8) (r : codec.BitReader)
    (w : codec.BitWriter) (witness_bits : Slice Std.U8) (work : Slice Std.U32)
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (len : Std.Usize) (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (used : Std.Usize) :
    infer.append n s t wire hidden network_cmrs map program compact r w witness_bits work tys tmrs len nodes roots used ⦃ fun _ => True ⦄ := by
  unfold infer.append
  wire_steps

@[step] theorem collect_wire_identities_into_loop_total
    (wire : Slice codec.WireNode) (hidden : Slice (Array Std.U8 32#usize))
    (wire_to_live : Slice Std.U32) (roots : Slice node.NodeRoots)
    (identities : Slice (Array Std.U8 32#usize)) (left : Std.Usize) :
    infer.collect_wire_identities_into_loop wire hidden wire_to_live roots identities left ⦃ fun _ => True ⦄ := by
  unfold infer.collect_wire_identities_into_loop
  apply loop.spec_decr_nat (measure := fun (_, n) => n.val) (inv := fun _ => True)
  · rintro ⟨identities, left⟩ _
    unfold infer.collect_wire_identities_into_loop.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem collect_wire_identities_into_total
    (wire : Slice codec.WireNode) (count : Std.U32)
    (hidden : Slice (Array Std.U8 32#usize)) (wire_to_live : Slice Std.U32)
    (roots : Slice node.NodeRoots) (identities : Slice (Array Std.U8 32#usize)) :
    infer.collect_wire_identities_into wire count hidden wire_to_live roots identities ⦃ fun _ => True ⦄ := by
  unfold infer.collect_wire_identities_into
  wire_steps

@[step] theorem radix_pass_loop0_total
    (identities : Slice (Array Std.U8 32#usize)) (b : Std.Usize)
    (ends : Array Std.U32 256#usize) (left : Std.Usize) (hb : b.val < 32) :
    infer.radix_pass_loop0 identities b ends left ⦃ fun _ => True ⦄ := by
  unfold infer.radix_pass_loop0
  apply loop.spec_decr_nat (measure := fun (_, n) => n.val) (inv := fun _ => True)
  · rintro ⟨ends, left⟩ _
    unfold infer.radix_pass_loop0.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem radix_pass_loop1_total
    (ends : Array Std.U32 256#usize) (buckets : Std.U32) (sum : Std.U32) :
    infer.radix_pass_loop1 ends buckets sum ⦃ fun _ => True ⦄ := by
  unfold infer.radix_pass_loop1
  apply loop.spec_decr_nat (measure := fun (_, n, _) => n.val) (inv := fun _ => True)
  · rintro ⟨ends, buckets, sum⟩ _
    unfold infer.radix_pass_loop1.body
    dsimp only
    wire_steps
    rw [U32.cast_Usize_val_eq, Array.length, ends.property]
    exact Nat.lt_of_le_of_lt (masked_lt _ _) (by decide)
  · trivial

@[step] theorem radix_pass_loop2_total
    (identities : Slice (Array Std.U8 32#usize)) (input : Slice Std.U32)
    (output : Slice Std.U32) (b : Std.Usize) (ends : Array Std.U32 256#usize)
    (rest : Std.Usize) (hb : b.val < 32) :
    infer.radix_pass_loop2 identities input output b ends rest ⦃ fun _ => True ⦄ := by
  unfold infer.radix_pass_loop2
  apply loop.spec_decr_nat (measure := fun (_, _, n) => n.val) (inv := fun _ => True)
  · rintro ⟨output, ends, rest⟩ _
    unfold infer.radix_pass_loop2.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem radix_pass_total
    (identities : Slice (Array Std.U8 32#usize)) (input : Slice Std.U32)
    (output : Slice Std.U32) (byte : Std.U32) :
    infer.radix_pass identities input output byte ⦃ fun _ => True ⦄ := by
  unfold infer.radix_pass
  wire_steps
  all_goals
    rw [U32.cast_Usize_val_eq]
    exact Nat.lt_of_le_of_lt (masked_lt _ _) (by decide)

@[step] theorem check_maximal_sharing_into_loop0_total
    (order_a : Slice Std.U32) (left : Std.Usize) :
    infer.check_maximal_sharing_into_loop0 order_a left ⦃ fun _ => True ⦄ := by
  unfold infer.check_maximal_sharing_into_loop0
  apply loop.spec_decr_nat (measure := fun (_, n) => n.val) (inv := fun _ => True)
  · rintro ⟨order_a, left⟩ _
    unfold infer.check_maximal_sharing_into_loop0.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem check_maximal_sharing_into_loop1_total
    (identities : Slice (Array Std.U8 32#usize)) (order_a : Slice Std.U32)
    (order_b : Slice Std.U32) (pairs : Std.U32) :
    infer.check_maximal_sharing_into_loop1 identities order_a order_b pairs ⦃ fun _ => True ⦄ := by
  unfold infer.check_maximal_sharing_into_loop1
  apply loop.spec_decr_nat (measure := fun (_, _, n) => n.val) (inv := fun _ => True)
  · rintro ⟨order_a, order_b, pairs⟩ _
    unfold infer.check_maximal_sharing_into_loop1.body
    dsimp only
    wire_steps
  · trivial

@[local step] private theorem digest_eq_total (a b : Array Std.U8 32#usize) :
    core.Array.Insts.CoreCmpPartialEqArray.eq core.U8.Insts.CoreCmpPartialEqU8 a b
      ⦃ fun _ => True ⦄ := by
  unfold core.Array.Insts.CoreCmpPartialEqArray.eq core.Array.Insts.CoreCmpPartialEqArray.eq_loop
  apply loop.spec_decr_nat (measure := fun i => 32 - i.val) (inv := fun _ => True)
  · intro i _
    unfold core.Array.Insts.CoreCmpPartialEqArray.eq_loop.body
    simp only [rust_primitives.slice.array_index, core.U8.Insts.CoreCmpPartialEqU8]
    wire_steps
  · trivial

@[step] theorem check_maximal_sharing_into_loop2_total
    (identities : Slice (Array Std.U8 32#usize)) (order_a : Slice Std.U32)
    (rest : Std.Usize) (previous : core.option.Option (Array Std.U8 32#usize)) :
    infer.check_maximal_sharing_into_loop2 identities order_a rest previous ⦃ fun _ => True ⦄ := by
  unfold infer.check_maximal_sharing_into_loop2
  apply loop.spec_decr_nat (measure := fun (n, _) => n.val) (inv := fun _ => True)
  · rintro ⟨rest, prev⟩ _
    unfold infer.check_maximal_sharing_into_loop2.body
    dsimp only
    wire_steps
    induction prev using _root_.Option.rec <;> wire_steps
  · trivial

@[step] theorem check_maximal_sharing_into_total
    (identities : Slice (Array Std.U8 32#usize)) (order_a : Slice Std.U32)
    (order_b : Slice Std.U32) :
    infer.check_maximal_sharing_into identities order_a order_b ⦃ fun _ => True ⦄ := by
  unfold infer.check_maximal_sharing_into
  wire_steps

@[local step] private theorem split_total {α : Type} (s : Slice α) (n : Std.Usize)
    (h : ¬ n > Slice.len s) :
    core.slice.Slice.split_at_mut s n ⦃ fun _ => True ⦄ := by
  have hn : n.val ≤ s.length := by rw [← Slice.len_val]; exact le_of_not_gt h
  simp only [core.slice.Slice.split_at_mut, rust_primitives.slice.slice_split_at_mut,
    Aeneas.Std.core.slice.Slice.split_at_mut, hn, ↓reduceDIte, bind_tc_ok, Std.uncurry, WP.spec_ok]

@[step] theorem check_wire_sharing_total
    (wire : Slice codec.WireNode) (count : Std.U32)
    (hidden : Slice (Array Std.U8 32#usize)) (map : Slice Std.U32)
    (roots : Slice node.NodeRoots) (scratch : Slice (Array Std.U8 32#usize))
    (work : Slice Std.U32) :
    infer.check_wire_sharing wire count hidden map roots scratch work ⦃ fun _ => True ⦄ := by
  unfold infer.check_wire_sharing
  wire_steps

@[step] theorem assemble_loop0_total
    (wire : Slice codec.WireNode) (count : Std.U32)
    (hidden : Slice (Array Std.U8 32#usize)) (program : Slice Std.U8)
    (compact : Slice Std.U8) (network_cmrs : Slice (Array Std.U8 32#usize))
    (vars : Slice infer.Var) (work : Slice Std.U32) (map : Slice Std.U32)
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (witness_bits : Slice Std.U8) (len : Std.Usize) (used : Std.Usize)
    (r : codec.BitReader) (w : codec.BitWriter) (left : Std.U32) :
    infer.assemble_loop0 wire count hidden program compact network_cmrs vars work map tys tmrs nodes roots witness_bits len used r w left ⦃ fun _ => True ⦄ := by
  unfold infer.assemble_loop0
  apply loop.spec_decr_nat (measure := fun (_, _, _, _, _, _, _, _, n) => n.val) (inv := fun _ => True)
  · rintro ⟨work, map, nodes, roots, witness_bits, used, r, w, left⟩ _
    unfold infer.assemble_loop0.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem assemble_loop1_total
    (wire : Slice codec.WireNode) (count : Std.U32)
    (hidden : Slice (Array Std.U8 32#usize)) (program : Slice Std.U8)
    (compact : Slice Std.U8) (network_cmrs : Slice (Array Std.U8 32#usize))
    (vars : Slice infer.Var) (work : Slice Std.U32) (map : Slice Std.U32)
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (witness_bits : Slice Std.U8) (len : Std.Usize) (used : Std.Usize)
    (r : codec.BitReader) (w : codec.BitWriter) (left : Std.U32) :
    infer.assemble_loop1 wire count hidden program compact network_cmrs vars work map tys tmrs nodes roots witness_bits len used r w left ⦃ fun _ => True ⦄ := by
  unfold infer.assemble_loop1
  apply loop.spec_decr_nat (measure := fun (_, _, _, _, _, _, _, _, n) => n.val) (inv := fun _ => True)
  · rintro ⟨work, map, nodes, roots, witness_bits, used, r, w, left⟩ _
    unfold infer.assemble_loop1.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem valid_catalog_total (cmrs : Slice (Array Std.U8 32#usize)) :
    infer.valid_catalog cmrs ⦃ fun _ => True ⦄ := by
  unfold infer.valid_catalog
  wire_steps

@[step] theorem assemble_total
    (wire : Slice codec.WireNode) (count : Std.U32)
    (hidden : Slice (Array Std.U8 32#usize)) (program : Slice Std.U8)
    (compact : Slice Std.U8) (mode : codec.Mode)
    (network_cmrs : Slice (Array Std.U8 32#usize)) (vars : Slice infer.Var)
    (work : Slice Std.U32) (tree : Slice infer.Branch) (map : Slice Std.U32)
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (witness_bits : Slice Std.U8) :
    infer.assemble wire count hidden program compact mode network_cmrs vars work tree map tys tmrs nodes roots witness_bits ⦃ fun _ => True ⦄ := by
  unfold infer.assemble
  wire_steps

@[step] theorem infer_and_build_arena_total
    (wire : Slice codec.WireNode) (count : Std.U32)
    (hidden : Slice (Array Std.U8 32#usize)) (program : Slice Std.U8)
    (compact : Slice Std.U8) (mode : codec.Mode)
    (network_cmrs : Slice (Array Std.U8 32#usize)) (vars : Slice infer.Var)
    (work : Slice Std.U32) (tree : Slice infer.Branch) (map : Slice Std.U32)
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots)
    (witness_bits : Slice Std.U8) :
    infer.infer_and_build_arena wire count hidden program compact mode network_cmrs vars work tree map tys tmrs nodes roots witness_bits ⦃ fun _ => True ⦄ := by
  unfold infer.infer_and_build_arena
  wire_steps

@[step] theorem decode_for_assembly_total
    (program : Slice Std.U8) (mode : codec.Mode) (leading_zero : Bool)
    (network_cmrs : Slice (Array Std.U8 32#usize)) (wire : Slice codec.WireNode)
    (hidden : Slice (Array Std.U8 32#usize)) (map : Slice Std.U32) :
    infer.decode_for_assembly program mode leading_zero network_cmrs wire hidden map ⦃ fun _ => True ⦄ := by
  unfold infer.decode_for_assembly
  wire_steps

@[step] theorem decode_and_build_arena_total
    (program : Slice Std.U8) (compact : Slice Std.U8) (mode : codec.Mode)
    (leading_zero : Bool) (network_cmrs : Slice (Array Std.U8 32#usize))
    (wire : Slice codec.WireNode) (hidden : Slice (Array Std.U8 32#usize))
    (vars : Slice infer.Var) (work : Slice Std.U32) (tree : Slice infer.Branch)
    (map : Slice Std.U32) (tys : Slice types.TyEntry)
    (tmrs : Slice (Array Std.U8 32#usize)) (nodes : Slice node.Node)
    (roots : Slice node.NodeRoots) (witness_bits : Slice Std.U8) :
    infer.decode_and_build_arena program compact mode leading_zero network_cmrs wire hidden vars work tree map tys tmrs nodes roots witness_bits ⦃ fun _ => True ⦄ := by
  unfold infer.decode_and_build_arena
  wire_steps

@[step] theorem assemble_bitcoin_program_into_total
    (program : Slice Std.U8) (compact : Slice Std.U8) (mode : codec.Mode)
    (wire : Slice codec.WireNode) (hidden : Slice (Array Std.U8 32#usize))
    (vars : Slice infer.Var) (work : Slice Std.U32) (tree : Slice infer.Branch)
    (map : Slice Std.U32) (tys : Slice types.TyEntry)
    (tmrs : Slice (Array Std.U8 32#usize)) (nodes : Slice node.Node)
    (roots : Slice node.NodeRoots) (witness_bits : Slice Std.U8) :
    infer.assemble_bitcoin_program_into program compact mode wire hidden vars work tree map tys tmrs nodes roots witness_bits ⦃ fun _ => True ⦄ := by
  unfold infer.assemble_bitcoin_program_into
  wire_steps

@[step] theorem assemble_elements_program_into_total
    (program : Slice Std.U8) (compact : Slice Std.U8) (mode : codec.Mode)
    (wire : Slice codec.WireNode) (hidden : Slice (Array Std.U8 32#usize))
    (vars : Slice infer.Var) (work : Slice Std.U32) (tree : Slice infer.Branch)
    (map : Slice Std.U32) (tys : Slice types.TyEntry)
    (tmrs : Slice (Array Std.U8 32#usize)) (nodes : Slice node.Node)
    (roots : Slice node.NodeRoots) (witness_bits : Slice Std.U8) :
    infer.assemble_elements_program_into program compact mode wire hidden vars work tree map tys tmrs nodes roots witness_bits ⦃ fun _ => True ⦄ := by
  unfold infer.assemble_elements_program_into
  wire_steps

end SimplicityCore.Verification.Infer
