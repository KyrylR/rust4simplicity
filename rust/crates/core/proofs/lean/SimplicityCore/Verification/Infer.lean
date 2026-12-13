import SimplicityCore.Verification.Codec
import SimplicityCore.Verification.JetsElements
import SimplicityCore.Verification.NetworkJets

/-! Inference, arena construction and sharing checks are total even when workspaces run out. -/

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

/-! ### Step bridges and loop macros -/

local macro "ty_wp " n:ident xs:ident* " => " fn:ident " from " h:ident : command =>
  `(@[step] private theorem $n $xs* : $fn $xs* ⦃ fun _ => True ⦄ := by
    obtain ⟨_, _, _, _, h⟩ := $h $xs*
    exact wp_of_ok h)

local macro "node_wp " n:ident xs:ident* " => " fn:ident " from " h:ident : command =>
  `(@[step] private theorem $n $xs* : $fn $xs* ⦃ fun _ => True ⦄ := by
    obtain ⟨_, _, _, _, h, _⟩ := $h $xs*
    exact wp_of_ok h)

ty_wp ty_push_prod_spec a b c d e => types.ty_push_prod from Types.ty_push_prod_total
ty_wp ty_push_sum_spec a b c d e => types.ty_push_sum from Types.ty_push_sum_total
ty_wp ty_push_unit_spec a b c => types.ty_push_unit from Types.ty_push_unit_total
node_wp node_push_word_spec a b c d e f g h i j k => node.node_push_word from Node.node_push_word_total
node_wp node_push_fail_spec a b c d e f g h i j => node.node_push_fail from Node.node_push_fail_total
node_wp node_push_witness_spec a b c d e f g h i j k => node.node_push_witness from Node.node_push_witness_total
node_wp node_push_disconnect_spec a b c d e f g h i => node.node_push_disconnect from Node.node_push_disconnect_total
node_wp node_push_pair_spec a b c d e f g h i => node.node_push_pair from Node.node_push_pair_total
node_wp node_push_assertr_spec a b c d e f g h i => node.node_push_assertr from Node.node_push_assertr_total
node_wp node_push_assertl_spec a b c d e f g h i => node.node_push_assertl from Node.node_push_assertl_total
node_wp node_push_case_spec a b c d e f g h i => node.node_push_case from Node.node_push_case_total
node_wp node_push_comp_spec a b c d e f g h => node.node_push_comp from Node.node_push_comp_total
node_wp node_push_drop_spec a b c d e f g h => node.node_push_drop from Node.node_push_drop_total
node_wp node_push_take_spec a b c d e f g h => node.node_push_take from Node.node_push_take_total
node_wp node_push_injr_spec a b c d e f g h => node.node_push_injr from Node.node_push_injr_total
node_wp node_push_injl_spec a b c d e f g h => node.node_push_injl from Node.node_push_injl_total
node_wp node_push_unit_spec a b c d e f g h => node.node_push_unit from Node.node_push_unit_total
node_wp node_push_iden_spec a b c d e f g => node.node_push_iden from Node.node_push_iden_total
node_wp node_push_core_jet_spec a b c d e f g h i => jets.core.node_push_core_jet from Jets.node_push_core_jet_total

/-! ### Type-variable union-find and unification totality -/

wire_total LEAF_total => infer.LEAF
wire_total GRAY_total => infer.GRAY
wire_total get_total a b => infer.get

@[step] theorem set_total vars i v : infer.set vars i v ⦃ fun vs => vs.length = vars.length ⦄ := by
  unfold infer.set
  wire_steps

@[step] theorem init_total vars i k a b : infer.init vars i k a b ⦃ fun vs => vs.length = vars.length ⦄ := by
  unfold infer.init
  wire_steps

local macro "loop_steps " fn:ident bd:ident " | " m:term " with " p:term : tactic =>
  `(tactic|
    (unfold $fn
     apply loop.spec_decr_nat (measure := $m) (inv := $p)
     · intro _ _
       casesm* Prod _ _
       unfold $bd
       dsimp only
       wire_steps
     · trivial))

@[step] theorem find_loop_total vars x levels :
    infer.find_loop vars x levels ⦃ fun vs => vs.2.length = vars.length ⦄ := by
  loop_steps infer.find_loop infer.find_loop.body | (fun (_, _, n) => n.val) with (fun x => x.1.length = vars.length)

@[step] theorem find_total vars x : infer.find vars x ⦃ fun vs => vs.2.length = vars.length ⦄ := by
  unfold infer.find
  wire_steps

@[step] theorem alias_total vars i p : infer.alias vars i p ⦃ fun vs => vs.length = vars.length ⦄ := by
  unfold infer.alias
  wire_steps

@[step] theorem seed_shape_total vars i sh : infer.seed_shape vars i sh ⦃ fun vs => vs.length = vars.length ⦄ := by
  induction sh <;> unfold infer.seed_shape <;> wire_steps

local macro "seed_loop " n:ident " => " fn:ident bd:ident : command =>
  `(@[step] theorem $n vars k : $fn vars k ⦃ fun vs => vs.length = vars.length ⦄ := by
    loop_steps $fn $bd | (fun (_, n) => n.val) with (fun x => x.1.length = vars.length))

seed_loop seed_loop0_total => infer.seed_loop0 infer.seed_loop0.body
seed_loop seed_loop1_total => infer.seed_loop1 infer.seed_loop1.body
seed_loop seed_loop2_total => infer.seed_loop2 infer.seed_loop2.body

@[step] theorem seed_total vars : infer.seed vars ⦃ fun vs => vs.length = vars.length ⦄ := by
  unfold infer.seed
  wire_steps

wire_total link_total a b c => infer.link
wire_total merge_total a b c d e => infer.merge
wire_loop equation_loop_total a b c d e f g h => infer.equation_loop infer.equation_loop.body
  | (fun (_, _, _, _, _, n, _) => n.val) then (casesm core.option.Option _ <;> wire_steps)
wire_total equation_total a b c d e f => infer.equation

wire_total src_total a => infer.src
wire_total tgt_total a => infer.tgt
wire_total bind_shape_total a b c shape => infer.bind_shape by
  rcases shape with ⟨shape⟩
  unfold infer.bind_shape
  wire_steps
wire_total extension_total p id => infer.extension by induction p <;> unfold infer.extension <;> wire_steps
wire_total constrain_total a b c d e f => infer.constrain

/-! ### Patricia interning, freezing, and arena assembly totality -/

wire_total key_bit_total a b c d => infer.key_bit
wire_loop descend_loop_total a b c d e f g h i => infer.descend_loop infer.descend_loop.body | (fun (_, _, n) => n.val)
wire_total descend_total a b c d e f => infer.descend
wire_total add_row_total a b c d e f g h i => infer.add_row
wire_total intern_total a b c d e f g h => infer.intern
wire_total visit_total a b c d e f g => infer.visit
wire_loop freeze_loop_total a b c d e f g h i j =>
  infer.freeze_loop infer.freeze_loop.body | (fun (_, _, _, _, _, _, _, _, n) => n.val)
wire_total freeze_total a b c d e f g h => infer.freeze

wire_loop infer_types_for_loop0_total a b c d e f =>
  infer.infer_types_for_loop0 infer.infer_types_for_loop0.body | (fun (_, _, n) => n.val)
wire_loop infer_types_for_loop1_total a b c d e f g h i => infer.infer_types_for_loop1 infer.infer_types_for_loop1.body
  | (fun (_, _, _, _, _, _, _, n) => n.val)
wire_total infer_types_for_total a b c d e f g h => infer.infer_types_for
wire_total infer_types_total a b c d e f g => infer.infer_types

wire_total arrow_total a b => infer.arrow
wire_total live_total a b => infer.live
wire_total append_total a b c d e f g h i j k l m n o p q r s => infer.append
wire_loop collect_wire_identities_into_loop_total a b c d e f =>
  infer.collect_wire_identities_into_loop infer.collect_wire_identities_into_loop.body | (fun (_, n) => n.val)
wire_total collect_wire_identities_into_total a b c d e f => infer.collect_wire_identities_into

@[step] theorem radix_pass_loop0_total identities b ends left (hb : b.val < 32) :
    infer.radix_pass_loop0 identities b ends left ⦃ fun _ => True ⦄ := by
  loop_steps infer.radix_pass_loop0 infer.radix_pass_loop0.body | (fun (_, n) => n.val) with (fun _ => True)

wire_loop radix_pass_loop1_total a b c => infer.radix_pass_loop1 infer.radix_pass_loop1.body | (fun (_, n, _) => n.val) then (
  rw [U32.cast_Usize_val_eq, Array.length, Array.length_eq]
  exact Nat.lt_of_le_of_lt (masked_lt _ _) (by decide))

@[step] theorem radix_pass_loop2_total identities input output b ends rest (hb : b.val < 32) :
    infer.radix_pass_loop2 identities input output b ends rest ⦃ fun _ => True ⦄ := by
  loop_steps infer.radix_pass_loop2 infer.radix_pass_loop2.body | (fun (_, _, n) => n.val) with (fun _ => True)

wire_total radix_pass_total a b c d => infer.radix_pass by
  unfold infer.radix_pass
  wire_steps
  all_goals
    rw [U32.cast_Usize_val_eq]
    exact Nat.lt_of_le_of_lt (masked_lt _ _) (by decide)
wire_loop check_maximal_sharing_into_loop0_total a b =>
  infer.check_maximal_sharing_into_loop0 infer.check_maximal_sharing_into_loop0.body
  | (fun (_, n) => n.val)
wire_loop check_maximal_sharing_into_loop1_total a b c d =>
  infer.check_maximal_sharing_into_loop1 infer.check_maximal_sharing_into_loop1.body | (fun (_, _, n) => n.val)

@[local step] private theorem digest_eq_total (a b : Array Std.U8 32#usize) :
    core.Array.Insts.CoreCmpPartialEqArray.eq core.U8.Insts.CoreCmpPartialEqU8 a b ⦃ fun _ => True ⦄ := by
  unfold core.Array.Insts.CoreCmpPartialEqArray.eq core.Array.Insts.CoreCmpPartialEqArray.eq_loop
  apply loop.spec_decr_nat (measure := fun i => 32 - i.val) (inv := fun _ => True)

  · intro i _
    unfold core.Array.Insts.CoreCmpPartialEqArray.eq_loop.body
    simp only [rust_primitives.slice.array_index, core.U8.Insts.CoreCmpPartialEqU8]
    wire_steps

  · trivial

wire_loop check_maximal_sharing_into_loop2_total a b c d =>
  infer.check_maximal_sharing_into_loop2 infer.check_maximal_sharing_into_loop2.body
  | (fun (n, _) => n.val) then (all_goals casesm* core.option.Option _ <;> wire_steps)
wire_total check_maximal_sharing_into_total a b c => infer.check_maximal_sharing_into

@[local step] private theorem split_total {α : Type} (s : Slice α) (n : Std.Usize) (h : ¬ n > Slice.len s) :
    core.slice.Slice.split_at_mut s n ⦃ fun _ => True ⦄ := by
  have hn : n.val ≤ s.length := by simpa only [Slice.len_val] using (le_of_not_gt h : n.val ≤ (Slice.len s).val)
  simp only [core.slice.Slice.split_at_mut, rust_primitives.slice.slice_split_at_mut,
    Aeneas.Std.core.slice.Slice.split_at_mut, hn, ↓reduceDIte, bind_tc_ok, Std.uncurry, WP.spec_ok]

wire_total check_wire_sharing_total a b c d e f g => infer.check_wire_sharing

wire_loop assemble_loop0_total a b c d e f g h i j k l m n o p q r s => infer.assemble_loop0 infer.assemble_loop0.body
  | (fun (_, _, _, _, _, _, _, _, n) => n.val)
wire_loop assemble_loop1_total a b c d e f g h i j k l m n o p q r s => infer.assemble_loop1 infer.assemble_loop1.body
  | (fun (_, _, _, _, _, _, _, _, n) => n.val)
wire_total valid_catalog_total a => infer.valid_catalog
wire_total assemble_total a b c d e f g h i j k l m n o p => infer.assemble
wire_total infer_and_build_arena_total a b c d e f g h i j k l m n o p => infer.infer_and_build_arena
wire_total decode_for_assembly_total a b c d e f g => infer.decode_for_assembly
wire_total decode_and_build_arena_total a b c d e f g h i j k l m n o p => infer.decode_and_build_arena
wire_total assemble_bitcoin_program_into_total a b c d e f g h i j k l m n => infer.assemble_bitcoin_program_into
wire_total assemble_elements_program_into_total a b c d e f g h i j k l m n => infer.assemble_elements_program_into

end SimplicityCore.Verification.Infer
