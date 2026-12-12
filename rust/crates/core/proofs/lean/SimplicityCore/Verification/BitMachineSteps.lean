/- Unconditional totality and primitive instruction refinements for `simplicity_core::bit_machine`. -/
import SimplicityCore.Verification.BitMachineState
import SimplicityCore.Verification.JetsElements

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common
open SimplicityCore.Verification.Sha256
open SimplicityCore.Verification.Merkle
open SimplicityCore.Verification.Types
open SimplicityCore.Verification.Node
open SimplicityCore.Verification.Analysis
open SimplicityCore.Verification.Jets

namespace SimplicityCore.Verification.BitMachine

open simplicity_core
open Internal

/-! ### 5. Unconditional totality of instructions, `exec_step`, and `run` -/

private theorem isOk_of_res5 {α β γ δ ε : Type} {m : RustM (α × β × γ × δ × ε)} (h : IsOk m) :
    ∃ a b c d e, m = ok (a, b, c, d, e) := by rcases h with ⟨⟨a, b, c, d, e⟩, h⟩; exact ⟨a, b, c, d, e, h⟩

private theorem isOk_of_res6 {α β γ δ ε ζ : Type} {m : RustM (α × β × γ × δ × ε × ζ)} (h : IsOk m) :
    ∃ a b c d e f, m = ok (a, b, c, d, e, f) := by rcases h with ⟨⟨a, b, c, d, e, f⟩, h⟩; exact ⟨a, b, c, d, e, f, h⟩

private theorem isOk_spec {m : RustM α} {P : α → Prop}
    (h : ∃ x, m = ok x ∧ P x) : IsOk m :=
  isOk_of_spec h

private theorem isOk_pair {m : RustM (α × β)} (h : ∃ x y, m = ok (x, y)) : IsOk m :=
  let ⟨x, y, hxy⟩ := h; ⟨(x, y), hxy⟩

private theorem push_isOk (cs : Slice bit_machine.CallStep) (rg : bit_machine.Regs) (t a : Std.U32) :
    IsOk (bit_machine.push cs rg t a) :=
  let ⟨r, c', r', h⟩ := push_total cs rg t a; ⟨(r, c', r'), h⟩

private theorem jet_error_isOk (e : jets.JetError) : IsOk (bit_machine.jet_error e) := by
  unfold bit_machine.jet_error; cases e <;> exact ⟨_, rfl⟩

local macro "bind_res " e:term " as " p:rcasesPat : tactic =>
  `(tactic| (apply isOk_bind $e; rintro ($p | _); swap; exact ⟨_, rfl⟩; try dsimp only))
local macro "bind_opt " e:term " as " p:rcasesPat : tactic =>
  `(tactic| (apply isOk_bind $e; rintro (_ | $p); exact ⟨_, rfl⟩; try dsimp only))

-- A failed instruction returns its workspaces immediately. Continue
-- only the successful branch, letting unification recover its operands.
local macro "machine_bind " h:term : tactic =>
  `(tactic| (
    apply isOk_bind $h
    intro
    try casesm* _ × _
    casesm core.result.Result _ _
    swap
    exact ⟨_, rfl⟩
    try casesm* _ × _
    try dsimp only [uncurry]))

local macro "finish_bind " h:term : tactic =>
  `(tactic| (apply isOk_bind $h; intro x; casesm* _ × _; exact ⟨_, rfl⟩))

local macro "advance_cursor" : tactic =>
  `(tactic| (machine_bind (top_total _ _); machine_bind (isOk_spec (advance_spec _ _))))

local macro "finish_cursor" : tactic =>
  `(tactic| (rw [with_cursor_eq, bind_tc_ok]
             first | exact isOk_pair (set_top_total _ _ _) | finish_bind (isOk_pair (set_top_total _ _ _))))

private theorem write_bit_isOk (c : Slice Std.U8) (wf : Slice bit_machine.Frame) (rg : bit_machine.Regs) (b : Std.U8) :
    IsOk (bit_machine.write_bit c wf rg b) := by
  unfold bit_machine.write_bit
  advance_cursor
  machine_bind (isOk_pair (set_bit_total _ _ _))
  finish_cursor

private theorem skip_isOk (wf : Slice bit_machine.Frame) (rg : bit_machine.Regs) (n : Std.U32) :
    IsOk (bit_machine.skip wf rg n) := by
  unfold bit_machine.skip
  advance_cursor
  finish_cursor

private theorem copy_isOk (c : Slice Std.U8) (rf wf : Slice bit_machine.Frame) (rg : bit_machine.Regs) (n : Std.U32) :
    IsOk (bit_machine.copy c rf wf rg n) := by
  unfold bit_machine.copy
  iterate 2 machine_bind (top_total _ _)
  iterate 2 machine_bind (isOk_spec (advance_spec _ _))
  machine_bind (isOk_pair (copy_bits_total _ _ _ _))
  finish_cursor

private theorem write_buf_isOk (c : Slice Std.U8) (wf : Slice bit_machine.Frame) (rg : bit_machine.Regs)
    (buf : Slice Std.U8) (off n : Std.U32) : IsOk (bit_machine.write_buf c wf rg buf off n) := by
  unfold bit_machine.write_buf
  advance_cursor
  machine_bind (isOk_pair (copy_from_buf_total _ _ _ _ _))
  finish_cursor

private theorem fwd_isOk (rf : Slice bit_machine.Frame) (rg : bit_machine.Regs) (n : Std.U32) :
    IsOk (bit_machine.fwd rf rg n) := by
  unfold bit_machine.fwd
  advance_cursor
  finish_cursor

private theorem back_isOk (rf : Slice bit_machine.Frame) (rg : bit_machine.Regs) (n : Std.U32) :
    IsOk (bit_machine.back rf rg n) := by
  unfold bit_machine.back
  bind_res (top_total rf rg.read_len) as f
  bind_opt (isOk_spec (u32_checked_sub_spec f.cursor n)) as cur
  split; · exact ⟨_, rfl⟩
  finish_cursor

private theorem new_frame_isOk (cl rc : Std.Usize) (wf : Slice bit_machine.Frame)
    (rg : bit_machine.Regs) (n : Std.U32) : IsOk (bit_machine.new_frame cl rc wf rg n) := by
  unfold bit_machine.new_frame; simp only [slice_len_ok, lift, bind_tc_ok]
  apply isOk_bind (m := if rc < Slice.len wf then ok rc else ok (Slice.len wf)) (by split <;> exact ⟨_, rfl⟩)
  intro cap
  by_cases h1 : UScalar.cast .Usize rg.write_len ≥ cap
  · simp only [h1, ↓reduceIte]; exact ⟨_, rfl⟩
  · simp only [h1, ↓reduceIte]
    have hle : (UScalar.cast .Usize rg.write_len).val ≤ cap.val := by
      have : ¬ (cap.val ≤ (UScalar.cast .Usize rg.write_len).val) := h1; omega
    apply isOk_bind (let ⟨z, hz, _⟩ := usize_sub_ok hle; ⟨z, hz⟩); intro i2
    by_cases h2 : UScalar.cast .Usize rg.read_len ≥ i2
    · simp only [h2, ↓reduceIte]; exact ⟨_, rfl⟩
    · simp only [h2, ↓reduceIte]
      bind_opt (isOk_spec (u32_checked_add_spec rg.cell_top n)) as e
      rw [bits_fit_refines, bind_tc_ok]; split
      · bind_res (isOk_spec (inc_spec rg.write_len)) as _
        by_cases h3 : UScalar.cast .Usize rg.write_len ≥ Slice.len wf
        · simp only [h3, ↓reduceIte]; exact ⟨_, rfl⟩
        · have hlt : (UScalar.cast .Usize rg.write_len).val < wf.length := by
            have : ¬ ((Slice.len wf).val ≤ (UScalar.cast .Usize rg.write_len).val) := h3
            rw [Slice.len_val] at this; omega
          simp only [h3, ↓reduceIte, slice_update_ok wf _ _ hlt, bind_tc_ok]; exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩

private theorem move_frame_isOk (rf wf : Slice bit_machine.Frame) (rg : bit_machine.Regs) :
    IsOk (bit_machine.move_frame rf wf rg) := by
  unfold bit_machine.move_frame
  by_cases hlt : rg.write_len < 2#u32
  · simp only [hlt, ↓reduceIte]; exact ⟨_, rfl⟩
  · simp only [hlt, ↓reduceIte]
    have hw2 : 2 ≤ rg.write_len.val := by
      have : ¬ (rg.write_len.val < (2#u32).val) := hlt; change ¬ (rg.write_len.val < 2) at this; omega
    bind_res (top_total wf rg.write_len) as f
    split; · exact ⟨_, rfl⟩
    bind_res (isOk_spec (inc_spec rg.read_len)) as _
    simp only [lift, slice_len_ok, bind_tc_ok]
    by_cases hge : UScalar.cast .Usize rg.read_len ≥ Slice.len rf
    · simp only [hge, ↓reduceIte]; exact ⟨_, rfl⟩
    · have hl : (UScalar.cast .Usize rg.read_len).val < rf.length := by
        have : ¬ ((Slice.len rf).val ≤ (UScalar.cast .Usize rg.read_len).val) := hge
        rw [Slice.len_val] at this; omega
      obtain ⟨i1, hi1, _⟩ := u32_sub_ok (x := rg.write_len) (y := 1#u32) (by change 1 ≤ rg.write_len.val; omega)
      simp only [hge, ↓reduceIte, with_cursor_eq, slice_update_ok rf _ _ hl, hi1, bind_tc_ok]; exact ⟨_, rfl⟩

private theorem drop_frame_isOk (rf : Slice bit_machine.Frame) (rg : bit_machine.Regs) :
    IsOk (bit_machine.drop_frame rf rg) := by
  unfold bit_machine.drop_frame
  by_cases hlt : rg.read_len < 2#u32
  · simp only [hlt, ↓reduceIte]; exact ⟨_, rfl⟩
  · simp only [hlt, ↓reduceIte]
    have hr2 : 2 ≤ rg.read_len.val := by
      have : ¬ (rg.read_len.val < (2#u32).val) := hlt; change ¬ (rg.read_len.val < 2) at this; omega
    bind_res (top_total rf rg.read_len) as f
    split; · exact ⟨_, rfl⟩
    split; · exact ⟨_, rfl⟩
    obtain ⟨i, hi, _⟩ := u32_sub_ok (x := rg.read_len) (y := 1#u32) (by change 1 ≤ rg.read_len.val; omega)
    simp only [hi, bind_tc_ok]; exact ⟨_, rfl⟩

private theorem exec_inj_isOk (tys : Slice types.TyEntry) (tl : Std.Usize) (nd : node.Node)
    (c : Slice Std.U8) (wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep)
    (rg : bit_machine.Regs) (bit : Std.U8) :
    IsOk (bit_machine.exec_inj tys tl nd c wf cs rg bit) := by
  unfold bit_machine.exec_inj
  bind_res (sum_pads_total tys tl nd.tgt_ty) as ⟨pl, pr⟩
  machine_bind (write_bit_isOk _ _ _ _)
  apply isOk_bind (m := if bit = 0#u8 then ok pl else ok pr) (by split <;> exact ⟨_, rfl⟩); intro pad
  machine_bind (skip_isOk _ _ _)
  finish_bind (push_isOk _ _ _ _)

private theorem exec_drop_isOk (tys : Slice types.TyEntry) (tl : Std.Usize) (nd : node.Node)
    (rf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep) (rg : bit_machine.Regs) :
    IsOk (bit_machine.exec_drop tys tl nd rf cs rg) := by
  unfold bit_machine.exec_drop
  machine_bind (ty_split_total _ _ _ _)
  machine_bind (ty_width_total _ _ _)
  machine_bind (fwd_isOk _ _ _)
  machine_bind (push_isOk _ _ _ _)
  finish_bind (push_isOk _ _ _ _)

private theorem exec_comp_isOk (tys : Slice types.TyEntry) (tl : Std.Usize)
    (nodes : Slice node.Node) (nl : Std.Usize) (nd : node.Node) (cl rc : Std.Usize)
    (wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep) (rg : bit_machine.Regs) :
    IsOk (bit_machine.exec_comp tys tl nodes nl nd cl rc wf cs rg) := by
  unfold bit_machine.exec_comp
  machine_bind (node_at_total _ _ _)
  machine_bind (ty_width_total _ _ _)
  machine_bind (new_frame_isOk _ _ _ _ _)
  iterate 3 machine_bind (push_isOk _ _ _ _)
  finish_bind (push_isOk _ _ _ _)

private theorem exec_case_isOk (tys : Slice types.TyEntry) (tl : Std.Usize) (nd : node.Node)
    (c : Slice Std.U8) (rf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep) (rg : bit_machine.Regs) :
    IsOk (bit_machine.exec_case tys tl nd c rf cs rg) := by
  unfold bit_machine.exec_case
  bind_res (ty_split_total tys tl nd.src_ty types.TY_PROD) as ⟨ab, _⟩
  bind_res (sum_pads_total tys tl ab) as ⟨pl, pr⟩
  bind_res (top_total rf rg.read_len) as f
  split; · exact ⟨_, rfl⟩
  bind_res (get_bit_total c f.cursor) as b
  split <;> (split; · exact ⟨_, rfl⟩) <;>
    (bind_opt (isOk_spec (u32_checked_add_spec _ 1#u32)) as n
     machine_bind (fwd_isOk _ _ _)
     machine_bind (push_isOk _ _ _ _)
     finish_bind (push_isOk _ _ _ _))

private theorem exec_disconnect_isOk (tys : Slice types.TyEntry) (tl : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (nl : Std.Usize) (nd : node.Node)
    (c : Slice Std.U8) (rf wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep) (rg : bit_machine.Regs) :
    IsOk (bit_machine.exec_disconnect tys tl nodes roots nl nd c rf wf cs rg) := by
  unfold bit_machine.exec_disconnect
  bind_res (node_at_total nodes nl nd.left) as n
  simp only [lift, bind_tc_ok]
  by_cases h1 : UScalar.cast .Usize nd.right ≥ nl; · simp only [h1, ↓reduceIte]; exact ⟨_, rfl⟩
  simp only [h1, ↓reduceIte, slice_len_ok, bind_tc_ok]
  by_cases h2 : UScalar.cast .Usize nd.right ≥ Slice.len roots; · simp only [h2, ↓reduceIte]; exact ⟨_, rfl⟩
  have hlt : (UScalar.cast .Usize nd.right).val < roots.length := by
    have : ¬ ((Slice.len roots).val ≤ (UScalar.cast .Usize nd.right).val) := h2; rw [Slice.len_val] at this; omega
  simp only [h2, ↓reduceIte, slice_index_usize_ok roots _ hlt, bind_tc_ok]
  bind_res (ty_width_total tys tl n.src_ty) as w
  bind_res (ty_width_total tys tl nd.src_ty) as w1
  bind_res (ty_split_total tys tl n.tgt_ty types.TY_PROD) as ⟨b, _⟩
  bind_res (ty_width_total tys tl n.tgt_ty) as w2
  bind_res (ty_width_total tys tl b) as w3
  bind_opt (isOk_spec (u32_checked_add_spec w1 256#u32)) as w4
  apply isOk_ite_l; intro _
  machine_bind (new_frame_isOk _ _ _ _ _)
  machine_bind (write_buf_isOk _ _ _ _ _ _)
  machine_bind (copy_isOk _ _ _ _ _)
  machine_bind (move_frame_isOk _ _ _)
  machine_bind (new_frame_isOk _ _ _ _ _)
  iterate 5 machine_bind (push_isOk _ _ _ _)
  finish_bind (push_isOk _ _ _ _)

private theorem exec_jet_isOk (env : bit_machine.Environment) (tys : Slice types.TyEntry) (tl : Std.Usize)
    (n : node.Node) (c : Slice Std.U8) (rf wf : Slice bit_machine.Frame) (rg : bit_machine.Regs) :
    IsOk (bit_machine.exec_jet env tys tl n c rf wf rg) := by
  unfold bit_machine.exec_jet
  apply isOk_bind (let ⟨r, hr, _⟩ := WP.spec_imp_exists (Bitcoin.input_width_total env n.aux0); ⟨r, hr⟩)
  rintro (k | e); swap; · apply isOk_bind (jet_error_isOk e); intro _; exact ⟨_, rfl⟩
  apply isOk_bind (let ⟨r, hr, _⟩ := WP.spec_imp_exists (Bitcoin.output_width_total env n.aux0); ⟨r, hr⟩)
  rintro (k1 | e); swap; · apply isOk_bind (jet_error_isOk e); intro _; exact ⟨_, rfl⟩
  bind_res (ty_width_total tys tl n.src_ty) as w
  bind_res (ty_width_total tys tl n.tgt_ty) as w1
  split; · exact ⟨_, rfl⟩
  split; · exact ⟨_, rfl⟩
  bind_res (top_total rf rg.read_len) as f
  bind_res (top_total wf rg.write_len) as f1
  bind_res (isOk_spec (advance_spec f k)) as _
  bind_res (isOk_spec (advance_spec f1 k1)) as cur
  apply isOk_bind (let ⟨x, hx, _⟩ := WP.spec_imp_exists (Bitcoin.dispatch_total env n.aux0 c f.cursor f1.cursor); ⟨x, hx⟩)
  rintro ⟨(_ | e), c1⟩; swap; · dsimp only [uncurry]; apply isOk_bind (jet_error_isOk e); intro _; exact ⟨_, rfl⟩
  dsimp only [uncurry]; finish_cursor

private theorem exec_node_isOk (env : bit_machine.Environment) (tys : Slice types.TyEntry) (tl : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (nl : Std.Usize)
    (wb wdb c : Slice Std.U8) (rf wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep)
    (rg : bit_machine.Regs) (idx : Std.U32) :
    IsOk (bit_machine.exec_node env tys tl nodes roots nl wb wdb c rf wf cs rg idx) := by
  unfold bit_machine.exec_node
  bind_res (node_at_total nodes nl idx) as n
  simp only [slice_len_ok, bind_tc_ok]
  repeat' first
    | (apply isOk_ite <;> intro)
    | machine_bind (ty_width_total _ _ _)
    | finish_bind (exec_inj_isOk _ _ _ _ _ _ _ _)
    | finish_bind (exec_drop_isOk _ _ _ _ _ _)
    | finish_bind (exec_comp_isOk _ _ _ _ _ _ _ _ _ _)
    | finish_bind (exec_case_isOk _ _ _ _ _ _ _)
    | finish_bind (exec_jet_isOk _ _ _ _ _ _ _ _)
    | finish_bind (write_buf_isOk _ _ _ _ _ _)
    | finish_bind (copy_isOk _ _ _ _ _)
    | finish_bind (push_isOk _ _ _ _)
    | machine_bind (push_isOk _ _ _ _)
    | exact exec_disconnect_isOk _ _ _ _ _ _ _ _ _ _ _
    | exact ⟨_, rfl⟩

theorem exec_step_total (env : bit_machine.Environment)
    (tys : Slice types.TyEntry) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (witness_bits word_bits cells : Slice Std.U8)
    (rf wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep)
    (regs : bit_machine.Regs) (step : bit_machine.CallStep) :
    ∃ r cells' rf' wf' cs' regs',
      bit_machine.exec_step env tys ty_len nodes roots node_len witness_bits word_bits
          cells rf wf cs regs step =
        ok (r, cells', rf', wf', cs', regs') := by
  apply isOk_of_res6; unfold bit_machine.exec_step
  split; · exact exec_node_isOk env tys ty_len nodes roots node_len witness_bits word_bits cells rf wf cs regs step.arg
  split; · apply isOk_bind (move_frame_isOk rf wf regs); rintro ⟨_, _, _⟩; exact ⟨_, rfl⟩
  split; · apply isOk_bind (drop_frame_isOk rf regs); rintro ⟨_, _⟩; exact ⟨_, rfl⟩
  split
  · apply isOk_bind (copy_isOk cells rf wf regs step.arg); rintro ⟨(_ | _), _, _⟩; swap; · exact ⟨_, rfl⟩
    apply isOk_bind (fwd_isOk rf regs step.arg); rintro ⟨_, _⟩; exact ⟨_, rfl⟩
  split; · apply isOk_bind (back_isOk rf regs step.arg); rintro ⟨_, _⟩; exact ⟨_, rfl⟩
  exact ⟨_, rfl⟩

private theorem run_loop_isOk (env : bit_machine.Environment)
    (tys : Slice types.TyEntry) (tl : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (nl : Std.Usize)
    (wb wdb cells : Slice Std.U8) (rf wf : Slice bit_machine.Frame)
    (cs : Slice bit_machine.CallStep) (regs : bit_machine.Regs) (rem : Std.U32) :
    IsOk (bit_machine.run_loop env tys tl nodes roots nl wb wdb cells rf wf cs regs rem) := by
  have hspec : bit_machine.run_loop env tys tl nodes roots nl wb wdb cells rf wf cs regs rem ⦃ fun _ => True ⦄ := by
    unfold bit_machine.run_loop
    apply loop.spec_decr_nat (measure := fun (_, _, _, _, _, r) => r.val) (inv := fun _ => True)
    · rintro ⟨c, rfr, wfr, cst, rg, r⟩ _
      apply WP.exists_imp_spec; unfold bit_machine.run_loop.body
      by_cases hgt : rg.stack_len > 0#u32
      · by_cases hr0 : r = 0#u32
        · simp only [hgt, hr0, ↓reduceIte]; exact ⟨.done _, rfl, trivial⟩
        · have hrp : 1 ≤ r.val := by have : r.val ≠ 0 := fun h => hr0 ((u32_eq_iff _ _).mpr h); omega
          have hsp : 1 ≤ rg.stack_len.val := by have : (0#u32).val < rg.stack_len.val := hgt; change 0 < _ at this; omega
          obtain ⟨r1, hr1, hr1v⟩ := u32_sub_ok (x := r) (y := 1#u32) (by change 1 ≤ r.val; omega)
          change r1.val = r.val - 1 at hr1v
          obtain ⟨i, hi, _⟩ := u32_sub_ok (x := rg.stack_len) (y := 1#u32) (by change 1 ≤ rg.stack_len.val; omega)
          simp only [hgt, hr0, ↓reduceIte, hr1, hi, lift, slice_len_ok, bind_tc_ok]
          by_cases hge : UScalar.cast .Usize i ≥ Slice.len cst
          · simp only [hge, ↓reduceIte]; exact ⟨.done _, rfl, trivial⟩
          · have hlt : (UScalar.cast .Usize i).val < cst.length := by
              have : ¬ ((Slice.len cst).val ≤ (UScalar.cast .Usize i).val) := hge; rw [Slice.len_val] at this; omega
            obtain ⟨res, c1, rf1, wf1, cs1, rg1, hst⟩ :=
              exec_step_total env tys tl nodes roots nl wb wdb c rfr wfr cst
                { rg with stack_len := i } (cst.val[(UScalar.cast .Usize i).val]'hlt)
            simp only [hge, ↓reduceIte, slice_index_usize_ok cst _ hlt, hst, bind_tc_ok, uncurry]
            cases res with
            | Ok _ => exact ⟨.cont (c1, rf1, wf1, cs1, rg1, r1), rfl, trivial, by dsimp only; omega⟩
            | Err _ => exact ⟨.done _, rfl, trivial⟩
      · simp only [hgt, ↓reduceIte]; exact ⟨.done _, rfl, trivial⟩
    · trivial
  obtain ⟨x, hx, _⟩ := WP.spec_imp_exists hspec; exact ⟨x, hx⟩

theorem run_total (env : bit_machine.Environment)
    (tys : Slice types.TyEntry) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (root_idx : Std.U32)
    (witness_bits word_bits cells : Slice Std.U8)
    (rf wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep)
    (max_steps : Std.U32) :
    ∃ res cells' rf' wf' cs',
      bit_machine.run env tys ty_len nodes roots node_len root_idx witness_bits word_bits
          cells rf wf cs max_steps =
        ok (res, cells', rf', wf', cs') := by
  apply isOk_of_res5; unfold bit_machine.run
  iterate 3 (rw [slice_len_ok, bind_tc_ok]; apply isOk_ite_l; intro _)
  rw [show lift (UScalar.cast .Usize root_idx) = ok (UScalar.cast .Usize root_idx) from rfl, bind_tc_ok]
  apply isOk_ite_l; intro _
  bind_res (node_at_total nodes node_len root_idx) as n
  bind_res (ty_width_total tys ty_len n.src_ty) as w
  bind_res (ty_width_total tys ty_len n.tgt_ty) as w1
  bind_opt (isOk_spec (u32_checked_add_spec w w1)) as w2
  rw [slice_len_ok, bind_tc_ok, bits_fit_refines, bind_tc_ok]
  apply isOk_ite_r; intro _
  rw [slice_len_ok, bind_tc_ok]; apply isOk_ite_l; intro hrf
  rw [slice_len_ok, bind_tc_ok]; apply isOk_ite_l; intro hwf
  rw [core.slice.Slice.is_empty, slice_len_ok, bind_tc_ok]
  apply isOk_ite_l; intro hcs
  have h0rf : (0#usize).val < rf.length := by
    have : ¬ ((Slice.len rf).val < (2#usize).val) := hrf
    rw [Slice.len_val] at this; change ¬ (rf.length < 2) at this; change 0 < rf.length; omega
  have h0wf : (0#usize).val < wf.length := by
    have : ¬ ((Slice.len wf).val < (2#usize).val) := hwf
    rw [Slice.len_val] at this; change ¬ (wf.length < 2) at this; change 0 < wf.length; omega
  have h0cs : (0#usize).val < cs.length := by
    have hne : Slice.len cs ≠ 0#usize := fun h => hcs (by rw [h]; decide)
    have : (Slice.len cs).val ≠ 0 := fun h => hne (UScalar.eq_of_val_eq h)
    rw [Slice.len_val] at this; change 0 < cs.length; omega
  rw [slice_update_ok rf 0#usize _ h0rf, bind_tc_ok,
    slice_update_ok wf 0#usize _ h0wf, bind_tc_ok,
    slice_update_ok cs 0#usize _ h0cs, bind_tc_ok]
  apply isOk_bind (run_loop_isOk env tys ty_len nodes roots node_len witness_bits word_bits cells _ _ _ _ max_steps)
  rintro ⟨c1, rf1, wf1, cs1, rg1, _ | _⟩
  · dsimp only [uncurry]
    apply isOk_ite_l; intro _
    apply isOk_ite_l; intro _
    bind_res (top_total wf1 rg1.write_len) as _
    apply isOk_ite_l; intro _; exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem exec_into_total
    (tys : Slice types.TyEntry) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (root_idx : Std.U32) (witness_bits word_bits cells : Slice Std.U8)
    (rf wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep) (max_steps : Std.U32) :
    ∃ res cells' rf' wf' cs',
      bit_machine.exec_into tys ty_len nodes roots node_len root_idx witness_bits word_bits
          cells rf wf cs max_steps = ok (res, cells', rf', wf', cs') :=
  run_total .Core tys ty_len nodes roots node_len root_idx witness_bits word_bits cells rf wf cs max_steps

theorem exec_into_bitcoin_total
    (tys : Slice types.TyEntry) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (root_idx : Std.U32) (witness_bits word_bits cells : Slice Std.U8)
    (rf wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep)
    (max_steps : Std.U32) (bitcoin : jets.bitcoin.BitcoinRun) :
    ∃ res cells' rf' wf' cs',
      bit_machine.exec_into_bitcoin tys ty_len nodes roots node_len root_idx witness_bits word_bits
          cells rf wf cs max_steps bitcoin = ok (res, cells', rf', wf', cs') :=
  run_total (.Bitcoin bitcoin) tys ty_len nodes roots node_len root_idx witness_bits word_bits cells rf wf cs max_steps

theorem exec_into_elements_total
    (tys : Slice types.TyEntry) (ty_len : Std.Usize)
    (nodes : Slice node.Node) (roots : Slice node.NodeRoots) (node_len : Std.Usize)
    (root_idx : Std.U32) (witness_bits word_bits cells : Slice Std.U8)
    (rf wf : Slice bit_machine.Frame) (cs : Slice bit_machine.CallStep)
    (max_steps : Std.U32) (elements : jets.elements.ElementsRun) :
    ∃ res cells' rf' wf' cs',
      bit_machine.exec_into_elements tys ty_len nodes roots node_len root_idx witness_bits word_bits
          cells rf wf cs max_steps elements = ok (res, cells', rf', wf', cs') :=
  run_total (.Elements elements) tys ty_len nodes roots node_len root_idx witness_bits word_bits cells rf wf cs max_steps

/-! ### 6. Primitive instruction refinements against `Simplicity.BitMachine.exec` -/

theorem Internal.frame_with_cursor_self (f : bit_machine.Frame) (h : f._pad = 0#u32) :
    ({ f with cursor := f.cursor, _pad := 0#u32 } : bit_machine.Frame) = f := by
  cases f; simp only at h; subst h; rfl

theorem Internal.frame_with_cursor_comp (f : bit_machine.Frame) (c₁ c₂ : Std.U32) :
    ({ ({ f with cursor := c₁, _pad := 0#u32 } : bit_machine.Frame) with cursor := c₂, _pad := 0#u32 } : bit_machine.Frame) =
      { f with cursor := c₂, _pad := 0#u32 } := rfl

section Instructions
variable {cells : Slice Std.U8} {rf wf : Slice bit_machine.Frame} {regs : bit_machine.Regs}
    {s s' : Simplicity.BitMachine.RunState} (hst : RefinesState cells rf wf regs s)
include hst

-- The write instructions advance the active cursor and preserve all
-- cells outside the written interval.
abbrev Internal.WriteResult (hst : RefinesState cells rf wf regs s)
    (run : RustM (core.result.Result Unit bit_machine.ExecError ×
      Slice Std.U8 × Slice bit_machine.Frame))
    (n : Nat) (after : Simplicity.BitMachine.RunState) : Prop :=
  let w := wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by
    have := hst.write_len_eq; have := hst.write_len_le; omega)
  ∃ (cells' : Slice Std.U8) (idx : Std.Usize) (c : Std.U32),
    idx.val = regs.write_len.val - 1 ∧ c.val = w.cursor.val + n ∧ cells'.length = cells.length ∧
    run = ok (core.result.Result.Ok (), cells', wf.set idx { w with cursor := c, _pad := 0#u32 }) ∧
    RefinesState cells' rf (wf.set idx { w with cursor := c, _pad := 0#u32 }) regs after ∧
    (∀ q, ¬ (w.cursor.val ≤ q ∧ q < w.cursor.val + n) → bitAt cells' q = bitAt cells q)

local macro "active_write " frame:ident pos:ident matchesF:ident top:ident : tactic =>
  `(tactic| (
    have $pos : 1 ≤ regs.write_len.val := by have := hst.write_len_eq; omega
    intro $frame:ident
    have $matchesF : WriteFrameMatches cells $frame s.activeWriteFrame := hst.active_write
    have $top : bit_machine.top wf regs.write_len = ok (core.result.Result.Ok $frame) :=
      top_ok $pos hst.write_len_le))

theorem Internal.write_bit_refines_exec (b : Bool)
    (hexec : Simplicity.BitMachine.exec (.write b) s = .running s') :
    WriteResult hst (bit_machine.write_bit cells wf regs (if b then 1#u8 else 0#u8)) 1 s' := by
  unfold WriteResult
  active_write w hw_pos hw_m htop
  simp only [Simplicity.BitMachine.exec] at hexec; split at hexec
  · rename_i hempty; injection hexec with hs'; subst hs'; unfold bit_machine.write_bit
    obtain ⟨r1, hr1, hr1s⟩ := advance_spec w 1#u32
    rw [if_pos (by have := hw_m.end_eq; change w.cursor.val + 1 ≤ _; omega)] at hr1s
    obtain ⟨c, rfl, hcv⟩ := hr1s; change c.val = w.cursor.val + 1 at hcv
    obtain ⟨r2, c1, hr2, hr2s⟩ := set_bit_refines cells w.cursor (if b then 1#u8 else 0#u8)
    have hcur : w.cursor.val < 8 * cells.length := by
      have hw_e : w.«end».val ≤ regs.cell_top.val := hst.write_end_le (regs.write_len.val - 1) (by omega)
      have := hst.cell_top_le; have := hw_m.end_eq; omega
    rw [if_pos hcur] at hr2s; obtain ⟨rfl, hl1, hbs, hbo⟩ := hr2s
    obtain ⟨idx, hidx, hset⟩ := set_top_ok (frames := wf) { w with cursor := c, _pad := 0#u32 } hw_pos hst.write_len_le
    refine ⟨c1, idx, c, hidx, hcv, hl1,
      by simp [htop, hr1, hr2, with_cursor_eq, hset], ?_, fun q hq => hbo q (by omega)⟩
    have hcm := CellsMatch.singleton c1 w.cursor.val b (by rw [hbs]; cases b <;> rfl)
    simpa only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      List.length_singleton] using
      hst.advance_write [some b] hempty hl1 c idx hidx hcv hcm
        (fun q hq => hbo q (by change ¬ (w.cursor.val ≤ q ∧ q < w.cursor.val + 1) at hq; omega))
  · cases hexec

theorem Internal.skip_refines_exec (n : Std.U32)
    (hexec : Simplicity.BitMachine.exec (.skip n.val) s = .running s') :
    let w := wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by
      have := hst.write_len_eq; have := hst.write_len_le; omega)
    ∃ (idx : Std.Usize) (c : Std.U32),
      idx.val = regs.write_len.val - 1 ∧ c.val = w.cursor.val + n.val ∧
      bit_machine.skip wf regs n =
        ok (core.result.Result.Ok (), wf.set idx { w with cursor := c, _pad := 0#u32 }) ∧
      RefinesState cells rf (wf.set idx { w with cursor := c, _pad := 0#u32 }) regs s' := by
  active_write w hw_pos hw_m htop
  simp only [Simplicity.BitMachine.exec] at hexec; split at hexec
  · rename_i hempty; injection hexec with hs'; subst hs'; unfold bit_machine.skip
    obtain ⟨r1, hr1, hr1s⟩ := advance_spec w n
    rw [if_pos (by have := hw_m.end_eq; omega)] at hr1s; obtain ⟨c, rfl, hcv⟩ := hr1s
    obtain ⟨idx, hidx, hset⟩ := set_top_ok (frames := wf) { w with cursor := c, _pad := 0#u32 } hw_pos hst.write_len_le
    refine ⟨idx, c, hidx, hcv, by simp [htop, hr1, with_cursor_eq, hset], ?_⟩
    simpa only [List.reverse_replicate, List.length_replicate] using
      hst.advance_write (List.replicate n.val none) (by simp [hempty]) rfl c idx hidx
        (by change c.val = w.cursor.val + (List.replicate n.val none).length; simp [hcv])
        (CellsMatch.replicate_none cells w.cursor.val n.val) (fun _ _ => rfl)
  · cases hexec

theorem Internal.copy_refines_exec (n : Std.U32)
    (hexec : Simplicity.BitMachine.exec (.copy n.val) s = .running s') :
    WriteResult hst (bit_machine.copy cells rf wf regs n) n.val s' := by
  unfold WriteResult
  have hr_pos : 1 ≤ regs.read_len.val := by have := hst.read_len_eq; omega
  have hw_pos : 1 ≤ regs.write_len.val := by have := hst.write_len_eq; omega
  intro w; let r := rf.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf.length by have := hst.read_len_le; omega)
  have hr_m : ReadFrameMatches cells r s.activeReadFrame := hst.active_read
  have hw_m : WriteFrameMatches cells w s.activeWriteFrame := hst.active_write
  have htop_r : bit_machine.top rf regs.read_len = ok (core.result.Result.Ok r) := top_ok hr_pos hst.read_len_le
  have htop_w : bit_machine.top wf regs.write_len = ok (core.result.Result.Ok w) := top_ok hw_pos hst.write_len_le
  simp only [Simplicity.BitMachine.exec] at hexec; split at hexec
  · rename_i hcond; rcases hcond with ⟨hrn, hwe⟩; injection hexec with hs'; subst hs'; unfold bit_machine.copy
    obtain ⟨r2, hr2, hr2s⟩ := advance_spec r n; rw [if_pos (by have := hr_m.end_eq; omega)] at hr2s; obtain ⟨_, rfl, _⟩ := hr2s
    obtain ⟨r3, hr3, hr3s⟩ := advance_spec w n; rw [if_pos (by have := hw_m.end_eq; omega)] at hr3s; obtain ⟨c, rfl, hcv⟩ := hr3s
    have hdj : w.cursor.val ≤ r.cursor.val ∨ r.cursor.val + n.val ≤ w.cursor.val := by
      have := hr_m.cursor_eq; have := hw_m.cursor_eq; have := hr_m.end_eq; have := hw_m.end_eq
      have hd : FramesDisjoint r w := hst.rw_disjoint _ _ (by omega) (by omega)
      rcases hd with h | h <;> omega
    obtain ⟨r4, c1, hr4, hr4s⟩ := copy_bits_refines cells r.cursor w.cursor n hdj
    have hbd : r.cursor.val + n.val ≤ 8 * cells.length ∧ w.cursor.val + n.val ≤ 8 * cells.length ∧
        r.cursor.val + n.val ≤ U32.max ∧ w.cursor.val + n.val ≤ U32.max := by
      have hre : r.«end».val ≤ regs.cell_top.val := hst.read_end_le _ (by omega)
      have hwe' : w.«end».val ≤ regs.cell_top.val := hst.write_end_le _ (by omega)
      have := hst.cell_top_le; have := u32_val_le_max r.«end»; have := u32_val_le_max w.«end»
      have := hr_m.end_eq; have := hw_m.end_eq; omega
    rw [if_pos hbd] at hr4s; obtain ⟨rfl, hl1, hcp, hpr⟩ := hr4s
    obtain ⟨idx, hidx, hset⟩ := set_top_ok (frames := wf) { w with cursor := c, _pad := 0#u32 } hw_pos hst.write_len_le
    refine ⟨c1, idx, c, hidx, hcv, hl1,
      by simp [htop_r, htop_w, hr2, hr3, hr4, with_cursor_eq, hset],
      ?_, hpr⟩
    set bits := s.activeReadFrame.nextData.take n.val
    have hbl : bits.length = n.val := by simp [bits, Nat.min_eq_left hrn]
    simpa only [hbl] using hst.advance_write bits (by omega) hl1 c idx hidx (by change c.val = w.cursor.val + bits.length; omega)
      ((hr_m.cells_next.take n.val).copy_range fun k hk => hcp k (by omega)) (by simpa only [hbl] using hpr)
  · cases hexec

theorem Internal.write_buf_refines_exec
    (buf : Slice Std.U8) (off n : Std.U32) (cs : List Simplicity.BitMachine.Cell)
    (hcs_len : cs.length = n.val) (hbuf_len : off.val + n.val ≤ 8 * buf.length)
    (hbuf_u32 : off.val + n.val ≤ U32.max) (hbuf_match : CellsMatch buf off.val cs)
    (hexec : Simplicity.BitMachine.exec (.writeCells cs) s = .running s') :
    WriteResult hst (bit_machine.write_buf cells wf regs buf off n) n.val s' := by
  unfold WriteResult
  active_write w hw_pos hw_m htop
  simp only [Simplicity.BitMachine.exec] at hexec; split at hexec
  · rename_i hwe; injection hexec with hs'; subst hs'; unfold bit_machine.write_buf
    obtain ⟨r1, hr1, hr1s⟩ := advance_spec w n; rw [if_pos (by have := hw_m.end_eq; omega)] at hr1s; obtain ⟨c, rfl, hcv⟩ := hr1s
    obtain ⟨r2, c1, hr2, hr2s⟩ := copy_from_buf_refines cells w.cursor buf off n
    have hbd : off.val + n.val ≤ 8 * buf.length ∧ w.cursor.val + n.val ≤ 8 * cells.length ∧
        off.val + n.val ≤ U32.max ∧ w.cursor.val + n.val ≤ U32.max := by
      have hwe' : w.«end».val ≤ regs.cell_top.val := hst.write_end_le _ (by omega)
      have := hst.cell_top_le; have := u32_val_le_max w.«end»; have := hw_m.end_eq; omega
    rw [if_pos hbd] at hr2s; obtain ⟨rfl, hl1, hcp, hpr⟩ := hr2s
    obtain ⟨idx, hidx, hset⟩ := set_top_ok (frames := wf) { w with cursor := c, _pad := 0#u32 } hw_pos hst.write_len_le
    refine ⟨c1, idx, c, hidx, hcv, hl1,
      by simp [htop, hr1, hr2, with_cursor_eq, hset], ?_, hpr⟩
    exact hst.advance_write cs hwe hl1 c idx hidx (by change c.val = w.cursor.val + cs.length; omega)
      (hbuf_match.copy_range fun k hk => hcp k (by omega)) (by simpa only [hcs_len] using hpr)
  · cases hexec

theorem Internal.fwd_refines_exec (n : Std.U32)
    (hexec : Simplicity.BitMachine.exec (.fwd n.val) s = .running s') :
    let r := rf.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf.length by
      have := hst.read_len_eq; have := hst.read_len_le; omega)
    ∃ (idx : Std.Usize) (c : Std.U32),
      idx.val = regs.read_len.val - 1 ∧ c.val = r.cursor.val + n.val ∧
      bit_machine.fwd rf regs n =
        ok (core.result.Result.Ok (), rf.set idx { r with cursor := c, _pad := 0#u32 }) ∧
      RefinesState cells (rf.set idx { r with cursor := c, _pad := 0#u32 }) wf regs s' := by
  have hr_pos : 1 ≤ regs.read_len.val := by have := hst.read_len_eq; omega
  intro r; have hr_m : ReadFrameMatches cells r s.activeReadFrame := hst.active_read
  have htop : bit_machine.top rf regs.read_len = ok (core.result.Result.Ok r) := top_ok hr_pos hst.read_len_le
  simp only [Simplicity.BitMachine.exec] at hexec; split at hexec
  · rename_i hnext; injection hexec with hs'; subst hs'; unfold bit_machine.fwd
    obtain ⟨r1, hr1, hr1s⟩ := advance_spec r n; rw [if_pos (by have := hr_m.end_eq; omega)] at hr1s; obtain ⟨c, rfl, hcv⟩ := hr1s
    obtain ⟨idx, hidx, hset⟩ := set_top_ok (frames := rf) { r with cursor := c, _pad := 0#u32 } hr_pos hst.read_len_le
    refine ⟨idx, c, hidx, hcv, by simp [htop, hr1, with_cursor_eq, hset], ?_⟩
    exact hst.move_read_cursor _
      (by simp [List.reverse_append, List.append_assoc])
      (by simp [Simplicity.BitMachine.readSize]; omega)
      c idx hidx (by change c.val = r.start.val + _; simp; have := hr_m.cursor_eq; omega)
  · cases hexec

theorem Internal.back_refines_exec (n : Std.U32)
    (hexec : Simplicity.BitMachine.exec (.bwd n.val) s = .running s') :
    let r := rf.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf.length by
      have := hst.read_len_eq; have := hst.read_len_le; omega)
    ∃ (idx : Std.Usize) (c : Std.U32),
      idx.val = regs.read_len.val - 1 ∧ c.val = r.cursor.val - n.val ∧
      bit_machine.back rf regs n =
        ok (core.result.Result.Ok (), rf.set idx { r with cursor := c, _pad := 0#u32 }) ∧
      RefinesState cells (rf.set idx { r with cursor := c, _pad := 0#u32 }) wf regs s' := by
  have hr_pos : 1 ≤ regs.read_len.val := by have := hst.read_len_eq; omega
  intro r; have hr_m : ReadFrameMatches cells r s.activeReadFrame := hst.active_read
  have htop : bit_machine.top rf regs.read_len = ok (core.result.Result.Ok r) := top_ok hr_pos hst.read_len_le
  simp only [Simplicity.BitMachine.exec] at hexec; split at hexec
  · rename_i hprev; injection hexec with hs'; subst hs'; unfold bit_machine.back
    obtain ⟨o, ho, hos⟩ := u32_checked_sub_spec r.cursor n
    rw [if_pos (by have := hr_m.cursor_eq; omega)] at hos; obtain ⟨c, rfl, hcv⟩ := hos
    have hsl : r.start.val ≤ c.val := by have := hr_m.cursor_eq; omega
    obtain ⟨idx, hidx, hset⟩ := set_top_ok (frames := rf) { r with cursor := c, _pad := 0#u32 } hr_pos hst.read_len_le
    refine ⟨idx, c, hidx, hcv, by simp [htop, ho, hsl, with_cursor_eq, hset], ?_⟩
    exact hst.move_read_cursor _
      (by rw [← List.append_assoc, ← List.reverse_append, List.take_append_drop])
      (by simp [Simplicity.BitMachine.readSize]; omega)
      c idx hidx (by change c.val = r.start.val + _; simp; have := hr_m.cursor_eq; omega)
  · cases hexec

theorem Internal.new_frame_refines_exec (n : Std.U32)
    (hcells_cap : Simplicity.BitMachine.runStateCells s + n.val ≤ min (8 * cells.length) U32.max)
    (hframes_cap : Simplicity.BitMachine.runStateFrames s + 1 ≤ min (min rf.length wf.length) U32.max) :
    ∃ (idx : Std.Usize) (e l : Std.U32),
      idx.val = regs.write_len.val ∧ e.val = regs.cell_top.val + n.val ∧ l.val = regs.write_len.val + 1 ∧
      let fNew : bit_machine.Frame := { start := regs.cell_top, cursor := regs.cell_top, «end» := e, _pad := 0#u32 }
      bit_machine.new_frame (Slice.len cells) (Slice.len rf) wf regs n =
        ok (core.result.Result.Ok (), wf.set idx fNew, { regs with cell_top := e, write_len := l }) ∧
      RefinesState cells rf (wf.set idx fNew) { regs with cell_top := e, write_len := l }
        ⟨s.inactiveReadFrames, s.activeReadFrame,
         Simplicity.BitMachine.newWriteFrame n.val,
         s.activeWriteFrame :: s.inactiveWriteFrames⟩ := by
  have hr_pos : 1 ≤ regs.read_len.val := by have := hst.read_len_eq; omega
  have hw_pos : 1 ≤ regs.write_len.val := by have := hst.write_len_eq; omega
  have hfr := hst.frames_eq; unfold bit_machine.new_frame; simp only [slice_len_ok, lift, bind_tc_ok]
  set cap := if Slice.len rf < Slice.len wf then Slice.len rf else Slice.len wf
  have hcap_eq : (if Slice.len rf < Slice.len wf then ok (Slice.len rf) else ok (Slice.len wf)) = ok cap := by
    by_cases h : Slice.len rf < Slice.len wf <;> simp [cap, h]
  have hcap_v : cap.val = min rf.length wf.length := by
    by_cases hlt : Slice.len rf < Slice.len wf
    · have : rf.length < wf.length := by simpa [Slice.len_val] using hlt
      simp only [cap, hlt, ↓reduceIte, Slice.len_val]; omega
    · have : wf.length ≤ rf.length := by
        have h : ¬ ((Slice.len rf).val < (Slice.len wf).val) := hlt; simp only [Slice.len_val] at h; omega
      simp only [cap, hlt, ↓reduceIte, Slice.len_val]; omega
  set idx := UScalar.cast .Usize regs.write_len
  have hwc : idx.val = regs.write_len.val := U32.cast_Usize_val_eq _
  have hrc : (UScalar.cast .Usize regs.read_len).val = regs.read_len.val := U32.cast_Usize_val_eq _
  have h1 : ¬ (idx ≥ cap) := by show ¬ (cap.val ≤ idx.val); omega
  obtain ⟨i2, hi2, hi2v⟩ := usize_sub_ok (x := cap) (y := idx) (by omega)
  have h2 : ¬ (UScalar.cast .Usize regs.read_len ≥ i2) := by show ¬ (i2.val ≤ _); omega
  obtain ⟨o, ho, hos⟩ := u32_checked_add_spec regs.cell_top n
  rw [if_pos (by rw [hst.cell_top_eq]; omega)] at hos; obtain ⟨e, rfl, hev⟩ := hos
  have hfit : e.val ≤ 8 * cells.length := by rw [hev, hst.cell_top_eq]; omega
  obtain ⟨r, hr, hrs⟩ := inc_spec regs.write_len; rw [if_pos (by omega)] at hrs; obtain ⟨l, rfl, hlv⟩ := hrs
  have h3 : ¬ (idx ≥ Slice.len wf) := by show ¬ ((Slice.len wf).val ≤ idx.val); rw [Slice.len_val, hwc]; omega
  let fNew : bit_machine.Frame := { start := regs.cell_top, cursor := regs.cell_top, «end» := e, _pad := 0#u32 }
  refine ⟨idx, e, l, hwc, hev, hlv, ?_, ?_⟩
  · rw [hcap_eq, bind_tc_ok]
    simp only [h1, ↓reduceIte, hi2, bind_tc_ok, h2, ho, bits_fit_refines,
      show decide (e.val ≤ 8 * (Slice.len cells).val) = true by rw [Slice.len_val]; exact decide_eq_true hfit,
      hr, h3, slice_update_ok wf idx fNew (by omega), fNew]
  refine
    { read_len_eq := hst.read_len_eq, write_len_eq := by have := hst.write_len_eq; dsimp only; simp; omega
      read_len_le := hst.read_len_le, write_len_le := by dsimp only; rw [Slice.set_length]; omega
      cell_top_eq := by
        dsimp only; rw [Simplicity.BitMachine.exec_newFrame_cells (n := n.val) (s := s) rfl, ← hst.cell_top_eq]; exact hev
      cell_top_le := hfit, active_read := hst.active_read, inactive_reads := hst.inactive_reads
      active_write := by
        dsimp only; rw [slice_set_get, if_pos (by omega)]
        exact ⟨by simp, by simp [hev], rfl, CellsMatch.nil _ _⟩
      inactive_writes := fun j hj => by
        dsimp only at hj ⊢; rw [slice_set_get, if_neg (by omega)]
        by_cases ht : j = regs.write_len.val - 1
        · subst ht
          simpa only [show l.val - 2 - (regs.write_len.val - 1) = 0 by omega,
            List.getElem_cons_zero] using hst.active_write
        · simpa only [show l.val - 2 - j = (regs.write_len.val - 2 - j) + 1 by omega,
            List.getElem_cons_succ] using hst.inactive_writes j (by omega)
      read_end_le := fun j hj => by dsimp only; exact Nat.le_trans (hst.read_end_le j hj) (by omega)
      write_end_le := fun j hj => by
        dsimp only at hj ⊢; rw [slice_set_get]; split
        · exact Nat.le_refl _
        · exact Nat.le_trans (hst.write_end_le j (by omega)) (by omega)
      read_disjoint := hst.read_disjoint
      write_disjoint := fun i j hi hj hne => by
        dsimp only at hi hj ⊢; rw [slice_set_get, slice_set_get]; split <;> split
        · omega
        · exact Or.inr (hst.write_end_le j (by omega))
        · exact Or.inl (hst.write_end_le i (by omega))
        · exact hst.write_disjoint i j (by omega) (by omega) hne
      rw_disjoint := fun i j hi hj => by
        dsimp only at hi hj ⊢; rw [slice_set_get]; split
        · exact Or.inl (hst.read_end_le i hi)
        · exact hst.rw_disjoint i j hi (by omega) }

theorem Internal.move_frame_refines_exec
    (hrf_cap : regs.read_len.val < rf.length) (hr_u32 : regs.read_len.val + 1 ≤ U32.max)
    (hexec : Simplicity.BitMachine.exec .moveFrame s = .running s') :
    let w := wf.val[regs.write_len.val - 1]'(show regs.write_len.val - 1 < wf.length by
      have := hst.write_len_eq; have := hst.write_len_le; omega)
    ∃ (idx : Std.Usize) (l i1 : Std.U32),
      idx.val = regs.read_len.val ∧ l.val = regs.read_len.val + 1 ∧ i1.val = regs.write_len.val - 1 ∧
      let rNew : bit_machine.Frame := { w with cursor := w.start, _pad := 0#u32 }
      bit_machine.move_frame rf wf regs =
        ok (core.result.Result.Ok (), rf.set idx rNew, { regs with read_len := l, write_len := i1 }) ∧
      RefinesState cells (rf.set idx rNew) wf { regs with read_len := l, write_len := i1 } s' := by
  rcases s with ⟨irf, arf, ⟨wd, we⟩, iwf⟩
  cases we with | succ _ => simp only [Simplicity.BitMachine.exec, reduceCtorEq] at hexec | zero =>
  cases iwf with | nil => simp only [Simplicity.BitMachine.exec, reduceCtorEq] at hexec | cons awf' iwf' =>
  simp only [Simplicity.BitMachine.exec, Simplicity.BitMachine.Outcome.running.injEq] at hexec; subst hexec
  have hr_pos : 1 ≤ regs.read_len.val := by have := hst.read_len_eq; omega
  have hw2 : 2 ≤ regs.write_len.val := by have := hst.write_len_eq; simp at this; omega
  intro w; have hw_m : WriteFrameMatches cells w _ := hst.active_write; unfold bit_machine.move_frame
  have htop : bit_machine.top wf regs.write_len = ok (core.result.Result.Ok w) := top_ok (by omega) hst.write_len_le
  have hnl : ¬ (regs.write_len < 2#u32) := by show ¬ (regs.write_len.val < (2#u32).val); change ¬ (regs.write_len.val < 2); omega
  have hce : w.cursor = w.«end» := (u32_eq_iff _ _).mpr (by have := hw_m.end_eq; dsimp only at this; omega)
  obtain ⟨r1, hr1, hr1s⟩ := inc_spec regs.read_len; rw [if_pos hr_u32] at hr1s; obtain ⟨l, rfl, hlv⟩ := hr1s
  set idx := UScalar.cast .Usize regs.read_len
  have hrc : idx.val = regs.read_len.val := U32.cast_Usize_val_eq _
  have hng : ¬ (idx ≥ Slice.len rf) := by show ¬ ((Slice.len rf).val ≤ idx.val); rw [Slice.len_val, hrc]; omega
  obtain ⟨i1, hi1, hi1v⟩ := u32_sub_ok (x := regs.write_len) (y := 1#u32) (by change 1 ≤ regs.write_len.val; omega)
  change i1.val = regs.write_len.val - 1 at hi1v
  let rNew : bit_machine.Frame := { w with cursor := w.start, _pad := 0#u32 }
  refine ⟨idx, l, i1, hrc, hlv, hi1v,
    by simp only [hnl, ↓reduceIte, htop, bind_tc_ok, hce, bne_self_eq_false, Bool.false_eq_true, hr1,
      lift, slice_len_ok, hng, with_cursor_eq, slice_update_ok rf idx rNew (show idx.val < rf.length by omega), hi1, rNew], ?_⟩
  refine
    { read_len_eq := by dsimp only; have := hst.read_len_eq; dsimp only at this; simp; omega
      write_len_eq := by dsimp only; have := hst.write_len_eq; dsimp only at this; simp at this; omega
      read_len_le := by dsimp only; rw [Slice.set_length]; omega
      write_len_le := by dsimp only; have := hst.write_len_le; omega
      cell_top_eq := by
        dsimp only
        rw [Simplicity.BitMachine.exec_moveFrame_cells (s := ⟨irf, arf, ⟨wd, 0⟩, awf' :: iwf'⟩)
          (s' := ⟨arf :: irf, Simplicity.BitMachine.setFrame wd.reverse, awf', iwf'⟩) (by simp [Simplicity.BitMachine.exec])]
        exact hst.cell_top_eq
      cell_top_le := hst.cell_top_le
      active_read := by
        dsimp only; rw [slice_set_get, if_pos (by omega)]
        exact ⟨by simp, by simp [Simplicity.BitMachine.setFrame]; have := hw_m.cursor_eq; have := hw_m.end_eq; dsimp only at *; omega,
          rfl, by simpa [rNew, Simplicity.BitMachine.setFrame] using hw_m.cells_match⟩
      inactive_reads := fun j hj => by
        dsimp only at hj ⊢; rw [slice_set_get, if_neg (by omega)]
        by_cases ht : j = regs.read_len.val - 1
        · subst ht
          simpa only [show l.val - 2 - (regs.read_len.val - 1) = 0 by omega,
            List.getElem_cons_zero] using hst.active_read
        · simpa only [show l.val - 2 - j = (regs.read_len.val - 2 - j) + 1 by omega,
            List.getElem_cons_succ] using hst.inactive_reads j (by omega)
      active_write := by
        dsimp only
        simpa only [show regs.write_len.val - 2 - (i1.val - 1) = 0 by omega,
          List.getElem_cons_zero] using hst.inactive_writes (i1.val - 1) (by omega)
      inactive_writes := fun j hj => by
        dsimp only at hj ⊢
        simpa only [show regs.write_len.val - 2 - j = (i1.val - 2 - j) + 1 by omega,
          List.getElem_cons_succ] using hst.inactive_writes j (by omega)
      read_end_le := fun j hj => by
        dsimp only at hj ⊢; rw [slice_set_get]; split
        · exact hst.write_end_le (regs.write_len.val - 1) (by omega)
        · exact hst.read_end_le j (by omega)
      write_end_le := fun j hj => by dsimp only at hj ⊢; exact hst.write_end_le j (by omega)
      read_disjoint := fun i j hi hj hne => by
        dsimp only at hi hj ⊢; rw [slice_set_get, slice_set_get]; split <;> split
        · omega
        · exact (hst.rw_disjoint j (regs.write_len.val - 1) (by omega) (by omega)).symm
        · exact hst.rw_disjoint i (regs.write_len.val - 1) (by omega) (by omega)
        · exact hst.read_disjoint i j (by omega) (by omega) hne
      write_disjoint := fun i j hi hj hne => by dsimp only at hi hj ⊢; exact hst.write_disjoint i j (by omega) (by omega) hne
      rw_disjoint := fun i j hi hj => by
        dsimp only at hi hj ⊢; rw [slice_set_get]; split
        · exact hst.write_disjoint (regs.write_len.val - 1) j (by omega) (by omega) (by omega)
        · exact hst.rw_disjoint i j (by omega) (by omega) }

theorem Internal.drop_frame_refines_exec
    (hexec : Simplicity.BitMachine.exec .dropFrame s = .running s')
    (hr_end :
      (rf.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf.length by
        have := hst.read_len_eq; have := hst.read_len_le; omega)).«end» = regs.cell_top)
    (hrem_r : ∀ (j : Nat) (hj : j < regs.read_len.val - 1),
      (rf.val[j]'(show j < rf.length by have := hst.read_len_le; omega)).«end».val ≤
        (rf.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf.length by
          have := hst.read_len_eq; have := hst.read_len_le; omega)).start.val)
    (hrem_w : ∀ (j : Nat) (hj : j < regs.write_len.val),
      (wf.val[j]'(show j < wf.length by have := hst.write_len_le; omega)).«end».val ≤
        (rf.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf.length by
          have := hst.read_len_eq; have := hst.read_len_le; omega)).start.val) :
    let r := rf.val[regs.read_len.val - 1]'(show regs.read_len.val - 1 < rf.length by
      have := hst.read_len_eq; have := hst.read_len_le; omega)
    ∃ i : Std.U32, i.val = regs.read_len.val - 1 ∧
      bit_machine.drop_frame rf regs = ok (core.result.Result.Ok (), { regs with cell_top := r.start, read_len := i }) ∧
      RefinesState cells rf wf { regs with cell_top := r.start, read_len := i } s' := by
  rcases s with ⟨irf, arf, awf, iwf⟩
  cases irf with | nil => simp only [Simplicity.BitMachine.exec, reduceCtorEq] at hexec | cons arf' irf' =>
  simp only [Simplicity.BitMachine.exec, Simplicity.BitMachine.Outcome.running.injEq] at hexec; subst hexec
  have hr2 : 2 ≤ regs.read_len.val := by have := hst.read_len_eq; simp at this; omega
  intro r; have hr_m : ReadFrameMatches cells r _ := hst.active_read; unfold bit_machine.drop_frame
  have htop : bit_machine.top rf regs.read_len = ok (core.result.Result.Ok r) := top_ok (by omega) hst.read_len_le
  have hnl : ¬ (regs.read_len < 2#u32) := by show ¬ (regs.read_len.val < (2#u32).val); change ¬ (regs.read_len.val < 2); omega
  have hre : r.«end» = regs.cell_top := hr_end
  have hrev : r.«end».val = regs.cell_top.val := congrArg UScalar.val hre
  have hnl2 : ¬ (r.start > r.«end») := by show ¬ (r.«end».val < r.start.val); have := hr_m.size_eq; omega
  obtain ⟨i, hi, hiv⟩ := u32_sub_ok (x := regs.read_len) (y := 1#u32) (by change 1 ≤ regs.read_len.val; omega)
  change i.val = regs.read_len.val - 1 at hiv
  refine ⟨i, hiv, ?_, ?_⟩
  · simp only [hnl, ↓reduceIte, htop, bind_tc_ok, hre, bne_self_eq_false, Bool.false_eq_true,
      show ¬ (r.start > regs.cell_top) by rwa [← hre], hi]
  have hc := Simplicity.BitMachine.exec_dropFrame_cells
    (s := ⟨arf' :: irf', arf, awf, iwf⟩) (s' := ⟨irf', arf', awf, iwf⟩) rfl
  dsimp only at hc
  refine
    { read_len_eq := by dsimp only; have := hst.read_len_eq; simp at this; omega
      write_len_eq := hst.write_len_eq
      read_len_le := by dsimp only; have := hst.read_len_le; omega
      write_len_le := hst.write_len_le
      cell_top_eq := by dsimp only; have := hr_m.size_eq; dsimp only at this; have := hst.cell_top_eq; omega
      cell_top_le := by dsimp only; have := hr_m.size_eq; have := hst.cell_top_le; omega
      active_read := by
        dsimp only
        simpa only [show regs.read_len.val - 2 - (i.val - 1) = 0 by omega,
          List.getElem_cons_zero] using hst.inactive_reads (i.val - 1) (by omega)
      inactive_reads := fun j hj => by
        dsimp only at hj ⊢
        simpa only [show regs.read_len.val - 2 - j = (i.val - 2 - j) + 1 by omega,
          List.getElem_cons_succ] using hst.inactive_reads j (by omega)
      active_write := hst.active_write, inactive_writes := hst.inactive_writes
      read_end_le := fun j hj => by dsimp only at hj ⊢; exact hrem_r j (by omega)
      write_end_le := hrem_w
      read_disjoint := fun a b ha hb hne => by dsimp only at ha hb ⊢; exact hst.read_disjoint a b (by omega) (by omega) hne
      write_disjoint := hst.write_disjoint
      rw_disjoint := fun a b ha hb => by dsimp only at ha hb ⊢; exact hst.rw_disjoint a b (by omega) hb }

end Instructions


end SimplicityCore.Verification.BitMachine
