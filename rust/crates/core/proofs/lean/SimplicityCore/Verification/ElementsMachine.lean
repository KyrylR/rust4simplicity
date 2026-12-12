import SimplicityCore.Verification.ElementsExecution
import SimplicityCore.Verification.BitMachine

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common SimplicityCore.Verification.Jets
open SimplicityCore.Verification.Analysis
open SimplicityCore.Verification.Node SimplicityCore.Verification.Elements
open Simplicity (ElementsJet)
open simplicity_core jets.elements

namespace SimplicityCore.Verification.BitMachine

set_option maxRecDepth 4096

theorem elementsJetCompatible {elm : ElementsRun} (h : ElementsRunWf elm) :
    JetCompatible (.Elements elm) ElementsJet.jetSem (runView elm) elementsJetId where
  in_bits j := (elements_widths j).1
  out_bits j := (elements_widths j).2
  exec j := exec_elements_jet_refines h j

/-- The same single-loop simulation covers all combinators and both catalog branches. -/
theorem exec_into_elements_refines_eval {elm : ElementsRun} (h : ElementsRunWf elm)
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) →
      Simplicity.Term ElementsJet (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena ElementsJet.jetRoot elementsJetId
      tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    {witness_bits word_bits : Slice Std.U8}
    (hpay : PayloadsWf tyDenote nodes node_len.val srcIdx tgtIdx denote
      witness_bits word_bits)
    (root_idx : Std.U32) (hroot : root_idx.val < node_len.val)
    (cells : Slice Std.U8) (read_frames write_frames : Slice bit_machine.Frame)
    (call_stack : Slice bit_machine.CallStep) (max_steps : Std.U32)
    (a : (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).Sem)
    (hcells_in : CellsMatch cells 0 (Simplicity.BitMachine.encode a))
    (hcap_cells :
      Simplicity.StaticAnalysis.totalCells (denote ⟨root_idx.val, hroot⟩) ≤
        min (8 * cells.length) U32.max)
    (hcap_frames :
      Simplicity.StaticAnalysis.totalFrames (denote ⟨root_idx.val, hroot⟩) ≤
        min (min read_frames.length write_frames.length) U32.max)
    (hcap_stack :
      maxStack (denote ⟨root_idx.val, hroot⟩) ≤ min call_stack.length U32.max)
    (hfuel : execSteps (denote ⟨root_idx.val, hroot⟩) ≤ max_steps.val) :
    ∃ res cells' rf' wf' cs',
      bit_machine.exec_into_elements tys ty_len nodes roots node_len root_idx witness_bits word_bits
        cells read_frames write_frames call_stack max_steps elm =
        ok (res, cells', rf', wf', cs') ∧
      match Simplicity.eval ElementsJet.jetSem (runView elm) (denote ⟨root_idx.val, hroot⟩) a with
      | some b =>
          ∃ outFrame,
            res = core.result.Result.Ok outFrame ∧
            outFrame.start.val = (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize ∧
            outFrame.cursor.val =
              (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize +
              (tyDenote (tgtIdx ⟨root_idx.val, hroot⟩)).bitSize ∧
            outFrame.«end».val =
              (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize +
              (tyDenote (tgtIdx ⟨root_idx.val, hroot⟩)).bitSize ∧
            outFrame._pad = 0#u32 ∧
            cells'.length = cells.length ∧
            rf'.length = read_frames.length ∧
            wf'.length = write_frames.length ∧
            cs'.length = call_stack.length ∧
            CellsMatch cells' (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize
              (Simplicity.BitMachine.encode b) ∧
            (∀ q, q < (tyDenote (srcIdx ⟨root_idx.val, hroot⟩)).bitSize →
              bitAt cells' q = bitAt cells q)
      | none =>
          res = core.result.Result.Err bit_machine.ExecError.AssertFailed ∨
          res = core.result.Result.Err bit_machine.ExecError.FailNode ∨
          res = core.result.Result.Err bit_machine.ExecError.JetFailed :=
  exec_into_refines_eval (elementsJetCompatible h) hwf hpay root_idx hroot cells read_frames
    write_frames call_stack max_steps a hcells_in hcap_cells hcap_frames hcap_stack hfuel

end SimplicityCore.Verification.BitMachine
