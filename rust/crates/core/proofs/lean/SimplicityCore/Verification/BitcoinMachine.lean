import SimplicityCore.Verification.BitcoinExecution
import SimplicityCore.Verification.BitMachine

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common SimplicityCore.Verification.Jets
open SimplicityCore.Verification.Analysis
open SimplicityCore.Verification.Node SimplicityCore.Verification.Bitcoin
open Simplicity (BitcoinJet)
open simplicity_core jets.bitcoin

namespace SimplicityCore.Verification.BitMachine

set_option maxRecDepth 4096

theorem bitcoinJetCompatible {btc : BitcoinRun} (h : BitcoinRunWf btc) :
    JetCompatible (.Bitcoin btc) BitcoinJet.jetSem (runView btc) bitcoinJetId where
  in_bits j := (bitcoin_widths j).1
  out_bits j := (bitcoin_widths j).2
  exec j c r w x hr hw hin := by
    simp only [bit_machine.dispatch,exec_bitcoin_jet,lift,core_cutoff,bind_tc_ok]
    by_cases hc : bitcoinJetId j < 368#u32
    · rw [if_pos hc]
      cases j with
      | core op => exact CoreJetCompatible.coreJet.exec op c r w x hr hw hin
      | _ => exact absurd hc (by decide)
    obtain ⟨d,ed,hi,ho⟩ := extension_refines j (Nat.le_of_not_lt hc)
    have he := execute_refines j (Nat.le_of_not_lt hc) d hi h x hr hw hin
    simp only [if_neg hc,ed,bind_tc_ok,slice_len_ok,range_fits_refines,Slice.len_val,hi,ho,
      decide_eq_true hr,decide_eq_true hw,↓reduceIte,BitcoinJet.jetSem]
    cases e : BitcoinJet.eval (runView btc) j x <;> rw [e,JetResult] at he
    · simp only [he,bind_tc_ok,Std.uncurry]
      exact ⟨_,_,rfl,rfl,rfl⟩
    · obtain ⟨buf,eb,hl,hb,hp⟩ := he
      simp only [eb,bind_tc_ok,Std.uncurry]
      exact ⟨_,_,rfl,⟨_,rfl,ho⟩,hl,hb,hp⟩

/-- The same single-loop simulation covers all combinators and both catalog branches. -/
theorem exec_into_bitcoin_refines_eval {btc : BitcoinRun} (h : BitcoinRunWf btc)
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots} {node_len : Std.Usize}
    {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) →
      Simplicity.Term BitcoinJet (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena BitcoinJet.jetRoot bitcoinJetId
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
      bit_machine.exec_into_bitcoin tys ty_len nodes roots node_len root_idx witness_bits word_bits
        cells read_frames write_frames call_stack max_steps btc =
        ok (res, cells', rf', wf', cs') ∧
      match Simplicity.eval BitcoinJet.jetSem (runView btc) (denote ⟨root_idx.val, hroot⟩) a with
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
  exec_into_refines_eval (bitcoinJetCompatible h) hwf hpay root_idx hroot cells read_frames
    write_frames call_stack max_steps a hcells_in hcap_cells hcap_frames hcap_stack hfuel

end SimplicityCore.Verification.BitMachine
