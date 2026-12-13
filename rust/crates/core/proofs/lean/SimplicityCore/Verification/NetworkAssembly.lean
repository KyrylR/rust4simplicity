import SimplicityCore.Verification.BitcoinExecution
import SimplicityCore.Verification.CodecEncode
import SimplicityCore.Verification.ElementsExecution
import SimplicityCore.Verification.InferBuild

/-! End-to-end assembly and execution soundness for Bitcoin and Elements programs. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common SimplicityCore.Verification.Codec
open SimplicityCore.Verification.Bitcoin SimplicityCore.Verification.Elements
open SimplicityCore.Verification.BitMachine SimplicityCore.Verification.Sha256
open Simplicity (BitcoinJet ElementsJet)
open simplicity_core

namespace SimplicityCore.Verification.Infer

set_option maxRecDepth 4096

private theorem assemble_net_sound {cat : Catalog} {profile : codec.Profile}
    {network : Slice Digest} {program compact buf : Bytes} {mode : codec.Mode}
    {wire : Wire} {hidden : Slice Digest} {vars : Slice infer.Var} {work map : Slice Std.U32}
    {tree : Slice infer.Branch} {tys : Slice types.TyEntry} {tmrs : Slice Digest}
    {ns : Slice node.Node} {rs : Slice node.NodeRoots}
    {sizes : infer.Lengths} {wire' hidden' vs ws tr m ys ms ns' rs' buf'}
    (table : cat.table network)
    (run : (do
      let (res, wire₁, hidden₁, map₁) ← codec.decode_profile program mode profile wire hidden map
      match res with
      | .Ok pair =>
        let (n, _) := pair
        let net ← lift network
        let (r, vs, ws, tr, m, ys, ms, ns', rs', buf') ←
          infer.infer_and_build_arena wire₁ n hidden₁ program compact mode net
            vars work tree map₁ tys tmrs ns rs buf
        ok (r, wire₁, hidden₁, vs, ws, tr, m, ys, ms, ns', rs', buf')
      | .Err e =>
        ok (core.result.Result.Err (infer.InferError.Program e), wire₁, hidden₁, vars, work, tree, map₁,
          tys, tmrs, ns, rs, buf)) =
      ok (core.result.Result.Ok sizes, wire', hidden', vs, ws, tr, m, ys, ms, ns', rs', buf')) :
    Simplicity.Codec.ValidWireDag (records wire' sizes.wire.val) (jetCount profile) ∧
    (∀ out : Bytes, out.length = program.length → ∃ size scratch,
      codec.encode_profile (liveWire wire' sizes.wire) hidden' program mode profile map out =
        ok (.Ok size, scratch, program)) ∧
    AssembledFor cat (Kinds vars ∧ (tys.length ≤ 2^31 ∨ sizes.types.val ≤ 2^31))
      ys ms sizes.types ns' rs' sizes.nodes buf' program compact ∧
    Mapping wire' m ns' sizes.wire.val sizes.nodes.val ∧
    sizes.wire.val ≤ wire'.length := by
  obtain ⟨⟨res, _, _, _⟩, he, run⟩ := bind_success run
  cases res with
  | Err _ => cases run
  | Ok pair =>
    obtain ⟨n, _⟩ := pair
    simp only [lift, bind_tc_ok, Std.uncurry] at run
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, hb, run⟩ := bind_success run
    cases run

    obtain ⟨valid, spans⟩ := decode_profile_sound he
    obtain ⟨eq, built, mapping⟩ := infer_and_build_arena_sound (cat := cat) spans table hb
    subst n
    refine ⟨valid, ?_, built, mapping, (canonical_sound (decode_profile_checked he).2).2.2.1⟩
    intro out hout
    obtain ⟨size, hs, _⟩ := profile_roundtrip he hout
    exact ⟨size, _, hs⟩

/-- In either mode, successful Bitcoin assembly reproduces the canonical program byte for byte.
The typed arena and compact assignments support execution within the computed resource bounds. -/
theorem assemble_bitcoin_program_into_sound
    {program compact buf : Bytes} {mode : codec.Mode} {wire : Wire} {hidden : Slice Digest}
    {vars : Slice infer.Var} {work map : Slice Std.U32} {tree : Slice infer.Branch}
    {tys : Slice types.TyEntry} {tmrs : Slice Digest} {ns : Slice node.Node} {rs : Slice node.NodeRoots}
    {sizes : infer.Lengths} {wire' hidden' vs ws tr m ys ms ns' rs' buf'}
    (run : infer.assemble_bitcoin_program_into program compact mode wire hidden
      vars work tree map tys tmrs ns rs buf =
      ok (.Ok sizes, wire', hidden', vs, ws, tr, m, ys, ms, ns', rs', buf')) :
    Simplicity.Codec.ValidWireDag (records wire' sizes.wire.val) BitcoinJet.count ∧
    (∀ out : Bytes, out.length = program.length → ∃ size scratch,
      codec.encode_profile (liveWire wire' sizes.wire) hidden' program mode .Bitcoin map out =
        ok (.Ok size, scratch, program)) ∧
    AssembledFor .bitcoin (Kinds vars ∧ (tys.length ≤ 2^31 ∨ sizes.types.val ≤ 2^31))
      ys ms sizes.types ns' rs' sizes.nodes buf' program compact ∧
    ∀ btc, BitcoinRunWf btc →
      Executes .bitcoin (.Bitcoin btc) BitcoinJet.jetSem (Bitcoin.runView btc)
        (Array.to_slice jets.catalog.bitcoin.BITCOIN_JET_COSTS)
        sizes wire' m ys ms ns' rs' buf' program compact := by
  unfold infer.assemble_bitcoin_program_into at run
  obtain ⟨valid, replay, built, mapping, bounds⟩ :=
    assemble_net_sound (cat := .bitcoin) (profile := .Bitcoin) (network := bitcoinTable) rfl run
  refine ⟨valid, replay, built, fun _ h => ?_⟩
  exact assembled_exec (bitcoinJetCompatible h) rfl bitcoinJetCosts_wf built mapping valid bounds

/-- In either mode, successful Elements assembly reproduces the canonical program byte for byte.
The typed arena and compact assignments support execution within the computed resource bounds. -/
theorem assemble_elements_program_into_sound
    {program compact buf : Bytes} {mode : codec.Mode} {wire : Wire} {hidden : Slice Digest}
    {vars : Slice infer.Var} {work map : Slice Std.U32} {tree : Slice infer.Branch}
    {tys : Slice types.TyEntry} {tmrs : Slice Digest} {ns : Slice node.Node} {rs : Slice node.NodeRoots}
    {sizes : infer.Lengths} {wire' hidden' vs ws tr m ys ms ns' rs' buf'}
    (run : infer.assemble_elements_program_into program compact mode wire hidden
      vars work tree map tys tmrs ns rs buf =
      ok (.Ok sizes, wire', hidden', vs, ws, tr, m, ys, ms, ns', rs', buf')) :
    Simplicity.Codec.ValidWireDag (records wire' sizes.wire.val) ElementsJet.count ∧
    (∀ out : Bytes, out.length = program.length → ∃ size scratch,
      codec.encode_profile (liveWire wire' sizes.wire) hidden' program mode .Elements map out =
        ok (.Ok size, scratch, program)) ∧
    AssembledFor .elements (Kinds vars ∧ (tys.length ≤ 2^31 ∨ sizes.types.val ≤ 2^31))
      ys ms sizes.types ns' rs' sizes.nodes buf' program compact ∧
    ∀ elm, ElementsRunWf elm →
      Executes .elements (.Elements elm) ElementsJet.jetSem (Elements.runView elm)
        (Array.to_slice jets.catalog.elements.ELEMENTS_JET_COSTS)
        sizes wire' m ys ms ns' rs' buf' program compact := by
  unfold infer.assemble_elements_program_into at run
  obtain ⟨valid, replay, built, mapping, bounds⟩ :=
    assemble_net_sound (cat := .elements) (profile := .Elements) (network := elementsTable) rfl run
  refine ⟨valid, replay, built, fun _ h => ?_⟩
  exact assembled_exec (elementsJetCompatible h) rfl elementsJetCosts_wf built mapping valid bounds

end SimplicityCore.Verification.Infer
