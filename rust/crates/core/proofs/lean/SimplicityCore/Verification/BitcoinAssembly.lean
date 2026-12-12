import SimplicityCore.Verification.BitcoinMachine
import SimplicityCore.Verification.InferBuild
import SimplicityCore.Verification.CodecEncode

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common SimplicityCore.Verification.Codec
open SimplicityCore.Verification.Bitcoin SimplicityCore.Verification.BitMachine
open SimplicityCore.Verification.Sha256
open Simplicity (BitcoinJet)
open simplicity_core

namespace SimplicityCore.Verification.Infer

set_option maxRecDepth 4096

/-- In either mode successful assembly gives canonical, byte-exact replay,
a typed arena, compact assignment and resource-bounded execution. -/
theorem assemble_bitcoin_program_into_sound
    {program compact buf : Bytes} {mode : codec.Mode} {wire : Wire} {hidden : Slice Digest}
    {vars : Slice infer.Var} {work map : Slice Std.U32} {tree : Slice infer.Branch}
    {tys : Slice types.TyEntry} {tmrs : Slice Digest} {ns : Slice node.Node} {rs : Slice node.NodeRoots}
    {sizes : infer.Lengths} {wire' hidden' vs ws tr m ys ms ns' rs' buf'}
    (run : infer.assemble_bitcoin_program_into program compact mode wire hidden
      vars work tree map tys tmrs ns rs buf =
      ok (.Ok sizes,wire',hidden',vs,ws,tr,m,ys,ms,ns',rs',buf')) :
    Simplicity.Codec.ValidWireDag (records wire' sizes.wire.val) BitcoinJet.count ∧
    (∀ out : Bytes, out.length = program.length → ∃ size scratch,
      codec.encode_profile (liveWire wire' sizes.wire) hidden' program mode .Bitcoin map out =
        ok (.Ok size,scratch,program)) ∧
    AssembledFor .bitcoin (Kinds vars ∧ (tys.length ≤ 2^31 ∨ sizes.types.val ≤ 2^31))
        ys ms sizes.types ns' rs' sizes.nodes buf' program compact ∧
      ∀ btc, BitcoinRunWf btc →
        Executes .bitcoin (.Bitcoin btc) BitcoinJet.jetSem (runView btc)
          (Array.to_slice jets.catalog.bitcoin.BITCOIN_JET_COSTS)
          sizes wire' m ys ms ns' rs' buf' program compact := by
  unfold infer.assemble_bitcoin_program_into at run
  obtain ⟨⟨res,_,_,_⟩,he,run⟩ := bind_success run
  cases res with
  | Err _ => cases run
  | Ok pair =>
    obtain ⟨n,u⟩ := pair
    simp only [lift,bind_tc_ok,Std.uncurry] at run
    obtain ⟨⟨_,_,_,_,_,_,_,_,_,_⟩,hb,run⟩ := bind_success run
    cases run
    obtain ⟨valid,spans⟩ := decode_profile_sound he
    obtain ⟨eq,result⟩ := infer_and_build_arena_sound (cat := .bitcoin) spans rfl hb
    subst n
    refine ⟨valid,?_,?_⟩
    · intro out hout
      obtain ⟨size,hs,_⟩ := profile_roundtrip he hout
      exact ⟨size,_,hs⟩
    · obtain ⟨built,mp⟩ := result
      exact ⟨built,fun _ h => assembled_exec (bitcoinJetCompatible h) rfl bitcoinJetCosts_wf
        built mp valid (canonical_sound (decode_profile_checked he).2).2.2.1⟩

end SimplicityCore.Verification.Infer
