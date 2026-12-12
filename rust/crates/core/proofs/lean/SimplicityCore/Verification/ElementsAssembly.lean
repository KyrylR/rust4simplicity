import SimplicityCore.Verification.ElementsMachine
import SimplicityCore.Verification.InferBuild
import SimplicityCore.Verification.CodecEncode

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common SimplicityCore.Verification.Codec
open SimplicityCore.Verification.Elements SimplicityCore.Verification.BitMachine
open SimplicityCore.Verification.Sha256
open Simplicity (ElementsJet)
open simplicity_core

namespace SimplicityCore.Verification.Infer

set_option maxRecDepth 4096

/-- Check the returned endpoint marks by walking the two catalog types.
This pass reads only the live wire prefix, variables and type entries. -/
def checkElementsArrows (wire : Wire) (count : Nat) (vs : Slice infer.Var)
    (ys : Slice types.TyEntry) : Bool :=
  (List.range count).all fun i =>
    match wire.val[i]? with
    | none => false
    | some n =>
      if n.tag = codec.JET then
        match infer.src (u32 i), infer.tgt (u32 i) with
        | .ok s, .ok t =>
          match infer.get vs s, infer.get vs t with
          | .ok a, .ok b => checkElementsArrow ys n.left a.mark b.mark
          | _, _ => false
        | _, _ => false
      else true

theorem checkElementsArrows_sound {wire count vs ys} (check : checkElementsArrows wire count vs ys) :
    ArrowChecks .elements wire count vs ys := by
  intro i hi hk src tgt a b hs ht ha hb tag
  have h := List.all_eq_true.mp check i (List.mem_range.mpr hk)
  simp only [List.getElem?_eq_getElem hi,tag,↓reduceIte,hs,ht,ha,hb] at h
  exact h

/-- In either mode the decoded live prefix is canonical and replays the
original program byte for byte. Its checked endpoints suffice to recover
the typed arena, compact assignment and resource-bounded execution. -/
theorem assemble_elements_program_into_sound
    {program compact buf : Bytes} {mode : codec.Mode} {wire : Wire} {hidden : Slice Digest}
    {vars : Slice infer.Var} {work map : Slice Std.U32} {tree : Slice infer.Branch}
    {tys : Slice types.TyEntry} {tmrs : Slice Digest} {ns : Slice node.Node} {rs : Slice node.NodeRoots}
    {sizes : infer.Lengths} {wire' hidden' vs ws tr m ys ms ns' rs' buf'}
    (run : infer.assemble_elements_program_into program compact mode wire hidden
      vars work tree map tys tmrs ns rs buf =
      ok (.Ok sizes,wire',hidden',vs,ws,tr,m,ys,ms,ns',rs',buf')) :
    Simplicity.Codec.ValidWireDag (records wire' sizes.wire.val) ElementsJet.count ∧
    (∀ out : Bytes, out.length = program.length → ∃ size scratch,
      codec.encode_profile (liveWire wire' sizes.wire) hidden' program mode .Elements map out =
        ok (.Ok size,scratch,program)) ∧
    (checkElementsArrows wire' sizes.wire.val vs ys →
      AssembledFor .elements (Kinds vars ∧ (tys.length ≤ 2^31 ∨ sizes.types.val ≤ 2^31))
        ys ms sizes.types ns' rs' sizes.nodes buf' program compact ∧
      ∀ elm, ElementsRunWf elm →
        Executes .elements (.Elements elm) ElementsJet.jetSem (runView elm)
          (Array.to_slice jets.catalog.elements.ELEMENTS_JET_COSTS)
          sizes wire' m ys ms ns' rs' buf' program compact) := by
  unfold infer.assemble_elements_program_into at run
  obtain ⟨⟨res,_,_,_⟩,he,run⟩ := bind_success run
  cases res with
  | Err _ => cases run
  | Ok pair =>
    obtain ⟨n,u⟩ := pair
    simp only [lift,bind_tc_ok,Std.uncurry] at run
    obtain ⟨⟨_,_,_,_,_,_,_,_,_,_⟩,hb,run⟩ := bind_success run
    cases run
    obtain ⟨valid,spans⟩ := decode_profile_sound he
    obtain ⟨eq,result⟩ := infer_and_build_arena_sound (cat := .elements) spans rfl hb
    subst n
    refine ⟨valid,?_,fun check => ?_⟩
    · intro out hout
      obtain ⟨size,hs,_⟩ := profile_roundtrip he hout
      exact ⟨size,_,hs⟩
    · obtain ⟨built,mp⟩ := result (checkElementsArrows_sound check)
      exact ⟨built,fun _ h => assembled_exec (elementsJetCompatible h) rfl elementsJetCosts_wf
        built mp valid (canonical_sound (decode_profile_checked he).2).2.2.1⟩

end SimplicityCore.Verification.Infer
