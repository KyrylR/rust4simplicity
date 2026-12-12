/- Type arena preservation through the solver and its two nested traversals. -/
import SimplicityCore.Verification.InferIntern

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common
open SimplicityCore.Verification.Jets
open SimplicityCore.Verification.Codec
open SimplicityCore.Verification.Types
open simplicity_core

namespace SimplicityCore.Verification.Infer

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

open Patricia

variable {tys : Slice types.TyEntry} {tmrs : Slice Digest} {len : Std.Usize}
  {tree : Slice infer.Branch} {root : Std.U32} {vars : Slice infer.Var} {work : Slice Std.U32}

attribute [local step] intern_preserves

@[local step] theorem visit_preserves (h : HasTypes tys tmrs len) (x : Std.U32) :
    infer.visit vars tys tmrs len tree root x
      ⦃ fun (_,_,ys,ms,l,_,_) => HasTypes ys ms l ∧ ys.length = tys.length ⦄ := by
  unfold infer.visit
  wire_steps

@[local step] theorem freeze_loop_preserves (h : HasTypes tys tmrs len) (start sp steps : Std.U32) :
    infer.freeze_loop vars work tys tmrs len tree root start sp steps
      ⦃ fun (_,_,_,ys,ms,l,_,_) => HasTypes ys ms l ∧ ys.length = tys.length ⦄ := by
  unfold infer.freeze_loop
  apply loop.spec_decr_nat (measure := fun (_, _, _, _, _, _, _, _, n) => n.val)
    (inv := fun (_,_,ys,ms,l,_,_,_,_) => HasTypes ys ms l ∧ ys.length = tys.length)
  · rintro ⟨vs,ws,ys,ms,l,tr,rt,k,n⟩ ⟨hw,hcap⟩
    unfold infer.freeze_loop.body
    dsimp only at hw hcap ⊢
    wire_steps
  · exact ⟨h,rfl⟩

@[local step] theorem freeze_preserves (h : HasTypes tys tmrs len) (start : Std.U32) :
    infer.freeze vars work tys tmrs len tree root start
      ⦃ fun (_,_,_,ys,ms,l,_,_) => HasTypes ys ms l ∧ ys.length = tys.length ⦄ := by
  unfold infer.freeze
  wire_steps

@[local step] theorem endpoints_preserve (h : HasTypes tys tmrs len) (endpoints rest : Std.U32) :
    infer.infer_types_for_loop1 vars work tree tys tmrs len root endpoints rest
      ⦃ fun (_,_,_,ys,ms,_,l) => HasTypes ys ms l ∧ ys.length = tys.length ⦄ := by
  unfold infer.infer_types_for_loop1
  apply loop.spec_decr_nat (measure := fun (_,_,_,_,_,_,_,n) => n.val)
    (inv := fun (_,_,_,ys,ms,l,_,_) => HasTypes ys ms l ∧ ys.length = tys.length)
  · rintro ⟨vs,ws,tr,ys,ms,l,rt,n⟩ ⟨hw,hcap⟩
    unfold infer.infer_types_for_loop1.body
    dsimp only at hw hcap ⊢
    wire_steps
  · exact ⟨h,rfl⟩

/-- The solver returns an arena in topological order with exact bit widths
and type Merkle roots. Scratch buffers and the initial type slots are arbitrary. -/
theorem infer_types_refines (profile : codec.Profile) (wire : Slice codec.WireNode) (count : Std.U32) :
    infer.infer_types_for profile wire count vars work tree tys tmrs
      ⦃ fun (res,_,_,_,ys,ms) =>
          match res with
          | .Ok l => HasTypes ys ms l ∧ ys.length = tys.length
          | .Err _ => True ⦄ := by
  have empty : WfTyArena tys tmrs (0#usize).val (fun _ => .unit) :=
    ⟨Nat.zero_le _,Nat.zero_le _,fun i => (Nat.not_lt_zero _ i.isLt).elim⟩
  obtain ⟨res,ys,ms,l,he,hy,_,h⟩ := ty_push_unit_refines _ _ _ _ empty
  unfold infer.infer_types_for
  simp only [he,bind_tc_ok,Std.uncurry]
  cases res with
  | Err _ => wire_steps
  | Ok _ =>
    obtain ⟨_,_,_,_,_,_,hw⟩ := h
    have ht : HasTypes ys ms l := ⟨_,hw⟩
    wire_steps

end SimplicityCore.Verification.Infer
