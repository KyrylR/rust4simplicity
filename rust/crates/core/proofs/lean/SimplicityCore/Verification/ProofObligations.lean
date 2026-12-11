/- Handwritten proofs about the extracted definitions.

hax creates this file once and never modifies anything under
`Verification/`. -/
import SimplicityCore.Extraction

open Aeneas Aeneas.Std RustM

namespace simplicity_core

/-- `smoke::add_u32` never fails and computes addition modulo 2³². -/
theorem smoke.add_u32_spec (a b : Std.U32) :
    ∃ c, smoke.add_u32 a b = ok c ∧ c.bv = a.bv + b.bv :=
  ⟨core.num.U32.wrapping_add a b, rfl, by simp⟩

/-- info: 'simplicity_core.smoke.add_u32_spec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms smoke.add_u32_spec

end simplicity_core
