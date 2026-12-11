import Lean.Elab.Command
import SimplicityCore.Spec.Ty
import SimplicityCore.Spec.Digest
import SimplicityCore.Spec.Term
import SimplicityCore.Spec.SHA256

-- Elaboration-time import-closure guard: `SimplicityCore.Spec` must remain a pure
-- mathematical specification with no dependency on extraction/verification
-- infrastructure or a wildcard `Mathlib` import.
open Lean Elab Command in
run_cmd do
  for m in (← getEnv).header.moduleNames do
    if m == `Mathlib then
      throwError "Spec must not import wildcard Mathlib"
    for bad in [`Aeneas, `Hax, `CoreModels, `SimplicityCore.Extraction,
                `SimplicityCore.Assumptions, `SimplicityCore.Verification] do
      if bad.isPrefixOf m then
        throwError "Spec must not depend on {m}"
