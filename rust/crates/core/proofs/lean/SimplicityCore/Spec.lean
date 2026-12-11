import Lean.Elab.Command
import SimplicityCore.Spec.Ty
import SimplicityCore.Spec.Digest
import SimplicityCore.Spec.Term
import SimplicityCore.Spec.SHA256
import SimplicityCore.Spec.MerkleRoot
import SimplicityCore.Spec.Semantics

-- Elaboration-time import-closure guard: `SimplicityCore.Spec` must remain a pure
-- Lean-core mathematical specification with no dependency on Mathlib or
-- extraction/verification infrastructure, so both Track A (Aeneas, v4.31) and
-- Track B (LNSym binary verification, v4.35+) can import it verbatim.
open Lean Elab Command in
run_cmd do
  for m in (← getEnv).header.moduleNames do
    for bad in [`Mathlib, `Batteries, `Aeneas, `Hax, `CoreModels,
                `SimplicityCore.Extraction, `SimplicityCore.Assumptions,
                `SimplicityCore.Verification] do
      if bad.isPrefixOf m then
        throwError "Spec must not depend on {m}"
