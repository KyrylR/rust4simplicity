import Lean.Elab.Command
import SimplicityCore.Spec.Ty
import SimplicityCore.Spec.Digest
import SimplicityCore.Spec.Term
import SimplicityCore.Spec.SHA256
import SimplicityCore.Spec.MerkleRoot
import SimplicityCore.Spec.Semantics
import SimplicityCore.Spec.BitMachine
import SimplicityCore.Spec.Translate
import SimplicityCore.Spec.StaticAnalysis
import SimplicityCore.Spec.Jets.Word
import SimplicityCore.Spec.Jets.Window
import SimplicityCore.Spec.Jets.Ctx8
import SimplicityCore.Spec.Jets.Secp256k1Arith
import SimplicityCore.Spec.Jets.Secp256k1Curve
import SimplicityCore.Spec.Jets.Core
import SimplicityCore.Spec.Jets.Tx
import SimplicityCore.Spec.Jets.Bitcoin
import SimplicityCore.Spec.Jets.Elements
import SimplicityCore.Spec.Codec
import SimplicityCore.Spec.Admission
import SimplicityCore.Spec.Prune

-- Elaboration-time import-closure guard: `SimplicityCore.Spec` must remain a pure
-- Lean-core mathematical specification with no dependency on Mathlib or
-- extraction/verification infrastructure, so both Track A (Aeneas, v4.31) and
-- Track B (LNSym binary verification, v4.35+) can import it verbatim.
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [`Init, `Lean, `Std, `SimplicityCore.Spec]
  for m in (← getEnv).header.moduleNames do
    if !(allowed.any (fun p => p.isPrefixOf m)) then
      throwError "Spec must not depend on {m}"
