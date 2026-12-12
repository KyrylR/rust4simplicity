/- Entry point for Track A verification proofs.

Hax creates this file once and never modifies anything under `Verification/`.
Import the terminal verification modules so `lake build` and the kernel audit reach
every verification module with zero orphans. -/
import SimplicityCore.Extraction
import SimplicityCore.Verification.AdmissionFold
import SimplicityCore.Verification.InferIdentity
import SimplicityCore.Verification.NetworkAssembly
import SimplicityCore.Verification.ProjectWitness
import SimplicityCore.Verification.PruneReplay
import SimplicityCore.Verification.PruneWire
import SimplicityCore.Verification.Secp256k1Ecmult
