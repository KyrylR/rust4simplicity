/- Handwritten proofs about the extracted definitions.

hax creates this file once and never modifies anything under `Verification/`.
Import every refinement here so the kernel audit covers the full proof tree. -/
import SimplicityCore.Extraction
import SimplicityCore.Verification.Sha256
import SimplicityCore.Verification.Merkle
import SimplicityCore.Verification.Types
import SimplicityCore.Verification.Node
import SimplicityCore.Verification.Analysis
import SimplicityCore.Verification.JetsArithmetic
import SimplicityCore.Verification.JetsCells
import SimplicityCore.Verification.JetsWord
import SimplicityCore.Verification.JetsCodec
import SimplicityCore.Verification.JetsWindow
import SimplicityCore.Verification.JetsCtx8
import SimplicityCore.Verification.JetsSecp256k1Arith
import SimplicityCore.Verification.JetsSecp256k1Curve
import SimplicityCore.Verification.Secp256k1Ecmult
import SimplicityCore.Verification.Jets
import SimplicityCore.Verification.JetsBitcoin
import SimplicityCore.Verification.JetsElements
import SimplicityCore.Verification.BitcoinAssembly
import SimplicityCore.Verification.BitMachine
import SimplicityCore.Verification.Codec
import SimplicityCore.Verification.Infer
import SimplicityCore.Verification.CodecEncode
import SimplicityCore.Verification.InferIdentity
import SimplicityCore.Verification.WireSharing
import SimplicityCore.Verification.Admission
import SimplicityCore.Verification.Prune
import SimplicityCore.Verification.AdmissionFold
import SimplicityCore.Verification.TrackedBitMachine
import SimplicityCore.Verification.PruneReplay
import SimplicityCore.Verification.ProjectWitness
import SimplicityCore.Verification.PruneWire
