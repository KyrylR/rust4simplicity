import SimplicityCore.Spec.Admission
import SimplicityCore.Spec.BitMachine
import SimplicityCore.Spec.Codec
import SimplicityCore.Spec.Digest
import SimplicityCore.Spec.MerkleRoot
import SimplicityCore.Spec.Prune
import SimplicityCore.Spec.SHA256
import SimplicityCore.Spec.Semantics
import SimplicityCore.Spec.StaticAnalysis
import SimplicityCore.Spec.Term
import SimplicityCore.Spec.Translate
import SimplicityCore.Spec.Ty

import SimplicityCore.Spec.Jets.Bitcoin
import SimplicityCore.Spec.Jets.Core
import SimplicityCore.Spec.Jets.Ctx8
import SimplicityCore.Spec.Jets.Elements
import SimplicityCore.Spec.Jets.ElementsTx
import SimplicityCore.Spec.Jets.Secp256k1Arith
import SimplicityCore.Spec.Jets.Secp256k1Curve
import SimplicityCore.Spec.Jets.Tx
import SimplicityCore.Spec.Jets.Window
import SimplicityCore.Spec.Jets.Word

import SimplicityCore.Spec.Paper.Adders
import SimplicityCore.Spec.Paper.Examples
import SimplicityCore.Spec.Paper.TailBounds
import SimplicityCore.Spec.Paper.TailComposition

/-! The standalone Simplicity specification and paper examples depend only on Lean's `Init`. -/
