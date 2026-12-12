-- [simplicity_core]: external function models (intentionally empty).
-- Every extracted definition is modeled directly; this file defines zero
-- handwritten external models or axioms. Hax does not overwrite it on
-- re-extraction (compare with Extraction/FunsExternal_Template.lean).
import Aeneas
import CoreModels
import SimplicityCore.Extraction.Types
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false

/- You can set the `maxHeartbeats` value with the `-max-heartbeats` CLI option -/
set_option maxHeartbeats 1000000

/- You can set the `maxRecDepth` value with the `-max-recdepth` CLI option -/
set_option maxRecDepth 2048
open simplicity_core

