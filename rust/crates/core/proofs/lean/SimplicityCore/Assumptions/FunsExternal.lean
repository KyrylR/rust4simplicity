import Aeneas
import CoreModels

import SimplicityCore.Extraction.Types

/-! The extraction covers every external function, so this module needs no handwritten definitions.
Hax preserves this file across extractions. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
open simplicity_core

set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
