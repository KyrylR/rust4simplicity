import Lean

/-! Require `SimplicityCore.Spec` to depend only on `Init.*` in data mode. -/

open Lean

#eval show IO Unit from do
  initSearchPath (← findSysroot)
  let specEnv ← importModules #[{ module := `SimplicityCore.Spec }] {}
    (trustLevel := 0) (plugins := #[]) (loadExts := false) (level := .private)

  for m in specEnv.header.moduleNames do
    if (`SimplicityCore.Spec).isPrefixOf m then
      IO.println s!"SPEC:{m}"
    else unless (`Init).isPrefixOf m do
      throw <| IO.userError s!"Spec must not depend on {m}"
