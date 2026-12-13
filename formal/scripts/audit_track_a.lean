import Lean

/-! Audit Track A (`SimplicityCore`) in data mode by loading oleans with `trustLevel := 0`.
Reject templates, module-system modules, out-of-tree oleans, axioms, opaques, and unsafe constants.
Verify every reachable axiom is in `[propext, Classical.choice, Quot.sound]`, then print `IMPORTED:` lines. -/

open Lean

private def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

/-- Record every constant name occurring in `e` into the visited set and worklist. -/
private def addExpr (e : Expr) (st : NameHashSet × Array Name) : NameHashSet × Array Name :=
  e.foldConsts st fun n (v, w) =>
    if v.contains n then (v, w) else (v.insert n, w.push n)

/-- Record every constant referenced by `info` into the visited set and worklist. -/
private def addConstantDeps (info : ConstantInfo) (init : NameHashSet × Array Name) :
    NameHashSet × Array Name := Id.run do
  let mut st := addExpr info.type init
  match info with
  | .defnInfo v => st := addExpr v.value st
  | .thmInfo v => st := addExpr v.value st
  | .opaqueInfo v => st := addExpr v.value st
  | .inductInfo v =>
    for ctor in v.ctors do
      if !st.1.contains ctor then
        st := (st.1.insert ctor, st.2.push ctor)
  | .recInfo v =>
    for r in v.rules do
      st := addExpr r.rhs st
  | _ => pure ()
  return st

#eval show IO Unit from do
  initSearchPath (← findSysroot)
  let rootDir ← IO.FS.realPath ".lake/build/lib/lean"
  let rootPrefix := rootDir.toString ++ "/"
  let env ← importModules #[{ module := `SimplicityCore }] {}
    (trustLevel := 0) (plugins := #[]) (loadExts := false) (level := .private)

  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    let md := env.header.moduleData[i]!
    if m.toString.endsWith "_Template" then
      throw <| IO.userError s!"template module must not be imported: {m}"
    if (`SimplicityCore).isPrefixOf m then
      if md.isModule then
        throw <| IO.userError s!"SimplicityCore module must not enable module system: {m}"
      let olean ← IO.FS.realPath (← findOLean m)
      unless olean.toString.startsWith rootPrefix do
        throw <| IO.userError s!"out-of-tree olean for {m}: {olean}"

  let mut audited := 0
  let mut vis : NameHashSet := {}
  let mut work : Array Name := #[]
  for (c, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? c | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless (`SimplicityCore).isPrefixOf m do continue

    match info with
    | .axiomInfo _ => throw <| IO.userError s!"{m}: forbidden axiom {c}"
    | .opaqueInfo _ => throw <| IO.userError s!"{m}: forbidden opaque {c}"
    | _ =>
      if info.isUnsafe then
        throw <| IO.userError s!"{m}: forbidden unsafe/partial constant {c}"

    if !vis.contains c then
      vis := vis.insert c
      work := work.push c
    audited := audited + 1

  let mut axioms : NameHashSet := {}
  while !work.isEmpty do
    let n := work.back!
    work := work.pop
    let some info := env.find? n | continue
    if info matches .axiomInfo _ then
      axioms := axioms.insert n
    let (vis', work') := addConstantDeps info (vis, work)
    vis := vis'
    work := work'

  for a in axioms.toList do
    unless allowedAxioms.contains a do
      throw <| IO.userError s!"SimplicityCore depends on forbidden axiom {a}"

  IO.println s!"kernel audit passed: {audited} constants ({vis.size} reachable)"
  for m in env.header.moduleNames do
    let s := m.toString
    if s.startsWith "SimplicityCore." then
      IO.println s!"IMPORTED:{s}"
