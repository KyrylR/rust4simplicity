# Run every recipe inside `nix develop`.

set shell := ["bash", "-euo", "pipefail", "-c"]

cargo_args := "--manifest-path rust/Cargo.toml"
lean_dir := "rust/crates/core/proofs/lean"
spec_dir := "rust/crates/core/proofs/spec"

check:
    cargo fmt {{ cargo_args }} --all -- --check
    cargo build {{ cargo_args }} --workspace --all-targets --all-features --locked
    cargo test {{ cargo_args }} --workspace --all-targets --all-features --locked
    cargo test {{ cargo_args }} --workspace --doc --all-features --locked
    cargo clippy {{ cargo_args }} --workspace --all-targets --all-features --locked -- -D warnings
    RUSTDOCFLAGS="-D warnings" cargo doc {{ cargo_args }} --workspace --all-features --no-deps --locked
    just lean
    just spec-check
    just verify-hygiene

fix:
    cargo clippy {{ cargo_args }} --workspace --all-targets --all-features --locked --fix --allow-dirty --allow-staged
    cargo fmt {{ cargo_args }} --all

extract:
    #!/usr/bin/env bash
    set -euo pipefail
    cd rust/crates/core
    out=$(hax-lean 2>&1) || { printf '%s\n' "$out" >&2; exit 1; }
    printf '%s\n' "$out"
    if printf '%s\n' "$out" | grep -qE 'warning:.*hax|pins .* while'; then
        echo "error: hax reported pin drift or configuration warning" >&2
        exit 1
    fi

# `cache get` fetches prebuilt Mathlib oleans; it is a no-op once they are present.
lean: extract
    cd {{ lean_dir }} && lake exe cache get && lake build --wfail

# Build and externally kernel-check the standalone zero-dependency Spec package.
spec-check:
    cd {{ spec_dir }} && lake build --wfail && lake env leanchecker SimplicityCore.Spec

# Reject extraction errors, uncompiled orphan files, and anything that weakens the trusted base.
verify-hygiene:
    #!/usr/bin/env bash
    set -euo pipefail
    cd {{ lean_dir }}
    status=0

    # 1. Aeneas colours its log, so strip ANSI escapes before matching.
    while IFS= read -r -d '' log; do
        if sed 's/\x1b\[[0-9;]*m//g' "$log" | grep -F '[Error]'; then
            echo "error: Aeneas reported errors in $log" >&2
            status=1
        fi
    done < <(find . -path ./.lake -prune -o -name aeneas-error.log -print0)

    # 2. Data-mode kernel audit over every constant reachable from SimplicityCore:
    #    - loads compiled oleans with trustLevel=0, plugins=[], loadExts=false (zero target code execution)
    #    - rejects *_Template imports, module-system flags, and out-of-tree olean shadowing
    #    - rejects axioms, opaques, and unsafe/partial declarations in SimplicityCore.*
    #    - walks raw Expr dependencies uncached (unbypassably rejects sorryAx, native_decide,
    #      decide +native, bv_decide, bv_check, and any non-standard axiom outside
    #      [propext, Classical.choice, Quot.sound])
    #    - every non-template .lean file under SimplicityCore/ is imported & built
    expected_mods=$(
        find SimplicityCore -name '*.lean' ! -name '*_Template.lean' | sort \
        | sed 's/\.lean$//; s|/|.|g'
    )
    audit_code=$(cat <<'LEAN'
    import Lean
    open Lean
    #eval show IO Unit from do
      initSearchPath (← findSysroot)
      let rootDir ← IO.FS.realPath ".lake/build/lib/lean"
      let rootPrefix := rootDir.toString ++ "/"
      let env ← importModules #[{ module := `SimplicityCore }] {}
        (trustLevel := 0) (plugins := #[]) (loadExts := false) (level := .private)
      let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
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
        if info matches .axiomInfo _ then
          throw <| IO.userError s!"{m}: forbidden axiom {c}"
        if info matches .opaqueInfo _ then
          throw <| IO.userError s!"{m}: forbidden opaque {c}"
        if info.isUnsafe then
          throw <| IO.userError s!"{m}: forbidden unsafe/partial constant {c}"
        if !vis.contains c then
          vis := vis.insert c
          work := work.push c
        audited := audited + 1
      let mut axioms : NameHashSet := {}
      let addExpr (e : Expr) (st : NameHashSet × Array Name) :=
        e.foldConsts st fun n (v, w) =>
          if v.contains n then (v, w) else (v.insert n, w.push n)
      while !work.isEmpty do
        let n := work.back!
        work := work.pop
        let some info := env.find? n | continue
        if info matches .axiomInfo _ then
          axioms := axioms.insert n
        let mut st := addExpr info.type (vis, work)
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
        vis := st.1; work := st.2
      for a in axioms.toList do
        unless allowed.contains a do
          throw <| IO.userError s!"SimplicityCore depends on forbidden axiom {a}"
      IO.println s!"kernel audit passed: {audited} constants ({vis.size} reachable)"
      for m in env.header.moduleNames do
        let s := m.toString
        if s.startsWith "SimplicityCore." then
          IO.println s!"IMPORTED:{s}"
    LEAN
    )
    if ! audit_out=$(printf '%s\n' "$audit_code" | lake env lean --stdin 2>&1); then
        printf '%s\n' "$audit_out" >&2
        status=1
    else
        printf '%s\n' "$audit_out" | grep -v '^IMPORTED:' || true
        imported_mods=$(printf '%s\n' "$audit_out" | sed -n 's/^IMPORTED://p' | sort)
        orphans=$(comm -23 <(printf '%s\n' "$expected_mods") <(printf '%s\n' "$imported_mods"))
        if [ -n "$orphans" ]; then
            echo "error: unimported orphan Lean modules (not checked by lake build):" >&2
            printf '  %s\n' $orphans >&2
            status=1
        fi
    fi

    # 2b. Inspect the built Spec in a fresh data-mode environment, excluding the checker's
    #     own Lean imports. Every Spec leaf must be reachable from the root.
    if [ ! -d SimplicityCore/Spec ]; then
        echo "error: missing SimplicityCore/Spec" >&2
        status=1
    else
        expected_spec=$(
            find SimplicityCore/Spec -name '*.lean' | sort \
            | sed 's/\.lean$//; s|/|.|g'
        )
        spec_audit=$(cat <<'LEAN'
    import Lean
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
    LEAN
        )
        if ! spec_out=$(printf '%s\n' "$spec_audit" | lake env lean --stdin 2>&1); then
            printf '%s\n' "$spec_out" >&2
            status=1
        else
            imported_spec=$(printf '%s\n' "$spec_out" | sed -n 's/^SPEC://p' | sort)
            escaped_spec=$(comm -23 <(printf '%s\n' "$expected_spec") <(printf '%s\n' "$imported_spec"))
            if [ -n "$escaped_spec" ]; then
                echo "error: Spec modules missing from SimplicityCore.Spec (bypass isolation guard):" >&2
                printf '  %s\n' $escaped_spec >&2
                status=1
            fi
        fi
    fi

    # 2c. Independent external kernel replay (rejects debug.skipKernelTC bypasses).
    if ! lake env leanchecker SimplicityCore; then
        echo "error: leanchecker rejected SimplicityCore" >&2
        status=1
    fi

    # 3. Fast source lint (excludes *_Template.lean which Aeneas may emit with external axioms).
    code() {
        LC_ALL=C awk '
            FNR == 1 { depth = 0; instr = 0; raw = -1 }
            {
                out = ""; i = 1; n = length($0)
                while (i <= n) {
                    c = substr($0, i, 1); d = substr($0, i, 2)
                    if (depth > 0) {
                        if (d == "/-") { depth++; i += 2 }
                        else if (d == "-/") { depth--; i += 2 }
                        else i++
                    } else if (raw >= 0) {
                        out = out c
                        if (c == "\"") {
                            hashes = 0
                            while (i + 1 + hashes <= n && substr($0, i + 1 + hashes, 1) == "#") hashes++
                            if (hashes >= raw) {
                                out = out substr($0, i + 1, raw)
                                i += 1 + raw; raw = -1
                            } else i++
                        } else i++
                    } else if (instr) {
                        out = out c
                        if (c == "\\") { out = out substr($0, i + 1, 1); i += 2 }
                        else { if (c == "\"") instr = 0; i++ }
                    } else if (d == "/-") { depth = 1; i += 2 }
                    else if (d == "--") break
                    else if (c == "r" && (i == 1 || substr($0, i - 1, 1) !~ /[A-Za-z0-9_]/)) {
                        j = i + 1
                        while (j <= n && substr($0, j, 1) == "#") j++
                        if (j <= n && substr($0, j, 1) == "\"") {
                            raw = j - i - 1
                            out = out substr($0, i, j - i + 1)
                            i = j + 1
                        } else { out = out c; i++ }
                    } else { if (c == "\"") instr = 1; out = out c; i++ }
                }
                print FILENAME ":" FNR ": " out
            }' "$@"
    }

    trusted=$(find SimplicityCore/Extraction SimplicityCore/Assumptions -name '*.lean' ! -name '*_Template.lean' | sort)
    if [ -n "$trusted" ] && code $trusted | grep -wE 'sorry|axiom|opaque'; then
        echo "error: Extraction/ or Assumptions/ contains sorry, axiom, or opaque" >&2
        status=1
    fi

    proofs=$(find SimplicityCore.lean SimplicityCore -path SimplicityCore/Extraction -prune -o -name '*.lean' -print | sort)
    if code $proofs | grep -wE 'sorry|admit|native_decide|bv_decide|bv_check|ofReduceBool|axiom'; then
        echo "error: handwritten Lean contains forbidden token" >&2
        status=1
    fi

    exit "$status"
