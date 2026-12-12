# Run every recipe inside `nix develop`.

set shell := ["bash", "-euo", "pipefail", "-c"]

cargo_args := "--manifest-path rust/Cargo.toml"
lean_dir := "rust/crates/core/proofs/lean"

check:
    cargo fmt {{ cargo_args }} --all -- --check
    cargo build {{ cargo_args }} --workspace --all-targets --all-features --locked
    cargo test {{ cargo_args }} --workspace --all-targets --all-features --locked
    cargo test {{ cargo_args }} --workspace --doc --all-features --locked
    cargo clippy {{ cargo_args }} --workspace --all-targets --all-features --locked -- -D warnings
    RUSTDOCFLAGS="-D warnings" cargo doc {{ cargo_args }} --workspace --all-features --no-deps --locked
    just lean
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

    # 2. Kernel-level audit over every constant reachable from SimplicityCore:
    #    - no axioms or opaque definitions in SimplicityCore.*
    #    - every constant depends only on [propext, Classical.choice, Quot.sound]
    #      (unbypassably rejects sorryAx, native_decide, decide +native, bv_decide, bv_check)
    #    - no *_Template module is imported
    #    - every non-template .lean file under SimplicityCore/ is imported & built
    expected_mods=$(
        find SimplicityCore -name '*.lean' ! -name '*_Template.lean' | sort \
        | sed 's/\.lean$//; s|/|.|g'
    )
    audit_code=$(cat <<'LEAN'
    import SimplicityCore
    open Lean Elab Command in
    run_cmd do
      let env ← getEnv
      let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
      for m in env.header.moduleNames do
        if m.toString.endsWith "_Template" then
          throwError "template module must not be imported: {m}"
      let mut audited := 0
      for (c, info) in env.constants.toList do
        let some idx := env.getModuleIdxFor? c | continue
        let m := env.header.moduleNames[idx.toNat]!
        unless (`SimplicityCore).isPrefixOf m do continue
        if info matches .axiomInfo _ then
          throwError "{m}: forbidden axiom {c}"
        if info matches .opaqueInfo _ then
          throwError "{m}: forbidden opaque {c}"
        for a in ← collectAxioms c do
          unless allowed.contains a do
            throwError "{m}: {c} depends on forbidden axiom {a}"
        audited := audited + 1
      let imported := env.header.moduleNames.map Name.toString
      IO.println s!"kernel audit passed: {audited} constants"
      for m in imported do
        if m.startsWith "SimplicityCore." then
          IO.println s!"IMPORTED:{m}"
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

    # 2b. Inspect the built Spec in a fresh environment, excluding the checker's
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
    open Lean Elab Command in
    run_cmd do
      let specEnv ← Lean.importModules #[{ module := `SimplicityCore.Spec }] {}
      for m in specEnv.header.moduleNames do
        if (`SimplicityCore.Spec).isPrefixOf m then
          IO.println s!"SPEC:{m}"
        else unless (`Init).isPrefixOf m do
          throwError "Spec must not depend on {m}"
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

    # 3. Fast source lint (excludes *_Template.lean which Aeneas may emit with external axioms).
    code() {
        awk '
            FNR == 1 { depth = 0; instr = 0 }
            {
                out = ""; i = 1; n = length($0)
                while (i <= n) {
                    c = substr($0, i, 1); d = substr($0, i, 2)
                    if (depth > 0) {
                        if (d == "/-") { depth++; i += 2 }
                        else if (d == "-/") { depth--; i += 2 }
                        else i++
                    } else if (instr) {
                        out = out c
                        if (c == "\\") { out = out substr($0, i + 1, 1); i += 2 }
                        else { if (c == "\"") instr = 0; i++ }
                    } else if (d == "/-") { depth = 1; i += 2 }
                    else if (d == "--") break
                    else { if (c == "\"") instr = 1; out = out c; i++ }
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
