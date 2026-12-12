# Run every recipe inside `nix develop`.

set shell := ["bash", "-euo", "pipefail", "-c"]

cargo_args := "--manifest-path rust/Cargo.toml"
lean_dir := "rust/crates/core/proofs/lean"
spec_dir := "rust/crates/core/proofs/spec"

# Track B: AArch64 binary proofs (`formal/README.md`).
bin_dir := "rust/crates/core/proofs/lean-bin"
bin_target := "aarch64-unknown-none-softfloat"
bin_elf := "rust/target/bin-abi/simplicity-bin-abi.elf"
bin_program := bin_dir / "SimplicityBin/Program/Sha256.lean"
# Once the pin is verified, tell Lake this checkout carries local patches.
bin_local_lnsym := '{"version":"1.3.0","packages":[{"name":"lnsym","type":"path","dir":".lake/packages/lnsym","inherited":false}]}'

# Run Rust checks, Track A proofs, standalone Spec checks, and the hygiene audit.
check:
    just rust-check
    just lean
    just spec-check
    just verify-hygiene

# Check formatting, builds, tests, doctests, Clippy, and rustdoc across the workspace.
rust-check:
    cargo fmt {{ cargo_args }} --all -- --check
    cargo build {{ cargo_args }} --workspace --all-targets --all-features --locked
    cargo test {{ cargo_args }} --workspace --all-targets --all-features --locked
    cargo test {{ cargo_args }} --workspace --doc --all-features --locked
    cargo clippy {{ cargo_args }} --workspace --all-targets --all-features --locked -- -D warnings
    RUSTDOCFLAGS="-D warnings" cargo doc {{ cargo_args }} --workspace --all-features --no-deps --locked

# Apply Clippy fixes and format the Rust workspace.
fix:
    cargo clippy {{ cargo_args }} --workspace --all-targets --all-features --locked --fix --allow-dirty --allow-staged
    cargo fmt {{ cargo_args }} --all

# Regenerate Track A Lean code and reject Hax configuration warnings.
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

# Extract Rust, fetch cached Mathlib oleans, and build Track A with warnings as errors.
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
    if [ -n "$trusted" ] && code $trusted | grep -wE 'sorry|axiom|opaque|debug\.skipKernelTC'; then
        echo "error: Extraction/ or Assumptions/ contains sorry, axiom, opaque, or debug.skipKernelTC" >&2
        status=1
    fi

    proofs=$(find SimplicityCore.lean SimplicityCore -path SimplicityCore/Extraction -prune -o -name '*.lean' -print | sort)
    if code $proofs | grep -wE 'sorry|admit|native_decide|bv_decide|bv_check|ofReduceBool|axiom|debug\.skipKernelTC'; then
        echo "error: handwritten Lean contains forbidden token" >&2
        status=1
    fi

    exit "$status"

# --- Track B --------------------------------------------------------------------------

# Link `rust/crates/bin-abi` into the bare-metal AArch64 ELF for Track B.
bin-build:
    #!/usr/bin/env bash
    set -euo pipefail
    unset CARGO_ENCODED_RUSTFLAGS RUSTC RUSTC_WRAPPER RUSTC_WORKSPACE_WRAPPER
    export RUSTUP_TOOLCHAIN=$(sed -n 's/^channel = "\(.*\)"$/\1/p' rust/rust-toolchain.toml)
    rustup -q target add --toolchain "$RUSTUP_TOOLCHAIN" {{ bin_target }}
    rustup -q component add --toolchain "$RUSTUP_TOOLCHAIN" llvm-tools
    sysroot=$(rustc --print sysroot)
    tools="$sysroot/lib/rustlib/$(rustc -vV | sed -n 's/^host: //p')/bin"

    # `-Z fixed-x18` keeps LLVM off the platform register x18, which some hosts (e.g. macOS)
    # clobber asynchronously. The prebuilt `core` lacks the flag, hence the ABI-mismatch
    # allowance: no `core` code reaches `.text` (`extract_elf.py` requires the `r4s_*`
    # functions and an allowlist of `simplicity_core` functions to tile it, and rejects any
    # word that names x18). A negative branch-merging cost stops LLVM from fusing two
    # conditional branches into `ccmp`, which LNSym does not model. Disabling function
    # merging keeps every export its own code: identical bodies (`r4s_jet_ch_32` and
    # `r4s_sha256_ch`) would otherwise become aliases and move proved functions.
    # Allow 24 scalar stores so clearing the 96-byte Jacobian infinity result stays inline.
    RUSTFLAGS="-C opt-level=2 -Cjump-tables=no -C panic=abort -C codegen-units=1 -C llvm-args=-aarch64-br-merging-base-cost=-1 -C llvm-args=-max-store-memset=24 -Z merge-functions=disabled -Z fixed-x18 -C unsafe-allow-abi-mismatch=fixed-x18 -D warnings" \
        cargo rustc {{ cargo_args }} -p simplicity-bin-abi --release --locked \
        --target {{ bin_target }} --crate-type staticlib

    # Keep exactly the exported forwarders (and what they reach) at the `link.ld` addresses.
    keep=$(grep -oE 'extern "C" fn r4s_[a-z0-9_]+' rust/crates/bin-abi/src/lib.rs | sed 's/.* fn /-u /')
    mkdir -p "$(dirname {{ bin_elf }})"
    # rust-lld finds libLLVM through the sysroot, as rustc arranges when it invokes it.
    DYLD_FALLBACK_LIBRARY_PATH="$sysroot/lib" LD_LIBRARY_PATH="$sysroot/lib" \
        "$tools/rust-lld" -flavor gnu -static -nostdlib --gc-sections --entry=0 \
        -T rust/crates/bin-abi/link.ld $keep -o {{ bin_elf }} \
        rust/target/{{ bin_target }}/release/libsimplicity_bin_abi.a
    undefined=$("$tools/llvm-nm" -u {{ bin_elf }})
    if [ -n "$undefined" ]; then
        printf 'error: undefined symbols in %s:\n%s\n' {{ bin_elf }} "$undefined" >&2
        exit 1
    fi
    "$tools/llvm-nm" -n --defined-only {{ bin_elf }} | grep ' T '

alias bin-gen := bin-extract

# Regenerate the committed Lean program from the linked ELF.
bin-extract: bin-build
    #!/usr/bin/env bash
    set -euo pipefail
    export RUSTUP_TOOLCHAIN=$(sed -n 's/^channel = "\(.*\)"$/\1/p' rust/rust-toolchain.toml)
    tools="$(rustc --print sysroot)/lib/rustlib/$(rustc -vV | sed -n 's/^host: //p')/bin"
    python3 -I {{ bin_dir }}/Tools/extract_elf.py --elf {{ bin_elf }} \
        --objdump "$tools/llvm-objdump" --out {{ bin_program }}

# Fail unless the committed Lean program matches the freshly linked ELF byte for byte.
bin-sync: bin-build
    #!/usr/bin/env bash
    set -euo pipefail
    export RUSTUP_TOOLCHAIN=$(sed -n 's/^channel = "\(.*\)"$/\1/p' rust/rust-toolchain.toml)
    tools="$(rustc --print sysroot)/lib/rustlib/$(rustc -vV | sed -n 's/^host: //p')/bin"
    python3 -I {{ bin_dir }}/Tools/extract_elf.py --elf {{ bin_elf }} \
        --objdump "$tools/llvm-objdump" --out {{ bin_program }} --check

# Reset LNSym to the pinned revision and reapply patches, keeping its Lake build cache.
bin-setup:
    #!/usr/bin/env bash
    set -euo pipefail
    cd {{ bin_dir }}
    pkg=.lake/packages/lnsym
    pinned=$(python3 -I -c 'import json, sys; print(next(p["rev"] for p in json.load(sys.stdin)["packages"] if p["name"] == "lnsym"))' < lake-manifest.json)
    if [ -d "$pkg/.git" ] && [ "$(git -C "$pkg" rev-parse HEAD)" = "$pinned" ]; then
        lake --packages=<(echo '{{ bin_local_lnsym }}') env true
    else
        lake env true
    fi
    if [ "$(git -C "$pkg" rev-parse HEAD)" != "$pinned" ]; then
        echo "error: $pkg is not at the pinned revision $pinned" >&2
        exit 1
    fi
    git -C "$pkg" checkout -q -- .
    git -C "$pkg" clean -fdq -e /.lake
    for p in patches/*.patch; do
        git -C "$pkg" apply --whitespace=nowarn "$PWD/$p"
        echo "applied $p to lnsym@${pinned:0:12}"
    done

# Check ELF sync, build and replay Track B proofs, run audits, and require a clean tree.
bin-check: bin-sync bin-setup
    #!/usr/bin/env bash
    set -euo pipefail
    cd {{ bin_dir }}

    patched_lake() {
        lake --packages=<(echo '{{ bin_local_lnsym }}') "$@"
    }
    patched_lake build --wfail
    # Re-check every SimplicityBin.* and Spec declaration with the kernel from its .olean,
    # independently of the elaborator that produced it (catches skipped kernel checks).
    patched_lake env leanchecker --verbose SimplicityBin SimplicityCore.Spec
    # `Tools.Cosim` only runs in `bin-cosim`, on an AArch64 host; type-check it here.
    patched_lake build --wfail Tools.Audit Tools.Cosim
    # The audit runs on this host. Nix's macOS minimum predates Lean's bundled libraries.
    if [[ "$OSTYPE" == darwin* ]]; then
        MACOSX_DEPLOYMENT_TARGET=$(sw_vers -productVersion)
        export MACOSX_DEPLOYMENT_TARGET
    fi
    patched_lake build --wfail audit
    patched_lake exe audit

    # Kernel-level audit of every constant from SimplicityBin.* and the shared Spec:
    #   - no axioms or opaque definitions
    #   - every constant depends only on [propext, Classical.choice, Quot.sound]
    #     (rejects sorryAx and Lean v4.35's `<decl>._native.bv_decide.ax_*` axioms,
    #     as well as the analogous axioms for native_decide and decide +native)
    #   - every .lean file under SimplicityBin/ is imported, so `lake build` checked it
    expected_mods=$(find SimplicityBin -name '*.lean' | sort | sed 's/\.lean$//; s|/|.|g')
    audit_code=$(cat <<'LEAN'
    import SimplicityBin
    open Lean Elab Command

    -- Read dependencies from the checked expressions, including theorem and opaque bodies.
    private def dependencies (info : ConstantInfo) : Array Name := Id.run do
      let mut deps := info.type.getUsedConstants
      if let some value := info.value? (allowOpaque := true) then
        deps := deps ++ value.getUsedConstants
      match info with
      | .inductInfo i => deps := deps ++ i.all.toArray ++ i.ctors.toArray
      | .ctorInfo c => deps := deps.push c.induct
      | .recInfo r =>
        deps := deps ++ r.all.toArray
        for rule in r.rules do
          deps := (deps.push rule.ctor) ++ rule.rhs.getUsedConstants
      | _ => pure ()
      return deps

    run_cmd do
      let env := (← getEnv).setExporting false
      let kernel := env.toKernelEnv
      let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
      let mut roots := []
      for (c, info) in kernel.constants.toList do
        let some idx := env.getModuleIdxFor? c | continue
        let m := env.header.moduleNames[idx.toNat]!
        unless (`SimplicityBin).isPrefixOf m || (`SimplicityCore.Spec).isPrefixOf m do continue
        if info matches .axiomInfo _ then
          throwError "{m}: forbidden axiom {c}"
        if info matches .opaqueInfo _ then
          throwError "{m}: forbidden opaque {c}"
        roots := c :: roots

      -- Visit each declaration once. Keep reverse edges for the per-theorem reports.
      let mut seen : Std.HashSet Name := {}
      let mut users : Std.HashMap Name (List Name) := {}
      let mut todo := roots
      while let c :: rest := todo do
        todo := rest
        if seen.contains c then continue
        seen := seen.insert c
        let some info := kernel.find? c | throwError "missing declaration {c}"
        if info matches .axiomInfo _ then
          unless allowed.contains c do
            throwError "forbidden reachable axiom {c}"
        for dep in dependencies info do
          users := users.alter dep fun cs => some (c :: cs.getD [])
          todo := dep :: todo

      let mut dependents : Array (Name × Std.HashSet Name) := #[]
      for a in allowed do
        let mut reached : Std.HashSet Name := {}
        todo := [a]
        while let c :: rest := todo do
          todo := rest
          if reached.contains c then continue
          reached := reached.insert c
          todo := users.getD c [] ++ todo
        dependents := dependents.push (a, reached)
      let axioms := allowed.filter seen.contains
      IO.println s!"kernel audit passed: {roots.length} constants, {seen.size} reachable declarations, axioms {axioms} ⊆ {allowed}"
      for c in [``SimplicityBin.SHA256.ch_machine_code_correct,
                ``SimplicityBin.SHA256.maj_machine_code_correct,
                ``SimplicityBin.SHA256.bsig0_machine_code_correct,
                ``SimplicityBin.SHA256.bsig1_machine_code_correct,
                ``SimplicityBin.SHA256.ssig0_machine_code_correct,
                ``SimplicityBin.SHA256.ssig1_machine_code_correct,
                ``SimplicityBin.SHA256.round_machine_code_correct,
                ``SimplicityBin.SHA256.compress_machine_code_correct,
                ``SimplicityBin.SHA256.ch_pre_satisfiable,
                ``SimplicityBin.SHA256.maj_pre_satisfiable,
                ``SimplicityBin.SHA256.bsig0_pre_satisfiable,
                ``SimplicityBin.SHA256.bsig1_pre_satisfiable,
                ``SimplicityBin.SHA256.ssig0_pre_satisfiable,
                ``SimplicityBin.SHA256.ssig1_pre_satisfiable,
                ``SimplicityBin.SHA256.round_pre_satisfiable,
                ``SimplicityBin.SHA256.compress_pre_satisfiable,
                ``SimplicityBin.SHA256.compress_2x32_into_correct,
                ``SimplicityBin.SHA256.compress_half_into_correct,
                ``SimplicityBin.SHA256.r4s_compress_2x32_correct,
                ``SimplicityBin.SHA256.r4s_compress_half_correct,
                ``SimplicityBin.SHA256.r4s_tmr_sum_correct,
                ``SimplicityBin.SHA256.r4s_tmr_prod_correct,
                ``SimplicityBin.SHA256.r4s_cmr_comp_correct,
                ``SimplicityBin.SHA256.r4s_cmr_injl_correct,
                ``SimplicityBin.SHA256.r4s_ihr_finalize_correct,
                ``SimplicityBin.SHA256.r4s_amr_comp_correct,
                ``SimplicityBin.SHA256.r4s_tmr_sum_typeRoot,
                ``SimplicityBin.SHA256.r4s_tmr_prod_typeRoot,
                ``SimplicityBin.SHA256.r4s_cmr_comp_cmr,
                ``SimplicityBin.SHA256.r4s_cmr_injl_cmr,
                ``SimplicityBin.SHA256.r4s_ihr_finalize_ihr,
                ``SimplicityBin.SHA256.r4s_amr_comp_amr,
                ``SimplicityBin.SHA256.r4s_compress_2x32_pre_satisfiable,
                ``SimplicityBin.SHA256.r4s_compress_half_pre_satisfiable,
                ``SimplicityBin.SHA256.r4s_tmr_sum_pre_satisfiable,
                ``SimplicityBin.SHA256.r4s_tmr_prod_pre_satisfiable,
                ``SimplicityBin.SHA256.r4s_cmr_comp_pre_satisfiable,
                ``SimplicityBin.SHA256.r4s_cmr_injl_pre_satisfiable,
                ``SimplicityBin.SHA256.r4s_ihr_finalize_pre_satisfiable,
                ``SimplicityBin.SHA256.r4s_amr_comp_pre_satisfiable,
                ``SimplicityBin.Types.r4s_ty_bit_width_ok,
                ``SimplicityBin.Types.r4s_ty_bit_width_oob,
                ``SimplicityBin.Types.r4s_ty_pad_left_ok,
                ``SimplicityBin.Types.r4s_ty_pad_left_oob,
                ``SimplicityBin.Types.r4s_ty_pad_right_ok,
                ``SimplicityBin.Types.r4s_ty_pad_right_oob,
                ``SimplicityBin.Types.r4s_ty_bit_width_pre_satisfiable,
                ``SimplicityBin.Types.r4s_ty_bit_width_oob_pre_satisfiable,
                ``SimplicityBin.Types.r4s_ty_pad_left_pre_satisfiable,
                ``SimplicityBin.Types.r4s_ty_pad_left_oob_pre_satisfiable,
                ``SimplicityBin.Types.r4s_ty_pad_right_pre_satisfiable,
                ``SimplicityBin.Types.r4s_ty_bit_width_invalid_tag,
                ``SimplicityBin.Types.r4s_ty_pad_left_invalid_tag,
                ``SimplicityBin.Types.r4s_ty_pad_left_not_sum,
                ``SimplicityBin.Types.r4s_ty_pad_left_invalid_child,
                ``SimplicityBin.Types.r4s_ty_pad_right_invalid_tag,
                ``SimplicityBin.Types.r4s_ty_pad_right_not_sum,
                ``SimplicityBin.Types.r4s_ty_pad_right_invalid_child,
                ``SimplicityBin.Types.r4s_ty_bit_width_invalid_tag_pre_satisfiable,
                ``SimplicityBin.Types.r4s_ty_pad_left_invalid_tag_pre_satisfiable,
                ``SimplicityBin.Types.r4s_ty_pad_left_not_sum_pre_satisfiable,
                ``SimplicityBin.Types.r4s_ty_pad_left_invalid_child_pre_satisfiable,
                ``SimplicityBin.Types.r4s_ty_pad_right_invalid_tag_pre_satisfiable,
                ``SimplicityBin.Types.r4s_ty_pad_right_not_sum_pre_satisfiable,
                ``SimplicityBin.Types.r4s_ty_pad_right_invalid_child_pre_satisfiable,
                ``SimplicityBin.Types.r4s_ty_pad_right_oob_pre_satisfiable,
                ``SimplicityBin.CoreJets.r4s_jet_and_32_correct,
                ``SimplicityBin.CoreJets.r4s_jet_or_32_correct,
                ``SimplicityBin.CoreJets.r4s_jet_xor_32_correct,
                ``SimplicityBin.CoreJets.r4s_jet_ch_32_correct,
                ``SimplicityBin.CoreJets.r4s_jet_maj_32_correct,
                ``SimplicityBin.CoreJets.r4s_jet_eq_32_correct,
                ``SimplicityBin.CoreJets.r4s_jet_verify_correct,
                ``SimplicityBin.CoreJets.r4s_jet_add_32_correct,
                ``SimplicityBin.CoreJets.r4s_jet_full_add_32_correct,
                ``SimplicityBin.CoreJets.r4s_jet_sha_256_iv_correct,
                ``SimplicityBin.CoreJets.r4s_jet_sha_256_block_correct,
                ``SimplicityBin.CoreJets.r4s_jet_verify_pre_satisfiable,
                ``SimplicityBin.CoreJets.r4s_jet_add_32_pre_satisfiable,
                ``SimplicityBin.CoreJets.r4s_jet_eq_32_pre_satisfiable,
                ``SimplicityBin.CoreJets.r4s_jet_and_32_pre_satisfiable,
                ``SimplicityBin.CoreJets.r4s_jet_or_32_pre_satisfiable,
                ``SimplicityBin.CoreJets.r4s_jet_xor_32_pre_satisfiable,
                ``SimplicityBin.CoreJets.r4s_jet_full_add_32_pre_satisfiable,
                ``SimplicityBin.CoreJets.r4s_jet_ch_32_pre_satisfiable,
                ``SimplicityBin.CoreJets.r4s_jet_maj_32_pre_satisfiable,
                ``SimplicityBin.CoreJets.r4s_jet_sha_256_iv_pre_satisfiable,
                ``SimplicityBin.CoreJets.r4s_jet_sha_256_block_pre_satisfiable,
                ``SimplicityBin.BitMachinePrims.r4s_get_bit_ok,
                ``SimplicityBin.BitMachinePrims.r4s_get_bit_oob,
                ``SimplicityBin.BitMachinePrims.r4s_set_bit_ok,
                ``SimplicityBin.BitMachinePrims.r4s_set_bit_oob,
                ``SimplicityBin.BitMachinePrims.r4s_is_consensus_cost_valid_correct,
                ``SimplicityBin.BitMachinePrims.r4s_total_frames_ok,
                ``SimplicityBin.BitMachinePrims.r4s_total_frames_overflow,
                ``SimplicityBin.BitMachinePrims.r4s_total_cells_ok,
                ``SimplicityBin.BitMachinePrims.r4s_total_cells_oob,
                ``SimplicityBin.BitMachinePrims.r4s_total_cells_overflow,
                ``SimplicityBin.BitMachinePrims.r4s_total_cells_invalid_type,
                ``SimplicityBin.BitMachinePrims.r4s_get_bit_pre_satisfiable,
                ``SimplicityBin.BitMachinePrims.r4s_set_bit_pre_satisfiable,
                ``SimplicityBin.BitMachinePrims.r4s_get_bit_oob_pre_satisfiable,
                ``SimplicityBin.BitMachinePrims.r4s_set_bit_oob_pre_satisfiable,
                ``SimplicityBin.BitMachinePrims.r4s_is_consensus_cost_valid_pre_satisfiable,
                ``SimplicityBin.BitMachinePrims.r4s_total_frames_pre_satisfiable,
                ``SimplicityBin.BitMachinePrims.r4s_total_frames_overflow_pre_satisfiable,
                ``SimplicityBin.BitMachinePrims.r4s_total_cells_pre_satisfiable,
                ``SimplicityBin.BitMachinePrims.r4s_total_cells_overflow_pre_satisfiable,
                ``SimplicityBin.BitMachinePrims.r4s_total_cells_oob_pre_satisfiable,
                ``SimplicityBin.BitMachinePrims.r4s_total_cells_width_overflow_pre_satisfiable,
                ``SimplicityBin.BitMachinePrims.r4s_total_cells_invalid_type_pre_satisfiable,
                ``SimplicityBin.Secp256k1Arith.WordResult.preserved,
                ``SimplicityBin.Secp256k1Arith.exclusive_pre_satisfiable,
                ``SimplicityBin.Secp256k1Arith.r4s_fe_normalize_correct,
                ``SimplicityBin.Secp256k1Arith.r4s_fe_negate_correct,
                ``SimplicityBin.Secp256k1Arith.r4s_fe_add_correct,
                ``SimplicityBin.Secp256k1Arith.r4s_fe_is_zero_correct,
                ``SimplicityBin.Secp256k1Arith.r4s_fe_is_odd_correct,
                ``SimplicityBin.Secp256k1Arith.r4s_scalar_normalize_correct,
                ``SimplicityBin.Secp256k1Arith.r4s_scalar_negate_correct,
                ``SimplicityBin.Secp256k1Arith.r4s_scalar_add_correct,
                ``SimplicityBin.Secp256k1Arith.r4s_scalar_is_zero_correct,
                ``SimplicityBin.Secp256k1Arith.r4s_fe_normalize_pre_satisfiable,
                ``SimplicityBin.Secp256k1Arith.r4s_fe_negate_pre_satisfiable,
                ``SimplicityBin.Secp256k1Arith.r4s_fe_add_pre_satisfiable,
                ``SimplicityBin.Secp256k1Arith.r4s_fe_is_zero_pre_satisfiable,
                ``SimplicityBin.Secp256k1Arith.r4s_fe_is_odd_pre_satisfiable,
                ``SimplicityBin.Secp256k1Arith.r4s_scalar_normalize_pre_satisfiable,
                ``SimplicityBin.Secp256k1Arith.r4s_scalar_negate_pre_satisfiable,
                ``SimplicityBin.Secp256k1Arith.r4s_scalar_add_pre_satisfiable,
                ``SimplicityBin.Secp256k1Arith.r4s_scalar_is_zero_pre_satisfiable,
                ``SimplicityBin.Secp256k1Mul.r4s_fe_multiply_correct,
                ``SimplicityBin.Secp256k1Mul.r4s_fe_square_correct,
                ``SimplicityBin.Secp256k1Mul.r4s_fe_multiply_pre_satisfiable,
                ``SimplicityBin.Secp256k1Mul.r4s_fe_square_pre_satisfiable,
                ``SimplicityBin.Secp256k1ScalarMul.scalar_multiply_correct,
                ``SimplicityBin.Secp256k1ScalarMul.r4s_fe_multiply_beta_correct,
                ``SimplicityBin.Secp256k1ScalarMul.r4s_scalar_multiply_correct,
                ``SimplicityBin.Secp256k1ScalarMul.r4s_scalar_square_correct,
                ``SimplicityBin.Secp256k1ScalarMul.r4s_scalar_multiply_lambda_correct,
                ``SimplicityBin.Secp256k1ScalarMul.r4s_fe_multiply_beta_pre_satisfiable,
                ``SimplicityBin.Secp256k1ScalarMul.r4s_scalar_multiply_pre_satisfiable,
                ``SimplicityBin.Secp256k1ScalarMul.r4s_scalar_square_pre_satisfiable,
                ``SimplicityBin.Secp256k1ScalarMul.r4s_scalar_multiply_lambda_pre_satisfiable,
                ``SimplicityBin.Secp256k1Rescale.r4s_gej_rescale_correct,
                ``SimplicityBin.Secp256k1Rescale.r4s_gej_rescale_pre_satisfiable,
                ``SimplicityBin.Secp256k1Curve.r4s_gej_is_infinity_correct,
                ``SimplicityBin.Secp256k1Curve.r4s_gej_negate_correct,
                ``SimplicityBin.Secp256k1Curve.r4s_ge_is_on_curve_correct,
                ``SimplicityBin.Secp256k1Curve.r4s_gej_double_correct,
                ``SimplicityBin.Secp256k1Curve.r4s_gej_is_infinity_pre_satisfiable,
                ``SimplicityBin.Secp256k1Curve.r4s_gej_negate_pre_satisfiable,
                ``SimplicityBin.Secp256k1Curve.r4s_ge_is_on_curve_pre_satisfiable,
                ``SimplicityBin.Secp256k1Curve.r4s_gej_double_pre_satisfiable,
                ``SimplicityBin.Secp256k1Add.r4s_gej_add_correct,
                ``SimplicityBin.Secp256k1Add.r4s_gej_add_ge_correct,
                ``SimplicityBin.Secp256k1Add.r4s_gej_equiv_correct,
                ``SimplicityBin.Secp256k1Add.r4s_gej_ge_equiv_correct,
                ``SimplicityBin.Secp256k1Add.r4s_gej_add_pre_satisfiable,
                ``SimplicityBin.Secp256k1Add.r4s_gej_add_ge_pre_satisfiable,
                ``SimplicityBin.Secp256k1Add.r4s_gej_equiv_pre_satisfiable,
                ``SimplicityBin.Secp256k1Add.r4s_gej_ge_equiv_pre_satisfiable,
                ``SimplicityBin.Secp256k1Add.all_branches] do
        unless seen.contains c do
          throwError "missing Track B theorem {c}"
        let used := dependents.filterMap fun (a, cs) => if cs.contains c then some a else none
        IO.println s!"{c}: {used}"
      for m in env.header.moduleNames do
        if (`SimplicityBin).isPrefixOf m then
          IO.println s!"IMPORTED:{m}"
    LEAN
    )
    audit_out=$(printf '%s\n' "$audit_code" | patched_lake env lean --stdin 2>&1) || {
        printf '%s\n' "$audit_out" >&2
        exit 1
    }
    printf '%s\n' "$audit_out" | grep -v '^IMPORTED:'
    imported_mods=$(printf '%s\n' "$audit_out" | sed -n 's/^IMPORTED://p' | sort)
    orphans=$(comm -23 <(printf '%s\n' "$expected_mods") <(printf '%s\n' "$imported_mods"))
    if [ -n "$orphans" ]; then
        echo "error: unimported orphan Lean modules (not checked by lake build):" >&2
        printf '  %s\n' $orphans >&2
        exit 1
    fi
    if [ "$(find Tools -name '*.lean' | sort | tr '\n' ' ')" != "Tools/Audit.lean Tools/Cosim.lean " ]; then
        echo "error: Tools/ may only hold the Lean roots of the audit and cosim executables" >&2
        exit 1
    fi

    # Fast source lint (comments and strings stripped) of every handwritten Lean file.
    lean_files=$(find SimplicityBin.lean SimplicityBin Tools -name '*.lean' | sort)
    if LC_ALL=C awk '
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
                    if (c == "\"") {
                        hashes = 0
                        while (i + 1 + hashes <= n && substr($0, i + 1 + hashes, 1) == "#") hashes++
                        if (hashes >= raw) { i += 1 + raw; raw = -1 } else i++
                    } else i++
                } else if (instr) {
                    if (c == "\\") i += 2
                    else { if (c == "\"") instr = 0; i++ }
                } else if (d == "/-") { depth = 1; i += 2 }
                else if (d == "--") break
                else if (c == "r" && (i == 1 || substr($0, i - 1, 1) !~ /[A-Za-z0-9_]/)) {
                    j = i + 1
                    while (j <= n && substr($0, j, 1) == "#") j++
                    if (j <= n && substr($0, j, 1) == "\"") { raw = j - i - 1; i = j + 1 }
                    else { out = out c; i++ }
                } else { if (c == "\"") instr = 1; else out = out c; i++ }
            }
            print FILENAME ":" FNR ": " out
        }' $lean_files | grep -wE 'sorry|admit|native_decide|bv_decide|bv_check|ofReduceBool|axiom|opaque|implemented_by|extern|debug\.skipKernelTC'; then
        echo "error: Track B Lean contains a forbidden token" >&2
        exit 1
    fi

    cd "$(git rev-parse --show-toplevel)"
    git diff --exit-code
    dirty=$(git status --porcelain --untracked-files=all)
    if [ -n "$dirty" ]; then
        printf 'error: working tree is not clean:\n%s\n' "$dirty" >&2
        exit 1
    fi

# Compare patched LNSym with the host CPU on AArch64.
bin-cosim tests="200": bin-setup
    #!/usr/bin/env bash
    set -euo pipefail
    # LNSym's random tests (`tests` per instruction class), then the directed cases of
    # `Tools/Cosim.lean`.
    case "$(uname -m)" in
        arm64 | aarch64) ;;
        *) echo "error: bin-cosim runs instructions on the host CPU, so it needs an AArch64 host" >&2; exit 1 ;;
    esac
    cd {{ bin_dir }}
    lake build @lnsym/lnsym cosim
    cd .lake/packages/lnsym
    # LNSym's `armsimulate` builds every test with `$CC`, else `gcc`, which on macOS is an xcrun
    # shim that fails under the Nix dev shell's SDK settings; the dev shell's `$CC` works.
    export CC="${CC:-cc}"
    git clean -fdqX Arm/Insts/Cosim/tests
    .lake/build/bin/lnsym --num-tests {{ tests }}
    ../../build/bin/cosim
    git clean -fdqX Arm/Insts/Cosim/tests

# Build the annotated paper and print its PDF path without creating a result symlink.
paper:
    nix build --no-update-lock-file .#paper --no-link --print-out-paths

# Check links and compare two warning-free PDF builds. With no ref, also check the flake output.
[positional-arguments]
paper-check output="" ref="":
    #!/usr/bin/env python3
    import hashlib
    import os
    from pathlib import Path
    import subprocess as sp
    import sys

    output, ref = sys.argv[1:]
    sp.run([sys.executable, "docs/paper/check_links.py"], check=True)

    def pinned(package):
        return Path(sp.check_output([
            "nix", "build", "--no-update-lock-file", "--no-link", "--print-out-paths",
            "--inputs-from", ".", "nixpkgs#" + package,
        ], text=True).strip())

    typst = pinned("typst") / "bin/typst"
    fonts = pinned("julia-mono")
    version = sp.check_output([typst, "--version"], text=True).split()[1]
    font_version = fonts.name.rsplit("-", 1)[1]
    if (version, font_version) != ("0.15.1", "0.63.2"):
        sys.exit(f"unexpected Typst {version} or JuliaMono {font_version}")
    # Inspect Typst's own diagnostics even when the Nix output is cached without a build log.
    command = [typst, "compile", "--root", ".", "--ignore-system-fonts",
               "--creation-timestamp", "0", "--format", "pdf"]
    if ref:
        command += ["--input", "repo-url=https://github.com/KyrylR/rust4simplicity/blob/" + ref]
    os.environ["TYPST_FONT_PATHS"] = str(fonts / "share/fonts/truetype")

    def compile_pdf():
        result = sp.run([*command, "docs/paper/simplicity.typ", "-"], capture_output=True)
        if result.returncode or result.stderr or not result.stdout.startswith(b"%PDF-"):
            sys.stderr.buffer.write(result.stderr)
            sys.exit("Typst failed or emitted diagnostics")
        return result.stdout

    pdf = compile_pdf()
    if pdf != compile_pdf():
        sys.exit("non-deterministic PDF")
    if not ref:
        store = sp.check_output(["just", "paper"], text=True).strip()
        if pdf != Path(store).read_bytes():
            sys.exit("PDF differs from .#paper")
    if output:
        Path(output).write_bytes(pdf)
    print(f"typst={version}\njuliamono={font_version}\npaper_sha256={hashlib.sha256(pdf).hexdigest()}")

# Assemble and verify the tag or dry-run bundle in a new directory, without publishing.
[positional-arguments]
release-artifacts ref output:
    #!/usr/bin/env python3
    import gzip
    import hashlib
    import io
    import json
    import os
    from pathlib import Path
    import re
    import shutil
    import subprocess as sp
    import sys
    import tarfile
    import tempfile
    import tomllib

    def capture(*args):
        return sp.check_output(args, text=True).strip()

    def sha256(path):
        return hashlib.sha256(path.read_bytes()).hexdigest()

    ref, output = sys.argv[1:]
    if not re.fullmatch(r"[a-zA-Z0-9_][a-zA-Z0-9_./+-]*", ref):
        sys.exit("invalid release ref")
    sp.run(["git", "check-ref-format", "refs/tags/" + ref], check=True)
    sp.run(["git", "diff", "--exit-code", "HEAD", "--", "rust", "LICENSES",
            "docs/paper/simplicity.typ", "flake.nix", "flake.lock"], check=True)
    dest = Path(output).absolute()
    dest.mkdir()
    commit = capture("git", "rev-parse", "HEAD")
    nightly = tomllib.loads(Path("rust/rust-toolchain.toml").read_text())["toolchain"]["channel"]
    os.environ["RUSTUP_TOOLCHAIN"] = nightly
    os.environ.pop("CARGO_TARGET_DIR", None)

    paper = capture("just", "--", "paper-check", dest / "simplicity-paper.pdf", ref)
    print(paper, flush=True)
    sync = capture("just", "bin-sync")
    print(sync, flush=True)
    functions = re.search(r"\b(\d+) words in (\d+) functions,", sync)
    if not functions:
        sys.exit("missing bin-sync function count")
    elf = dest / "simplicity-bin-abi-aarch64-none-softfloat.elf"
    shutil.copyfile("{{ bin_elf }}", elf)

    sp.run(["just", "spec-check"], check=True)
    spec = Path("{{ spec_dir }}")
    root = Path("{{ lean_dir }}/SimplicityCore/Spec")
    if json.loads((spec / "lake-manifest.json").read_text())["packages"]:
        sys.exit("the standalone specification has external dependencies")
    paths = [spec / name for name in ("lakefile.toml", "lean-toolchain", "lake-manifest.json")]
    paths.append(root.with_suffix(".lean"))
    tracked = capture("git", "ls-files", "-z", "--", "LICENSES", root / "*.lean")
    paths.extend(map(Path, tracked.rstrip("\0").split("\0")))

    def archive():
        data = io.BytesIO()
        # No filename or timestamp in gzip. TarInfo defaults to uid/gid/mtime 0 and mode 0644.
        with gzip.GzipFile(fileobj=data, mode="wb", filename="", mtime=0, compresslevel=9) as gz:
            with tarfile.open(fileobj=gz, mode="w", format=tarfile.USTAR_FORMAT) as tar:
                for path in sorted(paths, key=str):
                    if not path.is_file() or path.is_symlink():
                        sys.exit(f"expected regular file: {path}")
                    info = tarfile.TarInfo(path.as_posix())
                    info.size = path.stat().st_size
                    with path.open("rb") as source:
                        tar.addfile(info, source)
        return data.getvalue()

    bundle = dest / "simplicity-spec-lean4.tar.gz"
    bundle.write_bytes(archive())
    if bundle.read_bytes() != archive():
        sys.exit("non-deterministic Spec archive")
    with tempfile.TemporaryDirectory() as tmp, tarfile.open(bundle) as tar:
        tar.extractall(tmp, filter="data")
        sp.run(["lake", "build", "--wfail", "SimplicityCore.Spec"], cwd=Path(tmp) / spec, check=True)

    # Cargo verifies both archives using its temporary registry, including an unpublished core.
    cargo_args = ["--manifest-path", "rust/Cargo.toml", "--locked"]
    metadata = json.loads(capture("cargo", "metadata", *cargo_args, "--format-version", "1", "--no-deps"))
    packages = {p["name"]: p for p in metadata["packages"]}
    package = ["cargo", "package", *cargo_args]
    sp.run([*package, "-p", "simplicity-core", "-p", "rust4simplicity"], check=True)
    for name in ("simplicity-core", "rust4simplicity"):
        base = f"{name}-{packages[name]['version']}"
        crate = Path(metadata["target_directory"]) / "package" / (base + ".crate")
        expected = capture(*package, "-p", name, "--list").splitlines()
        with tarfile.open(crate) as tar:
            if sorted(tar.getnames()) != sorted(f"{base}/{file}" for file in expected):
                sys.exit(f"{name} differs from cargo package --list")
            if json.load(tar.extractfile(f"{base}/.cargo_vcs_info.json"))["git"] != {"sha1": commit}:
                sys.exit(f"{name} is not from {commit}")
        shutil.copyfile(crate, dest / crate.name)

    nixpkgs = json.loads(Path("flake.lock").read_text())["nodes"]["nixpkgs"]["locked"]["rev"]
    hax = dict(line.split("=", 1) for line in capture("cargo", "hax", "--version").splitlines() if "=" in line)
    links, pins = paper.split("\n", 1)
    msrv = packages["simplicity-core"]["rust_version"]
    manifest = [
        f"ref={ref}", f"commit={commit}", f"nixpkgs={nixpkgs}", f"rust={nightly}",
        f"msrv={msrv + '.0' if msrv.count('.') == 1 else msrv}", f"hax={hax['version']}",
        f"lean_track_a={Path('{{ lean_dir }}/lean-toolchain').read_text().strip()}",
        f"lean_spec={(spec / 'lean-toolchain').read_text().strip()}",
        f"lean_track_b={Path('{{ bin_dir }}/lean-toolchain').read_text().strip()}",
        pins, f"links={links}", "bin_sync=passed", f"elf_sha256={sha256(elf)}",
        f"elf_function_symbols={functions[2]}", f"elf_instruction_words={functions[1]}",
        "spec_check=passed", "spec_archive_build=passed", "cargo_package=verified",
    ]
    (dest / "verification-manifest.txt").write_text("\n".join(manifest) + "\n")
    sums = "".join(f"{sha256(file)}  {file.name}\n" for file in sorted(dest.iterdir()))
    (dest / "SHA256SUMS.txt").write_text(sums)
    check = ["sha256sum"] if shutil.which("sha256sum") else ["shasum", "-a", "256"]
    sp.run([*check, "-c", "SHA256SUMS.txt"], cwd=dest, check=True)
