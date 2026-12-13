# Run every recipe inside `nix develop`.

set shell := ["bash", "-euo", "pipefail", "-c"]

cargo_args := "--manifest-path rust/Cargo.toml"
lean_dir := "rust/crates/core/proofs/lean"
spec_dir := "rust/crates/core/proofs/spec"
scripts_dir := justfile_directory() / "formal/scripts"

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
    scripts="{{ scripts_dir }}"
    test -f "$scripts/lint_lean.awk"
    cd {{ lean_dir }}
    status=0

    # 1. Aeneas colours its log, so strip ANSI escapes before matching.
    while IFS= read -r -d '' log; do
        if sed 's/\x1b\[[0-9;]*m//g' "$log" | grep -F '[Error]'; then
            echo "error: Aeneas reported errors in $log" >&2
            status=1
        fi
    done < <(find . -path ./.lake -prune -o -name aeneas-error.log -print0)

    # 2. Data-mode kernel audits (Track A reachability + standalone Spec isolation)
    #    and orphan-module coverage checks.
    run_audit() {
        local script=$1 prefix=$2 label=$3 expected=$4 out imported orphans
        if ! out=$(lake env lean "$scripts/$script" 2>&1); then
            printf '%s\n' "$out" >&2
            status=1
        else
            printf '%s\n' "$out" | grep -v "^${prefix}:" || true
            imported=$(printf '%s\n' "$out" | sed -n "s/^${prefix}://p" | sort)
            orphans=$(comm -23 <(printf '%s\n' "$expected") <(printf '%s\n' "$imported"))
            if [ -n "$orphans" ]; then
                echo "error: $label:" >&2
                printf '  %s\n' $orphans >&2
                status=1
            fi
        fi
    }

    expected_mods=$(find SimplicityCore -name '*.lean' ! -name '*_Template.lean' | sort | sed 's/\.lean$//; s|/|.|g')
    run_audit audit_track_a.lean IMPORTED "unimported orphan Lean modules (not checked by lake build)" "$expected_mods"

    if [ ! -d SimplicityCore/Spec ]; then
        echo "error: missing SimplicityCore/Spec" >&2
        status=1
    else
        expected_spec=$(find SimplicityCore/Spec -name '*.lean' | sort | sed 's/\.lean$//; s|/|.|g')
        run_audit audit_spec_isolation.lean SPEC "Spec modules missing from SimplicityCore.Spec (bypass isolation guard)" "$expected_spec"
    fi

    # 2c. Independent external kernel replay (rejects debug.skipKernelTC bypasses).
    if ! lake env leanchecker SimplicityCore; then
        echo "error: leanchecker rejected SimplicityCore" >&2
        status=1
    fi

    # 3. Fast source lint (excludes *_Template.lean which Aeneas may emit with external axioms).
    trusted=$(find SimplicityCore/Extraction SimplicityCore/Assumptions -name '*.lean' ! -name '*_Template.lean' | sort)
    if [ -n "$trusted" ] && LC_ALL=C awk -f "$scripts/lint_lean.awk" $trusted | grep -wE 'sorry|axiom|opaque|debug\.skipKernelTC'; then
        echo "error: Extraction/ or Assumptions/ contains sorry, axiom, opaque, or debug.skipKernelTC" >&2
        status=1
    fi

    proofs=$(find SimplicityCore.lean SimplicityCore -path SimplicityCore/Extraction -prune -o -name '*.lean' -print | sort)
    if LC_ALL=C awk -f "$scripts/lint_lean.awk" $proofs | grep -wE 'sorry|admit|native_decide|bv_decide|bv_check|ofReduceBool|axiom|debug\.skipKernelTC'; then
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
    scripts="{{ scripts_dir }}"
    test -f "$scripts/lint_lean.awk"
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

    # Kernel-level audit over SimplicityBin.* and SimplicityCore.Spec.*, plus orphan check.
    expected_mods=$(find SimplicityBin -name '*.lean' | sort | sed 's/\.lean$//; s|/|.|g')
    audit_out=$(patched_lake env lean "$scripts/audit_track_b.lean" 2>&1) || {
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
    if LC_ALL=C awk -v strip_strings=1 -f "$scripts/lint_lean.awk" $lean_files | grep -wE 'sorry|admit|native_decide|bv_decide|bv_check|ofReduceBool|axiom|opaque|implemented_by|extern|debug\.skipKernelTC'; then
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
    python3 -I "{{ scripts_dir }}/paper_check.py" "$1" "$2"

# Assemble and verify the tag or dry-run bundle in a new directory, without publishing.
[positional-arguments]
release-artifacts ref output:
    python3 -I "{{ scripts_dir }}/release_artifacts.py" \
        --lean-dir {{ lean_dir }} --spec-dir {{ spec_dir }} \
        --bin-dir {{ bin_dir }} --bin-elf {{ bin_elf }} \
        -- "$1" "$2"
