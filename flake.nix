{
  description = "Rust, Hax, Aeneas, and Lean 4 environment for rust4simplicity";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/aff8a0b28396750446e5537a96461bc4facdb287";

  outputs = { nixpkgs, ... }:
    let
      system = "aarch64-darwin";
      pkgs = import nixpkgs { inherit system; };

      toolchain = (builtins.fromTOML (builtins.readFile ./rust/rust-toolchain.toml)).toolchain.channel;

      extractionRoots = [
        "simplicity_core::sha256"
        "simplicity_core::merkle"
        "simplicity_core::types"
        "simplicity_core::node"
        "simplicity_core::analysis"
        "simplicity_core::bit_machine"
        "simplicity_core::jets"
        "simplicity_core::jets::tx"
        "simplicity_core::jets::bitcoin"
        "simplicity_core::jets::elements"
        "simplicity_core::codec"
        "simplicity_core::infer"
        "simplicity_core::admission"
        "simplicity_core::prune"
      ];
      extractionArgs = pkgs.lib.escapeShellArgs (
        pkgs.lib.concatMap (root: [ "--start-from" root ]) extractionRoots
      );

      hax = pkgs.stdenvNoCC.mkDerivation {
        pname = "cargo-hax";
        version = "0.4.2";

        src = pkgs.fetchurl {
          url = "https://github.com/cryspen/hax/releases/download/cargo-hax-v0.4.2/cargo-hax-aarch64-apple-darwin.tar.zst";
          hash = "sha256-9fsc22cnMQzA1qqTzqob3e37+dWXlDjZVRMKvVICCvQ=";
        };

        nativeBuildInputs = [ pkgs.zstd ];

        unpackPhase = ''tar --zstd -xf "$src"'';
        installPhase = ''install -Dm755 cargo-hax "$out/bin/cargo-hax"'';
      };

      extract = pkgs.writeShellApplication {
        name = "hax-lean";
        runtimeInputs = [ pkgs.rustup pkgs.coreutils ];

        text = ''
          cache_root="''${XDG_CACHE_HOME:-$HOME/.cache}/hax/sysroots"
          export MIRI_SYSROOT="$cache_root/${toolchain}-${system}"
          unset HAX_AENEAS_BINARY HAX_CHARON_BINARY RUSTC RUSTC_WRAPPER RUSTC_WORKSPACE_WRAPPER
          rustup run ${toolchain} cargo miri setup
          extraction_args=${pkgs.lib.escapeShellArg extractionArgs}
          exec ${hax}/bin/cargo-hax hax into lean \
            --charon-args="--sysroot '$MIRI_SYSROOT' $extraction_args" \
            --aeneas-args="-abort-on-error" "$@"
        '';
      };
    in {
      packages.${system}.paper = pkgs.runCommand "simplicity.pdf" {
        src = pkgs.lib.fileset.toSource {
          root = ./.;
          fileset = pkgs.lib.fileset.unions [
            ./docs/paper/simplicity.typ
            ./rust/crates/core/proofs/lean/SimplicityCore/Spec/Ty.lean
            ./rust/crates/core/proofs/lean/SimplicityCore/Spec/Term.lean
          ];
        };
        TYPST_FONT_PATHS = "${pkgs.julia-mono}/share/fonts/truetype";
      } ''
        cd "$src"
        ${pkgs.typst}/bin/typst compile --root . --ignore-system-fonts \
          --creation-timestamp 0 docs/paper/simplicity.typ "$out"
      '';

      devShells.${system}.default = pkgs.mkShell {
        packages = [ extract hax pkgs.rustup pkgs.elan pkgs.just pkgs.git pkgs.python3 ];

        shellHook = ''
          unset HAX_AENEAS_BINARY HAX_CHARON_BINARY RUSTC RUSTC_WRAPPER RUSTC_WORKSPACE_WRAPPER
          export RUSTUP_TOOLCHAIN=${toolchain}
          rustup toolchain install ${toolchain} --profile minimal --component rust-src,miri,rustfmt,clippy
        '';
      };
    };
}
