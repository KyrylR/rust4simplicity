#!/usr/bin/env python3
"""Assemble and verify the tag or dry-run release bundle in a new directory."""

from __future__ import annotations

import argparse
import gzip
import hashlib
import io
import json
import os
import re
import shutil
import subprocess as sp
import sys
import tarfile
import tempfile
import tomllib
from pathlib import Path

REF_RE = re.compile(r"[a-zA-Z0-9_][a-zA-Z0-9_./+-]*")
CLEAN_PATHS = ("rust", "LICENSES", "docs/paper/simplicity.typ", "flake.nix", "flake.lock")
SPEC_META_FILES = ("lakefile.toml", "lean-toolchain", "lake-manifest.json")
CRATE_NAMES = ("simplicity-core", "rust4simplicity")
CARGO_ARGS = ("--manifest-path", "rust/Cargo.toml", "--locked")


def capture(*args: str | Path) -> str:
    return sp.check_output(args, text=True).strip()


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean-dir", default="rust/crates/core/proofs/lean")
    parser.add_argument("--spec-dir", default="rust/crates/core/proofs/spec")
    parser.add_argument("--bin-dir", default="rust/crates/core/proofs/lean-bin")
    parser.add_argument("--bin-elf", default="rust/target/bin-abi/simplicity-bin-abi.elf")
    parser.add_argument("ref")
    parser.add_argument("output")
    return parser.parse_args()


def build_spec_archive(paths: list[Path]) -> bytes:
    """Build a deterministic gzip-compressed USTAR archive of `paths`."""
    data = io.BytesIO()
    # Omit the gzip filename and timestamp.
    # TarInfo defaults to uid/gid/mtime 0 and mode 0644.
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


def package_spec(spec: Path, lean_dir: Path, dest: Path) -> None:
    """Verify standalone Spec isolation, archive it deterministically, and test-build the archive."""
    sp.run(["just", "spec-check"], check=True)
    root = lean_dir / "SimplicityCore/Spec"
    if json.loads((spec / "lake-manifest.json").read_text())["packages"]:
        sys.exit("the standalone specification has external dependencies")

    paths = [spec / name for name in SPEC_META_FILES]
    paths.append(root.with_suffix(".lean"))
    tracked = capture("git", "ls-files", "-z", "--", "LICENSES", root / "*.lean")
    paths.extend(map(Path, tracked.rstrip("\0").split("\0")))

    bundle = dest / "simplicity-spec-lean4.tar.gz"
    bundle.write_bytes(build_spec_archive(paths))
    if bundle.read_bytes() != build_spec_archive(paths):
        sys.exit("non-deterministic Spec archive")

    with tempfile.TemporaryDirectory() as tmp, tarfile.open(bundle) as tar:
        tar.extractall(tmp, filter="data")
        sp.run(["lake", "build", "--wfail", "SimplicityCore.Spec"], cwd=Path(tmp) / spec, check=True)


def package_crates(commit: str, dest: Path) -> dict[str, dict]:
    """Package and verify the workspace crates against `commit`, copying `.crate` files into `dest`."""
    # Cargo verifies both archives using its temporary registry, including an unpublished core.
    metadata = json.loads(capture("cargo", "metadata", *CARGO_ARGS, "--format-version", "1", "--no-deps"))
    packages = {p["name"]: p for p in metadata["packages"]}
    package = ["cargo", "package", *CARGO_ARGS]
    sp.run([*package, "-p", "simplicity-core", "-p", "rust4simplicity"], check=True)

    for name in CRATE_NAMES:
        base = f"{name}-{packages[name]['version']}"
        crate = Path(metadata["target_directory"]) / "package" / (base + ".crate")
        expected = capture(*package, "-p", name, "--list").splitlines()
        with tarfile.open(crate) as tar:
            if sorted(tar.getnames()) != sorted(f"{base}/{file}" for file in expected):
                sys.exit(f"{name} differs from cargo package --list")
            if json.load(tar.extractfile(f"{base}/.cargo_vcs_info.json"))["git"] != {"sha1": commit}:
                sys.exit(f"{name} is not from {commit}")
        shutil.copyfile(crate, dest / crate.name)

    return packages


def main() -> None:
    args = parse_args()
    ref, output = args.ref, args.output
    if not REF_RE.fullmatch(ref):
        sys.exit("invalid release ref")
    sp.run(["git", "check-ref-format", "refs/tags/" + ref], check=True)
    sp.run(["git", "diff", "--exit-code", "HEAD", "--", *CLEAN_PATHS], check=True)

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
    shutil.copyfile(args.bin_elf, elf)

    spec = Path(args.spec_dir)
    lean_dir = Path(args.lean_dir)
    package_spec(spec, lean_dir, dest)
    packages = package_crates(commit, dest)

    nixpkgs = json.loads(Path("flake.lock").read_text())["nodes"]["nixpkgs"]["locked"]["rev"]
    hax = dict(line.split("=", 1) for line in capture("cargo", "hax", "--version").splitlines() if "=" in line)
    links, pins = paper.split("\n", 1)
    msrv = packages["simplicity-core"]["rust_version"]

    manifest = [
        f"ref={ref}",
        f"commit={commit}",
        f"nixpkgs={nixpkgs}",
        f"rust={nightly}",
        f"msrv={msrv + '.0' if msrv.count('.') == 1 else msrv}",
        f"hax={hax['version']}",
        f"lean_track_a={(lean_dir / 'lean-toolchain').read_text().strip()}",
        f"lean_spec={(spec / 'lean-toolchain').read_text().strip()}",
        f"lean_track_b={(Path(args.bin_dir) / 'lean-toolchain').read_text().strip()}",
        pins,
        f"links={links}",
        "bin_sync=passed",
        f"elf_sha256={sha256(elf)}",
        f"elf_function_symbols={functions[2]}",
        f"elf_instruction_words={functions[1]}",
        "spec_check=passed",
        "spec_archive_build=passed",
        "cargo_package=verified",
    ]
    (dest / "verification-manifest.txt").write_text("\n".join(manifest) + "\n")

    sums = "".join(f"{sha256(file)}  {file.name}\n" for file in sorted(dest.iterdir()))
    (dest / "SHA256SUMS.txt").write_text(sums)
    check = ["sha256sum"] if shutil.which("sha256sum") else ["shasum", "-a", "256"]
    sp.run([*check, "-c", "SHA256SUMS.txt"], cwd=dest, check=True)


if __name__ == "__main__":
    main()
