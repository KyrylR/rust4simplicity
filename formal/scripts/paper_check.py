#!/usr/bin/env python3
"""Check paper links and compare two warning-free Typst PDF builds."""

from __future__ import annotations

import hashlib
import os
import subprocess as sp
import sys
from pathlib import Path

EXPECTED_TYPST_VERSION = "0.15.1"
EXPECTED_FONT_VERSION = "0.63.2"
PAPER_SOURCE = "docs/paper/simplicity.typ"
REPO_BLOB_PREFIX = "https://github.com/KyrylR/rust4simplicity/blob/"


def pinned(package: str) -> Path:
    return Path(
        sp.check_output(
            [
                "nix",
                "build",
                "--no-update-lock-file",
                "--no-link",
                "--print-out-paths",
                "--inputs-from",
                ".",
                "nixpkgs#" + package,
            ],
            text=True,
        ).strip()
    )


def compile_pdf(command: list[str | Path]) -> bytes:
    result = sp.run([*command, PAPER_SOURCE, "-"], capture_output=True)
    if result.returncode or result.stderr or not result.stdout.startswith(b"%PDF-"):
        sys.stderr.buffer.write(result.stderr)
        sys.exit("Typst failed or emitted diagnostics")
    return result.stdout


def main() -> None:
    output, ref = sys.argv[1:]
    sp.run([sys.executable, "docs/paper/check_links.py"], check=True)

    typst = pinned("typst") / "bin/typst"
    fonts = pinned("julia-mono")
    version = sp.check_output([typst, "--version"], text=True).split()[1]
    font_version = fonts.name.rsplit("-", 1)[1]
    if (version, font_version) != (EXPECTED_TYPST_VERSION, EXPECTED_FONT_VERSION):
        sys.exit(f"unexpected Typst {version} or JuliaMono {font_version}")

    # Inspect Typst's own diagnostics even when the Nix output is cached without a build log.
    command: list[str | Path] = [
        typst,
        "compile",
        "--root",
        ".",
        "--ignore-system-fonts",
        "--creation-timestamp",
        "0",
        "--format",
        "pdf",
    ]
    if ref:
        command += ["--input", "repo-url=" + REPO_BLOB_PREFIX + ref]
    os.environ["TYPST_FONT_PATHS"] = str(fonts / "share/fonts/truetype")

    pdf = compile_pdf(command)
    if pdf != compile_pdf(command):
        sys.exit("non-deterministic PDF")
    if not ref:
        store = sp.check_output(["just", "paper"], text=True).strip()
        if pdf != Path(store).read_bytes():
            sys.exit("PDF differs from .#paper")

    if output:
        Path(output).write_bytes(pdf)
    print(f"typst={version}\njuliamono={font_version}\npaper_sha256={hashlib.sha256(pdf).hexdigest()}")


if __name__ == "__main__":
    main()
