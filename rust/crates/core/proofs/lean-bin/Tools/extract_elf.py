#!/usr/bin/env python3
"""Emit (or check) `SimplicityBin/Program/Sha256.lean` from the linked `bin-abi` ELF.

Instruction words are read from the raw bytes of the ELF's `.text` section and
placed at the symbols' linked virtual addresses. `llvm-objdump` output is used
only for the `--` comments, after checking that its words agree with the bytes,
and for a defence-in-depth lint that no word names the platform register x18
(`just bin-build` passes `-Z fixed-x18`; the proofs show x18 is preserved).

The ELF must be a little-endian AArch64 `ET_EXEC` with no relocation or dynamic
sections, no undefined symbols, and only `.text` as an allocated section. `.text`
must be `SHT_PROGBITS` with flags exactly `SHF_ALLOC | SHF_EXECINSTR` (never
`SHF_WRITE`), and the loader view must agree: exactly one `PT_LOAD`, flagged
exactly `PF_R | PF_X`, that maps `.text` byte for byte at its linked address,
plus at most one empty, non-executable `PT_GNU_STACK`; any other program header
is rejected. The proved `r4s_*` functions must tile `.text` exactly, so every
byte of code in the binary is in some `def_program`. Every header, section, and
segment is bounds-checked against the file before it is read.

    extract_elf.py --elf r4s.elf --objdump llvm-objdump --out Program/Sha256.lean [--check]

Standard library only.
"""

import argparse
import hashlib
import re
import struct
import subprocess
import sys

# Exported symbol -> Lean program name, in the order the module lists them.
FUNCTIONS = {
    "r4s_sha256_ch": "ch",
    "r4s_sha256_maj": "maj",
    "r4s_sha256_bsig0": "bsig0",
    "r4s_sha256_bsig1": "bsig1",
    "r4s_sha256_ssig0": "ssig0",
    "r4s_sha256_ssig1": "ssig1",
    "r4s_sha256_round": "round",
}
NAMESPACE = "SimplicityBin.Program.Sha256"
TEXT_BASE = 0x10000  # `crates/bin-abi/link.ld`

EM_AARCH64 = 183
ET_EXEC = 2
EHDR_SIZE, PHDR_SIZE, SHDR_SIZE, SYM_SIZE = 64, 56, 64, 24
SHT_NULL, SHT_PROGBITS, SHT_SYMTAB, SHT_STRTAB = 0, 1, 2, 3
SHT_RELA, SHT_DYNAMIC, SHT_NOBITS, SHT_REL, SHT_DYNSYM, SHT_RELR = 4, 6, 8, 9, 11, 19
SHF_WRITE, SHF_ALLOC, SHF_EXECINSTR = 0x1, 0x2, 0x4
PT_LOAD, PT_GNU_STACK = 1, 0x6474E551
PF_X, PF_W, PF_R = 0x1, 0x2, 0x4
STT_FUNC = 2
STB_LOCAL = 0
SHN_UNDEF, SHN_COMMON = 0, 0xFFF2


def fail(msg):
    sys.exit(f"extract_elf: error: {msg}")


def span(data, off, size, what):
    """`data[off : off + size]`, failing unless the whole range lies inside the file."""
    if off < 0 or size < 0 or off + size > len(data):
        fail(f"{what} [{off:#x}, {off + size:#x}) lies outside the {len(data)}-byte file")
    return data[off : off + size]


def cstr(table, off, what):
    end = table.find(b"\0", off)
    if off >= len(table) or end < 0:
        fail(f"{what}: string offset {off:#x} is not NUL-terminated inside its table")
    return table[off:end].decode()


def parse_elf(data):
    ehdr = span(data, 0, EHDR_SIZE, "ELF header")
    if ehdr[:4] != b"\x7fELF" or ehdr[4] != 2 or ehdr[5] != 1:
        fail("not a little-endian ELF64 file")
    (e_type, e_machine, _, _, e_phoff, e_shoff, _, _, e_phentsize, e_phnum,
     e_shentsize, e_shnum, e_shstrndx) = struct.unpack_from("<HHIQQQIHHHHHH", ehdr, 16)
    if e_machine != EM_AARCH64 or e_type != ET_EXEC:
        fail(f"expected an AArch64 ET_EXEC, got e_machine={e_machine} e_type={e_type}")
    if e_phentsize != PHDR_SIZE or e_shentsize != SHDR_SIZE:
        fail(f"unexpected header entry sizes e_phentsize={e_phentsize} e_shentsize={e_shentsize}")
    if not e_shstrndx < e_shnum:
        fail(f"e_shstrndx {e_shstrndx} out of range for {e_shnum} sections")

    phdrs = span(data, e_phoff, e_phnum * PHDR_SIZE, "program header table")
    segments = []
    for i in range(e_phnum):
        p_type, p_flags, p_offset, p_vaddr, p_paddr, p_filesz, p_memsz, p_align = \
            struct.unpack_from("<IIQQQQQQ", phdrs, i * PHDR_SIZE)
        segments.append(dict(index=i, type=p_type, flags=p_flags, off=p_offset, vaddr=p_vaddr,
                             paddr=p_paddr, filesz=p_filesz, memsz=p_memsz, align=p_align))
        span(data, p_offset, p_filesz, f"segment {i}")

    shdrs = span(data, e_shoff, e_shnum * SHDR_SIZE, "section header table")
    raw = [struct.unpack_from("<IIQQQQIIQQ", shdrs, i * SHDR_SIZE) for i in range(e_shnum)]
    for i, (_, typ, _, _, off, size, _, _, _, _) in enumerate(raw):
        if typ not in (SHT_NULL, SHT_NOBITS):
            span(data, off, size, f"section {i}")
    shstr_hdr = raw[e_shstrndx]
    if shstr_hdr[1] != SHT_STRTAB:
        fail("e_shstrndx does not name a string table")
    shstr = span(data, shstr_hdr[4], shstr_hdr[5], "section name table")
    sections = []
    for i, (name, typ, flags, addr, off, size, link, _, _, entsize) in enumerate(raw):
        sections.append(dict(name=cstr(shstr, name, f"section {i} name"), type=typ, flags=flags,
                             addr=addr, off=off, size=size, link=link, entsize=entsize))
    return sections, segments


def check_sections(sections):
    for s in sections:
        if s["type"] in (SHT_REL, SHT_RELA, SHT_RELR, SHT_DYNAMIC, SHT_DYNSYM):
            fail(f"relocation/dynamic section {s['name']!r} present")
        if s["flags"] & SHF_ALLOC and s["name"] != ".text":
            fail(f"unexpected allocated section {s['name']!r} (only .text is modelled)")
    text = [s for s in sections if s["name"] == ".text"]
    if len(text) != 1:
        fail("expected exactly one .text section")
    text = text[0]
    if text["addr"] != TEXT_BASE:
        fail(f".text must be linked at {TEXT_BASE:#x}, got {text['addr']:#x}")
    if text["type"] != SHT_PROGBITS:
        fail(f".text must be SHT_PROGBITS, got type {text['type']}")
    # Exactly ALLOC|EXECINSTR: in particular not SHF_WRITE, so the proved code is immutable.
    if text["flags"] != SHF_ALLOC | SHF_EXECINSTR:
        fail(f".text flags must be exactly SHF_ALLOC|SHF_EXECINSTR (0x6), got {text['flags']:#x}")
    if text["size"] == 0:
        fail(".text is empty")
    return text


def check_segments(segments, text):
    """The loader view: one R+X `PT_LOAD` mapping exactly `.text`, plus an optional empty,
    non-executable `PT_GNU_STACK`. Any other program header is rejected."""
    loads = [p for p in segments if p["type"] == PT_LOAD]
    stacks = [p for p in segments if p["type"] == PT_GNU_STACK]
    others = [p for p in segments if p["type"] not in (PT_LOAD, PT_GNU_STACK)]
    if others:
        fail("unexpected program headers: "
             + ", ".join(f"#{p['index']} (type {p['type']:#x})" for p in others))
    if len(loads) != 1:
        fail(f"expected exactly one PT_LOAD, got {len(loads)}")
    load = loads[0]
    if load["flags"] != PF_R | PF_X:
        fail(f"PT_LOAD flags must be exactly PF_R|PF_X (0x5), got {load['flags']:#x}")
    if not (load["vaddr"] == load["paddr"] == text["addr"] and load["off"] == text["off"]
            and load["filesz"] == load["memsz"] == text["size"]):
        fail(f"PT_LOAD (vaddr {load['vaddr']:#x}, paddr {load['paddr']:#x}, offset "
             f"{load['off']:#x}, filesz {load['filesz']:#x}, memsz {load['memsz']:#x}) does not "
             f"map exactly .text (addr {text['addr']:#x}, offset {text['off']:#x}, "
             f"size {text['size']:#x})")
    if len(stacks) > 1:
        fail(f"expected at most one PT_GNU_STACK, got {len(stacks)}")
    for p in stacks:
        if p["filesz"] != 0 or p["memsz"] != 0 or p["flags"] & PF_X:
            fail(f"PT_GNU_STACK must be empty and non-executable, got filesz {p['filesz']:#x} "
                 f"memsz {p['memsz']:#x} flags {p['flags']:#x}")


def read_symbols(data, sections):
    symtabs = [s for s in sections if s["type"] == SHT_SYMTAB]
    if len(symtabs) != 1:
        fail("expected exactly one .symtab")
    symtab = symtabs[0]
    if symtab["entsize"] != SYM_SIZE or symtab["size"] % SYM_SIZE:
        fail(f".symtab entry size {symtab['entsize']} / size {symtab['size']} is not ELF64")
    if not symtab["link"] < len(sections) or sections[symtab["link"]]["type"] != SHT_STRTAB:
        fail(".symtab does not link to a string table")
    strtab = sections[symtab["link"]]
    strs = span(data, strtab["off"], strtab["size"], "symbol string table")
    table = span(data, symtab["off"], symtab["size"], ".symtab")
    syms = []
    for i in range(1, symtab["size"] // SYM_SIZE):
        st_name, st_info, _, st_shndx, st_value, st_size = struct.unpack_from(
            "<IBBHQQ", table, i * SYM_SIZE)
        name = cstr(strs, st_name, f"symbol {i} name")
        if st_shndx in (SHN_UNDEF, SHN_COMMON):
            fail(f"undefined or common symbol {name!r}")
        syms.append(dict(name=name, bind=st_info >> 4, type=st_info & 0xF,
                         shndx=st_shndx, value=st_value, size=st_size))
    return syms


def objdump_comments(objdump, elf, words):
    """`addr -> assembly` from `llvm-objdump -d`, cross-checked against `words`."""
    out = subprocess.run([objdump, "-d", "--print-imm-hex", elf],
                         check=False, capture_output=True, text=True)
    if out.returncode != 0:
        fail(f"{objdump} failed:\n{out.stderr}")
    asm = {}
    for line in out.stdout.splitlines():
        m = re.match(r"^\s*([0-9a-f]+):\s+([0-9a-f]{8})\s+(.*)$", line)
        if not m:
            continue
        addr, word = int(m.group(1), 16), int(m.group(2), 16)
        if words.get(addr) != word:
            fail(f"llvm-objdump word {word:#010x} at {addr:#x} disagrees with .text bytes")
        asm[addr] = " ".join(m.group(3).split())
        # Some hosts (e.g. macOS) zero x18 asynchronously, so proved code must never use it.
        if re.search(r"\b[wx]18\b", asm[addr]):
            fail(f"word {word:#010x} at {addr:#x} uses the platform register x18: {asm[addr]}")
    if sorted(asm) != sorted(words):
        fail("llvm-objdump did not list every .text word exactly once")
    return asm


def render(text, text_bytes, funcs, asm):
    lines = [
        "/-",
        "GENERATED by `Tools/extract_elf.py` from the ELF that `just bin-build` links. DO NOT EDIT.",
        "`just bin-sync` regenerates it and fails on any difference.",
        "",
        "Instruction words are the raw little-endian bytes of the ELF's `.text`, at the",
        "linked virtual addresses; the `--` comments are `llvm-objdump` annotations only.",
        "The ELF is an AArch64 `ET_EXEC` with no relocations, no dynamic sections, no",
        "undefined symbols, and `.text` (`SHT_PROGBITS`, flags exactly `ALLOC|EXECINSTR`)",
        "as its only allocated section, mapped byte for byte by its only `PT_LOAD`",
        "(flags exactly `R|X`), and tiled exactly by:",
        "",
    ]
    for f in sorted(funcs, key=lambda f: f["value"]):
        lines.append(f"  [{f['value']:#x}, {f['value'] + f['size']:#x})  {f['name']}")
    lines += [
        "",
        f".text: [{text['addr']:#x}, {text['addr'] + text['size']:#x}), {text['size']} bytes, "
        f"SHA-256 {hashlib.sha256(text_bytes).hexdigest()}",
        "-/",
        "import Arm.Exec",
        "import Tactics.StepThms",
        "",
        f"namespace {NAMESPACE}",
        "",
    ]
    for f in funcs:
        n = len(f["words"])
        lines.append(f"/-- `{f['name']}`: {n} instructions at `[{f['value']:#x}, {f['value'] + f['size']:#x})`. -/")
        lines.append(f"def {FUNCTIONS[f['name']]}_program : Program :=")
        lines.append("  def_program")
        for i, (addr, word) in enumerate(f["words"]):
            open_ = "  [" if i == 0 else "   "
            close = "]" if i == n - 1 else ","
            lines.append(f"{open_}({addr:#x}#64, {word:#010x}#32){close}  -- {asm[addr]}")
        lines += ["", f"#genStepEqTheorems {FUNCTIONS[f['name']]}_program", ""]
    lines.append("/-- Every proved `bin-abi` symbol with its entry address and program (for `Tools/Audit.lean`). -/")
    lines.append("def all : List (String × BitVec 64 × Program) :=")
    for i, f in enumerate(funcs):
        open_ = "  [" if i == 0 else "   "
        close = "]" if i == len(funcs) - 1 else ","
        lines.append(f"{open_}(\"{f['name']}\", {f['value']:#x}#64, {FUNCTIONS[f['name']]}_program){close}")
    lines += ["", f"end {NAMESPACE}", ""]
    return "\n".join(lines)


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--elf", required=True)
    ap.add_argument("--objdump", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--check", action="store_true", help="fail if --out differs instead of writing it")
    args = ap.parse_args()

    with open(args.elf, "rb") as fh:
        data = fh.read()
    sections, segments = parse_elf(data)
    text = check_sections(sections)
    check_segments(segments, text)
    text_bytes = span(data, text["off"], text["size"], ".text")
    syms = read_symbols(data, sections)

    text_idx = sections.index(text)
    exported = [s for s in syms if s["type"] == STT_FUNC and s["bind"] != STB_LOCAL]
    names = sorted(s["name"] for s in exported)
    if names != sorted(FUNCTIONS):
        fail(f"exported functions {names} != expected {sorted(FUNCTIONS)}")

    funcs = []
    for s in sorted(exported, key=lambda s: s["value"]):
        lo, hi = s["value"], s["value"] + s["size"]
        if s["shndx"] != text_idx or s["size"] == 0 or lo % 4 or s["size"] % 4:
            fail(f"{s['name']}: not a word-aligned, non-empty .text function")
        if not text["addr"] <= lo < hi <= text["addr"] + text["size"]:
            fail(f"{s['name']}: [{lo:#x}, {hi:#x}) outside .text")
        base = lo - text["addr"]
        words = [(lo + i, struct.unpack_from("<I", text_bytes, base + i)[0]) for i in range(0, s["size"], 4)]
        funcs.append(dict(s, words=words))

    cursor = text["addr"]
    for f in funcs:
        if f["value"] != cursor:
            fail(f"gap or overlap before {f['name']} at {cursor:#x}")
        cursor += f["size"]
    if cursor != text["addr"] + text["size"]:
        fail(f".text has {text['addr'] + text['size'] - cursor} bytes after the last function")

    asm = objdump_comments(args.objdump, args.elf, {a: w for f in funcs for a, w in f["words"]})
    funcs.sort(key=lambda f: list(FUNCTIONS).index(f["name"]))
    rendered = render(text, text_bytes, funcs, asm)

    if args.check:
        try:
            with open(args.out, encoding="utf-8") as fh:
                current = fh.read()
        except FileNotFoundError:
            current = None
        if current != rendered:
            fail(f"{args.out} is out of sync with {args.elf}; run `just bin-extract`")
        print(f"extract_elf: {args.out} matches {args.elf} "
              f"({sum(len(f['words']) for f in funcs)} words in {len(funcs)} functions)")
    else:
        with open(args.out, "w", encoding="utf-8") as fh:
            fh.write(rendered)
        print(f"extract_elf: wrote {args.out}")


if __name__ == "__main__":
    main()
