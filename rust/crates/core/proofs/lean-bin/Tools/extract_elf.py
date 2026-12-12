#!/usr/bin/env python3
"""Emit (or check) `SimplicityBin/Program/Sha256.lean` from the linked `bin-abi` ELF.

Despite its historical filename, `SimplicityBin/Program/Sha256.lean` holds the
complete linked Track B ELF image (all 59 exported `r4s_*` wrappers and 6 internal
`simplicity_core` functions in `.text`, plus `.rodata`).

Instruction words are read from the raw bytes of the ELF's `.text` section and
placed at the symbols' linked virtual addresses. The bytes of `.rodata` (SHA-256
round constants, Merkle IVs and curve constants) retain their linked base address.
`llvm-objdump` output is used only for the `--` comments, after checking that
its words agree with the bytes, and for two defence-in-depth lints: no word may
name the platform register x18 (`just bin-build` passes `-Z fixed-x18`; the
proofs show x18 is preserved), and no word may name a SIMD&FP or SVE register
(the target is `softfloat`, and the proofs model only general-purpose state).

The ELF must be a little-endian AArch64 `ET_EXEC` with no undefined symbols whose
sections are only of the four types `SHT_NULL` (index 0), `SHT_PROGBITS`,
`SHT_SYMTAB` and `SHT_STRTAB` (so in particular no relocation, dynamic, or
`SHT_NOBITS` section), with exactly `.text` and `.rodata` as allocated sections
(and as `SHT_PROGBITS` sections), at their `link.ld` addresses and on disjoint
pages. `.text` must be `SHT_PROGBITS` with flags exactly
`SHF_ALLOC | SHF_EXECINSTR`, and `.rodata` `SHT_PROGBITS` with flags exactly
`SHF_ALLOC | SHF_MERGE` (so neither is ever `SHF_WRITE`, and `.rodata` is not executable).
Their extents are emitted as `text_base`, `text_size`, `rodata_base` and
`rodata_size`, so no proof hard-codes them. The loader view must agree: exactly two
`PT_LOAD`s, one flagged exactly `PF_R | PF_X` that maps `.text` byte for byte at
its linked address and one flagged exactly `PF_R` that maps `.rodata` the same
way, plus at most one empty, non-executable `PT_GNU_STACK`; any other program
header is rejected. Every header, section, and segment is bounds-checked against
the file before it is read.

The function symbols must be exactly the exported `r4s_*` wrappers listed below
and the allowlisted `simplicity_core` functions they call (matched by their v0
mangled names, whatever the crate hashes), and together they must tile `.text`
exactly. Standalone leaves get a `def_program` of their own words. Every function
that calls, or is called by, other proved code is proved over `text_program`, the
whole `.text`, so a caller's `bl` composes with the callee's theorem directly.

Every other symbol is an allowlist too: `STT_FILE` symbols, the AArch64 mapping
symbols (`$x` only in `.text`, `$d` only in `.rodata` or absolute; so no data is
interleaved with code), and the allowlisted `static` Merkle IVs and curve constants
of `simplicity_core`, which must lie inside `.rodata`. Any other symbol type
(`STT_NOTYPE` labels, `STT_SECTION`, `STT_TLS`, `STT_GNU_IFUNC`, unknown `STT_OBJECT`s,
...) fails the extraction. The generated table names each function entry and
read-only object address for use in the proofs.

    extract_elf.py --elf r4s.elf --objdump llvm-objdump --out Program/Sha256.lean [--check]

Standard library only.
"""

import argparse
import hashlib
import re
import struct
import subprocess
import sys

# Leaf wrappers, each proved over its own words: exported symbol -> Lean program name,
# in the order the module lists them.
FUNCTIONS = {
    "r4s_sha256_ch": "ch",
    "r4s_sha256_maj": "maj",
    "r4s_sha256_bsig0": "bsig0",
    "r4s_sha256_bsig1": "bsig1",
    "r4s_sha256_ssig0": "ssig0",
    "r4s_sha256_ssig1": "ssig1",
    "r4s_sha256_round": "round",
    "r4s_jet_verify": "jet_verify",
    "r4s_jet_add_32": "jet_add_32",
    "r4s_jet_full_add_32": "jet_full_add_32",
    "r4s_jet_eq_32": "jet_eq_32",
    "r4s_jet_and_32": "jet_and_32",
    "r4s_jet_or_32": "jet_or_32",
    "r4s_jet_xor_32": "jet_xor_32",
    "r4s_jet_ch_32": "jet_ch_32",
    "r4s_jet_maj_32": "jet_maj_32",
    "r4s_jet_sha_256_iv": "jet_sha_256_iv",
    "r4s_get_bit": "get_bit",
    "r4s_set_bit": "set_bit",
    "r4s_is_consensus_cost_valid": "is_consensus_cost_valid",
    "r4s_total_frames": "total_frames",
    "r4s_fe_is_odd": "fe_is_odd",
    "r4s_scalar_normalize": "scalar_normalize",
    "r4s_scalar_negate": "scalar_negate",
    "r4s_scalar_add": "scalar_add",
    "r4s_scalar_is_zero": "scalar_is_zero",
}
# Exported wrappers proved over `text_program`.
TEXT_FUNCTIONS = [
    "r4s_sha256_compress",
    "r4s_compress_2x32",
    "r4s_compress_half",
    "r4s_tmr_sum",
    "r4s_tmr_prod",
    "r4s_cmr_comp",
    "r4s_cmr_injl",
    "r4s_ihr_finalize",
    "r4s_amr_comp",
    "r4s_ty_bit_width",
    "r4s_ty_pad_left",
    "r4s_ty_pad_right",
    "r4s_jet_sha_256_block",
    "r4s_total_cells",
    "r4s_fe_add",
    "r4s_fe_negate",
    "r4s_fe_normalize",
    "r4s_fe_multiply",
    "r4s_fe_square",
    "r4s_fe_is_zero",
    "r4s_gej_is_infinity",
    "r4s_gej_negate",
    "r4s_ge_is_on_curve",
    "r4s_gej_double",
    "r4s_gej_add",
    "r4s_gej_add_ge",
    "r4s_gej_equiv",
    "r4s_gej_ge_equiv",
    "r4s_fe_multiply_beta",
    "r4s_scalar_multiply",
    "r4s_scalar_square",
    "r4s_scalar_multiply_lambda",
    "r4s_gej_rescale",
]
# `simplicity_core` functions the wrappers call, proved over `text_program`: demangled name
# -> (v0 mangled name, any crate hashes; Lean name of its `entry_*`). Nothing else (in
# particular nothing from the prebuilt `core`, which lacks `-Z fixed-x18`) may reach `.text`.
_H = r"Cs[0-9A-Za-z]+_"
CORE_FUNCTIONS = {
    "simplicity_core::sha256::compress_2x32_into::<simplicity_bin_abi::Linked>":
        (rf"_RINvNt{_H}15simplicity_core6sha25618compress_2x32_intoNt{_H}18simplicity_bin_abi6LinkedEB[0-9A-Za-z]*_",
         "compress_2x32_into"),
    "simplicity_core::sha256::compress_half_into::<simplicity_bin_abi::Linked>":
        (rf"_RINvNt{_H}15simplicity_core6sha25618compress_half_intoNt{_H}18simplicity_bin_abi6LinkedEB[0-9A-Za-z]*_",
         "compress_half_into"),
    "simplicity_core::types::ty_pad_left":
        (rf"_RNvNt{_H}15simplicity_core5types11ty_pad_left", "ty_pad_left"),
    "simplicity_core::types::ty_pad_right":
        (rf"_RNvNt{_H}15simplicity_core5types12ty_pad_right", "ty_pad_right"),
    "simplicity_core::jets::secp256k1_arith::scalar_multiply":
        (rf"_RNvNtNt{_H}15simplicity_core4jets15secp256k1_arith15scalar_multiply", "scalar_multiply"),
    "simplicity_core::analysis::total_cells":
        (rf"_RNvNt{_H}15simplicity_core8analysis11total_cells", "total_cells"),
}
# `static` objects the proved code reads, all in `.rodata`: demangled name -> (v0 mangled
# name, Lean name of its address, size in bytes). No other `STT_OBJECT` may appear.
RODATA_OBJECTS = {
    f"simplicity_core::merkle::{f}_into::IV":
        (rf"_RNvNvNt{_H}15simplicity_core6merkle{len(f) + 5}{f}_into2IV", f"iv_{f}", 32)
    for f in ("tmr_sum", "tmr_prod", "cmr_comp", "cmr_injl", "ihr_finalize", "amr_comp")
}
RODATA_OBJECTS.update({
    f"simplicity_core::jets::secp256k1_curve::abi::{name}":
        (rf"_RNvNtNtNt{_H}15simplicity_core4jets15secp256k1_curve3abi{len(name)}{name}",
         name.lower(), 32)
    for name in ("CURVE_B", "THREE_HALVES", "FIELD_ZERO", "FIELD_ONE")
})
RODATA_OBJECTS.update({
    f"simplicity_core::jets::secp256k1::{name}":
        (rf"_RNvNtNt{_H}15simplicity_core4jets9secp256k1{len(name)}{name}", name.lower(), 32)
    for name in ("BETA", "LAMBDA")
})
NAMESPACE = "SimplicityBin.Program.Sha256"
TEXT_BASE = 0x10000  # `crates/bin-abi/link.ld`
RODATA_BASE = 0x20000  # `crates/bin-abi/link.ld`
PAGE = 0x1000

EM_AARCH64 = 183
ET_EXEC = 2
EHDR_SIZE, PHDR_SIZE, SHDR_SIZE, SYM_SIZE = 64, 56, 64, 24
SHT_NULL, SHT_PROGBITS, SHT_SYMTAB, SHT_STRTAB = 0, 1, 2, 3
SHT_NOBITS = 8
# Every section type the ELF may contain. In particular no `SHT_RELA`/`SHT_REL`/`SHT_RELR`
# (relocations), `SHT_DYNAMIC`/`SHT_DYNSYM` (dynamic linking) or `SHT_NOBITS` (`.bss`).
ALLOWED_SECTION_TYPES = {SHT_NULL: "SHT_NULL", SHT_PROGBITS: "SHT_PROGBITS",
                         SHT_SYMTAB: "SHT_SYMTAB", SHT_STRTAB: "SHT_STRTAB"}
SHF_WRITE, SHF_ALLOC, SHF_EXECINSTR, SHF_MERGE = 0x1, 0x2, 0x4, 0x10
PT_LOAD, PT_GNU_STACK = 1, 0x6474E551
PF_X, PF_W, PF_R = 0x1, 0x2, 0x4
STT_NOTYPE, STT_OBJECT, STT_FUNC, STT_FILE = 0, 1, 2, 4
STB_LOCAL = 0
SHN_UNDEF, SHN_ABS, SHN_COMMON = 0, 0xFFF1, 0xFFF2
# AArch64 mapping symbols (AAELF64 §5.7.1): `$x` starts code, `$d` starts data.
MAPPING_SYMBOL = re.compile(r"\$([xd])(\..*)?")
# Defence in depth beside the x18 lint: no operand may name a SIMD&FP register (`b0`-`b31`,
# `h`, `s`, `d`, `q`, `v`, with an optional arrangement) or an SVE register (`z`, `p`).
SIMD_FP_OPERAND = re.compile(r"(?<![\w.$])(?:[bhsdqvz](?:[12]?[0-9]|3[01])|p(?:1?[0-9]))(?:\.\w+)?\b")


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


def allocated_section(sections, name, base, flags, flag_names):
    """The unique `SHT_PROGBITS` section `name`, linked at `base` with flags exactly `flags`."""
    found = [s for s in sections if s["name"] == name]
    if len(found) != 1:
        fail(f"expected exactly one {name} section")
    sec = found[0]
    if sec["addr"] != base:
        fail(f"{name} must be linked at {base:#x}, got {sec['addr']:#x}")
    if sec["type"] != SHT_PROGBITS:
        fail(f"{name} must be SHT_PROGBITS, got type {sec['type']}")
    if sec["flags"] != flags:
        fail(f"{name} flags must be exactly {flag_names} ({flags:#x}), got {sec['flags']:#x}")
    if sec["size"] == 0:
        fail(f"{name} is empty")
    return sec


def check_sections(sections):
    for i, s in enumerate(sections):
        # An allowlist, not a denylist: a section type this script does not know is an error.
        if s["type"] not in ALLOWED_SECTION_TYPES:
            fail(f"section {i} {s['name']!r} has type {s['type']:#x}; only "
                 f"{', '.join(ALLOWED_SECTION_TYPES.values())} are allowed")
        if (s["type"] == SHT_NULL) != (i == 0):
            fail(f"section {i} {s['name']!r}: SHT_NULL must be exactly the reserved section 0")
        if s["type"] == SHT_PROGBITS and s["name"] not in (".text", ".rodata"):
            fail(f"unexpected SHT_PROGBITS section {s['name']!r} (only .text and .rodata are modelled)")
        if s["flags"] & SHF_ALLOC and s["name"] not in (".text", ".rodata"):
            fail(f"unexpected allocated section {s['name']!r} (only .text and .rodata are modelled)")
    # Exactly ALLOC|EXECINSTR: in particular not SHF_WRITE, so the proved code is immutable.
    text = allocated_section(sections, ".text", TEXT_BASE, SHF_ALLOC | SHF_EXECINSTR,
                             "SHF_ALLOC|SHF_EXECINSTR")
    # The scalar reduction constant comes from .rodata.cst32, carrying SHF_MERGE.
    # Still require exact flags and a read-only, non-executable PT_LOAD.
    rodata = allocated_section(sections, ".rodata", RODATA_BASE, SHF_ALLOC | SHF_MERGE,
                               "SHF_ALLOC|SHF_MERGE")
    if RODATA_BASE % PAGE or not text["addr"] + text["size"] <= RODATA_BASE:
        fail(f".text [{text['addr']:#x}, {text['addr'] + text['size']:#x}) must end before the "
             f"page-aligned .rodata at {RODATA_BASE:#x}")
    return text, rodata


def check_load(load, sec, flags, flag_names):
    if load["flags"] != flags:
        fail(f"PT_LOAD #{load['index']} flags must be exactly {flag_names} ({flags:#x}), "
             f"got {load['flags']:#x}")
    if not (load["vaddr"] == load["paddr"] == sec["addr"] and load["off"] == sec["off"]
            and load["filesz"] == load["memsz"] == sec["size"]):
        fail(f"PT_LOAD #{load['index']} (vaddr {load['vaddr']:#x}, paddr {load['paddr']:#x}, "
             f"offset {load['off']:#x}, filesz {load['filesz']:#x}, memsz {load['memsz']:#x}) "
             f"does not map exactly {sec['name']} (addr {sec['addr']:#x}, offset "
             f"{sec['off']:#x}, size {sec['size']:#x})")


def check_segments(segments, text, rodata):
    """The loader view: one R+X `PT_LOAD` mapping exactly `.text`, one R-only `PT_LOAD` mapping
    exactly `.rodata`, plus an optional empty, non-executable `PT_GNU_STACK`. Any other
    program header is rejected."""
    loads = [p for p in segments if p["type"] == PT_LOAD]
    stacks = [p for p in segments if p["type"] == PT_GNU_STACK]
    others = [p for p in segments if p["type"] not in (PT_LOAD, PT_GNU_STACK)]
    if others:
        fail("unexpected program headers: "
             + ", ".join(f"#{p['index']} (type {p['type']:#x})" for p in others))
    if len(loads) != 2:
        fail(f"expected exactly two PT_LOADs (.text, .rodata), got {len(loads)}")
    text_load, rodata_load = sorted(loads, key=lambda p: p["vaddr"])
    check_load(text_load, text, PF_R | PF_X, "PF_R|PF_X")
    check_load(rodata_load, rodata, PF_R, "PF_R")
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


def check_other_symbols(syms, sections, text, rodata):
    """Every symbol that is not `STT_FUNC` must be allowlisted: `STT_FILE`, a mapping
    symbol, or a listed read-only object inside `.rodata`. Returns the read-only objects."""
    text_idx, rodata_idx = sections.index(text), sections.index(rodata)
    objects = []
    for s in syms:
        what = f"symbol {s['name']!r} (type {s['type']}, section {s['shndx']:#x})"
        if s["type"] == STT_FUNC:
            continue
        if s["type"] == STT_FILE:
            if s["bind"] != STB_LOCAL or s["shndx"] != SHN_ABS:
                fail(f"{what}: STT_FILE must be local and absolute")
            continue
        if s["type"] == STT_NOTYPE:
            m = MAPPING_SYMBOL.fullmatch(s["name"])
            if not m or s["bind"] != STB_LOCAL or s["size"] != 0:
                fail(f"{what}: the only STT_NOTYPE symbols allowed are local $x/$d mapping symbols")
            if m.group(1) == "x" and s["shndx"] != text_idx:
                fail(f"{what}: $x outside .text")
            if m.group(1) == "d" and s["shndx"] not in (rodata_idx, SHN_ABS):
                fail(f"{what}: $d (data) outside .rodata, e.g. interleaved with .text")
            continue
        if s["type"] == STT_OBJECT:
            hits = [d for d, (pat, _, _) in RODATA_OBJECTS.items() if re.fullmatch(pat, s["name"])]
            if len(hits) != 1:
                fail(f"{what}: not an allowlisted read-only object")
            _, lean, size = RODATA_OBJECTS[hits[0]]
            lo, hi = s["value"], s["value"] + s["size"]
            if (s["shndx"] != rodata_idx or s["size"] != size or lo % 4
                    or not rodata["addr"] <= lo < hi <= rodata["addr"] + rodata["size"]):
                fail(f"{what}: [{lo:#x}, {hi:#x}) is not a {size}-byte, word-aligned object "
                     "inside .rodata")
            objects.append(dict(s, name=hits[0], lean=lean))
            continue
        fail(f"{what}: symbol type {s['type']} is not allowed (only STT_FUNC, STT_FILE, "
             "mapping symbols and the allowlisted read-only objects)")
    found = sorted(obj["name"] for obj in objects)
    if found != sorted(RODATA_OBJECTS):
        fail(f"read-only objects {found} != expected {sorted(RODATA_OBJECTS)}")
    return sorted(objects, key=lambda obj: obj["value"])


def objdump_comments(objdump, elf, words):
    """`addr -> assembly` from `llvm-objdump -d`, cross-checked against `words`."""
    out = subprocess.run([objdump, "-d", "-C", "--print-imm-hex", elf],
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
        # The operands, without branch-target labels (`<sym+off>`) and `//` annotations.
        operands = re.sub(r"<[^>]*>|//.*$", "", asm[addr]).partition(" ")[2]
        if asm[addr].startswith("f") or SIMD_FP_OPERAND.search(operands):
            fail(f"word {word:#010x} at {addr:#x} uses a SIMD&FP or SVE register: {asm[addr]}")
    if sorted(asm) != sorted(words):
        fail("llvm-objdump did not list every .text word exactly once")
    return asm


def entry_name(name):
    """Lean name of the entry address of function `name`."""
    return "entry_" + (CORE_FUNCTIONS[name][1] if name in CORE_FUNCTIONS else name)


def render(text, text_bytes, rodata, rodata_bytes, funcs, objects, asm):
    lines = [
        "/-",
        "GENERATED by `Tools/extract_elf.py` from the ELF that `just bin-build` links. DO NOT EDIT.",
        "`just bin-sync` regenerates it and fails on any difference.",
        "",
        "Instruction words are the raw little-endian bytes of the ELF's `.text`, at the",
        "linked virtual addresses; the `--` comments are `llvm-objdump` annotations only.",
        "`rodata` is the raw bytes of the ELF's `.rodata`, from its linked address.",
        "The ELF is an AArch64 `ET_EXEC` with no undefined symbols, whose sections are only",
        "`SHT_NULL`, `SHT_PROGBITS`, `SHT_SYMTAB` and `SHT_STRTAB` (so no relocations and no",
        "dynamic sections), and exactly two allocated sections, each mapped byte for byte",
        "by its own `PT_LOAD`: `.text` (`SHT_PROGBITS`, flags exactly `ALLOC|EXECINSTR`;",
        "segment flags exactly `R|X`) and `.rodata` (`SHT_PROGBITS`, flags exactly `ALLOC|MERGE`;",
        "segment flags exactly `R`). The exported `r4s_*` functions and the allowlisted",
        "`simplicity_core` functions they call tile `.text` exactly (`*`: proved over",
        "`text_program`, the whole `.text`; the others over their own `def_program`):",
        "",
    ]
    for f in sorted(funcs, key=lambda f: f["value"]):
        mark = " " if f["name"] in FUNCTIONS else "*"
        lines.append(f"  [{f['value']:#x}, {f['value'] + f['size']:#x}) {mark} {f['name']}")
    lines += ["", "The allowlisted `static` objects in `.rodata`:", ""]
    for obj in objects:
        lines.append(f"  [{obj['value']:#x}, {obj['value'] + obj['size']:#x})   {obj['name']}")
    lines += [
        "",
        f".text: [{text['addr']:#x}, {text['addr'] + text['size']:#x}), {text['size']} bytes, "
        f"SHA-256 {hashlib.sha256(text_bytes).hexdigest()}",
        f".rodata: [{rodata['addr']:#x}, {rodata['addr'] + rodata['size']:#x}), "
        f"{rodata['size']} bytes, SHA-256 {hashlib.sha256(rodata_bytes).hexdigest()}",
        "-/",
        "import Arm.Exec",
        "import Tactics.StepThms",
        "",
        f"namespace {NAMESPACE}",
        "",
    ]
    for f in funcs:
        if f["name"] not in FUNCTIONS:
            continue
        n = len(f["words"])
        lines.append(f"/-- `{f['name']}`: {n} instructions at `[{f['value']:#x}, {f['value'] + f['size']:#x})`. -/")
        lines.append(f"def {FUNCTIONS[f['name']]}_program : Program :=")
        lines.append("  def_program")
        for i, (addr, word) in enumerate(f["words"]):
            open_ = "  [" if i == 0 else "   "
            close = "]" if i == n - 1 else ","
            lines.append(f"{open_}({addr:#x}#64, {word:#010x}#32){close}  -- {asm[addr]}")
        lines += ["", f"#genStepEqTheorems {FUNCTIONS[f['name']]}_program", ""]
    ordered = sorted(funcs, key=lambda f: f["value"])
    n = sum(len(f["words"]) for f in ordered)
    # `def_program` elaborates its list recursively: deeper than the default for all of `.text`.
    lines.append("set_option maxRecDepth 100000 in")
    lines.append(f"/-- The whole `.text`: {n} instructions at `[{text['addr']:#x}, "
                 f"{text['addr'] + text['size']:#x})`, one function after another. -/")
    lines.append("def text_program : Program :=")
    lines.append("  def_program")
    for j, f in enumerate(ordered):
        lines.append(f"  -- {f['name']}")
        for i, (addr, word) in enumerate(f["words"]):
            first = j == 0 and i == 0
            last = j == len(ordered) - 1 and i == len(f["words"]) - 1
            open_ = "  [" if first else "   "
            close = "]" if last else ","
            lines.append(f"{open_}({addr:#x}#64, {word:#010x}#32){close}  -- {asm[addr]}")
    # Looking up late instructions in the whole linked program exceeds the default budget.
    lines += ["", "set_option maxHeartbeats 800000 in", "#genStepEqTheorems text_program", ""]
    lines.append("/-- Linked address of `.text`. -/")
    lines.append(f"def text_base : BitVec 64 := {text['addr']:#x}#64")
    lines.append("")
    lines.append("/-- Size of `.text` in bytes. -/")
    lines.append(f"def text_size : Nat := {text['size']:#x}")
    lines.append("")
    lines.append("/-- Linked address of `.rodata`. -/")
    lines.append(f"def rodata_base : BitVec 64 := {rodata['addr']:#x}#64")
    lines.append("")
    lines.append("/-- Size of `.rodata` in bytes (the length of `rodata`). -/")
    lines.append(f"def rodata_size : Nat := {rodata['size']:#x}")
    lines.append("")
    for f in sorted(funcs, key=lambda f: f["value"]):
        lines.append(f"/-- Linked entry address of `{f['name']}`. -/")
        lines.append(f"def {entry_name(f['name'])} : BitVec 64 := {f['value']:#x}#64")
        lines.append("")
    for obj in objects:
        lines.append(f"/-- Linked address of the {obj['size']}-byte `{obj['name']}` in `.rodata`. -/")
        lines.append(f"def {obj['lean']} : BitVec 64 := {obj['value']:#x}#64")
        lines.append("")
    lines.append(f"/-- The {len(rodata_bytes)} bytes of `.rodata`, in address order from `rodata_base`")
    lines.append("(comments: the little-endian `u32` at each row's address). -/")
    lines.append("def rodata : List (BitVec 8) :=")
    rows = [rodata_bytes[i : i + 4] for i in range(0, len(rodata_bytes), 4)]
    for i, row in enumerate(rows):
        open_ = "  [" if i == 0 else "   "
        close = "]" if i == len(rows) - 1 else ","
        cells = ", ".join(f"{b:#04x}#8" for b in row)
        note = f"{rodata['addr'] + 4 * i:#x}"
        if len(row) == 4:
            note += f": {struct.unpack('<I', row)[0]:#010x}"
        lines.append(f"{open_}{cells}{close}  -- {note}")
    lines.append("")
    lines.append("/-- Every program, for `Tools/Audit.lean`. -/")
    lines.append("def programs : List (String × Program) :=")
    progs = [FUNCTIONS[f["name"]] for f in funcs if f["name"] in FUNCTIONS] + ["text"]
    for i, name in enumerate(progs):
        open_ = "  [" if i == 0 else "   "
        close = "]" if i == len(progs) - 1 else ","
        lines.append(f"{open_}(\"{name}_program\", {name}_program){close}")
    lines.append("")
    lines.append("/-- Every function with its entry address and the program it is proved over")
    lines.append("(for `Tools/Audit.lean`). -/")
    lines.append("def all : List (String × BitVec 64 × Program) :=")
    for i, f in enumerate(funcs):
        open_ = "  [" if i == 0 else "   "
        close = "]" if i == len(funcs) - 1 else ","
        prog = FUNCTIONS.get(f["name"], "text")
        lines.append(f"{open_}(\"{f['name']}\", {entry_name(f['name'])}, {prog}_program){close}")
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
    text, rodata = check_sections(sections)
    check_segments(segments, text, rodata)
    text_bytes = span(data, text["off"], text["size"], ".text")
    rodata_bytes = span(data, rodata["off"], rodata["size"], ".rodata")
    syms = read_symbols(data, sections)
    objects = check_other_symbols(syms, sections, text, rodata)

    text_idx = sections.index(text)
    exports = list(FUNCTIONS) + TEXT_FUNCTIONS
    named = []
    for s in (s for s in syms if s["type"] == STT_FUNC):
        if s["name"] in exports:
            if s["bind"] == STB_LOCAL:
                fail(f"{s['name']} is not exported")
            named.append(dict(s))
            continue
        hits = [d for d, (pat, _) in CORE_FUNCTIONS.items() if re.fullmatch(pat, s["name"])]
        if len(hits) != 1:
            fail(f"function {s['name']!r} is neither a listed r4s_* export nor an allowlisted "
                 "simplicity_core function")
        named.append(dict(s, name=hits[0]))
    names = sorted(s["name"] for s in named)
    if names != sorted(exports + list(CORE_FUNCTIONS)):
        fail(f"functions {names} != expected {sorted(exports + list(CORE_FUNCTIONS))}")

    funcs = []
    for s in sorted(named, key=lambda s: s["value"]):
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
    order = exports + list(CORE_FUNCTIONS)
    funcs.sort(key=lambda f: order.index(f["name"]))
    rendered = render(text, text_bytes, rodata, rodata_bytes, funcs, objects, asm)

    if args.check:
        try:
            with open(args.out, encoding="utf-8") as fh:
                current = fh.read()
        except FileNotFoundError:
            current = None
        if current != rendered:
            fail(f"{args.out} is out of sync with {args.elf}; run `just bin-extract`")
        print(f"extract_elf: {args.out} matches {args.elf} "
              f"({sum(len(f['words']) for f in funcs)} words in {len(funcs)} functions, "
              f"{len(rodata_bytes)} .rodata bytes, {len(objects)} read-only objects)")
    else:
        with open(args.out, "w", encoding="utf-8") as fh:
            fh.write(rendered)
        print(f"extract_elf: wrote {args.out}")


if __name__ == "__main__":
    main()
