#!/usr/bin/env python3
"""Validate Lean references, Appendix A excerpts, and relative Markdown links.

Checks:
  1. Every `#lean(...)` call in `docs/paper/simplicity.typ` (single-entry,
     flat multi-entry, and tuple-grouped multi-entry forms): target file exists
     under `rust/crates/core/proofs/`, every line number is in bounds, and the
     referenced declaration or constructor matches that exact line.
  2. Every `#excerpt(...)` call in `docs/paper/simplicity.typ` (both marker
     boundaries and numeric line ranges) and static `#link(repo + "/...")`
     repository paths.
  3. Every relative Markdown link (including `#L...` line anchors and GitHub
     `#heading-slug` anchors) across the repository and crate documentation.
"""

from __future__ import annotations

import re
import sys
import unicodedata
from functools import lru_cache
from pathlib import Path
from urllib.parse import unquote

REPO_ROOT = Path(__file__).resolve().parents[2]
PAPER_TYP = REPO_ROOT / "docs/paper/simplicity.typ"
PROOFS_ROOT = REPO_ROOT / "rust/crates/core/proofs"
SPEC_ROOT = PROOFS_ROOT / "lean/SimplicityCore/Spec"

MARKDOWN_FILES = [
    "README.md",
    "formal/README.md",
    "docs/paper/README.md",
    "docs/paper/ATTRIBUTION.md",
    "rust/crates/core/README.md",
    "rust/crates/simplicity/README.md",
    "rust/crates/simplicity/src/human_encoding/README.md",
]

SCHEME_RE = re.compile(r"^[a-zA-Z][a-zA-Z0-9+.-]*:")
LINE_ANCHOR_RE = re.compile(r"^L(\d+)(?:-L(\d+))?$")
BACKTICK_IDENT_RE = re.compile(r"^`([A-Za-z_][A-Za-z0-9_.']*)`$")
LEAN_MODIFIERS = (
    r"^\s*"
    r"(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|partial|unsafe|meta|scoped|local)\s+)*"
)
LEAN_KEYWORDS = (
    r"theorem|lemma|def|abbrev|structure|inductive|class|instance|namespace|"
    r"axiom|opaque|constant"
)
TOKEN_RE = re.compile(
    r'\s*(?:("(?:\\.|[^"\\])*")|(\d+)|(\()|(\))|(,))'
)

_lines_cache: dict[Path, list[str]] = {}
_headings_cache: dict[Path, set[str]] = {}


def read_lines(path: Path) -> list[str]:
    lines = _lines_cache.get(path)
    if lines is None:
        lines = path.read_text(encoding="utf-8").splitlines()
        _lines_cache[path] = lines
    return lines


def rel_display(path: Path) -> str:
    try:
        return path.relative_to(REPO_ROOT).as_posix()
    except ValueError:
        return str(path)


@lru_cache(maxsize=None)
def resolve_in_repo(base_dir: Path, raw_rel: str) -> Path | None:
    """Require the spelling GitHub will serve, even on case-insensitive macOS."""
    if Path(raw_rel).is_absolute() or "\0" in raw_rel:
        return None
    candidate = base_dir
    try:
        for part in Path(raw_rel).parts:
            if part != ".." and not any(p.name == part for p in candidate.iterdir()):
                return None
            candidate = (candidate / part).resolve(strict=True)
            candidate.relative_to(REPO_ROOT)
    except (OSError, RuntimeError, ValueError):
        return None
    return candidate


def lean_target(base_dir: Path, raw_rel: str) -> Path | None:
    """Typst appends the path verbatim to a fixed URL prefix."""
    if not re.fullmatch(r"[\w./'-]+\.lean", raw_rel) or ".." in Path(raw_rel).parts:
        return None
    path = resolve_in_repo(base_dir, raw_rel)
    if path is None or base_dir not in path.parents or not path.is_file():
        return None
    return path


def strip_typst_comments(text: str) -> str:
    """Replace Typst line/block comments with spaces while preserving newlines."""
    out: list[str] = []
    i = 0
    n = len(text)
    in_str = False
    while i < n:
        c = text[i]
        if in_str:
            out.append(c)
            if c == "\\" and i + 1 < n:
                out.append(text[i + 1])
                i += 2
                continue
            if c == '"':
                in_str = False
            i += 1
            continue
        if c == "`":
            end_raw = skip_inline_code(text, i)
            out.append(text[i:end_raw])
            i = end_raw
        elif c == '"':
            in_str = True
            out.append(c)
            i += 1
        elif c == "/" and i + 1 < n and text[i + 1] == "/":
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
        elif c == "/" and i + 1 < n and text[i + 1] == "*":
            depth = 1
            out.extend((" ", " "))
            i += 2
            while i < n and depth > 0:
                if text[i] == "/" and i + 1 < n and text[i + 1] == "*":
                    depth += 1
                    out.extend((" ", " "))
                    i += 2
                elif text[i] == "*" and i + 1 < n and text[i + 1] == "/":
                    depth -= 1
                    out.extend((" ", " "))
                    i += 2
                else:
                    out.append("\n" if text[i] == "\n" else " ")
                    i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def find_typst_calls(text: str, macro_name: str) -> list[tuple[int, str]]:
    """Return `(1-based line, inner_args)` for every `#<macro_name>(...)` call."""
    needle = f"#{macro_name}("
    calls: list[tuple[int, str]] = []
    i = 0
    n = len(text)
    in_str = False
    while i < n:
        c = text[i]
        if in_str:
            if c == "\\" and i + 1 < n:
                i += 2
                continue
            if c == '"':
                in_str = False
            i += 1
            continue
        if c == "`":
            i = skip_inline_code(text, i)
            continue
        if c == '"':
            in_str = True
            i += 1
            continue
        if text.startswith(needle, i):
            line_no = text.count("\n", 0, i) + 1
            j = i + len(needle)
            depth = 1
            arg_in_str = False
            while j < n and depth > 0:
                ch = text[j]
                if arg_in_str:
                    if ch == "\\" and j + 1 < n:
                        j += 2
                        continue
                    if ch == '"':
                        arg_in_str = False
                else:
                    if ch == '"':
                        arg_in_str = True
                    elif ch == "(":
                        depth += 1
                    elif ch == ")":
                        depth -= 1
                j += 1
            if depth != 0:
                # Never accept otherwise valid arguments if the closing parenthesis is missing.
                calls.append((line_no, ""))
                break
            calls.append((line_no, text[i + len(needle) : j - 1]))
            i = j
            continue
        i += 1
    return calls


def unescape_typst_str(literal: str) -> str:
    body = literal[1:-1]
    return re.sub(r'\\(["\\nrt])', lambda m: {
        '"': '"',
        "\\": "\\",
        "n": "\n",
        "r": "\r",
        "t": "\t",
    }[m.group(1)], body)


def tokenize_args(inner: str) -> list[tuple[str, str | int]] | None:
    tokens: list[tuple[str, str | int]] = []
    pos = 0
    n = len(inner)
    while pos < n:
        if inner[pos].isspace():
            pos += 1
            continue
        m = TOKEN_RE.match(inner, pos)
        if not m:
            return None
        if m.group(1) is not None:
            tokens.append(("STR", unescape_typst_str(m.group(1))))
        elif m.group(2) is not None:
            tokens.append(("INT", int(m.group(2))))
        elif m.group(3) is not None:
            tokens.append(("LPAREN", "("))
        elif m.group(4) is not None:
            tokens.append(("RPAREN", ")"))
        elif m.group(5) is not None:
            tokens.append(("COMMA", ","))
        pos = m.end()
    return tokens


def parse_lean_call(inner: str) -> tuple[str, list[tuple[int, str]]] | str:
    """Parse `#lean("path", 42, "lbl", ...)` or `#lean("path", (42, "lbl"), ...)`."""
    tokens = tokenize_args(inner)
    if tokens is None or not tokens or tokens[0][0] != "STR":
        return "could not parse #lean(...) arguments"
    path = str(tokens[0][1])
    i = 1
    entries: list[tuple[int, str]] = []
    while i < len(tokens):
        if tokens[i][0] != "COMMA":
            return f"expected ',' in #lean(...) near {tokens[i][1]!r}"
        i += 1
        if i >= len(tokens):
            break  # trailing comma
        if tokens[i][0] == "LPAREN":
            # Tuple entry: (line, "label") with optional trailing comma
            if (
                i + 4 < len(tokens)
                and tokens[i + 1][0] == "INT"
                and tokens[i + 2][0] == "COMMA"
                and tokens[i + 3][0] == "STR"
            ):
                end = i + 4
                if end < len(tokens) and tokens[end][0] == "COMMA":
                    end += 1
                if end < len(tokens) and tokens[end][0] == "RPAREN":
                    entries.append((int(tokens[i + 1][1]), str(tokens[i + 3][1])))
                    i = end + 1
                    continue
            return "malformed tuple entry in #lean(...); expected (line, \"label\")"
        if (
            i + 2 < len(tokens)
            and tokens[i][0] == "INT"
            and tokens[i + 1][0] == "COMMA"
            and tokens[i + 2][0] == "STR"
        ):
            entries.append((int(tokens[i][1]), str(tokens[i + 2][1])))
            i += 3
            continue
        return "malformed (line, \"label\") pair in #lean(...)"
    if not entries:
        return "#lean(...) must include at least one (line, label) entry"
    return path, entries


def lean_line_matches_label(src_line: str, label: str) -> bool:
    """Verify `src_line` declares or introduces the Lean identifier `label`."""
    if not re.fullmatch(r"[^\W\d][\w']*(?:\.[^\W\d][\w']*)*", label):
        return False
    short = label.rsplit(".", 1)[-1]
    escaped = re.escape(short)
    pattern = re.compile(
        LEAN_MODIFIERS
        + rf"(?:(?:{LEAN_KEYWORDS})\s+(?:[\w']+\.)*{escaped}(?![\w'.?!])"
        + rf"|\|\s*{escaped}(?![\w'.?!])"
        + rf"|{escaped}\s*:(?!=))"
    )
    return pattern.search(src_line) is not None


def check_lean_calls(typ_text: str, errors: list[str]) -> tuple[int, int]:
    calls = find_typst_calls(typ_text, "lean")
    verified_entries = 0
    for call_line, inner in calls:
        parsed = parse_lean_call(inner)
        if isinstance(parsed, str):
            errors.append(f"docs/paper/simplicity.typ:{call_line}: {parsed}")
            continue
        rel_path, entries = parsed
        target = lean_target(PROOFS_ROOT, rel_path)
        if target is None:
            errors.append(
                f"docs/paper/simplicity.typ:{call_line}: "
                f"#lean target does not exist: rust/crates/core/proofs/{rel_path}"
            )
            continue
        lines = read_lines(target)
        for line_no, label in entries:
            if line_no < 1 or line_no > len(lines):
                errors.append(
                    f"docs/paper/simplicity.typ:{call_line}: "
                    f"#lean line {line_no} out of range for {rel_display(target)} "
                    f"(1..{len(lines)}) for `{label}`"
                )
                continue
            src_line = lines[line_no - 1]
            if not lean_line_matches_label(src_line, label):
                errors.append(
                    f"docs/paper/simplicity.typ:{call_line}: "
                    f"#lean declaration mismatch at {rel_display(target)}:{line_no} "
                    f"for `{label}` (found: {src_line.strip()!r})"
                )
                continue
            verified_entries += 1
    return len(calls), verified_entries


def check_excerpts(typ_text: str, errors: list[str]) -> int:
    calls = find_typst_calls(typ_text, "excerpt")
    verified = 0
    for call_line, inner in calls:
        tokens = tokenize_args(inner)
        if tokens is None:
            errors.append(
                f"docs/paper/simplicity.typ:{call_line}: could not parse #excerpt(...) arguments"
            )
            continue
        if tokens and tokens[-1][0] == "COMMA":
            tokens.pop()
        if len(tokens) != 5 or tokens[0][0] != "STR" or tokens[1::2] != [("COMMA", ",")] * 2:
            errors.append(
                f"docs/paper/simplicity.typ:{call_line}: "
                "#excerpt expects (file, start, stop)"
            )
            continue
        raw_file = str(tokens[0][1])
        target = lean_target(SPEC_ROOT, raw_file)
        if target is None:
            errors.append(
                f"docs/paper/simplicity.typ:{call_line}: "
                f"#excerpt target does not exist: {raw_file}"
            )
            continue
        source = target.read_text(encoding="utf-8")
        lines = read_lines(target)
        start_kind, start_val = tokens[2]
        stop_kind, stop_val = tokens[4]
        if start_kind == "STR" and stop_kind == "STR":
            first = source.find(str(start_val))
            last = source.find(str(stop_val))
            if not start_val or first == -1:
                errors.append(
                    f"docs/paper/simplicity.typ:{call_line}: "
                    f"#excerpt start marker not found in {rel_display(target)}: {start_val!r}"
                )
                continue
            if not stop_val or last == -1:
                errors.append(
                    f"docs/paper/simplicity.typ:{call_line}: "
                    f"#excerpt stop marker not found in {rel_display(target)}: {stop_val!r}"
                )
                continue
            if first >= last or not source[first:last].strip():
                errors.append(
                    f"docs/paper/simplicity.typ:{call_line}: "
                    f"#excerpt markers out of order or empty in {rel_display(target)}"
                )
                continue
            verified += 1
        elif start_kind == "INT" and stop_kind == "INT":
            s_ln, e_ln = int(start_val), int(stop_val)
            if not (1 <= s_ln <= e_ln <= len(lines)):
                errors.append(
                    f"docs/paper/simplicity.typ:{call_line}: "
                    f"#excerpt line range {s_ln}..{e_ln} out of bounds "
                    f"for {rel_display(target)} (1..{len(lines)})"
                )
                continue
            verified += 1
        else:
            errors.append(
                f"docs/paper/simplicity.typ:{call_line}: "
                f"#excerpt start/stop must both be strings or both be line numbers"
            )
    return verified


def check_typst_repo_links(typ_text: str, errors: list[str]) -> int:
    """Check static `#link(repo + "/...")` links in `docs/paper/simplicity.typ`."""
    verified = 0
    for line_no, inner in find_typst_calls(typ_text, "link"):
        if not re.match(r"\s*repo\b", inner):
            continue
        # The dynamic path in the excerpt helper is checked at its call sites.
        if re.match(r'\s*repo\s*\+\s*"/rust/crates/core/proofs/"\s*\+\s*path\s*,', inner):
            continue
        m = re.fullmatch(r'\s*repo\s*\+\s*"(/[^"]+)"\s*(?:,.*)?', inner, re.S)
        if not m:
            errors.append(f"docs/paper/simplicity.typ:{line_no}: unsupported repo link")
            continue
        raw = m.group(1)
        path_part, has_hash, frag = raw.partition("#")
        target = resolve_in_repo(REPO_ROOT, unquote(path_part[1:]))
        if target is None or not target.exists() or (has_hash and not frag):
            errors.append(
                f"docs/paper/simplicity.typ:{line_no}: broken repo link {raw!r}"
            )
            continue
        if frag and not validate_fragment(
            PAPER_TYP, line_no, raw, target, unquote(frag), "", errors
        ):
            continue
        verified += 1
    return verified


def mask_fenced_code_blocks(text: str) -> str:
    """Blank lines inside Markdown fenced code blocks while preserving line numbers."""
    out: list[str] = []
    fence_char = ""
    fence_len = 0
    for line in text.splitlines():
        if not fence_char:
            m = re.match(r"^\s{0,3}(`{3,}|~{3,})", line)
            if m:
                fence_char = m.group(1)[0]
                fence_len = len(m.group(1))
                out.append("")
                continue
            out.append(line)
        else:
            if re.match(
                rf"^\s{{0,3}}{re.escape(fence_char)}{{{fence_len},}}\s*$", line
            ):
                fence_char = ""
                fence_len = 0
            out.append("")
    return "\n".join(out)


def strip_md_inline(text: str) -> str:
    text = re.sub(r"\[([^\]]+)\]\([^)]*\)", r"\1", text)
    text = re.sub(r"`([^`]*)`", r"\1", text)
    text = re.sub(r"\*\*([^*]+)\*\*", r"\1", text)
    text = re.sub(r"\*([^*]+)\*", r"\1", text)
    text = re.sub(r"(?<!\w)__([^_]+)__(?!\w)", r"\1", text)
    text = re.sub(r"(?<!\w)_([^_]+)_(?!\w)", r"\1", text)
    text = re.sub(r"<[^>]+>", "", text)
    return text


def github_slug(heading: str) -> str:
    s = strip_md_inline(heading).strip().lower()
    out: list[str] = []
    for ch in s:
        if ch == " ":
            out.append("-")
        elif ch in ("-", "_"):
            out.append(ch)
        elif unicodedata.category(ch)[0] in ("L", "M", "N"):
            out.append(ch)
    return "".join(out)


def markdown_heading_slugs(path: Path) -> set[str]:
    cached = _headings_cache.get(path)
    if cached is not None:
        return cached
    masked = mask_fenced_code_blocks(path.read_text(encoding="utf-8"))
    slugs: set[str] = set()
    for line in masked.splitlines():
        m = re.match(r"^\s{0,3}#{1,6}[ \t]+(.+?)(?:[ \t]+#+[ \t]*)?$", line)
        if not m:
            continue
        base = github_slug(m.group(1))
        slug = base
        count = 0
        while slug in slugs:
            count += 1
            slug = f"{base}-{count}"
        slugs.add(slug)
    _headings_cache[path] = slugs
    return slugs


def skip_inline_code(text: str, pos: int) -> int:
    """Given `text[pos] == '`'`, return index after matching closing backticks."""
    n = len(text)
    end_open = pos
    while end_open < n and text[end_open] == "`":
        end_open += 1
    tick_len = end_open - pos
    j = end_open
    while j < n:
        if text[j] == "`":
            k = j
            while k < n and text[k] == "`":
                k += 1
            if k - j == tick_len:
                return k
            j = k
        else:
            j += 1
    return end_open


def extract_markdown_links(text: str) -> list[tuple[int, str, str]]:
    """Extract `(line_no, label, raw_target)` from inline and reference links."""
    masked = mask_fenced_code_blocks(text)
    links: list[tuple[int, str, str]] = []
    i = 0
    n = len(masked)
    while i < n:
        c = masked[i]
        if c == "\\" and i + 1 < n:
            i += 2
            continue
        if c == "`":
            i = skip_inline_code(masked, i)
            continue
        if c == "[":
            line_no = masked.count("\n", 0, i) + 1
            j = i + 1
            depth = 1
            while j < n and depth > 0:
                ch = masked[j]
                if ch == "\\" and j + 1 < n:
                    j += 2
                    continue
                if ch == "`":
                    j = skip_inline_code(masked, j)
                    continue
                if ch == "\n" and j + 1 < n and masked[j + 1] == "\n":
                    break
                if ch == "[":
                    depth += 1
                elif ch == "]":
                    depth -= 1
                j += 1
            if depth == 0 and j < n and masked[j] == "(":
                label = masked[i + 1 : j - 1]
                k = j + 1
                while k < n and masked[k] in " \t":
                    k += 1
                if k < n and masked[k] == "<":
                    close_angle = masked.find(">", k + 1)
                    if close_angle != -1:
                        target = masked[k + 1 : close_angle].strip()
                        close_paren = masked.find(")", close_angle + 1)
                        if close_paren != -1:
                            links.append((line_no, label, target))
                            i = close_paren + 1
                            continue
                paren_depth = 1
                p = k
                while p < n and paren_depth > 0:
                    ch = masked[p]
                    if ch == "\\" and p + 1 < n:
                        p += 2
                        continue
                    if ch == "(":
                        paren_depth += 1
                    elif ch == ")":
                        paren_depth -= 1
                    elif ch == "\n":
                        break
                    p += 1
                if paren_depth == 0:
                    raw_dest = masked[k : p - 1].strip()
                    # Strip optional Markdown link title after whitespace.
                    target = raw_dest.split(None, 1)[0] if raw_dest else ""
                    links.append((line_no, label, target))
                    i = p
                    continue
        i += 1

    # Also capture reference-style link definitions `[id]: destination`.
    for idx, line in enumerate(masked.splitlines(), start=1):
        m = re.match(r"^\s{0,3}\[([^\]]+)\]:\s*(?:<([^>]+)>|(\S+))", line)
        if m:
            links.append((idx, m.group(1), m.group(2) or m.group(3)))

    return links


def validate_fragment(
    src_path: Path,
    line_no: int,
    raw_target: str,
    target_path: Path,
    fragment: str,
    label: str,
    errors: list[str],
) -> bool:
    src_rel = rel_display(src_path)
    if target_path.is_dir():
        errors.append(
            f"{src_rel}:{line_no}: anchor #{fragment} cannot target directory "
            f"{rel_display(target_path)} ({raw_target})"
        )
        return False

    line_match = LINE_ANCHOR_RE.match(fragment)
    if line_match:
        lines = read_lines(target_path)
        start = int(line_match.group(1))
        end = int(line_match.group(2)) if line_match.group(2) else start
        if start < 1 or end < start or end > len(lines):
            errors.append(
                f"{src_rel}:{line_no}: line anchor #{fragment} out of range for "
                f"{rel_display(target_path)} (1..{len(lines)})"
            )
            return False
        src_line = lines[start - 1]
        if target_path.suffix == ".lean":
            ident_match = BACKTICK_IDENT_RE.match(label.strip())
            if ident_match:
                ident = ident_match.group(1)
                if not lean_line_matches_label(src_line, ident):
                    errors.append(
                        f"{src_rel}:{line_no}: line anchor {raw_target} expects "
                        f"Lean declaration `{ident}` at {rel_display(target_path)}:{start} "
                        f"(found: {src_line.strip()!r})"
                    )
                    return False
        elif target_path.suffix == ".typ" and "·" in label:
            title = label.split("·", 1)[1].strip()
            if title and title not in src_line:
                errors.append(
                    f"{src_rel}:{line_no}: line anchor {raw_target} expects "
                    f"{title!r} at {rel_display(target_path)}:{start} "
                    f"(found: {src_line.strip()!r})"
                )
                return False
        return True

    if target_path.suffix.lower() == ".md":
        slugs = markdown_heading_slugs(target_path)
        if fragment not in slugs:
            errors.append(
                f"{src_rel}:{line_no}: broken heading anchor #{fragment} in "
                f"{rel_display(target_path)} (from {raw_target})"
            )
            return False
        return True

    errors.append(
        f"{src_rel}:{line_no}: unsupported anchor #{fragment} on non-Markdown "
        f"file {rel_display(target_path)} ({raw_target})"
    )
    return False


def check_markdown_files(errors: list[str]) -> tuple[int, int, int]:
    total_links = 0
    line_anchors = 0
    heading_anchors = 0
    for rel_md in MARKDOWN_FILES:
        md_path = REPO_ROOT / rel_md
        if not md_path.is_file():
            errors.append(f"missing expected Markdown file: {rel_md}")
            continue
        text = md_path.read_text(encoding="utf-8")
        for line_no, label, raw_target in extract_markdown_links(text):
            if SCHEME_RE.match(raw_target) or raw_target.startswith("//"):
                continue
            path_part, has_hash, fragment = raw_target.partition("#")
            path_part = unquote(path_part.partition("?")[0])
            fragment = unquote(fragment)

            if path_part == "":
                if not has_hash or not fragment:
                    errors.append(
                        f"{rel_md}:{line_no}: empty relative link target {raw_target!r}"
                    )
                    continue
                target_path = md_path
            else:
                base = REPO_ROOT if path_part.startswith("/") else md_path.parent
                resolved = resolve_in_repo(base, path_part.removeprefix("/"))
                if resolved is None or not resolved.exists():
                    errors.append(
                        f"{rel_md}:{line_no}: broken relative link {raw_target!r}"
                    )
                    continue
                target_path = resolved

            if has_hash:
                if not fragment:
                    errors.append(
                        f"{rel_md}:{line_no}: empty fragment in link {raw_target!r}"
                    )
                    continue
                if not validate_fragment(
                    md_path, line_no, raw_target, target_path, fragment, label, errors
                ):
                    continue
                if LINE_ANCHOR_RE.match(fragment):
                    line_anchors += 1
                else:
                    heading_anchors += 1

            total_links += 1
    return total_links, line_anchors, heading_anchors


def main() -> int:
    errors: list[str] = []

    if not PAPER_TYP.is_file():
        print(f"error: missing {rel_display(PAPER_TYP)}", file=sys.stderr)
        return 1

    typ_text = strip_typst_comments(PAPER_TYP.read_text(encoding="utf-8"))
    lean_calls, lean_entries = check_lean_calls(typ_text, errors)
    excerpts = check_excerpts(typ_text, errors)
    repo_links = check_typst_repo_links(typ_text, errors)
    md_links, line_anchors, heading_anchors = check_markdown_files(errors)
    if not (lean_entries and excerpts and repo_links):
        errors.append("paper must contain Lean declarations, excerpts and repository links")

    if errors:
        for err in errors:
            print(f"error: {err}", file=sys.stderr)
        print(f"link check failed with {len(errors)} error(s)", file=sys.stderr)
        return 1

    print(
        f"links ok: {lean_entries} #lean entries ({lean_calls} calls), "
        f"{excerpts} excerpts, {repo_links} paper repo links, "
        f"{md_links} Markdown links across {len(MARKDOWN_FILES)} files "
        f"({line_anchors} #L anchors, {heading_anchors} #heading anchors)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
