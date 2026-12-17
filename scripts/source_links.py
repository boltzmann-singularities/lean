#!/usr/bin/env python3
"""Resolve the blueprint's Lean names to the declaration lines on GitHub."""

import argparse
from html import unescape
from pathlib import Path
import re
from urllib.parse import quote, unquote

BASE = "https://github.com/boltzmann-singularities/lean/blob/landau"
DOC = "../docs/find/#doc/"
COPY = "Landau/ChallengeStatement/Statement.lean"
LINK = re.compile(r"""(["']|&quot;|&#39;)""" + re.escape(DOC) + r"""([^\s<>]+?)\1""")
SCOPE = re.compile(r"^(namespace|section|end)(?:\s+(\S+))?\s*$")
DECL = re.compile(r"^(?:(?:@\[[^\n]*?\]|noncomputable|protected|public)\s+)*"
                  r"(?:theorem|lemma|def|structure|inductive|class|abbrev)\s+([^\s:({\[]+)")


def source_url(source: str, line: int) -> str:
    """The target for HTML and PDF citations, with a one-based line."""
    return f"{BASE}/{quote(source)}#L{line}"


def _commands(path):
    """Scan this project's column-zero commands, skipping nested comments."""
    depth = 0
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if not depth:
            yield number, line.split("--", 1)[0].rstrip()
        for token in re.finditer(r'/-|-/|--|"(?:\\.|[^"\\])*"', line):
            if token[0] == "/-":
                depth += 1
            elif token[0] == "-/" and depth:
                depth -= 1
            elif token[0] == "--" and not depth:
                break
    if depth:
        raise ValueError(f"Unclosed block comment in {path}")


def declaration_map(root: Path) -> dict[str, tuple[str, int]]:
    """Index named public declarations, including the standalone statement and proof."""
    root = Path(root)
    result = {}
    # The library copy repeats Challenge.lean word for word. Cite the original.
    files = sorted(p for p in (root / "Landau").rglob("*.lean")
                   if p.relative_to(root).as_posix() != COPY)
    files.extend(p for p in (root / "Challenge.lean", root / "Solution.lean") if p.is_file())
    for path in files:
        scopes = []
        source = path.relative_to(root).as_posix()
        for number, line in _commands(path):
            scope = SCOPE.match(line)
            if scope:
                kind, name = scope.groups()
                if kind == "end":
                    if not scopes or scopes.pop()[1] != name:
                        raise ValueError(f"{source}:{number}: unexpected {line}")
                else:
                    scopes.append((kind, name))
            match = DECL.match(line)
            if match:
                parts = [n for k, n in scopes if k == "namespace"]
                decl = match[1]
                if decl.startswith("_root_."):
                    parts, decl = [], decl[7:]
                name = ".".join([*parts, decl])
                # Solution.lean proves the theorem left open in Challenge.lean.
                if name in result and (result[name][0], source) != ("Challenge.lean", "Solution.lean"):
                    raise ValueError(f"{source}:{number}: duplicate {name} at {result[name]}")
                result[name] = (source, number)
        if scopes:
            raise ValueError(f"{source}: unclosed scopes {scopes}")
    return result


def blueprint_names(sources) -> set[str]:
    """Read multiline, comma-separated Lean citations in TeX source files."""
    names = set()
    for path in sources:
        tex = re.sub(r"(?<!\\)%[^\n]*", "", Path(path).read_text(encoding="utf-8"))
        for group in re.findall(r"\\lean\s*\{([^{}]*)\}", tex):
            names.update(name.strip() for name in group.split(",") if name.strip())
    return names


def rewrite_html(web: Path, locations: dict[str, tuple[str, int]]) -> int:
    """Replace local doc-gen lookups in place. Validate all pages before writing."""
    def replace(match):
        delimiter, encoded = match.groups()
        name = unquote(unescape(encoded))
        if name not in locations:
            raise ValueError(f"{path}: unknown declaration {name}")
        return delimiter + source_url(*locations[name]) + delimiter

    pages = sorted(Path(web).rglob("*.html"))
    if not pages:
        raise ValueError(f"No HTML in {web}")
    edits = {}
    total = 0
    for path in pages:
        text, count = LINK.subn(replace, path.read_bytes().decode("utf-8"))
        if DOC in text:
            raise ValueError(f"{path}: unresolved doc-gen link")
        if count:
            edits[path] = text
            total += count
    for path, text in edits.items():
        path.write_bytes(text.encode("utf-8"))
    return total


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--web", type=Path, default=Path("blueprint/web"))
    parser.add_argument("--check-only", action="store_true", help="validate citations without rewriting HTML")
    args = parser.parse_args()
    locations = declaration_map(args.root)
    names = blueprint_names((args.root / "blueprint/src").rglob("*.tex"))
    if not names:
        parser.error("No Lean citations found in blueprint/src")
    missing = sorted(names - locations.keys())
    if missing:
        parser.error("Unresolved Lean declarations: " + ", ".join(missing))
    print(f"Resolved {len(names)} cited declarations to source lines.")
    if not args.check_only:
        count = rewrite_html(args.root / args.web, locations)
        print(f"Rewrote {count} Lean source links.")


if __name__ == "__main__":
    main()
