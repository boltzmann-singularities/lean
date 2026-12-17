#!/usr/bin/env python3
"""Check local Markdown navigation, named Lean citations and the v2 label index."""

from collections import Counter
from pathlib import Path
import re
from urllib.parse import unquote, urlsplit

from source_links import declaration_map

ROOT = Path(__file__).resolve().parents[1]
PAGES = ("README.md", "CORRESPONDENCE.md", "DEVIATIONS.md",
         "docs/MODULE_MAP.md", "docs/VERIFICATION.md", "blueprint/README.md")
LABELS = """
    sec:intro eq:Landau eq:data theo:main eq:profile eq:hydro eq:sing eq:cusp rem:threshold
    sec:diffusion eq:g eq:weight eq:kernel eq:shell eq:coeff eq:CS
    sec:construction eq:norm eq:rhs eq:delay eq:comm eq:prod
    sec:proof eq:crude eq:curv eq:Hj eq:fine eq:k
""".split()


def require(cond, message):
    if not cond:
        raise SystemExit(message)


def anchors(text):
    names = re.findall(r'<a (?:name|id)="([^"]+)"', text)
    require(len(names) == len(set(names)), "Duplicate anchor")
    for title in re.findall(r"^#+ (.*)$", text, re.M):
        names.append(re.sub(r"[^\w -]", "", title.lower()).replace(" ", "-"))
    return set(names)


def main():
    pages = {ROOT / p: (ROOT / p).read_text(encoding="utf-8") for p in PAGES}
    targets = {p: anchors(t) for p, t in pages.items()}
    locations = declaration_map(ROOT)
    lines = set(locations.values())
    tests = "scripts/StatementTests.lean"
    lines.update((tests, i) for i, line in enumerate((ROOT / tests).read_text().splitlines(), 1)
                 if line.startswith("example "))
    refs = 0
    source_refs = 0
    for p, text in pages.items():
        columns = 0
        for n, line in enumerate(text.splitlines(), 1):
            here = f"{p.name}:{n}"
            if line.startswith("|"):
                k = len(re.findall(r"(?<!\\)\|", line))
                require(not columns or columns == k, f"{here}: wrong number of columns")
                require(line.count("$") % 2 == 0, f"{here}: unterminated math expression")
                columns = k
            else:
                columns = 0
            for title, href in re.findall(r"\[([^\[\]]+)\]\(([^()\s]+)\)", line):
                url = urlsplit(href)
                if url.scheme or url.netloc:
                    continue
                target = (p.parent / unquote(url.path)).resolve() if url.path else p
                require(target.is_relative_to(ROOT) and target.exists(), f"{here}: bad link {href}")
                refs += 1
                if not url.fragment:
                    continue
                if target.suffix == ".lean":
                    require(re.fullmatch(r"L\d+", url.fragment), f"{here}: invalid citation {href}")
                    loc = (target.relative_to(ROOT).as_posix(), int(url.fragment[1:]))
                    require(loc in lines, f"{here}: missing declaration at {href}")
                    source_refs += 1
                    if title.startswith(chr(96)) and title.endswith(chr(96)):
                        name = title[1:-1]
                        require(any(locations.get(s) == loc for s in (name, "Landau." + name)),
                                f"{here}: {title} does not identify the declaration at {href}")
                else:
                    require(unquote(url.fragment) in targets.get(target, set()),
                            f"{here}: missing fragment {href}")
    index = pages[ROOT / "CORRESPONDENCE.md"]
    labels = re.findall(r"\x60((?:eq|sec|theo|rem):[\w-]+)\x60", index)
    require(Counter(labels) == Counter(LABELS), "Missing, duplicate or unexpected manuscript label")
    note_ids = set(re.findall(r'<a id="([^"]+)"', pages[ROOT / "DEVIATIONS.md"]))
    linked = set(re.findall(r"DEVIATIONS\.md#([a-z0-9.-]+)", index))
    require(note_ids == linked, f"Unlinked register entries: {sorted(note_ids - linked)}")
    print(f"Checked {refs:,} local Markdown links, including {source_refs} Lean line references, "
          f"{len(labels)} manuscript labels and {len(note_ids)} register entries.")


if __name__ == "__main__":
    main()
