#!/usr/bin/env python3
"""Cross-check the audit list against the library and optionally render a source index.

The project uses one column-zero header per public declaration, immediately
after its docstring. This check complements the check against the compiled
environment. The HTML anchors match the links emitted by leanblueprint.
"""
import argparse
import os
from html import escape
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / "Boltzmann"
HEADER = re.compile(
    r"^(?:@\[.*?\] )*(?:(?:public|protected|noncomputable) )*"
    r"(def|abbrev|instance|structure|inductive|class|theorem|lemma) (\S+)"
)
SCOPE = re.compile(r"^(namespace|end) (\S+)")


def declarations(path):
    source = path.read_text(encoding="utf-8")
    lines = source.splitlines()
    # A docstring can start a line with a word like “theorem”. The
    # source locations must stay aligned when comments are removed.
    code = re.sub(r"/-.*?-/", lambda m: "\n" * m[0].count("\n"), source, flags=re.S)

    namespaces = []
    for i, line in enumerate(code.splitlines()):
        scope = SCOPE.match(line)
        if scope:
            cmd, name = scope.groups()
            if cmd == "namespace":
                namespaces.append(name)
            elif namespaces and name == namespaces[-1]:
                namespaces.pop()
            continue
        header = HEADER.match(line)
        if not header:
            continue
        kind, short_name = header.groups()
        if kind == "instance" and short_name[0] in ":[({":
            continue  # anonymous instances have compiler-generated names
        name = ".".join([*namespaces, short_name])

        first = i - 1
        while first >= 0 and not lines[first].startswith("/--"):
            first -= 1
        doc = "\n".join(lines[first:i]).strip()
        doc = re.sub(r"\s*@\[[^]]+\]$", "", doc)
        if first < 0 or not doc.endswith("-/") or "-/" in doc[:-2]:
            raise SystemExit(f"{path}:{i+1}: missing docstring for {name}")
        yield name, (kind, doc[3:-2].strip(), path.relative_to(ROOT), i + 1)


def check_cross_references(index):
    """Require every table entry to cite the right file and an audited name."""
    modules = {file.relative_to(ROOT) for file in LIB.rglob("*.lean")}
    module_map = ROOT / "docs/MODULE_MAP.md"
    text = module_map.read_text(encoding="utf-8")
    for file in sorted(modules):
        name = ".".join(file.with_suffix("").parts)
        link = f"[`{name}`](../{file})"
        if text.count(link) != 1:
            raise SystemExit(f"Expected one module-map link for {name}")
    hits = set()
    table = (ROOT / "CORRESPONDENCE.md").read_text(encoding="utf-8")
    differences = (ROOT / "DEVIATIONS.md").read_text(encoding="utf-8")
    anchors = re.findall(r'<a id="([^"]+)"></a>', differences)
    if len(set(anchors)) != len(anchors):
        raise SystemExit("Duplicate anchor in DEVIATIONS.md")
    for key in re.findall(r"\]\(DEVIATIONS\.md#([^)]+)\)", table):
        if key not in anchors:
            raise SystemExit(f"Broken DEVIATIONS.md link in CORRESPONDENCE.md: {key}")
    for name, path in re.findall(r"\[`([^`]+)`\]\(([^)]+\.lean)\)", differences):
        full = name if name.startswith("BoltzmannChallenge.") else f"{LIB.name}.{name}"
        if full not in index or str(index[full][2]) != path:
            raise SystemExit(f"DEVIATIONS.md: check name or path for {full}")
    rows = 0
    for line, row in enumerate(table.splitlines(), 1):
        if not row.startswith("| ") or row.startswith("| Source |"):
            continue
        cells = [cell.strip() for cell in row.strip("|").split("|")]
        if len(cells) != 5:
            raise SystemExit(f"CORRESPONDENCE.md:{line}: expected five columns")
        _, names, files, status, notes = cells
        rows += 1
        if status.strip("`") not in {"proved", "proved*", "definition", "not formalised"}:
            raise SystemExit(f"CORRESPONDENCE.md:{line}: unknown status {status}")
        if status == "`not formalised`":
            continue
        if status == "`proved*`" and "(DEVIATIONS.md#" not in notes:
            raise SystemExit(f"CORRESPONDENCE.md:{line}: missing deviation")
        cited = re.findall(r"`([^`]+)`", names)
        if not cited:
            raise SystemExit(f"CORRESPONDENCE.md:{line}: no declarations")
        for name in cited:
            full = name if name.startswith("BoltzmannChallenge.") else f"{LIB.name}.{name}"
            if full not in index or f"]({index[full][2]})" not in files:
                raise SystemExit(f"CORRESPONDENCE.md:{line}: check name or file for {full}")
            hits.add(full)
    if not hits:
        raise SystemExit("Empty correspondence table")
    print(f"Checked {len(modules)} module links and {rows} rows citing {len(hits)} declarations.")


def write_index(index, output):
    commit = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True
    ).strip()
    base = f"https://github.com/boltzmann-singularities/lean/blob/{commit}"
    output.parent.mkdir(parents=True, exist_ok=True)
    with output.open("w", encoding="utf-8") as stream:
        stream.write("""<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Declaration index · Boltzmann</title>
<style>
body { max-width: 60rem; margin: 3rem auto; padding: 0 1.25rem; font: 1rem/1.6 system-ui;
       color: #152b34; background: #fcfbf7; overflow-wrap: anywhere }
a { color: #076760 } section { border-top: 1px solid #b8cdca; padding: 1rem }
section:target { background: #e3f3ed; outline: 2px solid #077268; scroll-margin-top: 2rem }
code { font-size: 1rem; font-weight: 700 } small { color: #53716d }
p { margin: .5rem 0 }
h1 { font: 400 clamp(2rem, 7vw, 3rem)/1.14 Georgia, serif; letter-spacing: -.03em }
nav { display: flex; flex-wrap: wrap; gap: 1.25rem }
form { display: flex; flex-wrap: wrap; gap: .65rem; align-items: center; margin: 1.7rem 0 1rem }
input, button { font: inherit; border: 1px solid #677e7e; border-radius: .35rem; padding: .5rem .75rem }
input { min-width: min(100%, 16rem); flex: 1; box-sizing: border-box }
button { color: white; background: #076760; cursor: pointer }
:focus-visible { outline: 3px solid #93461f; outline-offset: 3px }
[hidden] { display: none }
</style></head><body>
<nav><a href="../../index.html">Home</a><a href="../../blueprint/index.html">Blueprint</a>
<a href="../../blueprint/dep_graph_document.html">Proof graph</a></nav>
<h1>Lean declaration index</h1>
<p>Each source link opens the exact declaration at the revision used for this build.</p>
<form hidden role="search">
  <label for="query">Find a declaration</label>
  <input id="query" type="search" placeholder="Name, description or module" autocomplete="off">
  <button type="reset">Clear</button>
</form>
<p id="count" role="status"></p>
<noscript>Use your browser’s Find command to search by name or description.</noscript>
""")
        for name, (kind, doc, path, line) in sorted(index.items()):
            ident = escape(name)
            stream.write(
                f'<section id="doc/{ident}"><small>{kind}</small> '
                f'<code>{ident}</code>\n<p>{escape(doc)}</p>\n'
                f'<a href="{base}/{path}#L{line}">{path} · line {line}</a></section>\n'
            )
        stream.write(r"""<script>
const form = document.querySelector('form');
const query = document.getElementById('query');
const count = document.getElementById('count');
const entries = Array.from(document.querySelectorAll('section'),
    row => [row, row.textContent.toLowerCase()]);

function search(value) {
  const words = value.trim().toLowerCase().split(/\s+/);
  let hits = 0;
  for (const [row, description] of entries) {
    row.hidden = !words.every(word => description.includes(word));
    if (!row.hidden) hits++;
  }
  count.textContent = hits + ' of ' + entries.length + ' declarations';
}

function followReference() {
  if (!location.hash.startsWith('#doc/')) return;
  let name;
  try {
    name = decodeURIComponent(location.hash.slice(1));
  } catch {
    return;
  }
  const target = document.getElementById(name);
  if (!target) return;
  if (target.hidden) {
    query.value = '';
    search('');
  }
  target.scrollIntoView();
}

form.addEventListener('submit', event => event.preventDefault());
form.addEventListener('reset', () => { search(''); query.focus(); });
query.addEventListener('input', () => search(query.value));
window.addEventListener('hashchange', followReference);
form.hidden = false;
search(query.value);
followReference();
</script></body></html>
""")


def print_links(index, output):
    """Pin the name printed below each blueprint heading to its Lean line.

    The checked-in guide is built with GUIDE_REVISION set to the branch name.
    Other builds link to the commit they were built from."""
    commit = os.environ.get("GUIDE_REVISION") or subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True
    ).strip()
    base = f"https://github.com/boltzmann-singularities/lean/blob/{commit}"
    names = (ROOT / "blueprint/lean_decls").read_text(encoding="utf-8").splitlines()
    lines = []
    for name in names:
        if name not in index:
            raise SystemExit(f"Blueprint refers to unknown declaration {name}")
        _, _, path, line = index[name]
        lines.append(rf"\proofsource{{{name}}}{{{base}/{path}}}{{{line}}}")
    output.write_text("\n".join(lines) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--html", type=Path, help="also write this HTML index")
    parser.add_argument("--print-links", type=Path, help="write the linked XeLaTeX source index")
    parser.add_argument("--write-audit", action="store_true",
                        help="refresh the public axiom audit and declaration list")
    args = parser.parse_args()
    index = {}
    for path in [*sorted(LIB.rglob("*.lean")), ROOT / "Solution.lean"]:
        for name, info in declarations(path):
            if name in index:
                raise SystemExit(f"Duplicate declaration {name}")
            index[name] = info
    if args.write_audit:
        header = """module

public import Boltzmann
public import Solution

/-!
# Public axiom audit for Theorem 1 and §6

Each explicitly named public declaration supporting `theo:main` and
`sec:consequences` is inspected, including the proof in `Solution.lean`.
Use `python3 scripts/declaration-index.py --write-audit` to update this file.
-/

"""
        names = sorted(index)
        (ROOT / "scripts/audited-declarations.txt").write_text(
            "".join(f"{name}\n" for name in names), encoding="utf-8")
        (LIB / "AxiomAudit.lean").write_text(
            header + "".join(f"#print axioms {name}\n" for name in names),
            encoding="utf-8")
        print(f"Wrote the axiom audit for {len(names)} public declarations.")
        return
    expected = (ROOT / "scripts/audited-declarations.txt").read_text().splitlines()
    if sorted(index) != expected:
        missing = sorted(index.keys() - set(expected))
        stale = sorted(set(expected) - index.keys())
        raise SystemExit(f"Missing from audit: {missing}\nMissing from source: {stale}")
    print(f"Checked documentation and audit coverage for {len(index)} declarations.")
    if args.print_links:
        print_links(index, args.print_links)
        if not args.html:
            return
    check_cross_references(index)
    if args.html:
        write_index(index, args.html)


if __name__ == "__main__":
    main()
