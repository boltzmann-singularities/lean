#!/usr/bin/env python3
"""Cross-check the audit list against the library and optionally render a source index.

The project uses one column-zero header per public declaration, immediately
after its docstring. This check complements the check against the compiled
environment. The HTML anchors match the links emitted by leanblueprint.
"""
import argparse
from html import escape
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / "BoltzmannSoft"
HEADER = re.compile(
    r"^(?:(?:public|protected|noncomputable) )*"
    r"(def|abbrev|instance|structure|inductive|class|theorem|lemma) (\S+)"
)
SCOPE = re.compile(r"^(namespace|end) (\S+)")


def declarations(path):
    lines = path.read_text(encoding="utf-8").splitlines()
    namespaces = []
    for i, line in enumerate(lines):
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
        name = ".".join([*namespaces, short_name])
        first = i - 1
        while first >= 0 and not lines[first].startswith("/--"):
            first -= 1
        doc = "\n".join(lines[first:i]).strip()
        if first < 0 or not doc.endswith("-/") or "-/" in doc[:-2]:
            raise SystemExit(f"{path}:{i+1}: missing docstring for {name}")
        yield name, (kind, doc[3:-2].strip(), path.relative_to(ROOT), i + 1)


def check_cross_references(index):
    """Require every table entry to cite the right file and an audited name."""
    modules = {file for _, _, file, _ in index.values() if file.parts[0] == LIB.name}
    module_map = ROOT / "docs/MODULE_MAP.md"
    text = module_map.read_text(encoding="utf-8")
    for file in sorted(modules):
        name = ".".join(file.with_suffix("").parts)
        link = f"[`{name}`](../{file})"
        if text.count(link) != 1:
            raise SystemExit(f"Expected one module-map link for {name}")
    expected_files = modules | {LIB.relative_to(ROOT) / "AxiomAudit.lean"}
    links = re.findall(r"\]\(\.\./(BoltzmannSoft/[^)]+\.lean)\)", text)
    if set(map(Path, links)) != expected_files or len(links) != len(expected_files):
        raise SystemExit("Duplicate, missing or stale module map entries.")
    deviations = (ROOT / "DEVIATIONS.md").read_text(encoding="utf-8")
    anchors = re.findall(r'<a id="([^"]+)"></a>', deviations)
    if len(anchors) != len(set(anchors)):
        raise SystemExit("Duplicate deviation identifier.")
    for name, file in re.findall(r"\[`([\w.]+)`\]\(([^)]+\.lean)\)", deviations):
        full = name if name.startswith("BoltzmannSoftChallenge.") else f"{LIB.name}.{name}"
        if full not in index or str(index[full][2]) != file:
            raise SystemExit(f"DEVIATIONS.md: check name or file for {full}")
    hits = set()
    table = (ROOT / "CORRESPONDENCE.md").read_text(encoding="utf-8")
    for line, row in enumerate(table.splitlines(), 1):
        if not row.startswith("| ") or row.startswith("| Source |"):
            continue
        cells = [cell.strip() for cell in row.strip("|").split("|")]
        if len(cells) != 5:
            raise SystemExit(f"CORRESPONDENCE.md:{line}: expected five columns")
        _, names, files, status, notes = cells
        if status not in {"`proved`", "`proved*`", "`definition`", "`not formalised`"}:
            raise SystemExit(f"CORRESPONDENCE.md:{line}: unknown status {status}")
        for anchor in re.findall(r"\(DEVIATIONS\.md#([^)]+)\)", notes):
            if anchor not in anchors:
                raise SystemExit(f"CORRESPONDENCE.md:{line}: unknown deviation {anchor}")
        if status == "`not formalised`":
            continue
        if status == "`proved*`" and "(DEVIATIONS.md#" not in notes:
            raise SystemExit(f"CORRESPONDENCE.md:{line}: missing deviation")
        cited = re.findall(r"`([^`]+)`", names)
        if not cited:
            raise SystemExit(f"CORRESPONDENCE.md:{line}: no declarations")
        for name in cited:
            full = name if name.startswith("BoltzmannSoftChallenge.") else f"{LIB.name}.{name}"
            if full not in index or f"]({index[full][2]})" not in files:
                raise SystemExit(f"CORRESPONDENCE.md:{line}: check name or file for {full}")
            hits.add(full)
    if not hits:
        raise SystemExit("Empty correspondence table")
    print(f"Found {len(modules)} modules and {len(hits)} distinct correspondence citations.")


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
<title>Declaration index · BoltzmannSoft</title>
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--html", type=Path, help="also write this HTML index")
    args = parser.parse_args()
    index = {}
    for path in [*sorted(LIB.rglob("*.lean")), ROOT / "Solution.lean"]:
        for name, info in declarations(path):
            if name in index:
                raise SystemExit(f"Duplicate declaration {name}")
            index[name] = info
    expected = (ROOT / "scripts/audited-declarations.txt").read_text().splitlines()
    if sorted(index) != expected:
        missing = sorted(index.keys() - set(expected))
        stale = sorted(set(expected) - index.keys())
        raise SystemExit(f"Missing from audit: {missing}\nMissing from source: {stale}")
    print(f"Checked documentation and audit coverage for {len(index)} declarations.")
    check_cross_references(index)
    if args.html:
        write_index(index, args.html)


if __name__ == "__main__":
    main()
