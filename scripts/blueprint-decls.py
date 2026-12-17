#!/usr/bin/env python3
"""Collect the Lean declaration names referenced by the blueprint.

Reads every ``\\lean{...}`` annotation under ``blueprint/src`` and prints the
sorted, duplicate-free list of names, one per line.  ``blueprint/lean_decls``
is the committed copy of this list; the release gate regenerates it and fails
if it differs, then checks every name against the built library with
``lake exe checkdecls blueprint/lean_decls``.
"""
import pathlib
import re
import sys

root = pathlib.Path(__file__).resolve().parent.parent / "blueprint" / "src"
node = re.compile(
    r"\\begin\{(definition|lemma|theorem|proposition|corollary|proof)\}"
    r"(.*?)\\end\{\1\}", re.DOTALL
)


def entries(body, command):
    for group in re.findall(r"\\" + command + r"\{([^}]*)\}", body):
        for item in group.split(","):
            if item.strip():
                yield item.strip()


def check_graph(graph):
    """Reject dangling dependency edges and cycles, including edges from proofs."""
    done = set()

    def visit(label, path):
        if label in done:
            return
        if label in path:
            raise SystemExit("Circular blueprint dependency: " + " -> ".join(path + [label]))
        if label not in graph:
            raise SystemExit(f"Unknown blueprint dependency {label} from {path[-1]}")
        for target in sorted(graph[label]):
            visit(target, path + [label])
        done.add(label)

    for label in graph:
        visit(label, [])


def check_includes(parents, folder):
    files = sorted((root / folder).rglob("*.tex"))
    expected = [p.relative_to(root).with_suffix("").as_posix() for p in files]
    included = []
    for path in parents:
        text = re.sub(r"(?<!\\)%.*", "", path.read_text(encoding="utf-8"))
        included.extend(entries(text, "input"))
    if not files or sorted(included) != sorted(expected):
        raise SystemExit(f"Each file in {folder}/ must be included exactly once.")
    return files


def main():
    names, graph = set(), {}
    chapters = check_includes([root / "content.tex"], "chapters")
    check_includes(chapters, "sections")
    for tex in sorted(root.rglob("*.tex")):
        text = re.sub(r"(?<!\\)%.*", "", tex.read_text(encoding="utf-8"))
        if re.search(r"\\(?:uses|lean)\{[\s,]*\}", text):
            raise SystemExit(f"{tex}: empty declaration or dependency list")
        names.update(entries(text, "lean"))
        pending = None
        for match in node.finditer(text):
            kind, body = match.groups()
            if kind == "proof":
                if not pending:
                    raise SystemExit(f"{tex}: proof without a statement")
                label, pending = pending, None
            else:
                if pending:
                    raise SystemExit(f"{tex}: missing proof of {pending}")
                labels = list(entries(body, "label"))
                if len(labels) != 1 or labels[0] in graph:
                    raise SystemExit(f"{tex}: missing or duplicate node label {labels}")
                label = labels[0]
                if not any(entries(body, "lean")):
                    raise SystemExit(f"{tex}: missing Lean reference for {label}")
                graph[label] = set()
                if kind != "definition":
                    pending = label
            if r"\leanok" not in body:
                raise SystemExit(f"{tex}: missing Lean confirmation for {label} ({kind})")
            graph[label].update(entries(body, "uses"))
        if pending:
            raise SystemExit(f"{tex}: missing proof of {pending}")
    if not graph or not names:
        raise SystemExit("The blueprint has no nodes or Lean references.")
    check_graph(graph)
    sys.stdout.write("".join(n + "\n" for n in sorted(names)))


if __name__ == "__main__":
    main()
