#!/usr/bin/env python3
"""Source hygiene, import coverage, pins and reproducible declaration lists."""

import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
PIN = "v4.36.0"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
SURFACE = {"Landau", "Challenge", "Solution", "Check", "AxiomAudit", "CheckDecls"}
FORBIDDEN = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|axioms|constant|constants|opaque|unsafe|"
    r"extern|partial|implemented_by|native_decide|lcProof|unsafeCast|ofReduceBool|"
    r"ofReduceNat|trustCompiler|run_tac|run_cmd|elab_rules|initialize)\b|#(?:eval|exit)\b"
)


def require(cond, reason):
    if not cond:
        raise SystemExit(reason)


def read(name):
    return (ROOT / name).read_text(encoding="utf-8")


def code_only(src):
    """Skip line comments, nested Lean block comments and literal strings."""
    out = list(src)
    i, depth, string = 0, 0, False
    # Retain indices so diagnostics can always refer to original line numbers.
    while i < len(src):
        if depth:
            if src.startswith("/-", i):
                out[i:i + 2] = "  "
                i, depth = i + 2, depth + 1
            elif src.startswith("-/", i):
                out[i:i + 2] = "  "
                i, depth = i + 2, depth - 1
            else:
                if src[i] != "\n":
                    out[i] = " "
                i += 1
        elif string:
            if src[i] == "\\":
                out[i:i + 2] = "  "
                i += 2
            else:
                string = src[i] != '"'
                if src[i] != "\n":
                    out[i] = " "
                i += 1
        elif src.startswith("--", i):
            j = src.find("\n", i)
            if j < 0:
                j = len(src)
            out[i:j] = " " * (j - i)
            i = j
        elif src.startswith("/-", i):
            out[i:i + 2] = "  "
            i, depth = i + 2, 1
        else:
            if src[i] == '"':
                string, out[i] = True, " "
            i += 1
    require(not depth and not string, "Unterminated Lean comment or string")
    return "".join(out)


def check_pins():
    require(read("lean-toolchain").strip() == "leanprover/lean4:" + PIN,
            "Wrong Lean version")
    deps = json.loads(read("lake-manifest.json"))["packages"]
    deps = [p for p in deps if not p["inherited"]]
    require(len(deps) == 1 and deps[0]["name"] == "mathlib" and
            deps[0]["inputRev"] == PIN and deps[0]["rev"] == MATHLIB,
            "The manifest must pin Mathlib as the only direct dependency")
    lake = read("lakefile.toml")
    require(lake.count("[[require]]") == 1 and f'rev = "{PIN}"' in lake and
            "autoImplicit = false" in lake and "relaxedAutoImplicit = false" in lake,
            "Unexpected dependencies or implicit settings")


def check_modules():
    files = [*ROOT.glob("*.lean"), *(ROOT / "Landau").rglob("*.lean"),
             *(ROOT / "scripts").glob("*.lean")]
    modules = {'.'.join(p.relative_to(ROOT).with_suffix('').parts): p for p in files}
    require({n for n in modules if '.' not in n} == SURFACE,
            "Unexpected or missing top-level modules")
    checks = {"scripts.Compare", "scripts.StatementTests"}
    require(checks.issubset(modules), "Missing tools for comparing or testing the statement")
    graph = {}
    total = 0
    for mod, path in sorted(modules.items()):
        require(not path.is_symlink(), f"Symlink: {path}")
        src = read(path)
        n = len(src.splitlines())
        require(n <= 10000 and src.startswith("module\n") and re.search(r"^/-!\s*# ", src, re.M),
                f"{mod}: missing module header, title, or too many lines")
        if mod.startswith("Landau."):
            total += n
            require("@[expose] public section" in src, f"{mod}: missing public section")
        code = code_only(src)
        if mod == "Challenge":
            # The comparator input ends in the single proof hole that Solution.lean fills.
            require(len(re.findall(r"\bsorry\b", code)) == 1 and
                    re.search(r"^theorem manuscript : [^\n]*:= by\n  sorry\n\nend LandauChallenge\s*\Z",
                              code, re.M),
                    "Challenge.lean must end in exactly one deliberate sorry")
            code = re.sub(r"\bsorry\b", "     ", code)
        hit = FORBIDDEN.search(code.replace("#print axioms ", " " * 14))
        if hit:
            line = code.count("\n", 0, hit.start()) + 1
            raise SystemExit(f"{path}:{line}: forbidden token {hit[0]}")
        imports = re.findall(r"^(?:public )?import (\S+)\s*$", code, re.M)
        require(len(imports) == len(re.findall(r"\bimport\b", code)), f"{mod}: import syntax")
        graph[mod] = set()
        if mod == "scripts.StatementTests":
            require(imports == ["Challenge"], "Tests must be independent of the proof")
        for dep in imports:
            if dep.startswith("Mathlib."):
                continue
            if mod == "CheckDecls" and dep in ("Lean", "Lean.Replay"):
                continue
            if mod == "scripts.Compare" and dep in ("Lake.Check.Axioms", "Lake.Check.Compare"):
                continue
            require(mod != "Challenge" and dep in modules, f"{mod}: unexpected import {dep}")
            if mod.startswith("Landau"):
                require(dep.startswith("Landau."), f"{mod}: import outside library")
            graph[mod].add(dep)
        if mod.startswith("Landau.") or mod in {"Challenge", "Solution"}:
            for m in re.finditer(r"^(?:(?:@\[[^\n]*?\]|noncomputable|protected)\s+)*"
                                 r"(?:theorem|lemma|def|structure|inductive|class|abbrev)\s+(\S+)",
                                 code, re.M):
                require(src[:m.start()].rstrip().endswith("-/"), f"{mod}.{m[1]} needs a docstring")
    seen, todo = set(), ["Landau"]
    while todo:
        item = todo.pop()
        if item not in seen:
            todo.extend(graph[item])
            seen.add(item)
    missing = set(modules) - SURFACE - checks - seen
    require(not missing, f"Unreachable modules: {sorted(missing)}")
    require(graph["Solution"] == {"Landau.ChallengeStatement.Main"} and
            "Landau.ChallengeStatement.Statement" in graph["Landau.ChallengeStatement.Main"],
            "Solution must use the library copy of the standalone statement")
    require(all("Challenge" not in deps for mod, deps in graph.items()
                if mod != "scripts.StatementTests"),
            "Only the statement tests may import the comparator input")
    print(f"Checked {len(seen) - 1} library modules ({total:,} lines), standalone problem and proof.")


def render(name, text, write):
    if write:
        (ROOT / name).write_text(text, encoding="utf-8")
    else:
        require(read(name) == text, f"{name} out of date. Run scripts/check_sources.py --write")


def check_lists(write):
    names = read("scripts/audited-declarations.txt").splitlines()
    require(names and len(names) == len(set(names)) and
            all(re.fullmatch(r"Landau(?:Challenge)?\.[\w.₀₁₂₃₄₅₆₇₈₉'⁻]+", x) for x in names),
            "Expected distinct, fully qualified Lean declarations")
    for path, title, cmd in [
        ("Check.lean", "Selected statements and their types", "#check"),
        ("AxiomAudit.lean", "Axioms of the selected statements", "#print axioms"),
    ]:
        header = ("module\n\npublic import Landau\npublic import Solution\n\n"
                  f"/-!\n# {title}\n\n"
                  "Generated from `scripts/audited-declarations.txt` by `scripts/check_sources.py`.\n"
                  "-/\n\n")
        render(path, header + "".join(f"{cmd} {name}\n" for name in names), write)
    print(f"Checked matching type and axiom queries for {len(names)} declarations.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the two query files")
    options = parser.parse_args()
    check_pins()
    check_lists(options.write)
    check_modules()


if __name__ == "__main__":
    main()
