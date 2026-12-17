#!/usr/bin/env python3
"""Compare the independent statement and replay the proof with Lean 4.36 checkers.

Run under `lake env` after building the project. The UTF-8 roots file contains
one Lean declaration name per line, using the output of Name.toString.
"""
import argparse
import hashlib
import json
import os
import re
from pathlib import Path
import subprocess
import tempfile
import sys

ALLOWED = {"Classical.choice", "propext", "Quot.sound"}
REQUIRED = {"Landau.kinetic_focusing_holds", "LandauChallenge.kinetic_focusing",
            "LandauChallenge.exponent_two", "LandauChallenge.exponent_two_holder",
            "LandauChallenge.manuscript", "LandauChallenge.sharpness"}


def name_parts(name):
    """Match strings, escaped strings and numeric components of Name.toString."""
    parts = re.findall(r"«[^»]*»|[^.]+", name)
    if ".".join(parts) != name:
        raise ValueError(f"invalid Lean name {name}")
    return tuple(part[1:-1] if part.startswith("«") else
                 int(part) if part.isascii() and part.isdigit() else part
                 for part in parts)


def inspect_export(path, roots):
    """Check the export's scope and axioms separately from the proof checker."""
    digest = hashlib.sha256()
    names = [()]
    unresolved = {name_parts(name) for name in roots}
    if len(unresolved) != len(roots):
        raise ValueError("duplicate name in roots")
    required = {name_parts(name) for name in REQUIRED}
    axioms = set()
    count = 0
    with path.open("rb") as stream:
        for line in stream:
            digest.update(line)
            # Skip expressions and universe levels of the 4.36 compact format.
            if line.startswith((b'{"app":', b'{"ie":', b'{"il":',
                                b'{"const":', b'{"forallE":')):
                continue
            item = json.loads(line)
            if "in" in item:
                if item["in"] != len(names):
                    raise ValueError("nonconsecutive name IDs in export")
                part = item.get("str") or item["num"]
                parent = names[part["pre"]]
                names.append(parent + (part.get("str", part.get("i")),))
                continue
            if "ie" in item or "il" in item or "meta" in item:
                continue
            kind, obj = next(iter(item.items()))
            if kind == "inductive":
                declarations = obj["types"] + obj["ctors"] + obj["recs"]
            elif kind in ("thm", "def", "opaque", "axiom", "quot"):
                declarations = [obj]
            else:
                raise ValueError(f"unrecognized record {kind}")
            for decl in declarations:
                count += 1
                name = names[decl["name"]]
                if decl.get("isUnsafe") or decl.get("safety", "safe") != "safe":
                    raise ValueError(f"unsafe or partial declaration {name}")
                if kind == "thm":
                    required.discard(name)
                if kind == "axiom":
                    axioms.add(name)
                unresolved.discard(name)
    if unresolved or required:
        raise ValueError(f"missing declarations {list(unresolved | required)[:10]}")
    if axioms != {name_parts(name) for name in ALLOWED}:
        raise ValueError(f"unexpected axiom set {sorted(axioms)}")
    print(f"{len(roots)} project roots in {count} constants. Axioms {sorted(ALLOWED)}")
    print(f"Export SHA-256 {digest.hexdigest()}", flush=True)


def export_statement(statement, env):
    """Export the physical definitions separately from the solution."""
    with statement.open("xb") as export:
        subprocess.run(["leanexport", "Challenge", "--", "LandauChallenge.KineticFocusing",
                        "LandauChallenge.ExponentTwo", "LandauChallenge.Sharpness"],
                       stdout=export, env=env, check=True)


def test_comparison(path, binary, temp, env):
    """Check that a changed definition is rejected for the expected reason."""
    original = Path("Challenge.lean").read_text(encoding="utf-8")
    for name, old, new in [
        ("Equation", "+ 8 * π * f t x v ^ 2", "+ 9 * π * f t x v ^ 2"),
        ("Sharpness", "Mixed σ (initial ε) ↔ σ ≤ 2", "Mixed σ (initial ε) ↔ σ ≤ 3"),
    ]:
        if original.count(old) != 1:
            raise ValueError(f"Expected one occurrence of {old!r} in the original statement")
        # Only the standalone statement is changed. Each control gets a fresh
        # directory and an isolated module search path for the export.
        with tempfile.TemporaryDirectory(dir=temp) as work:
            root = Path(work)
            source = root / "Challenge.lean"
            source.write_text(original.replace(old, new), encoding="utf-8")
            # No warningAsError here. The copy keeps the deliberate proof hole.
            subprocess.run(["lean", "-DautoImplicit=false",
                            "-DrelaxedAutoImplicit=false", "-R", work, "-o",
                            str(source.with_suffix(".olean")), str(source)], check=True, env=env)
            changed = root / "changed.ndjson"
            export_statement(changed, dict(env, LEAN_PATH=work + os.pathsep + env["LEAN_PATH"]))
            result = subprocess.run([str(binary), str(changed), str(path)], env=env,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            msg = f"Const does not match between challenge and target 'LandauChallenge.{name}'"
            if result.returncode != 1 or msg not in result.stdout:
                raise ValueError(f"Unexpected comparison result for {name}: {result.stdout}")
            print(f"Negative control passed. Rejected the change at LandauChallenge.{name}.", flush=True)


def compare_statement(path, temp, env, controls):
    """Compare the entire statement closure, then optionally check for drift."""
    statement = temp / "challenge.ndjson"
    export_statement(statement, env)
    implementation = temp / "compare.c"
    binary = temp / "compare"
    subprocess.run(["lean", "-DwarningAsError=true", "-DautoImplicit=false",
                    "-DrelaxedAutoImplicit=false", "-c", str(implementation),
                    "scripts/Compare.lean"], check=True, env=env)
    subprocess.run(["leanc", "-O1", "-o", str(binary), str(implementation),
                    "-lLake", "-lLeanExport"], check=True, env=env)
    subprocess.run([str(binary), str(statement), str(path)], check=True, env=env)
    if controls:
        test_comparison(path, binary, temp, env)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("roots", type=Path)
    parser.add_argument("--keep", type=Path, help="save the export to a new file")
    parser.add_argument("--negative-controls", action="store_true",
                        help="also test two deliberate changes in temporary problem copies")
    parser.add_argument("--paranoid", action="store_true",
                        help="run Lake's complete six-checker suite in Bubblewrap")
    args = parser.parse_args()
    roots = args.roots.read_text(encoding="utf8").splitlines()
    if not REQUIRED.issubset(roots) or any(not r or r.startswith("--") for r in roots):
        raise ValueError("invalid or incomplete project roots")
    env = dict(os.environ, LEAN_ABORT_ON_PANIC="1")
    with tempfile.TemporaryDirectory() as temp:
        path = args.keep or Path(temp) / "project.ndjson"
        with path.open("xb") as export:
            subprocess.run(["leanexport", "Landau", "Solution", "--", *roots],
                           stdout=export, env=env, check=True)
        inspect_export(path, roots)
        compare_statement(path.resolve(), Path(temp), env, args.negative_controls)
        if args.paranoid:
            subprocess.run(["lake", "check", "--paranoid", "--from-export=" + str(path.resolve())],
                           env=env, check=True)
            return
        # Checkers share a read-only export but use separate implementations.
        with subprocess.Popen(["lean4lean", "--import", str(path.resolve())], env=env) as lean:
            subprocess.run([sys.executable, "-I", str(Path(__file__).with_name("nanoda.py")),
                            str(path.resolve())], env=env, check=True)
            code = lean.wait()
            if code != 0:
                raise subprocess.CalledProcessError(code, lean.args)
        print("Accepted by Lean4Lean and NanoDa.")


if __name__ == "__main__":
    main()
