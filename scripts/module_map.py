#!/usr/bin/env python3
"""Check or regenerate the review index of Lean modules and direct imports."""

import argparse
from collections import defaultdict
from pathlib import Path
import re

from check_sources import code_only
from source_links import declaration_map

ROOT = Path(__file__).resolve().parents[1]
TARGET = ROOT / "docs" / "MODULE_MAP.md"
ENTRIES = [
    ("Standalone problem", "LandauChallenge.KineticFocusing", "LandauChallenge.kinetic_focusing"),
    ("Remark 2", "LandauChallenge.ExponentTwo", "LandauChallenge.exponent_two"),
    ("Endpoint sharpness", "LandauChallenge.Sharpness", "LandauChallenge.sharpness"),
    ("Theorem 1", "Landau.KineticFocusing", "Landau.kinetic_focusing_holds"),
    ("Moving solution", "Landau.Controlled", "Landau.exists_controlled"),
    ("Physical solution", "Landau.FocusingSolution", "Landau.kinetic_focusing"),
    ("Further conclusions", "Landau.FurtherConclusions", "Landau.kinetic_focusing_full"),
    ("Explicit bounds", "Landau.QuantitativeFocusing", "Landau.kinetic_focusing_with_bounds"),
]
ROUTES = {
    "Delayed evolution": "Construction.Existence Approximation.Steps Approximation.Slab "
                         "Approximation.Columns Linear.Forced Galerkin.Main",
    "Uniform estimates": "Construction.Existence Bernstein.Bootstrap Bernstein.Higher "
                         "Bernstein.Comparison Bernstein.Input",
    "Nonlinear limit": "MainTheorem Construction.Existence Limit.Equation Limit.Collision",
    "Conservation": "MainTheorem Conservation.Main Conservation.Time Conservation.Local",
    "Hydrodynamic limits": "Main Construction.Classical Construction.Equation Hydro.Main",
    "Uniqueness": "MainTheorem Focusing.Main Uniqueness.Main Uniqueness.Comparison",
    "Terminal trace": "Focusing.Main Focusing.Cusp Data.Trace Data.TraceC1 Data.FocusTrace",
    "Time singularity": "Focusing.Scale Singularity.Consequences Singularity.TimeLaw "
                        "Singularity.Curvature",
    "Hessian asymptotics": "Focusing.Main Singularity.MixedLimit Singularity.ProductLimits "
                           "Singularity.Translation",
    "Quantitative bounds": "Bundled Numeric.Dissipation Numeric.Main Consequences MainTheorem",
    "Separate Euler construction": "Linear.Existence Linear.Residual Linear.Regularity "
                                   "Linear.Derivative Linear.Compactness",
}
TOP = "Top level"
TOPICS = {
    TOP: "Profile, operators, theorem statements and proofs",
    "Approximation": "Delayed equation and method of steps",
    "Bernstein": "Maximum principle, commutators and uniform derivative estimates",
    "Coefficient": "Differentiation and bounds for the cutoff and uncut matrices",
    "Conservation": "Collision invariants, divergence form, local laws and global conservation",
    "Construction": "Moving coordinates, physical equation and nonlinear existence",
    "Data": "Analytic initial data, weighted estimates, entropy and the trace",
    "Diffusion": "Coulomb matrix, positivity and differentiability",
    "Exterior": "Hydrodynamic limits away from the focus",
    "Focusing": "Time singularity, spatial Hessian and cusp",
    "Galerkin": "Fourier projections, energy estimates and linear existence",
    "Hydro": "Focusing scales, velocity moments and limiting fields",
    "Joint": "Joint space and time smoothness through the initial time",
    "Kernel": "Scalar Coulomb potentials and localisation estimates",
    "Limit": "Compactness and convergence of the delayed approximations",
    "Linear": "Time slabs, forced evolution and the separate symmetric Euler construction",
    "Maxwellian": "Local Maxwellian example and collision cancellation",
    "Numeric": "Explicit amplitude threshold and constants",
    "Sharp": "Matching upper and lower bounds for the derivative norms",
    "Singularity": "Curvature, leading asymptotics and trace regularity",
    "Sobolev": "Fourier H², bounded derivatives and continuous trajectories",
    "Threshold": "Critical exponent for the free collision integral",
    "Uniqueness": "Comparison and rotation invariance",
}


def modules():
    """Read the library directly, including files awaiting an umbrella import."""
    titles, imports = {}, {}
    library = ROOT / "Landau"
    for path in sorted(library.rglob("*.lean")):
        name = ".".join(path.relative_to(library).with_suffix("").parts)
        text = path.read_text(encoding="utf-8")
        title = re.search(r"^/-!\s*# (.+)", text, re.M)
        if not title:
            raise SystemExit(f"Missing module title in {path}")
        titles[name] = title[1].strip().replace("|", r"\|")
        header = code_only(text[:title.start()])
        imports[name] = re.findall(r"^(?:public )?import Landau\.(\S+)\s*$", header, re.M)
    return titles, imports


def anchor(name):
    return "mod-" + name.lower().replace(".", "-")


def jump(name, group=None):
    label = name.removeprefix(f"{group}.")
    if group and group != TOP and "." not in name:
        label = f"Landau.{name}"
    return f"[{label}](#{anchor(name)})"


def render(titles, imports):
    locations = declaration_map(ROOT)

    def declaration(name):
        path, number = locations[name]
        return f"[`{name}`](../{path}#L{number})"

    users, groups = defaultdict(list), defaultdict(list)
    for name in sorted(titles):
        groups[name.split(".", 1)[0] if "." in name else TOP].append(name)
        for dep in imports[name]:
            if dep not in titles:
                raise SystemExit(f"Missing module Landau.{dep} imported by Landau.{name}")
            users[dep].append(name)

    lines = [
        "# Landau module map", "",
        "## Entry points", "",
        "The [standalone statement](../Challenge.lean) imports only Mathlib.",
        "Its [proof](../Solution.lean) applies the library translation of the quantitative result.",
        "[Landau.lean](../Landau.lean) collects the library modules.", "",
        "| Result | Statement or structure | Proof |", "| --- | --- | --- |",
    ]
    for topic, statement, proof in ENTRIES:
        lines.append(f"| {topic} | {declaration(statement)} | {declaration(proof)} |")

    lines += ["", "## Proof routes", "",
              "Each arrow follows a direct import. Select a module to see its source and neighbours.", ""]
    for topic, route in ROUTES.items():
        names = route.split()
        for name, dep in zip(names, names[1:]):
            if dep not in imports[name]:
                raise SystemExit(f"Update the {topic} route. {name} no longer imports {dep}.")
        lines.append(f"- **{topic}** · " + " → ".join(map(jump, names)))

    order = sorted(groups, key=lambda group: (group != TOP, group))
    lines += ["", "## Groups", "",
              f"The {len(titles)} modules under [Landau/](../Landau/) are grouped by directory.",
              "The first column in each group opens the Lean source. The final two columns",
              "link to direct imports and importers within the library. Links within a group",
              "omit the common directory prefix.", "",
              "| Group | Modules | Subject |", "| --- | ---: | --- |"]
    for group in order:
        slug = group.lower().replace(" ", "-")
        lines.append(f"| [{group}](#{slug}) | {len(groups[group])} | {TOPICS.get(group, '—')} |")

    for group in order:
        lines += ["", f"### {group}", "",
                  "| Module | Title | Imports | Imported by |", "| --- | --- | --- | --- |"]
        for name in groups[group]:
            source = f'[`{name.removeprefix(group + ".")}`](../Landau/{name.replace(".", "/")}.lean)'
            deps = ", ".join(jump(dep, group) for dep in imports[name]) or "—"
            refs = ", ".join(jump(user, group) for user in users[name]) or "—"
            lines.append(f'| <a name="{anchor(name)}"></a>{source} | {titles[name]} | {deps} | {refs} |')
        lines += ["", "[Back to groups](#groups)"]
    lines += ["", "Generated by [scripts/module_map.py](../scripts/module_map.py).",
              "Run `scripts/module_map.py --write` to refresh this index.", ""]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate docs/MODULE_MAP.md")
    args = parser.parse_args()
    titles, imports = modules()
    text = render(titles, imports)
    if args.write:
        TARGET.parent.mkdir(exist_ok=True)
        TARGET.write_text(text, encoding="utf-8")
    elif not TARGET.is_file() or TARGET.read_text(encoding="utf-8") != text:
        raise SystemExit("docs/MODULE_MAP.md out of date. Run scripts/module_map.py --write")
    print(f"{'Indexed' if args.write else 'Checked'} {len(titles)} modules "
          f"and {sum(map(len, imports.values()))} direct library imports.")


if __name__ == "__main__":
    main()
