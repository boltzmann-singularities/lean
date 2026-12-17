#!/usr/bin/env python3
"""Validate the two registry documents using the published, revision-pinned schemas.

Requires PyYAML and jsonschema. Run from the repository root. Only the public
schemas are downloaded. No local metadata or source is sent for validation.
"""
from hashlib import sha256
import json
from pathlib import Path
from runpy import run_path
import subprocess
import sys

import jsonschema
import yaml


FORMALIZATION = ("mathlib-initiative/formalization.yaml/"
                 "99c678e569c7c4c0772db297c5ddd5e4c9b6322e/schema/v0.4.schema.json")
CITATION = ("citation-file-format/citation-file-format/"
            "396f738fb025b1d8acdb02a56ffc923f95dc8999/schema.json")


def validate(path, schema_path):
    document = yaml.safe_load(Path(path).read_text(encoding="utf-8"))
    url = "https://raw.githubusercontent.com/" + schema_path
    schema = json.loads(subprocess.check_output(
        ["curl", "--fail", "--silent", "--show-error", "--retry", "3", "--max-time", "40", url]
    ))
    jsonschema.Draft7Validator.check_schema(schema)
    jsonschema.Draft7Validator(schema).validate(document)
    print(f"Validated {path} against {url}")
    return document


def require(condition, label):
    if not condition:
        sys.exit(f"Inconsistent metadata for {label}")


def main():
    citation = validate("CITATION.cff", CITATION)
    project = validate("formalization.yaml", FORMALIZATION)
    paper, = project["sources"]
    manuscript, = Path("manuscript").glob("*.tex")
    require(paper["location"] == manuscript.as_posix(), "manuscript path")
    digest = sha256(manuscript.read_bytes()).hexdigest()
    require(paper["id"] == f"sha256:{digest}", "manuscript checksum")
    status = project["status"]
    require(project["version"] == "v0.4", "metadata version")
    require(project["project"]["license"] == citation["license"], "licence")
    require(status["sorry_count"] == status["sorry_in_definitions"] == 0, "proof holes")
    config = json.loads(Path("comparator.json").read_text(encoding="utf-8"))
    permitted = {"propext", "Classical.choice", "Quot.sound"}
    require(set(config["permitted_axioms"]) == set(status["axioms"]) == permitted, "axioms")
    require(config["challenge_module"] == "Challenge", "challenge")
    require(config["solution_module"] == "Solution", "solution")
    audited = set(Path("scripts/audited-declarations.txt").read_text().splitlines())
    results = status["main_results"]
    require({r["declaration"] for r in results} == set(config["theorem_names"]), "targets")
    for result in results:
        name = result["declaration"]
        require(name in audited and result["file"] == "Solution.lean", name)
        require(result["comparator_config"] == "comparator.json", name)
        require(set(result["axioms"]) <= permitted and result["sorry_count"] == 0, name)
    declarations = run_path("scripts/declaration-index.py")["declarations"]
    for item in project["alignment"]["statements"]:
        name = item["lean"]
        source = Path(*item["module"].split(".")).with_suffix(".lean")
        require(name in audited and item["status"] == "proved", name)
        # Account for declarations written with a qualified name inside a namespace.
        info = dict(declarations(source.resolve())).get(name)
        require(info is not None and info[0] == "theorem", f"{name} in {source}")
    print("Comparator, axiom lists, proved declarations and alignment are consistent.")


if __name__ == "__main__":
    main()
