#!/usr/bin/env bash
# Generate the local proof guide and refresh the checked-in reading aids.
set -euo pipefail
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
cd "$root"
for cmd in leanblueprint dot latexmk xelatex pdfinfo; do
  command -v "$cmd" >/dev/null || { echo "Missing $cmd. See blueprint/README.md." >&2; exit 1; }
done
scripts/check_blueprint.py --write
scripts/module_map.py --write
scripts/proof_map.py --write
leanblueprint pdf
leanblueprint web
scripts/source_links.py
scripts/check_blueprint.py
scripts/check_render.py
cp blueprint/print/print.pdf docs/ProofGuide.pdf
