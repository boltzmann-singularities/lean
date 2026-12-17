#!/usr/bin/env bash
# Run from a checkout or an extracted source archive. No network publication.
set -euo pipefail
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
cd "$root"

# Let Lake choose the search path for this checkout. Avoid mixing in a
# second copy of the same modules from a user's surrounding project.
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
if [[ $# -gt 1 || ($# -eq 1 && "$1" != "--independent" && "$1" != "--paranoid") ]]; then
  echo "Usage: scripts/audit.sh [--independent|--paranoid]" >&2
  exit 2
fi
logs=.lake/audit
mkdir -p "$logs"

scripts/check_sources.py
# `Challenge.lean` states the results with Mathlib notions.
# `Landau/ChallengeStatement/Statement.lean` must repeat those definitions character for
# character, and `Solution.lean` must state the theorem with the Challenge's text.
python3 -I scripts/check-challenge-text.py \
  Challenge.lean Landau/ChallengeStatement/Statement.lean Solution.lean
scripts/check_blueprint.py
scripts/module_map.py
scripts/proof_map.py
scripts/check_docs.py
scripts/lake build --wfail Landau Solution checkdecls
# `Challenge.lean` ends in the deliberate `sorry` that `Solution.lean` replaces, so
# it is built without `--wfail`. The build must succeed with that single warning.
challenge_log=$(scripts/lake build Challenge 2>&1) || { printf '%s\n' "$challenge_log" >&2; exit 1; }
if [[ $(printf '%s\n' "$challenge_log" | grep -c '^warning: ') != 1 ]] \
    || ! printf '%s\n' "$challenge_log" | grep -q "^warning: Challenge.lean:.*declaration uses \`sorry\`"; then
  echo "Challenge.lean must build with exactly one warning, its deliberate sorry" >&2
  exit 1
fi
for query in Check AxiomAudit scripts/StatementTests; do
  log="$logs/${query##*/}.log"
  if ! scripts/lean -DautoImplicit=false -DrelaxedAutoImplicit=false \
      -DwarningAsError=true "$query.lean" >"$log" 2>&1; then
    cat "$log" >&2
    exit 1
  fi
done

echo "The standalone statement tests passed."

python3 -I - "$logs/AxiomAudit.log" <<'PY'
from pathlib import Path
import re
import sys

expected = Path("scripts/audited-declarations.txt").read_text().splitlines()
report = Path(sys.argv[1]).read_text()
rows = re.findall(r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", report)
if [n for n, _ in rows] != expected:
    raise SystemExit("The axiom report and the declaration list differ")
allowed = {"Quot.sound", "Classical.choice", "propext"}
for name, deps in rows:
    unexpected = {n.strip() for n in deps.split(",") if n.strip()} - allowed
    if unexpected:
        raise SystemExit(f"{name} uses unexpected axioms {unexpected}")
print(f"Verified the types and axiom reports of {len(rows)} declarations.")
PY

scripts/lake exe runLinter Landau Challenge Solution
scripts/lake env .lake/build/bin/checkdecls --roots-file "$logs/roots.txt" \
  scripts/audited-declarations.txt blueprint/lean_decls

if [[ $# == 1 ]]; then
  options=()
  if [[ "$1" == "--paranoid" ]]; then options=(--paranoid); fi
  scripts/lake env python3 -I scripts/replay.py "$logs/roots.txt" "${options[@]}"
fi
