#!/usr/bin/env bash
# Optional full-library replay. The ordinary audit and Comparator serve
# different purposes and should also be run (see README.md).
set -euo pipefail
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
cd "$root"
lake="$root/scripts/lake"

# The native exporter follows every dependency of each audited name.
# Giving these roots explicitly keeps unused compiler implementations
# and unrelated imports out of the proof export.
python3 -I scripts/declaration-index.py
"$lake" build --wfail
"$lake" exe checkdecls scripts/audited-declarations.txt
mapfile -t roots < scripts/audited-declarations.txt
(( ${#roots[@]} > 0 )) || exit 1
export_file=$(mktemp "${TMPDIR:-/tmp}/boltzmann-proof.XXXXXXXX.ndjson")
trap 'rm -f -- "$export_file"' EXIT
echo "Exporting ${#roots[@]} declarations with their transitive dependencies."
"$lake" env leanexport Boltzmann Solution -- "${roots[@]}" > "$export_file"

# Use the same sandbox fallback as the standalone comparison.
if [[ ! -d /run/user && -z "${COMPARATOR_BWRAP:-}" && -x /usr/bin/bwrap ]]; then
  export COMPARATOR_BWRAP="$root/scripts/bwrap-private-run"
fi
"$lake" check --paranoid --from-export="$export_file"
