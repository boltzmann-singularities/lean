#!/usr/bin/env bash
# Replay the library's public declarations, including the proofs outside
# Solution's dependency closure. See verify-comparator.sh for the separate
# sandboxed comparison against the standalone problem.
set -euo pipefail
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
cd "$root"

if [[ $# -gt 1 || ( $# -eq 1 && $1 != --paranoid ) ]]; then
  echo "usage: scripts/verify-library.sh [--paranoid]" >&2
  exit 2
fi
if ! command -v bwrap >/dev/null; then
  echo "Bubblewrap is required to run the external proof checkers." >&2
  exit 2
fi
if [[ -z ${COMPARATOR_BWRAP:-} && ! -d /run/user ]]; then
  export COMPARATOR_BWRAP="$root/scripts/comparator-bwrap"
fi

# The local export is made from the same trusted checkout as the audit.
# Listing the roots explicitly selects their exact transitive closure,
# avoiding unrelated declarations imported from the toolchain and Mathlib.
python3 -I scripts/declaration-index.py
scripts/lake build --wfail
scripts/lake exe checkdecls scripts/audited-declarations.txt
mapfile -t roots < scripts/audited-declarations.txt
printf 'Exporting %s public declarations and their dependencies.\n' "${#roots[@]}"
export_file=$(mktemp "${TMPDIR:-/tmp}/boltzmann-soft-library.XXXXXX")
trap 'rm -f -- "$export_file"' EXIT
scripts/lake env leanexport BoltzmannSoft Solution -- "${roots[@]}" > "$export_file"
scripts/lake check --from-export "$export_file" "$@"
