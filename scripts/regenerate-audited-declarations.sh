#!/usr/bin/env bash
# Refresh both the named axiom checks and the allowlist of declarations.
# The source index also checks for duplicate names and missing docstrings.
set -euo pipefail
project_root=$(cd -- "$(dirname -- "$0")/.." && pwd -P)
cd "$project_root"
exec python3 -I scripts/declaration-index.py --write-audit
