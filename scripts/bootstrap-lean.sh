#!/usr/bin/env bash
# Install the exact project toolchain without changing the user's default.
set -euo pipefail
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
cd "$root"
toolchain=$(tr -d '[:space:]' < lean-toolchain)
if [[ "$toolchain" != leanprover/lean4:v4.36.0 ]]; then
  echo "Unexpected lean-toolchain. Review the compiler and Mathlib pins." >&2
  exit 1
fi
python3 -I - <<'PY'
import json
from pathlib import Path

manifest = json.loads(Path("lake-manifest.json").read_text(encoding="utf-8"))
mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
if (mathlib["inputRev"] != "v4.36.0" or
        mathlib["rev"] != "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"):
    raise SystemExit("Unexpected Mathlib revision in lake-manifest.json")
PY

if ! command -v elan >/dev/null 2>&1 && command -v lean >/dev/null 2>&1 &&
    command -v lake >/dev/null 2>&1 && [[ "$(lean --version)" == "Lean (version ${toolchain##*:v},"* ]]; then
  exec scripts/lake exe cache get
fi
if [[ -x "$root/.toolchains/elan/bin/elan" ]] || ! command -v elan >/dev/null 2>&1; then
  export ELAN_HOME="$root/.toolchains/elan"
  export PATH="$ELAN_HOME/bin:$PATH"
fi
if ! command -v elan >/dev/null 2>&1; then
  if [[ "$(uname -sm)" != "Linux x86_64" ]]; then
    echo "Install elan from https://github.com/leanprover/elan and rerun this script." >&2
    exit 1
  fi
  tag=v4.5.0
  asset=elan-x86_64-unknown-linux-gnu.tar.gz
  temp=$(mktemp -d)
  trap 'rm -rf -- "$temp"' EXIT
  curl -fsSL --retry 3 "https://api.github.com/repos/leanprover/elan/releases/tags/$tag" \
    -o "$temp/release.json"
  curl -fsSL --retry 3 "https://github.com/leanprover/elan/releases/download/$tag/$asset" \
    -o "$temp/$asset"
  python3 -I - "$temp" "$asset" <<'PY'
import hashlib
import json
import sys
from pathlib import Path

root, name = Path(sys.argv[1]), sys.argv[2]
assets = json.loads((root / "release.json").read_text(encoding="utf-8"))["assets"]
digest = next(a["digest"] for a in assets if a["name"] == name)
if digest != "sha256:" + hashlib.sha256((root / name).read_bytes()).hexdigest():
    raise SystemExit("The elan archive does not match the published SHA-256 digest")
PY
  tar -xzf "$temp/$asset" -C "$temp" elan-init
  "$temp/elan-init" -y --no-modify-path --default-toolchain none
fi

elan toolchain install "$toolchain"
scripts/lake --version
scripts/lake exe cache get
