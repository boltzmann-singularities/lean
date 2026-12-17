#!/usr/bin/env bash
# Build a local documentation site. No GitHub Pages or other publication.
set -euo pipefail
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
cd "$root"
export LC_ALL=C.UTF-8

# The web renderer rewrites lean_decls in document order. Preserve the
# original file, including any local edits, and compare the two as sets.
backup=$(mktemp)
cp blueprint/lean_decls "$backup"
trap 'cp "$backup" blueprint/lean_decls; rm -f -- "$backup"' EXIT
diff -u "$backup" <(python3 -I scripts/blueprint-decls.py)

python3 -I scripts/declaration-index.py --print-links blueprint/src/print-links.tex
leanblueprint pdf
test -s blueprint/print/print.pdf
if grep -Ei 'undefined references|multiply defined|undefined control sequence|missing character:' blueprint/print/print.log; then
  echo "The print log contains an unresolved reference or missing glyph." >&2
  exit 1
fi

leanblueprint web 2>&1 | tee blueprint/web-build.log
if grep -E 'ERROR:|could not be resolved' blueprint/web-build.log; then
  echo "The web renderer reported errors." >&2
  exit 1
fi
test -s blueprint/web/index.html
test -s blueprint/web/dep_graph_document.html
diff -u "$backup" <(LC_ALL=C sort -u blueprint/lean_decls)
site=docbuild/site
mkdir -p "$site/blueprint"
cp -R home_page/. "$site/"
cp blueprint/print/print.pdf "$site/blueprint.pdf"
python3 -I scripts/declaration-index.py --html "$site/docs/find/index.html"
python3 -I scripts/local-mathjax.py "$site"
python3 -I scripts/prepare-site.py "$site"
echo "Documentation is in $site."
