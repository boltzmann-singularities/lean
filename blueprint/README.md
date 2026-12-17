# Reading and rebuilding the proof guide

The [print guide](../docs/ProofGuide.pdf) follows the four sections of the manuscript. A green **LEAN** link in the margin opens a representative declaration. The [interactive map](../docs/ProofMap.html) lists every source link and the dependencies of each result. Download the HTML file and open it locally. Choose **Read offline** to open the complete Lean source at a highlighted line. All 364 cited source files are embedded in the map. No server or external assets are needed.

The [manuscript index](../CORRESPONDENCE.md) uses the manuscript's numbering. The guide and the interactive map share their own finer numbering. Their 184 results are linked by 630 direct mathematical dependencies. This graph describes the exposition. The [module map](../docs/MODULE_MAP.md) shows Lean imports, and the [audit](../docs/VERIFICATION.md) follows dependencies in the compiled declarations.

## Sources

[content.tex](src/content.tex) orders the chapter files. Each statement has a label, a list of Lean declarations and a verification mark. Proofs also have a verification mark. A dependency can be attached to the statement, the proof or both. Keep each Lean name in one citation group and refer back by result label elsewhere.

| Chapter | Files |
| --- | --- |
| 1. Kinetic focusing at finite energy | [Statement and exponent two](src/chapters/01-introduction.tex) |
| 2. Coulomb diffusion in a moving frame | [Scalar and matrix estimates](src/chapters/02-diffusion.tex) |
| 3. Construction in moving coordinates | [Delay](src/chapters/03-approximation.tex), [Fourier analysis](src/chapters/03-fourier.tex), [Galerkin limit](src/chapters/03-galerkin.tex), [alternative linear proof](src/chapters/03-displacements.tex), [nonlinear construction](src/chapters/03-construction.tex) |
| 4. The physical solution and its singularity | [Regularity and uniqueness](src/chapters/04-solution.tex), [conservation and fields](src/chapters/04-fields.tex), [singular limits and final theorem](src/chapters/04-singularity.tex) |

## Rebuild

The Lean build and the ordinary audit do not require TeX. To regenerate the PDF and optional local website, install Graphviz with development headers, XeLaTeX with the extra LaTeX packages and fonts, latexmk, Poppler utilities and a Python environment with development headers. The build was tested with Python 3.12, Lean Blueprint 0.0.20 and plasTeX 3.1. From the repository root, run

```sh
python3 -m venv .lake/blueprint-env
. .lake/blueprint-env/bin/activate
python3 -m pip install leanblueprint==0.0.20 plasTeX==3.1
scripts/build-blueprint.sh
```

The [build script](../scripts/build-blueprint.sh) regenerates [lean_decls](lean_decls), the [PDF link table](src/macros/links.tex), the module map, the offline map, the PDF and the local web pages. It resolves the source links to the `landau` branch, verifies the PDF annotations in order and tests the web pages for missing local files, anchors and Lean links. The optional web version at `blueprint/web/index.html` uses MathJax from jsDelivr. These local web pages are excluded from Git.

For a quick source check after editing a chapter, run `scripts/check_blueprint.py`. Use `scripts/audit.sh` to check each cited name against the built Lean environment. A citation check establishes that a declaration exists. The mathematical relationship between a passage and its citations still calls for review.
