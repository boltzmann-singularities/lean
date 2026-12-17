# Boltzmann

Lean 4 proofs of **Theorem 1 for cutoff and noncutoff kernels** and the
results of §6 in
[*Finite-time singularities for the long-range Boltzmann equation in the whole space: a kinetic focusing mechanism*](manuscript/Boltzmann-singularity-focusing-noncutoff.tex).

The [TeX source](manuscript/Boltzmann-singularity-focusing-noncutoff.tex)
has SHA-256 `12dae119e98f5fbf5086b88f1044c4767a08b8ba66828679755f1e99b402a98d`.

The proof constructs a solution from positive real analytic data. On a neighbourhood
of the origin in phase space, a specific time derivative tends uniformly to
minus infinity as time approaches one from below. The solution continues
through time one and stays continuous in every nonnegative phase Sobolev
order.

[Theorem 1](Boltzmann/MainTheorem.lean#L40-L43) · [Definitions](Boltzmann/Main.lean#L59-L91) · [Original-angle formulation](Solution.lean) · [Full sphere](Boltzmann/Spherical/Main.lean) · [Proof guide (45-page PDF)](docs/ProofGuide.pdf) · [Manuscript correspondence](CORRESPONDENCE.md) · [Proof choices and scope](DEVIATIONS.md) · [Verification](docs/VERIFICATION.md)

## What is proved

For $p>5$, $-3<\gamma\le 1$ and $0\le s<1$, write

$$
d=\gamma+2s,\qquad k=\lceil p-3-d\rceil,\qquad \alpha=3+d+k-p .
$$

The cutoff case uses $s=0$. The noncutoff case includes logarithmically
infinite angular mass at $s=0$. For every sufficiently small positive
amplitude $\varepsilon$, **one solution on $[0,2]$** has all three properties.

1. It solves the equation distributionally, is nonnegative, and is
   positive and smooth off the focusing time. It conserves mass, momentum
   and energy. The spatial second moment and absolute entropy stay bounded.
2. All mixed derivatives through time order $k$ are continuous, with
   the weighted approximation to free transport in (1.3). The solution
   is continuous in $H^a(\mathbb R^6)$ for every real $a\ge 0$.
3. Uniformly for $|x|+|v|\le\delta_0$, the negative derivative
   $-\partial_t^{k+1} f(1-u,x,v)$ is bounded above and below by positive
   constants times $\varepsilon^2$ times the rate in (1.4). The rate
   is $u^{-\alpha}$ if $\alpha>0$ and $\log(1/u)$ if $\alpha=0$.
   Only for noncutoff $s=0$ is there an additional factor $\log(1/u)$.

The radius and comparison constants are uniform in the amplitude.
The threshold for $u$ may depend on it. In the [hard sphere example](Boltzmann/Applications/HardSpheres.lean)
with $p=6$, two continuous time derivatives coexist with a logarithmically
divergent third derivative. [Other examples](Boltzmann/Applications/Rates.lean)
include first and second derivatives with rate $u^{-1/4}$, a squared
logarithm and a seventh-order singularity.

## Main results

The [statement layer](Boltzmann/Main.lean) records all quantifiers and
conclusions. The names below belong to the `Boltzmann` namespace.

| Manuscript | Lean result |
| --- | --- |
| Theorem 1, all three parts | [`focusingTheorem_holds`](Boltzmann/MainTheorem.lean) |
| §2, sharp time Sobolev threshold for averages | [`FocusingSolution.mean_threshold`](Boltzmann/Radial/Consequences.lean) |
| Lemma 2, estimates along characteristics | [`Geometry.geometryEstimates_holds`](Boltzmann/Geometry/Estimates.lean) |
| Proposition 3, uniform estimates | [`proposition_uniform`](Boltzmann/Construction/Proposition.lean) |
| §5, passage to the collision equation | [`UniformPhaseLimit.solves`](Boltzmann/Passage/Solves.lean) |
| Proposition 4, uniqueness in the weighted class | [`focusingWithUniqueness_holds`](Boltzmann/MainTheorem.lean) and [`eq_on_initial_interval`](Boltzmann/ChallengeStatement/Intervals.lean) |
| Corollary 5 and the diagonal sequence | [`schwartzApproximation_holds` and `schwartzDiagonal_holds`](Boltzmann/MainTheorem.lean) |

To see the main statement in Lean, run

```lean
import Boltzmann.MainTheorem

#check Boltzmann.focusingTheorem_holds
#print Boltzmann.FocusingTheorem
#print Boltzmann.Focusing
#print Boltzmann.FocusingSolution
```

## The Challenge statement

[`BoltzmannChallenge.finite_time_focusing`](Solution.lean) combines
Theorem 1 and the uniqueness and approximation results of §6. Its
[definitions](Boltzmann/ChallengeStatement/Statement.lean) use the
folded polar density $\beta(\theta)$ up to null sets. This statement
also includes the bounds on local mass and energy densities and the
classical equation through the focus when $k\ge 1$.

[Challenge.lean](Challenge.lean) is a separate Mathlib-only problem statement
for Comparator. Its single intentional `sorry` is isolated from the library
and [Solution.lean](Solution.lean). [comparator.json](comparator.json) selects
the declaration to compare in both modules.

## The signed integral on the full sphere

[`Spherical.finite_time_focusing`](Boltzmann/Spherical/Main.lean) proves
Theorem 1 and §6 with the [signed collision integral](Boltzmann/Spherical/Kernel.lean)
over $\mathbb R^3\times S^2$ in (1.1). It takes a measurable cross section
$b$ that is nonnegative on $(-1,1)$, with (C) or (N) imposed on

$$
\beta(\theta)=2\pi\sin\theta\bigl(b(\cos\theta)+b(-\cos\theta)\bigr).
$$

For every continuous velocity profile, the [two collision formulas](Boltzmann/Spherical/Value.lean)
agree, including absolute convergence of gain and loss at each required
angular truncation. Conversely, [every admissible polar density](Boltzmann/Spherical/Realisation.lean)
has an even representative on the full sphere. In the
[hard sphere case](Boltzmann/Spherical/Example.lean) the integral with
kernel $|v-w|/2$ gives the derivative along characteristics even at time one.

## Deviations from the paper

The proof [chooses a measurable representative](Boltzmann/Angular/Representative.lean)
and [relates angular truncations](Boltzmann/ChallengeStatement/Angle.lean)
to the variable $\rho=\tan(\theta/2)$. It uses derivatives along free
lines and Fréchet derivatives in phase space. The [Eulerian form](Boltzmann/Limit/Eulerian.lean)
is available for the constructed solution.

The proofs establish existence and parameter dependence of the
comparison constants. An algorithm computing them from an arbitrary
measurable angular density is outside the formalisation. Historical
comparisons, results credited to earlier papers and open questions are
also outside its scope. [DEVIATIONS.md](DEVIATIONS.md) describes each
choice and [CORRESPONDENCE.md](CORRESPONDENCE.md) maps 130 entries to
their status and supporting files.

## Guarantees

- Lean and Mathlib are pinned to v4.36.0. The repository contains 53,224
  lines of Lean across 392 files, including 386 library proof modules.
- The proof and library contain no `sorry` and introduce no axioms.
  The [axiom audit](Boltzmann/AxiomAudit.lean) checks 3,002 explicitly
  named declarations against `propext`, `Classical.choice` and `Quot.sound`.
  A [separate check](CheckDecls.lean) verifies that the named results
  have no unsafe or partial dependencies. It checks the axioms of all
  5,363 distinct compiled project constants, including private and
  generated ones. Some modules generate the same equation lemma. The
  check compares each occurrence with its body in Lean's kernel.
- The [release gate](.github/workflows/audit.yml) checks agreement of the
  50 definitions and the theorem wording. Comparator checks the exported
  proof against the independent statement using Lean, NanoDa and con-ron.

## Building

With [Elan](https://github.com/leanprover/elan) installed, run

```sh
lake exe cache get
lake build --wfail
scripts/audit.sh
scripts/verify-comparator.sh
```

On x86-64 Linux, [`scripts/bootstrap-lean.sh`](scripts/bootstrap-lean.sh)
can install the pinned tools and fetch the cache. Use `scripts/lake`
in place of `lake` when using a project-local Elan. The audit uses Bash,
Git, Python 3 and AWK. It includes the Batteries linter, [public checks](Check.lean),
the guide references and both axiom checks. Comparator requires Linux
with bubblewrap (`bwrap`) and support for user namespaces.

To validate [formalization.yaml](formalization.yaml) and [CITATION.cff](CITATION.cff),
run `python3 -I scripts/check-metadata.py` with PyYAML, jsonschema and curl
installed. This downloads two revision-pinned public schemas.

The [verification record](docs/VERIFICATION.md) describes an optional
replay of the named results in six independent kernels.

## Repository layout

- [manuscript/](manuscript/) contains the TeX source used for the statement review.
- [Boltzmann.lean](Boltzmann.lean) imports the [library](Boltzmann/).
  [Conventions](Boltzmann/Conventions.lean) and [Parameters](Boltzmann/Parameters.lean)
  introduce the notation. The [module map](docs/MODULE_MAP.md) groups modules by topic.
- [Check.lean](Check.lean) lists selected results. Run `scripts/lean Check.lean`
  after building to see their types.
- [formalization.yaml](formalization.yaml) records the source, scope and reviewers.
- [scripts/](scripts/) contains the build and verification tools.
  [home_page/](home_page/) contains the guide's landing page and interactive examples.

## Blueprint

The [six chapters](blueprint/src/chapters/) follow the manuscript.
The first chapter states the main result. The remaining five draw on
[23 proof sections](blueprint/src/sections/). The [PDF](docs/ProofGuide.pdf)
links 136 statements to the Lean source on this branch. The guide includes
1,020 distinct Lean references and 209 dependencies between statements.

On pushes to `noncutoff`, [GitHub Actions](.github/workflows/blueprint.yml)
runs the [release gate](.github/workflows/audit.yml) and packages the guide
as the `documentation-site` artifact. Extract the archive and open
`index.html` to read it offline.

The optional local site includes a searchable source index, an interactive
proof graph and a calculator for the derivative order and rate. In the
graph, select a statement by chapter or follow **Trace its dependencies**
from the home page to start at Theorem 1. Each statement lists its
prerequisites and the results that use it. The calculator illustrates
the exponent formulas. Its five presets link to Lean proofs.
With Python 3, Graphviz, curl and TeX Live (including XeLaTeX, latexmk and
TikZ) installed, run

```sh
python3 -m venv docbuild/venv
. docbuild/venv/bin/activate
python -m pip install leanblueprint==0.0.20
scripts/build-blueprint.sh
python3 -m http.server 8000 --bind 127.0.0.1 --directory docbuild/site
```

Open [the local guide](http://127.0.0.1:8000/). The first build fetches
a checksum-verified copy of MathJax 3.2.2. The built site renders formulas
offline. The source lives in [blueprint/](blueprint/) and [home_page/](home_page/).

## Formalisation and review

The proof is credited to GPT-6.3 Astra. OpenAI Codex, with a coordinating
agent and six parallel agents using this model, wrote the Lean development
and documentation.

Lukas Niebel reviewed the Lean statements and compared them with their
[TeX source](manuscript/Boltzmann-singularity-focusing-noncutoff.tex).
Independent Codex and Claude agents also reviewed them.
The supplemental [full sphere proofs](Boltzmann/Spherical/) were added
after this review.

## Author and citation

Cite the [Lean formalisation](CITATION.cff) and include the Git revision used.
Cite the manuscript separately by its title and revision. The
[source record](formalization.yaml) distinguishes the archived manuscript
from the digest recorded during the original development.

## Acknowledgements

The earlier [kinetic focusing formalisation](https://github.com/boltzmann-singularities/lean/tree/7d12bcbe4bec544ee412912e05c202d03a856dc3)
provided some collision geometry, Fourier conventions and tooling.
This project builds on Lean, Mathlib and leanblueprint.

## License

[Apache License 2.0](LICENSE). See [NOTICE](NOTICE) for attribution.
