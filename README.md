# BoltzmannBlowup

Lean 4 proofs of **Theorem 1 and Remarks 2–3** from
[*Finite-time singularities for the Boltzmann equation in the whole space: a kinetic focusing mechanism*](https://github.com/boltzmann-singularities/lean/blob/focusing/manuscript/Boltzmann-singularity-focusing.tex)
with SHA-256 `024251aff57f0c211d5713ca4295a90455dc6842b9562cfbab604a6f0f362f33`.

On 14 December 2026, GPT-6.3 Astra obtained the proofs presented in the manuscript.

- **40,630 lines of Lean** across 313 library modules, excluding the root import and audit driver.
- **No `sorry`, `admit` or custom axioms** in the library or [solution](Solution.lean).
- The [axiom audit](BoltzmannBlowup/AxiomAudit.lean) covers **1,802 declarations**.
- [Challenge.lean](Challenge.lean) states the result using only Mathlib imports.
- [Lean](lean-toolchain) and [Mathlib](lakefile.toml) are pinned to `v4.36.0`.

## What is proved

A particle starting at $x=-v$ with velocity $v$ reaches the origin at time one
under free transport. The analytic initial data (1.2) concentrate about $x=-v$
in a region that narrows as the speed increases. This keeps the total energy
finite even as particles of arbitrarily high speed contribute to the collision
frequency at the focus.

For $x,v\in\mathbb{R}^3$, take the kernel $|v-w|^\gamma$ with
$0\le\gamma\le1$ and amplitude $0<d\le 2^{-16}$ ($d$ is the paper's
$\varepsilon$). The datum is strictly positive, real analytic and has bounded continuous
phase derivatives through order $\lfloor(3+\gamma)/a\rfloor$, where
$a=(2-\gamma)/3$. The proof constructs a positive, bounded solution of the
nonlinear Boltzmann equation (1.1). It is smooth on $[0,1)$ and unique
there up to almost-everywhere equality among nonnegative conservative mild
solutions with these initial values. As $t\to1^-$, the limits in (1.3) are

$$
\nu_f(t,0,0)\longrightarrow +\infty,\qquad
\partial_t f(t,0,0)\longrightarrow -\infty.
$$

The same solution continues for all $t\geq 0$ in the mild sense, conserving
mass, momentum and energy. Its spatial second moment and absolute entropy
remain finite.

## Main results

Write $\ell_\gamma=1+1/a$ and
$s_\gamma=3/2+(3+2\gamma)/(2a)$. The solution is continuous in phase-space
$H^{s_\gamma}$ before time one. At zero velocity its spatial derivative of
order $\lfloor\ell_\gamma\rfloor+1$ in the first coordinate is unbounded
in every neighbourhood of the focus.

For every smooth compactly supported phase cutoff $\chi$ equal to one near
the origin and every $s>\ell_\gamma+3/2$, the norm
$\lVert\chi f(t)\rVert_{L^2_v H^s_x}$ is finite before time one and has
infinite upper limit as $t\to1^-$. The same holds without a cutoff for
$\ell_\gamma+3/2<s\le s_\gamma$. This interval is nonempty exactly when
$\gamma>1/8$.

| Kernel | Example | Lean theorem |
| --- | --- | --- |
| Hard spheres ($\gamma=1$) | The initial $H^9$ norm can be arbitrarily small and the $L^2_v H^6_x$ norm becomes unbounded. | `hard_sphere_blowup` |
| Constant ($\gamma=0$) | The density at the origin diverges and the local $C_x^{2,3/4}$ seminorm at zero velocity becomes unbounded. | `constant_kernel_blowup`, `constant_holder_seminorm_loss` |

Theorem 1 is `focusingStatement_holds`. Its combination with Remark 2 is
`focusingWithSobolevLoss_holds`. Read the propositions in
[Main.lean](BoltzmannBlowup/Main.lean) and their
proofs in [MainTheorem.lean](BoltzmannBlowup/MainTheorem.lean).
[Paper.lean](BoltzmannBlowup/Paper.lean) gives the expanded joint statement
`theorem_one_and_remark_two`, including complex cutoffs and both endpoint
examples. [Limits.lean](BoltzmannBlowup/Sobolev/Limits.lean) gives the
infinite upper limits in the extended nonnegative reals.
For the constant kernel, [HolderSeminorm.lean](BoltzmannBlowup/Sobolev/HolderSeminorm.lean)
proves that the Hölder seminorm of the full spatial Hessian on each fixed
ball about zero is finite before time one and has infinite upper limit.

### Schwartz data

[Remark 3](BoltzmannBlowup/RemarkThree.lean) concerns all continuous data
$0\leq g(x,v)\leq d B(V)e^{-|x+v|^2}$, where $V=(1+|v|^2)^{1/2}$.
The solution operator satisfies the global moment estimate

$$
\int V^\gamma \sup_{t\geq 0,x} f_g(t,x,v)\,dv
\leq 2\int V^\gamma \sup_x g(x,v)\,dv .
$$

If the spatial maximum is attained at $x=-v$, the frequency at the
origin diverges as $t\to 1^-$ exactly when the right side is infinite.
For critical algebraic decay with a logarithmic factor
$\log(e+V)^{-\lambda}$ the threshold is $\lambda\leq 1$.

The [critical norm criterion](BoltzmannBlowup/Schwartz/Criterion.lean)
also applies outside this small-data class. If a classical solution remains
rapidly decreasing on compact time intervals before one, divergence of
the frequency at the origin forces
$\int_0^1 \lVert V^{3+\gamma} f(t)\rVert_\infty\,dt=+\infty$.
The proof derives this implication directly for the kernels of the paper.

Every admissible Schwartz datum gives a smooth global solution. For
$g_R=e^{-V^2/R^2}f_{\rm in}$, the initial $H^{s_\gamma}$ norm is
bounded by $Cd$ uniformly in $R\geq 2$. Yet for all sufficiently large $R$,

$$
-\partial_t f_{g_R}(1,0,0)\geq c d^2 (\log R)^{1/10}.
$$

The constants and the cutoff radius work for all kernels and admissible
amplitudes. For each fixed cutoff and order in (1.4), the supremum of
the local mixed norm before time one tends to infinity as $R\to\infty$.
The joint theorem is `theorem_one_and_remarks`.

To inspect the combined theorem and specialise the [Picard limit](BoltzmannBlowup/Focused.lean) `focused`
to hard spheres at the stated threshold, try

```lean
import BoltzmannBlowup

open BoltzmannBlowup

#check theorem_one_and_remarks
#check focused_solution Kernel.hard SmallData.threshold_pos le_rfl
```

## The Challenge statement

`BoltzmannBlowupChallenge.finite_time_focusing` combines Theorem 1,
Remarks 2–3 and the density conclusions following Remark 2. In particular, the mass
density stays bounded for $\gamma>0$. The theorem supplies a uniform
numerical threshold and proves that the initial energy and $H^{s_\gamma}$
norm can be made arbitrarily small together. The equation is stated along
characteristics, with a right derivative at time zero. The library also
proves the [gradient form](BoltzmannBlowup/MainTheorem.lean)
in `focused_pde`. Unbounded derivatives are witnessed on the first
coordinate axis. [AxisDerivative.lean](BoltzmannBlowup/Spatial/AxisDerivative.lean)
identifies them with components of the full spatial derivative.
The Challenge uses real cutoffs and the
library [also treats complex cutoffs](BoltzmannBlowup/Sobolev/Complex.lean).

For the Palomar comparison, [comparator.json](comparator.json) selects
this single declaration in the `Challenge` and `Solution` modules.
The only `sorry` is the deliberate proof hole in [Challenge.lean](Challenge.lean).
[Solution.lean](Solution.lean) proves the identical statement by applying
[`challenge_statement`](BoltzmannBlowup/ChallengeStatement/Main.lean).

## Deviations from the paper

A competitor must be nonnegative almost everywhere on each time slice.
On almost every free line the gain and the full loss must be separately
integrable in time, with the integrated equation holding at every endpoint.
The proof constructs a [measurable representative](BoltzmannBlowup/Comparison/Representative.lean)
and derives absolute convergence of both collision integrals almost everywhere.
Uniqueness holds on each fixed time slice before one as well as in space-time.
The [fixed point of (2.5)](BoltzmannBlowup/Focused.lean) is unique within
the weighted ball used for all nonnegative times. Uniqueness
among general conservative mild solutions after focusing remains outside
the theorem.

In §2.5 the mixed phase derivatives of the full sequence of signed iterates
converge uniformly on compact sets. The proof of (1.3) in §2.6 uses dyadic
shells and Fatou's lemma. In §2.9 the smoothness argument estimates
finite differences of the solution using truncated velocity weights.
The moment inequality uses extended nonnegative integrals, and the
Gaussian multiplier estimate averages translations in Fourier space.

[DEVIATIONS.md](DEVIATIONS.md) records the choices and their effects.
[CORRESPONDENCE.md](CORRESPONDENCE.md) matches the statements and estimates
to Lean declarations. The solution operator in Remark 3 uses the stated
small Gaussian envelope. The construction concerns the whole space.

## Guarantees

[The audit](scripts/audit.sh) checks the shared Challenge text, module
coverage, warning-free builds of the library and solution, Batteries lint
and the blueprint references. For every [listed declaration](scripts/audited-declarations.txt)
it permits only `propext`, `Classical.choice` and `Quot.sound` as transitive
axiom dependencies. [Separate lemmas](BoltzmannBlowup/ChallengeStatement/Nonvacuity.lean)
exhibit admissible cutoffs and a mild competitor.

## Building

From the repository root with Bash 4 or later, Git and Python 3, run

```sh
bash scripts/bootstrap-lean.sh
bash scripts/audit.sh
```

For a quick rebuild after setup use `scripts/lake build --wfail`.
The bootstrap script installs the pinned toolchain and fetches the Mathlib
cache. It can install a local copy of [elan](https://github.com/leanprover/elan)
on Linux x86-64. On other platforms install elan first.

For a separate replay of the Challenge proof with Lean, NanoDa and
con-ron, run `bash scripts/verify-comparator.sh` on Linux with Bubblewrap
(`bwrap`) and user namespaces enabled. See [comparator.json](comparator.json).

For the optional metadata check install PyYAML, jsonschema and curl.
Run `python3 scripts/check-metadata.py` to validate the files against the
pinned formalization.yaml v0.4 and CFF 1.2.0 schemas.

## Repository layout

- [The focusing manuscript](manuscript/Boltzmann-singularity-focusing.tex)
  is the exact TeX revision used for the proof.
- [BoltzmannBlowup.lean](BoltzmannBlowup.lean) imports the library.
  The [module map](docs/MODULE_MAP.md) traces the proof by section.
- [Conventions.lean](BoltzmannBlowup/Conventions.lean) translates the paper's notation.
- [Check.lean](Check.lean) lists selected results. Run `scripts/lean Check.lean`
  after building to see their types.
- [formalization.yaml](formalization.yaml) records provenance and review.

## Blueprint

The [two chapters](blueprint/src/chapters) follow §§1–2 of the manuscript.
On pushes to `focusing`, [GitHub Actions](https://github.com/boltzmann-singularities/lean/actions/workflows/blueprint.yml)
runs the Lean checks and packages the PDF, web blueprint, dependency graph
and searchable declaration index in the private `documentation-site` artifact.
Download and extract it, then open `index.html`. The graph is rendered at
build time. Zoom or pan to follow dependencies and select a node to read
the statement and open its Lean declarations. The HTML equations use
MathJax from a CDN. Use the PDF to read offline. Search the Lean index by
name, module or words in the documentation. Each result links to the
corresponding source line at the checked commit. To build locally, install
the [workflow dependencies](.github/workflows/blueprint.yml) and run
`bash scripts/build-blueprint.sh`. The output is in `docbuild/site/`.

## Formalisation and review

GPT-6 Codex agents worked in parallel to extend the existing Lean development,
formalise the proofs and prepare the documentation.

Lukas Niebel and Clément Mouhot reviewed the Lean formalisation, as did
independent Codex and Claude agents.

## Author and citation

Cite **Open Math Common** as the author of the Lean formalisation and include
the Git commit you used. See [CITATION.cff](CITATION.cff) for citation details.
Cite the manuscript by its title and commit above.

## Acknowledgements

The formalisation relies on the work of the Lean, Mathlib and leanblueprint
communities.

## License

[Apache License 2.0](LICENSE).
