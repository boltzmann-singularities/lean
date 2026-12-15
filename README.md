# BoltzmannBlowup · the periodic box

Lean 4 proofs of **Theorem 1** from
[*Finite-time singularities for the Boltzmann equation in the periodic box: a kinetic focusing mechanism*](https://github.com/lukasniebel/Boltzmann_blowup/blob/torus/manuscript/Boltzmann-singularity-periodic.tex)
with SHA-256 `af699056705f8068a5e413969c618ca3e7fdd5c37d68b38788c5f67f11ffa076`.

GPT-6.3 Astra obtained the proofs presented in the manuscript.

- **52,780 lines of Lean** across 167 modules in [BoltzmannBlowup/Torus](BoltzmannBlowup/Torus).
  They build on the 40,630-line whole-space library released on the
  branch [`focusing`](https://github.com/lukasniebel/Boltzmann_blowup/tree/focusing).
- **No `sorry`, `admit` or custom axioms** in the library or [solution](Solution.lean).
- The [axiom audit](BoltzmannBlowup/AxiomAudit.lean) covers **3,051 declarations**.
- [Challenge.lean](Challenge.lean) states the result using only Mathlib imports.
- [Lean](lean-toolchain) and [Mathlib](lakefile.toml) are pinned to `v4.36.0`.

## What is proved

The particles of the datum start near $x=-v$ modulo $\mathbb{Z}^3$ and
meet at the origin of the torus at time one under free transport. As in
the whole space, the packets narrow at high speeds. The total energy is
finite while $\int f_{\rm in}(-v,v)\,dv=\infty$. In the periodic box the
two collision partners may come from different lattice translates. The
proof counts these translates on affine planes.

Take the constant (pseudo-Maxwellian) kernel on $\mathbb{T}^3\times\mathbb{R}^3$,
$\mathbb{T}^3=\mathbb{R}^3/\mathbb{Z}^3$, and write $V=(1+|v|^2)^{1/2}$,
$L(R)=\log(e+R)$,

$$
B(V)=V^{-3}L(V)^{-9/10},\qquad D(V)=V^{2/3}L(V)^{1/24},\qquad A(V)=1+D(V)^2 .
$$

For an amplitude $0<d\le\varepsilon_0$ ($d$ is the paper's $\varepsilon$)
the datum (1.2) is

$$
f_{\rm in}(x,v)=d\,B(V)\sum_{k\in\mathbb{Z}^3}e^{-A(V)|x+v-k|^2}.
$$

It is strictly positive, real analytic, of finite energy and belongs to
$H^{15/4}(\mathbb{T}^3\times\mathbb{R}^3)$. The proof constructs one
strictly positive, jointly continuous, global conservative mild solution
of (1.1). On every interval $[0,T]$ it agrees almost everywhere with each
nonnegative conservative mild solution with the same datum. It has finite
absolute entropy at every time and is continuous in
$L^1(V^2\,dx\,dv)$. It satisfies $f\le C_T\,d\,B(V)$ on $[0,T]$,
$\int_0^T\lVert\rho_f(t)\rVert_\infty\,dt<\infty$ and $f\le C d$ for all
times. The constants $C$ and $C_T$ do not depend on the amplitude. The
integrated equation holds along every characteristic for all times.

Before time one the solution is $C^1$ in $(t,x,v)$. Its phase
derivatives through order eight are continuous, both collision integrals
converge absolutely at every point, and the equation holds pointwise
along every characteristic. On $[0,2]$ it is continuous with
values in $H^{15/4}$. As $t\to1^-$ the limits (1.3) are

$$
\rho_f(t,0)\longrightarrow +\infty,\qquad
\partial_t f(t,0,0)\longrightarrow -\infty.
$$

## Main results

For every open neighbourhood $U$ of $0$ and every $1/2<\alpha<1$ the
local norm $\lVert f(t,\cdot,0)\rVert_{C^{2,\alpha}(U)}$ tends to
infinity as $t\to1^-$. This is (1.4). For every smooth cutoff $\chi$,
periodic in $x$, compactly supported in $v$ and equal to one near
$(0,0)$, and every $4<s\le 8$, the norm
$\lVert\chi f(t)\rVert_{L^2_vH^s_x}$ tends to infinity. This is (1.5).
Both norms are finite before time one. At time one the first is
infinite, and the second is infinite for every $s>4$. The endpoint bounds
are uniform on $[0,2]$, and each slice $f(t,\cdot,v)$ is $C^2$:

$$
\sup_{0\le t\le2}\,\sup_v\,\lVert f(t,\cdot,v)\rVert_{C^{2,1/2}(\mathbb{R}^3)}\le C d,
\qquad \chi f\in C([0,2],H^4).
$$

Theorem 1 is the proposition `TorusTheorem` in
[Statement.lean](BoltzmannBlowup/Torus/Statement.lean). The theorem
`BoltzmannBlowup.Torus.torusTheorem` in [Main.lean](BoltzmannBlowup/Torus/Main.lean)
proves it by gluing a solution on $[0,2]$ to its global continuation.
Each clause rests on one result for the solution `slabSol d` on $[0,2]$
or on the continuation:

| Clause of Theorem 1 | Lean theorem | File |
| --- | --- | --- |
| Datum: analytic, finite energy, $H^{15/4}$ | `datum_properties` | [Datum/Properties](BoltzmannBlowup/Torus/Datum/Properties.lean) |
| Construction through time one and (1.3) | `focusing_through_one`, `slabSol_spec` | [Construction/Core](BoltzmannBlowup/Torus/Construction/Core.lean), [Construction/Slab](BoltzmannBlowup/Torus/Construction/Slab.lean) |
| Conservation and $L^1(V^2)$ continuity on $[0,2]$ | `slab_conservation` | [Conservation/Laws](BoltzmannBlowup/Torus/Conservation/Laws.lean) |
| Entropy on $[0,2]$ | `slab_entropy` | [Conservation/Entropy](BoltzmannBlowup/Torus/Conservation/Entropy.lean) |
| Uniqueness (Lu's argument) | `unique_of_density` | [Conservation/Uniqueness](BoltzmannBlowup/Torus/Conservation/Uniqueness.lean) |
| Continuity and the pointwise equation before time one | `slab_continuity` | [Conservation/Continuity](BoltzmannBlowup/Torus/Conservation/Continuity.lean) |
| Phase derivatives through order eight (§3) | `slab_phase_smooth` | [Regularity/BeforeFocus](BoltzmannBlowup/Torus/Regularity/BeforeFocus.lean) |
| The Fourier estimates (4.3) | `slab_fourierBounds` | [Fourier/Estimates](BoltzmannBlowup/Torus/Fourier/Estimates.lean) |
| $H^{15/4}$ continuity and the endpoints | `slab_fourier_endpoints` | [Fourier/Endpoints](BoltzmannBlowup/Torus/Fourier/Endpoints.lean) |
| The losses (1.4)–(1.5) | `slab_losses` | [Losses/Assembly](BoltzmannBlowup/Torus/Losses/Assembly.lean) |
| Global continuation (§5) | `global_continuation`, `localCauchyStatement`, `aPrioriStatement` | [Global/Continuation](BoltzmannBlowup/Torus/Global/Continuation.lean), [Global/Main](BoltzmannBlowup/Torus/Global/Main.lean) |

All names belong to `BoltzmannBlowup.Torus`. To inspect the statement, try

```lean
import BoltzmannBlowup.Torus

open BoltzmannBlowup.Torus

#check torusTheorem
#print TorusTheorem
#print Solution
```

### Reuse of the whole-space library

Positions are represented on $\mathbb{R}^3$, and a function on
$\mathbb{T}^3\times\mathbb{R}^3$ is a $\mathbb{Z}^3$-periodic function
of $(x,v)$. Integrals over $\mathbb{T}^3$ are over the unit cell. The
collision operator acts in velocity only, so the library's `gain`,
`loss`, `collisionRhs` and `positiveMap` apply verbatim with the
constant kernel `Kernel.constant`. At $\gamma=0$ the library's
`profile` and `width` are exactly $B$ and $D$. The periodic datum is the
lattice periodisation of the whole-space datum. The periodic development
also reuses the collision geometry and its measures, the antipodal and
pre/post-collisional symmetries, polar coordinates and the
fixed-direction change of variables. It uses the variation of constants
along lines, the comparison inequality behind Lu's argument and the
divergence of the free density at the focus.

## The Challenge statement

`BoltzmannBlowupTorusChallenge.periodic_focusing` states Theorem 1
with all its clauses using only Mathlib imports. The datum, the weights,
the collision operator, the mild solution class, the cutoffs and the
norms are spelled out in [Challenge.lean](Challenge.lean).
[TorusChallenge/Main.lean](BoltzmannBlowup/TorusChallenge/Main.lean)
identifies them with the library's definitions in
`torus_challenge_statement`.

For the Palomar comparison, [comparator.json](comparator.json) selects
this single declaration in the `Challenge` and `Solution` modules.
The only `sorry` is the deliberate proof hole in [Challenge.lean](Challenge.lean).
[Solution.lean](Solution.lean) proves the identical statement by applying
`BoltzmannBlowup.torus_challenge_statement`.
[Separate lemmas](BoltzmannBlowup/TorusChallenge/Nonvacuity.lean)
exhibit an admissible cutoff and show that the solution belongs to the
class of competitors.

## Deviations from the paper

The statement is more precise than the prose at two points. The bound
on $\int_0^T\lVert\rho_f\rVert_\infty$ is asserted through a majorant of
$\rho_f(t,\cdot)$ for $t\ne1$, since at $t=1$ the density is infinite
at the lattice points. For the same reason the velocity integrals in the
mild equation are required at almost every time. The time derivative
along characteristics at $t=0$ is one-sided. The paper's
$\varepsilon_0$ is asserted to exist without a numerical value; that it
is computable from the proof is not formalised. Sobolev
norms are sums over Fourier coefficients on the unit cell, with $2\pi$
in the character, and take values in $[0,\infty]$. The competitors in
the uniqueness clause are Borel and periodic, as is the solution.

Several arguments take a different route. The counting estimate (2.3)
compares lattice Gaussian sums with integrals instead of covering by
unit balls. The derivative estimate (3.2) uses Carleman's representation
with the faster outgoing velocity as variable and explicit rotations in
place of charts on the sphere. In §4.5 a centred fourth difference
localises the frequencies instead of the multiplier $\psi(k/N)$. The
resulting rates hold once $1-t\lesssim N^{-5}$. The Sobolev loss is
proved for $4<s\le5$ and extended by monotonicity in $s$. In §5 the
first Gronwall bound uses the weight $V^{-3}$, and a bootstrap over time
steps of uniform length replaces the continuity of the running supremum.

[DEVIATIONS.md](DEVIATIONS.md) records the choices and their effects.
[CORRESPONDENCE.md](CORRESPONDENCE.md) matches the statements and estimates
to Lean declarations.

## Guarantees

[The audit](scripts/audit.sh) checks the shared Challenge text, module
coverage, warning-free builds of the library and solution, Batteries lint
and the blueprint references. For every [listed declaration](scripts/audited-declarations.txt)
it permits only `propext`, `Classical.choice` and `Quot.sound` as transitive
axiom dependencies.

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

- [The periodic manuscript](manuscript/Boltzmann-singularity-periodic.tex)
  is the exact TeX revision used for the proof. The
  [whole-space manuscript](manuscript/Boltzmann-singularity-focusing.tex)
  is the source of the underlying library.
- [BoltzmannBlowup/Torus](BoltzmannBlowup/Torus) contains the periodic
  development. [Defs.lean](BoltzmannBlowup/Torus/Defs.lean) fixes the
  notation and [Statement.lean](BoltzmannBlowup/Torus/Statement.lean)
  states Theorem 1.
- [BoltzmannBlowup.lean](BoltzmannBlowup.lean) imports the library.
  The [module map](docs/MODULE_MAP.md) traces the proof by section.
- [Check.lean](Check.lean) lists selected results. Run `scripts/lean Check.lean`
  after building to see their types.
- [formalization.yaml](formalization.yaml) records provenance and review.

## Blueprint

The [blueprint](blueprint/src) follows the manuscript section by section.
On pushes to `torus`, [GitHub Actions](https://github.com/lukasniebel/Boltzmann_blowup/actions/workflows/blueprint.yml)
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

GPT-6.3 Astra obtained the mathematical proofs.
Claude agents (Claude Code) worked in parallel to formalise the proofs on
top of the whole-space library and to prepare the documentation.

Lukas Niebel reviewed the Lean formalisation, as did independent Codex
and Claude agents.

## Author and citation

Cite **Open Math Common** as the author of the Lean formalisation and include
the Git commit you used. See [CITATION.cff](CITATION.cff) for citation details.
Cite the manuscript by its title and commit above.

## Acknowledgements

The formalisation relies on the work of the Lean, Mathlib and leanblueprint
communities.

## License

[Apache License 2.0](LICENSE).
