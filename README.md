# Prescribing a Navier–Stokes blow-up profile

This branch formalises **Theorem 1 and Remarks 2–4** of
[*Finite-time singularities for the Boltzmann equation in the whole space: prescribing a Navier–Stokes blow-up profile*](https://github.com/boltzmann-singularities/lean/blob/fluid/manuscript/Boltzmann-singularity-fluid.tex)
with SHA-256 `adf5b09cfa0fe437456c5cbe2ce10ac07ccbc268df34d1a74a224f267ca88466`.

For the Boltzmann equation with Maxwell molecules, three families of gases
near equilibrium have the same incompressible limit on every earlier time
interval. At the prescribed time one family concentrates, a second loses
regularity with bounded density, and a third stays smooth. The first two
track the same prescribed current profile.

- Read the [manuscript](manuscript/Boltzmann-singularity-fluid.tex),
  [standalone statement](Challenge.lean) or [proof](Solution.lean).
- Follow the [correspondence tables](CORRESPONDENCE.md) and
  [deviations from the manuscript](DEVIATIONS.md) for individual claims.
- Explore the [proof by module](docs/MODULE_MAP.md) or [build the blueprint](#blueprint).

## What is proved

Let $u$ solve incompressible Navier–Stokes with viscosity two and smooth,
compactly supported initial data on $\mathbb R^3$. Assume continuity in
every Sobolev space on each closed interval before $T$. Write
$\ell=\sqrt{T-t}$ and $\mathcal X=\dot H^1\cap L^6$. The solenoidal target
$w$ may be $u$ itself. Hypothesis (H) has two parts.

- The paths $s\mapsto r w(T-r^2s,r\,\cdot)$ for $0<r<\sqrt{T}/2$ are
  relatively compact in $C([1/4,4],\mathcal X)$.
- The lower limit of $\ell^{1/2}\|\nabla w(t)\|_2$ as $t\uparrow T$ is positive.

The proof constructs one sequence
$\varepsilon\downarrow0$ and three families of positive solutions, with
initial fluctuations and relative entropies prepared for the same $u(0)$.

On every earlier slab $[0,S]$ with $S<T$, the density and scaled current
converge uniformly to $(1,u)$ as $\varepsilon\to0$. For the two singular
families, **fixing** $\varepsilon$ and taking $t\uparrow T$ gives

$$
\|\ell(J_F-w)(t,\ell\,\cdot)\|_{\mathcal X}\to0,\qquad
\|\nabla J_F(t)\|_2\asymp (T-t)^{-1/4}.
$$

| Choice | Behaviour near the terminal time |
| --- | --- |
| Concentration | The density at the origin tends to infinity and $\partial_t F(t,0,0)$ tends to negative infinity. |
| Bounded density | The rescaled density tends locally uniformly to one. The quotient $J_F/\rho_F$ tracks the profile in rescaled local $H^1$. The third spatial derivative in the first direction is unbounded near the focus at zero velocity. |
| Smooth passage | The same initial limits and earlier-slab convergence hold for solutions smooth through $T$. |

The singular families have a strong weighted $L^1$ trace and an entropy
identity through $T$. The proof also treats mild continuation and uniqueness
in the specified class, global renormalised extensions and their subsequential
Leray limits. See [`Fluid.GaussianPulse.global_classical_compact`](BoltzmannBlowup/Fluid/GaussianPulse/Main.lean) and [`Fluid.GaussianPulse.global_independent`](BoltzmannBlowup/Fluid/GaussianPulse/Main.lean).

**What is conditional?** The [`Fluid.GaussianPulse.global_unconditional`](BoltzmannBlowup/Fluid/GaussianPulse/Main.lean) example takes
$u=0$ and a nonzero self-similar target. It requires no fluid blow-up result.
For the same-field application at $T=1/2$, [`Fluid.GaussianPulse.global_application`](BoltzmannBlowup/Fluid/GaussianPulse/Main.lean)
takes the whole-space viscosity-one trajectory and asymptotic estimates in
[`Fluid.AlpogeBuckmaster`](BoltzmannBlowup/Fluid/External/Input.lean) as an explicit premise. Lean proves (H) for
the rescaled field $2u^{(1)}(2t,x)$.

This premise is imported from the PDF of the Alpöge–Buckmaster paper
([*Finite-time blow-up for the Navier–Stokes equations*](https://github.com/tristanbuckmaster/navier-stokes/blob/main/paper/finite-time-blow-up-navier-stokes.pdf),
version of 20 November 2026), not from a formal statement. It is the
conclusion of their Theorem 1.1: a smooth solution of finite energy with
compactly supported datum that blows up at time one at the rate (1.6), with
convergence to the profile in self-similar variables. Their Lean
formalisation proves the blow-up, but the rate and the convergence to the
profile are not part of its formal statements. Their Theorem 1.1 assumes a
profile, which their Theorem 7.1 obtains from a numerical certificate; the
paper gives the hash of the certificate, which has not been released, and
its verification by interval arithmetic is outside their formalisation. The
external construction and its certificate are outside this development.

## The Challenge statement

[comparator.json](comparator.json) selects one theorem,
`BoltzmannBlowupChallenge.finite_time_singularities`.
[Challenge.lean](Challenge.lean) defines it with Mathlib alone and contains
the single deliberate `sorry`. [Solution.lean](Solution.lean) proves the
identical statement. The [six clauses](CORRESPONDENCE.md#standalone-theorem)
are proved in the following order.

1. Theorem 1 uses the limiting velocity as the terminal profile under (H).
2. Remark 2 allows a smooth, independently prescribed profile.
3. The same prescription works with weak spatial derivatives.
4. For every positive terminal time there is a nonzero example with zero limiting velocity.
5. The conclusion of Theorem 1.1 of the Alpöge–Buckmaster paper, taken as a premise, implies the same-field application at $T=1/2$.
6. Mild solutions in the class of Remark 3 are unique up to almost-everywhere equality at each time.

The [first five proofs](BoltzmannBlowup/ChallengeStatement/Fluid/Main.lean)
include the quantitative loss of regularity in Remark 3 and the global
continuations and Leray limits in Remark 4. The [uniqueness proof](BoltzmannBlowup/ChallengeStatement/Fluid/Solutions.lean)
assumes a continuous $L^1$ fluctuation about the Maxwellian and an
integrable time bound on the spatial essential supremum of the density.
See [the full mild solution class](DEVIATIONS.md#f-b-unique).

## How the profile is prescribed

The proof starts with a regular gas that follows the prescribed fluid flow.
Compactness in (H) reduces the target on each scale to finitely many
approximations. Inverting free transport for the current gives packets of
fast particles. Their sum produces the prescribed profile near $T$.
Estimates on gain and attenuation control the difference between free
transport and the actual gas. The choice of packet weights distinguishes
the two singular behaviours. Omitting the packets gives the family smooth
through $T$.

## Deviations from the manuscript

The proof gives a common sequence for all three families. It expresses the
pointwise kinetic equation along free lines and recovers the Eulerian equation,
including the one-sided derivative at time zero. It proves the distributional
and classical formulations of the fluid equation agree in the stated
regularity class. The standalone statement includes a pressure with no
decay assumption. [The comparison of norms](DEVIATIONS.md#f-a-norm)
explains the gradient conventions used for compactness and convergence.

The proof used for comparison starts with the transverse Fourier formula
(3.1) and the Gaussian series (3.4). The exponents are $\kappa=1/64$,
$\beta=1/12$ and $d=-1/256$ or $1/128$.

- [`Fluid.GaussianPulse.exact_construction`](BoltzmannBlowup/Fluid/GaussianPulse/Main.lean) fixes the packets, thermal
  seed and three families together with the subsequence for their Leray limits.
- [`Fluid.GaussianPulse.ExactConstruction.shell_formula`](BoltzmannBlowup/Fluid/GaussianPulse/Construction/Plane.lean) identifies
  every shell in the actual data, including those of the global continuations.
  The [`Fluid.GaussianPulse.SelectedDatum`](BoltzmannBlowup/Fluid/GaussianPulse/Continuation/Families.lean) record keeps the solutions
  obtained by truncating the series and their convergence before the focus.
- [`Fluid.GaussianPulse.unit_rate_series`](BoltzmannBlowup/Fluid/GaussianPulse/Curvature/Main.lean) strengthens the curvature
  bound after (6.3) to coefficient one for small Knudsen numbers. The
  proof uses a positive lower bound on the gas at zero velocity.

A second proof uses a compact phase cutoff and changes the internal powers.
[The proof comparison](DEVIATIONS.md#f-c3-4) explains how this affects the
estimates. The global continuation and the derivation of the Leray limits
for the constructed gases are proved within the library.

## Guarantees

- The library contains **136,195 lines of Lean** in **1,279 modules**,
  excluding the root import and audit driver.
- The library and solution contain no `sorry`, `admit` or custom axioms.
  The [axiom audit](BoltzmannBlowup/AxiomAudit.lean) checks **8,140 declarations**
  for dependencies outside `propext`, `Classical.choice` and `Quot.sound`.
- [Lean](lean-toolchain) and [Mathlib](lakefile.toml) are pinned to `v4.36.0`.

[The audit](scripts/audit.sh) checks that the shared definitions and theorem
statement agree. It enforces Palomar’s limits of 1,000 lines and 100 KiB for
[Challenge.lean](Challenge.lean), checks module coverage, builds the library
and solution with warnings treated as errors, runs Batteries lint and
checks the blueprint references.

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

- The [TeX source](manuscript/Boltzmann-singularity-fluid.tex) is the exact
  manuscript revision cited above.
- [BoltzmannBlowup.lean](BoltzmannBlowup.lean) imports the library.
  [Fluid.lean](BoltzmannBlowup/Fluid.lean) collects the fluid results.
  The branch includes the collision, transport and regularity lemmas it
  uses from the earlier Lean development. It builds independently.
- [Check.lean](Check.lean) lists selected results. Run `scripts/lean Check.lean`
  after building to see their types.
- [formalization.yaml](formalization.yaml) records provenance and review.

## Blueprint

The [seven chapters](blueprint/src/chapters) follow §§1–6 of the manuscript
and develop the global continuation and Leray limit of Remark 4.
When run on this branch, [GitHub Actions](https://github.com/boltzmann-singularities/lean/actions/workflows/blueprint.yml)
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

GPT-6.3 Astra obtained the mathematical proofs on 14 December 2026.
GPT-6 Codex agents worked in parallel to formalise the proofs in Lean
and prepare the documentation. Lukas Niebel reviewed the formalisation,
as did independent Codex and Claude agents.

## Author and citation

Cite **Open Math Common** as the author of the Lean formalisation and include
the Git commit you used. See [CITATION.cff](CITATION.cff) for citation details.
Cite the manuscript by its title and commit above.

## Acknowledgements

The formalisation relies on the work of the Lean, Mathlib and leanblueprint
communities.

## License

[Apache License 2.0](LICENSE).
