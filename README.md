# Kinetic focusing for the Landau–Coulomb equation

A Lean 4 formalisation of [*Finite-time singularities with finite energy for the Landau–Coulomb equation*](manuscript/Landau-Coulomb-focusing-v2.tex), manuscript v2, 16 December 2026.

**[Read the physical statement](Challenge.lean) · [Inspect the proof](Solution.lean#L22) · [See the explicit estimates](Landau/Bundled.lean)**

Theorem 1 and Remark 2 are proved. The main theorem constructs a bounded positive solution on all of phase space from arbitrarily small real analytic data. Its mass and energy are finite. As time approaches one, the density and temperature diverge at the origin and the time derivative of the distribution there tends to negative infinity. The spatial trace at time one has a cusp in its first derivative.

The library has **363 modules and 45,032 lines** under `Landau/`. The library and the solution contain no admissions or custom axioms. The [comparator input](Challenge.lean) has one intentional `sorry`. All 5,389 mathematical declarations have passed kernel replay, including the private lemmas. Lake’s comparator accepted the combined theorem with Lean’s kernel, NanoDa and con-ron. All six checkers bundled with Lean accepted the full proof export.

## Reading the formalisation

| To follow | Start here |
| --- | --- |
| The mathematical argument | [Proof guide in four chapters](docs/ProofGuide.pdf) |
| A particular statement or equation | [Index of all manuscript labels](CORRESPONDENCE.md) · [Differences and strengthenings](DEVIATIONS.md) |
| The dependencies of a result | [Interactive proof map](docs/ProofMap.html) · [Lean module map](docs/MODULE_MAP.md) |
| The checks and their scope | [Verification record](docs/VERIFICATION.md) · [Standalone statement tests](scripts/StatementTests.lean) |

Download the HTML map and open it locally. Search for a result by topic or Lean name, then follow its prerequisites or the results that use it. Select **Read offline** beside any of the 1,465 cited declarations to open the full Lean file at the proof. All 364 Lean files cited by the guide are embedded in the map, including the statement and the solution. The source links open the corresponding lines on GitHub. The [blueprint sources](blueprint/README.md) build the PDF and the optional web version.

## Start with the statement

[Challenge.lean](Challenge.lean) uses Mathlib alone. It defines the physical equation, hypotheses and conclusions independently of the construction. It ends with the closed theorem below, whose proof is left as a deliberate `sorry`. [Solution.lean](Solution.lean) states the same theorem and proves it from the library. The library repeats the definitions character for character in [Statement.lean](Landau/ChallengeStatement/Statement.lean) and relates them to its construction in [Main.lean](Landau/ChallengeStatement/Main.lean). The audit [compares the texts](scripts/check-challenge-text.py), and Lake’s comparator checks the exported proof against the standalone statement.

```lean
theorem manuscript : KineticFocusing ∧ ExponentTwo ∧ Sharpness
```

The names above belong to the namespace `LandauChallenge`. To inspect the three propositions and the axiom report, use the following in a file importing the proof.

```lean
import Solution

#print LandauChallenge.KineticFocusing
#print LandauChallenge.ExponentTwo
#print LandauChallenge.Sharpness
#print axioms LandauChallenge.manuscript
```

| Result | Where to read it |
| --- | --- |
| Theorem 1, full physical statement and the paragraph following it | [`LandauChallenge.kinetic_focusing`](Landau/ChallengeStatement/Main.lean#L133) |
| Arbitrarily small summed initial norm | [`LandauChallenge.arbitrarily_small`](Landau/ChallengeStatement/Main.lean#L123) |
| Remark 2, with the spatial essential supremum and an extended integral | [`Landau.exponent_two`](Landau/Threshold/Main.lean#L64) and [the three-factor Hölder proof](Landau/Threshold/Holder.lean) |
| Sharpness at order two for the specified initial family | [Mixed spatial seminorm](Landau/Threshold/Sharp.lean) and [isotropic Sobolev space](Landau/Sobolev/Sharp.lean) |
| Theorem 1 in the library | [`Landau.KineticFocusing`](Landau/Main.lean#L68) and [`Landau.kinetic_focusing_holds`](Landau/MainTheorem.lean#L88) |
| Local conservation laws, global invariants, entropy balance and sharp growth with the same witnesses | [`Landau.kinetic_focusing_with_bounds`](Landau/Bundled.lean#L141) and [`FurtherConclusions`](Landau/Consequences.lean#L27) |

## What the theorem controls

One solution, one trace and one positive coefficient serve all conclusions. The velocity scale is the unique positive solution of $sMD(M)=1$ for $s=1-t>0$. The amplitude threshold and bounds are fixed **before** choosing the amplitude. The following choices are deliberately conservative.

| Quantity | Proved bound |
| --- | --- |
| Amplitude range | $0<\varepsilon\le 10^{-301}$ |
| Common constant in Theorem 1 | $C=10^{300}$ |
| Sum of the initial $H^2$ and $C_b^2$ norms | $3\cdot10^{10}\varepsilon$ |
| Coefficient $c_\varepsilon$ | $3/4\le c_\varepsilon\le5/2$ and $\lvert c_\varepsilon+B'(1)\rvert\le C\varepsilon$ |
| Streaming term in supremum norm | $10^{17}\varepsilon$ |
| Mass plus second velocity moment, including the trace | $768\varepsilon$ |
| Integrated entropy production through time one | $4\cdot10^{43}\varepsilon^2$ |

The proof gives joint smoothness up to the initial face, continuity in the Fourier-defined $H^2$ norm and in bounded derivatives through order two before focusing, and a strong $C_b^1$ and energy-weighted $L^1$ trace at one. It also proves uniqueness among nonnegative classical solutions with the prescribed datum and a slabwise profile bound. The [interior comparison theorem](Landau/Uniqueness/Interior.lean) allows competitors that satisfy the equation only at positive times and are continuous up to zero.

The three hydrodynamic limits hold for every fixed rescaled position. At the centre, the leading factors for the time derivative and the spatial Hessian are $-32\pi c_\varepsilon\varepsilon^2$ and $4k_0c_\varepsilon\varepsilon^2 I$, with $k_0=105\pi^2/32$. The directional cusp has the same scalar curvature factor. The proof excludes a differentiable space-time extension even if it only has to agree along the central line near one.

## How the construction works

1. [Move along free trajectories](Landau/Construction/Equation.lean) and control the singular matrix by [two weighted Coulomb estimates](Landau/Kernel/Bounds.lean).
2. [Delay the input](Landau/Approximation/Steps.lean) and solve each linear step by [Fourier–Galerkin approximation](Landau/Galerkin/Main.lean). Smooth Cholesky columns factor the diffusion matrix. A Cauchy estimate gives convergence of the whole Fourier sequence on a fixed slab.
3. Use [Bernstein estimates](Landau/Bernstein/Bootstrap.lean) to fix the smallness threshold at order two. The [running maximum argument](Landau/Bernstein/Running.lean) also proves the higher-order bounds. [Take the nonlinear limit](Landau/Limit/Equation.lean) and recover [joint smoothness](Landau/Joint/Smooth.lean).
4. Prove [conservation](Landau/Conservation/Main.lean), [entropy balance](Landau/Data/EntropyIdentity.lean), [the trace](Landau/Data/Trace.lean), [hydrodynamic limits](Landau/Hydro/Main.lean) and [the singularity laws](Landau/Focusing/Main.lean).

A [second linear construction](Landau/Linear/Existence.lean) uses symmetric displacements. The audit checks that the headline proofs use the Fourier–Galerkin construction independently of this second argument.

## Build and check

Lean and Mathlib are pinned to **v4.36.0**. With Python 3.10 or later and the pinned toolchain or Elan on your path, run these commands from the repository root.

```sh
scripts/lake exe cache get
scripts/audit.sh
```

On Linux x86-64, [the bootstrap script](scripts/bootstrap-lean.sh) can install a local toolchain and fetch the Mathlib cache. The [source checks](scripts/check_sources.py), [type queries](Check.lean) and [axiom queries](AxiomAudit.lean) can also be run separately. To check the metadata against revision-pinned schemas, install PyYAML and jsonschema and run `python3 -I scripts/check_metadata.py`.

On pushes to `landau`, [GitHub Actions](.github/workflows/blueprint.yml) runs the [release gate](.github/workflows/audit.yml) with the audit and the comparison, validates the metadata and packages the guide as the `documentation-site` artifact.

The [independent replay](docs/VERIFICATION.md#independent-checkers) runs with `scripts/audit.sh --independent`. On hosts with Bubblewrap, use `scripts/audit.sh --paranoid` for all six bundled checkers or `scripts/verify-comparator.sh` for Lake’s comparison of the combined statement.

The axiom closure is exactly `propext`, `Classical.choice` and `Quot.sound`. [CheckDecls.lean](CheckDecls.lean) reads private declarations as well as public ones, checks theorem types, follows dependencies and replays the mathematical declarations in Lean's kernel on a fresh imported base.

## Formalisation and review

The proof is credited to GPT-6.3 Astra. Parallel OpenAI Codex agents using this model wrote the Lean development and documentation.

Lukas Niebel reviewed the Lean statements and compared them with their [TeX source](manuscript/Landau-Coulomb-focusing-v2.tex). Independent Codex and Claude agents also reviewed them. The kernel checks the formal statements and their proofs.

The [project record](formalization.yaml) identifies the manuscript by its SHA-256 digest. The [citation file](CITATION.cff) describes this software. The repository adapts build tools and parts of the analysis from the [Boltzmann focusing formalisation](https://github.com/boltzmann-singularities/lean/tree/7d12bcb). The [notice](NOTICE) records the adapted material. The Lean project uses the [Apache 2.0 licence](LICENSE).
