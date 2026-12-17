# Kinetic focusing for the Boltzmann equation with cutoff soft potentials

A Lean 4 formalisation of the [manuscript of 16 December 2026](manuscript/Boltzmann-singularity-cutoff-soft-focusing.tex). A positive, bounded gas with real analytic initial data loses smoothness at time one. The same solution continues through that time and conserves mass, momentum and energy.

[Theorem and proof](Solution.lean) · [Definitions](BoltzmannSoft/ChallengeStatement/Statement.lean) · [PDF blueprint](docs/ProofGuide.pdf) · [Manuscript to Lean](CORRESPONDENCE.md) · [Proof choices](DEVIATIONS.md) · [Verification](docs/VERIFICATION.md)

- **368 library modules** with 44,965 lines of Lean, excluding the root and verification files.
- **2,529 audited declarations**. The library and solution contain no `sorry` or custom axioms. The separate [Comparator exercise](Challenge.lean) has one intentional `sorry`.
- **Theorem 1** is [`BoltzmannSoftChallenge.finite_time_focusing`](Solution.lean) in Mathlib terms. [`BoltzmannSoft.focused_solution`](BoltzmannSoft/MainTheorem.lean) identifies the witness.
- **Lean and Mathlib v4.36.0** are pinned in [`lean-toolchain`](lean-toolchain), [`lakefile.toml`](lakefile.toml) and [`lake-manifest.json`](lake-manifest.json).

## What is proved

Fix $-3<\gamma<0$ and a finite $T>1$. The proof gives an explicit positive amplitude threshold depending only on $\gamma,T$. It works for every nonnegative angular density of integral two on $[-1,1]$. When $-2<\gamma<0$, the threshold is independent of $T$ and **one solution works on the entire future half-line**.

For each positive amplitude up to this threshold, the Gaussian datum (1.2) is strictly positive and real analytic. The solution has the following properties.

1. It is positive and continuous through the focus, bounded above by $2\varepsilon B(\langle v\rangle)$, and satisfies the integrated equation on every free characteristic. It conserves mass, momentum and energy and has finite spatial second moment and absolute entropy on every finite time slice.
2. It agrees almost everywhere on every slice with every nonnegative mass-preserving mild solution with the same datum. The competitor needs no energy estimate or pointwise upper bound.
3. On $[0,1)$ the solution is smooth in time and phase space, satisfies the classical equation, and is strongly continuous in the critical phase Sobolev space $H^{s_*}(\mathbb R^6)$.
4. As $t$ approaches one from below, the collision frequency and particle density at the origin tend to $+\infty$. The time derivative at the origin tends to $-\infty$. The [left difference quotient at time one](BoltzmannSoft/Singularity/LeftSlope.lean) also tends to $-\infty$, so no finite left derivative exists there.
5. With $a=(2-\gamma)/3$, $\ell=1+1/a$ and $m=\lfloor\ell\rfloor+1$, the derivative $\partial_{x_1}^m f(t,x,0)$ is unbounded in every neighbourhood of $(1,0)$. For every smooth compactly supported cutoff $\chi$ equal to one near the phase origin and every $s>\ell+3/2$, the norm $\|\chi f(t)\|_{L_v^2H_x^s}$ is finite before time one and its left limsup is infinite.

The [statement](BoltzmannSoft/Main.lean) collects these conclusions for the same representative. [The proof](BoltzmannSoft/MainTheorem.lean) constructs it as a weighted Picard limit.

## Main results

Names in the following table are relative to `BoltzmannSoft`. The [correspondence tables](CORRESPONDENCE.md) give finer references for each equation and each step in the proof.

| Manuscript | Entry point |
|---|---|
| Theorem 1, finite and global cases | [`focusingStatement_holds` and `globalFocusingStatement_holds`](BoltzmannSoft/MainTheorem.lean) |
| Explicit smallness condition | [`safeAmplitude_le_amplitudeThreshold` and `rational_focusing`](BoltzmannSoft/Examples.lean) |
| Sharp initial Sobolev order | [`datum_phase_sobolev_iff` and `datum_spatial_sobolev_iff`](BoltzmannSoft/Data/SharpSobolev.lean) |
| Remark 2, bounded derivatives and the obstruction to free focusing | [`Initial.datum_Cb_iff` and `Initial.free_frequency_bounded`](BoltzmannSoft/Data/Intrinsic.lean) |
| Local time integrability of the collision frequency in $L^\infty_{x,v}$ | [`GasBall.frequency_norm_integrableOn`](BoltzmannSoft/Comparison/FrequencyNorm.lean) |
| Equations (1.3) and (1.4) | [`IsMildFixedPoint.breakdown`](BoltzmannSoft/Singularity/Solution.lean) and [`IsMildFixedPoint.sobolev_breakdown`](BoltzmannSoft/Spatial/Solution.lean) |
| Remark 3, failure of the global integrated-frequency bound for $\gamma\le -2$ | [`extended_large_time_obstruction`](BoltzmannSoft/Conservation/ExtendedObstruction.lean) |
| Remark 4, planar limits and one-dimensional cancellation | [`Plane.planarFocusingStatement_ae`](BoltzmannSoft/Plane/Raw.lean) and [`OneDimensional.collision_eq_zero`](BoltzmannSoft/Singularity/OneDimensional.lean) |

Remark 3 rules out a particular uniform estimate. The question of global conservative continuation for $\gamma\le-2$ remains open in the manuscript. Remark 4 concerns the pointwise limits in two dimensions, with the global threshold $\gamma>-1$. Its statement does not include a planar version of the full Sobolev theorem.

### A numerical example

The sufficient amplitude can be computed with rational arithmetic. For $\gamma=-1$, the following example is global and has critical order $s_*=2$.

```lean
import BoltzmannSoft.Examples

#eval BoltzmannSoft.SmallData.safeAmplitude (-1 : ℚ) 2  -- 1/786432
#check BoltzmannSoft.Examples.global_minus_one
```

[`Examples.lean`](BoltzmannSoft/Examples.lean) also proves that amplitudes $1/2359296$ and $5/22020096$ work up to time two at $\gamma=-2$ and $\gamma=-5/2$, respectively. These bounds are sufficient. The proof makes no optimality claim.

## The Challenge statement

[`Challenge.lean`](Challenge.lean) imports only Mathlib and sets out the angular law, datum, norms, equation, comparison class and singularities in 32 definitions. Lean Comparator takes this exercise as the problem statement. Both default build targets are independent of that file. The proof in [`Solution.lean`](Solution.lean) uses the same definitions from [`ChallengeStatement/Statement.lean`](BoltzmannSoft/ChallengeStatement/Statement.lean).

The theorem takes the original angular density. Nonnegativity almost everywhere on the cosine interval suffices, and the nonzero integral forces Lebesgue integrability there. [The angular transfer proof](BoltzmannSoft/ChallengeStatement/Lebesgue.lean) handles null sets and returns from the symmetrised Borel representative to the original law, including for competitors.

The equation at the initial endpoint uses a right time derivative. Gain and full loss are separately time integrable on each compact slab. [The equivalence proof](BoltzmannSoft/Comparison/ExtendedEquivalence.lean) also covers nonnegative extended integrals with $0\cdot\infty=0$. Fourier transforms use Mathlib's $2\pi$ convention. Localisation permits complex cutoffs.

### Applying the theorem

For the isotropic law $b=1$, this example takes the largest amplitude covered by the stated bound. The proof uses only the standalone interface.

```lean
import Solution

open MeasureTheory Set BoltzmannSoftChallenge

example {γ T : ℝ} (hγ : -3 < γ) (hneg : γ < 0) (hT : 1 < T) :
    ∃ f, SolutionOn γ (amplitude γ T) T (fun _ => 1) f := by
  obtain ⟨hε, _, solve⟩ := finite_time_focusing γ hγ hneg T hT
  have mass : (∫ _ in Icc (-1 : ℝ) 1, (1 : ℝ)) = 2 := by
    norm_num [setIntegral_const, Real.volume_real_Icc]
  exact (solve (fun _ => 1) (Filter.Eventually.of_forall fun _ => zero_le_one)
    mass _ hε le_rfl).2.2.2
```

## Differences in the proofs

[`DEVIATIONS.md`](DEVIATIONS.md) records each change of formulation or argument. Three estimates illustrate the choices.

- The contraction uses a [direct radial estimate](BoltzmannSoft/Characteristics/Radial.lean) with explicit constants. The [dyadic shell estimate](BoltzmannSoft/Characteristics/Shell.lean) in §2.1 is also proved.
- There are two proofs of critical Sobolev continuity. One uses [finite differences in phase space](BoltzmannSoft/Phase/Before.lean). The other follows the [velocity partition of §2.4](BoltzmannSoft/Phase/VelocityConvergence.lean), including [estimates uniform in the angular law and amplitude](BoltzmannSoft/Phase/UniformSobolev.lean).
- The uniform collision frequency profile (2.10) follows both from [the rescaled free annulus](BoltzmannSoft/Profile/AnnularPolar.lean) in §2.5 and from [integration on the full exterior](BoltzmannSoft/Profile/Dominated.lean) with the exact relative speed.

## Guarantees

The [verification record](docs/VERIFICATION.md) gives the proof revision, checksums and reproduction commands. All six checkers accepted both the standalone proof of Theorem 1 and the export of all 2,529 audited declarations.

[`scripts/audit.sh`](scripts/audit.sh) checks the source rules, matching statement text, import coverage, public declaration list and blueprint references. It builds the library and solution with warnings treated as errors, runs [110 type checks](Check.lean) and the Batteries linter, and validates Lean's transitive axiom reports for [all listed declarations](scripts/audited-declarations.txt). The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Lean Comparator](scripts/verify-comparator.sh) separately checks that the proof has the exercise's statement and uses only the permitted axioms. It replays the exported proof of Theorem 1 and its dependencies. [The library replay](scripts/verify-library.sh) exports all audited names from a local build, including results outside that dependency chain. These checks establish the Lean propositions. Assessing their fidelity to the TeX manuscript also requires mathematical review.

## Building

In a Git checkout with [elan](https://github.com/leanprover/elan), Git, Bash 4 or later and Python 3.10 or later, run

```sh
lake exe cache get
lake build --wfail
bash scripts/audit.sh
```

Alternatively, [`scripts/bootstrap-lean.sh`](scripts/bootstrap-lean.sh) installs the pinned toolchain and retrieves the Mathlib cache. On Linux x86-64 without elan, it installs elan locally under `.toolchains`. Use `scripts/lake` for Lake commands in that case.

The following additional checks require Linux with Bubblewrap (`bwrap`) and permission to create its namespaces. They can take substantially longer than an incremental build.

```sh
bash scripts/verify-comparator.sh --paranoid
bash scripts/verify-library.sh --paranoid
```

With `--paranoid`, Lake runs its default kernel and all five bundled checkers. Without that flag the comparison runs Lean, NanoDa and con-ron, and the library replay uses Lean's default kernel. To check the metadata against revision-pinned schemas, install PyYAML and jsonschema and run `python3 -I scripts/check-metadata.py`.

On pushes to `cutoff`, [GitHub Actions](.github/workflows/blueprint.yml) runs the [release gate](.github/workflows/audit.yml) with the audit and the comparison, validates the metadata and packages the guide as the `documentation-site` artifact.

## Repository layout

- [`manuscript/`](manuscript/) contains the TeX source used for the statement review.
- [`BoltzmannSoft.lean`](BoltzmannSoft.lean) imports the entire proof library. [The module map](docs/MODULE_MAP.md) lists the modules by topic and diagrams the main dependencies.
- [`Conventions.lean`](BoltzmannSoft/Conventions.lean) and [`Parameters.lean`](BoltzmannSoft/Parameters.lean) introduce the spaces, notation and critical exponents.
- [`CORRESPONDENCE.md`](CORRESPONDENCE.md) maps the manuscript to declarations. [`DEVIATIONS.md`](DEVIATIONS.md) records proof choices, additional results and exclusions.
- [`scripts/`](scripts/) contains the build, documentation and verification tools. [`formalization.yaml`](formalization.yaml) describes the scope, provenance and review status.

## Blueprint

The [printable blueprint](docs/ProofGuide.pdf) follows the two sections of the manuscript. The [sources](blueprint/src/) also generate a local site with a graph of 50 statements, links to 354 Lean declarations and a searchable index of the full audited library.

For a local build, install `leanblueprint==0.0.20` in a Python environment, plus XeLaTeX, latexmk, pdfcrop, pdf2svg, Graphviz and curl. The first web build downloads a checksum-pinned MathJax distribution. From the repository root run

```sh
bash scripts/build-blueprint.sh
python3 -m http.server --bind 127.0.0.1 --directory docbuild/site 8000
```

Open [localhost:8000](http://127.0.0.1:8000/) for the site. The generated PDF is `blueprint/print/print.pdf`. The site renders mathematics and the graph locally. Links to Lean source on GitHub point to the Git revision used to build the index.

## Formalisation and review

The proof is credited to GPT-6.3 Astra. A coordinating OpenAI Codex agent and six parallel Codex agents using this model developed the Lean code and supporting documents. Agents cross-reviewed proofs and checked the build and dependencies.

Lukas Niebel reviewed the Lean statements and compared them with their [TeX source](manuscript/Boltzmann-singularity-cutoff-soft-focusing.tex). Independent Codex and Claude agents also reviewed them.

The development adapts Apache-2.0 code from the [focusing branch of the Boltzmann singularities project](https://github.com/boltzmann-singularities/lean/tree/7d12bcbe4bec544ee412912e05c202d03a856dc3). The changes cover soft potentials, singular relative speeds, general normalised angular laws, admissible time horizons and the regularity and singularity assertions in this revision.

## Author and citation

The supplied manuscript is *Kinetic focusing for the Boltzmann equation with cutoff soft potentials*, dated 16 December 2026. It has no author byline or acknowledgements section. The source file [`manuscript/Boltzmann-singularity-cutoff-soft-focusing.tex`](manuscript/Boltzmann-singularity-cutoff-soft-focusing.tex) has SHA-256 digest `33554e2ce42ea25c55f1d18bf68d3eb9fb01dac119b23d13b0d42f192ca6a181`. For the software, see [`CITATION.cff`](CITATION.cff) and include the exact revision checked.

## Acknowledgements and licence

This work builds on Lean, Mathlib and the Boltzmann singularities project's earlier formalisation. The code is distributed under the [Apache License 2.0](LICENSE). See [NOTICE](NOTICE) for attribution.
