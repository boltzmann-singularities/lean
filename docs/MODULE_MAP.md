# Module map

<a id="fluid-map"></a>

## Prescribing a singular current

This map follows Theorem 1 and Remarks 2–4 of the
[fluid manuscript](../manuscript/Boltzmann-singularity-fluid.tex).
The [standalone theorem](#topic-challengestatement) is
`BoltzmannBlowupChallenge.finite_time_singularities` in [Solution.lean](../Solution.lean).
The [correspondence tables](../CORRESPONDENCE.md) identify the Lean
statements for each part of the proof. The [deviation log](../DEVIATIONS.md)
explains changes in formulation and proof.

In Theorem 1 the viscosity-two Navier–Stokes velocity supplies both
the regular gas and the target profile for the rescaled current. Remark 2
allows an independent solenoidal target satisfying (H), including a
profile specified by weak spatial derivatives. A zero fluid velocity and
a nonzero self-similar target give an unconditional example. Only the
[application at time one half](#fluid-example) assumes the whole-space
viscosity-one trajectory and estimates of Alpöge–Buckmaster.

```mermaid
flowchart TD
  flow["Classical flow · (1.2)"] --> thermal["Regular family · §2"]
  seed["Thermal seed and signs"] --> thermal
  profile["Window compactness · (H)"] --> inverse["Inverse transport · (3.1)"]
  inverse --> approximants["Admissible packets · (3.2)–(3.3)"]
  approximants --> pulse["Gaussian series · (3.4)"]
  pulse --> mild["Perturbed solutions · §5"]
  pulse --> cuts["Finite upper cuts · §5.2"]
  cuts --> mild
  thermal --> mild
  gain["Gain and mass · §4"] --> mild
  mild --> trace["Trace and entropy · §5.3"]
  mild --> match["Full current · (1.3)"]
  pulse --> match
  match --> density["Two density behaviours · §6.2"]
  trace --> diag["Choice of a common sequence · §6.3"]
  density --> diag
  thermal --> floor["Positive lower bound · (6.3)"]
  gain --> floor
  floor --> density
  thermal --> diag
  diag --> global["Renormalised continuations · Remark 4"]
  global --> limit["Leray limits · Remark 4"]
  diag --> statement["Theorem 1 and Remarks 2–4"]
  limit --> statement
  mild --> unique["Mild uniqueness · Remark 3"]
  unique --> statement
  statement --> target["ChallengeStatement.Fluid.Main and Solution"]
```

The [Gaussian construction](#fluid-gaussian) carries the same packets
from (3.4) to the solutions with initial data (5.1). Remark 3 gives a
second derivative lower bound in the bounded-density case, local mild
continuation across the focus and uniqueness in the stated mild class.
For Remark 4, the proof restarts from the positive trace at a time
strictly after focusing. Entropy compactness, the weak momentum identity
and control of the acoustic part give the [Leray limits](#fluid-leray).
Both singular families and the smooth comparison share one subsequence.

## Reading the library

The tables cover **1,279** mathematical and statement modules. These
comprise 1,245 modules in `BoltzmannBlowup.Fluid` including its entry
point, six standalone statement and comparison modules, and 28 shared
kinetic helpers. The [verification tools](#topic-verification) include
the separate axiom audit. The diagram shows mathematical dependencies.
Each file lists its direct imports.

Within each topic the modules are listed in dependency order. Example
declarations omit `BoltzmannBlowup.` or, for the standalone definitions,
`BoltzmannBlowupChallenge.`. Thus `Fluid.` stands for `BoltzmannBlowup.Fluid.`.

- [The standalone theorem](#topic-challengestatement)
- [§1 · Statements, equations and outputs](#fluid-statements)
- [§1 · Navier–Stokes trajectories](#fluid-flow)
- [§1 · Dilation, compactness and weak derivatives](#fluid-profiles)
- [§1 · Examples and the conditional application](#fluid-example)
- [§2 · Transport and diffusion of temperature](#fluid-heat)
- [§2 · Collision invariants and the expansion](#fluid-expansion)
- [§2 · Initial data and entropy](#fluid-data)
- [§2 · Local existence in the fluctuation space](#fluid-local)
- [§2 · Spectral gap and the energy estimate](#fluid-gap)
- [§2 · Extension of the background](#fluid-regular)
- [§3 · The inverse in Fourier variables](#fluid-inverse)
- [§3 · Positive pulses and incoming velocity bounds](#fluid-pulse)
- [§§3–6 · The Gaussian series and its solutions](#fluid-gaussian)
- [§4 · Gain and mass](#fluid-gain)
- [§5 · Existence, stability and truncations](#fluid-mild)
- [§5 · Regularity and differentiation](#fluid-classical)
- [§5 · Derivative estimates, moments and entropy](#fluid-estimates)
- [§6 · Matching and loss of regularity](#fluid-current)
- [§6 · Simultaneous selection and mild uniqueness](#fluid-diagonal)
- [Remark 4 · Finite caps and entropy](#fluid-cap)
- [Remark 4 · Compactness and global continuation](#fluid-continuation)
- [Remark 4 · Entropy and the limiting flux](#fluid-fluctuations)
- [Remark 4 · Transport and averaging](#fluid-acoustic)
- [Remark 4 · The Leray limit](#fluid-leray)
- [Shared kinetic helpers](#kinetic-support)
  - [Velocity weights and collisions](#support-geometry)
  - [Transport and changes of variables](#support-transport)
  - [Regularity and derivative tests](#support-regularity)
- [Root and verification modules](#topic-verification)

<a id="topic-challengestatement"></a>

## The standalone theorem

[Challenge.lean](../Challenge.lean) states the comparison target using
Mathlib. `ChallengeStatement.Statement` supplies the corresponding
definitions for the proof. The five `ChallengeStatement.Fluid` modules
relate the classical, weak and global formulations to those definitions.
`Fluid.Registry.same_field` gives Theorem 1, `Fluid.Registry.independent` and
`Fluid.Registry.weak` cover the two forms of Remark 2, and `Fluid.Registry.unique`
gives mild uniqueness. The prescription includes the global continuations
and current limits in Remark 4. `Fluid.Registry.example_zero` and
`Fluid.Registry.application` give the unconditional example and conditional
application respectively.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.ChallengeStatement.Statement`](../BoltzmannBlowup/ChallengeStatement/Statement.lean) | Standalone definitions for the fluid theorem and Remarks 2–4 | `Incompressible.Prescription` |
| [`BoltzmannBlowup.ChallengeStatement.Fluid.Solutions`](../BoltzmannBlowup/ChallengeStatement/Fluid/Solutions.lean) | The gas and its strong trace in the standalone statement | `Fluid.Registry.unique` |
| [`BoltzmannBlowup.ChallengeStatement.Fluid.Global`](../BoltzmannBlowup/ChallengeStatement/Fluid/Global.lean) | Global limits in the standalone statement | `Fluid.Registry.family` |
| [`BoltzmannBlowup.ChallengeStatement.Fluid.Inputs`](../BoltzmannBlowup/ChallengeStatement/Fluid/Inputs.lean) | The fluid hypotheses in the standalone statement | `Fluid.Registry.input` |
| [`BoltzmannBlowup.ChallengeStatement.Fluid.Main`](../BoltzmannBlowup/ChallengeStatement/Fluid/Main.lean) | The fluid theorem and applications in the standalone statement | `Fluid.Registry.application` |
| [`BoltzmannBlowup.ChallengeStatement.Fluid.InitialTime`](../BoltzmannBlowup/ChallengeStatement/Fluid/InitialTime.lean) | Independent prescription on the open time interval | `Fluid.Registry.weak_open` |

<a id="fluid-statements"></a>

## §1 · Statements, equations and outputs

The common vocabulary includes the collision operator, the scaled current, the family of solutions, the similarity norm and the profile paths. The Eulerian identities recover (1.1) from the line equation, including the initial right derivative.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Fluid.Basic`](../BoltzmannBlowup/Fluid/Basic.lean) | Maxwell molecules in the incompressible scaling | `Fluid.axis` |
| [`BoltzmannBlowup.Fluid.Space`](../BoltzmannBlowup/Fluid/Space.lean) | The norm of the prescribed current | `Fluid.profilePath` |
| [`BoltzmannBlowup.Fluid.Hydro`](../BoltzmannBlowup/Fluid/Hydro.lean) | Smooth Navier–Stokes data on closed intervals | `Fluid.HydroSolution` |
| [`BoltzmannBlowup.Fluid.Entropy`](../BoltzmannBlowup/Fluid/Entropy.lean) | Relative entropy with respect to the uniform gas | `Fluid.entropy` |
| [`BoltzmannBlowup.Fluid.Profile`](../BoltzmannBlowup/Fluid/Profile.lean) | The family of target profiles | `Fluid.Profile` |
| [`BoltzmannBlowup.Fluid.Statement`](../BoltzmannBlowup/Fluid/Statement.lean) | Statement of the fluid theorem | `Fluid.FluidStatement` |
| [`BoltzmannBlowup.Fluid.Conventions`](../BoltzmannBlowup/Fluid/Conventions.lean) | Notation in the fluid manuscript | `Fluid.current_moment` |
| [`BoltzmannBlowup.Fluid.Eulerian.Chain`](../BoltzmannBlowup/Fluid/Eulerian/Chain.lean) | Eulerian and material derivatives on the half-open time slab | `Fluid.Eulerian.characteristic_iff` |
| [`BoltzmannBlowup.Fluid.Eulerian.Equation`](../BoltzmannBlowup/Fluid/Eulerian/Equation.lean) | Pointwise Boltzmann equation at a fixed position | `Fluid.ClassicalSolution.pde_zero` |
| [`BoltzmannBlowup.Fluid.Eulerian.Collision`](../BoltzmannBlowup/Fluid/Eulerian/Collision.lean) | Coordinate and integral forms of the classical equation | `Fluid.ClassicalSolution.pde_integral` |
| [`BoltzmannBlowup.Fluid.Eulerian.Continuity`](../BoltzmannBlowup/Fluid/Eulerian/Continuity.lean) | Continuity of the terms in the Eulerian equation | `Fluid.ClassicalSolution.continuousOn_collision` |
| [`BoltzmannBlowup.Fluid.Eulerian.Main`](../BoltzmannBlowup/Fluid/Eulerian/Main.lean) | Eulerian Boltzmann equation for the rescaled gas and the solution families | `Fluid.PreparedFamily.pde_zero` |
| [`BoltzmannBlowup.Fluid.Main`](../BoltzmannBlowup/Fluid/Main.lean) | Prescription of a singular current in the fluid limit | `Fluid.application` |
| [`BoltzmannBlowup.Fluid.MainTheorem`](../BoltzmannBlowup/Fluid/MainTheorem.lean) | The fluid theorem and its two applications | `Fluid.unconditional_small_entropy` |
| [`BoltzmannBlowup.Fluid`](../BoltzmannBlowup/Fluid.lean) | Fluid limit and prescription of singular currents | `Fluid.global_classical` |

<a id="fluid-flow"></a>

## §1 · Navier–Stokes trajectories

The pressure and the momentum identity give two descriptions of the same class of smooth trajectories on every earlier slab.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Fluid.Pressure.Basic`](../BoltzmannBlowup/Fluid/Pressure/Basic.lean) | Classical Navier–Stokes solutions in all Sobolev orders | `Fluid.Pressure.time_eq_dt` |
| [`BoltzmannBlowup.Fluid.Pressure.Paths`](../BoltzmannBlowup/Fluid/Pressure/Paths.lean) | Strongly continuous spatial L² paths | `Fluid.SobolevSlab.sum` |
| [`BoltzmannBlowup.Fluid.Pressure.Embedding`](../BoltzmannBlowup/Fluid/Pressure/Embedding.lean) | Uniform spatial Sobolev embedding for the classical flow | `Fluid.SobolevSlab.regular` |
| [`BoltzmannBlowup.Fluid.Pressure.Product`](../BoltzmannBlowup/Fluid/Pressure/Product.lean) | Multiplication of smooth Sobolev paths | `Fluid.Pressure.source_mul` |
| [`BoltzmannBlowup.Fluid.Pressure.Time`](../BoltzmannBlowup/Fluid/Pressure/Time.lean) | Integration in time on the closed fluid slab | `Fluid.Pressure.Evolves.mul` |
| [`BoltzmannBlowup.Fluid.Pressure.Primitive`](../BoltzmannBlowup/Fluid/Pressure/Primitive.lean) | Spatial derivatives and L² regularity of time primitives | `Fluid.Pressure.primitive_mem` |
| [`BoltzmannBlowup.Fluid.Pressure.Coordinates`](../BoltzmannBlowup/Fluid/Pressure/Coordinates.lean) | Coordinate calculus for the canonical pressure | `Fluid.Pressure.Evolves.component` |
| [`BoltzmannBlowup.Fluid.Pressure.Plancherel`](../BoltzmannBlowup/Fluid/Pressure/Plancherel.lean) | Plancherel for the integral transform | `Fluid.Pressure.inverse_l2` |
| [`BoltzmannBlowup.Fluid.Pressure.Forward`](../BoltzmannBlowup/Fluid/Pressure/Forward.lean) | Fourier decay of the pressure source | `Fluid.Pressure.Source.rapid` |
| [`BoltzmannBlowup.Fluid.Pressure.Symbol`](../BoltzmannBlowup/Fluid/Pressure/Symbol.lean) | The double Riesz multiplier for pressure | `Fluid.Pressure.Source.weighted_dx` |
| [`BoltzmannBlowup.Fluid.Pressure.Inverse`](../BoltzmannBlowup/Fluid/Pressure/Inverse.lean) | Classical spatial pressure and its derivatives | `Fluid.Pressure.Source.poisson` |
| [`BoltzmannBlowup.Fluid.Pressure.Contraction`](../BoltzmannBlowup/Fluid/Pressure/Contraction.lean) | L² contraction of the pressure multiplier | `Fluid.Pressure.Source.solve_slab` |
| [`BoltzmannBlowup.Fluid.Pressure.Fubini`](../BoltzmannBlowup/Fluid/Pressure/Fubini.lean) | Passing time integrals through the pressure operator | `Fluid.Pressure.Evolves.solve` |
| [`BoltzmannBlowup.Fluid.Pressure.Canonical`](../BoltzmannBlowup/Fluid/Pressure/Canonical.lean) | The canonical pressure and acceleration | `Fluid.Pressure.Velocity.rate_div` |
| [`BoltzmannBlowup.Fluid.Pressure.Testing`](../BoltzmannBlowup/Fluid/Pressure/Testing.lean) | Compact testing for the pressure argument | `Fluid.Pressure.Test.deriv` |
| [`BoltzmannBlowup.Fluid.Pressure.Curl`](../BoltzmannBlowup/Fluid/Pressure/Curl.lean) | Pressure cancellation and the curl of the integrated discrepancy | `Fluid.Pressure.discrepancy_curl` |
| [`BoltzmannBlowup.Fluid.Pressure.Harmonic`](../BoltzmannBlowup/Fluid/Pressure/Harmonic.lean) | Vanishing of the integrated discrepancy | `Fluid.Pressure.velocity_evolves` |
| [`BoltzmannBlowup.Fluid.Pressure.Classical`](../BoltzmannBlowup/Fluid/Pressure/Classical.lean) | Classical consequences of the regular slab formulation | `Fluid.StrongFlow.classicalFlow` |
| [`BoltzmannBlowup.Fluid.Pressure.Main`](../BoltzmannBlowup/Fluid/Pressure/Main.lean) | Classical and strong formulations of the fluid input | `Fluid.classicalFlow_iff_NS` |
| [`BoltzmannBlowup.Fluid.WeakNS.Basic`](../BoltzmannBlowup/Fluid/WeakNS/Basic.lean) | Distributional Navier–Stokes equations for the regular velocity input | `Fluid.DistributionalFlow` |
| [`BoltzmannBlowup.Fluid.WeakNS.Interior`](../BoltzmannBlowup/Fluid/WeakNS/Interior.lean) | Spacetime test functions and integrability | `Fluid.WeakNS.momentum_integrable` |
| [`BoltzmannBlowup.Fluid.WeakNS.TimeTests`](../BoltzmannBlowup/Fluid/WeakNS/TimeTests.lean) | Compact time tests inside a regular slab | `Fluid.WeakNS.TimeTest.primitive` |
| [`BoltzmannBlowup.Fluid.WeakNS.Separation`](../BoltzmannBlowup/Fluid/WeakNS/Separation.lean) | Separated tests in the distributional equations | `Fluid.WeakNS.Laws.momentum_test` |
| [`BoltzmannBlowup.Fluid.WeakNS.Spatial`](../BoltzmannBlowup/Fluid/WeakNS/Spatial.lean) | Spatial testing of divergence and the canonical acceleration | `Fluid.WeakNS.rate_pairing` |
| [`BoltzmannBlowup.Fluid.WeakNS.Converse`](../BoltzmannBlowup/Fluid/WeakNS/Converse.lean) | Distributional identities for the classical solution | `Fluid.ClassicalFlow.distributionalFlow` |
| [`BoltzmannBlowup.Fluid.WeakNS.Domain`](../BoltzmannBlowup/Fluid/WeakNS/Domain.lean) | Tests on the whole open time interval | `Fluid.WeakNS.full_momentum_integrable` |
| [`BoltzmannBlowup.Fluid.WeakNS.TimeLaw`](../BoltzmannBlowup/Fluid/WeakNS/TimeLaw.lean) | Integrating a distributional time equation | `Fluid.WeakNS.time_law` |
| [`BoltzmannBlowup.Fluid.WeakNS.Discrepancy`](../BoltzmannBlowup/Fluid/WeakNS/Discrepancy.lean) | Orthogonality of the integrated discrepancy | `Fluid.WeakNS.Laws.discrepancy_curl` |
| [`BoltzmannBlowup.Fluid.WeakNS.Recovery`](../BoltzmannBlowup/Fluid/WeakNS/Recovery.lean) | Recovery of the classical evolution | `Fluid.DistributionalFlow.strongFlow` |
| [`BoltzmannBlowup.Fluid.WeakNS.Main`](../BoltzmannBlowup/Fluid/WeakNS/Main.lean) | Equivalence of distributional, classical and regular fluid hypotheses | `Fluid.NS_iff_distributional` |

<a id="fluid-profiles"></a>

## §1 · Dilation, compactness and weak derivatives

The closed graph of the weak derivative gives a complete space of profiles. This identifies finite uniform nets of paths with relative compactness in (H). Averaging the paths gives the weak version of Remark 2.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Fluid.Space.Algebra`](../BoltzmannBlowup/Fluid/Space/Algebra.lean) | Linear operations and estimates in X | `Fluid.xNorm_sub_bound` |
| [`BoltzmannBlowup.Fluid.Space.Dilation`](../BoltzmannBlowup/Fluid/Space/Dilation.lean) | Dilation and the current norm | `Fluid.rescale_rescale` |
| [`BoltzmannBlowup.Fluid.Rough.Basic`](../BoltzmannBlowup/Fluid/Rough/Basic.lean) | Prescribed fields with weak gradients | `Fluid.RoughConclusion` |
| [`BoltzmannBlowup.Fluid.Space.Tails`](../BoltzmannBlowup/Fluid/Space/Tails.lean) | Control of Lᵖ tails in velocity or position | `Fluid.outside_tendsto` |
| [`BoltzmannBlowup.Fluid.Space.Cutoff`](../BoltzmannBlowup/Fluid/Space/Cutoff.lean) | Spatial cutoffs in the profile space | `Fluid.spatialCut_error_deriv_bound` |
| [`BoltzmannBlowup.Fluid.Space.Compact`](../BoltzmannBlowup/Fluid/Space/Compact.lean) | Approximation by compactly supported fields | `Fluid.exists_compact_X` |
| [`BoltzmannBlowup.Fluid.Space.Sobolev`](../BoltzmannBlowup/Fluid/Space/Sobolev.lean) | Sobolev inequality in the space of profiles | `Fluid.sobolev_X` |
| [`BoltzmannBlowup.Fluid.Space.Paths`](../BoltzmannBlowup/Fluid/Space/Paths.lean) | Boundedness of the rescaled trajectories | `Fluid.profilePath_one` |
| [`BoltzmannBlowup.Fluid.Space.Limit`](../BoltzmannBlowup/Fluid/Space/Limit.lean) | Limits in the profile norm | `Fluid.xLimit_of_dominated` |
| [`BoltzmannBlowup.Fluid.Space.Rescale`](../BoltzmannBlowup/Fluid/Space/Rescale.lean) | Joint continuity of dilation | `Fluid.XLimit.rescale` |
| [`BoltzmannBlowup.Fluid.Rough.Algebra`](../BoltzmannBlowup/Fluid/Rough/Algebra.lean) | Sum norm on values and weak derivatives | `Fluid.Rough.finite_path` |
| [`BoltzmannBlowup.Fluid.Rough.Weak`](../BoltzmannBlowup/Fluid/Rough/Weak.lean) | Weak derivatives under the profile scaling | `Fluid.Rough.error_value` |
| [`BoltzmannBlowup.Fluid.Rough.Compatibility`](../BoltzmannBlowup/Fluid/Rough/Compatibility.lean) | Compatibility with classical representatives | `Fluid.Rough.of_smooth` |
| [`BoltzmannBlowup.Fluid.CompactProfile.Pair`](../BoltzmannBlowup/Fluid/CompactProfile/Pair.lean) | The normed product for hypothesis (H) | `Fluid.CompactProfile.test_pair` |
| [`BoltzmannBlowup.Fluid.CompactProfile.Graph`](../BoltzmannBlowup/Fluid/CompactProfile/Graph.lean) | The closed graph of the weak gradient | `Fluid.CompactProfile.mem_graph` |
| [`BoltzmannBlowup.Fluid.CompactProfile.Value`](../BoltzmannBlowup/Fluid/CompactProfile/Value.lean) | The velocity determines the weak derivative | `Fluid.CompactProfile.dist_of_velocity` |
| [`BoltzmannBlowup.Fluid.CompactProfile.Net`](../BoltzmannBlowup/Fluid/CompactProfile/Net.lean) | Finite nets in the continuous path space | `Fluid.CompactProfile.uniform_net_iff` |
| [`BoltzmannBlowup.Fluid.CompactProfile.Curve`](../BoltzmannBlowup/Fluid/CompactProfile/Curve.lean) | Relative compactness on the observation interval | `Fluid.CompactProfile.compact_path_iff` |
| [`BoltzmannBlowup.Fluid.CompactProfile.Scaling`](../BoltzmannBlowup/Fluid/CompactProfile/Scaling.lean) | Representing the rescaled paths in X | `Fluid.CompactProfile.smooth_iff` |
| [`BoltzmannBlowup.Fluid.CompactProfile.Tensor`](../BoltzmannBlowup/Fluid/CompactProfile/Tensor.lean) | The Euclidean gradient norm | `Fluid.CompactProfile.grad_le_homogeneous` |
| [`BoltzmannBlowup.Fluid.CompactProfile.Liminf`](../BoltzmannBlowup/Fluid/CompactProfile/Liminf.lean) | Strict positivity of the scaled lower limit | `Fluid.CompactProfile.RelativeCompact.liminf_iff` |
| [`BoltzmannBlowup.Fluid.CompactProfile.Matrix`](../BoltzmannBlowup/Fluid/CompactProfile/Matrix.lean) | The Euclidean tensor convention for the profile Banach space | `Fluid.CompactProfile.matrix_norm` |
| [`BoltzmannBlowup.Fluid.CompactProfile.Literal`](../BoltzmannBlowup/Fluid/CompactProfile/Literal.lean) | Relative compactness with the Euclidean matrix norm | `Fluid.CompactProfile.matrix_compact_iff` |
| [`BoltzmannBlowup.Fluid.CompactProfile.Hypothesis`](../BoltzmannBlowup/Fluid/CompactProfile/Hypothesis.lean) | Hypothesis (H) in the path Banach space | `Fluid.StrongFlow.profile_iff_compact` |
| [`BoltzmannBlowup.Fluid.Rough.Kernel`](../BoltzmannBlowup/Fluid/Rough/Kernel.lean) | A spatial averaging kernel for rough profiles | `Fluid.Rough.moll_scaled` |
| [`BoltzmannBlowup.Fluid.Rough.Average`](../BoltzmannBlowup/Fluid/Rough/Average.lean) | The spatial averaging inequality in Lᵖ | `Fluid.Rough.average_bound` |
| [`BoltzmannBlowup.Fluid.Rough.Translation`](../BoltzmannBlowup/Fluid/Rough/Translation.lean) | Continuity and contraction of translations and averages | `Fluid.Rough.moll_cont` |
| [`BoltzmannBlowup.Fluid.Rough.Convolution`](../BoltzmannBlowup/Fluid/Rough/Convolution.lean) | Mollification of weakly differentiable fields | `Fluid.Rough.moll_div` |
| [`BoltzmannBlowup.Fluid.Rough.Smooth`](../BoltzmannBlowup/Fluid/Rough/Smooth.lean) | Joint continuity of regularisation in the X distance | `Fluid.Rough.two_centres` |
| [`BoltzmannBlowup.Fluid.Rough.Paths`](../BoltzmannBlowup/Fluid/Rough/Paths.lean) | From a weak target to smooth spatial profiles | `Fluid.Rough.gap_limit` |
| [`BoltzmannBlowup.Fluid.MatrixNorm.Basic`](../BoltzmannBlowup/Fluid/MatrixNorm/Basic.lean) | The Euclidean matrix norm in the matching condition | `Fluid.MatrixNorm.tendsto_graph` |
| [`BoltzmannBlowup.Fluid.Rough.Local`](../BoltzmannBlowup/Fluid/Rough/Local.lean) | Stability of local H¹ convergence | `Fluid.Rough.local_classical` |
| [`BoltzmannBlowup.Fluid.Rough.Net`](../BoltzmannBlowup/Fluid/Rough/Net.lean) | Compactness after smoothing rough targets | `Fluid.Rough.regular_profile` |
| [`BoltzmannBlowup.Fluid.Rough.Transfer`](../BoltzmannBlowup/Fluid/Rough/Transfer.lean) | Matching the weak target | `Fluid.Rough.transfer` |
| [`BoltzmannBlowup.Fluid.Rough.Main`](../BoltzmannBlowup/Fluid/Rough/Main.lean) | Independent rough profiles | `Fluid.independent_rough` |
| [`BoltzmannBlowup.Fluid.CompactProfile.Main`](../BoltzmannBlowup/Fluid/CompactProfile/Main.lean) | The fluid conclusion from the literal compactness hypothesis | `Fluid.AlpogeBuckmaster.compact_hypothesis` |
| [`BoltzmannBlowup.Fluid.MatrixNorm.Local`](../BoltzmannBlowup/Fluid/MatrixNorm/Local.lean) | The H¹ norm on each spatial ball | `Fluid.MatrixNorm.tendsto_h1Norm` |
| [`BoltzmannBlowup.Fluid.MatrixNorm.Ball`](../BoltzmannBlowup/Fluid/MatrixNorm/Ball.lean) | The Sobolev space H¹ on a ball | `Fluid.MatrixNorm.norm_ofWeakOn` |
| [`BoltzmannBlowup.Fluid.MatrixNorm.Convergence`](../BoltzmannBlowup/Fluid/MatrixNorm/Convergence.lean) | Strong H¹ convergence for fields on balls | `Fluid.LocalH1.h1_graph` |
| [`BoltzmannBlowup.Fluid.MatrixNorm.Rate`](../BoltzmannBlowup/Fluid/MatrixNorm/Rate.lean) | Growth and divergence of the gradient at the focus | `Fluid.MatrixNorm.homogeneous_tendsto_atTop` |
| [`BoltzmannBlowup.Fluid.MatrixNorm.Growth`](../BoltzmannBlowup/Fluid/MatrixNorm/Growth.lean) | Gradient growth of the current and of the prescribed field | `Fluid.Profile.matrix_rate` |
| [`BoltzmannBlowup.Fluid.MatrixNorm.Limit`](../BoltzmannBlowup/Fluid/MatrixNorm/Limit.lean) | Matching in X with the Euclidean gradient norm | `Fluid.RoughMatches.matrix_graph` |
| [`BoltzmannBlowup.Fluid.MatrixNorm.Main`](../BoltzmannBlowup/Fluid/MatrixNorm/Main.lean) | Theorem 1 (iii) and (iv) with the Euclidean gradient norm | `Fluid.RoughBoundedDensity.quotient_graph` |

<a id="fluid-example"></a>

## §1 · Examples and the conditional application

An explicit smooth, compactly supported swirl supplies a nonzero target.
The conditional application assumes `Fluid.AlpogeBuckmaster` for a
viscosity-one trajectory $u^{(1)}$. The rotating profile estimates give
(H) for $u(t,x)=2u^{(1)}(2t,x)$ at $T=1/2$. Verification of the numerical
certificate lies outside this application.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Fluid.External.Input`](../BoltzmannBlowup/Fluid/External/Input.lean) | The conditional whole-space Navier–Stokes input | `Fluid.AlpogeBuckmaster.ns` |
| [`BoltzmannBlowup.Fluid.External.Decay`](../BoltzmannBlowup/Fluid/External/Decay.lean) | Continuity on the orbit of the similarity profile | `Fluid.RotatingProfile.orbit_limit` |
| [`BoltzmannBlowup.Fluid.External.Period`](../BoltzmannBlowup/Fluid/External/Period.lean) | Reduction of phase to a compact interval | `Fluid.RotatingProfile.subsequence` |
| [`BoltzmannBlowup.Fluid.External.Orbit`](../BoltzmannBlowup/Fluid/External/Orbit.lean) | Compactness of the similarity paths | `Fluid.RotatingProfile.compact` |
| [`BoltzmannBlowup.Fluid.External.Rate`](../BoltzmannBlowup/Fluid/External/Rate.lean) | The profile error and the lower blow-up rate | `Fluid.AlpogeBuckmaster.profile` |
| [`BoltzmannBlowup.Fluid.Example.SelfSimilar`](../BoltzmannBlowup/Fluid/Example/SelfSimilar.lean) | Self-similar examples for the profile hypothesis | `Fluid.Example.selfSimilar_profile` |
| [`BoltzmannBlowup.Fluid.Example.Swirl`](../BoltzmannBlowup/Fluid/Example/Swirl.lean) | An explicit compactly supported solenoidal field | `Fluid.Example.swirl_ne` |
| [`BoltzmannBlowup.Fluid.Example.Zero`](../BoltzmannBlowup/Fluid/Example/Zero.lean) | The zero fluid trajectory | `Fluid.Example.ns_zero` |
| [`BoltzmannBlowup.Fluid.Example.Main`](../BoltzmannBlowup/Fluid/Example/Main.lean) | An unconditional choice of the two fields | `Fluid.Example.swirl_nonzero` |

<a id="fluid-heat"></a>

## §2 · Transport and diffusion of temperature

The scalar equation produces two signs of the density defect at the focus. Its seed has compact support and the positive branch has strictly positive value there.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Fluid.Advection.Integral`](../BoltzmannBlowup/Fluid/Advection/Integral.lean) | Spatial derivatives of the temperature integrals | `Fluid.Thermal.Advection.Controlled.contDiff` |
| [`BoltzmannBlowup.Fluid.Advection.Slices`](../BoltzmannBlowup/Fluid/Advection/Slices.lean) | Bounded derivatives on temperature slices | `Fluid.Thermal.Advection.sum_word` |
| [`BoltzmannBlowup.Fluid.Advection.Kernel`](../BoltzmannBlowup/Fluid/Advection/Kernel.lean) | Gaussian propagation for the temperature | `Fluid.Thermal.Advection.heat_continuous` |
| [`BoltzmannBlowup.Fluid.Advection.Duhamel`](../BoltzmannBlowup/Fluid/Advection/Duhamel.lean) | Spatial calculus for the heat equation with source | `Fluid.Thermal.Advection.response_bounded` |
| [`BoltzmannBlowup.Fluid.Advection.Gaussian`](../BoltzmannBlowup/Fluid/Advection/Gaussian.lean) | Gaussian integration by parts for spatial derivatives | `Fluid.Thermal.Advection.heat_gradient` |
| [`BoltzmannBlowup.Fluid.Advection.Order`](../BoltzmannBlowup/Fluid/Advection/Order.lean) | Finite-order estimates for temperature products | `Fluid.Thermal.Advection.velocity_order` |
| [`BoltzmannBlowup.Fluid.Advection.Drift`](../BoltzmannBlowup/Fluid/Advection/Drift.lean) | Divergence form of the temperature source | `Fluid.Thermal.Advection.source_bound` |
| [`BoltzmannBlowup.Fluid.Advection.Free`](../BoltzmannBlowup/Fluid/Advection/Free.lean) | Evolution of the homogeneous temperature field | `Fluid.Thermal.Advection.heat_integrated` |
| [`BoltzmannBlowup.Fluid.Advection.Regular`](../BoltzmannBlowup/Fluid/Advection/Regular.lean) | Square-integrability of the temperature response | `Fluid.Thermal.Advection.free_regular` |
| [`BoltzmannBlowup.Fluid.Advection.Triangle`](../BoltzmannBlowup/Fluid/Advection/Triangle.lean) | Interchanging the two time integrals | `Fluid.Thermal.Advection.response_integrated` |
| [`BoltzmannBlowup.Fluid.Advection.Evolution`](../BoltzmannBlowup/Fluid/Advection/Evolution.lean) | The inhomogeneous temperature equation on a closed interval | `Fluid.Thermal.Advection.driven_component` |
| [`BoltzmannBlowup.Fluid.Advection.Weight`](../BoltzmannBlowup/Fluid/Advection/Weight.lean) | An exponential time weight for the temperature iteration | `Fluid.Thermal.Advection.weighted_integral` |
| [`BoltzmannBlowup.Fluid.Advection.Picard`](../BoltzmannBlowup/Fluid/Advection/Picard.lean) | Convergence at each spatial order on the whole slab | `Fluid.Thermal.Advection.term_series` |
| [`BoltzmannBlowup.Fluid.Advection.Series`](../BoltzmannBlowup/Fluid/Advection/Series.lean) | Termwise differentiation of the temperature series | `Fluid.Thermal.Advection.Series.source_majorant` |
| [`BoltzmannBlowup.Fluid.Advection.Fixed`](../BoltzmannBlowup/Fluid/Advection/Fixed.lean) | Summing the temperature equation | `Fluid.Thermal.Advection.fixed` |
| [`BoltzmannBlowup.Fluid.Advection.Main`](../BoltzmannBlowup/Fluid/Advection/Main.lean) | Existence for the transported temperature profile | `Fluid.Thermal.heat_exists` |
| [`BoltzmannBlowup.Fluid.HeatPositive.Row`](../BoltzmannBlowup/Fluid/HeatPositive/Row.lean) | One-dimensional tests for the temperature equation | `Fluid.Thermal.Positive.ray_smooth` |
| [`BoltzmannBlowup.Fluid.HeatPositive.Algebra`](../BoltzmannBlowup/Fluid/HeatPositive/Algebra.lean) | Quadratic polynomials on spatial rays | `Fluid.Thermal.Positive.dot` |
| [`BoltzmannBlowup.Fluid.HeatPositive.Contact`](../BoltzmannBlowup/Fluid/HeatPositive/Contact.lean) | Comparison with a strict lower barrier | `Fluid.Thermal.Positive.comparison` |
| [`BoltzmannBlowup.Fluid.HeatPositive.Nonnegative`](../BoltzmannBlowup/Fluid/HeatPositive/Nonnegative.lean) | Whole-space nonnegativity for the temperature | `Fluid.Thermal.Heat.nonnegative` |
| [`BoltzmannBlowup.Fluid.HeatPositive.Moving`](../BoltzmannBlowup/Fluid/HeatPositive/Moving.lean) | Derivatives of a moving polynomial | `Fluid.Thermal.Positive.interior_space` |
| [`BoltzmannBlowup.Fluid.HeatPositive.Strict`](../BoltzmannBlowup/Fluid/HeatPositive/Strict.lean) | Strict differential inequality inside the moving ball | `Fluid.Thermal.Positive.interior_strict` |
| [`BoltzmannBlowup.Fluid.HeatPositive.Bump`](../BoltzmannBlowup/Fluid/HeatPositive/Bump.lean) | The localized travelling barrier | `Fluid.Thermal.Positive.bump_fits` |
| [`BoltzmannBlowup.Fluid.HeatPositive.Main`](../BoltzmannBlowup/Fluid/HeatPositive/Main.lean) | Strict positivity of the transported temperature | `Fluid.Thermal.Heat.positive` |

<a id="fluid-expansion"></a>

## §2 · Collision invariants and the expansion

The Hilbert expansion separates the leading modes of the Maxwellian from the pressure, stress and thermal corrections. The heat family gives (2.1).

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Fluid.Expansion.Gaussian`](../BoltzmannBlowup/Fluid/Expansion/Gaussian.lean) | The normalised Gaussian and its moments | `Fluid.integral_inner_sq_mul_M` |
| [`BoltzmannBlowup.Fluid.Expansion.Preparation`](../BoltzmannBlowup/Fluid/Expansion/Preparation.lean) | Quadratic preparation of the regular gas | `Fluid.Expansion.datum` |
| [`BoltzmannBlowup.Fluid.Expansion.Moments`](../BoltzmannBlowup/Fluid/Expansion/Moments.lean) | Velocity moments of the leading fluctuation | `Fluid.Expansion.integral_lead_smul` |
| [`BoltzmannBlowup.Fluid.Expansion.Angular`](../BoltzmannBlowup/Fluid/Expansion/Angular.lean) | The second angular moment | `Fluid.Expansion.angular_covariance` |
| [`BoltzmannBlowup.Fluid.Expansion.Mean`](../BoltzmannBlowup/Fluid/Expansion/Mean.lean) | Linear combinations of moments | `Fluid.Expansion.gaussian_energy_linear` |
| [`BoltzmannBlowup.Fluid.Expansion.Modes`](../BoltzmannBlowup/Fluid/Expansion/Modes.lean) | Polynomial modes of the linearised collision operator | `Fluid.Expansion.gaussian_quartic` |
| [`BoltzmannBlowup.Fluid.Expansion.Post`](../BoltzmannBlowup/Fluid/Expansion/Post.lean) | Post-collisional averages on the unit sphere | `Fluid.Expansion.angular_quartic` |
| [`BoltzmannBlowup.Fluid.Expansion.Partner`](../BoltzmannBlowup/Fluid/Expansion/Partner.lean) | Partner velocity averages | `Fluid.Expansion.partner_quartic` |
| [`BoltzmannBlowup.Fluid.Expansion.Linear`](../BoltzmannBlowup/Fluid/Expansion/Linear.lean) | Polynomial action of the linearised collision operator | `Fluid.Expansion.LinearAction.sum` |
| [`BoltzmannBlowup.Fluid.Expansion.Eigenvalues`](../BoltzmannBlowup/Fluid/Expansion/Eigenvalues.lean) | Eigenvalues and explicit preimages of the microscopic modes | `Fluid.Expansion.linear_shifted_heat` |
| [`BoltzmannBlowup.Fluid.Expansion.Bilinear`](../BoltzmannBlowup/Fluid/Expansion/Bilinear.lean) | Algebra of the collision expansion | `Fluid.Expansion.gamma_remainder` |
| [`BoltzmannBlowup.Fluid.Expansion.Contractions`](../BoltzmannBlowup/Fluid/Expansion/Contractions.lean) | Tensor contractions of velocity modes | `Fluid.Expansion.quartic_contract` |
| [`BoltzmannBlowup.Fluid.Expansion.Action`](../BoltzmannBlowup/Fluid/Expansion/Action.lean) | Collision identities for the contracted tensors | `Fluid.Expansion.linear_dual_quartic` |
| [`BoltzmannBlowup.Fluid.Expansion.Jet`](../BoltzmannBlowup/Fluid/Expansion/Jet.lean) | Coefficients of the regular expansion | `Fluid.Expansion.Jet.derivative` |
| [`BoltzmannBlowup.Fluid.Expansion.Balance`](../BoltzmannBlowup/Fluid/Expansion/Balance.lean) | Pointwise cancellation of the macroscopic terms | `Fluid.Expansion.Jet.Compatible.equation` |
| [`BoltzmannBlowup.Fluid.Expansion.Flight`](../BoltzmannBlowup/Fluid/Expansion/Flight.lean) | Differentiating regular fields on a free flight | `Fluid.Expansion.hydro_flight_derivative` |
| [`BoltzmannBlowup.Fluid.Expansion.Sample`](../BoltzmannBlowup/Fluid/Expansion/Sample.lean) | The jet of a smooth fluid trajectory | `Fluid.Expansion.sample_compatible` |
| [`BoltzmannBlowup.Fluid.Expansion.Path`](../BoltzmannBlowup/Fluid/Expansion/Path.lean) | Transport derivative of the expansion | `Fluid.Expansion.expansion_equation` |
| [`BoltzmannBlowup.Fluid.Expansion.Spatial`](../BoltzmannBlowup/Fluid/Expansion/Spatial.lean) | Bounds for families of spatial coefficients | `Fluid.Expansion.Spatial.jet` |
| [`BoltzmannBlowup.Fluid.Expansion.Multiplication`](../BoltzmannBlowup/Fluid/Expansion/Multiplication.lean) | Multiplication of regular spatial coefficients | `Fluid.Expansion.Spatial.scale` |
| [`BoltzmannBlowup.Fluid.Expansion.Control`](../BoltzmannBlowup/Fluid/Expansion/Control.lean) | Energy bounds of spatial and velocity tensor products | `Fluid.Expansion.controlled_tensor` |
| [`BoltzmannBlowup.Fluid.Expansion.Separated`](../BoltzmannBlowup/Fluid/Expansion/Separated.lean) | Finite sums of separated coefficients | `Fluid.Expansion.Separated.controlled` |
| [`BoltzmannBlowup.Fluid.Expansion.Family`](../BoltzmannBlowup/Fluid/Expansion/Family.lean) | Uniform regularity of a fluid jet family | `Fluid.Expansion.sample_family` |
| [`BoltzmannBlowup.Fluid.Expansion.Comparison`](../BoltzmannBlowup/Fluid/Expansion/Comparison.lean) | The macroscopic error from the fluctuation error | `Fluid.Expansion.moment_comparison` |
| [`BoltzmannBlowup.Fluid.Expansion.Coefficients`](../BoltzmannBlowup/Fluid/Expansion/Coefficients.lean) | Uniform bounds on the expansion coefficients | `Fluid.Expansion.JetFamily.second` |
| [`BoltzmannBlowup.Fluid.Expansion.Cutoff`](../BoltzmannBlowup/Fluid/Expansion/Cutoff.lean) | Slowly varying thermal cutoffs | `Fluid.Expansion.cutoff_hessian` |
| [`BoltzmannBlowup.Fluid.Expansion.Remainder`](../BoltzmannBlowup/Fluid/Expansion/Remainder.lean) | The thermal error on a large ball | `Fluid.Expansion.thermal_quadratic` |
| [`BoltzmannBlowup.Fluid.Expansion.Fixed`](../BoltzmannBlowup/Fluid/Expansion/Fixed.lean) | Estimates at a fixed thermal scale | `Fluid.Expansion.fixed_control` |
| [`BoltzmannBlowup.Fluid.Expansion.Sizes`](../BoltzmannBlowup/Fluid/Expansion/Sizes.lean) | Choice of scale and comparison bounds | `Fluid.Expansion.residual_size` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.Scalar`](../BoltzmannBlowup/Fluid/HeatExpansion/Scalar.lean) | The scalar fourth-order thermal correction | `Fluid.Thermal.Profile.linear_matrix` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.Quintic`](../BoltzmannBlowup/Fluid/HeatExpansion/Quintic.lean) | The vector fifth-order thermal correction | `Fluid.Thermal.Profile.linear_form_quintic` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.Point`](../BoltzmannBlowup/Fluid/HeatExpansion/Point.lean) | Thermal expansion at a point of the fluid slab | `Fluid.Thermal.Profile.Point.Compatible.linear_preimage` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.Equation`](../BoltzmannBlowup/Fluid/HeatExpansion/Equation.lean) | Cancellation of the order-one thermal residual | `Fluid.Thermal.Profile.compatible` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.Family`](../BoltzmannBlowup/Fluid/HeatExpansion/Family.lean) | Uniform estimates of the temperature-dependent coefficients | `Fluid.Thermal.Profile.Family.preimage` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.Flight`](../BoltzmannBlowup/Fluid/HeatExpansion/Flight.lean) | Differentiation of the heat-dependent approximation | `Fluid.Thermal.Profile.along_flight` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.Bounds`](../BoltzmannBlowup/Fluid/HeatExpansion/Bounds.lean) | Control of all terms in the thermal profile | `Fluid.Thermal.Profile.Bounds.slice` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.Approximation`](../BoltzmannBlowup/Fluid/HeatExpansion/Approximation.lean) | The corrected profile for transported temperature | `Fluid.Thermal.corrected` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.Residual`](../BoltzmannBlowup/Fluid/HeatExpansion/Residual.lean) | Orthogonality of the leading residual | `Fluid.Thermal.Profile.Point.projection_residualZero` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.Moments`](../BoltzmannBlowup/Fluid/HeatExpansion/Moments.lean) | Gaussian contractions for the heat-dependent first correction | `Fluid.Thermal.Profile.gaussian_matrix` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.Flux`](../BoltzmannBlowup/Fluid/HeatExpansion/Flux.lean) | The mass, momentum and energy fluxes of the first correction | `Fluid.Thermal.Profile.Point.first_momentum_flux` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.Conservation`](../BoltzmannBlowup/Fluid/HeatExpansion/Conservation.lean) | Velocity moments of both coefficients of the thermal profile | `Fluid.Thermal.Profile.Point.moments` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.MicroFamily`](../BoltzmannBlowup/Fluid/HeatExpansion/MicroFamily.lean) | Spatially varying microscopic collision modes | `Fluid.Thermal.Profile.MicroFamily.tensor` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.Source`](../BoltzmannBlowup/Fluid/HeatExpansion/Source.lean) | Microscopic bounds for separated collision sources | `Fluid.Thermal.Profile.MicroFamily.linear` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.Uniform`](../BoltzmannBlowup/Fluid/HeatExpansion/Uniform.lean) | Uniform estimates for both residuals | `Fluid.Thermal.Profile.uniform` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.Derivatives`](../BoltzmannBlowup/Fluid/HeatExpansion/Derivatives.lean) | The partial derivatives in the printed defect | `Fluid.Thermal.Profile.partials` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.Maxwellian`](../BoltzmannBlowup/Fluid/HeatExpansion/Maxwellian.lean) | Taylor coefficients of the local Maxwellian | `Fluid.Thermal.Profile.Point.first_formula` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.Main`](../BoltzmannBlowup/Fluid/HeatExpansion/Main.lean) | The expansion with the transported temperature | `Fluid.Thermal.Profile.residual` |
| [`BoltzmannBlowup.Fluid.Expansion.Estimates`](../BoltzmannBlowup/Fluid/Expansion/Estimates.lean) | Estimates for the approximate fluctuation | `Fluid.Expansion.FixedControl.slice` |
| [`BoltzmannBlowup.Fluid.Expansion.Prepared`](../BoltzmannBlowup/Fluid/Expansion/Prepared.lean) | Smooth positive preparation in phase space | `Fluid.Expansion.datum_prepared` |
| [`BoltzmannBlowup.Fluid.Expansion.Statement`](../BoltzmannBlowup/Fluid/Expansion/Statement.lean) | Error bounds required for the regular gas | `Fluid.Expansion.ApproximationStatement` |
| [`BoltzmannBlowup.Fluid.Expansion.Approximation`](../BoltzmannBlowup/Fluid/Expansion/Approximation.lean) | Regular approximation for the Boltzmann equation | `Fluid.Expansion.approximation` |

<a id="fluid-data"></a>

## §2 · Initial data and entropy

Taylor estimates compare the exact local Maxwellian with the two coefficients. The entropy and its flux are evaluated for the same datum.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Fluid.ExactData.Factor`](../BoltzmannBlowup/Fluid/ExactData/Factor.lean) | Dividing a local Maxwellian by the square root of equilibrium | `Fluid.Thermal.ExactData.quotient` |
| [`BoltzmannBlowup.Fluid.ExactData.Derivative`](../BoltzmannBlowup/Fluid/ExactData/Derivative.lean) | First variation of the exact initial Maxwellian | `Fluid.Thermal.ExactData.variation_deriv` |
| [`BoltzmannBlowup.Fluid.ExactData.Window`](../BoltzmannBlowup/Fluid/ExactData/Window.lean) | A compact parameter extension of the local Maxwellian | `Fluid.Thermal.ExactData.Window.exact` |
| [`BoltzmannBlowup.Fluid.ExactData.Frame`](../BoltzmannBlowup/Fluid/ExactData/Frame.lean) | Parameters of the completed Gaussian | `Fluid.Thermal.ExactData.Frame.height_smooth` |
| [`BoltzmannBlowup.Fluid.ExactData.Product`](../BoltzmannBlowup/Fluid/ExactData/Product.lean) | Separated Schwartz functions in parameters and velocity | `Fluid.Thermal.ExactData.product` |
| [`BoltzmannBlowup.Fluid.ExactData.Transform`](../BoltzmannBlowup/Fluid/ExactData/Transform.lean) | Pullback of the Gaussian in velocity | `Fluid.Thermal.ExactData.Frame.gaussian` |
| [`BoltzmannBlowup.Fluid.ExactData.Extension`](../BoltzmannBlowup/Fluid/ExactData/Extension.lean) | A single Schwartz function for the Maxwellian increments | `Fluid.Thermal.ExactData.Extension.datum_eq` |
| [`BoltzmannBlowup.Fluid.ExactData.Positive`](../BoltzmannBlowup/Fluid/ExactData/Positive.lean) | Smooth and positive preparation of the physical gas | `Fluid.Thermal.ExactData.Window.positive_data` |
| [`BoltzmannBlowup.Fluid.ExactData.Jets`](../BoltzmannBlowup/Fluid/ExactData/Jets.lean) | Spatial and parameter derivatives of the extended increment | `Fluid.Thermal.ExactData.Extension.jet_zero` |
| [`BoltzmannBlowup.Fluid.ExactData.Taylor`](../BoltzmannBlowup/Fluid/ExactData/Taylor.lean) | A uniform Taylor estimate for the exact fluctuation | `Fluid.Thermal.ExactData.Extension.error_bound` |
| [`BoltzmannBlowup.Fluid.ExactData.Small`](../BoltzmannBlowup/Fluid/ExactData/Small.lean) | Spatial Sobolev bound for the exact initial discrepancy | `Fluid.Thermal.ExactData.Extension.small_initial` |
| [`BoltzmannBlowup.Fluid.ExactData.Main`](../BoltzmannBlowup/Fluid/ExactData/Main.lean) | Exact initial Maxwellian for the thermal approximation | `Fluid.Thermal.maxwell_data` |
| [`BoltzmannBlowup.Fluid.MaxwellEntropy.Substitution`](../BoltzmannBlowup/Fluid/MaxwellEntropy/Substitution.lean) | Integration against a shifted Maxwellian | `Fluid.Thermal.maxwell_momentum` |
| [`BoltzmannBlowup.Fluid.MaxwellEntropy.Density`](../BoltzmannBlowup/Fluid/MaxwellEntropy/Density.lean) | Local entropy of an arbitrary positive Maxwellian | `Fluid.Thermal.maxwell_entropy_density` |
| [`BoltzmannBlowup.Fluid.MaxwellEntropy.Estimate`](../BoltzmannBlowup/Fluid/MaxwellEntropy/Estimate.lean) | Quadratic error in the initial entropy | `Fluid.Thermal.entropyDensity_scaled` |
| [`BoltzmannBlowup.Fluid.MaxwellEntropy.Spatial`](../BoltzmannBlowup/Fluid/MaxwellEntropy/Spatial.lean) | Spatial integrability of the entropy formula | `Fluid.Thermal.initial_entropy_integral` |
| [`BoltzmannBlowup.Fluid.MaxwellEntropy.Main`](../BoltzmannBlowup/Fluid/MaxwellEntropy/Main.lean) | Entropy preparation with the exact Maxwellian | `Fluid.Thermal.maxwell_entropy` |
| [`BoltzmannBlowup.Fluid.MaxwellEntropy.Weight`](../BoltzmannBlowup/Fluid/MaxwellEntropy/Weight.lean) | Two square integrable factors for the preparation error | `Fluid.Thermal.WeightedInitial.phase_eq` |
| [`BoltzmannBlowup.Fluid.MaxwellEntropy.Preparation`](../BoltzmannBlowup/Fluid/MaxwellEntropy/Preparation.lean) | Weighted first variation of the exact data | `Fluid.Thermal.maxwell_preparation` |
| [`BoltzmannBlowup.Fluid.MaxwellEntropy.Balance`](../BoltzmannBlowup/Fluid/MaxwellEntropy/Balance.lean) | Detailed balance for the exact preparation | `Fluid.Thermal.maxwell_collision` |
| [`BoltzmannBlowup.Fluid.MaxwellEntropy.Flux`](../BoltzmannBlowup/Fluid/MaxwellEntropy/Flux.lean) | Energy and energy flux of the shifted Maxwellian | `Fluid.Thermal.initial_moments` |

<a id="fluid-local"></a>

## §2 · Local existence in the fluctuation space

The graph through spatial order two supports transport, the collision map, a local solution operator, continuation and preservation of positivity.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Fluid.HeatExpansion.H2Point`](../BoltzmannBlowup/Fluid/HeatExpansion/H2Point.lean) | Point evaluation for the scalar spatial H² norm | `Fluid.H2.pointwise` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.H2Fourth`](../BoltzmannBlowup/Fluid/HeatExpansion/H2Fourth.lean) | The fourth-power bound in the H² product estimate | `Fluid.H2.fourth` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.H2Scalar`](../BoltzmannBlowup/Fluid/HeatExpansion/H2Scalar.lean) | Products of two spatial H² coefficients | `Fluid.H2.scalar_product` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.H2Core`](../BoltzmannBlowup/Fluid/HeatExpansion/H2Core.lean) | A tensor core for spatial H² with values in velocity L² | `Fluid.H2.Core.square` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.H2Algebra`](../BoltzmannBlowup/Fluid/HeatExpansion/H2Algebra.lean) | The collision product rule on the tensor core | `Fluid.H2.Core.difference` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.H2Phase`](../BoltzmannBlowup/Fluid/HeatExpansion/H2Phase.lean) | Lifting the scalar H² estimate to velocity-valued fields | `Fluid.H2.Core.product_collision` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.H2Estimate`](../BoltzmannBlowup/Fluid/HeatExpansion/H2Estimate.lean) | The spatial H² bilinear estimate on the tensor core | `Fluid.H2.Core.difference_bound` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.H2Graph`](../BoltzmannBlowup/Fluid/HeatExpansion/H2Graph.lean) | Completion in the spatial H² norm | `Fluid.H2.tendsto_component` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.H2Cauchy`](../BoltzmannBlowup/Fluid/HeatExpansion/H2Cauchy.lean) | Convergence of the collision graphs | `Fluid.H2.collision_limit` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.H2Velocity`](../BoltzmannBlowup/Fluid/HeatExpansion/H2Velocity.lean) | A closedness lemma for velocity collisions | `Fluid.H2.velocity_closed` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.H2Identify`](../BoltzmannBlowup/Fluid/HeatExpansion/H2Identify.lean) | Identification of the collision limit | `Fluid.H2.identify` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.H2Weak`](../BoltzmannBlowup/Fluid/HeatExpansion/H2Weak.lean) | Weak derivatives in the graph completion | `Fluid.H2.Represents.unique` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.H2`](../BoltzmannBlowup/Fluid/HeatExpansion/H2.lean) | The H²_x L²_v bilinear collision estimate | `Fluid.H2.collision_bound` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.H2Range`](../BoltzmannBlowup/Fluid/HeatExpansion/H2Range.lean) | The graph subspace and its orthogonal complement | `Fluid.H2.range_criterion` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.H2Tests`](../BoltzmannBlowup/Fluid/HeatExpansion/H2Tests.lean) | Translated and reflected tensor tests | `Fluid.H2.WeakData.transfer` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.H2Correlation`](../BoltzmannBlowup/Fluid/HeatExpansion/H2Correlation.lean) | A continuous phase correlation and its Fubini formulas | `Fluid.H2.cross_test` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.H2Density`](../BoltzmannBlowup/Fluid/HeatExpansion/H2Density.lean) | Density of the tensor core and the weak H² collision inequality | `Fluid.H2.weak_collision_bound` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.H2Admissible`](../BoltzmannBlowup/Fluid/HeatExpansion/H2Admissible.lean) | Collision algebra for phase representatives | `Fluid.H2.Admissible.linear_smul` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.H2Transport`](../BoltzmannBlowup/Fluid/HeatExpansion/H2Transport.lean) | The free transport group on spatial H² | `Fluid.H2.Represents.transport` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.H2Space`](../BoltzmannBlowup/Fluid/HeatExpansion/H2Space.lean) | Hilbert-space form of the spatial Sobolev norm | `Fluid.H2.X.shift_continuous` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.H2Bilinear`](../BoltzmannBlowup/Fluid/HeatExpansion/H2Bilinear.lean) | The bounded bilinear map on H² | `Fluid.H2.X.gamma_comm` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.H2Source`](../BoltzmannBlowup/Fluid/HeatExpansion/H2Source.lean) | Local Lipschitz bounds for the Boltzmann fluctuation | `Fluid.H2.Dynamics.vector_bound` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.H2Duhamel`](../BoltzmannBlowup/Fluid/HeatExpansion/H2Duhamel.lean) | Duhamel's formula in transport coordinates | `Fluid.H2.Dynamics.solves_iff_mild` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.H2Existence`](../BoltzmannBlowup/Fluid/HeatExpansion/H2Existence.lean) | Uniform local existence and uniqueness on bounded balls | `Fluid.H2.Dynamics.Mild.unique` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.H2Continuation`](../BoltzmannBlowup/Fluid/HeatExpansion/H2Continuation.lean) | Continuation and blow-up alternative | `Fluid.H2.Dynamics.Mild.continue_of_bounded` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.H2Linear`](../BoltzmannBlowup/Fluid/HeatExpansion/H2Linear.lean) | The linearised collision operator on phase L² | `Fluid.H2.linearData_ae` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.H2LinearCore`](../BoltzmannBlowup/Fluid/HeatExpansion/H2LinearCore.lean) | Invariance under linearised collision | `Fluid.H2.X.background_slot` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.H2Evolution`](../BoltzmannBlowup/Fluid/HeatExpansion/H2Evolution.lean) | H² local existence and bounded continuation | `Fluid.H2.blowup` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.H2PositiveSlices`](../BoltzmannBlowup/Fluid/HeatExpansion/H2PositiveSlices.lean) | Spatially continuous velocity representatives | `Fluid.H2.Represents.continuous_slices` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.H2PositiveView`](../BoltzmannBlowup/Fluid/HeatExpansion/H2PositiveView.lean) | Joint continuity of H² evaluation in position | `Fluid.H2.Represents.velocity_bound` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.H2PositiveClip`](../BoltzmannBlowup/Fluid/HeatExpansion/H2PositiveClip.lean) | Projection onto the physical nonnegativity constraint | `Fluid.H2.Positive.clip_bound` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.H2PositiveDefect`](../BoltzmannBlowup/Fluid/HeatExpansion/H2PositiveDefect.lean) | A continuous nonnegative defect in phase L² | `Fluid.H2.Positive.defect_continuous` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.H2PositiveReaction`](../BoltzmannBlowup/Fluid/HeatExpansion/H2PositiveReaction.lean) | A contact inequality for velocity collisions | `Fluid.H2.Positive.velocity_reaction` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.H2PositivePhase`](../BoltzmannBlowup/Fluid/HeatExpansion/H2PositivePhase.lean) | Transport invariance of the defect and the phase-space reaction bound | `Fluid.H2.Positive.material_reaction` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.H2PositiveRate`](../BoltzmannBlowup/Fluid/HeatExpansion/H2PositiveRate.lean) | Grönwall estimate for the obstacle defect | `Fluid.H2.Positive.defect_estimate` |
| [`BoltzmannBlowup.Fluid.HeatExpansion.H2Positive`](../BoltzmannBlowup/Fluid/HeatExpansion/H2Positive.lean) | Physical nonnegativity of H² solutions | `Fluid.H2.local_nonnegative` |

<a id="fluid-gap"></a>

## §2 · Spectral gap and the energy estimate

Orthogonality to the invariant modes controls the microscopic part. The differentiated energy inequality absorbs the residual of the expansion.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Fluid.Energy.Basic`](../BoltzmannBlowup/Fluid/Energy/Basic.lean) | Approximate fluctuations and the energy comparison | `Fluid.Energy.Comparison` |
| [`BoltzmannBlowup.Fluid.Energy.Squares`](../BoltzmannBlowup/Fluid/Energy/Squares.lean) | Squared L² estimates on product spaces | `Fluid.Energy.SquareBound.project` |
| [`BoltzmannBlowup.Fluid.Energy.Collision`](../BoltzmannBlowup/Fluid/Energy/Collision.lean) | Collision geometry in velocity L² | `Fluid.Energy.SquareBound.gamma` |
| [`BoltzmannBlowup.Fluid.Energy.Absorption`](../BoltzmannBlowup/Fluid/Energy/Absorption.lean) | Absorption of a microscopic collision source | `Fluid.Energy.velocity_absorption` |
| [`BoltzmannBlowup.Fluid.Energy.Line`](../BoltzmannBlowup/Fluid/Energy/Line.lean) | Pointwise control by integration along three coordinate lines | `Fluid.Energy.three_axes` |
| [`BoltzmannBlowup.Fluid.Energy.Spatial`](../BoltzmannBlowup/Fluid/Energy/Spatial.lean) | Spatial energy for a single time slice | `Fluid.Energy.jet_line` |
| [`BoltzmannBlowup.Fluid.Energy.Embedding`](../BoltzmannBlowup/Fluid/Energy/Embedding.lean) | Uniform velocity L² bounds from spatial energy | `Fluid.Energy.RegularSlice.value` |
| [`BoltzmannBlowup.Fluid.Energy.Phase`](../BoltzmannBlowup/Fluid/Energy/Phase.lean) | Integration in space of the velocity estimates | `Fluid.Energy.SquareBound.linear` |
| [`BoltzmannBlowup.Fluid.Energy.Microscopic`](../BoltzmannBlowup/Fluid/Energy/Microscopic.lean) | Microscopic source estimates under addition and scaling | `Fluid.Energy.Microscopic.sub` |
| [`BoltzmannBlowup.Fluid.Energy.Jets`](../BoltzmannBlowup/Fluid/Energy/Jets.lean) | Energy of the spatial derivatives | `Fluid.Energy.jet_product` |
| [`BoltzmannBlowup.Fluid.Energy.Restrictions`](../BoltzmannBlowup/Fluid/Energy/Restrictions.lean) | Restriction and integrability of the comparison profiles | `Fluid.Regular.Fluctuation.controlled` |
| [`BoltzmannBlowup.Fluid.Energy.Chain`](../BoltzmannBlowup/Fluid/Energy/Chain.lean) | Successive differentiation of phase fields | `Fluid.Energy.Controlled.chain` |
| [`BoltzmannBlowup.Fluid.Energy.Transport`](../BoltzmannBlowup/Fluid/Energy/Transport.lean) | Commuting spatial derivatives through free transport | `Fluid.Energy.Evolves.jet` |
| [`BoltzmannBlowup.Fluid.Energy.Rate`](../BoltzmannBlowup/Fluid/Energy/Rate.lean) | Integrability of the energy rate | `Fluid.Energy.rate_integrableOn` |
| [`BoltzmannBlowup.Fluid.Energy.Balance`](../BoltzmannBlowup/Fluid/Energy/Balance.lean) | Energy balance in free transport coordinates | `Fluid.Energy.Evolves.balance` |
| [`BoltzmannBlowup.Fluid.Energy.GammaDerivative`](../BoltzmannBlowup/Fluid/Energy/GammaDerivative.lean) | Differentiating the collision integral | `Fluid.Energy.gamma_derivative` |
| [`BoltzmannBlowup.Fluid.Energy.ChainCollision`](../BoltzmannBlowup/Fluid/Energy/ChainCollision.lean) | Spatial derivatives of collision sources | `Fluid.Energy.Chain.linearise` |
| [`BoltzmannBlowup.Fluid.Energy.Product`](../BoltzmannBlowup/Fluid/Energy/Product.lean) | The differentiated bilinear estimate | `Fluid.Energy.uniform_collision_chain` |
| [`BoltzmannBlowup.Fluid.Energy.Equation`](../BoltzmannBlowup/Fluid/Energy/Equation.lean) | The equation for the difference of fluctuations | `Fluid.Energy.difference_equation` |
| [`BoltzmannBlowup.Fluid.Energy.Differentiated`](../BoltzmannBlowup/Fluid/Energy/Differentiated.lean) | The differentiated error equation | `Fluid.Energy.differentiated_error` |
| [`BoltzmannBlowup.Fluid.Energy.SourceBound`](../BoltzmannBlowup/Fluid/Energy/SourceBound.lean) | The transport source in the squared energy inequality | `Fluid.Energy.forcing_rate` |
| [`BoltzmannBlowup.Fluid.Energy.Growth`](../BoltzmannBlowup/Fluid/Energy/Growth.lean) | Constants in the energy bootstrap | `Fluid.Energy.microSize_le` |
| [`BoltzmannBlowup.Fluid.Energy.Sum`](../BoltzmannBlowup/Fluid/Energy/Sum.lean) | Summing the energy inequality | `Fluid.Energy.ErrorSolution.energy_balance` |
| [`BoltzmannBlowup.Fluid.Energy.Bootstrap`](../BoltzmannBlowup/Fluid/Energy/Bootstrap.lean) | Closing the energy estimate | `Fluid.Energy.ErrorSolution.energy_estimate` |
| [`BoltzmannBlowup.Fluid.Energy.Comparison`](../BoltzmannBlowup/Fluid/Energy/Comparison.lean) | Comparison of the exact and approximate fluctuations | `Fluid.Energy.comparison` |
| [`BoltzmannBlowup.Fluid.Spectral.Basic`](../BoltzmannBlowup/Fluid/Spectral/Basic.lean) | The five velocity modes and the linear collision difference | `Fluid.Spectral.dirichlet_nonneg` |
| [`BoltzmannBlowup.Fluid.Spectral.Orthogonality`](../BoltzmannBlowup/Fluid/Spectral/Orthogonality.lean) | Orthonormal collision invariants | `Fluid.Spectral.jump_basis` |
| [`BoltzmannBlowup.Fluid.Spectral.Projection`](../BoltzmannBlowup/Fluid/Spectral/Projection.lean) | Orthogonal projection onto the five macroscopic modes | `Fluid.Spectral.jump_P` |
| [`BoltzmannBlowup.Fluid.Spectral.Quadratic`](../BoltzmannBlowup/Fluid/Spectral/Quadratic.lean) | Continuous functions with constant second differences | `Fluid.Spectral.quadratic_line` |
| [`BoltzmannBlowup.Fluid.Spectral.Invariant`](../BoltzmannBlowup/Fluid/Spectral/Invariant.lean) | Rigidity of continuous collision invariants | `Fluid.Spectral.Invariant.modes` |
| [`BoltzmannBlowup.Fluid.Spectral.Recover`](../BoltzmannBlowup/Fluid/Spectral/Recover.lean) | Recovery of a measurable collision invariant by convolution | `Fluid.Spectral.Fixed.modes` |
| [`BoltzmannBlowup.Fluid.Spectral.Rigidity`](../BoltzmannBlowup/Fluid/Spectral/Rigidity.lean) | Exact null space of the Maxwell collision form | `Fluid.Spectral.rigidity` |
| [`BoltzmannBlowup.Fluid.Spectral.Cross`](../BoltzmannBlowup/Fluid/Spectral/Cross.lean) | Expansion of the Maxwell collision form | `Fluid.Spectral.mixed` |
| [`BoltzmannBlowup.Fluid.Spectral.Form`](../BoltzmannBlowup/Fluid/Spectral/Form.lean) | The identity and compact part of the collision form | `Fluid.Spectral.dirichlet_eq` |
| [`BoltzmannBlowup.Fluid.Spectral.Grazing`](../BoltzmannBlowup/Fluid/Spectral/Grazing.lean) | Smallness of collisions with small relative deflection | `Fluid.Spectral.grazing_integral` |
| [`BoltzmannBlowup.Fluid.Spectral.Density`](../BoltzmannBlowup/Fluid/Spectral/Density.lean) | Extracting a square-integrable density | `Fluid.Spectral.density` |
| [`BoltzmannBlowup.Fluid.Spectral.Kernel`](../BoltzmannBlowup/Fluid/Spectral/Kernel.lean) | A square-integrable majorant for the cutoff gain kernel | `Fluid.Spectral.majorant_bound` |
| [`BoltzmannBlowup.Fluid.Spectral.Tensor`](../BoltzmannBlowup/Fluid/Spectral/Tensor.lean) | Weak convergence of velocity tensor products | `Fluid.Spectral.tensor_converges` |
| [`BoltzmannBlowup.Fluid.Spectral.Localized`](../BoltzmannBlowup/Fluid/Spectral/Localized.lean) | The localised mixed collision product is compact | `Fluid.Spectral.localized_limit` |
| [`BoltzmannBlowup.Fluid.Spectral.Tails`](../BoltzmannBlowup/Fluid/Spectral/Tails.lean) | Uniform approximation of the mixed collision product | `Fluid.Spectral.uniform_cutoff` |
| [`BoltzmannBlowup.Fluid.Spectral.Compact`](../BoltzmannBlowup/Fluid/Spectral/Compact.lean) | The spectral gap on the microscopic unit sphere | `Fluid.Spectral.unit_gap` |
| [`BoltzmannBlowup.Fluid.Spectral.Main`](../BoltzmannBlowup/Fluid/Spectral/Main.lean) | The Maxwellian L² spectral gap | `Fluid.Spectral.gap` |
| [`BoltzmannBlowup.Fluid.Spectral.CollisionMode`](../BoltzmannBlowup/Fluid/Spectral/CollisionMode.lean) | Collision invariants as weighted velocity tests | `Fluid.Spectral.CollisionMode.P_memLp` |
| [`BoltzmannBlowup.Fluid.Spectral.Rate`](../BoltzmannBlowup/Fluid/Spectral/Rate.lean) | Pair cancellations in the renormalised source | `Fluid.Spectral.rate_cancel_P` |
| [`BoltzmannBlowup.Fluid.Spectral.StressProjection`](../BoltzmannBlowup/Fluid/Spectral/StressProjection.lean) | Stress of the five-mode projection | `Fluid.Spectral.stress_P` |
| [`BoltzmannBlowup.Fluid.Spectral.Flux`](../BoltzmannBlowup/Fluid/Spectral/Flux.lean) | Stress pairing of the quadratic projected collision term | `Fluid.Spectral.nonlinear_stress` |
| [`BoltzmannBlowup.Fluid.Spectral.PairNorm`](../BoltzmannBlowup/Fluid/Spectral/PairNorm.lean) | Velocity and collision pair estimates in L² | `Fluid.Spectral.projection_le` |
| [`BoltzmannBlowup.Fluid.Spectral.Transport`](../BoltzmannBlowup/Fluid/Spectral/Transport.lean) | Macroscopic transport and stress errors | `Fluid.Spectral.quadraticMoment` |
| [`BoltzmannBlowup.Fluid.Spectral.VelocityCut`](../BoltzmannBlowup/Fluid/Spectral/VelocityCut.lean) | Weighted errors from the velocity cutoff | `Fluid.Spectral.quadratic_bound` |
| [`BoltzmannBlowup.Fluid.Spectral.Rational`](../BoltzmannBlowup/Fluid/Spectral/Rational.lean) | Exact quadratic decomposition of the renormalised flux | `Fluid.Spectral.moment_int` |
| [`BoltzmannBlowup.Fluid.Spectral.MomentError`](../BoltzmannBlowup/Fluid/Spectral/MomentError.lean) | The four errors in a renormalised flux | `Fluid.Spectral.four_errors` |
| [`BoltzmannBlowup.Fluid.Spectral.FibreCost`](../BoltzmannBlowup/Fluid/Spectral/FibreCost.lean) | A velocity-fibre estimate for the flux remainder | `Fluid.Spectral.moment_error_le` |
| [`BoltzmannBlowup.Fluid.Spectral.JumpError`](../BoltzmannBlowup/Fluid/Spectral/JumpError.lean) | Evaluation of the linear transport term using the rate | `Fluid.Spectral.nonlinear_error` |
| [`BoltzmannBlowup.Fluid.Spectral.LinearTerms`](../BoltzmannBlowup/Fluid/Spectral/LinearTerms.lean) | The acoustic terms in the linearised fluxes | `Fluid.Spectral.linear_energy` |
| [`BoltzmannBlowup.Fluid.Spectral.StressFibre`](../BoltzmannBlowup/Fluid/Spectral/StressFibre.lean) | Closure of the traceless momentum flux on a velocity fibre | `Fluid.Spectral.stress_error_le` |
| [`BoltzmannBlowup.Fluid.Spectral.AcousticFibre`](../BoltzmannBlowup/Fluid/Spectral/AcousticFibre.lean) | Local bounds for acoustic fluxes | `Fluid.Spectral.energy_error_le` |
| [`BoltzmannBlowup.Fluid.Spectral.BoxCost`](../BoltzmannBlowup/Fluid/Spectral/BoxCost.lean) | Space-time estimates for the flux majorants | `Fluid.Spectral.error_box` |
| [`BoltzmannBlowup.Fluid.Spectral.FluxMeas`](../BoltzmannBlowup/Fluid/Spectral/FluxMeas.lean) | Measurable representatives of the transport errors | `Fluid.Spectral.energy_error_meas` |
| [`BoltzmannBlowup.Fluid.Spectral.Limit`](../BoltzmannBlowup/Fluid/Spectral/Limit.lean) | Strong stress closure and bounded acoustic remainders | `Fluid.Spectral.energy_bound` |
| [`BoltzmannBlowup.Fluid.Spectral.SlabLimit`](../BoltzmannBlowup/Fluid/Spectral/SlabLimit.lean) | Local errors tested on an entire time slab | `Fluid.Spectral.SlabLimit.fixed` |
| [`BoltzmannBlowup.Fluid.Spectral.ProbeLimit`](../BoltzmannBlowup/Fluid/Spectral/ProbeLimit.lean) | Testing the momentum flux | `Fluid.Spectral.flux_limit` |
| [`BoltzmannBlowup.Fluid.Spectral.MomentumSum`](../BoltzmannBlowup/Fluid/Spectral/MomentumSum.lean) | Divergence-free testing of the kinetic momentum balance | `Fluid.Spectral.reduced_limit` |
| [`BoltzmannBlowup.Fluid.Spectral.Momentum`](../BoltzmannBlowup/Fluid/Spectral/Momentum.lean) | Limit of the solenoidal momentum rate | `Fluid.LerayEntropy.Convergence.momentum_rate` |
| [`BoltzmannBlowup.Fluid.GapEnergy.Velocity`](../BoltzmannBlowup/Fluid/GapEnergy/Velocity.lean) | Linearised collision energy on velocity space | `Fluid.GapEnergy.inner_gap` |
| [`BoltzmannBlowup.Fluid.GapEnergy.Phase`](../BoltzmannBlowup/Fluid/GapEnergy/Phase.lean) | Macroscopic projection over the velocity fibres | `Fluid.GapEnergy.pair_micro` |
| [`BoltzmannBlowup.Fluid.GapEnergy.Projection`](../BoltzmannBlowup/Fluid/GapEnergy/Projection.lean) | Spatial derivatives of the macroscopic projection | `Fluid.GapEnergy.collision_zero` |
| [`BoltzmannBlowup.Fluid.GapEnergy.Spatial`](../BoltzmannBlowup/Fluid/GapEnergy/Spatial.lean) | The spatial energy and its microscopic part | `Fluid.GapEnergy.Gap.spatial` |
| [`BoltzmannBlowup.Fluid.GapEnergy.Graph`](../BoltzmannBlowup/Fluid/GapEnergy/Graph.lean) | Identifying the spatial derivative graph | `Fluid.GapEnergy.chain_represents` |
| [`BoltzmannBlowup.Fluid.GapEnergy.Collision`](../BoltzmannBlowup/Fluid/GapEnergy/Collision.lean) | Differentiated collision estimates at exactly two spatial derivatives | `Fluid.GapEnergy.CollisionJets.pair_bound` |
| [`BoltzmannBlowup.Fluid.GapEnergy.Rate`](../BoltzmannBlowup/Fluid/GapEnergy/Rate.lean) | Pointwise time differentiation of the spatial energy | `Fluid.GapEnergy.derivative_E` |
| [`BoltzmannBlowup.Fluid.GapEnergy.Equation`](../BoltzmannBlowup/Fluid/GapEnergy/Equation.lean) | Exact residuals in the differentiated transport equation | `Fluid.GapEnergy.Profile.derivative` |
| [`BoltzmannBlowup.Fluid.GapEnergy.Balance`](../BoltzmannBlowup/Fluid/GapEnergy/Balance.lean) | Coercive H² energy inequality with the spectral gap | `Fluid.GapEnergy.Differential.interior` |
| [`BoltzmannBlowup.Fluid.GapEnergy.Bootstrap`](../BoltzmannBlowup/Fluid/GapEnergy/Bootstrap.lean) | Bootstrap and Grönwall for the gap estimate | `Fluid.GapEnergy.Differential.estimate` |
| [`BoltzmannBlowup.Fluid.GapEnergy.Embedding`](../BoltzmannBlowup/Fluid/GapEnergy/Embedding.lean) | Uniform velocity bounds by H² embedding | `Fluid.GapEnergy.Profile.estimates` |
| [`BoltzmannBlowup.Fluid.GapEnergy.Thermal`](../BoltzmannBlowup/Fluid/GapEnergy/Thermal.lean) | The gap estimate for the transported heat expansion | `Fluid.GapEnergy.thermal_differential` |
| [`BoltzmannBlowup.Fluid.GapEnergy.Evolution`](../BoltzmannBlowup/Fluid/GapEnergy/Evolution.lean) | Existence and continuation by the second-order gap estimate | `Fluid.GapEnergy.ThermalBounds.evolution` |
| [`BoltzmannBlowup.Fluid.GapEnergy.Trajectory`](../BoltzmannBlowup/Fluid/GapEnergy/Trajectory.lean) | Strong H² continuity of the physical fluctuation | `Fluid.GapEnergy.trajectory` |
| [`BoltzmannBlowup.Fluid.GapEnergy.Material`](../BoltzmannBlowup/Fluid/GapEnergy/Material.lean) | Material primitives in the H² graph | `Fluid.GapEnergy.mild_of_primitive` |
| [`BoltzmannBlowup.Fluid.GapEnergy.Mild`](../BoltzmannBlowup/Fluid/GapEnergy/Mild.lean) | Identification with the H² Cauchy theory | `Fluid.GapEnergy.unique` |
| [`BoltzmannBlowup.Fluid.GapEnergy.Modes`](../BoltzmannBlowup/Fluid/GapEnergy/Modes.lean) | Orthogonal projection and self-adjointness in velocity L² | `Fluid.GapEnergy.spectral_gap` |
| [`BoltzmannBlowup.Fluid.GapEnergy.ProjectionMap`](../BoltzmannBlowup/Fluid/GapEnergy/ProjectionMap.lean) | Velocity projection on the full weak derivative graph | `Fluid.GapEnergy.projector_symm` |
| [`BoltzmannBlowup.Fluid.GapEnergy.Hilbert`](../BoltzmannBlowup/Fluid/GapEnergy/Hilbert.lean) | Orthogonal projection, collision invariants and the gap in H² | `Fluid.GapEnergy.error_norms` |
| [`BoltzmannBlowup.Fluid.GapEnergy.Strong`](../BoltzmannBlowup/Fluid/GapEnergy/Strong.lean) | Strong Hilbert formulation of the energy inequality | `Fluid.GapEnergy.HilbertDifferential.interior` |
| [`BoltzmannBlowup.Fluid.GapEnergy.Identification`](../BoltzmannBlowup/Fluid/GapEnergy/Identification.lean) | The actual mild trajectory and the comparison trajectory in X | `Fluid.GapEnergy.InSpace.comparison` |
| [`BoltzmannBlowup.Fluid.GapEnergy.Main`](../BoltzmannBlowup/Fluid/GapEnergy/Main.lean) | Exact Maxwellian preparation via the spatial spectral-gap argument | `Fluid.GapEnergy.approximate_mild` |

<a id="fluid-regular"></a>

## §2 · Extension of the background

The positive solution is first obtained with a bounded source. Comparison gives continuation, velocity decay and regularity uniformly over the temperature interval. The exact family also gives the endpoint signs.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Fluid.Regular.Basic`](../BoltzmannBlowup/Fluid/Regular/Basic.lean) | Fluctuations of the regular gas | `Fluid.Regular.Fluctuation` |
| [`BoltzmannBlowup.Fluid.Thermal.Tail`](../BoltzmannBlowup/Fluid/Thermal/Tail.lean) | Lower Gaussians with variable temperature | `Fluid.thermalTail_mono` |
| [`BoltzmannBlowup.Fluid.Regular.Background`](../BoltzmannBlowup/Fluid/Regular/Background.lean) | Regular solutions with a density parameter | `Fluid.Regular.Background` |
| [`BoltzmannBlowup.Fluid.Regular.Contraction`](../BoltzmannBlowup/Fluid/Regular/Contraction.lean) | Picard iteration in a continuous envelope | `Fluid.Regular.weighted_fixed_point` |
| [`BoltzmannBlowup.Fluid.Regular.Gamma`](../BoltzmannBlowup/Fluid/Regular/Gamma.lean) | Bounded fluctuations and the Maxwell collision operator | `Fluid.Regular.continuousOn_gamma_self` |
| [`BoltzmannBlowup.Fluid.Regular.Absorption`](../BoltzmannBlowup/Fluid/Regular/Absorption.lean) | Uniform integral bounds on characteristics | `Fluid.Regular.absorb_bound` |
| [`BoltzmannBlowup.Fluid.Regular.Primitive`](../BoltzmannBlowup/Fluid/Regular/Primitive.lean) | Time primitives on the closed regular slab | `Fluid.Regular.timeIntegral_of_derivWithin` |
| [`BoltzmannBlowup.Fluid.Regular.Source`](../BoltzmannBlowup/Fluid/Regular/Source.lean) | The equation along free trajectories | `Fluid.Regular.continuousOn_source_time` |
| [`BoltzmannBlowup.Fluid.Regular.Truncated`](../BoltzmannBlowup/Fluid/Regular/Truncated.lean) | Construction of the truncated characteristic solution | `Fluid.Regular.truncated_solution` |
| [`BoltzmannBlowup.Fluid.Regular.Continuation`](../BoltzmannBlowup/Fluid/Regular/Continuation.lean) | Positivity and continuation in the bounded class | `Fluid.Regular.Truncated.unclip` |
| [`BoltzmannBlowup.Fluid.Regular.VelocityEstimate`](../BoltzmannBlowup/Fluid/Regular/VelocityEstimate.lean) | Velocity L² control of the nonlinear growth | `Fluid.Regular.gamma_self_linear` |
| [`BoltzmannBlowup.Fluid.Regular.Quotient`](../BoltzmannBlowup/Fluid/Regular/Quotient.lean) | Physical coordinates and the continuation estimate | `Fluid.Regular.Mild.bound_of_energy` |
| [`BoltzmannBlowup.Fluid.Regular.Conversion`](../BoltzmannBlowup/Fluid/Regular/Conversion.lean) | Recovering the two collision equations | `Fluid.Regular.Mild.fluctuation_flow` |
| [`BoltzmannBlowup.Fluid.Regular.Sample`](../BoltzmannBlowup/Fluid/Regular/Sample.lean) | Uniform prepared solutions and the equilibrium weight | `Fluid.Regular.Prepared.start_cont` |
| [`BoltzmannBlowup.Fluid.Regular.Shear`](../BoltzmannBlowup/Fluid/Regular/Shear.lean) | Polynomial weights on the characteristic shear | `Fluid.Regular.cutWeight_other` |
| [`BoltzmannBlowup.Fluid.Regular.WeightedProduct`](../BoltzmannBlowup/Fluid/Regular/WeightedProduct.lean) | Uniform control of the weighted perturbation source | `Fluid.Regular.weighted_source` |
| [`BoltzmannBlowup.Fluid.Regular.Decay`](../BoltzmannBlowup/Fluid/Regular/Decay.lean) | Rapid decay of the material perturbation | `Fluid.Regular.physical_velocity` |
| [`BoltzmannBlowup.Fluid.Regular.Differences`](../BoltzmannBlowup/Fluid/Regular/Differences.lean) | Mixed differences with the top order retained | `Fluid.Regular.DiffAt.kernel_mul` |
| [`BoltzmannBlowup.Fluid.Regular.KernelDifference`](../BoltzmannBlowup/Fluid/Regular/KernelDifference.lean) | Uniform finite difference bounds for the Maxwellian kernel | `Fluid.Regular.Prepared.start_difference` |
| [`BoltzmannBlowup.Fluid.Regular.Relative`](../BoltzmannBlowup/Fluid/Regular/Relative.lean) | Relative velocities for the material equation | `Fluid.Regular.integral_translated_tail` |
| [`BoltzmannBlowup.Fluid.Regular.DifferenceSource`](../BoltzmannBlowup/Fluid/Regular/DifferenceSource.lean) | Mixed differences of the characteristic source | `Fluid.Regular.source_difference` |
| [`BoltzmannBlowup.Fluid.Regular.BoundedDifferences`](../BoltzmannBlowup/Fluid/Regular/BoundedDifferences.lean) | Uniform mixed differences of the regular solution | `Fluid.Regular.Prepared.material_diffs` |
| [`BoltzmannBlowup.Fluid.Regular.DifferenceRules`](../BoltzmannBlowup/Fluid/Regular/DifferenceRules.lean) | Finite difference estimates in physical coordinates | `Fluid.Regular.equilibrium_diffs` |
| [`BoltzmannBlowup.Fluid.Regular.PhaseRegularity`](../BoltzmannBlowup/Fluid/Regular/PhaseRegularity.lean) | Smooth phase variables and continuous jets | `Fluid.Regular.iterated_eq_mixed` |
| [`BoltzmannBlowup.Fluid.Regular.Interpolation`](../BoltzmannBlowup/Fluid/Regular/Interpolation.lean) | Interpolation of rapid decay and phase smoothness | `Fluid.Regular.Rapid.iterated` |
| [`BoltzmannBlowup.Fluid.Regular.Spatial`](../BoltzmannBlowup/Fluid/Regular/Spatial.lean) | Spatial regularity for the fluctuation estimate | `Fluid.Regular.Prepared.physical_decay_jets` |
| [`BoltzmannBlowup.Fluid.Regular.VelocityFields`](../BoltzmannBlowup/Fluid/Regular/VelocityFields.lean) | Fields with uniform velocity decay | `Fluid.Regular.VelocityField.average` |
| [`BoltzmannBlowup.Fluid.Regular.PhysicalCollision`](../BoltzmannBlowup/Fluid/Regular/PhysicalCollision.lean) | The physical collision operator in relative coordinates | `Fluid.Regular.VelocityField.signed` |
| [`BoltzmannBlowup.Fluid.Regular.Family`](../BoltzmannBlowup/Fluid/Regular/Family.lean) | The family of differentiated physical fields | `Fluid.Regular.PhysicalJets.represent` |
| [`BoltzmannBlowup.Fluid.Regular.FamilyRules`](../BoltzmannBlowup/Fluid/Regular/FamilyRules.lean) | Differentiating the generated family | `Fluid.Regular.FlowFamily.time` |
| [`BoltzmannBlowup.Fluid.Regular.Characteristic`](../BoltzmannBlowup/Fluid/Regular/Characteristic.lean) | Recovering the physical time derivative | `Fluid.Regular.Characteristic.time` |
| [`BoltzmannBlowup.Fluid.Regular.TimeRegularity`](../BoltzmannBlowup/Fluid/Regular/TimeRegularity.lean) | Joint smoothness of the regular gas | `Fluid.Regular.Characteristic.smooth` |
| [`BoltzmannBlowup.Fluid.Regular.Classical`](../BoltzmannBlowup/Fluid/Regular/Classical.lean) | Classical regular solutions with spatial decay | `Fluid.Regular.Prepared.spatial` |
| [`BoltzmannBlowup.Fluid.Regular.Through`](../BoltzmannBlowup/Fluid/Regular/Through.lean) | The solutions smooth through the designated time | `Fluid.Regular.RegularFamily.smooth_through` |
| [`BoltzmannBlowup.Fluid.Thermal.Basic`](../BoltzmannBlowup/Fluid/Thermal/Basic.lean) | The temperature equation and exact Maxwellian data | `Fluid.Thermal.Corrected` |
| [`BoltzmannBlowup.Fluid.ExactRegular.Basic`](../BoltzmannBlowup/Fluid/ExactRegular/Basic.lean) | Regular families for the exact thermal preparation | `Fluid.Thermal.RegularGas` |
| [`BoltzmannBlowup.Fluid.ExactRegular.Classical`](../BoltzmannBlowup/Fluid/ExactRegular/Classical.lean) | The exact thermal preparation as a classical solution | `Fluid.Thermal.RegularGas.smooth_through` |
| [`BoltzmannBlowup.Fluid.ExactRegular.Initial`](../BoltzmannBlowup/Fluid/ExactRegular/Initial.lean) | Initial comparison with the corrected profile | `Fluid.Thermal.SmallInitial.comparison` |
| [`BoltzmannBlowup.Fluid.ExactRegular.Comparison`](../BoltzmannBlowup/Fluid/ExactRegular/Comparison.lean) | Uniform comparison for the evolution with temperature | `Fluid.Thermal.Corrected.compare` |
| [`BoltzmannBlowup.Fluid.ExactRegular.Moments`](../BoltzmannBlowup/Fluid/ExactRegular/Moments.lean) | The linear rate for the thermal moments | `Fluid.Thermal.RegularGas.dependence_real` |
| [`BoltzmannBlowup.Fluid.Regular.Evolution`](../BoltzmannBlowup/Fluid/Regular/Evolution.lean) | A regular solution family on a common time interval | `Fluid.Regular.Evolution.dependence` |
| [`BoltzmannBlowup.Fluid.Regular.Global`](../BoltzmannBlowup/Fluid/Regular/Global.lean) | Continuation by the fluctuation energy bound | `Fluid.Regular.Evolution.regularFamily` |
| [`BoltzmannBlowup.Fluid.ExactRegular.Solution`](../BoltzmannBlowup/Fluid/ExactRegular/Solution.lean) | Smooth evolution of strictly positive thermal data | `Fluid.Thermal.PositiveData.regularGas` |
| [`BoltzmannBlowup.Fluid.ExactRegular.Main`](../BoltzmannBlowup/Fluid/ExactRegular/Main.lean) | Exact evolution with the transported heat profile | `Fluid.Thermal.exact_evolution` |
| [`BoltzmannBlowup.Fluid.ExactRegular.Tail`](../BoltzmannBlowup/Fluid/ExactRegular/Tail.lean) | Gaussian tails for the perturbation construction | `Fluid.Thermal.RegularGas.toRegularFamily` |
| [`BoltzmannBlowup.Fluid.Thermal.Approximation`](../BoltzmannBlowup/Fluid/Thermal/Approximation.lean) | The regular solution with the manuscript's Maxwellian preparation | `Fluid.Thermal.approximate` |
| [`BoltzmannBlowup.Fluid.Thermal.Bounds`](../BoltzmannBlowup/Fluid/Thermal/Bounds.lean) | Density and current for a regular gas | `Fluid.Thermal.Prepared.margin` |
| [`BoltzmannBlowup.Fluid.Thermal.Main`](../BoltzmannBlowup/Fluid/Thermal/Main.lean) | The thermal family on the longer regular interval | `Fluid.Thermal.background` |
| [`BoltzmannBlowup.Fluid.Regular.EntropyScalar`](../BoltzmannBlowup/Fluid/Regular/EntropyScalar.lean) | Scalar entropy remainder for the preparation | `Fluid.Regular.scaled_entropy_error` |
| [`BoltzmannBlowup.Fluid.Regular.EntropyEstimate`](../BoltzmannBlowup/Fluid/Regular/EntropyEstimate.lean) | Pointwise entropy and preparation estimates | `Fluid.Regular.AmplitudeBounds.entropy` |
| [`BoltzmannBlowup.Fluid.Regular.Comparison`](../BoltzmannBlowup/Fluid/Regular/Comparison.lean) | Continuation and the comparison profile | `Fluid.Regular.ApproximateData.evolution` |
| [`BoltzmannBlowup.Fluid.Regular.ErrorSize`](../BoltzmannBlowup/Fluid/Regular/ErrorSize.lean) | The amplitude and the leading error | `Fluid.Regular.eventually_moments_small` |
| [`BoltzmannBlowup.Fluid.Regular.Envelope`](../BoltzmannBlowup/Fluid/Regular/Envelope.lean) | A common integrable envelope for prepared data | `Fluid.Regular.SeedBounds.amplitude` |
| [`BoltzmannBlowup.Fluid.Regular.Initial`](../BoltzmannBlowup/Fluid/Regular/Initial.lean) | Initial density and its pointwise errors | `Fluid.Regular.SeedBounds.entropy_majorant` |
| [`BoltzmannBlowup.Fluid.Regular.InitialIntegral`](../BoltzmannBlowup/Fluid/Regular/InitialIntegral.lean) | Entropy and weighted preparation in phase space | `Fluid.Regular.SeedBounds.eventually_initial` |
| [`BoltzmannBlowup.Fluid.Regular.Moments`](../BoltzmannBlowup/Fluid/Regular/Moments.lean) | Signed density and current estimates | `Fluid.Regular.SignedMoments.below` |
| [`BoltzmannBlowup.Fluid.Regular.Weights`](../BoltzmannBlowup/Fluid/Regular/Weights.lean) | Polynomial parameter norms and Gaussian lower bound | `Fluid.Regular.RegularFamily.dependence_all` |
| [`BoltzmannBlowup.Fluid.Regular.Construction`](../BoltzmannBlowup/Fluid/Regular/Construction.lean) | The regular Boltzmann family along a smooth fluid trajectory | `Fluid.Regular.background` |

<a id="fluid-inverse"></a>

## §3 · The inverse in Fourier variables

Finite sums of separated fields give a weighted approximation. Their compact joint spectra let us impose (3.1) on the entire sum. The same packets satisfy the mixed estimates (3.2).

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Fluid.Lift.API`](../BoltzmannBlowup/Fluid/Lift/API.lean) | Packets for the right inverse of the current | `Fluid.Lift.Approximation` |
| [`BoltzmannBlowup.Fluid.Lift.Integral`](../BoltzmannBlowup/Fluid/Lift/Integral.lean) | Differentiation of the time averages in the lift | `Fluid.Lift.smooth_integral` |
| [`BoltzmannBlowup.Fluid.Lift.Schwartz`](../BoltzmannBlowup/Fluid/Lift/Schwartz.lean) | Schwartz estimates for shell amplitudes | `Fluid.Lift.norm_affine` |
| [`BoltzmannBlowup.Fluid.Lift.Average`](../BoltzmannBlowup/Fluid/Lift/Average.lean) | The time average of a spatial and velocity amplitude | `Fluid.Lift.average_support` |
| [`BoltzmannBlowup.Fluid.Lift.Geometry`](../BoltzmannBlowup/Fluid/Lift/Geometry.lean) | Anisotropic weights on transport lines | `Fluid.Lift.lineWeight_integral` |
| [`BoltzmannBlowup.Fluid.Lift.Decay`](../BoltzmannBlowup/Fluid/Lift/Decay.lean) | Anisotropic decay of the lift | `Fluid.Lift.average_joint_bound` |
| [`BoltzmannBlowup.Fluid.Lift.Radial`](../BoltzmannBlowup/Fluid/Lift/Radial.lean) | A radial primitive with constant central plane integrals | `Fluid.Lift.shell_projection` |
| [`BoltzmannBlowup.Fluid.Lift.Moments`](../BoltzmannBlowup/Fluid/Lift/Moments.lean) | Cancellation of the density and the longitudinal moment | `Fluid.Lift.amplitude_current` |
| [`BoltzmannBlowup.Fluid.Lift.AverageMoments`](../BoltzmannBlowup/Fluid/Lift/AverageMoments.lean) | Averaging the moment identities in time | `Fluid.Lift.average_current` |
| [`BoltzmannBlowup.Fluid.Lift.Frequency`](../BoltzmannBlowup/Fluid/Lift/Frequency.lean) | The time Fourier factor on a transport line | `Fluid.Lift.wave_average` |
| [`BoltzmannBlowup.Fluid.Lift.Transform`](../BoltzmannBlowup/Fluid/Lift/Transform.lean) | Recovery of a scalar spatial mode | `Fluid.Lift.scalar_exact` |
| [`BoltzmannBlowup.Fluid.Lift.Vector`](../BoltzmannBlowup/Fluid/Lift/Vector.lean) | Divergence on the Fourier side | `Fluid.Lift.solenoidal_synthesis` |
| [`BoltzmannBlowup.Fluid.Lift.Separated`](../BoltzmannBlowup/Fluid/Lift/Separated.lean) | Separated Fourier packets | `Fluid.Lift.separated_current` |
| [`BoltzmannBlowup.Fluid.Lift.Sum`](../BoltzmannBlowup/Fluid/Lift/Sum.lean) | Finite superposition of the signed lifts | `Fluid.Lift.sum_packets` |
| [`BoltzmannBlowup.Fluid.Lift.TimeDensity`](../BoltzmannBlowup/Fluid/Lift/TimeDensity.lean) | Temporal approximation by band-limited real functions | `Fluid.Lift.time_density` |
| [`BoltzmannBlowup.Fluid.Lift.Finite`](../BoltzmannBlowup/Fluid/Lift/Finite.lean) | Approximation of finite smooth time mixtures | `Fluid.Lift.finite_approximation` |
| [`BoltzmannBlowup.Fluid.Lift.Projection`](../BoltzmannBlowup/Fluid/Lift/Projection.lean) | Band cut-off and transverse projection | `Fluid.Lift.project_apply` |
| [`BoltzmannBlowup.Fluid.Lift.ProjectionError`](../BoltzmannBlowup/Fluid/Lift/ProjectionError.lean) | Gradient error for the transverse projection | `Fluid.Lift.projection_error` |
| [`BoltzmannBlowup.Fluid.Lift.SpatialDensity`](../BoltzmannBlowup/Fluid/Lift/SpatialDensity.lean) | Spatial density in the prescribed norm | `Fluid.Lift.spatial_density` |
| [`BoltzmannBlowup.Fluid.Lift.Partition`](../BoltzmannBlowup/Fluid/Lift/Partition.lean) | Finite interpolation of a continuous trajectory | `Fluid.Lift.interpolate` |
| [`BoltzmannBlowup.Fluid.Lift.Main`](../BoltzmannBlowup/Fluid/Lift/Main.lean) | A dense right inverse for the free current | `Fluid.Lift.approximation` |
| [`BoltzmannBlowup.Fluid.JointLift.Fourier`](../BoltzmannBlowup/Fluid/JointLift/Fourier.lean) | Joint Fourier coordinates on the time-space product | `Fluid.JointLift.slice_apply` |
| [`BoltzmannBlowup.Fluid.JointLift.Profile`](../BoltzmannBlowup/Fluid/JointLift/Profile.lean) | A transverse profile with unit second moment | `Fluid.JointLift.Plane.profile_normalised` |
| [`BoltzmannBlowup.Fluid.JointLift.Plane`](../BoltzmannBlowup/Fluid/JointLift/Plane.lean) | Planar projection and its Jacobian | `Fluid.JointLift.Plane.scaled_integral` |
| [`BoltzmannBlowup.Fluid.JointLift.Axial`](../BoltzmannBlowup/Fluid/JointLift/Axial.lean) | The two weights in the printed derivative bound | `Fluid.JointLift.Plane.joint_decay` |
| [`BoltzmannBlowup.Fluid.JointLift.Mixed`](../BoltzmannBlowup/Fluid/JointLift/Mixed.lean) | Spatial transform followed by temporal inversion | `Fluid.JointLift.mixed_zero` |
| [`BoltzmannBlowup.Fluid.JointLift.Line`](../BoltzmannBlowup/Fluid/JointLift/Line.lean) | Restriction of the joint spectrum to a free line | `Fluid.JointLift.reassemble` |
| [`BoltzmannBlowup.Fluid.JointLift.Projection`](../BoltzmannBlowup/Fluid/JointLift/Projection.lean) | The shell projection of a joint frequency mode | `Fluid.JointLift.recover_real` |
| [`BoltzmannBlowup.Fluid.JointLift.Spectrum`](../BoltzmannBlowup/Fluid/JointLift/Spectrum.lean) | Compact transverse spectra on joint time-space frequency | `Fluid.JointLift.Transverse.solenoidal` |
| [`BoltzmannBlowup.Fluid.JointLift.Physical`](../BoltzmannBlowup/Fluid/JointLift/Physical.lean) | Solenoidality of a prescribed real field in joint frequency | `Fluid.JointLift.transverse_of_solenoidal` |
| [`BoltzmannBlowup.Fluid.JointLift.Average`](../BoltzmannBlowup/Fluid/JointLift/Average.lean) | Differentiating the average of a joint amplitude | `Fluid.JointLift.average_support` |
| [`BoltzmannBlowup.Fluid.JointLift.Decay`](../BoltzmannBlowup/Fluid/JointLift/Decay.lean) | Anisotropic decay of the joint spectral lift | `Fluid.JointLift.average_joint_bound` |
| [`BoltzmannBlowup.Fluid.JointLift.Partial`](../BoltzmannBlowup/Fluid/JointLift/Partial.lean) | Partial inversion with a compact parameter | `Fluid.JointLift.Partial.Symbol.synth_smooth` |
| [`BoltzmannBlowup.Fluid.JointLift.PartialDecay`](../BoltzmannBlowup/Fluid/JointLift/PartialDecay.lean) | Rapid decay of the partial inverse | `Fluid.JointLift.Partial.Symbol.synth_decay` |
| [`BoltzmannBlowup.Fluid.JointLift.PartialRay`](../BoltzmannBlowup/Fluid/JointLift/PartialRay.lean) | Partial inversion and the free transport restriction | `Fluid.JointLift.Partial.Symbol.moment` |
| [`BoltzmannBlowup.Fluid.JointLift.Symbol`](../BoltzmannBlowup/Fluid/JointLift/Symbol.lean) | The compact transverse symbol | `Fluid.JointLift.Spectrum.sample_eq` |
| [`BoltzmannBlowup.Fluid.JointLift.Flux`](../BoltzmannBlowup/Fluid/JointLift/Flux.lean) | A compact flux on every velocity plane | `Fluid.JointLift.Plane.Trace.divergence` |
| [`BoltzmannBlowup.Fluid.JointLift.PlaneMoment`](../BoltzmannBlowup/Fluid/JointLift/PlaneMoment.lean) | Zeroth and first moments on a single plane | `Fluid.JointLift.Plane.Trace.current` |
| [`BoltzmannBlowup.Fluid.JointLift.PlaneRecovery`](../BoltzmannBlowup/Fluid/JointLift/PlaneRecovery.lean) | Recovering every frequency of the prescribed field | `Fluid.JointLift.Spectrum.plane_recovery` |
| [`BoltzmannBlowup.Fluid.JointLift.PlanePacket`](../BoltzmannBlowup/Fluid/JointLift/PlanePacket.lean) | The transverse packet on the joint spectrum | `Fluid.JointLift.planePacket_of_synthesis` |
| [`BoltzmannBlowup.Fluid.JointLift.Reality`](../BoltzmannBlowup/Fluid/JointLift/Reality.lean) | Reality of the plane inverse | `Fluid.JointLift.Spectrum.planePacket_forward` |
| [`BoltzmannBlowup.Fluid.JointLift.Formula`](../BoltzmannBlowup/Fluid/JointLift/Formula.lean) | The unnormalised Fourier formula for the plane packet | `Fluid.JointLift.Spectrum.planePacket_integrable` |
| [`BoltzmannBlowup.Fluid.JointLift.Moments`](../BoltzmannBlowup/Fluid/JointLift/Moments.lean) | Mass cancellation and recovery of the joint current | `Fluid.JointLift.Spectrum.current` |
| [`BoltzmannBlowup.Fluid.JointLift.Packet`](../BoltzmannBlowup/Fluid/JointLift/Packet.lean) | The packet of a compact joint spectrum | `Fluid.JointLift.packet_of_synthesis` |
| [`BoltzmannBlowup.Fluid.JointLift.Main`](../BoltzmannBlowup/Fluid/JointLift/Main.lean) | The joint right inverse for prescribed real fields | `Fluid.JointLift.packet_of_schwartz` |
| [`BoltzmannBlowup.Fluid.PacketJets.Chart`](../BoltzmannBlowup/Fluid/PacketJets/Chart.lean) | Simultaneous linear perturbations and translations of a packet | `Fluid.PacketJets.ordinary_le` |
| [`BoltzmannBlowup.Fluid.PacketJets.Generator`](../BoltzmannBlowup/Fluid/PacketJets/Generator.lean) | Ordinary derivatives after joint generators | `Fluid.PacketJets.Controlled.mixed` |
| [`BoltzmannBlowup.Fluid.PacketJets.Average`](../BoltzmannBlowup/Fluid/PacketJets/Average.lean) | Mixed derivative estimates for the explicit right inverse | `Fluid.PacketJets.spectrum_mixed` |
| [`BoltzmannBlowup.Fluid.PacketJets.Plane`](../BoltzmannBlowup/Fluid/PacketJets/Plane.lean) | The literal transverse lift with all the mixed estimates | `Fluid.PacketJets.joint_lift_schwartz` |
| [`BoltzmannBlowup.Fluid.PlaneApprox.Basic`](../BoltzmannBlowup/Fluid/PlaneApprox/Basic.lean) | Fields and packets for the plane formula | `Fluid.PlaneApprox.Admissible.packet` |
| [`BoltzmannBlowup.Fluid.PlaneApprox.Spectrum`](../BoltzmannBlowup/Fluid/PlaneApprox/Spectrum.lean) | Fourier support of a separated field | `Fluid.PlaneApprox.separated_support` |
| [`BoltzmannBlowup.Fluid.PlaneApprox.Separated`](../BoltzmannBlowup/Fluid/PlaneApprox/Separated.lean) | Spectral admissibility of each separated target | `Fluid.PlaneApprox.separated_admissible` |
| [`BoltzmannBlowup.Fluid.PlaneApprox.Sum`](../BoltzmannBlowup/Fluid/PlaneApprox/Sum.lean) | Finite sums of admissible prescribed fields | `Fluid.PlaneApprox.Admissible.sum` |
| [`BoltzmannBlowup.Fluid.PlaneApprox.Main`](../BoltzmannBlowup/Fluid/PlaneApprox/Main.lean) | Weighted approximation by the literal plane packets | `Fluid.PlaneApprox.approximation` |
| [`BoltzmannBlowup.Fluid.PacketJets.Fourier`](../BoltzmannBlowup/Fluid/PacketJets/Fourier.lean) | A uniform derivative bound from pure directions | `Fluid.PacketJets.directional_bound` |
| [`BoltzmannBlowup.Fluid.PacketJets.Local`](../BoltzmannBlowup/Fluid/PacketJets/Local.lean) | Local interpolation of pure derivative bounds | `Fluid.PacketJets.local_bound` |
| [`BoltzmannBlowup.Fluid.PacketJets.Blocks`](../BoltzmannBlowup/Fluid/PacketJets/Blocks.lean) | Mixed derivatives from the two blocks of parameters | `Fluid.PacketJets.block_bound` |
| [`BoltzmannBlowup.Fluid.PacketJets.Move`](../BoltzmannBlowup/Fluid/PacketJets/Move.lean) | Local coordinates adapted to the two packet estimates | `Fluid.PacketJets.pull_bound` |
| [`BoltzmannBlowup.Fluid.PacketJets.Weight`](../BoltzmannBlowup/Fluid/PacketJets/Weight.lean) | Stability of the two decay weights on the parameter ball | `Fluid.PacketJets.weight_move` |
| [`BoltzmannBlowup.Fluid.PacketJets.Pure`](../BoltzmannBlowup/Fluid/PacketJets/Pure.lean) | Pure parameter derivatives on the local ball | `Fluid.PacketJets.Pure.linear` |
| [`BoltzmannBlowup.Fluid.PacketJets.Packet`](../BoltzmannBlowup/Fluid/PacketJets/Packet.lean) | Mixed estimates for every packet | `Fluid.PacketJets.packet_mixed` |
| [`BoltzmannBlowup.Fluid.PacketJets.Main`](../BoltzmannBlowup/Fluid/PacketJets/Main.lean) | Mixed ordinary and joint derivatives on the actual shells | `Fluid.PacketJets.incoming_mixed` |

<a id="fluid-pulse"></a>

## §3 · Positive pulses and incoming velocity bounds

The dyadic partition, packet selection, scale estimates and current approximation serve both constructions. A companion proof uses a compact phase cutoff and a different set of exponents.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Fluid.Pulse.Output`](../BoltzmannBlowup/Fluid/Pulse/Output.lean) | Free pulses supplied to the perturbation and singularity arguments | `Fluid.Pulse.Output` |
| [`BoltzmannBlowup.Fluid.Pulse.Scale`](../BoltzmannBlowup/Fluid/Pulse/Scale.lean) | Geometric scales in the superposition | `Fluid.Pulse.tendsto_allowance` |
| [`BoltzmannBlowup.Fluid.Pulse.Jet`](../BoltzmannBlowup/Fluid/Pulse/Jet.lean) | Calculus for the derivatives in the shell estimates | `Fluid.Pulse.jet_ball` |
| [`BoltzmannBlowup.Fluid.Pulse.Packets`](../BoltzmannBlowup/Fluid/Pulse/Packets.lean) | Slow growth of the constants in the lift estimates | `Fluid.Pulse.Packets.uniform` |
| [`BoltzmannBlowup.Fluid.Pulse.Geometry`](../BoltzmannBlowup/Fluid/Pulse/Geometry.lean) | Transverse coordinates for incoming particles | `Fluid.Pulse.integral_angular` |
| [`BoltzmannBlowup.Fluid.Pulse.Cutoff`](../BoltzmannBlowup/Fluid/Pulse/Cutoff.lean) | Compact cutoffs for individual shells | `Fluid.Pulse.gate_eventually_zero` |
| [`BoltzmannBlowup.Fluid.Pulse.Variation`](../BoltzmannBlowup/Fluid/Pulse/Variation.lean) | Derivatives of the compact gate under changes of phase coordinates | `Fluid.Pulse.gate_jet` |
| [`BoltzmannBlowup.Fluid.Pulse.Core`](../BoltzmannBlowup/Fluid/Pulse/Core.lean) | Signed lift and positive correction on each shell | `Fluid.Pulse.eventually_core_lower` |
| [`BoltzmannBlowup.Fluid.Pulse.CoreVariation`](../BoltzmannBlowup/Fluid/Pulse/CoreVariation.lean) | Pure and joint variations of the signed packet | `Fluid.Pulse.Ready.joint_bound` |
| [`BoltzmannBlowup.Fluid.Pulse.CoreJet`](../BoltzmannBlowup/Fluid/Pulse/CoreJet.lean) | All orders of the combined packet | `Fluid.Pulse.gate_spatial_bound` |
| [`BoltzmannBlowup.Fluid.Pulse.Cell`](../BoltzmannBlowup/Fluid/Pulse/Cell.lean) | Physical coordinates of a transported shell | `Fluid.Pulse.chart_velocity` |
| [`BoltzmannBlowup.Fluid.Pulse.Observable`](../BoltzmannBlowup/Fluid/Pulse/Observable.lean) | Smooth velocity averages with bounded support | `Fluid.Pulse.integral_scale_back` |
| [`BoltzmannBlowup.Fluid.Pulse.SmallSums`](../BoltzmannBlowup/Fluid/Pulse/SmallSums.lean) | Uniform estimates on partial sums near the focusing time | `Fluid.Pulse.smallSums_of_weight` |
| [`BoltzmannBlowup.Fluid.Pulse.Time`](../BoltzmannBlowup/Fluid/Pulse/Time.lean) | A telescoping time cutoff and its summation estimate | `Fluid.Pulse.timeCost_small` |
| [`BoltzmannBlowup.Fluid.Pulse.Kernels`](../BoltzmannBlowup/Fluid/Pulse/Kernels.lean) | Transported integrands of the two velocity moments | `Fluid.Pulse.average_angular` |
| [`BoltzmannBlowup.Fluid.Pulse.SingleMoments`](../BoltzmannBlowup/Fluid/Pulse/SingleMoments.lean) | Exact moment identities of a single incoming shell | `Fluid.Pulse.Ready.current_split` |
| [`BoltzmannBlowup.Fluid.Pulse.Support`](../BoltzmannBlowup/Fluid/Pulse/Support.lean) | Geometry of the phase support | `Fluid.Pulse.eventually_no_position` |
| [`BoltzmannBlowup.Fluid.Pulse.Pullback`](../BoltzmannBlowup/Fluid/Pulse/Pullback.lean) | Pullback of the two families of variations | `Fluid.Pulse.chart_joint` |
| [`BoltzmannBlowup.Fluid.Pulse.PhysicalJets`](../BoltzmannBlowup/Fluid/Pulse/PhysicalJets.lean) | High-order pointwise bounds on physical shells | `Fluid.Pulse.Packets.dx_bound` |
| [`BoltzmannBlowup.Fluid.Pulse.Narrow`](../BoltzmannBlowup/Fluid/Pulse/Narrow.lean) | Transported weights on the support | `Fluid.Pulse.Active.narrow_rate` |
| [`BoltzmannBlowup.Fluid.Pulse.Rates`](../BoltzmannBlowup/Fluid/Pulse/Rates.lean) | Summable rates in the data estimates | `Fluid.Pulse.Packets.joint_rate` |
| [`BoltzmannBlowup.Fluid.Pulse.Phase`](../BoltzmannBlowup/Fluid/Pulse/Phase.lean) | Integrated norms of the phase data | `Fluid.Pulse.Packets.gradient_moment_rate` |
| [`BoltzmannBlowup.Fluid.Pulse.Superposition`](../BoltzmannBlowup/Fluid/Pulse/Superposition.lean) | Superposition, positivity and local finiteness | `Fluid.Pulse.ReadyFrom.cut_le` |
| [`BoltzmannBlowup.Fluid.Pulse.MomentSums`](../BoltzmannBlowup/Fluid/Pulse/MomentSums.lean) | Local sums of the free moments | `Fluid.Pulse.ReadyFrom.rho_pulse_smooth` |
| [`BoltzmannBlowup.Fluid.Pulse.Decay`](../BoltzmannBlowup/Fluid/Pulse/Decay.lean) | Spatial decay and the X norm | `Fluid.Pulse.xNorm_decay` |
| [`BoltzmannBlowup.Fluid.Pulse.Slope`](../BoltzmannBlowup/Fluid/Pulse/Slope.lean) | Spatial variation of the cutoff and signed components | `Fluid.Pulse.cone_derivative` |
| [`BoltzmannBlowup.Fluid.Pulse.Residual`](../BoltzmannBlowup/Fluid/Pulse/Residual.lean) | Discarded tails of the signed lift | `Fluid.Pulse.residual_slope` |
| [`BoltzmannBlowup.Fluid.Pulse.CutoffCurrent`](../BoltzmannBlowup/Fluid/Pulse/CutoffCurrent.lean) | Velocity averaging of the signed cutoff error | `Fluid.Pulse.cutoff_norm` |
| [`BoltzmannBlowup.Fluid.Pulse.Pair`](../BoltzmannBlowup/Fluid/Pulse/Pair.lean) | Pairing the two opposite velocities | `Fluid.Pulse.pair_fine` |
| [`BoltzmannBlowup.Fluid.Pulse.PositiveCurrent`](../BoltzmannBlowup/Fluid/Pulse/PositiveCurrent.lean) | The positive current in the space X | `Fluid.Pulse.positive_norm` |
| [`BoltzmannBlowup.Fluid.Pulse.Limits`](../BoltzmannBlowup/Fluid/Pulse/Limits.lean) | Lower semicontinuity for the infinite superposition | `Fluid.Pulse.phase_finite` |
| [`BoltzmannBlowup.Fluid.Pulse.Tail`](../BoltzmannBlowup/Fluid/Pulse/Tail.lean) | Bounds uniform in the upper truncation | `Fluid.Pulse.ReadyFrom.cut_converges` |
| [`BoltzmannBlowup.Fluid.Pulse.CurrentRate`](../BoltzmannBlowup/Fluid/Pulse/CurrentRate.lean) | Summable rates for the two current corrections | `Fluid.Pulse.timeGate_zero` |
| [`BoltzmannBlowup.Fluid.Pulse.TransverseMass`](../BoltzmannBlowup/Fluid/Pulse/TransverseMass.lean) | A set of transverse velocities and its mass | `Fluid.Pulse.Separated.lateral_zero` |
| [`BoltzmannBlowup.Fluid.Pulse.Concentration`](../BoltzmannBlowup/Fluid/Pulse/Concentration.lean) | Divergence of the free density at the origin | `Fluid.Pulse.ReadyFrom.concentration` |
| [`BoltzmannBlowup.Fluid.Pulse.DerivativeSums`](../BoltzmannBlowup/Fluid/Pulse/DerivativeSums.lean) | Uniform high-order bounds and removal of the cutoff | `Fluid.Pulse.ReadyFrom.pulse_three` |
| [`BoltzmannBlowup.Fluid.Pulse.Data`](../BoltzmannBlowup/Fluid/Pulse/Data.lean) | Uniform data estimates for the pulse | `Fluid.Pulse.ReadyFrom.pulse_bounds` |
| [`BoltzmannBlowup.Fluid.Pulse.DensitySlope`](../BoltzmannBlowup/Fluid/Pulse/DensitySlope.lean) | Rescaled spatial gradient of a single density | `Fluid.Pulse.density_derivative_rate` |
| [`BoltzmannBlowup.Fluid.Pulse.DensityLp`](../BoltzmannBlowup/Fluid/Pulse/DensityLp.lean) | Critical L³ norm for the density derivative | `Fluid.Pulse.ReadyFrom.densityCost_small` |
| [`BoltzmannBlowup.Fluid.Pulse.DensityGradient`](../BoltzmannBlowup/Fluid/Pulse/DensityGradient.lean) | The rescaled density gradient of the full pulse | `Fluid.Pulse.ReadyFrom.density_gradient` |
| [`BoltzmannBlowup.Fluid.Pulse.Frozen`](../BoltzmannBlowup/Fluid/Pulse/Frozen.lean) | The frozen axial factor in the spatial difference | `Fluid.Pulse.mainDrop_lower` |
| [`BoltzmannBlowup.Fluid.Pulse.SpatialError`](../BoltzmannBlowup/Fluid/Pulse/SpatialError.lean) | Small spatial differences of the two remainders | `Fluid.Pulse.signed_error` |
| [`BoltzmannBlowup.Fluid.Pulse.Drop`](../BoltzmannBlowup/Fluid/Pulse/Drop.lean) | Summing the spatial density difference | `Fluid.Pulse.ReadyFrom.diff_estimate` |
| [`BoltzmannBlowup.Fluid.Pulse.Gap`](../BoltzmannBlowup/Fluid/Pulse/Gap.lean) | Density differences at every small dyadic radius | `Fluid.Pulse.ReadyFrom.gap` |
| [`BoltzmannBlowup.Fluid.Pulse.CurrentLimit`](../BoltzmannBlowup/Fluid/Pulse/CurrentLimit.lean) | Passing the error estimate through the spatial limit | `Fluid.Pulse.xNorm_series` |
| [`BoltzmannBlowup.Fluid.Pulse.CurrentCost`](../BoltzmannBlowup/Fluid/Pulse/CurrentCost.lean) | Uniform control of the current cost | `Fluid.Pulse.currentCost_bounded` |
| [`BoltzmannBlowup.Fluid.Pulse.Net`](../BoltzmannBlowup/Fluid/Pulse/Net.lean) | Finite approximation nets and diagonal choice | `Fluid.Pulse.exists_packets` |
| [`BoltzmannBlowup.Fluid.Pulse.ErrorCurrent`](../BoltzmannBlowup/Fluid/Pulse/ErrorCurrent.lean) | The single-shell current error | `Fluid.Pulse.Tracks.error` |
| [`BoltzmannBlowup.Fluid.Pulse.Matching`](../BoltzmannBlowup/Fluid/Pulse/Matching.lean) | Matching the prescribed current | `Fluid.Pulse.Tracks.matching` |
| [`BoltzmannBlowup.Fluid.Pulse.Main`](../BoltzmannBlowup/Fluid/Pulse/Main.lean) | A free pulse matching any prescribed profile | `Fluid.Pulse.exists_output` |
| [`BoltzmannBlowup.Fluid.PhasePulse.Improved`](../BoltzmannBlowup/Fluid/PhasePulse/Improved.lean) | All improved velocity orders in the positive density exponent case | `Fluid.PhasePulse.eventually_improved` |
| [`BoltzmannBlowup.Fluid.PhasePulse.Gradient`](../BoltzmannBlowup/Fluid/PhasePulse/Gradient.lean) | The six phase derivatives of a single packet | `Fluid.PhasePulse.derivative_moment_rate` |
| [`BoltzmannBlowup.Fluid.PhasePulse.Sums`](../BoltzmannBlowup/Fluid/PhasePulse/Sums.lean) | Summation of the phase gradients | `Fluid.PhasePulse.eventually_gradient` |
| [`BoltzmannBlowup.Fluid.PhasePulse.Main`](../BoltzmannBlowup/Fluid/PhasePulse/Main.lean) | Full phase estimates for the prescribed free pulses | `Fluid.PhasePulse.exists_output` |
| [`BoltzmannBlowup.Fluid.VelocityTail.Shell`](../BoltzmannBlowup/Fluid/VelocityTail/Shell.lean) | The lower bound on the central shell | `Fluid.VelocityTail.shell_lower` |
| [`BoltzmannBlowup.Fluid.VelocityTail.Power`](../BoltzmannBlowup/Fluid/VelocityTail/Power.lean) | Sharp algebraic order of the incoming population | `Fluid.VelocityTail.pulse_lower` |
| [`BoltzmannBlowup.Fluid.VelocityTail.Sharp`](../BoltzmannBlowup/Fluid/VelocityTail/Sharp.lean) | Sharp decay and obstruction to uniform rapid decay | `Fluid.VelocityTail.Sharp.not_rapid` |
| [`BoltzmannBlowup.Fluid.Pulse.Partition`](../BoltzmannBlowup/Fluid/Pulse/Partition.lean) | The complete dyadic partition | `Fluid.Pulse.χ_partition` |
| [`BoltzmannBlowup.Fluid.VelocityTail.Initial`](../BoltzmannBlowup/Fluid/VelocityTail/Initial.lean) | Algebraic velocity tails of the singular initial data | `Fluid.VelocityTail.initial` |
| [`BoltzmannBlowup.Fluid.VelocityTail.Transverse`](../BoltzmannBlowup/Fluid/VelocityTail/Transverse.lean) | Transverse width of the compact positive correction | `Fluid.VelocityTail.transverse_failure` |
| [`BoltzmannBlowup.Fluid.VelocityTail.Main`](../BoltzmannBlowup/Fluid/VelocityTail/Main.lean) | Sharp algebraic decay on the common diagonal | `Fluid.exists_diagonal_tail` |

<a id="fluid-gaussian"></a>

## §§3–6 · The Gaussian series and its solutions

The exact transverse lift, positive correction and common Gaussian give (3.4). Follow the two current contributions to (3.5), the velocity and initial estimates to (3.6), the nonlinear upper cuts to §5.2, and the sharp density difference and positive lower bound to (6.3). Construction and Continuation preserve the same packets through the three global limits. The main entry point is `GaussianPulse.exact_construction`.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Closeness.Main`](../BoltzmannBlowup/Fluid/GaussianPulse/Closeness/Main.lean) | Uniform velocity-integral closeness for bounded perturbations | `Fluid.GaussianPulse.background_close` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Basic`](../BoltzmannBlowup/Fluid/GaussianPulse/Basic.lean) | The Gaussian pulse in the original dyadic variables | `Fluid.GaussianPulse.series` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Scale`](../BoltzmannBlowup/Fluid/GaussianPulse/Scale.lean) | Physical and packet scales of the Gaussian superposition | `Fluid.GaussianPulse.ζ_support` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Jets.Smooth`](../BoltzmannBlowup/Fluid/GaussianPulse/Jets/Smooth.lean) | Smoothness and support of the Gaussian shells | `Fluid.GaussianPulse.shell_jet_support` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Comparison`](../BoltzmannBlowup/Fluid/GaussianPulse/Comparison.lean) | Positivity of the Gaussian pulse | `Fluid.GaussianPulse.lower` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Transport`](../BoltzmannBlowup/Fluid/GaussianPulse/Transport.lean) | Transport and velocity substitution for (3.4) | `Fluid.GaussianPulse.current_shell` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Data.Local`](../BoltzmannBlowup/Fluid/GaussianPulse/Data/Local.lean) | Local equality of the finite and infinite Gaussian sums | `Fluid.GaussianPulse.Data.Valid.segment_gradient` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Data.Profile`](../BoltzmannBlowup/Fluid/GaussianPulse/Data/Profile.lean) | Mass of the anisotropic Gaussian packet profiles | `Fluid.GaussianPulse.profile12_mass` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Data.Factors`](../BoltzmannBlowup/Fluid/GaussianPulse/Data/Factors.lean) | Velocity exponents and spatial width of a Gaussian shell | `Fluid.GaussianPulse.Data.ShellBound.pointwise` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Data.Moment`](../BoltzmannBlowup/Fluid/GaussianPulse/Data/Moment.lean) | Exact scaling of the weighted integrals for one shell | `Fluid.GaussianPulse.Data.moment` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Data.Sums`](../BoltzmannBlowup/Fluid/GaussianPulse/Data/Sums.lean) | Summation of the sharp geometric rates | `Fluid.GaussianPulse.Data.Profile.moment_sum` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Data.Limits`](../BoltzmannBlowup/Fluid/GaussianPulse/Data/Limits.lean) | The four smallness estimates for finite and infinite Gaussian pulses | `Fluid.GaussianPulse.Data.of_profiles` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Data.Bounds`](../BoltzmannBlowup/Fluid/GaussianPulse/Data/Bounds.lean) | All-time bounds for the incoming Gaussian pulse | `Fluid.GaussianPulse.eventually_nonnegative` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Jets.Model`](../BoltzmannBlowup/Fluid/GaussianPulse/Jets/Model.lean) | Uniform bounds for local models of the Gaussian factors | `Fluid.GaussianPulse.Jets.model_bound` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Jets.Step`](../BoltzmannBlowup/Fluid/GaussianPulse/Jets/Step.lean) | The local phase increment in a Gaussian shell | `Fluid.GaussianPulse.Jets.turn_mul_le` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Jets.Geometry`](../BoltzmannBlowup/Fluid/GaussianPulse/Jets/Geometry.lean) | Bounded parameters for both angular factors | `Fluid.GaussianPulse.Jets.inner_axial` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Jets.Bound`](../BoltzmannBlowup/Fluid/GaussianPulse/Jets/Bound.lean) | Derivative bounds for germs of angular factors | `Fluid.GaussianPulse.Jets.Bound.model` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Jets.Transverse`](../BoltzmannBlowup/Fluid/GaussianPulse/Jets/Transverse.lean) | Derivatives of the transverse factor | `Fluid.GaussianPulse.Jets.radial_bound` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Jets.Axial`](../BoltzmannBlowup/Fluid/GaussianPulse/Jets/Axial.lean) | Derivatives of the axial factor | `Fluid.GaussianPulse.Jets.axial_bound` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Jets.Scalar`](../BoltzmannBlowup/Fluid/GaussianPulse/Jets/Scalar.lean) | Gaussian and annular factors of the phase estimates | `Fluid.GaussianPulse.Jets.cutoff_bound` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Jets.Signed`](../BoltzmannBlowup/Fluid/GaussianPulse/Jets/Signed.lean) | Derivatives of the signed Gaussian term | `Fluid.GaussianPulse.Jets.signedPart_bound` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Jets.Profile`](../BoltzmannBlowup/Fluid/GaussianPulse/Jets/Profile.lean) | The whole Gaussian packet in local phase coordinates | `Fluid.GaussianPulse.Jets.profile_bound` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Jets.Return`](../BoltzmannBlowup/Fluid/GaussianPulse/Jets/Return.lean) | Returning from the local increment to phase derivatives | `Fluid.GaussianPulse.Jets.spatial_le` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Jets.Spatial`](../BoltzmannBlowup/Fluid/GaussianPulse/Jets/Spatial.lean) | Packet spatial derivatives in the Gaussian superposition | `Fluid.GaussianPulse.profile_spatial` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Jets.Physical`](../BoltzmannBlowup/Fluid/GaussianPulse/Jets/Physical.lean) | Physical derivatives of the Gaussian summands | `Fluid.GaussianPulse.Jets.physical_bound` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Jets.Main`](../BoltzmannBlowup/Fluid/GaussianPulse/Jets/Main.lean) | The phase derivative estimate of §3.4 | `Fluid.GaussianPulse.shell_jet` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Data.Rates`](../BoltzmannBlowup/Fluid/GaussianPulse/Data/Rates.lean) | Rates for the actual value and all phase derivatives | `Fluid.GaussianPulse.shell_moments` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Data.Main`](../BoltzmannBlowup/Fluid/GaussianPulse/Data/Main.lean) | Data bounds for the original Gaussian pulse | `Fluid.GaussianPulse.eventually_bounds` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Joint.Model`](../BoltzmannBlowup/Fluid/GaussianPulse/Joint/Model.lean) | Composition with the initial moving frame | `Fluid.GaussianPulse.Joint.model_bound` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Joint.Action`](../BoltzmannBlowup/Fluid/GaussianPulse/Joint/Action.lean) | Normalising simultaneous motions in a packet | `Fluid.GaussianPulse.Joint.direction_eq` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Joint.Data`](../BoltzmannBlowup/Fluid/GaussianPulse/Joint/Data.lean) | Compact coefficients for the moving direction | `Fluid.GaussianPulse.Joint.inner_eq` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Joint.Scalar`](../BoltzmannBlowup/Fluid/GaussianPulse/Joint/Scalar.lean) | Gaussian and velocity cutoff along the moving frame | `Fluid.GaussianPulse.Joint.cutoff_bound` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Joint.Ratio`](../BoltzmannBlowup/Fluid/GaussianPulse/Joint/Ratio.lean) | Normalising an inverse bracket along a motion | `Fluid.GaussianPulse.Joint.weight_bound` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Joint.Axial`](../BoltzmannBlowup/Fluid/GaussianPulse/Joint/Axial.lean) | The moving axial coordinate under a similarity | `Fluid.GaussianPulse.Joint.Along.bound` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Joint.Signed`](../BoltzmannBlowup/Fluid/GaussianPulse/Joint/Signed.lean) | The signed lift under moving-frame differentiation | `Fluid.GaussianPulse.Joint.signed_bound` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Joint.Transverse`](../BoltzmannBlowup/Fluid/GaussianPulse/Joint/Transverse.lean) | Moving transverse coordinate | `Fluid.GaussianPulse.Joint.Across.bound` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Joint.Profile`](../BoltzmannBlowup/Fluid/GaussianPulse/Joint/Profile.lean) | Uniform estimates for the moving Gaussian packet | `Fluid.GaussianPulse.Joint.packet_bound` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Joint.Shell`](../BoltzmannBlowup/Fluid/GaussianPulse/Joint/Shell.lean) | Returning moving-frame estimates to physical variables | `Fluid.GaussianPulse.Joint.shell_bound` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Joint.Main`](../BoltzmannBlowup/Fluid/GaussianPulse/Joint/Main.lean) | Commuting derivatives of the Gaussian pulse | `Fluid.GaussianPulse.series_joint` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Absorption`](../BoltzmannBlowup/Fluid/GaussianPulse/Absorption.lean) | Rapid velocity decay on local position sets | `Fluid.GaussianPulse.absorb` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Domination`](../BoltzmannBlowup/Fluid/GaussianPulse/Domination.lean) | A geometric majorant for velocity integrals | `Fluid.GaussianPulse.shell_dominated` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Initial.Uniform`](../BoltzmannBlowup/Fluid/GaussianPulse/Initial/Uniform.lean) | A single admissibility threshold for every derivative | `Fluid.GaussianPulse.InitialEstimates.uniform_shell` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Initial.Sums`](../BoltzmannBlowup/Fluid/GaussianPulse/Initial/Sums.lean) | Local and uniform summation of the phase derivatives | `Fluid.GaussianPulse.InitialEstimates.basic_bound` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Initial.Ordinary`](../BoltzmannBlowup/Fluid/GaussianPulse/Initial/Ordinary.lean) | The ordinary phase estimate for incoming Gaussian data | `Fluid.GaussianPulse.InitialEstimates.ordinary_rate` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Initial.Rapid`](../BoltzmannBlowup/Fluid/GaussianPulse/Initial/Rapid.lean) | Rapid velocity bounds of the initial Gaussian superposition | `Fluid.GaussianPulse.InitialEstimates.initial_rapid` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Initial.Three`](../BoltzmannBlowup/Fluid/GaussianPulse/Initial/Three.lean) | Uniform bounds through the third derivative | `Fluid.GaussianPulse.eventually_cb3` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Initial.Main`](../BoltzmannBlowup/Fluid/GaussianPulse/Initial/Main.lean) | Simultaneous initial estimates for the Gaussian construction | `Fluid.GaussianPulse.initial_bounds` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Preparation.Initial`](../BoltzmannBlowup/Fluid/GaussianPulse/Preparation/Initial.lean) | Positivity and regularity of the Gaussian initial population | `Fluid.GaussianPulse.initial_data` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Preparation.Tail`](../BoltzmannBlowup/Fluid/GaussianPulse/Preparation/Tail.lean) | Removing the upper cutoff of the Gaussian pulse | `Fluid.GaussianPulse.segment_approx` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Preparation.Main`](../BoltzmannBlowup/Fluid/GaussianPulse/Preparation/Main.lean) | Smooth preparation of the compensated Gaussian datum | `Fluid.GaussianPulse.compensated` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Finite.Segment`](../BoltzmannBlowup/Fluid/GaussianPulse/Finite/Segment.lean) | Rapid decay of every phase derivative of a finite Gaussian segment | `Fluid.GaussianPulse.segment_phase_decay` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Truncations.Segment`](../BoltzmannBlowup/Fluid/GaussianPulse/Truncations/Segment.lean) | Weighted initial estimates at fixed Gaussian cutoff | `Fluid.GaussianPulse.Truncations.segment_transform` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Truncations.Datum`](../BoltzmannBlowup/Fluid/GaussianPulse/Truncations/Datum.lean) | Preparation for closed-slab regularity at a fixed cutoff | `Fluid.GaussianPulse.Truncations.velocity_power` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Truncations.Finite`](../BoltzmannBlowup/Fluid/GaussianPulse/Truncations/Finite.lean) | The actual solution with one Gaussian upper cutoff | `Fluid.GaussianPulse.Truncations.finite` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Truncations.Result`](../BoltzmannBlowup/Fluid/GaussianPulse/Truncations/Result.lean) | Passage to the limit for actual Gaussian truncations | `Fluid.GaussianPulse.Truncations.result` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Truncations.Main`](../BoltzmannBlowup/Fluid/GaussianPulse/Truncations/Main.lean) | Exact upper truncations of the original Gaussian pulse | `Fluid.GaussianPulse.truncations` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Truncations.Transfer`](../BoltzmannBlowup/Fluid/GaussianPulse/Truncations/Transfer.lean) | Exact upper cuts under continuation of the limit | `Fluid.GaussianPulse.transfer_truncations` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Curvature.Slice`](../BoltzmannBlowup/Fluid/GaussianPulse/Curvature/Slice.lean) | Velocity moments and the density derivative residual | `Fluid.GaussianPulse.density_error` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Angular`](../BoltzmannBlowup/Fluid/GaussianPulse/Angular.lean) | Angular integration of the algebraic transverse tail | `Fluid.GaussianPulse.angular` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Paired.Radial`](../BoltzmannBlowup/Fluid/GaussianPulse/Paired/Radial.lean) | The full inverse square root of the axial length | `Fluid.GaussianPulse.Paired.radialBound_X` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Paired.Weight`](../BoltzmannBlowup/Fluid/GaussianPulse/Paired/Weight.lean) | Axial and transverse Gaussian factors | `Fluid.GaussianPulse.Paired.factor_slope` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Paired.Axis`](../BoltzmannBlowup/Fluid/GaussianPulse/Paired/Axis.lean) | Axial cancellation at the full flight scale | `Fluid.GaussianPulse.Paired.line_difference` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Paired.Coordinates`](../BoltzmannBlowup/Fluid/GaussianPulse/Paired/Coordinates.lean) | Gaussian separation in the normalised velocity | `Fluid.GaussianPulse.Paired.kernel_eq` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Paired.Kernel`](../BoltzmannBlowup/Fluid/GaussianPulse/Paired/Kernel.lean) | The paired integral on a fixed velocity ball | `Fluid.GaussianPulse.Paired.flux_eq` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Paired.Variation`](../BoltzmannBlowup/Fluid/GaussianPulse/Paired/Variation.lean) | Spatial variation after pairing the Gaussian correction | `Fluid.GaussianPulse.Paired.difference_bound` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Paired.Integral`](../BoltzmannBlowup/Fluid/GaussianPulse/Paired/Integral.lean) | Velocity integration of the paired correction | `Fluid.GaussianPulse.Paired.average_X` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Paired.Main`](../BoltzmannBlowup/Fluid/GaussianPulse/Paired/Main.lean) | Positive current estimate for the Gaussian pulse | `Fluid.GaussianPulse.positive_flux_rate` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Signed.Weight`](../BoltzmannBlowup/Fluid/GaussianPulse/Signed/Weight.lean) | Volume of an anisotropic packet | `Fluid.GaussianPulse.Signed.weight_integral` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Signed.Average`](../BoltzmannBlowup/Fluid/GaussianPulse/Signed/Average.lean) | Spatial integrability of the cutoff error | `Fluid.GaussianPulse.Signed.average_bounds` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Signed.Gaussian`](../BoltzmannBlowup/Fluid/GaussianPulse/Signed/Gaussian.lean) | Quadratic Gaussian error and its first derivative | `Fluid.GaussianPulse.Signed.absorb` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Signed.Packet`](../BoltzmannBlowup/Fluid/GaussianPulse/Signed/Packet.lean) | First jet of the normalized signed packet | `Fluid.GaussianPulse.Signed.eventually_allowance` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Signed.Error`](../BoltzmannBlowup/Fluid/GaussianPulse/Signed/Error.lean) | Gaussian error along free flights | `Fluid.GaussianPulse.Signed.Allowance.moment_bounds` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Signed.Mixed`](../BoltzmannBlowup/Fluid/GaussianPulse/Signed/Mixed.lean) | Mixed L¹ in velocity and L² in space | `Fluid.GaussianPulse.Signed.mixed_bound` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Signed.Cutoff`](../BoltzmannBlowup/Fluid/GaussianPulse/Signed/Cutoff.lean) | Spatial L² cost in the original velocity coordinates | `Fluid.GaussianPulse.Signed.Allowance.cutoff_bound` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Signed.Sobolev`](../BoltzmannBlowup/Fluid/GaussianPulse/Signed/Sobolev.lean) | The half-power of the longitudinal scale | `Fluid.GaussianPulse.Signed.average_xNorm` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Signed.Main`](../BoltzmannBlowup/Fluid/GaussianPulse/Signed/Main.lean) | Signed Gaussian cutoff error | `Fluid.GaussianPulse.signed_gradient_cost` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Error`](../BoltzmannBlowup/Fluid/GaussianPulse/Error.lean) | Current error of one Gaussian shell | `Fluid.GaussianPulse.error_bound` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Convergence`](../BoltzmannBlowup/Fluid/GaussianPulse/Convergence.lean) | The rescaled norm of the Gaussian current series | `Fluid.GaussianPulse.error_limit` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Density.Decay`](../BoltzmannBlowup/Fluid/GaussianPulse/Density/Decay.lean) | The Gaussian on bounded spatial sets before focusing | `Fluid.GaussianPulse.Density.eventual_decay` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Density.Moment`](../BoltzmannBlowup/Fluid/GaussianPulse/Density/Moment.lean) | Differentiation of single-shell Gaussian masses | `Fluid.GaussianPulse.Density.term_jet` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Density.Angular`](../BoltzmannBlowup/Fluid/GaussianPulse/Density/Angular.lean) | Angular decay of all Gaussian density derivatives | `Fluid.GaussianPulse.Density.SpatialBounds.term_decay` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Density.Flux`](../BoltzmannBlowup/Fluid/GaussianPulse/Density/Flux.lean) | Angular control of Gaussian packet currents | `Fluid.GaussianPulse.Density.SpatialBounds.flux` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Density.Normal`](../BoltzmannBlowup/Fluid/GaussianPulse/Density/Normal.lean) | Local smooth convergence of spatial series | `Fluid.GaussianPulse.Density.Normal.contDiff` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Moments`](../BoltzmannBlowup/Fluid/GaussianPulse/Moments.lean) | The velocity integrals of the Gaussian pulse | `Fluid.GaussianPulse.current_series` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Density.Current`](../BoltzmannBlowup/Fluid/GaussianPulse/Density/Current.lean) | Normal convergence of the Gaussian current series | `Fluid.GaussianPulse.current_smooth` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Matching`](../BoltzmannBlowup/Fluid/GaussianPulse/Matching.lean) | Prescription by the full incoming Gaussian pulse | `Fluid.GaussianPulse.matching` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Uniform.Free`](../BoltzmannBlowup/Fluid/GaussianPulse/Uniform/Free.lean) | Current norms for Gaussian upper truncations | `Fluid.GaussianPulse.Uniform.free` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Uniform.Main`](../BoltzmannBlowup/Fluid/GaussianPulse/Uniform/Main.lean) | Uniform current comparison on all Gaussian cuts | `Fluid.GaussianPulse.uniform_truncations` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Construction.Cuts`](../BoltzmannBlowup/Fluid/GaussianPulse/Construction/Cuts.lean) | Upper truncations for the chosen temperature and background | `Fluid.GaussianPulse.UpperCuts.transfer` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Construction.Result`](../BoltzmannBlowup/Fluid/GaussianPulse/Construction/Result.lean) | What the Gaussian construction retains | `Fluid.GaussianPulse.Selection` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Gap.Frozen`](../BoltzmannBlowup/Fluid/GaussianPulse/Gap/Frozen.lean) | Frozen Gaussian density at the centre | `Fluid.GaussianPulse.Gap.drop_floor` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Gap.Positive`](../BoltzmannBlowup/Fluid/GaussianPulse/Gap/Positive.lean) | The axial freezing error for the Gaussian density | `Fluid.GaussianPulse.Gap.positive_variation` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Gap.Signed`](../BoltzmannBlowup/Fluid/GaussianPulse/Gap/Signed.lean) | The signed density increments | `Fluid.GaussianPulse.Gap.signed_variation` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Gap.Mass`](../BoltzmannBlowup/Fluid/GaussianPulse/Gap/Mass.lean) | Lower bounds on single-shell Gaussian masses | `Fluid.GaussianPulse.Gap.adjusted_floor` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Gap.Series`](../BoltzmannBlowup/Fluid/GaussianPulse/Gap/Series.lean) | The Gaussian lower bounds after summing the shells | `Fluid.GaussianPulse.Gap.series_gap` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Gap.Main`](../BoltzmannBlowup/Fluid/GaussianPulse/Gap/Main.lean) | Concentration and dyadic difference for the literal Gaussian series | `Fluid.GaussianPulse.gap` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Curvature.Basic`](../BoltzmannBlowup/Fluid/GaussianPulse/Curvature/Basic.lean) | Density gaps and curvature with explicit positive coefficients | `Fluid.GaussianPulse.SecondDerivativeRateAt.unbounded` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Curvature.Transfer`](../BoltzmannBlowup/Fluid/GaussianPulse/Curvature/Transfer.lean) | Preservation of dyadic density differences by the perturbation | `Fluid.GaussianPulse.rate_of_windows_at` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Curvature.Loss`](../BoltzmannBlowup/Fluid/GaussianPulse/Curvature/Loss.lean) | Endpoint curvature from the physical density gap | `Fluid.GaussianPulse.spatial_breakdown` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Curvature.Perturbation`](../BoltzmannBlowup/Fluid/GaussianPulse/Curvature/Perturbation.lean) | Curvature of the perturbed Gaussian series | `Fluid.GaussianPulse.CurvatureRate.of_coefficient` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Floor.Region`](../BoltzmannBlowup/Fluid/GaussianPulse/Floor/Region.lean) | A positive collision volume at zero velocity | `Fluid.GaussianPulse.Floor.region_bounds` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Floor.Error`](../BoltzmannBlowup/Fluid/GaussianPulse/Floor/Error.lean) | Comparing the outgoing distributions in collision volume | `Fluid.GaussianPulse.Floor.error_bound` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Floor.Comparison`](../BoltzmannBlowup/Fluid/GaussianPulse/Floor/Comparison.lean) | A lower bound on the gain from velocity $L^1$ closeness | `Fluid.GaussianPulse.Floor.near_equilibrium` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Floor.Main`](../BoltzmannBlowup/Fluid/GaussianPulse/Floor/Main.lean) | Uniform positivity at the centre on the final portion of the slab | `Fluid.GaussianPulse.positive_floor` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Gap.Uniform`](../BoltzmannBlowup/Fluid/GaussianPulse/Gap/Uniform.lean) | One Gaussian gap coefficient at every Knudsen number | `Fluid.GaussianPulse.gapAt_uniform` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Curvature.Main`](../BoltzmannBlowup/Fluid/GaussianPulse/Curvature/Main.lean) | Normalisation of the curvature bound for Gaussian perturbations | `Fluid.GaussianPulse.unit_rate_series` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Density.Sum`](../BoltzmannBlowup/Fluid/GaussianPulse/Density/Sum.lean) | Termwise derivatives of the Gaussian density | `Fluid.GaussianPulse.Density.SpatialBounds.slope_rate` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Density.Lp`](../BoltzmannBlowup/Fluid/GaussianPulse/Density/Lp.lean) | The critical local norm for recentered density derivatives | `Fluid.GaussianPulse.Density.Represents.limit` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Density.Global`](../BoltzmannBlowup/Fluid/GaussianPulse/Density/Global.lean) | The unscaled gradient in the global critical norm | `Fluid.GaussianPulse.Density.SpatialBounds.global` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Density.Trace`](../BoltzmannBlowup/Fluid/GaussianPulse/Density/Trace.lean) | Continuity and recentered values in the bounded branch | `Fluid.GaussianPulse.Density.recentered_values` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Density.Main`](../BoltzmannBlowup/Fluid/GaussianPulse/Density/Main.lean) | Density convergence of the original Gaussian series | `Fluid.GaussianPulse.density_gradient` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Gap.Dyadic`](../BoltzmannBlowup/Fluid/GaussianPulse/Gap/Dyadic.lean) | A geometric splitting lemma at the critical scale | `Fluid.GaussianPulse.Gap.geometric` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Gap.Spatial`](../BoltzmannBlowup/Fluid/GaussianPulse/Gap/Spatial.lean) | Optimal spatial Hölder upper bound for the Gaussian density | `Fluid.GaussianPulse.gap_upper` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Gap.Axis`](../BoltzmannBlowup/Fluid/GaussianPulse/Gap/Axis.lean) | Axis estimates between the dyadic radii | `Fluid.GaussianPulse.Gap.continuous_center` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Gap.Flight`](../BoltzmannBlowup/Fluid/GaussianPulse/Gap/Flight.lean) | Decay of the Gaussian density outside its focusing window | `Fluid.GaussianPulse.Gap.flight_bounds` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Gap.Rate`](../BoltzmannBlowup/Fluid/GaussianPulse/Gap/Rate.lean) | The exact concentration exponent for the Gaussian density | `Fluid.GaussianPulse.concentration_rate` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Gap.Sharp`](../BoltzmannBlowup/Fluid/GaussianPulse/Gap/Sharp.lean) | Two-sided Gaussian density estimates and the terminal cusp | `Fluid.GaussianPulse.no_strict_gap` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Tail.Critical`](../BoltzmannBlowup/Fluid/GaussianPulse/Tail/Critical.lean) | Divergence at the critical velocity weight | `Fluid.GaussianPulse.Tail.diverges_of_critical` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Tail.Annulus`](../BoltzmannBlowup/Fluid/GaussianPulse/Tail/Annulus.lean) | Central annuli of the Gaussian series | `Fluid.GaussianPulse.Tail.Controls.bracket_lower` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Tail.Velocity`](../BoltzmannBlowup/Fluid/GaussianPulse/Tail/Velocity.lean) | The exact velocity exponent and shell geometry | `Fluid.GaussianPulse.Tail.Controls.weighted_lower` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Tail.Sharp`](../BoltzmannBlowup/Fluid/GaussianPulse/Tail/Sharp.lean) | Sharp uniform velocity bound with the Gaussian retained | `Fluid.GaussianPulse.Tail.Controls.sharp` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Tail.Maximum`](../BoltzmannBlowup/Fluid/GaussianPulse/Tail/Maximum.lean) | Attainment and measurability of the spatial supremum | `Fluid.GaussianPulse.Tail.Controls.measurable_max` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Tail.Threshold`](../BoltzmannBlowup/Fluid/GaussianPulse/Tail/Threshold.lean) | The exact threshold for moments of the spatial maximum | `Fluid.GaussianPulse.Tail.peak_top` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Tail.Endpoint`](../BoltzmannBlowup/Fluid/GaussianPulse/Tail/Endpoint.lean) | Velocity moments at and away from the focus | `Fluid.GaussianPulse.Tail.Controls.central_iff` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Tail.Small`](../BoltzmannBlowup/Fluid/GaussianPulse/Tail/Small.lean) | Strict smallness threshold for late Gaussian tails | `Fluid.GaussianPulse.Tail.small_iff` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Tail.Main`](../BoltzmannBlowup/Fluid/GaussianPulse/Tail/Main.lean) | Gaussian pulse tails and the first moment of the spatial maximum | `Fluid.GaussianPulse.trace_slices` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Construction.Realization`](../BoltzmannBlowup/Fluid/GaussianPulse/Construction/Realization.lean) | From the printed Gaussian to the actual gas | `Fluid.GaussianPulse.eventually_realizes` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Construction.Stage`](../BoltzmannBlowup/Fluid/GaussianPulse/Construction/Stage.lean) | Choosing the two pulses and the smooth comparison | `Fluid.GaussianPulse.eventual_scale` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Construction.Main`](../BoltzmannBlowup/Fluid/GaussianPulse/Construction/Main.lean) | One sequence for the literal Gaussian construction | `Fluid.GaussianPulse.selection` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Continuation.Families`](../BoltzmannBlowup/Fluid/GaussianPulse/Continuation/Families.lean) | Simultaneous selection with the exact Gaussian data | `Fluid.GaussianPulse.Selection.conclusion` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Continuation.Extension`](../BoltzmannBlowup/Fluid/GaussianPulse/Continuation/Extension.lean) | Continuation of the chosen Gaussian families | `Fluid.GaussianPulse.ChosenFamilies.extend` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Continuation.Witnesses`](../BoltzmannBlowup/Fluid/GaussianPulse/Continuation/Witnesses.lean) | The three global families on one subsequence | `Fluid.GaussianPulse.GlobalWitnesses.parameters_limit` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Continuation.Main`](../BoltzmannBlowup/Fluid/GaussianPulse/Continuation/Main.lean) | A common global selection for the Gaussian construction | `Fluid.GaussianPulse.GlobalConclusion.fluid` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Construction.Plane`](../BoltzmannBlowup/Fluid/GaussianPulse/Construction/Plane.lean) | The Fourier formula on the selected gases | `Fluid.GaussianPulse.construction_of_approximation` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Formula`](../BoltzmannBlowup/Fluid/GaussianPulse/Formula.lean) | The printed series in physical coordinates | `Fluid.GaussianPulse.series_formula` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Main`](../BoltzmannBlowup/Fluid/GaussianPulse/Main.lean) | Prescribing the fluid profile with the Gaussian pulse | `Fluid.GaussianPulse.global_application` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Construction.Entropy`](../BoltzmannBlowup/Fluid/GaussianPulse/Construction/Entropy.lean) | Small entropy on the same sequence | `Fluid.GaussianPulse.ExactConstruction.small_entropy` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Trace.Flight`](../BoltzmannBlowup/Fluid/GaussianPulse/Trace/Flight.lean) | From the mild equation and selected initial data to central bounds | `Fluid.GaussianPulse.Trace.compare_initial` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Trace.Basic`](../BoltzmannBlowup/Fluid/GaussianPulse/Trace/Basic.lean) | Velocity moments of a Gaussian pulse at the spatial origin | `Fluid.GaussianPulse.Trace.ratio_shift` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Trace.Kernel`](../BoltzmannBlowup/Fluid/GaussianPulse/Trace/Kernel.lean) | Two scales in the central velocity kernel | `Fluid.GaussianPulse.Trace.center_far` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Trace.Lower`](../BoltzmannBlowup/Fluid/GaussianPulse/Trace/Lower.lean) | Lower estimates for the two flight regimes | `Fluid.GaussianPulse.Trace.center_long` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Trace.Sample`](../BoltzmannBlowup/Fluid/GaussianPulse/Trace/Sample.lean) | Central moment of a single normalized shell | `Fluid.GaussianPulse.Trace.integral_sample` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Trace.Bounds`](../BoltzmannBlowup/Fluid/GaussianPulse/Trace/Bounds.lean) | Integration of the Gaussian shell comparisons | `Fluid.GaussianPulse.Trace.scaled_lower` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Trace.Envelope`](../BoltzmannBlowup/Fluid/GaussianPulse/Trace/Envelope.lean) | A two-window envelope for the physical shell moments | `Fluid.GaussianPulse.Trace.envelope` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Trace.Sum`](../BoltzmannBlowup/Fluid/GaussianPulse/Trace/Sum.lean) | Summing the physical Gaussian moment series | `Fluid.GaussianPulse.Trace.finite` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Trace.Terminal`](../BoltzmannBlowup/Fluid/GaussianPulse/Trace/Terminal.lean) | Extended velocity integrals at the Gaussian focus | `Fluid.GaussianPulse.Trace.infinite` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Trace.Continuous`](../BoltzmannBlowup/Fluid/GaussianPulse/Trace/Continuous.lean) | The finite side of the Gaussian central moment threshold | `Fluid.GaussianPulse.Trace.continuous_limit` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Trace.Window`](../BoltzmannBlowup/Fluid/GaussianPulse/Trace/Window.lean) | Shell containing a prescribed time scale | `Fluid.GaussianPulse.Trace.Window.lower` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Trace.Count`](../BoltzmannBlowup/Fluid/GaussianPulse/Trace/Count.lean) | How many shells remain active? | `Fluid.GaussianPulse.Trace.Window.between` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Trace.LogSum`](../BoltzmannBlowup/Fluid/GaussianPulse/Trace/LogSum.lean) | Geometric summation at a critical order | `Fluid.GaussianPulse.Trace.lower_count` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Trace.Critical`](../BoltzmannBlowup/Fluid/GaussianPulse/Trace/Critical.lean) | The two logarithmic Gaussian moment laws | `Fluid.GaussianPulse.Trace.logarithms` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Trace.Geometric`](../BoltzmannBlowup/Fluid/GaussianPulse/Trace/Geometric.lean) | The power law in an active Gaussian-pulse window | `Fluid.GaussianPulse.Trace.law_of_scaled` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Trace.Power`](../BoltzmannBlowup/Fluid/GaussianPulse/Trace/Power.lean) | Sharp power laws for the noncritical Gaussian velocity moments | `Fluid.GaussianPulse.Trace.power_law` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Trace.Orders`](../BoltzmannBlowup/Fluid/GaussianPulse/Trace/Orders.lean) | Complete time law of the central moments | `Fluid.GaussianPulse.Trace.low_orders` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Trace.Comparison`](../BoltzmannBlowup/Fluid/GaussianPulse/Trace/Comparison.lean) | Velocity moments of a perturbed Gaussian pulse | `Fluid.GaussianPulse.Trace.Comparison.linked` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Trace.Dominance`](../BoltzmannBlowup/Fluid/GaussianPulse/Trace/Dominance.lean) | Domination by the terminal Gaussian velocity slice | `Fluid.GaussianPulse.Trace.dominated` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Trace.Integral`](../BoltzmannBlowup/Fluid/GaussianPulse/Trace/Integral.lean) | Integrated comparisons for the nonlinear Gaussian moments | `Fluid.GaussianPulse.Trace.Linked.infinite` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Trace.Transfer`](../BoltzmannBlowup/Fluid/GaussianPulse/Trace/Transfer.lean) | Sharp rates for the nonlinear Gaussian perturbation | `Fluid.GaussianPulse.Trace.Comparison.all_lower` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Trace.Rates`](../BoltzmannBlowup/Fluid/GaussianPulse/Trace/Rates.lean) | Rates and terminal thresholds for an actual Gaussian perturbation | `Fluid.GaussianPulse.Trace.Rates.density` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Trace.Reflection`](../BoltzmannBlowup/Fluid/GaussianPulse/Trace/Reflection.lean) | The outgoing side of the Gaussian focus | `Fluid.GaussianPulse.Trace.free_after` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Trace.Both`](../BoltzmannBlowup/Fluid/GaussianPulse/Trace/Both.lean) | Combining the two sides of the Gaussian focus | `Fluid.GaussianPulse.Trace.log_both` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Trace.Across`](../BoltzmannBlowup/Fluid/GaussianPulse/Trace/Across.lean) | Moment laws on a punctured neighbourhood | `Fluid.GaussianPulse.Trace.across` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Trace.Loss`](../BoltzmannBlowup/Fluid/GaussianPulse/Trace/Loss.lean) | Sharp derivative and time increment at zero velocity | `Fluid.GaussianPulse.Trace.Rates.cusp` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Trace.Selected`](../BoltzmannBlowup/Fluid/GaussianPulse/Trace/Selected.lean) | Matching the actual Gaussian choices to their time laws | `Fluid.GaussianPulse.Trace.selected` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Trace.Continuation`](../BoltzmannBlowup/Fluid/GaussianPulse/Trace/Continuation.lean) | Central moment laws on the mild continuation | `Fluid.GaussianPulse.Trace.selected_after` |
| [`BoltzmannBlowup.Fluid.GaussianPulse.Trace.Main`](../BoltzmannBlowup/Fluid/GaussianPulse/Trace/Main.lean) | Central moment laws for the Gaussian construction | `Fluid.GaussianPulse.ChosenFamilies.moment_across` |

<a id="fluid-gain"></a>

## §4 · Gain and mass

The collision plane estimates, integration along the relative flight and spatial decay give (4.1)–(4.3).

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Fluid.Gain.Integral`](../BoltzmannBlowup/Fluid/Gain/Integral.lean) | Absolute estimates for the gain and density | `Fluid.Gain.IntegralBound.comp` |
| [`BoltzmannBlowup.Fluid.Gain.Bounds`](../BoltzmannBlowup/Fluid/Gain/Bounds.lean) | The gain in the two speed orderings | `Fluid.Gain.Bound.of_ordered` |
| [`BoltzmannBlowup.Fluid.Gain.Geometry`](../BoltzmannBlowup/Fluid/Gain/Geometry.lean) | Geometry of the ordered gain | `Fluid.Gain.ordered_geometry` |
| [`BoltzmannBlowup.Fluid.Gain.Scale`](../BoltzmannBlowup/Fluid/Gain/Scale.lean) | The velocity scale set by the flight time | `Fluid.Gain.flight_scale_inverse` |
| [`BoltzmannBlowup.Fluid.Gain.Time`](../BoltzmannBlowup/Fluid/Gain/Time.lean) | The integrable time singularity | `Fluid.Gain.integrableOn_timeWeight` |
| [`BoltzmannBlowup.Fluid.Gain.Frame`](../BoltzmannBlowup/Fluid/Gain/Frame.lean) | Orthogonal frames for the collision planes | `Fluid.Gain.plane_localisation` |
| [`BoltzmannBlowup.Fluid.Gain.Cone`](../BoltzmannBlowup/Fluid/Gain/Cone.lean) | From a hemisphere to a plane | `Fluid.Gain.hemisphere_integral` |
| [`BoltzmannBlowup.Fluid.Gain.Carleman`](../BoltzmannBlowup/Fluid/Gain/Carleman.lean) | The Carleman formula with the normalised angular measure | `Fluid.Gain.lintegral_carleman` |
| [`BoltzmannBlowup.Fluid.Gain.Radial`](../BoltzmannBlowup/Fluid/Gain/Radial.lean) | Radial integration of inverse powers | `Fluid.Gain.outer_power_bound` |
| [`BoltzmannBlowup.Fluid.Gain.Profiles`](../BoltzmannBlowup/Fluid/Gain/Profiles.lean) | Spatial decay and the broad weight | `Fluid.Gain.broad_flight` |
| [`BoltzmannBlowup.Fluid.Gain.Localisation`](../BoltzmannBlowup/Fluid/Gain/Localisation.lean) | The localised plane bound | `Fluid.Gain.ordered_localised` |
| [`BoltzmannBlowup.Fluid.Gain.Mass`](../BoltzmannBlowup/Fluid/Gain/Mass.lean) | The mass of the narrow component | `Fluid.Gain.narrow_mass` |
| [`BoltzmannBlowup.Fluid.Gain.Convolution`](../BoltzmannBlowup/Fluid/Gain/Convolution.lean) | Polynomial convolution estimates | `Fluid.Gain.polynomial_convolution` |
| [`BoltzmannBlowup.Fluid.Gain.Polynomial`](../BoltzmannBlowup/Fluid/Gain/Polynomial.lean) | Polynomial gain estimates | `Fluid.Gain.polynomial_gain_zero` |
| [`BoltzmannBlowup.Fluid.Gain.Slow`](../BoltzmannBlowup/Fluid/Gain/Slow.lean) | A narrow slower partner | `Fluid.Gain.ordered_polynomial_envelope` |
| [`BoltzmannBlowup.Fluid.Gain.Plane`](../BoltzmannBlowup/Fluid/Gain/Plane.lean) | A faster narrow input | `Fluid.Gain.ordered_plane_weight` |
| [`BoltzmannBlowup.Fluid.Gain.Spatial`](../BoltzmannBlowup/Fluid/Gain/Spatial.lean) | Extracting the spatial weight from a collision | `Fluid.Gain.mixed_product` |
| [`BoltzmannBlowup.Fluid.Gain.Mixed`](../BoltzmannBlowup/Fluid/Gain/Mixed.lean) | Combining the two mechanisms for the gain | `Fluid.Gain.mixed_gain` |
| [`BoltzmannBlowup.Fluid.Gain.Estimates`](../BoltzmannBlowup/Fluid/Gain/Estimates.lean) | The four gain estimates | `Fluid.Gain.gain_short` |
| [`BoltzmannBlowup.Fluid.Gain.Weights`](../BoltzmannBlowup/Fluid/Gain/Weights.lean) | Velocity masses of the weights in the iteration | `Fluid.Gain.mass_derivative` |
| [`BoltzmannBlowup.Fluid.Gain.Short`](../BoltzmannBlowup/Fluid/Gain/Short.lean) | Shorter time intervals and two velocity moments | `Fluid.Gain.short_moment` |

<a id="fluid-mild"></a>

## §5 · Existence, stability and truncations

The weighted contraction is valid through the focus. The gas is the sum of the background, an attenuated pulse and the remainder in (5.2).

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Fluid.Mild.Basic`](../BoltzmannBlowup/Fluid/Mild/Basic.lean) | The mild solution and its decomposition | `Fluid.Mild.Perturbation` |
| [`BoltzmannBlowup.Fluid.Mild.Primitive`](../BoltzmannBlowup/Fluid/Mild/Primitive.lean) | Characteristic integrals through a single exceptional time | `Fluid.Mild.recover_integral` |
| [`BoltzmannBlowup.Fluid.Mild.Clock`](../BoltzmannBlowup/Fluid/Mild/Clock.lean) | Exponential weight for the characteristic iteration | `Fluid.Mild.clock_estimate` |
| [`BoltzmannBlowup.Fluid.Mild.Transport`](../BoltzmannBlowup/Fluid/Mild/Transport.lean) | Continuity and evaluation on free trajectories | `Fluid.Mild.Source.integral_flow` |
| [`BoltzmannBlowup.Fluid.Mild.Volterra`](../BoltzmannBlowup/Fluid/Mild/Volterra.lean) | Weighted Gronwall estimate along characteristics | `Fluid.Mild.volterra_bound` |
| [`BoltzmannBlowup.Fluid.Mild.Kernel`](../BoltzmannBlowup/Fluid/Mild/Kernel.lean) | Collision estimates in a single velocity slice | `Fluid.Mild.KernelBounds.plus_sub` |
| [`BoltzmannBlowup.Fluid.Mild.Local`](../BoltzmannBlowup/Fluid/Mild/Local.lean) | Local domination of the density and gain | `Fluid.Mild.LocalTail.gain` |
| [`BoltzmannBlowup.Fluid.Mild.Source`](../BoltzmannBlowup/Fluid/Mild/Source.lean) | Signed and positivity-preserving collision sources | `Fluid.Mild.KernelBounds.modified_lipschitz` |
| [`BoltzmannBlowup.Fluid.Mild.Contraction`](../BoltzmannBlowup/Fluid/Mild/Contraction.lean) | Contraction on the whole time slab | `Fluid.Mild.KernelBounds.response` |
| [`BoltzmannBlowup.Fluid.Mild.Stability`](../BoltzmannBlowup/Fluid/Mild/Stability.lean) | Stability and uniqueness in the transported envelope | `Fluid.Mild.uniqueness` |
| [`BoltzmannBlowup.Fluid.Mild.Iteration`](../BoltzmannBlowup/Fluid/Mild/Iteration.lean) | The fixed point for the perturbation | `Fluid.Mild.KernelBounds.iterate` |
| [`BoltzmannBlowup.Fluid.Mild.Flow`](../BoltzmannBlowup/Fluid/Mild/Flow.lean) | Transport equations before and after solving the fixed point | `Fluid.Mild.KernelBounds.auxiliary` |
| [`BoltzmannBlowup.Fluid.Mild.Dependence`](../BoltzmannBlowup/Fluid/Mild/Dependence.lean) | Continuous dependence in the transported norm | `Fluid.Mild.truncations_converge` |
| [`BoltzmannBlowup.Fluid.Mild.Factor`](../BoltzmannBlowup/Fluid/Mild/Factor.lean) | The integrating factor for the damped equations | `Fluid.Mild.pulse_mul_factor` |
| [`BoltzmannBlowup.Fluid.Mild.Damped`](../BoltzmannBlowup/Fluid/Mild/Damped.lean) | Duhamel's formula for damped transport | `Fluid.Mild.Damped.control` |
| [`BoltzmannBlowup.Fluid.Mild.Positive`](../BoltzmannBlowup/Fluid/Mild/Positive.lean) | Positivity and the nonlinear equation | `Fluid.Mild.KernelBounds.solve` |
| [`BoltzmannBlowup.Fluid.Mild.Split`](../BoltzmannBlowup/Fluid/Mild/Split.lean) | The attenuated pulse and signed remainder equation | `Fluid.Mild.Damped.mild` |
| [`BoltzmannBlowup.Fluid.Mild.Comparison`](../BoltzmannBlowup/Fluid/Mild/Comparison.lean) | Improving the weight in an integral equation | `Fluid.Mild.improve` |
| [`BoltzmannBlowup.Fluid.Mild.Pair`](../BoltzmannBlowup/Fluid/Mild/Pair.lean) | Estimates for the two forcing terms in the remainder | `Fluid.Mild.PairBounds.signed_le` |
| [`BoltzmannBlowup.Fluid.Mild.Upgrade`](../BoltzmannBlowup/Fluid/Mild/Upgrade.lean) | Simultaneous improvement for the difference and the remainder | `Fluid.Mild.Initial.control` |
| [`BoltzmannBlowup.Fluid.Mild.Spatial`](../BoltzmannBlowup/Fluid/Mild/Spatial.lean) | The spatial remainder bound | `Fluid.Mild.spatial_estimates` |
| [`BoltzmannBlowup.Fluid.Mild.Existence`](../BoltzmannBlowup/Fluid/Mild/Existence.lean) | Mild perturbation theorem | `Fluid.Mild.perturb` |
| [`BoltzmannBlowup.Fluid.Mild.Faster`](../BoltzmannBlowup/Fluid/Mild/Faster.lean) | Propagation of a stronger weight on the faster input | `Fluid.Mild.polynomial_propagation` |
| [`BoltzmannBlowup.Fluid.Mild.Short`](../BoltzmannBlowup/Fluid/Mild/Short.lean) | Short-time weights and velocity moments | `Fluid.Mild.short_moment_control` |
| [`BoltzmannBlowup.Fluid.Mild.Moments`](../BoltzmannBlowup/Fluid/Mild/Moments.lean) | Compact pre-focusing estimates | `Fluid.Mild.perturb_short` |
| [`BoltzmannBlowup.Fluid.Mild.Projection`](../BoltzmannBlowup/Fluid/Mild/Projection.lean) | Projecting a line onto its velocity | `Fluid.Mild.spatial_flight_integral` |
| [`BoltzmannBlowup.Fluid.Mild.NarrowFlight`](../BoltzmannBlowup/Fluid/Mild/NarrowFlight.lean) | Narrow density along a fast characteristic | `Fluid.Mild.narrow_flight_integral` |
| [`BoltzmannBlowup.Fluid.Mild.Attenuation`](../BoltzmannBlowup/Fluid/Mild/Attenuation.lean) | Attenuation of fast particles | `Fluid.Mild.attenuation` |
| [`BoltzmannBlowup.Fluid.Mild.Truncations`](../BoltzmannBlowup/Fluid/Mild/Truncations.lean) | Truncated data and polynomial propagation | `Fluid.Mild.perturb_truncations` |
| [`BoltzmannBlowup.Fluid.Mild.SharpFlight`](../BoltzmannBlowup/Fluid/Mild/SharpFlight.lean) | Inverse-speed decay of the attenuated mass along a flight | `Fluid.Mild.pulse_flight` |

<a id="fluid-classical"></a>

## §5 · Regularity and differentiation

Motion parameters, ordinary phase derivatives and local compactness give smooth phase slices on every earlier interval.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Fluid.Classical.Basic`](../BoltzmannBlowup/Fluid/Classical/Basic.lean) | Higher regularity of the focused solution | `Fluid.Classical.PerturbationRegularity` |
| [`BoltzmannBlowup.Fluid.Classical.Taylor`](../BoltzmannBlowup/Fluid/Classical/Taylor.lean) | Passing a uniform quadratic Taylor estimate to the limit | `Fluid.Classical.finite_jet` |
| [`BoltzmannBlowup.Fluid.Classical.Limit`](../BoltzmannBlowup/Fluid/Classical/Limit.lean) | Differentiating pointwise limits on a time interval | `Fluid.Classical.partial_limit` |
| [`BoltzmannBlowup.Fluid.Classical.Integral`](../BoltzmannBlowup/Fluid/Classical/Integral.lean) | Dominated differentiation to all orders | `Fluid.Classical.Dominated.bound` |
| [`BoltzmannBlowup.Fluid.Classical.Calculus`](../BoltzmannBlowup/Fluid/Classical/Calculus.lean) | Elementary calculus of the differentiated collision products | `Fluid.Classical.chain_bound` |
| [`BoltzmannBlowup.Fluid.Classical.Pair`](../BoltzmannBlowup/Fluid/Classical/Pair.lean) | Incoming and outgoing pairs for the differentiated collisions | `Fluid.Classical.inverse_product` |
| [`BoltzmannBlowup.Fluid.Classical.Similarity`](../BoltzmannBlowup/Fluid/Classical/Similarity.lean) | Similarity covariance of the collision operator | `Fluid.Classical.pair_similarity` |
| [`BoltzmannBlowup.Fluid.Classical.Frame`](../BoltzmannBlowup/Fluid/Classical/Frame.lean) | The finite transformations behind the commuting derivatives | `Fluid.Classical.View.pull_Q` |
| [`BoltzmannBlowup.Fluid.Classical.Reflection`](../BoltzmannBlowup/Fluid/Classical/Reflection.lean) | A smooth local family of similarities | `Fluid.Classical.Chart.matrix_smooth` |
| [`BoltzmannBlowup.Fluid.Classical.Matrix`](../BoltzmannBlowup/Fluid/Classical/Matrix.lean) | Chart identities on the unit sphere | `Fluid.Classical.Chart.matrix_zero` |
| [`BoltzmannBlowup.Fluid.Classical.Slab`](../BoltzmannBlowup/Fluid/Classical/Slab.lean) | Elementary operations on rapid families | `Fluid.Classical.Slab.sub` |
| [`BoltzmannBlowup.Fluid.Classical.Rapid`](../BoltzmannBlowup/Fluid/Classical/Rapid.lean) | Rapidly decreasing pullbacks | `Fluid.Classical.Slab.pull_decay` |
| [`BoltzmannBlowup.Fluid.Classical.Terms`](../BoltzmannBlowup/Fluid/Classical/Terms.lean) | Differentiation of the collision integrals | `Fluid.Classical.Slab.average_bound` |
| [`BoltzmannBlowup.Fluid.Classical.Collision`](../BoltzmannBlowup/Fluid/Classical/Collision.lean) | Rapid decay after applying the collision operator | `Fluid.Classical.Slab.collision` |
| [`BoltzmannBlowup.Fluid.Classical.Primitive`](../BoltzmannBlowup/Fluid/Classical/Primitive.lean) | Primitive of a rapid family | `Fluid.Classical.Slab.time_primitive` |
| [`BoltzmannBlowup.Fluid.Classical.Transport`](../BoltzmannBlowup/Fluid/Classical/Transport.lean) | Free shears and commuting transformations | `Fluid.Classical.moving_advance` |
| [`BoltzmannBlowup.Fluid.Classical.Duhamel`](../BoltzmannBlowup/Fluid/Classical/Duhamel.lean) | Two derivative estimates for the Duhamel integral | `Fluid.Classical.ordinary_bound` |
| [`BoltzmannBlowup.Fluid.Classical.Scheme`](../BoltzmannBlowup/Fluid/Classical/Scheme.lean) | Smooth Picard approximation with a scalar damping factor | `Fluid.Classical.update_solution` |
| [`BoltzmannBlowup.Fluid.Classical.Error`](../BoltzmannBlowup/Fluid/Classical/Error.lean) | Error control for the scalar-damped iteration | `Fluid.Classical.error_step` |
| [`BoltzmannBlowup.Fluid.Classical.Picard`](../BoltzmannBlowup/Fluid/Classical/Picard.lean) | Construction of the smooth approximation scheme | `Fluid.Classical.scheme` |
| [`BoltzmannBlowup.Fluid.Classical.Kernel`](../BoltzmannBlowup/Fluid/Classical/Kernel.lean) | The stronger weight in the collision integral | `Fluid.Classical.Estimates.strong` |
| [`BoltzmannBlowup.Fluid.Classical.Zeroth`](../BoltzmannBlowup/Fluid/Classical/Zeroth.lean) | Uniform zeroth-order estimate in the stronger envelope | `Fluid.Classical.Scheme.strong` |
| [`BoltzmannBlowup.Fluid.Classical.Jet`](../BoltzmannBlowup/Fluid/Classical/Jet.lean) | A linear estimate at the highest differentiated order | `Fluid.Classical.Scheme.derivative_add` |
| [`BoltzmannBlowup.Fluid.Classical.Initial`](../BoltzmannBlowup/Fluid/Classical/Initial.lean) | Initial estimates in the commuting frame | `Fluid.Classical.Data.moving` |
| [`BoltzmannBlowup.Fluid.Classical.Moving`](../BoltzmannBlowup/Fluid/Classical/Moving.lean) | Propagation of all commuting derivatives | `Fluid.Classical.Scheme.moving_bound_all` |
| [`BoltzmannBlowup.Fluid.Classical.Coordinates`](../BoltzmannBlowup/Fluid/Classical/Coordinates.lean) | Similarity coordinates for an exterior point | `Fluid.Classical.Chart.exact_shift` |
| [`BoltzmannBlowup.Fluid.Classical.Scaling`](../BoltzmannBlowup/Fluid/Classical/Scaling.lean) | Uniform bounds for the chart parameters | `Fluid.Classical.Chart.uniform` |
| [`BoltzmannBlowup.Fluid.Classical.Exterior`](../BoltzmannBlowup/Fluid/Classical/Exterior.lean) | Ordinary phase derivatives outside the focusing cone | `Fluid.Classical.Scheme.exterior` |
| [`BoltzmannBlowup.Fluid.Classical.Geometry`](../BoltzmannBlowup/Fluid/Classical/Geometry.lean) | Backward flights in the inner cone | `Fluid.Classical.local_velocity` |
| [`BoltzmannBlowup.Fluid.Classical.OrdinaryStep`](../BoltzmannBlowup/Fluid/Classical/OrdinaryStep.lean) | Ordinary phase derivatives on the inner cone | `Fluid.Classical.Scheme.inside_step` |
| [`BoltzmannBlowup.Fluid.Classical.Ordinary`](../BoltzmannBlowup/Fluid/Classical/Ordinary.lean) | Uniform bounds for all phase derivatives | `Fluid.Classical.Scheme.ordinary_all` |
| [`BoltzmannBlowup.Fluid.Classical.Compactness`](../BoltzmannBlowup/Fluid/Classical/Compactness.lean) | Convergence of every phase derivative | `Fluid.Classical.Scheme.regular` |
| [`BoltzmannBlowup.Fluid.Classical.Phase`](../BoltzmannBlowup/Fluid/Classical/Phase.lean) | Regularity before the focus and local velocity moments | `Fluid.Classical.PhaseRegular.moments` |
| [`BoltzmannBlowup.Fluid.Classical.Joint`](../BoltzmannBlowup/Fluid/Classical/Joint.lean) | Joint differentiability along the flow | `Fluid.Classical.PhaseRegular.joint` |
| [`BoltzmannBlowup.Fluid.Classical.Background`](../BoltzmannBlowup/Fluid/Classical/Background.lean) | Commuting derivative estimates for the regular datum | `Fluid.Classical.Rapid.joint` |
| [`BoltzmannBlowup.Fluid.Classical.Data`](../BoltzmannBlowup/Fluid/Classical/Data.lean) | Smooth truncated data for the compensated pulse | `Fluid.Classical.data` |
| [`BoltzmannBlowup.Fluid.Classical.Main`](../BoltzmannBlowup/Fluid/Classical/Main.lean) | Classical regularity of the focused solution | `Fluid.Classical.perturbationRegularity` |
| [`BoltzmannBlowup.Fluid.TruncatedJets.Scheme`](../BoltzmannBlowup/Fluid/TruncatedJets/Scheme.lean) | Preserving the precise initial data in the phase regularity argument | `Fluid.TruncatedJets.exact_scheme` |
| [`BoltzmannBlowup.Fluid.TruncatedJets.Polynomial`](../BoltzmannBlowup/Fluid/TruncatedJets/Polynomial.lean) | Polynomial Lipschitz estimates for the signed operator | `Fluid.TruncatedJets.polynomial_lip` |
| [`BoltzmannBlowup.Fluid.TruncatedJets.Weights`](../BoltzmannBlowup/Fluid/TruncatedJets/Weights.lean) | A cutoff in position with uniform flight and collision estimates | `Fluid.TruncatedJets.weight_lip` |
| [`BoltzmannBlowup.Fluid.TruncatedJets.Value`](../BoltzmannBlowup/Fluid/TruncatedJets/Value.lean) | All spatial moments for the difference of exact solutions | `Fluid.TruncatedJets.finite_value` |
| [`BoltzmannBlowup.Fluid.TruncatedJets.Growth`](../BoltzmannBlowup/Fluid/TruncatedJets/Growth.lean) | Closed-interval smoothness in the phase variables | `Fluid.TruncatedJets.finite_growth` |
| [`BoltzmannBlowup.Fluid.TruncatedJets.Interpolation`](../BoltzmannBlowup/Fluid/TruncatedJets/Interpolation.lean) | Polynomial interpolation for phase derivatives | `Fluid.TruncatedJets.Growth.sub_decay` |
| [`BoltzmannBlowup.Fluid.TruncatedJets.Phase`](../BoltzmannBlowup/Fluid/TruncatedJets/Phase.lean) | From phase jets to regularity along the physical flow | `Fluid.TruncatedJets.physical_jets` |
| [`BoltzmannBlowup.Fluid.TruncatedJets.Finite`](../BoltzmannBlowup/Fluid/TruncatedJets/Finite.lean) | Arbitrary phase weights and derivatives of the exact finite cuts | `Fluid.TruncatedJets.finite` |
| [`BoltzmannBlowup.Fluid.TruncatedJets.Families`](../BoltzmannBlowup/Fluid/TruncatedJets/Families.lean) | Uniform control for the exact upper truncations | `Fluid.TruncatedJets.Family.strong` |
| [`BoltzmannBlowup.Fluid.TruncatedJets.Moving`](../BoltzmannBlowup/Fluid/TruncatedJets/Moving.lean) | Common estimates in a moving frame | `Fluid.TruncatedJets.Family.exterior` |
| [`BoltzmannBlowup.Fluid.TruncatedJets.Ordinary`](../BoltzmannBlowup/Fluid/TruncatedJets/Ordinary.lean) | Uniform ordinary derivatives of the exact truncations | `Fluid.TruncatedJets.Uniform.moments` |
| [`BoltzmannBlowup.Fluid.TruncatedJets.Stability`](../BoltzmannBlowup/Fluid/TruncatedJets/Stability.lean) | Continuous dependence in the stronger weight before the focus | `Fluid.TruncatedJets.Uniform.converges` |
| [`BoltzmannBlowup.Fluid.TruncatedJets.LocalWeight`](../BoltzmannBlowup/Fluid/TruncatedJets/LocalWeight.lean) | Variation of the stronger envelope on short phase segments | `Fluid.TruncatedJets.short_compare` |
| [`BoltzmannBlowup.Fluid.TruncatedJets.ShortStep`](../BoltzmannBlowup/Fluid/TruncatedJets/ShortStep.lean) | Interpolation with the stronger transported envelope | `Fluid.TruncatedJets.short_step` |
| [`BoltzmannBlowup.Fluid.TruncatedJets.Convergence`](../BoltzmannBlowup/Fluid/TruncatedJets/Convergence.lean) | Weighted convergence of every derivative of the true solutions | `Fluid.TruncatedJets.JetLimit.moments` |
| [`BoltzmannBlowup.Fluid.TruncatedJets.Main`](../BoltzmannBlowup/Fluid/TruncatedJets/Main.lean) | Differentiation and convergence for the exact truncated solutions | `Fluid.TruncatedJets.truncations` |

<a id="fluid-estimates"></a>

## §5 · Derivative estimates, moments and entropy

Spatial increments yield the two derivative bounds in (5.3). The weighted phase estimates give (5.5), a strong trace and the entropy identity up to the focus.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Fluid.Moments.Basic`](../BoltzmannBlowup/Fluid/Moments/Basic.lean) | Velocity moments and entropy through the focusing time | `Fluid.Moments.Spatial` |
| [`BoltzmannBlowup.Fluid.Moments.Algebra`](../BoltzmannBlowup/Fluid/Moments/Algebra.lean) | Weighted phase estimates | `Fluid.Moments.Bound.limit` |
| [`BoltzmannBlowup.Fluid.Moments.Fubini`](../BoltzmannBlowup/Fluid/Moments/Fubini.lean) | Integrating moment estimates | `Fluid.Moments.Bound.of_slices` |
| [`BoltzmannBlowup.Fluid.Moments.Measurable`](../BoltzmannBlowup/Fluid/Moments/Measurable.lean) | Measurability of the kinetic source | `Fluid.Moments.joint_extend` |
| [`BoltzmannBlowup.Fluid.Moments.Collision`](../BoltzmannBlowup/Fluid/Moments/Collision.lean) | Collision estimates for velocity moments | `Fluid.Moments.VBound.collide` |
| [`BoltzmannBlowup.Fluid.Moments.Difference`](../BoltzmannBlowup/Fluid/Moments/Difference.lean) | Global moment bounds for differences of collision sources | `Fluid.Moments.Bound.perturb` |
| [`BoltzmannBlowup.Fluid.Moments.Transport`](../BoltzmannBlowup/Fluid/Moments/Transport.lean) | Free transport and time integrals of moment bounds | `Fluid.Moments.signed_difference` |
| [`BoltzmannBlowup.Fluid.Perturb.Weight`](../BoltzmannBlowup/Fluid/Perturb/Weight.lean) | Velocity-dependent spatial increments | `Fluid.Perturb.weight_shift` |
| [`BoltzmannBlowup.Fluid.Perturb.Output`](../BoltzmannBlowup/Fluid/Perturb/Output.lean) | Spatial estimates for the perturbation and the attenuated packet | `Fluid.Perturb.Output` |
| [`BoltzmannBlowup.Fluid.Perturb.Increment`](../BoltzmannBlowup/Fluid/Perturb/Increment.lean) | Finite differences in the gain operator | `Fluid.Perturb.Increment.loss_bound` |
| [`BoltzmannBlowup.Fluid.Perturb.Initial`](../BoltzmannBlowup/Fluid/Perturb/Initial.lean) | Initial bounds for spatial differences | `Fluid.Perturb.initial_increment` |
| [`BoltzmannBlowup.Fluid.Perturb.Comparison`](../BoltzmannBlowup/Fluid/Perturb/Comparison.lean) | A Gronwall estimate with an initial threshold | `Fluid.Perturb.Comparison.bound` |
| [`BoltzmannBlowup.Fluid.Perturb.Kernel`](../BoltzmannBlowup/Fluid/Perturb/Kernel.lean) | Collision bounds for a displaced pair | `Fluid.Perturb.Kernel.mass` |
| [`BoltzmannBlowup.Fluid.Perturb.Displaced`](../BoltzmannBlowup/Fluid/Perturb/Displaced.lean) | Propagation of finite spatial increments | `Fluid.Perturb.solution_increments` |
| [`BoltzmannBlowup.Fluid.Perturb.Lipschitz`](../BoltzmannBlowup/Fluid/Perturb/Lipschitz.lean) | Spatial Lipschitz bounds for collision terms | `Fluid.Perturb.SpatialBound.terms` |
| [`BoltzmannBlowup.Fluid.Moments.Picard`](../BoltzmannBlowup/Fluid/Moments/Picard.lean) | Picard approximations for the perturbation | `Fluid.Moments.Comparison.step_le` |
| [`BoltzmannBlowup.Fluid.Moments.Convergence`](../BoltzmannBlowup/Fluid/Moments/Convergence.lean) | Convergence to the known perturbation | `Fluid.Moments.Comparison.converge` |
| [`BoltzmannBlowup.Fluid.Moments.Propagation`](../BoltzmannBlowup/Fluid/Moments/Propagation.lean) | Propagation of the perturbation moment | `Fluid.Moments.Comparison.estimate` |
| [`BoltzmannBlowup.Fluid.Moments.Background`](../BoltzmannBlowup/Fluid/Moments/Background.lean) | The regular gas and the homogeneous reference | `Fluid.Moments.comparison_exists` |
| [`BoltzmannBlowup.Fluid.Moments.Decay`](../BoltzmannBlowup/Fluid/Moments/Decay.lean) | Uniform integrability of the regular background | `Fluid.Moments.regular_dx` |
| [`BoltzmannBlowup.Fluid.Moments.Control`](../BoltzmannBlowup/Fluid/Moments/Control.lean) | Integrability of the signed collision source | `Fluid.Moments.Control.local_moment` |
| [`BoltzmannBlowup.Fluid.Moments.Flights`](../BoltzmannBlowup/Fluid/Moments/Flights.lean) | Integrable majorants in characteristic coordinates | `Fluid.Moments.Control.norm_continuous` |
| [`BoltzmannBlowup.Fluid.Moments.Strong`](../BoltzmannBlowup/Fluid/Moments/Strong.lean) | Strong trace in the weighted phase norm | `Fluid.Moments.Control.strong` |
| [`BoltzmannBlowup.Fluid.Moments.Logarithm`](../BoltzmannBlowup/Fluid/Moments/Logarithm.lean) | Entropy density and its derivative | `Fluid.Moments.entropyTerm_deriv` |
| [`BoltzmannBlowup.Fluid.Moments.Continuity`](../BoltzmannBlowup/Fluid/Moments/Continuity.lean) | Continuity of relative entropy | `Fluid.Moments.Control.entropy_continuous` |
| [`BoltzmannBlowup.Fluid.Moments.Initial`](../BoltzmannBlowup/Fluid/Moments/Initial.lean) | Initial moment and entropy cost of the pulse | `Fluid.Moments.gap_small` |
| [`BoltzmannBlowup.Fluid.Moments.Exchange`](../BoltzmannBlowup/Fluid/Moments/Exchange.lean) | Joint exchange of the incoming and outgoing pairs | `Fluid.Moments.pair_exchange` |
| [`BoltzmannBlowup.Fluid.Moments.Testing`](../BoltzmannBlowup/Fluid/Moments/Testing.lean) | Testing the collision operator by the relative logarithm | `Fluid.Moments.pairTest_integral` |
| [`BoltzmannBlowup.Fluid.Moments.Production`](../BoltzmannBlowup/Fluid/Moments/Production.lean) | Local entropy production | `Fluid.Moments.production_meas` |
| [`BoltzmannBlowup.Fluid.Moments.Dissipation`](../BoltzmannBlowup/Fluid/Moments/Dissipation.lean) | Space integration of the entropy dissipation | `Fluid.Moments.Control.production_ae` |
| [`BoltzmannBlowup.Fluid.Moments.Chain`](../BoltzmannBlowup/Fluid/Moments/Chain.lean) | Entropy chain rule on characteristics | `Fluid.Moments.Control.dissipation_int` |
| [`BoltzmannBlowup.Fluid.Moments.Identity`](../BoltzmannBlowup/Fluid/Moments/Identity.lean) | Entropy identity through the focusing time | `Fluid.Moments.perturbation_control` |
| [`BoltzmannBlowup.Fluid.Moments.Increments`](../BoltzmannBlowup/Fluid/Moments/Increments.lean) | Spatial finite differences in weighted phase space | `Fluid.Moments.Bound.of_increments` |
| [`BoltzmannBlowup.Fluid.Moments.Spatial`](../BoltzmannBlowup/Fluid/Moments/Spatial.lean) | Mass bounds for the spatial differences | `Fluid.Moments.increment_mass` |
| [`BoltzmannBlowup.Fluid.Moments.Displacement`](../BoltzmannBlowup/Fluid/Moments/Displacement.lean) | The equation for spatial differences | `Fluid.Moments.Control.increment_bound` |
| [`BoltzmannBlowup.Fluid.Moments.Gronwall`](../BoltzmannBlowup/Fluid/Moments/Gronwall.lean) | Gronwall estimate for the finite differences | `Fluid.Moments.Control.dx_bound` |
| [`BoltzmannBlowup.Fluid.Moments.Action`](../BoltzmannBlowup/Fluid/Moments/Action.lean) | Spatial differences of the attenuation factor | `Fluid.Moments.Control.attenuation_bound` |
| [`BoltzmannBlowup.Fluid.Moments.Pulse`](../BoltzmannBlowup/Fluid/Moments/Pulse.lean) | Global first moments of the attenuated pulse | `Fluid.Moments.Control.pulse_dx` |
| [`BoltzmannBlowup.Fluid.Moments.Results`](../BoltzmannBlowup/Fluid/Moments/Results.lean) | Integrated bounds and entropy for the perturbed gas | `Fluid.Moments.perturbation` |
| [`BoltzmannBlowup.Fluid.Perturb.Action`](../BoltzmannBlowup/Fluid/Perturb/Action.lean) | Spatial differentiation of the flight integral | `Fluid.Perturb.action_derivative` |
| [`BoltzmannBlowup.Fluid.Perturb.Absorption`](../BoltzmannBlowup/Fluid/Perturb/Absorption.lean) | The absorption multiplier along fast flights | `Fluid.Perturb.pulse_dx` |
| [`BoltzmannBlowup.Fluid.Perturb.Pulse`](../BoltzmannBlowup/Fluid/Perturb/Pulse.lean) | Gradient estimates for the attenuated pulse | `Fluid.Perturb.pulse_estimates` |
| [`BoltzmannBlowup.Fluid.Perturb.Remainder`](../BoltzmannBlowup/Fluid/Perturb/Remainder.lean) | The derivative of the remainder has a pure velocity tail | `Fluid.Perturb.RemainderData.lipschitz` |
| [`BoltzmannBlowup.Fluid.Perturb.Main`](../BoltzmannBlowup/Fluid/Perturb/Main.lean) | Spatial estimates up to the focus | `Fluid.Perturb.output` |
| [`BoltzmannBlowup.Fluid.UniformPerturb.Basic`](../BoltzmannBlowup/Fluid/UniformPerturb/Basic.lean) | A common constant for the first spatial derivatives | `Fluid.UniformPerturb.Bounds.output` |
| [`BoltzmannBlowup.Fluid.UniformMoment.Basic`](../BoltzmannBlowup/Fluid/UniformMoment/Basic.lean) | Common constants for the weighted moments of the perturbation | `Fluid.UniformMoment.Bounds.sum` |
| [`BoltzmannBlowup.Fluid.UniformMoment.Control`](../BoltzmannBlowup/Fluid/UniformMoment/Control.lean) | Uniform propagation of the background-relative moment | `Fluid.UniformMoment.control` |
| [`BoltzmannBlowup.Fluid.UniformMoment.Rate`](../BoltzmannBlowup/Fluid/UniformMoment/Rate.lean) | Spatial increments of the signed collision term | `Fluid.UniformMoment.rate` |
| [`BoltzmannBlowup.Fluid.UniformMoment.First`](../BoltzmannBlowup/Fluid/UniformMoment/First.lean) | Common derivative moments of the gas and the attenuated pulse | `Fluid.UniformMoment.attenuated` |
| [`BoltzmannBlowup.Fluid.UniformMoment.Continuous`](../BoltzmannBlowup/Fluid/UniformMoment/Continuous.lean) | Continuity of the absolute derivative density | `Fluid.UniformMoment.measurable_supremum` |
| [`BoltzmannBlowup.Fluid.UniformMoment.Density`](../BoltzmannBlowup/Fluid/UniformMoment/Density.lean) | Integrated spatial supremum of the derivative density | `Fluid.UniformMoment.density` |
| [`BoltzmannBlowup.Fluid.UniformMoment.Infinity`](../BoltzmannBlowup/Fluid/UniformMoment/Infinity.lean) | Identification with the spatial L∞ norm | `Fluid.UniformMoment.Density.integrated_norm` |
| [`BoltzmannBlowup.Fluid.UniformMoment.Estimates`](../BoltzmannBlowup/Fluid/UniformMoment/Estimates.lean) | Family-wide integrated estimates from uniform first derivatives | `Fluid.UniformMoment.uniform_from_bounds` |
| [`BoltzmannBlowup.Fluid.UniformPerturb.Increments`](../BoltzmannBlowup/Fluid/UniformPerturb/Increments.lean) | Spatial increments for a complete family of solutions | `Fluid.UniformPerturb.Family.increments` |
| [`BoltzmannBlowup.Fluid.UniformPerturb.Terms`](../BoltzmannBlowup/Fluid/UniformPerturb/Terms.lean) | Velocity integrals of spatial increments | `Fluid.UniformPerturb.Family.remainder` |
| [`BoltzmannBlowup.Fluid.UniformPerturb.Action`](../BoltzmannBlowup/Fluid/UniformPerturb/Action.lean) | The gradient of the absorption action along characteristics | `Fluid.UniformPerturb.Family.action_gradient` |
| [`BoltzmannBlowup.Fluid.UniformPerturb.Attenuation`](../BoltzmannBlowup/Fluid/UniformPerturb/Attenuation.lean) | Uniform attenuation of the incoming pulse | `Fluid.UniformPerturb.Family.absorption` |
| [`BoltzmannBlowup.Fluid.UniformPerturb.Pulses`](../BoltzmannBlowup/Fluid/UniformPerturb/Pulses.lean) | Derivative of a pulse with homogeneous absorption removed | `Fluid.UniformPerturb.pulse_gradients` |
| [`BoltzmannBlowup.Fluid.UniformPerturb.Remainder`](../BoltzmannBlowup/Fluid/UniformPerturb/Remainder.lean) | Uniform derivative bound for the remainder | `Fluid.UniformPerturb.Family.remainder_gradient` |
| [`BoltzmannBlowup.Fluid.UniformPerturb.Main`](../BoltzmannBlowup/Fluid/UniformPerturb/Main.lean) | Uniform pointwise perturbation estimates for the complete family | `Fluid.UniformPerturb.uniform` |
| [`BoltzmannBlowup.Fluid.UniformPerturb.Compact`](../BoltzmannBlowup/Fluid/UniformPerturb/Compact.lean) | Classical regularity of exact truncated solutions | `Fluid.UniformPerturb.Eligible.regularity` |
| [`BoltzmannBlowup.Fluid.UniformMoment.Pair`](../BoltzmannBlowup/Fluid/UniformMoment/Pair.lean) | Spatial differentiation of the signed source before the focus | `Fluid.UniformMoment.collision_smooth` |
| [`BoltzmannBlowup.Fluid.UniformMoment.Leibniz`](../BoltzmannBlowup/Fluid/UniformMoment/Leibniz.lean) | Spatial product rule for the collision operator | `Fluid.UniformMoment.dx_source` |
| [`BoltzmannBlowup.Fluid.UniformMoment.Polar`](../BoltzmannBlowup/Fluid/UniformMoment/Polar.lean) | An explicit phase estimate for one differentiated input | `Fluid.UniformMoment.polar` |
| [`BoltzmannBlowup.Fluid.UniformMoment.Source`](../BoltzmannBlowup/Fluid/UniformMoment/Source.lean) | The differentiated collision estimate in velocity moment norms | `Fluid.UniformMoment.differentiated_norm` |
| [`BoltzmannBlowup.Fluid.UniformMoment.Collision`](../BoltzmannBlowup/Fluid/UniformMoment/Collision.lean) | Uniform weighted estimates on the differentiated source | `Fluid.UniformMoment.Bounds.source_bound` |
| [`BoltzmannBlowup.Fluid.UniformMoment.Main`](../BoltzmannBlowup/Fluid/UniformMoment/Main.lean) | Uniform moment estimates for the full and truncated gases | `Fluid.UniformMoment.uniform` |
| [`BoltzmannBlowup.Fluid.UniformMoment.Spacetime`](../BoltzmannBlowup/Fluid/UniformMoment/Spacetime.lean) | Uniform space-time integral of the differentiated source | `Fluid.UniformMoment.uniform_source` |
| [`BoltzmannBlowup.Fluid.UniformPerturb.Plane`](../BoltzmannBlowup/Fluid/UniformPerturb/Plane.lean) | Isolated plane estimate with spatial decay | `Fluid.Gain.ordered_plane_spatial_weight` |
| [`BoltzmannBlowup.Fluid.UniformPerturb.Critical`](../BoltzmannBlowup/Fluid/UniformPerturb/Critical.lean) | Mass of the profiles for the derivative of the absorption action | `Fluid.UniformPerturb.Fast.localWeight_mass` |
| [`BoltzmannBlowup.Fluid.UniformPerturb.Rate`](../BoltzmannBlowup/Fluid/UniformPerturb/Rate.lean) | An integrable coefficient for the gain from two narrow inputs | `Fluid.UniformPerturb.Fast.rate_mass` |
| [`BoltzmannBlowup.Fluid.UniformPerturb.Shift`](../BoltzmannBlowup/Fluid/UniformPerturb/Shift.lean) | Stability of the refined derivative profiles under transport and translations | `Fluid.UniformPerturb.Fast.envelope_spatial` |
| [`BoltzmannBlowup.Fluid.UniformPerturb.NarrowGain`](../BoltzmannBlowup/Fluid/UniformPerturb/NarrowGain.lean) | Gain estimate for narrow inputs at two spatial positions | `Fluid.UniformPerturb.Fast.narrow_gain` |
| [`BoltzmannBlowup.Fluid.UniformPerturb.LocalGain`](../BoltzmannBlowup/Fluid/UniformPerturb/LocalGain.lean) | Localized gain for a spatial difference | `Fluid.UniformPerturb.Fast.both_gain` |
| [`BoltzmannBlowup.Fluid.UniformPerturb.Clock`](../BoltzmannBlowup/Fluid/UniformPerturb/Clock.lean) | Comparison with a velocity-dependent time coefficient | `Fluid.UniformPerturb.Fast.Relation.bound` |
| [`BoltzmannBlowup.Fluid.UniformPerturb.Initial`](../BoltzmannBlowup/Fluid/UniformPerturb/Initial.lean) | Spatially localized estimates on the prepared data | `Fluid.UniformPerturb.Fast.background_gradient` |
| [`BoltzmannBlowup.Fluid.UniformPerturb.Source`](../BoltzmannBlowup/Fluid/UniformPerturb/Source.lean) | Finite differences in the localized collision estimate | `Fluid.UniformPerturb.Fast.collision` |
| [`BoltzmannBlowup.Fluid.UniformPerturb.Localized`](../BoltzmannBlowup/Fluid/UniformPerturb/Localized.lean) | Spatially localized difference estimate on the closed interval | `Fluid.UniformPerturb.Fast.increments` |
| [`BoltzmannBlowup.Fluid.UniformPerturb.Fast`](../BoltzmannBlowup/Fluid/UniformPerturb/Fast.lean) | Decay of the action gradient for fast particles | `Fluid.UniformPerturb.Fast.solution_gradient` |

<a id="fluid-current"></a>

## §6 · Matching and loss of regularity

A square estimate for the moment of the differentiated error gives (1.3). The bounded-density case uses a quotient and the concentrating case admits a sharp velocity trace.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Fluid.Current.Output`](../BoltzmannBlowup/Fluid/Current/Output.lean) | The current and density comparison at the focus | `Fluid.Current.Comparison` |
| [`BoltzmannBlowup.Fluid.Current.Matching`](../BoltzmannBlowup/Fluid/Current/Matching.lean) | Transfer of the prescribed profile to the full current | `Fluid.Current.matching` |
| [`BoltzmannBlowup.Fluid.Current.Slice`](../BoltzmannBlowup/Fluid/Current/Slice.lean) | Smooth velocity moments from local bounds | `Fluid.Current.Slice.dominated` |
| [`BoltzmannBlowup.Fluid.Current.Moments`](../BoltzmannBlowup/Fluid/Current/Moments.lean) | Differentiating the current and density | `Fluid.Current.Slice.current_derivative` |
| [`BoltzmannBlowup.Fluid.Quotient.Local`](../BoltzmannBlowup/Fluid/Quotient/Local.lean) | Local norm estimates for the velocity quotient | `Fluid.Velocity.lp_column_x` |
| [`BoltzmannBlowup.Fluid.Quotient.Limits`](../BoltzmannBlowup/Fluid/Quotient/Limits.lean) | Convergence of the local velocity norms | `Fluid.Velocity.factor_limit` |
| [`BoltzmannBlowup.Fluid.Quotient.Product`](../BoltzmannBlowup/Fluid/Quotient/Product.lean) | Multiplying a bounded current by the density correction | `Fluid.Velocity.ScalarError.multiply` |
| [`BoltzmannBlowup.Fluid.Quotient.Inverse`](../BoltzmannBlowup/Fluid/Quotient/Inverse.lean) | The reciprocal of the rescaled density | `Fluid.Velocity.reciprocal_error` |
| [`BoltzmannBlowup.Fluid.Quotient.Rescaled`](../BoltzmannBlowup/Fluid/Quotient/Rescaled.lean) | The rescaled density on a fixed ball | `Fluid.Velocity.density_cost` |
| [`BoltzmannBlowup.Fluid.Quotient.Gradient`](../BoltzmannBlowup/Fluid/Quotient/Gradient.lean) | Strong convergence of the density gradient on rescaled balls | `Fluid.Velocity.density_gradient` |
| [`BoltzmannBlowup.Fluid.Quotient.Main`](../BoltzmannBlowup/Fluid/Quotient/Main.lean) | Matching of the intrinsic velocity | `Fluid.bulk_limit` |
| [`BoltzmannBlowup.Fluid.FocusTrace.Basic`](../BoltzmannBlowup/Fluid/FocusTrace/Basic.lean) | Velocity moments at the focusing point | `Fluid.FocusTrace.Law.transfer` |
| [`BoltzmannBlowup.Fluid.FocusTrace.Cells`](../BoltzmannBlowup/Fluid/FocusTrace/Cells.lean) | Single-shell moments at the centre | `Fluid.FocusTrace.pulse_infinite` |
| [`BoltzmannBlowup.Fluid.FocusTrace.Windows`](../BoltzmannBlowup/Fluid/FocusTrace/Windows.lean) | Last active scale at the origin | `Fluid.FocusTrace.pulse_integrable` |
| [`BoltzmannBlowup.Fluid.FocusTrace.Pulse`](../BoltzmannBlowup/Fluid/FocusTrace/Pulse.lean) | Two-sided time rates of the free moments | `Fluid.Pulse.exists_output_trace` |
| [`BoltzmannBlowup.Fluid.Current.Defect`](../BoltzmannBlowup/Fluid/Current/Defect.lean) | Derivative error after subtracting the incoming current | `Fluid.Current.defect_control` |
| [`BoltzmannBlowup.Fluid.Current.Packet`](../BoltzmannBlowup/Fluid/Current/Packet.lean) | Squared phase norm of the attenuated error profile | `Fluid.Current.packet_square` |
| [`BoltzmannBlowup.Fluid.Current.Squared`](../BoltzmannBlowup/Fluid/Current/Squared.lean) | A weighted square estimate for the differentiated defect | `Fluid.Current.defect_measurable` |
| [`BoltzmannBlowup.Fluid.Current.Pairing`](../BoltzmannBlowup/Fluid/Current/Pairing.lean) | Weighted velocity pairing for the current | `Fluid.Current.controlled_moment` |
| [`BoltzmannBlowup.Fluid.Current.Density`](../BoltzmannBlowup/Fluid/Current/Density.lean) | Gradient of the density error | `Fluid.Current.density_estimate` |
| [`BoltzmannBlowup.Fluid.Current.Velocity`](../BoltzmannBlowup/Fluid/Current/Velocity.lean) | The undifferentiated current | `Fluid.Current.current_six` |
| [`BoltzmannBlowup.Fluid.Current.Comparison`](../BoltzmannBlowup/Fluid/Current/Comparison.lean) | Profile matching and the density derivative estimate | `Fluid.Current.comparison` |
| [`BoltzmannBlowup.Fluid.FocusTrace.Transfer`](../BoltzmannBlowup/Fluid/FocusTrace/Transfer.lean) | The nonlinear perturbation preserves the moment rates | `Fluid.FocusTrace.result` |
| [`BoltzmannBlowup.Fluid.FocusTrace.Endpoint`](../BoltzmannBlowup/Fluid/FocusTrace/Endpoint.lean) | The isolated failure of velocity integrability at the trace | `Fluid.FocusTrace.Result.concentration_rates` |
| [`BoltzmannBlowup.Fluid.FocusTrace.Bounded`](../BoltzmannBlowup/Fluid/FocusTrace/Bounded.lean) | Continuous transport derivatives through the bounded-density focus | `Fluid.FocusTrace.through` |
| [`BoltzmannBlowup.Fluid.FocusTrace.Approach`](../BoltzmannBlowup/Fluid/FocusTrace/Approach.lean) | Joint divergence at the isolated singularity | `Fluid.FocusTrace.Observed.speed_diverges` |
| [`BoltzmannBlowup.Fluid.FocusTrace.Cusp`](../BoltzmannBlowup/Fluid/FocusTrace/Cusp.lean) | Time regularity at the central trace | `Fluid.FocusTrace.Result.loss_ratio` |
| [`BoltzmannBlowup.Fluid.FocusTrace.Velocity`](../BoltzmannBlowup/Fluid/FocusTrace/Velocity.lean) | The error after subtracting the density loss at every velocity | `Fluid.FocusTrace.partial_estimate` |
| [`BoltzmannBlowup.Fluid.FocusTrace.Profile`](../BoltzmannBlowup/Fluid/FocusTrace/Profile.lean) | Velocity profile of the singular time derivative | `Fluid.FocusTrace.Observed.uniform_loss` |
| [`BoltzmannBlowup.Fluid.FocusTrace.Shape`](../BoltzmannBlowup/Fluid/FocusTrace/Shape.lean) | The trace determines the shape of the time singularity | `Fluid.FocusTrace.LossProfile.increment` |
| [`BoltzmannBlowup.Fluid.FocusTrace.Main`](../BoltzmannBlowup/Fluid/FocusTrace/Main.lean) | The singularity on the actual tails used for the fluid construction | `Fluid.Pulse.Tracks.eventually_endpoint` |
| [`BoltzmannBlowup.Fluid.Current.Rescaled`](../BoltzmannBlowup/Fluid/Current/Rescaled.lean) | The cost of replacing the nonlinear current by the compensated pulse | `Fluid.Current.Output.rescaled` |
| [`BoltzmannBlowup.Fluid.Current.Incoming`](../BoltzmannBlowup/Fluid/Current/Incoming.lean) | Free slices with finite current norm, including each upper truncation | `Fluid.Current.Free.of_cut` |
| [`BoltzmannBlowup.Fluid.Current.Uniform`](../BoltzmannBlowup/Fluid/Current/Uniform.lean) | Uniform cost of the current and density errors | `Fluid.Current.estimates` |
| [`BoltzmannBlowup.Fluid.Current.Family`](../BoltzmannBlowup/Fluid/Current/Family.lean) | Simultaneous bounds for the current construction | `Fluid.Current.uniform` |
| [`BoltzmannBlowup.Fluid.Current.Truncations`](../BoltzmannBlowup/Fluid/Current/Truncations.lean) | Uniform comparison on all finite sums and their limit | `Fluid.Current.truncations` |

<a id="fluid-diagonal"></a>

## §6 · Simultaneous selection and mild uniqueness

The lower pulse cutoff is fixed before the temperature is varied. Parabolic scaling and a diagonal choice give the sequence in Theorem 1. The comparison for mild solutions uses a time-integrable bound on the density.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Fluid.Hydro.Scale`](../BoltzmannBlowup/Fluid/Hydro/Scale.lean) | Change of scales in the strong fluid equations | `Fluid.StrongFlow.extend` |
| [`BoltzmannBlowup.Fluid.Uniqueness.Gronwall`](../BoltzmannBlowup/Fluid/Uniqueness/Gronwall.lean) | Uniqueness from an integrable Gronwall coefficient | `Fluid.Uniqueness.gronwall_zero` |
| [`BoltzmannBlowup.Fluid.Uniqueness.Basic`](../BoltzmannBlowup/Fluid/Uniqueness/Basic.lean) | The broad uniqueness class of nonnegative mild solutions | `Fluid.Uniqueness.Admissible.difference` |
| [`BoltzmannBlowup.Fluid.Uniqueness.Trace`](../BoltzmannBlowup/Fluid/Uniqueness/Trace.lean) | From the strong trace to the uniqueness class | `Fluid.Uniqueness.of_perturbation` |
| [`BoltzmannBlowup.Fluid.Uniqueness.Collision`](../BoltzmannBlowup/Fluid/Uniqueness/Collision.lean) | Sharp order-zero collision difference estimate | `Fluid.Uniqueness.signed_difference` |
| [`BoltzmannBlowup.Fluid.Uniqueness.Transport`](../BoltzmannBlowup/Fluid/Uniqueness/Transport.lean) | Order-zero estimates on the transported difference | `Fluid.Uniqueness.transport_estimate` |
| [`BoltzmannBlowup.Fluid.Uniqueness.Main`](../BoltzmannBlowup/Fluid/Uniqueness/Main.lean) | Uniqueness through the focusing time | `Fluid.Uniqueness.perturbation_unique` |
| [`BoltzmannBlowup.Fluid.Hydro.Envelope`](../BoltzmannBlowup/Fluid/Hydro/Envelope.lean) | Square-integrable envelopes for fluid trajectories | `Fluid.HydroComponent.envelope` |
| [`BoltzmannBlowup.Fluid.Hydro.Space`](../BoltzmannBlowup/Fluid/Hydro/Space.lean) | Smooth fluid slices in the profile space | `Fluid.StrongFlow.solenoidal` |
| [`BoltzmannBlowup.Fluid.Hydro.Limit`](../BoltzmannBlowup/Fluid/Hydro/Limit.lean) | Continuity of trajectories on closed intervals | `Fluid.StrongFlow.path_continuous` |
| [`BoltzmannBlowup.Fluid.Hydro.Net`](../BoltzmannBlowup/Fluid/Hydro/Net.lean) | Finite nets of rescaled paths | `Fluid.StrongFlow.profile` |
| [`BoltzmannBlowup.Fluid.Conclusion.Rate`](../BoltzmannBlowup/Fluid/Conclusion/Rate.lean) | The two-sided growth rate of the unprojected current | `Fluid.Current.Output.matches` |
| [`BoltzmannBlowup.Fluid.Conclusion.Zero`](../BoltzmannBlowup/Fluid/Conclusion/Zero.lean) | Estimates at zero velocity | `Fluid.gainZero_increment` |
| [`BoltzmannBlowup.Fluid.Conclusion.Concentration`](../BoltzmannBlowup/Fluid/Conclusion/Concentration.lean) | Singularity in the concentrating case | `Fluid.concentrates` |
| [`BoltzmannBlowup.Fluid.Conclusion.Density`](../BoltzmannBlowup/Fluid/Conclusion/Density.lean) | A uniform integrable velocity bound in the bounded branch | `Fluid.density_continuous` |
| [`BoltzmannBlowup.Fluid.Conclusion.Gap`](../BoltzmannBlowup/Fluid/Conclusion/Gap.lean) | The free pulse density gap persists under collisions | `Fluid.Current.Output.gap` |
| [`BoltzmannBlowup.Fluid.Conclusion.Axis`](../BoltzmannBlowup/Fluid/Conclusion/Axis.lean) | Derivative tests along the first spatial axis | `Fluid.AxisUnbounded.third` |
| [`BoltzmannBlowup.Fluid.Conclusion.Window`](../BoltzmannBlowup/Fluid/Conclusion/Window.lean) | Accumulation of spatial differences on shrinking time windows | `Fluid.second_of_windows` |
| [`BoltzmannBlowup.Fluid.Conclusion.Curvature`](../BoltzmannBlowup/Fluid/Conclusion/Curvature.lean) | The quantitative second derivative at dyadic radii | `Fluid.rate_of_windows` |
| [`BoltzmannBlowup.Fluid.Conclusion.Loss`](../BoltzmannBlowup/Fluid/Conclusion/Loss.lean) | How loss transfers a density gap to the zero-velocity gas | `Fluid.spatial_breakdown` |
| [`BoltzmannBlowup.Fluid.Conclusion.Bounded`](../BoltzmannBlowup/Fluid/Conclusion/Bounded.lean) | The bounded-density alternative | `Fluid.bounded_density` |
| [`BoltzmannBlowup.Fluid.Conclusion.Peak`](../BoltzmannBlowup/Fluid/Conclusion/Peak.lean) | A divergent first moment of the spatial supremum | `Fluid.heavy_of_pulse` |
| [`BoltzmannBlowup.Fluid.Conclusion.Incoming`](../BoltzmannBlowup/Fluid/Conclusion/Incoming.lean) | A single incoming pulse for all the estimates | `Fluid.exists_incoming` |
| [`BoltzmannBlowup.Fluid.Conclusion.Parameter`](../BoltzmannBlowup/Fluid/Conclusion/Parameter.lean) | Selecting the endpoint density | `Fluid.select_parameter` |
| [`BoltzmannBlowup.Fluid.Conclusion.Equation`](../BoltzmannBlowup/Fluid/Conclusion/Equation.lean) | Classical equation and continuation across the focus | `Fluid.perturbed_continued` |
| [`BoltzmannBlowup.Fluid.Conclusion.Small`](../BoltzmannBlowup/Fluid/Conclusion/Small.lean) | Uniform smallness before the focus | `Fluid.Small.moments` |
| [`BoltzmannBlowup.Fluid.Conclusion.Choose`](../BoltzmannBlowup/Fluid/Conclusion/Choose.lean) | Choosing the pulse at a fixed Knudsen number | `Fluid.choose_perturbation` |
| [`BoltzmannBlowup.Fluid.Conclusion.Initial`](../BoltzmannBlowup/Fluid/Conclusion/Initial.lean) | Regularity of the compensated datum | `Fluid.perturbed_initial` |
| [`BoltzmannBlowup.Fluid.Conclusion.Ready`](../BoltzmannBlowup/Fluid/Conclusion/Ready.lean) | Preparation of a single solution | `Fluid.ready` |
| [`BoltzmannBlowup.Fluid.Conclusion.Fixed`](../BoltzmannBlowup/Fluid/Conclusion/Fixed.lean) | Both alternatives at a fixed scale | `Fluid.through` |
| [`BoltzmannBlowup.Fluid.Parabolic.Scale`](../BoltzmannBlowup/Fluid/Parabolic/Scale.lean) | Parabolic comparison fields in the diagonal argument | `Fluid.Parabolic.extend` |
| [`BoltzmannBlowup.Fluid.Parabolic.Energy`](../BoltzmannBlowup/Fluid/Parabolic/Energy.lean) | Energy of the rescaled initial velocity | `Fluid.Parabolic.l2_limit` |
| [`BoltzmannBlowup.Fluid.Parabolic.Uniform`](../BoltzmannBlowup/Fluid/Parabolic/Uniform.lean) | Uniform convergence of the comparison fields on the whole space | `Fluid.Parabolic.uniform` |
| [`BoltzmannBlowup.Fluid.Parabolic.Main`](../BoltzmannBlowup/Fluid/Parabolic/Main.lean) | Removing parabolic rescaling from the initial preparation | `Fluid.Parabolic.preparation` |
| [`BoltzmannBlowup.Fluid.Conclusion.Sequence`](../BoltzmannBlowup/Fluid/Conclusion/Sequence.lean) | Passing to one common sequence | `Fluid.prepared` |
| [`BoltzmannBlowup.Fluid.Conclusion.Stage`](../BoltzmannBlowup/Fluid/Conclusion/Stage.lean) | One stage of the common diagonal | `Fluid.eventual_stage` |
| [`BoltzmannBlowup.Fluid.Conclusion.Diagonal`](../BoltzmannBlowup/Fluid/Conclusion/Diagonal.lean) | One sequence for both focusing behaviours and regular solutions | `Fluid.Diagonal.conclusion` |
| [`BoltzmannBlowup.Fluid.Conclusion.GainDerivative`](../BoltzmannBlowup/Fluid/Conclusion/GainDerivative.lean) | The spatial derivative of the gain at zero velocity | `Fluid.gainZero_gradient` |

<a id="fluid-cap"></a>

## Remark 4 · Finite caps and entropy

Entropy production controls the sources in the renormalised equation. The finite cap gives positive global solutions for approximation.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Fluid.Capped.Exponential`](../BoltzmannBlowup/Fluid/Capped/Exponential.lean) | Exponential comparison for the capped approximation | `Fluid.Capped.comparison_abs` |
| [`BoltzmannBlowup.Fluid.Capped.Basic`](../BoltzmannBlowup/Fluid/Capped/Basic.lean) | The density-capped approximation of the Boltzmann equation | `Fluid.Capped.Solution` |
| [`BoltzmannBlowup.Fluid.Capped.Angle`](../BoltzmannBlowup/Fluid/Capped/Angle.lean) | Pointwise gain estimate for the capped equation | `Fluid.Capped.angle_estimate` |
| [`BoltzmannBlowup.Fluid.Capped.Mixed`](../BoltzmannBlowup/Fluid/Capped/Mixed.lean) | Mixed mass and supremum bound for the capped gain | `Fluid.Capped.mixed_gain` |
| [`BoltzmannBlowup.Fluid.Capped.Velocity`](../BoltzmannBlowup/Fluid/Capped/Velocity.lean) | Positive form of the capped collision operator | `Fluid.Capped.Slice.jump_bound` |
| [`BoltzmannBlowup.Fluid.Capped.Lipschitz`](../BoltzmannBlowup/Fluid/Capped/Lipschitz.lean) | Local Lipschitz property with two different velocity weights | `Fluid.Capped.jump_lipschitz` |
| [`BoltzmannBlowup.Fluid.Capped.Slab`](../BoltzmannBlowup/Fluid/Capped/Slab.lean) | Joint continuity of the capped collision response | `Fluid.Capped.Slab.forcing_source` |
| [`BoltzmannBlowup.Fluid.Capped.Iteration`](../BoltzmannBlowup/Fluid/Capped/Iteration.lean) | Positive Picard iterates for the capped equation | `Fluid.Capped.Setup.slab` |
| [`BoltzmannBlowup.Fluid.Capped.Contraction`](../BoltzmannBlowup/Fluid/Capped/Contraction.lean) | Convergence of positive approximations | `Fluid.Capped.Approaches.rate` |
| [`BoltzmannBlowup.Fluid.Capped.Limit`](../BoltzmannBlowup/Fluid/Capped/Limit.lean) | Damped mild equation and bounds at the limit | `Fluid.Capped.Approaches.lower` |
| [`BoltzmannBlowup.Fluid.Capped.Flow`](../BoltzmannBlowup/Fluid/Capped/Flow.lean) | Characteristic derivative of the capped mild solution | `Fluid.Capped.Solution.rho_continuous` |
| [`BoltzmannBlowup.Fluid.Renormalized.Basic`](../BoltzmannBlowup/Fluid/Renormalized/Basic.lean) | Renormalised solutions on closed time intervals | `Fluid.Renormalized.Global` |
| [`BoltzmannBlowup.Fluid.CappedEntropy.Basic`](../BoltzmannBlowup/Fluid/CappedEntropy/Basic.lean) | Entropy production and weak equations for the capped approximation | `Fluid.Capped.Kinetic` |
| [`BoltzmannBlowup.Fluid.Renormalized.Intervals`](../BoltzmannBlowup/Fluid/Renormalized/Intervals.lean) | Concatenating integrals on closed time intervals | `Fluid.Renormalized.Split.integral` |
| [`BoltzmannBlowup.Fluid.Renormalized.Balance`](../BoltzmannBlowup/Fluid/Renormalized/Balance.lean) | Pasting weak balances with an almost everywhere common trace | `Fluid.Renormalized.Balance.glue` |
| [`BoltzmannBlowup.Fluid.Renormalized.Flight`](../BoltzmannBlowup/Fluid/Renormalized/Flight.lean) | From the characteristic chain rule to a weak balance | `Fluid.Renormalized.Balance.of_flight` |
| [`BoltzmannBlowup.Fluid.Renormalized.Data`](../BoltzmannBlowup/Fluid/Renormalized/Data.lean) | Trace estimates used by the renormalised formulation | `Fluid.Renormalized.MildData.entropy_law` |
| [`BoltzmannBlowup.Fluid.CappedEntropy.Weights`](../BoltzmannBlowup/Fluid/CappedEntropy/Weights.lean) | Velocity and phase estimates for a capped solution | `Fluid.Capped.Solution.deviation_integrable` |
| [`BoltzmannBlowup.Fluid.Renormalized.Normalizers`](../BoltzmannBlowup/Fluid/Renormalized/Normalizers.lean) | Normalising functions and their characteristic chain rule | `Fluid.Renormalized.MildData.derivative` |
| [`BoltzmannBlowup.Fluid.Renormalized.Tests`](../BoltzmannBlowup/Fluid/Renormalized/Tests.lean) | Transport of compactly supported tests | `Fluid.Renormalized.Test.mass` |
| [`BoltzmannBlowup.Fluid.Renormalized.Integrability`](../BoltzmannBlowup/Fluid/Renormalized/Integrability.lean) | Integrability of transported tests | `Fluid.Renormalized.MildData.source_probe` |
| [`BoltzmannBlowup.Fluid.Renormalized.Kinetic`](../BoltzmannBlowup/Fluid/Renormalized/Kinetic.lean) | Renormalisation of a mild solution through the exceptional time | `Fluid.Renormalized.MildData.source_local` |
| [`BoltzmannBlowup.Fluid.Renormalized.Mass`](../BoltzmannBlowup/Fluid/Renormalized/Mass.lean) | Weak local mass conservation | `Fluid.Renormalized.MildData.mass` |
| [`BoltzmannBlowup.Fluid.CappedEntropy.Rate`](../BoltzmannBlowup/Fluid/CappedEntropy/Rate.lean) | The signed entropy rate in the capped equation | `Fluid.Capped.Solution.rate_spacetime` |
| [`BoltzmannBlowup.Fluid.CappedEntropy.Production`](../BoltzmannBlowup/Fluid/CappedEntropy/Production.lean) | Local entropy production with density cap | `Fluid.Capped.Solution.production_spacetime` |
| [`BoltzmannBlowup.Fluid.CappedEntropy.Entropy`](../BoltzmannBlowup/Fluid/CappedEntropy/Entropy.lean) | Exact entropy balance for the capped approximation | `Fluid.Capped.Solution.entropy_mono` |
| [`BoltzmannBlowup.Fluid.CappedEntropy.Normalizer`](../BoltzmannBlowup/Fluid/CappedEntropy/Normalizer.lean) | Renormalisation along capped trajectories | `Fluid.Capped.Solution.normalized_derivative` |
| [`BoltzmannBlowup.Fluid.CappedEntropy.Testing`](../BoltzmannBlowup/Fluid/CappedEntropy/Testing.lean) | Tested estimates for the capped approximation | `Fluid.Capped.Solution.balance` |
| [`BoltzmannBlowup.Fluid.CappedEntropy.Main`](../BoltzmannBlowup/Fluid/CappedEntropy/Main.lean) | Kinetic, entropy and mass balances for density-capped solutions | `Fluid.Capped.Solution.mass` |
| [`BoltzmannBlowup.Fluid.Capped.Reference`](../BoltzmannBlowup/Fluid/Capped/Reference.lean) | The equilibrium and the deviation in the capped iteration | `Fluid.Capped.Slice.jump_deviation` |
| [`BoltzmannBlowup.Fluid.Capped.Spatial`](../BoltzmannBlowup/Fluid/Capped/Spatial.lean) | Spatial tails in the capped approximation | `Fluid.Capped.flight_spatial` |
| [`BoltzmannBlowup.Fluid.Capped.Localisation`](../BoltzmannBlowup/Fluid/Capped/Localisation.lean) | Propagation of spatial localisation | `Fluid.Capped.Approaches.spatial` |
| [`BoltzmannBlowup.Fluid.Capped.Moment`](../BoltzmannBlowup/Fluid/Capped/Moment.lean) | Propagation of two phase moments in the capped equation | `Fluid.Capped.Approaches.moment_bound` |
| [`BoltzmannBlowup.Fluid.Capped.Main`](../BoltzmannBlowup/Fluid/Capped/Main.lean) | Global solutions with a cap on the collision frequency | `Fluid.Capped.existence` |
| [`BoltzmannBlowup.Fluid.Renormalized.Dissipation`](../BoltzmannBlowup/Fluid/Renormalized/Dissipation.lean) | Nonnegativity of production and the entropy bound | `Fluid.Renormalized.entropy_le` |
| [`BoltzmannBlowup.Fluid.Renormalized.Young`](../BoltzmannBlowup/Fluid/Renormalized/Young.lean) | Entropy control of the density and velocity moments | `Fluid.Renormalized.energy_dom` |
| [`BoltzmannBlowup.Fluid.Renormalized.Finite`](../BoltzmannBlowup/Fluid/Renormalized/Finite.lean) | Uniform local velocity moments from entropy | `Fluid.Renormalized.Global.local_moment` |
| [`BoltzmannBlowup.Fluid.Renormalized.Moment`](../BoltzmannBlowup/Fluid/Renormalized/Moment.lean) | Uniform approximation by bounded renormalisations | `Fluid.Renormalized.uniform_trunc` |
| [`BoltzmannBlowup.Fluid.Renormalized.Pair`](../BoltzmannBlowup/Fluid/Renormalized/Pair.lean) | Pointwise bounds by collision production | `Fluid.Renormalized.uniform_pair` |
| [`BoltzmannBlowup.Fluid.Renormalized.Source`](../BoltzmannBlowup/Fluid/Renormalized/Source.lean) | Normalised collision sources and their local production bound | `Fluid.Renormalized.Normalizer.multiplier` |
| [`BoltzmannBlowup.Fluid.Renormalized.Fatou`](../BoltzmannBlowup/Fluid/Renormalized/Fatou.lean) | Fatou lower bounds for entropy and production | `Fluid.Renormalized.fatou` |
| [`BoltzmannBlowup.Fluid.Renormalized.FatouSlice`](../BoltzmannBlowup/Fluid/Renormalized/FatouSlice.lean) | Entropy on each time slice of the uncapped limit | `Fluid.Global.Approximation.limit_slice` |
| [`BoltzmannBlowup.Fluid.Renormalized.FatouPair`](../BoltzmannBlowup/Fluid/Renormalized/FatouPair.lean) | Limits of entropy production at vacuum | `Fluid.Renormalized.cost_pair` |
| [`BoltzmannBlowup.Fluid.Renormalized.FatouProducts`](../BoltzmannBlowup/Fluid/Renormalized/FatouProducts.lean) | Lower semicontinuity on the collision variables | `Fluid.Global.Limit.rate_nonneg` |
| [`BoltzmannBlowup.Fluid.Renormalized.FatouRate`](../BoltzmannBlowup/Fluid/Renormalized/FatouRate.lean) | Fatou estimate on the full spacetime production | `Fluid.Global.Approximation.lower_production` |
| [`BoltzmannBlowup.Fluid.Renormalized.FatouEntropy`](../BoltzmannBlowup/Fluid/Renormalized/FatouEntropy.lean) | The entropy inequality for the uncapped solution | `Fluid.Global.Approximation.limit_entropy` |
| [`BoltzmannBlowup.Fluid.Renormalized.Boundary`](../BoltzmannBlowup/Fluid/Renormalized/Boundary.lean) | Continuity and entropy at the joining time | `Fluid.Renormalized.Entropy.glue` |
| [`BoltzmannBlowup.Fluid.Renormalized.Glue`](../BoltzmannBlowup/Fluid/Renormalized/Glue.lean) | Gluing renormalised solutions at an almost everywhere common trace | `Fluid.Renormalized.glue_global` |
| [`BoltzmannBlowup.Fluid.Renormalized.Shift`](../BoltzmannBlowup/Fluid/Renormalized/Shift.lean) | Restarting renormalised solutions at a later time | `Fluid.Renormalized.restart` |
| [`BoltzmannBlowup.Fluid.Renormalized.Trace`](../BoltzmannBlowup/Fluid/Renormalized/Trace.lean) | The constructed solution satisfies the renormalised equation | `Fluid.Renormalized.continue_trace` |

<a id="fluid-continuation"></a>

## Remark 4 · Compactness and global continuation

Velocity averaging and finite tests control the gain in the compactness argument. The local limit supplies the two balance laws, a global restart and a continuation of each of the three families.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Fluid.Global.Basic`](../BoltzmannBlowup/Fluid/Global/Basic.lean) | Approximation for global continuation | `Fluid.Global.CollisionLimit` |
| [`BoltzmannBlowup.Fluid.Global.Data`](../BoltzmannBlowup/Fluid/Global/Data.lean) | Restart data with a compact perturbation of equilibrium | `Fluid.Global.Restart.trimmed_entropy` |
| [`BoltzmannBlowup.Fluid.Global.Approximation`](../BoltzmannBlowup/Fluid/Global/Approximation.lean) | Global approximate evolutions | `Fluid.Global.Approximation.production_bound` |
| [`BoltzmannBlowup.Fluid.BalanceLimit.AE`](../BoltzmannBlowup/Fluid/BalanceLimit/AE.lean) | Almost everywhere convergence in space-time | `Fluid.Global.Passage.source_ae` |
| [`BoltzmannBlowup.Fluid.BalanceLimit.Strong`](../BoltzmannBlowup/Fluid/BalanceLimit/Strong.lean) | Passage of integrated balance laws under strong convergence | `Fluid.Global.Passage.strong_balance` |
| [`BoltzmannBlowup.Fluid.BalanceLimit.Budget`](../BoltzmannBlowup/Fluid/BalanceLimit/Budget.lean) | Uniform integral estimates in the passage to the limit | `Fluid.Global.Passage.Budget.strong` |
| [`BoltzmannBlowup.Fluid.BalanceLimit.Restrict`](../BoltzmannBlowup/Fluid/BalanceLimit/Restrict.lean) | Localisation to compact test supports | `Fluid.Global.Passage.source_test` |
| [`BoltzmannBlowup.Fluid.BalanceLimit.Entropy`](../BoltzmannBlowup/Fluid/BalanceLimit/Entropy.lean) | Uniform entropy bounds on time slices and space-time | `Fluid.Global.Passage.column_budget` |
| [`BoltzmannBlowup.Fluid.BalanceLimit.Transport`](../BoltzmannBlowup/Fluid/BalanceLimit/Transport.lean) | Uniform entropy comparison for the tests | `Fluid.Global.Passage.Admissible.majorant` |
| [`BoltzmannBlowup.Fluid.BalanceLimit.Convection`](../BoltzmannBlowup/Fluid/BalanceLimit/Convection.lean) | Strong convergence of boundary and transport terms | `Fluid.Global.Passage.mass` |
| [`BoltzmannBlowup.Fluid.BalanceLimit.Production`](../BoltzmannBlowup/Fluid/BalanceLimit/Production.lean) | Uniform control of partial production | `Fluid.Global.Passage.cost_ae` |
| [`BoltzmannBlowup.Fluid.BalanceLimit.Source`](../BoltzmannBlowup/Fluid/BalanceLimit/Source.lean) | Strong convergence of the renormalised collision source | `Fluid.Global.Passage.source` |
| [`BoltzmannBlowup.Fluid.BalanceLimit.Main`](../BoltzmannBlowup/Fluid/BalanceLimit/Main.lean) | Renormalised kinetic and mass laws after removal of the cap | `Fluid.Global.Approximation.limit_mass` |
| [`BoltzmannBlowup.Fluid.Averaging.Basic`](../BoltzmannBlowup/Fluid/Averaging/Basic.lean) | Uniform short-flight control and velocity averages | `Fluid.Averaging.box_eq` |
| [`BoltzmannBlowup.Fluid.Averaging.Translation`](../BoltzmannBlowup/Fluid/Averaging/Translation.lean) | Translation continuity for the averaging kernel | `Fluid.Averaging.test_translate` |
| [`BoltzmannBlowup.Fluid.Averaging.Kernel`](../BoltzmannBlowup/Fluid/Averaging/Kernel.lean) | Density of the paired-flight kernel | `Fluid.Averaging.travel_sub` |
| [`BoltzmannBlowup.Fluid.Averaging.Packet`](../BoltzmannBlowup/Fluid/Averaging/Packet.lean) | Bounded integrable test functions and flights | `Fluid.Averaging.Packet.adjoint` |
| [`BoltzmannBlowup.Fluid.Averaging.Pairing`](../BoltzmannBlowup/Fluid/Averaging/Pairing.lean) | Pairing the averaging operator with its adjoint | `Fluid.Averaging.small_adjoint` |
| [`BoltzmannBlowup.Fluid.Averaging.Selection`](../BoltzmannBlowup/Fluid/Averaging/Selection.lean) | Selecting a short flight for a translated test | `Fluid.Averaging.select_flight` |
| [`BoltzmannBlowup.Fluid.Averaging.Control`](../BoltzmannBlowup/Fluid/Averaging/Control.lean) | Testing local integral differences of the velocity average | `Fluid.Averaging.Packet.flight_error` |
| [`BoltzmannBlowup.Fluid.Averaging.Localization`](../BoltzmannBlowup/Fluid/Averaging/Localization.lean) | Localization of the bounded normalizations | `Fluid.Averaging.FlightFamily.localized` |
| [`BoltzmannBlowup.Fluid.Averaging.Variation`](../BoltzmannBlowup/Fluid/Averaging/Variation.lean) | Short-flight control for the localized averages | `Fluid.Averaging.test_support` |
| [`BoltzmannBlowup.Fluid.Averaging.Transport`](../BoltzmannBlowup/Fluid/Averaging/Transport.lean) | Local L¹ source control implies short-flight control | `Fluid.Averaging.FlightFamily.of_source` |
| [`BoltzmannBlowup.Fluid.Global.Cost`](../BoltzmannBlowup/Fluid/Global/Cost.lean) | The comparison cost for two approximate trajectories | `Fluid.Global.CompactCosts` |
| [`BoltzmannBlowup.Fluid.Global.Continuous`](../BoltzmannBlowup/Fluid/Global/Continuous.lean) | Continuity of the trajectory comparison costs | `Fluid.Global.costBall_continuous` |
| [`BoltzmannBlowup.Fluid.Averaging.CappedFlow`](../BoltzmannBlowup/Fluid/Averaging/CappedFlow.lean) | Transport of the bounded rational truncation | `Fluid.Averaging.trunc_flight` |
| [`BoltzmannBlowup.Fluid.Averaging.Shifts`](../BoltzmannBlowup/Fluid/Averaging/Shifts.lean) | Translation compactness of velocity moments | `Fluid.Averaging.FlightFamily.forward` |
| [`BoltzmannBlowup.Fluid.Averaging.Smoothing`](../BoltzmannBlowup/Fluid/Averaging/Smoothing.lean) | Smoothing by small forward translations | `Fluid.Averaging.exists_approximate` |
| [`BoltzmannBlowup.Fluid.Averaging.Compactness`](../BoltzmannBlowup/Fluid/Averaging/Compactness.lean) | Sequential compactness from one-sided translation control | `Fluid.Averaging.extract` |
| [`BoltzmannBlowup.Fluid.Averaging.Main`](../BoltzmannBlowup/Fluid/Averaging/Main.lean) | Local compactness of velocity averages | `Fluid.Averaging.FlightFamily.compact` |
| [`BoltzmannBlowup.Fluid.Averaging.Finite`](../BoltzmannBlowup/Fluid/Averaging/Finite.lean) | Simultaneous compactness for finitely many velocity tests | `Fluid.Averaging.FlightFamily.finite_ball` |
| [`BoltzmannBlowup.Fluid.Averaging.Capped`](../BoltzmannBlowup/Fluid/Averaging/Capped.lean) | Averaging bounded normalizations of the approximants | `Fluid.Averaging.capped_family` |
| [`BoltzmannBlowup.Fluid.GainCompact.Angle`](../BoltzmannBlowup/Fluid/GainCompact/Angle.lean) | Angular averaging and the gain in dual form | `Fluid.GainCompact.dual` |
| [`BoltzmannBlowup.Fluid.GainCompact.Bilinear`](../BoltzmannBlowup/Fluid/GainCompact/Bilinear.lean) | Absolute mass estimates for the gain | `Fluid.GainCompact.gain_lipschitz_of_mass` |
| [`BoltzmannBlowup.Fluid.GainCompact.Kernel`](../BoltzmannBlowup/Fluid/GainCompact/Kernel.lean) | The kernel of the squared angular average | `Fluid.GainCompact.test_translate` |
| [`BoltzmannBlowup.Fluid.GainCompact.Square`](../BoltzmannBlowup/Fluid/GainCompact/Square.lean) | Square of the angular average of a translated difference | `Fluid.GainCompact.translated_square` |
| [`BoltzmannBlowup.Fluid.GainCompact.Confined`](../BoltzmannBlowup/Fluid/GainCompact/Confined.lean) | Bounded compact velocity data | `Fluid.GainCompact.signTest_mul` |
| [`BoltzmannBlowup.Fluid.GainCompact.Translation`](../BoltzmannBlowup/Fluid/GainCompact/Translation.lean) | Uniform translation estimate for the gain | `Fluid.GainCompact.uniform_translation` |
| [`BoltzmannBlowup.Fluid.GainCompact.Smooth`](../BoltzmannBlowup/Fluid/GainCompact/Smooth.lean) | Uniform approximation by averaging over small shifts | `Fluid.GainCompact.smoother` |
| [`BoltzmannBlowup.Fluid.GainCompact.Net`](../BoltzmannBlowup/Fluid/GainCompact/Net.lean) | Finite sets of velocity tests | `Fluid.GainCompact.finite_probes` |
| [`BoltzmannBlowup.Fluid.GainCompact.Pairing`](../BoltzmannBlowup/Fluid/GainCompact/Pairing.lean) | Comparing smoothed gains through velocity tests | `Fluid.GainCompact.smooth_comparison` |
| [`BoltzmannBlowup.Fluid.GainCompact.Main`](../BoltzmannBlowup/Fluid/GainCompact/Main.lean) | Uniform compactness of the Maxwell gain in velocity | `Fluid.GainCompact.finite_control` |
| [`BoltzmannBlowup.Fluid.CostBound.Cap`](../BoltzmannBlowup/Fluid/CostBound/Cap.lean) | Removing a high density cap at bounded velocity mass | `Fluid.Global.CostBound.Close.gain_error` |
| [`BoltzmannBlowup.Fluid.CostBound.Comparison`](../BoltzmannBlowup/Fluid/CostBound/Comparison.lean) | Comparing the trajectory cost to the truncated gain and mass | `Fluid.Global.CostBound.compare` |
| [`BoltzmannBlowup.Fluid.Global.Velocity`](../BoltzmannBlowup/Fluid/Global/Velocity.lean) | A local entropy and dissipation bound | `Fluid.Global.Slice.mass_bound` |
| [`BoltzmannBlowup.Fluid.CostBound.Cutoff`](../BoltzmannBlowup/Fluid/CostBound/Cutoff.lean) | Uniform velocity truncation on bounded entropy slices | `Fluid.Global.CostBound.choose_crop` |
| [`BoltzmannBlowup.Fluid.CostBound.Tests`](../BoltzmannBlowup/Fluid/CostBound/Tests.lean) | A finite comparison on slices of bounded entropy | `Fluid.Global.CostBound.low_entropy` |
| [`BoltzmannBlowup.Fluid.Global.Log`](../BoltzmannBlowup/Fluid/Global/Log.lean) | Equiintegrability of the logarithmic comparison | `Fluid.Global.logBall_le` |
| [`BoltzmannBlowup.Fluid.CostBound.Main`](../BoltzmannBlowup/Fluid/CostBound/Main.lean) | Compact velocity tests control the logarithmic comparison | `Fluid.Global.costBall_le` |
| [`BoltzmannBlowup.Fluid.Global.Slab`](../BoltzmannBlowup/Fluid/Global/Slab.lean) | Velocity slices of the approximate evolutions | `Fluid.Global.Approximation.budget_meas` |
| [`BoltzmannBlowup.Fluid.Global.Integrated`](../BoltzmannBlowup/Fluid/Global/Integrated.lean) | Uniform integrated bounds for the logarithmic source | `Fluid.Global.Approximation.log_bound` |
| [`BoltzmannBlowup.Fluid.Global.Compact`](../BoltzmannBlowup/Fluid/Global/Compact.lean) | Compactness of the logarithmic comparison along subsequences | `Fluid.Global.Approximation.compactCosts` |
| [`BoltzmannBlowup.Fluid.Global.Strong`](../BoltzmannBlowup/Fluid/Global/Strong.lean) | Strong convergence with no velocity cutoff | `Fluid.Global.Approximation.summable_subseq` |
| [`BoltzmannBlowup.Fluid.Global.Series`](../BoltzmannBlowup/Fluid/Global/Series.lean) | Summability after taking slices | `Fluid.Global.Approximation.summable_velocity` |
| [`BoltzmannBlowup.Fluid.Global.Response`](../BoltzmannBlowup/Fluid/Global/Response.lean) | Convergence of the full collision integral | `Fluid.Global.Approximation.response` |
| [`BoltzmannBlowup.Fluid.LogLimit.Continuity`](../BoltzmannBlowup/Fluid/LogLimit/Continuity.lean) | Continuity in the local phase norm | `Fluid.Global.LogLimit.local_of_uniform` |
| [`BoltzmannBlowup.Fluid.LogLimit.Comparison`](../BoltzmannBlowup/Fluid/LogLimit/Comparison.lean) | A one-sided estimate for the logarithm of a trajectory | `Fluid.Global.LogLimit.value_le` |
| [`BoltzmannBlowup.Fluid.LogLimit.Trajectory`](../BoltzmannBlowup/Fluid/LogLimit/Trajectory.lean) | Logarithmic comparison on a single free flight | `Fluid.Global.LogLimit.compare_abs` |
| [`BoltzmannBlowup.Fluid.LogLimit.Boxes`](../BoltzmannBlowup/Fluid/LogLimit/Boxes.lean) | Integrating comparison costs over a box of initial phase points | `Fluid.Global.LogLimit.charge_integral` |
| [`BoltzmannBlowup.Fluid.LogLimit.Diagonal`](../BoltzmannBlowup/Fluid/LogLimit/Diagonal.lean) | A diagonal sequence of pairs with summable costs | `Fluid.Global.LogLimit.extraction` |
| [`BoltzmannBlowup.Fluid.LogLimit.Series`](../BoltzmannBlowup/Fluid/LogLimit/Series.lean) | Summability along almost all free trajectories | `Fluid.Global.LogLimit.Budget.remainder_integral` |
| [`BoltzmannBlowup.Fluid.LogLimit.Representative`](../BoltzmannBlowup/Fluid/LogLimit/Representative.lean) | The measurable limit and its logarithmic trajectories | `Fluid.Global.LogLimit.Budget.limit` |
| [`BoltzmannBlowup.Fluid.LogLimit.Truncation`](../BoltzmannBlowup/Fluid/LogLimit/Truncation.lean) | From logarithmic errors to local mass errors | `Fluid.Global.LogLimit.transfer` |
| [`BoltzmannBlowup.Fluid.LogLimit.Main`](../BoltzmannBlowup/Fluid/LogLimit/Main.lean) | The limit from the trajectory comparison | `Fluid.Global.Approximation.log_limit` |
| [`BoltzmannBlowup.Fluid.Global.Main`](../BoltzmannBlowup/Fluid/Global/Main.lean) | Global renormalised existence from a continuous trace | `Fluid.Global.continuation` |
| [`BoltzmannBlowup.Fluid.Global.Family`](../BoltzmannBlowup/Fluid/Global/Family.lean) | Both singular families admit global continuations | `Fluid.global_continuation` |
| [`BoltzmannBlowup.Fluid.Global.SmallEntropy`](../BoltzmannBlowup/Fluid/Global/SmallEntropy.lean) | Strictly positive and arbitrarily small initial entropy | `Fluid.GlobalFamily.uniform_entropy` |

<a id="fluid-fluctuations"></a>

## Remark 4 · Entropy and the limiting flux

The scaled square-root fluctuations give energy compactness. Collision invariants, the stress identity and estimates for velocity tails identify the limiting viscosity.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Basic`](../BoltzmannBlowup/Fluid/LerayEntropy/Basic.lean) | Square-root fluctuations and the Leray energy estimate | `Fluid.LerayEntropy.Family` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Root`](../BoltzmannBlowup/Fluid/LerayEntropy/Root.lean) | Square-root inequalities for entropy and its production | `Fluid.LerayEntropy.sqrt_production` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Weak`](../BoltzmannBlowup/Fluid/LerayEntropy/Weak.lean) | Weak sequential compactness in real L² | `Fluid.LerayEntropy.Weak.subseq` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.WeakOps`](../BoltzmannBlowup/Fluid/LerayEntropy/WeakOps.lean) | Restriction and multiplication of weak L² limits | `Fluid.LerayEntropy.Weak.mul` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Damping`](../BoltzmannBlowup/Fluid/LerayEntropy/Damping.lean) | Time weights for a single limit on all finite intervals | `Fluid.LerayEntropy.damp_bound` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Density`](../BoltzmannBlowup/Fluid/LerayEntropy/Density.lean) | The uniform fluctuation estimate | `Fluid.LerayEntropy.Family.fluct_window` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Production`](../BoltzmannBlowup/Fluid/LerayEntropy/Production.lean) | Uniform collision dissipation | `Fluid.LerayEntropy.Family.rate_window` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Compact`](../BoltzmannBlowup/Fluid/LerayEntropy/Compact.lean) | Simultaneous extraction of square-root fluctuation and production | `Fluid.LerayEntropy.Convergence.subseq` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Quadratic`](../BoltzmannBlowup/Fluid/LerayEntropy/Quadratic.lean) | Linear tests for quadratic energy bounds | `Fluid.LerayEntropy.Convergence.test_before` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Sharp`](../BoltzmannBlowup/Fluid/LerayEntropy/Sharp.lean) | A sharp entropy inequality for square-root tests | `Fluid.LerayEntropy.sharp_test` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.TimeTest`](../BoltzmannBlowup/Fluid/LerayEntropy/TimeTest.lean) | Energy tests on measurable time sets | `Fluid.LerayEntropy.Convergence.energy_test` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.SharpLimit`](../BoltzmannBlowup/Fluid/LerayEntropy/SharpLimit.lean) | Passing the energy tests to the weak limit | `Fluid.LerayEntropy.Convergence.energy_region` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Energy`](../BoltzmannBlowup/Fluid/LerayEntropy/Energy.lean) | Sharp limiting entropy and dissipation inequality | `Fluid.LerayEntropy.Convergence.energy` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Modes`](../BoltzmannBlowup/Fluid/LerayEntropy/Modes.lean) | Momentum and the traceless stress | `Fluid.LerayEntropy.stress_trace` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Jump`](../BoltzmannBlowup/Fluid/LerayEntropy/Jump.lean) | Pairing the linearised operator with the collision difference | `Fluid.LerayEntropy.linear_pair` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Wick`](../BoltzmannBlowup/Fluid/LerayEntropy/Wick.lean) | Fourth and sixth Gaussian moments of the transport modes | `Fluid.LerayEntropy.gaussian_stress_heat` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Gram`](../BoltzmannBlowup/Fluid/LerayEntropy/Gram.lean) | Gram matrices of the transport modes | `Fluid.LerayEntropy.stress_heat_jump_gram` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Projection`](../BoltzmannBlowup/Fluid/LerayEntropy/Projection.lean) | Finite-dimensional projections without choosing independent components | `Fluid.LerayEntropy.momentum_lower` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Stress`](../BoltzmannBlowup/Fluid/LerayEntropy/Stress.lean) | The sharp stress contribution to dissipation | `Fluid.LerayEntropy.stress_lower` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Macro`](../BoltzmannBlowup/Fluid/LerayEntropy/Macro.lean) | Macroscopic velocity and stress of the limit | `Fluid.LerayEntropy.integrate_projection` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.MacroEnergy`](../BoltzmannBlowup/Fluid/LerayEntropy/MacroEnergy.lean) | Fluid energy after projection in velocity and collision space | `Fluid.LerayEntropy.Convergence.fluid_energy` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.KornSmooth`](../BoltzmannBlowup/Fluid/LerayEntropy/KornSmooth.lean) | Korn's inequality for smooth square-integrable fields | `Fluid.LerayEntropy.Korn.smooth_bound` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.KornConvolution`](../BoltzmannBlowup/Fluid/LerayEntropy/KornConvolution.lean) | Quadratic bounds for spatial convolution | `Fluid.LerayEntropy.Korn.Kernel.regular` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Future`](../BoltzmannBlowup/Fluid/LerayEntropy/Future.lean) | Uniform bounds through arbitrary time horizons | `Fluid.LerayEntropy.Convergence.stress_global` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.WeakContraction`](../BoltzmannBlowup/Fluid/LerayEntropy/WeakContraction.lean) | Weak convergence of pointwise L² contractions | `Fluid.LerayEntropy.weak_of_contraction` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.KornMoll`](../BoltzmannBlowup/Fluid/LerayEntropy/KornMoll.lean) | Mollification in space alone | `Fluid.LerayEntropy.Korn.spatial_weak` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.KornLaw`](../BoltzmannBlowup/Fluid/LerayEntropy/KornLaw.lean) | Spatial derivative laws for the limiting velocity | `Fluid.LerayEntropy.Korn.Data.slice` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Flow`](../BoltzmannBlowup/Fluid/LerayEntropy/Flow.lean) | The finite-energy weak Navier–Stokes equation | `Fluid.LerayEntropy.WeakFlow` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.KornApprox`](../BoltzmannBlowup/Fluid/LerayEntropy/KornApprox.lean) | Recovery of the smooth symmetric gradient | `Fluid.LerayEntropy.Korn.Data.slice_bound` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.KornBound`](../BoltzmannBlowup/Fluid/LerayEntropy/KornBound.lean) | Uniform estimates of all approximating velocity gradients | `Fluid.LerayEntropy.Korn.Data.uniform` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.KornCompact`](../BoltzmannBlowup/Fluid/LerayEntropy/KornCompact.lean) | Extraction of the spatial gradient on the entire time axis | `Fluid.LerayEntropy.Korn.Selected.bound` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.KornTest`](../BoltzmannBlowup/Fluid/LerayEntropy/KornTest.lean) | Space-time testing of the approximate gradients | `Fluid.LerayEntropy.Korn.Selected.gradient` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Deviation`](../BoltzmannBlowup/Fluid/LerayEntropy/Deviation.lean) | Weak local compactness of the density fluctuations | `Fluid.LerayEntropy.Convergence.density` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.WeakLinear`](../BoltzmannBlowup/Fluid/LerayEntropy/WeakLinear.lean) | Linearity and uniqueness for weak L² limits | `Fluid.LerayEntropy.Weak.unique` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Center`](../BoltzmannBlowup/Fluid/LerayEntropy/Center.lean) | A centered renormalization for the leading transport equation | `Fluid.LerayEntropy.Leading.transport_bound` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.PairSource`](../BoltzmannBlowup/Fluid/LerayEntropy/PairSource.lean) | Renormalized source at one collision | `Fluid.LerayEntropy.Leading.pair_error` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.PairCost`](../BoltzmannBlowup/Fluid/LerayEntropy/PairCost.lean) | Integration of the one-collision error | `Fluid.LerayEntropy.Leading.Fiber.pair_source` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Static`](../BoltzmannBlowup/Fluid/LerayEntropy/Static.lean) | The kinetic balance for static product tests | `Fluid.LerayEntropy.static_balance` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Fiber`](../BoltzmannBlowup/Fluid/LerayEntropy/Fiber.lean) | The static kinetic balance integrated in velocity | `Fluid.LerayEntropy.Leading.Fiber.integrated` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.SpaceTime`](../BoltzmannBlowup/Fluid/LerayEntropy/SpaceTime.lean) | Static probes on the time slab | `Fluid.LerayEntropy.weak_probe` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Dynamic`](../BoltzmannBlowup/Fluid/LerayEntropy/Dynamic.lean) | Renormalized moments for the limiting momentum balance | `Fluid.LerayEntropy.Dynamic.defect` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.DynamicCut`](../BoltzmannBlowup/Fluid/LerayEntropy/DynamicCut.lean) | Velocity cutoff estimates | `Fluid.LerayEntropy.Dynamic.cutoff_scaled` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Gaussian`](../BoltzmannBlowup/Fluid/LerayEntropy/Gaussian.lean) | Gaussian moments for the Leray energy | `Fluid.LerayEntropy.integral_norm_fourth` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.DynamicBound`](../BoltzmannBlowup/Fluid/LerayEntropy/DynamicBound.lean) | Expansion of the centered renormalization | `Fluid.LerayEntropy.Dynamic.quadratic_linearised` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Endpoint`](../BoltzmannBlowup/Fluid/LerayEntropy/Endpoint.lean) | Passing both endpoint terms in the momentum law | `Fluid.LerayEntropy.Dynamic.flux_identity` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Reverse`](../BoltzmannBlowup/Fluid/LerayEntropy/Reverse.lean) | Reversing the limiting collision test | `Fluid.LerayEntropy.reverse_pair` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.TestError`](../BoltzmannBlowup/Fluid/LerayEntropy/TestError.lean) | The linear test and its error at one space-time point | `Fluid.LerayEntropy.Leading.Fiber.transport_error` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.ProbeError`](../BoltzmannBlowup/Fluid/LerayEntropy/ProbeError.lean) | A common bound for transport and collision errors | `Fluid.LerayEntropy.Leading.cost_bound` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Boundary`](../BoltzmannBlowup/Fluid/LerayEntropy/Boundary.lean) | Endpoint and integrated errors in the leading equation | `Fluid.LerayEntropy.Leading.target_zero` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Polynomial`](../BoltzmannBlowup/Fluid/LerayEntropy/Polynomial.lean) | Testing the leading equation without a velocity cutoff | `Fluid.LerayEntropy.Leading.polynomial_identity` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Orthogonal`](../BoltzmannBlowup/Fluid/LerayEntropy/Orthogonal.lean) | The limiting fluctuation annihilates the range of the linearized collision operator | `Fluid.LerayEntropy.Leading.range_zero` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Hermite`](../BoltzmannBlowup/Fluid/LerayEntropy/Hermite.lean) | Cubic moment of the limiting fluctuation | `Fluid.LerayEntropy.Leading.action_stress` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Integrated`](../BoltzmannBlowup/Fluid/LerayEntropy/Integrated.lean) | Incompressibility and viscous stress on time slabs | `Fluid.LerayEntropy.Leading.viscous` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Korn`](../BoltzmannBlowup/Fluid/LerayEntropy/Korn.lean) | Distributional Korn inequality and the Leray energy estimate | `Fluid.LerayEntropy.Convergence.leray_energy` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Laws`](../BoltzmannBlowup/Fluid/LerayEntropy/Laws.lean) | Spatial laws on almost every time slice | `Fluid.LerayEntropy.Convergence.dissipation` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.FluidLimit`](../BoltzmannBlowup/Fluid/LerayEntropy/FluidLimit.lean) | The incompressible momentum equation and energy inequality | `Fluid.LerayEntropy.Convergence.weak_flow` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Preparation`](../BoltzmannBlowup/Fluid/LerayEntropy/Preparation.lean) | Energy matching and the global fluid trajectory | `Fluid.GlobalFamily.leray` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Simultaneous`](../BoltzmannBlowup/Fluid/LerayEntropy/Simultaneous.lean) | A common subsequence for the two singular alternatives | `Fluid.Diagonal.leray` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Leray`](../BoltzmannBlowup/Fluid/LerayEntropy/Leray.lean) | Global continuation with a strong local limit of physical currents | `Fluid.global_leray` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.RegularLimit`](../BoltzmannBlowup/Fluid/LerayEntropy/RegularLimit.lean) | Global continuation of the smooth comparison family | `Fluid.Diagonal.global_smooth` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.GlobalDiagonal`](../BoltzmannBlowup/Fluid/LerayEntropy/GlobalDiagonal.lean) | The common global diagonal | `Fluid.global_independent` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Applications`](../BoltzmannBlowup/Fluid/LerayEntropy/Applications.lean) | Applications with global limits | `Fluid.global_rough` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Unscaled`](../BoltzmannBlowup/Fluid/LerayEntropy/Unscaled.lean) | Return to the unscaled collision equation | `Fluid.SmoothThrough.unscaled` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Dual`](../BoltzmannBlowup/Fluid/LerayEntropy/Dual.lean) | The dual of the Dirichlet form | `Fluid.LerayEntropy.dual_eq` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Coefficients`](../BoltzmannBlowup/Fluid/LerayEntropy/Coefficients.lean) | Viscosity and thermal conductivity | `Fluid.LerayEntropy.conductivity_eq` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Transverse`](../BoltzmannBlowup/Fluid/LerayEntropy/Transverse.lean) | Uniform transverse directions | `Fluid.Reflection.redraw_volume` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Latitude`](../BoltzmannBlowup/Fluid/LerayEntropy/Latitude.lean) | Latitude and transverse angle in the scattering integral | `Fluid.Reflection.scattering_latitude` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Cosine`](../BoltzmannBlowup/Fluid/LerayEntropy/Cosine.lean) | The axial Jacobian of the reflection law | `Fluid.Reflection.incoming_integral` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.RefKernel`](../BoltzmannBlowup/Fluid/LerayEntropy/RefKernel.lean) | Equivalence with the reflection-normal collision kernel | `Fluid.Reflection.integral_reflect` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Reflected`](../BoltzmannBlowup/Fluid/LerayEntropy/Reflected.lean) | The two velocities in reflection coordinates | `Fluid.Reflection.collision` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.Grad`](../BoltzmannBlowup/Fluid/LerayEntropy/Grad.lean) | Grad cutoff and the symmetry of the reflection law | `Fluid.Reflection.b_positive` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.RefMeasure`](../BoltzmannBlowup/Fluid/LerayEntropy/RefMeasure.lean) | Joint scattering measure in reflection variables | `Fluid.Reflection.transform_integral` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.RefOperator`](../BoltzmannBlowup/Fluid/LerayEntropy/RefOperator.lean) | The signed collision operator in reflection form | `Fluid.Reflection.production_formula` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.UnscaledFocus`](../BoltzmannBlowup/Fluid/LerayEntropy/UnscaledFocus.lean) | The focal singularities in physical units | `Fluid.FluidConclusion.unscaled` |
| [`BoltzmannBlowup.Fluid.LerayEntropy.ZeroCurrent`](../BoltzmannBlowup/Fluid/LerayEntropy/ZeroCurrent.lean) | The unconditional example through all times | `Fluid.GlobalFamily.current_zero` |

<a id="fluid-acoustic"></a>

## Remark 4 · Transport and averaging

Space and time translation estimates for local averages provide compactness after separating the oscillatory components.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Fluid.LerayAveraging.Basic`](../BoltzmannBlowup/Fluid/LerayAveraging/Basic.lean) | Uniform transport control for square-root fluctuations | `Fluid.LerayAveraging.Vanishes` |
| [`BoltzmannBlowup.Fluid.LerayFlight.Acoustic`](../BoltzmannBlowup/Fluid/LerayFlight/Acoustic.lean) | Static tests for a fast acoustic system | `Fluid.LerayFlight.Acoustic` |
| [`BoltzmannBlowup.Fluid.LerayAveraging.Temporal`](../BoltzmannBlowup/Fluid/LerayAveraging/Temporal.lean) | Space-time solenoidal tests | `Fluid.LerayEntropy.Korn.testT_div` |
| [`BoltzmannBlowup.Fluid.LerayAveraging.TimeTriangle`](../BoltzmannBlowup/Fluid/LerayAveraging/TimeTriangle.lean) | Integration over the momentum time triangle | `Fluid.LerayEntropy.Korn.flux_triangle` |
| [`BoltzmannBlowup.Fluid.LerayAveraging.Spacetime`](../BoltzmannBlowup/Fluid/LerayAveraging/Spacetime.lean) | The Leray equation against general space-time tests | `Fluid.LerayEntropy.LerayRepresentative.spacetime` |
| [`BoltzmannBlowup.Fluid.LerayAveraging.Bounds`](../BoltzmannBlowup/Fluid/LerayAveraging/Bounds.lean) | Squared bounds for velocity moments | `Fluid.LerayAveraging.project_bound` |
| [`BoltzmannBlowup.Fluid.LerayAveraging.Variation`](../BoltzmannBlowup/Fluid/LerayAveraging/Variation.lean) | Slow scalar moments and oscillatory tests | `Fluid.LerayAveraging.variation_cell` |
| [`BoltzmannBlowup.Fluid.LerayAveraging.Mesh`](../BoltzmannBlowup/Fluid/LerayAveraging/Mesh.lean) | Compactness of the slow tests on a finite mesh | `Fluid.LerayAveraging.Slow.test` |
| [`BoltzmannBlowup.Fluid.LerayAveraging.Slow`](../BoltzmannBlowup/Fluid/LerayAveraging/Slow.lean) | Solenoidal probes of the velocity | `Fluid.LerayAveraging.solenoidal_slow` |
| [`BoltzmannBlowup.Fluid.LerayAveraging.Correlation`](../BoltzmannBlowup/Fluid/LerayAveraging/Correlation.lean) | Correlation against a translated flight kernel | `Fluid.LerayAveraging.small_adjoint` |
| [`BoltzmannBlowup.Fluid.LerayAveraging.Selection`](../BoltzmannBlowup/Fluid/LerayAveraging/Selection.lean) | The short-flight selection principle for L² densities | `Fluid.LerayAveraging.select_flight` |
| [`BoltzmannBlowup.Fluid.LerayAveraging.Dual`](../BoltzmannBlowup/Fluid/LerayAveraging/Dual.lean) | Testing an L² translation difference | `Fluid.LerayAveraging.sample_zero` |
| [`BoltzmannBlowup.Fluid.LerayAveraging.Localization`](../BoltzmannBlowup/Fluid/LerayAveraging/Localization.lean) | Localization of L² velocity averages | `Fluid.LerayAveraging.cap_error` |
| [`BoltzmannBlowup.Fluid.LerayAveraging.Error`](../BoltzmannBlowup/Fluid/LerayAveraging/Error.lean) | A uniform sampling error bound | `Fluid.LerayAveraging.Family.interval` |
| [`BoltzmannBlowup.Fluid.LerayAveraging.CompactTest`](../BoltzmannBlowup/Fluid/LerayAveraging/CompactTest.lean) | L² velocity averaging with bounded tests | `Fluid.LerayAveraging.Family.spatial_window` |
| [`BoltzmannBlowup.Fluid.LerayAveraging.Approximate`](../BoltzmannBlowup/Fluid/LerayAveraging/Approximate.lean) | Approximation in the velocity test | `Fluid.LerayAveraging.moment_sub` |
| [`BoltzmannBlowup.Fluid.LerayAveraging.Moments`](../BoltzmannBlowup/Fluid/LerayAveraging/Moments.lean) | Uniform spatial L² translation continuity of velocity moments | `Fluid.LerayAveraging.Family.spatial` |
| [`BoltzmannBlowup.Fluid.LerayAveraging.Translations`](../BoltzmannBlowup/Fluid/LerayAveraging/Translations.lean) | Spatial translations in the phase cylinder | `Fluid.LerayAveraging.translate_continuous` |
| [`BoltzmannBlowup.Fluid.LerayAveraging.Velocity`](../BoltzmannBlowup/Fluid/LerayAveraging/Velocity.lean) | Velocity data on a fixed time interval | `Fluid.LerayAveraging.VelocityData.shift_small` |
| [`BoltzmannBlowup.Fluid.LerayFlight.Pairing`](../BoltzmannBlowup/Fluid/LerayFlight/Pairing.lean) | Spatial pairing estimates for the acoustic system | `Fluid.LerayFlight.Acoustic.pairing_sq` |
| [`BoltzmannBlowup.Fluid.LerayAveraging.Statistics`](../BoltzmannBlowup/Fluid/LerayAveraging/Statistics.lean) | Pairing the spatial and temporal tests | `Fluid.LerayAveraging.VelocityData.null` |
| [`BoltzmannBlowup.Fluid.LerayAveraging.Subsequence`](../BoltzmannBlowup/Fluid/LerayAveraging/Subsequence.lean) | Weak spatial limits of the time pairings | `Fluid.LerayAveraging.tested_limit` |
| [`BoltzmannBlowup.Fluid.LerayAveraging.CurlTests`](../BoltzmannBlowup/Fluid/LerayAveraging/CurlTests.lean) | Curl tests for the spatial limit | `Fluid.LerayAveraging.Annihilates.curl` |
| [`BoltzmannBlowup.Fluid.LerayAveraging.Harmonic`](../BoltzmannBlowup/Fluid/LerayAveraging/Harmonic.lean) | Harmonicity after one spatial smoothing | `Fluid.LerayAveraging.smoothed_zero` |
| [`BoltzmannBlowup.Fluid.LerayAveraging.Measured`](../BoltzmannBlowup/Fluid/LerayAveraging/Measured.lean) | Vanishing of smoothed profiles | `Fluid.LerayAveraging.Measured.pair_limit` |
| [`BoltzmannBlowup.Fluid.LerayAveraging.Smoothed`](../BoltzmannBlowup/Fluid/LerayAveraging/Smoothed.lean) | Strong convergence of the smoothed velocities | `Fluid.LerayAveraging.Measured.strong_box` |
| [`BoltzmannBlowup.Fluid.LerayAveraging.AverageError`](../BoltzmannBlowup/Fluid/LerayAveraging/AverageError.lean) | Estimating the local L² error of spatial averaging | `Fluid.LerayAveraging.LocalKernel.error` |
| [`BoltzmannBlowup.Fluid.LerayFlight.Annulus`](../BoltzmannBlowup/Fluid/LerayFlight/Annulus.lean) | Smooth radial tests supported away from the centre | `Fluid.LerayFlight.annular_good` |
| [`BoltzmannBlowup.Fluid.LerayAveraging.Annular`](../BoltzmannBlowup/Fluid/LerayAveraging/Annular.lean) | Annular approximate identities | `Fluid.LerayAveraging.GradientControl.kernel` |
| [`BoltzmannBlowup.Fluid.LerayAveraging.Fluctuation`](../BoltzmannBlowup/Fluid/LerayAveraging/Fluctuation.lean) | Preparing the square-root fluctuations for averaging | `Fluid.LerayAveraging.of_fluct` |
| [`BoltzmannBlowup.Fluid.LerayFlight.Tests`](../BoltzmannBlowup/Fluid/LerayFlight/Tests.lean) | Tests constant along characteristics on a closed time interval | `Fluid.LerayFlight.transported_test` |
| [`BoltzmannBlowup.Fluid.LerayFlight.Tubes`](../BoltzmannBlowup/Fluid/LerayFlight/Tubes.lean) | Integrability in moving phase coordinates | `Fluid.LerayFlight.shift_local` |
| [`BoltzmannBlowup.Fluid.LerayFlight.Characteristic`](../BoltzmannBlowup/Fluid/LerayFlight/Characteristic.lean) | Characteristic identity for each pair of times | `Fluid.LerayFlight.characteristic` |
| [`BoltzmannBlowup.Fluid.LerayFlight.Regularize`](../BoltzmannBlowup/Fluid/LerayFlight/Regularize.lean) | The square root regularised at vacuum | `Fluid.LerayFlight.root_identity` |
| [`BoltzmannBlowup.Fluid.LerayFlight.Pair`](../BoltzmannBlowup/Fluid/LerayFlight/Pair.lean) | A collision estimate with a bounded multiplier | `Fluid.LerayFlight.pair_bound` |
| [`BoltzmannBlowup.Fluid.LerayFlight.Force`](../BoltzmannBlowup/Fluid/LerayFlight/Force.lean) | Local production bound for the regularised source | `Fluid.LerayFlight.force_estimate` |
| [`BoltzmannBlowup.Fluid.LerayFlight.Columns`](../BoltzmannBlowup/Fluid/LerayFlight/Columns.lean) | Column integrals after transport | `Fluid.LerayFlight.fluct_shift` |
| [`BoltzmannBlowup.Fluid.LerayFlight.Budget`](../BoltzmannBlowup/Fluid/LerayFlight/Budget.lean) | The entropy-production budget on sliding time intervals | `Fluid.LerayFlight.sliding` |
| [`BoltzmannBlowup.Fluid.LerayFlight.Endpoints`](../BoltzmannBlowup/Fluid/LerayFlight/Endpoints.lean) | Controlling the two ends of a flight | `Fluid.LerayFlight.endpoints` |
| [`BoltzmannBlowup.Fluid.LerayFlight.Work`](../BoltzmannBlowup/Fluid/LerayFlight/Work.lean) | Testing the source by the clipped change | `Fluid.LerayFlight.work_lower` |
| [`BoltzmannBlowup.Fluid.LerayFlight.StepBound`](../BoltzmannBlowup/Fluid/LerayFlight/StepBound.lean) | The integrated estimate on one flight segment | `Fluid.LerayFlight.step_bound` |
| [`BoltzmannBlowup.Fluid.LerayFlight.Slice`](../BoltzmannBlowup/Fluid/LerayFlight/Slice.lean) | Square-root increments starting at an arbitrary time | `Fluid.LerayFlight.slice` |
| [`BoltzmannBlowup.Fluid.LerayFlight.FlightBox`](../BoltzmannBlowup/Fluid/LerayFlight/FlightBox.lean) | Short flights integrated over a space-time box | `Fluid.LerayFlight.box_bound` |
| [`BoltzmannBlowup.Fluid.LerayFlight.Main`](../BoltzmannBlowup/Fluid/LerayFlight/Main.lean) | Uniform continuity of square-root fluctuations along short flights | `Fluid.LerayEntropy.Family.short` |
| [`BoltzmannBlowup.Fluid.LerayAveraging.FluctuationData`](../BoltzmannBlowup/Fluid/LerayAveraging/FluctuationData.lean) | The velocity data furnished by entropy and averaging | `Fluid.LerayAveraging.velocity_data` |
| [`BoltzmannBlowup.Fluid.LerayAveraging.Compact`](../BoltzmannBlowup/Fluid/LerayAveraging/Compact.lean) | Strong compactness from the acoustic and spatial estimates | `Fluid.LerayAveraging.VelocityData.strong` |
| [`BoltzmannBlowup.Fluid.LerayFlight.Triangle`](../BoltzmannBlowup/Fluid/LerayFlight/Triangle.lean) | Product of a time function with its primitive | `Fluid.LerayFlight.primitive_product` |
| [`BoltzmannBlowup.Fluid.LerayFlight.Defect`](../BoltzmannBlowup/Fluid/LerayFlight/Defect.lean) | Time cancellation on one subinterval | `Fluid.LerayFlight.Defect.local_bound` |
| [`BoltzmannBlowup.Fluid.LerayFlight.Scalar`](../BoltzmannBlowup/Fluid/LerayFlight/Scalar.lean) | Time cancellation from a static acoustic estimate | `Fluid.LerayFlight.scalar_cancellation` |
| [`BoltzmannBlowup.Fluid.LerayFlight.Cancellation`](../BoltzmannBlowup/Fluid/LerayFlight/Cancellation.lean) | Orthogonality of a static pairing and its generator | `Fluid.LerayFlight.Acoustic.cancellation` |
| [`BoltzmannBlowup.Fluid.LerayFlight.Wave`](../BoltzmannBlowup/Fluid/LerayFlight/Wave.lean) | Spherical acoustic test pairs | `Fluid.LerayFlight.Annular.divergence` |
| [`BoltzmannBlowup.Fluid.LerayFlight.Generator`](../BoltzmannBlowup/Fluid/LerayFlight/Generator.lean) | The radial representation of the acoustic generator | `Fluid.LerayFlight.Annular.gradient_eq` |
| [`BoltzmannBlowup.Fluid.LerayFlight.Observation`](../BoltzmannBlowup/Fluid/LerayFlight/Observation.lean) | Observations against acoustic profiles | `Fluid.LerayFlight.Acoustic.radial_cancellation` |
| [`BoltzmannBlowup.Fluid.LerayFlight.RadialWeight`](../BoltzmannBlowup/Fluid/LerayFlight/RadialWeight.lean) | The cost of a spherical observation | `Fluid.LerayFlight.wave_bound` |
| [`BoltzmannBlowup.Fluid.LerayFlight.Costs`](../BoltzmannBlowup/Fluid/LerayFlight/Costs.lean) | Uniform energy bounds on translated radial waves | `Fluid.LerayFlight.Annular.vector_bound` |
| [`BoltzmannBlowup.Fluid.LerayFlight.Localization`](../BoltzmannBlowup/Fluid/LerayFlight/Localization.lean) | Localisation of the acoustic observations | `Fluid.LerayFlight.Acoustic.amplitude` |
| [`BoltzmannBlowup.Fluid.LerayFlight.Taylor`](../BoltzmannBlowup/Fluid/LerayFlight/Taylor.lean) | Quadratic remainder for an outward shift | `Fluid.LerayFlight.Annular.taylor` |
| [`BoltzmannBlowup.Fluid.LerayFlight.Expansion`](../BoltzmannBlowup/Fluid/LerayFlight/Expansion.lean) | Expansion of a squared acoustic observation | `Fluid.LerayFlight.Acoustic.expansion` |
| [`BoltzmannBlowup.Fluid.LerayFlight.Propagation`](../BoltzmannBlowup/Fluid/LerayFlight/Propagation.lean) | Propagation of integrated acoustic observations | `Fluid.LerayFlight.Acoustic.propagation` |
| [`BoltzmannBlowup.Fluid.LerayFlight.Disjoint`](../BoltzmannBlowup/Fluid/LerayFlight/Disjoint.lean) | Energy on disjoint translated shells | `Fluid.LerayFlight.Acoustic.wave_zero` |
| [`BoltzmannBlowup.Fluid.LerayFlight.Dispersion`](../BoltzmannBlowup/Fluid/LerayFlight/Dispersion.lean) | Dispersion of annular gradient moments | `Fluid.LerayFlight.Acoustic.gradient` |
| [`BoltzmannBlowup.Fluid.LerayAveraging.Strong`](../BoltzmannBlowup/Fluid/LerayAveraging/Strong.lean) | Strong local convergence of the velocity | `Fluid.LerayEntropy.Convergence.velocity_strong` |
| [`BoltzmannBlowup.Fluid.LerayAveraging.Testing`](../BoltzmannBlowup/Fluid/LerayAveraging/Testing.lean) | Spatial testing at almost every time | `Fluid.LerayEntropy.Convergence.velocity_testing` |
| [`BoltzmannBlowup.Fluid.LerayAveraging.Projection`](../BoltzmannBlowup/Fluid/LerayAveraging/Projection.lean) | Spatial equicontinuity of the hydrodynamic projection | `Fluid.LerayAveraging.Family.projected_spatial` |
| [`BoltzmannBlowup.Fluid.LerayAveraging.Main`](../BoltzmannBlowup/Fluid/LerayAveraging/Main.lean) | Uniform spatial translations of square-root fluctuations | `Fluid.LerayAveraging.Family.spatialV` |
| [`BoltzmannBlowup.Fluid.LerayAveraging.Quadratic`](../BoltzmannBlowup/Fluid/LerayAveraging/Quadratic.lean) | Local convergence of quadratic velocity products | `Fluid.LerayAveraging.VelocityData.product` |
| [`BoltzmannBlowup.Fluid.LerayAveraging.Product`](../BoltzmannBlowup/Fluid/LerayAveraging/Product.lean) | Convergence of the convective flux | `Fluid.LerayEntropy.Convergence.velocity_product` |
| [`BoltzmannBlowup.Fluid.LerayFlight.Transpose`](../BoltzmannBlowup/Fluid/LerayFlight/Transpose.lean) | Cancellation of the transposed weak gradient | `Fluid.LerayEntropy.WeakGradient.transpose_zero` |

<a id="fluid-leray"></a>

## Remark 4 · The Leray limit

Control of the acoustic part yields convergence of the currents. The representative of the limiting velocity satisfies the integrated momentum identity and the energy inequality from time zero.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Fluid.Current.Trajectory`](../BoltzmannBlowup/Fluid/Current/Trajectory.lean) | The Leray trajectory of Remark 4 | `Fluid.LerayEntropy.LerayRepresentative` |
| [`BoltzmannBlowup.Fluid.Current.VelocityWeak`](../BoltzmannBlowup/Fluid/Current/VelocityWeak.lean) | Weak convergence of the projected momentum | `Fluid.LerayEntropy.Convergence.velocity_weak` |
| [`BoltzmannBlowup.Fluid.Current.VelocityTail`](../BoltzmannBlowup/Fluid/Current/VelocityTail.lean) | First moments of the quadratic fluctuation | `Fluid.LerayEntropy.Family.quadratic_moment` |
| [`BoltzmannBlowup.Fluid.Current.VelocityLocal`](../BoltzmannBlowup/Fluid/Current/VelocityLocal.lean) | Comparison of the two velocities before the singular time | `Fluid.GlobalFamily.velocity_local` |
| [`BoltzmannBlowup.Fluid.Current.VelocityTests`](../BoltzmannBlowup/Fluid/Current/VelocityTests.lean) | Identification in local velocity tests | `Fluid.GlobalFamily.velocity_box` |
| [`BoltzmannBlowup.Fluid.Current.Identification`](../BoltzmannBlowup/Fluid/Current/Identification.lean) | Agreement of the global Leray limit with the prepared fluid velocity | `Fluid.GlobalFamily.identification` |
| [`BoltzmannBlowup.Fluid.Current.InitialEnergy`](../BoltzmannBlowup/Fluid/Current/InitialEnergy.lean) | Stability of the initial entropy inequality | `Fluid.LerayEntropy.initial_budget` |
| [`BoltzmannBlowup.Fluid.Current.InitialStrong`](../BoltzmannBlowup/Fluid/Current/InitialStrong.lean) | Strong convergence of the initial velocity moments | `Fluid.GlobalFamily.initial_velocity` |
| [`BoltzmannBlowup.Fluid.Current.InitialCurrent`](../BoltzmannBlowup/Fluid/Current/InitialCurrent.lean) | Initial energy matching for the unprojected current | `Fluid.GlobalFamily.initial_current` |
| [`BoltzmannBlowup.Fluid.Current.Trace`](../BoltzmannBlowup/Fluid/Current/Trace.lean) | Weak time traces in a real Hilbert space | `Fluid.LerayEntropy.Trace.tests_closed` |
| [`BoltzmannBlowup.Fluid.Current.TraceRiesz`](../BoltzmannBlowup/Fluid/Current/TraceRiesz.lean) | Reconstructing time slices by Riesz representation | `Fluid.LerayEntropy.Trace.choose_path` |
| [`BoltzmannBlowup.Fluid.Current.TraceMeasurable`](../BoltzmannBlowup/Fluid/Current/TraceMeasurable.lean) | A jointly measurable choice of the weak velocity | `Fluid.LerayEntropy.Trace.measurable_realization` |
| [`BoltzmannBlowup.Fluid.Current.TraceSpace`](../BoltzmannBlowup/Fluid/Current/TraceSpace.lean) | Completeness of spatial tests for weak traces | `Fluid.LerayEntropy.Trace.total` |
| [`BoltzmannBlowup.Fluid.Current.TraceLaw`](../BoltzmannBlowup/Fluid/Current/TraceLaw.lean) | Integrated momentum and continuous time tests | `Fluid.LerayEntropy.Trace.realization` |
| [`BoltzmannBlowup.Fluid.Current.TraceClassical`](../BoltzmannBlowup/Fluid/Current/TraceClassical.lean) | Exact preterminal agreement for the weak trace | `Fluid.LerayEntropy.Trace.classical_eq` |
| [`BoltzmannBlowup.Fluid.Current.TracePath`](../BoltzmannBlowup/Fluid/Current/TracePath.lean) | A space-time field with weakly continuous slices | `Fluid.LerayEntropy.Trace.Path.continuous` |
| [`BoltzmannBlowup.Fluid.Current.TraceEnergy`](../BoltzmannBlowup/Fluid/Current/TraceEnergy.lean) | Everywhere energy and momentum identities | `Fluid.LerayEntropy.Trace.Path.flow` |
| [`BoltzmannBlowup.Fluid.Current.Representative`](../BoltzmannBlowup/Fluid/Current/Representative.lean) | The weakly continuous Leray representative | `Fluid.LerayEntropy.LerayRepresentative.unique` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Basic`](../BoltzmannBlowup/Fluid/LerayMicro/Basic.lean) | Concentration and dispersion for square-root fluctuations | `Fluid.LerayMicro.Control.excess_int` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Inputs`](../BoltzmannBlowup/Fluid/LerayMicro/Inputs.lean) | Uniform slab estimates for microscopic compactness | `Fluid.LerayMicro.Control.fibres` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Projection`](../BoltzmannBlowup/Fluid/LerayMicro/Projection.lean) | The microscopic energy and its local splitting | `Fluid.LerayMicro.Control.split` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Tail`](../BoltzmannBlowup/Fluid/LerayMicro/Tail.lean) | Velocity tails of a local concentration | `Fluid.LerayMicro.Control.high_tail` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Envelope`](../BoltzmannBlowup/Fluid/LerayMicro/Envelope.lean) | An integrable envelope up to a small excess | `Fluid.LerayMicro.Data.excess_estimate` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Jump`](../BoltzmannBlowup/Fluid/LerayMicro/Jump.lean) | Estimating the linearized collision jump | `Fluid.LerayMicro.Data.production_int` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Low`](../BoltzmannBlowup/Fluid/LerayMicro/Low.lean) | The low part of the microscopic energy | `Fluid.LerayMicro.Data.low_estimate` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Dispersion`](../BoltzmannBlowup/Fluid/LerayMicro/Dispersion.lean) | Velocity dispersion along a fixed short flight | `Fluid.LerayMicro.Control.change_int` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Transfer`](../BoltzmannBlowup/Fluid/LerayMicro/Transfer.lean) | Transporting the concentrated component | `Fluid.LerayMicro.Control.concentrated` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Parameters`](../BoltzmannBlowup/Fluid/LerayMicro/Parameters.lean) | Choosing the concentration parameters | `Fluid.LerayMicro.residual_extend` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Clipping`](../BoltzmannBlowup/Fluid/LerayMicro/Clipping.lean) | Truncation at a fixed ratio to the Maxwellian | `Fluid.LerayMicro.clipped_bound` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Scaled`](../BoltzmannBlowup/Fluid/LerayMicro/Scaled.lean) | Weighted bounds for truncated energy | `Fluid.LerayMicro.Data.clipped_estimate` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Reduction`](../BoltzmannBlowup/Fluid/LerayMicro/Reduction.lean) | Strong convergence of the microscopic part from the velocity gap | `Fluid.LerayMicro.vanishes_of_gap` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Concentration`](../BoltzmannBlowup/Fluid/LerayMicro/Concentration.lean) | No concentration of the spatial energy density | `Fluid.LerayMicro.high_density_of_gap` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Tightness`](../BoltzmannBlowup/Fluid/LerayMicro/Tightness.lean) | Uniform velocity tightness on a time slab | `Fluid.LerayMicro.tight_of_gap` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Amplitude`](../BoltzmannBlowup/Fluid/LerayMicro/Amplitude.lean) | Relative changes of the square root | `Fluid.LerayMicro.Control.deviation_fibre` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Flights`](../BoltzmannBlowup/Fluid/LerayMicro/Flights.lean) | Uniform short flights with unrestricted velocities | `Fluid.LerayMicro.all_velocities_of_gap` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Main`](../BoltzmannBlowup/Fluid/LerayMicro/Main.lean) | Strong microscopic convergence in the Leray limit | `Fluid.LerayEntropy.Family.full_short` |
| [`BoltzmannBlowup.Fluid.LerayMicro.AmplitudeLimit`](../BoltzmannBlowup/Fluid/LerayMicro/AmplitudeLimit.lean) | Amplitude-weighted fluctuations vanish locally | `Fluid.LerayMicro.deviation_zero` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Weighted`](../BoltzmannBlowup/Fluid/LerayMicro/Weighted.lean) | Weighted truncation and large relative deviations | `Fluid.LerayMicro.weighted_zero` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Defect`](../BoltzmannBlowup/Fluid/LerayMicro/Defect.lean) | Maxwellian-weighted cutoff errors | `Fluid.LerayMicro.defect_limit` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Linearised`](../BoltzmannBlowup/Fluid/LerayMicro/Linearised.lean) | Bounded renormalisations of the fluctuation | `Fluid.LerayMicro.linear_error` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Fibre`](../BoltzmannBlowup/Fluid/LerayMicro/Fibre.lean) | Velocity fibres of finite-entropy families | `Fluid.LerayMicro.fibre_ae` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Observable`](../BoltzmannBlowup/Fluid/LerayMicro/Observable.lean) | Uniform weighted bounds for projected observables | `Fluid.LerayMicro.cost_uniform` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Strong`](../BoltzmannBlowup/Fluid/LerayMicro/Strong.lean) | Strong approximation by the hydrodynamic projection | `Fluid.LerayMicro.spatial_fluct` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Multiplier`](../BoltzmannBlowup/Fluid/LerayMicro/Multiplier.lean) | The first factor of the renormalised source | `Fluid.LerayMicro.Source.first_scaled` |
| [`BoltzmannBlowup.Fluid.LerayMicro.MixedCost`](../BoltzmannBlowup/Fluid/LerayMicro/MixedCost.lean) | The quadratic remainder in the renormalised source | `Fluid.LerayMicro.Source.mixed_zero` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Factors`](../BoltzmannBlowup/Fluid/LerayMicro/Factors.lean) | Square bounds for the six terms of the defect | `Fluid.LerayMicro.Source.cut_first` |
| [`BoltzmannBlowup.Fluid.LerayMicro.PairError`](../BoltzmannBlowup/Fluid/LerayMicro/PairError.lean) | A square bound for the factor paired with the collision rate | `Fluid.LerayMicro.Source.error_bound` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Budget`](../BoltzmannBlowup/Fluid/LerayMicro/Budget.lean) | Decay of the integrated error budget | `Fluid.LerayMicro.Source.budget_small` |
| [`BoltzmannBlowup.Fluid.LerayMicro.SourceExpansion`](../BoltzmannBlowup/Fluid/LerayMicro/SourceExpansion.lean) | Expansion around the two conserved factors | `Fluid.LerayMicro.Source.expand` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Dissipative`](../BoltzmannBlowup/Fluid/LerayMicro/Dissipative.lean) | The small coefficient in front of the collision production | `Fluid.LerayMicro.Source.error_integral` |
| [`BoltzmannBlowup.Fluid.LerayMicro.DefectFibre`](../BoltzmannBlowup/Fluid/LerayMicro/DefectFibre.lean) | Cancellation and integration on a single physical fibre | `Fluid.LerayMicro.Source.fibre_bound` |
| [`BoltzmannBlowup.Fluid.LerayMicro.SourceBound`](../BoltzmannBlowup/Fluid/LerayMicro/SourceBound.lean) | Measurability and integrability of the conservation defect | `Fluid.LerayMicro.Source.source_bound` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Source`](../BoltzmannBlowup/Fluid/LerayMicro/Source.lean) | Vanishing local conservation defects | `Fluid.LerayEntropy.Family.defect` |
| [`BoltzmannBlowup.Fluid.LerayMicro.AcousticEnergy`](../BoltzmannBlowup/Fluid/LerayMicro/AcousticEnergy.lean) | Acoustic energy on every time slice | `Fluid.LerayEntropy.Family.acoustic_energy` |
| [`BoltzmannBlowup.Fluid.LerayMicro.MomentFibre`](../BoltzmannBlowup/Fluid/LerayMicro/MomentFibre.lean) | Velocity integration in the acoustic endpoint terms | `Fluid.LerayMicro.Endpoint.fibre` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Moment`](../BoltzmannBlowup/Fluid/LerayMicro/Moment.lean) | Approximation of the acoustic endpoint terms | `Fluid.LerayEntropy.Family.moment` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Local`](../BoltzmannBlowup/Fluid/LerayMicro/Local.lean) | The endpoint pairing on a bounded observation region | `Fluid.LerayMicro.MomentBalance.trace_error` |
| [`BoltzmannBlowup.Fluid.LerayMicro.StaticProbe`](../BoltzmannBlowup/Fluid/LerayMicro/StaticProbe.lean) | Evaluation of the renormalised moment balance | `Fluid.LerayMicro.MomentBalance.rhs_scalar` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Balance`](../BoltzmannBlowup/Fluid/LerayMicro/Balance.lean) | The static moment balance for the acoustic system | `Fluid.LerayEntropy.Family.balance` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Uniform`](../BoltzmannBlowup/Fluid/LerayMicro/Uniform.lean) | Uniform control of sources against fixed static tests | `Fluid.LerayMicro.Acoustic.error_bound` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Observed`](../BoltzmannBlowup/Fluid/LerayMicro/Observed.lean) | The observable acoustic pairing | `Fluid.LerayMicro.Acoustic.pairing_error` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Generator`](../BoltzmannBlowup/Fluid/LerayMicro/Generator.lean) | The acoustic generator in the four static balances | `Fluid.LerayMicro.Acoustic.observed_eq` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Acoustic`](../BoltzmannBlowup/Fluid/LerayMicro/Acoustic.lean) | The renormalised family satisfies the acoustic estimates | `Fluid.LerayEntropy.Family.acoustic` |
| [`BoltzmannBlowup.Fluid.LerayMicro.CurrentGap`](../BoltzmannBlowup/Fluid/LerayMicro/CurrentGap.lean) | The physical current on all time slices | `Fluid.LerayMicro.Physical.gap_meas` |
| [`BoltzmannBlowup.Fluid.LerayMicro.CurrentSlab`](../BoltzmannBlowup/Fluid/LerayMicro/CurrentSlab.lean) | The actual and linearised currents on global solutions | `Fluid.LerayMicro.Physical.gap_limit` |
| [`BoltzmannBlowup.Fluid.LerayMicro.CurrentVector`](../BoltzmannBlowup/Fluid/LerayMicro/CurrentVector.lean) | Strong convergence of the vector velocity | `Fluid.LerayMicro.Physical.projected_limit` |
| [`BoltzmannBlowup.Fluid.LerayMicro.Current`](../BoltzmannBlowup/Fluid/LerayMicro/Current.lean) | Strong local convergence of the physical current | `Fluid.LerayEntropy.Convergence.current_strong` |

<a id="kinetic-support"></a>

## Shared kinetic helpers

These 28 modules provide the 94 auxiliary declarations used by the
fluid library. The [regular gas](#fluid-regular), [pulse data](#fluid-inverse)
and [solution classes](#fluid-statements) are specific to the constant
collision kernel in the manuscript.

<a id="support-geometry"></a>

### Velocity weights and collisions

`Fluid.Basic` uses the Euclidean velocity space, sphere probability
measure and elastic collision geometry. The radial integration formulas
enter the [gain estimates](#fluid-gain).

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Conventions`](../BoltzmannBlowup/Conventions.lean) | Velocity space, the gas and the Japanese bracket | `bracket` |
| [`BoltzmannBlowup.Data.Analytic`](../BoltzmannBlowup/Data/Analytic.lean) | Positivity and analyticity of the velocity weight | `bracket_contDiff` |
| [`BoltzmannBlowup.Data.GaussianIntegrals`](../BoltzmannBlowup/Data/GaussianIntegrals.lean) | Mass of the standard Gaussian | `spatial_half_gaussian_integral` |
| [`BoltzmannBlowup.Collision.Geometry`](../BoltzmannBlowup/Collision/Geometry.lean) | Collision invariants and the outgoing velocity weights | `shifted_energy` |
| [`BoltzmannBlowup.Collision.Measure`](../BoltzmannBlowup/Collision/Measure.lean) | Product of partner volume and normalised surface measure | `collisionMeasure` |
| [`BoltzmannBlowup.Conservation.Polar`](../BoltzmannBlowup/Conservation/Polar.lean) | Probability normalisation and the polar integration formula | `scattering_probability` |
| [`BoltzmannBlowup.Collision.GainSymmetry`](../BoltzmannBlowup/Collision/GainSymmetry.lean) | Invariance under reversal of the outgoing direction | `measurePreserving_scattering_neg` |
| [`BoltzmannBlowup.Collision.OriginFrame`](../BoltzmannBlowup/Collision/OriginFrame.lean) | Coordinates parallel and perpendicular to a unit vector | `exists_frame` |
| [`BoltzmannBlowup.Collision.RadialFrame`](../BoltzmannBlowup/Collision/RadialFrame.lean) | Cylindrical formula for axial integrals | `lintegral_axial` |
| [`BoltzmannBlowup.Collision.RadialSphere`](../BoltzmannBlowup/Collision/RadialSphere.lean) | Uniform distribution of the axial projection | `lintegral_scattering_inner` |
| [`BoltzmannBlowup.Collision.RadialChange`](../BoltzmannBlowup/Collision/RadialChange.lean) | Jacobian for the incoming partner at fixed scattering direction | `lintegral_postW_fixed` |
| [`BoltzmannBlowup.Collision.Radial`](../BoltzmannBlowup/Collision/Radial.lean) | Radial kernel for the outgoing partner | `lintegral_postW_radial` |

<a id="support-transport"></a>

### Transport and changes of variables

The cylinder bound controls the velocity support of the pulse. The shear
and velocity exchange identities preserve the integrals in the energy and
entropy arguments.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Characteristics.Cylinder`](../BoltzmannBlowup/Characteristics/Cylinder.lean) | Volume in a cylinder with arbitrary axis | `cylinder_volume` |
| [`BoltzmannBlowup.Conservation.Transport`](../BoltzmannBlowup/Conservation/Transport.lean) | Free transport preserves phase volume | `measurePreserving_flight_shear` |
| [`BoltzmannBlowup.Conservation.Exchange`](../BoltzmannBlowup/Conservation/Exchange.lean) | Exchange of the incoming and outgoing velocity pairs | `lintegral_collision_exchange` |

<a id="support-regularity"></a>

### Regularity and derivative tests

Mixed differences, differentiation under integrals and time integration
enter the [regular background](#fluid-regular) and the
[classical solution](#fluid-classical). In §6, `Fluid.Conclusion.Axis`
uses the mean value formula in `Spatial.MVT` to recover a second
derivative from the central difference.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Data.Chain`](../BoltzmannBlowup/Data/Chain.lean) | Mixed derivatives in phase space and their operator norms | `InitialChain.uniform_norm_family` |
| [`BoltzmannBlowup.Regularity.Weights`](../BoltzmannBlowup/Regularity/Weights.lean) | Mixed differences, the phase radius and Gaussian decay | `Regular.poly_exp` |
| [`BoltzmannBlowup.Regularity.SharpWeights`](../BoltzmannBlowup/Regularity/SharpWeights.lean) | Comparison of the velocity bracket and the norm | `Regular.bracket_le_norm` |
| [`BoltzmannBlowup.Regularity.Geometry`](../BoltzmannBlowup/Regularity/Geometry.lean) | Incoming and outgoing collision maps | `Regular.Split` |
| [`BoltzmannBlowup.Regularity.Data`](../BoltzmannBlowup/Regularity/Data.lean) | Control of mixed differences by derivatives | `Regular.mixed_mvt` |
| [`BoltzmannBlowup.Regularity.Difference`](../BoltzmannBlowup/Regularity/Difference.lean) | Algebra and integration of mixed differences | `Regular.diff_integral` |
| [`BoltzmannBlowup.Regularity.PhaseDyadic`](../BoltzmannBlowup/Regularity/PhaseDyadic.lean) | A linear approximation from dyadic second differences | `Regular.linear_remainder` |
| [`BoltzmannBlowup.Regularity.PhaseDerivative`](../BoltzmannBlowup/Regularity/PhaseDerivative.lean) | Continuity of the derivative along a line | `Regular.continuous_line_deriv` |
| [`BoltzmannBlowup.Regularity.PartialPhase`](../BoltzmannBlowup/Regularity/PartialPhase.lean) | Continuous partial derivatives of a linear family | `Regular.LinearFamily.phase_rule` |
| [`BoltzmannBlowup.Regularity.Partial`](../BoltzmannBlowup/Regularity/Partial.lean) | Joint regularity on a closed time interval | `Regular.regular_family` |
| [`BoltzmannBlowup.Regularity.Lifting`](../BoltzmannBlowup/Regularity/Lifting.lean) | Differentiation under the collision integral | `Regular.Representation.differentiate` |
| [`BoltzmannBlowup.Regularity.TimeFTC`](../BoltzmannBlowup/Regularity/TimeFTC.lean) | Time calculus for the differentiated characteristic equation | `Regular.integral_time_deriv` |
| [`BoltzmannBlowup.Spatial.MVT`](../BoltzmannBlowup/Spatial/MVT.lean) | Derivative and endpoint tests for finite differences | `axisDelta_mvt` |

<a id="topic-verification"></a>

## Root and verification modules

| Module | Role |
| --- | --- |
| [`BoltzmannBlowup`](../BoltzmannBlowup.lean) | Library entry point |
| [`Challenge`](../Challenge.lean) | Standalone Mathlib statement, in a separate Lake target |
| [`Solution`](../Solution.lean) | Proved statement `BoltzmannBlowupChallenge.finite_time_singularities` |
| [`Check`](../Check.lean) | Type checks for selected declarations |
| [`CheckDecls`](../CheckDecls.lean) | The executable that resolves names cited by the blueprint |
| [`BoltzmannBlowup.AxiomAudit`](../BoltzmannBlowup/AxiomAudit.lean) | Transitive dependencies of the [audited declarations](../scripts/audited-declarations.txt) |
