# Deviations from the manuscript

[*Finite-time singularities for the Boltzmann equation in the whole space: prescribing a Navier–Stokes blow-up profile*](https://github.com/lukasniebel/Boltzmann_blowup/blob/fluid/manuscript/Boltzmann-singularity-fluid.tex) with SHA-256 `adf5b09cfa0fe437456c5cbe2ce10ac07ccbc268df34d1a74a224f267ca88466`.

The [standalone theorem](#f-b-challenge) covers Theorem 1 and Remarks 2–4.
Its proof uses the [Gaussian construction](#fluid-proof-3) of the manuscript.
The [compact cutoff](CORRESPONDENCE.md#compact-pulses) gives an alternative
construction. Only the application following Remark 2 assumes the
[Alpöge–Buckmaster trajectory and estimates](#f-b-input). The
[nonzero example with zero limiting velocity](#f-c1-3) holds unconditionally.

## How to read an entry

The [proof map](CORRESPONDENCE.md) refers to entries by their stable identifiers. **Paper** describes the statement or
argument in the manuscript. **Lean** identifies its formal version.
The prefix `Fluid.` denotes `BoltzmannBlowup.Fluid.`. Short names in
Part C are relative to that namespace. **Effect** classifies the change.
A *different form* changes how a claim is expressed, a *different route*
changes its proof, and a *choice* fixes a convention or supplies auxiliary
infrastructure. *Stronger* indicates an additional conclusion or a larger
range. *Not formalised* marks material outside the scope of this proof.
Statements without an entry follow the paper up to the conventions in Part A.

- [A · Standing conventions and modelling choices](#standing-conventions)
- [B · Main results and the comparison statement](#headline)
  - [Theorem 1 and Remarks 2–4](#f-b-flow)
  - [The six clauses of the standalone theorem](#f-b-challenge)
- [C · Estimates and arguments by section](#arguments)
  - [§1 · Similarity coordinates and hypothesis (H)](#fluid-proof-1)
  - [§2 · Regular solution](#fluid-proof-2)
  - [§3 · Inverse problem](#fluid-proof-3)
  - [§4 · Gain term](#fluid-proof-4)
  - [§5 · Perturbation](#fluid-proof-5)
  - [§6 · Proof of Theorem 1](#fluid-proof-6)
  - [§6 · Trace at the focus](#fluid-proof-7)
  - [§6 · Global continuation and the Leray limit](#fluid-proof-8)
- [D · Not formalised](#scope)
  - [External trajectory and numerical certificate](#f-d-input)
  - [Literature and the rapid-decay question](#f-d-context)
- [E · Additional results in Lean](#additional)

<a id="standing-conventions"></a>

## A · Standing conventions and modelling choices

<a id="f-a-variables"></a>

### F-A-Variables · The gas and the time intervals ((1.1), `eq:BE`)

**Paper**

The density is a function of time, position and velocity on a specified time interval. The time of concentration can be a singular slice of the equation.

**Lean**

`Fluid.Field`, `Fluid.Phase`, `Fluid.freeX` in [Basic](BoltzmannBlowup/Fluid/Basic.lean) use Euclidean three-space and real time. Fields are functions on the whole ambient domain. Every solution predicate restricts its assertions to the stated slab. A time derivative on a closed interval uses the derivative within that interval. The initial derivative is from the right. The alternatives use a Boolean, with `false` for concentration and `true` for bounded density.

**Effect**

*choice*. Values supplied outside a slab have no effect on the equations or limits there.

<a id="f-a-moments"></a>

### F-A-Moments · Values, integrals and exceptional points (Theorem 1(i), (iv))

**Paper**

Integrating in velocity gives the local density and current. The trace at the focus controls a weighted phase integral.

**Lean**

`Fluid.rho`, `Fluid.current`, `Fluid.phaseNorm` in [Basic](BoltzmannBlowup/Fluid/Basic.lean) use real or vector integrals. Their estimates supply integrability, since the value returned by a totalised integral alone gives no such information. `Fluid.FocusTrace.Infinite`, `Fluid.FocusTrace.Result.density_integrable_iff`, `Fluid.FocusTrace.Observed.current_integrable_iff` in [FocusTrace/Basic](BoltzmannBlowup/Fluid/FocusTrace/Basic.lean), [FocusTrace/Endpoint](BoltzmannBlowup/Fluid/FocusTrace/Endpoint.lean) settle the exceptional velocity slices with nonnegative extended integrals. The full phase-space continuity statement uses an integral over both variables.

**Effect**

*different form*. The space-integrated trace includes the focusing time. Pointwise claims about the current limit concern earlier times. Neither claim requires assigning a finite moment at a divergent slice.

<a id="f-a-norm"></a>

### F-A-Norm · Euclidean tensor norms and weak derivatives (`eq:profile`, `eq:match`)

**Paper**

The norm of X is the sum of the spatial L⁶ norm and the L² norm of the gradient. The velocity error in part (iv) is measured in H¹ on each ball.

**Lean**

`Fluid.CompactProfile.MatrixX`, `Fluid.CompactProfile.matrixGraph_closed` in [CompactProfile/Matrix](BoltzmannBlowup/Fluid/CompactProfile/Matrix.lean) realise the weak derivative graph with the Euclidean norm on its matrix component. `Fluid.MatrixNorm.full_le_size`, `Fluid.MatrixNorm.size_le_full`, `Fluid.MatrixNorm.tensor_entries` in [MatrixNorm/Basic](BoltzmannBlowup/Fluid/MatrixNorm/Basic.lean) compare this with the sum of three column norms used in estimates. `Fluid.MatrixNorm.H1`, `Fluid.LocalH1.h1_graph`, `Fluid.Rough.Local.h1_graph` in [MatrixNorm/Ball](BoltzmannBlowup/Fluid/MatrixNorm/Ball.lean), [MatrixNorm/Convergence](BoltzmannBlowup/Fluid/MatrixNorm/Convergence.lean) give the strong Hilbert norm formulation on balls.

**Effect**

*different form*. The global gradient norms differ by at most a factor of √3. The literal norms satisfy the same limits and growth exponents. The formalisation includes the equivalence of the corresponding path compactness conditions.

<a id="headline"></a>

## B · Main results and the comparison statement

<a id="f-b-flow"></a>

### F-B-Flow · Which fluid trajectories suffice ((1.2), `eq:NS`)

**Paper**

The viscosity is two. The initial field is smooth and compactly supported. The velocity is continuous in each Sobolev space on every closed time slab ending before the terminal time.

**Lean**

`Fluid.ClassicalFlow`, `Fluid.SobolevSlab` in [Pressure/Basic](BoltzmannBlowup/Fluid/Pressure/Basic.lean) use classical spatial representatives with this continuity, the pointwise equation on the open interval and a pressure with no prescribed decay. `Fluid.DistributionalFlow`, `Fluid.distributionalFlow_iff_classicalFlow`, `Fluid.distributionalFlow_iff_NS` in [WeakNS/Basic](BoltzmannBlowup/Fluid/WeakNS/Basic.lean), [WeakNS/Main](BoltzmannBlowup/Fluid/WeakNS/Main.lean) also permit the distributional momentum identity against compact solenoidal tests. The pressure construction supplies the stronger regularity used in the proof.

**Effect**

*different form*. The standalone statement uses the classical equation. The library proves that, with the given spatial regularity, the distributional and strong versions single out the same trajectories. No pressure bound or choice of additive constant is an extra input.

<a id="f-b-equation"></a>

### F-B-Equation · Characteristics, Eulerian transport and regularity (Theorem 1, `eq:BE`)

**Paper**

The density is strictly positive, bounded and jointly continuously differentiable, with smooth phase slices on the half-open pre-focusing slab. All initial phase derivatives through order three are bounded.

**Lean**

`Fluid.Initial`, `Fluid.ClassicalSolution` in [Statement](BoltzmannBlowup/Fluid/Statement.lean) state these conditions with a characteristic derivative and absolute integrability of the collision terms. `Fluid.ClassicalSolution.pde_integral`, `Fluid.ClassicalSolution.pde_zero`, `Fluid.ClassicalSolution.continuousOn_collision` in [Eulerian/Collision](BoltzmannBlowup/Fluid/Eulerian/Collision.lean), [Eulerian/Equation](BoltzmannBlowup/Fluid/Eulerian/Equation.lean), [Eulerian/Continuity](BoltzmannBlowup/Fluid/Eulerian/Continuity.lean) recover the equation at fixed position, including the right derivative at the initial boundary.

**Effect**

*different form*. The line derivative and the spatial derivative determine the time derivative pointwise. Velocity decay of every initial phase derivative is uniform on each spatial ball.

<a id="f-b-trace"></a>

### F-B-Trace · Strong trace and entropy (Theorem 1(i), Remark 3)

**Paper**

The fluctuation is continuous up to the focus in the phase L¹ norm with weight V². The entropy identity holds up to that time.

**Lean**

`Fluid.Moments.Trace`, `Fluid.Continued` in [Moments/Basic](BoltzmannBlowup/Fluid/Moments/Basic.lean), [Statement](BoltzmannBlowup/Fluid/Statement.lean) include the mild identity, the time continuity of the fluctuation and the entropy balance. `Fluid.GaussianPulse.Realization`, `Fluid.GaussianPulse.eventually_realizes` in [GaussianPulse/Construction/Result](BoltzmannBlowup/Fluid/GaussianPulse/Construction/Result.lean), [GaussianPulse/Construction/Realization](BoltzmannBlowup/Fluid/GaussianPulse/Construction/Realization.lean) retain the same solution and the full balance on a strictly longer interval. For the exceptional velocity integrals see [F-A-Moments](#f-a-moments).

**Effect**

*stronger*. The continuation is part of the construction. Absolute integrability of the collision source along characteristics is stated where required, with integrable-in-time estimates that may fail at a single time.

<a id="f-b-sequence"></a>

### F-B-Sequence · One scale sequence for all choices (Theorem 1(i)–(ii), final sentence)

**Paper**

The two singular behaviours can each be prescribed along a sequence of positive Knudsen numbers tending to zero. There are also solutions smooth through the focusing time.

**Lean**

`Fluid.GaussianPulse.AtScale`, `Fluid.GaussianPulse.Selection`, `Fluid.GaussianPulse.exact_construction` in [GaussianPulse/Construction/Result](BoltzmannBlowup/Fluid/GaussianPulse/Construction/Result.lean), [GaussianPulse/Main](BoltzmannBlowup/Fluid/GaussianPulse/Main.lean) use the scales bₙ=(n+1)/(n+2) and a tolerance 1/(n+1). For each n the regular family exists for all sufficiently small positive ε, uniformly over the temperature parameter. One strictly decreasing sequence works for both branches and for the regular choice at a common zero parameter. At each n the shorter slab ends at bₙ²T. The longer one ends at the minimum of T+1 and (T+T/bₙ²)/2.

**Effect**

*stronger*. The regular family, its heat seed, the exact plane packets and the upper truncations are retained. All three sequences have the same limiting fluid initial data, scaled entropy and earlier-slab current.

<a id="f-b-matching"></a>

### F-B-Matching · Full current and its growth rate (Theorem 1(iii), (1.3), `eq:match`)

**Paper**

The rescaled current error tends to zero in X at fixed ε. The gradient norm has order $(T-t)^{-1/4}$.

**Lean**

`Fluid.Current.Output.rescaled_of_free`, `Fluid.Current.Output.matches` in [Current/Rescaled](BoltzmannBlowup/Fluid/Current/Rescaled.lean), [Conclusion/Rate](BoltzmannBlowup/Fluid/Conclusion/Rate.lean) first estimate the current error relative to the exponentially compensated pulse. `Fluid.Matches.matrix_graph`, `Fluid.Matches.matrix_rate`, `Fluid.Matches.matrix_tendsto_atTop` in [MatrixNorm/Limit](BoltzmannBlowup/Fluid/MatrixNorm/Limit.lean), [MatrixNorm/Growth](BoltzmannBlowup/Fluid/MatrixNorm/Growth.lean) give the limit, both inequalities and divergence in the Euclidean matrix convention. All estimates use the velocity integral of the whole gas.

**Effect**

*different form*. Two positive constants and an eventual bound express the two-sided rate. No divergence-free projection of the gas current enters this conclusion.

<a id="f-b-density"></a>

### F-B-Density · The second choice and its quantitative breakdown (Theorem 1(iv), Remark 3, `eq:diff`)

**Paper**

The bounded-density solution has rescaled density tending locally uniformly to one, local H¹ matching of the quotient and an unbounded third derivative. The remark gives a curvature lower bound along a sequence.

**Lean**

`Fluid.bounded_density_of_rate`, `Fluid.BoundedDensity.quotient_graph` in [Conclusion/Bounded](BoltzmannBlowup/Fluid/Conclusion/Bounded.lean), [MatrixNorm/Main](BoltzmannBlowup/Fluid/MatrixNorm/Main.lean) include the exact normalisation at the focus. `Fluid.GaussianPulse.unit_rate_series`, `Fluid.SecondDerivativeRate`, `Fluid.rate_of_windows`, `Fluid.AxisUnbounded.third` in [GaussianPulse/Curvature/Main](BoltzmannBlowup/Fluid/GaussianPulse/Curvature/Main.lean), [Statement](BoltzmannBlowup/Fluid/Statement.lean), [Conclusion/Curvature](BoltzmannBlowup/Fluid/Conclusion/Curvature.lean), [Conclusion/Axis](BoltzmannBlowup/Fluid/Conclusion/Axis.lean) give a point on the first axis within the closed ball of radius $h=2^{-n}$ at one of the two times $T-h^{371/192}$ or $T-h^{371/192}/2$, for every sufficiently large n. The lower bound there is $h^{-23/384}$ with coefficient one. Entry F-C6.2 explains how each construction obtains this coefficient.

**Effect**

*stronger*. The conclusion fixes the two possible times for each dyadic radius. The same field has both second- and third-order breakdown in every pre-focusing neighbourhood.

<a id="f-b-independent"></a>

### F-B-Independent · Prescribing a field with weak derivatives (Remark 2)

**Paper**

The trajectory on the earlier time slabs and the solenoidal target satisfying (H) can be prescribed independently.

**Lean**

`Fluid.RoughProfile`, `Fluid.RoughMatches`, `Fluid.RoughBoundedDensity` in [Rough/Basic](BoltzmannBlowup/Fluid/Rough/Basic.lean) take a representative and the columns of its weak spatial gradient, with distributional divergence zero. `Fluid.independent_rough`, `Fluid.global_rough_compact` in [Rough/Main](BoltzmannBlowup/Fluid/Rough/Main.lean), [CompactProfile/Main](BoltzmannBlowup/Fluid/CompactProfile/Main.lean) give the result using either finite nets or compact closure. `Fluid.Rough.regular_profile`, `Fluid.Rough.transfer` in [Rough/Net](BoltzmannBlowup/Fluid/Rough/Net.lean), [Rough/Transfer](BoltzmannBlowup/Fluid/Rough/Transfer.lean) justify the intermediate approximation by smooth fields.

For the Gaussian construction, `Fluid.Registry.weak` in [ChallengeStatement/Fluid/Main](BoltzmannBlowup/ChallengeStatement/Fluid/Main.lean) first applies
`Fluid.Rough.regular_profile` in [Rough/Net](BoltzmannBlowup/Fluid/Rough/Net.lean). It then uses `Fluid.GaussianPulse.global_independent` in [GaussianPulse/Main](BoltzmannBlowup/Fluid/GaussianPulse/Main.lean)
for the smooth approximation. `Fluid.Rough.transfer_matches`, `Fluid.Rough.transfer_bounded` in [Rough/Transfer](BoltzmannBlowup/Fluid/Rough/Transfer.lean)
recover the original weak target on those same gases.

The standalone predicates choose a solenoidal representative in
$\mathcal X$ at time zero as well. The windows in (H) see only
positive times since $0<r^2s\le4r^2<T$. If the target is specified
only on $(0,T)$, `Fluid.Registry.window_time`, `Fluid.Registry.hypothesis_congr`, `Fluid.Registry.independent_open`, `Fluid.Registry.weak_open` in [ChallengeStatement/Fluid/InitialTime](BoltzmannBlowup/ChallengeStatement/Fluid/InitialTime.lean)
set the initial target and its gradient to zero. This changes neither
the trajectory's initial datum nor any quantity in (H).

**Effect**

*different route*. Spatial convolution at a time-dependent scale produces a smooth target with asymptotically negligible rescaled error. The final statement returns to the original target. No smoothness or Navier–Stokes equation is imposed on that field.

<a id="f-b-input"></a>

### F-B-Input · The conditional application (after Remark 2, reference AB)

**Paper**

The application uses the whole-space conclusion of Alpöge and Buckmaster, Theorem 1.1 and (1.2)–(1.6), conditional on their profile hypothesis.

**Lean**

`Fluid.AlpogeBuckmaster`, `Fluid.RotatingProfile`, `Fluid.similarFlow` in [External/Input](BoltzmannBlowup/Fluid/External/Input.lean) specify a viscosity-one trajectory up to time one, its regularity on earlier slabs, the rotated relative periodicity and spatial decay of its profile, two-sided gradient growth and the quantitative homogeneous error with $0<\kappa<1/4$. `Fluid.Registry.input` in [ChallengeStatement/Fluid/Inputs](BoltzmannBlowup/ChallengeStatement/Fluid/Inputs.lean) translates the standalone version. `Fluid.AlpogeBuckmaster.compact_hypothesis`, `Fluid.conditional_example` in [CompactProfile/Main](BoltzmannBlowup/Fluid/CompactProfile/Main.lean), [MainTheorem](BoltzmannBlowup/Fluid/MainTheorem.lean) prove the change of viscosity, (H) and the existence of the three families at time one half given this input.

**Effect**

*different form*. The external premise is the trajectory and its asymptotics. It includes the earlier-slab Sobolev regularity of the cited construction. In Appendix A.2 of AB the bounds for mixed derivatives on compact earlier slabs give this continuity by integration in time. The implication from the profile hypothesis alone to that trajectory and the numerical certificate are outside the result, as detailed in [F-D-Input](#f-d-input). Theorem 1, the independent prescription, the explicit example and mild uniqueness are proved without this premise.

<a id="f-b-unique"></a>

### F-B-Unique · The class in the mild uniqueness statement (Remark 3)

**Paper**

Nonnegative mild solutions with continuous phase L¹ fluctuation and density in time L¹ of space L∞ are unique from the same data.

**Lean**

`Fluid.Uniqueness.Admissible`, `Fluid.Uniqueness.DensityBound`, `Fluid.Uniqueness.Same` in [Uniqueness/Basic](BoltzmannBlowup/Fluid/Uniqueness/Basic.lean) use a jointly measurable representative on the slab and an integrable time majorant for the spatial essential supremum of the density. The signed collision source is integrable along almost every free flight. The characteristic identity holds almost everywhere in phase space at each observation time. `Fluid.Uniqueness.of_perturbation`, `Fluid.Uniqueness.unique` in [Uniqueness/Trace](BoltzmannBlowup/Fluid/Uniqueness/Trace.lean), [Uniqueness/Main](BoltzmannBlowup/Fluid/Uniqueness/Main.lean) establish membership of the actual continuations and equality on each slice.

**Effect**

*different form*. The continuity is of the fluctuation after subtraction of the uniform Maxwellian. The density majorant may ignore null sets of times. The assertion concerns mild solutions in this class.

<a id="f-b-global"></a>

### F-B-Global · The limiting velocity of the continuations (Remark 4)

**Paper**

The global renormalised extensions are in the energy-matched regime of the incompressible limit. The limiting Leray velocity agrees with the prescribed velocity before the focusing time.

**Lean**

`Fluid.GaussianPulse.GlobalConclusion`, `Fluid.GaussianPulse.GlobalSelection`, `Fluid.GaussianPulse.Selection.global_selection_with` in [GaussianPulse/Continuation/Main](BoltzmannBlowup/Fluid/GaussianPulse/Continuation/Main.lean) give the same strictly increasing subsequence of indices for all three families. Their physical currents converge strongly in local space-time L¹ to the respective Leray velocities. `Fluid.Registry.leray` in [ChallengeStatement/Fluid/Global](BoltzmannBlowup/ChallengeStatement/Fluid/Global.lean) carries the weak continuity, global gradient bound, solenoidal momentum equation, strong initial trace and energy inequality from time zero to the standalone statement.

**Effect**

*stronger*. All three limits and all earlier times are included. The energy inequality here compares each time to zero. The theorem does not assert a strong energy inequality starting at every intermediate time or uniqueness of the post-focusing velocities.

<a id="f-b-challenge"></a>

### F-B-Challenge · Standalone theorem (Theorem 1 and Remarks 2–4)

**Paper**

Theorem 1 prescribes the same velocity for the fluid limit and the
terminal profile. Remark 2 separates these choices and gives an
unconditional example. The application after Remark 2 returns to a
single field under the external hypothesis. Remarks 3 and 4 concern
breakdown, continuation, uniqueness and the global fluid limit.

**Lean**

`BoltzmannBlowupChallenge.finite_time_singularities` in
[Solution](Solution.lean) proves the statement of [Challenge](Challenge.lean).
The [six clauses](CORRESPONDENCE.md#standalone-theorem) are in proof order.
`Fluid.Registry.same_field`, `Fluid.Registry.independent`, `Fluid.Registry.weak`,
`Fluid.Registry.example_zero` and `Fluid.Registry.application` in
[ChallengeStatement/Fluid/Main](BoltzmannBlowup/ChallengeStatement/Fluid/Main.lean)
use the Gaussian series of (3.4). Each prescription includes a single
decreasing sequence of Knudsen numbers for the two singular families
and the smooth comparison family. Their global continuations use a
[common subsequence](#f-b-global). `Fluid.Registry.unique` in
[ChallengeStatement/Fluid/Solutions](BoltzmannBlowup/ChallengeStatement/Fluid/Solutions.lean)
proves the separate uniqueness clause for the [mild class](#f-b-unique).

**Effect**

*choice*. The Mathlib-only statement packages all six results as one
conjunction. Clause 5 is an implication from the [stated input](#f-b-input).
The theorem leaves existence of that trajectory open.

<a id="arguments"></a>

## C · Estimates and arguments by section

<a id="fluid-proof-1"></a>

### §1 · Similarity coordinates and hypothesis (H) (`eq:profile`)

<a id="f-c1-1"></a>

#### F-C1.1 · Removal of the Knudsen parameter (§1.1, `eq:BE`)

**Paper**

For a fixed positive ε the transformation $F(\varepsilon^2 t,\varepsilon x,v)$ solves the unscaled equation.

**Lean**

`Fluid.toUnit`, `Fluid.Initial.unscaled`, `Fluid.ClassicalSolution.unscaled_pde` in [LerayEntropy/Unscaled](BoltzmannBlowup/Fluid/LerayEntropy/Unscaled.lean), [Eulerian/Main](BoltzmannBlowup/Fluid/Eulerian/Main.lean) prove the change of variables, including initial regularity. `Fluid.Concentrates.unscaled`, `Fluid.BoundedDensity.unscaled`, `Fluid.FluidConclusion.unscaled` in [LerayEntropy/UnscaledFocus](BoltzmannBlowup/Fluid/LerayEntropy/UnscaledFocus.lean) carry the singularities and the regular comparison to terminal time $T/\varepsilon^2$.

**Effect**

*stronger*. The conclusion keeps the same representatives and the alternatives at the transformed scale.

<a id="f-c1-2"></a>

#### F-C1.2 · Compactness of the window paths (§1.2, `eq:profile`)

**Paper**

Relative compactness gives a finite set of approximants uniformly in the scale. The lower limit of the rescaled gradient norm is positive.

**Lean**

`Fluid.CompactProfile.uniform_net_iff`, `Fluid.CompactProfile.matrix_compact_iff` in [CompactProfile/Net](BoltzmannBlowup/Fluid/CompactProfile/Net.lean), [CompactProfile/Literal](BoltzmannBlowup/Fluid/CompactProfile/Literal.lean) replace compact closure by arbitrarily fine finite nets taken from the paths themselves. `Fluid.CompactProfile.RelativeCompact.liminf_iff` in [CompactProfile/Liminf](BoltzmannBlowup/Fluid/CompactProfile/Liminf.lean) identifies the lower limit with an eventual positive lower bound in the presence of the compactness hypothesis. Evaluating the compact paths at one provides the needed upper bound.

**Effect**

*different form*. All scales from the open interval and both endpoints of the time window are retained. The standalone assumption uses compact closure and a positive lower limit literally.

<a id="f-c1-3"></a>

#### F-C1.3 · A nonzero example for every positive terminal time (§1.2, Remark 2)

**Paper**

An arbitrary nonzero smooth compactly supported solenoidal profile gives a self-similar target independent of the limiting trajectory.

**Lean**

`Fluid.Example.selfSimilar_profile` in [Example/SelfSimilar](BoltzmannBlowup/Fluid/Example/SelfSimilar.lean) verifies (H) for this construction. `Fluid.Example.swirl`, `Fluid.Example.swirl_div`, `Fluid.Example.swirl_nonzero`, `Fluid.Example.ns_zero` in [Example/Swirl](BoltzmannBlowup/Fluid/Example/Swirl.lean), [Example/Main](BoltzmannBlowup/Fluid/Example/Main.lean), [Example/Zero](BoltzmannBlowup/Fluid/Example/Zero.lean) instantiate the hypotheses with a radial multiple of a skew linear field and the zero fluid solution. `Fluid.Registry.example_zero` in [ChallengeStatement/Fluid/Main](BoltzmannBlowup/ChallengeStatement/Fluid/Main.lean) gives the full result in the standalone language.

**Effect**

*stronger*. There is an explicit witness without any singular Navier–Stokes input. In the zero-trajectory example the global current also converges in spatial $L^1$ on each ball uniformly over all nonnegative times, as described in [F-C7.7](#f-c7-7).

<a id="fluid-proof-2"></a>

### §2 · Preparation of the regular solution (`sec:regular`)

<a id="f-c2-1"></a>

#### F-C2.1 · Absorption of the expansion defect (§§2.1–2.2, `eq:approx`)

**Paper**

The norm in the comparison is $X=H^2_xL^2_v$. The spectral gap controls
the microscopic part of the error. The moment cancellations give
$\Pi R_0=0$, so its work can be absorbed in that dissipation.

**Lean**

`H2.collision_bound` in [HeatExpansion/H2](BoltzmannBlowup/Fluid/HeatExpansion/H2.lean)
proves the bilinear estimate at exactly two spatial derivatives.
`Spectral.gap` in [Spectral/Main](BoltzmannBlowup/Fluid/Spectral/Main.lean)
gives the jump estimate used in the second proof below. In the main comparison,
`Energy.velocity_absorption` in [Energy/Absorption](BoltzmannBlowup/Fluid/Energy/Absorption.lean)
instead uses the incoming and outgoing symmetric tensors $H=S_{\sqrt M,e}$
and $F=S_{f,g}$. Integrating the nonnegative square
$(H'+cF'-H)^2$ gives

$$
2\big(\langle e,\Gamma(\sqrt M,e)\rangle+c\langle e,\Gamma(f,g)\rangle\big)
  \le c^2\|f\|_2^2\|g\|_2^2.
$$

`Thermal.Profile.Point.Compatible.linear_preimage` in [HeatExpansion/Point](BoltzmannBlowup/Fluid/HeatExpansion/Point.lean)
exhibits a polynomial $Z$ such that

$$
\partial_t g_0+v\cdot\nabla g_1=\mathcal L(\sqrt M Z).
$$

The cubic and quartic tensors in [Expansion/Eigenvalues](BoltzmannBlowup/Fluid/Expansion/Eigenvalues.lean)
account for the momentum equation. The transported temperature also
requires the radial and degree-five modes in [HeatExpansion/Scalar](BoltzmannBlowup/Fluid/HeatExpansion/Scalar.lean)
and [HeatExpansion/Quintic](BoltzmannBlowup/Fluid/HeatExpansion/Quintic.lean).
This places the full residual except $\varepsilon\partial_t g_1$ in
collision form. The vanishing projection is also proved directly for
every differentiated leading defect in `Thermal.Profile.uniform`.

`Energy.comparison` in [Energy/Comparison](BoltzmannBlowup/Fluid/Energy/Comparison.lean)
sums over spatial words of length at most six. Three derivatives
remain available for pointwise control of the shorter factor of each
product. Writing $\mathcal E=\|g-g_0-\varepsilon g_1\|_{H^6_xL^2_v}^2$,
the integrated estimate while $\mathcal E\le1$ is
$\mathcal E'\le C(\mathcal E+\varepsilon^2)$ for the exact profiles,
with $\mathcal E(0)=O(\varepsilon^2)$.

The manuscript's estimate in $X=H^2_xL^2_v$ is also proved.
`GapEnergy.thermal_differential` in [GapEnergy/Thermal](BoltzmannBlowup/Fluid/GapEnergy/Thermal.lean)
uses the gap with the actual residuals $R_0$ and $R_1$. Writing
$E=\|g-g_0-\varepsilon g_1\|_X$ and $Z=\|(1-\Pi)(g-g_0-\varepsilon g_1)\|_X$,
it proves

$$
\tfrac12(E^2)' + c\varepsilon^{-2}Z^2
 \le C(\varepsilon^{-1}(E+E^2)Z+Z+\varepsilon E).
$$

`GapEnergy.approximate_mild` in [GapEnergy/Main](BoltzmannBlowup/Fluid/GapEnergy/Main.lean)
uses this estimate to prove (2.1) with the same preparation, regularity
and positivity requirements. It identifies the physical solution with
its mild trajectory in $X$. The proof uses higher spatial regularity
to justify differentiation of the smooth representatives. The stability
inequality itself uses only the second-order norm.

**Effect**

*different route*. The collision-form argument in the main construction
and the spectral-gap argument give the same regular preparation. Both
use the common characteristic construction for the smooth family.

<a id="f-c2-2"></a>

#### F-C2.2 · Positive evolution and continuation (§2.2)

**Paper**

The proof uses local existence in the fluctuation space, continuation
by its norm and a gain and loss iteration for positivity.

**Lean**

The local theory in $H^2_x L^2_v$ and its nonnegativity estimate are given in [F-C2.10](#f-c2-10). For the smooth prepared family we also need a strict lower bound on the entire slab.

In free coordinates set $Y(t,y,v)=(G/\sqrt M)(t,y+tv/\varepsilon,v)$.
`Regular.truncated_solution` in [Regular/Truncated](BoltzmannBlowup/Fluid/Regular/Truncated.lean)
clips the input values to $[0,B]$ in the source. Its Lipschitz constant
is at most $L=4B\varepsilon^{-2}\int\sqrt M$. The integral operator is a
contraction in the supremum norm with weight $\exp(-2Lt)$.
`Regular.Truncated.lower` in [Regular/Continuation](BoltzmannBlowup/Fluid/Regular/Continuation.lean)
compares the result with a positive exponentially attenuated initial
value. On every initial interval with $Y\le B$ the true equation holds
and [F-C2.2a](#f-c2-2a) supplies the regularity for comparison.

`Regular.gamma_self_linear` in [Regular/VelocityEstimate](BoltzmannBlowup/Fluid/Regular/VelocityEstimate.lean)
proves

$$
|\Gamma(f,f)(v)|\le\|f\|_\infty(2+5\|f\|_2^2).
$$

The farther of the two outgoing velocities from $v$ is at least
$\lvert v-w\rvert/2$ away. This restricts the radial integral for its
square to an interval with length equal to that displacement. The
resulting bound is twice the velocity square integral for each ordering.
Thus the velocity square bound from [F-C2.1](#f-c2-1) controls
the supremum of $Y$ independently of $B$. Choosing $B$ above this
bound by a fixed margin lets `Regular.Truncated.unclip` extend the
untruncated interval by uniform time increments.
`Regular.DataCore.evolution` in [Regular/Global](BoltzmannBlowup/Fluid/Regular/Global.lean)
applies the argument simultaneously to all admissible amplitudes.

**Effect**

*different route*. The construction directly yields a strictly positive
solution on the whole prescribed regular interval. The auxiliary
truncation disappears, and the original local Maxwellian at time zero
is retained.

<a id="f-c2-2a"></a>

#### F-C2.2a · Phase derivatives, time smoothness and (2.2) (`eq:background`)

**Paper**

Differentiate the contractive equation with respect to translated
free trajectories to get rapid velocity decay for all phase derivatives.
The spatial estimate for $G-M$ uses a truncated spatial weight,
a transport commutator and the polynomial gain estimate of §4.

**Lean**

With $w=v+b$ the outgoing arguments are translations by
$b_\pm=(b\pm |b|\sigma)/2$ in velocity and by
$-tb_\pm/\varepsilon$ in the material position.
`Regular.source_difference` in [Regular/DifferenceSource](BoltzmannBlowup/Fluid/Regular/DifferenceSource.lean)
bounds the order-$n$ mixed difference linearly in that same difference.
`Regular.DataCore.material_diffs` in [Regular/BoundedDifferences](BoltzmannBlowup/Fluid/Regular/BoundedDifferences.lean)
then propagates every order. The first two difference bounds give
differentiability with a quadratic remainder, and induction gives
all derivatives.

`Regular.weighted_source` in [Regular/WeightedProduct](BoltzmannBlowup/Fluid/Regular/WeightedProduct.lean)
uses the truncated phase weight $\min((1+\|(y,v)\|)^k,N)$ after
subtracting the equilibrium product. In the faster velocity term the
perturbation can carry the weight. In the other term a Gaussian absorbs
the extra polynomial from the shear. The constants are independent
of $N$. `Regular.Rapid.iterated` in [Regular/Interpolation](BoltzmannBlowup/Fluid/Regular/Interpolation.lean)
uses a variable step in the directional difference quotient to pass the
decay to every derivative. `Regular.Characteristic.smooth` in
[Regular/TimeRegularity](BoltzmannBlowup/Fluid/Regular/TimeRegularity.lean)
recovers time derivatives from the equation. The closure under
collision integrals uses simultaneous translations of both inputs.

**Effect**

*stronger*. For fixed $\varepsilon$ the full family is smooth through
both time endpoints, and $G-M$ and its phase derivatives decay faster
than any power of the joint phase norm. The prescribed spatial estimate
of (2.2) follows with weight $\langle x\rangle V^8$. Continuity in the
parameter holds in all polynomially weighted phase supremum norms on
differences of solutions. A temperature below one can give a thinner
Gaussian than $M$, so the lower estimate allows $ce^{-CV^2}$ throughout
the interval.

<a id="f-c2-3"></a>

#### F-C2.3 · Additional family with stationary temperature (`sec:regular`)

**Paper**

The main proof uses an advected temperature and shifted local Maxwellian
data, obtaining the order-$\varepsilon$ approximation (2.1).

**Lean**

The primary theorem `Thermal.background` in [Thermal/Main](BoltzmannBlowup/Fluid/Thermal/Main.lean)
uses exactly this preparation. The library also retains
`Regular.quadratic_background` in [Regular/Construction](BoltzmannBlowup/Fluid/Regular/Construction.lean).
Its data are $M(1+\varepsilon h+\varepsilon^2h^2)\ge3M/4$, with
$h=v\cdot U(0,x)+C(v)a\psi_R(x)$ for a large stationary plateau
$\psi_R(x)=\chi(x/R^2)$. The squared remainder in
`Expansion.approximation` in [Expansion/Approximation](BoltzmannBlowup/Fluid/Expansion/Approximation.lean)
is bounded by $K_R\varepsilon^2+\eta a^2$, where $\eta$ can be made
arbitrarily small before fixing $R$. The comparison constant is
independent of $R$ for sufficiently small $\varepsilon$ at that radius.

**Effect**

*choice*. This family gives a current error at most
$\sqrt\varepsilon/2$ and a density error relative to
$1-\varepsilon a\psi_R$ at most $\varepsilon\sqrt\varepsilon/2$.
It has the explicit sign margins $\varepsilon\sqrt\varepsilon/2$ and
a lower bound by a positive multiple of $M$. Estimate (2.1) and the
main background theorem use the exact temperature evolution.

<a id="f-c2-10"></a>

#### F-C2.10 · Preservation of nonnegativity for two spatial derivatives (§2.2, `eq:approx`)

**Paper**

The local $X=H^2_xL^2_v$ theory uses the Duhamel equation. A gain and
loss iteration establishes positivity by freezing the gain and the loss
coefficient at the preceding iterate.

**Lean**

`H2.local_existence`, `H2.uniqueness` and `H2.continuation` in
[HeatExpansion/H2Evolution](BoltzmannBlowup/Fluid/HeatExpansion/H2Evolution.lean)
give the local theory on the weak derivative graph.
`H2.Dynamics.solves_iff_mild` in
[HeatExpansion/H2Duhamel](BoltzmannBlowup/Fluid/HeatExpansion/H2Duhamel.lean)
passes between the Duhamel equation and the ordinary differential
equation in free coordinates.

For $m=\sqrt M$ and $G=M+\varepsilon m g$, physical nonnegativity
amounts to $g\ge-m/\varepsilon$. Put $P_\varepsilon g=\max(g,-m/\varepsilon)$,
$d=g-P_\varepsilon g$ and $D(g)=\|d\|_{L^2_{x,v}}^2$.
On each velocity slice the scaled source $N_\varepsilon(P_\varepsilon g)$ is
nonnegative wherever $d<0$, since the projected distribution vanishes
there. The velocity bilinear estimate bounds the difference of the two
sources. With the uniform velocity norm supplied by `H2.X.trace_bound` in
[HeatExpansion/H2PositiveView](BoltzmannBlowup/Fluid/HeatExpansion/H2PositiveView.lean),
`H2.Positive.phase_reaction` in
[HeatExpansion/H2PositivePhase](BoltzmannBlowup/Fluid/HeatExpansion/H2PositivePhase.lean)
therefore gives

$$
2\langle d,N_\varepsilon(g)\rangle_{L^2_{x,v}}\le C D(g).
$$

In free coordinates $w(t,x,v)=g(t,x+tv/\varepsilon,v)$ the defect
has the same value. Freeze the projection at time $t$. The function
$r\mapsto\|w(r)-P_\varepsilon w(t)\|_2^2$ equals $D(w(t))$ at $t$ and bounds
$D(w(r))$ from above. Its right derivative at $t$ is controlled by
the displayed estimate. Applying Grönwall's inequality,
`H2.Positive.defect_estimate` in
[HeatExpansion/H2PositiveRate](BoltzmannBlowup/Fluid/HeatExpansion/H2PositiveRate.lean)
gives $D(g(t))\le e^{C(t-s)}D(g(s))$ on every compact interval of
existence.

**Effect**

*different route*. The projection is used only in phase $L^2$.
`H2.nonnegative_slices` in
[HeatExpansion/H2Positive](BoltzmannBlowup/Fluid/HeatExpansion/H2Positive.lean)
proves nonnegativity for the continuous spatial representative at every
time and position, for almost every velocity. For the smooth prepared
family [F-C2.2](#f-c2-2) separately supplies a strictly positive
lower bound throughout the prescribed slab.

<a id="fluid-proof-3"></a>

### §3 · Prescribing the current by free transport (`sec:inverse`)

The [standalone proof](#f-b-challenge) uses the plane lift and the
Gaussian series with the parameters printed in the manuscript.
[F-C3.1](#f-c3-1)–[F-C3.4](#f-c3-4) describe the common
preparation. [F-C3.12](#f-c3-12)–[F-C3.14](#f-c3-14) follow the
Gaussian series through the limiting fluid velocities.
[F-C3.5](#f-c3-5)–[F-C3.11](#f-c3-11) document a second proof with a
compact phase cutoff. The two constructions use different internal scales.

<a id="f-c3-1"></a>

#### F-C3.1 · The joint right inverse and the construction used in the net ((3.1), `eq:lift`)

**Paper**

For a real solenoidal field with smooth compact joint Fourier
transform supported away from $k=0$, (3.1) specifies a spatial
Fourier transform on $k\cdot z=\omega$. Its transverse profile
has second moment one and compact support inside $(1,2)$.

**Lean**

`JointLift.joint_lift` in [JointLift/Main](BoltzmannBlowup/Fluid/JointLift/Main.lean)
gives a packet for the prescribed field and the equality
`JointLift.PlaneIdentity` at every admissible scale. Continuity
and integrability of the field are explicit for pointwise Fourier
inversion. `JointLift.joint_lift_schwartz` assumes only
solenoidality and the joint Fourier support condition on a real
Schwartz field. `JointLift.planePacket_of_synthesis` in
[JointLift/PlanePacket](BoltzmannBlowup/Fluid/JointLift/PlanePacket.lean)
also gives the real part of any smooth compact transverse synthesis
away from zero spatial frequency.

The profile `JointLift.Plane.profile` in
[JointLift/Profile](BoltzmannBlowup/Fluid/JointLift/Profile.lean)
is obtained by differentiating a normalised bump in the squared
transverse radius. Integration by parts in velocity gives both
moments. The proof uses the $2\pi$ character internally, and
`JointLift.Spectrum.planePacket_formula` in
[JointLift/Formula](BoltzmannBlowup/Fluid/JointLift/Formula.lean)
returns the unnormalised negative phases and the coefficient
$|k|/(2\pi K^4)$ of (3.1).

**Effect**

*different route*. `Fluid.PlaneApprox.mixture`, `Fluid.PlaneApprox.approximation` in [PlaneApprox/Main](BoltzmannBlowup/Fluid/PlaneApprox/Main.lean)
first approximate the prescribed current by a finite sum of separated
fields. The joint transform of the entire sum has compact support off
the time axis. Applying (3.1) to this sum changes neither the current
nor its error estimate. `Fluid.Lift.approximation` in [Lift/Main](BoltzmannBlowup/Fluid/Lift/Main.lean) gives a companion proof
using a radial primitive in all three velocity variables. This
alternative also admits joint data via `Fluid.JointLift.Spectrum.packet` in [JointLift/Packet](BoltzmannBlowup/Fluid/JointLift/Packet.lean).

<a id="f-c3-2"></a>

#### F-C3.2 · Derivatives of the lift ((3.2), `eq:liftdecay`)

**Paper**

The transverse and longitudinal decay estimate holds after
ordinary phase derivatives and any fixed number of joint
rotations and dilations.

**Lean**

`JointLift.average_bound` and `JointLift.average_joint_bound` in
[JointLift/Decay](BoltzmannBlowup/Fluid/JointLift/Decay.lean)
retain the transverse factor and give $\langle y/K\rangle^{-L}$.
The line integral along $y-tz$ supplies the fourth inverse power
of $K$. `JointLift.Plane.weight_le` in
[JointLift/Axial](BoltzmannBlowup/Fluid/JointLift/Axial.lean)
converts this into the printed longitudinal factor.

`PacketJets.joint_lift` and `PacketJets.joint_lift_schwartz` in
[PacketJets/Plane](BoltzmannBlowup/Fluid/PacketJets/Plane.lean)
give (3.1) together with `PacketJets.Mixed` in
[PacketJets/Generator](BoltzmannBlowup/Fluid/PacketJets/Generator.lean).
This controls ordinary derivatives of any order after any ordered
product of generators
$(My+a_y)\cdot\nabla_y+(Mz+a_z)\cdot\nabla_z$.
The corresponding bounds for the radial constructions are
`PacketJets.spectrum_mixed` and `PacketJets.separated_mixed` in
[PacketJets/Average](BoltzmannBlowup/Fluid/PacketJets/Average.lean).

**Effect**

*stronger*. The full scaled bracket gives (3.2) with the same
constant. Skew matrices give rotations and the identity gives
dilations. General matrices and translations in both variables
are also allowed, in any fixed order.

<a id="f-c3-3"></a>

#### F-C3.3 · Preparation of the Fourier projection ((3.3), `eq:net`)

**Paper**

The finite net is approximated by removing small and large
frequencies, smoothing and projecting onto $k^\perp$. Smooth time
partitions and a temporal frequency cutoff give the time estimate.

**Lean**

`exists_compact_X` in [Space/Compact](BoltzmannBlowup/Fluid/Space/Compact.lean) first cuts the spatial field off in physical
space. `Lift.projection_error` in [Lift/ProjectionError](BoltzmannBlowup/Fluid/Lift/ProjectionError.lean) bounds the error of each derivative
by the discarded frequencies and the divergence of the compact
approximation. `Lift.spatial_density` in [Lift/SpatialDensity](BoltzmannBlowup/Fluid/Lift/SpatialDensity.lean) uses this and `sobolev_X`.
`Lift.interpolate` in [Lift/Partition](BoltzmannBlowup/Fluid/Lift/Partition.lean) and `Lift.time_density` in [Lift/TimeDensity](BoltzmannBlowup/Fluid/Lift/TimeDensity.lean) give a finite sum
with real time coefficients and global time weight $1+s^2$.
`Fluid.PlaneApprox.separated_spectrum`, `Fluid.PlaneApprox.separated_support` in [PlaneApprox/Spectrum](BoltzmannBlowup/Fluid/PlaneApprox/Spectrum.lean)
give the support conditions on each summand. Finite addition preserves
both reality and the exclusion of zero spatial frequency.

**Effect**

*different route*. All Fourier operations act on Schwartz functions.
Membership in $L^6$ and square integrability of the derivatives
suffice for the original smooth solenoidal field.

<a id="f-c3-4"></a>

#### F-C3.4 · Diagonal allowance and internal scales (§3.2, `eq:net`, `eq:pulse`)

**Paper**

The diagonal refinement makes the lift constants $r_n^{-o(1)}$
at each fixed order. The speed exponent is $1/64$ and the two
density powers are $-1/256$ and $1/128$.

**Lean**

`Pulse.approximation_with` in [Pulse/Net](BoltzmannBlowup/Fluid/Pulse/Net.lean) permits any finite collection of
eventual tests on a net of paths. `Pulse.liftConstant` in [Pulse/Net](BoltzmannBlowup/Fluid/Pulse/Net.lean) takes the
maximum of the threshold and both constants of (3.2).
`Fluid.Pulse.exists_slow_packets_in` in [Pulse/Net](BoltzmannBlowup/Fluid/Pulse/Net.lean) gives `Pulse.Tracks` and `Pulse.Slow`
on the same sequence while retaining the prescribed packet properties. At accuracy $1/(m+1)$ the diagonal requires
all derivative and decay orders through $m$ to cost at most
$r_n^{-1/(m+1)}$. Thus every fixed pair of orders and every
$\eta>0$ eventually have cost at most $r_n^{-\eta}$. The fixed
choice of decay order 4096 and $\eta=\gamma$ in `Pulse.Packets` in [Pulse/Packets](BoltzmannBlowup/Fluid/Pulse/Packets.lean)
is one instance of this bound.

`PacketJets.finite_mixed` in [PacketJets/Packet](BoltzmannBlowup/Fluid/PacketJets/Packet.lean) controls the mixed estimate of F-C3.2 for **every** packet by a fixed multiple of finitely many separate bounds. It uses a local Fourier estimate on the 15-dimensional space of parameters, after writing a translation followed by a joint linear change. The extra cost for a word of length $\ell$ followed by $j$ ordinary derivatives at decay order $L$ requires only the pure bounds of orders up to $j+\ell+16$ and decay order $2L$. `PacketJets.slow_mixed` and `PacketJets.incoming_mixed` in [PacketJets/Main](BoltzmannBlowup/Fluid/PacketJets/Main.lean) give the subpower bound for each such word along the same packets and all admissible $K$. This includes all mixed derivatives in (3.2), without reselecting the net.

`Fluid.Pulse.χ_support`, `Fluid.Pulse.χ_compact`, `Fluid.Pulse.χ_partition`, `Fluid.Pulse.χ_sum` in [Pulse/Partition](BoltzmannBlowup/Fluid/Pulse/Partition.lean), [Pulse/Time](BoltzmannBlowup/Fluid/Pulse/Time.lean)
use $\chi(s)=\Theta(4s-3/2)-\Theta(s-3/2)$ for a smooth transition
$\Theta$ on $[0,1]$. The closed support is contained in $[3/8,5/2]$.
The sum over $\mathbb Z$ is one at every positive argument. The tail
from any fixed starting index also sums to one near the focus.

`Fluid.GaussianPulse.scales`, `Fluid.GaussianPulse.exponent` in [GaussianPulse/Formula](BoltzmannBlowup/Fluid/GaussianPulse/Formula.lean), [GaussianPulse/Basic](BoltzmannBlowup/Fluid/GaussianPulse/Basic.lean) give $K=r^{-1/64}$,
$B=r^{-1/12}$ and precisely $d=-1/256$ or $1/128$.
The auxiliary packet threshold $r^{-7/512}$ is smaller than $K$.
`Fluid.GaussianPulse.Active` in [GaussianPulse/Construction/Cuts](BoltzmannBlowup/Fluid/GaussianPulse/Construction/Cuts.lean) records the admissibility of every shell used.

**Effect**

*different form*. The subpower bounds after (3.3) hold for every
fixed order. The same packets give both density alternatives. For
the companion compact proof, `Fluid.Pulse.κ`, `Fluid.Pulse.β`, `Fluid.Pulse.γ`, `Fluid.Pulse.densityPower` in [Pulse/Scale](BoltzmannBlowup/Fluid/Pulse/Scale.lean)
set $\kappa=7/512$, $\beta=1/12$, $\gamma=1/1024$ and
$d\in\{-1/256,2045/262144\}$. The transverse width is $r_n^{-\gamma}$
in packet coordinates. This choice preserves the printed windows of
(6.3) by [F-C3.10](#f-c3-10).

<a id="f-c3-12"></a>

#### F-C3.12 · Form of the Gaussian pulse ((3.4), `eq:pulse`)

**Paper**

One Gaussian factor multiplies the full series. The radial test function is smooth and compactly supported in $(1/2,4)$ and equals one throughout $[1,3]$. Each correction uses two bracket factors with exponent $-24$.

**Lean**

`Fluid.GaussianPulse.radialCutoff_properties`, `Fluid.GaussianPulse.radialCutoff_eq` in [GaussianPulse/Formula](BoltzmannBlowup/Fluid/GaussianPulse/Formula.lean) exhibit a test function with this support and identify its values at all nonnegative arguments with those of the smooth even extension used in the estimates. `Fluid.GaussianPulse.correction_formula`, `Fluid.GaussianPulse.series_formula` in [GaussianPulse/Formula](BoltzmannBlowup/Fluid/GaussianPulse/Formula.lean) recover the positive correction and take the common Gaussian outside the series. `Fluid.GaussianPulse.dominates`, `Fluid.GaussianPulse.Active` in [GaussianPulse/Comparison](BoltzmannBlowup/Fluid/GaussianPulse/Comparison.lean), [GaussianPulse/Construction/Cuts](BoltzmannBlowup/Fluid/GaussianPulse/Construction/Cuts.lean) give the factor one half and record the support threshold and time window on the whole tail.

**Effect**

*different form*. Putting the Gaussian inside each summand simplifies differentiation. The expression in physical coordinates agrees pointwise with (3.4) at all times, including $T$.

<a id="f-c3-13"></a>

#### F-C3.13 · The rescaled current ((3.5), `eq:free`)

**Paper**

The signed Gaussian error is bounded before rescaling. Opposite velocities cancel in the positive contribution. The net error vanishes after summation in the rescaled norm.

**Lean**

`Fluid.GaussianPulse.signed_error`, `Fluid.GaussianPulse.signed_gradient_cost` in [GaussianPulse/Signed/Main](BoltzmannBlowup/Fluid/GaussianPulse/Signed/Main.lean) give bounds of $C_\eta r^{2-\eta}K^{5/2}$ in packet variables and $C_\eta r^{3/2-\eta}K^{5/2}$ for the displayed mixed norm after physical rescaling, for every $\eta>0$. For the signed current itself, `Fluid.GaussianPulse.Signed.average_bounds`, `Fluid.GaussianPulse.Signed.average_xNorm` in [GaussianPulse/Signed/Average](BoltzmannBlowup/Fluid/GaussianPulse/Signed/Average.lean), [GaussianPulse/Signed/Sobolev](BoltzmannBlowup/Fluid/GaussianPulse/Signed/Sobolev.lean) apply Fubini and translation invariance. Interpolating the resulting $L^1$ and $L^\infty$ bounds controls the value in $L^6$ and its derivatives in $L^2$.

For the positive contribution, `Fluid.GaussianPulse.Paired.average_bound`, `Fluid.GaussianPulse.Paired.average_X` in [GaussianPulse/Paired/Integral](BoltzmannBlowup/Fluid/GaussianPulse/Paired/Integral.lean) combine the two radial regimes in a single majorant $Cr^dK\langle y\rangle^{-2}\min(1,\langle y\rangle/(B+sK))$. `Fluid.GaussianPulse.positive_flux`, `Fluid.GaussianPulse.scaled_positive_flux`, `Fluid.GaussianPulse.positive_flux_rate` in [GaussianPulse/Paired/Main](BoltzmannBlowup/Fluid/GaussianPulse/Paired/Main.lean) use the printed inverse square root of the width and bound the rescaled cost by $Cr^{1/1024}\min(1,s^{1/4})$. `Fluid.GaussianPulse.moment_series`, `Fluid.GaussianPulse.current_series` in [GaussianPulse/Moments](BoltzmannBlowup/Fluid/GaussianPulse/Moments.lean) identify the pointwise sums. `Fluid.GaussianPulse.error_limit`, `Fluid.GaussianPulse.matching` in [GaussianPulse/Convergence](BoltzmannBlowup/Fluid/GaussianPulse/Convergence.lean), [GaussianPulse/Matching](BoltzmannBlowup/Fluid/GaussianPulse/Matching.lean) apply a closedness estimate to recover the $L^6$ and gradient norms.

**Effect**

*different route*. The estimate on finite sums passes to the limit using pointwise convergence and smoothness of the limiting current. This avoids assuming norm convergence of the differentiated series.

<a id="f-c3-14"></a>

#### F-C3.14 · The same data at every stage (§3.4, (3.6), (5.1), §6.3 and Remark 4)

**Paper**

One chooses the amplitude of the temperature perturbation after fixing the kinetic pulse. The upper truncations converge to solutions that extend past the singularity.

**Lean**

`Fluid.GaussianPulse.exact_construction`, `Fluid.GaussianPulse.ExactConstruction.shell_formula` in [GaussianPulse/Main](BoltzmannBlowup/Fluid/GaussianPulse/Main.lean), [GaussianPulse/Construction/Plane](BoltzmannBlowup/Fluid/GaussianPulse/Construction/Plane.lean) exhibit one temperature seed, one sequence of packets, the regular family and the original and continued gases. `Fluid.GaussianPulse.SelectedDatum`, `Fluid.GaussianPulse.UpperCuts` in [GaussianPulse/Continuation/Families](BoltzmannBlowup/Fluid/GaussianPulse/Continuation/Families.lean), [GaussianPulse/Construction/Cuts](BoltzmannBlowup/Fluid/GaussianPulse/Construction/Cuts.lean) record the starting shell, the actual initial value at every phase point, the bounds (3.6) for the full series and all its cuts, and the nonlinear approximation. `Fluid.GaussianPulse.GlobalWitnesses.singular_data`, `Fluid.GaussianPulse.GlobalWitnesses.parameters_limit` in [GaussianPulse/Continuation/Witnesses](BoltzmannBlowup/Fluid/GaussianPulse/Continuation/Witnesses.lean) retain the common choices for the extensions giving the global limits.

**Effect**

*stronger*. The starting indices tend to infinity and the perturbation parameters tend to zero. The choices include the exact transverse formula on every shell used by (5.1) and both density alternatives on one sequence.

#### Companion estimates with the compact phase cutoff

The following seven entries concern the alternative proof. The
transverse estimate discussed in F-C3.5 and the weaker auxiliary
exponent in F-C3.8 apply to that proof alone. The Gaussian construction
has the transverse weights and the full inverse square root of the
width in §3.3.

<a id="f-c3-5"></a>

#### F-C3.5 · Common compact cutoff ((3.4), `eq:pulse`)

**Paper**

A Gaussian in $Y$ multiplies the signed lift and a positive
correction with algebraic transverse and longitudinal tails.

**Lean**

`Pulse.gate` in [Pulse/Cutoff](BoltzmannBlowup/Fluid/Pulse/Cutoff.lean), `Pulse.core` in [Pulse/Core](BoltzmannBlowup/Fluid/Pulse/Core.lean) and `Pulse.cell` in [Pulse/Cell](BoltzmannBlowup/Fluid/Pulse/Cell.lean) use a common
compact smooth cutoff multiplying $r^d+K^3A_n$ at the physical
volume factor $(\varepsilon K/r)^{-3}$. For $y=Y/r$ and
$w=rv/(\varepsilon K)$ the cutoff localises $w$ to an annulus,
$y$ to a ball of radius $8B$ and
$\lvert w\rvert^2 y-(w\cdot y)w$ to a ball of radius $2R$,
where $R=r^{-\gamma}$. `Pulse.pulse_velocity` in [Pulse/Superposition](BoltzmannBlowup/Fluid/Pulse/Superposition.lean) gives a uniform
velocity support bound on each bounded spatial set at every $t<T$.
`Pulse.annulus` in [Pulse/Cutoff](BoltzmannBlowup/Fluid/Pulse/Cutoff.lean) vanishes at radii $1/2$ and $4$. The support
estimates allow the closed support to meet those endpoints.

At unit normalised speed along the second axis take
$Y/r=(R/2)e_1$. The three cutoff factors still equal one and
$H_n\ge r^d V^{-3}/2$ on late shells. The transverse factor of
the pointwise estimate in the proof of (3.6) would gain
$O(R^{-12})$ there. `VelocityTail.transverse_failure` in [VelocityTail/Transverse](BoltzmannBlowup/Fluid/VelocityTail/Transverse.lean) proves
failure of that auxiliary estimate at order zero for the compact
correction.

**Effect**

*different form*. The compensation and the lift remain freely
transported. Their sum is nonnegative and locally finite. Finite
truncations have compactly supported initial data. The phase
bounds use the enlarged transverse area in F-C3.6. The current
errors are estimated in F-C3.7 and F-C3.8.

<a id="f-c3-6"></a>

#### F-C3.6 · Weighted data and the velocity improvement ((3.6), `eq:data`)

**Paper**

The value and full phase gradient are small in $N_p,N_q$ and
weighted phase integrals with powers $2,7/4$ uniformly before
the focus. For the positive choice of $d$ one can improve $p$
to $3+\eta$ for every $0<\eta<1/130$.

**Lean**

`Pulse.Bounds` in [Pulse/Output](BoltzmannBlowup/Fluid/Pulse/Output.lean) gives the value and the three spatial derivatives
on every real time slice, with the convenient choice $3+1/512$
in the bounded case. `Pulse.Packets.cut_bounds` in [Pulse/Data](BoltzmannBlowup/Fluid/Pulse/Data.lean) and
`Pulse.ReadyFrom.pulse_bounds` control the finite and infinite
series. `PhasePulse.cell_jet` in [PhasePulse/Gradient](BoltzmannBlowup/Fluid/PhasePulse/Gradient.lean) propagates ordinary
phase derivatives by the free shear through the closed slab.
`PhasePulse.gradient_le_derivative` compares the Euclidean gradient
length to the operator norm. `PhasePulse.derivative_rate` and
`PhasePulse.derivative_moment_rate` give summable shell bounds.
`PhasePulse.eventually_gradient` in [PhasePulse/Sums](BoltzmannBlowup/Fluid/PhasePulse/Sums.lean) gives the complete gradient
estimate for the sum and all truncations. `PhasePulse.eventually_improved` in [PhasePulse/Improved](BoltzmannBlowup/Fluid/PhasePulse/Improved.lean)
supplies every $0<\eta<1/130$ since $2045/265728>1/130$.
`PhasePulse.eventually_data` in [PhasePulse/Main](BoltzmannBlowup/Fluid/PhasePulse/Main.lean) bounds the sum of the two weighted
integrals by a single tolerance. `PhasePulse.exists_family` fixes
the packet sequence before the branch, $\varepsilon$, $\eta$ and
the tolerance. `Incoming` in [Conclusion/Incoming](BoltzmannBlowup/Fluid/Conclusion/Incoming.lean) and `exists_incoming` retain the
subpower representation for that pulse and all its upper
truncations at improvement $1/512$. `VelocityTail.eventually_incoming` in [VelocityTail/Initial](BoltzmannBlowup/Fluid/VelocityTail/Initial.lean)
permits any further fixed $0<\eta<1/130$ simultaneously.
`Pulse.ReadyFrom.cut_derivatives` in [Pulse/DerivativeSums](BoltzmannBlowup/Fluid/Pulse/DerivativeSums.lean) and `Pulse.pulse_derivatives`
also give all orders of ordinary and simultaneous derivatives
at time zero.

**Effect**

*different form*. The separate spatial estimates are convenient
for the collision argument. Full phase estimates hold uniformly
on $[0,T]$. The cylinder volume costs $R^2$ and still leaves
a geometric tail by `Pulse.Packets.moment_rate` in [Pulse/Phase](BoltzmannBlowup/Fluid/Pulse/Phase.lean) and
`Pulse.Packets.gradient_moment_rate`. The pulse used in the perturbation retains the
infinite first velocity moment of the spatial supremum by
`Pulse.ReadyFrom.peak` in [Conclusion/Peak](BoltzmannBlowup/Fluid/Conclusion/Peak.lean) and the moment estimates at the origin
by `FocusTrace.observed` in [FocusTrace/Pulse](BoltzmannBlowup/Fluid/FocusTrace/Pulse.lean).

<a id="f-c3-7"></a>

#### F-C3.7 · Signed cutoff error (§3.3, before `eq:free`)

**Paper**

Minkowski's inequality and a Taylor bound on the Gaussian give
a summable error in the unscaled homogeneous Sobolev norm.

**Lean**

`Pulse.Ready.residual_decay` in [Pulse/Residual](BoltzmannBlowup/Fluid/Pulse/Residual.lean) and `Pulse.residual_slope` use
the fact that where a discarded part or its first derivative
is nonzero, a packet bracket is at least $R^{1/2}$.
Of the 4096 powers, 4092 give the small factor and the last
four give isotropic decay. `Pulse.average_flight` in [Pulse/CutoffCurrent](BoltzmannBlowup/Fluid/Pulse/CutoffCurrent.lean) and
`Pulse.cutoff_norm` control the error in the scaled coordinates
by $C Kr$, uniformly in the displacement $sK$.

**Effect**

*different route*. The physical contribution costs at most
$C r^{1/2-\kappa}$ in the sum norm. It is bounded in the
unscaled space and vanishes after rescaling at the focus.

<a id="f-c3-8"></a>

#### F-C3.8 · Positive current (§3.3, before `eq:free`)

**Paper**

After pairing opposite velocities, a near and far region split
gives the gradient bound $Cr^d K(B+sK)^{-1/2}$.

**Lean**

`Pulse.pair_average` in [Pulse/Pair](BoltzmannBlowup/Fluid/Pulse/Pair.lean) pairs the velocities. `Pulse.integral_angular` in [Pulse/Geometry](BoltzmannBlowup/Fluid/Pulse/Geometry.lean)
bounds the available volume by
$C R^2\langle y\rangle^{-2}$.
`Pulse.pair_decay` in [Pulse/PositiveCurrent](BoltzmannBlowup/Fluid/Pulse/PositiveCurrent.lean) interpolates the crude and first derivative
bounds at power $49/100$. `Pulse.positive_norm` gives
$Cr^dKR^2(B+sK)^{-49/100}$ for both parts of the sum norm.
`Pulse.positive_rate` in [Pulse/CurrentRate](BoltzmannBlowup/Fluid/Pulse/CurrentRate.lean) gives the rescaled bound
$C r^\gamma\min(1,s^{1/4})$.

**Effect**

*different route*. The weaker auxiliary power is sufficient
because the remaining spatial weight
$\langle y\rangle^{-151/100}$ lies in both $L^2$ and $L^6$.
`Pulse.Tracks.matching` in [Pulse/Matching](BoltzmannBlowup/Fluid/Pulse/Matching.lean) proves (3.5) in full.

<a id="f-c3-9"></a>

#### F-C3.9 · Free density in both branches (§6, around `eq:rho`)

**Paper**

The density at the origin diverges for the concentrating choice.
For bounded density each derivative before rescaling costs
$Cr^{d-1}\langle x/r\rangle^{-2}$. The rescaled local
$L^3$ norms tend to zero after summation.

**Lean**

`Pulse.Packets.rho_cell_lower` in [Pulse/Concentration](BoltzmannBlowup/Fluid/Pulse/Concentration.lean) gives a lower bound $cr^d$ when
$0<T-t\le r^{2+\kappa-\beta}$. One late shell suffices in
`Pulse.ReadyFrom.concentration`. In the bounded branch
`Pulse.density_derivative_rate` in [Pulse/DensitySlope](BoltzmannBlowup/Fluid/Pulse/DensitySlope.lean) gives a bound
$C r^\gamma\sigma\langle \sigma x\rangle^{-2}$ at scale
$\sigma=\ell/r$. `Pulse.ReadyFrom.density_gradient` in [Pulse/DensityGradient](BoltzmannBlowup/Fluid/Pulse/DensityGradient.lean) passes
to the sum on every fixed ball.

**Effect**

*different form*. The explicit summable exponent incorporates
the extra transverse area. The same two density limits hold.

<a id="f-c3-10"></a>

#### F-C3.10 · Every dyadic test step (§6, `eq:diff` and Remark 3)

**Paper**

At $h=2^{-k}$ the shell with index $k$ yields a positive
difference on $h^{371/192}/2\le T-t\le h^{371/192}$. The density
power is $1/128$.

**Lean**

`Pulse.ReadyFrom.diff_estimate` in [Pulse/Drop](BoltzmannBlowup/Fluid/Pulse/Drop.lean) gives
$\Delta_h\rho_H(t)\ge 2cr_n^d-2C h^{1/120}$ whenever
$h\ge4r_n^{1-\gamma}$ and
$0<T-t\le r_n^{2+\kappa-\beta}$. This uses the nonnegative
frozen differences and the interpolation estimates
`Pulse.frozen_error` in [Pulse/SpatialError](BoltzmannBlowup/Fluid/Pulse/SpatialError.lean) and `Pulse.signed_error`.
For each $k$, `Pulse.ReadyFrom.gap` in [Pulse/Gap](BoltzmannBlowup/Fluid/Pulse/Gap.lean) uses the shell
$n=k+\lfloor k/1000\rfloor$. Set $\lambda=1001/1000$.
The three strict inequalities
$\lambda(1-\gamma)>1$, $\lambda(2+\kappa-\beta)<371/192$
and $\lambda d<1/128$ make the comparison uniform at every
sufficiently small dyadic radius.

**Effect**

*stronger* for the free density. `Pulse.DensityGap` in [Pulse/Output](BoltzmannBlowup/Fluid/Pulse/Output.lean) provides
$D_k$ throughout the same time window with $h^{1/128}/D_k\to0$.
The two other comparisons $h^2/(\tau_k D_k)\to0$ and
$h\tau_k^{-1/16}/D_k\to0$ carry this estimate into the collision
and curvature arguments. The resulting exponent in Remark 3 is
$2-371/192-1/128=23/384$.

<a id="f-c3-11"></a>

#### F-C3.11 · Central annuli and optimal velocity exponent (after `eq:data` and in `eq:datum`)

**Paper**

For $Y=0$ and $K\le r|v|/\varepsilon\le3K$, the pulse is bounded
below by a positive multiple of $r^dV^{-3}$. The velocity decay
of the singular initial data is rapid locally in position. The
first velocity moment of the spatial supremum diverges.

**Lean**

Write $\Lambda_n=\varepsilon r_n^{-1-\kappa}$. `VelocityTail.gate_one` in [VelocityTail/Shell](BoltzmannBlowup/Fluid/VelocityTail/Shell.lean)
shows that the entire central annulus lies in the common plateau
of the three cutoffs. `VelocityTail.superposition_lower` in [VelocityTail/Shell](BoltzmannBlowup/Fluid/VelocityTail/Shell.lean) and
`VelocityTail.shell_lower` give
$H\ge r_n^d/(2\Lambda_n^3)\ge r_n^dV^{-3}/2$ for every sufficiently
late shell. This includes every finite truncation retaining that
shell. The threshold is independent of both cutoffs.

`VelocityTail.cover` in [VelocityTail/Power](BoltzmannBlowup/Fluid/VelocityTail/Power.lean) and `VelocityTail.overlap` show that the
central annuli cover all sufficiently high speeds and the enlarged
supports have multiplicity at most three. Set $\nu=3+d/(1+\kappa)$.
`VelocityTail.pulse_upper` in [VelocityTail/Power](BoltzmannBlowup/Fluid/VelocityTail/Power.lean) and `VelocityTail.pulse_lower` give
$V^\nu H\le6(1+4\varepsilon)^\nu/\varepsilon^3$ everywhere and
$V^\nu H\ge\varepsilon^\nu/(2\varepsilon^3)$ at $Y=0$ for all
sufficiently high speeds. `Incoming.sharp` in [VelocityTail/Initial](BoltzmannBlowup/Fluid/VelocityTail/Initial.lean) applies the two
bounds to the selected pulse.

At $t=0$ the line $Y=0$ leaves the spatial support of
$G_a(0)-M$ at high speeds. `VelocityTail.initial` in [VelocityTail/Initial](BoltzmannBlowup/Fluid/VelocityTail/Initial.lean) and
`VelocityTail.truncated_initial` transfer the lower bound to
$F(0)-M$ with the exact factor $\exp(T/\varepsilon^2)$, hence
also to $F(0)$. `VelocityTail.Sharp.uniform_iff` in [VelocityTail/Sharp](BoltzmannBlowup/Fluid/VelocityTail/Sharp.lean) characterises
all uniform powers. `VelocityTail.SingularData.fourth` in [VelocityTail/Initial](BoltzmannBlowup/Fluid/VelocityTail/Initial.lean) and
`VelocityTail.SingularData.not_rapid` give divergence along
$x=-Tv/\varepsilon$ and exclude uniform rapid decay for both
the total datum and its fluctuation.

**Effect**

*stronger*. The sharp order $\nu<4$ applies to both infinite
singular families on the common diagonal by
`exists_diagonal_tail` in [VelocityTail/Main](BoltzmannBlowup/Fluid/VelocityTail/Main.lean). The lower bound on a finite truncation
concerns the late shells it contains. Rapid velocity decay on
bounded spatial sets is preserved.

<a id="fluid-proof-4"></a>

### §4 · Estimates on the gain term (`sec:gain`)

<a id="f-c4-1"></a>

#### F-C4.1 · Absolute bounds across the focus (`eq:gain`, (4.1), `eq:mass`, (4.2) and Remark 3)

**Paper**

Section 4 uses $\tau_*=\min(1,T-t)$ before the focus. Remark 3 uses
$|T-t|$ in $k$ for continuation. The displayed bounds concern
nonnegative profiles.

**Lean**

`timeScale` and `timeWeight` in [Basic](BoltzmannBlowup/Fluid/Basic.lean)
use $\min(1,|T-t|)$ from the start. `Gain.gain_spatial`,
`Gain.gain_derivative` and `Gain.gain_envelope` in [Estimates](BoltzmannBlowup/Fluid/Gain/Estimates.lean)
and `Gain.narrow_mass` in [Mass](BoltzmannBlowup/Fluid/Gain/Mass.lean)
are uniform for $0\leq t\leq T+1$, $t\ne T$. `Gain.timeWeight_uniform`
in [Time](BoltzmannBlowup/Fluid/Gain/Time.lean) bounds the integral
of $k$ over any finite interval by its length plus an absolute constant.
`Gain.IntegralBound` in [Integral](BoltzmannBlowup/Fluid/Gain/Integral.lean)
bounds the extended integral of the absolute value. `Gain.Bound.dom`
and `Gain.OrderedBound.dom` in [Bounds](BoltzmannBlowup/Fluid/Gain/Bounds.lean)
transfer these bounds to dominated inputs.

**Effect**

*stronger*. One set of constants works on both sides of the focus.
Measurable dominated inputs have absolutely convergent gain integrals.
The fourth estimate `Gain.gain_short` keeps $0\leq t\leq S<T$.
There is no pointwise assertion at $t=T$.

<a id="f-c4-2"></a>

#### F-C4.2 · Indices in the narrow mass estimate (`eq:mass`, (4.2))

**Paper**

The display lists $j=p,q,q+b$. The following paragraph allows seven
spatial powers, and §6.3 also uses $j=p-2$.

**Lean**

`Gain.loose_mass` and `Gain.narrow_mass` in [Mass](BoltzmannBlowup/Fluid/Gain/Mass.lean)
prove the estimate for $b\leq j<3$ with seven and eight spatial powers,
respectively. `Gain.short_moment` in [Short](BoltzmannBlowup/Fluid/Gain/Short.lean)
uses $V^2 N_p=N_{p-2}$.

**Effect**

*stronger*. All four indices and the shifted indices needed for
the slower velocity are covered by the same theorem.

<a id="f-c4-3"></a>

#### F-C4.3 · Real orders in the two convolutions (before `eq:plane`, (4.3))

**Paper**

For $i=1,2$ and $j>2$, $j\ne3$, the integral of
$|z-v|^{-i}\langle z\rangle^{-j}$ is $O(V^{-i+(3-j)_+})$.
The argument splits at $|z-v|=V/2$ and $\langle z\rangle=3V$.

**Lean**

`Gain.polynomial_convolution` in [Convolution](BoltzmannBlowup/Fluid/Gain/Convolution.lean)
allows $0\leq i<3$, $i\leq j$, $i+j>3$, $j\ne3$. Write
$a=|z-v|$, $Z=\langle z\rangle$. The comparison $V\leq a+Z$ splits
the integrand at $a=Z$. For $j>3$ the translated powers $a^{-i}$
on the unit ball and $a^{-j}$ outside it are integrable.
For $j<3$ one integrates both powers of order $j$ up to radius $3V$
and controls the exterior $|z|>2V$ by $C|z|^{-i-j}$.

**Effect**

*stronger*. The same decay exponent works for the stated real orders.

<a id="f-c4-4"></a>

#### F-C4.4 · Order remaining after extraction (`eq:plane`, (4.3))

**Paper**

After removing $\langle x/V\rangle^{-\mu}$ the faster shell
contributes a factor $(L/V)^\mu$. The bound in (4.3) is written
with the original velocity order $h>1+\mu$.

**Lean**

`Gain.ordered_plane` in [Plane](BoltzmannBlowup/Fluid/Gain/Plane.lean)
acts on the seven-power profile of order $m>1$ paired with a slower
polynomial of order $j>2$, $j\ne3$. Set $m=h-\mu$ and include the
factor $V^{-\mu}$ from `Gain.mixed_product` in [Spatial](BoltzmannBlowup/Fluid/Gain/Spatial.lean).
This gives $V^{-h+(3-j)_+}\min(1,(|\lambda|V^{1+b})^{-2})$
up to a constant. `Gain.ordered_plane_weight` trades an exponent
$0\leq\alpha\leq2$ of time for $\alpha(1+b)$ powers of velocity.
The bounds with the spatial factor restored are `Fluid.Gain.ordered_plane_spatial`, `Fluid.Gain.ordered_plane_spatial_weight` in [UniformPerturb/Plane](BoltzmannBlowup/Fluid/UniformPerturb/Plane.lean).

**Effect**

*different form*. The paper's exponents are recovered by $\alpha=b$
and $\alpha=2$.

<a id="f-c4-5"></a>

#### F-C4.5 · Two sources of spatial decay (`eq:gain`, (4.1))

**Paper**

The proof removes the spatial exponent $0$ or $b$ from either input.

**Lean**

`Gain.mixed_product` in [Spatial](BoltzmannBlowup/Fluid/Gain/Spatial.lean)
and `Gain.mixed_gain` in [Mixed](BoltzmannBlowup/Fluid/Gain/Mixed.lean)
use inputs $N_j+B_{h,\mu}$ and $N_i+B_{l,\nu}$, where
$q\leq i,j<3$, $h,l>3$, $\mu,\nu\geq0$, $\mu+\nu\leq1$.
The output is bounded by $Ck B_{d,\mu+\nu}$ for
$d\leq\min(h,l,i+j-3+b(1+b))$.

**Effect**

*stronger*. The first three bounds in (4.1) follow by taking
$(i,l,\nu)=(p,9/2,0)$ and the three indicated first inputs.

<a id="f-c4-1a"></a>

#### F-C4.1a · One velocity split for mass (`eq:mass`, (4.2))

**Paper**

The proof sums dyadic shell estimates around $\lambda^{-1/(1+b)}$.

**Lean**

`Gain.velocityScale` in [Scale](BoltzmannBlowup/Fluid/Gain/Scale.lean)
is $R=\tau_*^{-1/(1+b)}$. In `Gain.loose_mass` in [Mass](BoltzmannBlowup/Fluid/Gain/Mass.lean)
the region $V\leq R$ costs $CR^{3-j}$ after extracting
$\langle x\rangle^{-b}$. For $V>R$ use
$(V/R)^b V^{-j}\leq R^{-j}$, then change variables to
$R^b(x+\lambda v)$ with inverse Jacobian at most $(\varepsilon R)^3$.

**Effect**

*different route*. Both regions give exactly $\tau_*^{-(3-j)/(1+b)}$.

<a id="f-c4-2a"></a>

#### F-C4.2a · Collision plane measure (§4.1, before `eq:plane`)

**Paper**

The proof represents the sphere law by a delta distribution and
substitutes $w=z+A$.

**Lean**

`Gain.carleman_disintegration` in [Carleman](BoltzmannBlowup/Fluid/Gain/Carleman.lean)
uses `BoltzmannBlowup.lintegral_postW_fixed` in [RadialChange](BoltzmannBlowup/Collision/RadialChange.lean)
at fixed scattering direction. `Gain.hemisphere_integral` in
[Cone](BoltzmannBlowup/Fluid/Gain/Cone.lean) computes a slab integral
in polar and orthogonal coordinates. `Gain.carleman_fiber` identifies
the resulting angular average with the plane integral for any
transverse orthonormal frame.

**Effect**

*different route*. The exact normalisation is preserved. The
angular representation supplies measurability before a frame is
chosen for each $z\ne v$.

<a id="f-c4-3a"></a>

#### F-C4.3a · Direct integration of both plane bounds (`eq:plane`, (4.3))

**Paper**

On the faster shell $\langle v'\rangle\asymp L$ the plane integral
costs at most $C\min(L,a^{-1}(\lambda L^b)^{-2})$.
The two bounds are summed separately.

**Lean**

`Gain.ordered_polynomial_of_convolution` in [Polynomial](BoltzmannBlowup/Fluid/Gain/Polynomial.lean)
uses $V+|v-w|\leq4\langle v'\rangle$ on the ordered region and
`BoltzmannBlowup.lintegral_postW_radial` in [Radial](BoltzmannBlowup/Collision/Radial.lean).
The radial integral of $(V+r)^{-m}$ from $a$ to infinity is at most
$V^{1-m}/(m-1)$. For the second bound `Gain.ordered_localised` in
[Localisation](BoltzmannBlowup/Fluid/Gain/Localisation.lean)
uses the common spatial scale $(V/2)^b$ and
`Gain.plane_localisation` in [Frame](BoltzmannBlowup/Fluid/Gain/Frame.lean)
on the whole plane.

**Effect**

*different route*. Only the inverse first and second power
convolutions remain. The separate shell estimate is bypassed.

<a id="f-c4-4a"></a>

#### F-C4.4a · The narrow slower input (after `eq:plane`, (4.3))

**Paper**

For $j=p,q$ radial rearrangement handles $|z-v|<V/4$.

**Lean**

`Gain.loose_convolution` in [Slow](BoltzmannBlowup/Fluid/Gain/Slow.lean)
uses (4.2) at $j$ when $a\geq Z$. For $a<Z$, multiplication by
$V$ reduces the order to $j-1$. Integrate $a^{-j}$ on $a\leq R$
and use $R^{-1}$ times the mass at $j-1$ on $a>R$.

**Effect**

*different route*. For $1+b\leq j<3$ this gives
$CV^{-1}R^{3-j}$, with exactly the time exponent used in §4.

<a id="fluid-proof-5"></a>

### §5 · Perturbation of the regular solution (`sec:perturbation`)

<a id="f-c5-1"></a>

#### F-C5.1 · Closed interval through the focus ((5.1)–(5.4), `sec:perturbation` and Remark 3)

**Paper**

The solution in §5 is classical before $T$ and has a strong
weighted trace there. Remark 3 continues the mild construction
across the exceptional time.

**Lean**

`Mild.Solution` in [Mild/Basic](BoltzmannBlowup/Fluid/Mild/Basic.lean) uses a closed interval $[0,U]$.
`Mild.perturb` in [Mild/Existence](BoltzmannBlowup/Fluid/Mild/Existence.lean) allows any $T\le U\le T+1$ on which the
regular family is given. The signed characteristic identity,
joint continuity, strict positivity, bounds on the values of
$A,R$ and the integral equation for $R$ include $T$.
`Mild.Source.integral_flow` in [Mild/Transport](BoltzmannBlowup/Fluid/Mild/Transport.lean) treats the derivative along each
flight separately on the complement of $T$. `Moments.Trace` in [Moments/Basic](BoltzmannBlowup/Fluid/Moments/Basic.lean)
and `Moments.Control.identity` in [Moments/Identity](BoltzmannBlowup/Fluid/Moments/Identity.lean) include strong continuity of
the fluctuation and the exact entropy balance on the whole interval.

**Effect**

*stronger* than the interval in §5 alone. The same solution
serves for the local continuation. Phase regularity of every
order is asserted before $T$. No pointwise assertion about
production at $T$ is required.

<a id="f-c5-2"></a>

#### F-C5.2 · Construction and positivity (§5.1, `eq:datum` and `eq:split`)

**Paper**

The damped characteristic formula gives a contraction of a ball
of nonnegative functions on each of finitely many short intervals.
Gronwall's lemma controls the distance from the regular family.

**Lean**

`Mild.KernelBounds.iterate` in [Mild/Iteration](BoltzmannBlowup/Fluid/Mild/Iteration.lean) uses the difference of two collision
responses. In the auxiliary equation the gain uses absolute
values of both inputs and the loss retains the sign of the gas.
`Mild.clip` in [Mild/Contraction](BoltzmannBlowup/Fluid/Mild/Contraction.lean) truncates the proposed gas to the interval
$[-BW,BW]$. Dividing by $W\exp(2K\int_0^t k)$ with
$K=4\varepsilon^{-2}BC$ makes the iteration contract by $1/2$.
Small initial size removes the truncation at the fixed point.
`Mild.KernelBounds.positive` in [Mild/Positive](BoltzmannBlowup/Fluid/Mild/Positive.lean) recovers positivity using the
integrating factor, so the equation agrees with the signed one.
`Mild.stability` in [Mild/Stability](BoltzmannBlowup/Fluid/Mild/Stability.lean) gives Lipschitz dependence in the transported
weight and `Mild.joint_parameters` in [Mild/Dependence](BoltzmannBlowup/Fluid/Mild/Dependence.lean) gives joint parameter
continuity.

**Effect**

*different route*. The construction handles the full time
interval in a single contraction. It requires only the free
bounds for $H$ and allows a lower Gaussian thinner than $M$.

<a id="f-c5-3"></a>

#### F-C5.3 · Improving weights ((5.3)–(5.4), `eq:control` and `eq:remainder`)

**Paper**

A linear equation for $R$ in the stronger weight is solved by
successive substitution and identified with the actual remainder
by uniqueness in $W$. Related ordered estimates propagate all
velocity powers on the upper truncations and $W_*$ before $T$.

**Lean**

`Mild.improve` in [Mild/Comparison](BoltzmannBlowup/Fluid/Mild/Comparison.lean) adds $\eta W$ to a desired comparison weight,
so a finite preliminary estimate in $W$ suffices. The exponential
comparison bound is independent of $\eta$. `Mild.spatial_estimates` in [Mild/Spatial](BoltzmannBlowup/Fluid/Mild/Spatial.lean)
uses this first on $L$ in the weight $N_p+B_*$, then bounds $R$
by its damped equation. `Mild.perturb_short` in [Mild/Moments](BoltzmannBlowup/Fluid/Mild/Moments.lean) gives in particular
a pure $V^{-11/2}$ remainder bound on every $[0,S]$ with $S<T$.
`Mild.polynomial_propagation` in [Mild/Faster](BoltzmannBlowup/Fluid/Mild/Faster.lean) works for any real exponent
$m>1$. `Mild.Positive.improved` in [Mild/Split](BoltzmannBlowup/Fluid/Mild/Split.lean) records $3+1/512$ in the
bounded branch. The pointwise inequality in `Mild.pulse_le` in [Mild/Split](BoltzmannBlowup/Fluid/Mild/Split.lean)
preserves any stronger exponent obtained for $H$.

**Effect**

*different route*. The passage $\eta\downarrow0$ works directly
on the already constructed solution and on its difference from
the background. The bound on $A$ retains the full improvement
available from the free pulse.

<a id="f-c5-4"></a>

#### F-C5.4 · Exact upper truncations and passage to the limit (§5.2, `eq:control`)

**Paper**

For the exact solutions $F^{(j)}$ with finite upper cutoff, every phase derivative of $F^{(j)}-M$ admits polynomial weights in velocity and position. On each interval $[0,S]$ with $S<T$, the differentiated estimates are uniform in $j$ in the indicated envelopes. Local compactness permits passage to the limit.

**Lean**

`Classical.scheme` in [Classical/Picard](BoltzmannBlowup/Fluid/Classical/Picard.lean)
uses smooth initial approximants and scalar damping of each collision input.
`Classical.Scheme.jets` in [Classical/Compactness](BoltzmannBlowup/Fluid/Classical/Compactness.lean)
identifies limits of derivatives by quadratic Taylor estimates.

For each compactly supported pulse truncation, `TruncatedJets.finite` in [Finite](BoltzmannBlowup/Fluid/TruncatedJets/Finite.lean)
proves joint smoothness through the full closed slab and rapid decay of all phase derivatives of the perturbation of equilibrium.
For the finite sums of (3.4), `GaussianPulse.Truncations.finite` in
[GaussianPulse/Truncations/Finite](BoltzmannBlowup/Fluid/GaussianPulse/Truncations/Finite.lean)
gives the same conclusion. Each such sum has bounded velocity support and Gaussian spatial tails.
Put $X=\langle x\rangle$ and $V=\langle v\rangle$.
`TruncatedJets.finite_value` in [Value](BoltzmannBlowup/Fluid/TruncatedJets/Value.lean)
uses $V^{-4}\max(\min(R,X),V)^{-k}$ in the difference equation with $G$.
Its general form `TruncatedJets.finite_value_of_weight` requires the corresponding
initial bound uniformly in $R$. For a fixed Gaussian sum this follows from $k+4$ phase powers
by `GaussianPulse.segment_phase_decay` in
[GaussianPulse/Finite/Segment](BoltzmannBlowup/Fluid/GaussianPulse/Finite/Segment.lean).
The gain and mass estimates at orders $4$ and $4+k$ give a bound independent of $R$.
The known rapid velocity decay of the values permits a later reference time in the phase regularity argument.
`TruncatedJets.interpolate` in [Interpolation](BoltzmannBlowup/Fluid/TruncatedJets/Interpolation.lean)
then combines rapid decay at order zero and polynomial growth at all orders.
`TruncatedJets.Bounds.monomial` gives the statement for any product of coordinate powers and any list of directional derivatives.

`TruncatedJets.truncations` in [Main](BoltzmannBlowup/Fluid/TruncatedJets/Main.lean)
constructs the exact solutions for compact upper cuts.
`GaussianPulse.truncations` in
[GaussianPulse/Truncations/Main](BoltzmannBlowup/Fluid/GaussianPulse/Truncations/Main.lean)
does so for the sums over $N\le n<N+j$ in (3.4).
Both use `TruncatedJets.result_of_data` for the estimates on $[0,S]$ with $S<T$.
In the Picard iteration for each exact cut, the initial datum stays fixed.
The estimates from F-C5.5 hold uniformly in both indices.
The initial differences converge in the narrow weight.
Stability in $W_*$ follows from the short-interval gain and mass bounds.
On phase balls of radius $X^{-1}$, variation of $W_*$ costs a fixed factor.
Taylor interpolation at scale $\sigma/X$ therefore upgrades smallness of order $\sigma^2$ in the order-$m$ norm to smallness of order $\sigma$ at the next order.

**Effect**

*Different proof and stronger convergence*. For each $m$ the difference
$\nabla_{x,v}^m(F^{(j)}-F)/(X^m W_*)$ tends to zero uniformly on the entire shorter slab.
[Convergence](BoltzmannBlowup/Fluid/TruncatedJets/Convergence.lean)
also proves convergence on spatial balls with a common integrable velocity majorant after multiplication by $V^2$.
The individual all-power estimates for the finite solutions may depend on the cutoff.

The choice of temperature in §6 preserves this approximation.
For fixed pulse tolerance, `GaussianPulse.compatible_cuts` in
[GaussianPulse/Construction/Cuts](BoltzmannBlowup/Fluid/GaussianPulse/Construction/Cuts.lean)
gives `GaussianPulse.CompatibleCuts` for every sufficiently large $N$.
Suppose the perturbation theorem applies with common bounds to all admissible pulses.
At the selected temperature $a$, `GaussianPulse.UpperCuts` gives exact solutions
for all finite sums with the same $G_a$ and starting index $N$. They converge
to the chosen $F$. By `GaussianPulse.UpperCuts.transfer`, this sequence also works
for any continuation that agrees with $F$ through $U$.

<a id="f-c5-5"></a>

#### F-C5.5 · Similarities and recovery of ordinary derivatives (§5.2, `eq:control`)

**Paper**

Products of the commuting fields $Z,\Omega,\mathcal S$ obey
uniform bounds. On the exterior of the focusing cone the identities
for $Y\cdot\nabla$ and $Y\times\nabla$ recover ordinary derivatives.

**Lean**

The hypothesis `Classical.Data.joint` in [Classical/Basic](BoltzmannBlowup/Fluid/Classical/Basic.lean)
bounds the derivatives of the initial approximants at $p=0$ under
$(x,v)\mapsto(A_p x-(T/\varepsilon)b_p,A_pv+b_p)$.
Here $p\in\mathbb R^6$, $A_p=r_p O_p$ is a smooth similarity through the identity
and $b_p$ is a smooth translation with $b_0=0$.
The constants are uniform in the upper cutoff and in motions with common
derivative bounds through the given order for $A_p,b_p,r_p^3$.
`Classical.Data.moving` in [Classical/Initial](BoltzmannBlowup/Fluid/Classical/Initial.lean)
inserts the factor $r_p^3$ by the product rule.
`Classical.View.pull_Q` in [Classical/Frame](BoltzmannBlowup/Fluid/Classical/Frame.lean) proves covariance under finite
similarities and velocity translations with the cubic Jacobian.
`Classical.Scheme.moving_bound_all` in [Classical/Moving](BoltzmannBlowup/Fluid/Classical/Moving.lean) estimates derivatives with
respect to the transformation parameters. For
$\lvert Y\rvert\ge c_0 V$, `Classical.exterior_chart` in [Classical/Exterior](BoltzmannBlowup/Fluid/Classical/Exterior.lean) composes
two line reflections, a dilation and a translation so that the
change in physical coordinates is an exact displacement locally.
`Classical.Scheme.exterior` in [Classical/Exterior](BoltzmannBlowup/Fluid/Classical/Exterior.lean) gives ordinary derivatives there with
no position loss. `Classical.Scheme.ordinary_all` in [Classical/Ordinary](BoltzmannBlowup/Fluid/Classical/Ordinary.lean) uses the
backward flight on the interior and gives at most $m$ powers of
position at order $m$.

**Effect**

*different route*. The transformations encode the commutators
and the constant term in the dilation generator. For (3.4), `GaussianPulse.segment_joint` in
[GaussianPulse/Joint/Main](BoltzmannBlowup/Fluid/GaussianPulse/Joint/Main.lean)
proves the uniform estimate directly along these motions. Similarities preserve
orthogonality of the axial and transverse components. An arbitrary shear can mix them.
For the compact construction, `Classical.Data.of_joint` in
[Classical/Initial](BoltzmannBlowup/Fluid/Classical/Initial.lean)
restricts a stronger matrix estimate to the same motions by the chain rule.
For a single Gaussian cut the full matrix bound is also available at reference
time $U+1$ from `GaussianPulse.Truncations.segment_transform` in
[GaussianPulse/Truncations/Segment](BoltzmannBlowup/Fluid/GaussianPulse/Truncations/Segment.lean),
with a constant depending on the cutoff.

<a id="f-c5-6"></a>

#### F-C5.6 · Spatial increments and pointwise derivatives ((5.3), `eq:control`)

**Paper**

Differentiating the damped equation for the remainder gives
a coupled Gronwall estimate for $DA$ and $DR$.

**Lean**

`Perturb.Increment.one_sided` in [Perturb/Increment](BoltzmannBlowup/Fluid/Perturb/Increment.lean) compares the solution at two
positions in $Z=N_q+B'$. The one-sided estimate places both
inputs of the gain at a common position. `Perturb.solution_bound` in [Perturb/Lipschitz](BoltzmannBlowup/Fluid/Perturb/Lipschitz.lean)
and `Perturb.RemainderData.lipschitz` in [Perturb/Remainder](BoltzmannBlowup/Fluid/Perturb/Remainder.lean) give bounds for increments
of $F$ and $R$ on the entire slab. For $t<T$,
`Perturb.action_derivative` in [Perturb/Action](BoltzmannBlowup/Fluid/Perturb/Action.lean) bounds the spatial derivative of
the characteristic action. `Perturb.output` in [Perturb/Main](BoltzmannBlowup/Fluid/Perturb/Main.lean) combines these
estimates with classical regularity. It takes `Perturb.Attenuation` in [Perturb/Absorption](BoltzmannBlowup/Fluid/Perturb/Absorption.lean)
from `Mild.attenuation` in [Mild/Attenuation](BoltzmannBlowup/Fluid/Mild/Attenuation.lean) for the additional derivative error in
(6.1). The first derivative majorant for $F$ integrates in velocity
to a multiple of $k(t)$ by `Gain.mass_derivative` in [Gain/Weights](BoltzmannBlowup/Fluid/Gain/Weights.lean).

**Effect**

*different route*. The proof estimates the exact solution by
finite differences before taking derivative limits. It also
gives bounds for spatial increments at the focus.

<a id="f-c5-7"></a>

#### F-C5.7 · Global second moments (§5.3, `eq:integrated`)

**Paper**

Expand about the Maxwellian or the regular gas, apply Gronwall's
lemma to the truncated solutions and pass to the limit by Fatou's
lemma.

**Lean**

`Moments.step` in [Moments/Picard](BoltzmannBlowup/Fluid/Moments/Picard.lean) projects each update of the difference to
$[-\lvert F-G\rvert,\lvert F-G\rvert]$ pointwise. The known
mild difference is a fixed point and the iterates remain bounded
by the transported envelope. `Moments.Comparison.geometric` in [Moments/Convergence](BoltzmannBlowup/Fluid/Moments/Convergence.lean)
proves convergence in an exponentially weighted norm.
`Moments.Comparison.propagate` in [Moments/Propagation](BoltzmannBlowup/Fluid/Moments/Propagation.lean) bounds the second weighted
moment at each step using `Moments.Bound.perturb` in [Moments/Difference](BoltzmannBlowup/Fluid/Moments/Difference.lean) and the
bounded local second moment of $G$. `Moments.Comparison.estimate` in [Moments/Propagation](BoltzmannBlowup/Fluid/Moments/Propagation.lean)
passes to the limit and `Moments.perturbation_control` in [Moments/Identity](BoltzmannBlowup/Fluid/Moments/Identity.lean) adds the
global bound for $G-M$.

**Effect**

*different route*. The auxiliary iteration gives the full moment
bound directly for the perturbation. Its proof starts with the
moment of the initial difference alone.

<a id="f-c5-8"></a>

#### F-C5.8 · Integrated derivatives and uniform constants ((5.5), `eq:integrated`)

**Paper**

Apply the estimate for the spatial derivative of the collision
operator at moment order $7/4$ to truncated solutions. The constants
are uniform in the temperature parameter and the upper cutoff.
The free pulse, its attenuation and the regular background then
give the four estimates of (5.5).

**Lean**

Write $D=\partial_{x_i}$, $h=F-M$ and
$m_j(f)=\int \langle v\rangle^j |f(v)|\,\mathrm{d}v$.
`UniformMoment.control` in
[UniformMoment/Control](BoltzmannBlowup/Fluid/UniformMoment/Control.lean)
uses a single comparison coefficient for $F-G$ on $[0,U]$.
The translated sum $F(x+r e_i)+F(x)$ splits into two translates
of $h$ and the homogeneous term $2M$.
`UniformMoment.rate` in
[UniformMoment/Rate](BoltzmannBlowup/Fluid/UniformMoment/Rate.lean)
bounds the phase norm of the resulting source difference with a
common coefficient. `Moments.Control.incremental` in
[Moments/Gronwall](BoltzmannBlowup/Fluid/Moments/Gronwall.lean) gives
an $O(r)$ phase norm for the difference of the gas.
`UniformMoment.solution` in
[UniformMoment/First](BoltzmannBlowup/Fluid/UniformMoment/First.lean)
passes to the derivative by Fatou's lemma.
`UniformMoment.attenuated` integrates the product rule for $A$.

The differentiated collision estimate also holds for the limiting
gas. `UniformMoment.dx_source` in
[UniformMoment/Leibniz](BoltzmannBlowup/Fluid/UniformMoment/Leibniz.lean)
differentiates under the integral and exchanges the outgoing velocities.
`UniformMoment.Bounds.source_norm` in
[UniformMoment/Collision](BoltzmannBlowup/Fluid/UniformMoment/Collision.lean)
then gives, for $j=7/4$,

$$
\|DQ(F,F)\|_{1,j}\le
4\left((\|m_0(h)\|_\infty+5)\|DF\|_{1,j}+
       \|m_0(DF)\|_\infty\|h\|_{1,j}\right).
$$

Here $5=m_0(M)+m_2(M)$.
The term involving $m_j(M)m_0(DF)$ uses $m_0(DF)\le m_j(DF)$
before spatial integration.
`UniformMoment.Density.integrated_norm` in
[UniformMoment/Infinity](BoltzmannBlowup/Fluid/UniformMoment/Infinity.lean)
identifies the spatial supremum of $m_0(DF)$ with its essential
supremum. Local continuity gives a Borel representative in time.
The majorant $Ck(t)$ yields its time integral bound.

**Effect**

*different route*. The difference estimate proves the derivative
bound with only a coarse second moment at the start of the
iteration. `UniformMoment.uniform` in
[UniformMoment/Main](BoltzmannBlowup/Fluid/UniformMoment/Main.lean)
chooses one constant after the regular family, the mild envelope
bound and an upper bound for the pulse size. It applies throughout
the temperature interval to any admissible pulse and its classical
perturbation, including all finite upper truncations with those
same bounds. `UniformMoment.uniform_source` in
[UniformMoment/Spacetime](BoltzmannBlowup/Fluid/UniformMoment/Spacetime.lean)
gives the corresponding common bound on the time integral of the
weighted differentiated collision.

<a id="f-c5-9"></a>

#### F-C5.9 · Strong continuity and entropy trace (§5.3, `sec:perturbation`)

**Paper**

Strong continuity of the free transport group and the integrable
source give the trace at $T$. The logarithm estimate then gives
continuity of relative entropy.

**Lean**

`Moments.Control.majorant` in [Moments/Flights](BoltzmannBlowup/Fluid/Moments/Flights.lean) bounds the weighted fluctuation
in moving coordinates by one integrable function. Dominated
convergence in `Moments.Control.norm_continuous` in [Moments/Flights](BoltzmannBlowup/Fluid/Moments/Flights.lean) gives
continuity of its norm. `Moments.weight_reverse` in [Moments/Strong](BoltzmannBlowup/Fluid/Moments/Strong.lean) bounds
the difference between the integrands of
$\|F(s)-F(t)\|_{1,2}$ and $\|F(s)-M\|_{1,2}$ by
$V^2\lvert F(t)-M\rvert$. A second dominated convergence
argument in `Moments.Control.strong` in [Moments/Strong](BoltzmannBlowup/Fluid/Moments/Strong.lean) proves strong continuity.
`Moments.Control.entropy_continuous` in [Moments/Continuity](BoltzmannBlowup/Fluid/Moments/Continuity.lean) uses the logarithm bound
on each segment. `Moments.regular_trace` in [Moments/Identity](BoltzmannBlowup/Fluid/Moments/Identity.lean) gives the same trace
and entropy assertions for the regular gas.

**Effect**

*different route*. The direct argument covers both endpoints
and the focus, with no separate free transport continuity
theorem needed.

<a id="fluid-proof-6"></a>

### §6 · Proof of Theorem 1 (`sec:conclude`)

<a id="f-c6-1"></a>

#### F-C6.1 · A common square for the current error (§6.1, after (6.1), `eq:error`)

**Paper**

Minkowski bounds the first moment of the narrow part. A separate Cauchy–Schwarz estimate treats the dispersed derivatives. Truncating velocities justifies differentiation in distributions.

**Lean**

`Fluid.Current.packet_square`, `Fluid.Current.controlled_square` in [Current/Packet](BoltzmannBlowup/Fluid/Current/Packet.lean), [Current/Squared](BoltzmannBlowup/Fluid/Current/Squared.lean) first integrate the square of each derivative defect with weight $V^{21/4}$. For the narrow error, scaling the spatial integral leaves the exponent $2(q+b)+3b-21/4>3$. Multiplying a dispersed derivative by its $V^{-7/2}$ bound reduces the other term to the weighted moment of order $7/4$. `Fluid.Current.controlled_moment`, `Fluid.Current.Slice.current_derivative` in [Current/Pairing](BoltzmannBlowup/Fluid/Current/Pairing.lean), [Current/Moments](BoltzmannBlowup/Fluid/Current/Moments.lean) use the integrability of $|v|^2 V^{-21/4}$ and local domination of the differentiated velocity integral.

**Effect**

*different route*. The derivative of the full vector current is obtained pointwise on each earlier slice. The same estimate yields the square-root rescaling cost and the stated spatial norm limit for both the compact packets and the Gaussian series of (3.4).

<a id="f-c6-2"></a>

#### F-C6.2 · The density exponent and the curvature coefficient (§6.2, (6.3), `eq:diff`)

**Paper**

At each sufficiently small dyadic radius $h$ the second density difference is bounded below by $c h^{1/128}$ on $h^{371/192}/2\le T-t\le h^{371/192}$. Remark 3 records the resulting lower bound of order $h^{-23/384}$ for the second derivative along a sequence.

**Lean**

`Fluid.Pulse.DensityGap`, `Fluid.Current.Output.gap` in [Pulse/Output](BoltzmannBlowup/Fluid/Pulse/Output.lean), [Conclusion/Gap](BoltzmannBlowup/Fluid/Conclusion/Gap.lean) use the compact packets. At $h=2^{-n}$ a neighbouring shell gives a free lower bound $D_n$ with $h^{1/128}/D_n\to0$. The error from (6.2) is $O(h^{1-371/3072})$, so the gas retains at least half this bound. `Fluid.secondSample`, `Fluid.window_edge`, `Fluid.rate_of_windows` in [Conclusion/Window](BoltzmannBlowup/Fluid/Conclusion/Window.lean), [Conclusion/Curvature](BoltzmannBlowup/Fluid/Conclusion/Curvature.lean) use the opposite sign for the second difference of the gas because the density occurs in the loss term. At fixed $\varepsilon$, the strict margin absorbs any fixed positive prefactor in the curvature estimate.

In §6.2 the paper freezes the Gaussian and the axial weight at the centre, then splits the error sums by radius. For (3.4), `Fluid.GaussianPulse.Gap.positive_variation`, `Fluid.GaussianPulse.Gap.signed_variation`, `Fluid.GaussianPulse.Gap.series_gap` in [GaussianPulse/Gap/Positive](BoltzmannBlowup/Fluid/GaussianPulse/Gap/Positive.lean), [GaussianPulse/Gap/Signed](BoltzmannBlowup/Fluid/GaussianPulse/Gap/Signed.lean), [GaussianPulse/Gap/Series](BoltzmannBlowup/Fluid/GaussianPulse/Gap/Series.lean) split the Gaussian into axial and transverse factors. Only the axial part is frozen. The transverse Gaussian makes a nonnegative contribution to the drop. Interpolating the size and first derivative bounds with exponent $1/120$ gives a combined error at most $Cr^{1/8192}|h|^{1/120}$ on each shell. Its sum is $o(|h|^{1/128})$.

For the Gaussian series of (3.4), `GaussianPulse.gap_rate` and `GaussianPulse.no_strict_gap` give the sharp free density order $h^{1/128}$ and exclude that strict margin. A free lower bound $k h^{1/128}$ gives $(k/2)h^{1/128}$ for the gas on the same windows. With $F(t,0,0)\ge l>0$ on $[T/2,T)$, the endpoint argument gives the curvature coefficient $kl/(16\varepsilon^2)$. The mild lower bound suffices for Remark 3 at fixed $\varepsilon$. For coefficient one, `GaussianPulse.unit_rate_series` uses $k,l$ independent of $\varepsilon$ and the small velocity error arranged in §6.3.

**Effect**

*stronger*. Each construction gives the bound $h^{-23/384}$ at one of the two endpoints of every sufficiently late window for each Knudsen number in its sequence. The sharpness assertion concerns the free Gaussian density difference. The curvature estimate is a lower bound.

<a id="f-c6-3"></a>

#### F-C6.3 · Choosing the pulse before the thermal parameter (§6.3, `eq:datum`)

**Paper**

The sum of the initial second moment, entropy variation and short-interval moment error is at most ε⁴. In the bounded branch the density error is at most $m\varepsilon^{3/2}/4$ for fixed parabolic scale and sufficiently small ε.

**Lean**

`Fluid.Small.combined`, `Fluid.uniform_perturbation` in [Conclusion/Small](BoltzmannBlowup/Fluid/Conclusion/Small.lean), [Conclusion/Choose](BoltzmannBlowup/Fluid/Conclusion/Choose.lean) allocate a third of the error budget to each term. The density error is bounded both by the exact minimum endpoint margin and by ε². `Fluid.Thermal.Prepared.margin`, `Fluid.eventual_stage` in [Thermal/Bounds](BoltzmannBlowup/Fluid/Thermal/Bounds.lean), [Conclusion/Stage](BoltzmannBlowup/Fluid/Conclusion/Stage.lean) give a positive $m=\theta(T,0)$ and $(2C+1)\sqrt{\varepsilon}<m/4$ with C positive. Consequently the second bound is strictly below $m\varepsilon^{3/2}/4$. `Fluid.select_parameter` in [Conclusion/Parameter](BoltzmannBlowup/Fluid/Conclusion/Parameter.lean) uses only the endpoint margin. The common argument in `Fluid.uniform_perturbation_of` and `Fluid.choose_perturbation_of` fixes the pulse tolerance and then the starting shell before choosing $a$.

For the bounded Gaussian branch, `GaussianPulse.eventual_scale` first restricts $\varepsilon$ at each parabolic stage. The prepared background contributes at most $C\varepsilon$ to the velocity $L^1$ distance from $M$, uniformly in $a,t,x$. Integrating the absolute perturbation majorant adds at most $\varepsilon^2$. This supplies the smallness hypothesis for `GaussianPulse.positive_floor` at the origin. The conditions $\varepsilon^2\le T/2$ and $16\varepsilon^2\le kl$ then suffice for the unit curvature coefficient.

**Effect**

*stronger*. The summed budget holds literally and the density comparison holds on the entire regular slab, with its parameters chosen before varying the temperature.

<a id="f-c6-4"></a>

#### F-C6.4 · Local velocity decay and the spatial supremum (§1.3, §6.3)

**Paper**

The first velocity moment after the spatial supremum of the initial fluctuation is infinite, even though every phase derivative decays rapidly in velocity on fixed spatial balls.

**Lean**

`Fluid.Pulse.Output.rapid`, `Fluid.Pulse.ReadyFrom.peak`, `Fluid.heavy_of_pulse` in [Conclusion/Initial](BoltzmannBlowup/Fluid/Conclusion/Initial.lean), [Conclusion/Peak](BoltzmannBlowup/Fluid/Conclusion/Peak.lean) use the compact pulse. At the initial time this pulse has bounded velocity support on fixed spatial balls. For the Gaussian series, `GaussianPulse.initial_bounds` gives rapid local decay of every phase derivative. In both constructions the spatial point may depend on velocity, giving a lower bound on each late annulus. For (3.4) this yields `GaussianPulse.peak`. The supremum is taken after applying the absolute value. Its integral is taken in the extended nonnegative reals.

**Effect**

*different form*. The conclusion proves divergence of the peak moment without using a conventional value for the integral of a divergent real function.

<a id="f-c6-5"></a>

#### F-C6.5 · Exact coefficient in the order-zero comparison (Remark 3)

**Paper**

The mild difference has Grönwall coefficient $2(\|\rho_1\|_\infty+\|\rho_2\|_\infty)/\varepsilon^2$.

**Lean**

`Fluid.Uniqueness.rate`, `Fluid.Uniqueness.signed_difference`, `Fluid.Uniqueness.distance_estimate`, `Fluid.Uniqueness.gronwall_zero` in [Uniqueness/Collision](BoltzmannBlowup/Fluid/Uniqueness/Collision.lean), [Uniqueness/Main](BoltzmannBlowup/Fluid/Uniqueness/Main.lean), [Uniqueness/Gronwall](BoltzmannBlowup/Fluid/Uniqueness/Gronwall.lean) give the coefficient $2(a_1(t)+a_2(t))/\varepsilon^2$ for any integrable majorants $a_i$ of the spatial essential suprema of the densities. Each solution has finite phase L¹ distance to the shared Maxwellian. Thus the difference has a finite continuous phase distance even though neither gas has finite total mass.

**Effect**

*different form*. The factor two is independent of the choice of pulse. For any two solutions in the class, equality almost everywhere of their data implies equality almost everywhere in phase space at each time. This applies to both constructions.

<a id="fluid-proof-7"></a>

### §6 · Velocity moments and time regularity at the focus (`sec:conclude`)

Fix $\varepsilon>0$
and use the compact packets of [F-C3.4](#f-c3-4) and [F-C3.5](#f-c3-5).
The constants below can depend on the chosen perturbation.
`Incoming` in [Incoming](BoltzmannBlowup/Fluid/Conclusion/Incoming.lean)
retains `FocusTrace.Observed` for the pulse.
For the perturbation used to construct `Focused` in
[Fixed](BoltzmannBlowup/Fluid/Conclusion/Fixed.lean),
`FocusTrace.endpoint` in [Main](BoltzmannBlowup/Fluid/FocusTrace/Main.lean)
proves `FocusTrace.Endpoint`. This includes `FocusTrace.Result` and
the stronger time and velocity conclusions below.
`Pulse.Tracks.eventually_endpoint` gives the same implication for
every sufficiently late starting shell. The original choice of
Knudsen numbers works throughout.

<a id="f-c6-6"></a>

#### F-C6.6 · Velocity integration at the exceptional point (Theorem 1(i), (iv))

**Paper**

The strong trace concerns $F-M$ in weighted phase-space $L^1$.
The first alternative gives $\rho_F(t,0)\to+\infty$ as $t\uparrow T$.
The second has continuous density with $\rho_F(T,0)=1$ after the
choice in §6.3.

**Lean**

`FocusTrace.pulse_infinite` in [Cells](BoltzmannBlowup/Fluid/FocusTrace/Cells.lean)
uses a shell of arbitrarily high index at $t=T$. Its contribution to
$\int |v|^j H(T,0,v)\,\mathrm{d}v$ is at least
$c_j\varepsilon^j r^{d-(1+\kappa)j}$. For every natural $j$ with
$(1+\kappa)j>d$ this forces the extended integral to be infinite.
The lower bound $F\ge cH$ transfers the result. For the compact packets only finitely many shells meet
each velocity slice away from $(T,0)$ on $0\le t\le T$.
The Gaussian upper bound on $G_a$ and the $V^{-9/2}$ bound on $R$
control the two lowest moments of the remaining terms.
[Endpoint](BoltzmannBlowup/Fluid/FocusTrace/Endpoint.lean)
characterises integrability of the density and of $vF$.
[Approach](BoltzmannBlowup/Fluid/FocusTrace/Approach.lean)
uses Fatou's inequality and continuity of $F$ in phase and time.

**Effect**

*stronger*. In both cases $\int |v|F(t,x,v)\,\mathrm{d}v$ diverges
along every approach to $(T,0)$ in the punctured closed slab and
is infinite at the point itself. The same holds for the density
only in the concentrating case. Divergence refers to the nonnegative
extended integral. The vector integral at that point fails absolute
integrability, so the default value of a Lean Bochner integral has
no physical interpretation there. A single exceptional position is
compatible with the weighted phase-space trace and entropy identity.

<a id="f-c6-7"></a>

#### F-C6.7 · Two-sided rates in physical time (§6.2, before `eq:rho`)

**Paper**

One shell with $1/4\le s_n K_n/B_n\le1$ suffices for the lower bound
in the concentrating case. Theorem 1(iv) asserts divergence of the
density and negative time derivative at the centre.

**Lean**

Put $\tau=T-t$, $r_n=2^{-n}$ and
$\alpha_0=2+\kappa-\beta=2965/1536$ for the compact packets.
`FocusTrace.window_index` in [Windows](BoltzmannBlowup/Fluid/FocusTrace/Windows.lean)
selects $n$ with $r_{n+1}^{\alpha_0}<\tau\le r_n^{\alpha_0}$.
Every active shell $m$ at the centre satisfies
$\tau\le16 r_m^{\alpha_0}$, hence $m<n+5$.
`FocusTrace.pulse_law` in [Pulse](BoltzmannBlowup/Fluid/FocusTrace/Pulse.lean)
retains shell $n$ below and sums a geometric series above. For
$s=(1+\kappa)j-d>0$ this gives a two-sided bound of order
$\tau^{-s/\alpha_0}$ for the free absolute moment of order $j$.
`FocusTrace.Observed.transfer` in [Transfer](BoltzmannBlowup/Fluid/FocusTrace/Transfer.lean)
uses $cH\le F\le e^{T/\varepsilon^2}H+G_a+|R|$ for orders zero and one.

**Effect**

*stronger*. In the concentrating case both $\rho_F(t,0)$ and
$-\partial_t F(t,0,0)$ have order $\tau^{-6/2965}$.
The first absolute moment at $x=0$ has order $\tau^{-1563/2965}$
in that case and $\tau^{-791049/1518080}$ in the bounded case.
These comparisons hold throughout a final time interval at fixed
$\varepsilon$. The exponent $\alpha_0$ governs the time scale of one shell.
The dyadic test window in (6.3) retains the printed power $371/192$ even for the compact packets. For (3.4) this is also the shell time exponent. The concentrating free Gaussian density has order $\tau^{-3/1484}$ by `GaussianPulse.concentration_rate`.

<a id="f-c6-8"></a>

#### F-C6.8 · Partial time derivative and sharp time increment (Theorem 1(iv), §6.2)

**Paper**

At zero velocity the gain is bounded and the transport term vanishes.
In the concentrating case the density loss therefore forces
$\partial_t F(t,0,0)\to-\infty$.

**Lean**

`FocusTrace.partial_estimate` in [Velocity](BoltzmannBlowup/Fluid/FocusTrace/Velocity.lean)
bounds the scaled error
$V^{q-1}|-\partial_t F-\varepsilon^{-2}\rho_F F|$ uniformly for
$0<t<T$ and all $x,v$. The gain estimate uses the faster polynomial
and the convolution with kernel $|z-v|^{-1}$ at $q=2+1/128$.
Spatial increments of order $V^{-q}$ control the difference between
the derivatives at fixed position and along a flight.
`FocusTrace.Law.increment` in [Cusp](BoltzmannBlowup/Fluid/FocusTrace/Cusp.lean)
uses Cauchy's mean value theorem with $\tau^{1-6/2965}$.
`FocusTrace.LossProfile.cusp` in [Shape](BoltzmannBlowup/Fluid/FocusTrace/Shape.lean)
applies it at every fixed velocity.

**Effect**

*stronger*. On the concentrating branch, for each fixed $v$,
$-\partial_t F(t,0,v)\asymp\tau^{-6/2965}$ and
$F(t,0,v)-F(T,0,v)\asymp\tau^{2959/2965}$. Constants may depend on $v$.
The quotient of this increment by any higher power of $\tau$ tends
to positive infinity. This is a one-sided estimate at the endpoint.

<a id="f-c6-9"></a>

#### F-C6.9 · Normalised velocity profiles (§6.2, concentrating case)

**Paper**

The conclusion about the derivative concerns its sign and divergence
at $(x,v)=(0,0)$.

**Lean**

`FocusTrace.Observed.uniform_loss` in [Profile](BoltzmannBlowup/Fluid/FocusTrace/Profile.lean)
and `FocusTrace.LossProfile.increment` in [Shape](BoltzmannBlowup/Fluid/FocusTrace/Shape.lean)
give the two limits

$$
\frac{-\partial_t F(t,x,v)}{\rho_F(t,x)}
  \longrightarrow \frac{F(T,0,v)}{\varepsilon^2},
\qquad
\frac{F(t,0,v)-F(T,0,v)}{F(t,0,0)-F(T,0,0)}
  \longrightarrow \frac{F(T,0,v)}{F(T,0,0)}.
$$

The first holds as $(t,x)\to(T,0)$ with $0<t<T$.
The second holds as $t\uparrow T$. In each limit the supremum
over $v$ of the absolute error times $V^{129/128}$ tends to zero.
The first follows from the uniform remainder in [F-C6.8](#f-c6-8)
and continuity on compact velocity balls with a uniform exterior tail.
For the second, strict positivity of $F(T,0,0)$ permits division
of the leading coefficients. Cauchy's mean value theorem then
converts the derivative ratios to increment ratios.

**Effect**

*stronger*. Even though the density has only a two-sided power
bound here, the normalised derivative and the normalised time
increment have genuine limits in a weighted uniform norm.

<a id="f-c6-10"></a>

#### F-C6.10 · Transport through the bounded-density focus (§6.2 and Remark 3)

**Paper**

The improved velocity decay gives a continuous density at $T$.
The mild solution continues locally across $T$ and the spatial
derivatives detected by (6.3) become unbounded.

**Lean**

`FocusTrace.polynomial_bound` and `FocusTrace.through` in
[Bounded](BoltzmannBlowup/Fluid/FocusTrace/Bounded.lean) use the
uniform decay $V^{-3-1/512}$ on the entire solution slab $[0,U]$.
Conservation of collision energy gives an integrable majorant
for the gain. The density and signed collision source are jointly
continuous. Differentiating the mild identity now includes $t=T$.

**Effect**

*stronger*. Every function $t\mapsto F(t,y+tv/\varepsilon,v)$
is $C^1$ through the focus. In particular the partial time derivative
at $v=0$ exists there when $0<T<U$. This concerns transport along
each characteristic and is consistent with the spatial breakdown
in Theorem 1(iv) and Remark 3.

<a id="fluid-proof-8"></a>

### §6 · Global continuation and the Leray limit (Remark 4, `sec:conclude`)

<a id="f-c7-1"></a>

#### F-C7.1 · Renormalised solutions with boundary terms (Remark 4, `sec:conclude`)

**Paper**

Remark 4 uses GSR Definition 2.1 and the mass and entropy conclusions
of Theorem 2.2. The reflection kernel uses ordinary area on the sphere.

**Lean**

`Reflection.formula_ae` and `Reflection.production_formula` in
[RefOperator](BoltzmannBlowup/Fluid/LerayEntropy/RefOperator.lean)
give the changes of variables for the collision operator and production.
`Renormalized` and `Renormalized.Global` in
[Basic](BoltzmannBlowup/Fluid/Renormalized/Basic.lean) include
local phase $L^1$ continuity, the renormalised kinetic equation, local
mass conservation and the entropy inequality. `Renormalized.Balance`
records both boundary terms on all closed subintervals. Entropy is
finite at every time and measured from the initial endpoint.
`Renormalized.FinitePair` excludes a set of positive measure on
which exactly one collision product vanishes. Production at two
zero products is zero.

**Effect**

*different form*. The formulation on closed intervals keeps the
traces needed at the join. The finite-pair condition implements
infinite cost in a formulation with real integrals.

<a id="f-c7-2"></a>

#### F-C7.2 · Existence from the trace (Remark 4, `sec:conclude`)

**Paper**

GSR Theorem 2.2 supplies a future solution with finite entropy,
including the mass and entropy bounds used for the continuation.

**Lean**

`Global.Restart` in [Data](BoltzmannBlowup/Fluid/Global/Data.lean)
requires continuity in phase, strict positivity and finite entropy.
`Global.lower_of_compact` obtains a positive multiple of $M$ below
each trimmed datum. That multiple can depend on the cap.
`Global.Restart.approximation` in
[Approximation](BoltzmannBlowup/Fluid/Global/Approximation.lean)
constructs solutions with collision frequency $\rho/(1+\rho/a)$.
`Renormalized.uniform_moment` and `Renormalized.source_bound` in
[Finite](BoltzmannBlowup/Fluid/Renormalized/Finite.lean) and
[Source](BoltzmannBlowup/Fluid/Renormalized/Source.lean) control the
tails and normalised collision integrals. Spatial and temporal
averaging and finite tests of the gain give
`Global.Approximation.compactCosts` in
[Compact](BoltzmannBlowup/Fluid/Global/Compact.lean).
Comparison of logarithms along flights in `Fluid.Global.LogLimit.Budget.approximate` in [LogLimit/Main](BoltzmannBlowup/Fluid/LogLimit/Main.lean) gives local $L^1$ convergence uniformly on compact time intervals. For each normaliser the capped sources converge strongly in local $L^1_{t,x,v}$ along the same subsequence by `Fluid.Global.Passage.source` in [BalanceLimit/Source](BoltzmannBlowup/Fluid/BalanceLimit/Source.lean). This gives the kinetic equation. Lower
semicontinuity of production gives `Global.Approximation.limit_entropy`
in [FatouEntropy](BoltzmannBlowup/Fluid/Renormalized/FatouEntropy.lean).
`Global.Restart.existence` in
[Main](BoltzmannBlowup/Fluid/Global/Main.lean) assembles the solution.

**Effect**

*different route*. The proof establishes the instance of GSR needed
here for the constant Maxwell kernel. The class of restart data is
narrower than the general finite-entropy class of GSR. Every trace
used in the construction belongs to it. The trace itself may decay
faster than $M$. The global limit is allowed to vanish.

<a id="f-c7-3"></a>

#### F-C7.3 · Joining strictly after the focus (Remarks 3 and 4, `sec:conclude`)

**Paper**

The proof describes identification of the boundary terms using
the strong trace at $T$ and the characteristic chain rule before $T$.

**Lean**

`Renormalized.of_trace` in
[Trace](BoltzmannBlowup/Fluid/Renormalized/Trace.lean) supplies
the closed initial slab. `Global.continuation` in
[Main](BoltzmannBlowup/Fluid/Global/Main.lean) glues the two intervals
using the translated global solution. `Diagonal.global` and
`Diagonal.global_smooth` in [Family](BoltzmannBlowup/Fluid/Global/Family.lean)
and [RegularLimit](BoltzmannBlowup/Fluid/LerayEntropy/RegularLimit.lean)
apply this at the longer endpoint $U_n>T$ of the diagonal.
`GlobalFamily.agreement` preserves the pointwise values there and
at all earlier times.

**Effect**

*stronger*. Both focused alternatives and the comparison solution
smooth through $T$ retain the whole mild interval of Remark 3, even
at phase points on an exceptional slice.

<a id="f-c7-4"></a>

#### F-C7.4 · Initial momentum and energy matching (Remark 4, `sec:conclude`)

**Paper**

The $O(\varepsilon^4)$ estimates on the pulse moments in $L^1_x$
and $L^\infty_x$ imply the $L^2_x$ bound. The initial entropy
matches the fluid energy as in the discussion following GSR (2.27).

**Lean**

`Small.initial_square` in [Small](BoltzmannBlowup/Fluid/Conclusion/Small.lean)
bounds the squared norm by $\varepsilon^8$.
`GlobalFamily.initial_current` in
[InitialCurrent](BoltzmannBlowup/Fluid/Current/InitialCurrent.lean)
gives convergence of the physical initial current in $L^2_x$.
Using `GlobalFamily.entropy` from
[Family](BoltzmannBlowup/Fluid/Global/Family.lean),
`GlobalFamily.initial_strong` and `GlobalFamily.initial_velocity` in
[InitialStrong](BoltzmannBlowup/Fluid/Current/InitialStrong.lean)
prove strong $L^2_{x,v}$ convergence of the initial square-root
fluctuation to $\sqrt M\,v\cdot u(0,x)/2$ and strong $L^2_x$
convergence of its momentum projection.

**Effect**

*stronger*. The moment estimate and entropy match also determine
the full initial square-root mode in norm.

<a id="f-c7-5"></a>

#### F-C7.5 · Fluxes and acoustic oscillations (Remark 4, `sec:conclude`)

**Paper**

Remark 4 invokes GSR Theorem 2.4 for the fluid limit.

**Lean**

`LerayEntropy.Convergence.energy` in
[Energy](BoltzmannBlowup/Fluid/LerayEntropy/Energy.lean)
and `LerayEntropy.Convergence.constitutive` in
[Laws](BoltzmannBlowup/Fluid/LerayEntropy/Laws.lean)
give the sharp entropy bound and the strain law.
`LerayEntropy.viscosity_eq` and `LerayEntropy.conductivity_eq` in
[Coefficients](BoltzmannBlowup/Fluid/LerayEntropy/Coefficients.lean)
give viscosity two and thermal conductivity three.
`Spectral.gap` in [Main](BoltzmannBlowup/Fluid/Spectral/Main.lean)
and `LerayEntropy.Family.short` in
[Main](BoltzmannBlowup/Fluid/LerayFlight/Main.lean) control the
microscopic energy. `LerayEntropy.Family.defect` in
[Source](BoltzmannBlowup/Fluid/LerayMicro/Source.lean)
uses a rational normaliser whose derivative has zero slope at
equilibrium. `Spectral.stress_limit` in
[Limit](BoltzmannBlowup/Fluid/Spectral/Limit.lean)
identifies the two halves of the traceless convective stress.
`LerayFlight.Acoustic.gradient` in
[Dispersion](BoltzmannBlowup/Fluid/LerayFlight/Dispersion.lean)
uses outward translations of radial test profiles on disjoint
annuli. Together with spatial averaging this gives
`LerayEntropy.Convergence.velocity_strong` in
[Strong](BoltzmannBlowup/Fluid/LerayAveraging/Strong.lean).
`LerayEntropy.Convergence.weak_flow` in
[FluidLimit](BoltzmannBlowup/Fluid/LerayEntropy/FluidLimit.lean)
gives the limiting momentum and energy laws.

**Effect**

*different route*. The proof derives the velocity conclusion used
in Remark 4 for this kernel on the whole space. It uses the heat
mode in the pressure balance. A general cross-section theorem and
an equation for a limiting temperature are outside that conclusion.

<a id="f-c7-6"></a>

#### F-C7.6 · A common subsequence and all time traces (Remark 4, `sec:conclude`)

**Paper**

The energy-matched limit is a Leray velocity. The convergence
in Theorem 1(ii) identifies it with $u$ before $T$.

**Lean**

`GlobalFamily.identification_subseq` in
[Identification](BoltzmannBlowup/Fluid/Current/Identification.lean)
gives the identification almost everywhere.
`LerayEntropy.WeakFlow.representative` in
[Representative](BoltzmannBlowup/Fluid/Current/Representative.lean)
chooses a jointly measurable, weakly continuous $L^2_x$ representative
equal to $u$ at every time before $T$. Its energy inequality is
measured from zero. `LerayEntropy.LerayRepresentative.spacetime` in
[Spacetime](BoltzmannBlowup/Fluid/LerayAveraging/Spacetime.lean)
gives the endpoint weak law. `LerayEntropy.Convergence.current_strong`
in [Current](BoltzmannBlowup/Fluid/LerayMicro/Current.lean)
gives strong convergence of the actual physical currents on every
bounded space-time cylinder. `global_independent` in
[GlobalDiagonal](BoltzmannBlowup/Fluid/LerayEntropy/GlobalDiagonal.lean)
and `global_theorem` in
[Applications](BoltzmannBlowup/Fluid/LerayEntropy/Applications.lean)
combine these results for the independent and matched targets.

**Effect**

*stronger*. The three solutions use the same subsequence. Each
velocity has a weak left trace at $T$ and satisfies the integrated
momentum identity and the energy inequality from time zero at every
future time. The theorem does not assert that the three limiting velocities agree for $t>T$.

<a id="f-c7-7"></a>

#### F-C7.7 · The zero trajectory for all times (Remarks 2 and 4, `sec:conclude`)

**Paper**

Remark 2 allows the identically zero fluid trajectory with an
independent focusing profile. Remark 4 supplies a global limit.

**Lean**

`global_unconditional` in
[Applications](BoltzmannBlowup/Fluid/LerayEntropy/Applications.lean)
gives a global family of this kind. `GlobalFamily.current_zero` in
[ZeroCurrent](BoltzmannBlowup/Fluid/LerayEntropy/ZeroCurrent.lean)
uses the uniform bound by the initial scaled entropy and the
quadratic current error.

**Effect**

*stronger*. For every spatial ball the actual currents converge to
zero in spatial $L^1$ uniformly over $t\ge0$, along the original
sequence.

<a id="scope"></a>

## D · Not formalised

<a id="f-d-input"></a>

### F-D-Input · Construction of the external trajectory (§1.2, AB Theorem 1.1)

**Paper**

The same-field example invokes a whole-space Navier–Stokes trajectory and its quantitative estimates. The paper explicitly excludes verification of the numerical certificate.

**Lean**

`Fluid.AlpogeBuckmaster` in [External/Input](BoltzmannBlowup/Fluid/External/Input.lean) expresses the external input. For each trajectory satisfying that predicate, `Fluid.GaussianPulse.global_application` in [GaussianPulse/Main](BoltzmannBlowup/Fluid/GaussianPulse/Main.lean) and `Fluid.Registry.application` in [ChallengeStatement/Fluid/Main](BoltzmannBlowup/ChallengeStatement/Fluid/Main.lean) supply the prescription at $T=1/2$. `Fluid.conditional_example` in [MainTheorem](BoltzmannBlowup/Fluid/MainTheorem.lean) gives an existential version under the same premise. The formalisation assumes the trajectory data in this application and leaves the construction from a similarity profile and the numerical certificate outside its scope.

**Effect**

*not formalised*. These are the boundaries of the conditional application. The implication from the stated trajectory data to (H), the Boltzmann construction and the Leray limit are all proved internally.

<a id="f-d-context"></a>

### F-D-Context · The literature and the rapid-decay question (§1.3, Remark 4)

**Paper**

The introduction compares regimes of well-posedness and leaves open global smoothness for uniformly rapidly decreasing data. Remark 4 cites an existence theorem and a hydrodynamic limit for much wider classes.

**Lean**

The files cited in [F-C6.4](#f-c6-4) establish the obstruction for these initial data. `Fluid.Global.continuation`, `Fluid.Diagonal.global_diagonal` in [Global/Main](BoltzmannBlowup/Fluid/Global/Main.lean), [LerayEntropy/GlobalDiagonal](BoltzmannBlowup/Fluid/LerayEntropy/GlobalDiagonal.lean) give the continuation and limit needed here. The wider classifications in the literature and the open regularity problem have no Lean statements in this project.

**Effect**

*not formalised*. The global result is for the kinetic solutions under study. No general theorem covering all collision kernels or all conclusions of the cited limit theory is claimed.

<a id="additional"></a>

## E · Additional results in Lean

<a id="f-e-entropy"></a>

### F-E-Entropy · Strict positivity and simultaneous smallness (abstract, Theorem 1(i))

**Paper**

The initial entropy can be arbitrarily small. The independent prescription includes the zero fluid trajectory.

**Lean**

`Fluid.GaussianPulse.ExactConstruction.entropy_pos`, `Fluid.GaussianPulse.ExactConstruction.small_entropy`, `Fluid.Heavy.entropy_pos`, `Fluid.GlobalConclusion.small_entropy`, `Fluid.unconditional_small_entropy` in [GaussianPulse/Construction/Entropy](BoltzmannBlowup/Fluid/GaussianPulse/Construction/Entropy.lean), [Global/SmallEntropy](BoltzmannBlowup/Fluid/Global/SmallEntropy.lean), [MainTheorem](BoltzmannBlowup/Fluid/MainTheorem.lean) show that a single member of the sequence can be chosen with arbitrarily small positive Knudsen number, both singular entropies strictly between zero and a given tolerance, and the regular comparison entropy below that tolerance. Each gas has its own global continuation.

**Effect**

*stronger*. The strict lower bound excludes an equilibrium datum or a modification of equilibrium on a null set in both singular families.

<a id="f-e-trace"></a>

### F-E-Trace · Higher information at the focusing time (Theorem 1(iv), Remark 3)

**Paper**

The alternatives describe concentration of the number density or the loss of third-order regularity at bounded density.

**Lean**

`Fluid.FocusTrace.Endpoint`, `Fluid.FocusTrace.endpoint`, `Fluid.focused_perturbation` in [FocusTrace/Main](BoltzmannBlowup/Fluid/FocusTrace/Main.lean), [Conclusion/Fixed](BoltzmannBlowup/Fluid/Conclusion/Fixed.lean) preserve two-sided absolute first moment laws, divergence along every punctured approach within the slab and, on the concentrating branch, rates and velocity profiles for the partial time derivative and time increment. The bounded case retains continuous transport derivatives. See [F-C6.6](#f-c6-6) through [F-C6.10](#f-c6-10).

**Effect**

*stronger*. These rates describe the chosen compact pulse. They are additional results about these witnesses, beyond the rates asserted in the manuscript.

<a id="f-e-gaussian"></a>

### F-E-Gaussian · Velocity moments of the Gaussian series (§6.2 and Remark 3)

**Paper**

The paper distinguishes divergent density from bounded density and obtains loss of regularity at the spatial origin.

**Lean**

`Fluid.GaussianPulse.moment_laws`, `Fluid.GaussianPulse.moment_rates` in [GaussianPulse/Trace/Main](BoltzmannBlowup/Fluid/GaussianPulse/Trace/Main.lean) give two-sided laws for every nonnegative real moment order of the free pulse, with logarithms at the two transition orders. `Fluid.GaussianPulse.ChosenFamilies.moment_rates`, `Fluid.GaussianPulse.ChosenFamilies.central` in [GaussianPulse/Trace/Main](BoltzmannBlowup/Fluid/GaussianPulse/Trace/Main.lean) transfer sharp estimates to the selected nonlinear gases below order $3/2$. In the concentrating case the density and negative time derivative at zero velocity have exponent $3/1484$ in $T-t$, and the temporal increment has exponent $1481/1484$. The first absolute moment has exponent $783/1484$ in the concentrating case and $387/742$ for bounded density.

**Effect**

*stronger*. For higher nonlinear moments the comparison gives lower bounds on extended integrals. The full two-sided time estimates at those orders concern the free pulse. `Fluid.GaussianPulse.moment_across`, `Fluid.GaussianPulse.ChosenFamilies.moment_across` in [GaussianPulse/Trace/Main](BoltzmannBlowup/Fluid/GaussianPulse/Trace/Main.lean) give the corresponding estimates on both sides of the focus in terms of $|T-t|$. The statements about the time derivative and the temporal increment are from the left. The [compact construction](#f-e-trace) has its own exponents.

<a id="f-e-flight"></a>

### F-E-Flight · Decay of the differentiated attenuation (§6.1, before (6.1), `eq:error`)

**Paper**

On the flight the density defect has size $O(V^{-b})$. A uniform bound on its spatial derivative suffices in (6.1).

**Lean**

`Fluid.UniformPerturb.Fast.critical_mass`, `Fluid.UniformPerturb.Fast.narrow_flight_q` in [UniformPerturb/Critical](BoltzmannBlowup/Fluid/UniformPerturb/Critical.lean) control two velocity integrals. The first uses the spatial weights of the dispersed part and the second integrates the narrow derivative along a flight. `Fluid.UniformPerturb.Fast.collision`, `Fluid.UniformPerturb.Fast.Relation.bound`, `Fluid.UniformPerturb.Fast.increments` in [UniformPerturb/Source](BoltzmannBlowup/Fluid/UniformPerturb/Source.lean), [UniformPerturb/Clock](BoltzmannBlowup/Fluid/UniformPerturb/Clock.lean), [UniformPerturb/Localized](BoltzmannBlowup/Fluid/UniformPerturb/Localized.lean) control spatial displacements with weight $N_q+K(B_{3+b,1}+B_{9/2,b})$. The resulting estimates are `Fluid.UniformPerturb.Fast.action_lipschitz`, `Fluid.UniformPerturb.Fast.action_derivative`, `Fluid.UniformPerturb.Fast.coefficient_derivative` in [UniformPerturb/Fast](BoltzmannBlowup/Fluid/UniformPerturb/Fast.lean).

**Effect**

*stronger*. The spatial Lipschitz constant of the integrated loss is $O(V^{-b})$ throughout the mild interval. Its derivative and the derivative of the attenuation multiplier satisfy that bound before the focus. The estimate across the focus concerns increments.
