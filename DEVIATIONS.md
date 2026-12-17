# Scope, conventions and proof choices

This register compares the Lean development with the
[TeX manuscript](manuscript/Boltzmann-singularity-focusing-noncutoff.tex).
Theorem 1, Lemma 2, Propositions 3 and 4 and
Corollary 5 have unconditional proofs under their stated hypotheses.
The [correspondence table](CORRESPONDENCE.md) separates assertions of
the paper from additional consequences. The general claim about the
computability of constants is outside the proved statements.

## How to read an entry

Each identifier is stable. **Paper** gives the relevant claim or argument.
**Lean** describes how it is represented and links to the source files.
**Effect** classifies the distinction. A different route retains the
conclusion. A different form changes notation or the way a property is
expressed. A stronger result includes the paper's case. The conventions
in Part A apply throughout. Lean names have the prefix `Boltzmann.`
unless the namespace `BoltzmannChallenge` is explicit.

<a id="part-a"></a>

## A · Standing conventions and modelling choices

<a id="a-1"></a>

### A.1 · Phase space and measures

*§1, (1.1)–(1.2)*

**Paper**

The phase space is ℝ³ × ℝ³ with Lebesgue measure. Time runs from 0 to 2.

**Lean**

Each copy of ℝ³ is a real Euclidean space indexed by `Fin 3`. A gas takes time, position and velocity as successive arguments. Products are reassembled for joint derivatives and integrals. Values outside the prescribed slab have no significance. Norm equivalence in finite dimension permits the use of the product norm for phase derivatives and the Euclidean product for Plancherel. See [`Vel`](Boltzmann/Conventions.lean), [`Gas`](Boltzmann/Conventions.lean), [`phaseD`](Boltzmann/Derivatives.lean), [`MemSobolev`](Boltzmann/Data/Statements.lean).

**Effect** · *choice*

<a id="a-2"></a>

### A.2 · Angular representatives

*§1, assumptions (C) and (N)*

**Paper**

The folded polar density satisfies the assumptions up to null sets. The noncutoff upper constants can be different on the two subintervals.

**Lean**

The standalone theorem assumes measurability and nonnegativity almost everywhere on the physical interval. A measurable version is corrected on an exceptional set to satisfy the internal law pointwise. Taking the maximum combines the two upper bounds. The measures and their angular restrictions are unchanged. The Boolean flag separates finite mass at s = 0 from logarithmically infinite mass at s = 0. See [`BoltzmannChallenge.AngularNoncutoff`](Boltzmann/ChallengeStatement/Statement.lean), [`AngularLaw.exists_representative`](Boltzmann/Angular/Representative.lean), [`foldedMeasure_congr`](Boltzmann/Angular/Representative.lean).

**Effect** · *different form*

<a id="a-3"></a>

### A.3 · Surface measure, folding and the half-angle

*§1, (1.1) and §2, (2.1)*

**Paper**

The kernel is folded to the forward hemisphere before defining the bilinear operator. In (N) angular truncations are integrated in azimuth first.

**Lean**

The physical statement starts from β(θ) dθ and a probability measure on the perpendicular circle. Projecting and normalising a uniform ball sample gives that law. A separate spherical integration theorem recovers the factor 2π sin θ and proves folding for nonnegative tests of the diagonal jump. Internally ρ = tan(θ/2) and a transformed partner velocity are used. Values on the velocity diagonal and polar null sets do not affect the operator. See [`Area.lintegral_sphere`](Boltzmann/Angular/Area/Integration.lean), [`AngularLaw.lintegral_original_jump`](Boltzmann/Angular/Area/Symmetrisation.lean), [`scatteringIntegral_angle`](Boltzmann/ChallengeStatement/Angle.lean).

The [`Spherical.Q`](Boltzmann/Spherical/Kernel.lean) formulation begins directly with a measurable differential cross section b, nonnegative on (−1,1). It integrates the signed jump against the product of Lebesgue measure in the partner velocity and surface area on the sphere. In (C) it omits only the two null poles. In (N) it omits both caps of opening h before taking the limit as h decreases to zero. For every continuous velocity profile, [`Spherical.agreement`](Boltzmann/Spherical/Main.lean) proves equivalence with the physical angle predicate, including absolute convergence of gain and loss at each required truncation. [`Spherical.finite_time_focusing`](Boltzmann/Spherical/Main.lean) uses this form throughout Theorem 1 and §6.

**Effect** · *different form*

<a id="a-4"></a>

### A.4 · Derivatives and boundaries

*(1.1), (1.3) and `sec:limit`*

**Paper**

The PDE is written with the transport operator and classical time derivatives, one-sided at the slab boundaries.

**Lean**

The classical identity is a derivative along the free line within the interval. The chain rule gives the Eulerian identity for the constructed solution. Iterated derivatives within the slab and ordinary derivatives coincide in its interior. All phase derivatives are Fréchet derivatives. The hypotheses on competitors only require the derivative along each line at interior ordinary times. See [`ClassicalAt`](Boltzmann/Equation.lean), [`ClassicalAt.iff_pointwise`](Boltzmann/Limit/Pointwise.lean), [`slabD_eq_timeD`](Boltzmann/Derivatives.lean), [`FocusingSolution.eulerian`](Boltzmann/Limit/Eulerian.lean).

**Effect** · *different form*

<a id="a-5"></a>

### A.5 · Integrals and exceptional slices

*(1.1), (3.2)–(3.4) and `sec:limit`*

**Paper**

Convergent integrals and pointwise formulas are used on their indicated domains. A single exceptional time can be omitted in the time integral.

**Lean**

Real integrals in Lean have a totalised value, so convergence is included explicitly in the solution and bound predicates. Nonnegative integrals use extended values. The time-one value of a singular weight or source is immaterial in spacetime integrals. Pointwise estimates retain their exceptional-time hypotheses. For k ≥ 1 the PDE itself is proved at the focus. See [`Geometry.IntegralBound`](Boltzmann/Geometry/IntegralBound.lean), [`BoltzmannChallenge.FiniteCollision`](Boltzmann/ChallengeStatement/Statement.lean), [`Distributional`](Boltzmann/Data/Weak.lean), [`UniformPhaseLimit.classical_through`](Boltzmann/Theorem/Focus.lean).

**Effect** · *choice*

<a id="part-b"></a>

## B · Theorem 1 and the physical-angle statement

<a id="b-1"></a>

### B.1 · Solution and initial condition

*`theo:main`, (1.1)–(1.2)*

**Paper**

The solution on [0,2] is nonnegative and distributional, with the given initial condition.

**Lean**

The initial condition is pointwise. The distributional identity tests against compactly supported smooth functions inside the open spacetime slab. Both pairings are absolutely integrable. In the physical statement a common source agrees with the indicated collision value at all required classical times. Its values almost everywhere are thereby fixed. See [`BoltzmannChallenge.Solution`](Boltzmann/ChallengeStatement/Statement.lean), [`UniformPhaseLimit.solves`](Boltzmann/Passage/Solves.lean), [`Solves.physical`](Boltzmann/ChallengeStatement/Original.lean).

**Effect** · *different form*

<a id="b-2"></a>

### B.2 · Strict positivity and smoothness

*`theo:main` (i), `sec:limit`*

**Paper**

The solution is strictly positive and smooth away from the focus, including at the two outer endpoints with one-sided derivatives.

**Lean**

At a fixed position the approximation provides a velocity with a strictly positive value. Positivity of the gain spreads to a larger ball. A zero would contradict the sign of the characteristic derivative, including the left derivative at 2. Repeated differentiation on intervals of rapid decay gives joint smoothness. See [`Approximation.exists_positive_velocity`](Boltzmann/Angular/Positivity.lean), [`Solves.positive_off_focus`](Boltzmann/Angular/Positivity.lean), [`Fast.smooth_off_focus`](Boltzmann/Fast/Smooth.lean).

**Effect** · *different route*

<a id="b-3"></a>

### B.3 · Tensor form of the mixed estimate

*`theo:main` (ii), `eq:approx` (1.3)*

**Paper**

The estimate is indexed by a phase multi-index I and an integer time order i ≤ k.

**Lean**

The operator norm of the entire j-th phase derivative controls each coordinate derivative with j = |I|. A single constant for each j works for the finitely many time orders, for the solution and for the difference from the free profile. The sequence of constants is fixed before ε. See [`PhaseRegular`](Boltzmann/Estimates.lean), [`Approximation`](Boltzmann/Estimates.lean), [`Fast.regularity`](Boltzmann/Fast/Regularity.lean).

**Effect** · *different form*

<a id="b-4"></a>

### B.4 · All real Sobolev orders

*`theo:main` (ii)*

**Paper**

The gas is continuous in time with values in Hᵃ(ℝ⁶) for every real a ≥ 0.

**Lean**

For these integrable, square-integrable densities, the squared norm uses the weight (1 + |ξ|² + |ζ|²)ᵃ and Mathlib’s Fourier convention with factor 2π. Two successive transforms agree almost everywhere with the L² Fourier isometry on the Euclidean product. The continuity predicate is equivalent to norm continuity of the weighted transform in complex L². All assertions are on the finite-mass domain. See [`phaseTransform_eq_L2_fourier`](Boltzmann/Data/Hilbert.lean), [`memSobolev_iff_plancherel`](Boltzmann/Data/Hilbert.lean), [`continuousSobolev_iff_plancherel`](Boltzmann/Data/Hilbert.lean).

**Effect** · *different form*

<a id="b-5"></a>

### B.5 · Uniform signed blow-up

*`theo:main` (iii), `eq:blow` (1.4)*

**Paper**

The negative of the next time derivative is comparable to ε² times the rate as u decreases to zero, uniformly over the phase ball.

**Lean**

Two positive comparison constants and the ball radius precede ε. A single eventual quantifier for positive u comes before all points in the closed ball. In particular the derivative tends to minus infinity uniformly. The rate retains the second logarithm at α = s = 0 in (N). See [`Focusing`](Boltzmann/Main.lean), [`Blowup`](Boltzmann/Estimates.lean), [`Blowup.uniform_atBot`](Boltzmann/Radial/Sharpness.lean).

**Effect** · *different form*

<a id="b-6"></a>

### B.6 · Order of the singularity

*After `theo:main`*

**Paper**

First derivative blow-up occurs precisely for 5 < p ≤ 3 + d.

**Lean**

The criterion is an equivalence for divergence from the left for the constructed gas. In addition the last continuous derivative has no finite left derivative at every point in the ball. The lower time orders are continuous on the closed slab. See [`FocusingSolution.first_derivative_iff`](Boltzmann/Radial/Consequences.lean), [`FocusingSolution.sharp_order`](Boltzmann/Radial/Consequences.lean).

**Effect** · *stronger*

<a id="b-7"></a>

### B.7 · The standalone comparator statement

*`theo:main` and `sec:consequences`*

**Paper**

Theorem 1 is followed by density and classical-solution observations. Uniqueness and Schwartz approximation appear in §6.

**Lean**

The standalone theorem includes these results. It uses the original angle, the outgoing physical velocities and explicit quantifiers on β. The solution and uniqueness use a common amplitude threshold. The truncated family may use its own threshold independent of R. The comparator input contains exactly one intentional hole. [Solution.lean](Solution.lean) states the identical theorem and supplies its proof through the library. No declaration of [Challenge.lean](Challenge.lean) is imported into that proof. See [`BoltzmannChallenge.finite_time_focusing`](Solution.lean), [`challenge_statement`](Boltzmann/ChallengeStatement/Main.lean), [`FocusingWithUniqueness.physical`](Boltzmann/ChallengeStatement/Original.lean), [`SchwartzApproximation.physical`](Boltzmann/ChallengeStatement/Schwartz.lean).

**Effect** · *different form*

<a id="part-c"></a>

## C · Results and arguments by section

## §1 · Introduction and main result

<a id="c1-1"></a>

### C1.1 · Sharp data bounds

*`eq:data` (1.2)*

**Paper**

Completing the square gives a comparison for the spatial supremum and the strict finite-energy threshold.

**Lean**

The maximum is attained at an explicit point of each free slice. Translating the spatial Gaussian and integrating the bracket tail also gives strict integrability criteria for integer velocity moments, with the mass and energy cases singled out. See [`free_completed_square`](Boltzmann/Data/Gaussian.lean), [`free_spatial_max`](Boltzmann/Data/Gaussian.lean), [`peak_bounds`](Boltzmann/Data/Gaussian.lean), [`integrable_free_moment_iff`](Boltzmann/Data/Energy.lean).

**Effect** · *stronger*

<a id="c1-2"></a>

### C1.2 · Inverse-power relation

*After Theorem 1*

**Paper**

The relation γ = 1 − 4s for inverse powers is cited from the literature.

**Lean**

Assuming that equality, arithmetic gives d = 1 − 2s and rules out a singularity of order one in this construction. The physical derivation of the relation is an external input. See [`d_inverse_power`](Boltzmann/Radial/Examples.lean), [`Parameters.inverse_power_order`](Boltzmann/Radial/Examples.lean).

**Effect** · *different form*

<a id="c1-3"></a>

### C1.3 · Comparisons with other regimes

*§1, previous results*

**Paper**

The compression profile has infinite total mass. The text compares density and velocity-weight hypotheses to earlier results.

**Lean**

The Maxwellian identity, local and total mass, free transport and vanishing of the collision term are proved directly. The finite-mass obstruction is expressed by infinite measure of every positive density sublevel set. For the focusing datum the velocity exponent threshold is proved as an equivalence. These comparisons use only the particular explicit profiles and hypotheses appearing here. See [`KineticCompression.classical`](Boltzmann/Applications/Compression.lean), [`KineticCompression.density_sublevel_infinite`](Boltzmann/Applications/Compression.lean), [`datum_velocitySup_lt_top_iff`](Boltzmann/Applications/VelocityWeights.lean).

**Effect** · *stronger*

## §2 · The singularity at time one

<a id="c2-1"></a>

### C2.1 · Change of variables

*`eq:change` (2.1)*

**Paper**

The collision operator is expressed using the outgoing partner and the half-angle.

**Lean**

The change of variables acts on a sampled orthogonal frame. Frame invariance and radial dilation give the gain Jacobian. Nonnegative integrals are transported before subtraction, then the signed identity is obtained under the relevant convergence hypotheses. The noncutoff identity is recovered by angular limits. See [`preserve_gainFrame`](Boltzmann/Collision/Rotation.lean), [`lintegral_gain`](Boltzmann/Collision/Gain.lean), [`scatteringIntegral_eq_carleman`](Boltzmann/Collision/Carleman.lean), [`HasCollision.tendsto_angle`](Boltzmann/Uniqueness/Original.lean).

**Effect** · *different route*

<a id="c2-2"></a>

### C2.2 · Hermite recurrence

*`eq:fast` (2.3)*

**Paper**

The tail is positive for the prescribed time order after shrinking the phase ball and increasing the velocity threshold.

**Lean**

The real Hermite recurrence is valid in arbitrary order. The sign proof uses explicit sufficient bounds on the tilt argument, simultaneously through the ceiling of p. The extra truncating factor is handled in the same calculation. See [`Fast.hermite_step`](Boltzmann/Fast/Hermite.lean), [`Fast.iteratedDeriv_free_ray`](Boltzmann/Fast/Formula.lean), [`Fast.hermite_argument_ge`](Boltzmann/Fast/Tail.lean), [`Fast.iteratedDeriv_truncated_lower`](Boltzmann/Fast/Tail.lean).

**Effect** · *different route*

<a id="c2-3"></a>

### C2.3 · Power and logarithmic integrals

*`eq:radial` (2.4)*

**Paper**

The scalar comparison uses rescaling above 1/u.

**Lean**

Separate lower and upper estimates on the core and tail are proved before applying polar integration. The proof keeps the angular logarithm and the radial endpoint logarithm distinct. The constants in the two comparisons can be combined by transitivity. See [`integral_radialKernel_core`](Boltzmann/Radial/Tail.lean), [`integral_radialKernel_tail`](Boltzmann/Radial/Tail.lean), [`radialKernel_comparison_space`](Boltzmann/Radial/Space.lean).

**Effect** · *different route*

<a id="c2-4"></a>

### C2.4 · Averaging and weak derivatives

*§2 after `eq:radial`*

**Paper**

Tests are smooth, nonnegative, have integral one and are supported inside the open phase ball. The time Sobolev equivalence is for 1 ≤ q < ∞.

**Lean**

The bounds hold for continuous tests supported in the closed ball. Smooth unit-mass tests with strictly interior support are constructed. Successive weak time derivatives are defined against compactly supported smooth tests on (0,1). Uniqueness of such representatives identifies the last derivative and gives both implications, including exclusion at qα = 1. See [`PhaseTest`](Boltzmann/Radial/Tests.lean), [`exists_phaseTest`](Boltzmann/Radial/Tests.lean), [`Blowup.phaseMean_modulus`](Boltzmann/Radial/Average.lean), [`MemTimeSobolev`](Boltzmann/Radial/Weak.lean), [`FocusingSolution.mean_threshold`](Boltzmann/Radial/Consequences.lean).

**Effect** · *stronger*

## §3 · Estimates along characteristics

<a id="c3-1"></a>

### C3.1 · Choice of exponent, weight and primitive

*`lem:geometry`, `eq:exponent` (3.1) and `eq:phi` (3.4)*

**Paper**

The auxiliary exponent in logarithmic (N) is chosen in an open interval. The lemma requires a common characteristic majorant and, in (N), a bounded primitive.

**Lean**

For (N) at s = 0 use σ = (1 − α)/4. For the other laws use σ = s. In (C) the common majorant includes the large-jump term at threshold zero. The primitive is absolutely continuous on the whole interval. When k = 0 the pointwise estimates omit the focus. Totalised powers at the exceptional point impose no constraint on the time integral. See [`sigma`](Boltzmann/Parameters.lean), [`collisionWeight`](Boltzmann/Construction/Weight.lean), [`Geometry.transportEstimate_holds`](Boltzmann/Geometry/Estimates.lean), [`Geometry.geometryEstimates_holds`](Boltzmann/Geometry/Estimates.lean).

**Effect** · *choice*

<a id="c3-2"></a>

### C3.2 · Ordinary and cutoff integrals

*`eq:ordinary` (3.2), `eq:large` (3.3) and `eq:conv` (3.5)*

**Paper**

The proof uses scale decompositions to estimate the integrals at fixed phase points and along lines.

**Lean**

Explicit integrable majorants split off the singularity near zero and the transported spatial tail. An affine change of variables supplies the Jacobian for the latter. In the cutoff estimate the same argument is specialised to a time integral or to a point mass. This gives both bounds for the common majorant. See [`Geometry.convolution_le`](Boltzmann/Geometry/Convolution.lean), [`Geometry.ordinary_estimate`](Boltzmann/Geometry/Ordinary.lean), [`Geometry.large_cutoff`](Boltzmann/Geometry/LargeCutoff.lean), [`Geometry.large_cutoff_line`](Boltzmann/Geometry/LargeCutoff.lean).

**Effect** · *different route*

<a id="c3-3"></a>

### C3.3 · Large noncutoff jumps

*`eq:large` (3.3)*

**Paper**

The proof switches between the plane perpendicular to the incoming displacement and the plane perpendicular to the jump.

**Lean**

The argument uses an equality of nonnegative integrals over orthogonal frames. The singular density is bounded before applying the exchange. The two cases in which a bracket decreases substantially are then treated by translated-plane and radial estimates. See [`lintegral_exchange`](Boltzmann/Collision/Exchange.lean), [`Geometry.spatial_estimate`](Boltzmann/Geometry/SpatialDrop.lean), [`Geometry.velocity_estimate`](Boltzmann/Geometry/VelocityDrop.lean), [`Geometry.large_noncutoff`](Boltzmann/Geometry/LargeNoncutoff.lean).

**Effect** · *different route*

## §4 · Uniform construction

<a id="c4-1"></a>

### C4.1 · Range of regularisation indices

*`prop:uniform` and `eq:uniform` (4.6)*

**Paper**

The approximation scheme is stated for n ≥ 2.

**Lean**

The construction and simultaneous bounds hold for all positive natural n, including 1. The physical derivative of each word is supplied on the slab away from time one, with one-sided derivatives at the two endpoints. The word and error estimates hold also at time one. A single amplitude threshold precedes the word quantifier. See [`proposition_uniform`](Boltzmann/Construction/Proposition.lean), [`Regularized.word_transport`](Boltzmann/Limit/Propagation.lean).

**Effect** · *stronger*

<a id="c4-2"></a>

### C4.2 · Initial family

*`eq:data` (1.2) and `eq:fields` (4.2)*

**Paper**

The initial estimates are used first for the original datum and then for the additional truncation.

**Lean**

The construction treats both profiles with shared word constants. The proof transports fields to simple coordinates and controls monomials arising from derivatives, including the Gaussian factor with a free radius. See [`Initial.word_model`](Boltzmann/Limit/InitialProfile.lean), [`Initial.word_bound`](Boltzmann/Limit/InitialDecay.lean), [`weightedData_exists`](Boltzmann/Limit/InitialData.lean).

**Effect** · *different route*

<a id="c4-3"></a>

### C4.3 · Differentiating the operator

*`eq:commute` (4.3)*

**Paper**

Commuting the transport fields generates radial coefficients and lower-order products.

**Lean**

Flows of translations, rotations and simultaneous dilations act on a common sample space. Differentiation under a fixed measure gives the single-word commutators. A recursive expression records the products, the depth of each factor and the highest term. This also allows nonsmooth angular densities. See [`Fixed.hasDerivAt_dilation`](Boltzmann/Construction/Dilation.lean), [`Fixed.regularQ_commutes`](Boltzmann/Construction/Commute.lean), [`KernelExpr.expand`](Boltzmann/Limit/Expansion.lean).

**Effect** · *different route*

<a id="c4-4"></a>

### C4.4 · Fixed regularisation

*`sec:construction`, approximation and differentiation*

**Paper**

Local iteration, nonnegativity, differentiability and continuation are used together at fixed n.

**Lean**

The weighted existence argument first gives a nonnegative order-zero solution. A local smooth Picard iteration on attained intervals has uniform finite-order estimates. The limit inherits phase derivatives and equations for the words. Uniqueness identifies it with the order-zero solution and continuation gives the whole slab. See [`exists_regularized`](Boltzmann/Existence/Continuation.lean), [`Regularized.smoothSlab`](Boltzmann/Limit/Propagation.lean), [`Regularized.development`](Boltzmann/Construction/Development.lean).

**Effect** · *different route*

<a id="c4-5"></a>

### C4.5 · Velocity directions

*After `eq:fields` (4.2)*

**Paper**

The frame argument differentiates coefficients expressing velocity derivatives through the transport fields.

**Lean**

At a point, represent a pure velocity vector using the fields and the nonsingular denominator 1 + |v|². Freeze these coefficients for the second differentiation and account for the slopes of the fields. This gives the needed local gradient and Hessian estimates without a global differentiable inverse frame. See [`exists_velocity_representation_near`](Boltzmann/Uniqueness/Frame.lean), [`velocity_gradient_bound`](Boltzmann/Uniqueness/Hessian.lean), [`velocity_hessian_c2`](Boltzmann/Construction/IntegrableWords.lean).

**Effect** · *different route*

<a id="c4-6"></a>

### C4.6 · Bilinear estimates and convergence

*`eq:bilin` (4.4), `eq:small` (4.5)*

**Paper**

The word estimates control a scalar or finite-dimensional collision term after the azimuthal cancellation.

**Lean**

The first factor is measurable up to null sets. The second is Borel measurable in velocity and uses only the empty word in (C). In (N) the word form assumes a C² phase slice. The Taylor version needs velocity C² and a local Hessian bound. Both include real exponents with the prescribed sum bound. The vector norm of the azimuthal average is absolutely integrable in the remaining variables with constants independent of dimension. The proof applies to each regularisation and the limit. See [`CompensatedIntegral`](Boltzmann/Construction/Compensated.lean), [`bilinear_integrable`](Boltzmann/Construction/IntegrableBilinear.lean), [`bilinear_words_integrable`](Boltzmann/Construction/IntegrableWords.lean), [`bilinear_words_integrable_vector`](Boltzmann/Construction/IntegrableWords.lean).

**Effect** · *different form*

<a id="c4-7"></a>

### C4.7 · Noncutoff induction

*`eq:principal` (4.7)–`eq:bootstrap` (4.9)*

**Paper**

At each order a quadratic energy, the barrier and small portions of dissipation control the commutator errors.

**Lean**

Keep a finite vector of all words up to the chosen order. A zero component avoids double counting the empty word in the reverse term. Each remainder receives a fraction 1/(number of components + 1) of the available dissipation. The signed sum is bounded using the individual absolute estimates. Comparison on a strip gives a strict uniform gap. The coefficient of the leading transport bound stays independent of the order. See [`Noncutoff.leading`](Boltzmann/Fast/Leading.lean), [`Noncutoff.absorb`](Boltzmann/Fast/Absorb.lean), [`Noncutoff.compare`](Boltzmann/Fast/Bootstrap.lean), [`Development.compare_words`](Boltzmann/Angular/WordBarrier.lean).

**Effect** · *different route*

<a id="c4-8"></a>

### C4.8 · Gaussian cutoff weight

*Remark following Proposition 3*

**Paper**

In (C) a Gaussian in Y can replace the spatial power.

**Lean**

Start with polynomial propagation and compare to a Gaussian plus a polynomial error. Iterating the estimate contracts the error coefficient to zero. The Gaussian estimates use a common enlarged admissible characteristic majorant for the initial family and all words. See [`Geometry.Gaussian.common_bounds`](Boltzmann/Geometry/GaussianEnvelope.lean), [`Geometry.Gaussian.regularized`](Boltzmann/Geometry/GaussianUniform.lean).

**Effect** · *different route*

## §5 · Passage to the limit and time regularity

<a id="c5-1"></a>

### C5.1 · A single subsequence for the phase jets

*`sec:limit`, compactness*

**Paper**

The manuscript extracts a diagonal subsequence in free coordinates and identifies the phase derivatives.

**Lean**

Use the characteristic increments and one more phase derivative to prove equicontinuity on compact sets. For each derivative order, Arzelà–Ascoli gives a compact closure in the space of continuous tensor fields. Lean extracts a single subsequence from the countable product of those compact closures. Passing to the limit in the derivative identities identifies them as derivatives of the same limit. Word estimates also pass through this subsequence. See [`PhaseBounds.tensor_subsequence`](Boltzmann/Limit/Subsequence.lean), [`PhaseBounds.subsequence`](Boltzmann/Limit/Identify.lean), [`UniformWords.compactness`](Boltzmann/Limit/Words.lean).

**Effect** · *different route*

<a id="c5-2"></a>

### C5.2 · Local convergence of the collision terms

*`sec:limit`, first paragraph*

**Paper**

The collision terms converge locally away from time one.

**Lean**

First freeze the outgoing velocity in the transformed integral. For a moving point translate both profiles so that the output is zero and all azimuthal planes are fixed. The dominating function is locally uniform off the focus. The selected subsequence converges locally uniformly jointly in all variables, including at the two outer endpoints relative to the slab. See [`Passage.tendsto_regularized`](Boltzmann/Passage/Convergence.lean), [`Passage.Slice.outside_view`](Boltzmann/Passage/Local.lean), [`Constructed.sources_locallyUniformly`](Boltzmann/Passage/Local.lean).

**Effect** · *different route*

<a id="c5-3"></a>

### C5.3 · Symmetric weak form

*`sec:limit`, compactness and conservation*

**Paper**

Angular averaging and the flight of the faster particle control the weak test increment and justify pre-postcollisional exchange.

**Lean**

The transport identity with the pointwise source and the symmetric test identity are separate conclusions for the same gas. An additional pair majorant integrates the two transported spatial weights in space and time, gaining inverse relative speed. The truncated pre-post exchange is applied before taking the angular limit. See [`Geometry.integrable_pairCost`](Boltzmann/Geometry/Pair.lean), [`Symmetric.Bounds.exchange`](Boltzmann/Angular/Weak/Exchange.lean), [`Solves.symmetric`](Boltzmann/Angular/Weak/Main.lean), [`Solves.tendsto_symmetric`](Boltzmann/Angular/Weak/Main.lean).

**Effect** · *different route*

<a id="c5-4"></a>

### C5.4 · Conservation and global integrals

*`theo:main` (i), `sec:limit`*

**Paper**

Conservation at fixed regularisation and a uniform higher moment control tails in the limit.

**Lean**

At fixed regularisation, clipped signed observables and dominated convergence justify the balance of invariants. At a fixed time the W envelope dominates the integrals of the converging sequence. The phase moment estimate is available independently. Absolute entropy uses the Gaussian remainder bound. See [`Regularized.conservative`](Boltzmann/Data/Approximants.lean), [`phase_moments_of_W`](Boltzmann/Data/Moments.lean), [`UniformPhaseLimit.conservative`](Boltzmann/Data/Conclusions.lean), [`UniformPhaseLimit.integral_bounds`](Boltzmann/Data/Consequences.lean).

**Effect** · *different route*

<a id="c5-5"></a>

### C5.5 · Transported moments of all real orders

*`eq:mom` (5.1)*

**Paper**

The argument uses an angular sign for separated pairs and a split at a time-dependent threshold in H to prove the estimate for b > 2.

**Lean**

The moment proof first treats even powers d ≥ 4. The averaged increment of the pair is nonpositive at every angle for sufficiently separated brackets. The linear fluctuation averages to zero and a polynomial deficit absorbs the quadratic error. Splitting at H = u^(−1/d) gives the integrable coefficient 1 + u^(−1+2/d). Larger even powers dominate every requested real order because the brackets are at least one. A separate argument for every real b > 2 proves the angular sign and the quadratic small-angle estimate directly, using a convexity deficit and a Taylor bound for real powers. The spatial constants are uniform in the velocity truncation, while the velocity constants may depend on its radius. See [`Povzner.meanJump_nonpos`](Boltzmann/Data/Povzner/Estimate.lean), [`Povzner.angularJump_H_nonpos`](Boltzmann/Data/Povzner/RealEstimate.lean), [`Povzner.integrable_momentRate`](Boltzmann/Data/Povzner/Time.lean), [`UniformWords.moment_estimates`](Boltzmann/Data/Approximants.lean), [`Povzner.Family.moment`](Boltzmann/Data/Povzner/Limit.lean).

**Effect** · *different route*

<a id="c5-6"></a>

### C5.6 · From moments to pointwise decay

*`sec:limit`, regularity and positivity*

**Paper**

Use a ball with radius proportional to the value at its centre and then iterate a Taylor estimate.

**Lean**

For target power N take a six-dimensional ball of radius H^(−N) and the moment of order 7N. A Lipschitz estimate and the moment bound give the pointwise decay. Iterated Taylor estimates propagate it to the phase derivatives. See [`Povzner.volume_ball`](Boltzmann/Data/Rapid/Ball.lean), [`Povzner.pointwise_decay`](Boltzmann/Data/Rapid/Ball.lean), [`Povzner.rapid_of_moments`](Boltzmann/Data/Rapid.lean).

**Effect** · *different route*

<a id="c5-7"></a>

### C5.7 · Time regularity through order k

*`eq:approx` (1.3), last part of `sec:limit`*

**Paper**

Differentiate the equation repeatedly and use an integrable radial majorant to extend the derivatives across time one.

**Lean**

Translate the relative-velocity singularity to zero. Work with an array of derivatives of the two inputs to the collision operator. A recurrence organises the differentiated pairs and a chain rule converts line derivatives to fixed-phase derivatives. Controlled evolution gives (1.3) through k on the closed slab. Rapid decay permits arbitrary time orders on the ordinary intervals. See [`Fast.joint_pair`](Boltzmann/Fast/Pair.lean), [`Fast.Jets.slide`](Boltzmann/Fast/Slide.lean), [`Fast.Evolution.succ`](Boltzmann/Fast/Evolution.lean), [`Fast.regularity`](Boltzmann/Fast/Regularity.lean), [`Fast.rapid_evolution`](Boltzmann/Fast/Smooth.lean).

**Effect** · *different route*

## §6 · Uniqueness and Schwartz approximation

<a id="c6-1"></a>

### C6.1 · Competitor class

*Proposition 4, `sec:consequences`*

**Paper**

Competitors are nonnegative, continuous, classical away from time one and bounded by an arbitrary multiple of W. The (N) case assumes local C² regularity in velocity.

**Lean**

The core uniqueness predicate compares on every closed initial interval [0,T]. Restricting to [0,t] gives the claim at any time t of an initial subinterval. The velocity C² condition is on each ordinary slice with no global derivative bound. Continuity and the envelope imply absolute convergence of the finite scattering integrals. A corollary therefore takes only the physical collision equation, with no separate convergence assumption on the gain and loss. The threshold is chosen before the competitor and its bound. See [`Competitor`](Boltzmann/Equation.lean), [`UniqueSolution.physical`](Boltzmann/ChallengeStatement/Original.lean), [`finiteCollision_of_envelope`](Boltzmann/ChallengeStatement/Competitors.lean), [`eq_of_physical_characteristics`](Boltzmann/ChallengeStatement/Competitors.lean), [`eq_on_initial_interval`](Boltzmann/ChallengeStatement/Intervals.lean).

**Effect** · *different form*

<a id="c6-2"></a>

### C6.2 · First contact

*Proof of Proposition 4*

**Paper**

The cutoff proof uses a running supremum and the noncutoff proof uses a first contact with a barrier.

**Lean**

The weaker weight localises a possible first contact. In (C) integrate the signed derivative difference on a free line up to contact. In (N) use the signed inequality for the truncated collision terms at contact and pass to the angular limit. Continuity at the focus supplies the restart in both cases. See [`Uniqueness.first_contact`](Boltzmann/Uniqueness/Contact.lean), [`Uniqueness.exclude_cutoff`](Boltzmann/Uniqueness/Exclusion.lean), [`Uniqueness.exclude_noncutoff`](Boltzmann/Uniqueness/Exclusion.lean).

**Effect** · *different route*

<a id="c6-3"></a>

### C6.3 · A family of Schwartz solutions

*Corollary 5, `sec:consequences`*

**Paper**

For R ≥ 2 the solution is smooth and rapidly decreasing for each fixed radius. A Sobolev bound and the signed estimate on the diagonal are uniform in small amplitude.

**Lean**

The solution family is chosen once, before any Sobolev order. The result includes rapid phase decay of all mixed time and phase derivatives for fixed R. The diagonal sequence uses the prescribed inverse fourth root and supplies genuine Mathlib Schwartz maps for the time derivatives on each slice. The Sobolev norms tend to zero uniformly in time and the specified derivative tends to minus infinity. See [`SchwartzApproximation`](Boltzmann/Main.lean), [`Solves.rapid_time`](Boltzmann/Data/SchwartzEvolution.lean), [`SchwartzApproximation.sequence`](Boltzmann/Data/SchwartzCorollary.lean), [`schwartzDiagonal_holds`](Boltzmann/MainTheorem.lean).

**Effect** · *stronger*

<a id="part-d"></a>

## D · Outside the formal claims

<a id="d-1"></a>

### D.1 · Computability of constants

*§1, sentence preceding Theorem 1*

**Paper**

The constants implicit in estimates are described as computable from the proof with the stated parameter dependence.

**Lean**

The proofs establish existence, positivity where required and the order of dependence. Several estimates and witnesses are explicit. For example, [`Angular.free_slow_explicit`](Boltzmann/Angular/Sign.lean) keeps the factor $1-2^{-(p-3-\gamma)/2}$ multiplying the angular tail mass after (2.2). The general statements use classical existence and choice. There is no certified algorithm or numerical extraction from an arbitrary measurable angular density. Such a task would need a specified effective representation of the inputs. See [`Focusing`](Boltzmann/Main.lean), [`proposition_uniform`](Boltzmann/Construction/Proposition.lean).

**Effect** · *not formalised*

<a id="d-2"></a>

### D.2 · History, cited results and open questions

*§1, previous results and bibliography*

**Paper**

The introduction discusses earlier papers and questions about a single Schwartz datum, periodic solutions and perturbations of Maxwellians.

**Lean**

The development proves the claims about the displayed profiles and equations. It does not reproduce the external literature, the physical derivation of the inverse-power relation or the open problems. The Schwartz result concerns a family and a sequence.

**Effect** · *not formalised*

<a id="part-e"></a>

## E · Additional results

<a id="e-1"></a>

### E.1 · Explicit laws and concrete solution families

*Numerical examples after Theorem 1*

**Paper**

Several examples are given in terms of the exponents.

**Lean**

The library also constructs actual folded laws and instantiates the existence theorem. The hard-sphere cross section has folded value one, total angular mass 2π, positive gas mass and logarithmic growth at the third order. The other examples include a squared logarithm, quarter powers and a seventh-order singularity. See [`HardSpheres.focusing`](Boltzmann/Applications/HardSpheres.lean), [`first_derivative_example`](Boltzmann/Applications/Rates.lean), [`maxwell_example`](Boltzmann/Applications/Rates.lean), [`double_log_example`](Boltzmann/Applications/Rates.lean), [`seventh_order_example`](Boltzmann/Applications/Rates.lean).

**Effect** · *stronger*

<a id="e-2"></a>

### E.2 · Sharp joint differentiability

*Consequences of (1.3) and (1.4)*

**Paper**

The theorem bounds all phase derivatives through time order k and states the divergence at the next time order.

**Lean**

The gas is jointly Cᵏ on the closed slab and cannot be jointly C^(k+1) even from the left at any point of the focus ball. This uses the one-sided slope of the last continuous time derivative. See [`FocusingSolution.exact_joint_order`](Boltzmann/Radial/Joint.lean).

**Effect** · *stronger*

<a id="e-3"></a>

### E.3 · Convergence and approximation in Sobolev norms

*§§5–6*

**Paper**

The text gives continuity of the limit and uniform Sobolev bounds for the truncated solutions.

**Lean**

The selected regularised subsequence converges strongly, uniformly in time for each phase Sobolev order. A separate O(ε/R²) estimate compares the truncated and original free profiles. It makes no assertion of this error rate for the nonlinear solutions. See [`UniformPhaseLimit.strong_sobolev`](Boltzmann/Data/Strong.lean), [`truncated_sobolev_error`](Boltzmann/Data/CutoffNorm.lean).

**Effect** · *stronger*

<a id="e-4"></a>

### E.4 · Persistence of the full velocity tail

*§1, previous results*

**Paper**

The finite algebraic order is described for the datum.

**Lean**

After one further uniform reduction of the amplitude threshold, the solution has finite velocity-weighted supremum exactly for all real powers q ≤ p on every time slice. This follows from (1.3) evaluated at the spatial maximum of the free profile. See [`focusing_velocity_weights`](Boltzmann/Applications/VelocityWeights.lean).

**Effect** · *stronger*

<a id="e-5"></a>

### E.5 · Realising polar laws on the sphere

*§1, the display following (1.1) and the hard sphere example*

**Paper**

Folding a cross section b gives the polar law β. The assumptions (C) and (N) are imposed on β.

**Lean**

The reverse construction in [`Spherical.exists_full_sphere`](Boltzmann/Spherical/Realisation.lean) splits a measurable representative equally between the two hemispheres. For any admissible β given up to null sets, one even b gives the same collision values on continuous velocity profiles and all the conclusions of Theorem 1 and §6. For b = 1/2 and p = 6, [`HardSpheres.classical_focusing`](Boltzmann/Spherical/Example.lean) gives the characteristic equation at every time with untruncated kernel |v − w|/2, together with logarithmic divergence of the third time derivative.

**Effect** · *stronger*
