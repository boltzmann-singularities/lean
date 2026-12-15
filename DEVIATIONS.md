# Deviations from the manuscript

This log compares the formalisation with *Finite-time singularities for the Boltzmann equation in the whole space: a kinetic focusing mechanism*
with SHA-256 `024251aff57f0c211d5713ca4295a90455dc6842b9562cfbab604a6f0f362f33`.
The compared theorem covers Theorem 1 and Remarks 2–3, with one
solution operator and an explicit numerical threshold.

## How to read an entry

Each entry has a stable identifier used in the [correspondence tables](CORRESPONDENCE.md).
**Paper** describes the statement or the proof in the manuscript.
**Lean** points to the formal version. A name without a namespace prefix
belongs to `BoltzmannBlowup`. **Effect** classifies the change. A
*different form* changes how a claim is expressed, a *different route*
changes how it is proved, and a *choice* fixes a convention or supplies
auxiliary infrastructure. *Stronger* indicates an additional conclusion or
a larger range. *Not formalised* marks context outside the mathematical
claims of the paper. Statements without an entry follow the paper up to
the conventions in Part A.

- [A · Standing conventions and modelling choices](#standing-conventions)
- [B · Theorem 1 and Remarks 2–3](#headline)
- [C · Estimates and arguments by section](#arguments)
  - [§1.1 · The problem at hand](#compression)
  - [§1.2 · Critical time integral in Remark 3](#critical-integral)
  - [§1.3 · Comparison with previous results](#comparison-norms)
  - [§2.1 · The initial datum](#datum)
  - [§2.2 · Estimates along characteristics](#characteristics)
  - [§2.3 · Construction and conservation](#construction)
  - [§2.4 · Uniqueness before focusing](#uniqueness)
  - [§2.5 · Regularity before focusing](#regularity)
  - [§2.6 · The singularity at bounded velocities](#singularity)
  - [§2.7 · The leading term of the collision frequency](#frequency)
  - [§2.8 · Spatial differences and mixed Sobolev loss](#differences)
  - [§2.9 · Proof of Remark 3](#proof-schwartz)
- [D · Not formalised](#scope)
- [E · Additional results in Lean](#additional)

<a id="standing-conventions"></a>

## A · Standing conventions and modelling choices

<a id="a-kernel"></a>

### A-Kernel · Kernels and angular measure (§1.1, `eq:boltzmann`, (1.1))

**Paper**

The exponent γ ranges from zero to one.
The scattering measure is surface measure divided by 4π.

**Lean**

`Kernel`, `speed`, `Vel` and `Gas` in [Conventions](BoltzmannBlowup/Conventions.lean) package the range of γ, the relative speed power, Euclidean three-space and the curried time-dependent density.
Mathlib real powers have 0⁰ = 1.
Thus the constant kernel is one even on the diagonal.
Estimates that divide by relative speed hold off the single partner velocity w = v, a Lebesgue null set.
The definition `scattering` in [Collision/OriginBound](BoltzmannBlowup/Collision/OriginBound.lean) uses the angular measure in the polar decomposition of Lebesgue measure.
Theorems `sphere_area` and `scattering_probability` in [Conservation/Polar](BoltzmannBlowup/Conservation/Polar.lean) establish the normalisation.

**Effect**

*choice*.
Pair integrals use the product of partner Lebesgue measure and the probability measure on the sphere.

<a id="a-fourier"></a>

### A-Fourier · Phase space and Fourier convention (§1.2, `theo:main`, `eq:sobolev`, (1.4))

**Paper**

Phase space is ℝ⁶ and the Sobolev norms are inhomogeneous.

**Lean**

Most functions take arguments in the product of two copies of `Vel`.
The maximum norm on this product is equivalent to the Euclidean one.
The Fourier weight explicitly uses the sum of the squared Euclidean norms.
In [Phase/Euclidean](BoltzmannBlowup/Phase/Euclidean.lean), `phaseFourier_eq_fourier` and `phase_energy_eq` identify the partial transforms and weighted energy with the Euclidean construction.
The Fourier character has a factor of 2π.
The norm `mixedNorm` in [Sobolev/Norm](BoltzmannBlowup/Sobolev/Norm.lean) transforms only x.
Every use of these norms in a smallness or divergence claim includes a proof of integrability at the times where a finite value matters.

**Effect**

*different form*.
This fixes the norm and normalisation used for all numerical constants.

<a id="a-mild"></a>

### A-Mild · Representatives and the integrated equation (§1.2, `eq:boltzmann`, (1.1))

**Paper**

A mild solution satisfies the integrated equation along almost every free characteristic, with gain and loss locally integrable in time.
A conservative solution preserves mass, momentum and energy.

**Lean**

`MildLineAE` in [Comparison/RepresentativeData](BoltzmannBlowup/Comparison/RepresentativeData.lean) requires separate time integrability of the gain and of the **product** of density and frequency.
On each good line the equation from the datum holds for every endpoint on the closed slab.
The exceptional set of lines may depend on the slab.
`Conserved` in [Conservation/Transport](BoltzmannBlowup/Conservation/Transport.lean) states the momentum identities coordinate by coordinate, with absolute integrability and equality to the initial moments for each conserved quantity.
`momentum_coordinates_iff` in [Conservation/Vector](BoltzmannBlowup/Conservation/Vector.lean) gives the equivalent Bochner vector identity.
`ConservativeMildAEOn.characteristic` in [Comparison/Representative](BoltzmannBlowup/Comparison/Representative.lean) establishes absolute convergence of both velocity integrals at almost every time on almost every line.
Thus Lean’s default value for a non-integrable real integral cannot affect the equation.

**Effect**

*choice*.
These are explicit meanings of the collision integrals in the definition of a mild solution.
The separate time integrability of the frequency itself is not required.

<a id="a-construction"></a>

### A-Construction · The half-line and the exceptional time (§2.3, `eq:map`, (2.5))

**Paper**

The construction uses Borel functions on [0,∞) and omits u = 1 from the time integrals.

**Lean**

`positiveMap` and its specialisation `mildMap` in [Mild/Map](BoltzmannBlowup/Mild/Map.lean) return zero at negative times. `GasBall` and `GasGap` in [Mild/WeightedIteration](BoltzmannBlowup/Mild/WeightedIteration.lean) impose their bounds for all real times.
Extending the inputs by zero to negative times gives these inequalities on the whole line.
The intervals of integration are closed.
Singletons have zero Lebesgue measure.
`GasBall.gain_integrable` in [Mild/Bounds](BoltzmannBlowup/Mild/Bounds.lean) checks the velocity integral for gain at all times, and `GasBall.loss_integrable` checks the frequency integral for u ≠ 1.
`IsMildFixedPoint.characteristic_global` in [Mild/Characteristic](BoltzmannBlowup/Mild/Characteristic.lean) and `GasBall.line_balance` in [Conservation/Source](BoltzmannBlowup/Conservation/Source.lean) exclude u = 1 in almost-everywhere statements.

**Effect**

*choice*.
The formula for the real Bochner integral assigns a total value even when the integrand fails to be integrable.
For (1.2) its value at the single time u = 1 has no effect on any time integral. For data with finite moment in (1.5), `GasBall.loss_integrable_of_moment` in [Mild/FiniteMoment](BoltzmannBlowup/Mild/FiniteMoment.lean) gives actual integrability at the focus as well.

<a id="headline"></a>

## B · Theorem 1 and Remarks 2–3

<a id="b1"></a>

### B1 · The numerical threshold (Theorem 1, `theo:main`)

**Paper**

A computable numerical ε₀ > 0 works for all hard potentials in the indicated range, including both endpoints.

**Lean**

In [Mild/SmallData](BoltzmannBlowup/Mild/SmallData.lean), `SmallData.lineConstant` is 4096 for each term of (2.2).
Theorems `SmallData.iteration_bounds` and `SmallData.threshold_smallness` check the margins at `SmallData.threshold` = 2⁻¹⁶.
In [MainTheorem](BoltzmannBlowup/MainTheorem.lean), `focusingStatement_holds` includes the endpoint amplitude and `focused_solution` uses the specific Picard limit `focused` defined in [Focused](BoltzmannBlowup/Focused.lean).
For Remark 3 the same threshold bounds the recurrence coefficient 6144ε in [C2.9a](#c2-9a) and the absorption coefficient 54000ε in [C2.9c](#c2-9c).

**Effect**

*stronger*.
An explicit common threshold and a solution term are supplied.
Optimality is left open.

<a id="b-initial"></a>

### B-Initial · Bounded derivatives and the phase norm (Theorem 1, `theo:main`, (1.2) `eq:datum`)

**Paper**

The strictly positive, real analytic datum belongs to C_b^⌊p/a⌋ and H^(sγ) on six-dimensional phase space.

**Lean**

`InitialRegularity` in [Main](BoltzmannBlowup/Main.lean) requires differentiability through the floor and a global bound on the operator norm of each iterated Fréchet derivative through that order.
`IntegrablePhaseSobolev` in [Phase/Fourier](BoltzmannBlowup/Phase/Fourier.lean) records L¹ and L² membership and integrability of the squared Fourier transform times (1 + ‖ξ‖² + ‖η‖²)^s.
The factor 2π is in the Fourier character. `phaseFourier_eq_fourier` and `phase_energy_eq` in [Phase/Euclidean](BoltzmannBlowup/Phase/Euclidean.lean) identify the iterated transform and energy with those on the Euclidean product.
`initialRegularity_holds` in [Focused](BoltzmannBlowup/Focused.lean) proves all the initial clauses for every positive amplitude.

**Effect**

*different form*.
The integrability required by the classical Fourier integral follows from finite mass.
The upper bound on the amplitude first enters the construction of the solution.

<a id="b-size"></a>

### B-Size · Simultaneous smallness (§1.1 and Remark 2, `rem:sobolev`)

**Paper**

The total energy may be made arbitrarily small.
The hard-sphere example has arbitrarily small initial H⁹ norm.

**Lean**

For a fixed kernel let N and E denote the H^(sγ) norm and the energy of the unit-amplitude datum.
For a given δ > 0, `small_amplitude` in [SmallSolution](BoltzmannBlowup/SmallSolution.lean) uses min(2⁻¹⁶, δ/(N + E + 1)).
The proof uses `phase_sobolev_scale` in [Sobolev/Hard](BoltzmannBlowup/Sobolev/Hard.lean) and conservation of the integral against ‖v‖².
The initial version appears in `challenge_statement` in [ChallengeStatement/Main](BoltzmannBlowup/ChallengeStatement/Main.lean).
The limits `datum_phase_norm_tendsto` and `hard_sphere_small` in [Sobolev/Limits](BoltzmannBlowup/Sobolev/Limits.lean) express convergence of the initial norm to zero as d tends to zero from above.

**Effect**

*stronger*.
At each γ one amplitude works for both the initial critical norm and the energy at every t ≥ 0.

<a id="b-construction"></a>

### B-Construction · Continuation and moments (Theorem 1, `theo:main`)

**Paper**

A positive conservative solution before the focus has finite mass, energy, spatial second moment and absolute entropy, with a global conservative mild continuation.

**Lean**

`IsMildFixedPoint.characteristic_global` in [Mild/Characteristic](BoltzmannBlowup/Mild/Characteristic.lean) gives the integrated equation on every line of the constructed representative.
`IsMildFixedPoint.conservativeMildOn_global` in [Conservation/Velocity](BoltzmannBlowup/Conservation/Velocity.lean) gives the stated mild class on every [0,T] for this same function. `IsMildFixedPoint.pos_global` and `IsMildFixedPoint.bounds_global` in [Mild/Map](BoltzmannBlowup/Mild/Map.lean), `IsMildFixedPoint.continuousOn_global` in [Mild/Continuity](BoltzmannBlowup/Mild/Continuity.lean) and `IsMildFixedPoint.integrals_global` in [Conservation/Continuation](BoltzmannBlowup/Conservation/Continuation.lean) hold on the whole half-line.
`existsUnique_mildFixedPoint` in [Focused](BoltzmannBlowup/Focused.lean) gives pointwise uniqueness for (2.5) in the nonnegative Borel ball of radius 2ε on [0,∞) by the contraction in [C2.3a](#c2-3a).

**Effect**

*stronger*.
The same representative stays positive and jointly continuous, with all the indicated finite moments and absolute entropy at each nonnegative time.
For the wider class of conservative mild solutions, [B-Unique](#b-unique) gives uniqueness up to equality almost everywhere on [0,1).

<a id="b-smooth"></a>

### B-Smooth · Joint smoothness at the initial boundary (Theorem 1, `theo:main`)

**Paper**

The density is smooth on [0,1) × ℝ⁶.

**Lean**

`FocusingSolution.smooth` in [Main](BoltzmannBlowup/Main.lean) uses `ContDiffOn ℝ ∞` on the indicated product.
Theorem `Regular.regular_solution` in [Regularity/Solution](BoltzmannBlowup/Regularity/Solution.lean) uses derivatives within each closed slab before focusing.
The derivative at zero is taken from the right.
In [Regularity/MixedOrder](BoltzmannBlowup/Regularity/MixedOrder.lean), `Regular.mixed_growth_order` bounds every ordered partial at a fixed order with a single constant and polynomial degree, chosen before the kernel, amplitude and solution.

**Effect**

*different form*.
This uses the smooth-up-to-the-boundary convention.
No solution at negative times is required.

<a id="b-phase"></a>

### B-Phase · Continuity in the phase norm (Theorem 1, `theo:main`)

**Paper**

The solution is continuous on [0,1) in the full phase Sobolev norm of order sγ on ℝ⁶.

**Lean**

`PhaseContinuousOn` in [Phase/TimeTransport](BoltzmannBlowup/Phase/TimeTransport.lean) requires L¹ and L² membership and finite weighted Fourier energy at every time in the interval.
It requires the integral of the squared difference of two Fourier transforms against the same weight to tend to zero as one time approaches the other within the interval.
For measurable slices `PhaseContinuousOn.gap_integrable` in [Phase/Time](BoltzmannBlowup/Phase/Time.lean) gives absolute convergence, and `realPhaseFourier_sub` in [Phase/Linearity](BoltzmannBlowup/Phase/Linearity.lean) identifies the integrand with that for the difference of the profiles.
`IsMildFixedPoint.sobolev_before` in [Phase/Before](BoltzmannBlowup/Phase/Before.lean) proves the assertion.

**Effect**

*different form*.
The integral is the squared Hˢ distance.
Finite mass supplies L¹ at each time for the classical Fourier transform.
The continuity assertion uses the full exponent sγ, including at time zero, and makes no assertion of a limit at time one.

<a id="b-pde"></a>

### B-PDE · Equation along free lines and at fixed position (Theorem 1, `theo:main`, (1.1) `eq:boltzmann`)

**Paper**

The smooth pre-focus solution satisfies ∂ₜf + v·∇ₓf = Q⁺(f,f) − fν_f and admits a global conservative mild extension.

**Lean**

`collisionRhs` in [Comparison/Data](BoltzmannBlowup/Comparison/Data.lean) is the displayed difference of gain and full loss.
The line integrals in [Mild/Equation](BoltzmannBlowup/Mild/Equation.lean) and collision continuity away from time one in [Mild/Collision](BoltzmannBlowup/Mild/Collision.lean) allow `IsMildFixedPoint.derivWithin_line` in [Mild/Classical](BoltzmannBlowup/Mild/Classical.lean) to differentiate the integrated equation along each free line at any t ∈ [0,T] with t ≠ 1. `IsMildFixedPoint.equation_before` restricts this identity to [0,1).
By joint smoothness the differential on (1,v,0) splits into the time derivative at fixed position and the spatial differential on v. `IsMildFixedPoint.pdeWithin` and `IsMildFixedPoint.pde` give (1.1) on [0,1) and (0,1), respectively.
`focused_pde` in [MainTheorem](BoltzmannBlowup/MainTheorem.lean) gives the gradient form for the constructed solution.

**Effect**

*stronger*.
The classical equation holds before the focus, with the right time derivative at zero.
The material derivative identity also holds at every t > 1, with a left derivative at the right endpoint of each finite interval.
The statement imposes neither differentiability at time one nor joint smoothness after it.

<a id="b-unique"></a>

### B-Unique · Class of competitors (Theorem 1, `theo:main`)

**Paper**

Uniqueness up to equality almost everywhere on [0,1) among nonnegative conservative mild solutions with the prescribed datum.

**Lean**

`ConservativeMildAEBefore` in [Comparison/RepresentativeData](BoltzmannBlowup/Comparison/RepresentativeData.lean) quantifies over all compact intervals [0,T] with 0 ≤ T < 1, using A-Mild.
The initial value is built into the equation on almost every line, with the equation required for every endpoint on each good line.
The comparison requires nonnegativity almost everywhere in phase on each time slice.
There is no joint measurability, regularity, upper-envelope, spatial-moment, entropy or continuation hypothesis on the competitor.
The constructed solution has the additional pointwise nonnegativity and joint Borel measurability in `ConservativeMildOn` in [Comparison/Data](BoltzmannBlowup/Comparison/Data.lean).
Theorem `ConservativeMildOn.toAE` places it in the comparison class.
Theorem `ConservativeMildAEOn.representative` supplies such a Borel version for any competitor on each slab.

**Effect**

*different form*.
The definition specifies the order of the time and almost-everywhere quantifiers.
The competitor can be given without first choosing a jointly Borel representative.

<a id="b2"></a>

### B2 · Spatial derivative (Theorem 1, `theo:main`, after (1.3))

**Paper**

At v = 0, the m-th derivative in the first spatial coordinate is unbounded in every neighbourhood of (1,0).

**Lean**

`firstAxisTrace` in [Spatial/Theorem](BoltzmannBlowup/Spatial/Theorem.lean) is r ↦ f(t,r e₁,0).
The proof of `IsMildFixedPoint.spatial_obstruction` in [Spatial/Solution](BoltzmannBlowup/Spatial/Solution.lean) uses the smooth pre-focus slices.
For each δ > 0 and each real M, there are t ∈ (1−δ,1) with t > 0 and r with abs(r) < δ where the absolute value of the m-th derivative of this trace exceeds M.
In [Spatial/AxisDerivative](BoltzmannBlowup/Spatial/AxisDerivative.lean), `iteratedDeriv_firstAxisTrace` identifies the n-th trace derivative with the n-th spatial Fréchet derivative at r e₁ evaluated on n copies of e₁.
At n = m, `FocusingSolution.spatial_partial_unbounded` gives unboundedness of the stated partial derivative. The proof of `FocusingSolution.spatial_tensor_unbounded` bounds its absolute value by the operator norm of the full derivative.

**Effect**

*stronger*.
The same points on the first spatial axis witness unboundedness of both the partial derivative and the full operator norm.

<a id="b-sobolev"></a>

### B-Sobolev · The mixed norm and its upper limit (Remark 2, `rem:sobolev`, (1.4) `eq:sobolev`)

**Paper**

For every smooth compactly supported phase cutoff equal to one near the origin, the L²ᵥ Hˢₓ norm of χf(t) is finite before time one and has infinite upper limit as t approaches one from below, whenever s > ℓγ + 3/2.
Without the cutoff the same holds up to and including sγ.

**Lean**

`mixedNorm` in [Sobolev/Norm](BoltzmannBlowup/Sobolev/Norm.lean) takes the square root of the product integral in spatial frequency and physical velocity. `MixedBlowup` states integrability of the squared weighted transform at every 0 ≤ t < 1 and, for every δ > 0 and real M, existence of a positive t in (1−δ,1) at which the norm exceeds M.
`SpatialSobolevBreakdown` in [Sobolev/Blowup](BoltzmannBlowup/Sobolev/Blowup.lean) combines the real-cutoff and uncut claims and the test for a nonempty uncut interval.
`focused_complex_sobolev_loss` in [Sobolev/Complex](BoltzmannBlowup/Sobolev/Complex.lean) proves the complex-cutoff case for the same solution.
It applies the real result to the real part of the cutoff.
`mixed_norm_re_le` in [Sobolev/ComplexNorm](BoltzmannBlowup/Sobolev/ComplexNorm.lean) compares the norms by reflecting spatial frequency.
The conclusions `MixedBlowup.limsup_eq_top` and `ComplexMixedBlowup.limsup_eq_top` in [Sobolev/Limits](BoltzmannBlowup/Sobolev/Limits.lean) also give the literal left upper limit +∞ in the extended nonnegative reals.

**Effect**

*different form*.
Fubini gives the iterated mixed norm and the quantified neighbourhood condition is equivalent to the infinite upper limit.
Every norm used in the comparison is finite.
The solution is chosen before the exponents and cutoffs.

<a id="b-holder"></a>

### B-Holder · Local Hölder loss for the spatial Hessian (Remark 2, `rem:sobolev`)

**Paper**

For the constant kernel the local spatial C^(2,3/4) norm at v = 0 becomes unbounded.

**Lean**

`HolderBreakdown` in [Sobolev/Holder](BoltzmannBlowup/Sobolev/Holder.lean) uses `firstAxisTrace` in [Spatial/Theorem](BoltzmannBlowup/Spatial/Theorem.lean).
For every δ > 0 and real M there is a positive time in (1−δ,1) and a pair of distinct points on the first axis with coordinates of absolute value below δ where the 3/4-Hölder quotient of the second derivative exceeds M.
`constant_kernel_blowup` in [MainTheorem](BoltzmannBlowup/MainTheorem.lean) gives the assertion for the constructed solution together with divergence of the density at the origin.
In fact `constant_holder_breakdown_positive` in [Sobolev/Holder](BoltzmannBlowup/Sobolev/Holder.lean) gives points 0 ≤ x < y < δ.

In [Sobolev/SpatialHolder](BoltzmannBlowup/Sobolev/SpatialHolder.lean), `FocusingSolution.spatial_holder_unbounded` applies [B2](#b2) at order two to evaluate the Hessian difference on two copies of e₁.
Its operator norm dominates the absolute difference of the trace derivatives, and the axis embedding preserves distance.
`focused_constant_spatial_holder` gives the resulting unbounded quotients for the constant kernel.

`spatialHolderSeminorm` in [Sobolev/HolderSeminorm](BoltzmannBlowup/Sobolev/HolderSeminorm.lean) takes the supremum of the 3/4-Hölder quotients of the full spatial Hessian at v = 0 over distinct points of B(0,R) in ℝ³.
For each R > 0 and each 0 ≤ t < 1, `FocusingSolution.spatial_holder_bounded` in [Sobolev/HolderFinite](BoltzmannBlowup/Sobolev/HolderFinite.lean) bounds these quotients by (2R)^(1/4) times a bound for the third spatial derivative on the closed ball.
In [Sobolev/HolderSeminorm](BoltzmannBlowup/Sobolev/HolderSeminorm.lean), `FocusingSolution.spatialHolderSeminorm_lt_top` gives finiteness for every kernel and `FocusingSolution.spatialHolderSeminorm_limsup` gives an infinite left upper limit under `HolderBreakdown`.
`constant_holder_seminorm_loss` combines the two conclusions for the constructed solution at γ = 0.

**Effect**

*stronger*.
On each fixed ball about the origin the Hessian seminorm alone has upper limit +∞ as t approaches one from below, although it is finite at every earlier time.
The witnessing points can approach the origin along the nonnegative first axis.

<a id="b-density"></a>

### B-Density · The ordinary density (after Remark 2, `rem:sobolev`)

**Paper**

The density diverges at the origin for γ = 0.
For γ > 0 it stays below 2ε times the velocity integral of B.

**Lean**

`IsMildFixedPoint.density_atTop` and `IsMildFixedPoint.density_bound` in [Singularity/Nonlinear](BoltzmannBlowup/Singularity/Nonlinear.lean) distinguish the left limit from a bound valid even on the continuation.
For γ = 0, `constant_density_nonintegrable_at_focus` in [ChallengeStatement/Nonvacuity](BoltzmannBlowup/ChallengeStatement/Nonvacuity.lean) separately proves failure of integrability of the nonnegative velocity slice at t = 1.

**Effect**

*stronger*.
Both the infinite left limit and divergence of the integral on the focusing slice are proved in the constant-kernel case.

<a id="b-moment"></a>

### B-Moment · The solution operator and its moment (Remark 3, `rem:schwartz`, (1.5) `eq:moment`)

**Paper**

For continuous 0 ≤ g ≤ ε W(0), the weighted integral of the supremum of f_g over time and space is at most twice that of the spatial supremum of g.
Any extra power of velocity decay excludes (1.3). At a maximum on x = −v the initial moment gives an exact test for divergence of the frequency.

**Lean**

`AdmissibleDatum` in [Mild/Map](BoltzmannBlowup/Mild/Map.lean) requires continuity and the pointwise bounds, with no finite-energy hypothesis. `solutionFor` in [Mild/General](BoltzmannBlowup/Mild/General.lean) uses the positive iteration from zero. For (1.2) this is the same function as `focused`.
`spaceSup`, `futureSup` and `supMoment` in [Moment/Defs](BoltzmannBlowup/Moment/Defs.lean) use pointwise suprema and nonnegative extended integration. `AdmissibleDatum.supMoment_le` in [Moment/Iteration](BoltzmannBlowup/Moment/Iteration.lean) proves (1.5) without a finiteness assumption.
In [Criterion/Consequences](BoltzmannBlowup/Criterion/Consequences.lean), `AdmissibleDatum.frequency_of_supMoment` bounds the frequency at the origin for all t ≥ 0 by twice the finite initial moment.
`AdmissibleDatum.not_frequency_atTop_of_extra_power` uses g ≤ C V^(−p−η) with η > 0.
`AdmissibleDatum.frequency_atTop_iff_supMoment` and `AdmissibleDatum.frequency_atTop_iff_logTail` assume g(x,v) ≤ g(−v,v) for every x,v. For the logarithmic criterion two-sided comparison is needed only at sufficiently large velocities.
In [Criterion/Examples](BoltzmannBlowup/Criterion/Examples.lean), `AdmissibleDatum.origin_limits_of_supMoment` and `AdmissibleDatum.origin_limits_of_extra_power` use the continuity of both collision terms along the stationary characteristic to identify the finite left limits with the frequency and time derivative at t = 1.

**Effect**

*stronger*.
The criterion concerns the frequency. In the finite-moment case the two quantities in (1.3) each have a finite limit, including for every extra power of decay.

<a id="b-schwartz"></a>

### B-Schwartz · Smoothness for Schwartz data (Remark 3, `rem:schwartz`)

**Paper**

Every Schwartz datum in the indicated class gives a smooth global solution.

**Lean**

In [RemarkThree](BoltzmannBlowup/RemarkThree.lean), `IsSchwartzDatum` represents g by a real `SchwartzMap` on all six phase variables.
`schwartz_solution` combines `schwartz_smooth` in [Schwartz/Smooth](BoltzmannBlowup/Schwartz/Smooth.lean) with `IsSchwartzDatum.finite_moment`, (1.5) and `IsPositiveSolution.derivWithin_of_moment` in [Mild/FiniteMoment](BoltzmannBlowup/Mild/FiniteMoment.lean).
`SmoothGlobal` includes joint smoothness relative to the closed half-space, absolute convergence of both collision integrals at every point and the equation along every characteristic on arbitrary finite intervals [0,T].
The proof of smoothness is described in [C2.9c](#c2-9c).

**Effect**

*different form*.
Time zero is included with right derivatives. Time one is an interior time for the smooth equation.

<a id="b-truncation"></a>

### B-Truncation · Quantitative growth for smooth solutions (Remark 3, `rem:schwartz`, (1.6) `eq:truncation`)

**Paper**

For the Gaussian truncations g_R of (1.2), the initial H^(sγ) norm is O(ε) and −∂ₜ f_{g_R}(1,0,0) is bounded below by a positive multiple of ε²(log R)^(1−q).
For fixed ε, χ and s as in (1.4) the pre-focus supremum of the local norm tends to infinity.

**Lean**

`remark_three` in [RemarkThree](BoltzmannBlowup/RemarkThree.lean) chooses C,c > 0 and R₀ ≥ 2 before γ and ε.
The initial estimate holds for every R ≥ 2 and the derivative estimate for every R ≥ R₀. The logarithmic exponent is 1/10.
`RemarkThree.local_loss` gives finiteness of the local norms for each R ≥ 2 at all t ≥ 0. For every M and all sufficiently large R it gives a time in [0,1) at which the norm exceeds M.
`truncated_mixed_limit`, `truncated_complex_mixed_limit` and `truncated_global_mixed_limit` in [Truncation/Local](BoltzmannBlowup/Truncation/Local.lean) give the literal limit of the extended supremum, including the uncut range of Remark 2.

**Effect**

*stronger*.
Uniformity in γ and ε is explicit in (1.6). The local limit covers complex cutoffs as well, and [C2.9e](#c2-9e) gives a common time for all sufficiently large R.

<a id="b-challenge"></a>

### B-Challenge · The compared statement (`theo:main`, `rem:sobolev`, `rem:schwartz`)

**Paper**

Theorem 1 and Remark 2 concern the same solution. Remark 3 treats the construction for general continuous data and the family of Schwartz truncations.

**Lean**

[`Challenge.lean`](Challenge.lean) defines the data, norms, mild predicates and the solution operator’s required properties in Mathlib terms.
The statement `BoltzmannBlowupChallenge.finite_time_focusing` binds γ explicitly, gives the simultaneous small-data assertion, and chooses one solution before quantifying over competitors, real cutoffs and orders.
The PDE uses the material derivative.
The neighbourhood witnesses use the first spatial axis.
The compared statement includes both endpoint examples and the density distinction.
`BoltzmannBlowupChallenge.SchwartzConclusion` requires a single map S taking (1.2) to that solution. `BoltzmannBlowupChallenge.MomentConclusion` applies to every admissible datum and `BoltzmannBlowupChallenge.CutoffConclusion` uses the same S throughout (1.6) and the mixed-norm limit.
`globalMild_of_fixed` and `schwartz_statement` in [ChallengeStatement/Schwartz](BoltzmannBlowup/ChallengeStatement/Schwartz.lean) verify these clauses, including separate time integrability of gain and loss on every characteristic.
In [ChallengeStatement/Main](BoltzmannBlowup/ChallengeStatement/Main.lean), `challenge_statement` proves the conjunction by applying the library results to `focused` and `solutionFor`. [`Solution.lean`](Solution.lean) applies this theorem.
The definitions in [ChallengeStatement/Statement](BoltzmannBlowup/ChallengeStatement/Statement.lean) are copied verbatim from the challenge.
`theorem_one_and_remark_two` in [Paper](BoltzmannBlowup/Paper.lean) includes the vector identity, slice-wise comparison, both endpoint examples and the complex-cutoff result. `theorem_one_and_remarks` in [RemarkThree](BoltzmannBlowup/RemarkThree.lean) combines these conclusions with Remark 3 for the same solution operator.

**Effect**

*different form*.
The native results also give the gradient equation, complex cutoffs and uniqueness on individual slices.
The comparison target includes the real-cutoff claims of both remarks and the uniform constants of (1.6).

<a id="arguments"></a>

## C · Estimates and arguments by section

Sections 1.1–1.3 belong to the introduction (`sec:intro`). Sections 2.1–2.9 follow the proof (`sec:proof`), including the argument for Remark 3.

<a id="compression"></a>

### §1.1 · The problem at hand

<a id="c1-1"></a>

#### C1.1 · The compression of Nikol'skii (§1.1, after (1.1) `eq:boltzmann`)

**Paper**

The transported local Maxwellian M = exp(−‖x+(1−t)v‖²) has infinite mass and density π^(3/2)/(1−t)³ for t < 1. Its gain and loss cancel there. The phase function is smooth through time one.

**Lean**

`compression_smooth` and `compression_transport` in [Compression/Maxwellian](BoltzmannBlowup/Compression/Maxwellian.lean) hold for all real times.
In [Compression/Density](BoltzmannBlowup/Compression/Density.lean), `compression_density` integrates first in v, while `compression_infinite_mass` integrates first in x. `compression_focus_density` gives the infinite extended integral at t = 1.
In [Compression/Frequency](BoltzmannBlowup/Compression/Frequency.lean), `compression_loss_on_line` uses u = (1−t)(w−v). The frequency at x = y+tv is (1−t)⁻ᵖ times the integral of ‖u‖^γ exp(−‖y+v+u‖²).
`compression_gain_eq_loss`, `compression_pde` and `compression_balance` in [Compression/Equation](BoltzmannBlowup/Compression/Equation.lean) give the cancellation, differential equation and integrated identity.

**Effect**

*stronger*.
Both collision terms are integrable along every free line on compact intervals before time one. The infinite mass statement covers all times.

<a id="critical-integral"></a>

### §1.2 · Critical time integral in Remark 3

<a id="c1-2a"></a>

#### C1.2a · The continuation criterion for (1.1) (Remark 3, `rem:schwartz`)

**Paper**

The last paragraph invokes GHS for solutions remaining Schwartz on compact time intervals before the singularity. Finiteness of the time integral of ‖Vᵖ f(t)‖∞ propagates arbitrarily high velocity weights. Thus (1.3) requires this integral to diverge.

**Lean**

`ClassicalBeforeFocus` in [Schwartz/ContinuationDefs](BoltzmannBlowup/Schwartz/ContinuationDefs.lean) requires nonnegativity and joint continuity on [0,1) × ℝ⁶. On (0,1) both collision integrals must converge absolutely and (1.1) must hold along every characteristic.
The decay assumption bounds (1+‖(x,v)‖)ᵐ f for every natural m on each [0,T], T < 1. The bounds may depend on T. `rapid_of_schwartz_path` in [Schwartz/ContinuationPeak](BoltzmannBlowup/Schwartz/ContinuationPeak.lean) proves this condition for continuous paths in the Schwartz space. In [Schwartz/ContinuationPath](BoltzmannBlowup/Schwartz/ContinuationPath.lean), `schwartz_collision_integrable` proves both collision integrals converge for every Schwartz slice. `ClassicalBeforeFocus.of_schwartz` derives all the hypotheses from a continuous Schwartz path, nonnegativity and the characteristic equation. The comparison requires no bounds on derivatives, smallness assumption or focusing envelope.

In [Schwartz/Criterion](BoltzmannBlowup/Schwartz/Criterion.lean), `continuation_criterion` propagates every real velocity exponent uniformly over 0 ≤ t < 1 and excludes the first limit of (1.3). `critical_integral_of_frequency` and `critical_norm_integral_of_frequency` deduce divergence of the critical time integral for the pointwise and essential suprema respectively. The interval [0,1) requires no prescribed value at time one.
`ClassicalBeforeFocus.peak_eq_sup` in [Schwartz/Continuation](BoltzmannBlowup/Schwartz/Continuation.lean) identifies the two suprema on each slice. `critical_divergence_of_gain` together with `continuation_gain` in [Schwartz/ComparisonGain](BoltzmannBlowup/Schwartz/ComparisonGain.lean) also rules out integrability of the real-valued critical norm.

**Effect**

*different route*.
The argument in [C1.2b](#c1-2b) and [C1.2c](#c1-2c) proves the implication used in Remark 3 for the full range 0 ≤ γ ≤ 1 of (1.1). It concerns propagation of velocity weights before the focus and makes no claim of classical existence beyond time one.

<a id="c1-2b"></a>

#### C1.2b · Absorbing part of the gain into the loss (Remark 3, `eq:boltzmann`)

**Paper**

The velocity-weight propagation in the final paragraph is cited without a proof.

**Lean**

`ContinuationGain` in [Schwartz/ContinuationDefs](BoltzmannBlowup/Schwartz/ContinuationDefs.lean) concerns a continuous nonnegative velocity slice at fixed t and x with absolutely convergent gain and loss integrals. Suppose V^(2n) f ≤ A and Vᵖ f ≤ B, with p = 3 + γ. For n ≥ 256 the proof gives a constant Cₙ independent of the slice such that

V^(2n) Q⁺(f,f) ≤ A (ν_f + Cₙ B).

Write u,z for the outgoing velocities, with brackets U,Z and Z ≤ U. Set r = ‖v−w‖ and a = ‖z−v‖.
When 10n Z < V, one has 0 < a ≤ r. Put h = 1 + (r/a − 1)/4. Collision geometry gives (1−1/(2n))V²h ≤ U². Bernoulli’s inequality gives V^(2n) h²⁵⁶ ≤ 2 U^(2n). Since r^γ ≤ 4h a^γ, `slow_partner_gain` in [Collision/SlowPartner](BoltzmannBlowup/Collision/SlowPartner.lean) bounds the weighted integrand by 8 A f(z) a^γ h⁻²⁵⁵.

At fixed scattering direction σ, `lintegral_postW_fixed` in [Collision/RadialChange](BoltzmannBlowup/Collision/RadialChange.lean) translates v to zero. For y = z−v with σ·y < 0 the inverse change of variables is w−v = 2y + rσ, where r = −‖y‖²/(σ·y). Its absolute Jacobian is 4‖y‖²/(σ·y)².
`lintegral_axial` in [Collision/RadialFrame](BoltzmannBlowup/Collision/RadialFrame.lean) and `lintegral_scattering_inner` in [Collision/RadialSphere](BoltzmannBlowup/Collision/RadialSphere.lean) give the uniform cosine law by cylindrical and spherical integration in the unit ball. With cosine τ = σ·y/a in (−1,0), `lintegral_postW_ratio` changes variables to r = −a/τ. `lintegral_postW_radial` in [Collision/Radial](BoltzmannBlowup/Collision/Radial.lean) then gives the measure (2/a) dz dr for r ≥ a. The set z = v has measure zero.
`near_partner_radial` and `lintegral_near_partner` in [Collision/Near](BoltzmannBlowup/Collision/Near.lean) use (2/a) ∫ₐ^∞ 8 h⁻²⁵⁵ dr = 64/254 < 1/2 for a > 0. Antipodal symmetry covers both choices of the smaller bracket, at a combined cost of at most A ν_f.

When V ≤ 10n Z, `far_gain_pointwise` in [Collision/Far](BoltzmannBlowup/Collision/Far.lean) uses energy conservation to bound the weighted integrand by A B times 2^(2n+1)(10n)⁴ V⁻³ ⟨w/V⟩⁻⁴. The substitution w ↦ w/V makes its integral independent of v. `continuation_gain` in [Schwartz/ComparisonGain](BoltzmannBlowup/Schwartz/ComparisonGain.lean) combines the regions.

**Effect**

*different route*.
The coefficient of the collision frequency is at most one. The remaining constant Cₙ may grow with n, since each high weight is propagated separately.

<a id="c1-2c"></a>

#### C1.2c · A maximum principle on compact time intervals (Remark 3, `rem:schwartz`)

**Paper**

Finiteness of the critical time integral prevents divergence of the frequency at the origin by propagating higher velocity weights.

**Lean**

Write Mₛ(t) for the supremum of Vˢ f(t,x,v) over phase space, and Bₛ(t) = max(1,Mₛ(t)). On [0,T] with T < 1, one extra power of phase decay makes Vˢ f at most one outside a fixed ball. `Continuation.majorant_continuous` in [Schwartz/ContinuationPeak](BoltzmannBlowup/Schwartz/ContinuationPeak.lean) therefore represents Bₛ as a continuous maximum over that ball.
For p = 3 + γ let I be the integral of Mₚ over [0,1). In [Schwartz/ContinuationDiscount](BoltzmannBlowup/Schwartz/ContinuationDiscount.lean), `Continuation.accumulated_le` bounds the integral of Bₚ up to any t < 1 by 1+I when I is finite. The integrating factor in `Continuation.discount` is exp(−(Cₙ+1) ∫₀ᵗ Bₚ).

At a phase maximum of V^(2n) f, take its value for A in [C1.2b](#c1-2b). Subtracting the loss cancels A ν_f. `Continuation.growth_of_gain` in [Schwartz/ContinuationMaximum](BoltzmannBlowup/Schwartz/ContinuationMaximum.lean) bounds the material derivative by Cₙ Bₚ A. After multiplication by the integrating factor, the derivative is strictly negative at any positive phase maximum.
If the product exceeded B₂ₙ(0), compactness would give a maximum at some positive time in [0,T]. Its derivative from the left along the characteristic would be nonnegative, even at T. This contradiction proves `Continuation.weighted_maximum`.

`Continuation.propagated_bound` in [Schwartz/Continuation](BoltzmannBlowup/Schwartz/Continuation.lean) yields M₂ₙ(t) ≤ exp((Cₙ+1)(1+I)) B₂ₙ(0). `Continuation.uniform_peak` takes 2n at least as large as the desired exponent. `continuation_of_gain` applies the bound at p+1 and `velocitySup_tendsto_of_frequency` from [Schwartz/Obstruction](BoltzmannBlowup/Schwartz/Obstruction.lean) to exclude frequency divergence.

**Effect**

*different route*.
Only compact intervals strictly before the focus are used in the maximum argument. The resulting bound is independent of their right endpoints.

<a id="comparison-norms"></a>

### §1.3 · Comparison with previous results

<a id="c1-3"></a>

#### C1.3 · Small norms and pointwise collision frequency (§1.3, unnumbered display)

**Paper**

The two smallness estimates use the L²ᵥ H^(3/2)ₓ norm with velocity weight V^(3/2) for γ = 0 and the W²,¹ₓ L¹ᵥ norm for γ = 1. Neither controls the frequency at a point.

**Lean**

In [Data/ComparisonNorms](BoltzmannBlowup/Data/ComparisonNorms.lean), `weightedSpatialSobolev` uses the partial spatial Fourier transform. `spatialW21` sums the L¹ norms of the spatial Fréchet derivatives of orders 0, 1 and 2, with the operator norm on each derivative. On smooth data this norm is equivalent to the sum over coordinate partials.
`sheared_fourier_bound_of_order` in [Data/Fourier](BoltzmannBlowup/Data/Fourier.lean) and `sheared_spatial_slice_bound_of_order` in [Data/GaussianIntegrals](BoltzmannBlowup/Data/GaussianIntegrals.lean) allow any spatial order between zero and nine. At 3/2 the factor D(V)^(2s−3) is one.
`datum_weighted_spatial_sobolev_bound` and `datum_spatial_w21_bound` give the two bounds with the displayed velocity integrals. `comparison_sobolev_weight_integrable` and `comparison_w21_weight_integrable` prove their finiteness.
`datum_comparison_small` uses a common amplitude threshold independent of γ. `comparison_frequency_unbounded` fixes one such amplitude for both norms. Translating the Gaussian in x by an amount depending on v preserves the spatial estimates and allows the frequency at the origin to grow without bound by free focusing.

**Effect**

*stronger*.
Both estimates hold throughout 0 ≤ γ ≤ 1. The comparison uses the explicit data and their free translates, independently of the cited existence results.

<a id="datum"></a>

### §2.1 · The initial datum

<a id="c2-1a"></a>

#### C2.1a · Uniform operator norm in the chain estimate (§2.1, `eq:chain`, (2.1))

**Paper**

Each mixed coordinate derivative in (2.1) is controlled by a constant depending only on the order j.

**Lean**

In [Data/Chain](BoltzmannBlowup/Data/Chain.lean), `InitialChain.mixed_chain_uniform` works with arbitrary fixed directions.
The proof differentiates a family of expressions in the scaled displacement simultaneously over all kernels.
The only extra coefficients are a and −p, bounded in absolute value by 1 and 4.
`InitialChain.frechet_mixed_uniform` gives one list of directions independent of the kernel and amplitude.
Applying `InitialChain.uniform_norm_family` to the derivatives divided by their positive weights gives `InitialChain.datum_chain_uniform`, with the exact power D(V)^j and the exponential exp(−(1 + D(V)²/2)‖x + v‖²).

**Effect**

*stronger*.
A single constant at each order bounds the operator norm for every kernel and every amplitude.
It bounds all the mixed coordinate derivatives in (2.1).

<a id="c2-1b"></a>

#### C2.1b · The spatial Fourier bound (§2.1, display after `eq:chain`, (2.1))

**Paper**

The squared L²_v H^(sγ)_y norm of F is at most a numerical constant times ε² times the integral of B(V)² D(V)^(2sγ − 3).

**Lean**

In [Data/Fourier](BoltzmannBlowup/Data/Fourier.lean), `sheared_fourier_sq` gives the exact Gaussian transform density. `sheared_fourier_bound` bounds the weighted density pointwise by ε² π³ B(V)² D(V)^(2sγ − 6) exp(−‖ξ/D(V)‖²/2).
In [Data/GaussianIntegrals](BoltzmannBlowup/Data/GaussianIntegrals.lean), `sheared_spatial_slice_bound` integrates this majorant in ξ, gaining D(V)³(2π)^(3/2), and `sheared_spatial_sobolev_bound` integrates the estimate in v.

**Effect**

*stronger*.
The pointwise bound and the integrated inequality hold with explicit constants.
The constant in the latter is π³(2π)^(3/2).

<a id="c2-1c"></a>

#### C2.1c · Both critical logarithms (§2.1, before and after `eq:chain`, (2.1))

**Paper**

Spatial integration costs a factor comparable to D(V)⁻³.
The two radial integrals at infinity have majorants proportional to V⁻¹ times L(V)^(−41/40) and L(V)^(−47/40).

**Lean**

`initial_moment_bound` in [Data/Moments](BoltzmannBlowup/Data/Moments.lean) absorbs V² + ‖x‖² against the broad Gaussian at a cost of 5V².
Dilation of the remaining Gaussian gives the factor D(V)⁻³.
For the two velocity weights, `energy_weight_eq` in [Data/IntegralTest](BoltzmannBlowup/Data/IntegralTest.lean) and `sobolev_weight_eq` in [Data/CriticalWeight](BoltzmannBlowup/Data/CriticalWeight.lean) give V⁻³ L(V)^(−r), respectively with r = 41/40 and r = 2q − β(2sγ − 3) ≥ 47/40.
`integrable_critical_log` in [Data/IntegralTest](BoltzmannBlowup/Data/IntegralTest.lean) sums over 2ⁿ ≤ V < 2ⁿ⁺¹.
The n-th contribution is bounded by (32π/3)(2/log 2)^r (n + 1)^(−r).

For the comparison in §1.2 after (1.2), `free_frequency_radial_limit` and `datum_energy_radial_limit` in [Data/RadialLimits](BoltzmannBlowup/Data/RadialLimits.lean) also compute the two limits along each unit ray.
Multiplying the radial densities by r(log r)^q and r(log r)^(q+3β), respectively, gives limits ε and επ^(3/2) before angular integration.

**Effect**

*different route*.
One summability result for r > 1 supplies both integrability statements.
In [Data/GaussianIntegrals](BoltzmannBlowup/Data/GaussianIntegrals.lean), `datum_spatial_integral_bounds` also gives the two-sided comparison with ε B(V) D(V)⁻³ using constants (π/2)^(3/2) and π^(3/2), and `datum_sobolev_radial_bound` gives the uniform radial majorant with constant one.

<a id="c2-1d"></a>

#### C2.1d · Directional derivatives and their Fourier estimates (§2.1, `eq:chain`, (2.1))

**Paper**

Differentiate at fixed y and allow a factor D(V) for each derivative in y.
Absorb polynomials in D(V)y into the Gaussian.
Then use L²_y H^j_v for integer j and Plancherel.

**Lean**

In [Data/Chain](BoltzmannBlowup/Data/Chain.lean) the proof works with families of expressions in the algebra `InitialChain.Aux`.
Phase differentiation divided by D(V) preserves this class.
Along a direction (−u,u) differentiation itself preserves the class.
The results `InitialChain.mixed_form` and `InitialChain.fixed_derivative_bound` specialise the two inductions to a single kernel.
`InitialChain.uniform_norm` uses Banach–Steinhaus successively in the multilinear arguments.
In [Data/Velocity](BoltzmannBlowup/Data/Velocity.lean), `InitialChain.velocity_derivative_L1` and `InitialChain.velocity_derivative_integrable` give joint L¹ and L² bounds at every order.
In [Data/DerivativeNorm](BoltzmannBlowup/Data/DerivativeNorm.lean), `derivative_sobolev_bound` controls the H^s integral for 0 ≤ s ≤ n by 4ⁿ times the sum of the squared L² norm and three times the squared L² norm of the n-th derivative in dimension three.
`velocity_sobolev_of_derivatives` in [Data/Sobolev](BoltzmannBlowup/Data/Sobolev.lean) integrates these estimates in y. `sheared_velocity_sobolev` takes n = 9 and s = sγ.

**Effect**

*different route*.
The L¹ estimates justify the Fourier multiplier identity for each pure velocity derivative.
In [Data/VelocityBounds](BoltzmannBlowup/Data/VelocityBounds.lean), `sheared_velocity_sobolev_integer` gives every integer order explicitly.
Combining `velocity_derivative_uniform` and `velocity_derivative_square_uniform` with `sheared_velocity_sobolev_bound` gives `sheared_velocity_sobolev_uniform`, a squared norm bound Cₙ ε² independent of γ and s for 0 ≤ s ≤ n.

<a id="c2-1s"></a>

#### C2.1s · The separate Sobolev estimates (§2.1, `eq:datum`, (1.2))

**Paper**

Use the integer velocity estimates at fixed y, the Fourier transform of the spatial Gaussian, Plancherel and the shear to deduce phase-space regularity at the fractional index sγ.

**Lean**

`derivative_sobolev_bound` in [Data/DerivativeNorm](BoltzmannBlowup/Data/DerivativeNorm.lean) controls the inhomogeneous Fourier weight by the zeroth derivative and pure derivatives in an orthonormal basis.
In [Data/Sobolev](BoltzmannBlowup/Data/Sobolev.lean), `sheared_velocity_sobolev` takes nine derivatives, since every sγ is at most nine.
The spatial estimate retains the exact fractional exponent. `datum_phase_sobolev` combines the estimates and undoes the shear for every real d.

**Effect**

*stronger*.
The Sobolev estimate alone also covers d ≤ 0.
The positivity and solution assertions still require d > 0.

<a id="characteristics"></a>

### §2.2 · Estimates along characteristics

<a id="c2-2a"></a>

#### C2.2a · Translated loss tail (§2.2, `eq:tail`, (2.3))

**Paper**

For M ≥ 1, sum dyadic shells in the partner bracket U and split each shell at the relative speed corresponding to its scale.

**Lean**

[Characteristics/LossTail](BoltzmannBlowup/Characteristics/LossTail.lean) proves `tailRadial_integral` and `loss_tail` for every M > 0.
Put K(r) = 1/(r² max(r,M)²) for r > 0.
Away from the two exceptional points, taking the smaller of the distances from w to 0 and v bounds the integrand by the sum of the two translates of K.
Each has integral 8π/M.
[Characteristics/LossLine](BoltzmannBlowup/Characteristics/LossLine.lean) applies the line Gaussian bound in `lineLoss_tail`.

**Effect**

*stronger*.
The estimate includes 0 < M < 1 and gives the explicit constant 16π.

<a id="c2-2e"></a>

#### C2.2e · Instantaneous gain (§2.2, `eq:line`, (2.2))

**Paper**

The average of the outgoing profiles decays as U to the power −5 − γ for bounded v, giving a uniform bound on the gain on bounded velocity sets.

**Lean**

[Characteristics/AngularProfile](BoltzmannBlowup/Characteristics/AngularProfile.lean) proves the profile decay as `outgoing_profile_decay`.
[Characteristics/InstantGain](BoltzmannBlowup/Characteristics/InstantGain.lean) proves the gain estimate directly using the cubic angular bound, `‖v − w‖^γ ≤ 2VU` and the integrable partner majorant 12V/U⁴.
This yields `static_gain_all` for the profile and `envelope_gain_instant` for the transported weight.

**Effect**

*stronger*.
The estimate records explicit growth in V for every incoming velocity.

<a id="c2-2b"></a>

#### C2.2b · Angular averages (§2.2, `eq:angular`, (2.4))

**Paper**

Integrate in the cosine of the angle to the axis v + w, using the inequality z² ≤ z on [0,1].

**Lean**

[Characteristics/Angular](BoltzmannBlowup/Characteristics/Angular.lean) proves the scalar estimates independently. `angular_three` evaluates the cubic integral with its exact quadratic dependence on the cosine.
The quartic comparison uses the linear majorant.
The sphere estimate in [Characteristics/Ellipsoid](BoltzmannBlowup/Characteristics/Ellipsoid.lean) uses polar integration of the radial function 1/(V′U′).
The enclosed ellipsoid lies in a cylinder of radius 1/S and half-length 1/√Δ.
This gives `outgoing_three` in [Characteristics/Outgoing](BoltzmannBlowup/Characteristics/Outgoing.lean) with factor 3/2.
Removing one more factor bounded by 1/√Δ gives `outgoing_four`.
In [Characteristics/AngularProfile](BoltzmannBlowup/Characteristics/AngularProfile.lean), `outgoing_profile` retains the full logarithmic weight and uses the cubic estimate with `(V′U′)^(-γ) ≤ Δ^(-γ/2)`.

**Effect**

*different route*.
The same powers of S, Δ and the logarithm hold for every exponent.

<a id="c2-2c"></a>

#### C2.2c · Integrating the partner velocity (§2.2, `eq:angular`, (2.4))

**Paper**

At γ = 0 split at relative speed V.
At γ = 1 separate bounded velocities and average the reciprocal discriminant in the direction of w for larger velocities.

**Lean**

[Characteristics/SoftPartner](BoltzmannBlowup/Characteristics/SoftPartner.lean) bounds the constant-kernel majorant by 16V times the radial function of C2.2a evaluated at the relative speed with M = V.
[Characteristics/HardPartner](BoltzmannBlowup/Characteristics/HardPartner.lean) uses axial and transverse coordinates w = (a,y) in a frame along v, taking any frame at zero.
The identity Δ = V²(1 + a²) + ‖y‖² separates the hard-sphere estimate into two integrable factors.
The restricted bounds in `soft_partner_small` and `hard_partner_small` use the volume of a ball and the area of its transverse projection, respectively.

**Effect**

*different route*.
The global integrals and the orders δ³ and δ² on the restricted region are retained.

<a id="c2-2d"></a>

#### C2.2d · Intermediate exponents (§2.2, `eq:angular`, (2.4))

**Paper**

Apply Hölder's inequality to the geometric interpolation of the two endpoint integrands, also when restricting to small partner velocities.

**Lean**

In [Characteristics/AngularWeight](BoltzmannBlowup/Characteristics/AngularWeight.lean), `angularWeight_le` first bounds the logarithmic quotient by two.
For positive a = ‖v − w‖ V/(V′U′), use `a^γ ≤ 1 + a`.
[Characteristics/AngularIntegral](BoltzmannBlowup/Characteristics/AngularIntegral.lean) integrates the resulting sum on any partner region in `angular_integral_on`.
The diagonal has zero measure.
[Characteristics/AngularProfile](BoltzmannBlowup/Characteristics/AngularProfile.lean) keeps just the cubic term for `angular_integral_constant_small`.

**Effect**

*different route*.
Bounds are uniform for 0 ≤ γ ≤ 1.
For V ≥ 2 and 0 < δ < 1/4, the restricted integral is at most 320δ² and at most 32πδ³ for γ = 0.

<a id="c2-2f"></a>

#### C2.2f · Integrating on the half-line (§2.2, (2.2) `eq:line`)

**Paper**

The integral of the frequency plus the normalised gain over [0,∞) is bounded uniformly over free lines. The Gaussian estimate uses the full real axis.

**Lean**

`gaussian_line_bound_univ` in [Characteristics/Envelope](BoltzmannBlowup/Characteristics/Envelope.lean) gives the full-line Gaussian bound.
`envelope_line_integral_on` first proves absolute integrability and the uniform bound 16π√π + 4096 on [0,T].
`line_integral_Ici_of_Icc` exhausts [0,∞) by [0,n]. Nonnegativity and the common bound give integrability on the union, and passage to the limit gives `envelope_line_integral_Ici`.
`GasBall.loss_line_bound_Ici` and `GasBall.gain_line_bound_Ici` give separate bounds with the common constant 4096.

**Effect**

*different form*.
The finite-interval and half-line estimates use identical constants. No choice of a final time enters the smallness threshold.

<a id="construction"></a>

### §2.3 · Construction and conservation

<a id="c2-3a"></a>

#### C2.3a · Weighted iteration (§2.3, `eq:map`, (2.5))

**Paper**

Iterate from zero in the nonnegative closed ball of the pointwise weighted supremum norm and obtain a fixed point by contraction.

**Lean**

`weightedSup_le_iff` in [Conservation/Envelope](BoltzmannBlowup/Conservation/Envelope.lean) identifies each finite bound for the pointwise supremum over all t ≥ 0 with a family of inequalities against W.
The iteration uses these bounds for the zero extensions in [A-Construction](#a-construction).
`weighted_iteration` in [Mild/WeightedIteration](BoltzmannBlowup/Mild/WeightedIteration.lean) sums the geometric error bound at each point using completeness of the real numbers, proves Borel measurability of the limit and passes the contraction to the limit. `mildMap_quadratic_image` and `mildMap_weighted_lipschitz` in [Conservation/Estimates](BoltzmannBlowup/Conservation/Estimates.lean) give explicit coefficients before the smallness assumption.
`mildMap_contract` in [Mild/Map](BoltzmannBlowup/Mild/Map.lean) rounds the resulting bound 21/64 up to 1/2.
Theorems `slabExtension_ball` and `mildMap_slabExtension` in [Mild/Supremum](BoltzmannBlowup/Mild/Supremum.lean) verify the extension step.
Theorem `mildMap_weightedSup_lipschitz` gives the estimate for the half-line norm itself.
`IsMildFixedPoint.picard_gap` in [Conservation/Rate](BoltzmannBlowup/Conservation/Rate.lean) bounds the error of the n-th iterate against any fixed point in the ball by 2ε · 2⁻ⁿ W.
In [Focused](BoltzmannBlowup/Focused.lean), `IsMildFixedPoint.eq_focused` takes the limit at each point, and `existsUnique_mildFixedPoint` combines this equality with existence for 0 < ε ≤ ε₀.
The same estimates for `positiveMap` in [Mild/Map](BoltzmannBlowup/Mild/Map.lean) apply to all admissible g. `AdmissibleDatum.limit` and `IsPositiveSolution.picard_gap` in [Mild/General](BoltzmannBlowup/Mild/General.lean) give the limit and the same geometric error bound for Remark 3.

**Effect**

*different form*.
The proof works with pointwise bounds throughout and does not need a separate complete space of weighted Borel functions.
The resulting uniqueness on [0,∞) concerns fixed points in the construction ball. The comparison with general conservative mild solutions in §2.4 applies before time one.

<a id="c2-3b"></a>

#### C2.3b · Continuity through the focus (§2.3, `eq:bounds`, (2.6))

**Paper**

Use a local partner Gaussian away from time one. For bounded velocities the loss is at most logarithmic as u approaches one and is O(abs(1−u)⁻³) when abs(1−u) ≥ 1.

**Lean**

`envelope_loss_log` in [Mild/Log](BoltzmannBlowup/Mild/Log.lean) proves the stated uniform logarithmic bound directly.
The same file uses `focus_gaussian_change_of_variables` and `GasBall.loss_cubic` to prove `envelope_loss_far`. The cubic upper bound itself holds whenever u ≠ 1.
For almost every u, `GasBall.loss_time_majorant` in [Mild/Time](BoltzmannBlowup/Mild/Time.lean) bounds the partner integral uniformly over compact sets of terminal variables by a constant times the integral of the γ = 0 profile against exp(−‖(1−u)w/2‖²).
Integrating this Gaussian in time gives a factor proportional to 1/‖w‖.
The line estimate makes the resulting majorant integrable.
In `GasBall.attenuation_tendsto` the lower time endpoint is fixed, while the upper endpoint and terminal phase point vary.
Dominated convergence then applies to the gain integral. `GasBall.positiveMap_continuous` and `IsPositiveSolution.uniformOn` in [Mild/Continuity](BoltzmannBlowup/Mild/Continuity.lean) give continuity of the fixed point.

**Effect**

*different route*.
Both pointwise estimates are available independently of the continuity argument.

<a id="c2-3c"></a>

#### C2.3c · Maximal moments and Fatou (§2.3, `eq:map`, (2.5))

**Paper**

At each iteration take the supremum over all u ≥ 0 on each free line, integrate against P₀ and use Fatou to pass the uniform bound to the limit.

**Lean**

Write M for the initial integral against P₀ and Gₙ for the corresponding integral of the undamped gain accumulated over [0,∞).
Dropping damping bounds the next supremum by the datum plus the accumulated gain.
The proof of `BoundedGainMoment.step` in [Conservation/Iteration](BoltzmannBlowup/Conservation/Iteration.lean) uses `GasBall.mildMap_loss_moment_bound` and the weighted collision identity to obtain Gₙ₊₁ ≤ (M + Gₙ)/2 and concludes Gₙ₊₁ ≤ M. `IsMildFixedPoint.picard_gain_limit` and `IsMildFixedPoint.gain_moment` in [Conservation/Limit](BoltzmannBlowup/Conservation/Limit.lean) apply Fatou to this undamped gain.
[Conservation/Supremum](BoltzmannBlowup/Conservation/Supremum.lean) also treats the paper’s Aₙ directly.
Lower semicontinuity gives measurability. `picard_supremum_recurrence` supplies both inequalities with the middle loss integral written in free coordinates, justified by `lintegral_lineMoment` in [Conservation/Line](BoltzmannBlowup/Conservation/Line.lean). `picard_supremum_moment` and `IsMildFixedPoint.supremum_moment` give the bound 2M.
`IsMildFixedPoint.spacetime_collision_integrable_Ici` in [Conservation/Spacetime](BoltzmannBlowup/Conservation/Spacetime.lean) gives absolute integrability with weight V² over the product of all future times and phase space.
`IsMildFixedPoint.moving_moment` in [Conservation/Continuation](BoltzmannBlowup/Conservation/Continuation.lean) conserves the Pᵤ moment for every u ≥ 0. `momentWeight_controls_position` bounds V² + ‖x‖² by 2(1+u²) Pᵤ.

**Effect**

*different route*.
Applying Fatou one step earlier gives absolute integrability of the gain before signed integrals are subtracted.
The original maximal-moment bounds hold as well.

<a id="c2-3d"></a>

#### C2.3d · Entropy majorant (§2.3, `theo:main`)

**Paper**

With A = ‖x‖² + ‖v‖² the negative part of f log f is at most A f + exp(−1−A).

**Lean**

`entropy_negative_part` in [Conservation/Estimates](BoltzmannBlowup/Conservation/Estimates.lean) proves exactly this inequality, including at f = 0.
The integrated proof `entropy_integrable_of_moments` in [Data/Entropy](BoltzmannBlowup/Data/Entropy.lean) uses the larger Gaussian exp(−A) from `entropy_lower` and controls the positive part by boundedness and the finite mass.

**Effect**

*different route*.
The conclusion is absolute integrability of the entropy density on every slice.

<a id="uniqueness"></a>

### §2.4 · Uniqueness before focusing

<a id="c2-4d"></a>

#### C2.4d · Equality at each fixed time (§2.4, `theo:main`)

**Paper**

The two solutions agree almost everywhere on the pre-focus interval.

**Lean**

`unique_before_focus_ae_slice` in [Comparison/Representative](BoltzmannBlowup/Comparison/Representative.lean) gives equality almost everywhere in phase space for each fixed 0 ≤ t < 1.
The phase exceptional set may depend on t.
For the space-time assertion, `unique_before_focus_ae` first compares Borel versions on each closed slab, then returns to the given representatives by `AgreeOnLines.spacetime`.
A countable exhaustion by slabs with rational right endpoints covers [0,1).
The two results `unique_on_slab_ae_slice` and `IsMildFixedPoint.unique_on_slab_from_zero` in [Comparison/Slab](BoltzmannBlowup/Comparison/Slab.lean) apply even to a competitor defined only up to a single time T < 1.
Its conservation laws may refer to its own initial slice because `mild_initial_ae` identifies that slice with the datum almost everywhere.

**Effect**

*stronger*.
The additional slice conclusion does not assert pointwise uniqueness or uniqueness of continuations past the focus.

<a id="c2-4a"></a>

#### C2.4a · Common part and cancellation (§2.4, `theo:main`)

**Paper**

Expand the positive-part derivative using the common part and the positive and negative differences.
Cancel the loss by polarising the collision identity.

**Lean**

Write m = min(f,g) and h = |f−g| on the slab.
`Comparison.shared` in [Comparison/Pointwise](BoltzmannBlowup/Comparison/Pointwise.lean) takes the maximum of g and zero before the minimum, so the common part inherits the envelope also outside the slab. `Comparison.positive_rhs_le` bounds the derivative of (f−g)₊ by Q(f,f) − Q(m,m) + m νₕ, with the same coefficient of the loss term as in the paper.
The equality of the two mixed gains follows from the angular change of variables in `gain_comm` in [Collision/GainSymmetry](BoltzmannBlowup/Collision/GainSymmetry.lean). `Comparison.majorant_expansion` and `Comparison.positive_rhs_le_expanded` in [Comparison/Expansion](BoltzmannBlowup/Comparison/Expansion.lean) recover the printed formula with coefficient two on the mixed gain.
The two positive differences are `Comparison.positiveGap f g` and `Comparison.positiveGap g f`.
`comparison_positive_integral` in [Comparison/Calculus](BoltzmannBlowup/Comparison/Calculus.lean) integrates the absolutely continuous positive part, including on its zero set.
`Comparison.diagonal_cancellation` in [Comparison/Balance](BoltzmannBlowup/Comparison/Balance.lean) applies the weighted collision identity separately to f and m.
Each gain and loss has finite weighted integral before subtraction. `Comparison.majorant_cancellation` and `Comparison.positiveMass_comparison` in [Comparison/Integral](BoltzmannBlowup/Comparison/Integral.lean) give the intervening integral of m νₕ and both inequalities of §2.4.

**Effect**

*different route*.
Two diagonal identities give the cancellation.
Global integrability of the competitor’s collision operator is unnecessary.

<a id="c2-4b"></a>

#### C2.4b · Estimating the remaining loss (§2.4, `eq:bounds`, (2.6))

**Paper**

Use |v−w|^γ ≤ 2 V^γ U^γ and the uniform bound on the (2+γ)-moment of f over positions and times up to T < 1.

**Lean**

`Comparison.weighted_density_bound` and `Comparison.weighted_loss` in [Comparison/Weight](BoltzmannBlowup/Comparison/Weight.lean) deduce |v−w|^γ ≤ 2 V U² from the printed inequality `Comparison.speed_le_product` and use V³ f ≤ R exp(−|x+(1−t)v|²), where R is the envelope radius.
Translating in v gives the uniform factor 2R ∫ exp(−|(1−T)v|²) dv.
The remaining factor is precisely the phase integral of U² h.
`Comparison.residual_bound` in [Comparison/Balance](BoltzmannBlowup/Comparison/Balance.lean) integrates this estimate along the free shear.
Theorem `Comparison.uniform_velocity_moment` in [Comparison/Weight](BoltzmannBlowup/Comparison/Weight.lean) also proves the stated uniform (2+γ)-moment estimate directly.

**Effect**

*different route*.
The higher moment is needed only for the constructed gas.
The competitor contributes mass and energy.

<a id="c2-4c"></a>

#### C2.4c · An integrable discrepancy suffices (§2.4, `theo:main`)

**Paper**

The two parts have equal weighted mass.
Apply Grönwall to the inequality for the positive part.

**Lean**

`Comparison.total_gap_eq` and `Comparison.gap_bound` in [Comparison/Integral](BoltzmannBlowup/Comparison/Integral.lean) use conservation of the single moment with weight V² = 1+|v|².
For D(t) = ∫ V² |f−g| dx dv they give D(t) ≤ 2 C(T) ∫₀ᵗ D(s) ds.
`Comparison.finite_gap` gives time integrability from conservation.
For the right side H of the positive part inequality, `Comparison.comparison_phase_refined` in [Comparison/PhaseBound](BoltzmannBlowup/Comparison/PhaseBound.lean) bounds ∫ V² |H| by 4 C(T) M at each time, using twice the weighted mass of the common part plus D(t) equal to twice the conserved value M.
`comparison_gronwall_integrable` in [Comparison/Calculus](BoltzmannBlowup/Comparison/Calculus.lean) applies the continuous version of Grönwall to the primitive of the zero extension of D, then returns to the inequality for D itself.
For jointly Borel, pointwise nonnegative representatives, `ComparisonData` in [Comparison/Data](BoltzmannBlowup/Comparison/Data.lean) uses this single conserved quantity.
Its `ComparisonLine` requires absolute convergence of the two collision integrals almost everywhere, the integrated equation and time integrability of just the signed source. `MildCharacteristic.comparisonLine` recovers these hypotheses from the separate time integrals.
The more general `ComparisonClass` also allows any common initial datum and any common value of the conserved integral.

**Effect**

*different route*.
Neither time continuity of D nor momentum conservation is needed in `comparison_unique`.

<a id="c2-4e"></a>

#### C2.4e · Exceptional sets of free lines (§2.4, `theo:main`)

**Paper**

The integration along characteristics and in phase space uses the measurability of the densities and collision integrals implicitly.

**Lean**

`ConservativeMildAEOn.borel_version` in [Comparison/RepresentativeLines](BoltzmannBlowup/Comparison/RepresentativeLines.lean) combines continuity of the characteristic traces with measurable versions at countably many times, available from finite mass.
The resulting Borel function agrees at every time on a single full-measure set of line labels.
In [Comparison/RepresentativeCollision](BoltzmannBlowup/Comparison/RepresentativeCollision.lean), `AgreeOnLines.collision_terms` writes the partner velocity as v+u.
For fixed u and scattering direction, the three other velocity evaluations translate the initial phase point by (−t b,b), with b depending only on u and the direction.
Translation invariance and Fubini carry the equality through the collision integrals.
The theorem `Comparison.frequency_on_lines` in [Comparison/RepresentativeFrequency](BoltzmannBlowup/Comparison/RepresentativeFrequency.lean) uses |v−w|^γ ≤ 2+|v|+|w|² and the conserved moments.
For the gain, `Comparison.gain_on_lines` in [Comparison/RepresentativeGain](BoltzmannBlowup/Comparison/RepresentativeGain.lean) uses the collision identity for the test function one.
At almost every position the incoming integral is bounded by twice the square of the local mass plus energy taken together, since |v−w|^γ ≤ 2V²U².
Fubini and the free shear give convergence along almost every line.
Theorem `ConservativeMildAEOn.representative` in [Comparison/Representative](BoltzmannBlowup/Comparison/Representative.lean) then transfers the equation to the Borel version.
Independently, `collision_terms_ae_congr` and `collision_lines_ae_congr` in [Comparison/Congruence](BoltzmannBlowup/Comparison/Congruence.lean) handle arbitrary space-time changes on null sets by measure preservation of the outgoing pair.

**Effect**

*different route*.
No unspecified change of representative inside an outgoing collision integral is needed.

<a id="regularity"></a>

### §2.5 · Regularity before focusing (`sec:regularity`)

<a id="c2-5a"></a>

#### C2.5a · The product estimate (§2.5, `eq:product`, (2.7))

**Paper**

Use the partner Gaussian and at least one large outgoing bracket to recover the profile and width in the gain and loss estimates.

**Lean**

`Regular.paper_product_uniform` in [Regularity/ExactProduct](BoltzmannBlowup/Regularity/ExactProduct.lean) uses the relative partner velocity in characteristic coordinates.
It retains the exact width D(V+‖Y‖), profile B(V) and Gaussian rate (3−t)/4.
A common partner Gaussian absorbs the powers from dilation of the width.
The companion `Regular.integrable_paper_product` justifies both integrals.
In [Regularity/SharpPhysical](BoltzmannBlowup/Regularity/SharpPhysical.lean), `Regular.free_phase_bound_uniform` bounds the free term.

**Effect**

*different form*.
The direction norms are explicit and the remaining constant is uniform over 0 ≤ γ ≤ 1.

<a id="c2-5b"></a>

#### C2.5b · Existence of phase derivatives (§2.5, after `eq:product`, (2.7))

**Paper**

Differentiate the signed iterates under the integral and use local compactness to pass to the limit.

**Lean**

`Regular.good_all` in [Regularity/Estimate](BoltzmannBlowup/Regularity/Estimate.lean) first bounds differences of each order using the auxiliary radius R = 1 + ‖v‖ + ‖Y‖ and weight R^((a+β)j−3) exp(−(c−t/4)‖Y‖²) for 1/2 ≤ c < 1.
A positive regularisation of the product of step lengths gives a finite bound before differentiability.
Improving that bound and removing the regularisation gives estimates at the natural scale of the steps.
Dyadic slopes give a linear approximation with quadratic error.
The theorem `Regular.phase_diff_smooth` in [Regularity/PhaseSmooth](BoltzmannBlowup/Regularity/PhaseSmooth.lean) yields continuous phase derivatives.

**Effect**

*different route*.
The fixed point is treated directly before the sharp bounds are proved.

<a id="c2-5s"></a>

#### C2.5s · Signed iteration and the highest order term (§2.5, `eq:product`, (2.7))

**Paper**

Apply a Volterra estimate to the largest weighted j-th phase derivative of each iterate.
Choose exponential damping so that the singular kernel has integral less than one.

**Lean**

In [Signed/Iteration](BoltzmannBlowup/Signed/Iteration.lean), `signedMap_contract` and `IsMildFixedPoint.signed_picard_uniform` apply to the whole half-line. The differentiated estimates below are on [0,T] for T < 1.
`Regular.SignedScheme.good` in [Signed/Bounds](BoltzmannBlowup/Signed/Bounds.lean) proves the difference estimates by induction.
Uniform approximation by difference quotients gives full-sequence convergence on compact cylinders and local equicontinuity in time in [Signed/Regularity](BoltzmannBlowup/Signed/Regularity.lean) and [Signed/Physical](BoltzmannBlowup/Signed/Physical.lean).
The differentiated recursion yields the exact Zⱼ bounds of `Regular.signed_uniform_jet` and `Regular.uniform_jet` in [Signed/Uniform](BoltzmannBlowup/Signed/Uniform.lean).
In [Regularity/Kernel](BoltzmannBlowup/Regularity/Kernel.lean), `Regular.paper_kernel` supplies the inverse square root kernel.
For the induction `Regular.paper_damping_integral` in [Signed/Damping](BoltzmannBlowup/Signed/Damping.lean) integrates at fixed Y using K = 2C + 4C² and 2C(1+‖Y‖) ≤ K + ‖Y‖²/4.

For a fixed set of parameters, a second proof in [Regularity/SharpData](BoltzmannBlowup/Regularity/SharpData.lean) and [Regularity/SharpEstimate](BoltzmannBlowup/Regularity/SharpEstimate.lean) starts with mixed finite differences. `Regular.sharp_seed` allows j + 5 extra powers of the velocity bracket. `Regular.sharp_all` recovers the exact weight by removing these powers one at a time using the collision estimate and the integrated equation.
`Regular.sharp_collision_all` then retains both profile factors.

**Effect**

*different route*.
This contracts the top coefficient by one half without taking time-dependent suprema.
The constants in the weighted bounds are chosen before the kernel, amplitude and iteration index.

<a id="c2-5c"></a>

#### C2.5c · Mixed derivatives (§2.5, `eq:boltzmann`, (1.1))

**Paper**

Repeated use of the equation bounds mixed derivatives by a polynomial in V and ‖Y‖ times a Gaussian.

**Lean**

Continuous fields with polynomial growth times exp(−‖Y‖²/4) are closed under collisions with polynomially bounded continuous multipliers.
Differentiation in time introduces relative-velocity factors.
A locally integrable dominating Gaussian justifies each differentiation.
In [Regularity/Family](BoltzmannBlowup/Regularity/Family.lean), `Regular.Uniform.Family` represents expressions through the same operations for all parameters.
`Regular.Uniform.Family.time` in [Regularity/FamilyTime](BoltzmannBlowup/Regularity/FamilyTime.lean) and `Regular.Uniform.Family.phase` in [Regularity/FamilyPhase](BoltzmannBlowup/Regularity/FamilyPhase.lean) preserve this property.
In [Regularity/FamilyPhysical](BoltzmannBlowup/Regularity/FamilyPhysical.lean), `Regular.Uniform.mixed_growth_uniform` composes with the inverse shear after extending derivatives to the closed slab.
For each j there are only finitely many ordered lists of j coordinate directions in time and phase.
Theorem `Regular.mixed_growth_order` in [Regularity/MixedOrder](BoltzmannBlowup/Regularity/MixedOrder.lean) takes common bounds over those lists.

**Effect**

*different route*.
The common polynomial can be taken as C(V+‖Y‖)ᴺ and the Gaussian rate as 1/4.
Only T and j enter the choice of C and N.

<a id="c2-5d"></a>

#### C2.5d · Collision tails and square integrability (§2.5, after `eq:product`, (2.7))

**Paper**

Retain both inverse profile factors in the product estimate and deduce square integrability and continuity of moving collision derivatives through order ⌈sγ⌉.

**Lean**

`Regular.collision_phase_bound_uniform` in [Signed/Tail](BoltzmannBlowup/Signed/Tail.lean) proves the exact B(V)² D(V)ʲ exp(−‖Y‖²/4) bound.
The square-integrability proof uses a second estimate retaining both inverse cubes from the auxiliary weights.
For j ≤ ⌈sγ⌉ one has (a+β)j ≤ 4, leaving V⁻² exp(−‖Y‖²/8) as a common square-integrable majorant.
In [Regularity/CollisionL2](BoltzmannBlowup/Regularity/CollisionL2.lean), `Regular.collision_derivative_L2` applies dominated convergence to obtain L² continuity.
In [Regularity/Remainder](BoltzmannBlowup/Regularity/Remainder.lean), `Regular.regular_remainder` controls finite differences of the integrated correction.

Lean also proves the square integrability of the manuscript’s exact majorant in `Regular.sharpMajorant_square_integrable` in [Regularity/SharpMajorant](BoltzmannBlowup/Regularity/SharpMajorant.lean).
`Regular.mixed_backward` in [Regularity/SharpPhysical](BoltzmannBlowup/Regularity/SharpPhysical.lean) pulls a physical phase direction (hₓ,hᵥ) back to (hₓ−t hᵥ,hᵥ).
`Regular.physical_collision_derivative_L2` uses this identity to give square integrability and time continuity for physical derivatives evaluated along free lines.
`collision_sobolev_powers` in [Parameters](BoltzmannBlowup/Parameters.lean) records the exponent inequality from the manuscript.

**Effect**

*different route*.
The regularity proof uses a coarser integrable majorant.
The exact estimate, its square integrability and the transformation of physical derivatives are also available.

<a id="c2-5e"></a>

#### C2.5e · From integrated increments to Sobolev continuity (§2.5, after (2.7) `eq:product`)

**Paper**

Continuity of the collision derivatives through order ⌈sγ⌉ in L² in moving coordinates and the integrated equation give Sobolev continuity on [0,T].

**Lean**

The collision derivative continuity is proved in C2.5d.
For the Sobolev step, `phase_difference_bound` in [Phase/Difference](BoltzmannBlowup/Phase/Difference.lean) bounds the Hˢ energy of a profile by its L² energy and a uniform bound for the squared L² norms of its normalised order-j differences, for 0 ≤ s ≤ j.
The proof combines Plancherel for the difference multiplier in [Phase/DifferenceMultiplier](BoltzmannBlowup/Phase/DifferenceMultiplier.lean), Fatou in [Phase/DifferenceFatou](BoltzmannBlowup/Phase/DifferenceFatou.lean) and summation over an orthonormal basis in [Phase/DifferenceSum](BoltzmannBlowup/Phase/DifferenceSum.lean).
For time increments of the correction, `Regular.uniform_diff_integral` in [Phase/Uniform](BoltzmannBlowup/Phase/Uniform.lean) gives convergence to zero uniformly in direction and step size by the mean value bound on compact balls and dominated convergence.
`Regular.phase_continuous_of_differences` in [Phase/Continuity](BoltzmannBlowup/Phase/Continuity.lean) uses difference bounds at orders zero and j and applies the Fourier estimate at order j.
The order-zero bound controls the L² term.
`IsMildFixedPoint.sobolev_slab` in [Phase/Before](BoltzmannBlowup/Phase/Before.lean) uses j = ⌈sγ⌉ for the correction and `PhaseContinuousOn.add_const` from [Phase/Linearity](BoltzmannBlowup/Phase/Linearity.lean) for the datum.

**Effect**

*different route*.
The integer-order bound is required only for the integrated collision correction.
The datum enters at its stated exponent sγ, which need not be an integer.

<a id="c2-5f"></a>

#### C2.5f · Free transport in the phase norm (§2.5, last paragraph)

**Paper**

Free transport acts strongly continuously on Hˢ by Fourier transform.

**Lean**

For every real s, `phase_drift_bound` in [Phase/TransportBound](BoltzmannBlowup/Phase/TransportBound.lean) controls the dual shear on weighted L².
In [Phase/Strong](BoltzmannBlowup/Phase/Strong.lean), `continuous_phaseDriftL2` and `phaseDrift_strong_continuity` use multiplication by the square root of the weight and continuity of composition with measure-preserving maps.
They apply to every almost everywhere strongly measurable Fourier profile of finite weighted energy.

For the physical application with s ≥ 0, `phase_fourier_transport` and `IntegrablePhaseSobolev.shear` in [Phase/TimeTransport](BoltzmannBlowup/Phase/TimeTransport.lean) control g(x−tv,v) by the dual shear (ξ,η+tξ).
For times of magnitude at most M the two weights are comparable with factor (2+2M²)ˢ.
To compare the transform B at two sheared arguments, `PhaseTime.part_split` in [Phase/TimeGap](BoltzmannBlowup/Phase/TimeGap.lean) bounds the squared difference by the sum of two terms.
Each is the minimum of that difference squared and four times the squared modulus at one argument.
After separate changes of variables both terms have a single integrable majorant, four times the weighted squared modulus of B.
`PhaseTime.error_tendsto` gives dominated convergence. `PhaseTime.drift_bound` and `PhaseContinuousOn.shear` in [Phase/Time](BoltzmannBlowup/Phase/Time.lean) handle simultaneous changes of time and profile.

**Effect**

*different form*.
The abstract result is on the Fourier side.
The version for simultaneous changes in the integrable physical profile and time is used for the solution.

<a id="singularity"></a>

### §2.6 · The singularity at bounded velocities

<a id="c1"></a>

#### C1 · Divergence at the origin (§2.6, `eq:sing`, (1.3))

**Paper**

Restrict the radial integral to 2 ≤ r ≤ (1−t)⁻¹ᐟ² and use the lower barrier.
Bound the gain at zero velocity by the estimate along characteristics.

**Lean**

`IsMildFixedPoint.breakdown` in [Singularity/Nonlinear](BoltzmannBlowup/Singularity/Nonlinear.lean) obtains divergence through the dyadic lower estimate and Fatou argument of [Singularity/Mechanism](BoltzmannBlowup/Singularity/Mechanism.lean).
Independently, `IsMildFixedPoint.shell_lower` in [Singularity/LowerBound](BoltzmannBlowup/Singularity/LowerBound.lean) and `IsMildFixedPoint.origin_frequency_lower`, `origin_mass_integral` and `origin_mass_tendsto` in [Singularity/Rate](BoltzmannBlowup/Singularity/Rate.lean) prove the stated radial lower bound with its logarithmic growth.

The derivative limit uses the actual characteristic equation and `origin_gain_bound` in [Collision/Origin](BoltzmannBlowup/Collision/Origin.lean).
The required static majorant is integrated at fixed scattering direction σ in parallel and transverse coordinates by `frame_integrals` in [Collision/OriginFrame](BoltzmannBlowup/Collision/OriginFrame.lean).
The bounds `frame_integrable` and `static_gain_integrable` in [Collision/OriginBound](BoltzmannBlowup/Collision/OriginBound.lean) then integrate over σ and control the gain of the profile.
Separately, `IsMildFixedPoint.origin_gain_bound` in [Singularity/LowerBound](BoltzmannBlowup/Singularity/LowerBound.lean) specialises the general gain estimate to give the explicit numerical bound.

**Effect**

*different route*.
The quantitative shell lower bound and the numerical O(d²) gain bound are also formalised.

<a id="c3"></a>

#### C3 · The width in the tail recursion (§2.6, `eq:remainder`, (2.8))

**Paper**

The additional Gaussian at the faster outgoing velocity contributes a term bounded by a numerical multiple of d²/(δD(V)).
Let the incoming bracket grow, then let δ decrease to zero to absorb the tail.

**Lean**

`gainTailValues_eq` in [Remainder/RecursionBound](BoltzmannBlowup/Remainder/RecursionBound.lean) identifies the set of ratios defining H(R) over all t ≥ 0, positions and incoming V ≥ R.
`IsMildFixedPoint.integratedGain_recursion` in [Remainder/Decay](BoltzmannBlowup/Remainder/Decay.lean) first keeps D(R/√2), for V ≥ R ≥ 2.
This avoids losing a constant at the outgoing-velocity estimate. `radial_width_shift` and `IsMildFixedPoint.gainTail_full_recursion` in [Remainder/RecursionBound](BoltzmannBlowup/Remainder/RecursionBound.lean) convert the estimate to D(R).
The error constants are independent of γ.
The absorption in `remainder_tendsto` in [Remainder/Limit](BoltzmannBlowup/Remainder/Limit.lean) uses antitonicity and nonnegativity of H.
The sufficient condition 8192d < 1 follows from d ≤ 2⁻¹⁶.

**Effect**

*different route*.
Both normalisations of the error term are proved.

<a id="frequency"></a>

### §2.7 · The leading term of the collision frequency

<a id="c2-7b"></a>

#### C2.7b · Relative speed error (§2.7, `eq:profile`, (2.9))

**Paper**

For r ≥ 2 and ‖v‖ ≤ 1 the difference between the relative and radial speed factors is O(r^(γ−1)), so the integrated error is O(d).

**Lean**

`relative_speed_error` in [Profile/SpeedError](BoltzmannBlowup/Profile/SpeedError.lean) uses the fact that a^γ lies between a and 1 for a ≥ 0.
The choice a = ‖v−w‖/‖w‖ and the reverse triangle inequality give a pointwise bound ‖v‖ ‖w‖^(γ−1) for every nonzero w.
The integrated estimate `GasBall.radial_frequency_error` costs at most 32πd ‖v‖ at every t ≠ 1 for the fixed point.
For ‖v‖ ≤ 1, `relative_speed_error_le_one` in [Profile/Window](BoltzmannBlowup/Profile/Window.lean) gives the uniform upper bound one even at w = 0.

**Effect**

*stronger*.
The pointwise estimate covers the small-radius range and unbounded observing velocities.

<a id="c2-7a"></a>

#### C2.7a · Integration along the limiting ray (§2.7, before `eq:profile`, (2.9))

**Paper**

Truncate to U ≤ M, use the substitution λ = (1−u)r, apply dominated convergence and let M tend to infinity.

**Lean**

`ray_attenuation_limit` in [Profile/Attenuation](BoltzmannBlowup/Profile/Attenuation.lean) treats γ < 1 using the translated loss estimate of [Profile/FastLoss](BoltzmannBlowup/Profile/FastLoss.lean).
At γ = 1 it takes the λ limit for each partner velocity, then applies dominated convergence in w using an integrable multiple of B(U).
Fubini yields the half-line integral of the density at t = 1.
The truncation bound, change of variables, limiting prefactor and bounded-partner Gaussian are also proved for all kernels in [Profile/RayEstimate](BoltzmannBlowup/Profile/RayEstimate.lean).
For each fixed γ < 1, `attenuation_atTop_of_lt_one` in [Profile/FastLoss](BoltzmannBlowup/Profile/FastLoss.lean) also allows arbitrary terminal positions and varying subintervals within one time unit of the focus as the speed tends to infinity.
The hard-sphere limit for signed Borel inputs under the envelope and continuous at every point of the time-one slice is `attenuation_atTop_hard` in [Profile/SignedRay](BoltzmannBlowup/Profile/SignedRay.lean).
For nonnegative inputs with the same continuity, `direction_integral_lower` gives the explicit lower bound 4π exp(−8192d).

**Effect**

*different route*.
The limit is taken at each fixed γ, with the nontrivial attenuation retained at γ = 1.
The argument also permits t = 1 on the incoming family.

<a id="c4"></a>

#### C4 · Dominated convergence in the full radial variable (§2.7, `eq:profile`, (2.9))

**Paper**

Discard the two radial tails, replace the relative speed by the radial speed and apply dominated convergence for 0 < z < 2.

**Lean**

`frequency_polar` in [Profile/Polar](BoltzmannBlowup/Profile/Polar.lean) retains the relative speed for the full exterior r > 1.
In [Profile/Dominated](BoltzmannBlowup/Profile/Dominated.lean), `profile_ray_term_bound` uses 4 exp(4) z^(−q) exp(−z²) on z > 0.
Dominated convergence on the product of the sphere and the positive ray proves the limit along every admissible family of samples.
In [Profile/Frequency](BoltzmannBlowup/Profile/Frequency.lean), `uniform_frequency_profile` selects a violating sample at every failing scale to deduce uniformity.
The O(d) errors for the two cutoffs and the change of speed are proved separately in [Profile/Truncation](BoltzmannBlowup/Profile/Truncation.lean).
The cutoff argument uses `scaled_width_zero` and `scaled_width_atTop` in [Profile/GaussianCutoff](BoltzmannBlowup/Profile/GaussianCutoff.lean) directly.
The precise width equivalent is proved independently in [Profile/Width](BoltzmannBlowup/Profile/Width.lean).

The second proof follows the finite annulus of §2.7.
`window_rescaling` in [Profile/Window](BoltzmannBlowup/Profile/Window.lean) gives the change of variable r = τ^(−z) on 1 ≤ r ≤ τ⁻². `nonlinear_rescaled_profile_limit` and `moving_frequency_limit_via_window` in [Profile/Rescaling](BoltzmannBlowup/Profile/Rescaling.lean) apply dominated convergence on (0,2) and control the normalised truncation error.

**Effect**

*different route*.
The limit, the full set of observing velocities and the dependence on the fixed parameters are unchanged.

<a id="differences"></a>

### §2.8 · Spatial differences and mixed Sobolev loss

<a id="c2-8s"></a>

#### C2.8s · The spatial Fourier estimate and velocity integration (§2.8, (2.10) `eq:difference` and (1.4) `eq:sobolev`)

**Paper**

Bound the m-th difference multiplier by a constant times (h‖ξ‖)^η.
Fourier inversion and Cauchy–Schwarz give the pointwise spatial bound.
Squaring (2.10) and integrating in velocity yields a lower bound proportional to ε⁴ log(1/τ)^(2(1−q)) for the sum of two squared mixed norms.

**Lean**

Theorem `stepMultiplier_pow_le_homogeneous` in [Sobolev/Multiplier](BoltzmannBlowup/Sobolev/Multiplier.lean) proves the homogeneous estimate by splitting at ‖y‖ ‖ξ‖ = 1.
`stepMultiplier_pow_le` uses (2 + 2π)ᵐ h^η (1 + ‖ξ‖²)^(η/2), directly matching the inhomogeneous norm.
`spatial_difference_fourier_bound` in [Sobolev/Fourier](BoltzmannBlowup/Sobolev/Fourier.lean) uses inversion at points of a continuous integrable function.
`spatial_stencil_bound` in [Sobolev/Stencil](BoltzmannBlowup/Sobolev/Stencil.lean) applies it on almost every velocity slice.
`integrated_stencil_estimate` in [Sobolev/Blowup](BoltzmannBlowup/Sobolev/Blowup.lean) accepts any nonnegative L for which τL bounds the maximum of the two absolute differences from below on the velocity ball.
The ball volume times L² is then bounded above by the squared Fourier constant times the sum of the two squared mixed norms.
For the infinite upper limit, `IsMildFixedPoint.log_difference` in [Spatial/Solution](BoltzmannBlowup/Spatial/Solution.lean) provides logarithmic growth at each fixed amplitude.
Then `mixed_blowup_of_log_difference` rules out a uniform bound at the two times.
Separately, `quantitative_difference` supplies L = c ε² log(1/τ)^(1−q), with c independent of the amplitude.
In [Sobolev/Quantitative](BoltzmannBlowup/Sobolev/Quantitative.lean), `focused_mixed_endpoint_lower` applies the same integrated estimate to obtain the two-time lower bound for real cutoffs and for the uncut norm in the global range.
`focused_complex_mixed_endpoint_lower` in [Sobolev/ComplexQuantitative](BoltzmannBlowup/Sobolev/ComplexQuantitative.lean) extends it to complex cutoffs by comparison with their real parts.

**Effect**

*different form*.
The inhomogeneous multiplier bound gives the same pointwise and mixed-norm conclusions.
The velocity argument keeps the choice of time inside the pointwise maximum until the two estimates have been added.

<a id="c2-8a"></a>

#### C2.8a · From signed derivatives to endpoint differences (§2.8, `eq:difference`, (2.10))

**Paper**

Integrate the signed derivative difference, then estimate the difference on a spatial segment at v = 0.

**Lean**

`IsMildFixedPoint.stencil_derivative_sign` in [Spatial/Slope](BoltzmannBlowup/Spatial/Slope.lean) gives the parity of the sign.
The endpoint proof uses the scalar mean value theorem in time, through `stencil_endpoint_bound` in [Spatial/LogDifference](BoltzmannBlowup/Spatial/LogDifference.lean).
The theorem `quantitative_difference` in [Spatial/Solution](BoltzmannBlowup/Spatial/Solution.lean) retains the factor d² τ Λ^(1−q), with a coefficient chosen before d.
The starting scale may depend on d.
For the derivative obstruction, the stationary argument needs only the weaker consequence after the logarithm is bounded below by a positive constant.
The Sobolev argument uses the full logarithmic estimate.

**Effect**

*different route*.
Both the full endpoint estimate and the spatial obstruction are proved.

<a id="c2-8h"></a>

#### C2.8h · The endpoint mesh for the constant kernel (§2.8, after (2.10) `eq:difference`)

**Paper**

Integrate two increments, bound the third difference by h^(11/4) times the local Hölder norm and choose 4/11 < b < 2/5.

**Lean**

`third_difference_holder` in [Sobolev/Holder](BoltzmannBlowup/Sobolev/Holder.lean) uses the mean value theorem twice on the first difference.
For some r in [0,2h], the third difference at zero equals h² times u″(r+h)−u″(r). `constant_holder_breakdown` takes b = 4/11, so h^(11/4) = τ exactly.
Division leaves the factor log(1/τ)^(1−q), tending to infinity.

**Effect**

*different route*.
The logarithmic gain gives a divergent quotient at the endpoint choice of b.

<a id="proof-schwartz"></a>

### §2.9 · Proof of Remark 3 (`sec:schwartz`)

<a id="c2-9a"></a>

#### C2.9a · The angular weight and the recurrence (§2.9, (1.5) `eq:moment`)

**Paper**

Restrict by symmetry to V′ ≥ U′ and use Fₙ(v′) and the Gaussian bound at w′. Time integration gives a factor 1/‖v−w′‖. Exchange the incoming and outgoing directions, integrate the reciprocal half-angle cosine and apply (2.3).

**Lean**

`moment_weight_le` and `moment_gaussian_factor` in [Moment/Partner](BoltzmannBlowup/Moment/Partner.lean) use V^γ ≤ 2(V′)^γ on the indicated region and the identity 2‖v−w′‖ = ‖v−w‖ ‖ω+σ‖, with ω the incoming relative direction.
`invChord` in [Moment/Exchange](BoltzmannBlowup/Moment/Exchange.lean) is the reciprocal of ‖ω+σ‖ in the extended nonnegative reals. This keeps the infinite value at antipodal directions. In [Moment/Angular](BoltzmannBlowup/Moment/Angular.lean), `sphere_cap_area_le` encloses a cap’s cone in a cylinder, giving the area bound 6πr². Integrating the distribution function gives `lintegral_inv_chord`, with normalised mean at most 3.
`GasBall.integratedGain_moment_le` in [Moment/Line](BoltzmannBlowup/Moment/Line.lean) uses the antipodal change of variables for the complementary ordering of brackets. Its coefficient is 32ε. After `lintegral_collision_invChord` and (2.3), `lintegral_momentKernel` in [Moment/Kernel](BoltzmannBlowup/Moment/Kernel.lean) bounds the remaining integral by 192 Mₙ.
`GasBall.positiveMap_supMoment_le` in [Moment/Iteration](BoltzmannBlowup/Moment/Iteration.lean) therefore bounds Mₙ₊₁ by the initial moment plus 6144ε Mₙ. The coefficient is below 1/2 at the threshold. `supMoment_fatou` uses pointwise convergence before taking suprema and applying Fatou in velocity.

**Effect**

*different route*.
The cap estimate avoids angular coordinates. All exchanges use nonnegative integrals, including when the initial moment is infinite.

<a id="c2-9b"></a>

#### C2.9b · The converse and the logarithmic endpoint (§2.9, (2.6) `eq:bounds`)

**Paper**

By Fatou and the lower barrier, the lower limit of the frequency is at least a positive multiple of the velocity integral of ‖v‖^γ g(−v,v). If the spatial maximum occurs at −v, this detects precisely the divergent initial moment.

**Lean**

`IsPositiveSolution.frequency_liminf` in [Criterion/Frequency](BoltzmannBlowup/Criterion/Frequency.lean) applies Fatou to the explicit lower barrier with coefficient exp(−8192ε) along the left-hand limit t → 1. Pre-focus integrability identifies the real frequencies used in the limit.
At a maximum, `supMoment_ne_top_iff_integrable_peak` and `supMoment_ne_top_iff_integrable_speed` in [Criterion/LogTail](BoltzmannBlowup/Criterion/LogTail.lean) replace the supremum by g(−v,v) and compare the two weights outside the unit ball. Continuity handles the compact part.
`logTail_weight` leaves V⁻³ L(V)^(−λ), and `integrable_critical_log_iff` tests dyadic shells. For λ ≤ 1 they have a harmonic lower bound. For λ > 1 a convergent p-series in the shell index bounds their sum.

**Effect**

*different form*.
The test includes λ = 1 on the divergent side. The peak hypothesis enters only when relating the lower bound to the full spatial supremum.

<a id="c2-9c"></a>

#### C2.9c · Smoothness of the solution for Schwartz data (§2.9, `rem:schwartz`)

**Paper**

Use interpolation on unit balls to bound the initial derivatives in the weight P = B(V) exp(−‖Y‖²/4) with arbitrary powers V²ᵏ.
Induct on the order of the transport derivatives and then on k for the signed iterates. Both terms of highest order have coefficient one. Compactness on finite intervals gives the result for the limit.

**Lean**

`Interpolation.unit_ball` in [Interpolation/Local](BoltzmannBlowup/Interpolation/Local.lean) interpolates between orders zero and 2n. In [Interpolation/Initial](BoltzmannBlowup/Interpolation/Initial.lean), `initial_schwartz_deriv` and `initial_schwartz_diff` allow any Gaussian rate 0 < c < 1/2.
`Schwartz.weight_integral` in [Schwartz/Line](BoltzmannBlowup/Schwartz/Line.lean) gives the corresponding characteristic bound for c ≥ 1/4. The integral is over the product of time and collision variables. This makes the estimate independent of pointwise convergence of the inner integral at u = 1.

The two inductions act directly on the continuous solution in moving coordinates. `Schwartz.Solution.velocity` in [Schwartz/Weight](BoltzmannBlowup/Schwartz/Weight.lean) first clips each velocity power at a finite level. In the expansion of (V′² + U′²)ᵏ the two pure powers retain coefficient one.
For phase differences, `Schwartz.diff_pair_extremes` in [Schwartz/Leibniz](BoltzmannBlowup/Schwartz/Leibniz.lean) separates the terms carrying all increments. Only the undifferenced factor is translated in those terms. When the norm of the net translation is at most 1/100, `Schwartz.weight_short` in [Schwartz/Translation](BoltzmannBlowup/Schwartz/Translation.lean) costs at most a factor two. Otherwise, expanding one sufficiently large increment reduces the order in `Schwartz.Solution.differences` in [Schwartz/Difference](BoltzmannBlowup/Schwartz/Difference.lean).
`Schwartz.Solution.absorb` in [Schwartz/Equation](BoltzmannBlowup/Schwartz/Equation.lean) closes both inductions with coefficient 9000 · 6ε ≤ 5/6, independent of the orders and clipping level.

`Schwartz.Solution.jets` in [Schwartz/Jets](BoltzmannBlowup/Schwartz/Jets.lean) recovers phase derivatives from differences. `Schwartz.Rapid.derivative` interpolates along a line with a step depending on the phase radius, giving rapid decay of every phase derivative on each finite time interval.
`Schwartz.Rapid.bilinear` in [Schwartz/Collision](BoltzmannBlowup/Schwartz/Collision.lean) and `Schwartz.Solution.jet_equation` in [Schwartz/Cascade](BoltzmannBlowup/Schwartz/Cascade.lean) permit the repeated time differentiations of §2.5 across the focus.

**Effect**

*different route*.
The direct estimates on the fixed point replace compactness of the signed iterates. For the final differentiations `Schwartz.Rapid` supplies all polynomial weights in the moving phase radius. The proof does not require a joint estimate with the exact Gaussian P for every derivative of every signed iterate. The hypotheses and the numerical threshold are unchanged.

<a id="c2-9d"></a>

#### C2.9d · Multiplier and derivative at the focus (§2.9, (1.6) `eq:truncation`)

**Paper**

The velocity Gaussian is a uniform H^(sγ) multiplier for R ≥ 2. The lower barrier on ‖w‖ ≤ R, integration on 2 ≤ ‖w‖ ≤ R and the gain estimate in (2.2) give the derivative bound.

**Lean**

`phaseFourier_velocity_gaussian` in [Truncation/Fourier](BoltzmannBlowup/Truncation/Fourier.lean) uses the characteristic function of a Gaussian to write the transformed product as exp(−1/R²) times an average of translations in velocity frequency.
`gaussian_average_phase_bound` in [Truncation/Average](BoltzmannBlowup/Truncation/Average.lean) uses Jensen’s inequality and an eighteenth Gaussian moment. `IntegrablePhaseSobolev.velocity_gaussian` in [Truncation/Multiplier](BoltzmannBlowup/Truncation/Multiplier.lean) thus gives a single multiplier bound for 0 ≤ s ≤ 9 and R ≥ 2.
In [Truncation/Initial](BoltzmannBlowup/Truncation/Initial.lean), `datum_phase_norm_uniform` uses both partial Plancherel estimates, the shear and the logarithmic majorant of exponent 47/40. `truncatedDatum_phase_bound` in [Truncation/Sobolev](BoltzmannBlowup/Truncation/Sobolev.lean) gives the required initial bound.

`truncatedDatum_extra_power` in [Criterion/Truncation](BoltzmannBlowup/Criterion/Truncation.lean) bounds g_R by ε R² V^(−p−2). For each R > 0, (1.5) therefore gives a finite future moment. `IsPositiveSolution.deriv_origin_of_moment` in [Mild/FiniteMoment](BoltzmannBlowup/Mild/FiniteMoment.lean) gives the derivative at time one directly from the mild equation.
On ‖w‖ ≤ R, `truncated_solution_focus_lower` gives the lower multiple exp(−1/8−2) of ε B(U). `profile_annulus_lower` in [Criterion/Annulus](BoltzmannBlowup/Criterion/Annulus.lean) bounds the integral of ‖w‖^γ B(U) below by (π/12)(log R)^(1/10) for sufficiently large R.
`truncated_frequency_lower` in [Criterion/Consequences](BoltzmannBlowup/Criterion/Consequences.lean) gives the corresponding frequency estimate. `truncated_derivative_lower` in [Truncation/Derivative](BoltzmannBlowup/Truncation/Derivative.lean) absorbs the gain into half the lower bound for the loss.

**Effect**

*different route*.
The Fourier-side estimate applies to arbitrary measurable functions of finite weighted L² norm. The identity with pointwise multiplication in physical variables uses L¹ ∩ Hˢ, as in [A-Fourier](#a-fourier). This covers every application here. The derivative estimate uses the finite moment and continuity from the construction.

<a id="c2-9e"></a>

#### C2.9e · Passage to the limit in the mixed norms (§2.9, (1.4) `eq:sobolev`)

**Paper**

Use dominated convergence at each step of (2.5), then contraction, local L² convergence at each time and lower semicontinuity.

**Lean**

`tendsto_solutionFor` in [Truncation/Limit](BoltzmannBlowup/Truncation/Limit.lean) passes pointwise convergence through the positive iteration for data with the common bound. For loss, convergence of the inner integrals is needed only away from u = 1. The error of truncating the iteration at n is at most 2ε · 2⁻ⁿ W.
In [Truncation/LocalL2](BoltzmannBlowup/Truncation/LocalL2.lean), `envelope_sq_integrable` uses a shear in phase space. `tendsto_truncated_solution_L2` gives convergence on all of phase space at each fixed time.
In [Truncation/LocalEnergy](BoltzmannBlowup/Truncation/LocalEnergy.lean), `tendsto_spatialTransform_of_pointwise` uses the integrable spatial Gaussian at fixed velocity. `eventually_lt_extendedMixedNorm` then applies Fatou to the squared weighted transforms.
`truncated_mixed_large` in [Truncation/Local](BoltzmannBlowup/Truncation/Local.lean) chooses a time in any left neighbourhood of one from (1.4) and retains the strict lower bound for all sufficiently large R. For compact smooth cutoffs, `truncated_mixed_finite` and `truncated_complex_mixed_large_finite` in [Truncation/LocalFinite](BoltzmannBlowup/Truncation/LocalFinite.lean) use global smoothness to obtain finite-valued norms.

**Effect**

*stronger*.
The common time can depend on the target size and the neighbourhood. Lower semicontinuity also applies to bounded measurable cutoffs, in particular χ = 1 in the uncut window.

<a id="scope"></a>

## D · Not formalised

<a id="d-literature"></a>

### D-Literature · Prior work, conjectures and open questions (§§1.1–1.3, `sec:intro`)

**Paper**

The introduction discusses earlier existence, propagation, ill-posedness and blow-up results and the torus conjecture for γ > 0.
The final paragraph of Remark 3 discusses dynamic creation of a divergent moment, propagation of high velocity weights for solutions remaining Schwartz before the singularity, a possible connection to Euler implosion, and spatial singularities with bounded frequency.

**Lean**

The historical claims, results for other equations and proposed mechanisms lie outside the formalisation. The implication cited from GHS is proved for the kernels of (1.1) in [C1.2a](#c1-2a)–[C1.2c](#c1-2c). The separate necessity of creating a divergent moment and losing higher weights is proved in [E-Weights](#e-weights).
The compression, the two smallness estimates and the lack of pointwise frequency control are included in [C1.1](#c1-1) and [C1.3](#c1-3).
For the constructed solution, `IsMildFixedPoint.critical_supremum_integral` in [Data/VelocitySupremum](BoltzmannBlowup/Data/VelocitySupremum.lean) bounds the critical time integral by 2ε. `datum_supercritical_supremum` proves that the initial norm with weight V^(p+η) is infinite for every η > 0.
See the [Remark 3](CORRESPONDENCE.md#schwartz-data) and [§1.3](CORRESPONDENCE.md#comparison-with-previous-results) tables.

**Effect**

*not formalised*.
The proof uses no conjecture or external PDE theorem as an assumption.

<a id="additional"></a>

## E · Additional results in Lean

<a id="e-invariant"></a>

### E-Invariant · General transported tests (§2.3, `eq:boltzmann`, (1.1))

**Paper**

The argument uses Pᵤ and the usual mass, momentum and energy tests.

**Lean**

`TransportInvariant` in [Conservation/Line](BoltzmannBlowup/Conservation/Line.lean) packages nonnegative Borel tests constant on free lines whose pair sum is invariant in each collision.
`IsMildFixedPoint.conserve_invariant` in [Conservation/Law](BoltzmannBlowup/Conservation/Law.lean) applies to all such tests bounded initially by a constant times P₀.
`IsMildFixedPoint.conserve_velocity` in [Conservation/Velocity](BoltzmannBlowup/Conservation/Velocity.lean) covers signed velocity tests of at most quadratic growth by adding a suitable multiple of V².

**Effect**

*stronger*.
The conserved moving moment and every signed momentum identity follow from the general statements.

<a id="e-focus"></a>

### E-Focus · Two consequences at time one (§2.6, `eq:sing`, (1.3))

**Paper**

The limits in (1.3) refer to times strictly before one.

**Lean**

`focused_nonintegrable_at_focus` in [ChallengeStatement/Nonvacuity](BoltzmannBlowup/ChallengeStatement/Nonvacuity.lean) rules out a finite weighted velocity integral on the focusing slice.
The theorem `no_C1_trace` in [Singularity/Origin](BoltzmannBlowup/Singularity/Origin.lean) rules out a continuously differentiable function on ℝ that coincides with the origin trace on any left neighbourhood of one.

**Effect**

*stronger*.
The time derivative limit also obstructs any such continuation of the trace.

<a id="e-tests"></a>

### E-Tests · Scalar criteria for two endpoint kernels (§2.8, `eq:difference`, (2.10))

**Paper**

The proof uses differences at two times and an estimate over a ball of velocities.

**Lean**

`hard_spatial_unbounded` and `constant_spatial_unbounded` in [Spatial/Limit](BoltzmannBlowup/Spatial/Limit.lean) isolate conditional one-dimensional consequences of the signs and size of differences.
Both mixed-norm arguments use `integrated_stencil_estimate` in [Sobolev/Blowup](BoltzmannBlowup/Sobolev/Blowup.lean).
The upper-limit argument starts with `IsMildFixedPoint.log_difference` and the amplitude-uniform two-time lower bound uses `quantitative_difference`, both in [Spatial/Solution](BoltzmannBlowup/Spatial/Solution.lean).

**Effect**

*choice*.
These auxiliary criteria have their own hypotheses.
Neither is used as an assumption of the PDE result.

<a id="e-witnesses"></a>

### E-Witnesses · Non-vacuity and endpoints (§1.2, `theo:main`, `rem:sobolev`)

**Paper**

The assertions quantify over cutoff functions, orders and competing solutions.

**Lean**

In [ChallengeStatement/Nonvacuity](BoltzmannBlowup/ChallengeStatement/Nonvacuity.lean), `exists_smooth_cutoff` and `exists_smooth_complex_cutoff` construct cutoffs from bumps.
Theorems `focused_mild_competitor` and `mild_competitor_finite_collision` exhibit a competitor and establish finiteness of both integrals on almost every line for almost every time.
The theorem `initial_datum_energy_integrable` proves convergence of the integral in the smallness assertion.
Theorem `challenge_endpoint_values` evaluates the orders and thresholds at the special exponents.

**Effect**

*choice*.
These checks make the domains of the quantified claims explicit.

<a id="e-weights"></a>

### E-Weights · Higher velocity weights and dynamic moment growth (Remark 3, `rem:schwartz`)

**Paper**

Producing (1.3) from Schwartz data would require the creation of a divergent moment. The constructed solution has small critical time integral but infinite initial supremum at each higher weight.

**Lean**

In [Schwartz/Obstruction](BoltzmannBlowup/Schwartz/Obstruction.lean), `velocityPeak_eq_velocitySup` identifies the pointwise and essential suprema for continuous phase slices. `focused_weight_obstruction` proves both the real and extended time integral bounds and the higher-weight obstruction for (1.2).
For any candidate with Schwartz initial data and pre-focus nonnegativity at x = 0, `schwartz_moment_growth` proves that the first limit of (1.3) forces the instantaneous moment ∫ V^γ supₓ f(t,x,v) dv to tend to infinity from a finite initial value.
`schwartz_velocitySup_lt_top` gives initial finiteness for each real exponent. On continuous phase slices, `frequency_le_of_velocitySup` bounds the frequency by a multiple of the integral of V^(−3−η) for η > 0. Hence `velocitySup_tendsto_of_frequency` and `schwartz_weight_growth` imply divergence of each weighted supremum with exponent p + η.
For the actual solutions in the Schwartz class of Remark 3, `schwartz_velocity_propagation` bounds all polynomial velocity weights uniformly in time by the estimates of [C2.9c](#c2-9c).

**Effect**

*stronger*.
The two necessary growth statements need no evolution equation. The propagation result for the constructed solutions is independent of the continuation criterion in [C1.2a](#c1-2a).

<a id="e-examples"></a>

### E-Examples · Realising the logarithmic criterion (Remark 3, `rem:schwartz`)

**Paper**

For admissible data with maximum at −v comparable to V⁻ᵖ L(V)^(−λ), the frequency diverges precisely for λ ≤ 1. Narrowing the Gaussian saves energy without changing the moment.

**Lean**

In [Criterion/Examples](BoltzmannBlowup/Criterion/Examples.lean), `logTailDatum` multiplies ε V⁻ᵖ L(V)^(−λ) by exp(−‖x+v‖²). `exists_admissible_logTail_iff` proves that the indicated class is nonempty exactly for λ ≥ 9/10. Indeed for λ < 9/10 even the lower comparison eventually exceeds the allowed envelope at −v.
`logTailDatum_criterion` realises the threshold at λ = 1. In this positive family the value at the focus is strictly positive, so the uniform gain bound and the equation on the stationary characteristic give `logTailDatum_breakdown_iff` for the two limits in (1.3) together. `logTailDatum_origin_limits` gives both finite limits for λ > 1.
At λ = 9/10, `narrowing_spaceSup` and `narrowing_supMoment` identify the spatial supremum of the broader Gaussian with that of (1.2) and show that the initial moment in (1.5) is infinite for each datum. `narrowing_energy` compares the infinite kinetic energy of the broader Gaussian with the finite energy of (1.2) at every positive amplitude.

**Effect**

*stronger*.
The range of admissible exponents and the divergence threshold are separate assertions. Examples attain both endpoints.
