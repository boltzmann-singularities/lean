# Formalisation choices and deviations

This record compares the Lean development with the supplied revision of 16 December 2026. It separates the conclusions of Theorem 1 from the estimates used to prove them. All the conclusions occur together for one representative in [Solution.lean](Solution.lean). The historical discussion and questions left open in the manuscript are listed in part D.

## How to read an entry

The identifier in each heading is stable. **Paper** gives the claim or convention at issue. **Lean** links the relevant declarations to their source. **Effect** distinguishes extra conclusions, alternative formulations, alternative arguments and modelling choices. A claim without a separate entry uses the conventions of part A. See [CORRESPONDENCE.md](CORRESPONDENCE.md) for lookup by section and equation.

<a id="part-a"></a>
## A · Standing conventions

<a id="a1"></a>
### A1 · Coordinates and parameters (§1, `eq:datum`)

**Paper** Position and velocity belong to Euclidean three-space. The symbols ε and d denote the amplitude and a mesh exponent.

**Lean** [`Vel`](BoltzmannSoft/Conventions.lean) is Euclidean space indexed by `Fin 3`. Phase space is its product with itself. [`Kernel`](BoltzmannSoft/Conventions.lean) packages the exponent, a horizon and an angular density. [`datum`](BoltzmannSoft/Conventions.lean) uses `d` for ε. The mesh exponent is usually `b` in [`IsMildFixedPoint.forward_difference_bound`](BoltzmannSoft/Spatial/Forward.lean). The direction indexed by zero corresponds to the first coordinate of the manuscript.

**Effect** *choice*. Euclidean lengths within each factor enter the weights, and the product carries its product Lebesgue measure.

<a id="a2"></a>
### A2 · Singular integrands (§1.1, `eq:be`)

**Paper** The relative direction is undefined for v = w and the radial kernel has a singularity there. Time one is omitted in the time integrals.

**Lean** [`speed`](BoltzmannSoft/Conventions.lean) and [`angularWeight`](BoltzmannSoft/Collision/Operator.lean) use real powers and inversion with Lean’s total conventions. The diagonal is null in the partner variable. [`MildCharacteristic`](BoltzmannSoft/Comparison/Data.lean) records absolute convergence of velocity integrals at almost every time and separate time integrability of gain and full loss. [`GasBall.gain_integrable`](BoltzmannSoft/Mild/Profiles.lean) and [`GasBall.loss_integrable`](BoltzmannSoft/Mild/Profiles.lean) give absolute convergence away from time one. The extended-integral version is in B5.

**Effect** *different form*. Changing an integrand on these null sets preserves the integral. Divergence at the focus is recorded by a one-sided limit or by failure of integrability, never by the default value of a divergent real integral.

<a id="a3"></a>
### A3 · Bounds and asymptotics (§1.2)

**Paper** Implicit constants are uniform in the angular kernel unless indicated otherwise.

**Lean** [`lineBound`](BoltzmannSoft/Characteristics/Constants.lean), [`SmallData.threshold`](BoltzmannSoft/Mild/SmallData.lean) and [`mapFactor`](BoltzmannSoft/Mild/Map.lean) exhibit the dependence needed for the contraction. [`gain_small_uniform`](BoltzmannSoft/Angular/Gain.lean) quantifies over the gas and its radius after fixing the angular kernel and the error tolerance. Eventual bounds in a one-sided neighbourhood express small-parameter estimates.

**Effect** *different form*. The smallness threshold is uniform in the angular kernel. The time at which the little-o gain estimate becomes effective may depend on that kernel.

<a id="a4"></a>
### A4 · Fourier norms (§1.2, `eq:sob`)

**Paper** Phase regularity uses the inhomogeneous Sobolev space on six-dimensional phase space. The localised norm transforms only the position variables.

**Lean** [`phaseFourier_eq_fourier`](BoltzmannSoft/Phase/Euclidean.lean) identifies the iterated transform with the transform in Euclidean phase space. [`phase_energy_iff`](BoltzmannSoft/Phase/Euclidean.lean) relates the weights and [`phaseContinuousOn_iff_continuous`](BoltzmannSoft/Phase/Interpretation.lean) gives strong continuity in weighted Fourier coordinates. [`complexSpatialEnergy`](BoltzmannSoft/Sobolev/ComplexNorm.lean) uses the spatial frequency and leaves velocity unchanged. The convention for the exponential is Mathlib’s −2πi.

**Effect** *different form*. Equivalent inhomogeneous norms have the same membership, continuity and divergence properties. Finite mass supplies the integrability used for the classical Fourier transform.

<a id="a5"></a>
### A5 · Slabs and representatives (§1.2, `theo:main`)

**Paper** The solution lives on its stated time interval and satisfies the integrated equation along almost every free characteristic.

**Lean** [`Gas`](BoltzmannSoft/Conventions.lean) is a total function. [`positiveMap`](BoltzmannSoft/Mild/Map.lean) assigns zero outside the construction interval. [`solutionTimes`](BoltzmannSoft/Conservation/Interval.lean) specifies where the solution assertions apply. The finite construction can use a longer interval than the one requested, as explained in B1.

**Effect** *choice*. All assertions about solutions are restricted to their declared domain. No continuity across the artificial extension past a finite endpoint is used.

## B · Theorem 1, clause by clause

<a id="b1"></a>
### B1 · Horizon and amplitude (`theo:main`)

**Paper** Any finite T > 1 is allowed. For γ > −2 one may choose T = ∞. A computable positive ε₀ depends only on γ and T.

**Lean** [`parameters`](BoltzmannSoft/Main.lean) uses max(2,T), which supplies a common interval around the focus. [`amplitudeThreshold`](BoltzmannSoft/Main.lean) fixes ε₀ = 1/(16C) for the explicit line constant C. [`amplitudeThreshold_global`](BoltzmannSoft/MainTheorem.lean) proves independence of T when γ > −2. [`globalFocusingStatement_holds`](BoltzmannSoft/MainTheorem.lean) supplies one witness on the entire half-line. [`IsMildFixedPoint.solutionOn`](BoltzmannSoft/ChallengeStatement/Main.lean) restricts finite statements to exactly the requested horizon.

**Effect** *different form*. The choice of ε₀ is sufficient. Optimality is left open.

<a id="b2"></a>
### B2 · The datum (1.2), `eq:datum`

**Paper** The datum is strictly positive and real analytic. Its critical Sobolev membership follows also from the solution statement at time zero.

**Lean** [`initialRegularity_holds`](BoltzmannSoft/MainTheorem.lean) includes positivity, analyticity on a neighbourhood of every point and critical membership. [`datum_phase_sobolev_iff`](BoltzmannSoft/Data/SharpSobolev.lean) proves necessity of the same upper threshold.

**Effect** *stronger*. Both directions of the phase regularity criterion are available independently of the evolution statement.

<a id="b3"></a>
### B3 · One positive continuous mild solution (`theo:main`)

**Paper** The nonnegative solution is interpreted along almost every free line, with an upper bound of 2ε B(V).

**Lean** [`focused`](BoltzmannSoft/Mild/General.lean) is a specified Picard limit. [`focused_solution`](BoltzmannSoft/MainTheorem.lean) gives all clauses for this representative, [`IsMildFixedPoint.bounds_global`](BoltzmannSoft/Mild/Map.lean) gives a positive lower bound and the sharper upper estimate by 2εW, and [`IsMildFixedPoint.characteristic_global`](BoltzmannSoft/Mild/Characteristic.lean) gives the integrated equation on every line.

**Effect** *stronger*. A single jointly continuous representative obeys pointwise bounds and the integrated equation through the focus.

<a id="b4"></a>
### B4 · Invariants and absolute entropy (`theo:main`)

**Paper** The mild solution preserves mass, momentum and energy. It has finite spatial second moment and absolute entropy at each finite time.

**Lean** [`Conserved`](BoltzmannSoft/Conservation/Transport.lean) uses the constant, each coordinate and squared speed as weights. [`Conserved.vector_momentum`](BoltzmannSoft/Conservation/Vector.lean) assembles the vector integral. [`IsMildFixedPoint.integrals_global`](BoltzmannSoft/Conservation/Continuation.lean) includes absolute integrability of f log f.

**Effect** *different form*. Finiteness is expressed by Bochner integrability, which includes absolute integrability.

<a id="b5"></a>
### B5 · Uniqueness across time one (`theo:main`, §2.3)

**Paper** The comparison class comprises nonnegative mass-preserving mild solutions. Gain and loss are locally integrable along almost every characteristic.

**Lean** [`MassMildOn`](BoltzmannSoft/Comparison/Data.lean) requires nonnegativity almost everywhere on each time slice and conservation of mass. The restriction to any closed finite slab is part of the statement. [`ExtendedMassMildOn`](BoltzmannSoft/Comparison/ExtendedData.lean) uses nonnegative extended integrals with zero times infinity equal to zero. [`extendedMassMildOn_iff`](BoltzmannSoft/Comparison/ExtendedEquivalence.lean) and [`mildCompetitor_iff_extended`](BoltzmannSoft/ChallengeStatement/Main.lean) prove equivalence to the ordinary formulation under finite mass. [`IsMildFixedPoint.unique_on_lines`](BoltzmannSoft/Comparison/Unique.lean), [`IsMildFixedPoint.unique`](BoltzmannSoft/Comparison/Unique.lean) and [`IsMildFixedPoint.unique_spacetime`](BoltzmannSoft/Comparison/Unique.lean) give equality on almost every entire line, on each time slice almost everywhere and in spacetime.

**Effect** *stronger*. The competitor needs neither an energy bound nor an imposed joint Borel representative. The vanishing of the loss product where the density is zero is respected.

<a id="b6"></a>
### B6 · Before focusing (`theo:main`, `eq:be`)

**Paper** The solution is smooth on [0,1) × ℝ⁶ and continuous there in time with values in the critical Sobolev space.

**Lean** [`Regular.regular_solution`](BoltzmannSoft/Regularity/Solution.lean) uses differentiability within the half-open interval. [`IsMildFixedPoint.pdeWithin`](BoltzmannSoft/Mild/Classical.lean) gives the gradient equation with a right derivative at zero, and [`IsMildFixedPoint.pde`](BoltzmannSoft/Mild/Classical.lean) covers interior times. [`IsMildFixedPoint.sobolev_before`](BoltzmannSoft/Phase/Before.lean) uses the distance in A4.

**Effect** *different form*. At zero all derivatives are taken from within the interval. There is no assumption on a continuation to negative times.

<a id="b7"></a>
### B7 · Origin and density (1.3), `eq:loss`

**Paper** The frequency and time derivative tend to +∞ and −∞ respectively. The density also diverges.

**Lean** [`IsMildFixedPoint.breakdown`](BoltzmannSoft/Singularity/Solution.lean) is the pair of left limits, [`IsMildFixedPoint.origin_trace_asymptotic`](BoltzmannSoft/Singularity/Solution.lean) is the leading asymptotic, and [`IsMildFixedPoint.density_diverges`](BoltzmannSoft/Singularity/Solution.lean) and [`IsMildFixedPoint.nonintegrable_at_focus`](BoltzmannSoft/Singularity/Solution.lean) treat the density.

**Effect** *stronger*. The velocity integrals at the focus itself also have a nonintegrability conclusion. The formula for the derivative uses the actual positive value of f at the focus.

<a id="b8"></a>
### B8 · Spatial derivative and localisation (1.4), `eq:sob`

**Paper** The mth first-coordinate derivative at zero velocity is unbounded in every neighbourhood of time one and position zero. Each admissible cutoff has the stated local mixed-norm limsup.

**Lean** [`IsMildFixedPoint.spatial_breakdown`](BoltzmannSoft/Spatial/Solution.lean) evaluates the mth Fréchet derivative on m copies of the first unit vector. [`iteratedDeriv_firstAxisTrace`](BoltzmannSoft/Spatial/MVT.lean) identifies the partial derivative. [`IsMildFixedPoint.sobolev_breakdown`](BoltzmannSoft/Spatial/Solution.lean) allows complex cutoffs. [`SpatialSobolevBreakdown.integrable`](BoltzmannSoft/Sobolev/Limits.lean) and [`SpatialSobolevBreakdown.limsup_eq_top`](BoltzmannSoft/Sobolev/Limits.lean) provide both pre-focus finiteness and the literal infinite one-sided limsup.

**Effect** *different form*. Position localisation and velocity integration remain as in (1.4). The assertion gives a limsup, without claiming that the norm tends to infinity along every approach.

<a id="b9"></a>
### B9 · The standalone Challenge (`theo:main`)

**Paper** The angular density is measurable and nonnegative, with integral two on the cosine interval.

**Lean** [Challenge.lean](Challenge.lean) spells out Theorem 1 with Mathlib definitions. It uses a real-valued function nonnegative almost everywhere on [−1,1] with integral two there. A nonzero real integral implies integrability. [`angular_representative`](BoltzmannSoft/ChallengeStatement/Lebesgue.lean) selects a Borel version, and [`solutionOn_angular_congr`](BoltzmannSoft/ChallengeStatement/Lebesgue.lean) transfers the entire statement including competitors to the original law. [`BoltzmannSoftChallenge.finite_time_focusing`](Solution.lean) proves the exercise via [`challenge_statement_ae`](BoltzmannSoft/ChallengeStatement/Lebesgue.lean).

**Effect** *stronger*. Values on null sets and outside the physical cosine interval are unrestricted. The exercise has one intentional `sorry`. Its definitions are repeated in the library and its proof is checked separately without importing the exercise.

## C · Statements and arguments by section

<a id="c1-1"></a>
### C1.1 · Angular symmetrisation (§1.1, `eq:be`)

**Paper** Replacing b by its even part leaves the equation unchanged.

**Lean** [`rawGain_eq_gain`](BoltzmannSoft/Collision/Symmetrisation.lean) and [`rawGainTerm_integrable_iff`](BoltzmannSoft/Collision/Symmetrisation.lean) exchange the outgoing directions σ and −σ. The product of the two post-collisional values is invariant. The argument also recovers integrability in the reverse direction by a bounded ratio on the nonzero set.

**Effect** *stronger*. The test density can be signed. No separate measurability assumption is imposed on the velocity slice.

<a id="c1-2"></a>
### C1.2 · Initial regularity (§1.2, `rem:data`)

**Paper** The Gaussian scaling gives mixed-norm divergence beyond the specified order. The derivative obstruction uses a cited interpolation inequality.

**Lean** [`datum_spatial_sobolev_iff`](BoltzmannSoft/Data/SharpSobolev.lean) proves the exact threshold for all real orders, and [`datum_phase_sobolev_iff`](BoltzmannSoft/Data/SharpSobolev.lean) gives its phase counterpart. [`Initial.weighted_gagliardo_nirenberg`](BoltzmannSoft/Data/GagliardoNirenberg.lean) is proved from spatial averaging with a radius chosen to balance the mass and derivative contributions. [`Initial.free_frequency_bounded`](BoltzmannSoft/Data/Intrinsic.lean) applies the resulting integrability to free transport, splitting at the pointwise threshold |v|⁻ᵃᵏ instead of invoking Hölder.

**Effect** *stronger* for regularity and *different route* for the interpolation inequality. No cited analytic estimate is added as an axiom.

<a id="c1-3"></a>
### C1.3 · Comparing normalisations (§1.3)

**Paper** Switching to impact directions gives a factor proportional to the absolute cosine.

**Lean** [`impact_direction_law`](BoltzmannSoft/Collision/ImpactLaw.lean) and [`impactGain_eq_rawGain`](BoltzmannSoft/Collision/Impact.lean) give the change of variables with probability measures. [`impactAngularWeight_ae_le`](BoltzmannSoft/Collision/ImpactKernel.lean) and [`csz_mixed_small`](BoltzmannSoft/Data/Previous.lean) provide the angular bound and the smallness estimate used for the comparison.

**Effect** *different form*. The change of law is an integral identity. Its normalising constant is fixed by the two probability measures.

<a id="c2-1"></a>
### C2.1 · Characteristic estimates (§2.1, `eq:line`, `eq:shell`, `eq:shift`)

**Paper** The line bound follows by splitting at relative speed one, averaging on dyadic shells and summing. The gain estimate conditions on the scattering cosine.

**Lean** [`LineEstimate.shell_shift`](BoltzmannSoft/Characteristics/ShellShift.lean), [`LineEstimate.shell_estimate`](BoltzmannSoft/Characteristics/Shell.lean) and [`LineEstimate.dyadic_profile_bound`](BoltzmannSoft/Characteristics/Supplements.lean) prove the shell inequalities and summation. [`lintegral_conditional_shift`](BoltzmannSoft/Angular/Conditional.lean) expresses the conditional law as an equality for nonnegative tests. The construction uses [`LineEstimate.radial_integral`](BoltzmannSoft/Characteristics/Radial.lean) and [`LineEstimate.shift_integral`](BoltzmannSoft/Characteristics/Shift.lean) to integrate in the radius directly. [`envelope_line_integral_on`](BoltzmannSoft/Characteristics/Envelope.lean) combines the bounds. The global proof uses the full inverse-speed gain when p > 1.

**Effect** *different route*. The direct calculation supplies an explicit line constant. The shell proof and the radial argument use the same angular normalisation and are available separately.

<a id="c2-2"></a>
### C2.2 · Fixed point and moments (§2.2, `eq:map`–`eq:sup`)

**Paper** Contract the positive map in the weighted supremum norm, use logarithmic domination for continuity, and pass the supremum-moment bound to the limit by Fatou.

**Lean** [`positiveMap_norm`](BoltzmannSoft/Mild/Norm.lean) and [`positiveMap_lipschitz`](BoltzmannSoft/Mild/Norm.lean) bound the image by ε + 4Cε² and the Lipschitz factor by 5Cε + 4C²ε². [`weighted_iteration`](BoltzmannSoft/Mild/WeightedIteration.lean) constructs the limit of a geometric Cauchy sequence. [`loss_uniform_majorant`](BoltzmannSoft/Mild/Time.lean) gives a time majorant by rearrangement, and [`loss_gain_envelope_tail`](BoltzmannSoft/Angular/Envelope.lean) gives the explicit logarithmic bound separately. [`IsMildFixedPoint.picard_gain_limit`](BoltzmannSoft/Conservation/Limit.lean) proves convergence of the integrated undamped gain on every characteristic. [`IsMildFixedPoint.gain_moment`](BoltzmannSoft/Conservation/Limit.lean) applies Fatou’s lemma to its weighted moment. That gain and the initial datum majorise the solution on every line. [`picard_supremum_recurrence`](BoltzmannSoft/Conservation/Supremum.lean) and [`IsMildFixedPoint.supremum_moment`](BoltzmannSoft/Conservation/Supremum.lean) give the stated supremum bounds.

The entropy proof uses [`entropy_lower`](BoltzmannSoft/Data/Entropy.lean) with a Gaussian remainder. [`entropy_gaussian_bound`](BoltzmannSoft/Data/EntropySharp.lean) proves the manuscript’s precise estimate with the extra factor exp(−1), and [`entropy_remainder_iff`](BoltzmannSoft/Data/EntropySharp.lean) shows this scalar remainder is optimal.

**Effect** *different route*. The pointwise fixed point avoids choices of equivalence-class representatives. Both the actual supremum estimate and the integrated majorant used later are proved.

<a id="c2-3"></a>
### C2.3 · Nonnegative comparison (§2.3)

**Paper** Apply the log bound to the rearranged frequency. Expand the gain at the common part min(f,g), estimate the positive part and integrate.

**Lean** [`loss_envelope_rearrangement`](BoltzmannSoft/Angular/Rearrangement.lean) and (2.1) give [`Comparison.exists_frequencyBound`](BoltzmannSoft/Comparison/Unique.lean). [`GasBall.frequency_norm_measurable`](BoltzmannSoft/Comparison/FrequencyNorm.lean) uses the phase volume of superlevel sets to prove measurability of the essential supremum. [`GasBall.lintegral_frequency_norm_lt_top`](BoltzmannSoft/Comparison/FrequencyNorm.lean) and [`GasBall.frequency_norm_integrableOn`](BoltzmannSoft/Comparison/FrequencyNorm.lean) prove the time integral is finite in the extended and real formulations. [`MassMildOn.representative`](BoltzmannSoft/Comparison/Representative.lean) reconstructs a Borel version from continuous characteristic traces. [`Comparison.positive_rhs_le`](BoltzmannSoft/Comparison/Pointwise.lean) keeps the gain difference intact. [`Comparison.majorant_cancellation`](BoltzmannSoft/Comparison/Integral.lean) simplifies its integral. [`Comparison.positiveMass_comparison`](BoltzmannSoft/Comparison/Integral.lean) and [`comparison_gronwall_integrable`](BoltzmannSoft/Comparison/Calculus.lean) implement the final argument.

**Effect** *different route*. The same mass cancellation controls uniqueness, without expanding separate mixed gain terms for the competitor.

<a id="c2-4"></a>
### C2.4 · Regularity and the endpoint Sobolev estimate (§2.4, `eq:product`)

**Paper** Signed iterates have uniform phase derivative estimates. Compactness passes them to the solution. Dyadic velocity localisation, integration by parts and interpolation yield continuity in the critical norm.

**Lean** [`Regular.paper_product_uniform`](BoltzmannSoft/Regularity/ExactProduct.lean) proves the exact product estimate. [`Regular.signedMaximum_recurrence`](BoltzmannSoft/Signed/Recurrence.lean) controls the iterates, and [`Regular.signed_physical_derivatives_converge`](BoltzmannSoft/Signed/Physical.lean) gives convergence of their derivatives on compact subsets. [`Regular.signed_physical_time_equicontinuous`](BoltzmannSoft/Signed/Physical.lean) then derives time equicontinuity from compactness of the convergent sequence with its limit. The main smoothness proof starts from differences of the fixed solution, obtains derivatives in moving coordinates and differentiates its time equation. [`Regular.joint_derivative_gaussian`](BoltzmannSoft/Regularity/Joint.lean) records the physical mixed bounds.

For the endpoint, [`PhaseDifference.dyadic_sobolev`](BoltzmannSoft/Phase/Dyadic.lean) estimates Fourier shells by fifth differences. [`PhaseDifference.paired_energy`](BoltzmannSoft/Phase/Pairing.lean) redistributes the two factors in the squared norm, giving an undifferentiated density and a tenth difference. The weighted derivative estimate and [`PhaseDifference.critical_weight`](BoltzmannSoft/Phase/Summation.lean) reduce the sum to an integrable second moment. [`phase_sobolev_slab`](BoltzmannSoft/Phase/Continuity.lean) passes to the limit on compact time intervals.

A second proof, [`IsMildFixedPoint.sobolev_before_velocity`](BoltzmannSoft/Phase/VelocityConvergence.lean), follows the velocity partition. [`VelocityPartition.field_integer_pairing_uniform`](BoltzmannSoft/Phase/UniformSobolev.lean) uses the operator 1 − (2π)⁻²Δ dictated by A4. [`VelocityPartition.field_fractional_uniform`](BoltzmannSoft/Phase/UniformSobolev.lean) normalises frequencies by D² and bounds an intermediate power by the sum of its adjacent integer powers. [`PhaseDifference.sobolev_overlap`](BoltzmannSoft/Phase/Overlap.lean) uses the six evaluation points of a fifth difference, then [`VelocityPartition.partial_uniform`](BoltzmannSoft/Phase/VelocityConvergence.lean) takes the uniform limit over finite subsets. The estimate constants are uniform over the admissible angular laws and amplitudes.

**Effect** *different route*. The headline proof uses no subsequence extraction or appeal to an external fractional Sobolev localisation theorem.

<a id="c2-5"></a>
### C2.5 · Angular gain and moving profile (§2.5, `eq:gain`–`eq:profile`)

**Paper** The two exceptional caps have vanishing angular mass. Replace the nonlinear solution by free transport, remove the inner and outer radii, then rescale on the remaining annulus.

**Lean** [`Kernel.shrinking_caps`](BoltzmannSoft/Singularity/CapMass.lean) proves the cap limit. [`AngularGain.mean_tendsto_zero`](BoltzmannSoft/Angular/Caps.lean) uses a varying majorant to obtain [`gain_small_uniform`](BoltzmannSoft/Angular/Gain.lean) for all positions. [`gain_bounded_uniform`](BoltzmannSoft/Characteristics/BoundedGain.lean) handles an essential angular bound even at time one. [`IsMildFixedPoint.loss_approximation`](BoltzmannSoft/Profile/Replacement.lean) and [`IsMildFixedPoint.annular_loss_estimate`](BoltzmannSoft/Profile/Annulus.lean) give the replacement estimates. [`ProfileError.annular_polar`](BoltzmannSoft/Profile/AnnularPolar.lean) and [`ProfileError.annular_profile`](BoltzmannSoft/Profile/AnnularPolar.lean) verify the logarithmic substitution and the limit on the annulus by dominated convergence with the integrable majorant `z^(-q)`. [`IsMildFixedPoint.uniform_frequency_profile_annulus`](BoltzmannSoft/Profile/AnnularPolar.lean) combines them with the replacement bounds to prove (2.10). [`IsMildFixedPoint.uniform_frequency_profile`](BoltzmannSoft/Profile/Solution.lean) controls the nonlinear rays directly by dominated convergence, with an integrable bound for the large rescaled radii.

**Effect** *different route* for the profile and *stronger* for the gain domain. The coefficient of (2.10) and the strict restrictions on the mesh are unchanged.

<a id="c2-6"></a>
### C2.6 · Local Sobolev loss (§2.6, `eq:diff`, `eq:sob`)

**Paper** Bound the difference in terms of an inhomogeneous norm and integrate its square over a fixed velocity ball.

**Lean** [`spatial_difference_fourier_bound`](BoltzmannSoft/Sobolev/Fourier.lean) is applied to smooth compactly supported slices. [`integrated_stencil_estimate`](BoltzmannSoft/Sobolev/Blowup.lean) controls a sum of two endpoint energies. [`complex_sobolev_blowup`](BoltzmannSoft/Sobolev/Complex.lean) gives the result for complex cutoffs. [`ComplexMixedBlowup.limsup_eq_top`](BoltzmannSoft/Sobolev/Limits.lean) converts arbitrarily large values near one into the extended-real upper limit.

**Effect** *different form*. The proof uses the larger endpoint separately at each velocity. It does not require one common time to realise the pointwise maximum for every velocity.

<a id="c2-7"></a>
### C2.7 · Large times (Remark 3)

**Paper** A finite essential supremum of the integrated frequency implies a uniform transported lower bound. For γ ≤ −2 this forces the integrated frequency to diverge on a positive-measure family of rays.

**Lean** [`ExtendedGlobalNonnegativeMild.transported_lower`](BoltzmannSoft/Conservation/ExtendedObstruction.lean) gives the lower bound on almost every entire ray by countable exhaustion. [`extended_large_time_obstruction`](BoltzmannSoft/Conservation/ExtendedObstruction.lean) proves that the essential supremum is infinite in the extended nonnegative reals. [`large_time_obstruction`](BoltzmannSoft/Conservation/Obstruction.lean) gives the ordinary version.

**Effect** *different form*. The conclusion concerns this specific integrated-frequency estimate. Global existence for these exponents remains open in the manuscript.

<a id="c2-8"></a>
### C2.8 · Lower dimensions (Remark 4)

**Paper** The pointwise limits hold in two dimensions with the adjusted exponents and circle law. The global line estimate requires p > 1. In one dimension the collision operator vanishes.

**Lean** [`Plane.planarFocusingStatement_ae`](BoltzmannSoft/Plane/Raw.lean) takes unit angular mass at one fixed axis. [`Plane.angular_representative`](BoltzmannSoft/Plane/Angular/Representative.lean) transfers this to a Borel circle law and [`Plane.shrinking_arcs_uniform`](BoltzmannSoft/Plane/Singularity/ArcMass.lean) controls the exceptional arcs. [`Plane.IsMildFixedPoint.central_frequency_limit`](BoltzmannSoft/Plane/Singularity/Solution.lean) uses the area 2π. [`Plane.envelope_line_estimate_Ici_iff`](BoltzmannSoft/Plane/Conservation/LineThreshold.lean) gives the sharp threshold. [`OneDimensional.collision_eq_zero`](BoltzmannSoft/Singularity/OneDimensional.lean) integrates the combined identically zero collision term, using [`OneDimensional.elastic_permutation`](BoltzmannSoft/Singularity/OneDimensional.lean).

**Effect** *stronger* for the planar solution, which has a conservative mild continuation with moment bounds, and *different form* for the one-dimensional cancellation. No planar counterpart of the full three-dimensional Sobolev statement is asserted.

## D · Not formalised

<a id="d1"></a>
### D1 · Historical claims, citations and open questions (§§1.1, 1.3 and closing remarks)

**Paper** The introduction situates this construction among earlier results. It asks about rapidly decreasing data and notes a limitation of the global continuation argument.

**Lean** The explicit Gaussian comparison, weighted-norm comparisons and change of scattering convention are proved. Theorems of the cited papers, bibliographic attribution, claims of priority and the open questions are outside the scope of this project. See the [correspondence tables](CORRESPONDENCE.md) for the precise boundary.

**Effect** *not formalised*. No claim is made to settle the remaining questions or to verify the cited literature.

## E · Additional results

<a id="e1"></a>
### E1 · Rational certificates (`theo:main`)

**Paper** The amplitude threshold is computable from the estimates.

**Lean** [`SmallData.safeAmplitude`](BoltzmannSoft/Characteristics/Threshold.lean) implements a conservative bound with field operations, minima and maxima. [`rational_focusing`](BoltzmannSoft/Examples.lean) verifies it for rational input data. [`Examples.global_minus_one`](BoltzmannSoft/Examples.lean), [`Examples.boundary_minus_two`](BoltzmannSoft/Examples.lean) and [`Examples.finite_minus_five_halves`](BoltzmannSoft/Examples.lean) give exact examples.

**Effect** *stronger*. A sufficient positive rational amplitude can be evaluated without numerically approximating the analytic line constant.

<a id="e2"></a>
### E2 · Further forms of the conclusions (§§2.1–2.3)

**Paper** The characteristic bound permits a global construction for γ > −2. The uniqueness claim is almost everywhere among mass-preserving mild solutions.

**Lean** [`envelope_line_estimate_Ici_iff`](BoltzmannSoft/Conservation/LineThreshold.lean) proves a necessary and sufficient condition for the global envelope estimate. [`existsUnique_mildFixedPoint`](BoltzmannSoft/Mild/Norm.lean) proves pointwise uniqueness in the construction ball. [`IsMildFixedPoint.unique_future_on_lines`](BoltzmannSoft/Comparison/Unique.lean) upgrades agreement on finite slabs to agreement on almost every entire future characteristic in the global range.

**Effect** *stronger*. Each extra conclusion specifies its own solution class or estimate.

<a id="e3"></a>
### E3 · Left derivative at the focusing time (§2.5)

**Paper** In (1.3) the time derivatives at the origin tend to −∞ as time increases to one.

**Lean** [`IsMildFixedPoint.left_slope_atBot`](BoltzmannSoft/Singularity/LeftSlope.lean) applies the mean value theorem to the continuous trace on [t, 1]. Its difference quotient equals a derivative at an intermediate time. [`IsMildFixedPoint.not_left_differentiable`](BoltzmannSoft/Singularity/LeftSlope.lean) rules out a finite left derivative at time one.

**Effect** *stronger*. The additional conclusion concerns the trace at the endpoint itself.
