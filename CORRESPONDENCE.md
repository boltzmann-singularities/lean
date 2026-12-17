# From the manuscript to Lean

This map refers to the 16 December 2026 revision of *Kinetic focusing for the Boltzmann equation with cutoff soft potentials*. The printed numbers and LaTeX labels identify the source. The last two remarks have no LaTeX labels. The declarations below are in `BoltzmannSoft` unless qualified by `BoltzmannSoftChallenge`. The `Plane` namespace uses the circle and planar Lebesgue measure.

## Conventions

- `proved` means the claim is proved up to [standing conventions](DEVIATIONS.md#part-a).
- `proved*` identifies an additional change of formulation or proof, linked in the final column. `definition` gives the precise Lean object.
- `not formalised` records material outside this proof. The names in each row are entry points, with helper lemmas in the same modules or their imports.

The [module map](docs/MODULE_MAP.md) lists the complete library. [Check.lean](Check.lean) prints the types of selected declarations. The [axiom audit](BoltzmannSoft/AxiomAudit.lean) covers the full public declaration list.

For the proof in §2 (`sec:proof`), start with [`IsMildFixedPoint.focusing`](BoltzmannSoft/MainTheorem.lean). It assembles the results of §§2.1–2.6 for one solution. [`challenge_statement_ae`](BoltzmannSoft/ChallengeStatement/Lebesgue.lean) then transfers those conclusions to the supplied angular law.

## Theorem 1 (`theo:main`)

| Source | Lean declaration(s) | File | Status | Notes |
|---|---|---|---|---|
| All clauses for one witness | `FocusingSolution`, `FocusingStatement` | [Main](BoltzmannSoft/Main.lean) | `definition` | Quantifiers and conjunction of conclusions. |
| Theorem 1 in Mathlib terms | `BoltzmannSoftChallenge.finite_time_focusing` | [Solution](Solution.lean) | `proved*` | [B9](DEVIATIONS.md#b9) The same statement is given as an exercise in [Challenge.lean](Challenge.lean). |
| Finite time and global alternative | `focusingStatement_holds`, `globalFocusingStatement_holds` | [MainTheorem](BoltzmannSoft/MainTheorem.lean) | `proved*` | [B1](DEVIATIONS.md#b1) One solution on the half-line if γ > −2. |
| Threshold uniform in the angular law | `amplitudeThreshold_pos`, `amplitudeThreshold_global` | [MainTheorem](BoltzmannSoft/MainTheorem.lean) | `proved*` | [B1](DEVIATIONS.md#b1) The angular kernel is quantified after the threshold. |
| Positive analytic datum and critical order | `initialRegularity_holds`, `datum_pos` | [MainTheorem](BoltzmannSoft/MainTheorem.lean), [Conventions](BoltzmannSoft/Conventions.lean) | `proved*` | [B2](DEVIATIONS.md#b2) Includes phase Sobolev membership at time zero. |
| Construction and upper bound | `focused`, `focused_fixedPoint`, `focused_solution` | [General](BoltzmannSoft/Mild/General.lean), [MainTheorem](BoltzmannSoft/MainTheorem.lean) | `proved*` | [B3](DEVIATIONS.md#b3) Pointwise Borel representative. |
| Joint continuity and characteristic equation | `IsMildFixedPoint.continuousOn_solutionTimes`, `IsMildFixedPoint.characteristic_global` | [MainTheorem](BoltzmannSoft/MainTheorem.lean), [Characteristic](BoltzmannSoft/Mild/Characteristic.lean) | `proved*` | [B3](DEVIATIONS.md#b3) Every characteristic on each admissible slab. |
| Conservation of mass, momentum and energy | `IsMildFixedPoint.conservativeMildOn_global`, `Conserved.vector_momentum` | [Velocity](BoltzmannSoft/Conservation/Velocity.lean), [Vector](BoltzmannSoft/Conservation/Vector.lean) | `proved*` | [B4](DEVIATIONS.md#b4) All components and the vector equality. |
| Finite mass, energy, spatial moment and absolute entropy | `IsMildFixedPoint.integrals_global` | [Continuation](BoltzmannSoft/Conservation/Continuation.lean) | `proved` | On each finite time slice. |
| Uniqueness among nonnegative mass-preserving solutions | `IsMildFixedPoint.unique`, `IsMildFixedPoint.unique_on_lines`, `IsMildFixedPoint.unique_spacetime` | [Unique](BoltzmannSoft/Comparison/Unique.lean) | `proved*` | [B5](DEVIATIONS.md#b5) Includes times on and after the focus. |
| Smoothness and classical equation before the focus | `Regular.regular_solution`, `IsMildFixedPoint.pdeWithin`, `IsMildFixedPoint.pde` | [Solution](BoltzmannSoft/Regularity/Solution.lean), [Classical](BoltzmannSoft/Mild/Classical.lean) | `proved*` | [B6](DEVIATIONS.md#b6) Right derivative at time zero. |
| Continuity in the critical phase Sobolev space | `IsMildFixedPoint.sobolev_before`, `phaseContinuousOn_iff_continuous` | [Before](BoltzmannSoft/Phase/Before.lean), [Interpretation](BoltzmannSoft/Phase/Interpretation.lean) | `proved*` | [B6](DEVIATIONS.md#b6) Weighted Fourier distance and Hilbert-space versions. |
| Both limits (1.3), `eq:loss` | `IsMildFixedPoint.breakdown` | [Solution](BoltzmannSoft/Singularity/Solution.lean) | `proved` | The frequency tends to +∞ and the time derivative to −∞. |
| Density after (1.3) | `IsMildFixedPoint.density_diverges`, `IsMildFixedPoint.nonintegrable_at_focus` | [Solution](BoltzmannSoft/Singularity/Solution.lean) | `proved*` | [B7](DEVIATIONS.md#b7) Also proves failure of integrability at the focus itself. |
| Unbounded spatial partial derivative | `IsMildFixedPoint.spatial_breakdown` | [Solution](BoltzmannSoft/Spatial/Solution.lean) | `proved*` | [B8](DEVIATIONS.md#b8) First coordinate repeated m times, with v = 0. |
| Local mixed norm (1.4), `eq:sob` | `IsMildFixedPoint.sobolev_breakdown`, `SpatialSobolevBreakdown.integrable`, `SpatialSobolevBreakdown.limsup_eq_top` | [Solution](BoltzmannSoft/Spatial/Solution.lean), [Limits](BoltzmannSoft/Sobolev/Limits.lean) | `proved*` | [B8](DEVIATIONS.md#b8) For every smooth, compactly supported complex cutoff equal to one near zero. |

## §1.1 · Equation and compression

| Source | Lean declaration(s) | File | Status | Notes |
|---|---|---|---|---|
| Equation (1.1), `eq:be` | `rawGainTerm`, `rawGain`, `gainTerm`, `gain`, `loss`, `collisionRhs` | [Symmetrisation](BoltzmannSoft/Collision/Symmetrisation.lean), [Operator](BoltzmannSoft/Collision/Operator.lean), [Data](BoltzmannSoft/Comparison/Data.lean) | `definition` | The frequency is denoted by `loss`. |
| Uniform angular measure and normalisation | `integral_scattering_inner`, `integral_angularWeight`, `integral_collisionWeight` | [Normalisation](BoltzmannSoft/Angular/Normalisation.lean) | `proved` | Probability measure on the unit sphere. |
| Taking the even part | `rawGain_eq_gain`, `rawGainTerm_integrable_iff` | [Symmetrisation](BoltzmannSoft/Collision/Symmetrisation.lean) | `proved*` | [C1.1](DEVIATIONS.md#c1-1) Equality and absolute convergence both transfer. |
| Nikol’skii compression | `compression_local_maxwellian`, `compression_smooth`, `compression_at_one` | [Maxwellian](BoltzmannSoft/Compression/Maxwellian.lean) | `proved` | Smooth extension of the explicit Gaussian. |
| Density and infinite mass | `compression_density`, `compression_density_atTop`, `compression_infinite_mass` | [Density](BoltzmannSoft/Compression/Density.lean) | `proved` | For t < 1 the density is π³ᐟ²/(1−t)³. |
| Collision cancellation and transport | `compression_gain_eq_loss`, `compression_pde`, `compression_mild` | [Equation](BoltzmannSoft/Compression/Equation.lean) | `proved` | Includes integrability on compact pre-focus intervals. |
| Meeting at the origin | `compression_meeting`, `free_at_one` | [Maxwellian](BoltzmannSoft/Compression/Maxwellian.lean), [Conventions](BoltzmannSoft/Conventions.lean) | `proved` | Transport of particles starting at x = −v. |

## §1.2 · Datum, parameters and Remark 2 (`rem:data`)

| Source | Lean declaration(s) | File | Status | Notes |
|---|---|---|---|---|
| Data (1.2), `eq:datum` | `degree`, `widthExponent`, `profile`, `width`, `datum`, `free` | [Conventions](BoltzmannSoft/Conventions.lean) | `definition` | Scalar amplitude `d` in the initial datum. |
| Critical exponents and difference order | `sobolevIndex`, `spatialIndex`, `differenceOrder` | [Parameters](BoltzmannSoft/Parameters.lean) | `definition` | The next integer is strictly larger than ℓ, including integral ℓ. |
| Power and logarithm balance | `critical_powers`, `datum_sobolev_powers`, `sobolev_log_decay` | [Parameters](BoltzmannSoft/Parameters.lean) | `proved` | Energy is integrable at infinity. |
| Integration in position | `datum_spatial_integral`, `datum_spatial_integral_bounds` | [GaussianIntegrals](BoltzmannSoft/Data/GaussianIntegrals.lean) | `proved` | Exact spatial Gaussian integral and two-sided bounds. |
| Radial asymptotics before Theorem 1 | `datum_energy_radial_limit`, `free_frequency_radial_limit`, `free_frequency_atTop` | [RadialLimits](BoltzmannSoft/Data/RadialLimits.lean), [Density](BoltzmannSoft/Singularity/Density.lean) | `proved` | Logarithmic divergence for free transport. |
| Convergence tests for the radial models | `radial_model_iff`, `radial_model_integral`, `radial_model_tests`, `free_frequency_ray_diverges`, `datum_energy_ray_integrable` | [RadialModel](BoltzmannSoft/Data/RadialModel.lean) | `proved` | The logarithmic integral converges exactly for exponents above one. |
| Ordering of thresholds and Gaussian scaling | `sobolev_below_spatial`, `datum_spatial_slice_scaling` | [Parameters](BoltzmannSoft/Parameters.lean), [SpatialScaling](BoltzmannSoft/Data/SpatialScaling.lean) | `proved` | Nonnegative spatial orders. |
| Divergence above the initial order | `datum_spatial_slice_not_integrable`, `datum_spatial_sobolev_iff`, `datum_phase_sobolev_iff` | [SharpSobolev](BoltzmannSoft/Data/SharpSobolev.lean) | `proved*` | [C1.2](DEVIATIONS.md#c1-2) Sharp phase and mixed criteria. |
| Remark 2, directional scale | `Initial.datum_directional_scaling` | [Directional](BoltzmannSoft/Data/Directional.lean) | `proved` | Two-sided control at fixed velocity. |
| Remark 2, bounded derivatives | `Initial.datum_Cb_iff`, `Initial.datum_Cb_one_iff` | [Intrinsic](BoltzmannSoft/Data/Intrinsic.lean) | `proved` | All positive integers. For the first derivative the endpoint is −7/4. |
| Weighted Gagliardo–Nirenberg inequality | `Initial.spatial_gagliardo_nirenberg`, `Initial.weighted_gagliardo_nirenberg` | [GagliardoNirenberg](BoltzmannSoft/Data/GagliardoNirenberg.lean) | `proved*` | [C1.2](DEVIATIONS.md#c1-2) Explicit proof of the interpolation estimate. |
| Intrinsic restriction for free transport | `Initial.threshold_iff_tail`, `Initial.free_frequency_integrable`, `Initial.free_frequency_bounded` | [Intrinsic](BoltzmannSoft/Data/Intrinsic.lean) | `proved` | Weighted moment and Hölder estimates. |

## §1.3 · Comparisons with previous work

| Source | Lean declaration(s) | File | Status | Notes |
|---|---|---|---|---|
| Polynomial position and velocity weights | `datum_weighted_tendsto`, `datum_weighted_essentially_unbounded` | [Exclusion](BoltzmannSoft/Data/Exclusion.lean), [Previous](BoltzmannSoft/Data/Previous.lean) | `proved` | Growth along the concentrating diagonal and essential unboundedness. |
| Impact-direction convention | `impact_direction_law`, `impactAngularWeight_ae_le`, `impactGain_eq_rawGain` | [ImpactLaw](BoltzmannSoft/Collision/ImpactLaw.lean), [ImpactKernel](BoltzmannSoft/Collision/ImpactKernel.lean), [Impact](BoltzmannSoft/Collision/Impact.lean) | `proved*` | [C1.3](DEVIATIONS.md#c1-3) Change of law with the angular Jacobian. |
| Smallness estimate for Chen, Shen and Zhang | `csz_weight_integrable`, `csz_mixed_bound`, `csz_mixed_small` | [Previous](BoltzmannSoft/Data/Previous.lean) | `proved` | The comparison uses the weighted spatial Sobolev norm. |
| Critical and supercritical velocity weights | `GasBall.critical_velocity_bound`, `datum_supercritical_velocity` | [Previous](BoltzmannSoft/Data/Previous.lean) | `proved` | Critical weight of the solution and every positive excess for the data. |
| History, results of other authors and open questions | — | — | `not formalised` | [D1](DEVIATIONS.md#d1) The comparisons above are internal estimates. |

## §2.1 · Estimates along characteristics (`sec:line`)

| Source | Lean declaration(s) | File | Status | Notes |
|---|---|---|---|---|
| Geometric identities | `gaussian_invariant`, `partner_on_line`, `gain_on_line` | [Geometry](BoltzmannSoft/Collision/Geometry.lean) | `proved` | Free flight and collision energy. |
| Gaussian line estimate | `LineEstimate.gaussian_line_min`, `gaussian_line_decay` | [Supplements](BoltzmannSoft/Characteristics/Supplements.lean), [Integration](BoltzmannSoft/Characteristics/Integration.lean) | `proved` | Minimum of the horizon and √π/r. |
| Small relative velocities | `LineEstimate.small_speed_brackets`, `LineEstimate.small_speed_profiles`, `Scales.small_speed_finite`, `Scales.small_speed_global_iff` | [Supplements](BoltzmannSoft/Characteristics/Supplements.lean), [Scales](BoltzmannSoft/Characteristics/Scales.lean) | `proved` | The unrestricted time integral requires p > 1. |
| Probability law on the shell | `LineEstimate.shellAverage_one`, `LineEstimate.shellAverage_single`, `LineEstimate.shell_displacement` | [ShellLaw](BoltzmannSoft/Characteristics/ShellLaw.lean) | `proved` | Uniform relative velocity and conditional scattering. |
| Conditional displacement at fixed cosine | `Isotropy.lintegral_conditional_direction`, `lintegral_conditional_shift` | [Direction](BoltzmannSoft/Angular/Direction.lean), [Conditional](BoltzmannSoft/Angular/Conditional.lean) | `proved*` | [C2.1](DEVIATIONS.md#c2-1) Identity against nonnegative test functions. |
| Density and ball integral for (2.3) | `LineEstimate.shell_density`, `LineEstimate.profile_ball_integral` | [Supplements](BoltzmannSoft/Characteristics/Supplements.lean), [Ball](BoltzmannSoft/Characteristics/Ball.lean) | `proved` | The density scales as the inverse cube and has bounded support in the large-shift case. |
| Shift bound (2.3), `eq:shift` | `LineEstimate.shell_shift` | [ShellShift](BoltzmannSoft/Characteristics/ShellShift.lean) | `proved` | Uniform in the displacement factor. |
| Shell bound (2.2), `eq:shell` | `LineEstimate.shell_loss`, `LineEstimate.shell_gain`, `LineEstimate.shell_estimate` | [Shell](BoltzmannSoft/Characteristics/Shell.lean) | `proved` | Both terms, uniformly in the angular law. |
| Geometric sum | `Scales.dyadic_split`, `LineEstimate.dyadic_profile_bound` | [Scales](BoltzmannSoft/Characteristics/Scales.lean), [Supplements](BoltzmannSoft/Characteristics/Supplements.lean) | `proved` | The exponent κ is any positive number below min(1,p). |
| Radial integral for (2.1) | `LineEstimate.radial_integral`, `LineEstimate.shift_integral`, `LineEstimate.weighted_displacement_integral` | [Radial](BoltzmannSoft/Characteristics/Radial.lean), [Shift](BoltzmannSoft/Characteristics/Shift.lean), [Displacement](BoltzmannSoft/Characteristics/Displacement.lean) | `proved*` | [C2.1](DEVIATIONS.md#c2-1) Direct radial computation of the constant. |
| Line estimate (2.1), `eq:line` | `envelope_loss_decay_on`, `envelope_gain_decay_on`, `envelope_line_integral_on`, `envelope_line_integral_Ici` | [Envelope](BoltzmannSoft/Characteristics/Envelope.lean) | `proved*` | [C2.1](DEVIATIONS.md#c2-1) Finite intervals and the whole future when γ > −2. |

## §2.2 · Existence and conservation

| Source | Lean declaration(s) | File | Status | Notes |
|---|---|---|---|---|
| Damped Picard map (2.4), `eq:map` | `attenuation`, `positiveMap`, `mildMap` | [Measurable](BoltzmannSoft/Mild/Measurable.lean), [Map](BoltzmannSoft/Mild/Map.lean) | `definition` | Free transport and integrated attenuated gain. |
| Pointwise weighted supremum | `weightedDistance`, `GasBall.gap_iff`, `GasBall.distance_eq_zero` | [Norm](BoltzmannSoft/Mild/Norm.lean) | `proved` | No quotient by null sets. |
| Map and contraction estimates | `positiveMap_norm`, `GasBall.attenuation_lipschitz`, `positiveMap_lipschitz` | [Norm](BoltzmannSoft/Mild/Norm.lean) | `proved*` | [C2.2](DEVIATIONS.md#c2-2) Explicit constants in the weighted supremum. |
| Existence in the ball | `weighted_iteration`, `existsUnique_mildFixedPoint` | [WeightedIteration](BoltzmannSoft/Mild/WeightedIteration.lean), [Norm](BoltzmannSoft/Mild/Norm.lean) | `proved*` | [C2.2](DEVIATIONS.md#c2-2) Pointwise limit of Picard iterates from zero. |
| Bounds (2.5), `eq:approx` | `IsMildFixedPoint.bounds_global`, `IsMildFixedPoint.approximation` | [Map](BoltzmannSoft/Mild/Map.lean), [Equation](BoltzmannSoft/Mild/Equation.lean) | `proved` | Attenuated lower bound and decay of the nonlinear error. |
| Logarithmic estimate (2.6), `eq:log` | `log_tail_bound`, `loss_gain_envelope_tail` | [LogTail](BoltzmannSoft/Angular/LogTail.lean), [Envelope](BoltzmannSoft/Angular/Envelope.lean) | `proved` | The estimate retains the exponent 1−q. |
| Continuity through time one | `GasBall.positiveMap_continuous`, `IsMildFixedPoint.continuousAtFocus` | [Continuity](BoltzmannSoft/Mild/Continuity.lean) | `proved*` | [C2.2](DEVIATIONS.md#c2-2) An integrable majorant independent of the phase point. |
| Invariant identity | `collision_invariant_lintegral`, `collision_balance` | [Invariant](BoltzmannSoft/Conservation/Invariant.lean), [Balance](BoltzmannSoft/Conservation/Balance.lean) | `proved` | Exchange of incoming and outgoing directions. |
| Picard moment inequality | `picard_supremum_recurrence`, `picard_supremum_moment` | [Supremum](BoltzmannSoft/Conservation/Supremum.lean) | `proved` | A recurrence for the actual time supremum. |
| Supremum moment (2.7), `eq:sup` | `IsMildFixedPoint.picard_gain_limit`, `IsMildFixedPoint.gain_moment`, `IsMildFixedPoint.supremum_moment` | [Limit](BoltzmannSoft/Conservation/Limit.lean), [Supremum](BoltzmannSoft/Conservation/Supremum.lean) | `proved*` | [C2.2](DEVIATIONS.md#c2-2) Fatou applied to the undamped source. |
| Spacetime integrability and conservation | `IsMildFixedPoint.spacetime_collision_integrable_solutionTimes`, `IsMildFixedPoint.conserve_invariant` | [Spacetime](BoltzmannSoft/Conservation/Spacetime.lean), [Law](BoltzmannSoft/Conservation/Law.lean) | `proved` | Both gain and full loss with the energy weight. |
| Absolute entropy | `entropy_gaussian_bound`, `entropy_remainder_iff`, `entropy_integrable_of_moments` | [EntropySharp](BoltzmannSoft/Data/EntropySharp.lean), [Entropy](BoltzmannSoft/Data/Entropy.lean) | `proved*` | [C2.2](DEVIATIONS.md#c2-2) Sharp Gaussian remainder and integrability. |

## §2.3 · Uniqueness

| Source | Lean declaration(s) | File | Status | Notes |
|---|---|---|---|---|
| Rearrangement at the origin | `Rearrangement.lintegral_rearrangement_three`, `loss_envelope_rearrangement` | [Layercake](BoltzmannSoft/Angular/Layercake.lean), [Rearrangement](BoltzmannSoft/Angular/Rearrangement.lean) | `proved` | Layer cake and centred level sets. |
| Integrable bound for the frequency | `loss_uniform_majorant`, `Comparison.exists_frequencyBound` | [Time](BoltzmannSoft/Mild/Time.lean), [Unique](BoltzmannSoft/Comparison/Unique.lean) | `proved*` | [C2.3](DEVIATIONS.md#c2-3) The characteristic at the origin is integrable by (2.1). |
| Local time integrability of the phase L∞ norm | `GasBall.frequency_norm_measurable`, `GasBall.lintegral_frequency_norm_lt_top`, `GasBall.frequency_norm_integrableOn` | [FrequencyNorm](BoltzmannSoft/Comparison/FrequencyNorm.lean) | `proved` | The essential supremum uses phase volume. Its time integral is finite through the focus. |
| Comparison class | `MassMildOn`, `ExtendedMassMildOn` | [Data](BoltzmannSoft/Comparison/Data.lean), [ExtendedData](BoltzmannSoft/Comparison/ExtendedData.lean) | `definition` | One time slab with the equation on almost every characteristic. |
| Extended and ordinary collision integrals | `velocityInputs_of_mass`, `extendedMassMildOn_iff`, `mildCompetitor_iff_extended` | [VelocityInputs](BoltzmannSoft/Comparison/VelocityInputs.lean), [ExtendedEquivalence](BoltzmannSoft/Comparison/ExtendedEquivalence.lean), [Main](BoltzmannSoft/ChallengeStatement/Main.lean) | `proved*` | [B5](DEVIATIONS.md#b5) Finite mass supplies the velocity regularity needed almost everywhere. |
| Joint measurability | `MassMildOn.borel_version`, `MassMildOn.representative` | [RepresentativeLines](BoltzmannSoft/Comparison/RepresentativeLines.lean), [Representative](BoltzmannSoft/Comparison/Representative.lean) | `proved*` | [C2.3](DEVIATIONS.md#c2-3) A representative from continuous traces on good lines. |
| Inequality for the positive part | `Comparison.positive_rhs_le`, `Comparison.line_comparison` | [Pointwise](BoltzmannSoft/Comparison/Pointwise.lean) | `proved*` | [C2.3](DEVIATIONS.md#c2-3) The same gain difference is kept unexpanded. |
| Integration, cancellation and mass balance | `Comparison.total_gap_eq`, `Comparison.majorant_cancellation`, `Comparison.positiveMass_comparison` | [Integral](BoltzmannSoft/Comparison/Integral.lean) | `proved` | Controls the integral by the positive mass difference alone. |
| Grönwall argument | `comparison_gronwall_integrable`, `comparison_unique` | [Calculus](BoltzmannSoft/Comparison/Calculus.lean), [Comparison](BoltzmannSoft/Comparison/Comparison.lean) | `proved` | Includes the singular time. |

## §2.4 · Regularity before focusing

| Source | Lean declaration(s) | File | Status | Notes |
|---|---|---|---|---|
| Signed iteration and common limit | `signed_picard_equation`, `signedMap_contract`, `IsMildFixedPoint.signed_picard_uniform` | [Iteration](BoltzmannSoft/Signed/Iteration.lean) | `proved` | The construction and the signed iteration share a threshold. |
| Derivative weights of B and D | `profile_velocity_derivative`, `width_velocity_derivative` | [Symbol](BoltzmannSoft/Data/Symbol.lean) | `proved` | Each derivative costs at most a constant times one inverse bracket. |
| Product bound (2.8), `eq:product` | `Regular.integrable_paper_product`, `Regular.paper_product_uniform` | [ExactProduct](BoltzmannSoft/Regularity/ExactProduct.lean) | `proved` | Uses the physical weights of the manuscript with uniform constants. |
| Gaussian convolution in (2.8) | `Regular.soft_convolution_uniform`, `Regular.partner_scaling` | [Convolution](BoltzmannSoft/Regularity/Convolution.lean) | `proved` | Real polynomial powers and the exact scaling in 1−t. |
| Differentiated equation and top-order bound | `Regular.phase_product_bound`, `Regular.signedMaximum_recurrence`, `Regular.signedMaximum_iterate` | [Product](BoltzmannSoft/Signed/Product.lean), [Recurrence](BoltzmannSoft/Signed/Recurrence.lean) | `proved` | The supremum ranges over derivatives of a given order. |
| Passage to the smooth solution | `Regular.signed_physical_time_equicontinuous`, `Regular.signed_physical_derivatives_converge`, `Regular.moving_frechet_smooth` | [Physical](BoltzmannSoft/Signed/Physical.lean), [Solution](BoltzmannSoft/Regularity/Solution.lean) | `proved*` | [C2.4](DEVIATIONS.md#c2-4) Convergence of the full sequence and a direct proof for the limit. |
| Joint derivative bounds | `Regular.joint_derivative_gaussian` | [Joint](BoltzmannSoft/Regularity/Joint.lean) | `proved` | All orders, including time derivatives. |
| Dyadic velocity partition and shell estimates | `VelocityPartition.overlap`, `VelocityPartition.mass_summable`, `VelocityPartition.localized_derivative` | [Partition](BoltzmannSoft/Phase/Partition.lean), [ShellMass](BoltzmannSoft/Phase/ShellMass.lean), [ShellDerivative](BoltzmannSoft/Phase/ShellDerivative.lean) | `proved` | Localisation and uniform velocity-shell bounds. |
| Velocity shells, integer pairing and interpolation | `VelocityPartition.field_integer_pairing_uniform`, `VelocityPartition.field_fractional_uniform`, `VelocityPartition.field_critical_uniform` | [UniformSobolev](BoltzmannSoft/Phase/UniformSobolev.lean) | `proved*` | [C2.4](DEVIATIONS.md#c2-4) Constants uniform in the angular kernel and the small amplitude. |
| Velocity shells, overlap and convergence | `PhaseDifference.sobolev_overlap`, `VelocityPartition.partial_bound_uniform`, `VelocityPartition.partial_uniform`, `IsMildFixedPoint.sobolev_before_velocity` | [Overlap](BoltzmannSoft/Phase/Overlap.lean), [UniformSobolev](BoltzmannSoft/Phase/UniformSobolev.lean), [VelocityConvergence](BoltzmannSoft/Phase/VelocityConvergence.lean) | `proved*` | [C2.4](DEVIATIONS.md#c2-4) A second complete proof of phase continuity via the paper’s partition. |
| Critical phase estimate | `PhaseDifference.dyadic_sobolev`, `PhaseDifference.paired_energy`, `PhaseDifference.DerivativeControl.sobolev` | [Dyadic](BoltzmannSoft/Phase/Dyadic.lean), [Pairing](BoltzmannSoft/Phase/Pairing.lean), [Weighted](BoltzmannSoft/Phase/Weighted.lean) | `proved*` | [C2.4](DEVIATIONS.md#c2-4) Pair differences and sum over frequency scales. |
| Uniform summability and continuity | `PhaseDifference.critical_weight`, `PhaseDifference.phaseContinuous_of_energy`, `phase_sobolev_slab` | [Summation](BoltzmannSoft/Phase/Summation.lean), [Weighted](BoltzmannSoft/Phase/Weighted.lean), [Continuity](BoltzmannSoft/Phase/Continuity.lean) | `proved*` | [C2.4](DEVIATIONS.md#c2-4) The positive time-supremum majorant controls the Fourier tails. |
| Fourier interpretation | `phaseFourier_eq_fourier`, `phase_energy_iff`, `phaseSobolevL2_dist_sq` | [Euclidean](BoltzmannSoft/Phase/Euclidean.lean), [Interpretation](BoltzmannSoft/Phase/Interpretation.lean) | `proved*` | [A4](DEVIATIONS.md#a4) Equivalence to the Euclidean transform and a weighted L² distance. |

## §2.5 · The singularity at bounded velocities

| Source | Lean declaration(s) | File | Status | Notes |
|---|---|---|---|---|
| Mass of the exceptional angles | `Kernel.shrinking_caps` | [CapMass](BoltzmannSoft/Singularity/CapMass.lean) | `proved` | The integral of each fixed density over the two shrinking caps vanishes. |
| Small gain (2.9), `eq:gain` | `AngularGain.mean_tendsto_zero`, `gain_small_uniform` | [Caps](BoltzmannSoft/Angular/Caps.lean), [Gain](BoltzmannSoft/Angular/Gain.lean) | `proved*` | [C2.5](DEVIATIONS.md#c2-5) The angular density stays fixed in this limit. |
| Bounded cutoff improvement | `AngularGain.endpoint_power`, `AngularGain.mean_le_power`, `gain_bounded_uniform` | [BoundedAngle](BoltzmannSoft/Characteristics/BoundedAngle.lean), [BoundedGain](BoltzmannSoft/Characteristics/BoundedGain.lean) | `proved*` | [C2.5](DEVIATIONS.md#c2-5) Uniform on the velocity unit ball even at the focus. |
| Replacement by free transport | `IsMildFixedPoint.loss_approximation`, `ProfileError.relative_speed_error` | [Replacement](BoltzmannSoft/Profile/Replacement.lean), [PowerBounds](BoltzmannSoft/Profile/PowerBounds.lean) | `proved` | Correction integrable by the extra power κ. |
| Truncation to the annulus | `IsMildFixedPoint.annular_loss_estimate`, `ProfileError.tail_gaussian_bound` | [Annulus](BoltzmannSoft/Profile/Annulus.lean) | `proved` | Low velocities and the Gaussian far tail. |
| Radial rescaling and domination | `RadialScale.velocity_polar`, `RadialScale.weight_limit`, `RadialScale.integral_limit` | [PolarChange](BoltzmannSoft/Profile/PolarChange.lean), [Rescaling](BoltzmannSoft/Profile/Rescaling.lean), [Domination](BoltzmannSoft/Profile/Domination.lean) | `proved` | Change to the logarithmic radial variable. |
| Polar formula and annular limit | `ProfileError.annular_polar`, `ProfileError.annular_profile`, `uniform_free_gaussian_cutoff` | [AnnularPolar](BoltzmannSoft/Profile/AnnularPolar.lean), [GaussianCutoff](BoltzmannSoft/Profile/GaussianCutoff.lean) | `proved` | Explicit lower boundary in the logarithmic variable. |
| Uniform profile (2.10), `eq:profile` | `UniformFrequencyProfile`, `IsMildFixedPoint.uniform_frequency_profile_annulus`, `IsMildFixedPoint.uniform_frequency_profile` | [Frequency](BoltzmannSoft/Profile/Frequency.lean), [AnnularPolar](BoltzmannSoft/Profile/AnnularPolar.lean), [Solution](BoltzmannSoft/Profile/Solution.lean) | `proved*` | [C2.5](DEVIATIONS.md#c2-5) Both proofs are uniform over the time window, velocity ball and finite stencil. |
| Asymptotic equivalent for the derivative | `IsMildFixedPoint.origin_trace_asymptotic`, `no_C1_trace` | [Solution](BoltzmannSoft/Singularity/Solution.lean), [Origin](BoltzmannSoft/Singularity/Origin.lean) | `proved` | Exact leading coefficient and failure of a continuously differentiable trace. |

## §2.6 · Spatial differences

| Source | Lean declaration(s) | File | Status | Notes |
|---|---|---|---|---|
| Common sign of the derivative difference | `axis_coefficient_gap`, `IsMildFixedPoint.stencil_derivative_sign` | [Quantitative](BoltzmannSoft/Spatial/Quantitative.lean), [Solution](BoltzmannSoft/Spatial/Solution.lean) | `proved` | Separation of the central and off-centre coefficients. |
| Endpoint estimate (2.11), `eq:diff` | `IsMildFixedPoint.forward_difference_bound`, `stencil_coefficient_pos` | [Forward](BoltzmannSoft/Spatial/Forward.lean), [Quantitative](BoltzmannSoft/Spatial/Quantitative.lean) | `proved` | Literal iterated forward differences, with an explicit positive coefficient. |
| Constants uniform in angular density | `quantitative_difference_uniform`, `complex_mixed_endpoint_lower_uniform` | [Solution](BoltzmannSoft/Spatial/Solution.lean), [ComplexQuantitative](BoltzmannSoft/Sobolev/ComplexQuantitative.lean) | `proved` | The coefficient is uniform for fixed γ. The time of entry into the asymptotic regime can depend on b. |
| First-axis derivative and contradiction | `exists_derivative_mesh`, `iteratedDeriv_firstAxisTrace`, `spatial_breakdown_of_smooth` | [Parameters](BoltzmannSoft/Parameters.lean), [MVT](BoltzmannSoft/Spatial/MVT.lean) | `proved` | Compare hᵐ with τ at zero velocity. |
| Sobolev bound on a difference | `exists_sobolev_mesh`, `spatial_difference_fourier_bound`, `spatial_stencil_bound` | [Parameters](BoltzmannSoft/Parameters.lean), [Fourier](BoltzmannSoft/Sobolev/Fourier.lean), [Stencil](BoltzmannSoft/Sobolev/Stencil.lean) | `proved` | Fourier inversion and Cauchy–Schwarz in three spatial dimensions. |
| Cutoff and velocity integration | `cutoff_stencils`, `integrated_stencil_estimate` | [Stencil](BoltzmannSoft/Sobolev/Stencil.lean), [Blowup](BoltzmannSoft/Sobolev/Blowup.lean) | `proved` | One velocity ball works for both endpoint times and all sampled points. |
| Two-time lower bound and limsup | `mixed_blowup_of_log_difference`, `complex_sobolev_blowup`, `ComplexMixedBlowup.limsup_eq_top` | [Blowup](BoltzmannSoft/Sobolev/Blowup.lean), [Complex](BoltzmannSoft/Sobolev/Complex.lean), [Limits](BoltzmannSoft/Sobolev/Limits.lean) | `proved*` | [C2.6](DEVIATIONS.md#c2-6) The real estimate extends to complex cutoffs. |

## Closing remarks

| Source | Lean declaration(s) | File | Status | Notes |
|---|---|---|---|---|
| Remark 3, attenuation and free lower bound | `ExtendedMildCharacteristic.attenuated_lower`, `ExtendedGlobalNonnegativeMild.transported_lower` | [ExtendedObstruction](BoltzmannSoft/Conservation/ExtendedObstruction.lean) | `proved` | Assuming a finite essential line bound. |
| Remark 3, obstruction at large times | `large_time_obstruction`, `extended_large_time_obstruction` | [Obstruction](BoltzmannSoft/Conservation/Obstruction.lean), [ExtendedObstruction](BoltzmannSoft/Conservation/ExtendedObstruction.lean) | `proved*` | [C2.7](DEVIATIONS.md#c2-7) Essential supremum over the full set of rays, with both integral conventions. |
| Remark 4, two-dimensional collision law | `Plane.angular_representative`, `Plane.rawMildLine_iff` | [Representative](BoltzmannSoft/Plane/Angular/Representative.lean), [Raw](BoltzmannSoft/Plane/Raw.lean) | `proved*` | [C2.8](DEVIATIONS.md#c2-8) Normalisation on one axis suffices. |
| Remark 4, shift estimate and ball integral | `Plane.LineEstimate.shell_density`, `Plane.LineEstimate.profile_ball_integral`, `Plane.LineEstimate.shell_shift` | [Supplements](BoltzmannSoft/Plane/Characteristics/Supplements.lean), [Ball](BoltzmannSoft/Plane/Characteristics/Ball.lean), [ShellShift](BoltzmannSoft/Plane/Characteristics/ShellShift.lean) | `proved` | Power two in the density and volume bounds. |
| Remark 4, shrinking arcs and moving profile | `Plane.shrinking_arcs_uniform`, `Plane.IsMildFixedPoint.uniform_frequency_profile` | [ArcMass](BoltzmannSoft/Plane/Singularity/ArcMass.lean), [Solution](BoltzmannSoft/Plane/Singularity/Solution.lean) | `proved` | Uniformity in the incoming axis and the planar analogue of (2.10). |
| Remark 4, small gain and limiting constant | `Plane.gain_small_uniform`, `Plane.IsMildFixedPoint.central_frequency_limit`, `Plane.IsMildFixedPoint.origin_trace_asymptotic` | [Gain](BoltzmannSoft/Plane/Angular/Gain.lean), [Solution](BoltzmannSoft/Plane/Singularity/Solution.lean) | `proved` | The area coefficient is 2π. |
| Remark 4, planar (1.3) | `Plane.planarFocusingStatement_holds`, `Plane.planarFocusingStatement_ae` | [Main](BoltzmannSoft/Plane/Main.lean), [Raw](BoltzmannSoft/Plane/Raw.lean) | `proved*` | [C2.8](DEVIATIONS.md#c2-8) Also proves positive conservative continuation, including the global range γ > −1. |
| Remark 4, global threshold | `Plane.envelope_line_estimate_Ici_iff`, `Plane.envelope_loss_not_integrable` | [LineThreshold](BoltzmannSoft/Plane/Conservation/LineThreshold.lean) | `proved` | Both directions of the criterion p > 1. |
| Remark 4, dimension one | `OneDimensional.elastic_permutation`, `OneDimensional.collision_eq_zero` | [OneDimensional](BoltzmannSoft/Singularity/OneDimensional.lean) | `proved` | Pointwise permutation and zero collision operator. |

## Additional results

| Source | Lean declaration(s) | File | Status | Notes |
|---|---|---|---|---|
| Certified rational threshold | `SmallData.safeAmplitude`, `SmallData.safeAmplitude_admissible`, `rational_focusing` | [Threshold](BoltzmannSoft/Characteristics/Threshold.lean), [Examples](BoltzmannSoft/Examples.lean) | `proved*` | [E1](DEVIATIONS.md#e1) No evaluation of transcendental constants is required. |
| Numerical examples | `Examples.global_minus_one`, `Examples.boundary_minus_two`, `Examples.finite_minus_five_halves` | [Examples](BoltzmannSoft/Examples.lean) | `proved*` | [E1](DEVIATIONS.md#e1) Three admissible rational amplitudes. |
| Threshold for the global three-dimensional line estimate | `envelope_line_estimate_Ici_iff` | [LineThreshold](BoltzmannSoft/Conservation/LineThreshold.lean) | `proved*` | [E2](DEVIATIONS.md#e2) A two-way statement for the envelope. |
| Pointwise uniqueness in the construction ball | `IsPositiveSolution.eq_of_fixed`, `existsUnique_mildFixedPoint` | [Norm](BoltzmannSoft/Mild/Norm.lean) | `proved*` | [E2](DEVIATIONS.md#e2) Distinct from uniqueness in the mass class. |
| Agreement on all future characteristics outside one null set | `IsMildFixedPoint.unique_future_on_lines`, `IsMildFixedPoint.unique_future_spacetime` | [Unique](BoltzmannSoft/Comparison/Unique.lean) | `proved*` | [E2](DEVIATIONS.md#e2) Countable exhaustion when γ > −2. |
| Left difference quotient at time one | `IsMildFixedPoint.left_slope_atBot`, `IsMildFixedPoint.not_left_differentiable` | [LeftSlope](BoltzmannSoft/Singularity/LeftSlope.lean) | `proved*` | [E3](DEVIATIONS.md#e3) A consequence of continuity and (1.3) at the endpoint itself. |
| From the library to the standalone theorem | `angular_representative`, `solutionOn_angular_congr`, `challenge_statement_ae` | [Lebesgue](BoltzmannSoft/ChallengeStatement/Lebesgue.lean) | `proved*` | [B9](DEVIATIONS.md#b9) Replaces the internal angular density by the one supplied. |
