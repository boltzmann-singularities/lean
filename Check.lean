module

public import BoltzmannBlowup
public import Solution

/-!
# Selected declarations for the release

Theorem 1 of the periodic paper (`theo:main`), the central estimates of its proof
(`eq:count`, `eq:plane`, `eq:carl`, `eq:gain`, `eq:sandwich`, `eq:dergain`, `eq:bob`,
`eq:leading`, `eq:sign`), the statement compared with `Challenge.lean`, and the main
results of the whole-space library underneath.
The complete dependency audit is in `BoltzmannBlowup.AxiomAudit`.
-/

-- Theorem 1 of the periodic paper
#check BoltzmannBlowup.Torus.datum
#check BoltzmannBlowup.Torus.DatumProperties
#check BoltzmannBlowup.Torus.Solution
#check BoltzmannBlowup.Torus.holderNorm
#check BoltzmannBlowup.Torus.mixedSobolevSq
#check BoltzmannBlowup.Torus.phaseSobolevSq
#check BoltzmannBlowup.Torus.TorusTheorem
#check BoltzmannBlowup.Torus.torusTheorem

-- The construction through the focus (Section 2)
#check BoltzmannBlowup.Torus.plane_estimate
#check BoltzmannBlowup.Torus.density_estimate
#check BoltzmannBlowup.Torus.carleman
#check BoltzmannBlowup.Torus.gain_estimate
#check BoltzmannBlowup.Torus.exists_slab_solution
#check BoltzmannBlowup.Torus.focusing_through_one
#check BoltzmannBlowup.Torus.unique_of_density

-- Regularity before the focus, Fourier bounds and the losses (Sections 3 and 4)
#check BoltzmannBlowup.Torus.slab_phase_smooth
#check BoltzmannBlowup.Torus.slab_fourier_endpoints
#check BoltzmannBlowup.Torus.slab_losses
#check BoltzmannBlowup.Torus.global_continuation

-- The periodic standalone statement
#check BoltzmannBlowup.torus_challenge_statement
#check BoltzmannBlowup.torusChallenge_exists_cutoff
#check BoltzmannBlowup.torusChallenge_initialDatum_pos
#check BoltzmannBlowupTorusChallenge.periodic_focusing

-- The whole-space library: Theorem 1 and Remarks 2 and 3 of the focusing paper
#check BoltzmannBlowup.InitialRegularity
#check BoltzmannBlowup.SpatialBreakdown
#check BoltzmannBlowup.FocusingSolution
#check BoltzmannBlowup.FocusingStatement
#check BoltzmannBlowup.FocusingWithSobolevLoss
#check BoltzmannBlowup.focused
#check BoltzmannBlowup.focused_solution
#check BoltzmannBlowup.finite_time_focusing
#check BoltzmannBlowup.focusingStatement_holds
#check BoltzmannBlowup.focusingWithSobolevLoss_holds
#check BoltzmannBlowup.TheoremOne
#check BoltzmannBlowup.SolutionConclusion
#check BoltzmannBlowup.RemarkTwo
#check BoltzmannBlowup.theorem_one
#check BoltzmannBlowup.theorem_one_and_remark_two
#check BoltzmannBlowup.focused_pde
#check BoltzmannBlowup.focused_sobolev_loss
#check BoltzmannBlowup.focused_complex_sobolev_loss
#check BoltzmannBlowup.small_amplitude
#check BoltzmannBlowup.hard_sphere_blowup
#check BoltzmannBlowup.constant_kernel_blowup
#check BoltzmannBlowup.RemarkThree
#check BoltzmannBlowup.remark_three
#check BoltzmannBlowup.theorem_one_and_remarks

-- Initial data and critical powers
#check BoltzmannBlowup.SmallData.threshold
#check BoltzmannBlowup.SmallData.threshold_pos
#check BoltzmannBlowup.Kernel.hard
#check BoltzmannBlowup.Kernel.constant
#check BoltzmannBlowup.profile
#check BoltzmannBlowup.width
#check BoltzmannBlowup.datum
#check BoltzmannBlowup.sobolev_window_iff
#check BoltzmannBlowup.InitialChain.datum_chain_uniform
#check BoltzmannBlowup.InitialChain.datum_Cb
#check BoltzmannBlowup.initial_moments_integrable
#check BoltzmannBlowup.datum_phase_sobolev
#check BoltzmannBlowup.initialRegularity_holds

-- Construction and comparison
#check BoltzmannBlowup.mildMap_weightedSup_lipschitz
#check BoltzmannBlowup.focused_isMildFixedPoint
#check BoltzmannBlowup.existsUnique_mildFixedPoint
#check BoltzmannBlowup.IsMildFixedPoint.bounds_global
#check BoltzmannBlowup.IsMildFixedPoint.equation
#check BoltzmannBlowup.IsMildFixedPoint.spacetime_collision_integrable_Ici
#check BoltzmannBlowup.IsMildFixedPoint.conserve_invariant
#check BoltzmannBlowup.IsMildFixedPoint.integrals_global
#check BoltzmannBlowup.momentum_coordinates_iff
#check BoltzmannBlowup.IsMildFixedPoint.vector_momentum_global
#check BoltzmannBlowup.MildCharacteristic
#check BoltzmannBlowup.ConservativeMildOn
#check BoltzmannBlowup.IsMildFixedPoint.conservativeMildOn_global
#check BoltzmannBlowup.ConservativeMildBefore
#check BoltzmannBlowup.Comparison.uniform_velocity_moment
#check BoltzmannBlowup.ComparisonLine
#check BoltzmannBlowup.ComparisonClass
#check BoltzmannBlowup.gain_comm
#check BoltzmannBlowup.Comparison.positiveMass_comparison
#check BoltzmannBlowup.Comparison.positive_rhs_le_expanded
#check BoltzmannBlowup.Comparison.comparison_phase_refined
#check BoltzmannBlowup.collision_terms_ae_congr
#check BoltzmannBlowup.Comparison.gain_on_lines
#check BoltzmannBlowup.unique_on_slab_ae_slice
#check BoltzmannBlowup.IsMildFixedPoint.unique_on_slab_from_zero
#check BoltzmannBlowup.comparison_unique
#check BoltzmannBlowup.unique_before_focus_slice
#check BoltzmannBlowup.unique_before_focus
#check BoltzmannBlowup.unique_before_focus_ae
#check BoltzmannBlowup.unique_before_focus_ae_slice

-- Regularity and breakdown
#check BoltzmannBlowup.Regular.regular_solution
#check BoltzmannBlowup.Regular.signed_phase_bound_uniform
#check BoltzmannBlowup.Regular.phase_bound_uniform
#check BoltzmannBlowup.Regular.collision_phase_bound_uniform
#check BoltzmannBlowup.Regular.mixed_growth
#check BoltzmannBlowup.Regular.Uniform.mixed_growth_uniform
#check BoltzmannBlowup.Regular.mixed_growth_order
#check BoltzmannBlowup.Regular.sharpMajorant_square_integrable
#check BoltzmannBlowup.Regular.physical_collision_derivative_L2
#check BoltzmannBlowup.phase_drift_bound
#check BoltzmannBlowup.continuous_phaseDriftL2
#check BoltzmannBlowup.phaseDrift_strong_continuity
#check BoltzmannBlowup.IsMildFixedPoint.sobolev_before
#check BoltzmannBlowup.IsMildFixedPoint.breakdown
#check BoltzmannBlowup.focused_nonintegrable_at_focus
#check BoltzmannBlowup.free_nonintegrable_at_focus
#check BoltzmannBlowup.free_frequency_radial_limit
#check BoltzmannBlowup.datum_energy_radial_limit
#check BoltzmannBlowup.IsMildFixedPoint.density_bound
#check BoltzmannBlowup.IsMildFixedPoint.density_atTop
#check BoltzmannBlowup.gain_remainder
#check BoltzmannBlowup.IsMildFixedPoint.uniform_frequency_profile
#check BoltzmannBlowup.window_rescaling
#check BoltzmannBlowup.moving_frequency_limit_via_window
#check BoltzmannBlowup.direction_integral_lower
#check BoltzmannBlowup.quantitative_difference
#check BoltzmannBlowup.spatial_derivative_unbounded
#check BoltzmannBlowup.stepMultiplier_pow_le_homogeneous
#check BoltzmannBlowup.focused_mixed_endpoint_lower
#check BoltzmannBlowup.spatial_sobolev_breakdown
#check BoltzmannBlowup.focused_complex_mixed_endpoint_lower
#check BoltzmannBlowup.MixedBlowup.limsup_eq_top
#check BoltzmannBlowup.ComplexMixedBlowup.limsup_eq_top
#check BoltzmannBlowup.datum_phase_norm_tendsto
#check BoltzmannBlowup.hard_sphere_small
#check BoltzmannBlowup.constant_holder_breakdown_positive
#check BoltzmannBlowup.iteratedDeriv_firstAxisTrace
#check BoltzmannBlowup.FocusingSolution.spatial_partial_unbounded
#check BoltzmannBlowup.FocusingSolution.spatial_tensor_unbounded
#check BoltzmannBlowup.focused_constant_spatial_holder
#check BoltzmannBlowup.constant_holder_seminorm_loss

-- General data, the critical tail and Schwartz approximations
#check BoltzmannBlowup.AdmissibleDatum.supMoment_le
#check BoltzmannBlowup.AdmissibleDatum.frequency_atTop_iff_supMoment
#check BoltzmannBlowup.AdmissibleDatum.frequency_atTop_iff_logTail
#check BoltzmannBlowup.exists_admissible_logTail_iff
#check BoltzmannBlowup.logTailDatum_breakdown_iff
#check BoltzmannBlowup.narrowing_energy
#check BoltzmannBlowup.schwartz_solution
#check BoltzmannBlowup.truncatedSolution_smooth
#check BoltzmannBlowup.truncated_derivative_lower
#check BoltzmannBlowup.truncated_mixed_limit

-- The comparison examples in Sections 1.1 and 1.3, and the weight obstruction
#check BoltzmannBlowup.compression_pde
#check BoltzmannBlowup.compression_density_atTop
#check BoltzmannBlowup.compression_infinite_mass
#check BoltzmannBlowup.datum_comparison_small
#check BoltzmannBlowup.comparison_frequency_unbounded
#check BoltzmannBlowup.focused_weight_obstruction
#check BoltzmannBlowup.continuation_gain
#check BoltzmannBlowup.continuation_criterion
#check BoltzmannBlowup.critical_norm_integral_of_frequency

-- Standalone statement and witnesses
#check BoltzmannBlowup.exists_smooth_cutoff
#check BoltzmannBlowup.exists_smooth_complex_cutoff
#check BoltzmannBlowup.focused_mild_competitor
#check BoltzmannBlowup.mild_competitor_finite_collision
#check BoltzmannBlowup.initial_datum_energy_integrable
#check BoltzmannBlowup.challenge_endpoint_values
#check BoltzmannBlowup.mildLine_iff
#check BoltzmannBlowup.conservativeMild_iff
#check BoltzmannBlowup.mildCompetitor_iff
#check BoltzmannBlowup.challenge_statement
