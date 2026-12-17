module

public import BoltzmannSoft
public import Solution

/-!
# Selected declarations for the release

Theorem 1 (`theo:main`), initial regularity (`rem:data`), Remarks 3–4,
the principal estimates in §2 and the comparison with `Challenge.lean`.
The complete axiom report is in `BoltzmannSoft.AxiomAudit`.
-/

-- Theorem 1 and the common witness
#check BoltzmannSoft.FocusingStatement
#check BoltzmannSoft.GlobalFocusingStatement
#check BoltzmannSoft.InitialRegularity
#check BoltzmannSoft.FocusingSolution
#check BoltzmannSoft.focusingStatement_holds
#check BoltzmannSoft.globalFocusingStatement_holds
#check BoltzmannSoft.finite_time_focusing
#check BoltzmannSoft.focused
#check BoltzmannSoft.focused_solution
#check BoltzmannSoft.initialRegularity_holds
#check BoltzmannSoft.amplitudeThreshold_pos
#check BoltzmannSoft.amplitudeThreshold_global
#check BoltzmannSoft.SmallData.safeAmplitude
#check BoltzmannSoft.SmallData.safeAmplitude_admissible
#check BoltzmannSoft.rational_focusing
#check BoltzmannSoft.Examples.global_minus_one
#check BoltzmannSoft.Examples.boundary_minus_two
#check BoltzmannSoft.Examples.finite_minus_five_halves

-- Angular laws, datum and initial regularity
#check BoltzmannSoft.Kernel.b_integral
#check BoltzmannSoft.rawGain_eq_gain
#check BoltzmannSoft.rawGainTerm_integrable_iff
#check BoltzmannSoft.impactGain_eq_rawGain
#check BoltzmannSoft.datum_smooth
#check BoltzmannSoft.datum_analytic
#check BoltzmannSoft.datum_phase_sobolev
#check BoltzmannSoft.datum_energy_radial_limit
#check BoltzmannSoft.free_frequency_radial_limit
#check BoltzmannSoft.radial_model_iff
#check BoltzmannSoft.radial_model_tests
#check BoltzmannSoft.free_frequency_ray_diverges
#check BoltzmannSoft.datum_energy_ray_integrable
#check BoltzmannSoft.datum_spatial_slice_scaling
#check BoltzmannSoft.datum_spatial_sobolev_iff
#check BoltzmannSoft.datum_phase_sobolev_iff
#check BoltzmannSoft.Initial.datum_directional_scaling
#check BoltzmannSoft.Initial.datum_Cb_iff
#check BoltzmannSoft.Initial.datum_Cb_one_iff
#check BoltzmannSoft.Initial.weighted_gagliardo_nirenberg
#check BoltzmannSoft.Initial.free_frequency_bounded

-- Line estimates, contraction, mild equation and conservation
#check BoltzmannSoft.LineEstimate.shell_estimate
#check BoltzmannSoft.LineEstimate.shell_shift
#check BoltzmannSoft.LineEstimate.shell_density
#check BoltzmannSoft.lintegral_conditional_shift
#check BoltzmannSoft.envelope_line_integral_on
#check BoltzmannSoft.envelope_line_integral_Ici
#check BoltzmannSoft.envelope_line_estimate_Ici_iff
#check BoltzmannSoft.positiveMap_norm
#check BoltzmannSoft.positiveMap_lipschitz
#check BoltzmannSoft.existsUnique_mildFixedPoint
#check BoltzmannSoft.IsMildFixedPoint.approximation
#check BoltzmannSoft.loss_gain_envelope_tail
#check BoltzmannSoft.loss_envelope_rearrangement
#check BoltzmannSoft.IsMildFixedPoint.continuousOn_solutionTimes
#check BoltzmannSoft.IsMildFixedPoint.characteristic_global
#check BoltzmannSoft.picard_supremum_recurrence
#check BoltzmannSoft.picard_supremum_moment
#check BoltzmannSoft.IsMildFixedPoint.spacetime_collision_integrable_solutionTimes
#check BoltzmannSoft.IsMildFixedPoint.conservativeMildOn_global
#check BoltzmannSoft.Conserved.vector_momentum
#check BoltzmannSoft.IsMildFixedPoint.integrals_global
#check BoltzmannSoft.IsMildFixedPoint.gain_moment
#check BoltzmannSoft.entropy_remainder_iff
#check BoltzmannSoft.entropy_gaussian_bound

-- Uniqueness and the comparison class
#check BoltzmannSoft.GasBall.frequency_norm_measurable
#check BoltzmannSoft.GasBall.lintegral_frequency_norm_lt_top
#check BoltzmannSoft.GasBall.frequency_norm_integrableOn
#check BoltzmannSoft.MassMildOn
#check BoltzmannSoft.ExtendedMassMildOn
#check BoltzmannSoft.extendedMassMildOn_iff
#check BoltzmannSoft.mildCompetitor_iff_extended
#check BoltzmannSoft.IsMildFixedPoint.unique
#check BoltzmannSoft.IsMildFixedPoint.unique_on_lines
#check BoltzmannSoft.IsMildFixedPoint.unique_spacetime
#check BoltzmannSoft.IsMildFixedPoint.unique_extended
#check BoltzmannSoft.IsMildFixedPoint.unique_future_on_lines

-- Pre-focus regularity and singularity formation
#check BoltzmannSoft.Regular.paper_product_uniform
#check BoltzmannSoft.Regular.signed_physical_derivatives_converge
#check BoltzmannSoft.Regular.moving_frechet_smooth
#check BoltzmannSoft.IsMildFixedPoint.pdeWithin
#check BoltzmannSoft.phaseContinuousOn_iff_continuous
#check BoltzmannSoft.IsMildFixedPoint.sobolev_before
#check BoltzmannSoft.IsMildFixedPoint.sobolev_before_velocity
#check BoltzmannSoft.VelocityPartition.field_integer_pairing_uniform
#check BoltzmannSoft.VelocityPartition.partial_bound_uniform
#check BoltzmannSoft.Regular.joint_derivative_gaussian
#check BoltzmannSoft.Regular.signedMaximum_recurrence
#check BoltzmannSoft.gain_small_uniform
#check BoltzmannSoft.gain_bounded_uniform
#check BoltzmannSoft.IsMildFixedPoint.uniform_frequency_profile
#check BoltzmannSoft.IsMildFixedPoint.uniform_frequency_profile_annulus
#check BoltzmannSoft.IsMildFixedPoint.breakdown
#check BoltzmannSoft.IsMildFixedPoint.left_slope_atBot
#check BoltzmannSoft.IsMildFixedPoint.not_left_differentiable
#check BoltzmannSoft.IsMildFixedPoint.density_diverges
#check BoltzmannSoft.IsMildFixedPoint.stencil_derivative_sign
#check BoltzmannSoft.IsMildFixedPoint.spatial_breakdown
#check BoltzmannSoft.quantitative_difference_uniform
#check BoltzmannSoft.complex_mixed_endpoint_lower_uniform
#check BoltzmannSoft.IsMildFixedPoint.sobolev_breakdown
#check BoltzmannSoft.SpatialSobolevBreakdown.integrable
#check BoltzmannSoft.SpatialSobolevBreakdown.limsup_eq_top

-- Large times and lower dimensions
#check BoltzmannSoft.large_time_obstruction
#check BoltzmannSoft.extended_large_time_obstruction
#check BoltzmannSoft.Plane.planarFocusingStatement_holds
#check BoltzmannSoft.Plane.planarFocusingStatement_ae
#check BoltzmannSoft.Plane.IsMildFixedPoint.uniform_frequency_profile
#check BoltzmannSoft.Plane.envelope_line_estimate_Ici_iff
#check BoltzmannSoft.OneDimensional.collision_eq_zero

-- Standalone statement in Mathlib terms
#check BoltzmannSoft.challenge_statement_ae
#check BoltzmannSoftChallenge.finite_time_focusing
