module

public import Boltzmann
public import Solution

/-!
# Public statements of the focusing formalisation

The headline comparison is in physical scattering angles, and the
library statement uses the tangent of the half-angle. The remaining
commands follow the numbered assertions from `theo:main` to
`sec:consequences`. For the complete axiom report use
`Boltzmann/AxiomAudit.lean`.
-/

-- Theorem 1 and the two results of §6.
#check BoltzmannChallenge.finite_time_focusing
#check Boltzmann.challenge_statement
#check Boltzmann.focusingTheorem_holds
#check Boltzmann.focusing_holds
#check Boltzmann.focusingWithUniqueness_holds
#check Boltzmann.focusing_nonempty
#check Boltzmann.schwartzApproximation_holds
#check Boltzmann.schwartzDiagonal_holds

-- Section 1. The law, datum, solution class and first singular order.
#check Boltzmann.AngularLaw.nonempty
#check Boltzmann.AngularLaw.exists_representative
#check Boltzmann.AngularLaw.folded_eq
#check Boltzmann.AngularLaw.unitCutoff
#check Boltzmann.AngularLaw.power
#check Boltzmann.AngularLaw.μ_eq
#check Boltzmann.datum_analytic
#check Boltzmann.datum_energy_iff
#check Boltzmann.datum_local_gaussian
#check Boltzmann.datum_integrals
#check Boltzmann.Parameters.firstOrder
#check Boltzmann.Parameters.k_eq_zero_iff
#check Boltzmann.quarter_rate_maxwell
#check Boltzmann.quarter_rate_hard
#check Boltzmann.hard_sphere_order
#check Boltzmann.order_seven
#check Boltzmann.FocusingSolution.first_derivative_iff
#check Boltzmann.FocusingSolution.sharp_order
#check Boltzmann.FocusingSolution.eulerian
#check Boltzmann.FocusingSolution.eulerian_focus

-- Section 2. The singularity, averaged estimates and sharp thresholds.
#check Boltzmann.scatteringIntegral_angle
#check Boltzmann.finiteScattering_angle
#check Boltzmann.scatteringIntegral_eq_carleman
#check Boltzmann.carleman_power
#check Boltzmann.Angular.profile_slow_explicit
#check Boltzmann.Angular.free_slow_explicit
#check Boltzmann.Angular.slow_sign
#check Boltzmann.Fast.collision_blowup
#check Boltzmann.radialKernel_comparison_space
#check Boltzmann.Fast.blowup
#check Boltzmann.Blowup.uniform_atBot
#check Boltzmann.Blowup.phaseMean_estimate
#check Boltzmann.Blowup.pointwise_modulus
#check Boltzmann.FocusingSolution.mean_threshold
#check Boltzmann.FocusingTheorem.halfPower

-- Section 3. Geometry estimates and characteristic integration.
#check Boltzmann.Geometry.geometryEstimates_holds
#check Boltzmann.Geometry.characteristicBounds_holds
#check Boltzmann.transportWeight_collisionWeight

-- Section 4. Full-slab regularisation and order-independent smallness.
#check Boltzmann.exists_regularized
#check Boltzmann.Regularized.smoothSlab
#check Boltzmann.Cutoff.uniform
#check Boltzmann.noncutoff_principal
#check Boltzmann.Noncutoff.uniform
#check Boltzmann.uniform_estimates
#check Boltzmann.proposition_uniform
#check Boltzmann.UniformEstimates.sequence

-- Section 5. Passage to the limit, conservation and mixed derivatives.
#check Boltzmann.UniformWords.compactness
#check Boltzmann.UniformEstimates.construct
#check Boltzmann.UniformPhaseLimit.solves
#check Boltzmann.Solves.symmetric
#check Boltzmann.Solves.tendsto_symmetric
#check Boltzmann.UniformPhaseLimit.conservative
#check Boltzmann.UniformPhaseLimit.integral_bounds
#check Boltzmann.UniformPhaseLimit.density_bounds
#check Boltzmann.UniformPhaseLimit.sobolev
#check Boltzmann.UniformPhaseLimit.strong_sobolev
#check Boltzmann.ContinuousSobolev.continuous_toL2
#check Boltzmann.UniformPhaseLimit.rapid_H
#check Boltzmann.Solves.positive_off_focus
#check Boltzmann.Fast.smooth_off_focus
#check Boltzmann.Fast.regularity
#check Boltzmann.UniformPhaseLimit.classical_through
#check Boltzmann.PhaseRegular.slabD_chain
#check Boltzmann.PhaseRegular.mixed_contDiffOn

-- Section 6. Uniqueness and Schwartz solutions.
#check Boltzmann.unique_of_wordEstimates
#check Boltzmann.UniqueSolution.eq_of_scattering
#check Boltzmann.UniqueSolution.physical
#check Boltzmann.Fast.classical_slab
#check Boltzmann.Solves.rapid_time
#check Boltzmann.Fast.blowup_truncated
#check Boltzmann.SchwartzApproximation.sequence
#check Boltzmann.SchwartzApproximation.physical

-- Geometric normalisation, the Fourier isometry and sharp joint regularity.
#check Boltzmann.Area.lintegral_sphere
#check Boltzmann.Area.lintegral_symmetrised
#check Boltzmann.AngularLaw.lintegral_original_jump
#check Boltzmann.memSobolev_iff_plancherel
#check Boltzmann.continuousSobolev_iff_plancherel
#check Boltzmann.FocusingSolution.exact_joint_order
#check Boltzmann.firstOrder_isLeast

-- Theorem 1 instantiated at concrete collision laws and exponents.
#check Boltzmann.HardSpheres.focusing
#check Boltzmann.HardSpheres.no_left_third
#check Boltzmann.first_derivative_example
#check Boltzmann.maxwell_example
#check Boltzmann.double_log_example
#check Boltzmann.seventh_order_example

-- Additional assertions in §§1, 4, 5 and 6.
#check Boltzmann.KineticCompression.classical
#check Boltzmann.KineticCompression.total_mass
#check Boltzmann.KineticCompression.no_uniform_density
#check Boltzmann.datum_velocitySup_lt_top_iff
#check Boltzmann.focusing_velocity_weights
#check Boltzmann.bilinear_words_integrable
#check Boltzmann.bilinear_words_integrable_vector
#check Boltzmann.Constructed.sources_locallyUniformly
#check Boltzmann.eq_of_physical_characteristics
#check Boltzmann.eq_on_initial_interval
#check Boltzmann.Povzner.meanJump_H_abs
#check Boltzmann.Povzner.angularJump_H_nonpos
#check Boltzmann.Povzner.angularJump_V_nonpos

-- The original differential cross section on the full sphere.
#check Boltzmann.Spherical.angularIdentity
#check Boltzmann.Spherical.signedIdentity
#check Boltzmann.Spherical.finite_iff
#check Boltzmann.Spherical.Q_eq
#check Boltzmann.Spherical.agreement
#check Boltzmann.Spherical.Agreement.focusing_iff
#check Boltzmann.Spherical.Agreement.schwartz_iff
#check Boltzmann.Spherical.finite_time_focusing
#check Boltzmann.Spherical.exists_full_sphere
#check Boltzmann.HardSpheres.value_iff
#check Boltzmann.HardSpheres.full_sphere_focusing
#check Boltzmann.HardSpheres.classical_focusing
