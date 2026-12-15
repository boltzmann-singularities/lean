module

public import BoltzmannBlowup
public import Solution

/-!
# Selected declarations for the fluid manuscript

Theorem 1 (`th:main`), Remarks 2–4, the main estimates used in the proof
and the statement compared with `Challenge.lean`. The complete dependency
audit is in `BoltzmannBlowup.AxiomAudit`.
-/

-- Theorem 1 (`th:main`), fixed velocity in the two limits
#check BoltzmannBlowup.Fluid.FluidStatement
#check BoltzmannBlowup.Fluid.GaussianPulse.global_classical_compact
#check BoltzmannBlowup.Fluid.GaussianPulse.fluid_statement
#check BoltzmannBlowup.Fluid.fluidStatement_holds
#check BoltzmannBlowup.Fluid.global_classical_compact
#check BoltzmannBlowup.Fluid.GlobalStatement
#check BoltzmannBlowup.Fluid.globalStatement_holds

-- Construction for Theorem 1 and Remark 2, (3.1), (3.4) and (5.1)
#check BoltzmannBlowup.Fluid.GaussianPulse.exact_construction
#check BoltzmannBlowup.Fluid.GaussianPulse.ExactConstruction.shell_formula
#check BoltzmannBlowup.Fluid.GaussianPulse.series_formula
#check BoltzmannBlowup.Fluid.GaussianPulse.SelectedDatum
#check BoltzmannBlowup.Fluid.GaussianPulse.UpperCuts

-- Initial data and classical equation (1.1)
#check BoltzmannBlowup.Fluid.Initial
#check BoltzmannBlowup.Fluid.ClassicalSolution
#check BoltzmannBlowup.Fluid.perturbed_initial
#check BoltzmannBlowup.Fluid.perturbed_classical
#check BoltzmannBlowup.Fluid.ClassicalSolution.pde

-- Theorem 1(i), strong trace and entropy equality
#check BoltzmannBlowup.Fluid.PreparedFamily
#check BoltzmannBlowup.Fluid.Moments.Trace
#check BoltzmannBlowup.Fluid.Moments.perturbation

-- Theorem 1(i), entropy and weighted initial limits
#check BoltzmannBlowup.Fluid.GaussianPulse.ExactConstruction.small_entropy
#check BoltzmannBlowup.Fluid.Small.combined
#check BoltzmannBlowup.Fluid.ready
#check BoltzmannBlowup.Fluid.prepared
#check BoltzmannBlowup.Fluid.Parabolic.preparation

-- Theorem 1(ii), uniform convergence for every earlier closed slab
#check BoltzmannBlowup.Fluid.Parabolic.uniform
#check BoltzmannBlowup.Fluid.GaussianPulse.eventual_scale
#check BoltzmannBlowup.Fluid.GaussianPulse.Selection.conclusion
#check BoltzmannBlowup.Fluid.eventual_stage
#check BoltzmannBlowup.Fluid.Diagonal.conclusion

-- Theorem 1(iii), (1.3) (`eq:match`)
#check BoltzmannBlowup.Fluid.Current.comparison_of_free
#check BoltzmannBlowup.Fluid.GaussianPulse.matching
#check BoltzmannBlowup.Fluid.Current.comparison
#check BoltzmannBlowup.Fluid.Current.Output.matches
#check BoltzmannBlowup.Fluid.Matches.matrix_graph
#check BoltzmannBlowup.Fluid.Matches.matrix_rate

-- Theorem 1(iv), first choice
#check BoltzmannBlowup.Fluid.concentrates_of_free
#check BoltzmannBlowup.Fluid.concentrates
#check BoltzmannBlowup.Fluid.FocusTrace.Result.concentration_rates

-- Theorem 1(iv), second choice
#check BoltzmannBlowup.Fluid.bounded_density_of_rate
#check BoltzmannBlowup.Fluid.bounded_density
#check BoltzmannBlowup.Fluid.BoundedDensity.quotient_graph
#check BoltzmannBlowup.Fluid.AxisUnbounded.third

-- Final sentence of Theorem 1
#check BoltzmannBlowup.Fluid.SmoothThrough
#check BoltzmannBlowup.Fluid.through_zero
#check BoltzmannBlowup.Fluid.Diagonal.regular

-- Remark 2, independent target
#check BoltzmannBlowup.Fluid.Registry.independent_open
#check BoltzmannBlowup.Fluid.Registry.weak_open
#check BoltzmannBlowup.Fluid.GaussianPulse.global_independent
#check BoltzmannBlowup.Fluid.independent
#check BoltzmannBlowup.Fluid.global_independent_compact
#check BoltzmannBlowup.Fluid.independent_rough
#check BoltzmannBlowup.Fluid.global_rough_compact

-- Remark 2, explicit example with zero fluid velocity
#check BoltzmannBlowup.Fluid.GaussianPulse.global_unconditional
#check BoltzmannBlowup.Fluid.Example.swirl_nonzero
#check BoltzmannBlowup.Fluid.unconditional
#check BoltzmannBlowup.Fluid.global_unconditional
#check BoltzmannBlowup.Fluid.unconditional_small_entropy

-- Application after Remark 2
#check BoltzmannBlowup.Fluid.GaussianPulse.global_application
#check BoltzmannBlowup.Fluid.AlpogeBuckmaster.compact_hypothesis
#check BoltzmannBlowup.Fluid.application
#check BoltzmannBlowup.Fluid.conditional_example
#check BoltzmannBlowup.Fluid.global_application

-- Remark 3, quantitative breakdown
#check BoltzmannBlowup.Fluid.GaussianPulse.unit_rate_series
#check BoltzmannBlowup.Fluid.SecondDerivativeRate
#check BoltzmannBlowup.Fluid.rate_of_windows
#check BoltzmannBlowup.Fluid.spatial_breakdown

-- Remark 3, mild continuation and uniqueness
#check BoltzmannBlowup.Fluid.perturbed_continued
#check BoltzmannBlowup.Fluid.Uniqueness.unique
#check BoltzmannBlowup.Fluid.Uniqueness.perturbation_unique

-- Remark 4, continuation
#check BoltzmannBlowup.Fluid.GaussianPulse.Realization.global
#check BoltzmannBlowup.Fluid.Global.continuation
#check BoltzmannBlowup.Fluid.GlobalFamily
#check BoltzmannBlowup.Fluid.GlobalDiagonal

-- Remark 4, Leray limit
#check BoltzmannBlowup.Fluid.GaussianPulse.Selection.global_selection_with
#check BoltzmannBlowup.Fluid.GaussianPulse.GlobalWitnesses.singular_data
#check BoltzmannBlowup.Fluid.GaussianPulse.GlobalSelection.conclusion
#check BoltzmannBlowup.Fluid.Diagonal.global_diagonal
#check BoltzmannBlowup.Fluid.GlobalDiagonal.conclusion
#check BoltzmannBlowup.Fluid.GlobalConclusion

-- Standalone comparison predicates
#check BoltzmannBlowup.Fluid.Registry.flow
#check BoltzmannBlowup.Fluid.Registry.compact
#check BoltzmannBlowup.Fluid.Registry.gaussian_trace
#check BoltzmannBlowup.Fluid.Registry.gaussian_prescribed
#check BoltzmannBlowup.Fluid.Registry.gaussian_conclusion
#check BoltzmannBlowup.Fluid.Registry.leray
#check BoltzmannBlowup.Fluid.Registry.singularTrace
#check BoltzmannBlowup.Fluid.Registry.prescribed

-- Standalone fluid results
#check BoltzmannBlowup.Fluid.Registry.same_field
#check BoltzmannBlowup.Fluid.Registry.independent
#check BoltzmannBlowup.Fluid.Registry.weak
#check BoltzmannBlowup.Fluid.Registry.example_zero
#check BoltzmannBlowup.Fluid.Registry.application
#check BoltzmannBlowup.Fluid.Registry.unique

-- Standalone comparison target
#check BoltzmannBlowupChallenge.finite_time_singularities
