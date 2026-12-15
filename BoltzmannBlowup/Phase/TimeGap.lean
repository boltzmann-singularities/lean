module

public import BoltzmannBlowup.Phase.TimeTransport
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Squared Fourier differences under small shears

In the H^s argument of Theorem 1 (`theo:main`, §2.5), a moving translate
need not have a common pointwise majorant. We split the squared difference
of a and b into two upper bounds. One is at most 4‖a‖² and the other at
most 4‖b‖². Each part after its own change of variables can be treated by
dominated convergence.

Main declarations `part_split`, `error_integrable` and `error_tendsto`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Topology

namespace BoltzmannBlowup

/-- The phase-space Fourier weight is nonnegative at every order. -/
theorem phaseWeight_nonneg (s : ℝ) (p : Vel × Vel) : 0 ≤ phaseWeight s p := by
  unfold phaseWeight
  positivity

/-- The squared weighted distance of two phase Fourier representatives,
before integration in both frequency variables. -/
def phaseGapDensity (s : ℝ) (F G : Vel × Vel → ℂ) (p : Vel × Vel) : ℝ :=
  phaseWeight s p * ‖F p - G p‖ ^ 2

/-- Nonnegativity of the squared distance density. -/
theorem phaseGapDensity_nonneg (s : ℝ) (F G : Vel × Vel → ℂ) (p : Vel × Vel) :
    0 ≤ phaseGapDensity s F G p :=
  mul_nonneg (phaseWeight_nonneg _ _) (sq_nonneg _)

/-- Upper estimate on differences by a sum of squares. -/
theorem phase_norm_sub_sq (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  nlinarith only [sq_nonneg (‖a‖ - ‖b‖)]

/-- A squared Sobolev distance is integrable for two finite-energy
Fourier representatives. -/
theorem phase_gap_integrable {s : ℝ} {F G : Vel × Vel → ℂ}
    (hm : Measurable F) (hn : Measurable G)
    (hi : Integrable (fun p => phaseWeight s p * ‖F p‖ ^ 2) (volume.prod volume))
    (hj : Integrable (fun p => phaseWeight s p * ‖G p‖ ^ 2) (volume.prod volume)) :
    Integrable (phaseGapDensity s F G) (volume.prod volume) := by
  have hw : Measurable (phaseGapDensity s F G) := by
    unfold phaseGapDensity phaseWeight
    fun_prop
  refine ((hi.add hj).const_mul 2).mono' hw.aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (phaseGapDensity_nonneg _ _ _ _)]
  change phaseWeight s p * ‖F p - G p‖ ^ 2 ≤
    2 * (phaseWeight s p * ‖F p‖ ^ 2 + phaseWeight s p * ‖G p‖ ^ 2)
  rw [← mul_add, mul_left_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (phase_norm_sub_sq _ _) (phaseWeight_nonneg _ _)

namespace PhaseTime

/-- One of the two terms in the symmetric bound for squared differences. -/
def part (a b : ℂ) : ℝ := min (‖a - b‖ ^ 2) (4 * ‖a‖ ^ 2)

/-- Each part is nonnegative. -/
theorem part_nonneg (a b : ℂ) : 0 ≤ part a b :=
  le_min (sq_nonneg _) (by positivity)

/-- At least one part retains the full squared difference. -/
theorem part_split (a b : ℂ) : ‖a - b‖ ^ 2 ≤ part a b + part b a := by
  rcases le_total ‖a‖ ‖b‖ with h | h
  · have hq : ‖b - a‖ ^ 2 ≤ 4 * ‖b‖ ^ 2 := by
      nlinarith only [phase_norm_sub_sq b a, pow_le_pow_left₀ (norm_nonneg _) h 2]
    refine le_add_of_nonneg_of_le (part_nonneg _ _) ?_
    rw [part, min_eq_left hq, norm_sub_rev]
  · have hq : ‖a - b‖ ^ 2 ≤ 4 * ‖a‖ ^ 2 := by
      nlinarith only [phase_norm_sub_sq a b, pow_le_pow_left₀ (norm_nonneg _) h 2]
    refine le_add_of_le_of_nonneg ?_ (part_nonneg _ _)
    rw [part, min_eq_left hq]

/-- The weighted part whose first argument is fixed in frequency. -/
def errorDensity (s : ℝ) (F : Vel × Vel → ℂ) (u : ℝ) (p : Vel × Vel) : ℝ :=
  phaseWeight s p * part (F p) (F (phaseDrift u p))

private theorem density_bound (s : ℝ) (F : Vel × Vel → ℂ) (u : ℝ) (p : Vel × Vel) :
    ‖errorDensity s F u p‖ ≤ 4 * (phaseWeight s p * ‖F p‖ ^ 2) := by
  unfold errorDensity
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (phaseWeight_nonneg _ _) (part_nonneg _ _)), mul_left_comm (4 : ℝ)]
  exact mul_le_mul_of_nonneg_left (min_le_right _ _) (phaseWeight_nonneg _ _)

/-- An integrable majorant independent of the time step controls this part. -/
theorem error_integrable {s : ℝ} {F : Vel × Vel → ℂ} (hc : Continuous F)
    (hi : Integrable (fun p => phaseWeight s p * ‖F p‖ ^ 2) (volume.prod volume)) (u : ℝ) :
    Integrable (errorDensity s F u) (volume.prod volume) := by
  have hm : Measurable (errorDensity s F u) := by
    have hf := hc.measurable
    unfold errorDensity phaseWeight part phaseDrift
    fun_prop
  exact (hi.const_mul 4).mono' hm.aestronglyMeasurable
    (Eventually.of_forall (density_bound s F u))

/-- The integral of this part tends to zero as the time step shrinks. -/
theorem error_tendsto {s : ℝ} {F : Vel × Vel → ℂ} (hc : Continuous F)
    (hi : Integrable (fun p => phaseWeight s p * ‖F p‖ ^ 2) (volume.prod volume)) :
    Tendsto (fun u => ∫ p, errorDensity s F u p ∂volume.prod volume) (𝓝 0) (𝓝 0) := by
  have hz : (∫ _ : Vel × Vel, (0 : ℝ) ∂volume.prod volume) = 0 := integral_zero _ _
  rw [← hz]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p => 4 * (phaseWeight s p * ‖F p‖ ^ 2))
    (Eventually.of_forall fun u => (error_integrable hc hi u).aestronglyMeasurable)
    (Eventually.of_forall fun u => Eventually.of_forall (density_bound s F u)) (hi.const_mul 4)
    (Eventually.of_forall fun p => ?_)
  have hcont : Continuous (fun u => errorDensity s F u p) := by
    unfold errorDensity part phaseDrift
    fun_prop
  have he : errorDensity s F 0 p = 0 := by
    rw [errorDensity, phaseDrift_zero, part, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
      min_eq_left (by positivity), mul_zero]
  simpa only [hz, he] using hcont.tendsto 0

end PhaseTime
end BoltzmannBlowup
