module

public import BoltzmannBlowup.Fluid.Gain.Integral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Radial integration of inverse powers

Section 4, `eq:mass` and the proof of `eq:plane`. The lemmas
`inner_power_bound` and `outer_power_bound` integrate the local singularity
and the tail separately. We integrate directly up to the splitting scale
instead of performing a dyadic summation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Real

namespace BoltzmannBlowup.Fluid.Gain

/-- Velocity weights of order above three are integrable. -/
theorem integrable_bracket {j : ℝ} (hj : 3 < j) :
    Integrable (fun z : Vel => bracket z ^ (-j)) := by
  have hd : (Module.finrank ℝ Vel : ℝ) < j := by simpa [Vel] using hj
  have hi : Integrable (fun z : Vel => (1 + ‖z‖ ^ 2) ^ (-j / 2)) :=
    integrable_rpow_neg_one_add_norm_sq hd
  have he (z : Vel) : (1 + ‖z‖ ^ 2) ^ (-j / 2) = bracket z ^ (-j) :=
    Real.rpow_div_two_eq_sqrt (-j) (by positivity)
  simpa only [he] using hi

/-- A uniform constant for a polynomial weight with finite mass. -/
theorem polynomial_mass {j : ℝ} (hj : 3 < j) :
    ∃ C : ℝ, 0 < C ∧ IntegralBound volume (fun z : Vel => bracket z ^ (-j)) C := by
  have hn (z : Vel) : 0 ≤ bracket z ^ (-j) := Real.rpow_nonneg (bracket_pos _).le _
  refine ⟨1 + ∫ z : Vel, bracket z ^ (-j), add_pos_of_pos_of_nonneg zero_lt_one
    (integral_nonneg hn), ?_⟩
  exact IntegralBound.of_nonneg hn (integrable_bracket hj) (le_add_of_nonneg_left zero_le_one)

/-- Inverse radial power on the closed ball, set to zero elsewhere. -/
def innerPower (j R : ℝ) (z : Vel) := if ‖z‖ ≤ R then ‖z‖ ^ (-j) else 0

/-- Inverse radial power outside the closed ball, set to zero elsewhere. -/
def outerPower (j R : ℝ) (z : Vel) := if R < ‖z‖ then ‖z‖ ^ (-j) else 0

/-- The local power is nonnegative, even with the real power convention at zero. -/
theorem inner_power_nonneg (j R : ℝ) (z : Vel) : 0 ≤ innerPower j R z := by
  unfold innerPower
  split <;> positivity

/-- The exterior power is nonnegative. -/
theorem outer_power_nonneg (j R : ℝ) (z : Vel) : 0 ≤ outerPower j R z := by
  unfold outerPower
  split <;> positivity

/-- Measurability of the local power. -/
theorem measurable_inner_power (j R : ℝ) : Measurable (innerPower j R) := by
  unfold innerPower
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    (by fun_prop) measurable_const

/-- Measurability of the exterior power. -/
theorem measurable_outer_power (j R : ℝ) : Measurable (outerPower j R) := by
  unfold outerPower
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
    (by fun_prop) measurable_const

private theorem radial_integral {s : Set ℝ} (hs : MeasurableSet s) {j : ℝ}
    (hi : IntegrableOn (fun r : ℝ => r ^ (2 - j)) (s ∩ Ioi 0)) :
    Integrable (fun z : Vel => s.indicator (fun r => r ^ (-j)) ‖z‖) ∧
    (∫ z : Vel, s.indicator (fun r => r ^ (-j)) ‖z‖) =
      4 * π * ∫ r in s ∩ Ioi (0 : ℝ), r ^ (2 - j) := by
  have hv : volume.real (Metric.ball (0 : Vel) 1) = π * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
      ENNReal.toReal_ofReal (show 0 ≤ π * 4 / 3 by positivity)]
    ring
  let F := s.indicator (fun r => r ^ (-j))
  have he : EqOn (fun r => r ^ 2 * F r) (s.indicator (fun r => r ^ (2 - j))) (Ioi 0) := by
    intro r hr
    by_cases h : r ∈ s
    · simp only [F, indicator_of_mem h, sub_eq_add_neg, Real.rpow_add (mem_Ioi.mp hr),
        Real.rpow_ofNat]
    · simp only [F, indicator_of_notMem h, mul_zero]
  rw [integrable_fun_norm_addHaar (volume : Measure Vel) (f := F),
    integral_fun_norm_addHaar (volume : Measure Vel) F,
    show Module.finrank ℝ Vel = 3 by simp [Vel], hv]
  simp only [show 3 - 1 = (2 : ℕ) by rfl, smul_eq_mul, nsmul_eq_mul]
  rw [integrableOn_congr_fun he measurableSet_Ioi, integrableOn_indicator_iff hs.nullMeasurableSet,
    setIntegral_congr_fun measurableSet_Ioi he, setIntegral_indicator hs, inter_comm (Ioi 0)]
  exact ⟨hi, by push_cast; ring⟩

/-- Local radial integral with its precise dependence on the radius. -/
theorem inner_power_bound {j R : ℝ} (hj : j < 3) (hR : 0 < R) :
    IntegralBound volume (innerPower j R) (4 * π / (3 - j) * R ^ (3 - j)) := by
  have hp : -1 < 2 - j := by linarith
  have hi : IntegrableOn (fun r => r ^ (2 - j)) (Iic R ∩ Ioi (0 : ℝ)) := by
    rw [Iic_inter_Ioi]
    exact (intervalIntegral.intervalIntegrable_rpow' hp).1
  obtain ⟨hi', he⟩ := radial_integral measurableSet_Iic hi
  have he' : (fun z : Vel => (Iic R).indicator (fun r => r ^ (-j)) ‖z‖) = innerPower j R := by
    ext z
    simp only [indicator, mem_Iic, innerPower]
  rw [he'] at hi' he
  refine IntegralBound.of_nonneg (inner_power_nonneg _ _) hi' (le_of_eq ?_)
  rw [he, Iic_inter_Ioi, ← intervalIntegral.integral_of_le hR.le, integral_rpow (Or.inl hp),
    show 2 - j + 1 = 3 - j by ring, Real.zero_rpow (sub_pos.mpr hj).ne']
  ring

/-- Tail integral with its precise dependence on the radius. -/
theorem outer_power_bound {j R : ℝ} (hj : 3 < j) (hR : 0 < R) :
    IntegralBound volume (outerPower j R) (4 * π / (j - 3) * R ^ (3 - j)) := by
  have hp : 2 - j < -1 := by linarith
  have hi : IntegrableOn (fun r => r ^ (2 - j)) (Ioi R ∩ Ioi (0 : ℝ)) := by
    rw [Ioi_inter_Ioi, max_eq_left hR.le]
    exact integrableOn_Ioi_rpow_of_lt hp hR
  obtain ⟨hi', he⟩ := radial_integral measurableSet_Ioi hi
  have he' : (fun z : Vel => (Ioi R).indicator (fun r => r ^ (-j)) ‖z‖) = outerPower j R := by
    ext z
    simp only [indicator, mem_Ioi, outerPower]
  rw [he'] at hi' he
  refine IntegralBound.of_nonneg (outer_power_nonneg _ _) hi' (le_of_eq ?_)
  rw [he, Ioi_inter_Ioi, max_eq_left hR.le, integral_Ioi_rpow_of_lt hp hR,
    show 2 - j + 1 = 3 - j by ring, show j - 3 = -(3 - j) by ring, div_neg]
  ring

end BoltzmannBlowup.Fluid.Gain
