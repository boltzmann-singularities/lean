module

public import Boltzmann.Data.Gaussian
public import Boltzmann.Data.Tail
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The exact energy threshold

For the tilted Gaussian in `eq:data` (1.2) the integral in position at fixed
velocity is precisely π^(3/2) times the peak. Thus the energy is finite exactly
for p > 5, and more generally the nth absolute velocity moment is finite exactly
for p > n+3. We prove this for every free-transport time, since translation does
not change the spatial integral.

The exact integral is `integral_free_spatial`. The criteria are
`integrable_free_moment_iff`, `datum_mass_iff` and `datum_energy_iff`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Filter
open scoped Real

/-- The spatial integral of the normalised-height Gaussian. -/
theorem integral_gaussian :
    (∫ x : Vel, Real.exp (-(‖x‖ ^ 2))) = π ^ (3 / 2 : ℝ) := by
  simpa [Vel] using GaussianFourier.integral_rexp_neg_mul_sq_norm
    (V := Vel) (show (0 : ℝ) < 1 by norm_num)

/-- Integrability of the Gaussian used above. -/
theorem integrable_gaussian : Integrable (fun x : Vel => Real.exp (-(‖x‖ ^ 2))) := by
  by_contra h
  have hi := integral_gaussian
  rw [integral_undef h] at hi
  exact (show 0 < π ^ (3 / 2 : ℝ) by positivity).ne hi

/-- Every spatial slice is integrable regardless of the velocity exponent. -/
theorem integrable_free_spatial (p ε t : ℝ) (v : Vel) :
    Integrable (fun x => free p ε t x v) := by
  simp only [free_completed_square, Y, add_assoc]
  exact (integrable_gaussian.comp_add_right ((1 - t) • v + shift p v)).const_mul _

/-- Exact integral in position, with no dependence on the transport time. -/
theorem integral_free_spatial (p ε t : ℝ) (v : Vel) :
    (∫ x, free p ε t x v) = peak p ε v * π ^ (3 / 2 : ℝ) := by
  simp only [free_completed_square, Y, add_assoc]
  rw [integral_const_mul, integral_add_right_eq_self
    (fun x : Vel => Real.exp (-(‖x‖ ^ 2))) ((1 - t) • v + shift p v), integral_gaussian]

private theorem integrable_peak_moment_iff (p : ℝ) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    Integrable (fun v => ‖v‖ ^ n * peak p ε v) ↔ (n : ℝ) + 3 < p := by
  rw [← integrable_moment_bracket_rpow_neg_iff]
  constructor
  · intro h
    apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hε.ne') _).mp
    refine h.mono' (by unfold bracket; fun_prop) (Eventually.of_forall fun v => ?_)
    have hv := bracket_pos v
    rw [Real.norm_of_nonneg (by positivity), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (peak_bounds p hε.le v).1 (by positivity)
  · intro h
    refine (h.const_mul (ε * Real.exp (tilt p ^ 2 / 4))).mono' ?_
      (Eventually.of_forall fun v => ?_)
    · unfold peak shift bracket
      fun_prop
    · have hv := bracket_pos v
      have hpeak : 0 ≤ peak p ε v := by unfold peak; positivity
      rw [Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (peak_bounds p hε.le v).2
        (show 0 ≤ ‖v‖ ^ n by positivity)).trans_eq (by ring)

/-- The velocity moment condition, with the full spatial integral included. -/
theorem integrable_free_moment_iff (p : ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) (n : ℕ) :
    Integrable (fun z : Vel × Vel => ‖z.2‖ ^ n * free p ε t z.1 z.2) ↔ (n : ℝ) + 3 < p := by
  have hm : Measurable (fun z : Vel × Vel => ‖z.2‖ ^ n * free p ε t z.1 z.2) := by
    unfold free Y bracket
    fun_prop
  have he (v : Vel) :
      (∫ x, ‖‖v‖ ^ n * free p ε t x v‖) = ‖v‖ ^ n * peak p ε v * π ^ (3 / 2 : ℝ) := by
    have hnn (x : Vel) : 0 ≤ ‖v‖ ^ n * free p ε t x v :=
      mul_nonneg (by positivity) (free_pos p hε t x v).le
    simp_rw [Real.norm_of_nonneg (hnn _)]
    rw [integral_const_mul, integral_free_spatial, mul_assoc]
  rw [Measure.volume_eq_prod, integrable_prod_iff' hm.aestronglyMeasurable]
  have hs : ∀ᵐ v : Vel, Integrable (fun x => ‖v‖ ^ n * free p ε t x v) :=
    Eventually.of_forall fun v => (integrable_free_spatial p ε t v).const_mul _
  simp only [hs, true_and, he]
  exact (integrable_mul_const_iff
    (isUnit_iff_ne_zero.mpr (show π ^ (3 / 2 : ℝ) ≠ 0 by positivity)) _).trans
    (integrable_peak_moment_iff p hε n)

/-- Finite energy of the prescribed initial datum is equivalent to the strict
condition p > 5, even at the endpoint p = 5. -/
theorem datum_energy_iff (p : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun z : Vel × Vel => ‖z.2‖ ^ 2 * datum p ε z.1 z.2) ↔ 5 < p := by
  simpa [datum, show (2 : ℝ) + 3 = 5 by norm_num] using integrable_free_moment_iff p hε 0 2

/-- The analogous condition for the total mass. -/
theorem datum_mass_iff (p : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun z : Vel × Vel => datum p ε z.1 z.2) ↔ 3 < p := by
  simpa [datum] using integrable_free_moment_iff p hε 0 0

end Boltzmann
