module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# One-dimensional angular integrals in `eq:angular`

In §2 the product of the squared outgoing brackets is S² − b²z².
For p = 3, integrate the original expression directly. For p = 4, use
the manuscript's comparison z² ≤ z and evaluate the resulting integral.
The primitives avoid division by b, so the degenerate case b = 0
requires no exception. Both results concern the scalar integral after
spherical averaging and removal of the logarithmic weight.

§2.2, `eq:angular` (2.4). Main declarations `angular_three`, `angular_four_linear` and
`angular_four`.
-/

@[expose] public section

namespace BoltzmannBlowup

open Set MeasureTheory

private theorem angular_pos {S b z : ℝ} (hΔ : 0 < S ^ 2 - b ^ 2)
    (hz : z ∈ Icc (0 : ℝ) 1) :
    0 < S ^ 2 - b ^ 2 * z ∧ S ^ 2 - b ^ 2 * z ≤ S ^ 2 - b ^ 2 * z ^ 2 := by
  have hsq : z ^ 2 ≤ z := by nlinarith [hz.1, hz.2]
  exact ⟨by linarith only [hΔ, mul_le_mul_of_nonneg_left hz.2 (sq_nonneg b)],
    sub_le_sub_left (mul_le_mul_of_nonneg_left hsq (sq_nonneg b)) _⟩

private theorem angular_three_alg {S b y z : ℝ} (hs : 0 < S) (hy : 0 < y)
    (he : y ^ 2 = S ^ 2 - b ^ 2 * z ^ 2) :
    (1 * y - z * (-(b ^ 2 * (1 * z + z * 1)) / (2 * y))) / y ^ 2 / S ^ 2 =
      1 / y ^ 3 := by
  field_simp
  linarith only [he]

/-- Constant kernel in `eq:angular`. Direct integration gives the exact value with
the original quadratic dependence on z, without the linear majorant. -/
theorem angular_three {S b : ℝ} (hs : 0 < S) (hΔ : 0 < S ^ 2 - b ^ 2) :
    (∫ z in (0 : ℝ)..1, 1 / (Real.sqrt (S ^ 2 - b ^ 2 * z ^ 2)) ^ 3) =
      1 / (S ^ 2 * Real.sqrt (S ^ 2 - b ^ 2)) := by
  have hp (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : 0 < S ^ 2 - b ^ 2 * z ^ 2 :=
    (angular_pos hΔ hz).1.trans_le (angular_pos hΔ hz).2
  let F := fun z : ℝ => z / Real.sqrt (S ^ 2 - b ^ 2 * z ^ 2) / S ^ 2
  have hd : ∀ z ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F (1 / (Real.sqrt (S ^ 2 - b ^ 2 * z ^ 2)) ^ 3) z := by
    rw [uIcc_of_le zero_le_one]
    intro z hz
    have hz' := hasDerivAt_id' z
    have hR : HasDerivAt (fun t : ℝ => S ^ 2 - b ^ 2 * t ^ 2)
        (-(b ^ 2 * (1 * z + z * 1))) z := by
      simp only [sq]
      exact ((hz'.mul hz').const_mul (b * b)).const_sub (S * S)
    have hy := Real.sqrt_pos.mpr (hp z hz)
    rw [← angular_three_alg hs hy (Real.sq_sqrt (hp z hz).le)]
    exact (hz'.fun_div (hR.sqrt (hp z hz).ne') hy.ne').div_const (S ^ 2)
  have hi : IntervalIntegrable
      (fun z : ℝ => 1 / (Real.sqrt (S ^ 2 - b ^ 2 * z ^ 2)) ^ 3) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    have hcont : Continuous (fun z : ℝ => (Real.sqrt (S ^ 2 - b ^ 2 * z ^ 2)) ^ 3) := by fun_prop
    exact continuousOn_const.div hcont.continuousOn
      fun z hz => (pow_pos (Real.sqrt_pos.mpr (hp z hz)) 3).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp only [F, one_pow, mul_one, zero_div, sub_zero]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem angular_four_alg {S b z : ℝ} (hs : 0 < S)
    (hp : 0 < S ^ 2 - b ^ 2 * z) :
    (1 * (S ^ 2 - b ^ 2 * z) - z * (-(b ^ 2 * 1))) / (S ^ 2 - b ^ 2 * z) ^ 2 / S ^ 2 =
      1 / (S ^ 2 - b ^ 2 * z) ^ 2 := by
  field_simp
  ring

/-- Exact integral after the majorisation step for hard spheres in `eq:angular`. -/
theorem angular_four_linear {S b : ℝ} (hs : 0 < S) (hΔ : 0 < S ^ 2 - b ^ 2) :
    (∫ z in (0 : ℝ)..1, 1 / (S ^ 2 - b ^ 2 * z) ^ 2) =
      1 / (S ^ 2 * (S ^ 2 - b ^ 2)) := by
  let F := fun z : ℝ => z / (S ^ 2 - b ^ 2 * z) / S ^ 2
  have hd : ∀ z ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F (1 / (S ^ 2 - b ^ 2 * z) ^ 2) z := by
    rw [uIcc_of_le zero_le_one]
    intro z hz
    have hp := (angular_pos hΔ hz).1
    have hz' := hasDerivAt_id' z
    have hR := (hz'.const_mul (b ^ 2)).const_sub (S ^ 2)
    rw [← angular_four_alg hs hp]
    exact (hz'.fun_div hR hp.ne').div_const (S ^ 2)
  have hi : IntervalIntegrable (fun z : ℝ => 1 / (S ^ 2 - b ^ 2 * z) ^ 2) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    have hcont : Continuous (fun z : ℝ => (S ^ 2 - b ^ 2 * z) ^ 2) := by fun_prop
    exact continuousOn_const.div hcont.continuousOn
      fun z hz => (pow_pos (angular_pos hΔ hz).1 2).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp only [F, mul_one, zero_div, sub_zero]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Hard-sphere bound in `eq:angular`, including the comparison with the linear
denominator on the entire angular interval. -/
theorem angular_four {S b : ℝ} (hs : 0 < S) (hΔ : 0 < S ^ 2 - b ^ 2) :
    (∫ z in (0 : ℝ)..1, 1 / (S ^ 2 - b ^ 2 * z ^ 2) ^ 2) ≤
      1 / (S ^ 2 * (S ^ 2 - b ^ 2)) := by
  rw [← angular_four_linear hs hΔ]
  apply intervalIntegral.integral_mono_on zero_le_one
  · apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    have hcont : Continuous (fun z : ℝ => (S ^ 2 - b ^ 2 * z ^ 2) ^ 2) := by fun_prop
    exact continuousOn_const.div hcont.continuousOn fun z hz =>
      (pow_pos ((angular_pos hΔ hz).1.trans_le (angular_pos hΔ hz).2) 2).ne'
  · apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    have hcont : Continuous (fun z : ℝ => (S ^ 2 - b ^ 2 * z) ^ 2) := by fun_prop
    exact continuousOn_const.div hcont.continuousOn
      fun z hz => (pow_pos (angular_pos hΔ hz).1 2).ne'
  · intro z hz
    obtain ⟨hp, hle⟩ := angular_pos hΔ hz
    exact one_div_le_one_div_of_le (pow_pos hp 2) (pow_le_pow_left₀ hp.le hle 2)

end BoltzmannBlowup
