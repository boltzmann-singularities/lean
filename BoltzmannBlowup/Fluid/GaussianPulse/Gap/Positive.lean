module

public import BoltzmannBlowup.Fluid.GaussianPulse.Gap.Frozen
public import BoltzmannBlowup.Fluid.GaussianPulse.Comparison

/-!
# The axial freezing error for the Gaussian density

§6.2, `eq:diff`. The axial derivative is bounded by a constant times the inverse
axial length. Interpolation against the uniform bound gives a summable
geometric error with spatial exponent $1/120>1/128$.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Gap

open Pulse Lift Paired

private theorem line_variation (n : ℕ) (m : ℝ) (y w : Vel) :
    |line n (m + GaussianPulse.axial w y) - line n m| ≤
      26 * modulus (sc n (-β) * ‖y‖) := by
  refine interpolate (by norm_num) (mul_nonneg (sc_nonneg _ _) (norm_nonneg _))
    (by norm_num) (by norm_num) ?_ ?_
  · have hu (a : ℝ) : |line n a| ≤ 1 := factor_abs_le_one _ _
    exact (abs_sub _ _).trans ((add_le_add (hu _) (hu _)).trans (by norm_num))
  have hb := axialScale_pos n
  have hd (x : ℝ) : ‖fderiv ℝ (line n) x‖ ≤ 26 / axialScale n := by
    exact (line_slope n x).trans (div_le_div_of_nonneg_left (by norm_num) hb
      (le_mul_of_one_le_right hb.le (le_add_of_nonneg_right (sq_nonneg _))))
  have hl := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (line_smooth n).differentiable (by simp) z) (fun z _ => hd z)
    (convex_univ : Convex ℝ _) (mem_univ m) (mem_univ (m + GaussianPulse.axial w y))
  rw [Real.norm_eq_abs, add_sub_cancel_left, Real.norm_eq_abs] at hl
  rw [← sc_inv, ← mul_assoc, ← div_eq_mul_inv]
  exact hl.trans (mul_le_mul_of_nonneg_left (abs_axial w y) (by positivity))

private theorem freeze_cost (n : ℕ) (L : ℝ) (y w : Vel) :
    drop n L y w - (kernel n L 0 w - kernel n L y w) ≤
      26 * modulus (sc n (-β) * ‖y‖) := by
  rw [at_center, kernel, drop]
  have he : ∀ a b c d : ℝ, a * (1 - b) * c - (a * c - a * (b * d)) =
      a * b * (d - c) := by intros; ring
  rw [he]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (ζ_nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_of_le_one_right (ζ_nonneg _) (factor_abs_le_one _ _)).trans (ζ_le_one _))).trans
      (line_variation n _ y w)

/-- The true positive contribution dominates the frozen drop up to a
summable error of smaller order than the target drop. -/
theorem positive_variation (n : ℕ) (L : ℝ) (x w : Vel) :
    sc n (-(exponent true)) * drop n L (sc n 1 • x) w ≤
      sc n (-(exponent true)) * (kernel n L 0 w - kernel n L (sc n 1 • x) w) +
        26 * modulus ‖x‖ * freezeRate n := by
  have h := freeze_cost n L (sc n 1 • x) w
  rw [norm_smul_of_nonneg (sc_nonneg _ _), ← mul_assoc (sc n _), sc_mul,
    modulus_scale _ _ (norm_nonneg x)] at h
  have hs : sc n (-(exponent true)) * sc n ((-β+1)/120) ≤ freezeRate n := by
    rw [sc_mul, freezeRate]
    exact sc_le _ (by norm_num [β,exponent])
  have hm := modulus_nonneg (norm_nonneg x)
  rw [← sub_le_iff_le_add', ← mul_sub]
  refine (mul_le_mul_of_nonneg_left h (sc_nonneg _ _)).trans ?_
  exact le_trans (by ring_nf; exact le_rfl)
    (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 26 * modulus ‖x‖))

end BoltzmannBlowup.Fluid.GaussianPulse.Gap
