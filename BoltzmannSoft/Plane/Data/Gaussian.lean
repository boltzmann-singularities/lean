module

public import BoltzmannSoft.Plane.Conventions
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Gaussian integrability

The width in (1.2), `eq:datum`, is positive. The free Gaussian in
§2.1, `eq:line`, has integrable velocity slices for each time away
from the focus. See `width_pos` and `integrable_focusing_gaussian_ne`.

This is the two-dimensional case of Remark 4, at the end of §2.6.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace BoltzmannSoft.Plane

/-- Neither factor in the concentration scale is less than one. -/
theorem width_ge_one (k : Kernel) (w : Vel) : 1 ≤ width k w := by
  have hb : 1 ≤ bracket w := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hln : 1 ≤ Real.log (Real.exp 1 + bracket w) := by
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right (zero_le_one.trans hb))
  exact one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hb (widthExponent_pos k).le)
    (Real.one_le_rpow hln (by norm_num : (0 : ℝ) ≤ 1 / 16))

/-- Strict positivity of the spatial concentration parameter. -/
theorem width_pos (k : Kernel) (v : Vel) : 0 < width k v := by
  have hb : 0 < bracket v := by unfold bracket; positivity
  have hl : 0 < Real.log (Real.exp 1 + bracket v) :=
    Real.log_pos (by linarith only [Real.one_lt_exp_iff.mpr (zero_lt_one : (0 : ℝ) < 1), hb])
  unfold width
  positivity

/-- The Gaussian at the spatial origin is integrable on velocity space
at every time except the focus. -/
theorem integrable_focusing_gaussian_ne {t : ℝ} (ht : t ≠ 1) :
    Integrable (fun w : Vel => Real.exp (-(‖(1 - t) • w‖ ^ 2))) := by
  have hb : 0 < (1 - t) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ht.symm)
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (b := ((1 - t) ^ 2 : ℝ)) hb 0 (0 : Vel)
  simpa only [Complex.norm_exp, zero_mul, add_zero, ← Complex.ofReal_pow,
    ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_mul] using h.norm

/-- Gaussian integrability before focusing. -/
theorem integrable_focusing_gaussian {t : ℝ} (ht : t < 1) :
    Integrable (fun w : Vel => Real.exp (-(‖(1 - t) • w‖ ^ 2))) :=
  integrable_focusing_gaussian_ne ht.ne

end BoltzmannSoft.Plane
