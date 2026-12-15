module

public import BoltzmannBlowup.Conventions
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Finite collision frequency before focusing

Section 2, upper estimate `eq:bounds`, restricted to the spatial origin.
The gain in decay comes from the transported Gaussian. At time one its
coefficient vanishes, so this argument applies strictly before the focus.
The free solution satisfies the hypotheses directly by `eq:datum`.

§2.6, `eq:sing` (1.3). Main declarations `free_measurable`, `free_envelope` and
`free_integrable`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace BoltzmannBlowup

/-- For every γ in [0,1] the velocity profile absorbs the speed factor. -/
theorem speed_profile_le_one (k : Kernel) (w : Vel) :
    speed k w * profile k w ≤ 1 := by
  have hb : 1 ≤ bracket w := by
    unfold bracket
    exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hb₀ : 0 < bracket w := zero_lt_one.trans_le hb
  have hw : ‖w‖ ≤ bracket w :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
  have hs : speed k w ≤ bracket w ^ degree k :=
    (Real.rpow_le_rpow (norm_nonneg w) hw k.nonneg).trans
      (Real.rpow_le_rpow_of_exponent_le hb (show k.γ ≤ degree k by unfold degree; linarith))
  have hlog : 1 ≤ Real.log (Real.exp 1 + bracket w) := by
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right hb₀.le)
  have hL := Real.one_le_rpow hlog (show (0 : ℝ) ≤ 9/10 by norm_num)
  have hp := Real.rpow_pos_of_pos hb₀ (degree k)
  have hd := mul_pos hp (zero_lt_one.trans_le hL)
  rw [profile, mul_one_div, div_le_iff₀ hd, one_mul]
  exact hs.trans (le_mul_of_one_le_right hp.le hL)

/-- The Gaussian at the spatial origin is integrable on velocity space
for each fixed time strictly before the focus. -/
theorem integrable_focusing_gaussian {t : ℝ} (ht : t < 1) :
    Integrable (fun w : Vel => Real.exp (-(‖(1 - t) • w‖ ^ 2))) := by
  have hb : 0 < (1 - t) ^ 2 := pow_pos (sub_pos.mpr ht) 2
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (b := ((1 - t) ^ 2 : ℝ)) hb 0 (0 : Vel)
  simpa only [Complex.norm_exp, zero_mul, add_zero, ← Complex.ofReal_pow,
    ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_mul] using h.norm

/-- The upper half of `eq:bounds` and measurability give a genuine Bochner
integral for the loss frequency at zero velocity, for each t < 1. -/
theorem integrable_of_envelope (k : Kernel) (f : Gas) {d t : ℝ} (hd : 0 < d)
    (ht : t < 1) (hm : Measurable (f t 0)) (hn : ∀ w, 0 ≤ f t 0 w)
    (hu : ∀ w, f t 0 w ≤ 2 * d * profile k w * Real.exp (-(‖(1 - t) • w‖ ^ 2))) :
    Integrable (fun w => speed k w * f t 0 w) := by
  have hs := speed_measurable k
  refine ((integrable_focusing_gaussian ht).const_mul (2 * d)).mono'
    (hs.mul hm).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  have hspeed : 0 ≤ speed k w := Real.rpow_nonneg (norm_nonneg w) _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hspeed (hn w))]
  refine (mul_le_mul_of_nonneg_left (hu w) hspeed).trans ?_
  calc
    _ = (2 * d * Real.exp (-(‖(1 - t) • w‖ ^ 2))) * (speed k w * profile k w) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (speed_profile_le_one k w)

/-- Velocity measurability of the freely transported datum. -/
theorem free_measurable (k : Kernel) (d t : ℝ) : Measurable (free k d t 0) := by
  change Measurable (fun w : Vel => free k d t 0 w)
  simp only [free, datum, profile, width, bracket]
  fun_prop

/-- At the origin the extra width in `eq:datum` can only reduce the free profile. -/
theorem free_envelope (k : Kernel) {d : ℝ} (hd : 0 < d) (t : ℝ) (w : Vel) :
    free k d t 0 w ≤ 2 * d * profile k w * Real.exp (-(‖(1 - t) • w‖ ^ 2)) := by
  have h : (0 : Vel) - t • w + w = (1 - t) • w := by
    rw [zero_sub, sub_smul, one_smul, sub_eq_add_neg, add_comm]
  rw [free, datum, h]
  refine mul_le_mul (mul_le_mul_of_nonneg_right (by linarith : d ≤ 2 * d)
    (profile_pos k w).le) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    (mul_nonneg (by positivity) (profile_pos k w).le)
  exact neg_le_neg (le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _)))

/-- The free frequency is finite at every time before the focus. -/
theorem free_integrable (k : Kernel) {d t : ℝ} (hd : 0 < d) (ht : t < 1) :
    Integrable (fun w => speed k w * free k d t 0 w) :=
  integrable_of_envelope k (free k d) hd ht (free_measurable k d t)
    (fun w => (datum_pos hd k (0 - t • w) w).le) (free_envelope k hd t)

end BoltzmannBlowup
