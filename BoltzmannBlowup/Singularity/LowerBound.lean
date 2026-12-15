module

public import BoltzmannBlowup.Singularity.Nonlinear
public import BoltzmannBlowup.Profile.GaussianCutoff
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The lower barrier at the origin

Section 2.6 starts the proof of (1.3), `eq:sing`, by restricting the
velocity integral to 2 ≤ |w| ≤ (1−t)⁻¹ᐟ². Theorem
`IsMildFixedPoint.shell_lower` bounds the solution from below on this
entire shell. `origin_mass_lower` accounts for the radial powers in the
integral. All constants here are independent of the exponent γ.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Real Set Topology

namespace BoltzmannBlowup

/-- A common lower bound for the damping of the free term in (2.6). -/
def barrierFactor : ℝ := exp (-(SmallData.lineConstant * (2 * SmallData.threshold)))

/-- Positivity of the uniform damping factor. -/
theorem barrier_factor_pos : 0 < barrierFactor := exp_pos _

variable {k : Kernel} {f : Gas} {d t : ℝ}

/-- The lower bound (2.6) with a numerical constant, uniform up to time two. -/
theorem IsMildFixedPoint.lower_barrier (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold) (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) :
    barrierFactor * free k d t x v ≤ f t x v := by
  refine le_trans ?_ (hf.bounds ht x v).1
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs (by norm_num)) (by norm_num [SmallData.lineConstant]))))
    (datum_pos hd k _ _).le

/-- At the stationary velocity the lower bound is a numerical multiple of d. -/
theorem IsMildFixedPoint.origin_lower (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold) (ht : t ∈ Icc (0 : ℝ) 2) :
    barrierFactor * (d * profile .constant 0) ≤ f t 0 0 := by
  simpa only [free_zero, profile, bracket, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, sqrt_one, one_rpow] using hf.lower_barrier hd hs ht 0 0

/-- The stationary gain is bounded by a numerical multiple of d². -/
theorem IsMildFixedPoint.origin_gain_bound (hf : IsMildFixedPoint k d f) (t : ℝ) :
    originGain k f t ≤ (48 * ∫ w : Vel, 1 / bracket w ^ 4) * d ^ 2 := by
  rw [← gain_origin]
  refine (hf.1.gain_bound t 0 0).trans_eq ?_
  rw [show bracket 0 = 1 by simp [bracket]]
  ring

private theorem bracket_le_twice {w : Vel} (hw : 2 ≤ ‖w‖) : bracket w ≤ 2 * ‖w‖ :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hw]⟩

private theorem width_le_six {w : Vel} (hw : 2 ≤ ‖w‖) (k : Kernel) :
    width k w ≤ 6 * ‖w‖ := by
  have hU := bracket_pos w
  have h₁ : 1 ≤ bracket w := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hL : log (exp 1 + bracket w) ≤ 3 * bracket w := by
    linarith only [h₁, Real.exp_one_lt_three, Real.log_le_sub_one_of_pos (add_pos (exp_pos 1) hU)]
  have hc : (3 : ℝ) ^ (1 / 24 : ℝ) ≤ 3 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (1 / 24 : ℝ) ≤ 1)
  have hpow : bracket w ^ (widthExponent k + 1 / 24) ≤ bracket w := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h₁
      (show widthExponent k + 1 / 24 ≤ 1 by linarith only [(width_range k).2])
  unfold width
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (profile_log_pos w).le hL
    (by norm_num : (0 : ℝ) ≤ 1 / 24)) (Real.rpow_nonneg hU.le (widthExponent k))).trans ?_
  rw [Real.mul_rpow (by norm_num) hU.le, mul_left_comm, ← Real.rpow_add hU]
  exact (mul_le_mul hc hpow (by positivity) (by norm_num)).trans
    (by linarith only [bracket_le_twice hw])

private theorem shell_exponent (k : Kernel) {w : Vel} (hw : 2 ≤ ‖w‖)
    (ht : t < 1) (hu : ‖w‖ ≤ √((1 - t)⁻¹)) :
    (1 + width k w ^ 2) * ‖(0 : Vel) - t • w + w‖ ^ 2 ≤ 37 := by
  have h₁ : 0 < 1 - t := sub_pos.mpr ht
  have h₂ := pow_le_pow_left₀ (norm_nonneg w) hu 2
  rw [Real.sq_sqrt (by positivity)] at h₂
  have he : (1 - t) * ‖w‖ ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left h₂ h₁.le).trans_eq (mul_inv_cancel₀ h₁.ne')
  have hD := pow_le_pow_left₀ (zero_le_one.trans (width_ge_one k w)) (width_le_six hw k) 2
  have hD' : 1 + width k w ^ 2 ≤ 37 * ‖w‖ ^ 2 := by nlinarith only [hw, hD]
  rw [show (0 : Vel) - t • w + w = (1 - t) • w by module, norm_smul,
    Real.norm_eq_abs, abs_of_pos h₁]
  calc
    _ ≤ 37 * ‖w‖ ^ 2 * ((1 - t) * ‖w‖) ^ 2 :=
      mul_le_mul_of_nonneg_right hD' (sq_nonneg _)
    _ = 37 * ((1 - t) * ‖w‖ ^ 2) ^ 2 := by ring
    _ ≤ 37 := by linarith only [pow_le_pow_left₀ (by positivity) he 2]

/-- Section 2.6, first sentence. The lower profile is uniform on this growing shell. -/
theorem IsMildFixedPoint.shell_lower (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold) (ht : t ∈ Ico (0 : ℝ) 1)
    {w : Vel} (hw : 2 ≤ ‖w‖) (hu : ‖w‖ ≤ √((1 - t)⁻¹)) :
    barrierFactor * exp (-37) * d * profile k w ≤ f t 0 w := by
  refine le_trans ?_ (hf.lower_barrier hd hs ⟨ht.1, by linarith only [ht.2]⟩ 0 w)
  have h := exp_le_exp.mpr (neg_le_neg (shell_exponent k hw ht.2 hu))
  unfold free datum
  rw [show barrierFactor * exp (-37) * d * profile k w =
    barrierFactor * (d * profile k w * exp (-37)) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
    (mul_pos hd (profile_pos _ _)).le) barrier_factor_pos.le

/-- The radial integrand occurring in the proof of (1.3). -/
def originMass (r : ℝ) : ℝ := 1 / (r * log r ^ (9 / 10 : ℝ))

/-- The speed times the profile dominates the radial density divided by
the polar Jacobian, uniformly in γ. -/
theorem origin_mass_lower (k : Kernel) {w : Vel} (hw : 2 ≤ ‖w‖) :
    originMass ‖w‖ / ‖w‖ ^ 2 ≤ 48 * (speed k w * profile k w) := by
  have hr : 0 < ‖w‖ := by linarith only [hw]
  have hl : 0 < log ‖w‖ := log_pos (by linarith only [hw])
  have hU := bracket_pos w
  have hL := profile_log_pos w
  have he : exp 1 + bracket w ≤ ‖w‖ ^ 3 := by
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hw 2) hr.le
    linarith only [h, hw, bracket_le_twice hw, exp_one_lt_three]
  have hl' := log_le_log (add_pos (exp_pos 1) hU) he
  rw [Real.log_pow] at hl'
  push_cast at hl'
  have hlpw : log (exp 1 + bracket w) ^ (9 / 10 : ℝ) ≤
      3 * log ‖w‖ ^ (9 / 10 : ℝ) := by
    refine (Real.rpow_le_rpow hL.le hl' (by norm_num : (0 : ℝ) ≤ 9 / 10)).trans ?_
    rw [Real.mul_rpow (by norm_num) hl.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (9 / 10 : ℝ) ≤ 1)
  have hp : 0 ≤ degree k := by unfold degree; linarith only [k.nonneg]
  have hpw : bracket w ^ degree k ≤ 16 * ‖w‖ ^ degree k := by
    refine (Real.rpow_le_rpow hU.le (bracket_le_twice hw) hp).trans ?_
    rw [Real.mul_rpow (by norm_num) hr.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show degree k ≤ 4 by unfold degree; linarith only [k.le_one])).trans (by norm_num)
  unfold originMass speed profile
  rw [div_div, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀
    (by positivity) (by positivity), one_mul]
  refine (mul_le_mul hpw hlpw (by positivity) (by positivity)).trans_eq ?_
  rw [degree, Real.rpow_add hr, Real.rpow_ofNat]
  ring

end BoltzmannBlowup
