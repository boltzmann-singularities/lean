module

public import BoltzmannSoft.Characteristics.Uniform.Shift

/-!
# The ball estimate for the exact logarithmic profile

For the proof of `eq:shift` (2.3) in §2.1, `profile_ball_integral`
preserves the logarithmic factor of B(M). We use a power strictly
between p and n to bound the logarithmic ratio at every scale,
then integrate that power directly on the ball.
The same estimate applies to Remark 4 (Dimension two).
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Filter Set

namespace BoltzmannSoft.Uniform

open Parameters

variable {n : ℕ}

/-- B(R) from §1.2 at a scalar radius, so `profile k v` is its value at V. -/
def scalarProfile (k : Parameters n) (R : ℝ) : ℝ :=
  1 / (R ^ degree k * Real.log (Real.exp 1 + R) ^ (9/10 : ℝ))

private theorem log_lower {R : ℝ} (hR : 0 ≤ R) : 1 ≤ Real.log (Real.exp 1 + R) := by
  simpa only [Real.log_exp] using
    Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right hR)

/-- B(R) is positive at every positive radius. -/
theorem scalarProfile_pos (k : Parameters n) {R : ℝ} (hR : 0 < R) : 0 < scalarProfile k R := by
  have h := zero_lt_one.trans_le (log_lower hR.le)
  unfold scalarProfile
  positivity

/-- Monotonicity of both factors in the denominator. -/
theorem scalarProfile_antitone (k : Parameters n) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    scalarProfile k y ≤ scalarProfile k x := by
  have hL := zero_lt_one.trans_le (log_lower hx.le)
  have h := Real.log_le_log (add_pos (Real.exp_pos 1) hx) (add_le_add le_rfl hxy)
  unfold scalarProfile
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul (Real.rpow_le_rpow hx.le hxy (degree_pos k).le)
    (Real.rpow_le_rpow hL.le h (by norm_num)) (by positivity)
    (Real.rpow_nonneg (hx.le.trans hxy) _)

/-- Scaling B by a factor A ≥ 1 loses at most Aᵖ times a logarithm. -/
theorem scalarProfile_dilate (k : Parameters n) {x M A : ℝ} (hx : 0 < x) (hM : 0 < M)
    (hA : 1 ≤ A) (h : M ≤ A * x) :
    scalarProfile k x ≤ A ^ degree k * (1 + Real.log A) * scalarProfile k M := by
  have ha := zero_lt_one.trans_le hA
  have hl := Real.log_nonneg hA
  have hx' := log_lower hx.le
  have hLx := zero_lt_one.trans_le hx'
  have hLM := zero_lt_one.trans_le (log_lower hM.le)
  have hlog : Real.log (Real.exp 1 + M) ≤ (1 + Real.log A) * Real.log (Real.exp 1 + x) := by
    have h₁ : Real.exp 1 + M ≤ A * (Real.exp 1 + x) := by
      rw [mul_add]
      exact add_le_add (le_mul_of_one_le_left (Real.exp_pos 1).le hA) h
    have h₂ := Real.log_le_log (add_pos (Real.exp_pos 1) hM) h₁
    rw [Real.log_mul ha.ne' (add_pos (Real.exp_pos 1) hx).ne'] at h₂
    linarith only [h₂, le_mul_of_one_le_right hl hx']
  have hq : Real.log (Real.exp 1 + M) ^ (9 / 10 : ℝ) ≤
      (1 + Real.log A) * Real.log (Real.exp 1 + x) ^ (9 / 10 : ℝ) := by
    refine (Real.rpow_le_rpow hLM.le hlog (by norm_num : (0 : ℝ) ≤ 9/10)).trans ?_
    rw [Real.mul_rpow (by positivity) hLx.le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le
      (le_add_of_nonneg_right hl) (by norm_num)) (by positivity)
  have hp := Real.rpow_le_rpow hM.le h (degree_pos k).le
  rw [Real.mul_rpow ha.le hx.le] at hp
  have hb := mul_le_mul hp hq (Real.rpow_nonneg hLM.le _) (by positivity)
  unfold scalarProfile
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact hb.trans_eq (by ring)

/-- Fixed dilation comparison used in the small-shift and fast-velocity cases. -/
theorem scalarProfile_four (k : Parameters n) {y : Vel n} {M : ℝ} (hM : 0 < M)
    (h : M ≤ 4 * bracket y) : profile k y ≤ 256 * scalarProfile k M := by
  have hp := degree_le k
  have h₁ : (4 : ℝ) ^ degree k ≤ 64 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hp).trans (by norm_num)
  have h₂ : 1 + Real.log 4 ≤ 4 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h₃ : 0 ≤ 1 + Real.log 4 := add_nonneg zero_le_one (Real.log_nonneg (by norm_num))
  refine (scalarProfile_dilate k (bracket_pos y) hM (by norm_num : (1 : ℝ) ≤ 4) h).trans ?_
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul h₁ h₂ h₃ (by norm_num)).trans_eq (by norm_num)) (scalarProfile_pos k hM).le

private theorem log_absorb {A d : ℝ} (hA : 1 ≤ A) (hd : 0 < d) :
    1 + Real.log A ≤ (1 + 1 / d) * A ^ d := by
  have ha := zero_lt_one.trans_le hA
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ha d)
  rw [Real.log_rpow ha] at h
  have ht : Real.log A ≤ 1 / d * A ^ d := by
    rw [one_div, le_inv_mul_iff₀ hd]
    linarith only [h]
  rw [add_mul, one_mul]
  exact add_le_add (Real.one_le_rpow hA hd.le) ht

/-- Constant in the ball estimate. Both small denominators are
strictly positive because the potential is soft. -/
def ballCost (n : ℕ) (p : ℝ) : ℝ :=
  (1 + 1 / ((n - p) / 2)) * radialCost n ((n - p) / 2) 1

/-- The exponent left after absorbing the slowly varying logarithm. -/
theorem profile_slack (k : Parameters n) : 0 < (n - degree k) / 2 := by
  exact half_pos (sub_pos.mpr k.degree_lt)

/-- Positivity of the ball constant. -/
theorem ballCost_pos [NeZero n] (k : Parameters n) : 0 < ballCost n (degree k) := by
  have hd := profile_slack k
  exact mul_pos (by positivity) (radialCost_pos n hd zero_lt_one)

private theorem ball_dominate (k : Parameters n) {M d : ℝ} (hM : 0 < M) (hd : 0 < d)
    (he : d = (n - degree k) / 2) {y : Vel n} (hy : y ≠ 0) (h : ‖y‖ ≤ M) :
    profile k y ≤ (1 + 1 / d) * M ^ (n - d) * scalarProfile k M *
      radial n d 1 M ‖y‖ := by
  have hn := norm_pos_iff.mpr hy
  have hA : 1 ≤ M / ‖y‖ := (one_le_div hn).mpr h
  have hB : M ≤ (M / ‖y‖) * bracket y := by
    exact (div_mul_cancel₀ M hn.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left (norm_le_bracket y) (by positivity))
  refine (scalarProfile_dilate k (bracket_pos y) hM hA hB).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (log_absorb hA hd)
      (Real.rpow_nonneg (div_nonneg hM.le hn.le) (degree k))) (scalarProfile_pos k hM).le).trans_eq ?_
  rw [mul_left_comm ((M / ‖y‖) ^ degree k), ← Real.rpow_add (div_pos hM hn),
    show degree k + d = n - d by linarith only [he],
    Real.div_rpow hM.le hn.le, radial_inner n _ _ hM h, show d - n = -(n - d) by ring,
    Real.rpow_neg hn.le]
  ring

/-- Integral of B(⟨y⟩) over the ball of radius M, with the exact
logarithmic factor from (2.3). -/
theorem profile_ball_integral [NeZero n] (k : Parameters n) {M : ℝ} (hM : 0 < M) :
    IntegrableOn (profile k) (ball (0 : Vel n) M) ∧
    (∫ y in ball (0 : Vel n) M, profile k y) ≤ ballCost n (degree k) * M ^ n * scalarProfile k M := by
  let d := (n - degree k) / 2
  let C := (1 + 1 / d) * M ^ (n - d) * scalarProfile k M
  have hd : 0 < d := profile_slack k
  have hC : 0 < C := mul_pos (by positivity) (scalarProfile_pos k hM)
  obtain ⟨hi, h⟩ := radial_integral n hd zero_lt_one hM
  have hG := hi.const_mul C
  have hdom : profile k ≤ᵐ[volume.restrict (ball (0 : Vel n) M)]
      (fun y => C * radial n d 1 M ‖y‖) := by
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae (volume.ae_ne (0 : Vel n))]
      with y hy hy₀
    exact ball_dominate k hM hd rfl hy₀ (by simpa only [mem_ball, dist_zero_right] using
      (show dist y 0 < M from hy).le)
  have hiB : IntegrableOn (profile k) (ball (0 : Vel n) M) := by
    refine hG.integrableOn.mono' (profile_measurable k).aestronglyMeasurable ?_
    filter_upwards [hdom] with y hy
    rwa [Real.norm_eq_abs, abs_of_pos (profile_pos k _)]
  refine ⟨hiB, (integral_mono_ae hiB hG.integrableOn hdom).trans ?_⟩
  refine (setIntegral_le_integral hG (ae_of_all _ fun y => mul_nonneg hC.le
    (radial_nonneg n _ _ hM.le (norm_nonneg y)))).trans_eq ?_
  rw [integral_const_mul, h]
  have hpow : M ^ (n - d) * M ^ d = M ^ n := by
    rw [← Real.rpow_add hM, sub_add_cancel, Real.rpow_natCast]
  change C * (radialCost n d 1 * M ^ d) = (1 + 1 / d) * radialCost n d 1 * M ^ n * scalarProfile k M
  rw [← hpow]
  unfold C
  ring

end BoltzmannSoft.Uniform
