module

public import Landau.Singularity.Curvature

/-!
# Numerical control of the curvature

For the coefficient in §4.3 (`eq:curv`), the order-two estimate on
the perturbation already controls the pure velocity derivative at the
origin. This avoids using any higher-order constants in the threshold.
The incoming curvature is between one and nine quarters, so a perturbation
of size at most one quarter leaves a uniform positive lower bound.
-/

@[expose] public section
noncomputable section

open Real Set Filter

namespace Landau.Numeric

/-- Explicit logarithmic derivative of the amplitude at the centre. -/
theorem incoming_curvature :
    -deriv B 1 = (2 + 3 / (4 * (exp 1 + 1) * L 1)) / L 1 ^ (3 / 4 : ℝ) := by
  have hl := L_pos (by norm_num : (0 : ℝ) ≤ 1)
  have he := add_pos (exp_pos 1) zero_lt_one
  have hL : HasDerivAt L (1 / (exp 1 + 1)) 1 :=
    ((hasDerivAt_id' (1 : ℝ)).const_add (exp 1)).log he.ne'
  have h := ((hasDerivAt_id' (1 : ℝ)).fun_pow 2).fun_mul
    (hL.rpow_const (p := 3 / 4) (.inl hl.ne'))
  have hb : B = (fun r : ℝ => r ^ 2 * L r ^ (3 / 4 : ℝ))⁻¹ := by
    funext x
    simp [B]
  rw [hb, (h.inv (by positivity)).deriv, Real.rpow_sub hl, Real.rpow_one]
  norm_num
  field_simp
  ring

/-- The initial negative velocity Hessian has a uniform two-sided bound. -/
theorem incoming_curvature_bounds : -deriv B 1 ∈ Icc (1 : ℝ) (9 / 4) := by
  have he : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  have hl := one_le_L (by norm_num : (0 : ℝ) ≤ 1)
  have hL : L 1 ≤ 2 := by
    have h : exp 1 + 1 ≤ exp (1 + 1) := by rw [exp_add]; nlinarith
    exact (Real.log_le_log (by positivity) h).trans_eq (by rw [log_exp]; norm_num)
  have hp := zero_lt_one.trans_le hl
  have hq := (Real.rpow_le_rpow_of_exponent_le hl
    (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans ((Real.rpow_one _).trans_le hL)
  have hr := Real.one_le_rpow hl (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have h : 3 / (4 * (exp 1 + 1) * L 1) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  rw [incoming_curvature]
  exact ⟨(one_le_div (by positivity)).mpr (hq.trans (le_add_of_nonneg_right (by positivity))),
    (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

variable {ε R : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ}

/-- Estimate the limiting curvature directly from the low-order distance
to the initial profile. -/
theorem curvature_close (hg : Controlled ε C g) (hR : 1 ≤ R)
    (hc : ∀ t ∈ Ico (0 : ℝ) 1, NormBound 2 (1 - t) (R * ε) (g t - initial)) :
    |Singularity.c g + deriv B 1| ≤ R * ε := by
  have he := le_of_tendsto ((Singularity.tendsto_zz_center hg).sub_const (deriv B 1)).abs
    (b := R * ε) (by
      filter_upwards [Singularity.eventually_preFocus] with t ht
      have h := hc t ht le_rfl (Singularity.zz 0 0) 0
      rw [Bernstein.mixed_eq_pow, Singularity.count_zz, pow_zero, one_mul,
        weight, pow_zero, mul_one] at h
      change |mixed (Singularity.zz 0 0) 1 (fun p => g t p - initial p) 0| ≤ _ at h
      rw [Bernstein.mixed_sub _ _ (hg.smooth _ ht) Singularity.smooth_initial,
        Singularity.initial_zz] at h
      exact h.trans (mul_le_of_le_one_right
        (mul_pos (zero_lt_one.trans_le hR) hg.pos).le
        ((P_le_B _ _).trans (B_le_one (one_le_bracket _)))))
  rwa [show -Singularity.c g - deriv B 1 = -(Singularity.c g + deriv B 1) by ring, abs_neg] at he

/-- Uniform numerical bounds for the common coefficient of all three laws. -/
theorem curvature_bounds (hg : Controlled ε C g) (hR : 1 ≤ R) (he : R * ε ≤ 1 / 4)
    (hc : ∀ t ∈ Ico (0 : ℝ) 1, NormBound 2 (1 - t) (R * ε) (g t - initial)) :
    Singularity.c g ∈ Icc (3 / 4 : ℝ) (5 / 2) := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp ((curvature_close hg hR hc).trans he)
  obtain ⟨h₃, h₄⟩ := incoming_curvature_bounds
  exact ⟨by linarith, by linarith⟩

/-- The sign and error in `eq:curv` use only the order-two constant R. -/
theorem curvature (hg : Controlled ε C g) (hR : 1 ≤ R) (he : R * ε ≤ 1 / 4)
    (hc : ∀ t ∈ Ico (0 : ℝ) 1, NormBound 2 (1 - t) (R * ε) (g t - initial)) :
    0 < Singularity.c g ∧ |Singularity.c g + deriv B 1| ≤ R * ε :=
  ⟨lt_of_lt_of_le (by norm_num) (curvature_bounds hg hR he hc).1, curvature_close hg hR hc⟩

end Landau.Numeric
