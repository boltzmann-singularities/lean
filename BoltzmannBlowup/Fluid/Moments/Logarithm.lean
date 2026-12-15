module

public import BoltzmannBlowup.Fluid.Moments.Strong

/-!
# Entropy density and its derivative

We estimate the logarithm in the entropy calculation of `sec:perturbation`,
`th:main` (i), by the second velocity weight. The segment estimate for the
entropy follows from its two supporting lines at the endpoints. No
differentiability at zero is needed.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Moments

variable {a b c C K : ℝ} {v : Vel}

/-- Relative logarithm used as a collision test function. -/
def logRatio (v : Vel) (a : ℝ) := Real.log (a / M v)

/-- The coefficient in the quadratic logarithm bound. -/
def logConstant (c C : ℝ) := |Real.log c| + |Real.log (C / M 0)| + |c⁻¹| + 1

/-- The coefficient is strictly positive. -/
theorem logConstant_pos (c C : ℝ) : 0 < logConstant c C := by unfold logConstant; positivity

/-- Separate the constant and quadratic parts of the Maxwellian logarithm. -/
theorem logRatio_eq (v : Vel) (ha : 0 < a) :
    logRatio v a = Real.log (a / M 0) + ‖v‖ ^ 2 / 2 := by
  have he : M v = M 0 * Real.exp (-(‖v‖^2)/2) := by simp [M]
  rw [logRatio, Real.log_div ha.ne' (M_pos v).ne',
    Real.log_div ha.ne' (M_pos 0).ne', he,
    Real.log_mul (M_pos 0).ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- The logarithm bound holds even when the lower Gaussian is colder than
the reference. Its extra quadratic term costs `c⁻¹` in the coefficient. -/
theorem log_bound_thermal (hc : 0 < c) (hl : c * thermalTail c v ≤ a) (hu : a ≤ C) :
    |logRatio v a| ≤ logConstant c C * bracket v ^ (2 : ℝ) := by
  have ha := (mul_pos hc (thermalTail_pos c v)).trans_le hl
  have h₁ : Real.log c + -(‖v‖ ^ 2 / c) ≤ logRatio v a := by
    have he : c * Real.exp (-(‖v‖ ^ 2 / c)) ≤ a / M v := by
      rw [le_div_iff₀ (M_pos v), mul_assoc, mul_comm _ (M v)]
      exact hl
    have h := Real.log_le_log (mul_pos hc (Real.exp_pos _)) he
    rwa [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at h
  rw [div_eq_mul_inv] at h₁
  have h₂ : logRatio v a ≤ Real.log (C / M 0) + ‖v‖^2 / 2 := by
    rw [logRatio_eq v ha]
    exact add_le_add (Real.log_le_log (div_pos ha (M_pos 0))
      (div_le_div_of_nonneg_right hu (M_pos 0).le)) le_rfl
  rw [Real.rpow_ofNat, bracket_sq, abs_le]
  have hp := mul_nonneg (abs_nonneg (Real.log c)) (sq_nonneg ‖v‖)
  have hq := mul_nonneg (abs_nonneg (Real.log (C / M 0))) (sq_nonneg ‖v‖)
  have hi := inv_pos.mpr hc
  have hr := mul_nonneg (sq_nonneg ‖v‖) hi.le
  unfold logConstant
  rw [abs_of_pos hi]
  constructor
  · linarith only [h₁, neg_abs_le (Real.log c), abs_nonneg (Real.log (C / M 0)),
      hp,hq,hi,sq_nonneg ‖v‖]
  · linarith only [h₂, le_abs_self (Real.log (C / M 0)), abs_nonneg (Real.log c),
      hp,hq,hi,hr,sq_nonneg ‖v‖]

/-- A lower bound by the equilibrium Maxwellian also suffices. -/
theorem log_bound (hc : 0 < c) (hl : c * M v ≤ a) (hu : a ≤ C) :
    |logRatio v a| ≤ logConstant c C * bracket v ^ (2 : ℝ) :=
  log_bound_thermal hc ((mul_le_mul_of_nonneg_left (thermalTail_le hc v) hc.le).trans hl) hu

/-- The entropy density vanishes at equilibrium. -/
theorem entropyTerm_M (v : Vel) : entropyTerm v (M v) = 0 := by
  simp [entropyTerm, (M_pos v).ne']

/-- Supporting line inequality for the convex relative entropy density. -/
theorem entropy_support (v : Vel) (ha : 0 < a) (hb : 0 < b) :
    entropyTerm v a - entropyTerm v b ≤ (a-b) * logRatio v a := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ha hb)) hb.le
  rw [mul_sub, mul_div_cancel₀ _ hb.ne', Real.log_div ha.ne' hb.ne'] at h
  simp only [entropyTerm, logRatio, Real.log_div ha.ne' (M_pos _).ne',
    Real.log_div hb.ne' (M_pos _).ne']
  linarith

/-- Nonnegativity of the relative entropy for a positive argument. -/
theorem entropyTerm_nonneg (v : Vel) (ha : 0 < a) : 0 ≤ entropyTerm v a := by
  have h := entropy_support v (M_pos v) ha
  simpa [entropyTerm_M, logRatio, (M_pos v).ne'] using h

/-- Absolute value estimate at a single point. -/
theorem entropyTerm_bound (ha : 0 < a) (hl : |logRatio v a| ≤ K * bracket v ^ (2 : ℝ)) :
    |entropyTerm v a| ≤ K * (bracket v ^ (2 : ℝ) * |a - M v|) := by
  have h := entropy_support v ha (M_pos v)
  rw [entropyTerm_M, sub_zero] at h
  rw [abs_of_nonneg (entropyTerm_nonneg v ha)]
  refine (h.trans (le_abs_self _)).trans ?_
  rw [abs_mul, mul_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hl (abs_nonneg _)

/-- Difference estimate at two positive points with a common logarithm bound. -/
theorem entropyTerm_lipschitz (ha : 0 < a) (hb : 0 < b)
    (hla : |logRatio v a| ≤ K * bracket v ^ (2 : ℝ))
    (hlb : |logRatio v b| ≤ K * bracket v ^ (2 : ℝ)) :
    |entropyTerm v a - entropyTerm v b| ≤ K * (bracket v ^ (2 : ℝ) * |a - b|) := by
  have aux (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
      (hl : |logRatio v a| ≤ K * bracket v ^ (2 : ℝ)) :
      entropyTerm v a - entropyTerm v b ≤ K * (bracket v ^ (2 : ℝ) * |a - b|) := by
    refine ((entropy_support v ha hb).trans (le_abs_self _)).trans ?_
    rw [abs_mul, mul_comm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hl (abs_nonneg _)
  rw [abs_le]
  refine ⟨?_, aux a b ha hb hla⟩
  rw [neg_le, neg_sub, abs_sub_comm]
  exact aux b a hb ha hlb

/-- Derivative of the positive entropy density. -/
theorem entropyTerm_deriv (v : Vel) (ha : 0 < a) :
    HasDerivAt (entropyTerm v) (logRatio v a) a := by
  have h := hasDerivAt_id' a
  have hd := (((h.mul ((h.div_const (M v)).log (div_pos ha (M_pos v)).ne')).sub h).add_const (M v))
  have hm := M_pos v
  convert hd using 1
  · rfl
  unfold logRatio
  field_simp
  ring

end BoltzmannBlowup.Fluid.Moments
