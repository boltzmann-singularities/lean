module

public import BoltzmannBlowup.Regularity.ExactProduct

/-!
# The time kernel in the phase estimates

In §2.5 after `eq:product` (2.7) the relative speed and the ratio
of weights give an integrable square-root singularity in time.
`paper_ratio` and `paper_kernel` prove the pointwise bounds with
the exact weights. The argument for the solution also uses
`damping_integral`, integrating the exponential at fixed phase.
-/

@[expose] public section
noncomputable section

namespace BoltzmannBlowup.Regular

/-- The ratio of two weights on a characteristic is independent of the
profile, concentration width and derivative order. -/
theorem paper_ratio (k : Kernel) (j : ℕ) (t u : ℝ) (z : Phase) :
    paperWeight k j u z / paperWeight k j t z =
      Real.exp (-(t-u) * ‖Y z‖^2 / 4) := by
  rw [div_eq_iff (paperWeight_pos ..).ne',paperWeight,paperWeight,
    mul_left_comm (Real.exp _) (_ * _),← Real.exp_add]
  congr 2
  ring

/-- The factor of relative speed multiplied by the ratio of weights
costs at most an integrable inverse square root of the time separation. -/
theorem paper_kernel (k : Kernel) (j : ℕ) {t u : ℝ} (hu : u < t) (z : Phase) :
    (1 + ‖Y z‖) * (paperWeight k j u z / paperWeight k j t z) ≤
      1 + 2 / Real.sqrt (t-u) := by
  have h := sub_pos.mpr hu
  have hp := Real.sqrt_pos.mpr h
  have h₁ : Real.exp (-(t-u) * ‖Y z‖^2 / 4) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [mul_nonneg h.le (sq_nonneg ‖Y z‖)])
  rw [paper_ratio,add_mul,one_mul]
  refine add_le_add h₁ ?_
  rw [le_div_iff₀ hp,show -(t-u) * ‖Y z‖^2 / 4 = -((t-u) * ‖Y z‖^2 / 4) by ring,
    Real.exp_neg,mul_right_comm,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have h₂ := Real.add_one_le_exp ((t-u) * ‖Y z‖^2 / 4)
  have h₃ := sq_nonneg (‖Y z‖ * Real.sqrt (t-u) - 1)
  rw [sub_sq,mul_pow,Real.sq_sqrt h.le] at h₃
  linarith only [h₂,h₃]

end BoltzmannBlowup.Regular
