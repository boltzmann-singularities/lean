module

public import BoltzmannBlowup.Conventions
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Tactic.NormNum

/-!
# Uniform density for strictly positive γ

Section 1, density assertion after `rem:sobolev`. In three dimensions
the reciprocal Japanese bracket to the power 3 + γ is integrable if γ > 0.
The logarithmic factor only improves this estimate. Consequently the
bound on the phase density in `theo:main` yields a bound independent of time and
position, even as the moment of order γ diverges at the origin.

§1.2, the density comparison after Remark 2 (`rem:sobolev`). Main declarations
`hard_profile_integrable`, `hard_density_bound` and `hard_density_uniform`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory

namespace BoltzmannBlowup

/-- Discard the logarithmic correction at the cost of a larger profile. -/
theorem hard_profile_le (k : Kernel) (w : Vel) : profile k w ≤ 1 / bracket w ^ degree k := by
  have hb : 0 < bracket w := by unfold bracket; positivity
  have hlog : 1 ≤ Real.log (Real.exp 1 + bracket w) := by
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right hb.le)
  have hL := Real.one_le_rpow hlog (show (0 : ℝ) ≤ 9/10 by norm_num)
  have hp := Real.rpow_pos_of_pos hb (degree k)
  exact one_div_le_one_div_of_le hp (le_mul_of_one_le_right hp.le hL)

/-- The velocity majorant in `eq:datum` has finite mass for γ > 0. -/
theorem hard_profile_integrable (k : Kernel) (hk : 0 < k.γ) : Integrable (profile k) := by
  have hdim : (Module.finrank ℝ Vel : ℝ) < degree k := by
    rw [show Module.finrank ℝ Vel = 3 by simp [Vel], degree]
    rw [show ((3 : ℕ) : ℝ) = 3 by norm_num]
    exact lt_add_of_pos_right _ hk
  have hi : Integrable (fun w : Vel => (1 + ‖w‖ ^ 2) ^ (-degree k / 2)) :=
    integrable_rpow_neg_one_add_norm_sq hdim
  have hm : Measurable (fun w : Vel => profile k w) := by
    unfold profile bracket
    fun_prop
  refine hi.mono' hm.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (profile_pos k w),
    Real.rpow_div_two_eq_sqrt _ (show 0 ≤ 1 + ‖w‖ ^ 2 by positivity),
    Real.rpow_neg (Real.sqrt_nonneg (1 + ‖w‖ ^ 2)), ← one_div]
  exact hard_profile_le k w

/-- A measurable nonnegative velocity slice under the bound in Theorem 1
has finite mass bounded by the same constant for every time and position. -/
theorem hard_density_bound (k : Kernel) (hk : 0 < k.γ) (f : Gas) {d t : ℝ} {x : Vel}
    (hm : Measurable (f t x)) (hn : ∀ w, 0 ≤ f t x w)
    (hu : ∀ w, f t x w ≤ 2 * d * profile k w) :
    Integrable (f t x) ∧ 0 ≤ density f t x ∧
      density f t x ≤ 2 * d * ∫ w : Vel, profile k w := by
  have hi := (hard_profile_integrable k hk).const_mul (2 * d)
  have hf : Integrable (f t x) := by
    refine hi.mono' hm.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hn w)]
    exact hu w
  refine ⟨hf, integral_nonneg (f := f t x) hn, ?_⟩
  simpa only [density, integral_const_mul] using integral_mono hf hi hu

/-- Uniform density bound for positive γ on the full pre-focus time interval. -/
theorem hard_density_uniform (k : Kernel) (hk : 0 < k.γ) (f : Gas) {d : ℝ}
    (hm : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x, Measurable (f t x))
    (hn : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x w, 0 ≤ f t x w)
    (hu : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x w, f t x w ≤ 2 * d * profile k w) :
    ∃ M : ℝ, ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x, 0 ≤ density f t x ∧ density f t x ≤ M := by
  refine ⟨2 * d * ∫ w : Vel, profile k w, ?_⟩
  intro t ht x
  exact (hard_density_bound k hk f (hm t ht x) (hn t ht x) (hu t ht x)).2

end BoltzmannBlowup
