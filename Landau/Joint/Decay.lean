module

public import Landau.Joint.Algebra
public import Landau.Diffusion.Domination
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Polynomial moments of the translated profile

For the time differentiation of the shifted diffusion in §3 (`eq:g`),
each derivative of the displacement introduces a factor of u. At a fixed
positive distance from the final time, every such power is absorbed by
the exponential in P, at a polynomial cost in the base point q. This
form of the estimate remains effective for iterating time derivatives.
-/

@[expose] public section

noncomputable section
open Set MeasureTheory

namespace Landau.Joint

/-- Polynomial moments in the position variable are uniformly bounded. -/
theorem moment_initial (k : ℕ) (q : Phase) :
    (1 + ‖q.1‖) ^ k * initial q ≤ Real.exp 2 * k.factorial := by
  have h₁ : initial q ≤ Real.exp (1 - bracket q.1) := by
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      ((mul_le_of_le_one_left (Phi_pos _).le (B_le_one (one_le_bracket _))).trans (Phi_le_one _))
  have h₂ := (div_le_iff₀ (by positivity : 0 < (k.factorial : ℝ))).mp
    (Real.pow_div_factorial_le_exp (1 + ‖q.1‖) (by positivity) k)
  refine (mul_le_mul h₂ h₁ (P_pos _ _).le (by positivity)).trans ?_
  rw [mul_right_comm, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [norm_le_bracket q.1]))
    (by positivity)

/-- The shift costs at most a single extra relative-speed weight. -/
theorem shift_growth {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (q : Phase) (u : Vel) :
    1 + ‖shift s q u‖ ≤ (1 + ‖q‖) * (1 + ‖u‖) := by
  have h : ‖shift s q u‖ ≤ ‖q‖ + ‖u‖ := by
    rw [Prod.norm_def]
    apply max_le
    · change ‖q.1 - s • u‖ ≤ _
      refine (norm_sub_le _ _).trans (add_le_add (norm_fst_le q) ?_)
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    · exact (norm_sub_le q.2 u).trans (add_le_add_left (norm_snd_le q) _)
  linarith only [h, mul_nonneg (norm_nonneg q) (norm_nonneg u)]

/-- A uniform moment estimate for all translations on the slab. -/
theorem moment_shift (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Icc δ 1, ∀ q : Phase, ∀ u : Vel,
      (1 + ‖u‖) ^ k * initial (shift s q u) ≤ A * (1 + ‖q‖) ^ k := by
  refine ⟨(Real.exp 2 * k.factorial) / δ ^ k, by positivity, fun s hs q u => ?_⟩
  have h₀ : δ * (1 + ‖u‖) ≤ (1 + ‖q‖) * (1 + ‖(shift s q u).1‖) := by
    have h := norm_sub_norm_le (s • u) q.1
    rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg (hδ.le.trans hs.1)] at h
    change _ ≤ (1 + ‖q‖) * (1 + ‖q.1 - s • u‖)
    linarith only [h, norm_fst_le q, hs.1.trans hs.2,
      mul_le_mul_of_nonneg_right hs.1 (norm_nonneg u),
      mul_nonneg (norm_nonneg q) (norm_nonneg (q.1 - s • u))]
  have h₁ := pow_le_pow_left₀ (by positivity) h₀ k
  rw [mul_pow, mul_pow] at h₁
  rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity), ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right h₁ (P_pos _ _).le).trans ?_
  rw [mul_assoc, mul_comm (Real.exp 2 * _)]
  exact mul_le_mul_of_nonneg_left (moment_initial k _) (by positivity)

/-- Integrable envelope, retaining the Coulomb singularity and four
inverse powers away from the origin. -/
def tail (u : Vel) : ℝ := ‖u‖⁻¹ * ((1 + ‖u‖) ^ 4)⁻¹

/-- Nonnegativity of the common majorant. -/
theorem tail_nonneg (u : Vel) : 0 ≤ tail u := by unfold tail; positivity

/-- Integrability follows from the Coulomb estimate near zero and the
usual polynomial tail in three dimensions at infinity. -/
theorem integrable_tail : Integrable tail := by
  have hi : Integrable (fun u : Vel => ((1 + ‖u‖) ^ 4)⁻¹) := by
    have h := integrable_one_add_norm (E := Vel) (μ := volume) (r := ((4 : ℕ) : ℝ))
      (by norm_num [Vel])
    have hnonneg (u : Vel) : 0 ≤ 1 + ‖u‖ := by positivity
    simp only [Real.rpow_neg (hnonneg _), Real.rpow_natCast] at h
    exact h
  refine (((integrable_coulombTail zero_lt_one).const_mul (Real.exp 1)).add hi).mono'
    (by unfold tail; fun_prop) (.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (tail_nonneg u)]
  change tail u ≤ Real.exp 1 * coulombTail 1 u + ((1 + ‖u‖) ^ 4)⁻¹
  unfold tail coulombTail
  rcases le_total ‖u‖ 1 with hu | hu
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [mul_left_comm (Real.exp 1), ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left
      ((inv_le_one_of_one_le₀ (one_le_pow₀ (by simp))).trans
        (Real.one_le_exp_iff.mpr (by linarith only [hu]))) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity) (mul_le_of_le_one_left
      (by positivity) (inv_le_one_of_one_le₀ hu))

end Landau.Joint
