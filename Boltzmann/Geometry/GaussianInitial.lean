module

public import Boltzmann.Geometry.GaussianWeight
public import Boltzmann.Limit.InitialDecay
public import Boltzmann.Fast.Tail

/-!
# Gaussian estimates for the initial ordered words

Section 4, cutoff remark following `eq:uniform`. The tilted Gaussian
absorbs every positional polynomial leaving a half Gaussian. This works
also with the velocity truncations of the corollary, uniformly in the
inverse radius.

Equation (4.6) (`eq:uniform`). See `Geometry.Gaussian.on_line` and
`Geometry.Gaussian.model_word`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry.Gaussian
open Initial
open scoped RealInnerProductSpace

/-- Free transport preserves the Gaussian envelope. -/
theorem on_line (p t : ℝ) (y v : Vel) :
    gaussianWeight p t (y + t • v) v = gaussianWeight p 0 y v := by
  simp only [gaussianWeight, Y, add_assoc, ← add_smul, add_sub_cancel, sub_zero]

private theorem absorb_position (n : ℕ) (p : ℝ) (x v : Vel) :
    bracket x ^ n * Real.exp (-‖x‖ ^ 2 - tilt p * ⟪v, x⟫ / bracket v) ≤
      Real.exp (((n : ℝ) + tilt p) ^ 2 / 2) * Real.exp (-(‖x‖ ^ 2) / 2) := by
  have h := (Real.log_le_sub_one_of_pos (bracket_pos x)).trans
    (show bracket x - 1 ≤ ‖x‖ by linarith [Fast.bracket_le x])
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (bracket_pos x),
    ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n),
    (abs_le.mp (Fast.abs_tilt_term_le p v x)).1,
    sq_nonneg (‖x‖ - (n : ℝ) - tilt p)]

private theorem absorb_velocity {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    (1 + a) ^ n * Real.exp (-a) ≤ Real.exp 1 * n.factorial := by
  have hfac : 0 < (n.factorial : ℝ) := by positivity
  have h := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp (1 + a) (by positivity) n)
  apply (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq
  rw [mul_right_comm, ← Real.exp_add]
  simp

private theorem absorb_poly (p : ℝ) (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∀ τ x v,
      polyScale τ (x, v) ^ n * model p ε τ 1 x v ≤ K * ε * gaussianWeight p 1 x v := by
  let C := Real.exp (((n : ℝ) + tilt p) ^ 2 / 2)
  let D := Real.exp 1 * n.factorial
  refine ⟨C * D, by unfold C D; positivity, ?_⟩
  intro ε hε τ x v
  have hv := bracket_pos v
  have ha := cutoffPower_nonneg τ (x,v)
  let a := cutoffPower τ (x,v)
  have he := absorb_position n p x v
  have hf := absorb_velocity ha n
  have hY : Y 1 x v = x := by simp [Y]
  rw [polyScale, model, free, gaussianWeight, hY, mul_pow]
  calc
    _ = ε * bracket v ^ (-p) *
        ((bracket x ^ n * Real.exp (-‖x‖ ^ 2 - tilt p * ⟪v, x⟫ / bracket v)) *
        ((1 + a) ^ n * Real.exp (-a))) := by unfold a; ring
    _ ≤ ε * bracket v ^ (-p) * ((C * Real.exp (-(‖x‖ ^ 2) / 2)) * D) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul he hf (by positivity) (by positivity)
    _ = _ := by ring

/-- All commuted free profiles have the stronger Gaussian estimate.
The constants are uniform across the original and truncated data. -/
theorem model_word (p : ℝ) (I : List TransportField) :
    ∃ B : ℝ, 0 < B ∧ ∀ ε : ℝ, 0 < ε → ∀ (τ t : ℝ) (x v : Vel),
      |word I (model p ε τ) t x v| ≤ B * ε * gaussianWeight p t x v := by
  obtain ⟨A,hA,ha⟩ := word_model p I
  obtain ⟨C,n,hC,hc⟩ := hA.bound
  obtain ⟨K,hK,hk⟩ := absorb_poly p n
  refine ⟨(C + 1) * K, by positivity, ?_⟩
  intro ε hε τ t x v
  let y := x - t • v
  let u := y + (1 : ℝ) • v
  have ht := word_free_transport (model_smooth p ε τ) (model_line p ε τ) I
  have hxt : y + t • v = x := sub_add_cancel _ _
  have hline := (ht t y v).trans (ht 1 y v).symm
  have hw := (on_line p t y v).trans (on_line p 1 y v).symm
  rw [hxt] at hline hw
  rw [hline, hw, ha ε τ (u,v)]
  have hpos : 0 < model p ε τ 1 u v := mul_pos (Real.exp_pos _) (free_pos p hε _ _ _)
  rw [abs_mul, abs_of_pos hpos]
  apply (mul_le_mul_of_nonneg_right (hc τ (u,v)) hpos.le).trans
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left (hk ε hε τ u v) hC).trans
  have hg := gaussianWeight_pos p 1 u v
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (by positivity : 0 ≤ K * ε * gaussianWeight p 1 u v)).trans_eq (by unfold u; ring)

end Boltzmann.Geometry.Gaussian
