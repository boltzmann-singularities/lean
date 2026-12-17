module

public import Boltzmann.Limit.InitialProfile
public import Boltzmann.Limit.Slab

/-!
# Absorption of the polynomial coefficients of the datum

In the initial estimate for `eq:uniform`, the spatial Gaussian absorbs
every polynomial in the transported coordinate. The cutoff exponential
absorbs every polynomial in the scaled velocity variable. Neither
estimate requires a lower bound on the positive cutoff radius.

Equation (4.6) (`eq:uniform`). See `Initial.Poly.bound` and `Initial.word_bound`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Initial

/-- One scale controlling both the spatial and velocity polynomials. -/
def polyScale (τ : ℝ) (z : Vel × Vel) : ℝ :=
  bracket z.1 * (1 + cutoffPower τ z)

/-- The exponent of the velocity truncation is nonnegative at every scale. -/
theorem cutoffPower_nonneg (τ : ℝ) (z : Vel × Vel) : 0 ≤ cutoffPower τ z :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The joint scale controls the positional bracket. -/
theorem bracket_le_polyScale (τ : ℝ) (z : Vel × Vel) : bracket z.1 ≤ polyScale τ z :=
  le_mul_of_one_le_right (bracket_pos _).le (le_add_of_nonneg_right (cutoffPower_nonneg _ _))

/-- The joint scale is at least one, so increasing a polynomial degree preserves a bound. -/
theorem one_le_polyScale (τ : ℝ) (z : Vel × Vel) : 1 ≤ polyScale τ z :=
  (one_le_bracket _).trans (bracket_le_polyScale _ _)

private theorem coord_le_bracket (u : Vel) (i : Fin 3) : |u i| ≤ bracket u :=
  (PiLp.norm_apply_le u i).trans (norm_le_bracket u)

/-- Polynomial growth in the joint scale, uniformly in the inverse radius. -/
theorem Poly.bound {A : Factor} (h : Poly A) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ τ z, |A τ z| ≤ C * polyScale τ z ^ N := by
  induction h with
  | scalar c => exact ⟨|c|, 0, abs_nonneg _, fun _ _ => by simp⟩
  | position i =>
    refine ⟨1, 1, zero_le_one, fun τ z => ?_⟩
    rw [pow_one, one_mul]
    exact (coord_le_bracket _ _).trans (bracket_le_polyScale _ _)
  | velocity i =>
    refine ⟨1, 0, zero_le_one, fun τ z => ?_⟩
    rw [pow_zero, one_mul, abs_div, abs_of_pos (bracket_pos _)]
    exact (div_le_one (bracket_pos _)).mpr (coord_le_bracket _ _)
  | reciprocal =>
    refine ⟨1, 0, zero_le_one, fun τ z => ?_⟩
    rw [pow_zero, one_mul, abs_inv, abs_of_pos (bracket_pos _)]
    exact inv_le_one_of_one_le₀ (one_le_bracket _)
  | cutoff =>
    refine ⟨1, 1, zero_le_one, fun τ z => ?_⟩
    have h₀ := cutoffPower_nonneg τ z
    rw [pow_one, one_mul, abs_of_nonneg h₀]
    exact (le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (by positivity) (one_le_bracket _))
  | add _ _ ih₁ ih₂ =>
    obtain ⟨B, m, hB, hb⟩ := ih₁
    obtain ⟨D, n, hD, hd⟩ := ih₂
    refine ⟨B + D, m + n, add_nonneg hB hD, fun τ z => ?_⟩
    rw [add_mul]
    apply (abs_add_le _ _).trans
    exact add_le_add ((hb τ z).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_le_polyScale _ _) (by omega)) hB))
      ((hd τ z).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_le_polyScale _ _) (by omega)) hD))
  | mul _ _ ih₁ ih₂ =>
    obtain ⟨B, m, hB, hb⟩ := ih₁
    obtain ⟨D, n, hD, hd⟩ := ih₂
    refine ⟨B * D, m + n, mul_nonneg hB hD, fun τ z => ?_⟩
    have h₀ := zero_le_one.trans (one_le_polyScale τ z)
    rw [abs_mul, pow_add]
    exact (mul_le_mul (hb τ z) (hd τ z) (abs_nonneg _) (by positivity)).trans_eq (by ring)

private theorem absorb_cutoff {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    (1 + a) ^ n * Real.exp (-a) ≤ Real.exp 1 * n.factorial := by
  have hfac : 0 < (n.factorial : ℝ) := by positivity
  have h := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp (1 + a) (by positivity) n)
  apply (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq
  rw [mul_right_comm, ← Real.exp_add]
  simp

private theorem absorb_space {p : ℝ} (hp : 5 < p) (x : Vel) (n : ℕ) :
    bracket x ^ n * Real.exp (tilt p ^ 2 / 2 - ‖x‖ ^ 2 / 2) ≤
      Real.exp (tilt p ^ 2 / 2 + (1 + (n + m p) ^ 2) / 2) * bracket x ^ (-m p) := by
  have hB := bracket_pos x
  have hnm : 0 ≤ (n : ℝ) + m p := add_nonneg (by positivity) (by unfold m; linarith)
  rw [sub_eq_add_neg, ← neg_div, Real.exp_add, ← mul_assoc]
  apply (mul_le_mul_of_nonneg_left (gaussian_le_bracket_rpow_neg hnm x)
    (by positivity : 0 ≤ bracket x ^ n * Real.exp (tilt p ^ 2 / 2))).trans_eq
  have he : bracket x ^ n * bracket x ^ (-((n : ℝ) + m p)) = bracket x ^ (-m p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hB]
    congr 1
    ring
  rw [Real.exp_add, ← he]
  ring

private theorem absorb_scale {p : ℝ} (hp : 5 < p) (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∀ τ x v,
      polyScale τ (x, v) ^ n * model p ε τ 1 x v ≤ K * ε * W p 1 x v := by
  let A := Real.exp (tilt p ^ 2 / 2 + (1 + (n + m p) ^ 2) / 2)
  let B := Real.exp 1 * n.factorial
  refine ⟨A * B, by unfold A B; positivity, ?_⟩
  intro ε hε τ x v
  have hx := bracket_pos x
  have hv := bracket_pos v
  let a := cutoffPower τ (x, v)
  have ha : 0 ≤ a := cutoffPower_nonneg _ _
  have hf := free_upper p hε.le 1 x v
  have hY : Y 1 x v = x := by simp [Y]
  rw [hY] at hf
  change (bracket x * (1 + a)) ^ n * (Real.exp (-a) * free p ε 1 x v) ≤ _
  rw [← mul_assoc, mul_pow]
  apply (mul_le_mul_of_nonneg_left hf (by positivity)).trans
  calc
    _ = ε * bracket v ^ (-p) *
        ((bracket x ^ n * Real.exp (tilt p ^ 2 / 2 - ‖x‖ ^ 2 / 2)) *
        ((1 + a) ^ n * Real.exp (-a))) := by ring
    _ ≤ ε * bracket v ^ (-p) * ((A * bracket x ^ (-m p)) * B) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (absorb_space hp x n) (absorb_cutoff ha n)
        (by positivity) (by unfold A; positivity)
    _ = A * B * ε * W p 1 x v := by
      rw [W, H, hY]
      ring

/-- Uniform bounds on all ordered words of the unified free profile, at every
time. The constant depends only on the word and the exponent. -/
theorem word_bound {p : ℝ} (hp : 5 < p) (I : List TransportField) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ τ t : ℝ,
      SliceBound p t (C * ε) (word I (model p ε τ)) := by
  obtain ⟨A, hA, ha⟩ := word_model p I
  obtain ⟨B, n, hB, hb⟩ := hA.bound
  obtain ⟨K, hK, hk⟩ := absorb_scale hp n
  refine ⟨(B + 1) * K, by positivity, ?_⟩
  intro ε hε τ t x v
  let y := x - t • v
  let u := y + (1 : ℝ) • v
  have he := word_free_transport (model_smooth p ε τ) (model_line p ε τ) I
  have hxt : y + t • v = x := sub_add_cancel _ _
  have hline := (he t y v).trans (he 1 y v).symm
  have hw := (W_on_characteristic p t y v).trans (W_on_characteristic p 1 y v).symm
  rw [hxt] at hline hw
  rw [hline, hw, ha ε τ (u, v)]
  have hpos : 0 < model p ε τ 1 u v := mul_pos (Real.exp_pos _) (free_pos p hε _ _ _)
  rw [abs_mul, abs_of_pos hpos]
  apply (mul_le_mul_of_nonneg_right (hb τ (u, v)) hpos.le).trans
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left (hk ε hε τ u v) hB).trans
  have hw' := W_pos p 1 u v
  change B * (K * ε * W p 1 u v) ≤ (B + 1) * K * ε * W p 1 u v
  exact (by linarith only [mul_nonneg (mul_nonneg hK.le hε.le) hw'.le])

end Boltzmann.Initial
