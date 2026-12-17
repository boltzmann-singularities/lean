module

public import Boltzmann.Limit.InitialData
public import Boltzmann.Data.Povzner.Initial

/-!
# Quantitative approximation of the tilted Gaussian

The Schwartz data in §6 converge to the datum `eq:data` (1.2). We record a
quantitative version for every commuted derivative. The algebra `Initial.Poly`
gives a factor of (V/R)² in each polynomial difference. The two powers of V can be
paid for by weakening the exponent p to p−2, which leaves an integrable envelope
in dimension three.

The estimate is `Initial.truncated_word_error`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Initial
open Povzner

variable {p : ℝ} {A : Factor}

/-- Evaluation at zero inverse radius stays in the polynomial algebra. -/
theorem Poly.at_zero (h : Poly A) : Poly (fun _ z => A 0 z) := by
  induction h with
  | scalar c => exact .scalar c
  | position i => exact .position i
  | velocity i => exact .velocity i
  | reciprocal => exact .reciprocal
  | cutoff => simpa only [cutoffPower, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul] using Poly.scalar 0
  | add _ _ ha hb => exact ha.add hb
  | mul _ _ ha hb => exact ha.mul hb

/-- A polynomial difference is exactly divisible by the cutoff argument. -/
theorem Poly.difference (h : Poly A) :
    ∃ B : Factor, Poly B ∧ ∀ τ z, A τ z - A 0 z = cutoffPower τ z * B τ z := by
  have h0 (a : Vel × Vel → ℝ) :
      ∃ B : Factor, Poly B ∧ ∀ τ z, a z - a z = cutoffPower τ z * B τ z :=
    ⟨_, .scalar 0, by simp⟩
  induction h with
  | scalar c => exact h0 _
  | position i => exact h0 _
  | velocity i => exact h0 _
  | reciprocal => exact h0 _
  | cutoff => exact ⟨_, .scalar 1, by simp [cutoffPower]⟩
  | add _ _ ha hb =>
    obtain ⟨B, hB, h₁⟩ := ha
    obtain ⟨D, hD, h₂⟩ := hb
    refine ⟨_, hB.add hD, fun τ z => ?_⟩
    simp only [mul_add, ← h₁, ← h₂]
    ring
  | mul h k ha hb =>
    obtain ⟨B, hB, h₁⟩ := ha
    obtain ⟨D, hD, h₂⟩ := hb
    refine ⟨_, (hB.mul k).add (h.at_zero.mul hD), fun τ z => ?_⟩
    simp only [mul_add, ← mul_assoc (cutoffPower τ z) (B τ z), ← h₁]
    rw [mul_left_comm (cutoffPower τ z), ← h₂]
    ring

private theorem cutoff_absorption {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    (1 + a) ^ n * Real.exp (-a) ≤ n.factorial * Real.exp 1 := by
  have h := (div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ))).mp
    (Real.pow_div_factorial_le_exp (1 + a) (by positivity) n)
  apply (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq
  rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add, add_neg_cancel_right]

/-- Uniform envelope after multiplication by any polynomial factor.
One may set the inverse radius to zero as well. -/
theorem Poly.weighted (h : Poly A) (hp : 5 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ τ x v,
      |A τ (x, v) * model p ε τ 1 x v| ≤ C * ε * W p 1 x v := by
  obtain ⟨B, n, hB, hb⟩ := h.bound
  let K := (n.factorial : ℝ) * Real.exp 1
  have hK : 0 ≤ K := by unfold K; positivity
  have hC : 0 ≤ spatialCoeff p n := (Real.exp_pos _).le
  refine ⟨B * K * spatialCoeff p n, by positivity, fun ε he τ x v => ?_⟩
  have hF := free_pos p he 1 x v
  have hn := bracket_pos x
  rw [model, abs_mul, abs_of_pos (mul_pos (Real.exp_pos _) hF)]
  apply (mul_le_mul_of_nonneg_right (hb τ (x, v)) (mul_pos (Real.exp_pos _) hF).le).trans
  have hH : H 1 x v = bracket x := by simp [H, Y]
  rw [polyScale, mul_pow]
  calc
    _ = B * (((1 + cutoffPower τ (x, v)) ^ n * Real.exp (-cutoffPower τ (x, v))) *
        (H 1 x v ^ n * free p ε 1 x v)) := by rw [hH]; ring
    _ ≤ B * (K * (spatialCoeff p n * ε * W p 1 x v)) := by
      apply mul_le_mul_of_nonneg_left _ hB
      exact mul_le_mul (cutoff_absorption (cutoffPower_nonneg _ _) n)
        (spatial_free hp he.le n 1 x v) (by rw [hH]; positivity) hK
    _ = _ := by ring

/-- Inserting a squared velocity bracket weakens the envelope exponent by two. -/
theorem sq_mul_W_le (p t : ℝ) (x v : Vel) :
    bracket v ^ 2 * W p t x v ≤ W (p - 2) t x v := by
  rw [W, W, ← mul_assoc, ← Real.rpow_ofNat, ← Real.rpow_add (bracket_pos v),
    show (2 : ℝ) + -p = -(p - 2) by ring]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (one_le_bracket _) (by unfold m; linarith)) (Real.rpow_nonneg (bracket_pos v).le _)

/-- The cancellation in a commuted profile on the focusing slice. -/
theorem Poly.weighted_difference (h : Poly A) (hp : 5 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ τ x v,
      |A τ (x, v) * model p ε τ 1 x v - A 0 (x, v) * model p ε 0 1 x v| ≤
        C * (ε * τ ^ 2) * W (p - 2) 1 x v := by
  obtain ⟨B, hB, hdiff⟩ := h.difference
  obtain ⟨C, hC, hc⟩ := hB.weighted hp
  obtain ⟨D, hD, hd⟩ := h.weighted hp
  refine ⟨C + D, add_nonneg hC hD, fun ε he τ x v => ?_⟩
  let a := cutoffPower τ (x, v)
  have ha : 0 ≤ a := cutoffPower_nonneg _ _
  have hE : |1 - Real.exp (-a)| ≤ a := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)))]
    linarith only [Real.add_one_le_exp (-a)]
  have h₁ := mul_le_mul_of_nonneg_left (hc ε he τ x v) ha
  have h₂ := mul_le_mul hE (hd ε he 0 x v) (abs_nonneg _)
    (show 0 ≤ a from ha)
  rw [← abs_of_nonneg ha, ← abs_mul, abs_of_nonneg ha] at h₁
  rw [← abs_mul] at h₂
  have h₃ := (abs_sub _ _).trans (add_le_add h₁ h₂)
  have h₄ : model p ε τ 1 x v = Real.exp (-a) * model p ε 0 1 x v := by
    rw [model_zero]
    rfl
  have h₅ : A τ (x, v) = A 0 (x, v) + a * B τ (x, v) := by
    rw [add_comm]
    exact (sub_eq_iff_eq_add.mp (hdiff τ (x, v)))
  rw [h₅, h₄]
  rw [h₄] at h₃
  refine le_trans (le_trans (le_of_eq ?_) h₃) ?_
  · congr 1
    ring
  · apply le_trans _ (mul_le_mul_of_nonneg_left (sq_mul_W_le p 1 x v) (by positivity))
    unfold a cutoffPower
    exact le_of_eq (by ring)

/-- The difference of the truncated and full free profiles has a uniform
inverse-square bound after any commuted word, at every real time. -/
theorem truncated_word_error (hp : 5 < p) (I : List TransportField) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ R t : ℝ,
      SliceBound (p - 2) t (C * (ε * R⁻¹ ^ 2)) (word I (truncated p ε R - free p ε)) := by
  obtain ⟨A, hA, h⟩ := word_model p I
  obtain ⟨C, hC, hb⟩ := hA.weighted_difference hp
  refine ⟨C, hC, fun ε he R t x v => ?_⟩
  rw [word_sub (truncated_phase_smooth p ε R t) (free_phase_smooth p ε t),
    Pi.sub_apply, Pi.sub_apply, ← model_inv, ← model_zero p ε]
  let y := x - t • v
  have ht (τ : ℝ) :=
    word_free_transport (model_smooth p ε τ) (model_line p ε τ) I
  have hxt : y + t • v = x := sub_add_cancel _ _
  have hu (τ : ℝ) := (ht τ t y v).trans (ht τ 1 y v).symm
  have hw := (W_on_characteristic (p - 2) t y v).trans
    (W_on_characteristic (p - 2) 1 y v).symm
  simp only [hxt] at hu hw
  rw [hu, hu 0, hw, h ε R⁻¹ (y + (1 : ℝ) • v, v), h ε 0 (y + (1 : ℝ) • v, v)]
  exact hb ε he R⁻¹ _ v

end Boltzmann.Initial
