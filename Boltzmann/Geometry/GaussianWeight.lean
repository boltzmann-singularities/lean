module

public import Boltzmann.Geometry.CutoffWeight
public import Boltzmann.Data.Gaussian

/-!
# The Gaussian alternative in the cutoff estimate

Section 4, Proposition 3 (`prop:uniform`), cutoff discussion after
`eq:uniform`. Conservation of the sum of the squared transported
coordinates gives an exact expression for the gain quotient.
The relative velocity in its remaining Gaussian is z−v+q, of
length at least |z−v|.

See `Geometry.incoming_speed` and `Geometry.gaussian_line_bound`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry
open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal

/-- Gaussian envelope from the cutoff proof of `eq:uniform`. -/
def gaussianWeight (p : ℝ) : Gas :=
  fun t x v => bracket v ^ (-p) * Real.exp (-(‖Y t x v‖ ^ 2) / 2)

/-- Positivity allows the comparison in the weighted supremum norm. -/
theorem gaussianWeight_pos (p t : ℝ) (x v : Vel) : 0 < gaussianWeight p t x v :=
  mul_pos (Real.rpow_pos_of_pos (bracket_pos _) _) (Real.exp_pos _)

/-- The tilted free profile obeys the Gaussian bound. -/
theorem free_le_gaussianWeight (p : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) (x v : Vel) :
    free p ε t x v ≤ Real.exp (tilt p ^ 2 / 2) * ε * gaussianWeight p t x v := by
  apply (free_upper p hε t x v).trans_eq
  rw [gaussianWeight, sub_eq_add_neg, Real.exp_add, neg_div]
  ring

/-- The polynomial envelope controls the Gaussian envelope at every velocity. -/
theorem gaussianWeight_le_W {p : ℝ} (hp : 5 < p) (t : ℝ) (x v : Vel) :
    gaussianWeight p t x v ≤ Real.exp ((1 + m p ^ 2) / 2) * W p t x v := by
  rw [gaussianWeight, W, mul_left_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (gaussian_le_bracket_rpow_neg (by unfold m; linarith) _)
    (Real.rpow_nonneg (bracket_pos v).le _)

/-- Affine transport preserves the sum of squared norms under an orthogonal jump. -/
theorem Y_orthogonal_energy (t : ℝ) (x : Vel) {v z q : Vel} (ho : ⟪z - v, q⟫ = 0) :
    ‖Y t x z‖ ^ 2 + ‖Y t x (v + q)‖ ^ 2 =
      ‖Y t x v‖ ^ 2 + ‖Y t x (z + q)‖ ^ 2 := by
  have he (w : Vel) : Y t x (w + q) = Y t x w + (1 - t) • q := by
    simp only [Y, smul_add, add_assoc]
  have hi : ⟪z, q⟫ = ⟪v, q⟫ := sub_eq_zero.mp ((inner_sub_left _ _ _).symm.trans ho)
  rw [he v, he z, norm_add_sq_real (Y t x v), norm_add_sq_real (Y t x z)]
  simp only [Y, real_inner_smul_right, inner_add_left, real_inner_smul_left, hi]
  ring


/-- Exact loss-plus-gain quotient for the Gaussian weight. -/
theorem gaussian_quotient (p t : ℝ) (x : Vel) {v z q : Vel} (ho : ⟪z - v, q⟫ = 0) :
    gaussianWeight p t x z *
      (1 + gaussianWeight p t x (v + q) / gaussianWeight p t x v) =
      bracket z ^ (-p) * (Real.exp (-(‖Y t x z‖ ^ 2) / 2) +
        (bracket v / bracket (v + q)) ^ p * Real.exp (-(‖Y t x (z + q)‖ ^ 2) / 2)) := by
  have hv := bracket_pos v
  have hv' := bracket_pos (v + q)
  have he : Real.exp (-(‖Y t x (z + q)‖ ^ 2) / 2) =
      Real.exp (-(‖Y t x z‖ ^ 2) / 2) * Real.exp (-(‖Y t x (v + q)‖ ^ 2) / 2) /
        Real.exp (-(‖Y t x v‖ ^ 2) / 2) := by
    rw [← Real.exp_add, ← Real.exp_sub]
    congr 1
    linarith only [Y_orthogonal_energy t x ho]
  unfold gaussianWeight
  rw [he, Real.div_rpow hv.le hv'.le, Real.rpow_neg hv.le, Real.rpow_neg hv'.le]
  field_simp

/-- The incoming partner travels at least as fast relative to v as the
outgoing partner, because the jump is perpendicular. -/
theorem incoming_speed {v z q : Vel} (ho : ⟪z - v, q⟫ = 0) :
    ‖z - v‖ ≤ ‖z + q - v‖ := by
  rw [show z + q - v = z - v + q by abel]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_add_sq_real, ho, mul_zero, add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)


/-- Time integration of one Gaussian at a relative speed at least r. -/
theorem gaussian_line_bound {ν : Measure ℝ} {V B M r : ℝ}
    (h : LineControl ν 2 V B M) (y v z : Vel) (hr : r ≤ ‖z - v‖) :
    (∫⁻ t, ENNReal.ofReal (Real.exp (-(‖Y t (y + t • v) z‖ ^ 2) / 2)) ∂ν) ≤
      ENNReal.ofReal (Real.exp ((1 + (2 : ℝ) ^ 2) / 2) * (M * cutoffRate V B r)) := by
  have hρ : (1 : ℝ) ∈ Ioc 0 1 := ⟨one_pos, le_rfl⟩
  have hi : lineIntegral ν 2 1 (y + v) (z - v) ≤ ENNReal.ofReal (M * cutoffRate V B r) := by
    unfold cutoffRate
    split
    · rename_i hr'
      have hd := h.decay 1 hρ (y + v) (z - v) (by rw [one_mul]; exact hr'.trans hr)
      rcases le_total 1 (2 * B / V) with hl|hl
      · rw [min_eq_left hl, mul_one]
        exact h.uniform 1 hρ _ _
      · rw [min_eq_right hl]
        exact hd
    · rw [mul_one]
      exact h.uniform 1 hρ _ _
  rw [lineIntegral, Real.one_rpow, ENNReal.ofReal_one, one_mul] at hi
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply le_trans _ (mul_le_mul_right hi _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun t => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  rw [show Y t (y + t • v) z = y + v + (1 - t) • (z - v) by unfold Y; module]
  exact gaussian_le_bracket_rpow_neg (by norm_num) _

end Boltzmann.Geometry
