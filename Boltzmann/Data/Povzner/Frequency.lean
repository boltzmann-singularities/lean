module

public import Boltzmann.Geometry.Ordinary
public import Boltzmann.Construction.Coefficients

/-!
# Collision frequencies for the moment argument

The proof of `eq:mom` (5.1) in §5 uses two different estimates. At fixed cutoff
the collision frequency is bounded. Uniformly in that cutoff, even after assigning
three powers of H or one power of V to the partner, the frequency grows at most
like 1 + V X⁻³.

The two estimates are `fixed_frequency` and `uniform_frequency`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Povzner
open MeasureTheory Geometry Metric Set

/-- Fixed regularisation bound on the loss frequency, before multiplying
by the constant in the pointwise estimate on f. -/
def fixedConst (p γ j : ℝ) : ℝ :=
  (∫ z, localKernel γ z) + j ^ max γ 0 * tailMass p

/-- This coefficient is nonnegative. -/
theorem fixedConst_nonneg (p γ : ℝ) {j : ℝ} (hj : 0 < j) : 0 ≤ fixedConst p γ j :=
  add_nonneg (integral_nonneg (localKernel_nonneg _))
    (mul_nonneg (by positivity) (tailMass_nonneg _))

/-- The bound uniform in the radial and angular regularisations. -/
def freqConst (p γ : ℝ) : ℝ :=
  (∫ z, localKernel γ z) + convCoeff (p - 1) + tailMass (p - 2)

/-- Nonnegativity of the uniform coefficient. -/
theorem freqConst_nonneg (p γ : ℝ) : 0 ≤ freqConst p γ :=
  add_nonneg (add_nonneg (integral_nonneg (localKernel_nonneg _))
    (convCoeff_nonneg _)) (tailMass_nonneg _)

/-- The regularised profile is measurable. -/
theorem measurable_radial (γ j : ℝ) : Measurable (radialApprox γ j) := by
  unfold radialApprox
  fun_prop

/-- Near the diagonal a local kernel suffices. -/
theorem frequency_near {γ j A y : ℝ} (hj : 0 < j) (hy : 0 ≤ y)
    (hy' : y ≤ A) (v w : Vel) (hr : ‖v - w‖ < 1) :
    radialApprox γ j ‖v - w‖ * y ≤ A * localKernel γ (w - v) := by
  rw [norm_sub_rev] at hr ⊢
  rw [localKernel, indicator_of_mem (mem_ball_zero_iff.mpr hr), mul_comm A]
  exact mul_le_mul (radialApprox_le γ hj (norm_nonneg _)) hy' hy (by positivity)

/-- Bounded collision frequency at fixed regularisation. -/
theorem fixed_frequency {γ j p A : ℝ} (hγ : -3 < γ) (hj : 0 < j) (hp : 3 < p)
    (hA : 0 ≤ A) {f : Vel → ℝ} (hf : Measurable f) (hf0 : ∀ w, 0 ≤ f w)
    (hfb : ∀ w, f w ≤ A * bracket w ^ (-p)) (v : Vel) :
    IntegralBound (fun w => radialApprox γ j ‖v - w‖ * f w) (A * fixedConst p γ j) volume := by
  have h₀ := local_bound hγ v
  have h₁ : IntegralBound (fun w => bracket w ^ (-p)) (tailMass p) volume :=
    ⟨integrable_bracket_rpow_neg hp, le_rfl⟩
  have hj' : 0 ≤ j ^ max γ 0 := by positivity
  have hm := measurable_radial γ j
  refine ((h₀.add (h₁.const_mul hj')).const_mul hA).mono
    (by fun_prop) (fun w => mul_nonneg (radialApprox_nonneg _ hj (norm_nonneg _)) (hf0 w)) ?_
  intro w
  have hu := bracket_pos w
  rw [mul_add]
  rcases lt_or_ge ‖v - w‖ 1 with hr | hr
  · have hw := (hfb w).trans (mul_le_of_le_one_right hA
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket w) (by linarith)))
    exact (frequency_near hj (hf0 w) hw v w hr).trans (le_add_of_nonneg_right (by positivity))
  have hk := (radialApprox_le_fixed γ hj (norm_nonneg (v - w))).trans
    (mul_le_of_le_one_right hj' (Real.rpow_le_one_of_one_le_of_nonpos hr (min_le_right _ _)))
  exact (mul_le_mul hk (hfb w) (hf0 _) hj').trans
    ((le_of_eq (by ring)).trans
      (le_add_of_nonneg_left (mul_nonneg hA (localKernel_nonneg _ _))))

/-- Common majorant after moving powers of the observable to the partner. -/
def partnerWeight (p t : ℝ) (x w : Vel) : ℝ :=
  bracket w ^ (-(p - 1)) * H t x w ^ (-p)

/-- A useful pointwise upper bound on the partner weight. -/
theorem partnerWeight_le {p : ℝ} (hp : 5 < p) (t : ℝ) (x w : Vel) :
    partnerWeight p t x w ≤ bracket w ^ (-(p - 1)) :=
  mul_le_of_le_one_right (Real.rpow_nonneg (bracket_pos _).le _)
    (Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _) (by linarith))

/-- One velocity power fits inside the common majorant. -/
theorem velocity_mul_W_le (p t : ℝ) (x w : Vel) :
    bracket w * W p t x w ≤ partnerWeight p t x w := by
  unfold W partnerWeight
  rw [← mul_assoc, show -(p - 1) = 1 + -p by ring,
    Real.rpow_add (bracket_pos _), Real.rpow_one]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_le_bracket _) (by unfold m; linarith))
    (mul_nonneg (bracket_pos _).le (Real.rpow_nonneg (bracket_pos _).le _))

/-- Three powers of the transported bracket fit inside the same majorant. -/
theorem spatial_mul_W_le (p t : ℝ) (x w : Vel) :
    H t x w ^ 3 * W p t x w ≤ partnerWeight p t x w := by
  have hh : 0 < H t x w := bracket_pos _
  unfold W partnerWeight
  rw [mul_left_comm, ← Real.rpow_ofNat, ← Real.rpow_add hh]
  exact mul_le_mul
    (Real.rpow_le_rpow_of_exponent_le (one_le_bracket _) (by linarith))
    (Real.rpow_le_rpow_of_exponent_le (one_le_bracket _) (by unfold m; linarith))
    (by positivity) (Real.rpow_nonneg (bracket_pos _).le _)

private theorem frequency_far {p γ j A y : ℝ} (hp : 5 < p) (hγ : γ ≤ 1)
    (hj : 0 < j) (hA : 0 ≤ A) (t : ℝ) (x v w : Vel) (hr : 1 ≤ ‖v - w‖)
    (hy : 0 ≤ y) (hy' : y ≤ A * partnerWeight p t x w) :
    radialApprox γ j ‖v - w‖ * y ≤ A * ((localKernel γ (w - v) +
        bracket v * partnerWeight p t x w) + bracket w ^ (-(p - 2))) := by
  have hu := bracket_pos w
  have hv := bracket_pos v
  have hk : radialApprox γ j ‖v - w‖ ≤ bracket v + bracket w := by
    apply (radialApprox_le γ hj (norm_nonneg _)).trans
    apply (Real.rpow_le_rpow_of_exponent_le hr hγ).trans
    rw [Real.rpow_one]
    exact norm_sub_le_brackets v w
  have hw : bracket w * partnerWeight p t x w ≤ bracket w ^ (-(p - 2)) := by
    apply (mul_le_mul_of_nonneg_left (partnerWeight_le hp t x w) hu.le).trans_eq
    rw [show -(p - 2) = 1 + -(p - 1) by ring, Real.rpow_add hu, Real.rpow_one]
  apply (mul_le_mul hk hy' hy (add_nonneg hv.le hu.le)).trans
  rw [mul_left_comm, add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (le_add_of_nonneg_left (localKernel_nonneg _ _)) hw) hA

private theorem partner_convolution {p t : ℝ} (hp : 5 < p) (ht : |1 - t| ≤ 1)
    (x : Vel) :
    IntegralBound (partnerWeight p t x) (convCoeff (p - 1) * (bracket x ^ 3)⁻¹) volume := by
  have hp' : 3 < p - 1 := by linarith
  refine ⟨integrable_weight hp' (show 0 ≤ p by linarith) t x,
    (convolution_le hp' (show p - 1 ≤ p by linarith) ht x).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (convCoeff_nonneg _)
  rw [← Real.rpow_ofNat, ← Real.rpow_neg (bracket_pos x).le]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_bracket _) (by linarith)

private theorem freq_combine {a b c V X : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hV : 0 ≤ V) (hX : 0 < X) :
    a + V * (b * (X ^ 3)⁻¹) + c ≤
      (a + b + c) * (1 + V / X ^ 3) := by
  rw [div_eq_mul_inv]
  linarith only [hb, mul_nonneg (add_nonneg ha hc)
    (show 0 ≤ V * (X ^ 3)⁻¹ by positivity)]

/-- Uniform partner estimate with one velocity power or three H powers. -/
theorem uniform_frequency {p γ j t A : ℝ} (hp : 5 < p) (hγ : -3 < γ) (hγ' : γ ≤ 1)
    (hj : 0 < j) (ht : |1 - t| ≤ 1) (hA : 0 ≤ A) (x v : Vel)
    {f : Vel → ℝ} (hf : Measurable f) (hf0 : ∀ w, 0 ≤ f w)
    (hfb : ∀ w, f w ≤ A * partnerWeight p t x w) :
    IntegralBound (fun w => radialApprox γ j ‖v - w‖ * f w)
      (A * freqConst p γ * (1 + bracket v / bracket x ^ 3)) volume := by
  have h₀ := local_bound hγ v
  have h₁ := (partner_convolution hp ht x).const_mul (bracket_pos v).le
  have h₂ : IntegralBound (fun w => bracket w ^ (-(p - 2))) (tailMass (p - 2)) volume :=
    ⟨integrable_bracket_rpow_neg (by linarith), le_rfl⟩
  have hm := measurable_radial γ j
  rw [mul_assoc]
  have hbound := (((h₀.add h₁).add h₂).trans
    (freq_combine (integral_nonneg (localKernel_nonneg _)) (convCoeff_nonneg _)
      (tailMass_nonneg _) (bracket_pos _).le (bracket_pos _))).const_mul hA
  refine hbound.mono (by fun_prop) (fun w => mul_nonneg
    (radialApprox_nonneg _ hj (norm_nonneg _)) (hf0 w)) ?_
  intro w
  rcases lt_or_ge ‖v - w‖ 1 with hr | hr
  · have hw : f w ≤ A := (hfb w).trans (mul_le_of_le_one_right hA
      ((partnerWeight_le hp t x w).trans (Real.rpow_le_one_of_one_le_of_nonpos
        (one_le_bracket _) (by linarith))))
    have hh : 0 < H t x w := bracket_pos _
    have hu := bracket_pos w
    have hv := bracket_pos v
    apply (frequency_near hj (hf0 _) hw v w hr).trans
    apply mul_le_mul_of_nonneg_left _ hA
    unfold partnerWeight
    exact (le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  exact frequency_far hp hγ' hj hA t x v w hr (hf0 w) (hfb w)

end Boltzmann.Povzner
