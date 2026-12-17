module

public import Boltzmann.Geometry.PrincipalPoint

/-!
# The uniform part of the principal estimate

Section 4, Proposition 3 (`eq:principal`). The two angular estimates on the
sample space give a bound on the compensated pairing. Their constants are
independent of the regularisation and of the number of components.

Equation (4.7) (`eq:principal`). See `Principal.uniformCoeff_pos` and
`Principal.uniform_bound`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Principal
open MeasureTheory Geometry Fixed Set
open scoped ENNReal

/-- An upper integral estimate needs only the positive part of the
integrand. This permits signed corrections on either part of the angular split. -/
theorem integral_le_scaled {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} {a C : ℝ} (hf : Integrable f μ) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (h : ∀ᵐ u ∂μ, f u ≤ a * g u)
    (hi : (∫⁻ u, ENNReal.ofReal (g u) ∂μ) ≤ ENNReal.ofReal C) :
    (∫ u, f u ∂μ) ≤ a * C := by
  apply (integral_mono hf hf.pos_part (fun u => le_max_left _ _)).trans
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha hC)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hf.pos_part (ae_of_all _ (fun _ => le_max_right _ _)),
    ENNReal.ofReal_mul ha]
  apply le_trans _ (mul_le_mul_right hi _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [h] with u hu
  rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le, ← ENNReal.ofReal_mul ha]
  exact ENNReal.ofReal_le_ofReal hu

/-- Constant for both angular pieces in the principal term. -/
def uniformCoeff (p J S R : ℝ) : ℝ :=
  2 * J * (barrierHessianConstant p 2 + 1) * S + 4 * J * Real.exp 9 * R

/-- The uniform coefficient is strictly positive. -/
theorem uniformCoeff_pos {J S R : ℝ} (p : ℝ) (hJ : 0 < J) (hS : 0 < S) (hR : 0 < R) :
    0 < uniformCoeff p J S R := by
  have hh := curvature_nonneg p
  unfold uniformCoeff
  positivity


/-- Integrate the compensated expression on the ball and its complement. -/
theorem uniform_bound {ι : Type*} [Fintype ι] {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a : ℝ → ℝ} {f B : Vel → ℝ} {G : ι → Vel → ℝ} {x v : Vel}
    {p γ t J Cf S R Z : ℝ} (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1)
    (ha : RadialControl a γ J) (hf : ∀ z, 0 ≤ f z)
    (hc : 0 ≤ Cf) (hb : ∀ z, f z ≤ Cf * W p t x z)
    (h : Shape p t x v B) (hG : ∀ w, ‖pack G w‖ ≤ B w)
    (hr : ∀ u, 0 ≤ lossRate a f v u ∧ lossRate a f v u ≤ gainRate a f v u)
    (hi : Integrable (balance a f G B x v) (sampleLaw μ))
    (hS : 0 ≤ S) (hR : 0 ≤ R) (hZ : 0 ≤ Z)
    (hs : (∫⁻ u in smallSamples (1/16) x v, ENNReal.ofReal
      (‖u.1‖ ^ γ * W p t x (v + u.1) * (u.2.1 ^ 2 + (‖u.1‖ / L x v * u.2.1) ^ 2))
        ∂sampleLaw μ) ≤ ENNReal.ofReal (S * Z))
    (hl : (∫⁻ u in (smallSamples (1/16) x v)ᶜ, ENNReal.ofReal
      (‖u.1‖ ^ γ * W p t x (v + u.1) * W p t x (v + offset u))
        ∂sampleLaw μ) ≤ ENNReal.ofReal (R * Z * W p t x v)) :
    (∫ u, balance a f G B x v u ∂sampleLaw μ) ≤ uniformCoeff p J S R * Cf * Z * B v ^ 2 := by
  have hJ := ha.nonneg
  have hw := W_pos p t x v
  have hH := curvature_nonneg p
  have hm := measurableSet_smallSamples (1/16) x v
  have h₁ : 0 ≤ 2 * J * (barrierHessianConstant p 2 + 1) * Cf * B v ^ 2 := by positivity
  have h₂ : 0 ≤ 4 * J * Real.exp 9 * Cf * B v ^ 2 / W p t x v := by positivity

  have h₃ := integral_le_scaled (hi.integrableOn (s := smallSamples (1/16) x v))
    h₁ (mul_nonneg hS hZ) (by
      filter_upwards [ae_restrict_mem hm, ae_restrict_of_ae (Fixed.ae_angle hμ),
        ae_restrict_of_ae (ae_offset hμ)] with u hu hρ ho
      exact small_bound ha hf hc hb h hG hρ ho hu (hr u)) hs
  have h₄ := integral_le_scaled (hi.integrableOn (s := (smallSamples (1/16) x v)ᶜ))
    h₂ (by positivity) (by
      filter_upwards [ae_restrict_mem hm.compl, ae_restrict_of_ae (Fixed.ae_angle hμ)] with u hu hρ
      exact large_bound ha hf hc hb h hG hρ hu (hr u)) hl
  rw [← integral_add_compl hm hi]
  apply (add_le_add h₃ h₄).trans_eq
  unfold uniformCoeff
  field_simp

end Boltzmann.Principal
