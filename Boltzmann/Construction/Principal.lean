module

public import Boltzmann.Construction.Coefficients
public import Boltzmann.Construction.Glaeser
public import Boltzmann.Collision.Operator
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Dissipation at the highest derivative order

Section 4, (4.7) `eq:principal`. The gain–loss identity and estimates hold in a
real Hilbert space, so that the dimension of the vector of differentiated words
never enters. The small displacement estimate retains the squared difference. The
complementary estimate uses only the first power of the ratio of barriers.

Main declarations
* `principal_identity`
* `principal_integral`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open MeasureTheory Set
open scoped RealInnerProductSpace Classical

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {G G' : F} {B B' A a : ℝ}

/-- Gain–loss energy identity before any integration. -/
theorem principal_identity (G G' : F) (A a : ℝ) :
    2 * ⟪G, A • G' - a • G⟫ =
      A * (‖G'‖ ^ 2 - ‖G‖ ^ 2 - ‖G' - G‖ ^ 2) + 2 * (A - a) * ‖G‖ ^ 2 := by
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_sub_sq_real, real_inner_comm G G']
  ring

/-- Small-jump part of `eq:principal`. The three costs are the curvature
of the squared barrier, the difference of radial coefficients, and a
fixed-regularisation correction proportional to the barrier gap. -/
theorem principal_small (hG : ‖G‖ ≤ B) (hG' : ‖G'‖ ≤ B') (ha : 0 ≤ a) (hA : a ≤ A) :
    2 * ⟪G, A • G' - a • G⟫ + a * ‖G' - G‖ ^ 2 ≤
      A * (B' ^ 2 - B ^ 2) + 2 * (A - a) * B ^ 2 + A * (B ^ 2 - ‖G‖ ^ 2) := by
  rw [principal_identity]
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) hG 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) hG' 2
  linarith only [mul_le_mul_of_nonneg_left h₂ (ha.trans hA),
    mul_le_mul_of_nonneg_right hA (sq_nonneg ‖G' - G‖),
    mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hA)]

/-- Complementary large-jump part of `eq:principal`. -/
theorem principal_large (hG : ‖G‖ ≤ B) (hG' : ‖G'‖ ≤ B') (ha : 0 ≤ a) (hA : 0 ≤ A) :
    2 * ⟪G, A • G' - a • G⟫ ≤ 2 * A * B * B' := by
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have h := (real_inner_le_norm G G').trans
    (mul_le_mul hG hG' (norm_nonneg _) ((norm_nonneg _).trans hG))
  linarith only [mul_le_mul_of_nonneg_left h hA, mul_nonneg ha (sq_nonneg ‖G‖)]

/-- At every nonnegative speed the coefficients of the regularised
Carleman integrand have the sign needed for the dissipation estimate. -/
theorem principal_radial {γ n r : ℝ} (hγ : -3 < γ) (hn : 0 < n) (hr : 0 ≤ r) (ρ : ℝ)
    (hG : ‖G‖ ≤ B) (hG' : ‖G'‖ ≤ B') :
    let A := Real.sqrt (1 + ρ ^ 2) ^ 3 * radialApprox γ n (r * Real.sqrt (1 + ρ ^ 2))
    let a := radialApprox γ n r
    2 * ⟪G, A • G' - a • G⟫ + a * ‖G' - G‖ ^ 2 ≤
      A * (B' ^ 2 - B ^ 2) + 2 * (A - a) * B ^ 2 + A * (B ^ 2 - ‖G‖ ^ 2) := by
  apply principal_small hG hG' (radialApprox_nonneg γ hn hr)
  rw [mul_comm r]
  exact radialApprox_le_dilation hγ hn hr (Real.one_le_sqrt.mpr (le_add_of_nonneg_right
    (sq_nonneg _)))

/-- Cost on each jump. Only the small displacement region uses the
curvature of the squared barrier. -/
def principalCost {X : Type*} (S : Set X) (A a W' : X → ℝ) (B : ℝ) : X → ℝ :=
  S.piecewise (fun x => A x * (W' x ^ 2 - B ^ 2) + 2 * (A x - a x) * B ^ 2)
    (fun x => 2 * A x * B * W' x)

/-- Integral form of `eq:principal` as a reduction to integrals of the
barrier alone. The measure can incorporate the (nonnegative) density
of the partner. The set `S` selects small jumps. -/
theorem principal_integral [CompleteSpace F] {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {S : Set X} (hS : MeasurableSet S)
    {A a W' : X → ℝ} {H' : X → F}
    (hG : ‖G‖ ≤ B)
    (hb : ∀ᵐ x ∂μ, ‖H' x‖ ≤ W' x ∧ 0 ≤ a x ∧ a x ≤ A x)
    (hI : Integrable (fun x => A x • H' x - a x • G) μ)
    (hD : IntegrableOn (fun x => a x * ‖H' x - G‖ ^ 2) S μ)
    (hC : Integrable (principalCost S A a W' B) μ)
    (hA : IntegrableOn A S μ) :
    2 * ⟪G, ∫ x, A x • H' x - a x • G ∂μ⟫ +
      (∫ x in S, a x * ‖H' x - G‖ ^ 2 ∂μ) ≤
      (∫ x, principalCost S A a W' B x ∂μ) + (∫ x in S, A x ∂μ) * (B ^ 2 - ‖G‖ ^ 2) := by
  have h₁ := (hI.const_inner (𝕜 := ℝ) G).const_mul 2
  have h₂ := (integrable_indicator_iff hS).mpr hD
  have h₃ := ((integrable_indicator_iff hS).mpr hA).mul_const (B ^ 2 - ‖G‖ ^ 2)
  rw [← integral_inner (𝕜 := ℝ) hI G, ← integral_const_mul, ← integral_indicator hS,
    ← integral_indicator hS, ← integral_mul_const, ← integral_add h₁ h₂, ← integral_add hC h₃]
  apply integral_mono_ae (h₁.add h₂) (hC.add h₃)
  filter_upwards [hb] with x hx
  by_cases h : x ∈ S
  · simp only [Pi.add_apply, indicator_of_mem h, principalCost, piecewise, h, ite_true]
    exact principal_small hG hx.1 hx.2.1 hx.2.2
  · simp only [Pi.add_apply, indicator_of_notMem h, principalCost, piecewise, h, ite_false,
      zero_mul, add_zero]
    exact principal_large hG hx.1 hx.2.1 (hx.2.1.trans hx.2.2)

end Boltzmann
