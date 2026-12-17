module

public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Determination of the latitude law

For the surface-area normalisation in §1, `eq:boltz`, the sphere
coordinate and the proposed uniform law have the same moments.
Polynomial approximation on the common compact support then identifies
their measures.

Equation (1.1) (`eq:boltz`). See `Area.integral_close` and `Area.eq_of_moments`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Area
open MeasureTheory Set Filter

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Continuous functions are integrable against the projected sphere law
and its proposed one-dimensional representation. -/
theorem integrable_coordinate (hμ : ∀ᵐ x ∂μ, x ∈ Icc (-1 : ℝ) 1)
    {g : ℝ → ℝ} (hg : Continuous g) : Integrable g μ := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1) hg.continuousOn
  exact (integrable_const B).mono' hg.aestronglyMeasurable (hμ.mono fun x hx => hB x hx)

/-- Replace a continuous function by a polynomial on the projected
interval at the cost of the uniform approximation error. -/
theorem integral_close (hμ : ∀ᵐ x ∂μ, x ∈ Icc (-1 : ℝ) 1)
    {g : ℝ → ℝ} (hg : Continuous g) {P : Polynomial ℝ} {ε : ℝ}
    (hp : ∀ x ∈ Icc (-1 : ℝ) 1, |P.eval x - g x| < ε) :
    |(∫ x, P.eval x ∂μ) - (∫ x, g x ∂μ)| ≤ ε := by
  rw [← integral_sub (integrable_coordinate hμ P.continuous) (integrable_coordinate hμ hg)]
  have hb : ∀ᵐ x ∂μ, ‖P.eval x - g x‖ ≤ ε := by
    filter_upwards [hμ] with x hx
    simpa only [Real.norm_eq_abs] using (hp x hx).le
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hb

/-- Equality of all integer moments on the support interval implies
equality of the probability measures. -/
theorem eq_of_moments (hμ : ∀ᵐ x ∂μ, x ∈ Icc (-1 : ℝ) 1)
    (hν : ∀ᵐ x ∂ν, x ∈ Icc (-1 : ℝ) 1)
    (h : ∀ n : ℕ, (∫ x, x ^ n ∂μ) = (∫ x, x ^ n ∂ν)) : μ = ν := by
  have hpoly (P : Polynomial ℝ) : (∫ x, P.eval x ∂μ) = (∫ x, P.eval x ∂ν) := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ =>
      simp only [Polynomial.eval_add]
      rw [integral_add (integrable_coordinate hμ P.continuous)
        (integrable_coordinate hμ Q.continuous),
        integral_add (integrable_coordinate hν P.continuous)
        (integrable_coordinate hν Q.continuous), hP, hQ]
    | monomial n c =>
      simp only [Polynomial.eval_monomial, integral_const_mul, h n]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨P, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f
    f.continuous.continuousOn (ε/2) (by positivity)
  have h₁ := integral_close hμ f.continuous hp
  have h₂ := integral_close hν f.continuous hp
  rw [hpoly P, abs_sub_comm] at h₁
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end Boltzmann.Area
