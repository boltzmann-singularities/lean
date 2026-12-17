module

public import BoltzmannSoft.Phase.Plancherel
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Fourier multipliers of repeated forward differences

For the pre-focus Sobolev conclusion of Theorem 1 (`theo:main`,
§2.4), directional differences give a convenient alternative to
integrating phase derivatives by parts. This is the Fourier side of the finite-difference
argument used for the fractional phase regularity.

Main declarations `increment_fourier` and `increment_integrable`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real
open scoped FourierTransform RealInnerProductSpace Topology

namespace BoltzmannSoft.PhaseDifference

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Repeated forward difference in one fixed direction, before dividing
by any power of the step size. -/
def increment (F : E → ℂ) (a : E) : ℕ → E → ℂ
  | 0 => F
  | n+1 => fun x => increment F a n (x+a) - increment F a n x

/-- Translation and subtraction preserve the intersection of L¹ and L². -/
theorem increment_integrable {F : E → ℂ} (hi : Integrable F)
    (h₂ : Integrable (fun x => ‖F x‖ ^ 2)) (a : E) (j : ℕ) :
    Integrable (increment F a j) ∧ Integrable (fun x => ‖increment F a j x‖ ^ 2) := by
  induction j with
  | zero => exact ⟨hi,h₂⟩
  | succ j ih =>
    have hM := (memLp_two_iff_integrable_sq_norm ih.1.aestronglyMeasurable).mpr ih.2
    have hi' : Integrable (increment F a (j+1)) := (ih.1.comp_add_right a).sub ih.1
    exact ⟨hi', (memLp_two_iff_integrable_sq_norm hi'.aestronglyMeasurable).mp
      ((hM.comp_measurePreserving (measurePreserving_add_right volume a)).sub hM)⟩

private theorem fourier_sub_translate {F : E → ℂ} (hi : Integrable F) (a ξ : E) :
    𝓕 (fun x => F (x+a) - F x) ξ = ((fourierChar ⟪a, ξ⟫ : ℂ) - 1) * 𝓕 F ξ := by
  have ht : 𝓕 (fun x => F (x+a)) ξ = fourierChar ⟪a, ξ⟫ • 𝓕 F ξ :=
    congrFun (VectorFourier.fourierIntegral_comp_add_right fourierChar volume
      (innerₗ E) F a) ξ
  rw [sub_mul, one_mul, ← smul_eq_mul (fourierChar ⟪a, ξ⟫ : ℂ), ← Circle.smul_def,
    ← ht, Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
  simp_rw [smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).mpr (hi.comp_add_right a))
    ((Real.fourierIntegral_convergent_iff ξ).mpr hi)

/-- Fourier multiplier of a repeated increment with the `2π` convention. -/
theorem increment_fourier {F : E → ℂ} (hi : Integrable F)
    (h₂ : Integrable (fun x => ‖F x‖ ^ 2)) (a ξ : E) (j : ℕ) :
    𝓕 (increment F a j) ξ = ((fourierChar ⟪a, ξ⟫ : ℂ) - 1) ^ j * 𝓕 F ξ := by
  induction j with
  | zero => simp only [increment, pow_zero, one_mul]
  | succ j ih =>
    rw [increment, fourier_sub_translate (increment_integrable hi h₂ a j).1, ih,
      pow_succ', mul_assoc]

end BoltzmannSoft.PhaseDifference
