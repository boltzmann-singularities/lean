module

public import Boltzmann.ChallengeStatement.Main

/-!
# Theorem 1 and the results of §6 in the original angular variables

The proof of `theo:main` and `sec:consequences` imports the definitions
of the challenge through the library. No comparator input is imported.
-/

@[expose] public section
noncomputable section
namespace BoltzmannChallenge
open MeasureTheory Set Filter Topology
open scoped Real RealInnerProductSpace ContDiff FourierTransform

/-- Theorem 1, applied to a folded angular density in the original
polar-angle coordinates. This includes the uniqueness proposition and
the corollary about approximation by Schwartz data in §6. -/
theorem finite_time_focusing :
    ∀ (p γ s : ℝ) (N : Bool) (β : ℝ → ℝ),
      5 < p → -3 < γ → γ ≤ 1 → 0 ≤ s → s < 1 →
      AEMeasurable β (volume.restrict (Ioc (0 : ℝ) (π / 2))) →
      (∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) (π / 2)), 0 ≤ β θ) →
      (N = true → AngularNoncutoff β s) →
      (N = false → s = 0 ∧ AngularCutoff β) →
      Focusing p γ s N β ∧
      SchwartzApproximation p γ s N β := by
  exact Boltzmann.challenge_statement

end BoltzmannChallenge
