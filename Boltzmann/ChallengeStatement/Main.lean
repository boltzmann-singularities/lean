module

public import Boltzmann.MainTheorem
public import Boltzmann.Angular.Representative
public import Boltzmann.ChallengeStatement.Schwartz

/-!
# Theorem 1 for angular densities given up to null sets

We pass from Borel representatives to arbitrary Lebesgue measurable
densities on the physical angle interval in §1, `eq:boltz` (1.1). All the
integrals in the comparison statement depend only on the measure.
`challenge_statement` is Theorem 1 with the additional conclusions of §6.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open Set Filter MeasureTheory
open scoped Real

/-- Physical angle measure is invariant under changes on a null set. -/
theorem angular_congr {β β' : ℝ → ℝ} (h : β =ᵐ[angleVolume] β') :
    BoltzmannChallenge.angular β = BoltzmannChallenge.angular β' :=
  withDensity_congr_ae (h.mono fun _ he => congrArg ENNReal.ofReal he)

/-- Theorem 1, applied to a folded angular density in the original
polar-angle coordinates. This includes the uniqueness proposition and
the corollary about approximation by Schwartz data in §6. -/
theorem challenge_statement :
    ∀ (p γ s : ℝ) (N : Bool) (β : ℝ → ℝ),
      5 < p → -3 < γ → γ ≤ 1 → 0 ≤ s → s < 1 →
      AEMeasurable β (volume.restrict (Ioc (0 : ℝ) (π / 2))) →
      (∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) (π / 2)), 0 ≤ β θ) →
      (N = true → BoltzmannChallenge.AngularNoncutoff β s) →
      (N = false → s = 0 ∧ BoltzmannChallenge.AngularCutoff β) →
      BoltzmannChallenge.Focusing p γ s N β ∧
      BoltzmannChallenge.SchwartzApproximation p γ s N β := by
  intro p γ s N β hp hg hg' hs hs' hm hβ hn hc
  have h : Parameters p γ s N := ⟨hp, hg, hg', hs, hs', fun hN => (hc hN).1⟩
  obtain ⟨L, he, _, _⟩ :=
    AngularLaw.exists_representative h hm hβ hn (fun hN => (hc hN).2)
  have hf := (focusingWithUniqueness_holds h L).physical h
  have ha := (schwartzApproximation_holds h L).physical h
  unfold BoltzmannChallenge.Focusing BoltzmannChallenge.UniqueSolution at hf ⊢
  unfold BoltzmannChallenge.SchwartzApproximation at ha ⊢
  unfold BoltzmannChallenge.Solution BoltzmannChallenge.CollisionValue at hf ha ⊢
  rw [angular_congr he] at hf ha
  exact ⟨hf, ha⟩

end Boltzmann
