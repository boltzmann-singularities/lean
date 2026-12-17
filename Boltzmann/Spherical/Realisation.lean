module

public import Boltzmann.Spherical.Lift
public import Boltzmann.Spherical.Main

/-!
# A full-sphere realisation for every admissible angular density

The hypotheses of Theorem 1 (`theo:main`) concern the folded density
only up to null sets. In `exists_full_sphere` an even Borel cross section
realises that density and gives the same collision values as the original
one. Thus the full-sphere formulation of `eq:boltz` (1.1) also represents
the entire class in the polar statement.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Spherical
open MeasureTheory

/-- The signed collision value is unchanged when the folded density
is replaced by another version agreeing almost everywhere. -/
theorem Agreement.congr {γ : ℝ} {N : Bool} {b β : ℝ → ℝ}
    (h : Agreement γ N b) (he : density b =ᵐ[angleVolume] β)
    (f : Vel → ℝ) (hf : Continuous f) (v : Vel) (q : ℝ) :
    Value γ N b f v q ↔ BoltzmannChallenge.CollisionValue γ N β f v q := by
  rw [h f hf, BoltzmannChallenge.CollisionValue,
    BoltzmannChallenge.CollisionValue, angular_congr he]

/-- For every admissible folded density, construct a symmetric Borel
cross section. Its full-sphere equation has exactly the same collision
values on continuous profiles. Theorem 1, uniqueness and Corollary 5
all hold for this single choice of cross section. -/
theorem exists_full_sphere {p γ s : ℝ} {N : Bool} {β : ℝ → ℝ}
    (hp : Parameters p γ s N) (hm : AEMeasurable β angleVolume)
    (hβ : ∀ᵐ θ ∂angleVolume, 0 ≤ β θ)
    (hN : N = true → BoltzmannChallenge.AngularNoncutoff β s)
    (hC : N = false → BoltzmannChallenge.AngularCutoff β) :
    ∃ b : ℝ → ℝ, Measurable b ∧ Nonnegative b ∧ Function.Even b ∧
      density b =ᵐ[angleVolume] β ∧
      (∀ f : Vel → ℝ, Continuous f → ∀ v q, Value γ N b f v q ↔
        BoltzmannChallenge.CollisionValue γ N β f v q) ∧
      Focusing p γ s N b ∧ SchwartzApproximation p γ s N b := by
  obtain ⟨b, hb, hn, hv, he⟩ := exists_lift hp hm hβ hN hC
  have h₁ : N = true → BoltzmannChallenge.AngularNoncutoff (density b) s :=
    fun h => AngularNoncutoff.congr (hN h) he.symm
  have h₂ : N = false → BoltzmannChallenge.AngularCutoff (density b) :=
    fun h => AngularCutoff.congr (hC h) he.symm
  have ha := agreement γ hb hn hp.s_nonneg hp.s_lt h₁ h₂
  exact ⟨b, hb, hn, hv, he, ha.congr he,
    finite_time_focusing p γ s N b hp.p_gt hp.γ_gt hp.γ_le hp.s_nonneg hp.s_lt hb hn h₁
      (fun h => ⟨hp.cutoff h, h₂ h⟩)⟩

end Boltzmann.Spherical
