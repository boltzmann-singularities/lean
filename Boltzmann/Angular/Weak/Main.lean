module

public import Boltzmann.Angular.Weak.Exchange

/-!
# Agreement with the symmetric weak formulation

Section 5. For every compactly supported smooth spacetime test on the
open slab, the transport pairing equals minus one half the integrated
pair increment. The angular integral of the increment always takes the
azimuthal average first. No regularity in time across the focus is used.

Section 5 (`sec:limit`). See `Solves.symmetric` and `Solves.tendsto_symmetric`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Set Filter Topology Boltzmann.Symmetric Uniqueness
open scoped ContDiff

/-- The symmetric weak formulation of `eq:boltz` on the full open slab,
including absolute integrability of the tested quantities. -/
def SymmetricDistributional (γ : ℝ) (μ : Measure ℝ) (f : Gas) : Prop :=
  ∀ φ : Test, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ openSlab →
    IntegrableOn (fun z => f z.1 z.2.1 z.2.2 * transportTest φ z) openSlab ∧
    Integrable (density γ μ f φ) pairMeasure ∧
    (∫ z in openSlab, f z.1 z.2.1 z.2.2 * transportTest φ z) +
      (1/2 : ℝ) * (∫ z, density γ μ f φ z ∂pairMeasure) = 0

variable {p γ s K : ℝ} {N : Bool} {A : AngularLaw s N}
  {d : Vel → Vel → ℝ} {f : Gas} {α : Type*} {ε : α → ℝ} {F : α → Gas}

/-- The distributional solution also solves the symmetric formulation
under the weighted velocity bounds. -/
theorem Solves.symmetric_of_profiles (hf : Solves γ A.μ d f) (hp : Parameters p γ s N)
    (hg : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, RegularProfile N p t x v K (f t x)) :
    SymmetricDistributional γ A.μ f := by
  intro φ hc hs ho
  obtain ⟨M, h⟩ := exists_bounds hc hs
  obtain ⟨ht, hi, he⟩ := hf.weak φ hc hs ho
  have : SFinite A.μ := by unfold AngularLaw.μ AngularLaw.thetaMeasure; infer_instance
  refine ⟨ht, h.integrable_density hp hf (K := K)
    (fun t ht x => (hg t ht x 0).toProfile) le_rfl, ?_⟩
  rw [← h.integral_source hp hf hg hi]
  exact he

/-- The solution family in §5 satisfies the symmetric weak form. -/
theorem Solves.symmetric {a : α} (hf : Solves γ A.μ d (F a)) (hp : Parameters p γ s N)
    (hε : ∀ b, 0 ≤ ε b) (hw : WordEstimates p ε F) :
    SymmetricDistributional γ A.μ (F a) := by
  obtain ⟨B, _, hg⟩ := profiles_of_words N (by linarith [hp.p_gt]) hw hε
  exact hf.symmetric_of_profiles hp (hg a)

/-- Direct convergence of the angular truncations after integration
over all times, positions, and pairs of velocities. -/
theorem Solves.tendsto_symmetric {a : α} (hf : Solves γ A.μ d (F a))
    (hp : Parameters p γ s N) (hε : ∀ b, 0 ≤ ε b) (hw : WordEstimates p ε F)
    {φ : Test} (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    Tendsto (fun b => ∫ z, density γ (A.μ.restrict (Icc b 1)) (F a) φ z ∂pairMeasure)
      (𝓝[>] 0) (𝓝 (∫ z, density γ A.μ (F a) φ z ∂pairMeasure)) := by
  obtain ⟨M, h⟩ := exists_bounds hc hs
  obtain ⟨B, _, hg⟩ := profiles_of_words N (by linarith [hp.p_gt]) hw hε
  exact h.tendsto_density hp hf (K := B * ε a) (fun t ht x => (hg a t ht x 0).toProfile)

end Boltzmann
