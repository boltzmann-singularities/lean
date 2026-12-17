module

public import Boltzmann.Angular.Law

/-!
# Folded densities up to null sets

The measurable density of §1, `eq:boltz` (1.1), can be given only as a
Lebesgue measurable function on the physical angles. The definition
`AngularLaw` uses a nonnegative Borel representative. The theorem
`AngularLaw.exists_representative` shows that this convention preserves
both angular assumptions and the exact collision measure in `eq:change`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open Set MeasureTheory Filter
open scoped Real

/-- Lebesgue measure on the interval of physical folded angles. -/
def angleVolume : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (π / 2))

/-- Angular measure in the half-angle tangent variable associated with
a density defined up to Lebesgue null sets. -/
def foldedMeasure (β : ℝ → ℝ) : Measure ℝ :=
  (angleVolume.withDensity (fun θ => ENNReal.ofReal (β θ))).map rho

variable {β β' : ℝ → ℝ} {p γ s : ℝ} {N : Bool}

/-- Altering the angular density on a null set leaves the operator unchanged. -/
theorem foldedMeasure_congr (h : β =ᵐ[angleVolume] β') :
    foldedMeasure β = foldedMeasure β' := by
  have h' : (fun θ => ENNReal.ofReal (β θ)) =ᵐ[angleVolume]
      (fun θ => ENNReal.ofReal (β' θ)) := h.mono fun _ he => congrArg _ he
  unfold foldedMeasure
  rw [withDensity_congr_ae h']

/-- Grad's condition is unchanged by replacing a.e. equal densities. -/
theorem AngularCutoff.congr (h : AngularCutoff β) (he : β =ᵐ[angleVolume] β') :
    AngularCutoff β' := by
  have h' : (fun θ => ENNReal.ofReal (β θ)) =ᵐ[angleVolume]
      (fun θ => ENNReal.ofReal (β' θ)) := he.mono fun _ hh => congrArg _ hh
  unfold angleVolume at h'
  unfold AngularCutoff at h ⊢
  rwa [← lintegral_congr_ae h']

/-- The assumptions near zero and away from zero remain valid with
the same cutoff and the same constants. -/
theorem AngularNoncutoff.congr (h : AngularNoncutoff β s) (he : β =ᵐ[angleVolume] β') :
    AngularNoncutoff β' s := by
  obtain ⟨a, ha, c, C, hc, hC, hlo, hhi⟩ := h
  refine ⟨a, ha, c, C, hc, hC, ?_, ?_⟩
  · have hs : Ioo 0 a ⊆ Ioc (0 : ℝ) (π / 2) := fun _ h => ⟨h.1, h.2.le.trans ha.2⟩
    filter_upwards [hlo, he.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))]
      with θ hθ e
    rwa [← e]
  · have hs : Icc a (π / 2) ⊆ Ioc (0 : ℝ) (π / 2) :=
      fun _ h => ⟨ha.1.trans_le h.1, h.2⟩
    filter_upwards [hhi, he.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))]
      with θ hθ e
    rwa [← e]

/-- Every Lebesgue measurable density satisfying either set of assumptions
has a globally measurable nonnegative representative with the same
regularised and unregularised measures. -/
theorem AngularLaw.exists_representative (hp : Parameters p γ s N)
    (hm : AEMeasurable β angleVolume) (hβ : ∀ᵐ θ ∂angleVolume, 0 ≤ β θ)
    (hn : N = true → AngularNoncutoff β s) (hc : N = false → AngularCutoff β) :
    ∃ A : AngularLaw s N, A.β =ᵐ[angleVolume] β ∧
      A.μ = foldedMeasure β ∧ ∀ n,
      A.μn n = if N then (foldedMeasure β).withDensity
        (fun r => ENNReal.ofReal (damping s n r)) else foldedMeasure β := by
  let β' := fun θ => max (hm.mk β θ) 0
  have he : β =ᵐ[angleVolume] β' := by
    filter_upwards [hβ, hm.ae_eq_mk] with θ hθ e
    exact (show β θ = max (hm.mk β θ) 0 by rw [← e, max_eq_left hθ])
  let A : AngularLaw s N := {
    β := β'
    measurable := hm.measurable_mk.max measurable_const
    nonneg := fun _ _ => le_max_right _ _
    s_nonneg := hp.s_nonneg
    s_lt := hp.s_lt
    noncutoff := fun hN => (hn hN).congr he
    cutoff := fun hN => ⟨hp.cutoff hN, (hc hN).congr he⟩ }
  have hA : A.μ = foldedMeasure β := foldedMeasure_congr he.symm
  exact ⟨A, he.symm, hA, fun n => by rw [μn, hA]⟩

end Boltzmann
