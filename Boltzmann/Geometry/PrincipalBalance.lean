module

public import Boltzmann.Geometry.PrincipalSample
public import Boltzmann.Construction.Masks

/-!
# Removing the linear term in the squared barrier

Section 4, Proposition 3 (`eq:principal` (4.7)). For each sample, `balance`
adds the small-jump dissipation and subtracts the odd term in the Taylor
expansion of the squared barrier. The latter integrates to zero. We also
subtract the nonnegative gap times the full fixed-n gain frequency.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Principal
open MeasureTheory Geometry Fixed Set

variable {ι : Type*} [Fintype ι] {μ : Measure ℝ} {a : ℝ → ℝ}
  {γ n : ℝ} {f : Vel → ℝ} {G : ι → Vel → ℝ} {v : Vel}

/-- The odd first-order contribution of the squared barrier. -/
def linear (a : ℝ → ℝ) (f B : Vel → ℝ) (v : Vel) (u : Sample) : ℝ :=
  gainRate a f v u * fderiv ℝ (fun w => B w ^ 2) v (offset u)

/-- The linear contribution vanishes on the small-jump set. -/
theorem linear_integral (μ : Measure ℝ) [SFinite μ] (a : ℝ → ℝ)
    (f B : Vel → ℝ) (x v : Vel) :
    (∫ u in smallSamples (1/16) x v, linear a f B v u ∂sampleLaw μ) = 0 :=
  integral_offset_linear' μ (fun w ρ => f (v + w) * gainFactor a ‖w‖ ρ)
    (fderiv ℝ (fun w => B w ^ 2) v) _ x v

/-- On the small-jump set the linear term has a bounded factor multiplying
the integrable gain frequency. -/
theorem linear_integrable [IsFiniteMeasure μ] (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1)
    (hi : Integrable (gainRate a f v) (sampleLaw μ)) (B : Vel → ℝ) (x : Vel) :
    IntegrableOn (linear a f B v) (smallSamples (1/16) x v) (sampleLaw μ) := by
  let b := fderiv ℝ (fun w => B w ^ 2) v
  have hm : Measurable (fun u => b (offset u)) := b.continuous.measurable.comp measurable_offset
  refine (hi.integrableOn (s := smallSamples (1/16) x v)).mul_bdd
    hm.aestronglyMeasurable (c := ‖b‖ * (1/16 * L x v)) ?_
  filter_upwards [ae_restrict_of_ae (ae_offset hμ),
    ae_restrict_mem (measurableSet_smallSamples (1/16) x v)] with u hu hs
  exact (b.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hu.le.trans hs.2) (norm_nonneg _))


/-- The compensated scalar expression for comparison with the uniform
angular estimates. -/
def balance (a : ℝ → ℝ) (f : Vel → ℝ) (G : ι → Vel → ℝ) (B : Vel → ℝ)
    (x v : Vel) (u : Sample) : ℝ :=
  paired a f G v u + (smallSamples (1/16) x v).indicator (dissipative a f G v) u -
    (smallSamples (1/16) x v).indicator (linear a f B v) u -
    gainRate a f v u * (B v ^ 2 - ‖pack G v‖ ^ 2)

/-- Integrability and exact integral of the compensated pairing. -/
theorem balance_integral [IsFiniteMeasure μ] (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1)
    {n : ℕ} (hG : ∀ i, Continuous (G i))
    (hi : ∀ i, Integrable (term (radialApprox γ n) f (G i) v) (sampleLaw μ))
    (hd : Integrable (dissipative (radialApprox γ n) f G v) (sampleLaw μ))
    (ha : Integrable (gainRate (radialApprox γ n) f v) (sampleLaw μ))
    (B : Vel → ℝ) (x : Vel) :
    Integrable (balance (radialApprox γ n) f G B x v) (sampleLaw μ) ∧
      (∫ u, balance (radialApprox γ n) f G B x v u ∂sampleLaw μ) =
        (∑ i, 2 * G i v * carleman (radialApprox γ n) μ f (G i) v) +
          dissipation γ μ n f G x v -
          (∫ u, gainRate (radialApprox γ n) f v u ∂sampleLaw μ) * (B v ^ 2 - ‖pack G v‖ ^ 2) := by
  have hs := measurableSet_smallSamples (1/16) x v
  have h₁ := paired_integrable hi
  have h₂ := hd.indicator hs
  have h₃ := (integrable_indicator_iff hs).mpr (linear_integrable hμ ha B x)
  have h₄ := ha.mul_const (B v ^ 2 - ‖pack G v‖ ^ 2)
  refine ⟨(((h₁.add h₂).sub h₃).sub h₄), ?_⟩
  unfold balance
  refine (integral_sub ((h₁.add h₂).sub h₃) h₄).trans ?_
  rw [integral_sub' (h₁.add h₂) h₃, integral_add' h₁ h₂, paired_integral hG hi, integral_indicator hs, integral_indicator hs,
    linear_integral, sub_zero, integral_mul_const]
  rfl

end Boltzmann.Principal
