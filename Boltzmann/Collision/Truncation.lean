module

public import Boltzmann.Collision.Carleman
public import Boltzmann.Angular.Convergence
public import Boltzmann.Angular.Finite

/-!
# Removal of the angular truncation

After cancellation, integrability of the azimuthal average is sufficient
to remove the hard truncation in `eq:change` (2.1). `hasCollision_of_integrable`
proves that the resulting value is the limit in the original variables.
It also proves the finiteness of every truncated scattering integral.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Filter Topology Set

variable {s γ : ℝ} {N : Bool} {g h : Vel → ℝ} {v : Vel}

/-- Restricted integrals of the averaged kernel tend to the full integral.
Switching the order makes this a one-variable angular convergence result. -/
theorem tendsto_angular_truncation (L : AngularLaw s N) {F : Vel × ℝ → ℝ}
    (hF : Integrable F (volume.prod L.μ)) :
    Tendsto (fun a : ℝ => ∫ z : Vel, ∫ ρ in Icc a 1, F (z, ρ) ∂L.μ)
      (𝓝[>] 0) (𝓝 (∫ z : Vel, ∫ ρ, F (z, ρ) ∂L.μ)) := by
  let : SFinite L.μ := by unfold AngularLaw.μ AngularLaw.thetaMeasure; infer_instance
  have hi (a : ℝ) : Integrable F (volume.prod (L.μ.restrict (Icc a 1))) := by
    have hh := hF.integrableOn (s := univ ×ˢ Icc a 1)
    rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hh
  rw [integral_integral_swap (f := fun z ρ => F (z, ρ)) hF]
  apply (L.tendsto_integral_restrict hF.integral_prod_right).congr'
  exact Eventually.of_forall fun a => (integral_integral_swap
    (f := fun z ρ => F (z, ρ)) (hi a)).symm

/-- The Carleman formula with hard angular truncation and a general radial law. -/
theorem tendsto_scatteringIntegral (L : AngularLaw s N)
    {a : ℝ → ℝ} (ha : Measurable a) (hg : Measurable g) (hh : Measurable h)
    (hf : ∀ b : ℝ, 0 < b → FiniteScattering a (L.μ.restrict (Icc b 1)) g h v)
    (hi : Integrable (carlemanSlice a g h v) (volume.prod L.μ)) :
    Tendsto (fun b : ℝ => scatteringIntegral a (L.μ.restrict (Icc b 1)) g h v)
      (𝓝[>] 0) (𝓝 (carleman a L.μ g h v)) := by
  rw [carleman_eq_slice]
  apply (tendsto_angular_truncation L hi).congr'
  filter_upwards [self_mem_nhdsWithin] with b hb
  let : SFinite L.μ := by unfold AngularLaw.μ AngularLaw.thetaMeasure; infer_instance
  exact ((scatteringIntegral_eq_carleman ha hg hh (hf b hb)).trans
    (carleman_eq_slice _ _ _ _ _)).symm

/-- In particular the power kernel gives the value `collision` of the equation. -/
theorem hasCollision_of_integrable {p C : ℝ} (hp : Parameters p γ s N) (L : AngularLaw s N)
    (hg : Measurable g) (hC : 0 ≤ C) (hW : ∀ w, |g w| ≤ C * bracket w ^ (-p))
    (hi : Integrable (carlemanSlice (fun r => r ^ γ) g g v) (volume.prod L.μ)) :
    HasCollision γ L.μ g v (collision γ L.μ g g v) := by
  have hf (b : ℝ) (hb : 0 < b) :
      FiniteScattering (fun r => r ^ γ) (L.μ.restrict (Icc b 1)) g g v := by
    let : IsFiniteMeasure (L.μ.restrict (Icc b 1)) := by
      constructor
      rw [Measure.restrict_apply_univ]
      exact L.finite_outer_closed hb
    exact finiteScattering_of_tail hp.p_gt hp.γ_gt hp.γ_le
      (fun _ hr => ⟨Real.rpow_nonneg hr _, le_rfl⟩) hC hC hW hW v
  refine ⟨hf, ?_⟩
  rw [← carleman_power]
  exact tendsto_scatteringIntegral L (by fun_prop) hg hg hf hi

end Boltzmann
