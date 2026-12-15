module

public import BoltzmannBlowup.Fluid.CappedEntropy.Entropy
public import BoltzmannBlowup.Fluid.CappedEntropy.Testing

/-!
# Kinetic, entropy and mass balances for density-capped solutions

For Remark 4, `sec:conclude`, the three balance laws on arbitrary
subintervals of a finite time interval are `Solution.kinetic`,
`Solution.entropy_interval` and `Solution.mass`. The cap is present
in entropy production and in the normalised source. It is constant in
velocity at fixed position and hence the mass equation is unchanged.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Capped

open Renormalized

namespace Solution

variable {ε n U t : ℝ} {f : Vel → Vel → ℝ} {F : Gas}
  {Γ γ : ℝ → ℝ}

/-- The renormalised weak equation of the capped approximation,
including the boundary terms at both times. -/
theorem kinetic (h : Solution ε n f F) (hf : Spatial f) (hU : 0 ≤ U)
    (hn : Normalizer Γ γ) {φ : ℝ × Phase → ℝ} (hφ : Test φ) :
    Kinetic ε n 0 U Γ γ F φ :=
  h.balance hf hU hn.bounded (hφ.kinetic ε)

/-- The collision contribution vanishes when testing only in position
and time. The cancellation takes place before integrating in position. -/
theorem mass_cancel (h : Solution ε n f F) (ψ : ℝ × Vel → ℝ) (ht : 0 ≤ t)
    (hi : Integrable (fun z : Phase =>
      (ε^2)⁻¹ * normalizedSource n (fun _ => 1) F t z * ψ (t,z.1)) (volume.prod volume)) :
    (∫ z : Phase, (ε^2)⁻¹ * normalizedSource n (fun _ => 1) F t z * ψ (t,z.1)
      ∂volume.prod volume) = 0 := by
  rw [integral_prod _ hi]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
  have hc := collision_mass (h.joint.measurable ht x) (h.collision_integrable ht x).1
  simp only [normalizedSource,Renormalized.source,one_mul,integral_mul_const,
    integral_const_mul,hc,mul_zero,zero_mul,Pi.zero_apply]

/-- Local mass conservation in the same weak formulation as for the
uncapped Boltzmann equation. -/
theorem mass (h : Solution ε n f F) (hf : Spatial f) (hU : 0 ≤ U)
    {ψ : ℝ × Vel → ℝ} (hψ : Test ψ) : Mass ε 0 U F ψ := by
  have hp := hψ.mass ε
  have hw := (h.probe_integrable hf hU Bounded.identity hp).2
  have hv := h.probe_source hf hU Bounded.identity hp
  have hb := h.balance hf hU Bounded.identity hp
  have hm := hb.remove_zero
    (W := fun t z => normalized id F t z * drift ε ψ t z)
    (V := fun t z => (ε^2)⁻¹ * normalizedSource n (fun _ => 1) F t z * ψ (t,z.1))
    hw hv (fun _ ht => h.mass_cancel ψ ht.1)
  simpa only [Mass,normalized_identity] using hm

end Solution
end BoltzmannBlowup.Fluid.Capped
