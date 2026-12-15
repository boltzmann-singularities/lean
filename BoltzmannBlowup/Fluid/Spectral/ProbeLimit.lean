module

public import BoltzmannBlowup.Fluid.Spectral.SlabLimit
public import BoltzmannBlowup.Fluid.Spectral.Limit
public import BoltzmannBlowup.Fluid.LerayAveraging.Product

/-!
# Testing the momentum flux

For the momentum equation of Remark 4 after `sec:conclude`, `flux_limit`
uses strong convergence of the convective products, weak convergence
of the collision rates and local L¹ convergence of the stress error.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Spectral

open Averaging LerayEntropy
open LerayFlight (Probe Scalar Acoustic)
open LerayAveraging (slab)

variable {e : ℕ → ℝ} {F : ℕ → Gas} {h : Gas} {q : Rate} {C U : ℝ}
    {p : ℕ → Scalar} {ψ : Vel → ℝ}

/-- Convective momentum fluxes converge against a compactly supported test. -/
theorem velocity_limit (hc : Convergence e F h q) (hF : LerayEntropy.Family e F C)
    (ha : Acoustic e p (fun n => velocity (fluct (e n) (F n))))
    (hU : 0 < U) (hψ : Korn.Kernel ψ) (i j : Fin 3) :
    SlabLimit U (fun n z => ψ z.2 * (fieldComponent (velocity (fluct (e n) (F n))) j z *
      fieldComponent (velocity (fluct (e n) (F n))) i z))
      (fun z => ψ z.2 * (fieldComponent (velocity h) j z * fieldComponent (velocity h) i z)) := by
  have hm (k : Fin 3) : MemLp (fieldComponent (velocity h) k) 2 (slab U) :=
    (hc.velocity_mem hU.le).continuousLinearMap_comp (EuclideanSpace.proj k : Vel →L[ℝ] ℝ)
  obtain ⟨B,_,hB⟩ := hψ.bound_abs
  have hi : Integrable (fun z => ψ z.2 * (fieldComponent (velocity h) j z *
      fieldComponent (velocity h) i z)) (slab U) :=
    ((hm j).integrable_mul (hm i)).bdd_mul
      (hψ.smooth.continuous.comp continuous_snd).aestronglyMeasurable
      (ae_of_all _ fun z => hB z.2)
  have hl := SlabLimit.of_local hψ (fun _ hR => hc.velocity_product hF ha hU hR j i)
  exact (hl.add (.fixed hi)).congr (fun n z => by ring) (fun z => zero_add _)

/-- The collision stress tested on a slab follows from weak convergence of rates. -/
theorem collision_limit (hc : Convergence e F h q) (hU : 0 < U)
    (hψ : Korn.Kernel ψ) (i j : Fin 3) :
    SlabLimit U (fun n z => ψ z.2 * stressField (rate (e n) (F n)) i j z)
      (fun z => ψ z.2 * stressField q i j z) := by
  have hw := jump_memLp (stress_mem i j)
  have hp := hc.pair U hU.le
  exact ⟨fun n => (probe_integral (hp.seq n) hψ.memLp hw).1,
    (probe_integral hp.limit hψ.memLp hw).1,
    weak_probe (s := fun n => rate (e n) (F n)) hp hψ.memLp hw⟩

/-- Tested momentum component after removing the scalar pressure term. -/
def testedFlux (ε : ℝ) (F : Gas) (i j : Fin 3) (ψ : Vel → ℝ) (z : ST) :=
  ψ z.2 * ((fieldComponent (velocity (fluct ε F)) j z * fieldComponent (velocity (fluct ε F)) i z +
    stressField (rate ε F) i j z) + stressError ε F i j z)

/-- Tested limiting flux, including the unsymmetrised convective factor. -/
def limitingFlux (h : Gas) (q : Rate) (i j : Fin 3) (ψ : Vel → ℝ) (z : ST) :=
  (fieldComponent (velocity h) j z * fieldComponent (velocity h) i z +
    stressField q i j z) * ψ z.2

/-- Componentwise convergence of the pressure-free flux. -/
theorem flux_limit (hc : Convergence e F h q) (hF : LerayEntropy.Family e F C)
    (ha : Acoustic e p (fun n => velocity (fluct (e n) (F n))))
    (hU : 0 < U) (hψ : Korn.Kernel ψ) (i j : Fin 3) :
    SlabLimit U (fun n => testedFlux (e n) (F n) i j ψ) (limitingFlux h q i j ψ) := by
  have hf := (velocity_limit hc hF ha hU hψ i j).add (collision_limit hc hU hψ i j)
  have he := SlabLimit.of_local hψ (fun _ hR => stress_limit hF hU hR i j)
  exact (hf.add he).congr (fun n z => by unfold testedFlux; ring)
    (fun z => by unfold limitingFlux; ring)

end BoltzmannBlowup.Fluid.Spectral
