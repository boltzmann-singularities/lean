module

public import BoltzmannBlowup.Fluid.WeakNS.Recovery
public import BoltzmannBlowup.Fluid.WeakNS.Converse
public import BoltzmannBlowup.Fluid.WeakNS.Domain

/-!
# Equivalence of distributional, classical and regular fluid hypotheses

Under the all-orders spatial Sobolev continuity in §1, the equations
`eq:NS` may be tested solely against compactly supported smooth
spacetime fields. Incompressibility uses scalar tests and momentum uses
divergence-free vector tests. The equivalence supplies the pressure and
the time regularity required for `sec:regular` from the velocity alone.
-/

@[expose] public section
noncomputable section

open Set

namespace BoltzmannBlowup.Fluid

variable {ν S T : ℝ} {u : Field}

/-- It suffices to test on the full open spacetime domain. -/
theorem DistributionalFlow.of_laws
    (hu : ∀ S ∈ Ioo 0 T, ∀ i, SobolevSlab S (component u i))
    (hc : HasCompactSupport (u 0)) (h : WeakNS.Laws ν T u) : DistributionalFlow ν T u :=
  ⟨hu,hc,fun _ hs => h.mono hs.2.le⟩

/-- The full-domain law follows from the local test identities. -/
theorem DistributionalFlow.global_laws (h : DistributionalFlow ν T u) (hT : 0 < T) :
    WeakNS.Laws ν T u :=
  (WeakNS.laws_iff_local hT).mpr h.laws

/-- The distributional formulation produces the canonical pressure
on each regular slab, including the endpoint regularity of both fields. -/
theorem DistributionalFlow.canonical (h : DistributionalFlow ν T u) (hS : S ∈ Ioo 0 T) :
    NavierStokes ν S u (Pressure.pressure u) :=
  Pressure.canonical h.classicalFlow hS

/-- The regular formulation gives the distributional identities. -/
theorem StrongFlow.distributionalFlow (h : StrongFlow ν T u) (hT : 0 < T) :
    DistributionalFlow ν T u :=
  (h.classicalFlow hT).distributionalFlow

/-- Equivalence with the ordinary classical equations, with an arbitrary
pressure gauge in the classical formulation. -/
theorem distributionalFlow_iff_classicalFlow :
    DistributionalFlow ν T u ↔ ClassicalFlow ν T u :=
  ⟨DistributionalFlow.classicalFlow,ClassicalFlow.distributionalFlow⟩

/-- Equivalence with the regular pressure formulation for any viscosity. -/
theorem distributionalFlow_iff_strongFlow (hT : 0 < T) :
    DistributionalFlow ν T u ↔ StrongFlow ν T u :=
  ⟨DistributionalFlow.strongFlow,fun h => h.distributionalFlow hT⟩

/-- The viscosity-two fluid hypothesis of the manuscript is equivalent
to the distributional formulation on all regular slabs. -/
theorem distributionalFlow_iff_NS (hT : 0 < T) : DistributionalFlow 2 T u ↔ NS T u :=
  distributionalFlow_iff_strongFlow hT

/-- The full open-domain test formulation of the fluid hypothesis.
Only the spatial Sobolev path, the compact datum and the two weak
conservation laws occur on the right. -/
theorem NS_iff_distributional (hT : 0 < T) :
    NS T u ↔ (∀ S ∈ Ioo 0 T, ∀ i, SobolevSlab S (component u i)) ∧
      HasCompactSupport (u 0) ∧ WeakNS.Laws 2 T u := by
  rw [← distributionalFlow_iff_NS hT]
  exact ⟨fun h => ⟨h.velocity,h.compact,h.global_laws hT⟩,
    fun h => DistributionalFlow.of_laws h.1 h.2.1 h.2.2⟩

end BoltzmannBlowup.Fluid
