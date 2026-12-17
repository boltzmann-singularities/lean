module

public import Landau.Conservation.Diffusion
public import Landau.Conservation.Source

/-!
# Local conservation for the Landau–Coulomb collision operator

Section 4.1, equation (1.1) (`eq:Landau`). Taking the regularisation to
zero in the double integral identity shows that the true nondivergence
operator gives zero against all five scalar collision invariants.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology

namespace Landau.Conservation.Slice

variable {h : Vel → ℝ} (hh : Slice h)

private theorem tested_eq (p : Invariant) :
    (fun v => p.test v * collision h v) = fun v =>
      p.test v * diffusionTerm h v + p.test v * (8 * Real.pi * h v ^ 2) := by
  funext v
  rw [collision, mul_add]
  rfl

include hh

/-- The tested local collision operator is absolutely integrable. -/
theorem integrable_collision (p : Invariant) :
    Integrable (fun v => p.test v * collision h v) := by
  rw [tested_eq p]
  exact (hh.integrable_diffusionTerm p).add (hh.integrable_reaction p)

/-- Integration against any collision invariant annihilates the actual
Landau–Coulomb collision operator of (1.1). -/
theorem collision_zero (p : Invariant) : (∫ v, p.test v * collision h v) = 0 := by
  rw [tested_eq p, integral_add (hh.integrable_diffusionTerm p) (hh.integrable_reaction p)]
  refine tendsto_nhds_unique_of_eventuallyEq
    ((hh.limit_diffusion p).add (hh.limit_source p)) tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact hh.weak_identity hδ p

end Landau.Conservation.Slice
