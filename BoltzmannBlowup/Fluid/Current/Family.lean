module

public import BoltzmannBlowup.Fluid.Current.Uniform
public import BoltzmannBlowup.Fluid.UniformMoment.Estimates
public import BoltzmannBlowup.Fluid.UniformPerturb.Main

/-!
# Simultaneous bounds for the current construction

Sections 5 and 6, `eq:control`, `eq:integrated`, `eq:error` and
`eq:rho`. Each upper cutoff, including the untruncated series, may
use the same family of constants. No smallness of the matching
error is required from any finite partial sum.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid.Current

/-- All four estimates for a single solution, with external constants.
K bounds the spatial derivatives, L the moments, C the current errors. -/
structure Controlled (ε T U K L C δ : ℝ) (G H F : Gas) : Prop where
  /-- The phase derivatives exist before focusing. -/
  regular : Classical.Regularity ε T F
  /-- Equations (5.3) and (6.1), including the actual pulse tolerance. -/
  pointwise : UniformPerturb.Estimates ε T U K δ G H F
  /-- Weighted integrals in (5.5), including the time-integrated density gradient. -/
  integrated : UniformMoment.Bounds ε T U L G H F
  /-- The current error and (6.2). -/
  comparison : Estimates ε T C H F

variable {ε T U B D : ℝ} {G : ℝ → Gas}

/-- Uniform estimates for the full family of perturbations at a fixed
Knudsen number. Only the size limits and background have been chosen
at the point where the three constants are fixed. -/
theorem uniform (h : UniformPerturb.Family ε T U B D G) :
    ∃ K L C : ℝ, 0 < K ∧ 0 < L ∧ 0 < C ∧
      ∀ {a c δ : ℝ} {b : Bool} {H F : Gas}, a ∈ Regular.parameters ε → 0 < c →
        0 ≤ δ → δ ≤ D → Pulse.Bounds ε T δ b H → Free ε T H →
        Mild.Perturbation ε T U B c δ b (G a) H F → Classical.Regularity ε T F →
        Controlled ε T U K L C δ (G a) H F := by
  obtain ⟨K,hK,hk⟩ := h.estimates
  obtain ⟨L,hL,hl⟩ := UniformMoment.uniform_from_bounds h.knudsen h.focus h.reach h.upper
    h.radius h.size h.regular hK
  obtain ⟨C,hC,hc⟩ := estimates h.knudsen h.focus h.reach h.regular hK hL
  refine ⟨K,L,C,hK,hL,hC,?_⟩
  intro a c δ b H F ha hp hδ hd hh hs hf hr
  have h₁ := hk ha hδ hd hh hf hr
  have h₂ := hl ha hp hδ hd hh hf hr h₁.toBounds
  exact ⟨hr,h₁,h₂,hc ha h.radius.le hh hs hf hr h₁.toBounds h₂⟩

end BoltzmannBlowup.Fluid.Current
