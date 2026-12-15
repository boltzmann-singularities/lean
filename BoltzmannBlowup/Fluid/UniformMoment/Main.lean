module

public import BoltzmannBlowup.Fluid.UniformMoment.Estimates
public import BoltzmannBlowup.Fluid.UniformPerturb.Main

/-!
# Uniform moment estimates for the full and truncated gases

The theorem `uniform` gives `eq:integrated`, the integrated derivative
density and propagation of the two-moment distance. A single constant
works for all admissible perturbations of the fixed regular family,
including both density behaviours and every finite upper cutoff.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.UniformMoment

open Moments BoltzmannBlowup.Fluid.Regular

variable {ε T U B D : ℝ} {G : ℝ → Gas}

/-- The uniform estimate (5.5), with a common time-integrated derivative
density estimate. Neither current matching nor a choice of parameter
is needed to fix the constant. -/
theorem uniform (hε : 0 < ε) (hT : 0 < T) (hTU : T ≤ U) (hU : U ≤ T + 1)
    (hB : 0 < B) (hD : 0 ≤ D) (hG : RegularFamily ε U G) :
    ∃ C > (0 : ℝ), ∀ {a c δ : ℝ} {d : Bool} {H F : Gas},
      a ∈ parameters ε → 0 < c → 0 ≤ δ → δ ≤ D →
      Pulse.Bounds ε T δ d H → Mild.Perturbation ε T U B c δ d (G a) H F →
      Classical.Regularity ε T F → Bounds ε T U C (G a) H F := by
  obtain ⟨K,hK,hk⟩ := UniformPerturb.uniform hε hT hTU hU hB hD hG
  obtain ⟨C,hC,hc⟩ := uniform_from_bounds hε hT hTU hU hB hD hG hK
  exact ⟨C,hC,fun ha hl hδ hu hH hF hr =>
    hc ha hl hδ hu hH hF hr (hk ha hδ hu hH hF hr)⟩

end BoltzmannBlowup.Fluid.UniformMoment
