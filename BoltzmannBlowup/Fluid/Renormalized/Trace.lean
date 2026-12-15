module

public import BoltzmannBlowup.Fluid.Renormalized.Mass
public import BoltzmannBlowup.Fluid.Renormalized.Glue

/-!
# The constructed solution satisfies the renormalised equation

For Remark 4, `sec:conclude`, `of_trace` applies the mass and kinetic
identities with the local trace and entropy estimates of §5. The
result holds also on the short interval beyond the focusing time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Renormalized

variable {ε T U B : ℝ} {F G : Gas}

/-- Every positive mild solution with the moments and strong trace of
Theorem 1 satisfies the renormalised formulation on the whole closed slab. -/
theorem of_trace (hε : 0 < ε) (hT : 0 ≤ T) (hU : 0 ≤ U)
    (hF : Mild.Solution ε T U B F) (hp : ∀ t ∈ Icc 0 U, ∀ x v, 0 < F t x v)
    (h : Moments.Trace ε U F) : Renormalized ε 0 U F := by
  have hd : MildData ε T U B F := ⟨hF,hε,hT,hU,hp,h⟩
  exact ⟨hε,hU,hd.extension,fun t ht => ae_of_all _ fun _ => (hp t ht _ _).le,
    hd.local_phase,fun _ => hd.collision,fun _ _ hn K _ => hd.source_local hn K,
    fun _ _ hn _ => hd.kinetic hn,fun _ => hd.mass,hd.entropy_law⟩

/-- Continue the constructed solution by any global renormalised
solution attaining its final datum almost everywhere. -/
theorem continue_trace (hε : 0 < ε) (hT : 0 ≤ T) (hU : 0 ≤ U)
    (hF : Mild.Solution ε T U B F) (hp : ∀ t ∈ Icc 0 U, ∀ x v, 0 < F t x v)
    (h : Moments.Trace ε U F) (hg : Global ε U G) (he : Agree (F U) (G U)) :
    Global ε 0 (join U F G) :=
  (of_trace hε hT hU hF hp h).glue_global hg he

end BoltzmannBlowup.Fluid.Renormalized
