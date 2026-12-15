module

public import BoltzmannBlowup.Fluid.GaussianPulse.Truncations.Main

/-!
# Exact upper cuts under continuation of the limit

The estimates in §5.2 (`eq:control`) and every convergence statement
use only the limit up to the end of the closed slab. The same finite
solutions work when this limit is continued to later times.
-/

@[expose] public section
noncomputable section

open Set Filter
open BoltzmannBlowup.Fluid.Classical (jet)

namespace BoltzmannBlowup.Fluid.GaussianPulse

/-- A continuation agreeing up to and including the end of the slab
inherits convergence from the very same exact truncated solutions. -/
theorem transfer_truncations {ε T U : ℝ} {F G : Gas} {P : ℕ → Gas}
    (hr : TruncatedJets.Result ε T U F P) (_hT : 0 < T) (hTU : T ≤ U)
    (h : ∀ t ≤ U, G t = F t) : TruncatedJets.Result ε T U G P := by
  have hj (m : ℕ) (t : ℝ) (ht : t ≤ T) : jet m G t = jet m F t := by
    rw [jet,jet,h t (ht.trans hTU)]
  refine ⟨hr.finite,?_,?_,hr.uniform,?_⟩
  · have hs := hr.regularity
    refine ⟨hs.joint.congr ?_,?_,fun m => (hs.continuous m).congr ?_,?_,?_⟩
    · intro p hp
      rw [h _ (hp.1.2.le.trans hTU)]
    · intro t ht
      rw [h t (ht.2.le.trans hTU)]
      exact hs.phase t ht
    · intro p hp
      exact congrFun (hj m p.1 hp.1.2.le) p.2
    · intro m S hS
      obtain ⟨C,hC,hc⟩ := hs.bound m S hS
      refine ⟨C,hC,fun t ht x v => ?_⟩
      rw [hj m t (ht.2.trans hS.2.le)]
      exact hc t ht x v
    · intro m S hS R
      obtain ⟨b,hb,hc⟩ := hs.moments m S hS R
      refine ⟨b,hb,fun t ht x v hx => ?_⟩
      rw [hj m t (ht.2.trans hS.2.le)]
      exact hc t ht x v hx
  · intro η hη
    filter_upwards [hr.converges η hη] with j hJ t ht x v
    rw [Pi.sub_apply,h t ht.2]
    exact hJ t ht x v
  · intro S hS m η hη
    filter_upwards [hr.jets S hS m η hη] with j hJ t ht x v
    rw [hj m t (ht.2.trans hS.2.le)]
    exact hJ t ht x v

end BoltzmannBlowup.Fluid.GaussianPulse
