module

public import BoltzmannBlowup.Fluid.Classical.Data

/-!
# Classical regularity of the focused solution

Section 5, `eq:control`. The mild solution with admissible smooth
preparation enjoys all phase derivatives and a continuous first
derivative including the initial trace. On every shorter time interval
all phase derivatives have local majorants with two velocity moments.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

/-- Smooth approximation, uniform derivative bounds and the differentiated
characteristic equation imply classical regularity for mild solutions. -/
theorem propagation : Propagation := by
  intro ε T U B F g hε _ hTU hB hF hg
  have h := phase_regular hε hTU hB hF hg
  exact ⟨h.joint hε hTU hB hF,h.smooth,h.continuous,h.bound,h.moments hε⟩

/-- In particular, the compensated perturbation of the regular gas is a
classical solution before the first focusing time. -/
theorem perturbationRegularity : PerturbationRegularity := by
  intro ε T T' U B c δ δ' a bounded u w G H F hε hT hTU hT' hB hG ha hH hF
  obtain ⟨_,hg⟩ := data hT' hG ha hH hF
  exact propagation hε hT hTU hB hF.toSolution hg

end BoltzmannBlowup.Fluid.Classical
