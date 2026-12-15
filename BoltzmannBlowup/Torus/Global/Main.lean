module

public import BoltzmannBlowup.Torus.Global.Local
public import BoltzmannBlowup.Torus.Global.APriori

/-!
# Global continuation

The local extension (`Global.Local`) and the a priori bounds
(`Global.APriori`) prove the two hypotheses `LocalCauchyStatement` and
`APrioriStatement` of `global_continuation`. This completes the global
conservative continuation of §5 (`sec:global`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Torus

/-- The local extension of §5.1. -/
theorem localCauchyStatement : LocalCauchyStatement :=
  fun d A M hd => local_cauchy_proof d A M hd

/-- The a priori bounds of §5.1–§5.3. -/
theorem aPrioriStatement : APrioriStatement := fun M₀ => a_priori_proof M₀

end BoltzmannBlowup.Torus
