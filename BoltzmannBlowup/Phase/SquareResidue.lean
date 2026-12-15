module

public import BoltzmannBlowup.Phase.SquareWeight
public import BoltzmannBlowup.Regularity.Remainder

/-!
# Square-integrable phase estimates for the nonlinear correction

The second estimate following (2.7), `eq:product`, supplies the majorant
used to prove continuity in the critical Sobolev norm in §2.5.

Main declaration `residue_squareBound`.
-/

@[expose] public section

open Set

namespace BoltzmannBlowup.Regular

/-- Squared differences of the nonlinear correction, through the ceiling
of the critical exponent, have a common integrable bound on each slab. -/
theorem residue_squareBound {k : Kernel} {d T : ℝ} {f : Gas}
    (hd : 0 < d) (hf : IsMildFixedPoint k d f)
    (hc : ContinuousOn (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ))
    (hT : T < 1) (j : ℕ) (hj : j ≤ ⌈sobolevIndex k⌉₊) :
    SquareBound (residue k d f) (Icc 0 T) j := by
  obtain ⟨C, hC, hb⟩ := regular_remainder hd hf hc hT j hj
  exact squareBound_of_decay hC hb

end BoltzmannBlowup.Regular
