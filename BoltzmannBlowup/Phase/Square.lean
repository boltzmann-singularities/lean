module

public import BoltzmannBlowup.Regularity.Weights

/-!
# A common square-integrable bound for finite differences

For the continuity assertion of Theorem 1 (`theo:main`, §2.5),
`SquareBound` records domination of squared differences uniformly on
a time slab and over all admissible directions and scales.
-/

@[expose] public section

open MeasureTheory Set

namespace BoltzmannBlowup.Regular

/-- The normalised differences have an integrable majorant after squaring. -/
def SquareBound (F : Field) (S : Set ℝ) (j : ℕ) : Prop :=
  ∃ G : Phase → ℝ, Integrable G (volume.prod volume) ∧ (∀ z, 0 ≤ G z) ∧
    ∀ u ∈ S, ∀ e : Phase, ‖e‖ ≤ 1 → ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ z,
      |diff (F u) (List.replicate j (h • e)) z| ^ 2 ≤ G z * h ^ (2 * j)

end BoltzmannBlowup.Regular
