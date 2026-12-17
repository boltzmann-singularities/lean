module

public import BoltzmannSoft.Profile.GaussianCutoff
public import BoltzmannSoft.Profile.PolarChange
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Algebra.Order.Field

/-!
# The radial density of the rescaled frequency

In §2.5, `eq:profile` (2.10), substitute r = τ^(−z). After extracting
the normalised gas value and the relative speed correction, one
obtains `rescaledWeight`. Theorems `rescaled_weight_bound` and
`rescaled_weight_limit` prove the domination and pointwise limit
at every positive z, including the exterior tail z > 2.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory

namespace BoltzmannSoft

/-- Rescaled frequency weight for the profile degree p = 3 + γ. -/
def rescaledWeight (k : Kernel) (τ z : ℝ) : ℝ :=
  RadialScale.weight (degree k) τ z

/-- Sharp majorant for the radial density in (2.10). -/
theorem rescaled_weight_bound (k : Kernel) {τ z : ℝ} (ht : 0 < τ)
    (ht' : τ < 1) (hz : 0 < z) :
    0 ≤ rescaledWeight k τ z ∧ rescaledWeight k τ z ≤ z ^ (-9 / 10 : ℝ) :=
  RadialScale.weight_bound (degree_pos k).le ht ht' hz

/-- The full radial weight, including the logarithm, converges pointwise. -/
theorem rescaled_weight_limit (k : Kernel) {z : ℝ} (hz : 0 < z) :
    Tendsto (fun τ => rescaledWeight k τ z) (𝓝[>] (0 : ℝ)) (𝓝 (z ^ (-9 / 10 : ℝ))) :=
  RadialScale.weight_limit (degree k) hz

/-- Angular variable with the ordinary surface area measure. -/
abbrev Ray := Metric.sphere (0 : Vel) 1

/-- Directional gas value after removing ε B(U). -/
def normalisedRay (k : Kernel) (f : Gas) (ε b : ℝ) (j : ℕ) (t : ℝ → ℝ)
    (v : ℝ → Vel) (τ z : ℝ) (ω : Ray) : ℝ :=
  f (t τ) (parallelPoint b j τ (t τ) (v τ)) (radialVelocity z ω.val τ) /
    (ε * profile k (radialVelocity z ω.val τ))

/-- The cutoff occurs strictly inside the rescaled interval. -/
theorem radial_cut_bounds (k : Kernel) {b : ℝ} (hb : 0 < b) (hu : b < 1 / spatialIndex k)
    (j : ℕ) : 0 < radialCut k b j ∧ radialCut k b j < 1 :=
  RadialScale.cut_bounds (widthExponent_pos k) hb (profile_cutoff_gap k hb hu).1 j

end BoltzmannSoft
