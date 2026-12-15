module

public import BoltzmannBlowup.Fluid.Space.Dilation

/-!
# The family of target profiles

In (H) (`eq:profile`) we use the finite-net formulation of relative
compactness in the uniform norm on paths. The centres are themselves
rescaled paths. A positive eventual lower bound expresses the positive
lower limit. Solenoidality allows the target and the flow in `eq:NS` to
be specified independently as in Remark 2.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

/-- Time window in the profile hypothesis. -/
def profileWindow : Set ℝ := Icc ((1 : ℝ) / 4) 4

/-- Range of scales in (H). -/
def scaleRange (T : ℝ) : Set ℝ := Ioo 0 (Real.sqrt T / 2)

/-- The compactness and nondegeneracy hypothesis on a solenoidal field. -/
structure Profile (T : ℝ) (u : Field) : Prop where
  /-- Membership in X on each smooth time slice. -/
  mem : ∀ t ∈ Ico 0 T, MemX (u t)
  /-- The target velocity is divergence free. -/
  div : ∀ t ∈ Ico 0 T, solenoidal (u t)
  /-- Continuity of each rescaled path in X. -/
  continuous : ∀ r ∈ scaleRange T, ∀ s ∈ profileWindow,
    Tendsto (fun t => xNorm (profilePath T u r t - profilePath T u r s))
      (𝓝[profileWindow] s) (𝓝 0)
  /-- Total boundedness of the family of paths in the uniform X distance. -/
  net : ∀ δ > (0 : ℝ), ∃ R : Finset ℝ, (∀ r ∈ R, r ∈ scaleRange T) ∧
    ∀ r ∈ scaleRange T, ∃ r' ∈ R, ∀ s ∈ profileWindow,
      xNorm (profilePath T u r s - profilePath T u r' s) ≤ δ
  /-- Nonvanishing of the rescaled gradients. -/
  lower : ∃ c > (0 : ℝ), ∀ᶠ t in 𝓝[<] T, c ≤ Real.sqrt (ell T t) * gradNorm (u t)

end BoltzmannBlowup.Fluid
