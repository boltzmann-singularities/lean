module

public import BoltzmannBlowup.Remainder.Decay
public import BoltzmannBlowup.Mild.Continuity
public import BoltzmannBlowup.Spatial.Quantitative

/-!
# The frequency profile and spatial blowup of the mild solution

Apply (2.8) and continuity of the constructed fixed point to obtain (2.9),
(2.10), and the unbounded spatial derivative in Theorem 1.

§2.8, `eq:difference` (2.10). Main declarations `log_difference`, `spatial_obstruction` and
`quantitative_difference`.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace BoltzmannBlowup

namespace IsMildFixedPoint

variable {k : Kernel} {d : ℝ} {f : Gas} (hf : IsMildFixedPoint k d f)
  (hd : 0 < d) (hs : d ≤ SmallData.threshold)

include hf hd hs

/-- Joint continuity at every point of the focusing time slice. -/
theorem continuousAtFocus : ContinuousAtFocus f :=
  hf.continuousAt hd hs (t := 1) (by norm_num)

/-- The pointwise evolution law on every free characteristic before focus. -/
theorem characteristicEquation : CharacteristicEquation k f :=
  fun _ ht => hf.hasDerivAt hd hs ht

/-- Equation (2.9), uniformly on the full velocity ball and the moving stencil. -/
theorem uniform_frequency_profile : UniformFrequencyProfile k f d :=
  BoltzmannBlowup.uniform_frequency_profile hf hd (hf.continuousAtFocus hd hs)
    (hf.gain_remainder hd hs)

/-- Equation (2.10), in the form used for the Sobolev obstruction. -/
theorem log_difference : LogDifference k f :=
  log_difference_of_profile hf hd (hf.continuousAtFocus hd hs)
    (hf.characteristicEquation hd hs) (hf.uniform_frequency_profile hd hs)

/-- The spatial derivative in Theorem 1 is unbounded in every
neighbourhood of the focusing point on the velocity-zero slice. -/
theorem spatial_obstruction
    (hsmooth : ∀ t ∈ Ioo (0 : ℝ) 1, ContDiff ℝ ∞ (fun x => f t x 0)) :
    ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ t ∈ Ioo (1 - δ) 1, 0 < t ∧
      ∃ r : ℝ, |r| < δ ∧ M < |iteratedDeriv (differenceOrder k) (firstAxisTrace f t) r| :=
  spatial_obstruction_of_profile hf hd (hf.continuousAtFocus hd hs)
    (hf.characteristicEquation hd hs) (hf.uniform_frequency_profile hd hs) hsmooth

end IsMildFixedPoint

/-- Equation (2.10) with the constant independent of d. -/
theorem quantitative_difference (k : Kernel) {b : ℝ} (hb : 0 < b)
    (hu : b < 1 / spatialIndex k) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ SmallData.threshold → ∀ f : Gas,
      IsMildFixedPoint k d f →
        ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ v : Vel, ‖v‖ ≤ 1 →
          C * d ^ 2 * τ * Real.log (τ⁻¹) ^ (1 - 9 / 10 : ℝ) ≤
            max |spatialDifference k (fun j => movingSamples f b τ v j (1 - τ))|
              |spatialDifference k (fun j => movingSamples f b τ v j (1 - τ / 2))| := by
  obtain ⟨C, hC, h⟩ := quantitative_difference_of_profile k hb hu
  exact ⟨C, hC, fun d hd hs f hf => h d hd hs f hf (hf.continuousAtFocus hd hs)
    (hf.characteristicEquation hd hs) (hf.uniform_frequency_profile hd hs)⟩

end BoltzmannBlowup
