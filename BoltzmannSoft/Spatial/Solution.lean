module

public import BoltzmannSoft.Spatial.Quantitative
public import BoltzmannSoft.Spatial.MVT
public import BoltzmannSoft.Sobolev.Limits
public import BoltzmannSoft.Mild.Continuity

/-!
# Spatial singularity of the soft-potential solution

Section 2.6, `eq:diff` (2.11), `eq:sob` (1.4). Substituting the
characteristic equation and continuity of the mild fixed point gives
the spatial difference bound, then the two spatial conclusions of
Theorem 1. The first singularity is quantified over all neighbourhoods.
The second holds for every localising cutoff and every admissible order.

Main declarations `IsMildFixedPoint.spatial_breakdown`, `IsMildFixedPoint.sobolev_breakdown`
and `quantitative_difference_uniform`.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace BoltzmannSoft

namespace IsMildFixedPoint

variable {k : Kernel} {d : ℝ} {f : Gas} (hf : IsMildFixedPoint k d f)
  (hd : 0 < d) (hs : d ≤ SmallData.threshold k)

include hf hd hs

/-- The pointwise evolution along every characteristic strictly before focus. -/
theorem characteristicEquation : CharacteristicEquation k f :=
  fun _ ht => hf.hasDerivAt hd hs ht

/-- The material derivatives in a stencil have a difference of constant
sign on the entire moving slab. -/
theorem stencil_derivative_sign {b : ℝ} (hb : 0 < b) (hu : b < 1 / spatialIndex k) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (1 - τ) (1 - τ / 2), ∀ v : Vel, ‖v‖ ≤ 1 →
      0 < (-1 : ℝ) ^ (differenceOrder k + 1) *
        spatialDifference k (fun j => movingSlope k f b τ v j t) :=
  hf.stencil_sign_of_continuity hd hs (hf.continuousAtFocus hd hs) hb hu

/-- Equation (2.11) in the form used for spatial derivatives and mixed norms. -/
theorem log_difference : LogDifference k f :=
  log_difference_of_profile hd (hf.continuousAtFocus hd hs)
    (hf.pos hd (by norm_num : (1 : ℝ) ∈ Icc 0 2) 0)
    (hf.characteristicEquation hd hs) (hf.uniform_frequency_profile hd hs)
    hf.negligibleLocalGain

/-- Actual large derivatives on the first axis, even with velocity held at zero. -/
theorem spatial_obstruction
    (hsmooth : ∀ t ∈ Ioo (0 : ℝ) 1, ContDiff ℝ ∞ (fun x => f t x 0)) :
    ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ t ∈ Ioo (1 - δ) 1, 0 < t ∧
      ∃ r : ℝ, |r| < δ ∧ M < |iteratedDeriv (differenceOrder k) (firstAxisTrace f t) r| :=
  spatial_unbounded_of_smooth k f (hf.log_difference hd hs) hsmooth

/-- The first partial derivative of order m is unbounded in every
neighbourhood of the focusing point on the zero velocity slice. -/
theorem spatial_breakdown
    (hsmooth : ∀ t ∈ Ioo (0 : ℝ) 1, ContDiff ℝ ∞ (fun x => f t x 0)) :
    SpatialBreakdown k f :=
  spatial_breakdown_of_smooth (hf.log_difference hd hs) hsmooth

/-- The localised Sobolev loss (1.4) and finiteness before the focus. -/
theorem sobolev_breakdown
    (hsm : ∀ t ∈ Ico (0 : ℝ) 1, ContDiff ℝ ∞ (fun p : Vel × Vel => f t p.1 p.2)) :
    SpatialSobolevBreakdown k f :=
  spatial_sobolev_breakdown (hf.log_difference hd hs) hsm

end IsMildFixedPoint

/-- For fixed γ and mesh exponent b, the implicit constant in (2.11)
is independent of the angular density, the final time and the amplitude.
The smallness threshold and the scale at which the bound is valid
may depend on these parameters. -/
theorem quantitative_difference_uniform (k : Kernel) {b : ℝ} (hb : 0 < b)
    (hu : b < 1 / spatialIndex k) :
    ∃ C : ℝ, 0 < C ∧ ∀ k' : Kernel, k'.γ = k.γ →
      ∀ d : ℝ, 0 < d → d ≤ SmallData.threshold k' → ∀ f : Gas,
        IsMildFixedPoint k' d f →
        ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ v : Vel, ‖v‖ ≤ 1 →
          C * d ^ 2 * τ * Real.log (τ⁻¹) ^ (1 - 9 / 10 : ℝ) ≤
            max |spatialDifference k (fun j => movingSamples f b τ v j (1 - τ))|
              |spatialDifference k (fun j => movingSamples f b τ v j (1 - τ / 2))| := by
  refine ⟨stencilCoefficient k b, stencil_coefficient_pos k hb hu, ?_⟩
  intro k' hγ d hd hs f hf
  have hi : spatialIndex k' = spatialIndex k := by
    unfold spatialIndex widthExponent
    rw [hγ]
  have hc : stencilCoefficient k' b = stencilCoefficient k b := by
    unfold stencilCoefficient axisCoefficient widthExponent
    rw [hγ]
  have he : spatialDifference k' = spatialDifference k := by
    unfold spatialDifference differenceOrder
    rw [hi]
  have h := hf.quantitative_difference_of_controls hd hs (hf.continuousAtFocus hd hs)
    (hf.characteristicEquation hd hs) hb (by rwa [hi])
  rwa [hc, he] at h

/-- Equation (2.11) with the constant chosen before the amplitude. -/
theorem quantitative_difference (k : Kernel) {b : ℝ} (hb : 0 < b)
    (hu : b < 1 / spatialIndex k) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ SmallData.threshold k → ∀ f : Gas,
      IsMildFixedPoint k d f →
        ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ v : Vel, ‖v‖ ≤ 1 →
          C * d ^ 2 * τ * Real.log (τ⁻¹) ^ (1 - 9 / 10 : ℝ) ≤
            max |spatialDifference k (fun j => movingSamples f b τ v j (1 - τ))|
              |spatialDifference k (fun j => movingSamples f b τ v j (1 - τ / 2))| := by
  obtain ⟨C, hC, h⟩ := quantitative_difference_uniform k hb hu
  exact ⟨C, hC, h k rfl⟩

end BoltzmannSoft
