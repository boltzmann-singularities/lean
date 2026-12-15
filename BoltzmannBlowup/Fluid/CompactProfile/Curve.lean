module

public import BoltzmannBlowup.Fluid.CompactProfile.Net

/-!
# Relative compactness on the observation interval

For `eq:profile`, continuity at a point of the closed window is
equivalent to the vanishing of the prescribed distance to that
point within the window. Together with finite uniform nets this
characterizes compactness of the closure of the rescaled paths.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.CompactProfile

open Rough

variable {T : ℝ} {w : Field}

/-- Continuity on the closed observation interval, expressed directly
by real distances on representatives. -/
theorem continuous_iff {d : ℝ → ℝ → ℝ} (g : ↥profileWindow → X)
    (hd : ∀ s t, dist (g s) (g t) = d s.val t.val) :
    Continuous g ↔ ∀ t ∈ profileWindow,
      Tendsto (fun s => d s t) (𝓝[profileWindow] t) (𝓝 0) := by
  rw [continuous_iff_continuousAt]
  constructor
  · intro hc t ht
    rw [nhdsWithin_eq_map_subtype_coe ht,tendsto_map'_iff]
    exact (tendsto_iff_dist_tendsto_zero.mp (hc ⟨t,ht⟩)).congr fun s => hd s ⟨t,ht⟩
  · intro hc t
    have he := hc t.val t.property
    rw [nhdsWithin_eq_map_subtype_coe t.property,tendsto_map'_iff] at he
    exact tendsto_iff_dist_tendsto_zero.mpr (he.congr fun s => (hd s t).symm)

/-- Characterization using a chosen family of representatives of the
rescalings and its distance formula. This applies to smooth and weak
profiles with their respective norms. -/
theorem compact_path_iff {d : ℝ → ℝ → ℝ → ℝ → ℝ}
    (g : ↥(scaleRange T) → ↥profileWindow → X)
    (hg : ∀ r s, value (g r s) =ᵐ[volume] profilePath T w r.val s.val)
    (hd : ∀ r s b t, dist (g r s) (g b t) = d r.val s.val b.val t.val) :
    RelativeCompact T w ↔
      (∀ r ∈ scaleRange T, ∀ s ∈ profileWindow,
        Tendsto (fun t => d r t r s) (𝓝[profileWindow] s) (𝓝 0)) ∧
      ∀ δ > (0 : ℝ), ∃ R : Finset ℝ, (∀ r ∈ R, r ∈ scaleRange T) ∧
        ∀ r ∈ scaleRange T, ∃ b ∈ R, ∀ s ∈ profileWindow, d r s b s ≤ δ := by
  have hc (r) := continuous_iff (d := fun s t => d r.val s r.val t) (g r)
    (fun s t => hd r s r t)
  constructor
  · rintro ⟨f,hf,hk⟩
    have he (r) : g r = ⇑(f r) := by
      funext s
      exact value_injective (Lp.ext ((hg r s).trans (hf r s).symm))
    constructor
    · intro r hr
      apply (hc ⟨r,hr⟩).mp
      rw [he]
      exact (f _).continuous
    · refine (uniform_net_iff (d := fun r b s => d r s b s) f ?_).mp hk
      intro r b s
      rw [← he,← he]
      exact hd _ _ _ _
  · rintro ⟨h₁,h₂⟩
    let f : ↥(scaleRange T) → Curve := fun r => ⟨g r,(hc r).mpr (h₁ r.val r.property)⟩
    exact ⟨f,hg,(uniform_net_iff (d := fun r b s => d r s b s) f
      (fun r b s => hd r s b s)).mpr h₂⟩

end BoltzmannBlowup.Fluid.CompactProfile
