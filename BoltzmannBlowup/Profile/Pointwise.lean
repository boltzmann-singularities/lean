module

public import BoltzmannBlowup.Profile.Width
public import BoltzmannBlowup.Profile.RayEstimate
public import BoltzmannBlowup.Spatial.Solution

/-!
# Pointwise limits on the moving rays in (2.9)

In §2.7, `eq:profile`, the attenuation limit holds throughout 0 < z < 1.
The exclusion z ≠ 1−b in the displacement argument is only needed for
non-central samples. `sample_gaussian_cutoff` and
`IsMildFixedPoint.sample_ray_limit` make this distinction explicit.
-/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace BoltzmannBlowup

variable {k : Kernel} {f : Gas} {d b z : ℝ} {t : ℝ → ℝ} {v : ℝ → Vel}

/-- On every moving sample the attenuation has its angular limit all
the way up to z < 1, including the Gaussian transition points. -/
theorem IsMildFixedPoint.sample_attenuation_limit (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold)
    (hb : 0 < b) (hz : z ∈ Ioo (0 : ℝ) 1) (j : ℕ) (ω : Ray) (ha : AdmissibleSamples t v) :
    Tendsto (fun τ => attenuation k f 0 (t τ) (parallelPoint b j τ (t τ) (v τ))
      (radialVelocity z ω.val τ)) (𝓝[>] (0 : ℝ)) (𝓝 (rayAttenuation k f ω)) :=
  ray_attenuation_limit hf.1 (hf.continuousAtFocus hd hs) hf.1.radius_nonneg
    (ha.time.mono fun _ h => ⟨h.1.le, h.2.le⟩) (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hz.1))
    (ha.displacement hz.2) (ha.point hb j) ω

private theorem equivalent_mesh (k : Kernel) (hb : 0 < b) (hu : b < 1 / spatialIndex k)
    {j : ℕ} (hcross : j ≠ 0 → z ≠ 1 - b) :
    ∃ b' : ℝ, 0 < b' ∧ b' < 1 / spatialIndex k ∧ z ≠ 1 - b' ∧
      radialCut k b' j = radialCut k b j ∧ parallelPoint b' j = parallelPoint b j := by
  by_cases h : z = 1 - b
  · have hj : j = 0 := by_contra fun hj => hcross hj h
    subst j
    refine ⟨b / 2, by positivity, by linarith, by linarith, rfl, ?_⟩
    funext τ t v
    simp only [parallelPoint, Nat.cast_zero, zero_mul]
  exact ⟨b, hb, hu, h, rfl, rfl⟩

/-- The Gaussian tends to the indicator of 0 < z < cⱼ away from its
threshold and the possible non-central crossing z = 1−b. -/
theorem sample_gaussian_cutoff (k : Kernel) (hb : 0 < b) (hu : b < 1 / spatialIndex k)
    (j : ℕ) (hz : 0 < z) (hcross : j ≠ 0 → z ≠ 1 - b) (hcut : z ≠ radialCut k b j)
    (ω : Ray) (ha : AdmissibleSamples t v) :
    Tendsto (fun τ => Real.exp (-((1 + width k (radialVelocity z ω.val τ) ^ 2) *
      ‖parallelPoint b j τ (t τ) (v τ) + (1 - t τ) • radialVelocity z ω.val τ‖ ^ 2)))
      (𝓝[>] (0 : ℝ)) (𝓝 (if z < radialCut k b j then 1 else 0)) := by
  obtain ⟨b',hb',hu',hc',he,hp⟩ := equivalent_mesh k hb hu hcross
  have hω : ‖ω.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using ω.property
  simpa only [he,hp] using free_gaussian_cutoff k hb' hu' j hz hc' (he.symm ▸ hcut) hω ha

/-- Combining (2.8) with the attenuated Gaussian gives the full pointwise
limit for the nonlinear density on the moving ray. -/
theorem IsMildFixedPoint.sample_ray_limit (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold) (hb : 0 < b) (hu : b < 1 / spatialIndex k)
    (j : ℕ) (hz : 0 < z) (hcross : j ≠ 0 → z ≠ 1 - b) (hcut : z ≠ radialCut k b j)
    (ω : Ray) (ha : AdmissibleSamples t v) :
    Tendsto (fun τ => normalisedRay k f d b j t v τ z ω) (𝓝[>] (0 : ℝ))
      (𝓝 (if z < radialCut k b j then rayAttenuation k f ω else 0)) := by
  obtain ⟨b',hb',hu',hc',he,hp⟩ := equivalent_mesh k hb hu hcross
  simpa only [normalisedRay, he, hp] using
    normalised_ray_limit hf hd (hf.continuousAtFocus hd hs) (hf.gain_remainder hd hs)
      hb' hu' j hz hc' (he.symm ▸ hcut) ha ω

end BoltzmannBlowup
