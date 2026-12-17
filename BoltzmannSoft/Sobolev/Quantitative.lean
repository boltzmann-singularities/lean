module

public import BoltzmannSoft.Spatial.Solution

/-!
# Quantitative mixed Sobolev loss

The last display of §2.6 follows by inserting (2.11), `eq:diff`, into the
integrated estimate for `eq:sob` (1.4). For `mixed_endpoint_lower_uniform` the constant
is chosen before the angular density, final time and amplitude.
The threshold on the remaining time may depend on all of them.

Adapted from the focusing branch of boltzmann-singularities/lean.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ContDiff

namespace BoltzmannSoft

/-- The sum of the squared endpoint norms is bounded below by a fixed
positive multiple of d⁴ log(1/τ)^(2(1−q)) for every sufficiently small τ.
The constant is independent of the angular density. -/
theorem mixed_endpoint_lower_uniform (k : Kernel) {s η : ℝ}
    (hη : spatialIndex k < η) (hm : η < (differenceOrder k : ℝ)) (hgap : η < s - 3 / 2)
    {χ : Vel × Vel → ℝ} (hone : ∀ᶠ p in 𝓝 (0 : Vel × Vel), χ p = 1)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k' : Kernel, k'.γ = k.γ →
      ∀ d : ℝ, 0 < d → d ≤ SmallData.threshold k' → ∀ f : Gas,
        IsMildFixedPoint k' d f →
        (∀ t ∈ Ico (0 : ℝ) 1, ContDiff ℝ ∞ (fun p : Vel × Vel => f t p.1 p.2)) →
        ∀ᶠ τ in 𝓝[>] (0 : ℝ),
          C * d ^ 4 * Real.log (τ⁻¹) ^ (2 * (1 - 9 / 10) : ℝ) ≤
            mixedNorm s (fun p => χ p * f (1 - τ) p.1 p.2) ^ 2 +
            mixedNorm s (fun p => χ p * f (1 - τ / 2) p.1 p.2) ^ 2 := by
  have hℓ : 0 < spatialIndex k := by linarith only [(spatial_index_bounds k).1]
  have hηp := hℓ.trans hη
  have hb : 0 < 1 / η := by positivity
  have hbu := one_div_lt_one_div_of_lt hℓ hη
  obtain ⟨A, hA, hq⟩ := quantitative_difference_uniform k hb hbu
  obtain ⟨r, hr, hr', hloc⟩ := cutoff_stencils k hone hb
  let V := volume.real (Metric.ball (0 : Vel) r)
  have hV : 0 < V := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : Vel) hr).ne' measure_ball_lt_top.ne
  let K := stencilConstant k s η ^ 2
  have hK : 0 ≤ K := sq_nonneg _
  refine ⟨V * A ^ 2 / (K + 1), by positivity, ?_⟩
  intro k' hγ d hd hs f hf hsm
  have hs₀ : 0 ≤ s := by linarith only [hηp, hgap]
  let g := fun (t : ℝ) (p : Vel × Vel) => χ p * f t p.1 p.2
  have hreg (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : Continuous (g t) ∧
      Integrable (g t) (volume.prod volume) ∧
      Integrable (spatialEnergy s (g t)) (volume.prod volume) := by
    exact ⟨hχ.continuous.mul (hsm t ht).continuous, cutoff_mixed_finite (hsm t ht) hχ hc hs₀⟩
  have hsmall : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [eventually_mem_nhdsWithin, hsmall, hloc,
    hq k' hγ d hd hs _ hf] with τ hτ hτ' hloc' hl
  change 0 < τ at hτ
  have hp : 0 < Real.log (τ⁻¹) := by
    rw [Real.log_inv]
    exact neg_pos.mpr (Real.log_neg hτ hτ')
  let a := 1 - τ
  let b := 1 - τ / 2
  have hab : a ≤ b := by unfold a b; linarith only [hτ]
  obtain ⟨hca, hia, hea⟩ := hreg a ⟨by unfold a; linarith, by unfold a; linarith⟩
  obtain ⟨hcb, hib, heb⟩ := hreg b ⟨by unfold b; linarith, by unfold b; linarith⟩
  let L := A * d ^ 2 * Real.log (τ⁻¹) ^ (1 - 9 / 10 : ℝ)
  let N := mixedNorm s (g a) ^ 2 + mixedNorm s (g b) ^ 2
  have hbound : V * L ^ 2 ≤ K * N := by
    refine integrated_stencil_estimate k a b r hηp hm.le hgap hτ
      (by unfold L; positivity) hca hia hea hcb hib heb (fun v hv => ?_)
    rw [hloc' a ⟨le_rfl, hab⟩ v hv (fun p => f a p.1 p.2),
      hloc' b ⟨hab, le_rfl⟩ v hv (fun p => f b p.1 p.2)]
    rw [Metric.mem_ball, dist_zero_right] at hv
    exact le_trans (le_of_eq (by unfold L; ring)) (hl v (hv.le.trans hr'))
  refine le_trans (le_of_eq ?_) ((div_le_iff₀ (by positivity : 0 < K + 1)).mpr
    (show V * L ^ 2 ≤ N * (K + 1) from ?_))
  · have he : Real.log (τ⁻¹) ^ (2 * (1 - 9 / 10) : ℝ) =
        (Real.log (τ⁻¹) ^ (1 - 9 / 10 : ℝ)) ^ 2 := by
      rw [← Real.rpow_mul_natCast hp.le]
      norm_num
    rw [he]
    unfold L
    ring
  · have hn : 0 ≤ N := add_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith only [hbound, hn]

/-- The real estimate for a fixed kernel, with a constant independent of the amplitude. -/
theorem mixed_endpoint_lower (k : Kernel) {s η : ℝ}
    (hη : spatialIndex k < η) (hm : η < (differenceOrder k : ℝ)) (hgap : η < s - 3 / 2)
    {χ : Vel × Vel → ℝ} (hone : ∀ᶠ p in 𝓝 (0 : Vel × Vel), χ p = 1)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ SmallData.threshold k → ∀ f : Gas,
      IsMildFixedPoint k d f →
      (∀ t ∈ Ico (0 : ℝ) 1, ContDiff ℝ ∞ (fun p : Vel × Vel => f t p.1 p.2)) →
      ∀ᶠ τ in 𝓝[>] (0 : ℝ),
        C * d ^ 4 * Real.log (τ⁻¹) ^ (2 * (1 - 9 / 10) : ℝ) ≤
          mixedNorm s (fun p => χ p * f (1 - τ) p.1 p.2) ^ 2 +
          mixedNorm s (fun p => χ p * f (1 - τ / 2) p.1 p.2) ^ 2 := by
  obtain ⟨C, hC, h⟩ := mixed_endpoint_lower_uniform k hη hm hgap hone hχ hc
  exact ⟨C, hC, h k rfl⟩

end BoltzmannSoft
