module

public import BoltzmannBlowup.Sobolev.ComplexNorm
public import BoltzmannBlowup.Sobolev.Quantitative

/-!
# The quantitative mixed Sobolev estimate for complex cutoffs

At the end of §2.8, the lower bound derived from (2.10), `eq:difference`,
also holds for complex cutoffs in Remark 2 (`eq:sobolev`, (1.4)).
Apply the real estimate to the real part of the cutoff and compare
the two norms separately at each endpoint. The same constant works
in `focused_complex_mixed_endpoint_lower`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ContDiff

namespace BoltzmannBlowup

private theorem real_cutoff_sq_le_complex {s : ℝ} (hs : 0 ≤ s)
    {g : Vel × Vel → ℝ} (hg : ContDiff ℝ ∞ g)
    {χ : Vel × Vel → ℂ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    mixedNorm s (fun p => (χ p).re * g p) ^ 2 ≤
      complexMixedNorm s (fun p => χ p * (g p : ℂ)) ^ 2 := by
  let u := fun p : Vel × Vel => χ p * (g p : ℂ)
  have hu : ContDiff ℝ ∞ u := hχ.mul (Complex.ofRealCLM.contDiff.comp hg)
  have huc : HasCompactSupport u := hc.mul_right
  have hi : Integrable u (volume.prod volume) :=
    hu.continuous.integrable_of_hasCompactSupport huc
  have he := complex_spatial_energy_integrable hu huc hs
  have hr : Integrable (spatialEnergy s (fun p => (χ p).re * g p)) (volume.prod volume) :=
    (cutoff_mixed_finite (χ := fun p => (χ p).re) hg (Complex.reCLM.contDiff.comp hχ)
      (hc.comp_left (g := Complex.re) rfl) hs).2
  have hre : (fun p => (u p).re) = fun p => (χ p).re * g p := by
    funext p
    simp [u, Complex.mul_re]
  rw [← hre] at hr ⊢
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (mixed_norm_re_le hi he hr) 2

/-- The two squared complex mixed norms satisfy the same logarithmic lower
bound as for a real cutoff. The positive constant is independent of the
amplitude. The uncut case includes the upper Sobolev endpoint. -/
theorem focused_complex_mixed_endpoint_lower (k : Kernel) {s η : ℝ}
    (hη : spatialIndex k < η) (hm : η < (differenceOrder k : ℝ)) (hgap : η < s - 3 / 2)
    {χ : Vel × Vel → ℂ} (hone : ∀ᶠ p in 𝓝 (0 : Vel × Vel), χ p = 1)
    (hcut : (ContDiff ℝ ∞ χ ∧ HasCompactSupport χ) ∨ (χ = fun _ => 1) ∧ s ≤ sobolevIndex k) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ SmallData.threshold →
      ∀ᶠ τ in 𝓝[>] (0 : ℝ),
        C * d ^ 4 * Real.log (τ⁻¹) ^ (2 * (1 - 9 / 10) : ℝ) ≤
          complexMixedNorm s (fun p => χ p * (focused k d (1 - τ) p.1 p.2 : ℂ)) ^ 2 +
          complexMixedNorm s (fun p => χ p * (focused k d (1 - τ / 2) p.1 p.2 : ℂ)) ^ 2 := by
  have hs₀ : 0 ≤ s := by linarith only [hη, hgap, (spatial_index_bounds k).1]
  have hone' : ∀ᶠ p in 𝓝 (0 : Vel × Vel), (χ p).re = 1 := by
    filter_upwards [hone] with p hp
    simp only [hp, Complex.one_re]
  have hcut' : (ContDiff ℝ ∞ (fun p => (χ p).re) ∧ HasCompactSupport (fun p => (χ p).re)) ∨
      ((fun p => (χ p).re) = fun _ => 1) ∧ s ≤ sobolevIndex k := by
    rcases hcut with ⟨hχ, hc⟩ | ⟨hχ, hu⟩
    · exact Or.inl ⟨Complex.reCLM.contDiff.comp hχ, hc.comp_left (g := Complex.re) rfl⟩
    · refine Or.inr ⟨?_, hu⟩
      simp only [hχ, Complex.one_re]
  obtain ⟨C, hC, hbound⟩ := focused_mixed_endpoint_lower k hη hm hgap
    (χ := fun p => (χ p).re) hone' hcut'
  refine ⟨C, hC, ?_⟩
  intro d hd hs
  have hcomp (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      mixedNorm s (fun p => (χ p).re * focused k d t p.1 p.2) ^ 2 ≤
        complexMixedNorm s (fun p => χ p * (focused k d t p.1 p.2 : ℂ)) ^ 2 := by
    rcases hcut with ⟨hχ, hc⟩ | ⟨hχ, _⟩
    · exact real_cutoff_sq_le_complex hs₀ (phase_slice_smooth (focused_solution k hd hs).smooth ht)
        hχ hc
    · simp only [hχ, Complex.one_re, one_mul, mixedNorm, complexMixedNorm, spatialEnergy,
        complexSpatialEnergy, le_refl]
  have hsmall : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [hbound d hd hs, eventually_mem_nhdsWithin, hsmall] with τ hτ hp hu
  change 0 < τ at hp
  exact hτ.trans (add_le_add
    (hcomp (1 - τ) ⟨by linarith only [hu], by linarith only [hp]⟩)
    (hcomp (1 - τ / 2) ⟨by linarith only [hu], by linarith only [hp]⟩))

end BoltzmannBlowup
