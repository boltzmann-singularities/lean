module

public import BoltzmannBlowup.Truncation.Local

/-!
# Truncated mixed norms at finite values

Remark 3 (`rem:schwartz`), §2.9 (`sec:schwartz`), combines global
smoothness with the lower semicontinuity argument for (1.4),
`eq:sobolev`. Here the smoothness conclusion is the input.
`truncated_mixed_finite` proves integrability of the energy at each
time. In `truncated_mixed_large_finite` every sufficiently large
truncation exceeds a prescribed bound in the real-valued mixed norm.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup

variable {k : Kernel} {d s : ℝ}

/-- Finiteness for each time slice of each smooth truncation, including
the time of focusing, for real cutoffs. -/
theorem truncated_mixed_finite
    (hsm : ∀ R : ℝ, 2 ≤ R → ContDiffOn ℝ ∞ (fun p : ℝ × Vel × Vel =>
      solutionFor k (truncatedDatum k d R) p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ))
    {χ : Vel × Vel → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : 0 ≤ s) {R t : ℝ} (hR : 2 ≤ R) (ht : 0 ≤ t) :
    Integrable (spatialEnergy s
      (fun z => χ z * solutionFor k (truncatedDatum k d R) t z.1 z.2)) (volume.prod volume) := by
  have hf : ContDiff ℝ ∞ (fun z : Vel × Vel =>
      solutionFor k (truncatedDatum k d R) t z.1 z.2) :=
    (hsm R hR).comp_contDiff (f := fun z : Vel × Vel => (t,z))
      (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht, mem_univ _⟩)
  exact (cutoff_mixed_finite hf hχ hc hs).2

/-- The finite complex mixed norms eventually exceed any given bound
at one common time, chosen arbitrarily close to the focus. -/
theorem truncated_complex_mixed_large_finite (k : Kernel) (hd : 0 < d)
    (hs : d ≤ SmallData.threshold)
    (hsm : ∀ R : ℝ, 2 ≤ R → ContDiffOn ℝ ∞ (fun p : ℝ × Vel × Vel =>
      solutionFor k (truncatedDatum k d R) p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ))
    {χ : Vel × Vel → ℂ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hone : ∀ᶠ z in 𝓝 (0 : Vel × Vel), χ z = 1) (hs' : spatialIndex k + 3/2 < s)
    {δ : ℝ} (hδ : 0 < δ) (B : ℝ) :
    ∃ t ∈ Ioo (1-δ) 1, 0 < t ∧ ∀ᶠ R : ℝ in atTop,
      B < complexMixedNorm s (fun z => χ z * (solutionFor k (truncatedDatum k d R) t z.1 z.2 : ℂ)) := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hχ.continuous
  have hloss := focused_complex_sobolev_loss k hd hs χ hχ hc hone s hs'
  obtain ⟨t, ht, ht₀, hlarge⟩ := truncated_mixed_large hd hs hχ.continuous.measurable hC
    hloss hδ (max B 0)
  refine ⟨t, ht, ht₀, ?_⟩
  filter_upwards [hlarge, eventually_ge_atTop (2 : ℝ)] with R h hR
  have hf : ContDiff ℝ ∞ (fun z : Vel × Vel =>
      solutionFor k (truncatedDatum k d R) t z.1 z.2) :=
    (hsm R hR).comp_contDiff (f := fun z : Vel × Vel => (t,z))
      (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht₀.le, mem_univ _⟩)
  have hs₀ : 0 ≤ s := by linarith only [hs', (spatial_index_bounds k).1]
  have hi : Integrable (complexSpatialEnergy s
      (fun z => χ z * (solutionFor k (truncatedDatum k d R) t z.1 z.2 : ℂ)))
      (volume.prod volume) :=
    complex_spatial_energy_integrable (hχ.mul (Complex.ofRealCLM.contDiff.comp hf)) hc.mul_right hs₀
  rw [extendedMixedNorm_eq hi, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_max_right B 0)] at h
  exact (le_max_left B 0).trans_lt h

/-- For fixed real cutoff and Sobolev exponent as in (1.4), the
supremum over times before the focus tends to infinity as in Remark 3.
The witness uses the ordinary mixed norm, finite by smoothness. -/
theorem truncated_mixed_large_finite (k : Kernel) (hd : 0 < d)
    (hs : d ≤ SmallData.threshold)
    (hsm : ∀ R : ℝ, 2 ≤ R → ContDiffOn ℝ ∞ (fun p : ℝ × Vel × Vel =>
      solutionFor k (truncatedDatum k d R) p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ))
    {χ : Vel × Vel → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hone : ∀ᶠ z in 𝓝 (0 : Vel × Vel), χ z = 1) (hs' : spatialIndex k + 3/2 < s)
    (B : ℝ) : ∀ᶠ R : ℝ in atTop, ∃ t ∈ Ico (0 : ℝ) 1,
      B < mixedNorm s (fun z => χ z * solutionFor k (truncatedDatum k d R) t z.1 z.2) := by
  have hm : ContDiff ℝ ∞ (fun z => (χ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ
  have hc' : HasCompactSupport (fun z => (χ z : ℂ)) := hc.comp_left (g := Complex.ofReal) rfl
  have hone' : ∀ᶠ z in 𝓝 (0 : Vel × Vel), (χ z : ℂ) = 1 := by
    filter_upwards [hone] with z hz
    rw [hz, Complex.ofReal_one]
  obtain ⟨t, ht, ht₀, hlarge⟩ := truncated_complex_mixed_large_finite k hd hs hsm hm hc'
    hone' hs' zero_lt_one B
  filter_upwards [hlarge] with R hR
  refine ⟨t, ⟨ht₀.le, ht.2⟩, ?_⟩
  simpa only [mixedNorm, complexMixedNorm, spatialEnergy, complexSpatialEnergy,
    Complex.ofReal_mul] using hR

end BoltzmannBlowup
