module

public import BoltzmannBlowup.Sobolev.Complex
public import BoltzmannBlowup.Truncation.LocalEnergy

/-!
# Growth of mixed Sobolev norms under Gaussian truncation

Remark 3 (`rem:schwartz`), §2.9 (`sec:schwartz`). The mixed norm of
the solution in Remark 2, `eq:sobolev` (1.4), exceeds any prescribed
bound at a fixed time arbitrarily close to one. Lower semicontinuity
makes that same time work for every sufficiently large cutoff radius.
We give the literal limit of the supremum in `truncated_mixed_limit`
and `truncated_complex_mixed_limit`. The argument also proves
`truncated_global_mixed_limit` in the uncut window of Remark 2.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup

variable {k : Kernel} {d s : ℝ}

/-- A real cutoff gives the same transform and energy after complexification. -/
theorem MixedBlowup.complex_ofReal {f : Gas} {χ : Vel × Vel → ℝ} (h : MixedBlowup f s χ) :
    ComplexMixedBlowup f s (fun z => (χ z : ℂ)) := by
  have he (t : ℝ) : spatialEnergy s (fun z => χ z * f t z.1 z.2) =
      complexSpatialEnergy s (fun z => (χ z : ℂ) * (f t z.1 z.2 : ℂ)) := by
    funext p
    simp only [spatialEnergy, complexSpatialEnergy, Complex.ofReal_mul]
  refine ⟨fun t ht => (he t) ▸ h.1 t ht, ?_⟩
  simpa only [mixedNorm, complexMixedNorm, spatialEnergy, complexSpatialEnergy,
    Complex.ofReal_mul] using h.2

/-- A single time witnesses every sufficiently large radius. The time
can be chosen arbitrarily close to one from the left. -/
theorem truncated_mixed_large (hd : 0 < d) (hs : d ≤ SmallData.threshold)
    {χ : Vel × Vel → ℂ} (hm : Measurable χ) {C : ℝ} (hb : ∀ z, ‖χ z‖ ≤ C)
    (hloss : ComplexMixedBlowup (focused k d) s χ) {δ : ℝ} (hδ : 0 < δ) (M : ℝ) :
    ∃ t ∈ Ioo (1 - δ) 1, 0 < t ∧ ∀ᶠ R : ℝ in atTop,
      ENNReal.ofReal M < extendedMixedNorm s
        (fun z => χ z * (solutionFor k (truncatedDatum k d R) t z.1 z.2 : ℂ)) := by
  obtain ⟨t, ht, ht₀, hlarge⟩ := hloss.2 δ hδ (max M 0)
  have h₀ := (le_max_right M 0).trans_lt hlarge
  have hM := (le_max_left M 0).trans_lt hlarge
  have hlimit : ENNReal.ofReal M < extendedMixedNorm s
      (fun z => χ z * (focused k d t z.1 z.2 : ℂ)) := by
    rw [extendedMixedNorm_eq (hloss.1 t ⟨ht₀.le, ht.2⟩)]
    exact (ENNReal.ofReal_lt_ofReal_iff h₀).mpr hM
  refine ⟨t, ht, ht₀, ?_⟩
  exact eventually_lt_extendedMixedNorm
    (fun R => ((admissible_truncatedDatum k hd R).solution hd hs).1) t
    (tendsto_truncated_solution k hd hs t) hm hb hlimit

/-- The extended supremum formulation applies to any bounded measurable
cutoff for which the mixed-norm loss of (1.4) is known. -/
theorem truncated_mixed_limit_of_loss (hd : 0 < d) (hs : d ≤ SmallData.threshold)
    {χ : Vel × Vel → ℂ} (hm : Measurable χ) {C : ℝ} (hb : ∀ z, ‖χ z‖ ≤ C)
    (hloss : ComplexMixedBlowup (focused k d) s χ) :
    Tendsto (fun R : ℝ => ⨆ t ∈ Ico (0 : ℝ) 1, extendedMixedNorm s
      (fun z => χ z * (solutionFor k (truncatedDatum k d R) t z.1 z.2 : ℂ))) atTop (𝓝 ⊤) := by
  refine ENNReal.tendsto_nhds_top_iff_nat.mpr fun n => ?_
  obtain ⟨t, ht, ht₀, hlarge⟩ := truncated_mixed_large hd hs hm hb hloss zero_lt_one n
  filter_upwards [hlarge] with R hR
  rw [ENNReal.ofReal_natCast] at hR
  refine hR.trans_le (le_iSup_of_le t ?_)
  exact le_iSup_of_le (show t ∈ Ico (0 : ℝ) 1 from ⟨ht₀.le, ht.2⟩) le_rfl

/-- The last assertion of Remark 3 for smooth compactly supported
complex-valued cutoffs equal to one near the origin. -/
theorem truncated_complex_mixed_limit (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold)
    {χ : Vel × Vel → ℂ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hone : ∀ᶠ z in 𝓝 (0 : Vel × Vel), χ z = 1) (hs' : spatialIndex k + 3/2 < s) :
    Tendsto (fun R : ℝ => ⨆ t ∈ Ico (0 : ℝ) 1, extendedMixedNorm s
      (fun z => χ z * (solutionFor k (truncatedDatum k d R) t z.1 z.2 : ℂ))) atTop (𝓝 ⊤) := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hχ.continuous
  exact truncated_mixed_limit_of_loss hd hs hχ.continuous.measurable hC
    (focused_complex_sobolev_loss k hd hs χ hχ hc hone s hs')

/-- The last assertion of Remark 3 for real cutoffs, written with an
extended norm to make the supremum meaningful without a boundedness
assumption. -/
theorem truncated_mixed_limit (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold)
    {χ : Vel × Vel → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hone : ∀ᶠ z in 𝓝 (0 : Vel × Vel), χ z = 1) (hs' : spatialIndex k + 3/2 < s) :
    Tendsto (fun R : ℝ => ⨆ t ∈ Ico (0 : ℝ) 1, extendedMixedNorm s
      (fun z => ((χ z * solutionFor k (truncatedDatum k d R) t z.1 z.2 : ℝ) : ℂ)))
      atTop (𝓝 ⊤) := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hχ.continuous
  simp only [Complex.ofReal_mul]
  exact truncated_mixed_limit_of_loss hd hs hχ.continuous.measurable.complex_ofReal
    (C := C) (fun z => by rw [Complex.norm_real]; exact hC z)
    ((focused_sobolev_loss k hd hs).1.1 χ hχ hc hone s hs').complex_ofReal

/-- Removing the cutoff gives the same conclusion for the global
Sobolev window in Remark 2. -/
theorem truncated_global_mixed_limit (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold)
    (hs' : spatialIndex k + 3/2 < s) (hu : s ≤ sobolevIndex k) :
    Tendsto (fun R : ℝ => ⨆ t ∈ Ico (0 : ℝ) 1, extendedMixedNorm s
      (fun z => (solutionFor k (truncatedDatum k d R) t z.1 z.2 : ℂ))) atTop (𝓝 ⊤) := by
  have h := ((focused_sobolev_loss k hd hs).1.2.1 s hs' hu).complex_ofReal
  simpa only [Complex.ofReal_one, one_mul] using
    truncated_mixed_limit_of_loss hd hs measurable_const (C := 1) (fun _ => by simp) h

end BoltzmannBlowup
