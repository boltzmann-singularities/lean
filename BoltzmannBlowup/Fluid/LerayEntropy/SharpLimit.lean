module

public import BoltzmannBlowup.Fluid.LerayEntropy.TimeTest

/-!
# Passing the energy tests to the weak limit

For Remark 4, `sec:conclude`, testing by the limiting fluctuation
where it is bounded relative to √M makes the error vanish. Exhaustion
then gives the sharp estimate `Convergence.energy_region` on every
measurable set of times after a fixed time s.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayEntropy

variable {C B E U s : ℝ} {e : ℕ → ℝ} {F : ℕ → Gas} {h : Gas} {q : Rate}
  {A : Set ℝ} {g : Space Vel → ℝ}

/-- Keep the limiting test where it is dominated by n times √M. -/
def crop (g : Space Vel → ℝ) (n : ℕ) :=
  {z : Space Vel | |g z| ≤ (n:ℝ) * sqrtM z.2.2}.indicator g

/-- Pointwise Maxwellian bound of the truncated test. -/
theorem crop_le (g : Space Vel → ℝ) (n : ℕ) (z : Space Vel) :
    |crop g n z| ≤ (n:ℝ) * sqrtM z.2.2 := by
  unfold crop
  by_cases h : |g z| ≤ (n:ℝ) * sqrtM z.2.2
  · simp [h]
  · simp only [indicator_of_notMem (show z ∉ {z : Space Vel | |g z| ≤ (n:ℝ) * sqrtM z.2.2}
      from h),abs_zero]
    exact mul_nonneg (by positivity) (sqrtM_pos _).le

/-- Every truncated test is square integrable. -/
theorem crop_mem {μ : Measure (Space Vel)} (hg : Measurable g) (hi : MemLp g 2 μ)
    (n : ℕ) : MemLp (crop g n) 2 μ :=
  hi.indicator (measurableSet_le hg.norm (measurable_const.mul
    (continuous_sqrtM.measurable.comp measurable_snd.snd))).nullMeasurableSet

/-- The supporting line at a truncated value gives precisely the
square of the truncated value. -/
theorem sqTest_crop (g : Space Vel → ℝ) (n : ℕ) (z : Space Vel) :
    sqTest (g z) (crop g n z) = crop g n z ^ 2 := by
  unfold crop
  by_cases h : |g z| ≤ (n:ℝ) * sqrtM z.2.2
  · simp [h,sqTest_self]
  · simp [h,sqTest]

/-- The square integrals of truncated tests converge. -/
theorem integral_crop {μ : Measure (Space Vel)} (hg : Measurable g) (hi : MemLp g 2 μ) :
    Tendsto (fun n => ∫ z, crop g n z ^ 2 ∂μ) atTop (𝓝 (∫ z, g z ^ 2 ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => g z ^ 2)
    (fun n => (crop_mem hg hi n).integrable_sq.aestronglyMeasurable)
    hi.integrable_sq (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
  · by_cases h : |g z| ≤ (n:ℝ) * sqrtM z.2.2
    · simp [crop,h]
    · simp [crop,h,sq_nonneg]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (|g z| / sqrtM z.2.2))] with n hn
    have he := (div_le_iff₀ (sqrtM_pos z.2.2)).mp hn
    simp [crop,he]

/-- Limit of the upper bound, with the earlier dissipation test. -/
theorem Convergence.upper_test (hc : Convergence e F h q) (ha : Family e F C)
    (he : Tendsto (initialScale e F) atTop (𝓝 E)) (hs : 0 ≤ s) (B : ℝ) :
    Tendsto (fun i => initialScale e F i - cumulativeTest (rate (e i) (F i)) q s +
      4*e i*B*C) atTop (𝓝 (E - cumulative q s)) := by
  have herr := ((ha.small.const_mul 4).mul_const B).mul_const C
  simpa using (he.sub (hc.cumulative_test hs)).add herr

/-- Sharp integrated energy inequality, with dissipation taken to a
common time s no later than any time in A. -/
theorem Convergence.energy_region (hc : Convergence e F h q) (ha : Family e F C)
    (he : Tendsto (initialScale e F) atTop (𝓝 E))
    (hs : 0 ≤ s) (hsU : s ≤ U) (hA : MeasurableSet A) (hAU : A ⊆ Icc s U) :
    2 * (∫ z, flatten h z ^ 2 ∂LerayEntropy.region A) ≤
      volume.real A * (E - cumulative q s) := by
  have hw := hc.region (hs.trans hsU) hA (hAU.trans (Icc_subset_Icc hs le_rfl))
  refine le_of_tendsto' ((integral_crop hc.hmeas hw.limit).const_mul 2) (fun n => ?_)
  have hi := crop_mem hc.hmeas hw.limit n
  have h₁ := (hw.quadratic hi).const_mul 2
  have h₂ := (hc.upper_test ha he hs n).const_mul (volume.real A)
  simp_rw [sqTest_crop] at h₁
  exact le_of_tendsto_of_tendsto' h₁ h₂
    (hc.energy_test ha hs hsU hA hAU (by positivity) (crop_le _ n) hi)

end BoltzmannBlowup.Fluid.LerayEntropy
