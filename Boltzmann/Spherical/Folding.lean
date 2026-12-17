module

public import Boltzmann.Spherical.Kernel

/-!
# From symmetric polar caps to the folded angle measure

Section 1, `eq:boltz` (1.1). For an even observable, exchanging the two
postcollisional velocities folds the backward hemisphere onto the forward
one. The cut on the absolute cosine becomes the lower bound on the physical
angle. The identity `angularIdentity` allows infinite mass, including at
zero truncation height.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Spherical
open MeasureTheory Set Filter Area
open scoped ENNReal Real RealInnerProductSpace

private theorem folded_cut (b : ℝ → ℝ) {h θ : ℝ} (hh : h ∈ Icc (0 : ℝ) (π/2))
    (hθ : θ ∈ Icc (0 : ℝ) π) :
    symmetrised (cut b h) (Real.cos θ) =
      (Ici h ∩ Ioc (0 : ℝ) (π/2)).indicator (fun t => b (Real.cos t) + b (-Real.cos t)) θ := by
  have hπ : π / 2 ≤ π := by linarith [Real.pi_pos]
  have hc : Real.cos θ ∈ Ico (0 : ℝ) 1 ↔ θ ∈ Ioc (0 : ℝ) (π/2) := by
    rw [mem_Ico, mem_Ioc, and_comm]
    have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) π := ⟨le_rfl, Real.pi_pos.le⟩
    have h₂ : π / 2 ∈ Icc (0 : ℝ) π := ⟨Real.pi_div_two_pos.le, hπ⟩
    simpa only [Real.cos_zero, Real.cos_pi_div_two, ge_iff_le, gt_iff_lt] using
      and_congr (Real.strictAntiOn_cos.lt_iff_gt hθ h₀)
        (Real.strictAntiOn_cos.le_iff_ge h₂ hθ)
  unfold symmetrised
  by_cases ht : θ ∈ Ioc (0 : ℝ) (π/2)
  · have hcos := hc.mpr ht
    rw [indicator_of_mem hcos]
    have h₁ : Real.cos θ ∈ Ioo (-1 : ℝ) 1 :=
      ⟨lt_of_lt_of_le (by norm_num) hcos.1, hcos.2⟩
    have h₂ : -Real.cos θ ∈ Ioo (-1 : ℝ) 1 :=
      ⟨neg_lt_neg h₁.2, by linarith [h₁.1]⟩
    have ha : Real.cos θ ≤ Real.cos h ↔ h ≤ θ :=
      Real.strictAntiOn_cos.le_iff_ge hθ ⟨hh.1, hh.2.trans hπ⟩
    by_cases hle : h ≤ θ <;>
      simp [cut, Set.indicator, ht, h₁.1, h₁.2, h₂.2, abs_of_nonneg hcos.1, ha, hle]
  · have hno : θ ∉ Ici h ∩ Ioc (0 : ℝ) (π/2) := fun h => ht h.2
    rw [indicator_of_notMem (mt hc.mp ht), indicator_of_notMem hno]

/-- Folding the original sphere integral in (1.1) at every symmetric cutoff,
including zero. No integrability of the observable is required. -/
theorem angularIdentity {b : ℝ → ℝ} (hb : Measurable b) (hn : Nonnegative b)
    {h : ℝ} (hh : h ∈ Icc (0 : ℝ) (π/2)) : AngularIdentity b h := by
  intro u hu F hF hf
  let e := NormedSpace.normalize u
  have he : ‖e‖ = 1 := NormedSpace.norm_normalize hu
  have haz : azimuth e = azimuth u := azimuth_smul (inv_ne_zero (norm_ne_zero_iff.mpr hu)) u
  have hm : Measurable (fun z => ENNReal.ofReal (symmetrised (cut b h) ⟪e,z⟫) * F z) :=
    ((measurable_symmetrised (measurable_cut hb h)).comp
      (continuous_const.inner continuous_id).measurable).ennreal_ofReal.mul hF
  have hd : Measurable (density b) := by unfold density; fun_prop
  have hs : MeasurableSet (Ici h ∩ Ioc (0 : ℝ) (π/2)) := measurableSet_Ici.inter measurableSet_Ioc
  have hsub : Ici h ∩ Ioc (0 : ℝ) (π/2) ⊆ Icc 0 π := fun _ hθ =>
    ⟨hθ.2.1.le, hθ.2.2.trans (by linarith [Real.pi_pos])⟩
  rw [lintegral_symmetrised he (measurable_cut hb h) (fun c _ => cut_nonneg hn h c) hF hf,
    lintegral_sphere he hm, polarMeasure, BoltzmannChallenge.angular,
    restrict_withDensity measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hd.ennreal_ofReal
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)),
    ← inter_eq_self_of_subset_left hsub, ← Measure.restrict_restrict hs, ← lintegral_indicator hs]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
  have hω : (fun ω => ENNReal.ofReal (symmetrised (cut b h) ⟪e, polar e θ ω⟫) * F (polar e θ ω))
      =ᵐ[azimuth e] (fun ω => ENNReal.ofReal (symmetrised (cut b h) (Real.cos θ)) *
        F (polar e θ ω)) := by
    filter_upwards [ae_azimuth e] with ω hw
    rw [inner_polar he hw.2]
  rw [lintegral_congr_ae hω, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    folded_cut b hh hθ]
  by_cases ht : θ ∈ Ici h ∩ Ioc (0 : ℝ) (π/2)
  · have hsin := Real.sin_nonneg_of_mem_Icc hθ
    rw [indicator_of_mem ht, indicator_of_mem ht, Pi.mul_apply, haz,
      ← ENNReal.ofReal_mul (by positivity), mul_right_comm (2 * π)]
    rfl
  · rw [indicator_of_notMem ht, indicator_of_notMem ht, ENNReal.ofReal_zero, mul_zero, zero_mul]

end Boltzmann.Spherical
