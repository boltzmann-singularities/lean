module

public import BoltzmannSoft.Profile.Annulus

/-!
# The logarithmic annulus in the proof of the frequency profile

Section 2.5, `eq:profile` (2.10). Here `annular_polar` carries out the
paper's substitution on 2 < r ≤ τ⁻². After dividing by the logarithmic
scale, the integrand is the Gaussian times the displayed radial weight
on 0 < z ≤ 2, with a moving lower cutoff. Dominated convergence on that
interval proves `annular_profile`. The replacement estimates then yield
`IsMildFixedPoint.uniform_frequency_profile_annulus` independently of the
profile proof on the full exterior.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology

namespace BoltzmannSoft.ProfileError

/-- Free Gaussian times the radial weight of (2.10) after the
substitution w = τ^(−z) ω. The lower bound 2 < ‖w‖ remains explicit. -/
def annularRay (k : Kernel) (τ t : ℝ) (x : Vel) (z : ℝ) (ω : Ray) : ℝ :=
  if 2 < τ ^ (-z) then
    let w := radialVelocity z ω.val τ
    Real.exp (-((1 + width k w ^ 2) * ‖x + (1 - t) • w‖ ^ 2)) * rescaledWeight k τ z
  else 0

/-- Exact logarithmic coordinates on the annulus used for (2.10).
The sphere has its usual surface area measure. -/
theorem annular_polar (k : Kernel) {d τ t : ℝ} (hd : 0 < d)
    (hτ : 0 < τ) (hτ' : τ < 1) (ht : t < 1) (x : Vel) :
    annularFrequency k d τ t x / profileScale d τ =
      ∫ z in Ioc (0 : ℝ) 2, ∫ ω : Ray, annularRay k τ t x z ω
        ∂(volume : Measure Vel).toSphere := by
  let A := {w : Vel | ‖w‖ ≤ (τ ^ 2)⁻¹}
  let F := A.indicator (free k d t x)
  have hA : MeasurableSet A := measurableSet_le measurable_norm measurable_const
  have he : (fun w : Vel => ‖(0 : Vel) - w‖ ^ k.γ * F w) =
      A.indicator (fun w => speed k w * free k d t x w) := by
    funext w
    by_cases h : w ∈ A <;> simp [F, h, speed]
  have hi : Integrable (fun w : Vel => ‖(0 : Vel) - w‖ ^ k.γ * F w) := by
    rw [he]
    exact (radial_free_integrable k hd ht.ne x).indicator hA
  have h := RadialScale.frequency_polar (show Module.finrank ℝ Vel - 1 = 2 by simp [Vel])
    (p := degree k) (γ := k.γ) (by norm_num [degree]) hd hτ hτ' F 0 hi
  rw [he, setIntegral_indicator hA] at h
  refine h.trans ?_
  rw [show Ioc (0 : ℝ) 2 = Ioi 0 ∩ Iic 2 from rfl, ← setIntegral_indicator measurableSet_Iic]
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
  have hr := Real.rpow_pos_of_pos hτ (-z)
  have hm (ω : Ray) : RadialScale.velocity z ω.val τ ∈ A ↔ z ≤ 2 := by
    change ‖RadialScale.velocity z ω.val τ‖ ≤ (τ ^ 2)⁻¹ ↔ _
    rw [RadialScale.velocity_norm z ω hτ, ← Real.rpow_ofNat τ 2, ← Real.rpow_neg hτ.le,
      Real.rpow_le_rpow_left_iff_of_base_lt_one hτ hτ', neg_le_neg_iff]
  by_cases hz : z ≤ 2
  · rw [indicator_of_mem (show z ∈ Iic (2 : ℝ) from hz)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have hw := (hm ω).mpr hz
    by_cases h₂ : 2 < τ ^ (-z)
    · have hy (w : Vel) : x - t • w + w = x + (1 - t) • w := by
        rw [sub_smul, one_smul]
        abel
      simp only [RadialScale.movingRay, RadialScale.relativeMultiplier, F, indicator_of_mem hw,
        ite_eq_left h₂, zero_sub, norm_neg, RadialScale.velocity_norm z ω hτ,
        div_self hr.ne', Real.one_rpow, mul_one, annularRay, free, datum, hy]
      change d * profile k _ * _ / (d * profile k _) * _ = _
      rw [mul_div_cancel_left₀ _ (mul_pos hd (profile_pos k _)).ne']
      rfl
    · simp only [RadialScale.movingRay, RadialScale.relativeMultiplier, annularRay,
        ite_eq_right h₂, mul_zero, zero_mul]
  · rw [indicator_of_notMem (show z ∉ Iic (2 : ℝ) from hz)]
    exact integral_eq_zero_of_ae (ae_of_all _ fun ω => by
      simp only [RadialScale.movingRay, F, indicator_of_notMem (mt (hm ω).mp hz),
        zero_div, zero_mul, Pi.zero_apply])

/-- At a single sample the radial and angular variables are jointly measurable. -/
private theorem annularRay_measurable (k : Kernel) (τ t : ℝ) (x : Vel) :
    Measurable (fun p : Ray × ℝ => annularRay k τ t x p.2 p.1) := by
  unfold annularRay
  refine Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) ?_ measurable_const
  unfold width bracket radialVelocity rescaledWeight RadialScale.weight RadialScale.radialBracket
  fun_prop

/-- The Gaussian and the lower radial cutoff are both bounded by one. -/
private theorem annularRay_bound (k : Kernel) {τ z : ℝ} (hτ : 0 < τ) (hu : τ < 1)
    (hz : 0 < z) (t : ℝ) (x : Vel) (ω : Ray) :
    ‖annularRay k τ t x z ω‖ ≤ z ^ (-9 / 10 : ℝ) := by
  obtain ⟨hW, hW'⟩ := rescaled_weight_bound k hτ hu hz
  unfold annularRay
  split
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hW)]
    exact (mul_le_of_le_one_left hW
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans hW'
  · rw [norm_zero]
    exact hW.trans hW'

/-- The lower radial cutoff disappears at each fixed positive z. Away from the
two exceptional radii the free Gaussian selects the interval (0,cⱼ). -/
private theorem annularRay_limit (k : Kernel) {b z : ℝ} (hb : 0 < b)
    (hu : b < 1 / spatialIndex k) (j : ℕ) (hz : 0 < z) (hcross : z ≠ 1 - b)
    (hcut : z ≠ radialCut k b j) {t : ℝ → ℝ} {v : ℝ → Vel}
    (hs : RadialScale.AdmissibleSamples t v) (ω : Ray) :
    Tendsto (fun τ => annularRay k τ (t τ) (parallelPoint b j τ (t τ) (v τ)) z ω)
      (𝓝[>] (0 : ℝ)) (𝓝 ((Ioo (0 : ℝ) (radialCut k b j)).indicator
        (fun y : ℝ => y ^ (-9 / 10 : ℝ)) z)) := by
  have hω : ‖ω.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using ω.property
  have h := (free_gaussian_cutoff k hb hu j hz hcross hcut hω hs).mul
    (rescaled_weight_limit k hz)
  have he : (if z < radialCut k b j then (1 : ℝ) else 0) * z ^ (-9 / 10 : ℝ) =
      (Ioo (0 : ℝ) (radialCut k b j)).indicator (fun y => y ^ (-9 / 10 : ℝ)) z := by
    by_cases hh : z < radialCut k b j <;> simp [indicator, hh, hz]
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [(tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hz)).eventually
    (eventually_gt_atTop 2)] with τ hτ
  rw [annularRay, ite_eq_left hτ]

/-- Dominated convergence on the sphere times (0,2), using the integrable
power z^(-q) alone. The time and velocity samples may depend on τ. -/
private theorem annular_sample_limit (k : Kernel) {d b : ℝ} (hd : 0 < d) (hb : 0 < b)
    (hu : b < 1 / spatialIndex k) (j : ℕ) {t : ℝ → ℝ} {v : ℝ → Vel}
    (hs : RadialScale.AdmissibleSamples t v) :
    Tendsto (fun τ => annularFrequency k d τ (t τ) (parallelPoint b j τ (t τ) (v τ)) /
      profileScale d τ) (𝓝[>] (0 : ℝ))
      (𝓝 (4 * Real.pi * (radialCut k b j ^ (1 - 9 / 10 : ℝ) / (1 - 9 / 10)))) := by
  let μ := (volume : Measure Vel).toSphere
  let ν := volume.restrict (Ioo (0 : ℝ) 2)
  let c := radialCut k b j
  let M := fun p : Ray × ℝ => p.2 ^ (-9 / 10 : ℝ)
  let H := (Ioo (0 : ℝ) c).indicator (fun z => z ^ (-9 / 10 : ℝ))
  let g := fun τ (p : Ray × ℝ) =>
    annularRay k τ (t τ) (parallelPoint b j τ (t τ) (v τ)) p.2 p.1
  have hsmall : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  have hi : Integrable M (μ.prod ν) := by
    have h : Integrable (fun z : ℝ => z ^ (-9 / 10 : ℝ)) ν :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_two).mpr (by norm_num)
    simpa only [M, one_mul] using (integrable_const (μ := μ) (1 : ℝ)).mul_prod h
  have hm (τ : ℝ) : AEStronglyMeasurable (g τ) (μ.prod ν) :=
    (annularRay_measurable k τ (t τ) _).aestronglyMeasurable
  have hz : ∀ᵐ z ∂ν, 0 < z ∧ z ≠ 1 - b ∧ z ≠ c := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae (volume.ae_ne (1 - b)),
      ae_restrict_of_ae (volume.ae_ne c)] with z h h₁ h₂
    exact ⟨h.1, h₁, h₂⟩
  have hbound : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ᵐ p ∂μ.prod ν, ‖g τ p‖ ≤ M p := by
    filter_upwards [hsmall, eventually_mem_nhdsWithin] with τ hu' hτ
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hz] with p hp
    exact annularRay_bound k hτ hu' hp.1 _ _ _
  have hlim : ∀ᵐ p ∂μ.prod ν, Tendsto (fun τ => g τ p) (𝓝[>] (0 : ℝ))
      (𝓝 ((1 : ℝ) * H p.2)) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hz] with p hp
    rw [one_mul]
    exact annularRay_limit k hb hu j hp.1 hp.2.1 hp.2.2 hs p.1
  have h := tendsto_integral_filter_of_dominated_convergence M
    (Eventually.of_forall hm) hbound hi hlim
  obtain ⟨hc, hc'⟩ := radial_cut_bounds k hb hu j
  have he : (∫ z, H z ∂ν) = c ^ (1 - 9 / 10 : ℝ) / (1 - 9 / 10) :=
    cutoff_integral hc (hc'.le.trans (by norm_num))
  have harea : μ.real univ = 4 * Real.pi := by
    rw [Measure.real, sphere_area, ENNReal.toReal_ofReal (by positivity)]
  rw [integral_prod_mul (fun _ : Ray => (1 : ℝ)) H, he, integral_const,
    smul_eq_mul, mul_one, harea] at h
  refine h.congr' ?_
  filter_upwards [hbound, hs.time, hsmall, eventually_mem_nhdsWithin] with τ hτ ht hu' hp
  rw [annular_polar k hd hp hu' ht.2 _, integral_Ioc_eq_integral_Ioo]
  exact integral_prod_symm _ (hi.mono' (hm τ) hτ)

/-- The leading coefficient on the free annulus, obtained directly by
integration in logarithmic coordinates, uniformly in the stencil, time and velocity. -/
theorem annular_profile (k : Kernel) {d b η : ℝ} (hd : 0 < d) (hb : 0 < b)
    (hu : b < 1 / spatialIndex k) (hη : 0 < η) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ j ≤ differenceOrder k, ∀ t ∈ Icc (1 - τ) (1 - τ / 2),
      ∀ v : Vel, ‖v‖ ≤ 1 →
        |annularFrequency k d τ t (parallelPoint b j τ t v) / profileScale d τ -
          4 * Real.pi * (radialCut k b j ^ (1 - 9 / 10 : ℝ) / (1 - 9 / 10))| ≤ η := by
  exact RadialScale.uniform_sample_limit (differenceOrder k)
    (fun j τ t v => annularFrequency k d τ t (parallelPoint b j τ t v) / profileScale d τ)
    (fun j => 4 * Real.pi * (radialCut k b j ^ (1 - 9 / 10 : ℝ) / (1 - 9 / 10)))
    (fun j _ _ _ hs => annular_sample_limit k hd hb hu j hs) hη

end BoltzmannSoft.ProfileError

namespace BoltzmannSoft

open ProfileError

/-- The manuscript's proof of (2.10) by reduction to the free annulus.
The two uniform replacement errors vanish after logarithmic normalisation. -/
theorem IsMildFixedPoint.uniform_frequency_profile_annulus {k : Kernel} {d : ℝ} {f : Gas}
    (hf : IsMildFixedPoint k d f) (hd : 0 < d) : UniformFrequencyProfile k f d := by
  intro b hb hu η hη
  have hη' : 0 < η / 2 := half_pos hη
  have hfree := annular_profile k hd hb hu hη'
  have hL := profileScale_atTop hd
  have herror := hL.const_div_atTop (correctionConstant k * d ^ 2 + annularConstant k * d)
  have hi : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hm := ((profile_power_zero hb).const_mul (differenceOrder k : ℝ)).add hi
  rw [mul_zero, add_zero] at hm
  filter_upwards [hfree, hL.eventually (eventually_gt_atTop 0),
    herror.eventually (gt_mem_nhds hη'), hm.eventually (gt_mem_nhds zero_lt_one),
    eventually_mem_nhdsWithin, hi.eventually (gt_mem_nhds zero_lt_one)] with τ h hpos he hx hp hτ
  intro j hj t ht v hv
  have hx' := (parallelPoint_bound (b := b) hp ht hv hj).trans hx.le
  have herr := div_le_div_of_nonneg_right (hf.annular_loss_estimate hd hp hτ.le ht hx' hv) hpos.le
  refine (abs_sub_le _ (annularFrequency k d τ t (parallelPoint b j τ t v) / profileScale d τ)
    _).trans ?_
  rw [← sub_div, abs_div, abs_of_pos hpos]
  exact (add_le_add (herr.trans he.le) (h j hj t ht v hv)).trans_eq (add_halves η)

end BoltzmannSoft
