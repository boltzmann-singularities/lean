module

public import BoltzmannBlowup.Profile.Samples
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Integrating the normalised profile

`exterior_frequency_limit` proves the part of (2.9), `eq:profile`, on
‖w‖ > 1, with the exact relative speed. It applies dominated convergence
on the product of the sphere and the whole positive ray. The dominant
function retains a fixed Gaussian in the rescaled coordinate z.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology

namespace BoltzmannBlowup

/-- A common integrable majorant in the variable z. -/
def profileMajorant (z : ℝ) : ℝ :=
  (4 * Real.exp 4) * (z ^ (-9 / 10 : ℝ) * Real.exp (-(z ^ 2)))

/-- The Gaussian factor makes the majorant integrable also at infinity. -/
theorem profile_majorant_integrable : IntegrableOn profileMajorant (Ioi (0 : ℝ)) := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_sq zero_lt_one
    (by norm_num : (-1 : ℝ) < -9 / 10)
  unfold profileMajorant
  simpa only [IntegrableOn, neg_mul, one_mul] using
    hi.integrable.const_mul (4 * Real.exp 4)

/-- Joint measurability in angle and the rescaled radius at a single
sample. The time and velocity have already been fixed at that sample. -/
theorem profile_ray_term_measurable {k : Kernel} {f : Gas} {d : ℝ}
    (hf : GasBall k (2 * d) f) (b : ℝ) (j : ℕ) (t : ℝ → ℝ) (v : ℝ → Vel) (τ : ℝ) :
    Measurable (fun p : Ray × ℝ => profileRayTerm k f d b j t v τ p.2 p.1) := by
  let w := fun p : Ray × ℝ => radialVelocity p.2 p.1.val τ
  have hw : Measurable w := by unfold w radialVelocity; fun_prop
  have hm := hf.1.comp (show Measurable (fun p : Ray × ℝ =>
    (t τ, parallelPoint b j τ (t τ) (v τ), w p)) by fun_prop)
  have hB : Measurable (profile k) := by unfold profile bracket; fun_prop
  have hr : Measurable (fun p : Ray × ℝ => relativeMultiplier k (v τ) τ p.2 p.1) := by
    unfold relativeMultiplier radialVelocity
    fun_prop
  have hW : Measurable (fun p : Ray × ℝ => rescaledWeight k τ p.2) := by
    unfold rescaledWeight rescaledBracket
    fun_prop
  exact ((hm.div (measurable_const.mul (hB.comp hw))).mul hr).mul hW

/-- Bound by a single function of z for every angle and all small τ. -/
theorem profile_ray_term_bound {k : Kernel} {f : Gas} {d b τ z : ℝ}
    (hf : GasBall k (2 * d) f) (hd : 0 < d) (hτ : 0 < τ) (hτ' : τ < 1)
    (hL : 6 ≤ Real.log (τ⁻¹)) (hz : 0 < z) {j : ℕ} {t : ℝ → ℝ} {v : ℝ → Vel}
    (ht : t τ ≤ 1 - τ / 2) (hv : ‖v τ‖ ≤ 1) (hx : ‖parallelPoint b j τ (t τ) (v τ)‖ ≤ 1)
    (ω : Ray) :
    ‖profileRayTerm k f d b j t v τ z ω‖ ≤ profileMajorant z := by
  let w := radialVelocity z ω.val τ
  let x := parallelPoint b j τ (t τ) (v τ)
  have hr : ‖normalisedRay k f d b j t v τ z ω‖ ≤
      2 * (Real.exp 4 * Real.exp (-(z ^ 2))) := by
    have hp := mul_pos hd (profile_pos k w)
    rw [normalisedRay, Real.norm_eq_abs, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    refine (hf.abs_le (t τ) x w).trans ?_
    rw [envelope]
    have h := profile_gaussian_bound hτ hL ht hx hz ω
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (profile_pos k w).le)
      (by positivity : 0 ≤ 2 * d)).trans_eq ?_
    unfold w
    ring
  obtain ⟨hW, hW'⟩ := rescaled_weight_bound k hτ hτ' hz
  rw [profileRayTerm, norm_mul, norm_mul, Real.norm_eq_abs (rescaledWeight k τ z),
    abs_of_nonneg hW]
  refine (mul_le_mul (mul_le_mul hr (relative_multiplier_bound k hτ hτ' hz hv ω)
    (norm_nonneg _) (by positivity)) hW' hW (by positivity)).trans_eq ?_
  unfold profileMajorant
  ring

private theorem integral_positive_cutoff {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    (∫ z in Ioi (0 : ℝ), (Ioo (0 : ℝ) c).indicator (fun z => z ^ (-9 / 10 : ℝ)) z) =
      c ^ (1 - 9 / 10 : ℝ) / (1 - 9 / 10) := by
  have hc₂ : c ≤ 2 := hc'.le.trans (by norm_num)
  have hsub : Ioo (0 : ℝ) c ⊆ Ioo 0 2 := fun _ h => ⟨h.1, h.2.trans_le hc₂⟩
  have hsub' : Ioo (0 : ℝ) c ⊆ Ioi 0 := fun _ h => h.1
  rw [← cutoff_integral hc hc₂, setIntegral_indicator measurableSet_Ioo,
    setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub,
    inter_eq_self_of_subset_right hsub']

/-- Arbitrary moving samples have the same limit for the normalised
exterior contribution, uniformly in the sense of the manuscript. -/
theorem exterior_frequency_limit {k : Kernel} {f : Gas} {d b : ℝ}
    (hf : IsMildFixedPoint k d f) (hd : 0 < d) (hc : ContinuousAtFocus f)
    (hg : NegligibleGain k f) (hb : 0 < b) (hu : b < 1 / spatialIndex k) (j : ℕ)
    {t : ℝ → ℝ} {v : ℝ → Vel} (hs : AdmissibleSamples t v) :
    Tendsto (fun τ => (∫ w in {w : Vel | 1 < ‖w‖}, ‖v τ - w‖ ^ k.γ *
      f (t τ) (parallelPoint b j τ (t τ) (v τ)) w) / profileScale d τ) (𝓝[>] (0 : ℝ))
      (𝓝 (attenuationArea k f * (radialCut k b j ^ (1 - 9 / 10 : ℝ) / (1 - 9 / 10)))) := by
  let μ := (volume : Measure Vel).toSphere
  let ν := volume.restrict (Ioi (0 : ℝ))
  let c := radialCut k b j
  let H := (Ioo (0 : ℝ) c).indicator (fun z => z ^ (-9 / 10 : ℝ))
  let G := fun τ (p : Ray × ℝ) => profileRayTerm k f d b j t v τ p.2 p.1
  let M := fun p : Ray × ℝ => profileMajorant p.2
  have hi : Integrable M (μ.prod ν) := by
    have h : Integrable profileMajorant ν := profile_majorant_integrable
    simpa only [M, one_mul] using
      (integrable_const (μ := μ) (1 : ℝ)).mul_prod h
  have hm (τ : ℝ) : AEStronglyMeasurable (G τ) (μ.prod ν) :=
    (profile_ray_term_measurable hf.1 b j t v τ).aestronglyMeasurable
  have hsmall : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  have hL : Tendsto (fun τ : ℝ => Real.log (τ⁻¹)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hx := (hs.point hb j).norm
  rw [norm_zero] at hx
  have hbound : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ᵐ p ∂μ.prod ν, ‖G τ p‖ ≤ M p := by
    filter_upwards [hs, hsmall, hL.eventually (eventually_ge_atTop 6),
      hx.eventually (gt_mem_nhds zero_lt_one), eventually_mem_nhdsWithin] with τ hs' hu' hlog hX hτ
    have hz : ∀ᵐ z ∂ν, 0 < z := ae_restrict_mem measurableSet_Ioi
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hz] with p hp
    exact profile_ray_term_bound hf.1 hd hτ hu' hlog hp hs'.1.2 hs'.2 hX.le p.1
  have hlim : ∀ᵐ p ∂μ.prod ν, Tendsto (fun τ => G τ p) (𝓝[>] (0 : ℝ))
      (𝓝 (rayAttenuation k f p.1 * H p.2)) := by
    have hz : ∀ᵐ z ∂ν, 0 < z ∧ z ≠ 1 - b ∧ z ≠ c :=
      (ae_restrict_mem measurableSet_Ioi).and ((ae_restrict_of_ae (volume.ae_ne (1 - b))).and
        (ae_restrict_of_ae (volume.ae_ne c)))
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hz] with p hp
    exact profile_ray_term_limit hf hd hc hg hb hu j hp.1 hp.2.1 hp.2.2 hs p.1
  have h := tendsto_integral_filter_of_dominated_convergence M
    (Eventually.of_forall hm) hbound hi hlim
  have he : (∫ z, H z ∂ν) = c ^ (1 - 9 / 10 : ℝ) / (1 - 9 / 10) :=
    integral_positive_cutoff (radial_cut_bounds k hb hu j).1 (radial_cut_bounds k hb hu j).2
  rw [integral_prod_mul (rayAttenuation k f) H, he] at h
  refine h.congr' ?_
  filter_upwards [hbound, hs.time, hsmall, eventually_mem_nhdsWithin] with τ hτ ht hu' hp
  have hI := hf.1.loss_integrable ht.2.ne (parallelPoint b j τ (t τ) (v τ)) (v τ)
  rw [integral_prod_symm _ (hi.mono' (hm τ) hτ)]
  exact (frequency_polar k f hd hp hu' b j t v hI).symm

end BoltzmannBlowup
