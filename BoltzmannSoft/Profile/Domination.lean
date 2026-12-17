module

public import BoltzmannSoft.Profile.PolarChange
public import BoltzmannSoft.Profile.Cutoff
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Dominated convergence on velocity rays

Section 2.5. The angular variable retains its original surface measure throughout
the rescaling of `eq:profile` (2.10). The decay in the rescaled radius
is independent of the dimension. Thus the last angular integration
contributes exactly the area of the relevant unit sphere.

Main declarations `RadialScale.gaussian_bound` and `RadialScale.integral_limit`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology

namespace BoltzmannSoft.RadialScale

/-- At large rescaled radii the transport Gaussian gives a fixed
integrable majorant on the whole ray. -/
theorem gaussian_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ t z : ℝ} {x : E} (hτ : 0 < τ)
    (hL : 6 ≤ Real.log (τ⁻¹)) (ht : t ≤ 1 - τ / 2) (hx : ‖x‖ ≤ 1)
    (hz : 0 < z) (ω : Ray E) :
    Real.exp (-‖x + (1 - t) • velocity z ω.val τ‖ ^ 2) ≤
      Real.exp 4 * Real.exp (-(z ^ 2)) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  by_cases hz' : z < 2
  · linarith only [sq_nonneg ‖x + (1 - t) • velocity z ω.val τ‖,
      pow_le_pow_left₀ hz.le hz'.le 2]
  have hpow : τ * τ ^ (-z) = Real.exp ((z - 1) * Real.log (τ⁻¹)) := by
    rw [show τ * τ ^ (-z) = τ ^ (1 + -z) by rw [Real.rpow_add hτ, Real.rpow_one],
      Real.rpow_def_of_pos hτ, Real.log_inv]
    congr 1
    ring
  have hmul := mul_le_mul_of_nonneg_left hL (by linarith only [hz'] : 0 ≤ z - 1)
  have hp := Real.add_one_le_exp ((z - 1) * Real.log (τ⁻¹))
  rw [← hpow] at hp
  have htr : 0 ≤ 1 - t := by linarith only [ht, hτ]
  have hy : ‖(1 - t) • velocity z ω.val τ‖ =
      (1 - t) * τ ^ (-z) := by
    rw [norm_smul, Real.norm_of_nonneg htr, velocity_norm z ω hτ]
  have hnorm := norm_add_le (x + (1 - t) • velocity z ω.val τ) (-x)
  rw [add_comm x, add_neg_cancel_right, norm_neg,
    add_comm ((1 - t) • velocity z ω.val τ)] at hnorm
  have hlarge : z ≤ ‖x + (1 - t) • velocity z ω.val τ‖ := by
    linarith only [hτ, hz', hnorm, hx, hp, hmul, hy, mul_le_mul_of_nonneg_right ht
      (Real.rpow_nonneg hτ.le (-z))]
  linarith only [pow_le_pow_left₀ hz.le hlarge 2]

/-- A common integrable majorant in the variable z. -/
def majorant (z : ℝ) : ℝ :=
  (16 * Real.exp 4) * (z ^ (-9 / 10 : ℝ) * Real.exp (-(z ^ 2)))

/-- The Gaussian factor makes the majorant integrable also at infinity. -/
theorem majorant_integrable : IntegrableOn majorant (Ioi (0 : ℝ)) := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_sq zero_lt_one
    (by norm_num : (-1 : ℝ) < -9 / 10)
  unfold majorant
  simpa only [IntegrableOn, neg_mul, one_mul] using
    hi.integrable.const_mul (16 * Real.exp 4)

/-- The decay from the transport factor combines with the power
weight and a bounded relative speed correction. -/
theorem mul_weight_le_majorant {p τ z F R : ℝ} (hp : 0 ≤ p) (hτ : 0 < τ)
    (hτ' : τ < 1) (hz : 0 < z) (hF : ‖F‖ ≤ 2 * (Real.exp 4 * Real.exp (-(z ^ 2))))
    (hR : ‖R‖ ≤ 8) :
    ‖F * R * weight p τ z‖ ≤ majorant z := by
  obtain ⟨hW, hW'⟩ := weight_bound hp hτ hτ' hz
  rw [norm_mul, norm_mul, Real.norm_eq_abs (weight p τ z), abs_of_nonneg hW]
  refine (mul_le_mul (mul_le_mul hF hR (norm_nonneg _) (by positivity))
    hW' hW (by positivity)).trans_eq ?_
  unfold majorant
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

/-- Domination over the whole radial half-line and a pointwise limit
off the threshold yield the exact integrated coefficient, with ordinary
surface measure on the angular variable. -/
theorem integral_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {c : ℝ} (hc : 0 < c) (hc' : c < 1) (G : ℝ → ℝ → Ω → ℝ)
    (hm : ∀ τ, Measurable (fun p : Ω × ℝ => G τ p.2 p.1))
    (hb : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ z : ℝ, 0 < z → ∀ ω : Ω, ‖G τ z ω‖ ≤ majorant z)
    (hl : ∀ᵐ z ∂volume.restrict (Ioi (0 : ℝ)), ∀ ω : Ω,
      Tendsto (fun τ => G τ z ω) (𝓝[>] (0 : ℝ))
        (𝓝 ((Ioo (0 : ℝ) c).indicator (fun y => y ^ (-9 / 10 : ℝ)) z))) :
    Tendsto (fun τ => ∫ z in Ioi (0 : ℝ), ∫ ω, G τ z ω ∂μ) (𝓝[>] (0 : ℝ))
      (𝓝 (μ.real univ * (c ^ (1 - 9 / 10 : ℝ) / (1 - 9 / 10)))) := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  let H := (Ioo (0 : ℝ) c).indicator (fun z => z ^ (-9 / 10 : ℝ))
  let g := fun τ (p : Ω × ℝ) => G τ p.2 p.1
  let M := fun p : Ω × ℝ => majorant p.2
  have hi : Integrable M (μ.prod ν) := by
    have h : Integrable majorant ν := majorant_integrable
    simpa only [M, one_mul] using (integrable_const (μ := μ) (1 : ℝ)).mul_prod h
  have hmeas (τ : ℝ) : AEStronglyMeasurable (g τ) (μ.prod ν) :=
    (hm τ).aestronglyMeasurable
  have hbound : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ᵐ p ∂μ.prod ν, ‖g τ p‖ ≤ M p := by
    filter_upwards [hb] with τ hτ
    have hz : ∀ᵐ z ∂ν, 0 < z := ae_restrict_mem measurableSet_Ioi
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hz] with p hp
    exact hτ p.2 hp p.1
  have hlim : ∀ᵐ p ∂μ.prod ν, Tendsto (fun τ => g τ p) (𝓝[>] (0 : ℝ))
      (𝓝 ((1 : ℝ) * H p.2)) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hl] with p hp
    rw [one_mul]
    exact hp p.1
  have h := tendsto_integral_filter_of_dominated_convergence M
    (Eventually.of_forall hmeas) hbound hi hlim
  have he : (∫ z, H z ∂ν) = c ^ (1 - 9 / 10 : ℝ) / (1 - 9 / 10) :=
    integral_positive_cutoff hc hc'
  rw [integral_prod_mul (fun _ : Ω => (1 : ℝ)) H, he, integral_const, smul_eq_mul, mul_one] at h
  refine h.congr' ?_
  filter_upwards [hbound] with τ hτ
  exact integral_prod_symm _ (hi.mono' (hmeas τ) hτ)

end BoltzmannSoft.RadialScale
