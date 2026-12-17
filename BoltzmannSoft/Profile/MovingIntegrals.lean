module

public import BoltzmannSoft.Profile.MovingRay
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Integrating the moving profile in arbitrary finite dimension

For §2.5, `eq:profile` (2.10) and Remark 4 use a single argument retaining the
relative velocity. The time, position and observing velocity may
vary arbitrarily with the scale τ. The hypothesis on F is a
pointwise radial limit away from the two exceptional radii.
The power p must match the Jacobian and the relative speed.

Main declarations `exterior_frequency_limit` and `frequency_limit`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology

namespace BoltzmannSoft.RadialScale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [Nontrivial E] [(volume : Measure E).IsAddHaarMeasure]

/-- The exterior has a uniform asymptotic with the usual surface area.
All hypotheses about the sampled gas concern only individual velocities
at each scale. -/
theorem exterior_frequency_limit {n : ℕ} (hn : Module.finrank ℝ E - 1 = n)
    {p γ d c u : ℝ} (he : p = ((n + 1 : ℕ) : ℝ) + γ)
    (hp : 0 ≤ p) (hγ : -3 < γ) (hγ' : γ ≤ 0) (hd : 0 < d)
    (hc : 0 < c) (hc' : c < 1)
    {t : ℝ → ℝ} {X v : ℝ → E} (hs : AdmissibleSamples t v)
    (hx : Tendsto X (𝓝[>] (0 : ℝ)) (𝓝 0))
    (F : ℝ → E → ℝ) (hm : ∀ τ, Measurable (F τ))
    (hf : ∀ τ w, |F τ w| ≤ 2 * d * (profile p w * Real.exp (-‖X τ + (1 - t τ) • w‖ ^ 2)))
    (hi : ∀ᶠ τ in 𝓝[>] (0 : ℝ), Integrable (fun w : E => ‖v τ - w‖ ^ γ * F τ w))
    (hl : ∀ z, 0 < z → z ≠ u → z ≠ c → ∀ ω : Ray E,
      Tendsto (fun τ => F τ (velocity z ω.val τ) / (d * profile p (velocity z ω.val τ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (if z < c then 1 else 0))) :
    Tendsto (fun τ => (∫ w in {w : E | 2 < ‖w‖}, ‖v τ - w‖ ^ γ * F τ w) / scale d τ)
      (𝓝[>] (0 : ℝ)) (𝓝 ((volume : Measure E).toSphere.real univ *
        (c ^ (1 - 9 / 10 : ℝ) / (1 - 9 / 10)))) := by
  let G := fun τ => movingRay p γ d (F τ) (v τ) τ
  have hsmall : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  have hL : Tendsto (fun τ : ℝ => Real.log (τ⁻¹)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hx' := hx.norm
  rw [norm_zero] at hx'
  refine (integral_limit (μ := (volume : Measure E).toSphere) hc hc' G
    (fun τ => moving_ray_measurable p γ d (hm τ) (v τ) τ) ?_ ?_).congr' ?_
  · filter_upwards [hs, hsmall, hL.eventually (eventually_ge_atTop 6),
      hx'.eventually (gt_mem_nhds zero_lt_one), eventually_mem_nhdsWithin] with τ hs' hu hlog hX hτ
    intro z hz ω
    exact moving_ray_bound hp hγ hγ' (hf τ) hd hτ hu hlog hz hs'.1.2 hs'.2 hX.le ω
  · have hz : ∀ᵐ z ∂volume.restrict (Ioi (0 : ℝ)), 0 < z ∧ z ≠ u ∧ z ≠ c :=
      (ae_restrict_mem measurableSet_Ioi).and ((ae_restrict_of_ae (volume.ae_ne u)).and
        (ae_restrict_of_ae (volume.ae_ne c)))
    have hv : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ‖v τ‖ ≤ 1 := by
      filter_upwards [hs] with _ h
      exact h.2
    filter_upwards [hz] with z h
    exact fun ω => moving_ray_limit hv h.1 ω (hl z h.1 h.2.1 h.2.2 ω)
  · filter_upwards [hi, hsmall, eventually_mem_nhdsWithin] with τ hI hu hτ
    exact (frequency_polar hn he hd hτ hu (F τ) (v τ) hI).symm

omit [Nontrivial E] in
/-- Uniform bound for the frequency on the inner ball, using only
a bound on F and local integrability of the singularity. -/
theorem interior_frequency_bound {γ d : ℝ}
    (hi : IntegrableOn (fun u : E => ‖u‖ ^ γ) (Metric.ball 0 4))
    (hd : 0 < d) {F : E → ℝ} (hf : ∀ w, |F w| ≤ 2 * d) {v : E} (hv : ‖v‖ ≤ 1) :
    ‖∫ w in {w : E | 2 < ‖w‖}ᶜ, ‖v - w‖ ^ γ * F w‖ ≤
      2 * d * ∫ u in Metric.ball (0 : E) 4, ‖u‖ ^ γ := by
  let G := (Metric.ball (0 : E) 4).indicator (fun u : E => ‖u‖ ^ γ)
  have hG : Integrable G := hi.integrable_indicator measurableSet_ball
  have hG₀ (u : E) : 0 ≤ G u :=
    indicator_nonneg (fun w _ => Real.rpow_nonneg (norm_nonneg w) γ) u
  have hJ := (hG.comp_sub_left v).const_mul (2 * d)
  refine (norm_integral_le_of_norm_le hJ.integrableOn ?_).trans ?_
  · filter_upwards [ae_restrict_mem
      (measurableSet_lt (measurable_const (a := (2 : ℝ))) (measurable_norm (α := E))).compl]
      with w hw
    have hw' : ‖w‖ ≤ 2 := not_lt.mp hw
    have hm : v - w ∈ Metric.ball (0 : E) 4 := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith only [hv, hw', norm_sub_le v w]
    have hnonneg := Real.rpow_nonneg (norm_nonneg (v - w)) γ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnonneg,
      show G (v - w) = ‖v - w‖ ^ γ from indicator_of_mem hm _, mul_comm]
    exact mul_le_mul_of_nonneg_right (hf w) hnonneg
  · refine (setIntegral_le_integral hJ
      (ae_of_all _ fun w => mul_nonneg (by positivity) (hG₀ _))).trans_eq ?_
    rw [integral_const_mul, integral_sub_left_eq_self, integral_indicator measurableSet_ball]

omit [Nontrivial E] in
/-- When the exterior converges on the logarithmic scale, the full
frequency has the same limit. -/
theorem frequency_limit {γ d L : ℝ}
    (hlocal : IntegrableOn (fun u : E => ‖u‖ ^ γ) (Metric.ball 0 4)) (hd : 0 < d)
    (F : ℝ → E → ℝ) (v : ℝ → E) (hv : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ‖v τ‖ ≤ 1)
    (hf : ∀ τ w, |F τ w| ≤ 2 * d)
    (hi : ∀ᶠ τ in 𝓝[>] (0 : ℝ), Integrable (fun w : E => ‖v τ - w‖ ^ γ * F τ w))
    (he : Tendsto (fun τ => (∫ w in {w : E | 2 < ‖w‖}, ‖v τ - w‖ ^ γ * F τ w) / scale d τ)
      (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    Tendsto (fun τ => (∫ w : E, ‖v τ - w‖ ^ γ * F τ w) / scale d τ)
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  have htop := scale_atTop hd
  have hzero : Tendsto (fun τ => (∫ w in {w : E | 2 < ‖w‖}ᶜ, ‖v τ - w‖ ^ γ * F τ w) / scale d τ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        (htop.const_div_atTop (2 * d * ∫ u in Metric.ball (0 : E) 4, ‖u‖ ^ γ)))
    filter_upwards [hv, htop.eventually (eventually_gt_atTop 0)] with τ hτ hp
    rw [norm_div, Real.norm_of_nonneg hp.le]
    exact div_le_div_of_nonneg_right (interior_frequency_bound hlocal hd (hf τ) hτ) hp.le
  have h := he.add hzero
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hi] with τ hI
  have hS : MeasurableSet {w : E | 2 < ‖w‖} := measurableSet_lt measurable_const measurable_norm
  rw [← add_div, integral_add_compl hS hI]

end BoltzmannSoft.RadialScale
