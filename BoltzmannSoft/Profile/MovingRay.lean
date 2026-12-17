module

public import BoltzmannSoft.Profile.MovingGeometry
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# The full rescaled integrand in dimensions two and three

In §2.5, `eq:profile` (2.10) and Remark 4, keep the relative speed until the
pointwise limit. Both `correction_limit` and `free_ratio_limit`
work at every positive radial coordinate outside the two exceptional
values. The collision kernel enters the rescaled integrand through
the exponents p and γ.

Main declarations `moving_ray_limit`, `moving_ray_bound` and
`frequency_polar`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology

namespace BoltzmannSoft.RadialScale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Japanese bracket in an arbitrary normed velocity space. -/
def bracket (w : E) : ℝ := Real.sqrt (1 + ‖w‖ ^ 2)

/-- Profile B from (1.2), with p given by the dimension plus γ. -/
def profile (p : ℝ) (w : E) : ℝ :=
  1 / (bracket w ^ p * Real.log (Real.exp 1 + bracket w) ^ (9/10 : ℝ))

omit [NormedSpace ℝ E] in
/-- B is strictly positive even at the origin. -/
theorem profile_pos (p : ℝ) (w : E) : 0 < profile p w := by
  have hb : 0 < bracket w := by unfold bracket; positivity
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hl : 0 < Real.log (Real.exp 1 + bracket w) :=
    Real.log_pos (he.trans (lt_add_of_pos_right _ hb))
  unfold profile
  positivity

/-- Normalisation by the profile makes the nonlinear correction vanish.
F and G are the solution and the free solution on the same sample. -/
theorem correction_limit {p κ C d z : ℝ} (hκ : 0 < κ) (hd : 0 < d) (hz : 0 < z)
    {F G : ℝ → E → ℝ}
    (h : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ w, |F τ w - G τ w| ≤ C * bracket w ^ (-κ) * profile p w)
    (ω : Ray E) :
    Tendsto (fun τ => (F τ (velocity z ω.val τ) - G τ (velocity z ω.val τ)) /
      (d * profile p (velocity z ω.val τ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let w := velocity z ω.val
  have hr : Tendsto (fun τ => bracket (w τ)) (𝓝[>] (0 : ℝ)) atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hz))
    filter_upwards [eventually_mem_nhdsWithin] with τ hτ
    rw [← velocity_norm z ω hτ]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
  have hl := (((tendsto_rpow_neg_atTop hκ).comp hr).const_mul C).div_const d
  rw [mul_zero, zero_div] at hl
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hl)
  filter_upwards [h] with τ hτ
  have hp := mul_pos hd (profile_pos p (w τ))
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, div_le_div_iff₀ hp hd]
  exact (mul_le_mul_of_nonneg_right (hτ (w τ)) hd.le).trans_eq
    (by simp only [Function.comp_apply, w]; ring)

/-- Normalised free datum along a moving characteristic. The hypothesis
expresses the radial width factor in the original velocity coordinate. -/
theorem free_ratio_limit {axis : ℝ → E} (hA : ∀ r, ‖axis r‖ = |r|)
    {p a β b d z : ℝ} (hd : 0 < d) (ha : 0 < a) (hβ : 0 ≤ β)
    (hu : b / a < 1 / (1 + a)) (j : ℕ) (hz : 0 < z)
    (hcross : z ≠ 1 - b) (hcut : z ≠ radialCut a b j)
    {ω : E} (hω : ‖ω‖ = 1) {t : ℝ → ℝ} {v : ℝ → E} (hs : AdmissibleSamples t v)
    {W : E → ℝ} (hW : ∀ w, W w = bracket w ^ a * Real.log (Real.exp 1 + bracket w) ^ β) :
    Tendsto (fun τ =>
      let w := velocity z ω τ
      let x := parallelPoint axis b j τ (t τ) (v τ)
      d * profile p w * Real.exp (-((1 + W w ^ 2) * ‖x - t τ • w + w‖ ^ 2)) /
        (d * profile p w)) (𝓝[>] (0 : ℝ)) (𝓝 (if z < radialCut a b j then 1 else 0)) := by
  refine (moving_gaussian_limit hA ha hβ hu j hz hcross hcut hω hs).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with τ hτ
  change 0 < τ at hτ
  have he (x w : E) (s : ℝ) : x - s • w + w = x + (1 - s) • w := by
    rw [sub_smul, one_smul]
    abel
  have hw : W (velocity z ω τ) = width a β τ z := by
    rw [hW, bracket, velocity, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hτ _), hω, mul_one]
    rfl
  dsimp only
  rw [he, hw, mul_div_cancel_left₀ _ (mul_pos hd (profile_pos p _)).ne']

/-- Relative speed divided by the radius to the power γ, with the
singular inner region removed. -/
def relativeMultiplier (γ : ℝ) (v : E) (τ z : ℝ) (ω : Ray E) : ℝ :=
  if 2 < τ ^ (-z) then (‖v - velocity z ω.val τ‖ / τ ^ (-z)) ^ γ else 0

/-- Complete rescaled integrand at an individual velocity sample v,
where F is the solution evaluated at the sample time and position. -/
def movingRay (p γ d : ℝ) (F : E → ℝ) (v : E) (τ z : ℝ) (ω : Ray E) : ℝ :=
  F (velocity z ω.val τ) / (d * profile p (velocity z ω.val τ)) *
    relativeMultiplier γ v τ z ω * weight p τ z

/-- On the exterior region, ‖v - w‖ ≥ ‖w‖/2 and γ > −3. -/
theorem relative_multiplier_bound {γ : ℝ} (hγ : -3 < γ) (hγ' : γ ≤ 0) {τ z : ℝ} {v : E}
    (hτ : 0 < τ) (hv : ‖v‖ ≤ 1) (ω : Ray E) :
    ‖relativeMultiplier γ v τ z ω‖ ≤ 8 := by
  unfold relativeMultiplier
  split
  · rename_i hr
    have hpos := Real.rpow_pos_of_pos hτ (-z)
    have hhalf : 1/2 ≤ ‖v - velocity z ω.val τ‖ / τ ^ (-z) := by
      rw [le_div_iff₀ hpos]
      have hw := norm_sub_le v (v - velocity z ω.val τ)
      rw [sub_sub_cancel, velocity_norm _ _ hτ] at hw
      linarith only [hw, hr, hv]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hpos.le) _)]
    refine (Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1/2) hhalf hγ').trans ?_
    refine (Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1/2)
      (by norm_num) hγ.le).trans ?_
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1/2), Real.rpow_ofNat]
    norm_num
  · norm_num

/-- The relative speed correction tends to one even for a moving
bounded observer. -/
theorem relative_multiplier_limit (γ : ℝ) {v : ℝ → E}
    (hv : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ‖v τ‖ ≤ 1) {z : ℝ} (hz : 0 < z) (ω : Ray E) :
    Tendsto (fun τ => relativeMultiplier γ (v τ) τ z ω) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hr := tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hz)
  have hs : Tendsto (fun τ => (τ ^ (-z))⁻¹ • v τ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hr.inv_tendsto_atTop)
    filter_upwards [hv, eventually_mem_nhdsWithin] with τ h hτ
    change 0 < τ at hτ
    have hp := (inv_pos.mpr (Real.rpow_pos_of_pos hτ (-z))).le
    rw [norm_smul, Real.norm_of_nonneg hp]
    exact mul_le_of_le_one_right hp h
  have hω : ‖ω.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using ω.property
  have ht := (hs.sub_const ω.val).norm.rpow_const (p := γ)
    (.inl (by rw [zero_sub, norm_neg, hω]; exact one_ne_zero))
  rw [zero_sub, norm_neg, hω, Real.one_rpow] at ht
  refine ht.congr' ?_
  filter_upwards [hr.eventually (eventually_gt_atTop 2), eventually_mem_nhdsWithin] with τ hr' hτ
  change 0 < τ at hτ
  have hp := Real.rpow_pos_of_pos hτ (-z)
  have he : (τ ^ (-z))⁻¹ • v τ - ω.val =
      (τ ^ (-z))⁻¹ • (v τ - velocity z ω.val τ) := by
    rw [velocity, smul_sub, inv_smul_smul₀ hp.ne']
  rw [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), relativeMultiplier,
    ite_eq_left hr', div_eq_inv_mul]

/-- Multiply the limiting normalised profile by the two remaining
factors of the integrand. -/
theorem moving_ray_limit {p γ d c z : ℝ} {F : ℝ → E → ℝ} {v : ℝ → E}
    (hv : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ‖v τ‖ ≤ 1) (hz : 0 < z) (ω : Ray E)
    (h : Tendsto (fun τ => F τ (velocity z ω.val τ) /
      (d * profile p (velocity z ω.val τ))) (𝓝[>] (0 : ℝ)) (𝓝 (if z < c then 1 else 0))) :
    Tendsto (fun τ => movingRay p γ d (F τ) (v τ) τ z ω) (𝓝[>] (0 : ℝ))
      (𝓝 ((Ioo (0 : ℝ) c).indicator (fun a : ℝ => a ^ (-9 / 10 : ℝ)) z)) := by
  have hl := (h.mul (relative_multiplier_limit γ hv hz ω)).mul (weight_limit p hz)
  by_cases hc : z < c
  · rw [indicator_of_mem (show z ∈ Ioo 0 c from ⟨hz, hc⟩)]
    rw [ite_eq_left hc, mul_one, one_mul] at hl
    exact hl
  · rw [indicator_of_notMem (show z ∉ Ioo 0 c from fun hz' => hc hz'.2)]
    rw [ite_eq_right hc, zero_mul, zero_mul] at hl
    exact hl

/-- Bound by the same Gaussian times z^(-q) at every angle. -/
theorem moving_ray_bound {p γ d τ z t : ℝ} (hp : 0 ≤ p) (hγ : -3 < γ) (hγ' : γ ≤ 0)
    {x v : E} {F : E → ℝ}
    (hf : ∀ w, |F w| ≤ 2 * d * (profile p w * Real.exp (-‖x + (1 - t) • w‖ ^ 2)))
    (hd : 0 < d) (hτ : 0 < τ) (hτ' : τ < 1) (hL : 6 ≤ Real.log (τ⁻¹)) (hz : 0 < z)
    (ht : t ≤ 1 - τ / 2) (hv : ‖v‖ ≤ 1) (hx : ‖x‖ ≤ 1) (ω : Ray E) :
    ‖movingRay p γ d F v τ z ω‖ ≤ majorant z := by
  let w := velocity z ω.val τ
  have hr : ‖F w / (d * profile p w)‖ ≤ 2 * (Real.exp 4 * Real.exp (-(z ^ 2))) := by
    have hpos := mul_pos hd (profile_pos p w)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    refine (hf w).trans ?_
    have h := gaussian_bound hτ hL ht hx hz ω
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (profile_pos p w).le)
      (by positivity : 0 ≤ 2 * d)).trans_eq ?_
    unfold w
    ring
  exact mul_weight_le_majorant hp hτ hτ' hz hr (relative_multiplier_bound hγ hγ' hτ hv ω)

variable [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Joint measurability of the radius and direction at a fixed time. -/
theorem moving_ray_measurable (p γ d : ℝ) {F : E → ℝ}
    (hf : Measurable F) (v : E) (τ : ℝ) :
    Measurable (fun y : Ray E × ℝ => movingRay p γ d F v τ y.2 y.1) := by
  let w := fun y : Ray E × ℝ => velocity y.2 y.1.val τ
  have hw : Measurable w := by unfold w velocity; fun_prop
  have hB : Measurable (profile p : E → ℝ) := by unfold profile bracket; fun_prop
  have hr : Measurable (fun y : Ray E × ℝ => relativeMultiplier γ v τ y.2 y.1) := by
    unfold relativeMultiplier velocity
    refine Measurable.ite (measurableSet_lt measurable_const ?_) ?_ measurable_const <;> fun_prop
  have hW : Measurable (fun y : Ray E × ℝ => weight p τ y.2) := by
    unfold weight radialBracket
    fun_prop
  exact (((hf.comp hw).div (measurable_const.mul (hB.comp hw))).mul hr).mul hW

variable [Nontrivial E] [(volume : Measure E).IsAddHaarMeasure]

/-- Exact change of variables for the normalised exterior frequency,
with arbitrary measurable sample F and observing velocity v. -/
theorem frequency_polar {n : ℕ} (hn : Module.finrank ℝ E - 1 = n) {p γ d τ : ℝ}
    (hp : p = ((n + 1 : ℕ) : ℝ) + γ)
    (hd : 0 < d) (hτ : 0 < τ) (hτ' : τ < 1) (F : E → ℝ) (v : E)
    (hi : Integrable (fun w : E => ‖v - w‖ ^ γ * F w)) :
    (∫ w in {w : E | 2 < ‖w‖}, ‖v - w‖ ^ γ * F w) / scale d τ =
      ∫ z in Ioi (0 : ℝ), ∫ ω : Ray E, movingRay p γ d F v τ z ω
        ∂(volume : Measure E).toSphere := by
  have hL : 0 < Real.log (τ⁻¹) := by
    rw [Real.log_inv]
    exact neg_pos.mpr (Real.log_neg hτ hτ')
  let H := fun w : E => ‖v - w‖ ^ γ * F w
  let S := {w : E | 2 < ‖w‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_norm
  have hsub : S ⊆ {w : E | 1 < ‖w‖} := by
    intro w hw
    change 2 < ‖w‖ at hw
    change 1 < ‖w‖
    linarith only [hw]
  have hset : (∫ w in S, H w) = ∫ w in {w : E | 1 < ‖w‖}, S.indicator H w := by
    rw [setIntegral_indicator hS, inter_eq_self_of_subset_right hsub]
  rw [hset, exterior_velocity_integral hn (hi.indicator hS) hτ hτ', ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have hr := Real.rpow_pos_of_pos hτ (-z)
  have hU : 0 < radialBracket τ z := by unfold radialBracket; positivity
  have hH := Real.log_pos (show 1 < Real.exp 1 + radialBracket τ z from
    (Real.one_lt_exp_iff.mpr zero_lt_one).trans (lt_add_of_pos_right _ hU))
  have hradius : ‖velocity z ω.val τ‖ = τ ^ (-z) := by
    have hω : ‖ω.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using ω.property
    rw [velocity, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hω, mul_one]
  by_cases h2 : 2 < τ ^ (-z)
  · have hmem : velocity z ω.val τ ∈ S := by
      change 2 < ‖velocity z ω.val τ‖
      rwa [hradius]
    simp only [indicator_of_mem hmem]
    have hbr : bracket (velocity z ω.val τ) = radialBracket τ z := by
      rw [bracket, hradius]
      rfl
    unfold scale movingRay relativeMultiplier profile
    rw [hbr, ite_eq_left h2]
    exact ray_weight_algebra n hp hr hU hL hH hd (norm_nonneg _)
  · have hnot : velocity z ω.val τ ∉ S := by
      change ¬2 < ‖velocity z ω.val τ‖
      rwa [hradius]
    simp only [indicator_of_notMem hnot, movingRay, relativeMultiplier, ite_eq_right h2,
      mul_zero, zero_mul, zero_div]

end BoltzmannSoft.RadialScale
