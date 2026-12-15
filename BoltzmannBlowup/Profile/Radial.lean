module

public import BoltzmannBlowup.Profile.GaussianCutoff
public import BoltzmannBlowup.Profile.Cutoff
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Radial and angular limits for (2.9)

On the middle radial region 1 < r < τ⁻² use r = τ^(−z).
The weight tends to z^(−q) and is bounded by it at every scale.
We apply dominated convergence on the sphere and then in z.
The free gas is an unconditional test of the profile. The nonlinear
case requires the limit of the normalised solution along each ray.
`Profile.Rescaling` completes the nonlinear argument using the radial
substitution in `Profile.Window` and the tails in `Profile.Truncation`.

§2.7, `eq:profile` (2.9). Main declarations `rescaled_integrand_bound`,
`rescaled_profile_limit` and `free_rescaled_profile_limit`.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory

namespace BoltzmannBlowup

/-- Radial bracket U = √(1+r²) at r = τ^(−z). -/
def rescaledBracket (τ z : ℝ) : ℝ := Real.sqrt (1 + (τ ^ (-z)) ^ 2)

/-- Weight of the rescaled frequency integral after removing ε B(U)
from the gas. -/
def rescaledWeight (k : Kernel) (τ z : ℝ) : ℝ :=
  (τ ^ (-z) / rescaledBracket τ z) ^ degree k *
    (Real.log (τ⁻¹) / Real.log (Real.exp 1 + rescaledBracket τ z)) ^ (9 / 10 : ℝ)

private theorem bracket_radial_bounds {τ z : ℝ} (ht : 0 < τ) :
    τ ^ (-z) ≤ rescaledBracket τ z ∧ rescaledBracket τ z ≤ 1 + τ ^ (-z) := by
  have hp := Real.rpow_pos_of_pos ht (-z)
  unfold rescaledBracket
  exact ⟨Real.le_sqrt_of_sq_le (by linarith),
    Real.sqrt_le_iff.mpr ⟨by positivity, by linarith only [hp]⟩⟩

private theorem log_scale {τ z : ℝ} (ht : 0 < τ) :
    Real.log (τ ^ (-z)) = z * Real.log (τ⁻¹) := by
  rw [Real.log_rpow ht, Real.log_inv]
  ring

/-- Sharp majorant for the radial density in (2.9). -/
theorem rescaled_weight_bound (k : Kernel) {τ z : ℝ} (ht : 0 < τ)
    (ht' : τ < 1) (hz : 0 < z) :
    0 ≤ rescaledWeight k τ z ∧ rescaledWeight k τ z ≤ z ^ (-9 / 10 : ℝ) := by
  have hr := Real.rpow_pos_of_pos ht (-z)
  have hru := (bracket_radial_bounds (z := z) ht).1
  have hU := hr.trans_le hru
  have hL : 0 < Real.log (τ⁻¹) := by
    rw [Real.log_inv]
    exact neg_pos.mpr (Real.log_neg ht ht')
  have hlog : z * Real.log (τ⁻¹) ≤ Real.log (Real.exp 1 + rescaledBracket τ z) := by
    rw [← log_scale ht]
    exact Real.log_le_log hr (hru.trans (le_add_of_nonneg_left (Real.exp_pos 1).le))
  have hden := (mul_pos hz hL).trans_le hlog
  have hq := div_pos hL hden
  unfold rescaledWeight
  refine ⟨mul_nonneg (Real.rpow_nonneg (div_pos hr hU).le _) (Real.rpow_nonneg hq.le _), ?_⟩
  have hp : 0 ≤ degree k := by unfold degree; linarith only [k.nonneg]
  have h₁ := Real.rpow_le_one (div_pos hr hU).le ((div_le_one hU).mpr hru) hp
  refine (mul_le_of_le_one_left (Real.rpow_nonneg hq.le _) h₁).trans ?_
  rw [show (-9 / 10 : ℝ) = -(9 / 10) by norm_num, Real.rpow_neg_eq_inv_rpow]
  refine Real.rpow_le_rpow hq.le ?_ (by norm_num)
  rw [← one_div z, div_le_div_iff₀ hden hz, one_mul, mul_comm]
  exact hlog

/-- The full radial weight, including the logarithm, converges pointwise. -/
theorem rescaled_weight_limit (k : Kernel) {z : ℝ} (hz : 0 < z) :
    Tendsto (fun τ => rescaledWeight k τ z) (𝓝[>] (0 : ℝ)) (𝓝 (z ^ (-9 / 10 : ℝ))) := by
  let L := fun τ : ℝ => Real.log (τ⁻¹)
  let r := fun τ : ℝ => τ ^ (-z)
  let U := fun τ => rescaledBracket τ z
  let C := Real.exp 1 + 2
  have hC : 0 < C := by unfold C; positivity
  have hr : Tendsto r (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by linarith only [hz] : -z < 0)
  have hL : Tendsto L (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hU : Tendsto (fun τ => U τ / r τ) (𝓝[>] 0) (𝓝 1) := by
    have hb := hr.inv_tendsto_atTop.const_add (1 : ℝ)
    rw [add_zero] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin] with τ ht
      change 0 < τ at ht
      exact (one_le_div (Real.rpow_pos_of_pos ht (-z))).mpr (bracket_radial_bounds ht).1
    filter_upwards [eventually_mem_nhdsWithin] with τ ht
    change 0 < τ at ht
    have hp : 0 < r τ := Real.rpow_pos_of_pos ht _
    change U τ / r τ ≤ 1 + (r τ)⁻¹
    rw [div_le_iff₀ hp, add_mul, one_mul, inv_mul_cancel₀ hp.ne', add_comm (r τ)]
    exact (bracket_radial_bounds ht).2
  have hlog : Tendsto (fun τ => Real.log (Real.exp 1 + U τ) / L τ) (𝓝[>] 0) (𝓝 z) := by
    have hb := (hL.const_div_atTop (Real.log C)).const_add z
    rw [add_zero] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
    · filter_upwards [hL.eventually (eventually_gt_atTop 0), eventually_mem_nhdsWithin]
        with τ hp ht
      change 0 < τ at ht
      rw [le_div_iff₀ hp]
      change z * Real.log (τ⁻¹) ≤ _
      rw [← log_scale ht]
      exact Real.log_le_log (Real.rpow_pos_of_pos ht (-z))
        ((bracket_radial_bounds ht).1.trans (le_add_of_nonneg_left (Real.exp_pos _).le))
    filter_upwards [hL.eventually (eventually_gt_atTop 0), hr.eventually (eventually_ge_atTop 1),
      eventually_mem_nhdsWithin] with τ hp hτ ht
    change 0 < τ at ht
    have hr' : 0 < r τ := zero_lt_one.trans_le hτ
    have hU' : U τ ≤ 1 + r τ := (bracket_radial_bounds ht).2
    have hU₀ : 0 ≤ U τ := Real.sqrt_nonneg _
    have hbound : Real.exp 1 + U τ ≤ C * r τ := by
      unfold C
      linarith only [hU', hτ, mul_le_mul_of_nonneg_left hτ (Real.exp_pos 1).le]
    have hx := Real.log_le_log (add_pos_of_pos_of_nonneg (Real.exp_pos 1) hU₀) hbound
    rw [Real.log_mul hC.ne' hr'.ne', show Real.log (r τ) = z * L τ from log_scale ht] at hx
    change _ ≤ z + Real.log C / L τ
    rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne', add_comm (z * L τ)]
    exact hx
  have h₁ := hU.inv₀ one_ne_zero
  have h₂ := hlog.inv₀ hz.ne'
  simp only [inv_div, inv_one] at h₁
  simp only [inv_div] at h₂
  have h := (h₁.rpow_const (p := degree k) (.inl one_ne_zero)).mul
    (h₂.rpow_const (p := 9 / 10) (.inr (by norm_num)))
  rw [Real.one_rpow, one_mul, ← Real.rpow_neg_eq_inv_rpow,
    show -(9 / 10 : ℝ) = -9 / 10 by norm_num] at h
  exact h

/-- Angular variable with the ordinary surface area measure. -/
abbrev Ray := Metric.sphere (0 : Vel) 1

/-- Directional gas value after removing ε B(U). -/
def normalisedRay (k : Kernel) (f : Gas) (ε b : ℝ) (j : ℕ) (t : ℝ → ℝ)
    (v : ℝ → Vel) (τ z : ℝ) (ω : Ray) : ℝ :=
  f (t τ) (parallelPoint b j τ (t τ) (v τ)) (radialVelocity z ω.val τ) /
    (ε * profile k (radialVelocity z ω.val τ))

/-- Angular integral times the radial density. -/
def rescaledIntegrand (k : Kernel) (f : Gas) (ε b : ℝ) (j : ℕ)
    (t : ℝ → ℝ) (v : ℝ → Vel) (τ z : ℝ) : ℝ :=
  (∫ ω : Ray, normalisedRay k f ε b j t v τ z ω ∂(volume : Measure Vel).toSphere) *
    rescaledWeight k τ z

/-- The cutoff occurs strictly inside the rescaled interval. -/
theorem radial_cut_bounds (k : Kernel) {b : ℝ} (hb : 0 < b) (hu : b < 1 / spatialIndex k)
    (j : ℕ) : 0 < radialCut k b j ∧ radialCut k b j < 1 := by
  have ha : 0 < widthExponent k := by linarith only [(width_range k).1]
  have h₀ : 1 / (1 + widthExponent k) < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [ha]
  unfold radialCut
  split
  · exact ⟨by positivity, h₀⟩
  · exact ⟨div_pos hb ha, (profile_cutoff_gap k hb hu).1.trans h₀⟩

private theorem ray_measurable (k : Kernel) {f : Gas} {ε b τ : ℝ} {j : ℕ}
    {t : ℝ → ℝ} {v : ℝ → Vel}
    (hf : Measurable (f (t τ) (parallelPoint b j τ (t τ) (v τ)))) :
    Measurable (fun p : ℝ × Ray => normalisedRay k f ε b j t v τ p.1 p.2) := by
  have hm : Measurable (fun p : ℝ × Ray => radialVelocity p.1 p.2.val τ) := by
    unfold radialVelocity
    fun_prop
  have hB : Measurable (profile k) := by
    unfold profile bracket
    fun_prop
  exact (hf.comp hm).div (measurable_const.mul (hB.comp hm))

private theorem ray_bound (k : Kernel) {f : Gas} {ε b τ : ℝ} {j : ℕ}
    {t : ℝ → ℝ} {v : ℝ → Vel} (hε : 0 < ε)
    (hf : ∀ w, |f (t τ) (parallelPoint b j τ (t τ) (v τ)) w| ≤ 2 * ε * profile k w)
    (z : ℝ) (ω : Ray) : ‖normalisedRay k f ε b j t v τ z ω‖ ≤ 2 := by
  let w := radialVelocity z ω.val τ
  have hp := mul_pos hε (profile_pos k w)
  unfold normalisedRay
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, div_le_iff₀ hp, ← mul_assoc]
  exact hf w

/-- Domination of the integrated angular profile by the same integrable
power as the limiting expression. -/
theorem rescaled_integrand_bound (k : Kernel) {f : Gas} {ε b τ z : ℝ} {j : ℕ}
    {t : ℝ → ℝ} {v : ℝ → Vel} (hε : 0 < ε) (ht : 0 < τ) (ht' : τ < 1) (hz : 0 < z)
    (hf : ∀ w, |f (t τ) (parallelPoint b j τ (t τ) (v τ)) w| ≤ 2 * ε * profile k w) :
    ‖rescaledIntegrand k f ε b j t v τ z‖ ≤
      (2 * (volume : Measure Vel).toSphere.real univ) * z ^ (-9 / 10 : ℝ) := by
  obtain ⟨h₀, h₁⟩ := rescaled_weight_bound k ht ht' hz
  unfold rescaledIntegrand
  rw [norm_mul, Real.norm_eq_abs (rescaledWeight k τ z), abs_of_nonneg h₀]
  refine mul_le_mul ?_ h₁ h₀ (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
  exact norm_integral_le_of_norm_le_const (ae_of_all _ (ray_bound k hε hf z))

private theorem averaged_ray_limit (k : Kernel) {f : Gas} {ε b z : ℝ} {j : ℕ}
    {t : ℝ → ℝ} {v : ℝ → Vel} {A : Ray → ℝ} (hε : 0 < ε)
    (hm : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      Measurable (f (t τ) (parallelPoint b j τ (t τ) (v τ))))
    (hb : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ w,
      |f (t τ) (parallelPoint b j τ (t τ) (v τ)) w| ≤ 2 * ε * profile k w)
    (hl : ∀ ω, Tendsto (fun τ => normalisedRay k f ε b j t v τ z ω)
      (𝓝[>] (0 : ℝ)) (𝓝 (A ω))) :
    Tendsto (fun τ => ∫ ω : Ray, normalisedRay k f ε b j t v τ z ω
      ∂(volume : Measure Vel).toSphere)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ ω : Ray, A ω ∂(volume : Measure Vel).toSphere)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ : Ray => (2 : ℝ))
    ?_ ?_ (integrable_const _) (ae_of_all _ hl)
  · filter_upwards [hm] with τ hτ
    have h := (ray_measurable k (ε := ε) hτ).comp
      (show Measurable (fun ω : Ray => (z, ω)) by fun_prop)
    exact h.aestronglyMeasurable
  · filter_upwards [hb] with τ hτ
    exact ae_of_all _ (ray_bound k hε hτ z)

/-- Apply both dominated convergence arguments to the rescaled middle
integral. The two exceptional thresholds and z = 1 are null sets. -/
theorem rescaled_profile_limit (k : Kernel) (f : Gas) {ε b : ℝ}
    (hε : 0 < ε) (hb : 0 < b) (hu : b < 1 / spatialIndex k) (j : ℕ)
    {t : ℝ → ℝ} {v : ℝ → Vel} (A : Ray → ℝ)
    (hm : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      Measurable (f (t τ) (parallelPoint b j τ (t τ) (v τ))))
    (hB : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ w,
      |f (t τ) (parallelPoint b j τ (t τ) (v τ)) w| ≤ 2 * ε * profile k w)
    (hl : ∀ z ∈ Ioo (0 : ℝ) 2, z ≠ 1 → z ≠ 1 - b → z ≠ radialCut k b j →
      ∀ ω : Ray, Tendsto (fun τ => normalisedRay k f ε b j t v τ z ω) (𝓝[>] (0 : ℝ))
        (𝓝 (if z < radialCut k b j then A ω else 0))) :
    Tendsto (fun τ => ∫ z in Ioo (0 : ℝ) 2, rescaledIntegrand k f ε b j t v τ z)
      (𝓝[>] (0 : ℝ)) (𝓝 ((∫ ω : Ray, A ω ∂(volume : Measure Vel).toSphere) *
        (radialCut k b j ^ (1 - 9 / 10 : ℝ) / (1 - 9 / 10)))) := by
  obtain ⟨hc, hc'⟩ := radial_cut_bounds k hb hu j
  refine cutoff_tendsto (C := 2 * (volume : Measure Vel).toSphere.real univ) hc
    (hc'.le.trans (by norm_num)) ?_ ?_ ?_
  · filter_upwards [hm] with τ hτ
    have h₁ := (ray_measurable k (ε := ε) hτ).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure Vel).toSphere)
    have h₂ : Measurable (rescaledWeight k τ) := by
      unfold rescaledWeight rescaledBracket
      fun_prop
    exact (h₁.measurable.mul h₂).aestronglyMeasurable
  · have hsmall : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < 1 :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
    filter_upwards [hB, hsmall, eventually_mem_nhdsWithin] with τ hτ hs ht
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun z hz =>
      rescaled_integrand_bound k hε ht hs hz.1 hτ
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae (volume.ae_ne 1),
      ae_restrict_of_ae (volume.ae_ne (1 - b)), ae_restrict_of_ae (volume.ae_ne (radialCut k b j))]
      with z hz hz₁ hx hc₁
    have h := hl z hz hz₁ hx hc₁
    by_cases hzc : z < radialCut k b j
    · simp only [ite_eq_left hzc] at h
      rw [indicator_of_mem (show z ∈ Ioo (0 : ℝ) (radialCut k b j) from ⟨hz.1, hzc⟩)]
      exact (averaged_ray_limit k hε hm hB h).mul (rescaled_weight_limit k hz.1)
    · simp only [ite_eq_right hzc] at h
      have ha := (averaged_ray_limit k (A := fun _ => 0) hε hm hB h).mul
        (rescaled_weight_limit k hz.1)
      rw [indicator_of_notMem (show z ∉ Ioo (0 : ℝ) (radialCut k b j) from fun he => hzc he.2),
        mul_zero]
      rw [integral_zero, zero_mul] at ha
      exact ha

/-- The complete rescaled middle integral for free transport converges
to the predicted power of the radial cutoff times the ordinary sphere
area, uniformly along arbitrary moving samples. -/
theorem free_rescaled_profile_limit (k : Kernel) {ε b : ℝ}
    (hε : 0 < ε) (hb : 0 < b) (hu : b < 1 / spatialIndex k) (j : ℕ)
    {t : ℝ → ℝ} {v : ℝ → Vel}
    (hs : ∀ᶠ τ in 𝓝[>] (0 : ℝ), t τ ∈ Icc (1 - τ) (1 - τ / 2) ∧ ‖v τ‖ ≤ 1) :
    Tendsto (fun τ => ∫ z in Ioo (0 : ℝ) 2, rescaledIntegrand k (free k ε) ε b j t v τ z)
      (𝓝[>] (0 : ℝ)) (𝓝 ((volume : Measure Vel).toSphere.real univ *
        (radialCut k b j ^ (1 - 9 / 10 : ℝ) / (1 - 9 / 10)))) := by
  have harea : (∫ _ω : Ray, (1 : ℝ) ∂(volume : Measure Vel).toSphere) =
      (volume : Measure Vel).toSphere.real univ := by
    rw [integral_const, smul_eq_mul, mul_one]
  rw [← harea]
  refine rescaled_profile_limit k (free k ε) hε hb hu j (fun _ => 1) ?_ ?_ ?_
  · refine Eventually.of_forall fun τ => ?_
    unfold free datum profile width bracket
    fun_prop
  · refine Eventually.of_forall fun τ w => ?_
    unfold free
    rw [abs_of_pos (datum_pos hε k _ _)]
    unfold datum
    have hp := mul_pos hε (profile_pos k w)
    refine (mul_le_of_le_one_right hp.le (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (by positivity)))).trans ?_
    linarith only [hp]
  · intro z hz _ hcross hcut ω
    have hω : ‖ω.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using ω.property
    exact free_ratio_cutoff k hε hb hu j hz.1 hcross hcut hω hs

end BoltzmannBlowup
