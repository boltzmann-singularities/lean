module

public import BoltzmannBlowup.Data.Analytic
public import BoltzmannBlowup.Data.GaussianIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Leading radial densities of the frequency and kinetic energy

Section 1.2, after `eq:datum` (1.2). Along each unit direction, include the
radial Jacobian r² and leave the angular integration aside. The free frequency
at the focus has logarithmic exponent 9/10. Integrating the initial datum
in space raises this exponent to 41/40 in the kinetic energy density.

Main declarations `free_frequency_radial_limit` and `datum_energy_radial_limit`.
-/

@[expose] public section
noncomputable section

open Filter Real Topology MeasureTheory

namespace BoltzmannBlowup

private theorem radial_norm_atTop {ω : Vel} (hω : ‖ω‖ = 1) :
    Tendsto (fun r : ℝ => ‖r • ω‖) atTop atTop := by
  refine tendsto_id.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  change r = ‖r • ω‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hω, mul_one]

private theorem radial_scale_limit (p q : ℝ) {ω : Vel} (hω : ‖ω‖ = 1) :
    Tendsto (fun r : ℝ => r ^ p * log r ^ q *
      (bracket (r • ω) ^ p * log (exp 1 + bracket (r • ω)) ^ q)⁻¹) atTop (𝓝 1) := by
  let w := fun r : ℝ => r • ω
  have hr : Tendsto (fun i => ‖w i‖) atTop atTop := radial_norm_atTop hω
  have hU : Tendsto (fun i => bracket (w i) / ‖w i‖) atTop (𝓝 1) := by
    have hb := hr.inv_tendsto_atTop.const_add (1 : ℝ)
    rw [add_zero] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
    · filter_upwards [hr.eventually (eventually_gt_atTop 0)] with i hi
      exact (one_le_div hi).mpr (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one))
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with i hi
    change bracket (w i) / ‖w i‖ ≤ 1 + ‖w i‖⁻¹
    rw [div_le_iff₀ hi, add_mul, one_mul, inv_mul_cancel₀ hi.ne']
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hi]⟩
  have hE : Tendsto (fun i => (exp 1 + bracket (w i)) / ‖w i‖) atTop (𝓝 1) := by
    simpa only [add_div, zero_add] using (hr.const_div_atTop (exp 1)).add hU
  have hL : Tendsto (fun i => log (exp 1 + bracket (w i)) / log ‖w i‖) atTop (𝓝 1) := by
    have h := ((hE.log one_ne_zero).div_atTop (tendsto_log_atTop.comp hr)).add_const 1
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [hr.eventually (eventually_gt_atTop 1)] with i hi
    have hU' := bracket_pos (w i)
    have hl := log_pos hi
    rw [Function.comp_apply, Real.log_div (by positivity) (zero_lt_one.trans hi).ne', sub_div,
      div_self hl.ne', sub_add_cancel]
  have h := (hU.rpow_const (p := p) (.inl one_ne_zero)).mul
    (hL.rpow_const (p := q) (.inl one_ne_zero))
  rw [Real.one_rpow, Real.one_rpow, mul_one] at h
  have hi := h.inv₀ one_ne_zero
  rw [inv_one] at hi
  refine hi.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr'
  have hr₀ := zero_lt_one.trans hr'
  have hn : ‖w r‖ = r := by
    unfold w
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀, hω, mul_one]
  rw [hn, Real.div_rpow (bracket_pos _).le hr₀.le,
    Real.div_rpow (profile_log_pos _).le (log_pos hr').le, div_mul_div_comm,
    inv_div, div_eq_mul_inv]

/-- For each unit direction the radial integrand of the free collision frequency
at the focus, multiplied by r (log r)^(9/10), tends to the amplitude. -/
theorem free_frequency_radial_limit (k : Kernel) (d : ℝ) (ω : Vel) (hω : ‖ω‖ = 1) :
    Tendsto (fun r : ℝ => r ^ 2 * r ^ k.γ * free k d 1 0 (r • ω) *
      (r * log r ^ (9 / 10 : ℝ))) atTop (𝓝 d) := by
  have h := (radial_scale_limit (degree k) (9 / 10) hω).const_mul d
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hp : r ^ degree k = r ^ 3 * r ^ k.γ := by
    rw [degree, Real.rpow_add hr, Real.rpow_ofNat]
  rw [hp, free_at_one, profile, one_div]
  ring

private theorem radial_width_correction (k : Kernel) {ω : Vel} (hω : ‖ω‖ = 1) :
    Tendsto (fun r : ℝ => (width k (r • ω) ^ 2 / (1 + width k (r • ω) ^ 2)) ^
      (3 / 2 : ℝ)) atTop (𝓝 1) := by
  have hV : Tendsto (fun r : ℝ => bracket (r • ω)) atTop atTop :=
    tendsto_atTop_mono (fun _ => Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one))
      (radial_norm_atTop hω)
  have ha : 0 < widthExponent k := by linarith only [(width_range k).1]
  have hD : Tendsto (fun r : ℝ => width k (r • ω)) atTop atTop := by
    refine tendsto_atTop_mono ?_ ((tendsto_rpow_atTop ha).comp hV)
    intro r
    have hL : 1 ≤ log (exp 1 + bracket (r • ω)) := by
      simpa only [log_exp] using log_le_log (exp_pos 1)
        (le_add_of_nonneg_right (bracket_pos (r • ω)).le)
    unfold width
    exact le_mul_of_one_le_right (Real.rpow_nonneg (bracket_pos (r • ω)).le (widthExponent k))
      (Real.one_le_rpow hL (by norm_num : (0 : ℝ) ≤ 1 / 24))
  have hS : Tendsto (fun r : ℝ => 1 + width k (r • ω) ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
      ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hD)
  have hC : Tendsto (fun r : ℝ => width k (r • ω) ^ 2 / (1 + width k (r • ω) ^ 2))
      atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hS.inv_tendsto_atTop
    rw [sub_zero] at h
    refine h.congr' (Eventually.of_forall fun r => ?_)
    change 1 - (1 + width k (r • ω) ^ 2)⁻¹ = _
    have hs : 0 < 1 + width k (r • ω) ^ 2 := by positivity
    rw [← one_div, eq_div_iff hs.ne', sub_mul, one_mul, div_mul_cancel₀ _ hs.ne',
      add_sub_cancel_left]
  simpa only [Real.one_rpow] using hC.rpow_const (p := 3 / 2) (.inl one_ne_zero)

private theorem radial_energy_eq (k : Kernel) (d : ℝ) (v : Vel) :
    (∫ x, datum k d x v) =
      d * π ^ (3 / 2 : ℝ) * (bracket v ^ 5 * log (exp 1 + bracket v) ^ (41 / 40 : ℝ))⁻¹ *
        (width k v ^ 2 / (1 + width k v ^ 2)) ^ (3 / 2 : ℝ) := by
  have hD := width_pos k v
  have hscale : (π / width k v ^ 2) ^ (3 / 2 : ℝ) =
      π ^ (3 / 2 : ℝ) * width k v ^ (-3 : ℤ) := by
    rw [Real.div_rpow pi_pos.le (sq_nonneg _), ← Real.rpow_ofNat (width k v) 2,
      ← Real.rpow_mul hD.le, show (2 : ℝ) * (3 / 2) = 3 by norm_num, Real.rpow_ofNat,
      div_eq_mul_inv]
    norm_num
  have hπ : π / (1 + width k v ^ 2) =
      π / width k v ^ 2 * (width k v ^ 2 / (1 + width k v ^ 2)) := by
    rw [← mul_div_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hD.ne')]
  have he : profile k v * width k v ^ (-3 : ℤ) =
      (bracket v ^ 5 * log (exp 1 + bracket v) ^ (41 / 40 : ℝ))⁻¹ := by
    have hsplit (L : ℝ) : (bracket v ^ 5 * L)⁻¹ =
        (bracket v ^ 2)⁻¹ * (bracket v ^ 3 * L)⁻¹ := by
      rw [← mul_inv, show bracket v ^ 5 * L = bracket v ^ 2 * (bracket v ^ 3 * L) by ring]
    have hv := pow_ne_zero 2 (bracket_pos v).ne'
    apply mul_left_cancel₀ hv
    rw [← mul_assoc, energy_weight_eq, hsplit, mul_inv_cancel_left₀ hv]
  have hp : 0 ≤ π / width k v ^ 2 := by positivity
  have hw : 0 ≤ width k v ^ 2 / (1 + width k v ^ 2) := by positivity
  rw [datum_spatial_integral, hπ, Real.mul_rpow hp hw, hscale, ← he]
  ring

/-- For each unit direction the radial kinetic energy density of the datum,
multiplied by r (log r)^(41/40), tends to d π^(3/2). The spatial integral
includes both Gaussians in (1.2). -/
theorem datum_energy_radial_limit (k : Kernel) (d : ℝ) (ω : Vel) (hω : ‖ω‖ = 1) :
    Tendsto (fun r : ℝ => r ^ 2 * r ^ 2 * (∫ x, datum k d x (r • ω)) *
      (r * log r ^ (41 / 40 : ℝ))) atTop (𝓝 (d * π ^ (3 / 2 : ℝ))) := by
  have h := ((radial_scale_limit 5 (41 / 40) hω).mul
    (radial_width_correction k hω)).const_mul (d * π ^ (3 / 2 : ℝ))
  rw [mul_one, mul_one] at h
  refine h.congr' (Eventually.of_forall fun r => ?_)
  dsimp only
  rw [Real.rpow_ofNat r 5, Real.rpow_ofNat (bracket (r • ω)) 5, radial_energy_eq]
  ring

end BoltzmannBlowup
