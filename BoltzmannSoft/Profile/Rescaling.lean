module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Scalar rescaling for the velocity integral

Section 2.5. The radial substitution r = τ^(−z) in `eq:profile` (2.10) yields the
same weight in dimensions two and three. Its limit and majorant depend
only on p > 0. The width estimates allow any a > 0 and β ≥ 0, in
particular β = 1/24 and β = 1/16.

Main declarations `RadialScale.weight_limit`, `RadialScale.width_ratio_limit`,
`RadialScale.width_comparable` and `RadialScale.central_gaussian_limit`.

Adapted from the focusing branch of boltzmann-singularities/lean.
-/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace BoltzmannSoft.RadialScale

/-- The positive scale multiplying the coefficient in (2.10). -/
def scale (C τ : ℝ) : ℝ :=
  C * Real.log (τ⁻¹) ^ (1 - 9 / 10 : ℝ)

/-- Logarithmic growth for every positive coefficient, however small. -/
theorem scale_atTop {C : ℝ} (hC : 0 < C) :
    Tendsto (scale C) (𝓝[>] (0 : ℝ)) atTop := by
  have h : Tendsto (fun τ : ℝ => Real.log (τ⁻¹)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  exact ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 - 9 / 10)).comp h).const_mul_atTop hC

/-- The time remaining until the focus tends to zero through positive values. -/
theorem tendsto_remaining_time :
    Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [sub_self] using
      (show Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝 (1 - 1)) from
        tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds))
  · filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact sub_pos.mpr ht

/-- Radial bracket U = √(1+r²) at r = τ^(−z). -/
def radialBracket (τ z : ℝ) : ℝ := Real.sqrt (1 + (τ ^ (-z)) ^ 2)

/-- Weight of the rescaled frequency integral after removing ε B(U)
from the gas. -/
def weight (p : ℝ) (τ z : ℝ) : ℝ :=
  (τ ^ (-z) / radialBracket τ z) ^ p *
    (Real.log (τ⁻¹) / Real.log (Real.exp 1 + radialBracket τ z)) ^ (9 / 10 : ℝ)

private theorem bracket_radial_bounds {τ z : ℝ} (ht : 0 < τ) :
    τ ^ (-z) ≤ radialBracket τ z ∧ radialBracket τ z ≤ 1 + τ ^ (-z) := by
  have hp := Real.rpow_pos_of_pos ht (-z)
  unfold radialBracket
  exact ⟨Real.le_sqrt_of_sq_le (by linarith),
    Real.sqrt_le_iff.mpr ⟨by positivity, by linarith only [hp]⟩⟩

private theorem log_scale {τ z : ℝ} (ht : 0 < τ) :
    Real.log (τ ^ (-z)) = z * Real.log (τ⁻¹) := by
  rw [Real.log_rpow ht, Real.log_inv]
  ring

/-- Sharp majorant for the radial density in (2.10). -/
theorem weight_bound {p : ℝ} (hp : 0 ≤ p) {τ z : ℝ} (ht : 0 < τ)
    (ht' : τ < 1) (hz : 0 < z) :
    0 ≤ weight p τ z ∧ weight p τ z ≤ z ^ (-9 / 10 : ℝ) := by
  have hr := Real.rpow_pos_of_pos ht (-z)
  have hru := (bracket_radial_bounds (z := z) ht).1
  have hU := hr.trans_le hru
  have hL : 0 < Real.log (τ⁻¹) := by
    rw [Real.log_inv]
    exact neg_pos.mpr (Real.log_neg ht ht')
  have hlog : z * Real.log (τ⁻¹) ≤ Real.log (Real.exp 1 + radialBracket τ z) := by
    rw [← log_scale ht]
    exact Real.log_le_log hr (hru.trans (le_add_of_nonneg_left (Real.exp_pos 1).le))
  have hden := (mul_pos hz hL).trans_le hlog
  have hq := div_pos hL hden
  unfold weight
  refine ⟨mul_nonneg (Real.rpow_nonneg (div_pos hr hU).le _) (Real.rpow_nonneg hq.le _), ?_⟩
  have h₁ := Real.rpow_le_one (div_pos hr hU).le ((div_le_one hU).mpr hru) hp
  refine (mul_le_of_le_one_left (Real.rpow_nonneg hq.le _) h₁).trans ?_
  rw [show (-9 / 10 : ℝ) = -(9 / 10) by norm_num, Real.rpow_neg_eq_inv_rpow]
  refine Real.rpow_le_rpow hq.le ?_ (by norm_num)
  rw [← one_div z, div_le_div_iff₀ hden hz, one_mul, mul_comm]
  exact hlog

/-- The radial bracket and logarithm are asymptotic to r and zΛ,
respectively. Both equivalences also determine the width asymptotic. -/
theorem bracket_log_limits {z : ℝ} (hz : 0 < z) :
    Tendsto (fun τ : ℝ => radialBracket τ z / τ ^ (-z)) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun τ : ℝ => Real.log (Real.exp 1 + radialBracket τ z) / Real.log (τ⁻¹))
      (𝓝[>] 0) (𝓝 z) := by
  let L := fun τ : ℝ => Real.log (τ⁻¹)
  let r := fun τ : ℝ => τ ^ (-z)
  let U := fun τ => RadialScale.radialBracket τ z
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
  exact ⟨hU, hlog⟩

/-- The full radial weight, including the logarithm, converges pointwise. -/
theorem weight_limit (p : ℝ) {z : ℝ} (hz : 0 < z) :
    Tendsto (fun τ => weight p τ z) (𝓝[>] (0 : ℝ)) (𝓝 (z ^ (-9 / 10 : ℝ))) := by
  obtain ⟨hU, hlog⟩ := bracket_log_limits hz
  have h₁ := hU.inv₀ one_ne_zero
  have h₂ := hlog.inv₀ hz.ne'
  simp only [inv_div, inv_one] at h₁
  simp only [inv_div] at h₂
  have h := (h₁.rpow_const (p := p) (.inl one_ne_zero)).mul
    (h₂.rpow_const (p := 9 / 10) (.inr (by norm_num)))
  rw [Real.one_rpow, one_mul, ← Real.rpow_neg_eq_inv_rpow,
    show -(9 / 10 : ℝ) = -9 / 10 by norm_num] at h
  exact h

/-- Width D at the rescaled velocity radius. -/
def width (a β τ z : ℝ) : ℝ :=
  radialBracket τ z ^ a * Real.log (Real.exp 1 + radialBracket τ z) ^ β

/-- Exact form of D(U) ≍_z τ^(−az) Λ^β in the proof of (2.10). -/
theorem width_ratio_limit (a β : ℝ) {z : ℝ} (hz : 0 < z) :
    Tendsto (fun τ : ℝ => width a β τ z /
      (τ ^ (-(a * z)) * Real.log (τ⁻¹) ^ β)) (𝓝[>] 0) (𝓝 (z ^ β)) := by
  obtain ⟨hU, hlog⟩ := bracket_log_limits hz
  have h := (hU.rpow_const (p := a) (.inl one_ne_zero)).mul
    (hlog.rpow_const (p := β) (.inl hz.ne'))
  rw [Real.one_rpow, one_mul] at h
  refine h.congr' ?_
  have hu : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [hu, eventually_mem_nhdsWithin] with τ hu' hτ
  change 0 < τ at hτ
  have hL : 0 ≤ Real.log (τ⁻¹) := by
    rw [Real.log_inv]
    exact (neg_pos.mpr (Real.log_neg hτ hu')).le
  have hU₀ : 0 ≤ radialBracket τ z := Real.sqrt_nonneg _
  have hL₀ : 0 ≤ Real.log (Real.exp 1 + radialBracket τ z) :=
    Real.log_nonneg ((Real.one_lt_exp_iff.mpr zero_lt_one).le.trans (le_add_of_nonneg_right hU₀))
  rw [Real.div_rpow hU₀ (Real.rpow_nonneg hτ.le _), Real.div_rpow hL₀ hL,
    ← Real.rpow_mul hτ.le, neg_mul, mul_comm z a, div_mul_div_comm]
  rfl

/-- For fixed z the width is bounded above and below by positive
multiples of the displayed radius and logarithm powers. -/
theorem width_comparable (a β : ℝ) {z : ℝ} (hz : 0 < z) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      z ^ β / 2 * (τ ^ (-(a * z)) * Real.log (τ⁻¹) ^ β) ≤ width a β τ z ∧
        width a β τ z ≤ (2 * z ^ β) * (τ ^ (-(a * z)) * Real.log (τ⁻¹) ^ β) := by
  have h := width_ratio_limit a β hz
  have hz' := Real.rpow_pos_of_pos hz β
  have hu : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [hu, eventually_mem_nhdsWithin,
    h.eventually (lt_mem_nhds (show z ^ β / 2 < z ^ β by linarith only [hz'])),
    h.eventually (gt_mem_nhds (show z ^ β < 2 * z ^ β by linarith only [hz']))]
      with τ hu' hτ hlo hhi
  change 0 < τ at hτ
  have hL : 0 < Real.log (τ⁻¹) := by
    rw [Real.log_inv]
    exact neg_pos.mpr (Real.log_neg hτ hu')
  have hp := mul_pos (Real.rpow_pos_of_pos hτ (-(a * z))) (Real.rpow_pos_of_pos hL β)
  exact ⟨(le_div_iff₀ hp).mp hlo.le, (div_le_iff₀ hp).mp hhi.le⟩

/-- The rescaled width is always at least one. -/
theorem one_le_width {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β) (τ z : ℝ) :
    1 ≤ width a β τ z := by
  have hU : 1 ≤ radialBracket τ z := Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg (τ ^ (-z))])
  have hL : 1 ≤ Real.log (Real.exp 1 + radialBracket τ z) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (le_add_of_nonneg_right (zero_le_one.trans hU))
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hU ha) (Real.one_le_rpow hL hβ)

private theorem focus_power_zero {d : ℝ} (hd : 0 < d) :
    Tendsto (fun τ : ℝ => τ ^ d) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun τ : ℝ => τ ^ d) := Real.continuous_rpow_const hd.le
  simpa only [Real.zero_rpow hd.ne'] using
    (hc.continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0)).tendsto

private theorem radial_bracket {z τ : ℝ} (ht : 0 < τ) (hr : 1 ≤ τ ^ (-z)) :
    τ ^ (-z) ≤ radialBracket τ z ∧ radialBracket τ z ≤ 2 * τ ^ (-z) := by
  obtain ⟨h₁,h₂⟩ := bracket_radial_bounds (z := z) ht
  exact ⟨h₁, h₂.trans (by linarith only [hr])⟩

/-- On the inner side of the cutoff the small positive power margin
beats the entire logarithmic multiplier in D. -/
theorem width_mul_tendsto_zero {a β : ℝ} (ha : 0 < a)
    {z d : ℝ} (hz : 0 < z) (hd : z * a < d) :
    Tendsto (fun τ : ℝ => width a β τ z * τ ^ d) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨p, hp, hp'⟩ := exists_between ((lt_div_iff₀ hz).mpr
    (show a * z < d by rwa [mul_comm]))
  have hsmall : 0 < -z * p + d := by
    have h := (lt_div_iff₀ hz).mp hp'
    linarith only [h]
  let X := fun τ => Real.exp 1 + radialBracket τ z
  let C := Real.exp 1 + 2
  have hC : 0 < C := by unfold C; positivity
  have hr := tendsto_rpow_neg_nhdsGT_zero (by linarith only [hz] : -z < 0)
  have hX : Tendsto X (𝓝[>] (0 : ℝ)) atTop := by
    refine tendsto_atTop_mono' _ ?_ hr
    filter_upwards [hr.eventually (eventually_ge_atTop 1), eventually_mem_nhdsWithin]
      with τ hτ ht
    exact (radial_bracket (z := z) ht hτ).1.trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  have hlog := hX.eventually ((isLittleO_log_rpow_rpow_atTop β
    (sub_pos.mpr hp)).bound zero_lt_one)
  have hlim := (focus_power_zero hsmall).const_mul (C ^ p)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin] with τ ht
    change 0 < τ at ht
    have hbr : 0 ≤ radialBracket τ z := Real.sqrt_nonneg _
    have hln : 0 ≤ Real.log (X τ) := Real.log_nonneg
      (le_add_of_le_of_nonneg (Real.one_lt_exp_iff.mpr zero_lt_one).le hbr)
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hbr _) (Real.rpow_nonneg hln _))
      (Real.rpow_nonneg ht.le _)
  filter_upwards [hlog, hr.eventually (eventually_ge_atTop 1), eventually_mem_nhdsWithin]
    with τ hl hτ ht
  change 0 < τ at ht
  have hbr : 0 ≤ radialBracket τ z := Real.sqrt_nonneg _
  have hx : 0 < X τ := add_pos_of_pos_of_nonneg (Real.exp_pos _) hbr
  have hx' : X τ ≤ C * τ ^ (-z) := by
    unfold X C
    linarith only [(radial_bracket (z := z) ht hτ).2,
      mul_le_mul_of_nonneg_left hτ (Real.exp_pos 1).le]
  have hln : Real.log (X τ) ^ β ≤ X τ ^ (p - a) := by
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hx.le (p - a))] at hl
    exact (le_abs_self _).trans hl
  have hbd : width a β τ z ≤ X τ ^ p := by
    have hpw := Real.rpow_le_rpow hbr (le_add_of_nonneg_left (Real.exp_pos 1).le) ha.le
    have hsq := mul_le_mul_of_nonneg_left hln (Real.rpow_nonneg hbr (a))
    refine hsq.trans ((mul_le_mul_of_nonneg_right hpw (Real.rpow_nonneg hx.le _)).trans ?_)
    apply le_of_eq
    rw [← Real.rpow_add hx, show a + (p - a) = p by ring]
  refine (mul_le_mul_of_nonneg_right (hbd.trans (Real.rpow_le_rpow hx.le hx' (ha.trans hp).le))
    (Real.rpow_nonneg ht.le d)).trans ?_
  apply le_of_eq
  rw [Real.mul_rpow hC.le (Real.rpow_nonneg ht.le (-z)), ← Real.rpow_mul ht.le,
    mul_assoc, ← Real.rpow_add ht]

/-- Beyond the threshold the power alone forces the Gaussian to vanish. -/
theorem width_mul_tendsto_atTop {a β : ℝ} (ha : 0 < a) (hβ : 0 ≤ β)
    {z d : ℝ} (hz : 0 < z) (hd : d < z * a) :
    Tendsto (fun τ : ℝ => width a β τ z * τ ^ d) (𝓝[>] 0) atTop := by
  have hneg : -z * a + d < 0 := by linarith only [hd]
  refine tendsto_atTop_mono' _ ?_ (tendsto_rpow_neg_nhdsGT_zero hneg)
  have hr := tendsto_rpow_neg_nhdsGT_zero (by linarith only [hz] : -z < 0)
  filter_upwards [hr.eventually (eventually_ge_atTop 1), eventually_mem_nhdsWithin]
    with τ hτ ht
  change 0 < τ at ht
  have hbr : 0 ≤ radialBracket τ z := Real.sqrt_nonneg _
  have hln : 1 ≤ Real.log (Real.exp 1 + radialBracket τ z) := by
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right hbr)
  rw [Real.rpow_add ht, Real.rpow_mul ht.le]
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow (Real.rpow_nonneg ht.le _) (radial_bracket (z := z) ht hτ).1 ha.le).trans
      (le_mul_of_one_le_right (Real.rpow_nonneg hbr _)
        (Real.one_le_rpow hln hβ)))
    (Real.rpow_nonneg ht.le _)

/-- A vanishing product of width and displacement gives Gaussian limit one. -/
theorem gaussian_small {W Y : ℝ → ℝ} (hw : ∀ τ, 1 ≤ W τ)
    (hlim : Tendsto (fun τ => W τ * Y τ) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun τ => Real.exp (-((1 + W τ ^ 2) * Y τ ^ 2)))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hb := (hlim.pow 2).const_mul (2 : ℝ)
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hb
  have hl : Tendsto (fun τ => (1 + W τ ^ 2) * Y τ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun τ => mul_nonneg (by positivity) (sq_nonneg _))
      (Eventually.of_forall fun τ => ?_)
    have hs := pow_le_pow_left₀ zero_le_one (hw τ) 2
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hs]) (sq_nonneg _)
  have he := (Real.continuous_exp.tendsto _).comp hl.neg
  rw [neg_zero, Real.exp_zero] at he
  exact he

/-- A diverging product of width and displacement gives Gaussian limit zero. -/
theorem gaussian_large {W Y : ℝ → ℝ}
    (hlim : Tendsto (fun τ => W τ * Y τ) (𝓝[>] (0 : ℝ)) atTop) :
    Tendsto (fun τ => Real.exp (-((1 + W τ ^ 2) * Y τ ^ 2)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hl : Tendsto (fun τ => (1 + W τ ^ 2) * Y τ ^ 2) (𝓝[>] (0 : ℝ)) atTop := by
    have hb : Tendsto (fun τ => (W τ * Y τ) ^ 2) (𝓝[>] (0 : ℝ)) atTop :=
      (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hlim
    refine tendsto_atTop_mono' _ (Eventually.of_forall fun τ => ?_) hb
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hl

/-- The free Gaussian on the central characteristic tends to the
indicator of z < 1/(1+a) away from that endpoint. -/
theorem central_gaussian_limit {a β z : ℝ} (ha : 0 < a) (hβ : 0 ≤ β)
    (hz : 0 < z) (hne : z ≠ 1 / (1 + a)) :
    Tendsto (fun τ : ℝ => Real.exp (-((1 + width a β τ z ^ 2) * (τ ^ (1 - z)) ^ 2)))
      (𝓝[>] (0 : ℝ)) (𝓝 (if z < 1 / (1 + a) then 1 else 0)) := by
  have h₁ := add_pos zero_lt_one ha
  let W := fun τ => width a β τ z
  let Y := fun τ : ℝ => τ ^ (1 - z)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [ite_eq_left h]
    exact gaussian_small (W := W) (Y := Y) (fun τ => one_le_width ha.le hβ τ z)
      (width_mul_tendsto_zero ha hz (by linarith only [(lt_div_iff₀ h₁).mp h]))
  · rw [ite_eq_right (not_lt.mpr h.le)]
    exact gaussian_large (W := W) (Y := Y)
      (width_mul_tendsto_atTop ha hβ hz (by linarith only [(div_lt_iff₀ h₁).mp h]))

end BoltzmannSoft.RadialScale
