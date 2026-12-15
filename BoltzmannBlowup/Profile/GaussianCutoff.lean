module

public import BoltzmannBlowup.Parameters
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-!
# Pointwise Gaussian cutoff in (2.9)

At a fixed radial coordinate z > 0 the incoming velocity is τ^(−z) ω.
The collision point follows the j-th parallel line with an arbitrary
observation velocity of norm at most one. Both this velocity and the
sample time can vary with τ. The two exceptional radial values are
the Gaussian threshold and the potential cancellation z = 1 − b.

§2.7, `eq:profile` (2.9). Main declarations `width_ge_one`, `free_gaussian_cutoff` and
`free_ratio_cutoff`.
-/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace BoltzmannBlowup

/-- Incoming velocity in the rescaled radial integral. -/
def radialVelocity (z : ℝ) (ω : Vel) (τ : ℝ) : Vel :=
  (τ ^ (-z)) • ω

/-- Position on the parallel line indexed by j. -/
def parallelPoint (b : ℝ) (j : ℕ) (τ t : ℝ) (v : Vel) : Vel :=
  EuclideanSpace.single (0 : Fin 3) ((j : ℝ) * τ ^ b) + (t - (1 - τ)) • v

/-- Threshold for the original Gaussian of the free datum. -/
def radialCut (k : Kernel) (b : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 1 / (1 + widthExponent k) else b / widthExponent k

private theorem focus_power_zero {d : ℝ} (hd : 0 < d) :
    Tendsto (fun τ : ℝ => τ ^ d) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun τ : ℝ => τ ^ d) := Real.continuous_rpow_const hd.le
  simpa only [Real.zero_rpow hd.ne'] using
    (hc.continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0)).tendsto

private theorem scaled_power_lt {u v ε : ℝ} (h : u < v) (hε : 0 < ε) (A : ℝ) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), A * τ ^ v ≤ ε * τ ^ u := by
  have hlim := (focus_power_zero (sub_pos.mpr h)).const_mul A
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_mem_nhdsWithin] with τ ht hp
  change 0 < τ at hp
  have ha := mul_le_mul_of_nonneg_right ht.le (Real.rpow_nonneg hp.le u)
  rwa [mul_assoc A, ← Real.rpow_add hp, sub_add_cancel] at ha

private theorem radial_bracket {ω : Vel} (hω : ‖ω‖ = 1) {z τ : ℝ} (ht : 0 < τ)
    (hr : 1 ≤ τ ^ (-z)) : τ ^ (-z) ≤ bracket (radialVelocity z ω τ) ∧
      bracket (radialVelocity z ω τ) ≤ 2 * τ ^ (-z) := by
  have hp := Real.rpow_pos_of_pos ht (-z)
  unfold bracket radialVelocity
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp, hω, mul_one]
  refine ⟨Real.le_sqrt_of_sq_le (by linarith), Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
  linarith only [pow_le_pow_left₀ zero_le_one hr 2]

/-- On the inner side of the cutoff the small positive power margin
beats the entire logarithmic multiplier in D. -/
theorem scaled_width_zero (k : Kernel) {ω : Vel} (hω : ‖ω‖ = 1)
    {z d : ℝ} (hz : 0 < z) (hd : z * widthExponent k < d) :
    Tendsto (fun τ : ℝ => width k (radialVelocity z ω τ) * τ ^ d) (𝓝[>] 0) (𝓝 0) := by
  have ha : 0 < widthExponent k := by linarith only [(width_range k).1]
  obtain ⟨p, hp, hp'⟩ := exists_between ((lt_div_iff₀ hz).mpr
    (show widthExponent k * z < d by rwa [mul_comm]))
  have hsmall : 0 < -z * p + d := by
    have h := (lt_div_iff₀ hz).mp hp'
    linarith only [h]
  let X := fun τ => Real.exp 1 + bracket (radialVelocity z ω τ)
  let C := Real.exp 1 + 2
  have hC : 0 < C := by unfold C; positivity
  have hr := tendsto_rpow_neg_nhdsGT_zero (by linarith only [hz] : -z < 0)
  have hX : Tendsto X (𝓝[>] (0 : ℝ)) atTop := by
    refine tendsto_atTop_mono' _ ?_ hr
    filter_upwards [hr.eventually (eventually_ge_atTop 1), eventually_mem_nhdsWithin]
      with τ hτ ht
    exact (radial_bracket hω ht hτ).1.trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  have hlog := hX.eventually ((isLittleO_log_rpow_rpow_atTop (1 / 24)
    (sub_pos.mpr hp)).bound zero_lt_one)
  have hlim := (focus_power_zero hsmall).const_mul (C ^ p)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin] with τ ht
    change 0 < τ at ht
    have hbr : 0 ≤ bracket (radialVelocity z ω τ) := Real.sqrt_nonneg _
    have hln : 0 ≤ Real.log (X τ) := Real.log_nonneg
      (le_add_of_le_of_nonneg (Real.one_lt_exp_iff.mpr zero_lt_one).le hbr)
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hbr _) (Real.rpow_nonneg hln _))
      (Real.rpow_nonneg ht.le _)
  filter_upwards [hlog, hr.eventually (eventually_ge_atTop 1), eventually_mem_nhdsWithin]
    with τ hl hτ ht
  change 0 < τ at ht
  have hbr : 0 ≤ bracket (radialVelocity z ω τ) := Real.sqrt_nonneg _
  have hx : 0 < X τ := add_pos_of_pos_of_nonneg (Real.exp_pos _) hbr
  have hx' : X τ ≤ C * τ ^ (-z) := by
    unfold X C
    linarith only [(radial_bracket hω ht hτ).2,
      mul_le_mul_of_nonneg_left hτ (Real.exp_pos 1).le]
  have hln : Real.log (X τ) ^ (1 / 24 : ℝ) ≤ X τ ^ (p - widthExponent k) := by
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hx.le (p - widthExponent k))] at hl
    exact (le_abs_self _).trans hl
  have hbd : width k (radialVelocity z ω τ) ≤ X τ ^ p := by
    have hpw := Real.rpow_le_rpow hbr (le_add_of_nonneg_left (Real.exp_pos 1).le) ha.le
    have hsq := mul_le_mul_of_nonneg_left hln (Real.rpow_nonneg hbr (widthExponent k))
    refine hsq.trans ((mul_le_mul_of_nonneg_right hpw (Real.rpow_nonneg hx.le _)).trans ?_)
    apply le_of_eq
    rw [← Real.rpow_add hx, show widthExponent k + (p - widthExponent k) = p by ring]
  refine (mul_le_mul_of_nonneg_right (hbd.trans (Real.rpow_le_rpow hx.le hx' (ha.trans hp).le))
    (Real.rpow_nonneg ht.le d)).trans ?_
  apply le_of_eq
  rw [Real.mul_rpow hC.le (Real.rpow_nonneg ht.le (-z)), ← Real.rpow_mul ht.le,
    mul_assoc, ← Real.rpow_add ht]

/-- Beyond the threshold the power alone forces the Gaussian to vanish. -/
theorem scaled_width_atTop (k : Kernel) {ω : Vel} (hω : ‖ω‖ = 1)
    {z d : ℝ} (hz : 0 < z) (hd : d < z * widthExponent k) :
    Tendsto (fun τ : ℝ => width k (radialVelocity z ω τ) * τ ^ d) (𝓝[>] 0) atTop := by
  have ha : 0 < widthExponent k := by linarith only [(width_range k).1]
  have hneg : -z * widthExponent k + d < 0 := by linarith only [hd]
  refine tendsto_atTop_mono' _ ?_ (tendsto_rpow_neg_nhdsGT_zero hneg)
  have hr := tendsto_rpow_neg_nhdsGT_zero (by linarith only [hz] : -z < 0)
  filter_upwards [hr.eventually (eventually_ge_atTop 1), eventually_mem_nhdsWithin]
    with τ hτ ht
  change 0 < τ at ht
  have hbr : 0 ≤ bracket (radialVelocity z ω τ) := Real.sqrt_nonneg _
  have hln : 1 ≤ Real.log (Real.exp 1 + bracket (radialVelocity z ω τ)) := by
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right hbr)
  rw [Real.rpow_add ht, Real.rpow_mul ht.le]
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow (Real.rpow_nonneg ht.le _) (radial_bracket hω ht hτ).1 ha.le).trans
      (le_mul_of_one_le_right (Real.rpow_nonneg hbr _)
        (Real.one_le_rpow hln (by norm_num : (0 : ℝ) ≤ 1 / 24))))
    (Real.rpow_nonneg ht.le _)

/-- Dominant displacement exponent on each parallel line. -/
def lineExponent (b z : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 1 - z else min b (1 - z)

private theorem point_powers {b z : ℝ} (hz : 0 < z) (hne : z ≠ 1 - b) (j : ℕ) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ x y u : Vel,
      ‖x‖ = (j : ℝ) * τ ^ b →
      τ ^ (1 - z) / 2 ≤ ‖y‖ → ‖y‖ ≤ τ ^ (1 - z) → ‖u‖ ≤ τ →
      τ ^ lineExponent b z j / 8 ≤ ‖x + u + y‖ ∧
        ‖x + u + y‖ ≤ ((j : ℝ) + 2) * τ ^ lineExponent b z j := by
  let d := lineExponent b z j
  have hd : d ≤ 1 - z := by
    unfold d lineExponent
    split
    · exact le_rfl
    · exact min_le_right _ _
  have hsmall : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  have hu := scaled_power_lt (show d < 1 by linarith only [hd, hz])
    (by norm_num : (0 : ℝ) < 1/8) 1
  have hdom : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      ((j : ℝ) * τ ^ b ≤ 1/4 * τ ^ d ∧ d = 1 - z) ∨
      (τ ^ (1 - z) ≤ 1/2 * τ ^ d ∧ d = b ∧ (1 : ℝ) ≤ j) := by
    by_cases hj : j = 0
    · filter_upwards [eventually_mem_nhdsWithin] with τ ht
      change 0 < τ at ht
      refine Or.inl ⟨?_, by simp [d, lineExponent, hj]⟩
      rw [hj, Nat.cast_zero, zero_mul]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg ht.le _)
    rcases lt_or_gt_of_ne (show b ≠ 1 - z by intro e; apply hne; linarith only [e]) with h | h
    · have hd' : d = b := by simp [d, lineExponent, hj, min_eq_left h.le]
      filter_upwards [scaled_power_lt (hd'.trans_lt h) (by norm_num : (0 : ℝ) < 1/2) 1]
        with τ hτ
      rw [one_mul] at hτ
      exact Or.inr ⟨hτ, hd', by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj⟩
    · have hd' : d = 1 - z := by simp [d, lineExponent, hj, min_eq_right h.le]
      filter_upwards [scaled_power_lt (hd'.trans_lt h) (by norm_num : (0 : ℝ) < 1/4) (j : ℝ)]
        with τ hτ
      exact Or.inl ⟨hτ, hd'⟩
  filter_upwards [hsmall, hu, hdom, eventually_mem_nhdsWithin] with τ hτ hs hcase ht
  change 0 < τ at ht
  rw [Real.rpow_one, one_mul] at hs
  intro x y u hx hy hy' hu'
  change τ ^ d / 8 ≤ ‖x + u + y‖ ∧ ‖x + u + y‖ ≤ ((j : ℝ) + 2) * τ ^ d
  have hp := Real.rpow_pos_of_pos ht d
  constructor
  · rcases hcase with ⟨hx', he⟩ | ⟨hy'', he, hj⟩
    · have hav : ‖y‖ ≤ ‖x + u + y‖ + ‖x + u‖ := by
        have h := norm_add_le (x + u + y) (-(x + u))
        rwa [show x + u + y + -(x + u) = y by abel, norm_neg] at h
      rw [← he] at hy
      linarith only [hav, norm_add_le x u, hx, hx', hy, hu', hs]
    · have hav : ‖x‖ ≤ ‖x + u + y‖ + ‖u + y‖ := by
        have h := norm_add_le (x + u + y) (-(u + y))
        rwa [show x + u + y + -(u + y) = x by abel, norm_neg] at h
      rw [← he] at hx
      linarith only [hav, norm_add_le u y, hx, hy', hy'', hu', hs, hp,
        mul_le_mul_of_nonneg_right hj hp.le]
  · have hx' : ‖x‖ ≤ (j : ℝ) * τ ^ d := by
      rw [hx]
      by_cases hj : j = 0
      · simp [hj]
      have hdb : d ≤ b := by
        unfold d lineExponent
        rw [ite_eq_right hj]
        exact min_le_left _ _
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge ht hτ.le hdb) (Nat.cast_nonneg _)
    linarith only [norm_add_le (x + u) y, norm_add_le x u, hx', hu', hs, hp, hy',
      Real.rpow_le_rpow_of_exponent_ge ht hτ.le hd]

/-- Uniform geometry for a bounded observing velocity and any time on
the slab. The lower bound excludes the possible radial cancellation. -/
theorem parallel_displacement {ω : Vel} (hω : ‖ω‖ = 1)
    {b z : ℝ} (hz : 0 < z) (hne : z ≠ 1 - b) (j : ℕ) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (1 - τ) (1 - τ / 2), ∀ v : Vel, ‖v‖ ≤ 1 →
      τ ^ lineExponent b z j / 8 ≤
        ‖parallelPoint b j τ t v + (1 - t) • radialVelocity z ω τ‖ ∧
      ‖parallelPoint b j τ t v + (1 - t) • radialVelocity z ω τ‖ ≤
        ((j : ℝ) + 2) * τ ^ lineExponent b z j := by
  filter_upwards [point_powers hz hne j, eventually_mem_nhdsWithin] with τ h ht
  change 0 < τ at ht
  intro t hs v hv
  have hp : 0 ≤ 1 - t := by linarith only [hs.2, ht]
  have hr := Real.rpow_pos_of_pos ht (-z)
  have he : ‖(1 - t) • radialVelocity z ω τ‖ = (1 - t) * τ ^ (-z) := by
    unfold radialVelocity
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr, hω, mul_one]
  have hpow : τ ^ (1 - z) = τ * τ ^ (-z) := by
    rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_one]
  unfold parallelPoint
  refine h _ _ _ ?_ ?_ ?_ ?_
  · rw [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg ht.le _))]
  · rw [he, hpow]
    linarith only [mul_le_mul_of_nonneg_right hs.2 hr.le]
  · rw [he, hpow]
    exact mul_le_mul_of_nonneg_right (by linarith only [hs.1]) hr.le
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1)]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hs.1) hv).trans
      (by linarith only [hs.2, ht])

/-- D(V) is always at least one. -/
theorem width_ge_one (k : Kernel) (w : Vel) : 1 ≤ width k w := by
  have hb : 1 ≤ bracket w := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hln : 1 ≤ Real.log (Real.exp 1 + bracket w) := by
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right (zero_le_one.trans hb))
  exact one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hb (by linarith only [(width_range k).1] : 0 ≤ widthExponent k))
    (Real.one_le_rpow hln (by norm_num : (0 : ℝ) ≤ 1 / 24))

private theorem gaussian_small {W Y : ℝ → ℝ} (hw : ∀ τ, 1 ≤ W τ)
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

private theorem gaussian_large {W Y : ℝ → ℝ}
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

private theorem cutoff_sign (k : Kernel) {b z : ℝ} (hb : 0 < b)
    (hu : b < 1 / spatialIndex k) (j : ℕ) :
    (z < radialCut k b j → z * widthExponent k < lineExponent b z j) ∧
    (radialCut k b j < z → lineExponent b z j < z * widthExponent k) := by
  have ha : 0 < widthExponent k := by linarith only [(width_range k).1]
  have hd : 0 < 1 + widthExponent k := by linarith only [ha]
  unfold radialCut lineExponent
  by_cases hj : j = 0
  · rw [ite_eq_left hj, ite_eq_left hj]
    constructor
    · intro h
      linarith only [(lt_div_iff₀ hd).mp h]
    · intro h
      linarith only [(div_lt_iff₀ hd).mp h]
  · rw [ite_eq_right hj, ite_eq_right hj]
    constructor
    · intro h
      exact lt_min ((lt_div_iff₀ ha).mp h)
        (by linarith only [(lt_div_iff₀ hd).mp (h.trans (profile_cutoff_gap k hb hu).1)])
    · intro h
      exact (min_le_left _ _).trans_lt ((div_lt_iff₀ ha).mp h)

/-- The Gaussian in the free term for any moving sample t(τ), v(τ).
This proves the pointwise cutoff at every positive z except the two
specified values. It is independent of the nonlinear solution. -/
theorem free_gaussian_cutoff (k : Kernel) {b z : ℝ} (hb : 0 < b)
    (hu : b < 1 / spatialIndex k) (j : ℕ) (hz : 0 < z)
    (hcross : z ≠ 1 - b) (hcut : z ≠ radialCut k b j)
    {ω : Vel} (hω : ‖ω‖ = 1) {t : ℝ → ℝ} {v : ℝ → Vel}
    (hs : ∀ᶠ τ in 𝓝[>] (0 : ℝ), t τ ∈ Icc (1 - τ) (1 - τ / 2) ∧ ‖v τ‖ ≤ 1) :
    Tendsto (fun τ => Real.exp (-((1 + width k (radialVelocity z ω τ) ^ 2) *
      ‖parallelPoint b j τ (t τ) (v τ) + (1 - t τ) • radialVelocity z ω τ‖ ^ 2)))
      (𝓝[>] (0 : ℝ)) (𝓝 (if z < radialCut k b j then 1 else 0)) := by
  let d := lineExponent b z j
  let W := fun τ => width k (radialVelocity z ω τ)
  let Y := fun τ => ‖parallelPoint b j τ (t τ) (v τ) + (1 - t τ) • radialVelocity z ω τ‖
  have hw : ∀ τ, 1 ≤ W τ := fun τ => width_ge_one k _
  have hn : ∀ τ, 0 ≤ W τ := fun τ => zero_le_one.trans (hw τ)
  have hgeom : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      τ ^ d / 8 ≤ Y τ ∧ Y τ ≤ ((j : ℝ) + 2) * τ ^ d := by
    filter_upwards [parallel_displacement hω hz hcross j, hs] with τ h hτ
    exact h (t τ) hτ.1 (v τ) hτ.2
  rcases lt_or_gt_of_ne hcut with h | h
  · rw [ite_eq_left h]
    have hh := (scaled_width_zero k hω hz ((cutoff_sign k hb hu j).1 h)).const_mul
      ((j : ℝ) + 2)
    rw [mul_zero] at hh
    refine gaussian_small (Y := Y) hw ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (Eventually.of_forall fun τ => mul_nonneg (hn τ) (norm_nonneg _)) ?_
    filter_upwards [hgeom] with τ hτ
    exact (mul_le_mul_of_nonneg_left hτ.2 (hn τ)).trans (le_of_eq (mul_left_comm _ _ _))
  · rw [ite_eq_right (not_lt.mpr h.le)]
    have hh := (scaled_width_atTop k hω hz ((cutoff_sign k hb hu j).2 h)).const_mul_atTop
      (by norm_num : (0 : ℝ) < 1/8)
    refine gaussian_large (W := W) (Y := Y) ?_
    refine tendsto_atTop_mono' _ ?_ hh
    filter_upwards [hgeom] with τ hτ
    change 1 / 8 * (W τ * τ ^ d) ≤ W τ * Y τ
    rw [mul_left_comm, one_div, inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_left hτ.1 (hn τ)

/-- Normalised free datum in (2.5), including its exact phase argument.
The denominator is positive at every velocity. -/
theorem free_ratio_cutoff (k : Kernel) {ε b z : ℝ} (hε : 0 < ε) (hb : 0 < b)
    (hu : b < 1 / spatialIndex k) (j : ℕ) (hz : 0 < z)
    (hcross : z ≠ 1 - b) (hcut : z ≠ radialCut k b j)
    {ω : Vel} (hω : ‖ω‖ = 1) {t : ℝ → ℝ} {v : ℝ → Vel}
    (hs : ∀ᶠ τ in 𝓝[>] (0 : ℝ), t τ ∈ Icc (1 - τ) (1 - τ / 2) ∧ ‖v τ‖ ≤ 1) :
    Tendsto (fun τ => free k ε (t τ) (parallelPoint b j τ (t τ) (v τ))
      (radialVelocity z ω τ) / (ε * profile k (radialVelocity z ω τ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (if z < radialCut k b j then 1 else 0)) := by
  refine (free_gaussian_cutoff k hb hu j hz hcross hcut hω hs).congr
    (fun τ => ?_)
  have he (x w : Vel) (s : ℝ) : x - s • w + w = x + (1 - s) • w := by
    rw [sub_smul, one_smul]
    abel
  unfold free datum
  rw [he, eq_div_iff (mul_pos hε (profile_pos k _)).ne']
  exact mul_comm _ _

end BoltzmannBlowup
