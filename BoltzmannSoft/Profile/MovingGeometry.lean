module

public import BoltzmannSoft.Profile.Domination
public import Mathlib.Order.Filter.Finite
public import Mathlib.Tactic.Abel

/-!
# Pointwise Gaussian thresholds for moving slabs

For (2.10), `eq:profile` in §2.5 and Remark 4 (dimension two), allow
arbitrary time and velocity samples. Only the norm of the prescribed
axis enters the power comparison. The two exceptional radial values
are the Gaussian threshold and the potential cancellation z = 1 − b.

Main declarations `parallel_displacement_uniform`, `uniform_gaussian_limit` and
`uniform_sample_limit`.

Adapted from the focusing branch of boltzmann-singularities/lean.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology

namespace BoltzmannSoft.RadialScale

variable {E : Type*} [NormedAddCommGroup E]

/-- Position of sample j measured along the prescribed axis. -/
def parallelPoint [NormedSpace ℝ E] (axis : ℝ → E) (b : ℝ) (j : ℕ) (τ t : ℝ) (v : E) : E :=
  axis ((j : ℝ) * τ ^ b) + (t - (1 - τ)) • v

/-- Cutoff for the Gaussian in the free term. Here a is the width exponent
and b is the power of the mesh size. -/
def radialCut (a b : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 1 / (1 + a) else b / a

/-- Both cutoffs lie in the unit interval, with a strict gap. -/
theorem cut_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : b / a < 1 / (1 + a))
    (j : ℕ) : 0 < radialCut a b j ∧ radialCut a b j < 1 := by
  have h₀ : 1 / (1 + a) < 1 := (div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ ha)
  unfold radialCut
  split
  · exact ⟨by positivity, h₀⟩
  · exact ⟨div_pos hb ha, hu.trans h₀⟩

/-- Admissible choices of time and velocity, varying arbitrarily with
the scale. No measurability in τ is required. -/
def AdmissibleSamples (t : ℝ → ℝ) (v : ℝ → E) : Prop :=
  ∀ᶠ τ in 𝓝[>] (0 : ℝ), t τ ∈ Icc (1 - τ) (1 - τ / 2) ∧ ‖v τ‖ ≤ 1

/-- An admissible time is eventually strictly between zero and one. -/
theorem AdmissibleSamples.time {t : ℝ → ℝ} {v : ℝ → E} (hs : AdmissibleSamples t v) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), t τ ∈ Ioo (0 : ℝ) 1 := by
  have hsmall : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [hsmall, hs, eventually_mem_nhdsWithin] with τ h hτ hp
  change 0 < τ at hp
  exact ⟨by linarith only [h, hτ.1.1], by linarith only [hp, hτ.1.2]⟩

/-- A positive power of the scale tends to zero. -/
theorem profile_power_zero {b : ℝ} (hb : 0 < b) :
    Tendsto (fun τ : ℝ => τ ^ b) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun τ : ℝ => τ ^ b) := Real.continuous_rpow_const hb.le
  simpa only [Real.zero_rpow hb.ne'] using
    (hc.continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0)).tendsto

private theorem scaled_power_lt {u v ε : ℝ} (h : u < v) (hε : 0 < ε) (A : ℝ) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), A * τ ^ v ≤ ε * τ ^ u := by
  have hlim := (profile_power_zero (sub_pos.mpr h)).const_mul A
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_mem_nhdsWithin] with τ ht hp
  change 0 < τ at hp
  have ha := mul_le_mul_of_nonneg_right ht.le (Real.rpow_nonneg hp.le u)
  rwa [mul_assoc A, ← Real.rpow_add hp, sub_add_cancel] at ha

/-- Dominant displacement exponent on each parallel line. -/
def sampleExponent (b z : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 1 - z else min b (1 - z)

private theorem point_powers {b z : ℝ} (hz : 0 < z) (j : ℕ) (hne : j = 0 ∨ z ≠ 1 - b) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ x y u : E,
      ‖x‖ = (j : ℝ) * τ ^ b →
      τ ^ (1 - z) / 2 ≤ ‖y‖ → ‖y‖ ≤ τ ^ (1 - z) → ‖u‖ ≤ τ →
      τ ^ sampleExponent b z j / 8 ≤ ‖x + u + y‖ ∧
        ‖x + u + y‖ ≤ ((j : ℝ) + 2) * τ ^ sampleExponent b z j := by
  let d := sampleExponent b z j
  have hd : d ≤ 1 - z := by
    unfold d sampleExponent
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
      refine Or.inl ⟨?_, by simp [d, sampleExponent, hj]⟩
      rw [hj, Nat.cast_zero, zero_mul]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg ht.le _)
    have hne := hne.resolve_left hj
    rcases lt_or_gt_of_ne (show b ≠ 1 - z by intro e; apply hne; linarith only [e]) with h | h
    · have hd' : d = b := by simp [d, sampleExponent, hj, min_eq_left h.le]
      filter_upwards [scaled_power_lt (hd'.trans_lt h) (by norm_num : (0 : ℝ) < 1/2) 1]
        with τ hτ
      rw [one_mul] at hτ
      exact Or.inr ⟨hτ, hd', by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj⟩
    · have hd' : d = 1 - z := by simp [d, sampleExponent, hj, min_eq_right h.le]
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
        unfold d sampleExponent
        rw [ite_eq_right hj]
        exact min_le_left _ _
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge ht hτ.le hdb) (Nat.cast_nonneg _)
    linarith only [norm_add_le (x + u) y, norm_add_le x u, hx', hu', hs, hp, hy',
      Real.rpow_le_rpow_of_exponent_ge ht hτ.le hd]

variable [NormedSpace ℝ E] {axis : ℝ → E}

/-- The position of every sample is controlled by the stencil width
and the length of the time interval. -/
theorem parallelPoint_bound (hA : ∀ r, ‖axis r‖ = |r|)
    {b τ t : ℝ} {j m : ℕ} {v : E}
    (hτ : 0 < τ) (ht : t ∈ Icc (1 - τ) (1 - τ / 2)) (hv : ‖v‖ ≤ 1) (hj : j ≤ m) :
    ‖parallelPoint axis b j τ t v‖ ≤ (m : ℝ) * τ ^ b + τ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [hA,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hτ.le _))]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (Real.rpow_nonneg hτ.le _)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr ht.1) hv).trans
      (by linarith only [ht.2, hτ])

/-- Positions on moving samples tend to zero for each fixed j. -/
theorem AdmissibleSamples.point {t : ℝ → ℝ} {v : ℝ → E} (hs : AdmissibleSamples t v)
    (hA : ∀ r, ‖axis r‖ = |r|) {b : ℝ} (hb : 0 < b) (j : ℕ) :
    Tendsto (fun τ => parallelPoint axis b j τ (t τ) (v τ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hi : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hm := ((profile_power_zero hb).const_mul (j : ℝ)).add hi
  rw [mul_zero, add_zero] at hm
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hm)
  filter_upwards [hs, eventually_mem_nhdsWithin] with τ hτ hp
  exact parallelPoint_bound hA hp hτ.1 hτ.2 le_rfl

/-- Uniform geometry for a bounded observing velocity and any time on
the slab. The lower bound excludes the possible radial cancellation. -/
theorem parallel_displacement_uniform (hA : ∀ r, ‖axis r‖ = |r|)
    {b z : ℝ} (hz : 0 < z) (j : ℕ) (hne : j = 0 ∨ z ≠ 1 - b) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ ω : E, ‖ω‖ = 1 →
    ∀ t ∈ Icc (1 - τ) (1 - τ / 2), ∀ v : E, ‖v‖ ≤ 1 →
      τ ^ sampleExponent b z j / 8 ≤
        ‖parallelPoint axis b j τ t v + (1 - t) • velocity z ω τ‖ ∧
      ‖parallelPoint axis b j τ t v + (1 - t) • velocity z ω τ‖ ≤
        ((j : ℝ) + 2) * τ ^ sampleExponent b z j := by
  filter_upwards [point_powers (E := E) hz j hne, eventually_mem_nhdsWithin] with τ h ht
  change 0 < τ at ht
  intro ω hω t hs v hv
  have hp : 0 ≤ 1 - t := by linarith only [hs.2, ht]
  have hr := Real.rpow_pos_of_pos ht (-z)
  have he : ‖(1 - t) • velocity z ω τ‖ = (1 - t) * τ ^ (-z) := by
    unfold velocity
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr, hω, mul_one]
  have hpow : τ ^ (1 - z) = τ * τ ^ (-z) := by
    rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_one]
  unfold parallelPoint
  refine h _ _ _ ?_ ?_ ?_ ?_
  · rw [hA,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg ht.le _))]
  · rw [he, hpow]
    linarith only [mul_le_mul_of_nonneg_right hs.2 hr.le]
  · rw [he, hpow]
    exact mul_le_mul_of_nonneg_right (by linarith only [hs.1]) hr.le
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1)]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hs.1) hv).trans
      (by linarith only [hs.2, ht])

/-- The displacement bounds also hold on each individual ray. -/
theorem parallel_displacement (hA : ∀ r, ‖axis r‖ = |r|) {ω : E} (hω : ‖ω‖ = 1)
    {b z : ℝ} (hz : 0 < z) (hne : z ≠ 1 - b) (j : ℕ) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (1 - τ) (1 - τ / 2), ∀ v : E, ‖v‖ ≤ 1 →
      τ ^ sampleExponent b z j / 8 ≤
        ‖parallelPoint axis b j τ t v + (1 - t) • velocity z ω τ‖ ∧
      ‖parallelPoint axis b j τ t v + (1 - t) • velocity z ω τ‖ ≤
        ((j : ℝ) + 2) * τ ^ sampleExponent b z j := by
  filter_upwards [parallel_displacement_uniform hA hz j (Or.inr hne)] with τ h
  exact h ω hω

private theorem cutoff_sign {a b z : ℝ} (ha : 0 < a) (hu : b / a < 1 / (1 + a)) (j : ℕ) :
    (z < radialCut a b j → z * a < sampleExponent b z j) ∧
    (radialCut a b j < z → sampleExponent b z j < z * a) := by
  have hd : 0 < 1 + a := by linarith only [ha]
  unfold radialCut sampleExponent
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
        (by linarith only [(lt_div_iff₀ hd).mp (h.trans hu)])
    · intro h
      exact (min_le_left _ _).trans_lt ((div_lt_iff₀ ha).mp h)

/-- For fixed z outside the exceptional radii, the Gaussian cutoff
holds simultaneously for every angle, every observing velocity and
all times on the shrinking slab. On the central line the cancellation
radius z = 1 − b need not be excluded. -/
theorem uniform_gaussian_limit (hA : ∀ r, ‖axis r‖ = |r|) {a β b z : ℝ}
    (ha : 0 < a) (hβ : 0 ≤ β) (hu : b / a < 1 / (1 + a)) (j : ℕ) (hz : 0 < z)
    (hcross : j = 0 ∨ z ≠ 1 - b) (hcut : z ≠ radialCut a b j)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ ω : E, ‖ω‖ = 1 →
      ∀ t ∈ Icc (1 - τ) (1 - τ / 2), ∀ v : E, ‖v‖ ≤ 1 →
        |Real.exp (-((1 + width a β τ z ^ 2) *
          ‖parallelPoint axis b j τ t v + (1 - t) • velocity z ω τ‖ ^ 2)) -
            (if z < radialCut a b j then 1 else 0)| < η := by
  let d := sampleExponent b z j
  let W := fun τ => width a β τ z
  have hw : ∀ τ, 1 ≤ W τ := fun τ => one_le_width ha.le hβ τ z
  have hg := parallel_displacement_uniform hA hz j hcross
  rcases lt_or_gt_of_ne hcut with h | h
  · let Y := fun τ : ℝ => ((j : ℝ) + 2) * τ ^ d
    have hh := (width_mul_tendsto_zero (β := β) ha hz ((cutoff_sign ha hu j).1 h)).const_mul
      ((j : ℝ) + 2)
    rw [mul_zero] at hh
    have hl := gaussian_small (Y := Y) hw (hh.congr fun τ => mul_left_comm _ _ _)
    filter_upwards [hg, Metric.tendsto_nhds.mp hl η hη] with τ hτ he
    intro ω hω t ht v hv
    rw [Real.dist_eq] at he
    have hr := (hτ ω hω t ht v hv).2
    rw [ite_eq_left h, abs_lt]
    constructor
    · refine (abs_lt.mp he).1.trans_le (sub_le_sub ?_ le_rfl)
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hr 2) (by positivity)))
    · exact (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans_lt hη
  · let Y := fun τ : ℝ => τ ^ d / 8
    have hh := (width_mul_tendsto_atTop ha hβ hz ((cutoff_sign ha hu j).2 h)).const_mul_atTop
      (by norm_num : (0 : ℝ) < 1/8)
    have hl := gaussian_large (W := W) (Y := Y) (hh.congr fun τ => by
      change 1 / 8 * (W τ * τ ^ d) = W τ * (τ ^ d / 8)
      ring)
    filter_upwards [hg, Metric.tendsto_nhds.mp hl η hη, eventually_mem_nhdsWithin] with τ hτ he hp
    change 0 < τ at hp
    intro ω hω t ht v hv
    rw [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)] at he
    have hr := (hτ ω hω t ht v hv).1
    rw [ite_eq_right (not_lt.mpr h.le), sub_zero, abs_of_pos (Real.exp_pos _)]
    refine lt_of_le_of_lt (Real.exp_le_exp.mpr (neg_le_neg ?_)) he
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 2) (by positivity)

/-- The Gaussian in the free term for any moving sample t(τ), v(τ).
This proves the pointwise cutoff at every positive z except the two
specified values. It is independent of the nonlinear solution. -/
theorem moving_gaussian_limit (hA : ∀ r, ‖axis r‖ = |r|) {a β b z : ℝ}
    (ha : 0 < a) (hβ : 0 ≤ β) (hu : b / a < 1 / (1 + a)) (j : ℕ) (hz : 0 < z)
    (hcross : z ≠ 1 - b) (hcut : z ≠ radialCut a b j)
    {ω : E} (hω : ‖ω‖ = 1) {t : ℝ → ℝ} {v : ℝ → E}
    (hs : ∀ᶠ τ in 𝓝[>] (0 : ℝ), t τ ∈ Icc (1 - τ) (1 - τ / 2) ∧ ‖v τ‖ ≤ 1) :
    Tendsto (fun τ => Real.exp (-((1 + width a β τ z ^ 2) *
      ‖parallelPoint axis b j τ (t τ) (v τ) + (1 - t τ) • velocity z ω τ‖ ^ 2)))
      (𝓝[>] (0 : ℝ)) (𝓝 (if z < radialCut a b j then 1 else 0)) := by
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  filter_upwards [uniform_gaussian_limit hA ha hβ hu j hz (Or.inr hcross) hcut hη, hs]
    with τ h hτ
  rw [Real.dist_eq]
  exact h ω hω (t τ) hτ.1 (v τ) hτ.2

omit [NormedSpace ℝ E] in
/-- Limits for all choices of samples give a uniform estimate for
the entire slab and any fixed finite stencil. -/
theorem uniform_sample_limit (m : ℕ) (F : ℕ → ℝ → ℝ → E → ℝ) (L : ℕ → ℝ)
    (hl : ∀ j ≤ m, ∀ t : ℝ → ℝ, ∀ v : ℝ → E, AdmissibleSamples t v →
      Tendsto (fun τ => F j τ (t τ) (v τ)) (𝓝[>] (0 : ℝ)) (𝓝 (L j))) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ j ≤ m, ∀ t ∈ Icc (1 - τ) (1 - τ / 2),
      ∀ v : E, ‖v‖ ≤ 1 → |F j τ t v - L j| ≤ η := by
  change ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ j ∈ Iic m, ∀ t ∈ Icc (1 - τ) (1 - τ / 2),
      ∀ v : E, ‖v‖ ≤ 1 → |F j τ t v - L j| ≤ η
  refine (eventually_all_finite (Set.finite_Iic m)).mpr ?_
  intro j hj
  let P := fun τ t v => |F j τ t v - L j| ≤ η
  have hchoose (τ : ℝ) : ∃ t v, 0 < τ →
      (t ∈ Icc (1 - τ) (1 - τ / 2) ∧ ‖v‖ ≤ 1) ∧
        (P τ t v → ∀ s ∈ Icc (1 - τ) (1 - τ / 2), ∀ w : E, ‖w‖ ≤ 1 → P τ s w) := by
    by_cases h : ∀ s ∈ Icc (1 - τ) (1 - τ / 2), ∀ w : E, ‖w‖ ≤ 1 → P τ s w
    · exact ⟨1 - τ, 0, fun hτ =>
        ⟨⟨⟨le_rfl, by linarith only [hτ]⟩, by simp⟩, fun _ => h⟩⟩
    · push Not at h
      obtain ⟨s, hs, w, hw, h⟩ := h
      exact ⟨s, w, fun _ => ⟨⟨hs, hw⟩, fun he => (h he).elim⟩⟩
  choose t v h using hchoose
  have hs : AdmissibleSamples t v := by
    filter_upwards [eventually_mem_nhdsWithin] with τ hp
    exact (h τ hp).1
  filter_upwards [Metric.tendsto_nhds.mp (hl j hj t v hs) η hη,
    eventually_mem_nhdsWithin] with τ hτ hp
  rw [Real.dist_eq] at hτ
  exact (h τ hp).2 hτ.le

end BoltzmannSoft.RadialScale
