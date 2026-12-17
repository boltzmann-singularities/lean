module

public import Boltzmann.Data.Povzner.Mixing
public import Boltzmann.Data.Povzner.RealPower
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Mixing of a pair with real moment order

In §5, `eq:mom` (5.1), divide the two squared brackets by the larger
one and call the smaller normalised square r. Convexity bounds the
deterministic loss below in terms of the deficit at the midpoint.
The transverse terms of first order average to zero. The remainder
estimates in `mixed_bounds` leave the upper coefficient `upper`,
which is strictly negative on a full interval next to zero by
`exists_threshold`. All constants are independent of the angle.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Povzner.RealMoment
open Set Filter Topology

/-- Deficit at the midpoint of the two normalised incoming squares. -/
def deficit (q r : ℝ) : ℝ := 1 + r ^ q - 2 * ((1 + r) / 2) ^ q

/-- Coefficient of a(1−a) in the azimuthal upper bound. -/
def upper (q r : ℝ) : ℝ := 32 * taylorConst q * r ^ decay q - deficit q r

/-- Coefficient of the zero-mean transverse fluctuation. -/
def slope (q a r : ℝ) : ℝ :=
  q * (mix a 1 r ^ (q - 1) - mix a r 1 ^ (q - 1))

variable {q r a z : ℝ}

/-- Nonnegativity of the deterministic deficit including equal squares. -/
theorem deficit_nonneg (hq : 1 < q) (hr : 0 ≤ r) : 0 ≤ deficit q r := by
  have h := (convexOn_rpow hq.le).2 (show (1 : ℝ) ∈ Ici 0 from zero_le_one)
    (show r ∈ Ici 0 from hr) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, Real.one_rpow, mul_one] at h
  unfold deficit
  rw [show (1 + r) / 2 = 1 / 2 + 1 / 2 * r by ring]
  linarith only [h]

/-- The upper coefficient is uniformly bounded over all ordered pairs. -/
theorem upper_le (hq : 1 < q) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    upper q r ≤ 32 * taylorConst q :=
  (sub_le_self _ (deficit_nonneg hq hr)).trans
    (mul_le_of_le_one_right (mul_nonneg (by norm_num) (taylorConst_pos hq).le)
      (Real.rpow_le_one hr hr' (decay_pos hq).le))

/-- A positive threshold depending only on q gives a uniform strict loss.
The same small constant serves as the ratio threshold and the size of the loss. -/
theorem exists_threshold (hq : 1 < q) :
    ∃ η ∈ Ioc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) η, upper q r ≤ -η := by
  have hq0 := zero_lt_one.trans hq
  have hd := decay_pos hq
  have h0 : upper q 0 < 0 := by
    have h := Real.rpow_lt_rpow_of_exponent_gt
      (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num) hq
    rw [Real.rpow_one] at h
    rw [upper, deficit, Real.zero_rpow hd.ne', Real.zero_rpow hq0.ne', add_zero]
    linarith only [h]
  have hc : Continuous (upper q) := by
    unfold upper deficit
    fun_prop (disch := intro _; right; positivity)
  have he : ∀ᶠ r in 𝓝 (0 : ℝ), upper q r < upper q 0 / 2 :=
    hc.continuousAt.eventually (gt_mem_nhds (by linarith))
  obtain ⟨ε, hε, he'⟩ := Metric.eventually_nhds_iff.mp he
  let η := min 1 (min (ε / 2) (-upper q 0 / 2))
  have hη : 0 < η := lt_min zero_lt_one (lt_min (by positivity) (by linarith))
  refine ⟨η, ⟨hη, min_le_left _ _⟩, ?_⟩
  intro r hr
  have hr' : dist r 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
    exact (hr.2.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (by linarith)
  have hη' : η ≤ -upper q 0 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  linarith only [he' hr', hη']

private theorem mix_small (hq : 1 < q) (hr : 0 ≤ r) (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) :
    mix a 1 r ^ q + mix a r 1 ^ q - (1 + r ^ q) ≤
      -(a * (1 - a) * deficit q r) := by
  have hc (x : ℝ) (hx : 0 ≤ x) := (convexOn_rpow hq.le).2
    (show x ∈ Ici 0 from hx) (show (1 + r) / 2 ∈ Ici 0 from by
      rw [mem_Ici]; positivity) (show 0 ≤ 1 - 2 * a by linarith)
      (show 0 ≤ 2 * a by positivity) (by ring)
  have h₁ := hc 1 zero_le_one
  have h₂ := hc r hr
  simp only [smul_eq_mul, Real.one_rpow] at h₁ h₂
  rw [show (1 - 2 * a) * 1 + 2 * a * ((1 + r) / 2) = mix a 1 r by unfold mix; ring] at h₁
  rw [show (1 - 2 * a) * r + 2 * a * ((1 + r) / 2) = mix a r 1 by unfold mix; ring] at h₂
  have h₃ := mul_le_mul_of_nonneg_right
    (show a * (1 - a) ≤ 2 * a by nlinarith [sq_nonneg a]) (deficit_nonneg hq hr)
  unfold deficit at h₃ ⊢
  linarith only [h₁, h₂, h₃]

/-- Convexity in the mixing fraction gives a deterministic loss of order
a(1−a) times the deficit at the midpoint. -/
theorem mix_loss (hq : 1 < q) (hr : 0 ≤ r) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    mix a 1 r ^ q + mix a r 1 ^ q - (1 + r ^ q) ≤
      -(a * (1 - a) * deficit q r) := by
  rcases le_total a (1 / 2) with h | h
  · exact mix_small hq hr ha h
  have he := mix_small hq hr (sub_nonneg.mpr ha') (by linarith)
  rw [show mix (1 - a) 1 r = mix a r 1 by unfold mix; ring,
    show mix (1 - a) r 1 = mix a 1 r by unfold mix; ring, sub_sub_cancel,
    mul_comm (1 - a) a, add_comm (mix a r 1 ^ q)] at he
  exact he

private theorem mix_lower (hq : 1 < q) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    -(q * a) ≤ mix a 1 r ^ q + mix a r 1 ^ q - (1 + r ^ q) := by
  obtain ⟨hx, _, hy, _⟩ := mix_bounds ha ha' hr'
  have h₁ := tangent_le hq.le zero_lt_one (hr.trans hx)
  simp only [Real.one_rpow] at h₁
  have h₂ := Real.rpow_le_rpow hr hy (zero_le_one.trans hq.le)
  have h₃ := mul_nonneg (zero_le_one.trans hq.le) (mul_nonneg ha hr)
  unfold mix at h₁ h₂ ⊢
  linarith only [h₁, h₂, h₃]

private theorem fluctuation_bounds {x : ℝ} (hq : 1 < q) (hr : 0 < r)
    (hrx : r ≤ x) (hx : x ≤ 1) (hy : 0 < x + z) (hy' : x + z ≤ 2)
    (hz : z ^ 2 ≤ 16 * a * (1 - a) * r) :
    0 ≤ (x + z) ^ q - x ^ q - q * x ^ (q - 1) * z ∧
    (x + z) ^ q - x ^ q - q * x ^ (q - 1) * z ≤
      16 * a * (1 - a) * taylorConst q * r ^ decay q := by
  obtain ⟨hl, hu⟩ := taylor hq hr hrx (hx.trans (by norm_num)) hy hy'
  rw [add_sub_cancel_left] at hl hu
  refine ⟨hl, (mul_le_mul_iff_left₀ hr).mp (hu.trans ?_)⟩
  have hc := taylorConst_pos hq
  exact (mul_le_mul_of_nonneg_left hz
    (show 0 ≤ taylorConst q * r ^ decay q by positivity)).trans_eq (by ring)

/-- Normalised two-sided Povzner estimate before the linear term is
removed by azimuthal averaging. -/
theorem mixed_bounds (hq : 1 < q) (hr : 0 < r) (hr' : r ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hxz : 0 < mix a 1 r + z) (hyz : 0 < mix a r 1 - z)
    (hz : z ^ 2 ≤ 16 * a * (1 - a) * r) :
    -(q * a) + slope q a r * z ≤
      (mix a 1 r + z) ^ q + (mix a r 1 - z) ^ q - (1 + r ^ q) ∧
    (mix a 1 r + z) ^ q + (mix a r 1 - z) ^ q - (1 + r ^ q) ≤
      a * (1 - a) * upper q r + slope q a r * z := by
  obtain ⟨hx, hx', hy, hy'⟩ := mix_bounds ha ha' hr'
  have hs := mix_sum a 1 r
  obtain ⟨hl₁, hu₁⟩ := fluctuation_bounds hq hr hx hx' hxz
    (by linarith only [hs, hyz, hr']) hz
  rw [sub_eq_add_neg (mix a r 1) z] at hyz ⊢
  obtain ⟨hl₂, hu₂⟩ := fluctuation_bounds hq hr hy hy' hyz
    (by linarith only [hs, hxz, hr']) (by rw [neg_sq]; exact hz)
  unfold slope upper
  exact ⟨by linarith only [hl₁, hl₂, mix_lower hq hr.le hr' ha ha'],
    by linarith only [hu₁, hu₂, mix_loss hq hr.le ha ha']⟩

end Boltzmann.Povzner.RealMoment
