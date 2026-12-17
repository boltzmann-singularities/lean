module

public import Boltzmann.Radial.Core

/-!
# The full weighted radial estimate

For §2, `eq:radial` (2.4), `radial_comparison` gives both two-sided
bounds with common constants. The power `b` is the manuscript's
`m = p + 8`. Above the change of scale `R = 1 / u`, we absorb the
extra logarithmic growth into `(u R)^(b - 1)` and evaluate a pure
power integral. This implements the rescaling directly in the
integrand. The separate lemma `integrableOn_radialKernel_Ioi`
is valid at every positive scale.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Filter Set Real MeasureTheory
open scoped Topology

/-- Weighted radial integrand in `eq:radial`, including the radial Jacobian. -/
def radialKernel (a : ℝ) (n : ℕ) (b u R : ℝ) : ℝ :=
  radialWeight a n R * sqrt (1 + (u * R) ^ 2) ^ (-b)

/-- Nonnegativity of the weighted radial integrand on the tail. -/
theorem radialKernel_nonneg (a : ℝ) (n : ℕ) (b u : ℝ) {R : ℝ} (hR : 1 ≤ R) :
    0 ≤ radialKernel a n b u R :=
  mul_nonneg (radialWeight_nonneg a n hR) (rpow_nonneg (sqrt_nonneg _) _)

/-- Borel measurability of the weighted radial integrand. -/
theorem measurable_radialKernel (a : ℝ) (n : ℕ) (b u : ℝ) :
    Measurable (radialKernel a n b u) := by
  unfold radialKernel
  exact (measurable_radialWeight a n).mul (by fun_prop)

private theorem bracket_rpow_le {x b : ℝ} (hx : 0 < x) (hb : 0 ≤ b) :
    sqrt (1 + x ^ 2) ^ (-b) ≤ x ^ (-b) := by
  apply rpow_le_rpow_of_nonpos hx _ (neg_nonpos.mpr hb)
  exact (sqrt_sq hx.le).symm.le.trans (sqrt_le_sqrt (by linarith))

/-- The weighted integral is finite at each positive time separation from the focus.
Only `a < b` is needed in addition to the sign of the exponent. -/
theorem integrableOn_radialKernel_Ioi {a b R₀ u : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hR₀ : 1 ≤ R₀) (hu : 0 < u) (n : ℕ) :
    IntegrableOn (radialKernel a n b u) (Ioi R₀) := by
  have hi := (integrableOn_radialWeight_iff (a := a - b) hR₀ n).2 (sub_neg.mpr hab)
  apply (hi.const_mul (u ^ (-b))).mono' (measurable_radialKernel a n b u).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with R hR
  have hR1 : 1 ≤ R := hR₀.trans hR.le
  have hR0 := zero_lt_one.trans_le hR1
  rw [Real.norm_of_nonneg (radialKernel_nonneg a n b u hR1)]
  calc
    radialKernel a n b u R ≤ radialWeight a n R * (u * R) ^ (-b) :=
      mul_le_mul_of_nonneg_left (bracket_rpow_le (mul_pos hu hR0) (ha.trans hab.le))
        (radialWeight_nonneg a n hR1)
    _ = u ^ (-b) * radialWeight (a - b) n R := by
      unfold radialWeight
      rw [mul_rpow hu.le hR0.le, show a - b - 1 = (a - 1) + (-b) by ring,
        rpow_add hR0]
      ring

/-- Below the scale `1/u` the bracket only changes the unweighted integral by
a fixed factor. -/
theorem integral_radialKernel_core {a b R₀ u : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hR₀ : 1 ≤ R₀) (hu : 0 < u) (n : ℕ) :
    (2 : ℝ) ^ (-b) * (∫ R in Ioc R₀ (1 / u), radialWeight a n R) ≤
      (∫ R in Ioc R₀ (1 / u), radialKernel a n b u R) ∧
    (∫ R in Ioc R₀ (1 / u), radialKernel a n b u R) ≤
      (∫ R in Ioc R₀ (1 / u), radialWeight a n R) := by
  have hi : IntegrableOn (radialKernel a n b u) (Ioc R₀ (1 / u)) := (integrableOn_radialKernel_Ioi ha hab hR₀ hu n).mono_set
    Ioc_subset_Ioi_self
  have hw := integrableOn_radialWeight_Ioc a n (zero_lt_one.trans_le hR₀) (1 / u)
  have hb := neg_nonpos.mpr (ha.trans hab.le)
  constructor
  · rw [← integral_const_mul]
    apply setIntegral_mono_on (hw.const_mul _) hi measurableSet_Ioc
    intro R hR
    have hR1 := hR₀.trans hR.1.le
    have hr0 := mul_pos hu (zero_lt_one.trans_le hR1)
    have hr1 : u * R ≤ 1 := by
      rw [mul_comm]
      exact (le_div_iff₀ hu).1 hR.2
    have hs : sqrt (1 + (u * R) ^ 2) ≤ 2 :=
      (sqrt_le_left zero_le_two).2 (by nlinarith)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos (by positivity) hs hb) (radialWeight_nonneg a n hR1)
  · apply setIntegral_mono_on hi hw measurableSet_Ioc
    intro R hR
    have hs : 1 ≤ sqrt (1 + (u * R) ^ 2) := by
      simpa only [sqrt_one] using sqrt_le_sqrt
        (show 1 ≤ (1 : ℝ) + (u * R) ^ 2 from le_add_of_nonneg_right (sq_nonneg _))
    have h := rpow_le_rpow_of_nonpos zero_lt_one hs hb
    rw [one_rpow] at h
    exact mul_le_of_le_one_right (radialWeight_nonneg a n (hR₀.trans hR.1.le)) h

private theorem radialKernel_tail_bound {a b u C R : ℝ} {n : ℕ}
    (hb : 1 < b) (hu : 0 < u) (hu' : u ≤ 1) (hR : 1 / u ≤ R)
    (hlog : log R ^ n ≤ C * log (1 / u) ^ n * (u * R) ^ (b - 1)) :
    radialKernel a n b u R ≤ C * log (1 / u) ^ n * u⁻¹ * R ^ (a - 2) := by
  have hR1 := ((one_le_div hu).2 hu').trans hR
  have hR0 := zero_lt_one.trans_le hR1
  have huR := mul_pos hu hR0
  have hpow : (u * R) ^ (b - 1) * (u * R) ^ (-b) = (u * R)⁻¹ := by
    rw [← rpow_add huR, show b - 1 + -b = -1 by ring, rpow_neg_one]
  calc
    _ ≤ radialWeight a n R * (u * R) ^ (-b) :=
      mul_le_mul_of_nonneg_left (bracket_rpow_le huR (zero_le_one.trans hb.le))
        (radialWeight_nonneg a n hR1)
    _ ≤ R ^ (a - 1) * (C * log (1 / u) ^ n * (u * R) ^ (b - 1)) * (u * R) ^ (-b) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (rpow_nonneg hR0.le _))
        (rpow_nonneg huR.le _)
    _ = C * log (1 / u) ^ n * u⁻¹ * R ^ (a - 2) := by
      rw [mul_assoc, mul_assoc, hpow, mul_inv,
        show a - 2 = (a - 1) + (-1) by ring, rpow_add hR0, rpow_neg_one]
      ring

private theorem integral_power_tail {u a C : ℝ} (hu : 0 < u) (ha1 : a < 1) :
    (∫ R in Ioi (1 / u), C * u⁻¹ * R ^ (a - 2)) = C / (1 - a) * u ^ (-a) := by
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (one_div_pos.mpr hu),
    show a - 2 + 1 = a - 1 by ring, rpow_sub_one (one_div_pos.mpr hu).ne',
    one_div, ← rpow_neg_eq_inv_rpow, div_inv_eq_mul, show a - 1 = -(1 - a) by ring]
  field_simp

/-- The rescaled tail beyond `1/u` is controlled by the full rate. At the logarithmic
endpoint this only needs a bound by the rate without the last logarithm. -/
theorem integral_radialKernel_tail {a b : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hb : 1 < b)
    (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u in 𝓝[>] (0 : ℝ),
      (∫ R in Ioi (1 / u), radialKernel a n b u R) ≤ C * rate a n u := by
  obtain ⟨C, hC, h⟩ := exists_log_mul_pow_le (sub_pos.mpr hb) n
  have h1 : 0 < 1 - a := sub_pos.mpr ha1
  refine ⟨C / (1 - a), by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    tendsto_one_div_nhdsGT_zero.eventually (eventually_ge_atTop 1),
    tendsto_log_one_div_nhdsGT_zero.eventually (eventually_ge_atTop 1)] with u hu hT hl
  change 0 < u at hu
  have hi := integrableOn_radialKernel_Ioi ha (ha1.trans hb) hT hu n
  have hp := integrableOn_Ioi_rpow_of_lt (show a - 2 < -1 by linarith) (one_div_pos.mpr hu)
  calc
    _ ≤ (∫ R in Ioi (1 / u), C * log (1 / u) ^ n * u⁻¹ * R ^ (a - 2)) := by
      apply setIntegral_mono_on hi (hp.const_mul _) measurableSet_Ioi
      intro R hR
      have h1R : 1 ≤ u * R := by
        rw [mul_comm]
        exact (div_le_iff₀ hu).1 hR.le
      have hlog := h h1R (one_div_pos.mpr hu) hl
      rw [show u * R * (1 / u) = R by field_simp] at hlog
      exact radialKernel_tail_bound hb hu ((one_le_div hu).1 hT) hR.le hlog
    _ = C / (1 - a) * (log (1 / u) ^ n * u ^ (-a)) := by
      rw [integral_power_tail hu ha1]
      ring
    _ ≤ C / (1 - a) * rate a n u := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold rate
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (zero_le_one.trans hl) _)
      rcases ha.eq_or_lt with h0 | h0
      · subst a
        simpa using hl
      · simp [h0]

/-- Both comparisons of `eq:radial` with common strictly positive constants.
The weighted integral is over the full radial tail, the unweighted one over
the finite interval retained in the lower-bound argument. -/
theorem radial_comparison {a b R₀ : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hb : 1 < b)
    (hR₀ : 1 ≤ R₀) (n : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ u in 𝓝[>] (0 : ℝ),
      IntegrableOn (radialKernel a n b u) (Ioi R₀) ∧
      c * rate a n u ≤ (∫ R in Ioc R₀ (1 / u), radialWeight a n R) ∧
      (∫ R in Ioc R₀ (1 / u), radialWeight a n R) ≤ C * rate a n u ∧
      c * rate a n u ≤ (∫ R in Ioi R₀, radialKernel a n b u R) ∧
      (∫ R in Ioi R₀, radialKernel a n b u R) ≤ C * rate a n u := by
  obtain ⟨c, C, hc, hC, hcore⟩ := radialWeight_comparison ha hR₀ n
  obtain ⟨D, hD, htail⟩ := integral_radialKernel_tail ha ha1 hb n
  refine ⟨min c (2 ^ (-b) * c), C + D, by positivity, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hcore, htail,
    tendsto_one_div_nhdsGT_zero.eventually (eventually_ge_atTop R₀)] with u hu h h' hT
  change 0 < u at hu
  have hr := rate_nonneg a n hu ((one_le_div hu).1 (hR₀.trans hT))
  have hi := integrableOn_radialKernel_Ioi ha (ha1.trans hb) hR₀ hu n
  have hmid := integral_radialKernel_core ha (ha1.trans hb) hR₀ hu n
  have hsplit : (∫ R in Ioi R₀, radialKernel a n b u R) =
      (∫ R in Ioc R₀ (1 / u), radialKernel a n b u R) +
      (∫ R in Ioi (1 / u), radialKernel a n b u R) := by
    rw [← Ioc_union_Ioi_eq_Ioi hT, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hT))]
  refine ⟨hi, (mul_le_mul_of_nonneg_right (min_le_left _ _) hr).trans h.1,
    h.2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) hr), ?_, ?_⟩
  · rw [hsplit]
    refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hr) ?_
    rw [mul_assoc]
    refine le_trans ((mul_le_mul_of_nonneg_left h.1 (by positivity)).trans hmid.1) ?_
    apply le_add_of_nonneg_right
    exact setIntegral_nonneg measurableSet_Ioi fun R hR =>
      radialKernel_nonneg a n b u ((hR₀.trans hT).trans hR.le)
  · rw [hsplit, add_mul]
    exact add_le_add (hmid.2.trans h.2) h'

/-- The first integral in `eq:radial` is comparable to the stated rate. -/
theorem radialKernel_comparison {a b R₀ : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hb : 1 < b)
    (hR₀ : 1 ≤ R₀) (n : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ u in 𝓝[>] (0 : ℝ),
      c * rate a n u ≤ (∫ R in Ioi R₀, radialKernel a n b u R) ∧
      (∫ R in Ioi R₀, radialKernel a n b u R) ≤ C * rate a n u := by
  obtain ⟨c, C, hc, hC, h⟩ := radial_comparison ha ha1 hb hR₀ n
  exact ⟨c, C, hc, hC, h.mono fun _ hu => hu.2.2.2⟩

end Boltzmann
