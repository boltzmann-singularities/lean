module

public import Boltzmann.Conventions
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# The velocity integral for the focusing data

In §1, after `eq:data` (1.2), the energy threshold is obtained by integrating a
power of the velocity bracket. We give the sharp test for every natural moment,
including the logarithmically divergent borderline. The upper bound uses Mathlib's
Japanese bracket estimate. For the converse we use polar coordinates and compare
with the harmonic integral on (1,∞).

The sharp tests are `integrable_moment_bracket_rpow_neg_iff` and
`integrable_bracket_rpow_neg_iff`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Set Filter

/-- The power tail is integrable in dimension three when the decay exponent exceeds three. -/
theorem integrable_bracket_rpow_neg {p : ℝ} (hp : 3 < p) :
    Integrable (fun v : Vel => bracket v ^ (-p)) := by
  have hdim : (Module.finrank ℝ Vel : ℝ) < p := by simpa [Vel] using hp
  refine (integrable_rpow_neg_one_add_norm_sq hdim).congr (Eventually.of_forall fun v => ?_)
  exact Real.rpow_div_two_eq_sqrt _ (by positivity)

private theorem harmonic_minorant (n : ℕ) {p r : ℝ} (hp : p ≤ n + 3) (hr : 1 < r) :
    r⁻¹ ≤ 2 ^ (n + 3) * (r ^ 2 * (r ^ n * Real.sqrt (1 + r ^ 2) ^ (-p))) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have h1 : 1 ≤ Real.sqrt (1 + r ^ 2) := Real.one_le_sqrt.mpr
    (le_add_of_nonneg_right (sq_nonneg _))
  have h2 : Real.sqrt (1 + r ^ 2) ≤ 2 * r :=
    (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
  have hp' : p ≤ ((n + 3 : ℕ) : ℝ) := by push_cast; exact hp
  have h := Real.rpow_le_rpow_of_exponent_le h1 hp'
  rw [Real.rpow_natCast] at h
  have hh := h.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 (n + 3))
  rw [mul_pow, pow_add r] at hh
  rw [Real.rpow_neg (Real.sqrt_nonneg _), ← mul_assoc, ← mul_assoc,
    ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hr0 (by positivity), one_mul]
  exact hh.trans_eq (by ring)

/-- Sharp integrability of the velocity moments of the polynomial tail in `eq:data`. -/
theorem integrable_moment_bracket_rpow_neg_iff (n : ℕ) (p : ℝ) :
    Integrable (fun v : Vel => ‖v‖ ^ n * bracket v ^ (-p)) ↔ (n : ℝ) + 3 < p := by
  constructor
  · intro hi
    by_contra! hp
    have hrad := (integrable_fun_norm_addHaar (volume : Measure Vel)
      (f := fun r : ℝ => r ^ n * Real.sqrt (1 + r ^ 2) ^ (-p))).mp hi
    rw [show Module.finrank ℝ Vel = 3 by simp [Vel]] at hrad
    have htail := hrad.mono_set (Ioi_subset_Ioi (zero_le_one : (0 : ℝ) ≤ 1))
    have hbad : IntegrableOn (fun r : ℝ => r ^ (-1 : ℝ)) (Ioi 1) := by
      refine (htail.integrable.const_mul ((2 : ℝ) ^ (n + 3))).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr1 : 1 < r := hr
      rw [Real.rpow_neg_one, Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hr1.le))]
      exact harmonic_minorant n hp hr1
    exact lt_irrefl _ ((integrableOn_Ioi_rpow_iff zero_lt_one).mp hbad)
  · intro hp
    have ht := integrable_bracket_rpow_neg (show 3 < p - n by linarith)
    refine ht.mono' (by unfold bracket; fun_prop) (Eventually.of_forall fun v => ?_)
    have hv := bracket_pos v
    rw [Real.norm_of_nonneg (by positivity), show -(p - ↑n) = (n : ℝ) + -p by ring,
      Real.rpow_add hv, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_le_bracket v) n)
      (by positivity)

/-- The unweighted velocity integral. -/
theorem integrable_bracket_rpow_neg_iff (p : ℝ) :
    Integrable (fun v : Vel => bracket v ^ (-p)) ↔ 3 < p := by
  simpa using integrable_moment_bracket_rpow_neg_iff 0 p

end Boltzmann
