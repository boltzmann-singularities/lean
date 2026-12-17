module

public import Boltzmann.Conventions
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# The singular rate and its scaling

The function in §1 before `theo:main` contains an extra logarithm when
the radial exponent vanishes. Here `rate_tendsto_atTop` gives the
divergence in `eq:blow`. The bounds `exists_rate_le_rpow` and
`exists_rate_ratio_bound` allow any natural logarithmic multiplicity.
They account for both endpoint logarithms in §2 (`eq:radial`) by a
single power comparison.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Filter Set Real
open scoped Topology

/-- The inverse scale tends to infinity as the remaining time tends to zero. -/
theorem tendsto_one_div_nhdsGT_zero :
    Tendsto (fun u : ℝ => 1 / u) (𝓝[>] 0) atTop := by
  simpa only [one_div] using (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))

/-- Growth of the logarithm that occurs at both endpoints in §2. -/
theorem tendsto_log_one_div_nhdsGT_zero :
    Tendsto (fun u : ℝ => log (1 / u)) (𝓝[>] 0) atTop :=
  tendsto_log_atTop.comp tendsto_one_div_nhdsGT_zero

/-- Divergence of the singular rate, even in the purely logarithmic case. -/
theorem rate_tendsto_atTop (a : ℝ) (n : ℕ) :
    Tendsto (rate a n) (𝓝[>] 0) atTop := by
  have ht : Tendsto (fun u : ℝ => if 0 < a then u ^ (-a) else log (1 / u))
      (𝓝[>] 0) atTop := by
    by_cases ha : 0 < a
    · simp only [ha, ↓reduceIte]
      exact tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos ha)
    · simp only [ha, ↓reduceIte]
      exact tendsto_log_one_div_nhdsGT_zero
  refine tendsto_atTop_mono' _ ?_ ht
  filter_upwards [tendsto_log_one_div_nhdsGT_zero.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop 0)] with u hu hu'
  exact le_mul_of_one_le_left hu' (one_le_pow₀ hu)

/-- Total logarithmic exponent including the radial endpoint. -/
def logOrder (a : ℝ) (n : ℕ) : ℕ := if 0 < a then n else n + 1

/-- A single power-log expression for the two branches of `rate`. -/
theorem rate_eq_log_pow_mul {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (u : ℝ) :
    rate a n u = log (1 / u) ^ logOrder a n * u ^ (-a) := by
  rcases ha.eq_or_lt with h | h
  · subst a
    simp [rate, logOrder, pow_succ]
  · simp [rate, logOrder, h]

/-- The rate is positive before the focus on the open unit interval. -/
theorem rate_pos (a : ℝ) (n : ℕ) {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    0 < rate a n u := by
  have hl : 0 < log (1 / u) := log_pos ((one_lt_div hu).2 hu')
  unfold rate
  split <;> positivity

/-- The rate is nonnegative on the half-open interval used in the integral estimates. -/
theorem rate_nonneg (a : ℝ) (n : ℕ) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    0 ≤ rate a n u := by
  have hl : 0 ≤ log (1 / u) := log_nonneg ((one_le_div hu).2 hu')
  unfold rate
  split <;> positivity

/-- Borel measurability of the rate, including the values outside its physical range. -/
theorem measurable_rate (a : ℝ) (n : ℕ) : Measurable (rate a n) := by
  unfold rate
  by_cases h : 0 < a <;> simp only [h, ↓reduceIte] <;> fun_prop

/-- The rate increases towards the focus. -/
theorem rate_antitoneOn {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    AntitoneOn (rate a n) (Ioc 0 1) := by
  intro h hh u hu hhu
  rw [rate_eq_log_pow_mul ha, rate_eq_log_pow_mul ha]
  have hl := log_nonneg ((one_le_div hu.1).2 hu.2)
  have hm := log_le_log (one_div_pos.mpr hu.1) (one_div_le_one_div_of_le hh.1 hhu)
  exact mul_le_mul (pow_le_pow_left₀ hl hm _)
    (rpow_le_rpow_of_nonpos hh.1 hhu (neg_nonpos.mpr ha))
    (rpow_nonneg hu.1.le _) (pow_nonneg (hl.trans hm) _)

/-- A logarithmic factor can be absorbed into any positive power of the scale ratio.
The constant depends only on the power and the number of logarithms. -/
theorem exists_log_mul_pow_le {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x y : ℝ}, 1 ≤ x → 0 < y → 1 ≤ log y →
      log (x * y) ^ n ≤ C * log y ^ n * x ^ δ := by
  let e := δ / ((n : ℝ) + 1)
  have he : 0 < e := by unfold e; positivity
  have hen : e * n ≤ δ := by
    have hn : (0 : ℝ) < n + 1 := by positivity
    calc
      e * n ≤ e * (n + 1) := mul_le_mul_of_nonneg_left (by linarith) he.le
      _ = δ := div_mul_cancel₀ δ hn.ne'
  refine ⟨(1 + 1 / e) ^ n, by positivity, ?_⟩
  intro x y hx hy hy'
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have hx' := one_le_rpow hx he.le
  have hy0 : 0 ≤ log y := zero_le_one.trans hy'
  have h0 : 0 ≤ log (x * y) := by
    rw [log_mul hxp.ne' hy.ne']
    exact add_nonneg (log_nonneg hx) hy0
  have h : log (x * y) ≤ (1 + 1 / e) * log y * x ^ e := by
    rw [log_mul hxp.ne' hy.ne']
    calc
      log x + log y ≤ x ^ e / e + log y := add_le_add_left (log_le_rpow_div hxp.le he) _
      _ ≤ log y * (x ^ e / e) + log y * x ^ e :=
        add_le_add (le_mul_of_one_le_left (by positivity) hy')
          (le_mul_of_one_le_right hy0 hx')
      _ = (1 + 1 / e) * log y * x ^ e := by ring
  refine (pow_le_pow_left₀ h0 h n).trans ?_
  rw [mul_pow, mul_pow, ← rpow_mul_natCast hxp.le]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hx hen) (by positivity)

/-- The pure logarithm estimate used at the lower-order radial error and in the
finite-`q` test for the rate. -/
theorem exists_log_pow_le {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 1 ≤ x → log x ^ n ≤ C * x ^ δ := by
  obtain ⟨C, hC, h⟩ := exists_log_mul_pow_le hδ n
  refine ⟨C, hC, ?_⟩
  intro x hx
  have h' := h hx (exp_pos 1) (by rw [log_exp])
  rw [log_mul (zero_lt_one.trans_le hx).ne' (exp_pos 1).ne', log_exp, one_pow,
    mul_one] at h'
  exact (pow_le_pow_left₀ (log_nonneg hx) (by linarith : log x ≤ log x + 1) n).trans h'

/-- For every exponent strictly above `a`, that inverse power dominates the rate
on the entire interval `(0,1]`. -/
theorem exists_rate_le_rpow {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : ℝ}, 0 < u → u ≤ 1 → rate a n u ≤ C * u ^ (-b) := by
  obtain ⟨C, hC, h⟩ := exists_log_pow_le (sub_pos.mpr hab) (logOrder a n)
  refine ⟨C, hC, ?_⟩
  intro u hu hu'
  rw [rate_eq_log_pow_mul ha]
  calc
    _ ≤ C * (1 / u) ^ (b - a) * u ^ (-a) :=
      mul_le_mul_of_nonneg_right (h ((one_le_div hu).2 hu')) (rpow_nonneg hu.le _)
    _ = C * u ^ (-b) := by
      rw [one_div, ← rpow_neg_eq_inv_rpow, mul_assoc, ← rpow_add hu]
      ring_nf

/-- For `0 < h ≤ u`, the growth of the rate from scale `u` to scale `h` is bounded
by an arbitrarily small loss in the power, uniformly for `u ≤ exp(-1)`. -/
theorem exists_rate_ratio_bound {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {h u : ℝ}, 0 < h → h ≤ u → 1 ≤ log (1 / u) →
      rate a n h ≤ C * rate a n u * (u / h) ^ b := by
  obtain ⟨C, hC, H⟩ := exists_log_mul_pow_le (sub_pos.mpr hab) (logOrder a n)
  refine ⟨C, hC, ?_⟩
  intro h u hh hhu hu
  have hu0 := hh.trans_le hhu
  have hr : 0 < u / h := div_pos hu0 hh
  have hl := H ((one_le_div hh).2 hhu) (one_div_pos.mpr hu0) hu
  rw [show u / h * (1 / u) = 1 / h by field_simp] at hl
  rw [rate_eq_log_pow_mul ha, rate_eq_log_pow_mul ha]
  calc
    _ ≤ C * log (1 / u) ^ logOrder a n * (u / h) ^ (b - a) * h ^ (-a) :=
      mul_le_mul_of_nonneg_right hl (rpow_nonneg hh.le _)
    _ = C * (log (1 / u) ^ logOrder a n * u ^ (-a)) * (u / h) ^ b := by
      rw [sub_eq_add_neg, rpow_add hr, div_rpow hu0.le hh.le (-a)]
      have hne := (rpow_pos_of_pos hh (-a)).ne'
      field_simp

end Boltzmann
