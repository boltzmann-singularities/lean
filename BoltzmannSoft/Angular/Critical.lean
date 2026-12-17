module

public import BoltzmannSoft.Angular.Euclidean
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Logarithmic growth of radial mass

In §2.2, `eq:log` (2.6), the middle annulus 2 ≤ r ≤ 1/|1−t| has mass bounded by a
constant times log(1/|1−t|)^(1−q). Theorems `annulus_bound` and `profile_annulus`
use its exact antiderivative. The one-dimensional calculation is adapted from the
focusing formalisation, Singularity.Rate.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set

namespace BoltzmannSoft.Critical

/-- Critical radial density after including the polar Jacobian. -/
def mass (r : ℝ) : ℝ := 1 / (r * log r ^ (9 / 10 : ℝ))

/-- The critical radial density is integrable on each fixed annulus. -/
theorem mass_integrable (R : ℝ) : IntegrableOn mass (Icc 2 R) := by
  have hr (r : ℝ) (h : r ∈ Icc 2 R) : 1 < r := lt_of_lt_of_le (by norm_num) h.1
  have hℓ : ContinuousOn log (Icc 2 R) :=
    continuousOn_id.log fun r h => (zero_lt_one.trans (hr r h)).ne'
  have h : ContinuousOn mass (Icc 2 R) := by
    refine continuousOn_const.div
      (continuousOn_id.mul (hℓ.rpow_const fun _ _ => Or.inr (by norm_num : (0 : ℝ) ≤ 9 / 10))) ?_
    intro r h
    exact (mul_pos (zero_lt_one.trans (hr r h)) (Real.rpow_pos_of_pos (log_pos (hr r h)) _)).ne'
  exact h.integrableOn_Icc

/-- Exact evaluation of the radial integral in §2.2. -/
theorem mass_integral {R : ℝ} (hR : 2 ≤ R) :
    (∫ r in (2 : ℝ)..R, mass r) =
      log R ^ (1 / 10 : ℝ) / (1 / 10) - log 2 ^ (1 / 10 : ℝ) / (1 / 10) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => log r ^ (1 / 10 : ℝ) /
    (1 / 10)) ?_ ((intervalIntegrable_iff_integrableOn_Icc_of_le hR).mpr
      (mass_integrable R))
  intro r hr
  rw [uIcc_of_le hR] at hr
  have hr₁ : 1 < r := lt_of_lt_of_le (by norm_num) hr.1
  have hr₀ := zero_lt_one.trans hr₁
  have hl := log_pos hr₁
  have h := ((Real.hasDerivAt_log hr₀.ne').rpow_const (p := 1 / 10)
    (Or.inl hl.ne')).div_const (1 / 10)
  rw [show (1 / 10 : ℝ) - 1 = -(9 / 10) by norm_num, Real.rpow_neg hl.le,
    show r⁻¹ * (1 / 10) * (log r ^ (9 / 10 : ℝ))⁻¹ / (1 / 10) = mass r by
      unfold mass; ring] at h
  exact h

variable {n : ℕ}

local notation "E" => Isotropy.Space n

/-- Surface area of the unit sphere expressed using ball volume. -/
def area (n : ℕ) : ℝ := n * volume.real (Metric.ball (0 : Isotropy.Space n) 1)

/-- Nonnegative polar Jacobian factor. -/
theorem area_nonneg (n : ℕ) : 0 ≤ area n :=
  mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg

/-- The radial annulus integrand before multiplication by its Jacobian. -/
def annulus (n : ℕ) (R r : ℝ) : ℝ := (Icc (2 : ℝ) R).indicator mass r / r ^ (n - 1)

/-- Integrability of the annular majorant and reduction to its radial integral. -/
theorem annulus_integral [NeZero n] {R : ℝ} (hR : 2 ≤ R) :
    Integrable (fun w : E => annulus n R ‖w‖) ∧
      (∫ w : E, annulus n R ‖w‖) = area n * ∫ r in (2 : ℝ)..R, mass r := by
  have hsub : Icc (2 : ℝ) R ⊆ Ioi 0 := fun _ h => lt_of_lt_of_le (by norm_num) h.1
  have hd : Module.finrank ℝ E = n := by simp [Isotropy.Space]
  have he : EqOn (fun r : ℝ => r ^ (n - 1) * annulus n R r)
      ((Icc (2 : ℝ) R).indicator mass) (Ioi 0) := by
    intro r hr
    have hp : 0 < r := hr
    unfold annulus
    field_simp
  rw [integrable_fun_norm_addHaar (volume : Measure E) (f := annulus n R),
    integral_fun_norm_addHaar (volume : Measure E) (annulus n R), hd]
  simp only [smul_eq_mul, nsmul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi he, setIntegral_indicator measurableSet_Icc,
    inter_eq_self_of_subset_right hsub, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hR]
  refine ⟨?_, by unfold area; ring⟩
  have hi : IntegrableOn ((Icc (2 : ℝ) R).indicator mass) (Ioi 0) := by
    rw [integrableOn_indicator_iff measurableSet_Icc.nullMeasurableSet,
      inter_eq_self_of_subset_left hsub]
    exact mass_integrable R
  exact hi.congr_fun he.symm measurableSet_Ioi

/-- Nonnegativity on the entire velocity space, with zero extension. -/
theorem annulus_nonneg (R r : ℝ) : 0 ≤ annulus n R r := by
  unfold annulus
  by_cases h : r ∈ Icc 2 R
  · rw [indicator_of_mem h]
    have hr : 1 < r := lt_of_lt_of_le (by norm_num) h.1
    have hp := zero_lt_one.trans hr
    have hl := log_pos hr
    unfold mass
    positivity
  rw [indicator_of_notMem h, zero_div]

/-- The annular integral has at most the desired logarithmic growth,
even when the radius is too small for the annulus to be nonempty. -/
theorem annulus_bound [NeZero n] {R : ℝ} (hR : 1 ≤ R) :
    Integrable (fun u : E => annulus n R ‖u‖) ∧
      (∫ u : E, annulus n R ‖u‖) ≤ 10 * area n * log R ^ (1 - 9 / 10 : ℝ) := by
  rcases le_or_gt 2 R with h | h
  · obtain ⟨hi, he⟩ := annulus_integral (n := n) h
    refine ⟨hi, ?_⟩
    rw [he, mass_integral h, show (1 : ℝ) - 9 / 10 = 1 / 10 by norm_num]
    have hp : 0 ≤ area n * log 2 ^ (1 / 10 : ℝ) :=
      mul_nonneg (area_nonneg n) (Real.rpow_nonneg (log_nonneg (by norm_num)) _)
    linarith only [hp]
  have he : ∀ u : E, annulus n R ‖u‖ = 0 := by
    intro u
    rw [annulus, indicator_of_notMem (show ‖u‖ ∉ Icc 2 R from fun a => h.not_ge (a.1.trans a.2)),
      zero_div]
  simp only [he, integral_zero]
  refine ⟨integrable_zero _ _ _, ?_⟩
  exact mul_nonneg (mul_nonneg (by norm_num) (area_nonneg n)) (Real.rpow_nonneg (log_nonneg hR) _)

/-- At large velocities the speed and polynomial tail give a critical
power r^(-n), retaining the logarithmic weight throughout the annulus. -/
theorem profile_annulus [NeZero n] {r A γ p R : ℝ} (h : r ∈ Icc 2 R) (ha : r ≤ A)
    (hp : 0 < p) (hd : p = (n : ℝ) + γ) :
    r ^ γ * (1 / (A ^ p * log (exp 1 + A) ^ (9 / 10 : ℝ))) ≤ annulus n R r := by
  have hr : 1 < r := lt_of_lt_of_le (by norm_num) h.1
  have h0 := zero_lt_one.trans hr
  have hl := log_pos hr
  have hA := h0.trans_le ha
  have he := ha.trans (le_add_of_nonneg_left (exp_pos 1).le)
  have hL := log_pos (hr.trans_le he)
  have hb := Real.rpow_le_rpow h0.le ha hp.le
  have hℓ := Real.rpow_le_rpow hl.le (log_le_log h0 he) (by norm_num : (0 : ℝ) ≤ 9 / 10)
  rw [annulus, indicator_of_mem h, mass, mul_one_div, div_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul hb hℓ (by positivity) (by positivity))
  rw [hd, Real.rpow_add h0, Real.rpow_natCast,
    show r ^ n = r ^ (n - 1) * r by
      rw [← pow_succ, Nat.sub_add_cancel (NeZero.pos n)]]
  ring

/-- The polynomial estimate suffices outside the transition radius. -/
theorem profile_exterior {r A γ p : ℝ} (hr : 0 < r) (ha : r ≤ A)
    (hp : 0 < p) (hd : p = (n : ℝ) + γ) (hL : 1 ≤ log (exp 1 + A)) :
    r ^ γ * (1 / (A ^ p * log (exp 1 + A) ^ (9 / 10 : ℝ))) ≤ 1 / r ^ n := by
  have hA := hr.trans_le ha
  have hl := zero_lt_one.trans_le hL
  have hb := Real.rpow_le_rpow hr.le ha hp.le
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine le_trans (le_of_eq ?_) (hb.trans (le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow hL (by norm_num : (0 : ℝ) ≤ 9 / 10))))
  rw [hd, Real.rpow_add hr, Real.rpow_natCast, mul_comm]

end BoltzmannSoft.Critical
