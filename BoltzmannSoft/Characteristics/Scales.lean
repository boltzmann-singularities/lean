module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Small relative speeds and the dyadic sum

The scalar estimates in §2.1 (`sec:line`) between `eq:line` (2.1) and
`eq:shell` (2.2) are `small_speed_finite` and `small_speed_global_iff`.
The final sum in that section is `dyadic_bound`. The specialisation
`dyadic_profile` uses the logarithmic profile from §1.2. These estimates use p
as a parameter and also apply in Remark 4 (Dimension two). The direct
proof of (2.1) uses a single radial integral. The lemmas here verify
the complementary dyadic argument in the manuscript.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open Finset (range mem_range)

namespace BoltzmannSoft.Scales

/-- A Gaussian carries no more mass on a finite time interval than
the length of that interval. -/
theorem gaussian_time_le {T : ℝ} (hT : 0 ≤ T) (X : ℝ → ℝ) :
    (∫ s in Icc 0 T, Real.exp (-(X s) ^ 2)) ≤ T := by
  calc
    _ ≤ ∫ _s : ℝ in Icc 0 T, (1 : ℝ) := by
      refine setIntegral_mono_of_nonneg (fun _ _ => (Real.exp_pos _).le) ?_
        (integrableOn_const measure_Icc_lt_top.ne)
      exact fun _ _ => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
    _ = T := by rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc,
      sub_zero, max_eq_left hT]

/-- At small relative speeds a finite time cutoff suffices for all p > 0. -/
theorem small_speed_finite {p T : ℝ} (hp : 0 < p) (hT : 0 ≤ T) :
    IntegrableOn (fun r : ℝ => r ^ (p - 1) * min T (1 / r)) (Ioc 0 1) ∧
    (∫ r in Ioc (0 : ℝ) 1, r ^ (p - 1) * min T (1 / r)) ≤ T / p := by
  have hi : IntegrableOn (fun r : ℝ => r ^ (p - 1)) (Ioc 0 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo,
      intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
    linarith
  have hdom : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) 1),
      ‖r ^ (p - 1) * min T (1 / r)‖ ≤ r ^ (p - 1) * T := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have h : 0 < r := hr.1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg h.le _)
  have hm : Measurable (fun r : ℝ => r ^ (p - 1) * min T (1 / r)) := by fun_prop
  refine ⟨(hi.mul_const T).mono' hm.aestronglyMeasurable hdom, ?_⟩
  have h := norm_integral_le_of_norm_le (hi.mul_const T) hdom
  rw [Real.norm_eq_abs, integral_mul_const,
    ← intervalIntegral.integral_of_le (f := fun x : ℝ => x ^ (p - 1)) zero_le_one,
    integral_rpow (Or.inl (by linarith : -1 < p - 1)), sub_add_cancel, Real.one_rpow,
    Real.zero_rpow hp.ne', sub_zero] at h
  exact (le_abs_self _).trans (h.trans_eq (by ring))

/-- Without a time cutoff, the lower endpoint is integrable exactly when p > 1. -/
theorem small_speed_global_iff (p : ℝ) :
    IntegrableOn (fun r : ℝ => r ^ (p - 1) * (1 / r)) (Ioc 0 1) ↔ 1 < p := by
  have he : EqOn (fun r : ℝ => r ^ (p - 1) * (1 / r))
      (fun r => r ^ (p - 1 - 1)) (Ioc 0 1) := by
    intro r hr
    dsimp only
    rw [Real.rpow_sub hr.1 (p - 1) 1, Real.rpow_one, mul_one_div]
  rw [integrableOn_congr_fun he measurableSet_Ioc, integrableOn_Ioc_iff_integrableOn_Ioo,
    intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
  constructor <;> intro h <;> linarith

/-- One term of the dyadic sum after applying (2.2). -/
def dyadicTerm (B : ℝ → ℝ) (p V : ℝ) (j : ℕ) : ℝ :=
  ((2 : ℝ) ^ j) ^ (p - 1) * B (V + 2 ^ j)

private theorem dyadic_le_inv {B : ℝ → ℝ} {p V : ℝ}
    (hB : ∀ x, 0 < x → 0 ≤ B x ∧ B x ≤ x ^ (-p)) (hp : 0 < p) (hV : 0 < V) (j : ℕ) :
    0 ≤ dyadicTerm B p V j ∧ dyadicTerm B p V j ≤ ((1 : ℝ) / 2) ^ j := by
  have hr : 0 < (2 : ℝ) ^ j := by positivity
  have hb := hB _ (add_pos hV hr)
  refine ⟨mul_nonneg (Real.rpow_nonneg hr.le _) hb.1, ?_⟩
  have h := Real.rpow_le_rpow_of_nonpos hr
    (le_add_of_nonneg_left hV.le) (neg_nonpos.mpr hp.le)
  refine (mul_le_mul_of_nonneg_left (hb.2.trans h) (Real.rpow_nonneg hr.le (p - 1))).trans_eq ?_
  rw [← Real.rpow_add hr, show p - 1 + -p = -1 by ring, Real.rpow_neg_one, one_div, inv_pow]

/-- The dyadic tail beginning at index n has mass at most 2 / 2ⁿ. -/
theorem dyadic_split {B : ℝ → ℝ} {p V : ℝ}
    (hB : ∀ x, 0 < x → 0 ≤ B x ∧ B x ≤ x ^ (-p)) (hp : 0 < p) (hV : 0 < V) (n : ℕ) :
    Summable (dyadicTerm B p V) ∧
    (∑' j, dyadicTerm B p V j) ≤ V ^ (-p) *
      (∑ j ∈ range n, ((2 : ℝ) ^ j) ^ (p - 1)) + 2 / (2 : ℝ) ^ n := by
  have hg := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h := dyadic_le_inv hB hp hV
  have hs := Summable.of_nonneg_of_le (fun j => (h j).1) (fun j => (h j).2) hg
  refine ⟨hs, ?_⟩
  rw [← hs.sum_add_tsum_nat_add n, Finset.mul_sum]
  apply add_le_add
  · refine Finset.sum_le_sum fun j _ => ?_
    have hr : 0 < (2 : ℝ) ^ j := by positivity
    rw [dyadicTerm, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hB _ (add_pos hV hr)).2.trans
      (Real.rpow_le_rpow_of_nonpos hV (le_add_of_nonneg_right hr.le)
        (neg_nonpos.mpr hp.le))) (Real.rpow_nonneg hr.le _)
  · refine (((summable_nat_add_iff n).mpr hs).tsum_le_tsum (fun j => (h (j + n)).2)
      ((summable_nat_add_iff n).mpr hg)).trans_eq ?_
    simp_rw [pow_add]
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num), div_pow, one_pow]
    ring

private theorem dyadic_head {p κ V : ℝ} {n : ℕ} (hV : 0 < V) (hκ : κ < 1)
    (hk : κ ≤ p) (hn : ∀ j < n, (2 : ℝ) ^ j ≤ V) :
    V ^ (-p) * (∑ j ∈ range n, ((2 : ℝ) ^ j) ^ (p - 1)) ≤
      V ^ (-κ) * (1 - 2 ^ (κ - 1))⁻¹ := by
  have h := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (sub_neg.mpr hκ)
  have hg := summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) h
  rw [← tsum_geometric_of_lt_one (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hg.sum_le_tsum (range n) (fun _ _ => by positivity)) (Real.rpow_nonneg hV.le (-κ)))
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hr : 0 < (2 : ℝ) ^ j := by positivity
  have hb := Real.rpow_le_rpow hr.le (hn j (mem_range.mp hj)) (sub_nonneg.mpr hk)
  calc
    _ = V ^ (-p) * ((2 : ℝ) ^ j) ^ (p - κ) * ((2 : ℝ) ^ j) ^ (κ - 1) := by
      rw [mul_assoc, ← Real.rpow_add hr, sub_add_sub_cancel]
    _ ≤ V ^ (-p) * V ^ (p - κ) * ((2 : ℝ) ^ j) ^ (κ - 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hV.le _))
        (Real.rpow_nonneg hr.le _)
    _ = _ := by
      rw [← Real.rpow_add hV, show -p + (p - κ) = -κ by ring,
        ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (j : ℝ),
        Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]

/-- The final dyadic estimate in §2.1. The constant is explicit and the
same argument includes the endpoint κ = p when p < 1. -/
theorem dyadic_bound {B : ℝ → ℝ} {p κ V : ℝ}
    (hB : ∀ x, 0 < x → 0 ≤ B x ∧ B x ≤ x ^ (-p)) (hp : 0 < p) (hV : 1 ≤ V)
    (hκ : κ < 1) (hk : κ ≤ p) :
    Summable (dyadicTerm B p V) ∧
    (∑' j, dyadicTerm B p V j) ≤ ((1 - 2 ^ (κ - 1))⁻¹ + 2) * V ^ (-κ) := by
  have hex := pow_unbounded_of_one_lt V (by norm_num : (1 : ℝ) < 2)
  let n := Nat.find hex
  have hn : ∀ j < n, (2 : ℝ) ^ j ≤ V := fun j hj => le_of_not_gt (Nat.find_min hex hj)
  have hnv : V < (2 : ℝ) ^ n := Nat.find_spec hex
  have hv := zero_lt_one.trans_le hV
  obtain ⟨hs, hb⟩ := dyadic_split hB hp hv n
  have ht := Real.rpow_le_rpow_of_exponent_le hV (neg_le_neg hκ.le)
  rw [Real.rpow_neg_one] at ht
  have hl := (one_div_le_one_div_of_le hv hnv.le)
  rw [one_div, one_div] at hl
  refine ⟨hs, hb.trans ?_⟩
  rw [add_mul, mul_comm _ (V ^ (-κ)), div_eq_mul_inv]
  exact add_le_add (dyadic_head hv hκ hk hn) (mul_le_mul_of_nonneg_left (hl.trans ht)
    (by norm_num))

/-- The bound with the exact logarithmic weight B of §1.2. -/
theorem dyadic_profile {p κ V : ℝ} (hp : 0 < p) (hV : 1 ≤ V) (hκ : κ < min 1 p) :
    let B := fun x : ℝ => 1 / (x ^ p * Real.log (Real.exp 1 + x) ^ (9 / 10 : ℝ))
    Summable (dyadicTerm B p V) ∧
    (∑' j, dyadicTerm B p V j) ≤ ((1 - 2 ^ (κ - 1))⁻¹ + 2) * V ^ (-κ) := by
  intro B
  refine dyadic_bound ?_ hp hV (lt_min_iff.mp hκ).1 (lt_min_iff.mp hκ).2.le
  intro x hx
  have hL : 1 ≤ Real.log (Real.exp 1 + x) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (le_add_of_nonneg_right hx.le)
  have hl := Real.one_le_rpow hL (by norm_num : (0 : ℝ) ≤ 9 / 10)
  unfold B
  rw [Real.rpow_neg hx.le, ← one_div]
  exact ⟨div_nonneg zero_le_one (mul_nonneg (Real.rpow_nonneg hx.le _)
    (zero_le_one.trans hl)), one_div_le_one_div_of_le (Real.rpow_pos_of_pos hx _)
      (le_mul_of_one_le_right (Real.rpow_nonneg hx.le _) hl)⟩

end BoltzmannSoft.Scales
