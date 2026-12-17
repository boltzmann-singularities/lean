module

public import Boltzmann.Angular.Regularisation
public import Boltzmann.Angular.Tail

/-!
# Integrated cancellation scale

In §2 (`eq:slow` (2.2)) angular differences have a quadratic factor on small
jumps and a bounded factor on large jumps. `AngularLaw.min_bound` proves
the integral bound on their minimum. `AngularLaw.cost_bound` includes the
additional quadratic term from the Jacobian, including at r = 0.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open MeasureTheory Set Filter

/-- Sum of the Jacobian and averaged Taylor factors in `eq:slow`. -/
def angularCost (r ρ : ℝ) : ℝ := ρ ^ 2 + min 1 ((r * ρ) ^ 2)

/-- The angular cost is nonnegative on the whole real line. -/
theorem angularCost_nonneg (r ρ : ℝ) : 0 ≤ angularCost r ρ :=
  add_nonneg (sq_nonneg _) (le_min zero_le_one (sq_nonneg _))

/-- A single comparison controls both powers in the angular integral. -/
theorem slowWeight_dominates {s : ℝ} (hs : 0 ≤ s) (N : Bool) {r : ℝ} (hr : 0 ≤ r) :
    1 ≤ (1 + 1 / Real.log 2) * slowWeight s N r ∧
    r ^ (2 * s) ≤ (1 + 1 / Real.log 2) * slowWeight s N r := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₁ : 1 ≤ (1 + 1 / Real.log 2) * Real.log (2 + r) ^ nu N s := by
    unfold nu
    split
    · rw [pow_one]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ 2 + r))
        (by positivity : 0 ≤ 1 + 1 / Real.log 2))
      rw [add_mul, one_mul, div_mul_cancel₀ _ hl.ne']
      linarith
    · rw [pow_zero, mul_one]
      exact le_add_of_nonneg_right (by positivity)
  have h₂ : Real.sqrt (1 + r ^ 2) ^ (2 * s) ≤
      (1 + 1 / Real.log 2) * slowWeight s N r := by
    rw [slowWeight, mul_left_comm]
    exact le_mul_of_one_le_right (by positivity) h₁
  exact ⟨(Real.one_le_rpow (slow_sqrt_lower r).1 (by positivity)).trans h₂,
    (Real.rpow_le_rpow hr (slow_sqrt_lower r).2 (by positivity)).trans h₂⟩

namespace AngularLaw

variable {s : ℝ} {N : Bool} (L : AngularLaw s N)

/-- The minimum in the proof of `eq:slow` is integrable for every radius. -/
theorem integrable_min (r : ℝ) : Integrable (fun ρ : ℝ => min 1 ((r * ρ) ^ 2)) L.μ := by
  apply (L.integrable_sq.const_mul (r ^ 2)).mono' (by fun_prop)
  filter_upwards with ρ
  change ‖min 1 ((r * ρ) ^ 2)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (sq_nonneg _)), mul_pow]
  exact min_le_right _ _

/-- Decomposition at ρ = 1/r. No term with infinite angular mass occurs. -/
theorem min_integral_eq {r : ℝ} (hr : 0 < r) :
    (∫ ρ, min 1 ((r * ρ) ^ 2) ∂L.μ) =
      (∫ ρ in Ioc 0 (1 / r), (r * ρ) ^ 2 ∂L.μ) + L.μ.real (Icc (1 / r) 1) := by
  have hs : Integrable (fun ρ : ℝ => (r * ρ) ^ 2) L.μ := by
    simpa only [mul_pow] using L.integrable_sq.const_mul (r ^ 2)
  have ho : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc (1 / r) 1) L.μ :=
    integrableOn_const (L.finite_outer (by positivity)).ne
  have ht := hs.indicator (measurableSet_Ioc (a := 0) (b := 1 / r))
  have hu := ho.integrable_indicator measurableSet_Ioc
  have heq : (fun ρ : ℝ => min 1 ((r * ρ) ^ 2)) =ᵐ[L.μ]
      fun ρ => (Ioc 0 (1 / r)).indicator (fun x => (r * x) ^ 2) ρ +
        (Ioc (1 / r) 1).indicator (fun _ : ℝ => (1 : ℝ)) ρ := by
    filter_upwards [L.ae_mem] with ρ hρ
    rcases le_or_gt ρ (1 / r) with hl | hl
    · have hm := (le_div_iff₀' hr).mp hl
      have hn := mul_nonneg hr.le hρ.1.le
      rw [indicator_of_mem (show ρ ∈ Ioc 0 (1 / r) from ⟨hρ.1, hl⟩),
        indicator_of_notMem (show ρ ∉ Ioc (1 / r) 1 from fun h => hl.not_gt h.1), add_zero,
        min_eq_right (by nlinarith)]
    · have hm := (div_lt_iff₀' hr).mp hl
      rw [indicator_of_notMem (show ρ ∉ Ioc 0 (1 / r) from fun h => hl.not_ge h.2),
        indicator_of_mem (show ρ ∈ Ioc (1 / r) 1 from ⟨hl, hρ.2⟩), zero_add,
        min_eq_left (by nlinarith)]
  rw [integral_congr_ae heq, integral_add ht hu, integral_indicator measurableSet_Ioc,
    integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_congr (Ioc_ae_eq_Icc (a := 1 / r))]


/-- Integrated bound on the minimum in `eq:slow`, uniform down to radius zero. -/
theorem min_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r →
      (∫ ρ, min 1 ((r * ρ) ^ 2) ∂L.μ) ≤ C * slowWeight s N r := by
  cases N with
  | false =>
    have hm : 0 < L.μ univ := by rw [L.μ_univ]; exact (L.cutoff rfl).2.1
    refine ⟨L.μ.real univ, ENNReal.toReal_pos hm.ne' (measure_ne_top _ _), fun r _ => ?_⟩
    have hw : slowWeight s false r = 1 := by
      rw [(L.cutoff rfl).1, slowWeight_cutoff]
    rw [hw, mul_one]
    have hint := integral_mono (L.integrable_min r) (integrable_const (1 : ℝ))
      (fun _ => min_le_left _ _)
    simpa [integral_const] using hint
  | true =>
    obtain ⟨K, hK, h⟩ := L.small (le_refl s) L.s_lt
    obtain ⟨B, hB, h'⟩ := L.tail_upper
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨K * (1 + 1 / Real.log 2) + B, by positivity, fun r hr => ?_⟩
    rcases hr.eq_or_lt with hr | hr
    · subst r
      simp
      exact mul_nonneg (by positivity) (slowWeight_pos s true le_rfl).le
    rw [L.min_integral_eq hr, add_mul]
    refine add_le_add ?_ (h' r hr)
    have hs := h (μ := L.μ) le_rfl hr.le zero_lt_one (Ioc 0 (1 / r))
      (fun _ hρ => ⟨hρ.1, (le_div_iff₀' hr).mp hρ.2⟩)
    rw [Real.one_rpow, mul_one] at hs
    rw [mul_assoc]
    exact hs.trans (mul_le_mul_of_nonneg_left (slowWeight_dominates L.s_nonneg true hr.le).2 hK.le)

/-- The complete cancellation cost is integrable. -/
theorem integrable_cost (r : ℝ) : Integrable (angularCost r) L.μ :=
  L.integrable_sq.add (L.integrable_min r)

/-- Integrated version of the cancellation estimate, including the difference
between the Jacobian and one at zero relative velocity. -/
theorem cost_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r →
      (∫ ρ, angularCost r ρ ∂L.μ) ≤ C * slowWeight s N r := by
  obtain ⟨K, hK, h⟩ := L.min_bound
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : 0 ≤ ∫ ρ, ρ ^ 2 ∂L.μ := integral_nonneg (fun _ => sq_nonneg _)
  refine ⟨(∫ ρ, ρ ^ 2 ∂L.μ) * (1 + 1 / Real.log 2) + K, by positivity, fun r hr => ?_⟩
  unfold angularCost
  rw [integral_add L.integrable_sq (L.integrable_min r), add_mul, mul_assoc]
  exact add_le_add (le_mul_of_one_le_right hq (slowWeight_dominates L.s_nonneg N hr).1) (h r hr)

end AngularLaw
end Boltzmann
