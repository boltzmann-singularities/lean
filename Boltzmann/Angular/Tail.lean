module

public import Boltzmann.Angular.Integral
public import Boltzmann.Angular.Weight

/-!
# Mass away from the pole

For §2 (`eq:slow` (2.2)) the threshold 1/r cuts off a region with mass comparable
to B(r), including the borderline logarithm. `AngularLaw.tail_lower` and
`AngularLaw.tail_upper` treat all three cases, while
`AngularLaw.tail_power_upper` allows the perturbed order used in §3.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.AngularLaw
open MeasureTheory Set Filter
open scoped ENNReal

variable {s : ℝ} {N : Bool} (L : AngularLaw s N)

private theorem power_integral {σ b R : ℝ} (hσ : 0 < σ) (hb : 0 < b) (hR : 0 < R)
    (hle : 1 / R ≤ b) :
    (∫ r in Ioc (1 / R) b, r ^ (-1 - 2 * σ)) =
      (R ^ (2 * σ) - b ^ (-(2 * σ))) / (2 * σ) := by
  rw [← intervalIntegral.integral_of_le hle,
    integral_rpow (Or.inr ⟨by linarith, notMem_uIcc_of_lt (by positivity) hb⟩),
    show -1 - 2 * σ + 1 = -(2 * σ) by ring, one_div, Real.inv_rpow hR.le,
    Real.rpow_neg hR.le, inv_inv, div_neg, ← neg_div, neg_sub]

private theorem log_integral {b R : ℝ} (hb : 0 < b) (hR : 0 < R) (hle : 1 / R ≤ b) :
    (∫ r in Ioc (1 / R) b, r ^ (-1 - 2 * (0 : ℝ))) = Real.log R + Real.log b := by
  simp only [mul_zero, sub_zero, Real.rpow_neg_one]
  rw [← intervalIntegral.integral_of_le hle, integral_inv_of_pos (by positivity) hb,
    Real.log_div hb.ne' (by positivity), one_div, Real.log_inv]
  ring

/-- Any positive finite cutoff law has positive mass on an angular interval
bounded away from zero, regardless of how it is distributed. -/
theorem cutoff_positive_interval (A : AngularLaw s false) :
    ∃ a : ℝ, 0 < a ∧ 0 < A.μ.real (Ioc a 1) := by
  have hm : 0 < A.μ univ := by rw [A.μ_univ]; exact (A.cutoff rfl).2.1
  let D (n : ℕ) := Ioc (1 / ((n : ℝ) + 1)) (1 : ℝ)
  have heq : (⋃ n, D n) =ᵐ[A.μ] univ := by
    filter_upwards [A.ae_mem] with r hr
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr.1
    exact iff_of_true (mem_iUnion.mpr ⟨n, hn, hr.2⟩) (mem_univ _)
  rw [← measure_congr heq] at hm
  have hex : ∃ n, A.μ (D n) ≠ 0 := by
    by_contra! h
    exact hm.ne' (measure_iUnion_null h)
  obtain ⟨n, hn⟩ := hex
  exact ⟨_, by positivity, ENNReal.toReal_pos hn (measure_ne_top _ _)⟩

/-- In condition (N), the near-zero part of the angular mass controls a
truncated power integral from below. -/
theorem lower_mass (A : AngularLaw s true) :
    ∃ b ∈ Ioc (0 : ℝ) 1, ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ, 0 < a →
      c * (∫ r in Ioc a b, r ^ (-1 - 2 * s)) ≤ A.μ.real (Ioc a 1) := by
  obtain ⟨r₀, hr₀, c, C, hc, _, h⟩ := A.density_bounds
  obtain ⟨_, _, ho⟩ := A.outer_mass le_rfl
  let b := r₀ / 2
  have hb : 0 < b := half_pos hr₀.1
  have hb' : b < r₀ := half_lt_self hr₀.1
  have hb1 := hb'.le.trans hr₀.2
  refine ⟨b, ⟨hb, hb1⟩, c, hc, fun a ha => ?_⟩
  have hs : Ioc a b ⊆ Ioc a 1 := Ioc_subset_Ioc_right hb1
  have sub : Ioc a b ⊆ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc ha.le hb1
  have hp : IntegrableOn (fun r => c * r ^ (-1 - 2 * s)) (Ioc a b) :=
    (intervalIntegral.intervalIntegrable_rpow (μ := volume) (r := -1 - 2 * s)
      (Or.inr (notMem_uIcc_of_lt ha hb))).1.const_mul c
  refine le_trans ?_ (measureReal_mono (μ := A.μ) hs (A.finite_outer ha).ne)
  rw [← integral_const_mul, A.real_eq measurableSet_Ioc sub]
  apply integral_mono_ae hp ((ho a ha).1.mono_set hs)
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae_restrict_of_subset sub h] with r hr h'
  exact h'.2 (hr.2.trans_lt hb')

/-- Power upper bound on the tail, with the option to enlarge the exponent
as in the logarithmic part of `lem:geometry`. -/
theorem tail_power_upper (A : AngularLaw s true) {σ : ℝ} (hσ : s ≤ σ) (hσ' : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → A.μ.real (Ioc (1 / R) 1) ≤ C * R ^ (2 * σ) := by
  obtain ⟨K, hK, h⟩ := A.outer_mass hσ
  refine ⟨K / (2 * σ), by positivity, fun R hR => ?_⟩
  by_cases hle : 1 / R ≤ 1
  · refine (h _ (by positivity : 0 < 1 / R)).2.trans ?_
    rw [power_integral hσ' zero_lt_one hR hle, Real.one_rpow, div_mul_eq_mul_div,
      ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sub_le_self _ zero_le_one) hK.le) (by positivity)
  · rw [Ioc_eq_empty_of_le (le_of_not_ge hle), measureReal_empty]
    positivity


/-- The portion of angular measure above 1/R has mass at most a constant
times the scale B(R) in `eq:slow`. -/
theorem tail_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R →
      L.μ.real (Icc (1 / R) 1) ≤ C * slowWeight s N R := by
  cases N with
  | false =>
    have hm : 0 < L.μ univ := by rw [L.μ_univ]; exact (L.cutoff rfl).2.1
    refine ⟨L.μ.real univ, ENNReal.toReal_pos hm.ne' (measure_ne_top _ _), fun R _ => ?_⟩
    have hw : slowWeight s false R = 1 := by
      rw [(L.cutoff rfl).1, slowWeight_cutoff]
    rw [hw, mul_one]
    exact measureReal_mono (subset_univ _)
  | true =>
    rcases L.s_nonneg.eq_or_lt with hs | hs
    · subst s
      obtain ⟨K, hK, h⟩ := L.outer_mass (le_refl (0 : ℝ))
      refine ⟨K, hK, fun R hR => ?_⟩
      rw [← measureReal_congr Ioc_ae_eq_Icc]
      by_cases hle : 1 / R ≤ 1
      · refine (h _ (by positivity : 0 < 1 / R)).2.trans ?_
        rw [log_integral zero_lt_one hR hle, Real.log_one, add_zero, slowWeight_log]
        exact mul_le_mul_of_nonneg_left (Real.log_le_log hR (by linarith)) hK.le
      · rw [Ioc_eq_empty_of_le (le_of_not_ge hle), measureReal_empty]
        exact mul_nonneg hK.le (slowWeight_pos _ _ hR.le).le
    · obtain ⟨K, hK, h⟩ := L.tail_power_upper le_rfl hs
      refine ⟨K, hK, fun R hR => ?_⟩
      rw [← measureReal_congr Ioc_ae_eq_Icc, slowWeight_power hs]
      exact (h R hR).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hR.le (slow_sqrt_lower _).2 (by positivity)) hK.le)

private theorem lower_noncutoff (A : AngularLaw s true) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℝ in atTop,
      c * slowWeight s true R ≤ A.μ.real (Icc (1 / R) 1) := by
  obtain ⟨b, hb, c, hc, h⟩ := A.lower_mass
  rcases A.s_nonneg.eq_or_lt with hs | hs
  · subst s
    refine ⟨c / 16, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (1 / b),
      Real.tendsto_log_atTop.eventually_ge_atTop (-2 * Real.log b)] with R hr hr' hl
    have hR : 0 < R := by linarith
    have hle := (one_div_le hR hb.1).mpr hr'
    rw [← measureReal_congr Ioc_ae_eq_Icc]
    refine le_trans ?_ (h _ (by positivity : 0 < 1 / R))
    rw [log_integral hb.1 hR hle, div_mul_eq_mul_div, mul_div_assoc]
    have hw := (slowWeight_bounds (show 0 ≤ (0 : ℝ) from le_rfl) (by norm_num) true hr).2
    simp [nu] at hw
    exact mul_le_mul_of_nonneg_left (by linarith) hc.le
  · refine ⟨c / (16 * (2 * s)), by positivity, ?_⟩
    have h2 : 0 < 2 * s := by positivity
    filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (1 / b),
      (tendsto_rpow_atTop h2).eventually_ge_atTop (2 * b ^ (-(2 * s)))] with R hr hr' hl
    have hR : 0 < R := by linarith
    have hle := (one_div_le hR hb.1).mpr hr'
    rw [← measureReal_congr Ioc_ae_eq_Icc]
    refine le_trans ?_ (h _ (by positivity : 0 < 1 / R))
    rw [power_integral hs hb.1 hR hle, div_mul_eq_mul_div, mul_div_assoc, ← div_div]
    have hw := (slowWeight_bounds hs.le A.s_lt true hr).2
    simp [nu, hs.ne'] at hw
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) h2.le) hc.le

/-- Quantitative lower bound for the mass of the interval needed to give
the sign of the slow term after `eq:slow`. -/
theorem tail_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℝ in atTop,
      c * slowWeight s N R ≤ L.μ.real (Icc (1 / R) 1) := by
  cases N with
  | true => exact L.lower_noncutoff
  | false =>
    obtain ⟨a, ha, hm⟩ := L.cutoff_positive_interval
    refine ⟨_, hm, ?_⟩
    filter_upwards [eventually_ge_atTop (1 / a)] with R hr
    have hR : 0 < R := lt_of_lt_of_le (by positivity) hr
    have hw : slowWeight s false R = 1 := by
      rw [(L.cutoff rfl).1, slowWeight_cutoff]
    rw [hw, mul_one, ← measureReal_congr (Ioc_ae_eq_Icc (a := 1 / R))]
    exact measureReal_mono (Ioc_subset_Ioc_left ((one_div_le hR ha).mpr hr))

end Boltzmann.AngularLaw
