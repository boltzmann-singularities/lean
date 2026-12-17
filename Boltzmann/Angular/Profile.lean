module

public import Boltzmann.Angular.Phase
public import Boltzmann.Data.Analytic

/-!
# The strict sign for the free profile

At the origin and t ≤ 1, the profile in `eq:data` (1.2) is bounded by its central
value times the velocity tail. The same ratio estimate holds for the
Schwartz approximants. `Angular.profile_increment_explicit` keeps the
factor 1 − 2^{−(p−3−γ)/2} after `eq:slow`. The uniform version
`Angular.profile_increment_le` gives an absolute gap ε/8 on ρ ≥ 1/r.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Angular

open MeasureTheory Set Filter
open scoped RealInnerProductSpace

variable {p γ s t ε r ρ R : ℝ} {N : Bool} {g : Gas}

/-- The two profiles of §1 and the final corollary. -/
def IsProfile (p ε : ℝ) (g : Gas) : Prop :=
  g = free p ε ∨ ∃ R : ℝ, 2 ≤ R ∧ g = truncated p ε R

/-- Smoothness of a fixed time slice of either profile. -/
theorem IsProfile.smooth (hg : IsProfile p ε g) (t : ℝ) : ContDiff ℝ 2 (slice g t) := by
  have ha : AnalyticOnNhd ℝ (fun z : ℝ × Vel × Vel => g z.1 z.2.1 z.2.2) univ := by
    rcases hg with rfl | ⟨R, _, rfl⟩
    · exact free_analytic p ε
    · exact truncated_analytic p ε R
  have h := (contDiff_omega_iff_analyticOnNhd.mpr ha).comp
    ((contDiff_const (c := t)).prodMk (contDiff_id (E := Vel × Vel)))
  exact h.of_le (by simp)

/-- The free central value is exactly ε. -/
theorem free_centre (p ε t : ℝ) : free p ε t 0 0 = ε := by
  simp [free, Y, bracket]

/-- The truncated central value is a fixed fraction of ε, uniformly for R ≥ 2. -/
theorem IsProfile.centre (hg : IsProfile p ε g) (hε : 0 < ε) (t : ℝ) :
    ε / 2 ≤ g t 0 0 := by
  rcases hg with rfl | ⟨R, hR, rfl⟩
  · rw [free_centre]
    linarith
  · rw [truncated, free_centre, bracket_sq, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
    have hR' : 0 < R ^ 2 := by nlinarith
    have h : -(1 : ℝ) / R ^ 2 ≥ -1 / 2 := by
      rw [ge_iff_le, div_le_div_iff₀ (by norm_num) hR']
      nlinarith
    have he : 1 / 2 ≤ Real.exp (-1 / R ^ 2) := by
      linarith [Real.add_one_le_exp (-1 / R ^ 2)]
    linarith [mul_le_mul_of_nonneg_right he hε.le]

/-- Before focusing the tilted exponential at x = 0 is no greater than one. -/
theorem free_at_zero_le (p : ℝ) (hε : 0 < ε) (ht : t ≤ 1) (q : Vel) :
    free p ε t 0 q ≤ ε * bracket q ^ (-p) := by
  rw [free, Y, zero_add]
  have hA : 0 ≤ tilt p := Real.sqrt_nonneg _
  have hτ := sub_nonneg.mpr ht
  have hV := bracket_pos q
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  exact sub_nonpos.mpr (le_trans (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

/-- The ratio to the centre, uniformly for the original and truncated data. -/
theorem IsProfile.ratio (hg : IsProfile p ε g) (hε : 0 < ε) (ht : t ≤ 1) (q : Vel) :
    g t 0 q ≤ g t 0 0 * bracket q ^ (-p) := by
  rcases hg with rfl | ⟨R, _, rfl⟩
  · rw [free_centre]
    exact free_at_zero_le p hε ht q
  · rw [truncated, truncated, free_centre, mul_assoc]
    exact mul_le_mul (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (by rw [bracket_sq, bracket_sq, norm_zero]; nlinarith [sq_nonneg ‖q‖]) (sq_nonneg R)))
      (free_at_zero_le p hε ht q) (free_pos p hε _ _ _).le (Real.exp_nonneg _)

/-- The full decay exponent left after absorbing the angular Jacobian
in the velocity tail, as in the display after `eq:slow`. -/
theorem jacobian_tail_exponent (hp : Parameters p γ s N) (hρ : 0 ≤ ρ) {q : Vel}
    (hq : ρ ≤ ‖q‖) :
    jacobian γ ρ * bracket q ^ (-p) ≤ bracket q ^ (-(p - 3 - γ)) := by
  have hq' : Real.sqrt (1 + ρ ^ 2) ≤ bracket q :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hv := bracket_pos q
  have hj : jacobian γ ρ ≤ bracket q ^ (3 + γ) :=
    Real.rpow_le_rpow (Real.sqrt_nonneg _) hq' (by linarith [hp.γ_gt])
  refine (mul_le_mul_of_nonneg_right hj (Real.rpow_nonneg hv.le _)).trans_eq ?_
  rw [← Real.rpow_add hv, show 3 + γ + -p = -(p - 3 - γ) by ring]

/-- The tail beats the angular Jacobian by at least one power of the
velocity bracket. -/
theorem jacobian_tail_le (hp : Parameters p γ s N) (hρ : 0 ≤ ρ) {q : Vel}
    (hq : ρ ≤ ‖q‖) :
    jacobian γ ρ * bracket q ^ (-p) ≤ (bracket q)⁻¹ := by
  refine (jacobian_tail_exponent hp hρ hq).trans ?_
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_bracket _) (by linarith [hp.p_gt, hp.γ_le])

/-- Even for the truncated profiles the explicit tail coefficient
times the central value dominates ε/8, uniformly for R ≥ 2. -/
theorem IsProfile.centre_gap (hg : IsProfile p ε g) (hp : Parameters p γ s N)
    (hε : 0 < ε) (t : ℝ) :
    ε / 8 ≤ g t 0 0 * (1 - (2 : ℝ) ^ (-(p - 3 - γ) / 2)) := by
  have h : (2 : ℝ) ^ (-(p - 3 - γ) / 2) ≤ 3 / 4 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show -(p - 3 - γ) / 2 ≤ -(1 / 2) by linarith [hp.p_gt, hp.γ_le])).trans ?_
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
      inv_le_iff_one_le_mul₀ (Real.sqrt_pos.2 (by norm_num))]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hc := hg.centre hε t
  have hc' : 0 ≤ g t 0 0 := by linarith
  linarith [mul_le_mul_of_nonneg_left h hc']

private theorem profile_pointwise (hp : Parameters p γ s N) (hg : IsProfile p ε g)
    (hε : 0 < ε) (ht : t ≤ 1) (hr : 1 ≤ r) (hρ : ρ ∈ Ioc (0 : ℝ) 1)
    {q : Vel} (hq : ‖q‖ = r * ρ) :
    jacobian γ ρ * g t 0 q - g t 0 0 ≤ (Icc (1 / r) 1).indicator
        (fun _ => -(g t 0 0 * (1 - (2 : ℝ) ^ (-(p - 3 - γ) / 2)))) ρ := by
  have hq' : ρ ≤ ‖q‖ := by
    rw [hq]
    exact le_mul_of_one_le_left hρ.1.le hr
  have hc := hg.centre hε t
  have hc' : 0 ≤ g t 0 0 := by linarith
  have hj := zero_le_one.trans (jacobian_bounds hp.γ_gt hp.γ_le hρ).1
  have h : jacobian γ ρ * g t 0 q ≤ g t 0 0 * bracket q ^ (-(p - 3 - γ)) := by
    refine (mul_le_mul_of_nonneg_left (hg.ratio hε ht q) hj).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (jacobian_tail_exponent hp hρ.1.le hq') hc'
  by_cases hb : ρ ∈ Icc (1 / r) 1
  · rw [indicator_of_mem hb]
    have hn : 1 ≤ ‖q‖ := by
      rw [hq]
      exact (div_le_iff₀' (zero_lt_one.trans_le hr)).mp hb.1
    have hv : bracket q ^ (-(p - 3 - γ)) ≤ (2 : ℝ) ^ (-(p - 3 - γ) / 2) := by
      have hbase : Real.sqrt 2 ≤ bracket q :=
        Real.sqrt_le_sqrt (by nlinarith)
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) hbase
        (by linarith [hp.p_gt, hp.γ_le] : -(p - 3 - γ) ≤ 0)).trans_eq ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num),
        show 1 / 2 * -(p - 3 - γ) = -(p - 3 - γ) / 2 by ring]
    linarith only [h, mul_le_mul_of_nonneg_left hv hc']
  · rw [indicator_of_notMem hb]
    have hv : bracket q ^ (-(p - 3 - γ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket q) (by linarith [hp.p_gt, hp.γ_le])
    exact sub_nonpos.mpr (h.trans (mul_le_of_le_one_right hc' hv))

/-- The explicit sign after `eq:slow` before integration in ρ. -/
theorem profile_increment_explicit (hp : Parameters p γ s N) (hg : IsProfile p ε g)
    (hε : 0 < ε) (ht : t ≤ 1) (hr : 1 ≤ r) (hρ : ρ ∈ Ioc (0 : ℝ) 1) (e : Vel) :
    increment γ (slice g t) (0, 0) r e ρ ≤
      (Icc (1 / r) 1).indicator
        (fun _ => -(g t 0 0 * (1 - (2 : ℝ) ^ (-(p - 3 - γ) / 2)))) ρ := by
  have h := integrable_average (hg.smooth t).continuous (0, 0) (r * ρ) e
  have h' : Integrable (fun ω => jacobian γ ρ * slice g t ((0, 0) + jump (r * ρ) ω))
      (azimuth e) := h.const_mul _
  have heq : increment γ (slice g t) (0, 0) r e ρ =
      ∫ ω, jacobian γ ρ * slice g t ((0, 0) + jump (r * ρ) ω) - g t 0 0 ∂azimuth e := by
    rw [integral_sub h' (integrable_const _), integral_const_mul]
    simp [increment, average, integral_const, slice]
  rw [heq]
  refine (integral_mono_ae (h'.sub (integrable_const (g t 0 0)))
    (integrable_const ((Icc (1 / r) 1).indicator
        (fun _ => -(g t 0 0 * (1 - (2 : ℝ) ^ (-(p - 3 - γ) / 2)))) ρ)) ?_).trans_eq ?_
  · filter_upwards [ae_azimuth e] with ω hω
    change jacobian γ ρ * slice g t ((0, 0) + jump (r * ρ) ω) - g t 0 0 ≤ _
    simp only [slice, jump_apply, Prod.mk_add_mk, add_zero, zero_add]
    apply profile_pointwise hp hg hε ht hr hρ
    rw [norm_smul, hω.1, mul_one, Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans hr) hρ.1.le)]
  · simp [integral_const]

/-- Uniformly negative free contribution on the angular tail, for both
the singular and the rapidly decreasing profiles. -/
theorem profile_increment_le (hp : Parameters p γ s N) (hg : IsProfile p ε g)
    (hε : 0 < ε) (ht : t ≤ 1) (hr : 1 ≤ r) (hρ : ρ ∈ Ioc (0 : ℝ) 1) (e : Vel) :
    increment γ (slice g t) (0, 0) r e ρ ≤
      (Icc (1 / r) 1).indicator (fun _ => -ε / 8) ρ := by
  refine (profile_increment_explicit hp hg hε ht hr hρ e).trans ?_
  by_cases hb : ρ ∈ Icc (1 / r) 1
  · rw [indicator_of_mem hb, indicator_of_mem hb]
    linarith only [hg.centre_gap hp hε t]
  · rw [indicator_of_notMem hb, indicator_of_notMem hb]

end Boltzmann.Angular
