module

public import Boltzmann.Angular.Weak.Angle
public import Boltzmann.Angular.Cancellation
public import Boltzmann.Parameters

/-!
# The sharp angular cost for compactly supported test functions

Section 5, `sec:limit`, following the characteristic identity.
Splitting at |v−w|ρ = 1 gives a bound by the precise angular scale of
`eq:slow`, including the logarithm in the borderline noncutoff case.
In particular the estimate with the power 2σ in the manuscript holds
for the integral of the absolute value of the azimuthal mean.

See `Symmetric.Bounds.integral_meanJump_power` and `Symmetric.compact_jump_power`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Symmetric
open MeasureTheory Set Filter Povzner

variable {p γ s σ M ρ : ℝ} {N : Bool} {φ : Test} {μ : Measure ℝ}

/-- A uniform large-jump estimate by the sup norm of the observable. -/
theorem Bounds.meanJump_absolute (h : Bounds φ M) (t : ℝ) (x v w : Vel) (ρ : ℝ) :
    |meanJump (slice φ t x) v w ρ| ≤ 4 * M := by
  have hu (z : Vel) : |slice φ t x z| ≤ M := h.value _
  rw [meanJump, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 4 * M) ?_).trans (by simp)
  exact Eventually.of_forall fun ω => by
    simp only [Real.norm_eq_abs, jump]
    apply (abs_sub _ _).trans
    apply (add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans
    exact (add_le_add (add_le_add (hu _) (hu _)) (add_le_add (hu _) (hu _))).trans_eq (by ring)

/-- Use the Taylor estimate only below the jump threshold. -/
theorem Bounds.meanJump_cost (h : Bounds φ M) (t : ℝ) (x v w : Vel)
    (hρ : ρ ∈ Ioc (0 : ℝ) 1) :
    |meanJump (slice φ t x) v w ρ| ≤ 10 * M * angularCost ‖v-w‖ ρ := by
  have hM := h.nonneg
  unfold angularCost
  rcases le_total 1 ((‖v-w‖ * ρ) ^ 2) with hq | hq
  · rw [min_eq_left hq]
    apply (h.meanJump_absolute t x v w ρ).trans
    exact (show 4 * M ≤ 10 * M by linarith).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (sq_nonneg _)))
  · rw [min_eq_right hq]
    exact (h.meanJump_bound t x v w hρ).trans_eq (by ring)

/-- The sharp angular scale, valid uniformly for every angular restriction. -/
theorem Bounds.integral_meanJump_slow (h : Bounds φ M) (A : AngularLaw s N) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : Measure ℝ}, μ ≤ A.μ → ∀ t x v w,
      (∫ ρ, |meanJump (slice φ t x) v w ρ| ∂μ) ≤ C * slowWeight s N ‖v-w‖ := by
  obtain ⟨D, hD, hd⟩ := A.cost_bound
  have hM := h.nonneg
  refine ⟨10 * M * D + 1, by positivity, ?_⟩
  intro μ hμ t x v w
  have hi := (h.integrable_mean A t x v w).abs
  apply (integral_mono_measure hμ (Eventually.of_forall fun _ => abs_nonneg _) hi).trans
  apply (integral_mono_ae hi ((A.integrable_cost ‖v-w‖).const_mul (10 * M))
    (A.ae_mem.mono fun _ hρ => h.meanJump_cost t x v w hρ)).trans
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (hd ‖v-w‖ (norm_nonneg _)) (by positivity)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (slowWeight_pos s N (norm_nonneg _)).le

/-- On the logarithmic branch any positive power suffices. On the two
other branches no loss in the angular order is needed. -/
theorem slowWeight_le_power (A : AngularLaw s N) (hσ : s ≤ σ) (hσ' : N = true → 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Vel, slowWeight s N ‖v‖ ≤ C * bracket v ^ (2 * σ) := by
  have hs := A.s_nonneg
  rcases hs.eq_or_lt with rfl | hs'
  · cases N
    · refine ⟨1, zero_lt_one, fun v => ?_⟩
      rw [slowWeight_cutoff, one_mul]
      exact Real.one_le_rpow (one_le_bracket v) (by positivity)
    · have hp : 0 < 2 * σ := mul_pos zero_lt_two (hσ' rfl)
      refine ⟨(3 : ℝ) ^ (2 * σ) / (2 * σ), by positivity, fun v => ?_⟩
      rw [slowWeight_log]
      apply (Real.log_le_rpow_div (by positivity) hp).trans
      have hv : 2 + ‖v‖ ≤ 3 * bracket v := by
        linarith only [one_le_bracket v, norm_le_bracket v]
      rw [div_mul_eq_mul_div, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (bracket_pos v).le]
      exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) hv hp.le) hp.le
  · refine ⟨1, zero_lt_one, fun v => ?_⟩
    rw [slowWeight_power hs', one_mul]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_bracket v) (by linarith)

/-- The intermediate estimate of §5 with σ as in `eq:exponent`. -/
theorem Bounds.integral_meanJump_power (h : Bounds φ M) (hp : Parameters p γ s N)
    (A : AngularLaw s N) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : Measure ℝ}, μ ≤ A.μ → ∀ t x v w,
      (∫ ρ, |meanJump (slice φ t x) v w ρ| ∂μ) ≤
        C * bracket (v-w) ^ (2 * sigma p γ s N) := by
  have hσ : s ≤ sigma p γ s N := by
    unfold sigma
    split
    · rename_i h
      linarith only [h.2, hp.alpha_lt_one]
    · exact le_rfl
  obtain ⟨C, hC, hc⟩ := h.integral_meanJump_slow A
  obtain ⟨D, hD, hd⟩ := slowWeight_le_power A hσ hp.sigma_pos
  refine ⟨C * D, mul_pos hC hD, fun {_} hμ t x v w => ?_⟩
  rw [mul_assoc]
  exact (hc hμ t x v w).trans (mul_le_mul_of_nonneg_left (hd (v-w)) hC.le)

open scoped ContDiff in
/-- The compact-test jump bound in both regimes, including when the
angular order is perturbed in the logarithmic case. -/
theorem compact_jump_power (A : AngularLaw s N) (hσ : s ≤ σ) (hσ' : N = true → 0 < σ)
    (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : Measure ℝ}, μ ≤ A.μ → ∀ t x v w,
      |angularJump μ (slice φ t x) v w| ≤
        (∫ ρ, |meanJump (slice φ t x) v w ρ| ∂μ) ∧
      (∫ ρ, |meanJump (slice φ t x) v w ρ| ∂μ) ≤ C * bracket (v-w) ^ (2 * σ) := by
  obtain ⟨M, h⟩ := exists_bounds hc hs
  obtain ⟨C, hC, hb⟩ := h.integral_meanJump_slow A
  obtain ⟨D, hD, hd⟩ := slowWeight_le_power A hσ hσ'
  refine ⟨C * D, mul_pos hC hD, fun {μ} hμ t x v w => ⟨?_, ?_⟩⟩
  · simpa only [Real.norm_eq_abs, angularJump, meanJump] using
      (norm_integral_le_integral_norm (μ := μ) (meanJump (slice φ t x) v w))
  · rw [mul_assoc]
    exact (hb hμ t x v w).trans (mul_le_mul_of_nonneg_left (hd (v-w)) hC.le)

end Boltzmann.Symmetric
