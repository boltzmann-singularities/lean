module

public import BoltzmannBlowup.Regularity.Data
public import BoltzmannBlowup.Truncation.Datum
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Rapid decay of the truncated data on phase space

In Remark 3 (`rem:schwartz`, (1.6), `eq:truncation`) the data g_R are
Schwartz functions. To check every seminorm, take the product rule in
operator norm. The derivatives of the velocity cutoff have polynomial
losses, as do the derivatives of (1.2) by (2.1). The two Gaussians in
v and x + v together absorb every power of the full phase norm.

Main declarations `truncatedDatum_decay`, `truncatedSchwartz` and
`truncatedDatum_schwartz`.
-/

@[expose] public section
noncomputable section

open scoped ContDiff

namespace BoltzmannBlowup

open Regular

/-- Exponent of the velocity cutoff on phase space. -/
private def cutoffExponent (R : ℝ) (z : Phase) : ℝ := -(bracket z.2 ^ 2) / R ^ 2

private theorem cutoffExponent_temperate (R : ℝ) :
    Function.HasTemperateGrowth (cutoffExponent R) := by
  have h : Function.HasTemperateGrowth (fun z : Phase => ‖z.2‖ ^ 2) :=
    (Function.hasTemperateGrowth_norm_sq Vel).comp
      (ContinuousLinearMap.snd ℝ Vel Vel).hasTemperateGrowth
  unfold cutoffExponent
  simp only [bracket_sq, div_eq_mul_inv]
  exact ((Function.HasTemperateGrowth.const (1 : ℝ)).add h).neg.mul
    (Function.HasTemperateGrowth.const _)

private theorem phase_norm_radius (z : Phase) : 1 + ‖z‖ ≤ radius z := by
  have hx : ‖z.1‖ ≤ ‖Y z‖ + ‖z.2‖ := by
    simpa only [Y, add_sub_cancel_right] using norm_sub_le (Y z) z.2
  rw [Prod.norm_def, radius, add_assoc, add_le_add_iff_left]
  exact max_le (hx.trans_eq (add_comm _ _)) (le_add_of_nonneg_right (norm_nonneg _))

private theorem cutoff_derivative (R : ℝ) (n : ℕ) :
    ∃ (j : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ z : Phase,
      ‖iteratedFDeriv ℝ n (Real.exp ∘ cutoffExponent R) z‖ ≤
        A * radius z ^ j * Real.exp (cutoffExponent R z) := by
  have hf := cutoffExponent_temperate R
  obtain ⟨k, C, hC, h⟩ := hf.norm_iteratedFDeriv_le_uniform n
  refine ⟨k * n, n.factorial * (1 + C) ^ n, by positivity, fun z => ?_⟩
  have he (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDeriv ℝ i Real.exp (cutoffExponent R z)‖ ≤ Real.exp (cutoffExponent R z) := by
    clear hi
    have h₁ : iteratedDeriv i Real.exp = Real.exp := by
      induction i with
      | zero => exact iteratedDeriv_zero
      | succ i ih => rw [iteratedDeriv_succ, ih, Real.deriv_exp]
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, h₁, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hd (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      ‖iteratedFDeriv ℝ i (cutoffExponent R) z‖ ≤ ((1 + C) * radius z ^ k) ^ i := by
    refine (h i hin z).trans (le_trans ?_ (le_self_pow₀
      (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hC)
        (one_le_pow₀ (radius_one z))) (by omega : i ≠ 0)))
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one)
      (pow_le_pow_left₀ (by positivity) (phase_norm_radius z) k) (by positivity) (by positivity)
  refine (norm_iteratedFDeriv_comp_le Real.contDiff_exp hf.1 (by simp) z he hd).trans_eq ?_
  rw [mul_pow, ← pow_mul]
  ring

private theorem phase_gaussian_bound {R : ℝ} (hR : 2 ≤ R) (n : ℕ) :
    ∃ C : ℝ, ∀ z : Phase, radius z ^ n * Real.exp (cutoffExponent R z) *
      Real.exp (-(1 / 2 : ℝ) * ‖Y z‖ ^ 2) ≤ C := by
  have hR' : 0 < R := by linarith
  obtain ⟨A, hA, ha⟩ := poly_exp n (by positivity : 0 < (R ^ 2)⁻¹)
  obtain ⟨B, hB, hb⟩ := poly_exp n (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨A * B, fun z => ?_⟩
  have hr : radius z ≤ (1 + ‖z.2‖) * (1 + ‖Y z‖) := by
    unfold radius
    nlinarith only [mul_nonneg (norm_nonneg z.2) (norm_nonneg (Y z))]
  have hp := pow_le_pow_left₀ (radius_pos z).le hr n
  rw [mul_pow] at hp
  have h := hp.trans (mul_le_mul (ha _ (norm_nonneg _)) (hb _ (norm_nonneg _))
    (by positivity) (by positivity))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans ?_
  rw [mul_mul_mul_comm A, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  apply mul_le_of_le_one_right (by positivity)
  apply Real.exp_le_one_iff.mpr
  rw [cutoffExponent, bracket_sq, div_eq_inv_mul _ (R ^ 2)]
  linarith only [show 0 < (R ^ 2)⁻¹ by positivity]

private theorem datum_derivative (k : Kernel) (d : ℝ) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : Phase,
      ‖iteratedFDeriv ℝ n (fun p : Phase => datum k d p.1 p.2) z‖ ≤
        A * radius z ^ n * Real.exp (-(1 / 2 : ℝ) * ‖Y z‖ ^ 2) := by
  obtain ⟨A, hA, ha⟩ := datum_op_norm k d n (by norm_num : (1/2 : ℝ) < 1)
  refine ⟨A, hA, fun z => (ha z).trans ?_⟩
  have hr := radius_pos z
  have h : radius z ^ cost k ≤ radius z := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (radius_one z) (cost_range k).2
  rw [Z, zero_div, sub_zero, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hA) (Real.exp_pos _).le
  exact (div_le_self (by positivity) (one_le_pow₀ (radius_one z))).trans
    (pow_le_pow_left₀ (Real.rpow_nonneg hr.le _) h n)

private theorem truncation_term (k : Kernel) (d : ℝ) {R : ℝ} (hR : 2 ≤ R) (m i j : ℕ) :
    ∃ C : ℝ, ∀ z : Phase, ‖z‖ ^ m * (‖iteratedFDeriv ℝ i (Real.exp ∘ cutoffExponent R) z‖ *
      ‖iteratedFDeriv ℝ j (fun p : Phase => datum k d p.1 p.2) z‖) ≤ C := by
  obtain ⟨p, A, hA, ha⟩ := cutoff_derivative R i
  obtain ⟨B, hB, hb⟩ := datum_derivative k d j
  obtain ⟨C, hc⟩ := phase_gaussian_bound hR (m + p + j)
  refine ⟨A * B * C, fun z => ?_⟩
  have hz : ‖z‖ ≤ radius z :=
    (le_add_of_nonneg_left zero_le_one).trans (phase_norm_radius z)
  have hr := radius_pos z
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz m)
    (mul_le_mul (ha z) (hb z) (norm_nonneg _) (by positivity)) (by positivity)
      (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hc z) (by positivity : 0 ≤ A * B))
  rw [pow_add, pow_add]
  ring

/-- Every phase derivative decays faster than every power of the phase norm. -/
theorem truncatedDatum_decay (k : Kernel) (d : ℝ) {R : ℝ} (hR : 2 ≤ R) (m n : ℕ) :
    ∃ C : ℝ, ∀ z : Vel × Vel, ‖z‖ ^ m *
      ‖iteratedFDeriv ℝ n (fun p : Vel × Vel => truncatedDatum k d R p.1 p.2) z‖ ≤ C := by
  choose C hC using fun i => truncation_term k d hR m i (n - i)
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C i, fun z => ?_⟩
  have hf : ContDiff ℝ ∞ (Real.exp ∘ cutoffExponent R) :=
    Real.contDiff_exp.comp (cutoffExponent_temperate R).1
  refine (mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_mul_le hf (datum_smooth k d) z (by simp : (n : ℕ∞ω) ≤ ∞))
    (by positivity : 0 ≤ ‖z‖ ^ m)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc (n.choose i : ℝ), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hC i z) (by positivity)

/-- The truncated datum as a bundled Schwartz function in six dimensions. -/
def truncatedSchwartz (k : Kernel) (d : ℝ) {R : ℝ} (hR : 2 ≤ R) :
    SchwartzMap (Vel × Vel) ℝ :=
  ⟨_, truncatedDatum_smooth k d R, truncatedDatum_decay k d hR⟩

/-- The Schwartz assertion for g_R in Remark 3 (`rem:schwartz`). -/
theorem truncatedDatum_schwartz (k : Kernel) (d : ℝ) {R : ℝ} (hR : 2 ≤ R) :
    ∃ g : SchwartzMap (Vel × Vel) ℝ, ∀ z, g z = truncatedDatum k d R z.1 z.2 :=
  ⟨truncatedSchwartz k d hR, fun _ => rfl⟩

end BoltzmannBlowup
