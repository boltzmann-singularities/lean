module

public import Boltzmann.Data.Povzner.Estimate

/-!
# Bounded tests for the moment argument

Before invoking the uniform Povzner estimate for `eq:mom` (5.1) in §5, one needs
finiteness of the moment at fixed regularisation. The estimate below uses the full
angular mass but is uniform in the test cutoff. For each pair of particles the
angular integral stabilises exactly once the cutoff exceeds the maximal possible
outgoing power.

The results are `angularJump_capped_bound` and `angularJump_capped_eq`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Povzner
open MeasureTheory Filter
open scoped RealInnerProductSpace

/-- Power moment truncated above at a finite level. -/
def capped (n : ℕ) (T : ℝ) (x : Vel) (τ : ℝ) (v : Vel) : ℝ :=
  min (power n x τ v) T

/-- The truncated observable is continuous. -/
theorem continuous_capped (n : ℕ) (T : ℝ) (x : Vel) (τ : ℝ) :
    Continuous (capped n T x τ) :=
  (continuous_power n x τ).min continuous_const

/-- Nonnegativity of the untruncated test. -/
theorem power_nonneg (n : ℕ) (x : Vel) (τ : ℝ) (v : Vel) : 0 ≤ power n x τ v :=
  pow_nonneg (bracket_pos _).le _

/-- Nonnegativity of the truncated test. -/
theorem capped_nonneg (n : ℕ) {T : ℝ} (hT : 0 ≤ T) (x : Vel) (τ : ℝ) (v : Vel) :
    0 ≤ capped n T x τ v :=
  le_min (power_nonneg _ _ _ _) hT

/-- Absolute value bound on bounded tests. -/
theorem capped_abs_le (n : ℕ) {T : ℝ} (hT : 0 ≤ T) (x : Vel) (τ : ℝ) (v : Vel) :
    |capped n T x τ v| ≤ T := by
  rw [abs_of_nonneg (capped_nonneg n hT x τ v)]
  exact min_le_right _ _

private theorem capped_le_aux (n : ℕ) {a b c T : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hT : 0 ≤ T) (h : c ≤ a + b) :
    min (c ^ (n + 2)) T ≤
      2 ^ (n + 2) * (min (a ^ (n + 2)) T + min (b ^ (n + 2)) T) := by
  have hu : 1 ≤ (2 : ℝ) ^ (n + 2) := one_le_pow₀ (by norm_num)
  have hL := le_min (pow_nonneg ha (n + 2)) hT
  have hR := le_min (pow_nonneg hb (n + 2)) hT
  rcases le_total T (a ^ (n + 2)) with h₁ | h₁
  · rw [min_eq_right h₁]
    exact (min_le_right _ T).trans ((le_add_of_nonneg_right hR).trans
      (le_mul_of_one_le_left (add_nonneg hT hR) hu))
  rcases le_total T (b ^ (n + 2)) with h₂ | h₂
  · rw [min_eq_right h₂]
    exact (min_le_right _ T).trans ((le_add_of_nonneg_left hL).trans
      (le_mul_of_one_le_left (add_nonneg hL hT) hu))
  rw [min_eq_left h₁, min_eq_left h₂]
  apply (min_le_left _ _).trans
  rcases le_total a b with hab | hba
  · have hu' := pow_le_pow_left₀ hc (show c ≤ 2 * b by linarith) (n + 2)
    rw [mul_pow] at hu'
    exact hu'.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity))
      (by positivity))
  have hu' := pow_le_pow_left₀ hc (show c ≤ 2 * a by linarith) (n + 2)
  rw [mul_pow] at hu'
  exact hu'.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
    (by positivity))

/-- Quadratic conservation gives a uniform bound on the truncated increment. -/
theorem jump_capped_bound (n : ℕ) {T : ℝ} (hT : 0 ≤ T) (x v w ω : Vel) (τ ρ : ℝ)
    (hω : ‖ω‖ = 1) (hperp : ⟪v - w, ω⟫ = 0) :
    |jump (capped n T x τ) v w ρ ω| ≤
      2 ^ (n + 3) * (capped n T x τ v + capped n T x τ w) := by
  let σ := scatter (NormedSpace.normalize (v - w)) ρ ω
  have hs := gauge_post_sum x v w ω τ ρ hω hperp
  have h₁ : gauge x τ (postV v w σ) ^ 2 ≤ gauge x τ v ^ 2 + gauge x τ w ^ 2 :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans_eq hs
  have h₂ : gauge x τ (postW v w σ) ^ 2 ≤ gauge x τ v ^ 2 + gauge x τ w ^ 2 :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans_eq hs
  have hu (z : Vel) (hz : gauge x τ z ^ 2 ≤ gauge x τ v ^ 2 + gauge x τ w ^ 2) :
      capped n T x τ z ≤
        2 ^ (n + 2) * (capped n T x τ v + capped n T x τ w) := by
    simp only [capped, power_eq]
    exact capped_le_aux n (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) hT hz
  have hi := add_nonneg (capped_nonneg n hT x τ v) (capped_nonneg n hT x τ w)
  have ho := add_nonneg (capped_nonneg n hT x τ (postV v w σ))
    (capped_nonneg n hT x τ (postW v w σ))
  have hlo := le_mul_of_one_le_left hi
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n + 3))
  change |capped n T x τ (postV v w σ) + capped n T x τ (postW v w σ) -
    (capped n T x τ v + capped n T x τ w)| ≤ _
  exact abs_le.mpr ⟨by linarith only [hlo, ho],
    by rw [pow_succ _ (n + 2)]; linarith only [hu _ h₁, hu _ h₂, hi]⟩

/-- The azimuthal probability measure preserves the absolute bound. -/
theorem meanJump_capped_bound (n : ℕ) {T : ℝ} (hT : 0 ≤ T) (x v w : Vel) (τ ρ : ℝ) :
    |meanJump (capped n T x τ) v w ρ| ≤
      2 ^ (n + 3) * (capped n T x τ v + capped n T x τ w) := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const
    (C := 2 ^ (n + 3) * (capped n T x τ v + capped n T x τ w)) ?_).trans_eq (by simp)
  filter_upwards [ae_azimuth (v - w)] with ω hω
  rw [Real.norm_eq_abs]
  exact jump_capped_bound n hT x v w ω τ ρ hω.1 hω.2

/-- Fixed-measure constant in the bounded-test estimate. -/
def capConst (n : ℕ) (μ : Measure ℝ) : ℝ := 2 ^ (n + 3) * μ.real Set.univ

/-- Nonnegativity of the fixed-measure constant. -/
theorem capConst_nonneg (n : ℕ) (μ : Measure ℝ) : 0 ≤ capConst n μ :=
  mul_nonneg (by positivity) measureReal_nonneg

/-- A bound uniform in the test cutoff for any finite angular law. -/
theorem angularJump_capped_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    (n : ℕ) {T : ℝ} (hT : 0 ≤ T) (x v w : Vel) (τ : ℝ) :
    |angularJump μ (capped n T x τ) v w| ≤
      capConst n μ * (capped n T x τ v + capped n T x τ w) := by
  rw [← Real.norm_eq_abs, capConst]
  refine (norm_integral_le_of_norm_le_const
    (C := 2 ^ (n + 3) * (capped n T x τ v + capped n T x τ w)) ?_).trans_eq (by ring)
  filter_upwards with ρ
  rw [Real.norm_eq_abs]
  exact meanJump_capped_bound n hT x v w τ ρ

/-- At a fixed pair, bounded tests give exactly the full angular increment
once the cutoff dominates the power of the total pair energy. -/
theorem angularJump_capped_eq (μ : Measure ℝ) (n : ℕ) {T : ℝ} (x v w : Vel) (τ : ℝ)
    (hT : (gauge x τ v ^ 2 + gauge x τ w ^ 2) ^ (n + 2) ≤ T) :
    angularJump μ (capped n T x τ) v w = angularJump μ (power n x τ) v w := by
  have ht (z : Vel) (hz : gauge x τ z ^ 2 ≤ gauge x τ v ^ 2 + gauge x τ w ^ 2) :
      capped n T x τ z = power n x τ z := by
    unfold capped
    rw [power_eq, min_eq_left ((pow_le_pow_left₀ (sq_nonneg _) hz (n + 2)).trans hT)]
  apply integral_congr_ae
  filter_upwards with ρ
  apply integral_congr_ae
  filter_upwards [ae_azimuth (v - w)] with ω hω
  have hs := gauge_post_sum x v w ω τ ρ hω.1 hω.2
  dsimp only [jump]
  rw [ht v (le_add_of_nonneg_right (sq_nonneg _)), ht w (le_add_of_nonneg_left (sq_nonneg _)),
    ht _ ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq hs),
    ht _ ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq hs)]

end Boltzmann.Povzner
