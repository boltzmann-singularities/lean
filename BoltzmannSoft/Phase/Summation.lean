module

public import BoltzmannSoft.Phase.Dyadic
public import BoltzmannSoft.Parameters
public import BoltzmannSoft.Data.Analytic
public import BoltzmannSoft.Data.Gaussian

/-!
# The critical gain in the dyadic difference sum

For the phase Sobolev clause of Theorem 1 (`theo:main`, §2.4), fifth
differences produce a tenth power when all increments are moved onto
one factor. At a fixed velocity the sum switches behaviour at the
frequency D(V). The two geometric bounds below give `scale_sum`. At
the endpoint s* the factor B(V)D(V)^(2s*) is controlled by V², which
is the content of `critical_weight`.
-/

@[expose] public section
noncomputable section

namespace BoltzmannSoft.PhaseDifference

/-- A fixed physical point sees bounded increments below the crossover
and gains ten powers of the mesh above it. -/
def cost (D : ℝ) (n : ℕ) : ℝ := min 1 ((D / (2 : ℝ) ^ n) ^ 10)

/-- The dimensionless cost is nonnegative. -/
theorem cost_nonneg (D : ℝ) (n : ℕ) : 0 ≤ cost D n := by
  unfold cost
  positivity

private theorem low_scales {D s : ℝ} (hD : 0 < D) (hs : 1 ≤ 2 * s)
    {m : ℕ} (hm : (2 : ℝ) ^ m ≤ D) :
    (∑ n ∈ Finset.range (m+1), scale s n * cost D n) ≤ 2 * D ^ (2 * s) := by
  have hbound (n : ℕ) (hn : n ∈ Finset.range (m+1)) :
      scale s n * cost D n ≤ D ^ (2 * s - 1) * (2 : ℝ) ^ n := by
    have hn' : n ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have h := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn').trans hm
    refine (mul_le_of_le_one_right (scale_pos s n).le (min_le_left ..)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) h (sub_nonneg.mpr hs)) (by positivity))
    rw [Real.rpow_sub (by positivity : (0 : ℝ) < 2 ^ n), Real.rpow_one,
      div_mul_cancel₀ _ (by positivity)]
    exact le_rfl
  refine (Finset.sum_le_sum hbound).trans ?_
  rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1), pow_succ]
  have h : ((2 : ℝ) ^ m * 2 - 1) / (2 - 1) ≤ 2 * D := by linarith only [hm]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ D ^ (2*s-1))).trans_eq ?_
  rw [Real.rpow_sub hD, Real.rpow_one]
  field_simp

private theorem high_scales {D s : ℝ} (hD : 0 < D) (hs : 2 * s ≤ 9)
    {m : ℕ} (hm : D ≤ (2 : ℝ) ^ m) (N : ℕ) :
    (∑ n ∈ Finset.range N, scale s (m+n) * cost D (m+n)) ≤ 2 * D ^ (2 * s) := by
  have hbound (n : ℕ) :
      scale s (m+n) * cost D (m+n) ≤ D ^ (2 * s) * (1/2 : ℝ) ^ n := by
    let R := (2 : ℝ) ^ (m+n)
    have hR : 0 < R := by unfold R; positivity
    have hRD : D ≤ R :=
      hm.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right m n))
    have hratio : (D / R) ^ (10 - 2 * s) ≤ (1/2 : ℝ) ^ n := by
      refine (Real.rpow_le_rpow_of_exponent_ge (div_pos hD hR)
        ((div_le_one hR).mpr hRD) (by linarith only [hs] : 1 ≤ 10 - 2*s)).trans ?_
      rw [Real.rpow_one, div_pow, one_pow, div_le_div_iff₀ hR (by positivity), one_mul]
      simpa only [R, pow_add] using mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (2:ℝ)^n)
    refine (mul_le_mul_of_nonneg_left (min_le_right ..) (scale_pos s (m+n)).le).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hratio (by positivity))
    change R ^ (2*s) * (D/R) ^ 10 ≤ _
    rw [Real.rpow_sub (div_pos hD hR), Real.rpow_ofNat, Real.div_rpow hD.le hR.le]
    exact le_of_eq (by field_simp)
  refine (Finset.sum_le_sum (fun n _ => hbound n)).trans ?_
  rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (1/2 : ℝ) ≠ 1), mul_comm 2 (D ^ (2*s))]
  exact mul_le_mul_of_nonneg_left (by rw [div_le_iff_of_neg (by norm_num : (1:ℝ)/2 - 1 < 0)]; linarith only [show 0 ≤ (1/2 : ℝ)^N by positivity])
    (by positivity)

/-- Uniform bound on all finite sums. The interval [1/2, 9/2] covers
all the soft-potential critical Sobolev exponents. -/
theorem scale_sum {D s : ℝ} (hD : 1 ≤ D) (hs : 1 ≤ 2*s) (hs' : 2*s ≤ 9) (N : ℕ) :
    (∑ n ∈ Finset.range N, scale s n * cost D n) ≤ 4 * D ^ (2*s) := by
  obtain ⟨m,hl,hu⟩ := exists_nat_pow_near hD (by norm_num : (1 : ℝ) < 2)
  have hD' := zero_lt_one.trans_le hD
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.le_add_left N (m+1)))
    (fun _ _ _ => mul_nonneg (scale_pos _ _).le (cost_nonneg _ _))).trans ?_
  rw [Finset.sum_range_add]
  exact (add_le_add (low_scales hD' hs hl) (high_scales hD' hs' hu.le N)).trans_eq (by ring)

/-- Cancellation at s* with the remaining logarithmic factor at most one. -/
theorem critical_weight (k : Kernel) (v : Vel) :
    profile k v * width k v ^ (2 * sobolevIndex k) ≤ bracket v ^ 2 := by
  have hV := bracket_pos v
  have hL := profile_log_pos v
  have hp : widthExponent k * (2 * sobolevIndex k) = degree k + 2 := by
    linarith only [sobolev_critical k]
  have hq : (1/24) * (2 * sobolevIndex k) ≤ 9/10 := by
    linarith only [sobolev_log_decay k]
  have hl := Real.rpow_le_rpow_of_exponent_le (one_le_profile_log v) hq
  unfold width profile
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hV.le,
    ← Real.rpow_mul hL.le, hp, Real.rpow_add hV, Real.rpow_ofNat,
    one_div, inv_mul_le_iff₀ (by positivity), mul_right_comm _ (bracket v ^ 2)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by positivity)) (sq_nonneg _)

end BoltzmannSoft.PhaseDifference
