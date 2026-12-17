module

public import BoltzmannSoft.Conventions
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Critical exponents for cutoff soft potentials

The indices and strict gaps in Theorem 1 (`theo:main`), Remark 2
(`rem:data`), the radial profile (`eq:profile`) and spatial difference
argument (`eq:diff`). In the open soft-potential interval the difference
order is either two or three and the local obstruction is always strictly
above the initial Sobolev index.
-/

@[expose] public section
noncomputable section

namespace BoltzmannSoft

/-- The initial Sobolev index s*. -/
def sobolevIndex (k : Kernel) : ℝ :=
  (degree k + 2) / (2 * widthExponent k)

/-- The threshold ℓ for the spatial differences. -/
def spatialIndex (k : Kernel) : ℝ := 1 + 1 / widthExponent k

/-- The spatial derivative order m. At an integer threshold we need the next order. -/
def differenceOrder (k : Kernel) : ℕ := ⌊spatialIndex k⌋₊ + 1

/-- Uniform range of the concentration exponent a in `eq:datum`. -/
theorem width_range (k : Kernel) :
    2 / 3 ≤ widthExponent k ∧ widthExponent k ≤ 5 / 3 := by
  unfold widthExponent
  constructor <;> linarith [k.gt_neg_three, k.neg]

private theorem a_pos (k : Kernel) : 0 < widthExponent k := by
  linarith [(width_range k).1]

/-- Both radial powers are critical, but the logarithmic powers lie on
opposite sides of one. The last inequality absorbs twelve derivatives. -/
theorem critical_powers (k : Kernel) :
    2 + k.γ - degree k = -1 ∧ 4 - degree k - 3 * widthExponent k = -1 ∧
    (9 / 10 : ℝ) < 1 ∧ (9 / 10 : ℝ) + 3 * (1 / 24) = 41 / 40 ∧
    (1 : ℝ) < 41 / 40 ∧ 12 * (1 / 24 : ℝ) < 9 / 10 := by
  unfold degree widthExponent
  refine ⟨by ring, by ring, ?_⟩
  norm_num

/-- The unrounded bounded-derivative index p/a in `rem:data`. -/
theorem degree_ratio_bounds (k : Kernel) :
    0 ≤ degree k / widthExponent k ∧ degree k / widthExponent k ≤ 9 / 2 := by
  rw [le_div_iff₀ (a_pos k), div_le_iff₀ (a_pos k)]
  unfold degree widthExponent
  constructor <;> linarith [k.gt_neg_three, k.neg]

/-- Every derivative claimed bounded in `theo:main` has a nonpositive power
of the velocity bracket and a strictly negative logarithmic exponent. -/
theorem bounded_derivative_powers (k : Kernel) {j : ℕ}
    (hj : j ≤ ⌊degree k / widthExponent k⌋₊) :
    -degree k + widthExponent k * j ≤ 0 ∧ -(9 / 10 : ℝ) + (1 / 24) * j < 0 := by
  obtain ⟨hl, hu⟩ := degree_ratio_bounds k
  have hj' : (j : ℝ) ≤ degree k / widthExponent k :=
    (Nat.cast_le.mpr hj).trans (Nat.floor_le (by linarith))
  constructor
  · linarith only [(le_div_iff₀ (a_pos k)).mp hj']
  · linarith only [hj', hu]

/-- The exact range of the initial Sobolev regularity index. -/
theorem sobolev_index_bounds (k : Kernel) :
    3 / 5 ≤ sobolevIndex k ∧ sobolevIndex k ≤ 15 / 4 := by
  have h := mul_pos (by norm_num : (0 : ℝ) < 2) (a_pos k)
  unfold sobolevIndex
  rw [le_div_iff₀ h, div_le_iff₀ h]
  unfold degree widthExponent
  constructor <;> linarith [k.gt_neg_three, k.neg]

/-- The powers of the bracket cancel in the sharp phase-space estimate. -/
theorem sobolev_critical (k : Kernel) :
    2 * widthExponent k * sobolevIndex k = degree k + 2 := by
  exact mul_div_cancel₀ _ (mul_pos (by norm_num : (0 : ℝ) < 2) (a_pos k)).ne'

/-- Logarithmic factors in the critical squared norm are bounded. -/
theorem sobolev_log_decay (k : Kernel) :
    2 * (1/24 : ℝ) * sobolevIndex k - 9/10 < 0 := by
  linarith [(sobolev_index_bounds k).2]

private theorem sobolev_scaled (k : Kernel) :
    widthExponent k * (2 * sobolevIndex k - 3) = 3 + 2 * k.γ := by
  have h : 3 * widthExponent k = 2 - k.γ := by unfold widthExponent; ring
  have hs := sobolev_critical k
  unfold degree at hs
  linarith only [h, hs]

/-- Radial integrand of the squared H^s* norm after the Gaussian rescaling. -/
theorem datum_sobolev_powers (k : Kernel) :
    2 - 2 * degree k + widthExponent k * (2 * sobolevIndex k - 3) = -1 ∧
    -2 * (9 / 10 : ℝ) + (1 / 24) * (2 * sobolevIndex k - 3) ≤ -47 / 40 := by
  constructor
  · unfold degree
    linarith only [sobolev_scaled k]
  · linarith only [(sobolev_index_bounds k).2]

/-- First-order boundedness threshold in Remark 2. -/
theorem first_derivative_iff (k : Kernel) :
    1 ≤ degree k / widthExponent k ↔ -7 / 4 ≤ k.γ := by
  rw [le_div_iff₀ (a_pos k)]
  unfold degree widthExponent
  constructor <;> intro h <;> linarith

/-- The spatial threshold lies between 8/5 and 5/2. -/
theorem spatial_index_bounds (k : Kernel) :
    8 / 5 ≤ spatialIndex k ∧ spatialIndex k ≤ 5 / 2 := by
  have hlo : 3 / 5 ≤ 1 / widthExponent k :=
    (le_div_iff₀ (a_pos k)).mpr (by linarith [(width_range k).2])
  have hhi : 1 / widthExponent k ≤ 3 / 2 :=
    (div_le_iff₀ (a_pos k)).mpr (by linarith [(width_range k).1])
  unfold spatialIndex
  constructor <;> linarith

private theorem spatial_scaled (k : Kernel) :
    spatialIndex k * widthExponent k = 1 + widthExponent k := by
  unfold spatialIndex
  rw [add_mul, div_mul_cancel₀ _ (a_pos k).ne', one_mul, add_comm]

/-- Exactly the second and third difference orders can occur. -/
theorem difference_order_cases (k : Kernel) :
    differenceOrder k = 2 ∨ differenceOrder k = 3 := by
  obtain ⟨hl, hu⟩ := spatial_index_bounds k
  have hlo : 1 ≤ ⌊spatialIndex k⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hhi : ⌊spatialIndex k⌋₊ < 3 :=
    Nat.floor_lt (by linarith : 0 ≤ spatialIndex k) |>.mpr (by norm_num; linarith)
  unfold differenceOrder
  omega

/-- The gap is strict even when ℓγ itself is an integer. -/
theorem spatial_index_lt_order (k : Kernel) : spatialIndex k < (differenceOrder k : ℝ) := by
  unfold differenceOrder
  rw [Nat.cast_add, Nat.cast_one]
  exact Nat.lt_floor_add_one _

/-- An admissible mesh in `eq:profile` separates the two radial cutoffs,
and hence the powered coefficients in `eq:diff`. -/
theorem profile_cutoff_gap (k : Kernel) {b : ℝ} (hb : 0 < b) (hu : b < 1 / spatialIndex k) :
    b / widthExponent k < 1 / (1 + widthExponent k) ∧ b / widthExponent k < 1 - b ∧
    (b / widthExponent k) ^ (1 - 9 / 10 : ℝ) <
      (1 / (1 + widthExponent k)) ^ (1 - 9 / 10 : ℝ) := by
  have he : 0 < spatialIndex k := by linarith [(spatial_index_bounds k).1]
  have h := mul_lt_mul_of_pos_right ((lt_div_iff₀ he).mp hu) (a_pos k)
  rw [mul_assoc, spatial_scaled, one_mul] at h
  have hgap : b / widthExponent k < 1 / (1 + widthExponent k) := by
    rw [div_lt_div_iff₀ (a_pos k) (by linarith [a_pos k]), one_mul]
    exact h
  refine ⟨hgap, (div_lt_iff₀ (a_pos k)).mpr ?_, ?_⟩
  · linarith only [h]
  · exact Real.rpow_lt_rpow (div_pos hb (a_pos k)).le hgap (by norm_num)

/-- Choose the mesh so that h^m decays strictly faster than τ. -/
theorem exists_derivative_mesh (k : Kernel) :
    ∃ b : ℝ, 0 < b ∧ 1 / (differenceOrder k : ℝ) < b ∧
      b < 1 / spatialIndex k ∧ 1 < b * differenceOrder k := by
  have he : 0 < spatialIndex k := by linarith [(spatial_index_bounds k).1]
  have hm := he.trans (spatial_index_lt_order k)
  obtain ⟨b, hl, hu⟩ := exists_between (one_div_lt_one_div_of_lt he (spatial_index_lt_order k))
  exact ⟨b, (div_pos zero_lt_one hm).trans hl, hl, hu, (div_lt_iff₀ hm).mp hl⟩

/-- The Fourier estimate in `eq:sob` permits an exponent η below both m
and s − 3/2. Its reciprocal is admissible in `eq:profile` and gives bη = 1. -/
theorem exists_sobolev_mesh (k : Kernel) {s : ℝ} (hs : spatialIndex k + 3 / 2 < s) :
    ∃ η : ℝ, spatialIndex k < η ∧ η < min (differenceOrder k : ℝ) (s - 3 / 2) ∧
      0 < 1 / η ∧ 1 / η < 1 / spatialIndex k ∧ (1 / η) * η = 1 := by
  have he : 0 < spatialIndex k := by linarith [(spatial_index_bounds k).1]
  obtain ⟨η, hl, hu⟩ := exists_between
    (lt_min (spatial_index_lt_order k) (show spatialIndex k < s - 3 / 2 by linarith))
  have hp := he.trans hl
  exact ⟨η, hl, hu, div_pos zero_lt_one hp, one_div_lt_one_div_of_lt he hl,
    div_mul_cancel₀ 1 hp.ne'⟩

/-- Exact difference of the upper and lower endpoints after (1.4). -/
theorem sobolev_gap (k : Kernel) :
    sobolevIndex k - spatialIndex k - 3 / 2 = (8 * k.γ - 1) / (4 - 2 * k.γ) := by
  have hd : 0 < 4 - 2 * k.γ := by linarith [k.le_one]
  rw [eq_div_iff hd.ne', show 4 - 2 * k.γ = 6 * widthExponent k by unfold widthExponent; ring]
  have hw : 3 * widthExponent k = 2 - k.γ := by unfold widthExponent; ring
  linarith only [sobolev_scaled k, spatial_scaled k, hw]

/-- The initial Sobolev order is strictly below the threshold in (1.4). -/
theorem sobolev_below_spatial (k : Kernel) :
    sobolevIndex k < spatialIndex k + 3 / 2 := by
  have hd : 0 < 4 - 2 * k.γ := by linarith [k.neg]
  have hn : 8 * k.γ - 1 < 0 := by linarith [k.neg]
  linarith only [sobolev_gap k, div_neg_of_neg_of_pos hn hd]

end BoltzmannSoft
