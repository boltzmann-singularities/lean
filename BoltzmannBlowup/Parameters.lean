module

public import BoltzmannBlowup.Conventions
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Critical exponents for all hard potentials

The indices in `theo:main` and the arithmetic of `eq:chain`, `eq:product`,
`eq:profile`, `eq:difference` and `rem:sobolev`. The bounds are uniform in
the kernel unless a choice of mesh or derivative order is involved.
These results check exponents, leaving the analytic estimates separate.

§1.2, Theorem 1 (`theo:main`) and Remark 2 (`rem:sobolev`). Main declarations `sobolevIndex`,
`spatialIndex`, `differenceOrder` and `sobolev_window_iff`.
-/

@[expose] public section
noncomputable section

namespace BoltzmannBlowup

/-- The initial Sobolev index sγ. -/
def sobolevIndex (k : Kernel) : ℝ :=
  3 / 2 + (3 + 2 * k.γ) / (2 * widthExponent k)

/-- The threshold ℓγ for the spatial differences. -/
def spatialIndex (k : Kernel) : ℝ := 1 + 1 / widthExponent k

/-- The spatial derivative order m. At an integer threshold we need the next order. -/
def differenceOrder (k : Kernel) : ℕ := ⌊spatialIndex k⌋₊ + 1

/-- Uniform range of the concentration exponent a in `eq:datum`. -/
theorem width_range (k : Kernel) :
    1 / 3 ≤ widthExponent k ∧ widthExponent k ≤ 2 / 3 := by
  unfold widthExponent
  constructor <;> linarith [k.nonneg, k.le_one]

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

/-- The unrounded bounded-derivative index p/a in `eq:chain`. -/
theorem degree_ratio_bounds (k : Kernel) :
    9 / 2 ≤ degree k / widthExponent k ∧ degree k / widthExponent k ≤ 12 := by
  rw [le_div_iff₀ (a_pos k), div_le_iff₀ (a_pos k)]
  unfold degree widthExponent
  constructor <;> linarith [k.nonneg, k.le_one]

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
    15 / 4 ≤ sobolevIndex k ∧ sobolevIndex k ≤ 9 := by
  have h := mul_pos (by norm_num : (0 : ℝ) < 2) (a_pos k)
  have hlo : 9 / 4 ≤ (3 + 2 * k.γ) / (2 * widthExponent k) := by
    rw [le_div_iff₀ h]
    linarith [(width_range k).2, k.nonneg]
  have hhi : (3 + 2 * k.γ) / (2 * widthExponent k) ≤ 15 / 2 := by
    rw [div_le_iff₀ h]
    linarith [(width_range k).1, k.le_one]
  unfold sobolevIndex
  constructor <;> linarith

private theorem sobolev_scaled (k : Kernel) :
    widthExponent k * (2 * sobolevIndex k - 3) = 3 + 2 * k.γ := by
  have h : 0 < 2 * widthExponent k := mul_pos (by norm_num) (a_pos k)
  unfold sobolevIndex
  linarith only [div_mul_cancel₀ (3 + 2 * k.γ) h.ne']

/-- Radial integrand of the squared H^sγ norm after the Gaussian rescaling. -/
theorem datum_sobolev_powers (k : Kernel) :
    2 - 2 * degree k + widthExponent k * (2 * sobolevIndex k - 3) = -1 ∧
    -2 * (9 / 10 : ℝ) + (1 / 24) * (2 * sobolevIndex k - 3) ≤ -47 / 40 := by
  constructor
  · unfold degree
    linarith only [sobolev_scaled k]
  · linarith only [(sobolev_index_bounds k).2]

/-- The stronger collision estimate after `eq:product` is square integrable
by its power count through the ceiling of the critical index. -/
theorem collision_sobolev_powers (k : Kernel) {j : ℕ} (hj : j ≤ ⌈sobolevIndex k⌉₊) :
    3 - 4 * degree k + 2 * widthExponent k * j ≤ -6 - 2 * k.γ + 5 * widthExponent k ∧
    -6 - 2 * k.γ + 5 * widthExponent k < 0 := by
  have hs : 0 ≤ sobolevIndex k := by linarith [(sobolev_index_bounds k).1]
  have hj' : (j : ℝ) < sobolevIndex k + 1 :=
    lt_of_le_of_lt (Nat.cast_le.mpr hj) (Nat.ceil_lt_add_one hs)
  constructor
  · unfold degree
    linarith only [mul_lt_mul_of_pos_left hj' (a_pos k), sobolev_scaled k]
  · linarith only [(width_range k).2, k.nonneg]

/-- The spatial threshold varies from 5/2 to 4. -/
theorem spatial_index_bounds (k : Kernel) :
    5 / 2 ≤ spatialIndex k ∧ spatialIndex k ≤ 4 := by
  have hlo : 3 / 2 ≤ 1 / widthExponent k :=
    (le_div_iff₀ (a_pos k)).mpr (by linarith [(width_range k).2])
  have hhi : 1 / widthExponent k ≤ 3 :=
    (div_le_iff₀ (a_pos k)).mpr (by linarith [(width_range k).1])
  unfold spatialIndex
  constructor <;> linarith

private theorem spatial_scaled (k : Kernel) :
    spatialIndex k * widthExponent k = 1 + widthExponent k := by
  unfold spatialIndex
  rw [add_mul, div_mul_cancel₀ _ (a_pos k).ne', one_mul, add_comm]

/-- The three finite difference cases exhaust the entire parameter interval. -/
theorem difference_order_cases (k : Kernel) :
    differenceOrder k = 3 ∨ differenceOrder k = 4 ∨ differenceOrder k = 5 := by
  obtain ⟨hl, hu⟩ := spatial_index_bounds k
  have hlo : 2 ≤ ⌊spatialIndex k⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hhi : ⌊spatialIndex k⌋₊ ≤ 4 := Nat.floor_le_of_le (by norm_num; exact hu)
  unfold differenceOrder
  omega

/-- The gap is strict even when ℓγ itself is an integer. -/
theorem spatial_index_lt_order (k : Kernel) : spatialIndex k < (differenceOrder k : ℝ) := by
  unfold differenceOrder
  rw [Nat.cast_add, Nat.cast_one]
  exact Nat.lt_floor_add_one _

/-- An admissible mesh in `eq:profile` separates the two radial cutoffs,
and hence the powered coefficients in `eq:difference`. -/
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

/-- The Fourier estimate in `eq:sobolev` permits an exponent η below both m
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

/-- Exact difference of the upper and lower endpoints in `rem:sobolev`. -/
theorem sobolev_gap (k : Kernel) :
    sobolevIndex k - spatialIndex k - 3 / 2 = (8 * k.γ - 1) / (4 - 2 * k.γ) := by
  have hd : 0 < 4 - 2 * k.γ := by linarith [k.le_one]
  rw [eq_div_iff hd.ne', show 4 - 2 * k.γ = 6 * widthExponent k by unfold widthExponent; ring]
  have hw : 3 * widthExponent k = 2 - k.γ := by unfold widthExponent; ring
  linarith only [sobolev_scaled k, spatial_scaled k, hw]

/-- The unlocalised Sobolev interval is nonempty exactly for γ > 1/8.
In particular the boundary value γ = 1/8 is excluded. -/
theorem sobolev_window_iff (k : Kernel) :
    (∃ s : ℝ, spatialIndex k + 3 / 2 < s ∧ s ≤ sobolevIndex k) ↔ 1 / 8 < k.γ := by
  have hd : 0 < 4 - 2 * k.γ := by linarith [k.le_one]
  have h : 0 < sobolevIndex k - spatialIndex k - 3 / 2 ↔ 1 / 8 < k.γ := by
    rw [sobolev_gap, lt_div_iff₀ hd]
    constructor <;> intro h' <;> linarith
  constructor
  · rintro ⟨s, hl, hu⟩
    exact h.mp (by linarith)
  · intro hγ
    exact ⟨sobolevIndex k, by linarith [h.mpr hγ], le_rfl⟩

end BoltzmannBlowup
