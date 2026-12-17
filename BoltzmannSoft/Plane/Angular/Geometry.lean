module

public import BoltzmannSoft.Plane.Angular.Caps
public import BoltzmannSoft.Plane.Characteristics.Pair

/-!
# The fast and slow outgoing profiles

Remark 4 on dimension two. For the planar version of §2.5, `eq:gain` (2.9), one
outgoing bracket is comparable to or larger than the relative bracket. The other
velocity is controlled using `shift_lengths`, which gives both exact displacements
in terms of the scattering cosine. The bound `profile_product` contains the full
logarithmic weight and a factor whose angular mean tends to zero.
-/

@[expose] public section
noncomputable section

open scoped RealInnerProductSpace

namespace BoltzmannSoft.Plane.AngularGain

private theorem unit_norm (σ : Dir) : ‖σ.val‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using σ.property

/-- The cosine lies in its natural range, including the choice made
on the velocity diagonal. -/
theorem cosine_abs_le (u : Vel) (σ : Dir) : |cosine u σ| ≤ 1 := by
  by_cases hu : u = 0
  · simp [cosine, hu]
  exact abs_le.mpr (real_inner_mem_Icc_of_norm_eq_one
    (relative_direction_norm hu) (unit_norm σ))

private theorem cosine_scaled (u : Vel) (σ : Dir) :
    ‖u‖ ^ 2 * cosine u σ = ‖u‖ * ⟪u, σ.val⟫ := by
  by_cases hu : u = 0
  · simp [hu]
  rw [cosine, real_inner_smul_left, ← mul_assoc, sq, mul_assoc ‖u‖ ‖u‖,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), mul_one]

/-- Squared displacement lengths of the two outgoing velocities from v. -/
theorem shift_lengths (v w : Vel) (σ : Dir) :
    2 * ‖v - postV v w σ.val‖ ^ 2 = ‖v - w‖ ^ 2 * (1 - cosine (v - w) σ) ∧
    2 * ‖v - postW v w σ.val‖ ^ 2 = ‖v - w‖ ^ 2 * (1 + cosine (v - w) σ) := by
  have hv : v - postV v w σ.val = (1 / 2 : ℝ) • (v - w - ‖v - w‖ • σ.val) := by
    unfold postV
    module
  have hw : v - postW v w σ.val = (1 / 2 : ℝ) • (v - w + ‖v - w‖ • σ.val) := by
    unfold postW
    module
  rw [hv, hw]
  simp only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    mul_pow, norm_sub_sq_real (v - w), norm_add_sq_real (v - w), real_inner_smul_right,
    Real.norm_of_nonneg (norm_nonneg (v - w)), unit_norm]
  constructor <;> linarith only [cosine_scaled (v - w) σ]

private theorem slow_profile (k : Kernel) {u v y : Vel} {σ : Dir} (hv : ‖v‖ ≤ 1)
    (hy : (1 - |cosine u σ|) * ‖u‖ ^ 2 ≤ 2 * ‖v - y‖ ^ 2) :
    profile k y ≤ 5 ^ (degree k / 2) * cap k ‖u‖ (cosine u σ) := by
  let A := 1 + max 0 (1 - |cosine u σ|) * ‖u‖ ^ 2
  have ha : 0 < A := by unfold A; positivity
  have hab : A / 5 ≤ bracket y ^ 2 := by
    rw [bracket_sq]
    unfold A
    rw [max_eq_right (sub_nonneg.mpr (cosine_abs_le u σ))]
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le v y) 2
    linarith only [hy, h, sq_nonneg (‖v‖ - ‖y‖), sq_nonneg ‖y‖,
      pow_le_pow_left₀ (norm_nonneg v) hv 2]
  refine (LineEstimate.profile_power k y).trans ?_
  rw [show -degree k = (↑(2 : ℕ) : ℝ) * (-(degree k / 2)) by push_cast; ring,
    Real.rpow_natCast_mul (bracket_pos y).le]
  refine (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < A / 5) hab
    (neg_nonpos.mpr (half_pos (degree_pos k)).le)).trans_eq ?_
  rw [Real.div_rpow ha.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5),
    div_inv_eq_mul, mul_comm]
  rfl

private theorem fast_profile (k : Kernel) {u y z : Vel} (he : ‖y - z‖ = ‖u‖)
    (hy : ‖z‖ ≤ ‖y‖) : profile k y ≤ 16 * profile k u := by
  have h : bracket u ≤ 2 * bracket y := by
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (bracket_pos _).le)
    rw [bracket_sq, mul_pow, bracket_sq]
    have ht : ‖u‖ ≤ 2 * ‖y‖ := by linarith only [he, hy, norm_sub_le y z]
    linarith only [pow_le_pow_left₀ (norm_nonneg u) ht 2]
  have hB := LineEstimate.larger_factor k (le_refl (bracket u)) h
  rw [div_self (bracket_pos u).ne', Real.one_rpow, mul_one] at hB
  exact hB

/-- Multiplicative constant in the product bound, independent of b. -/
def factor (k : Kernel) : ℝ := 16 * 5 ^ (degree k / 2)

/-- The constant multiplying the profile in the gain estimate is positive. -/
theorem factor_pos (k : Kernel) : 0 < factor k := by unfold factor; positivity

/-- The product bound captures both the borderline radial decay and
the additional angular decay. -/
theorem profile_product (k : Kernel) {v : Vel} (hv : ‖v‖ ≤ 1) (w : Vel) (σ : Dir) :
    profile k (postV v w σ.val) * profile k (postW v w σ.val) ≤
      factor k * profile k (v - w) * cap k ‖v - w‖ (cosine (v - w) σ) := by
  let y := postV v w σ.val
  let z := postW v w σ.val
  have he : ‖y - z‖ = ‖v - w‖ := by
    rw [show y - z = ‖v - w‖ • σ.val from collision_relative v w σ.val, norm_smul,
      Real.norm_of_nonneg (norm_nonneg _), unit_norm, mul_one]
  have hσ := shift_lengths v w σ
  have hu := profile_pos k (v - w)
  change profile k y * profile k z ≤ _
  rcases le_total ‖z‖ ‖y‖ with h | h
  · have hz : (1 - |cosine (v - w) σ|) * ‖v - w‖ ^ 2 ≤ 2 * ‖v - z‖ ^ 2 := by
      rw [hσ.2, mul_comm]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      linarith only [neg_le_abs (cosine (v - w) σ)]
    refine (mul_le_mul (fast_profile k he h) (slow_profile k hv hz)
      (profile_pos k z).le (by positivity)).trans_eq ?_
    unfold factor
    ring
  · have hy : (1 - |cosine (v - w) σ|) * ‖v - w‖ ^ 2 ≤ 2 * ‖v - y‖ ^ 2 := by
      rw [hσ.1, mul_comm]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left (le_abs_self _) _) (sq_nonneg _)
    rw [mul_comm (profile k y)]
    refine (mul_le_mul (fast_profile k ((norm_sub_rev z y).trans he) h) (slow_profile k hv hy)
      (profile_pos k y).le (by positivity)).trans_eq ?_
    unfold factor
    ring

end BoltzmannSoft.Plane.AngularGain
