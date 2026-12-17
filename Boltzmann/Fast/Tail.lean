module

public import Boltzmann.Fast.Formula

/-!
# Sign and size of the incoming tail

For `eq:fast` (2.3) in §2 we take the explicit neighbourhood radius δ = 1/A
and starting speed A². The theorem `hermite_argument_ge` gives more than
the required sign for every order up to ⌈p⌉. The theorems
`iteratedDeriv_free_pos` and `iteratedDeriv_free_lower` apply this to
the Gaussian. The last two results give the corresponding estimates
for the Schwartz truncations of §6. All constants are independent of
the direction, the amplitude and the truncation radius.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast
open scoped RealInnerProductSpace

/-- Square of the tilt parameter. -/
theorem tilt_sq (p : ℝ) : tilt p ^ 2 = 8 * ((⌈p⌉₊ : ℝ) + 2) :=
  Real.sq_sqrt (by positivity)

/-- The tilt is at least four, even without a restriction on p. -/
theorem four_le_tilt (p : ℝ) : 4 ≤ tilt p := by
  nlinarith [tilt_sq p,
    show 0 ≤ tilt p from Real.sqrt_nonneg _, Nat.cast_nonneg (α := ℝ) ⌈p⌉₊]

/-- Nondegeneracy of the tilt. -/
theorem tilt_pos (p : ℝ) : 0 < tilt p := by linarith [four_le_tilt p]

/-- Our position neighbourhood is contained in the unit ball. -/
theorem radius_le_one (p : ℝ) : 1 / tilt p ≤ 1 :=
  div_le_self zero_le_one (by linarith [four_le_tilt p])

/-- The starting speed exceeds one. -/
theorem one_le_tail_start (p : ℝ) : 1 ≤ tilt p ^ 2 :=
  one_le_pow₀ (by linarith [four_le_tilt p])

/-- Comparison used for explicit error and Gaussian bounds. -/
theorem bracket_le (z : Vel) : bracket z ≤ 1 + ‖z‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [bracket_sq]
  linarith [norm_nonneg z]

/-- Cauchy–Schwarz for the normalised projection, valid at z = 0. -/
theorem abs_projection_le (x z : Vel) : |⟪x, z⟫ / ‖z‖| ≤ ‖x‖ := by
  by_cases hz : z = 0
  · simp [hz]
  rw [abs_div, abs_of_nonneg (norm_nonneg z), div_le_iff₀ (norm_pos_iff.mpr hz)]
  exact abs_real_inner_le_norm x z

/-- The approach of the velocity ratio to one costs at most one unit of A². -/
theorem radial_tilt_lower {p : ℝ} {z : Vel} (hz : tilt p ^ 2 ≤ ‖z‖) :
    tilt p ^ 2 - 1 ≤ tilt p * (tilt p * ‖z‖ / bracket z) := by
  rw [← mul_div_assoc, le_div_iff₀ (bracket_pos z)]
  have h := mul_le_mul_of_nonneg_left (bracket_le z) (sub_nonneg.mpr (one_le_tail_start p))
  linarith only [h, hz]

/-- The full argument loses at most three units after multiplication by A. -/
theorem argument_lower {p u : ℝ} {x z : Vel} (hu : 0 ≤ u)
    (hx : ‖x‖ ≤ 1 / tilt p) (hz : tilt p ^ 2 ≤ ‖z‖) :
    tilt p ^ 2 - 3 ≤ tilt p * argument p (1 - u) x z := by
  have hp := tilt_pos p
  have hx' := (le_div_iff₀ hp).mp hx
  have hinner := mul_le_mul_of_nonneg_left (abs_le.mp (abs_projection_le x z)).1 hp.le
  rw [argument, sub_sub_cancel]
  linarith only [radial_tilt_lower hz, hx', hinner,
    mul_nonneg hp.le (mul_nonneg hu (norm_nonneg z))]

/-- For every order j ≤ ⌈p⌉ the Hermite factor is at least one on the tail. -/
theorem hermite_argument_ge {p u : ℝ} {x z : Vel} {j : ℕ} (hj : j ≤ ⌈p⌉₊)
    (hu : 0 ≤ u) (hx : ‖x‖ ≤ 1 / tilt p) (hz : tilt p ^ 2 ≤ ‖z‖) :
    1 ≤ hermite j (argument p (1 - u) x z) := by
  have h := argument_lower hu hx hz
  apply one_le_hermite
  · apply le_of_mul_le_mul_left _ (tilt_pos p)
    nlinarith only [h, four_le_tilt p, sq_nonneg (tilt p - 4)]
  · linarith only [h, tilt_sq p, Nat.cast_le (α := ℝ) |>.mpr hj,
      sq_nonneg (argument p (1 - u) x z - tilt p)]

/-- The tilt term has absolute value at most A times the displacement. -/
theorem abs_tilt_term_le (p : ℝ) (z y : Vel) :
    |tilt p * ⟪z, y⟫ / bracket z| ≤ tilt p * ‖y‖ := by
  have hp := tilt_pos p
  rw [abs_div, abs_mul, abs_of_pos hp, abs_of_pos (bracket_pos z),
    div_le_iff₀ (bracket_pos z)]
  calc
    _ ≤ tilt p * (‖z‖ * ‖y‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z y) hp.le
    _ ≤ tilt p * (bracket z * ‖y‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (norm_le_bracket z) (norm_nonneg y)) hp.le
    _ = _ := by ring

/-- On the lower-bound interval the Gaussian stays uniformly above a positive number. -/
theorem exp_lower {p u : ℝ} {x z : Vel} (hu : 0 ≤ u) (hx : ‖x‖ ≤ 1 / tilt p)
    (huz : u * ‖z‖ ≤ 1) :
    Real.exp (-4 - 2 * tilt p) ≤
      Real.exp (-‖Y (1 - u) x z‖ ^ 2 - tilt p * ⟪z, Y (1 - u) x z⟫ / bracket z) := by
  have hy : ‖Y (1 - u) x z‖ ≤ 2 := by
    rw [Y, sub_sub_cancel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hu]
    linarith only [hx, radius_le_one p, huz]
  apply Real.exp_le_exp.mpr
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hy 2,
    (abs_le.mp (abs_tilt_term_le p z (Y (1 - u) x z))).2,
    mul_le_mul_of_nonneg_left hy (tilt_pos p).le]

/-- Lower coefficient for the untruncated profile on the critical interval. -/
def lowerCoeff (p : ℝ) : ℝ := (2 : ℝ) ^ (-p) * Real.exp (-4 - 2 * tilt p)

/-- Strict positivity of the coefficient in the lower bound. -/
theorem lowerCoeff_pos (p : ℝ) : 0 < lowerCoeff p := by
  unfold lowerCoeff
  positivity

/-- A quantitative lower bound for the profile itself. -/
theorem free_lower {p ε u : ℝ} {x z : Vel} (hp : 0 ≤ p) (hε : 0 ≤ ε) (hu : 0 ≤ u)
    (hx : ‖x‖ ≤ 1 / tilt p) (hz : tilt p ^ 2 ≤ ‖z‖) (huz : u * ‖z‖ ≤ 1) :
    lowerCoeff p * ε * ‖z‖ ^ (-p) ≤ free p ε (1 - u) x z := by
  have hz' := (one_le_tail_start p).trans hz
  have hz0 := zero_lt_one.trans_le hz'
  have hbr := Real.rpow_le_rpow_of_nonpos (bracket_pos z)
    (show bracket z ≤ 2 * ‖z‖ by linarith [bracket_le z]) (neg_nonpos.mpr hp)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hz0.le] at hbr
  calc
    _ = ε * (2 ^ (-p) * ‖z‖ ^ (-p)) * Real.exp (-4 - 2 * tilt p) := by
      unfold lowerCoeff
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hbr hε) (exp_lower hu hx huz)
      (Real.exp_pos _).le (mul_nonneg hε (Real.rpow_nonneg (bracket_pos _).le _))

/-- The derivative remains positive for all fast particles, without a speed cap. -/
theorem iteratedDeriv_free_pos {p ε u : ℝ} {x z : Vel} {j : ℕ}
    (hj : j ≤ ⌈p⌉₊) (hε : 0 < ε) (hu : 0 ≤ u) (hx : ‖x‖ ≤ 1 / tilt p)
    (hz : tilt p ^ 2 ≤ ‖z‖) :
    0 < iteratedDeriv j (fun t => free p ε t x z) (1 - u) := by
  have hH := zero_lt_one.trans_le (hermite_argument_ge hj hu hx hz)
  have hz' := zero_lt_one.trans_le ((one_le_tail_start p).trans hz)
  have hv := bracket_pos z
  rw [iteratedDeriv_free, free]
  positivity

/-- The full lower bound from `eq:fast` on A² ≤ |z| ≤ 1/u. -/
theorem iteratedDeriv_free_lower {p ε u : ℝ} {x z : Vel} {j : ℕ}
    (hj : j ≤ ⌈p⌉₊) (hp : 0 ≤ p) (hε : 0 ≤ ε) (hu : 0 ≤ u)
    (hx : ‖x‖ ≤ 1 / tilt p) (hz : tilt p ^ 2 ≤ ‖z‖) (huz : u * ‖z‖ ≤ 1) :
    lowerCoeff p * ε * ‖z‖ ^ ((j : ℝ) - p) ≤
      iteratedDeriv j (fun t => free p ε t x z) (1 - u) := by
  have hz' := zero_lt_one.trans_le ((one_le_tail_start p).trans hz)
  have hH := hermite_argument_ge hj hu hx hz
  have hc := lowerCoeff_pos p
  rw [iteratedDeriv_free, sub_eq_add_neg, Real.rpow_add hz', Real.rpow_natCast]
  calc
    _ = ‖z‖ ^ j * (lowerCoeff p * ε * ‖z‖ ^ (-p)) := by ring
    _ ≤ _ := mul_le_mul (le_mul_of_one_le_right (by positivity) hH)
      (free_lower hp hε hu hx hz huz) (by positivity)
      (mul_nonneg (by positivity) (zero_le_one.trans hH))

/-- The extra multiplier in §6 is at least exp(−2) for 1 ≤ |z| ≤ R. -/
theorem truncation_lower {z : Vel} {R : ℝ} (hz : 1 ≤ ‖z‖) (hR : ‖z‖ ≤ R) :
    Real.exp (-2) ≤ Real.exp (-(bracket z ^ 2) / R ^ 2) := by
  have hR' := zero_lt_one.trans_le (hz.trans hR)
  rw [Real.exp_le_exp, le_div_iff₀ (by positivity : 0 < R ^ 2), bracket_sq]
  linarith only [one_le_pow₀ (n := 2) (hz.trans hR),
    pow_le_pow_left₀ (norm_nonneg z) hR 2]

/-- Truncation preserves the positive sign on the entire tail. -/
theorem iteratedDeriv_truncated_pos {p ε u : ℝ} {x z : Vel} {j : ℕ} (R : ℝ)
    (hj : j ≤ ⌈p⌉₊) (hε : 0 < ε) (hu : 0 ≤ u) (hx : ‖x‖ ≤ 1 / tilt p)
    (hz : tilt p ^ 2 ≤ ‖z‖) :
    0 < iteratedDeriv j (fun t => truncated p ε R t x z) (1 - u) := by
  rw [iteratedDeriv_truncated_eq]
  exact mul_pos (Real.exp_pos _) (iteratedDeriv_free_pos hj hε hu hx hz)

/-- The quantitative lower bound of §6 applies uniformly all the way to R. -/
theorem iteratedDeriv_truncated_lower {p ε R u : ℝ} {x z : Vel} {j : ℕ}
    (hj : j ≤ ⌈p⌉₊) (hp : 0 ≤ p) (hε : 0 < ε) (hu : 0 ≤ u)
    (hx : ‖x‖ ≤ 1 / tilt p) (hz : tilt p ^ 2 ≤ ‖z‖)
    (huz : u * ‖z‖ ≤ 1) (hR : ‖z‖ ≤ R) :
    Real.exp (-2) * lowerCoeff p * ε * ‖z‖ ^ ((j : ℝ) - p) ≤
      iteratedDeriv j (fun t => truncated p ε R t x z) (1 - u) := by
  rw [iteratedDeriv_truncated_eq, mul_assoc (Real.exp (-2)), mul_assoc (Real.exp (-2))]
  have hc := lowerCoeff_pos p
  exact mul_le_mul (truncation_lower ((one_le_tail_start p).trans hz) hR)
    (iteratedDeriv_free_lower hj hp hε.le hu hx hz huz) (by positivity) (Real.exp_pos _).le

end Boltzmann.Fast
