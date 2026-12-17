module

public import Boltzmann.Fast.Upper
public import Boltzmann.Angular.Weight

/-!
# Weights for integrating the fast tail

For the passage from `eq:fast` (2.3), `eq:slow` (2.2) to `eq:radial` (2.4) in §2,
`phase_weight_radial_le` removes the bounded spatial translation in
the majorant of `eq:approx` (1.3). The angular estimates below allow arbitrary
positive or negative d, including the logarithmic endpoint.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast

/-- For bounded position the spatial weight controls the scaled speed bracket. -/
theorem radial_bracket_le {x : Vel} (hx : ‖x‖ ≤ 1) (u : ℝ) (z : Vel) :
    Real.sqrt (1 + (u * ‖z‖) ^ 2) ≤ 3 * H (1 - u) x z := by
  have he : Real.sqrt (1 + (u * ‖z‖) ^ 2) = bracket (u • z) := by
    rw [bracket, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
  rw [he, H, Y, sub_sub_cancel]
  have hu : ‖u • z‖ ≤ ‖x + u • z‖ + ‖x‖ := by
    simpa using norm_sub_le (x + u • z) x
  linarith only [bracket_le (u • z), hu, hx, one_le_bracket (x + u • z),
    norm_le_bracket (x + u • z)]

/-- Removing a bounded spatial translation costs a fixed factor in the radial estimate. -/
theorem weight_radial_le {p : ℝ} (hp : 0 ≤ p) {x : Vel} (hx : ‖x‖ ≤ 1)
    (u : ℝ) {z : Vel} (hz : 0 < ‖z‖) (j : ℕ) :
    ‖z‖ ^ j * W p (1 - u) x z ≤
      3 ^ m p * ‖z‖ ^ ((j : ℝ) - p) * Real.sqrt (1 + (u * ‖z‖) ^ 2) ^ (-m p) := by
  let B := Real.sqrt (1 + (u * ‖z‖) ^ 2)
  have hB : 0 < B := by unfold B; positivity
  have hm : 0 ≤ m p := by unfold m; linarith
  have hH : H (1 - u) x z ^ (-m p) ≤ 3 ^ m p * B ^ (-m p) := by
    have hle : B / 3 ≤ H (1 - u) x z :=
      (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr (by
        simpa [mul_comm, B] using radial_bracket_le hx u z)
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hle (neg_nonpos.mpr hm)).trans_eq ?_
    rw [Real.div_rpow hB.le (by norm_num : (0 : ℝ) ≤ 3),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), div_inv_eq_mul, mul_comm]
  have hz' := Real.rpow_le_rpow_of_nonpos hz (norm_le_bracket z) (neg_nonpos.mpr hp)
  have hh : 0 < H (1 - u) x z := bracket_pos _
  rw [W, sub_eq_add_neg _ p, Real.rpow_add hz, Real.rpow_natCast]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hz' hH (by positivity) (by positivity))
    (by positivity)).trans_eq ?_
  unfold B
  ring

/-- Upper majorant having precisely the radial power and damping in `eq:radial`. -/
theorem iteratedDeriv_free_radial_le (j : ℕ) {p : ℝ} (hp : 0 ≤ p) (ε u : ℝ)
    {x z : Vel} (hx : ‖x‖ ≤ 1) (hz : 0 < ‖z‖) :
    |iteratedDeriv j (fun a => free p ε a x z) (1 - u)| ≤
      upperCoeff p j * |ε| * (3 ^ m p * ‖z‖ ^ ((j : ℝ) - p) *
        Real.sqrt (1 + (u * ‖z‖) ^ 2) ^ (-m p)) := by
  refine (iteratedDeriv_free_upper j hp ε (1 - u) x z).trans ?_
  rw [mul_assoc (upperCoeff p j * |ε|)]
  exact mul_le_mul_of_nonneg_left (weight_radial_le hp hx u hz j)
    (mul_nonneg (upperCoeff_pos p j).le (abs_nonneg _))

/-- The general time-derivative envelope from `eq:approx` gives the same power. -/
theorem phase_weight_radial_le {p : ℝ} (hp : 0 ≤ p) {x : Vel} (hx : ‖x‖ ≤ 1)
    (u : ℝ) {z : Vel} (hz : 1 ≤ ‖z‖) (j : ℕ) :
    bracket z ^ j * W p (1 - u) x z ≤
      2 ^ j * 3 ^ m p * ‖z‖ ^ ((j : ℝ) - p) * Real.sqrt (1 + (u * ‖z‖) ^ 2) ^ (-m p) := by
  have h := pow_le_pow_left₀ (bracket_pos z).le
    (show bracket z ≤ 2 * ‖z‖ by linarith [bracket_le z]) j
  rw [mul_pow] at h
  have hW : 0 ≤ W p (1 - u) x z :=
    mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _) (Real.rpow_nonneg (bracket_pos _).le _)
  refine (mul_le_mul_of_nonneg_right h hW).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (weight_radial_le hp hx u (zero_lt_one.trans_le hz) j)
    (by positivity : 0 ≤ (2 : ℝ) ^ j)).trans_eq (by ring)

/-- The relative velocity and the speed are comparable on the whole tail. -/
theorem relative_bounds {v z : Vel} (hv : ‖v‖ ≤ 1) (hz : 4 ≤ ‖z‖) :
    2 ≤ ‖z - v‖ ∧ ‖z‖ ≤ 2 * ‖z - v‖ ∧ ‖z - v‖ ≤ 2 * ‖z‖ := by
  have h := norm_sub_norm_le z v
  have h' := norm_sub_le z v
  constructor
  · linarith
  constructor <;> linarith

/-- Comparison of arbitrary, possibly negative powers on a dyadic annulus. -/
theorem rpow_dyadic_le (a : ℝ) {r R : ℝ} (hR : 0 < R)
    (hr : R ≤ 2 * r) (hr' : r ≤ 2 * R) :
    r ^ a ≤ 2 ^ |a| * R ^ a := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR.le]
    exact Real.rpow_le_rpow (by linarith) hr' ha
  · refine (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < R / 2)
      (by linarith : R / 2 ≤ r) ha).trans_eq ?_
    rw [Real.div_rpow hR.le (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonpos ha,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv, mul_comm]

/-- Joint loss from the power and the logarithm on a dyadic annulus. -/
def dyadicCoeff (a : ℝ) (n : ℕ) : ℝ := 2 ^ |a| * 2 ^ n

/-- The dyadic comparison coefficient is strictly positive. -/
theorem dyadicCoeff_pos (a : ℝ) (n : ℕ) : 0 < dyadicCoeff a n := by
  unfold dyadicCoeff
  positivity

/-- Comparison for the product of a power and a logarithm at comparable radii. -/
theorem radial_dyadic_le (a : ℝ) (n : ℕ) {r R : ℝ} (hR : 2 ≤ R) (hr : 2 ≤ r)
    (hl : R ≤ 2 * r) (hu : r ≤ 2 * R) :
    r ^ a * Real.log r ^ n ≤ dyadicCoeff a n * (R ^ a * Real.log R ^ n) := by
  have hR' : 0 < R := by linarith
  have hr' : 0 < r := by linarith
  have hlog : Real.log r ≤ 2 * Real.log R := by
    have h := Real.log_le_log hr' (show r ≤ R ^ 2 by nlinarith)
    simpa [Real.log_pow] using h
  have hp := pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ r)) hlog n
  rw [mul_pow] at hp
  refine (mul_le_mul (rpow_dyadic_le a hR' hl hu) hp
    (pow_nonneg (Real.log_nonneg (by linarith)) _) (by positivity)).trans_eq ?_
  unfold dyadicCoeff
  ring

/-- The product of the radial factor and B is comparable to the d-th power
times the logarithmic correction, uniformly in the slow velocity. -/
theorem kernel_comparison (γ : ℝ) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) (N : Bool)
    {v z : Vel} (hv : ‖v‖ ≤ 1) (hz : 4 ≤ ‖z‖) :
    (dyadicCoeff (d γ s) (nu N s))⁻¹ * (‖z‖ ^ d γ s * Real.log ‖z‖ ^ nu N s) ≤
      ‖z - v‖ ^ γ * slowWeight s N ‖z - v‖ ∧
    ‖z - v‖ ^ γ * slowWeight s N ‖z - v‖ ≤
      8 * dyadicCoeff (d γ s) (nu N s) * (‖z‖ ^ d γ s * Real.log ‖z‖ ^ nu N s) := by
  obtain ⟨hr, hl, hu⟩ := relative_bounds hv hz
  have hr' : 0 < ‖z - v‖ := by linarith
  have hz' : 2 ≤ ‖z‖ := by linarith
  have hγ := Real.rpow_nonneg (norm_nonneg (z - v)) γ
  obtain ⟨hBl, hBu⟩ := slowWeight_bounds hs hs' N hr
  have he : ‖z - v‖ ^ γ * (‖z - v‖ ^ (2 * s) * Real.log ‖z - v‖ ^ nu N s) =
      ‖z - v‖ ^ d γ s * Real.log ‖z - v‖ ^ nu N s := by
    rw [d, Real.rpow_add hr', mul_assoc]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hBl hγ)
    rw [he, inv_mul_le_iff₀ (dyadicCoeff_pos _ _)]
    exact radial_dyadic_le _ _ hr hz' hu hl
  · refine (mul_le_mul_of_nonneg_left hBu hγ).trans ?_
    rw [mul_left_comm (‖z - v‖ ^ γ), he, mul_assoc 8]
    exact mul_le_mul_of_nonneg_left (radial_dyadic_le _ _ hz' hr hl hu) (by norm_num)

/-- A time derivative on the slow factor can cost an extra positive power. -/
theorem slow_power_le {p : ℝ} (hp : 0 ≤ p) (i : ℕ)
    {v z : Vel} (hv : ‖v‖ ≤ 1) (hz : 4 ≤ ‖z‖) :
    Real.sqrt (1 + ‖z - v‖ ^ 2) ^ (max ((i : ℝ) - p) 0) ≤
      3 ^ i * ‖z‖ ^ (max ((i : ℝ) - p) 0) := by
  have h3 : (1 : ℝ) ≤ 3 := by norm_num
  have hb : bracket (z - v) ≤ 3 * ‖z‖ := by
    linarith [bracket_le (z - v), (relative_bounds hv hz).2.2]
  refine (Real.rpow_le_rpow (bracket_pos _).le hb
    (le_max_right ((i : ℝ) - p) 0)).trans ?_
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (norm_nonneg _)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le h3 (max_le (by linarith) (Nat.cast_nonneg _))

/-- Basic positivity of the product envelope used in the stated approximation. -/
theorem phase_weight_nonneg (p t : ℝ) (x z : Vel) (j : ℕ) :
    0 ≤ bracket z ^ j * W p t x z :=
  mul_nonneg (pow_nonneg (bracket_pos _).le _)
    (mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _) (Real.rpow_nonneg (bracket_pos _).le _))

/-- The undifferentiated envelope never exceeds one. -/
theorem weight_le_one {p : ℝ} (hp : 0 ≤ p) (t : ℝ) (x z : Vel) :
    W p t x z ≤ 1 := by
  have hm : 0 ≤ m p := by unfold m; linarith
  unfold W
  refine (mul_le_of_le_one_left (Real.rpow_nonneg (bracket_pos _).le _)
    (Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _) (neg_nonpos.mpr hp))).trans ?_
  exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _) (neg_nonpos.mpr hm)

/-- Uniform control of the differentiated slow weight at bounded radius. -/
theorem slow_bounded {p s R r : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s) (N : Bool)
    (hr : 0 ≤ r) (hr' : r ≤ R + 1) (i : ℕ) :
    slowWeight s N r * Real.sqrt (1 + r ^ 2) ^ (max ((i : ℝ) - p) 0) ≤
      (R + 2) ^ (2 * s) * Real.log (R + 3) ^ nu N s * (R + 2) ^ i := by
  have hb : Real.sqrt (1 + r ^ 2) ≤ R + 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hR : 1 ≤ R + 2 := by linarith
  have hlog : 0 ≤ Real.log (2 + r) := Real.log_nonneg (by linarith)
  refine mul_le_mul ?_ ?_ (by positivity) (mul_nonneg (by positivity)
    (pow_nonneg (Real.log_nonneg (by linarith)) _))
  · exact mul_le_mul (Real.rpow_le_rpow (Real.sqrt_nonneg _) hb (by positivity))
      (pow_le_pow_left₀ hlog (Real.log_le_log (by linarith) (by linarith)) _)
      (by positivity) (by positivity)
  · rw [← Real.rpow_natCast (R + 2) i]
    exact (Real.rpow_le_rpow (Real.sqrt_nonneg _) hb (le_max_right ((i : ℝ) - p) 0)).trans
      (Real.rpow_le_rpow_of_exponent_le hR (max_le (by linarith) (Nat.cast_nonneg i)))

end Boltzmann.Fast
