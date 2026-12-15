module

public import BoltzmannBlowup.Collision.Origin
public import BoltzmannBlowup.Singularity.Density

/-!
# A product majorant for the gain at incoming velocity zero

For the stationary case of (2.2), fix the outgoing direction σ and
decompose the incoming partner w into a scalar component along σ and
a vector in its orthogonal plane. The product of the two squared outgoing
brackets has an exact formula in these variables. This gives integrable
powers in dimensions one and two, with no singular factor on the axis.

§2.6, the gain estimate for `eq:sing` (1.3). Main declarations `origin_bracket_product`,
`origin_bracket_lower` and `gain_integrand_le`.
-/

@[expose] public section

namespace BoltzmannBlowup

/-- For every hard potential in the manuscript the relative speed at
incoming velocity zero is bounded by the partner bracket. -/
theorem speed_le_bracket (k : Kernel) (w : Vel) : speed k w ≤ bracket w := by
  have hb : 1 ≤ bracket w :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hw : ‖w‖ ≤ bracket w :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
  calc
    _ ≤ bracket w ^ k.γ := Real.rpow_le_rpow (norm_nonneg w) hw k.nonneg
    _ ≤ bracket w ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb k.le_one
    _ = _ := Real.rpow_one _

/-- The profile is bounded by the same cubic tail for the full γ interval. -/
theorem profile_le_cubic (k : Kernel) (w : Vel) : profile k w ≤ 1 / bracket w ^ 3 := by
  have hb : 1 ≤ bracket w :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  calc
    _ ≤ 1 / bracket w ^ degree k := hard_profile_le k w
    _ ≤ 1 / bracket w ^ (3 : ℝ) :=
      one_div_le_one_div_of_le (Real.rpow_pos_of_pos (zero_lt_one.trans_le hb) _)
        (Real.rpow_le_rpow_of_exponent_le hb (le_add_of_nonneg_right k.nonneg))
    _ = _ := by rw [Real.rpow_ofNat]

/-- Pythagoras in the decomposition of w relative to the outgoing direction. -/
theorem transverse_sq (w σ : Vel) (hσ : ‖σ‖ = 1) :
    ‖w - (inner ℝ σ w) • σ‖ ^ 2 = ‖w‖ ^ 2 - (inner ℝ σ w) ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm σ w, norm_smul,
    hσ, mul_one, Real.norm_eq_abs, sq_abs]
  ring

/-- The angular denominator of (2.4) at zero incoming velocity, before
any integration over σ. -/
theorem origin_bracket_product (w σ : Vel) (hσ : ‖σ‖ = 1) :
    (bracket (postV 0 w σ) * bracket (postW 0 w σ)) ^ 2 =
      1 + ‖w‖ ^ 2 + ‖w‖ ^ 2 * ‖w - (inner ℝ σ w) • σ‖ ^ 2 / 4 := by
  obtain ⟨hv, hw⟩ := outgoing_brackets 0 w σ hσ
  rw [mul_pow, hv, hw, bracket_sq, bracket_sq, norm_zero, zero_add, zero_sub,
    norm_neg, real_inner_comm σ w, transverse_sq w σ hσ]
  ring

/-- Each pair of outgoing brackets recovers both the incoming bracket
and a factor with cubic decay in the transverse variable. -/
theorem origin_bracket_lower (w σ : Vel) (hσ : ‖σ‖ = 1) :
    bracket w * bracket (w - (inner ℝ σ w) • σ) / 2 ≤
      bracket (postV 0 w σ) * bracket (postW 0 w σ) := by
  have hp : 0 ≤ bracket (postV 0 w σ) * bracket (postW 0 w σ) := by
    unfold bracket
    positivity
  have hsq : (bracket w * bracket (w - (inner ℝ σ w) • σ) / 2) ^ 2 ≤
      (bracket (postV 0 w σ) * bracket (postW 0 w σ)) ^ 2 := by
    rw [origin_bracket_product w σ hσ, div_pow, mul_pow, bracket_sq, bracket_sq]
    linarith only [transverse_sq w σ hσ, sq_nonneg ‖w‖, sq_nonneg (inner ℝ σ w)]
  exact (Real.le_sqrt_of_sq_le hsq).trans (Real.sqrt_sq hp).le

private theorem cubic_reduction {x y r a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) (hxy : r * a / 2 ≤ x * y)
    (hbr : b ≤ r ^ 2) :
    r * (1 / x ^ 3 * (1 / y ^ 3)) ≤ 32 * (1 / b * (1 / a ^ 3)) := by
  rw [div_mul_div_comm, div_mul_div_comm]
  simp only [one_mul, mul_one_div]
  rw [div_le_div_iff₀ (show 0 < x ^ 3 * y ^ 3 by positivity)
    (show 0 < b * a ^ 3 by positivity)]
  have ht := mul_le_mul_of_nonneg_right hbr (show 0 ≤ r * a ^ 3 by positivity)
  have hp := pow_le_pow_left₀ (show 0 ≤ r * a / 2 by positivity) hxy 3
  linarith only [ht, hp, show 0 ≤ x ^ 3 * y ^ 3 by positivity]

/-- Pointwise majorant for the actual time-independent gain integrand.
The decay is quadratic on the axis and cubic on its orthogonal plane. -/
theorem gain_integrand_le (k : Kernel) (w : Vel) (σ : Metric.sphere (0 : Vel) 1) :
    gainIntegrand k (profile k) (w, σ) ≤
      32 * ((1 + ‖inner ℝ σ.val w‖ ^ 2) ^ ((-2 : ℝ) / 2) *
        (1 + ‖w - (inner ℝ σ.val w) • σ.val‖ ^ 2) ^ ((-3 : ℝ) / 2)) := by
  have hσ : ‖σ.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using σ.property
  have hp (v : Vel) : 0 < bracket v := by unfold bracket; positivity
  have hb : 1 + ‖inner ℝ σ.val w‖ ^ 2 ≤ bracket w ^ 2 := by
    rw [bracket_sq, Real.norm_eq_abs, sq_abs]
    linarith only [transverse_sq w σ.val hσ, sq_nonneg ‖w - (inner ℝ σ.val w) • σ.val‖]
  let v := postV 0 w σ.val
  let u := postW 0 w σ.val
  let z := w - (inner ℝ σ.val w) • σ.val
  calc
    _ ≤ bracket w * (1 / bracket v ^ 3 * (1 / bracket u ^ 3)) :=
      mul_le_mul (speed_le_bracket k w)
        (mul_le_mul (profile_le_cubic k v) (profile_le_cubic k u) (profile_pos k u).le
          ((profile_pos k v).le.trans (profile_le_cubic k v)))
        (mul_nonneg (profile_pos k v).le (profile_pos k u).le) (hp w).le
    _ ≤ 32 * (1 / (1 + ‖inner ℝ σ.val w‖ ^ 2) * (1 / bracket z ^ 3)) :=
      cubic_reduction (hp v) (hp u) (hp w) (hp z) (by positivity)
        (origin_bracket_lower w σ.val hσ) hb
    _ = _ := by
      change _ = 32 * ((1 + ‖inner ℝ σ.val w‖ ^ 2) ^ ((-2 : ℝ) / 2) *
        (1 + ‖z‖ ^ 2) ^ ((-3 : ℝ) / 2))
      unfold bracket
      rw [show (-2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one,
        Real.rpow_div_two_eq_sqrt _ (show 0 ≤ 1 + ‖z‖ ^ 2 by positivity),
        Real.rpow_neg (Real.sqrt_nonneg (1 + ‖z‖ ^ 2)), Real.rpow_ofNat,
        one_div, one_div]

end BoltzmannBlowup
