module

public import BoltzmannBlowup.Parameters
public import BoltzmannBlowup.Collision.Geometry
public import BoltzmannBlowup.Data.Analytic
public import Mathlib.Tactic.FieldSimp

/-!
# Moving coordinates and the weights before focusing

For §2.5, `eq:product` (2.7), we differentiate by taking finite differences
along free characteristics. We use a slightly larger width power in
`orderWeight` to absorb the logarithm in the width. The cubic tail suffices
for all hard potentials. The time-dependent Gaussian allows us to absorb
the relative speed in the integral equation. The stronger `pairWeight`
retains both tails for the estimate in the phase Sobolev norm.
-/

@[expose] public section
noncomputable section

open Set

namespace BoltzmannBlowup.Regular

/-- The initial position and the velocity of a free characteristic. -/
abbrev Phase := Vel × Vel

/-- A field in characteristic coordinates. -/
abbrev Field := ℝ → Phase → ℝ

/-- The value at time `t` on the free line from the phase point `z`. -/
def moving (f : Gas) (t : ℝ) (z : Phase) : ℝ := f t (z.1 + t • z.2) z.2

/-- The nonlinear contribution in the integrated equation. -/
def residue (k : Kernel) (d : ℝ) (f : Gas) (t : ℝ) (z : Phase) : ℝ :=
  moving f t z - datum k d z.1 z.2

/-- Mixed forward differences with arbitrary phase increments. -/
def diff (F : Phase → ℝ) : List Phase → Phase → ℝ
  | [], z => F z
  | h :: l, z => diff F l (z + h) - diff F l z

/-- The focusing variable `Y` along the line issued from `z`. -/
def Y (z : Phase) : Vel := z.1 + z.2

/-- A polynomial radius comparable with `V + |Y|`. -/
def radius (z : Phase) : ℝ := 1 + ‖z.2‖ + ‖Y z‖

/-- A power absorbing the logarithmic correction in the width. -/
def cost (k : Kernel) : ℝ := widthExponent k + 1/24

/-- Polynomial factor in the bound for differences of order `j`. -/
def orderWeight (k : Kernel) (j : ℕ) (z : Phase) : ℝ :=
  (radius z ^ cost k) ^ j / radius z ^ 3

/-- Gaussian weight on the slab, with an adjustable loss for bounded shifts. -/
def Z (k : Kernel) (j : ℕ) (c t : ℝ) (z : Phase) : ℝ :=
  orderWeight k j z * Real.exp (-(c - t / 4) * ‖Y z‖ ^ 2)

/-- Extra tail retained in the product estimate for the collision operator. -/
def pairWeight (z : Phase) : ℝ := ((1 + ‖Y z‖) / radius z) ^ 3

/-- The radius dominates one. -/
theorem radius_one (z : Phase) : 1 ≤ radius z := by
  unfold radius
  linarith [norm_nonneg z.2, norm_nonneg (Y z)]

/-- The radius is strictly positive. -/
theorem radius_pos (z : Phase) : 0 < radius z := zero_lt_one.trans_le (radius_one z)

/-- The radius dominates the initial velocity bracket. -/
theorem bracket_le_radius (z : Phase) : bracket z.2 ≤ radius z := by
  have hr := radius_pos z
  have hb := bracket_pos z.2
  have h : bracket z.2 ≤ 1 + ‖z.2‖ := by
    nlinarith [bracket_sq z.2, norm_nonneg z.2]
  exact h.trans (le_add_of_nonneg_right (norm_nonneg _))

/-- Recover the velocity bracket at the cost of a polynomial in the focusing variable. -/
theorem radius_le_bracket (z : Phase) : radius z ≤ 2 * bracket z.2 * (1 + ‖Y z‖) := by
  have h : 1 ≤ bracket z.2 :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hu : ‖z.2‖ ≤ bracket z.2 :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
  unfold radius
  nlinarith [norm_nonneg (Y z)]

/-- The enlarged width exponent lies in the unit interval. -/
theorem cost_range (k : Kernel) : 0 ≤ cost k ∧ cost k ≤ 1 := by
  unfold cost
  constructor <;> linarith [(width_range k).1, (width_range k).2]

/-- Even at the ceiling of the Sobolev exponent, four powers of the
radius suffice for all phase derivatives. -/
theorem cost_sobolev (k : Kernel) {j : ℕ} (hj : j ≤ ⌈sobolevIndex k⌉₊) :
    cost k * j ≤ 4 := by
  have hs : 0 ≤ sobolevIndex k := by linarith [(sobolev_index_bounds k).1]
  have h : (j : ℝ) < sobolevIndex k + 1 :=
    lt_of_le_of_lt (Nat.cast_le.mpr hj) (Nat.ceil_lt_add_one hs)
  have h₁ := mul_le_mul_of_nonneg_left h.le (cost_range k).1
  refine h₁.trans ?_
  have ha : 0 < 2 * widthExponent k := by linarith [(width_range k).1]
  have h₂ : widthExponent k * (2 * sobolevIndex k - 3) = 3 + 2 * k.γ := by
    unfold sobolevIndex
    linarith only [div_mul_cancel₀ (3 + 2 * k.γ) ha.ne']
  unfold cost
  have h₃ : 3 * widthExponent k = 2 - k.γ := by unfold widthExponent; ring
  linarith only [h₂, h₃, k.le_one, (sobolev_index_bounds k).2]

/-- The phase weight is strictly positive. -/
theorem orderWeight_pos (k : Kernel) (j : ℕ) (z : Phase) : 0 < orderWeight k j z := by
  have := radius_pos z
  unfold orderWeight
  positivity

/-- The weight in (2.7) is strictly positive. -/
theorem Z_pos (k : Kernel) (j : ℕ) (c t : ℝ) (z : Phase) : 0 < Z k j c t z :=
  mul_pos (orderWeight_pos k j z) (Real.exp_pos _)

/-- The extra tail costs at most one. -/
theorem pairWeight_le (z : Phase) : pairWeight z ≤ 1 := by
  unfold pairWeight
  have h := radius_pos z
  exact pow_le_one₀ (by positivity) ((div_le_one h).mpr (by unfold radius; linarith [norm_nonneg z.2]))

/-- The extra tail is nonnegative. -/
theorem pairWeight_nonneg (z : Phase) : 0 ≤ pairWeight z := by
  unfold pairWeight
  have := radius_pos z
  positivity

/-- Absorb arbitrary polynomial losses in a Gaussian of arbitrarily small rate. -/
theorem poly_exp (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
      (1 + x) ^ n ≤ C * Real.exp (δ * x ^ 2) := by
  refine ⟨Real.exp ((n : ℝ) ^ 2 / (4 * δ)), Real.exp_pos _, fun x hx => ?_⟩
  have h : 1 + x ≤ Real.exp x := by simpa only [add_comm] using Real.add_one_le_exp x
  refine (pow_le_pow_left₀ (by linarith) h n).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have h₁ : 0 < 4 * δ := by positivity
  rw [← sub_le_iff_le_add, le_div_iff₀ h₁]
  nlinarith only [sq_nonneg ((n : ℝ) - 2 * δ * x)]

/-- Translation of the focusing coordinate. -/
theorem Y_add (z h : Phase) : Y (z + h) = Y z + Y h := by
  simp only [Y, Prod.fst_add, Prod.snd_add]
  abel

/-- The focusing coordinate of a phase displacement. -/
theorem Y_norm (h : Phase) : ‖Y h‖ ≤ 2 * ‖h‖ := by
  unfold Y
  linarith only [norm_add_le h.1 h.2, norm_fst_le h, norm_snd_le h]

/-- Translation on a bounded set of displacements preserves the phase radius
up to a constant. -/
theorem radius_shift {D : ℝ} {h : Phase} (hh : ‖h‖ ≤ D) (z : Phase) :
    radius (z + h) ≤ (1 + 3 * D) * radius z := by
  have hD : 0 ≤ D := (norm_nonneg _).trans hh
  have hy : radius (z + h) ≤ radius z + 3 * D := by
    simp only [radius, Prod.snd_add, Y_add]
    linarith only [norm_add_le z.2 h.2, norm_add_le (Y z) (Y h), Y_norm h, hh, norm_snd_le h]
  nlinarith only [hy, mul_le_mul_of_nonneg_left (radius_one z) hD]

/-- Estimate a dilated width by a linear loss in the scale. -/
theorem cost_scale (k : Kernel) {A x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hA : 1 ≤ A) (h : x ≤ A * y) :
    x ^ cost k ≤ A * y ^ cost k := by
  have h₁ : 0 ≤ A := zero_le_one.trans hA
  refine (Real.rpow_le_rpow hx h (cost_range k).1).trans ?_
  rw [Real.mul_rpow h₁ hy]
  have hs : A ^ cost k ≤ A := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hA (cost_range k).2
  exact mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hy _)

/-- A bounded shift changes the polynomial weight by a bounded factor. -/
theorem orderWeight_shift (k : Kernel) (j : ℕ) {D : ℝ} {h : Phase}
    (hh : ‖h‖ ≤ D) (z : Phase) :
    orderWeight k j (z + h) ≤ (1 + 3 * D) ^ (j + 3) * orderWeight k j z := by
  have hD : 0 ≤ D := (norm_nonneg _).trans hh
  have h₁ := radius_pos z
  have h₂ := radius_pos (z + h)
  have h₃ : 1 ≤ 1 + 3 * D := by linarith
  have h₄ : radius z ≤ (1 + 3 * D) * radius (z + h) := by
    simpa only [add_neg_cancel_right] using radius_shift (h := -h) (by rwa [norm_neg] : ‖-h‖ ≤ D)
      (z + h)
  have h₅ := pow_le_pow_left₀ (Real.rpow_nonneg h₂.le _)
    (cost_scale k h₂.le h₁.le h₃ (radius_shift hh z)) j
  unfold orderWeight
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul h₅ (pow_le_pow_left₀ h₁.le h₄ 3) (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow, mul_pow, pow_add]
  ring

private theorem gaussian_translate {x y D a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hh : x ≤ y + D) (hd : 0 ≤ D) (ha : 0 ≤ a) (ha' : a ≤ 1) (hab : a < b) :
    -(b * y ^ 2) ≤ D ^ 2 + D ^ 2 / (b-a) - a * x ^ 2 := by
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hh 2) ha
  have h₂ := mul_le_mul_of_nonneg_right ha' (show 0 ≤ 2 * y * D + D ^ 2 by positivity)
  have h₃ : 2 * y * D - (b-a) * y ^ 2 ≤ D ^ 2 / (b-a) := by
    rw [le_div_iff₀ (sub_pos.mpr hab)]
    nlinarith only [sq_nonneg ((b-a) * y - D)]
  linarith only [h₁,h₂,h₃]

/-- Uniform translation of the time-dependent weight, with an arbitrarily
small weakening of the exponent of the Gaussian. -/
theorem Z_shift (k : Kernel) (j : ℕ) {D c c' : ℝ} (hD : 0 ≤ D)
    (hc : 1 / 2 ≤ c) (hc' : c < c') (h₁ : c' ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ z h : Phase, ‖h‖ ≤ D →
      Z k j c' t (z + h) ≤ C * Z k j c t z := by
  let A := (1 + 3 * D) ^ (j + 3)
  let B := (2 * D) ^ 2 + (2 * D) ^ 2 / (c' - c)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A * Real.exp B, mul_pos hA (Real.exp_pos _), fun t ht z h hh => ?_⟩
  have hy : ‖Y z‖ ≤ ‖Y (z + h)‖ + 2 * D := by
    rw [Y_add]
    have hs := norm_sub_le (Y z + Y h) (Y h)
    rw [add_sub_cancel_right] at hs
    linarith only [hs, Y_norm h, hh]
  have he : Real.exp (-(c' - t / 4) * ‖Y (z + h)‖ ^ 2) ≤
      Real.exp B * Real.exp (-(c - t / 4) * ‖Y z‖ ^ 2) := by
    rw [← Real.exp_add, Real.exp_le_exp, neg_mul, neg_mul, ← sub_eq_add_neg]
    have hs := gaussian_translate (norm_nonneg _) (norm_nonneg _) hy (by positivity)
      (a := c - t/4) (b := c' - t/4) (by linarith [ht.2]) (by linarith [ht.1]) (by linarith)
    rw [sub_sub_sub_cancel_right] at hs
    exact hs
  unfold Z
  rw [mul_mul_mul_comm A]
  exact mul_le_mul (orderWeight_shift k j hh z) he (Real.exp_pos _).le
    (mul_nonneg hA.le (orderWeight_pos k j z).le)

end BoltzmannBlowup.Regular
