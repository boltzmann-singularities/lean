module

public import BoltzmannSoft.Collision.Geometry
public import BoltzmannSoft.Data.Analytic
public import Mathlib.Tactic.FieldSimp

/-!
# Moving coordinates and logarithmic weights

In §2.4, `eq:product` (2.8), a characteristic has initial phase
`z = (y,v)` and conserved coordinate `Y z = y + v`. In these coordinates
`Z k j (1/2)` is the manuscript's exact order-j weight. A variable Gaussian
rate permits bounded shifts in `Z_shift`. The dilation bounds
`profile_scale` and `radial_scale` retain the logarithmic factors.
-/

@[expose] public section
noncomputable section

open Set

namespace BoltzmannSoft.Regular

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

/-- The scalar width function D in (1.2). -/
def radialWidth (k : Kernel) (r : ℝ) : ℝ :=
  r ^ widthExponent k * Real.log (Real.exp 1 + r) ^ (1 / 24 : ℝ)

/-- Phase radius used in the width factor of (2.8). -/
def paperRadius (z : Phase) : ℝ := bracket z.2 + ‖Y z‖

/-- The factor B(V)D(V + |Y|)ʲ of the pre-focus weight. -/
def orderWeight (k : Kernel) (j : ℕ) (z : Phase) : ℝ :=
  profile k z.2 * radialWidth k (paperRadius z) ^ j

/-- The time-independent weight in characteristic coordinates, with Gaussian rate c. -/
def Z (k : Kernel) (j : ℕ) (c : ℝ) (z : Phase) : ℝ :=
  orderWeight k j z * Real.exp (-c * ‖Y z‖ ^ 2)

/-- The bracket is bounded by one plus the norm. -/
theorem bracket_le_norm (v : Vel) : bracket v ≤ 1 + ‖v‖ := by
  nlinarith only [bracket_sq v,bracket_pos v,norm_nonneg v]

/-- The two phase radii used in the estimates are equivalent. -/
theorem paperRadius_le (z : Phase) : paperRadius z ≤ radius z ∧ radius z ≤ 2 * paperRadius z := by
  unfold paperRadius radius
  constructor <;> linarith only [bracket_le_norm z.2,one_le_bracket z.2,norm_le_bracket z.2,norm_nonneg (Y z)]

/-- Positivity of the phase radius. -/
theorem paperRadius_pos (z : Phase) : 0 < paperRadius z :=
  add_pos_of_pos_of_nonneg (bracket_pos _) (norm_nonneg _)

/-- Positivity of the width at every positive scalar argument. -/
theorem radial_pos (k : Kernel) {R : ℝ} (hR : 0 < R) : 0 < radialWidth k R := by
  have h : 0 < Real.log (Real.exp 1 + R) := Real.log_pos
    (lt_add_of_lt_of_nonneg (Real.one_lt_exp_iff.mpr zero_lt_one) hR.le)
  unfold radialWidth
  positivity

/-- The algebraic part of the weight is positive. -/
theorem orderWeight_pos (k : Kernel) (j : ℕ) (z : Phase) : 0 < orderWeight k j z :=
  mul_pos (profile_pos ..) (pow_pos (radial_pos _ (paperRadius_pos _)) _)

/-- Strict positivity of the transported weight. -/
theorem Z_pos (k : Kernel) (j : ℕ) (c : ℝ) (z : Phase) : 0 < Z k j c z :=
  mul_pos (orderWeight_pos k j z) (Real.exp_pos _)

/-- The width at radius at least one is at least one. -/
theorem radial_one (k : Kernel) {r : ℝ} (hr : 1 ≤ r) : 1 ≤ radialWidth k r := by
  have hl : 1 ≤ Real.log (Real.exp 1 + r) := by
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right (zero_le_one.trans hr))
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hr (widthExponent_pos k).le)
    (Real.one_le_rpow hl (by norm_num))

/-- Dilation estimate for the logarithmic correction on the positive half-line. -/
theorem log_scale {A R S : ℝ} (hA : 1 ≤ A) (hR : 0 < R) (hS : 0 < S) (h : R ≤ A * S) :
    Real.log (Real.exp 1 + R) ≤ A * Real.log (Real.exp 1 + S) := by
  have ha := zero_lt_one.trans_le hA
  have hl : 1 ≤ Real.log (Real.exp 1 + S) := by
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right hS.le)
  have h' : Real.exp 1 + R ≤ A * (Real.exp 1 + S) := by
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left (Real.exp_pos _).le hA) h
  refine (Real.log_le_log (by positivity) h').trans ?_
  rw [Real.log_mul ha.ne' (by positivity)]
  linarith only [Real.log_le_sub_one_of_pos ha,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hA)]

private theorem rpow_scale {A R S a : ℝ} {n : ℕ} (hA : 1 ≤ A) (hR : 0 < R)
    (hS : 0 < S) (h : R ≤ A * S) (ha : 0 ≤ a) (hn : a ≤ n) :
    R ^ a ≤ A ^ n * S ^ a := by
  refine (Real.rpow_le_rpow hR.le h ha).trans ?_
  rw [Real.mul_rpow (zero_le_one.trans hA) hS.le]
  have hc := Real.rpow_le_rpow_of_exponent_le hA hn
  rw [Real.rpow_natCast] at hc
  exact mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hS.le _)

/-- A polynomial loss of degree three controls the width under dilation. -/
theorem radial_scale (k : Kernel) {A R S : ℝ} (hA : 1 ≤ A) (hR : 0 < R) (hS : 0 < S)
    (h : R ≤ A * S) : radialWidth k R ≤ A ^ 3 * radialWidth k S := by
  have hl (x : ℝ) (hx : 0 < x) : 0 < Real.log (Real.exp 1 + x) := Real.log_pos
    (lt_add_of_lt_of_nonneg (Real.one_lt_exp_iff.mpr zero_lt_one) hx.le)
  have ha := zero_lt_one.trans_le hA
  have h₁ := rpow_scale hA hR hS h (a := widthExponent k) (n := 2)
    (widthExponent_pos k).le (by unfold widthExponent; push_cast; linarith only [k.gt_neg_three])
  have h₂ := rpow_scale hA (hl _ hR) (hl _ hS) (log_scale hA hR hS h)
    (a := 1/24) (n := 1) (by norm_num) (by norm_num)
  unfold radialWidth
  exact (mul_le_mul h₁ h₂ (Real.rpow_nonneg (hl _ hR).le _) (by positivity)).trans_eq (by ring)

/-- The reciprocal tail loses at most five powers under dilation. -/
theorem profile_scale (k : Kernel) {A : ℝ} {u v : Vel} (hA : 1 ≤ A)
    (h : bracket v ≤ A * bracket u) : profile k u ≤ A ^ 5 * profile k v := by
  have hu := bracket_pos u
  have hv := bracket_pos v
  have hlu := profile_log_pos u
  have hlv := profile_log_pos v
  have ha := zero_lt_one.trans_le hA
  have h₁ := rpow_scale hA hv hu h (a := degree k) (n := 4)
    (degree_pos k).le (by unfold degree; push_cast; linarith only [k.le_one])
  have h₂ := rpow_scale hA hlv hlu (log_scale hA hv hu h)
    (a := 9/10) (n := 1) (by norm_num) (by norm_num)
  unfold profile
  rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq (by ring)

/-- Two-sided bracket comparison under any bounded displacement. -/
theorem bracket_shift {v b : Vel} {D : ℝ} (h : ‖b‖ ≤ D) :
    bracket (v+b) ≤ (2 + D) * bracket v ∧ bracket v ≤ (2 + D) * bracket (v+b) := by
  have hc (x y : Vel) (hy : ‖y‖ ≤ D) : bracket (x+y) ≤ (2+D) * bracket x := by
    have hd := (norm_nonneg _).trans hy
    linarith only [bracket_le_norm (x+y),norm_add_le x y,hy,norm_le_bracket x,
      one_le_bracket x,mul_le_mul_of_nonneg_left (one_le_bracket x) hd]
  exact ⟨hc v b h,by simpa only [add_neg_cancel_right] using hc (v+b) (-b) (by rwa [norm_neg])⟩

/-- At the transported radius the width is at least the initial width. -/
theorem width_le_radial (k : Kernel) (z : Phase) :
    width k z.2 ≤ radialWidth k (paperRadius z) := by
  simpa only [one_pow, one_mul, radialWidth, width] using radial_scale k (A := 1) le_rfl (bracket_pos z.2) (paperRadius_pos z)
    (by rw [one_mul]; exact le_add_of_nonneg_right (norm_nonneg _))

/-- An extra factor polynomial in |Y| accounts for enlarging the radius in D. -/
theorem radial_le_width (k : Kernel) (z : Phase) :
    radialWidth k (paperRadius z) ≤ (1 + ‖Y z‖) ^ 3 * width k z.2 := by
  refine radial_scale k (le_add_of_nonneg_right (norm_nonneg _))
    (paperRadius_pos z) (bracket_pos z.2) ?_
  unfold paperRadius
  linarith only [mul_le_mul_of_nonneg_left (one_le_bracket z.2) (norm_nonneg (Y z))]

/-- The phase factor increases with the differentiation order. -/
theorem Z_zero_le (k : Kernel) (j : ℕ) (c : ℝ) (z : Phase) :
    Z k 0 c z ≤ Z k j c z := by
  have h : 1 ≤ paperRadius z :=
    (one_le_bracket _).trans (le_add_of_nonneg_right (norm_nonneg _))
  unfold Z orderWeight
  rw [pow_zero]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (one_le_pow₀ (radial_one k h)) (profile_pos ..).le)
    (Real.exp_pos _).le

/-- Bounded displacements change the algebraic part by a bounded factor. -/
theorem orderWeight_shift (k : Kernel) (j : ℕ) {D : ℝ} {h : Phase}
    (hh : ‖h‖ ≤ D) (z : Phase) :
    orderWeight k j (z + h) ≤
      ((2 + D) ^ 5 * (2 * (1 + 3 * D)) ^ (3 * j)) * orderWeight k j z := by
  have hD : 0 ≤ D := (norm_nonneg _).trans hh
  have hh' : ‖h.2‖ ≤ D := (norm_snd_le h).trans hh
  have hb := profile_scale k (by linarith : 1 ≤ 2 + D)
    (bracket_shift (v := z.2) hh').2
  have hr : paperRadius (z + h) ≤ 2 * (1 + 3 * D) * paperRadius z :=
    (paperRadius_le _).1.trans ((radius_shift hh z).trans
      ((mul_le_mul_of_nonneg_left (paperRadius_le z).2 (by positivity : 0 ≤ 1 + 3 * D)).trans_eq
        (by ring)))
  have hw := radial_scale k (by linarith : 1 ≤ 2 * (1 + 3 * D))
    (paperRadius_pos _) (paperRadius_pos _) hr
  have hp := profile_pos k z.2
  refine (mul_le_mul hb (pow_le_pow_left₀ (radial_pos _ (paperRadius_pos _)).le hw j)
    (pow_nonneg (radial_pos _ (paperRadius_pos _)).le _) (by positivity)).trans_eq ?_
  rw [mul_pow, pow_mul]
  unfold orderWeight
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

/-- Uniform translation of the weight, with an arbitrarily
small weakening of the exponent of the Gaussian. -/
theorem Z_shift (k : Kernel) (j : ℕ) {D c c' : ℝ} (hD : 0 ≤ D)
    (hc : 1 / 2 ≤ c) (hc' : c < c') (h₁ : c' ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ z h : Phase, ‖h‖ ≤ D →
      Z k j c' (z + h) ≤ C * Z k j c z := by
  let A := (2 + D) ^ 5 * (2 * (1 + 3 * D)) ^ (3 * j)
  let B := (2 * D) ^ 2 + (2 * D) ^ 2 / (c' - c)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A * Real.exp B, mul_pos hA (Real.exp_pos _), fun z h hh => ?_⟩
  have hy : ‖Y z‖ ≤ ‖Y (z + h)‖ + 2 * D := by
    rw [Y_add]
    have hs := norm_sub_le (Y z + Y h) (Y h)
    rw [add_sub_cancel_right] at hs
    linarith only [hs, Y_norm h, hh]
  have he : Real.exp (-c' * ‖Y (z + h)‖ ^ 2) ≤
      Real.exp B * Real.exp (-c * ‖Y z‖ ^ 2) := by
    rw [← Real.exp_add, Real.exp_le_exp, neg_mul, neg_mul, ← sub_eq_add_neg]
    have hs := gaussian_translate (norm_nonneg _) (norm_nonneg _) hy (by positivity)
      (a := c) (b := c') (by linarith) (by linarith) hc'
    exact hs
  unfold Z
  rw [mul_mul_mul_comm A]
  exact mul_le_mul (orderWeight_shift k j hh z) he (Real.exp_pos _).le
    (mul_nonneg hA.le (orderWeight_pos k j z).le)

end BoltzmannSoft.Regular
