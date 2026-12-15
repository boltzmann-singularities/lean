module

public import BoltzmannBlowup.Regularity.Remainder
public import BoltzmannBlowup.Remainder.Limit

/-!
# Logarithmic weights in the pre-focus product estimate

For §2.5, `eq:product` (2.7), `paperWeight` uses exactly the radius
$V+|Y|$ in the width and the stated time-dependent Gaussian.
`profile_scale`, `radial_scale` and `bracket_compare` give the polynomial
losses used both in the product estimate and in retaining both tails.
-/

@[expose] public section
noncomputable section

open Set

namespace BoltzmannBlowup.Regular

/-- Phase radius used in the width factor of (2.7). -/
def paperRadius (z : Phase) : ℝ := bracket z.2 + ‖Y z‖

/-- The manuscript's weight of order `j` for the product estimate, read
on the free line issued from `z`. -/
def paperWeight (k : Kernel) (j : ℕ) : Field := fun t z =>
  profile k z.2 * radialWidth k (paperRadius z) ^ j * Real.exp (-((3 - t)/4) * ‖Y z‖ ^ 2)

/-- The velocity bracket is at least one. -/
theorem bracket_one (v : Vel) : 1 ≤ bracket v :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

/-- The velocity norm is bounded by the bracket. -/
theorem norm_le_bracket (v : Vel) : ‖v‖ ≤ bracket v :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)

/-- The bracket is bounded by one plus the norm. -/
theorem bracket_le_norm (v : Vel) : bracket v ≤ 1 + ‖v‖ := by
  nlinarith only [bracket_sq v,bracket_pos v,norm_nonneg v]

/-- The two phase radii used in the estimates are equivalent. -/
theorem paperRadius_le (z : Phase) : paperRadius z ≤ radius z ∧ radius z ≤ 2 * paperRadius z := by
  unfold paperRadius radius
  constructor <;> linarith only [bracket_le_norm z.2,bracket_one z.2,norm_le_bracket z.2,norm_nonneg (Y z)]

/-- Positivity of the phase radius. -/
theorem paperRadius_pos (z : Phase) : 0 < paperRadius z :=
  add_pos_of_pos_of_nonneg (bracket_pos _) (norm_nonneg _)

/-- Positivity of the width at every positive scalar argument. -/
theorem radial_pos (k : Kernel) {R : ℝ} (hR : 0 < R) : 0 < radialWidth k R := by
  have h : 0 < Real.log (Real.exp 1 + R) := Real.log_pos
    (lt_add_of_lt_of_nonneg (Real.one_lt_exp_iff.mpr zero_lt_one) hR.le)
  unfold radialWidth
  positivity

/-- Positivity of the paper's weight. -/
theorem paperWeight_pos (k : Kernel) (j : ℕ) (t : ℝ) (z : Phase) :
    0 < paperWeight k j t z :=
  mul_pos (mul_pos (profile_pos ..) (pow_pos (radial_pos _ (paperRadius_pos _)) _)) (Real.exp_pos _)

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

/-- A polynomial loss of degree two controls the width under dilation. -/
theorem radial_scale (k : Kernel) {A R S : ℝ} (hA : 1 ≤ A) (hR : 0 < R) (hS : 0 < S)
    (h : R ≤ A * S) : radialWidth k R ≤ A ^ 2 * radialWidth k S := by
  have hl (x : ℝ) (hx : 0 < x) : 0 < Real.log (Real.exp 1 + x) := Real.log_pos
    (lt_add_of_lt_of_nonneg (Real.one_lt_exp_iff.mpr zero_lt_one) hx.le)
  have ha := zero_lt_one.trans_le hA
  have h₁ := rpow_scale hA hR hS h (a := widthExponent k) (n := 1)
    (by linarith only [(width_range k).1]) (by push_cast; linarith only [(width_range k).2])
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
    (by unfold degree; linarith only [k.nonneg]) (by unfold degree; push_cast; linarith only [k.le_one])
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
      bracket_one x,mul_le_mul_of_nonneg_left (bracket_one x) hd]
  exact ⟨hc v b h,by simpa only [add_neg_cancel_right] using hc (v+b) (-b) (by rwa [norm_neg])⟩

/-- Either input's bracket and the output bracket are comparable up
to a factor linear in the two focusing radii. -/
theorem bracket_compare {T t : ℝ} (hT : T < 1) (ht : t ≤ T) (z : Phase)
    (p : CollisionSpace) {b : Vel} (hb : ‖b‖ ≤ ‖p.1‖) :
    bracket (shift t z b).2 ≤
        (2 + (1-T)⁻¹ * (‖Y z‖ + partner t z p)) * bracket z.2 ∧
    bracket z.2 ≤
        (2 + (1-T)⁻¹ * (‖Y z‖ + partner t z p)) * bracket (shift t z b).2 :=
  bracket_shift (hb.trans (relative_bound hT ht z p))

/-- The largest of the two input brackets captures the outgoing
bracket up to a factor of $\sqrt{2}$. -/
theorem Split.larger (S : Split) (t : ℝ) (z : Phase) (p : CollisionSpace) :
    bracket z.2 ≤ Real.sqrt 2 *
      max (bracket (shift t z (S.left p)).2) (bracket (shift t z (S.right p)).2) := by
  let x := (shift t z (S.left p)).2
  let y := (shift t z (S.right p)).2
  have h := S.energy z.2 1 p
  simp only [one_smul] at h
  change ‖x‖ ^ 2 + ‖y‖ ^ 2 = _ at h
  let A := max (bracket x) (bracket y)
  have hx : bracket x ≤ A := le_max_left ..
  have hy : bracket y ≤ A := le_max_right ..
  have ha := (bracket_pos x).trans_le hx
  change bracket z.2 ≤ Real.sqrt 2 * A
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num)]
  linarith only [bracket_sq z.2,bracket_sq x,bracket_sq y,h,sq_nonneg ‖z.2 + p.1‖,
    pow_le_pow_left₀ (bracket_pos x).le hx 2,pow_le_pow_left₀ (bracket_pos y).le hy 2]

/-- A collision retains at least one of the two original velocity tails. -/
theorem Split.profile_product (S : Split) (k : Kernel) (t : ℝ) (z : Phase)
    (p : CollisionSpace) :
    profile k (shift t z (S.left p)).2 * profile k (shift t z (S.right p)).2 ≤
      32 * profile k z.2 := by
  let x := (shift t z (S.left p)).2
  let y := (shift t z (S.right p)).2
  have h : bracket z.2 ≤ 2 * max (bracket x) (bracket y) :=
    (S.larger t z p).trans (mul_le_mul_of_nonneg_right (by norm_num : Real.sqrt 2 ≤ 2)
      ((bracket_pos x).le.trans (le_max_left ..)))
  rcases le_total (bracket x) (bracket y) with he|he
  · rw [max_eq_right he] at h
    refine (mul_le_of_le_one_left (profile_pos k y).le (profile_le_one k x)).trans ?_
    simpa only [show (2 : ℝ) ^ 5 = 32 by norm_num] using profile_scale k (by norm_num : (1 : ℝ) ≤ 2) h
  · rw [max_eq_left he] at h
    refine (mul_le_of_le_one_right (profile_pos k x).le (profile_le_one k y)).trans ?_
    simpa only [show (2 : ℝ) ^ 5 = 32 by norm_num] using profile_scale k (by norm_num : (1 : ℝ) ≤ 2) h

end BoltzmannBlowup.Regular
