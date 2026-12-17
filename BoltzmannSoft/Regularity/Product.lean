module

public import BoltzmannSoft.Regularity.Partner

/-!
# Product bound for the weighted increments

For §2.4, `eq:product` (2.8), `Split.profile_product` retains a single
velocity tail by conservation of energy. All dilation losses in
`Split.width_product` are polynomial in the partner radius. The result
`product_bound` is pointwise before integration against the cross section.
-/

@[expose] public section
noncomputable section

open Set

namespace BoltzmannSoft.Regular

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

variable {T t : ℝ}

/-- Retain all concentration factors, with a polynomial loss depending
only on the partner focusing radius. -/
theorem Split.width_product (S : Split) (k : Kernel) (i j : ℕ)
    (hT : T < 1) (ht : t ≤ T) (z : Phase) (p : CollisionSpace) :
    radialWidth k (paperRadius (shift t z (S.left p))) ^ i *
      radialWidth k (paperRadius (shift t z (S.right p))) ^ j ≤
      ((2 * factor T * (1 + partner t z p)) ^ 3 * radialWidth k (paperRadius z)) ^ (i+j) := by
  have hf := zero_lt_one.trans_le (factor_one hT)
  have hp := partner_nonneg t z p
  have ha : 1 ≤ 2 * factor T * (1 + partner t z p) :=
    one_le_mul_of_one_le_of_one_le (by linarith only [factor_one hT]) (by linarith only [hp])
  have h (w : Phase) (hw : radius w ≤ factor T * (1 + partner t z p) * radius z) :
      radialWidth k (paperRadius w) ≤
        (2 * factor T * (1 + partner t z p)) ^ 3 * radialWidth k (paperRadius z) := by
    refine radial_scale k ha (paperRadius_pos w) (paperRadius_pos z)
      ((paperRadius_le w).1.trans (hw.trans ?_))
    exact (mul_le_mul_of_nonneg_left (paperRadius_le z).2 (by positivity)).trans_eq (by ring)
  obtain ⟨h₁,h₂⟩ := S.radii hT ht z p
  rw [pow_add]
  apply mul_le_mul (pow_le_pow_left₀ (radial_pos k (paperRadius_pos _)).le (h _ h₁) i)
    (pow_le_pow_left₀ (radial_pos k (paperRadius_pos _)).le (h _ h₂) j)
  · exact pow_nonneg (radial_pos k (paperRadius_pos _)).le _
  · have := radial_pos k (paperRadius_pos z)
    positivity

/-- One full order weight survives collision, with uniform losses depending
only on the slab and the total differentiation order. -/
theorem Split.order_product (S : Split) (k : Kernel) (i j : ℕ)
    (hT : T < 1) (ht : t ≤ T) (z : Phase) (p : CollisionSpace) :
    orderWeight k i (shift t z (S.left p)) * orderWeight k j (shift t z (S.right p)) ≤
      32 * (2 * factor T) ^ (3 * (i+j)) * (1 + partner t z p) ^ (3 * (i+j)) *
        orderWeight k (i+j) z := by
  have hh := S.profile_product k t z p
  have hw := S.width_product k i j hT ht z p
  unfold orderWeight
  rw [mul_mul_mul_comm]
  refine (mul_le_mul hh hw
    (mul_nonneg (pow_nonneg (radial_pos _ (paperRadius_pos _)).le _)
      (pow_nonneg (radial_pos _ (paperRadius_pos _)).le _))
    (mul_nonneg (by norm_num) (profile_pos ..).le)).trans_eq ?_
  simp only [pow_mul, mul_pow]
  ring

/-- The pointwise product estimate before the velocity integral. The constant
is uniform in the angular kernel, the exponent and the splitting of n. -/
theorem product_bound (n : ℕ) {T c : ℝ} (hT : T < 1) (hc : 1 / 2 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : Kernel, ∀ i j : ℕ, i+j = n → ∀ (S : Split) (t : ℝ), t ≤ T →
      ∀ (z : Phase) (p : CollisionSpace),
      Z k i c (shift t z (S.left p)) * Z k j c (shift t z (S.right p)) ≤
        C * Z k n c z * partnerGaussian t z p := by
  obtain ⟨A,ha,hA⟩ := poly_exp (3*n) (by norm_num : (0 : ℝ) < 3/8)
  have hf := zero_lt_one.trans_le (factor_one hT)
  refine ⟨32 * (2 * factor T) ^ (3*n) * A,by positivity,fun k i j h S t ht z p => ?_⟩
  have hp := partner_nonneg t z p
  have h₁ := S.order_product k i j hT ht z p
  rw [h] at h₁
  have h₂ : (1 + partner t z p) ^ (3*n) * Real.exp (-c * partner t z p ^ 2) ≤
      A * partnerGaussian t z p := by
    refine (mul_le_mul_of_nonneg_right (hA _ hp) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add, partnerGaussian]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ha.le
    linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (partner t z p))]
  unfold Z
  rw [mul_mul_mul_comm, ← Real.exp_add, ← mul_add, S.focus, mul_add, Real.exp_add]
  refine (mul_le_mul_of_nonneg_right h₁ (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans ?_
  have h₃ := mul_le_mul_of_nonneg_left h₂ (by
    have := orderWeight_pos k n z
    positivity : 0 ≤ 32 * (2 * factor T) ^ (3*n) * orderWeight k n z * Real.exp (-c * ‖Y z‖ ^ 2))
  exact le_trans (by exact le_of_eq (by ring)) (h₃.trans_eq (by ring))

end BoltzmannSoft.Regular
