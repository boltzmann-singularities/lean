module

public import BoltzmannBlowup.Schwartz.Equation

/-!
# Propagation of every velocity weight

For Remark 3 (`rem:schwartz`, §2.9 `sec:schwartz`), the two pure powers
in the expansion of the velocity weight have coefficient one. We first
clip the weight at a finite level to obtain an a priori bound from the
zeroth order estimate. The characteristic estimate `eq:line` (2.2)
absorbs these two terms uniformly in that level. The result is
`Solution.velocity`.
-/

@[expose] public section
noncomputable section

namespace BoltzmannBlowup.Schwartz

open Regular

/-- The squared velocity bracket at a point of phase space. -/
def energy (z : Phase) : ℝ := bracket z.2 ^ 2

/-- The squared bracket dominates one. -/
theorem energy_one (z : Phase) : 1 ≤ energy z := by
  rw [energy, bracket_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The squared velocity bracket is bounded by the sum of the two
input squared brackets for either term in the collision operator. -/
theorem energy_le (S : Split) (t : ℝ) (z : Phase) (p : CollisionSpace) :
    energy z ≤ energy (shift t z (S.left p)) + energy (shift t z (S.right p)) := by
  have h := S.energy z.2 1 p
  simp only [one_smul] at h
  simp only [energy, bracket_sq, shift, Prod.snd_add]
  linarith only [h, sq_nonneg ‖z.2 + p.1‖]

private theorem power_split {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (m : ℕ) :
    (x+y)^(m+1) ≤ x^(m+1) + y^(m+1) + 4^(m+1) * (x^m * y^m) := by
  have hx' := zero_lt_one.trans_le hx
  have hy' := zero_lt_one.trans_le hy
  induction m with
  | zero => simp
  | succ m ih =>
    have h₁ := mul_le_mul_of_nonneg_left (one_le_pow₀ hy (n := m))
      (show 0 ≤ x^(m+1) * y by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (one_le_pow₀ hx (n := m))
      (show 0 ≤ y^(m+1) * x by positivity)
    have h₃ := mul_le_mul_of_nonneg_left
      (show x+y ≤ 2*(x*y) by
        linarith only [le_mul_of_one_le_left hy'.le hx, le_mul_of_one_le_right hx'.le hy])
      (show 0 ≤ 4^(m+1) * (x^m * y^m) by positivity)
    have h₄ := mul_le_mul_of_nonneg_right
      (one_le_pow₀ (show (1 : ℝ) ≤ 4 by norm_num) (n := m+1))
      (show 0 ≤ x^(m+1)*y^(m+1) by positivity)
    have h := mul_le_mul_of_nonneg_right ih (add_nonneg hx'.le hy'.le)
    simp only [pow_succ] at h₁ h₂ h₃ h₄ h ⊢
    linarith only [h, h₁, h₂, h₃, h₄]

private theorem clipped_power {x y z R : ℝ} (hR : 0 ≤ R) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 0 ≤ z) (h : z ≤ x+y) (m : ℕ) :
    min R (z^(m+1)) ≤ min R (x^(m+1)) + min R (y^(m+1)) +
      4^(m+1) * (x^m * y^m) := by
  have hx' := zero_lt_one.trans_le hx
  have hy' := zero_lt_one.trans_le hy
  have h₀ : 0 ≤ 4^(m+1) * (x^m * y^m) := by positivity
  rcases le_total R (x^(m+1)) with hr|hr
  · rw [min_eq_left hr]
    exact (min_le_left ..).trans (le_add_of_le_of_nonneg
      (le_add_of_nonneg_right (le_min hR (by positivity))) h₀)
  rw [min_eq_right hr]
  rcases le_total R (y^(m+1)) with hr'|hr'
  · rw [min_eq_left hr']
    exact (min_le_left ..).trans (le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) h₀)
  rw [min_eq_right hr']
  exact (min_le_right ..).trans ((pow_le_pow_left₀ hz h _).trans (power_split hx hy m))

variable {k : Kernel} {d : ℝ} {g : Phase → ℝ} {F : Field}

/-- The zeroth order estimate for any weaker Gaussian. -/
theorem Solution.weaker (h : Solution k d g F) {c : ℝ} (hc : c ≤ 1) (t : ℝ) (ht : 0 ≤ t)
    (z : Phase) : |F t z| ≤ 2*d * weight k c z :=
  (h.bound t ht z).trans (mul_le_mul_of_nonneg_left (weight_mono k hc z)
    (mul_nonneg (by norm_num) h.positive.le))

private theorem Solution.clipped_product (h : Solution k d g F)
    {D C R : ℝ} (hR : 0 ≤ R) (m : ℕ)
    (hi : Bound k F [] (fun z => energy z ^ m) (1/4) C)
    (he : Bound k F [] (fun z => min R (energy z ^ (m+1))) (1/4) D)
    (hD : 0 ≤ D) :
    PairBound k F [] (fun z => min R (energy z ^ (m+1))) (1/4) (4^(m+1)*C^2 + 6*d*D) := by
  intro t ht S z p
  let x := shift t z (S.left p)
  let y := shift t z (S.right p)
  let W := fun w => min R (energy w ^ (m+1))
  let P := weight k (1/4)
  have hw (w : Phase) : 0 ≤ W w := le_min hR (pow_nonneg (zero_le_one.trans (energy_one _)) _)
  have hP (w : Phase) : 0 ≤ P w := (weight_pos ..).le
  have hc := clipped_power hR (energy_one x) (energy_one y)
    (zero_le_one.trans (energy_one z)) (energy_le S t z p) m
  have hx : |F t x| * W x ≤ D * P x := he t ht x
  have hy : |F t y| * W y ≤ D * P y := he t ht y
  have hx' : |F t x| * energy x^m ≤ C * P x := hi t ht x
  have hy' : |F t y| * energy y^m ≤ C * P y := hi t ht y
  have hx₀ : |F t x| ≤ 2*d * P x := h.weaker (by norm_num) t ht x
  have hy₀ : |F t y| ≤ 2*d * P y := h.weaker (by norm_num) t ht y
  have h₁ := mul_le_mul hx hy₀ (abs_nonneg _) (mul_nonneg hD (hP x))
  have h₂ := mul_le_mul hx₀ hy (mul_nonneg (abs_nonneg _) (hw y)) ((abs_nonneg _).trans hx₀)
  have h₃ := mul_le_mul_of_nonneg_left
    (mul_le_mul hx' hy' (mul_nonneg (abs_nonneg _) (pow_nonneg (zero_le_one.trans (energy_one _)) _))
      ((mul_nonneg (abs_nonneg _) (pow_nonneg (zero_le_one.trans (energy_one _)) _)).trans hx'))
    (show (0 : ℝ) ≤ 4^(m+1) by positivity)
  change |F t x * F t y| * W z ≤ _ * (P x * P y)
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left hc (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans ?_
  have h₄ := mul_nonneg (mul_nonneg h.positive.le hD) (mul_nonneg (hP x) (hP y))
  unfold W at h₁ h₂
  linarith only [h₁,h₂,h₃,h₄]

/-- Uniform propagation of every even power of velocity, with the
Gaussian of P. No regularity of the solution beyond continuity was
used in this induction. -/
theorem Solution.velocity (h : Solution k d g F) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ Bound k F [] (fun z => energy z ^ m) (1/4) C := by
  have hd := h.positive
  induction m with
  | zero =>
    refine ⟨2*d,by positivity,fun t ht z => ?_⟩
    simp only [diff, pow_zero, mul_one]
    exact h.weaker (by norm_num) t ht z
  | succ m ih =>
    obtain ⟨C,hC,hi⟩ := ih
    obtain ⟨A,hA,ha⟩ := h.initial 0 (m+1) (1/4) (by norm_num) (by norm_num)
    refine ⟨6*(A+9000*(4^(m+1)*C^2)),by positivity,fun t ht z => ?_⟩
    let R := energy z ^ (m+1)
    have hR : 0 ≤ R := pow_nonneg (zero_le_one.trans (energy_one _)) _
    let W := fun w => min R (energy w ^ (m+1))
    have hW (w : Phase) : 0 ≤ W w := le_min hR (pow_nonneg (zero_le_one.trans (energy_one _)) _)
    have h₀ (w : Phase) : |diff g [] w| * W w ≤ A * weight k (1/4) w := by
      refine (mul_le_mul_of_nonneg_left (min_le_right ..) (abs_nonneg _)).trans ?_
      simpa only [energy,List.map_nil,List.prod_nil,mul_one] using ha [] rfl (by simp [Regular.Small]) w
    have hs : Bound k F [] W (1/4) (2*d*R) := by
      intro u hu w
      exact (mul_le_mul (h.weaker (c := 1/4) (by norm_num) u hu w)
        (show W w ≤ R from min_le_left ..) (hW w)
        (mul_nonneg (by positivity) (weight_pos ..).le)).trans_eq (by ring)
    have hb := h.absorb le_rfl hW h₀ (show 0 ≤ 4^(m+1)*C^2 by positivity)
      ⟨_,by positivity,hs⟩ (fun _ hD he => h.clipped_product hR m hi he hD)
    simpa only [W,R,min_self] using hb t ht z

end BoltzmannBlowup.Schwartz
