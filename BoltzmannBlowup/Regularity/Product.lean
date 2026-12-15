module

public import BoltzmannBlowup.Regularity.Geometry
public import BoltzmannBlowup.Data.Moments

/-!
# The product estimate before the focus

The pointwise bound underlying `eq:product` (2.7) is `product_bound`. Both
the gain and the loss leave one common translated Gaussian in the partner
variable. Its integral is bounded on each closed slab strictly before the
focus. The estimate keeps a second tail for the phase Sobolev norm.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannBlowup.Regular

/-- Gaussian in the partner velocity that remains after factoring out
the output weight. -/
def partnerGaussian (t : ℝ) (z : Phase) (p : CollisionSpace) : ℝ :=
  Real.exp (-(partner t z p ^ 2) / 8)

/-- Output weight in the collision term, including the second velocity tail. -/
def QWeight (k : Kernel) (j : ℕ) (c t : ℝ) (z : Phase) : ℝ :=
  (1 + ‖Y z‖) * pairWeight z * Z k j c t z

/-- The output weight is nonnegative. -/
theorem QWeight_nonneg (k : Kernel) (j : ℕ) (c t : ℝ) (z : Phase) :
    0 ≤ QWeight k j c t z :=
  mul_nonneg (mul_nonneg (by positivity) (pairWeight_nonneg z)) (Z_pos k j c t z).le

/-- The partner Gaussian has a uniform integral up to any time `T < 1`. -/
theorem partner_integral {T : ℝ} (hT : T < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, t ≤ T → ∀ z,
      Integrable (partnerGaussian t z) collisionMeasure ∧
      (∫ p, partnerGaussian t z p ∂collisionMeasure) ≤ C := by
  let g := fun w : Vel => Real.exp (-‖w‖ ^ 2 / 8)
  have hg : Integrable g := by
    have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
      (b := ((1 / 8 : ℝ) : ℂ)) (by norm_num) 0 (0 : Vel)
    refine h.norm.congr (Eventually.of_forall fun w => ?_)
    simp only [g, Complex.norm_exp, zero_mul, add_zero, ← Complex.ofReal_pow,
      ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    congr 1
    ring
  have hI : 0 ≤ ∫ w, g w := integral_nonneg fun _ => (Real.exp_pos _).le
  have h₀ := sub_pos.mpr hT
  refine ⟨scattering.real univ * (((1 - T) ^ 3)⁻¹ * ∫ w, g w), by positivity,
    fun t ht z => ?_⟩
  have hc := sub_pos.mpr (ht.trans_lt hT)
  let f := fun b : Vel => g (Y z + b)
  have hf : Integrable f := hg.comp_add_left (Y z)
  have ha := (integrable_comp_smul_iff volume f hc.ne').mpr hf
  refine ⟨ha.comp_fst scattering, ?_⟩
  change (∫ p : CollisionSpace, f ((1-t) • p.1) ∂(volume : Measure Vel).prod scattering) ≤ _
  rw [integral_fun_fst (fun b : Vel => f ((1-t) • b)), smul_eq_mul,
    Measure.integral_comp_smul volume f, show Module.finrank ℝ Vel = 3 by simp [Vel],
    smul_eq_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hc.le _))]
  have he : (∫ b, f b) = ∫ b, g b := integral_add_left_eq_self g (Y z)
  rw [he]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (inv_anti₀ (by positivity) (pow_le_pow_left₀ h₀.le (by linarith only [ht]) 3)) hI)
      (by positivity)

private theorem order_product (k : Kernel) (i j : ℕ) (S : Split) {T t : ℝ}
    (hT : T < 1) (ht : t ≤ T) (z : Phase) (p : CollisionSpace) :
    orderWeight k i (shift t z (S.left p)) * orderWeight k j (shift t z (S.right p)) ≤
      ((2 * factor T) ^ 3 * factor T ^ (i + j)) *
        (1 + partner t z p) ^ (i + j + 3) * (pairWeight z * orderWeight k (i + j) z) := by
  let l := shift t z (S.left p)
  let r := shift t z (S.right p)
  have hl := radius_pos l
  have hr := radius_pos r
  have hz := radius_pos z
  have hf := factor_one hT
  have hf' := zero_lt_one.trans_le hf
  have hp := partner_nonneg t z p
  have ha : 1 ≤ factor T * (1 + partner t z p) :=
    one_le_mul_of_one_le_of_one_le hf (by linarith)
  obtain ⟨h₁,h₂⟩ := S.radii hT ht z p
  have hn := mul_le_mul
    (pow_le_pow_left₀ (Real.rpow_nonneg hl.le _) (cost_scale k hl.le hz.le ha h₁) i)
    (pow_le_pow_left₀ (Real.rpow_nonneg hr.le _) (cost_scale k hr.le hz.le ha h₂) j)
    (by positivity) (by positivity)
  have hd : 1 / (radius l ^ 3 * radius r ^ 3) ≤
      (2 * factor T * (1 + ‖Y z‖) * (1 + partner t z p)) ^ 3 / (radius z ^ 2) ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (sq_nonneg _) (S.radius_product hT ht z p) _
  change (radius l ^ cost k) ^ i / radius l ^ 3 * ((radius r ^ cost k) ^ j / radius r ^ 3) ≤ _
  rw [div_mul_div_comm, ← mul_one_div]
  refine (mul_le_mul hn hd (by positivity) (by positivity)).trans_eq ?_
  unfold orderWeight pairWeight
  rw [← pow_add]
  simp only [mul_pow, pow_add, div_pow]
  ring

private theorem weighted_gaussian_product (k : Kernel) (i j : ℕ) (S : Split)
    {T t c : ℝ} (hT : T < 1) (ht : t ≤ T) (z : Phase) (p : CollisionSpace) :
    Z k i c t (shift t z (S.left p)) * Z k j c t (shift t z (S.right p)) ≤
      ((2 * factor T) ^ 3 * factor T ^ (i + j)) * (1 + partner t z p) ^ (i + j + 3) *
        (pairWeight z * Z k (i+j) c t z) * Real.exp (-(c-t/4) * partner t z p ^ 2) := by
  unfold Z
  rw [mul_mul_mul_comm, ← Real.exp_add, ← mul_add, S.focus, mul_add, Real.exp_add]
  exact (mul_le_mul_of_nonneg_right (order_product k i j S hT ht z p)
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans_eq (by ring)

/-- The product estimate in (2.7) before the velocity integral. The constant
depends only on the slab and the total number of phase differences. -/
theorem product_bound (k : Kernel) (n : ℕ) {T c : ℝ} (hT : T < 1) (hc : 1 / 2 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ i j : ℕ, i+j = n → ∀ (S : Split) (t : ℝ), t ≤ T →
      ∀ (z : Phase) (p : CollisionSpace),
      speed k p.1 * (Z k i c t (shift t z (S.left p)) * Z k j c t (shift t z (S.right p))) ≤
        C * QWeight k n c t z * partnerGaussian t z p := by
  obtain ⟨A, ha, hA⟩ := poly_exp (n+3+1) (by norm_num : (0 : ℝ) < 1/8)
  have hf := zero_lt_one.trans_le (factor_one hT)
  refine ⟨factor T * ((2 * factor T) ^ 3 * factor T ^ n) * A, by positivity,
    fun i j h S t ht z p => ?_⟩
  have hp := partner_nonneg t z p
  have h₁ : speed k p.1 ≤ factor T * (1 + ‖Y z‖) * (1 + partner t z p) := by
    refine (speed_le_bracket _ _).trans (le_trans ?_ (relative_factor hT ht z p))
    nlinarith only [bracket_sq p.1, bracket_pos p.1, norm_nonneg p.1]
  have h₂ := weighted_gaussian_product (c := c) k i j S hT ht z p
  rw [h] at h₂
  have h₃ : (1 + partner t z p) ^ (n+3+1) * Real.exp (-(c - t / 4) * partner t z p ^ 2) ≤
      A * partnerGaussian t z p := by
    refine (mul_le_mul_of_nonneg_right (hA _ hp) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add, partnerGaussian]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ha.le
    have hct : 1 / 4 ≤ c - t / 4 := by linarith only [hc, ht, hT]
    linarith only [mul_le_mul_of_nonneg_right hct (sq_nonneg (partner t z p))]
  refine (mul_le_mul h₁ h₂ (mul_nonneg (Z_pos _ _ _ _ _).le (Z_pos _ _ _ _ _).le)
    (by positivity)).trans ?_
  let K := factor T * ((2 * factor T) ^ 3 * factor T ^ n)
  have hk : 0 ≤ K := by unfold K; positivity
  calc
    _ = K * QWeight k n c t z * ((1 + partner t z p) ^ (n+3+1) *
        Real.exp (-(c - t / 4) * partner t z p ^ 2)) := by
      unfold K QWeight
      rw [pow_succ _ (n+3)]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h₃
      (mul_nonneg hk (QWeight_nonneg _ _ _ _ _))).trans_eq (by unfold K; ring)

end BoltzmannBlowup.Regular
