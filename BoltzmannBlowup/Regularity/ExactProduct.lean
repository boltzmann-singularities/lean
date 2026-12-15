module

public import BoltzmannBlowup.Regularity.SharpWeights
public import BoltzmannBlowup.Regularity.TameCollision

/-!
# Product estimate with the weights of the paper

For §2.5, `eq:product` (2.7), `paper_product_uniform` bounds the sum of the
outgoing and incoming integrals in characteristic coordinates. The
polynomial losses from `Split.width_product` are absorbed by the
partner Gaussian. Both integrals are absolutely convergent and the multiplicative
constant is independent of the kernel.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter

namespace BoltzmannBlowup.Regular

variable {T t : ℝ}

/-- Retain all concentration factors, with a polynomial loss depending
only on the partner focusing radius. -/
theorem Split.width_product (S : Split) (k : Kernel) (i j : ℕ)
    (hT : T < 1) (ht : t ≤ T) (z : Phase) (p : CollisionSpace) :
    radialWidth k (paperRadius (shift t z (S.left p))) ^ i *
      radialWidth k (paperRadius (shift t z (S.right p))) ^ j ≤
      ((2 * factor T * (1 + partner t z p)) ^ 2 * radialWidth k (paperRadius z)) ^ (i+j) := by
  have hf := zero_lt_one.trans_le (factor_one hT)
  have hp := partner_nonneg t z p
  have ha : 1 ≤ 2 * factor T * (1 + partner t z p) :=
    one_le_mul_of_one_le_of_one_le (by linarith only [factor_one hT]) (by linarith only [hp])
  have h (w : Phase) (hw : radius w ≤ factor T * (1 + partner t z p) * radius z) :
      radialWidth k (paperRadius w) ≤
        (2 * factor T * (1 + partner t z p)) ^ 2 * radialWidth k (paperRadius z) := by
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

/-- The product of the two weighted profiles has one full output weight
and a partner Gaussian with rate at least one half. -/
theorem Split.paper_pair (S : Split) (k : Kernel) (i j : ℕ)
    (hT : T < 1) (ht : t ≤ T) (z : Phase) (p : CollisionSpace) :
    pair S (paperWeight k i) (paperWeight k j) t z p ≤
      32 * (2 * factor T * (1 + partner t z p)) ^ (2 * (i+j)) *
        paperWeight k (i+j) t z * Real.exp (-(partner t z p ^ 2)/2) := by
  let x := shift t z (S.left p)
  let y := shift t z (S.right p)
  let e := fun w => Real.exp (-((3-t)/4) * ‖Y w‖ ^ 2)
  have he : e x * e y ≤ e z * Real.exp (-(partner t z p ^ 2)/2) := by
    unfold e
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp,← mul_add]
    rw [show ‖Y x‖^2 + ‖Y y‖^2 = _ from S.focus t z p]
    linarith only [mul_le_mul_of_nonneg_right (ht.trans hT.le) (sq_nonneg (partner t z p))]
  have hd := radial_pos k (paperRadius_pos x)
  have hd' := radial_pos k (paperRadius_pos y)
  have hz := radial_pos k (paperRadius_pos z)
  have hb := profile_pos k z.2
  have ha := zero_lt_one.trans_le (factor_one hT)
  have hp := partner_nonneg t z p
  have h := mul_le_mul (S.profile_product k t z p)
    (S.width_product k i j hT ht z p) (mul_nonneg (pow_nonneg hd.le i) (pow_nonneg hd'.le j))
    (by positivity)
  refine le_trans ?_ ((mul_le_mul h he (by unfold e; positivity) (by positivity)).trans_eq ?_)
  · unfold pair paperWeight e x y
    exact le_of_eq (by ring)
  · unfold e paperWeight
    rw [pow_mul, mul_pow]
    ring

/-- The original envelope is dominated by the order-zero weight. -/
theorem envelope_le_paperWeight (k : Kernel) (ht : 0 ≤ t) (z : Phase) :
    envelope k t (z.1 + t • z.2) z.2 ≤ paperWeight k 0 t z := by
  have he : focusY t (z.1 + t • z.2) z.2 = Y z := by unfold focusY Y; module
  rw [envelope,he,paperWeight,pow_zero,mul_one]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (profile_pos ..).le
  linarith only [mul_nonneg ht (sq_nonneg ‖Y z‖),sq_nonneg ‖Y z‖]

/-- The exact width is continuous on the phase radius. -/
theorem continuous_paperWeight (k : Kernel) (j : ℕ) (t : ℝ) :
    Continuous (paperWeight k j t) := by
  have hr : Continuous paperRadius := (bracket_contDiff.continuous.comp continuous_snd).add
    (show Continuous (fun z => ‖Y z‖) by unfold Y; fun_prop)
  have hl : Continuous (fun z => Real.log (Real.exp 1 + paperRadius z)) :=
    (continuous_const.add hr).log fun z => (add_pos (Real.exp_pos _) (paperRadius_pos z)).ne'
  have hw : Continuous (fun z => radialWidth k (paperRadius z)) :=
    (hr.rpow_const fun z => Or.inl (paperRadius_pos z).ne').mul
      (hl.rpow_const fun _ => Or.inr (by norm_num))
  exact (((profile_contDiff k).continuous.comp continuous_snd).mul (hw.pow j)).mul
    (show Continuous (fun z => Real.exp (-((3-t)/4) * ‖Y z‖ ^ 2)) by unfold Y; fun_prop)

/-- Both integrands have a common partner Gaussian majorant, with one
constant for the entire hard-potential interval. -/
theorem paper_majorant_uniform (i j : ℕ) (hT : T < 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k : Kernel, ∀ S : Split, ∀ t ≤ T, ∀ z p,
      |multiplier k p * pair S (paperWeight k i) (paperWeight k j) t z p| ≤
        A * (1 + ‖Y z‖) * paperWeight k (i+j) t z * partnerGaussian t z p := by
  obtain ⟨C,hC,h⟩ := poly_exp (2*(i+j)+1) (by norm_num : (0 : ℝ) < 3/8)
  have hf := zero_lt_one.trans_le (factor_one hT)
  refine ⟨factor T * 32 * (2*factor T) ^ (2*(i+j)) * C,by positivity,fun k S t ht z p => ?_⟩
  have hp := partner_nonneg t z p
  have hm : multiplier k p ≤ factor T * (1 + ‖Y z‖) * (1 + partner t z p) :=
    (speed_le_bracket k p.1).trans ((bracket_le_norm _).trans (relative_factor hT ht z p))
  have hpair : 0 ≤ pair S (paperWeight k i) (paperWeight k j) t z p :=
    mul_nonneg (paperWeight_pos ..).le (paperWeight_pos ..).le
  have h₁ : (1 + partner t z p) ^ (2*(i+j)+1) * Real.exp (-(partner t z p ^ 2)/2) ≤
      C * partnerGaussian t z p := by
    refine (mul_le_mul_of_nonneg_right (h _ hp) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc,← Real.exp_add,partnerGaussian]
    congr 2
    ring
  rw [abs_of_nonneg (mul_nonneg (show 0 ≤ multiplier k p from speed_nonneg k p.1) hpair)]
  refine (mul_le_mul hm (S.paper_pair k i j hT ht z p) hpair (by positivity)).trans ?_
  have hz := paperWeight_pos k (i+j) t z
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h₁ (by positivity :
    0 ≤ factor T * (1 + ‖Y z‖) * 32 * (2 * factor T) ^ (2*(i+j)) *
      paperWeight k (i+j) t z)).trans_eq (by ring))
  rw [mul_pow,pow_succ]
  exact le_of_eq (by ring)

/-- Domination of both collision integrands by the same partner Gaussian. -/
theorem paper_majorant (k : Kernel) (i j : ℕ) (hT : T < 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ S : Split, ∀ t ≤ T, ∀ z p,
      |multiplier k p * pair S (paperWeight k i) (paperWeight k j) t z p| ≤
        A * (1 + ‖Y z‖) * paperWeight k (i+j) t z * partnerGaussian t z p := by
  obtain ⟨A,hA,h⟩ := paper_majorant_uniform i j hT
  exact ⟨A,hA,h k⟩

/-- Absolute convergence of the integrals in (2.7). -/
theorem integrable_paper_product (k : Kernel) (i j : ℕ) (S : Split) (ht : t < 1) (z : Phase) :
    Integrable (fun p => multiplier k p * pair S (paperWeight k i) (paperWeight k j) t z p)
      collisionMeasure := by
  obtain ⟨A,_,ha⟩ := paper_majorant k i j ht
  obtain ⟨_,_,hi⟩ := partner_integral ht
  have hc (b : CollisionSpace → Vel) (hb : Continuous b) :
      Continuous (fun p => shift t z (b p)) := by unfold shift; fun_prop
  refine ((hi t le_rfl z).1.const_mul (A * (1 + ‖Y z‖) * paperWeight k (i+j) t z)).mono' ?_ ?_
  · exact ((poly_multiplier k).cont.mul
      (((continuous_paperWeight k i t).comp (hc _ S.left_cont)).mul
       ((continuous_paperWeight k j t).comp (hc _ S.right_cont)))).aestronglyMeasurable
  · exact Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact ha S t le_rfl z p

/-- Product estimate (2.7) with the exact logarithmic weights and one
constant for every kernel, depending only on the orders and the slab. -/
theorem paper_product_uniform (i j : ℕ) (hT : T < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Kernel, ∀ t ≤ T, ∀ z,
      bilinear outgoing (multiplier k) (paperWeight k i) (paperWeight k j) t z +
      bilinear incoming (multiplier k) (paperWeight k i) (paperWeight k j) t z ≤
        C * (1 + ‖Y z‖) * paperWeight k (i+j) t z := by
  obtain ⟨A,hA,ha⟩ := paper_majorant_uniform i j hT
  obtain ⟨B,hB,hb⟩ := partner_integral hT
  refine ⟨2*A*B,by positivity,fun k t ht z => ?_⟩
  obtain ⟨hi,h⟩ := hb t ht z
  have hz := paperWeight_pos k (i+j) t z
  have h₁ (S : Split) :
      bilinear S (multiplier k) (paperWeight k i) (paperWeight k j) t z ≤
        A * (1 + ‖Y z‖) * paperWeight k (i+j) t z * B := by
    unfold bilinear
    refine (integral_mono (integrable_paper_product k i j S (ht.trans_lt hT) z)
      (hi.const_mul (A * (1 + ‖Y z‖) * paperWeight k (i+j) t z))
      (fun p => (le_abs_self _).trans (ha k S _ ht z p))).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  exact (add_le_add (h₁ outgoing) (h₁ incoming)).trans_eq (by ring)

/-- Product estimate (2.7) for the precise weights of §2.5. In relative
coordinates the first integral is the gain and the second is the loss. -/
theorem paper_product (k : Kernel) (i j : ℕ) (hT : T < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≤ T, ∀ z,
      bilinear outgoing (multiplier k) (paperWeight k i) (paperWeight k j) t z +
      bilinear incoming (multiplier k) (paperWeight k i) (paperWeight k j) t z ≤
        C * (1 + ‖Y z‖) * paperWeight k (i+j) t z := by
  obtain ⟨C,hC,h⟩ := paper_product_uniform i j hT
  exact ⟨C,hC,h k⟩

end BoltzmannBlowup.Regular
