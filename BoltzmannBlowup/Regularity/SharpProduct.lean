module

public import BoltzmannBlowup.Regularity.SharpData

/-!
# Retaining both profile factors

Following the final estimate in §2.5 after `eq:product` (2.7),
`sharp_product_uniform` allows a prescribed number of extra bracket powers
across the two factors. A strict margin in the Gaussian exponent
absorbs all the losses in the focusing variables.
-/

@[expose] public section
noncomputable section

open Set

namespace BoltzmannBlowup.Regular

variable {T t c c' : ℝ} {n m i j r s : ℕ}

private theorem tail_merge (k : Kernel) (v : Vel) (h : i+j=n) (h' : r+s ≤ m) :
    tailOrder k i r v * tailOrder k j s v ≤ profile k v * tailOrder k n m v := by
  have hp := profile_pos k v
  have hd : 0 < width k v := radial_pos k (bracket_pos v)
  unfold tailOrder
  rw [← h,pow_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (bracket_one v) h') (by positivity))
    hp.le)
  rw [pow_add]
  exact le_of_eq (by ring)

private theorem shift_tail (k : Kernel) (i r : ℕ) (t : ℝ) (z : Phase)
    (p : CollisionSpace) {b : Vel} (hb : ‖b‖ ≤ ‖p.1‖) :
    tailOrder k i r (shift t z b).2 ≤
      (2 + ‖p.1‖) ^ (5 + 2*i + r) * tailOrder k i r z.2 := by
  obtain ⟨h,h'⟩ := bracket_shift (v := z.2) hb
  exact tailOrder_scale k i r (by linarith only [norm_nonneg p.1]) h h'

private theorem two_tails (k : Kernel) (hT : T < 1) (ht : t ≤ T)
    (h : i+j=n) (h' : r+s ≤ m) (S : Split) (z : Phase) (p : CollisionSpace) :
    multiplier k p * (tailOrder k i r (shift t z (S.left p)).2 *
      tailOrder k j s (shift t z (S.right p)).2) ≤
    (2 * factor T * (1 + ‖Y z‖) * (1 + partner t z p)) ^ (11 + 2*n + m) *
      (profile k z.2 * tailOrder k n m z.2) := by
  have hp := norm_nonneg p.1
  have ha : 1 ≤ 2 + ‖p.1‖ := by linarith only [hp]
  have hA : 2 + ‖p.1‖ ≤ 2 * factor T * (1 + ‖Y z‖) * (1 + partner t z p) := by
    linarith only [relative_factor hT ht z p,hp]
  have hm : multiplier k p ≤ 2 + ‖p.1‖ :=
    (speed_le_bracket k p.1).trans ((bracket_le_norm _).trans (by linarith))
  have h₁ := shift_tail k i r t z p (S.displacements p).1
  have h₂ := shift_tail k j s t z p (S.displacements p).2
  have hi := tailOrder_pos k i r z.2
  have hj := tailOrder_pos k j s z.2
  have h₃ := mul_le_mul h₁ h₂ (tailOrder_pos ..).le (by positivity)
  refine (mul_le_mul hm h₃ (mul_nonneg (tailOrder_pos ..).le (tailOrder_pos ..).le) (by positivity)).trans ?_
  have hn : 1 + (5 + 2*i + r) + (5 + 2*j + s) ≤ 11 + 2*n + m := by omega
  have hpow := (pow_le_pow_right₀ ha hn).trans (pow_le_pow_left₀ (by positivity) hA _)
  refine le_trans ?_ (mul_le_mul hpow (tail_merge k z.2 h h') (by positivity)
    (pow_nonneg (zero_le_one.trans (ha.trans hA)) _))
  simp only [pow_add,pow_one]
  exact le_of_eq (by ring)

private theorem two_gaussians (L : ℕ) (hc : 1/4 ≤ c) (hcc : c < c') :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      ((1+x)^L * (1+y)^L) * Real.exp (-c' * (x^2+y^2)) ≤
        C * (Real.exp (-c * x^2) * Real.exp (-(y^2)/8)) := by
  obtain ⟨A,hA,ha⟩ := poly_exp L (sub_pos.mpr hcc)
  obtain ⟨B,hB,hb⟩ := poly_exp L (by norm_num : (0 : ℝ) < 1/8)
  refine ⟨A*B,by positivity,fun x y hx hy => ?_⟩
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul (ha _ hx) (hb _ hy) (by positivity) (by positivity)) (Real.exp_pos _).le).trans ?_
  rw [mul_mul_mul_comm A, mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right (hc.trans hcc.le) (sq_nonneg y)]


/-- Two profile factors with one constant for all kernels and all
allocations of the derivative orders and extra powers. -/
theorem sharp_product_uniform (n m : ℕ) (hT : T < 1) (hc : 1/4 ≤ c) (hcc : c < c') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Kernel, ∀ i j r s : ℕ, i+j=n → r+s ≤ m → ∀ S : Split, ∀ t ≤ T, ∀ z p,
      multiplier k p * (sharpWeight k i r c' (shift t z (S.left p)) *
        sharpWeight k j s c' (shift t z (S.right p))) ≤
      C * (profile k z.2 * sharpWeight k n m c z) * partnerGaussian t z p := by
  let L := 11 + 2*n + m
  obtain ⟨A,hA,ha⟩ := two_gaussians L hc hcc
  have hf := zero_lt_one.trans_le (factor_one hT)
  refine ⟨(2*factor T)^L * A,by positivity,fun k i j r s h h' S t ht z p => ?_⟩
  have hp := partner_nonneg t z p
  have hb := profile_pos k z.2
  have hd := tailOrder_pos k n m z.2
  have h₁ := two_tails k hT ht h h' S z p
  have h₂ := ha _ _ (norm_nonneg (Y z)) hp
  let x := shift t z (S.left p)
  let y := shift t z (S.right p)
  have he : Real.exp (-c' * ‖Y x‖^2) * Real.exp (-c' * ‖Y y‖^2) =
      Real.exp (-c' * (‖Y z‖^2 + partner t z p ^ 2)) := by
    rw [← Real.exp_add,← mul_add,show ‖Y x‖^2 + ‖Y y‖^2 = _ from S.focus t z p]
  unfold sharpWeight
  rw [mul_mul_mul_comm (tailOrder k i r _),← mul_assoc,he]
  refine (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h₂
    (by positivity : 0 ≤ (2 * factor T)^L * (profile k z.2 * tailOrder k n m z.2))).trans_eq ?_)
  · simp only [mul_pow,L]
    exact le_of_eq (by ring)
  · unfold partnerGaussian
    ring

/-- Two-tail estimate for the product of the two collision inputs, uniform
over every allocation of the derivative orders and extra bracket powers. -/
theorem sharp_product (k : Kernel) (n m : ℕ) (hT : T < 1) (hc : 1/4 ≤ c) (hcc : c < c') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i j r s : ℕ, i+j=n → r+s ≤ m → ∀ S : Split, ∀ t ≤ T, ∀ z p,
      multiplier k p * (sharpWeight k i r c' (shift t z (S.left p)) *
        sharpWeight k j s c' (shift t z (S.right p))) ≤
      C * (profile k z.2 * sharpWeight k n m c z) * partnerGaussian t z p := by
  obtain ⟨C,hC,h⟩ := sharp_product_uniform n m hT hc hcc
  exact ⟨C,hC,h k⟩

end BoltzmannBlowup.Regular
