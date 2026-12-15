module

public import BoltzmannBlowup.Fluid.Regular.EntropyScalar

/-!
# Pointwise entropy and preparation estimates

For the quadratic data of `sec:regular`, a leading amplitude h whose
distance from its velocity part g is at most r times an envelope A
gives a normalized entropy error of order r with a fixed polynomial
loss in A. The same majorant works for the weighted first-order error.
-/

@[expose] public section
noncomputable section

namespace BoltzmannBlowup.Fluid.Regular

/-- Pointwise hypotheses for the algebraic estimates on the preparation.
Here r will be the square root of the Knudsen number. -/
structure AmplitudeBounds (ε r A h g : ℝ) : Prop where
  /-- Positive Knudsen number. -/
  pos : 0 < ε
  /-- The correction is no larger than the thermal scale. -/
  small : ε ≤ r
  /-- The thermal scale is at most one. -/
  unit : r ≤ 1
  /-- Unit lower bound on the envelope. -/
  one : 1 ≤ A
  /-- Bound on the leading amplitude. -/
  lead : |h| ≤ A
  /-- Bound on the pure velocity amplitude. -/
  limit : |g| ≤ A
  /-- The thermal contribution is small. -/
  error : |h-g| ≤ r*A

variable {ε r A h g : ℝ}

private theorem linear_le_sq (hA : 1 ≤ A) : A ≤ A^2 := by
  rw [sq]
  exact le_mul_of_one_le_left (zero_le_one.trans hA) hA

/-- The corrected amplitude grows at most quadratically. -/
theorem AmplitudeBounds.corrected_abs (hb : AmplitudeBounds ε r A h g) :
    |corrected ε h| ≤ 2*A^2 := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos hb.pos,abs_sq,two_mul]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hb.lead 2
  rw [sq_abs] at h₁
  exact add_le_add (hb.lead.trans (linear_le_sq hb.one))
    ((mul_le_of_le_one_left (sq_nonneg _) (hb.small.trans hb.unit)).trans h₁)

/-- The difference of amplitudes is small at the thermal scale. -/
theorem AmplitudeBounds.corrected_error (hb : AmplitudeBounds ε r A h g) :
    |corrected ε h - g| ≤ 2*r*A^2 := by
  rw [corrected,add_sub_right_comm,two_mul,add_mul]
  refine (abs_add_le _ _).trans (add_le_add (hb.error.trans
    (mul_le_mul_of_nonneg_left (linear_le_sq hb.one) (hb.pos.trans_le hb.small).le)) ?_)
  rw [abs_mul,abs_of_pos hb.pos,abs_sq]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hb.lead 2
  rw [sq_abs] at h₁
  exact mul_le_mul hb.small h₁ (sq_nonneg _) (hb.pos.trans_le hb.small).le

/-- Weighted deviation of the corrected amplitude from the limiting one. -/
theorem AmplitudeBounds.weighted (hb : AmplitudeBounds ε r A h g)
    {w : ℝ} (hw' : w ≤ A) :
    w * |corrected ε h - g| ≤ 20*r*A^6 := by
  have hr := hb.pos.trans_le hb.small
  have hA := zero_lt_one.trans_le hb.one
  refine (mul_le_mul hw' hb.corrected_error (abs_nonneg _) hA.le).trans ?_
  rw [show A * (2*r*A^2) = 2*r*A^3 by ring]
  exact mul_le_mul (by linarith only [hr]) (pow_le_pow_right₀ hb.one (by norm_num : 3 ≤ (6:ℕ)))
    (by positivity) (by positivity)

private theorem AmplitudeBounds.energy (hb : AmplitudeBounds ε r A h g) :
    |(corrected ε h)^2/2 - g^2/2| ≤ 3*r*A^6 := by
  have hr := hb.pos.trans_le hb.small
  have hA := zero_lt_one.trans_le hb.one
  have hplus : |corrected ε h + g| ≤ 3*A^2 :=
    (abs_add_le _ _).trans ((add_le_add hb.corrected_abs
      (hb.limit.trans (linear_le_sq hb.one))).trans_eq (by ring))
  rw [← sub_div,sq_sub_sq,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul hplus hb.corrected_error (abs_nonneg _) (by positivity))
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [show 3*A^2 * (2*r*A^2)/2 = 3*r*A^4 by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb.one (by norm_num : 4 ≤ (6:ℕ)))
    (by positivity)

/-- Uniform pointwise error for the rescaled relative entropy. -/
theorem AmplitudeBounds.entropy (hb : AmplitudeBounds ε r A h g) :
    |(ε^2)⁻¹ * scalarEntropy (ε * corrected ε h) - g^2/2| ≤ 20*r*A^6 := by
  have hr := hb.pos.trans_le hb.small
  have hA := zero_lt_one.trans_le hb.one
  have h₁ : 2*ε*|corrected ε h|^3 ≤ 16*r*A^6 := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hb.small (by norm_num : (0:ℝ) ≤ 2))
      (pow_le_pow_left₀ (abs_nonneg _) hb.corrected_abs 3) (by positivity)
      (by positivity)).trans_eq ?_
    ring
  refine (abs_sub_le _ ((corrected ε h)^2/2) _).trans
    ((add_le_add ((scaled_entropy_error hb.pos h).trans h₁) hb.energy).trans ?_)
  exact (show _ = 19*r*A^6 by ring).trans_le
    (mul_le_mul_of_nonneg_right (by linarith only [hr]) (by positivity))

end BoltzmannBlowup.Fluid.Regular
