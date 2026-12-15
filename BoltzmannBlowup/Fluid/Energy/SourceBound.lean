module

public import BoltzmannBlowup.Fluid.Energy.Differentiated
public import BoltzmannBlowup.Fluid.Energy.Balance

/-!
# The transport source in the squared energy inequality

Section 2, `sec:regular`, compares the dissipation at order ε⁻² with
a trilinear contribution at order ε⁻¹. The coefficient ε/2 in
`Microscopic.absorb` precisely cancels the singular scaling in
`forcing_work`. The separate estimate `forcing_square` supplies an
integrable source for each fixed positive ε.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BoltzmannBlowup.Fluid.Energy

/-- A possibly large bound for the full force at fixed ε, needed only
for the integrability argument. -/
def forceBound (ε A B W : ℝ) : ℝ :=
  2 * (2 * ((2 * ε⁻¹ ^ 2) ^ 2 * (4 * A) + ε⁻¹ ^ 2 * (4 * B)) + W)

variable {ε A B W t : ℝ} {e p r : Series}

/-- L² control of the force by the separate L² bounds on its components. -/
theorem forcing_square (ε : ℝ) (he : SquareBound phaseVolume (e t) A)
    (hp : Microscopic (p t) B) (hr : SquareBound phaseVolume (r t) W) :
    SquareBound phaseVolume (forcing ε e p r t) (forceBound ε A B W) :=
  ((he.linear.scale (2 * ε⁻¹ ^ 2)).add (hp.square.scale ε⁻¹)).sub hr

private theorem scaled_absorption {D P R : ℝ} (hε : 0 < ε)
    (h : 2 * (D + ε / 2 * P) ≤ (ε / 2) ^ 2 * B)
    (hr : -(2 * R) ≤ A + W) :
    2 * (2 * ε⁻¹ ^ 2 * D + ε⁻¹ * P - R) ≤ B / 2 + (A + W) := by
  calc
    _ = 2 * ε⁻¹ ^ 2 * (2 * (D + ε / 2 * P)) + -(2 * R) := by field_simp; ring
    _ ≤ 2 * ε⁻¹ ^ 2 * ((ε / 2) ^ 2 * B) + (A + W) :=
      add_le_add (mul_le_mul_of_nonneg_left h (by positivity)) hr
    _ = _ := by field_simp

private theorem negative_pair {f g : Phase → ℝ} (hf : SquareBound phaseVolume f A)
    (hg : SquareBound phaseVolume g B) :
    -(2 * (∫ z, f z * g z ∂phaseVolume)) ≤ A + B := by
  have h := (hf.scale (-1)).pair hg
  simp_rw [mul_assoc, integral_const_mul] at h
  linarith only [h]

/-- Uniform scaled contribution to the derivative of the squared norm.
There is no factor ε⁻¹ on the right. -/
theorem forcing_work (hε : 0 < ε) (he : SquareBound phaseVolume (e t) A)
    (hp : Microscopic (p t) B) (hr : SquareBound phaseVolume (r t) W) :
    2 * (∫ z, e t z * forcing ε e p r t z ∂phaseVolume) ≤ B / 2 + (A + W) := by
  have hL := (he.mul he.linear).const_mul (2 * ε⁻¹ ^ 2)
  have hP := (he.mul hp.square).const_mul ε⁻¹
  have hsum : Integrable (fun z => 2 * ε⁻¹ ^ 2 * (e t z * linear (e t) z) +
      ε⁻¹ * (e t z * p t z)) phaseVolume := hL.add hP
  have hwork (z : Phase) :
      e t z * forcing ε e p r t z =
        (2 * ε⁻¹ ^ 2 * (e t z * linear (e t) z) + ε⁻¹ * (e t z * p t z)) - e t z * r t z := by
    unfold forcing
    ring
  simp_rw [hwork]
  rw [integral_sub hsum (he.mul hr), integral_add hL hP, integral_const_mul, integral_const_mul]
  exact scaled_absorption hε (hp.absorb he (ε / 2)) (negative_pair he hr)

/-- The estimate used before summing the differentiated equations. -/
theorem forcing_rate (hε : 0 < ε) (he : SquareBound phaseVolume (e t) A)
    (hp : Microscopic (p t) B) (hr : SquareBound phaseVolume (r t) W) (c : ℝ) :
    rate c e (forcing ε e p r) t ≤
      Real.exp (-c * t) * (B / 2 + (A + W) - c * ∫ z, e t z ^ 2 ∂phaseVolume) := by
  rw [rate_eq c he (forcing_square ε he hp hr)]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub (forcing_work hε he hp hr) le_rfl) (Real.exp_nonneg _)

end BoltzmannBlowup.Fluid.Energy
