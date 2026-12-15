module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Scalar entropy remainder for the preparation

The positive quadratic preparation in `sec:regular` keeps the relative
density above three quarters. Two mean value estimates give a global
cubic remainder for the entropy on this range. After division by the
Knudsen number squared, the error is controlled by a polynomial in the
leading amplitude, with a factor tending to zero.
-/

@[expose] public section
noncomputable section

open Set

namespace BoltzmannBlowup.Fluid.Regular

/-- Relative entropy at relative deviation z. -/
def scalarEntropy (z : ℝ) : ℝ := (1+z) * Real.log (1+z) - z

private theorem log_deriv {x : ℝ} (hx : 0 < 1+x) :
    HasDerivAt (fun y : ℝ => Real.log (1+y)-y) (-x/(1+x)) x := by
  have h₁ := ((hasDerivAt_id' x).const_add 1).log hx.ne'
  have h₂ := h₁.sub (hasDerivAt_id' x)
  rw [show 1 / (1+x) - 1 = -x/(1+x) by field_simp; ring] at h₂
  exact h₂

private theorem remainder_deriv {x : ℝ} (hx : 0 < 1+x) :
    HasDerivAt (fun y : ℝ => scalarEntropy y - y^2/2) (Real.log (1+x)-x) x := by
  have h₁ := (hasDerivAt_id' x).const_add 1
  have h₂ := (h₁.mul (h₁.log hx.ne')).sub (hasDerivAt_id' x)
  have h₃ := h₂.sub (((hasDerivAt_id' x).pow 2).div_const 2)
  convert! h₃ using 1
  norm_num
  field_simp
  ring

/-- A cubic error for the quadratic approximation to relative entropy. -/
theorem scalarEntropy_error {z : ℝ} (hz : -(1/2) ≤ z) :
    |scalarEntropy z - z^2/2| ≤ 2 * |z|^3 := by
  let I := Icc (max (-(1/2)) (-|z|)) |z|
  have hi : Convex ℝ I := convex_Icc _ _
  have h₀ : (0:ℝ) ∈ I :=
    ⟨max_le (by norm_num) (neg_nonpos.mpr (abs_nonneg z)),abs_nonneg z⟩
  have hz' : z ∈ I := ⟨max_le hz (neg_abs_le z),le_abs_self z⟩
  have hlow {x : ℝ} (hx : x ∈ I) : 1/2 ≤ 1+x := by
    linarith only [(le_max_left _ _).trans hx.1]
  have habs {x : ℝ} (hx : x ∈ I) : |x| ≤ |z| :=
    abs_le.mpr ⟨(le_max_right _ _).trans hx.1,hx.2⟩
  have hpos {x : ℝ} (hx : x ∈ I) : 0 < 1+x := lt_of_lt_of_le (by norm_num) (hlow hx)
  have hder (x : ℝ) (hx : x ∈ I) : ‖-x/(1+x)‖ ≤ 2*|z| := by
    rw [Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (hpos hx),div_le_iff₀ (hpos hx)]
    nlinarith only [habs hx,hlow hx,abs_nonneg z]
  have hlog (x : ℝ) (hx : x ∈ I) : ‖Real.log (1+x)-x‖ ≤ 2*|z| * |z| := by
    have he := hi.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun _ h => (log_deriv (hpos h)).hasDerivWithinAt) hder h₀ hx
    simp only [add_zero,Real.log_one,sub_zero,Real.norm_eq_abs] at he
    rw [Real.norm_eq_abs]
    exact he.trans (mul_le_mul_of_nonneg_left (habs hx) (by positivity))
  have he := hi.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun _ h => (remainder_deriv (hpos h)).hasDerivWithinAt) hlog h₀ hz'
  have hzero : scalarEntropy 0 - 0^2/2 = 0 := by simp [scalarEntropy]
  rw [hzero,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at he
  exact he.trans_eq (by ring)

/-- The positive quadratic correction to the leading amplitude. -/
def corrected (ε h : ℝ) : ℝ := h + ε * h^2

/-- Positivity of the relative density for every amplitude. -/
theorem corrected_lower (ε h : ℝ) : -(1/2) ≤ ε * corrected ε h := by
  unfold corrected
  nlinarith only [sq_nonneg (1 + 2*ε*h)]

/-- The rescaled entropy differs from the quadratic energy of the
corrected amplitude by at most a cubic error. -/
theorem scaled_entropy_error {ε : ℝ} (hε : 0 < ε) (h : ℝ) :
    |(ε^2)⁻¹ * scalarEntropy (ε * corrected ε h) - (corrected ε h)^2/2| ≤
      2*ε*|corrected ε h|^3 := by
  have he := scalarEntropy_error (corrected_lower ε h)
  rw [abs_mul,abs_of_pos hε] at he
  have h₁ : (ε^2)⁻¹ * scalarEntropy (ε * corrected ε h) - (corrected ε h)^2/2 =
      (ε^2)⁻¹ * (scalarEntropy (ε * corrected ε h) - (ε * corrected ε h)^2/2) := by
    field_simp
  rw [h₁,abs_mul,abs_of_pos (by positivity),inv_mul_le_iff₀ (by positivity)]
  exact he.trans_eq (by ring)

end BoltzmannBlowup.Fluid.Regular
