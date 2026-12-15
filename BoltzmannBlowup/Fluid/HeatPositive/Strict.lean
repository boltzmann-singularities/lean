module

public import BoltzmannBlowup.Fluid.HeatPositive.Moving

/-!
# Strict differential inequality inside the moving ball

In §2 (`sec:regular`, `eq:approx`) the drift speed relative to the
moving center may be large. A correspondingly rapid exponential decay
of the barrier controls this entire drift term.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Thermal.Positive

open Regular

variable {S C r a q t : ℝ} {U : Field}

/-- Damping rate for radius `r` and squared relative speed bound `C`. -/
def damping (C r : ℝ) := 2 * C + 50 / r ^ 2

/-- After absorbing the drift with the damping, the remaining
polynomial is strictly negative by completing the square. -/
theorem polynomial {d : Vel} (hr : 0 < r) (hq : q = r^2 - ‖d‖^2) :
    -(50 / r^2) * q^2 + 36 * q - 14 * ‖d‖^2 < 0 := by
  have he : ‖d‖^2 = r^2 - q := by linarith only [hq]
  rw [he]
  field_simp
  nlinarith only [sq_nonneg (2 * q - r^2),pow_pos hr 4]

/-- The diffusion term controls the moving drift term. -/
theorem strict_algebra (u v d : Vel) (hc : ‖u - v‖ ^ 2 ≤ C)
    (hr : 0 < r) (hq : q = r^2 - ‖d‖^2) :
    -damping C r * q^2 + 4 * q * ⟪d,v⟫ - 4 * q * ⟪d,u⟫ <
      3 * (8 * ‖d‖^2 - 12 * q) := by
  have he := sq_nonneg ‖d + q • (u-v)‖
  rw [norm_add_sq_real,real_inner_smul_right,inner_sub_right,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs] at he
  have hu := mul_le_mul_of_nonneg_left hc (sq_nonneg q)
  unfold damping
  linarith only [polynomial hr hq,he,hu,sq_nonneg ‖d‖]

/-- Strict subsolution inequality for the polynomial interior formula. -/
theorem interior_strict (y v x : Vel) (hc : ‖U t x - v‖ ^ 2 ≤ C) (hr : 0 < r) (ha : 0 < a) :
    Strict S U (interiorBump y v r a (damping C r)) t x := by
  refine ⟨_,_,_,(interior_time y v r a _ t x).hasDerivWithinAt,
    interior_space y v r a _ t x,?_⟩
  have he := strict_algebra (U t x) v (offset y v t x) hc hr
    (show deficit y v r t x = _ by rfl)
  have hi := mul_lt_mul_of_pos_left he (show 0 < a * Real.exp (-damping C r * t) by positivity)
  rw [← dot (offset y v t x) (U t x),EuclideanSpace.real_norm_sq_eq] at hi
  simp only [Fin.sum_univ_three] at hi ⊢
  linarith only [hi]

end BoltzmannBlowup.Fluid.Thermal.Positive
