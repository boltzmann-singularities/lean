module

public import BoltzmannBlowup.Fluid.LerayFlight.Wave
public import BoltzmannBlowup.Fluid.LerayFlight.Cancellation

/-!
# The radial representation of the acoustic generator

On an annular profile g the adjoint acoustic generator acts by k times
the derivative of g. Both signs of k are used to isolate velocity
moments in Remark 4 (`sec:conclude`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.LerayFlight

variable {a b k r : ℝ} {g : ℝ → ℝ}

/-- The square of a signed sound speed is strictly positive. -/
theorem sound_nonzero (hk : k^2 = 5/3) : k ≠ 0 := by
  intro he
  norm_num [he] at hk

/-- Scalar derivative of the radial coefficient, away from zero. -/
theorem Annular.coefficient_deriv (h : Annular a b g) (hr : r ≠ 0) :
    deriv (radialCoefficient g) r =
      deriv (deriv g) r / r^2 - 3 * deriv g r / r^3 + 3 * g r / r^4 := by
  have h₁ := (h.smooth.differentiable (by simp) r).hasDerivAt
  have h₂ := (h.diff.smooth.differentiable (by simp) r).hasDerivAt
  have hd := (h₂.fun_div ((hasDerivAt_id' r).pow 2) (pow_ne_zero 2 hr)).sub
    (h₁.fun_div ((hasDerivAt_id' r).pow 3) (pow_ne_zero 3 hr))
  refine hd.deriv.trans ?_
  norm_num
  field_simp
  ring

/-- The first component of the generator reduces to the second radial derivative. -/
theorem Annular.divergence_eq (h : Annular a b g) (hk : k^2 = 5/3) (y : Vel) :
    LerayFlight.divergence (vectorWave y g) = k • scalarWave k y (deriv g) := by
  funext x
  rw [h.divergence,scalarWave,smul_smul,mul_inv_cancel₀ (sound_nonzero hk),one_smul]
  by_cases hr : ‖x-y‖ = 0
  · simp [hr,radialCoefficient]
  rw [h.coefficient_deriv hr,radialCoefficient]
  field_simp
  ring

/-- A radial coefficient divided by r generates the vector wave by
ordinary spatial differentiation. -/
theorem Annular.vector_eq (h : Annular a b g) (y : Vel) (i : Fin 3) :
    Pressure.D i (fun x => g ‖x-y‖ / ‖x-y‖) = vectorWave y g i := by
  have hq : Annular a b (fun r => g r / r) := by simpa only [pow_one] using h.divide 1
  funext x
  rw [hq.radial_D,vectorWave,radialCoefficient]
  by_cases hr : ‖x-y‖ = 0
  · simp [hr]
  have hd := (h.smooth.differentiable (by simp) ‖x-y‖).hasDerivAt
  rw [(hd.fun_div (hasDerivAt_id' _) hr).deriv]
  field_simp

/-- The second component of the generator is the vector test for the
differentiated profile times the signed speed. -/
theorem Annular.drive_eq (h : Annular a b g) (hk : k^2 = 5/3) (y : Vel) :
    drive (scalarWave k y g) = k • vectorWave y (deriv g) := by
  have hq : Annular a b (fun r => deriv g r / r) := by
    simpa only [pow_one] using h.diff.divide 1
  funext i
  rw [drive,scalarWave,Pressure.D_scale (hq.radial y).1,h.diff.vector_eq,smul_smul]
  have he : (5/3:ℝ) * k⁻¹ = k := by
    rw [← hk,sq,mul_assoc,mul_inv_cancel₀ (sound_nonzero hk),mul_one]
  rw [he]
  rfl

/-- Multiplication of the radial profile by r produces exactly the
gradient of the spatial test. -/
theorem Annular.gradient_eq (h : Annular a b g) (y : Vel) (i : Fin 3) :
    vectorWave y (fun r => r * g r) i = Pressure.D i (fun x => g ‖x-y‖) := by
  rw [← h.radius.vector_eq]
  have he : (fun x => ‖x-y‖ * g ‖x-y‖ / ‖x-y‖) = (fun x => g ‖x-y‖) := by
    ext x
    by_cases hr : ‖x-y‖ = 0
    · simp only [hr,h.near.eq_of_nhds,zero_mul,zero_div]
    exact mul_div_cancel_left₀ _ hr
  rw [he]


end BoltzmannBlowup.Fluid.LerayFlight
