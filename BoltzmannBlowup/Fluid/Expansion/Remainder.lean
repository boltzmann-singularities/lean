module

public import BoltzmannBlowup.Fluid.Expansion.Cutoff

/-!
# The thermal error on a large ball

This is the last coefficient estimate in §2 (`sec:regular`, `eq:approx`).
Only the linear part of the thermal error needs to gain a small
coefficient from the size of the ball. Its gradient term is multiplied
by the fluid velocity and its Hessian term is separately square
integrable. Main results `thermal_linear`, `thermal_quadratic` and
`separated_thermal`.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Expansion

open BoltzmannBlowup.Fluid.Regular

/-- Pull a constant through a velocity contraction. -/
theorem form_scale (a : ℝ) (b : Row) (v : Vel) :
    form (fun i => a * b i) v = a * form b v := by
  simp only [form, Finset.mul_sum, mul_left_comm a]

/-- Pull a constant through a double contraction. -/
theorem quad_scale (a : ℝ) (A : Table) (v : Vel) :
    quad (fun i j => a * A i j) v = a * quad A v := by
  simp only [quad, form_scale, Finset.mul_sum, mul_left_comm a]

private theorem quad_product (u : Vel) (b : Row) (v : Vel) :
    quad (fun i j => u i * b j) v = ⟪v, u⟫ * form b v := by
  rw [← form_eq_inner]
  simp only [quad, form_scale]
  simp only [form, Finset.sum_mul, mul_assoc]

/-- The linear thermal error normalised by the amplitude and scale. -/
def scaledThermal (U : Field) (r : Radius) : Gas := fun t x v =>
  (C v - 1) * quad (fun i j => U t x i * scaledCut [j] r t x) v +
  3 * (1 - C v) * quad (fun i j => scaledCut [j,i] r t x) v

/-- Uniformity in the cutoff radius of both terms of the scaled thermal error. -/
theorem separated_thermal {S : ℝ} {U : Field} {p : Scalar}
    (h : HydroSolution S U p) : Separated S (scaledThermal U) := by
  have h₁ := separated_quad
    (A := fun r t x i j => U t x i * scaledCut [j] r t x)
    (fun i j => (spatial_fluid (h.velocity i).toHydroRegular).mul_multiplier
      (cutoff_gradient S j))
  have h₂ := separated_quad (A := fun r t x i j => scaledCut [j,i] r t x)
    (cutoff_hessian S)
  have g₁ : Function.HasTemperateGrowth (fun v => C v - 1) :=
    temperate_C.sub (Function.HasTemperateGrowth.const _)
  have g₂ : Function.HasTemperateGrowth (fun v => 3 * (1 - C v)) :=
    (Function.HasTemperateGrowth.const _).mul
      ((Function.HasTemperateGrowth.const _).sub temperate_C)
  exact (h₁.velocity_mul g₁).add (h₂.velocity_mul g₂)

/-- The coefficient of the part linear in the amplitude gains the inverse scale. -/
theorem thermal_linear (S : ℝ) (U : Field) (p : Scalar) (r : Radius)
    (a t : ℝ) (x v : Vel) :
    (sample S U p (cutoff r) a t x).thermalRemainder v =
      a / r.val * scaledThermal U r t x v := by
  simp only [Jet.thermalRemainder, sample, scaledThermal, quad_product, scaledCut,
    form_scale, quad_scale]
  have hr := radius_pos r
  field_simp

/-- The remaining thermal error gains two factors of the amplitude. -/
theorem thermal_quadratic (S : ℝ) (U : Field) (p : Scalar) (ψ : Vel → ℝ)
    (a t : ℝ) (x v : Vel) :
    (sample S U p ψ a t x).quadraticRemainder v =
      a ^ 2 * (sample S U p ψ 1 t x).quadraticRemainder v := by
  simp only [Jet.quadraticRemainder, sample, form_scale]
  ring

end BoltzmannBlowup.Fluid.Expansion
