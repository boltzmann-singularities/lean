module

public import BoltzmannBlowup.Fluid.Eulerian.Equation
public import BoltzmannBlowup.Fluid.Renormalized.Source
public import BoltzmannBlowup.Fluid.Space.Sobolev

/-!
# Coordinate and integral forms of the classical equation

The formula for the collision operator following `eq:BE` (1.1) in
§1 gives the diagonal value of its symmetric polarisation. Theorem
`ClassicalSolution.pde_gain_loss` substitutes this value, and
`ClassicalSolution.pde_integral` combines the gain and loss into a
single absolutely integrable expression. The streaming term can
also be expanded with `Eulerian.transport_coordinates`.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace BoltzmannBlowup.Fluid

/-- The transport term written as a sum of the three partial derivatives
multiplied by the corresponding velocity coordinates. -/
theorem Eulerian.transport_coordinates (f : Vel → ℝ) (x v : Vel) :
    ⟪v, gradient f x⟫ = ∑ i, v i * fderiv ℝ f x (axis i) := by
  rw [real_inner_comm, inner_gradient_left]
  simpa only [map_sum, map_smul, smul_eq_mul] using
    (congrArg (fderiv ℝ f x) (sum_axis v)).symm

namespace ClassicalSolution

variable {ε T t : ℝ} {F : Gas}

/-- The Eulerian equation with the diagonal gain and density loss separated. -/
theorem pde_gain_loss (hf : ClassicalSolution ε T F) (ht : t ∈ Ioo 0 T) (x v : Vel) :
    deriv (fun s => F s x v) t + ε⁻¹ * ⟪v, gradient (fun y => F t y v) x⟫ =
      (ε^2)⁻¹ * (Qplus (F t x) (F t x) v - F t x v * rho F t x) := by
  rw [hf.pde ht, Mild.Q_self, rho]

/-- Coordinate expression of the scaled Boltzmann equation at each
interior time. -/
theorem pde_coordinates (hf : ClassicalSolution ε T F) (ht : t ∈ Ioo 0 T) (x v : Vel) :
    deriv (fun s => F s x v) t + ε⁻¹ * ∑ i, v i * fderiv ℝ (fun y => F t y v) x (axis i) =
      (ε^2)⁻¹ * Q (F t x) (F t x) v := by
  rw [← Eulerian.transport_coordinates, hf.pde ht]

/-- The difference of the gain and loss integrands is absolutely integrable
in partner velocity and collision direction, including at the initial time. -/
theorem integrable_collision (hf : ClassicalSolution ε T F) (ht : t ∈ Ico 0 T) (x v : Vel) :
    Integrable (fun p => F t x (postV v p.1 p.2.val) * F t x (postW v p.1 p.2.val) -
      F t x v * F t x p.1) collisionMeasure := by
  obtain ⟨hi,_,hq⟩ := hf.collision t ht x
  exact (hq v).sub ((hi.comp_fst scattering).const_mul (F t x v))

/-- A single signed integral for the right-hand side at every time in
the slab. Its integrability is supplied by `integrable_collision`. -/
theorem pdeWithin_integral (hf : ClassicalSolution ε T F) (ht : t ∈ Ico 0 T) (x v : Vel) :
    derivWithin (fun s => F s x v) (Ico 0 T) t + ε⁻¹ * ⟪v, gradient (fun y => F t y v) x⟫ =
      (ε^2)⁻¹ * ∫ p, F t x (postV v p.1 p.2.val) * F t x (postW v p.1 p.2.val) -
        F t x v * F t x p.1 ∂collisionMeasure := by
  obtain ⟨hi,_,hq⟩ := hf.collision t ht x
  rw [hf.pdeWithin ht, Renormalized.collision_signed hi (hq v)]
  rfl

/-- Equation (1.1) with the signed collision integral and ordinary time
derivative at each interior time. -/
theorem pde_integral (hf : ClassicalSolution ε T F) (ht : t ∈ Ioo 0 T) (x v : Vel) :
    deriv (fun s => F s x v) t + ε⁻¹ * ⟪v, gradient (fun y => F t y v) x⟫ =
      (ε^2)⁻¹ * ∫ p, F t x (postV v p.1 p.2.val) * F t x (postW v p.1 p.2.val) -
        F t x v * F t x p.1 ∂collisionMeasure := by
  rw [← derivWithin_of_mem_nhds (Ico_mem_nhds ht.1 ht.2)]
  exact hf.pdeWithin_integral ⟨ht.1.le,ht.2⟩ x v

end ClassicalSolution

end BoltzmannBlowup.Fluid
