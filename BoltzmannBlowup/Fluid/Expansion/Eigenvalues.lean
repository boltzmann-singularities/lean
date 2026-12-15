module

public import BoltzmannBlowup.Fluid.Expansion.Linear

/-!
# Eigenvalues and explicit preimages of the microscopic modes

In §2 (`sec:regular`, `eq:approx`) the stress and heat eigenvalues
determine the first correction. For the next residual we avoid a
spectral-gap theorem by exhibiting preimages of the cubic Hermite mode
and a quartic stress mode. Main declarations `linear_stress`,
`linear_heat`, `linear_inverse_cubic` and `linear_inverse_quartic`.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Expansion

/-- The traceless stress has eigenvalue one half. -/
theorem linear_stress (a b : Vel) :
    LinearAction (stress a b) (fun v => stress a b v / 2) := by
  exact LinearAction.of_averages (temperate_stress a b) (gaussian_stress a b)
    (angular_stress a b) (partner_stress a b) (fun v => by ring)

/-- The thermal flux has eigenvalue one third. -/
theorem linear_heat (a : Vel) : LinearAction (heat a) (fun v => heat a v / 3) := by
  exact LinearAction.of_averages (temperate_heat a) (gaussian_heat a)
    (angular_heat a) (partner_heat a) (fun v => by ring)

/-- Action on an uncorrected cubic polynomial. -/
theorem linear_cubic (a b c : Vel) : LinearAction (cubic a b c)
    (fun v => 3 / 4 * cubic a b c v - (‖v‖ ^ 2 + 4) * cubicTrace a b c v / 12) := by
  exact LinearAction.of_averages (temperate_cubic a b c) (gaussian_triple a b c)
    (angular_cubic a b c) (partner_cubic a b c) (fun v => by ring)

/-- The shifted quartic stress has eigenvalue seven twelfths. -/
theorem linear_quartic (a b : Vel) :
    LinearAction (quartic a b) (fun v => 7 / 12 * quartic a b v) := by
  exact LinearAction.of_averages (temperate_quartic a b) (gaussian_quartic a b)
    (angular_quartic a b) (partner_quartic a b) (fun v => by ring)

/-- Third Hermite polynomial, contracted against three vectors. -/
def hermite (a b c v : Vel) := cubic a b c v - cubicTrace a b c v

/-- A polynomial mapped to the third Hermite polynomial. -/
def inverseCubic (a b c v : Vel) : ℝ :=
  4 / 3 * cubic a b c v + 2 / 3 * C v * cubicTrace a b c v

/-- A polynomial mapped to the quartic stress. -/
def inverseQuartic (a b v : Vel) : ℝ := 12 / 7 * quartic a b v

/-- Explicit preimage of the third Hermite tensor. -/
theorem linear_inverse_cubic (a b c : Vel) :
    LinearAction (inverseCubic a b c) (hermite a b c) := by
  have h := ((linear_cubic a b c).scale (4 / 3)).add
    (((((linear_heat c).scale ⟪a, b⟫).add
      ((linear_heat a).scale ⟪b, c⟫)).add
      ((linear_heat b).scale ⟪a, c⟫)).scale (2 / 3))
  refine h.congr ?_ ?_
  · intro v
    unfold inverseCubic heat cubicTrace
    ring
  · intro v
    unfold heat C cubicTrace hermite
    unfold cubicTrace
    ring

/-- Explicit preimage of the fourth-order mode. -/
theorem linear_inverse_quartic (a b : Vel) :
    LinearAction (inverseQuartic a b) (quartic a b) :=
  ((linear_quartic a b).scale (12 / 7)).congr (fun _ => rfl) (fun _ => by ring)

/-- Constant modes belong to the collision kernel. -/
theorem linear_const (r : ℝ) :
    LinearAction (fun _ => r) (fun _ => 0) :=
  LinearAction.invariant (Function.HasTemperateGrowth.const _) (fun _ _ _ => rfl)

/-- Linear modes belong to the collision kernel. -/
theorem linear_inner (a : Vel) :
    LinearAction (fun v => ⟪v, a⟫) (fun _ => 0) := by
  refine LinearAction.invariant (temperate_inner_right a) ?_
  intro v w σ
  rw [postPair, ← inner_add_left, collision_momentum, inner_add_left]

/-- The squared speed belongs to the collision kernel. -/
theorem linear_energy : LinearAction (fun v => ‖v‖ ^ 2) (fun _ => 0) :=
  LinearAction.invariant (Function.hasTemperateGrowth_norm_sq Vel)
    fun v w σ => collision_energy v w σ.val (norm_direction σ)

/-- Collision invariance of the leading polynomial. -/
theorem lead_invariant (u : Vel) (θ : ℝ) (v w : Vel) (σ : Direction) :
    postPair (lead u θ) v w σ = lead u θ v + lead u θ w := by
  have hm := congrArg (fun y => ⟪y, u⟫) (collision_momentum v w σ.val)
  simp only [inner_add_left] at hm
  unfold postPair lead C
  linear_combination hm + θ / 2 * collision_energy v w σ.val (norm_direction σ)

/-- The leading mode is annihilated by the linearised operator. -/
theorem linear_lead (u : Vel) (θ : ℝ) :
    LinearAction (lead u θ) (fun _ => 0) :=
  LinearAction.invariant (temperate_lead u θ) (lead_invariant u θ)

/-- The trace part of the quadratic tensor is annihilated. -/
theorem linear_quadratic (a b : Vel) :
    LinearAction (fun v => ⟪v, a⟫ * ⟪v, b⟫) (fun v => stress a b v / 2) := by
  refine ((linear_stress a b).add (linear_energy.scale (⟪a, b⟫ / 3))).congr ?_ ?_
  · intro v
    unfold stress
    ring
  · intro v
    ring

/-- Thermal term in the first correction. The linear part does not
affect the collision operator. -/
theorem linear_shifted_heat (a : Vel) :
    LinearAction (fun v => 3 * (1 - C v) * ⟪v, a⟫) (fun v => -heat a v) := by
  refine (((linear_inner a).scale 3).add ((linear_heat a).scale (-3))).congr ?_ ?_
  · intro v
    unfold heat
    ring
  · intro v
    ring

end BoltzmannBlowup.Fluid.Expansion
