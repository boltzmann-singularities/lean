module

public import BoltzmannBlowup.Fluid.HeatExpansion.Residual
public import BoltzmannBlowup.Fluid.HeatExpansion.Flux

/-!
# Velocity moments of both coefficients of the thermal profile

The two scalar identities involving the thermal mode in §2
(`sec:regular`, `eq:approx`) follow from rotationally invariant Gaussian
contractions. `Point.moments` gives the six moments and fluxes for
the actual coefficients, including absolute convergence.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Thermal.Profile

open Expansion

/-- The second moment of the thermal mode vanishes in every coordinate. -/
theorem gaussian_coord_C (i : Idx) : Gaussian (fun v => v i ^ 2 * C v) 0 := by
  refine (((gaussian_energy_pair (axis i) (axis i)).sub
    ((gaussian_pair (axis i) (axis i)).scale 5)).scale (1/2)).congr ?_ (by ring)
  intro v
  rw [inner_axis]
  unfold C
  ring

/-- The corresponding second moment of the squared thermal mode. -/
theorem gaussian_coord_C_sq (i : Idx) : Gaussian (fun v => v i ^ 2 * C v ^ 2) (5/2) := by
  refine (LerayEntropy.gaussian_heat_pair (axis i) (axis i)).congr ?_ ?_
  · intro v
    rw [heat,inner_axis]
    ring
  · simp [norm_axis]

private theorem gaussian_lead_current (u : Vel) (θ : ℝ) (i : Idx) :
    Gaussian (fun v => lead u θ v * v i) (u i) := by
  have hi : Gaussian (fun v => C v * v i) 0 :=
    gaussian_odd (temperate_C.mul (temperate_coord i)) (fun v => by simp [C])
  refine ((gaussian_pair u (axis i)).add (hi.scale θ)).congr ?_ ?_
  · intro v
    rw [lead,inner_axis]
    ring
  · simp [inner_axis]

private theorem gaussian_lead_energy (u : Vel) (θ : ℝ) :
    Gaussian (fun v => lead u θ v * (‖v‖ ^ 2 / 2)) 0 := by
  refine (((gaussian_energy_linear u).scale (1/2)).add
    ((gaussian_fourth.sub (gaussian_energy.scale 5)).scale (θ/4))).congr ?_ (by ring)
  intro v
  rw [lead,C]
  ring

private theorem weight {f g : Vel → ℝ} {m : ℝ} (h : Gaussian f m)
    (he : ∀ v, g v = sqrtM v * f v) : Mean volume sqrtM g m := by
  have eq (v : Vel) : g v * sqrtM v = f v * M v := by
    rw [he,← sqrtM_sq]
    ring
  exact ⟨by simp_rw [eq]; exact h.integrable,by simp_rw [eq]; exact h.integral⟩

/-- Mass, momentum and energy of the leading weighted mode, followed by their
fluxes for the first correction. The matrix indices are arbitrary. -/
theorem Point.moments {P : Point} (h : P.Compatible) (i j : Idx) :
    Mean volume sqrtM P.g₀ (-P.jet.theta) ∧
    Mean volume sqrtM (fun v => P.g₀ v * v i) (P.jet.u i) ∧
    Mean volume sqrtM (fun v => P.g₀ v * (‖v‖ ^ 2 / 2)) 0 ∧
    Mean volume sqrtM (fun v => P.g₁ v * v i)
      (-P.jet.theta * P.jet.u i + 3 * P.jet.dTheta i) ∧
    Mean volume sqrtM (fun v => P.g₁ v * v i * v j)
      (P.jet.u i * P.jet.u j + P.jet.p * (if i = j then 1 else 0) -
        2 * (P.jet.du i j + P.jet.du j i)) ∧
    Mean volume sqrtM (fun v => P.g₁ v * v i * (‖v‖ ^ 2 / 2)) 0 := by
  have h₀ : Gaussian (lead P.jet.u P.jet.theta) (-P.jet.theta) :=
    ⟨integrable_mul_M (temperate_lead _ _),integral_lead_mul_M _ _⟩
  exact ⟨weight h₀ (fun _ => rfl),
    weight (gaussian_lead_current P.jet.u P.jet.theta i) (fun _ => mul_assoc _ _ _),
    weight (gaussian_lead_energy P.jet.u P.jet.theta) (fun _ => mul_assoc _ _ _),
    weight (Point.first_mass_flux h i) (fun _ => mul_assoc _ _ _),
    weight (Point.first_momentum_flux h i j) (fun _ => by simp only [Point.g₁,weighted,mul_assoc]),
    weight (Point.first_energy_flux h i) (fun _ => by simp only [Point.g₁,weighted,mul_assoc])⟩

end BoltzmannBlowup.Fluid.Thermal.Profile
