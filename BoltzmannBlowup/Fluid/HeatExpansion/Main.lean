module

public import BoltzmannBlowup.Fluid.HeatExpansion.Approximation
public import BoltzmannBlowup.Fluid.HeatExpansion.Conservation
public import BoltzmannBlowup.Fluid.HeatExpansion.Derivatives
public import BoltzmannBlowup.Fluid.HeatExpansion.Maxwellian

/-!
# The expansion with the transported temperature

For §2 (`sec:regular`, `eq:approx`) the main comparison input is
`Thermal.corrected`. The Taylor coefficients are identified by
`Point.zeroth_formula` and `Point.first_formula`. Their moments appear
in `Point.moments`, the residual identities in `equations`, the bounds
including the differentiated defects in `uniform`. We use explicit
polynomial preimages of the linearised collision operator in the
comparison argument.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Thermal.Profile

open Expansion Energy BoltzmannBlowup.Fluid.Regular

variable {S t ε a : ℝ} {U : Field} {p θ : ℝ → Vel → ℝ}

/-- The two-term profile equals its leading term plus ε times the first
correction at each point, with the Gaussian included in both terms. -/
theorem Point.profile_eq (P : Point) (ε : ℝ) (v : Vel) :
    P.profile ε v = P.g₀ v + ε * P.g₁ v := by
  unfold profile g₀ g₁ weighted
  ring

/-- The three printed identities for the ε⁻¹, constant and linear terms
of the defect, and vanishing of the leading projection. -/
theorem equations (hS : 0 < S) (hu : HydroSolution S U p) (h : Heat S U θ)
    (ha : |a| ≤ 1) (ht : t ∈ Icc 0 S) (x v : Vel) :
    let P := value S U p θ a
    let g₀ := fun s y => (P s y).g₀
    let g₁ := fun s y => (P s y).g₁
    fderiv ℝ (fun y => g₀ t y v) x v - 2 * Γ sqrtM (g₁ t x) v =
      Γ (g₀ t x) (g₀ t x) v ∧
    (P t x).residualZero v = derivWithin (fun s => g₀ s x v) (Icc 0 S) t +
      fderiv ℝ (fun y => g₁ t y v) x v - 2 * Γ (g₀ t x) (g₁ t x) v ∧
    (P t x).residualOne v = derivWithin (fun s => g₁ s x v) (Icc 0 S) t -
      Γ (g₁ t x) (g₁ t x) v ∧
    Spectral.P (P t x).residualZero = 0 := by
  have hc := compatible hu h a ht x
  obtain ⟨ht₀,ht₁,hx₀,hx₁⟩ := partials hS hu h ha ht x v
  refine ⟨?_,?_,?_,Point.projection_residualZero hc⟩
  · rw [hx₀]
    have h₀ := hc.first_balance v
    unfold lin at h₀
    unfold Point.g₀ Point.g₁
    linarith only [h₀]
  · rw [ht₀,hx₁,Point.residualZero,mul_add]
  · rw [ht₁]
    rfl

/-- Along a free path the exact defect in the nonlinear equation is
the order-one residual plus ε times the linear correction. -/
theorem residual (hu : HydroSolution S U p) (h : Heat S U θ)
    (hε : 0 < ε) (a : ℝ) (ht : t ∈ Icc 0 S) (y v : Vel) :
    let A := approximation ε S U p θ a
    let x := freeX ε t y v
    let P := value S U p θ a t x
    HasDerivWithinAt (fun s => A s (freeX ε s y v) v)
      (ε⁻¹ * Γ (A t x) (A t x) v + 2 * ε⁻¹ ^ 2 * Γ sqrtM (A t x) v +
        (P.residualZero v + ε * P.residualOne v)) (Icc 0 S) t := by
  refine (derivative_profile hu h a ε y v ht).congr_deriv ?_
  exact sub_eq_iff_eq_add'.mp
    (Point.residual_decomposition (compatible hu h a ht _) hε v)

end BoltzmannBlowup.Fluid.Thermal.Profile
