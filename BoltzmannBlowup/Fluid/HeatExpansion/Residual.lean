module

public import BoltzmannBlowup.Fluid.HeatExpansion.Flight
public import BoltzmannBlowup.Fluid.LerayEntropy.Jump
public import BoltzmannBlowup.Fluid.Spectral.Orthogonality

/-!
# Orthogonality of the leading residual

For the actual two-term profile of §2 (`sec:regular`, `eq:approx`),
`Point.residual_decomposition` splits the defect into its constant
and linear parts in ε. The reversible collision pairing then gives
`Point.projection_residualZero` at every point of the slab.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Thermal.Profile

open Expansion Energy BoltzmannBlowup.Fluid.Regular

/-- Orthogonality of the polarised collision operator to each of the
five collision invariants, including absolute integrability. -/
theorem gamma_basis {f g : Vel → ℝ} {A B : ℝ}
    (hf : SquareBound volume f A) (hg : SquareBound volume g B) (i : Fin 5) :
    Mean volume (Spectral.basis i) (Γ f g) 0 := by
  have h := LerayEntropy.jump_pairing (Spectral.basis_memLp i) hf hg
  simp only [Spectral.jump_basis,zero_mul,integral_zero] at h
  refine ⟨(hf.gamma hg).memLp.integrable_mul (Spectral.basis_memLp i),?_⟩
  simp_rw [mul_comm (Γ f g _)]
  linarith only [h]

/-- Bounds for the collision calculation at one spatial point. -/
theorem square_weighted {f : Vel → ℝ} (hf : Function.HasTemperateGrowth f) :
    SquareBound volume (weighted f) (∫ v, weighted f v ^ 2) :=
  SquareBound.of_int (continuous_sqrtM.mul hf.1.continuous).measurable
    (memLp_sqrtM_mul hf).integrable_sq

namespace Point

variable (P : Point)

/-- Leading fluctuation, with the half-Maxwellian factor. -/
def g₀ := weighted P.jet.zeroth

/-- First correction, with the half-Maxwellian factor. -/
def g₁ := weighted P.first

/-- Order-one residual of the two-term expansion. -/
def residualZero (v : Vel) :=
  sqrtM v * (P.timeZero v + P.transportFirst v) - 2 * Γ P.g₀ P.g₁ v

/-- Coefficient of ε in the residual. -/
def residualOne (v : Vel) := sqrtM v * P.timeFirst v - Γ P.g₁ P.g₁ v

variable {P}

private theorem source_identity (h : P.Compatible) (ε : ℝ) (v : Vel) :
    Γ P.source₂ (P.source₃ ε) v = -2 * Γ P.g₀ P.g₁ v - ε * Γ P.g₁ P.g₁ v := by
  have hz : Function.HasTemperateGrowth P.jet.zeroth := temperate_lead _ _
  rw [g₀,g₁,Γ,Γ,Γ,← integral_const_mul,← integral_const_mul,
    ← integral_sub ((integrable_gamma_weighted hz h.first_growth v).const_mul _)
      ((integrable_gamma_weighted h.first_growth h.first_growth v).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  unfold gammaTerm QplusTerm source₂ source₃ weighted
  ring

/-- The characteristic derivative less the linear and quadratic collision terms
is exactly the order-one defect plus ε times the next defect. -/
theorem residual_decomposition (h : P.Compatible) {ε : ℝ} (hε : 0 < ε) (v : Vel) :
    P.derivative ε v -
        (ε⁻¹ * Γ (P.profile ε) (P.profile ε) v +
          2 * ε⁻¹ ^ 2 * Γ sqrtM (P.profile ε) v) =
      P.residualZero v + ε * P.residualOne v := by
  rw [h.equation hε,h.second_balance,source_identity h,residualZero,residualOne,remainder,
    weighted]
  ring

/-- Every moment of the leading residual against a collision invariant vanishes. -/
theorem residualZero_basis (h : P.Compatible) (i : Fin 5) :
    Mean volume (Spectral.basis i) P.residualZero 0 := by
  have h₀ : Function.HasTemperateGrowth P.jet.zeroth := temperate_lead _ _
  have hs := gamma_basis unit_sqrtM (square_weighted (h.linear_preimage.scale (-2)).growth) i
  have hb := gamma_basis (square_weighted h₀) (square_weighted h.first_growth) i
  refine (hs.sub (hb.scale 2)).congr (fun v => ?_) (by ring)
  exact congrArg (· - 2 * Γ P.g₀ P.g₁ v) (h.second_balance v)

/-- The order-one residual is purely microscopic. -/
theorem projection_residualZero (h : P.Compatible) : Spectral.P P.residualZero = 0 := by
  funext v
  simp only [Spectral.P,Pi.zero_apply]
  exact Finset.sum_eq_zero fun i _ => by
    simp_rw [mul_comm (Spectral.basis i _) (P.residualZero _),
      (residualZero_basis h i).integral,zero_mul]

end Point

end BoltzmannBlowup.Fluid.Thermal.Profile
