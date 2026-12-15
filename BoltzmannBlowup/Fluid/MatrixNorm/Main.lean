module

public import BoltzmannBlowup.Fluid.MatrixNorm.Limit
public import BoltzmannBlowup.Fluid.MatrixNorm.Growth
public import BoltzmannBlowup.Fluid.MatrixNorm.Convergence

/-!
# Theorem 1 (iii) and (iv) with the Euclidean gradient norm

For `th:main` (iii), `eq:match`, the imports provide `matrix_limit`,
`matrix_rate`, and `matrix_tendsto_atTop` for both `Matches` and
`RoughMatches`. For (iv), `quotient_matrix` combines the L² norm of the
rescaled velocity quotient error and of its gradient by the usual H¹
formula. Theorems `quotient_integral` and `quotient_graph` give the
integral and Hilbert space formulations. Both the classical target
and the independent weak target of Remark 2 are covered.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Fluid

open Rough CompactProfile MatrixNorm
open Velocity (ballMeasure)

variable {T ε : ℝ} {w : Field} {dw : Gradient} {F : Gas}

/-- Part (iv) for a smooth target in the usual H¹ norm on each ball. -/
theorem BoundedDensity.quotient_matrix (h : BoundedDensity ε T w F) (hT : 0 < T) (R : ℝ) :
    Tendsto (fun t =>
      let μ := volume.restrict (Metric.ball (0:Vel) R)
      let v := rescale (ell T t) (bulk ε F t - w t)
      Real.sqrt ((eLpNorm v 2 μ).toReal ^ 2 +
        (eLpNorm (tensor (classical v).2) 2 μ).toReal ^ 2))
      (𝓝[<] T) (𝓝 0) :=
  h.quotient.h1_limit hT R

/-- Part (iv) for a weak target in the usual H¹ norm on each ball. -/
theorem RoughBoundedDensity.quotient_matrix (h : RoughBoundedDensity ε T w dw F)
    (hT : 0 < T) (R : ℝ) :
    Tendsto (fun t =>
      let μ := volume.restrict (Metric.ball (0:Vel) R)
      let v := rescale (ell T t) (bulk ε F t - w t)
      Real.sqrt ((eLpNorm v 2 μ).toReal ^ 2 +
        (eLpNorm (tensor (error T (bulk ε F) w dw t).2) 2 μ).toReal ^ 2))
      (𝓝[<] T) (𝓝 0) := by
  simpa only [h1Norm,error_value,ballMeasure] using h.quotient.h1_limit hT R

/-- Part (iv) in the integral formula with all nine classical derivatives
of the rescaled quotient error. -/
theorem BoundedDensity.quotient_integral (h : BoundedDensity ε T w F) (hT : 0 < T) (R : ℝ) :
    Tendsto (fun t =>
      let v := rescale (ell T t) (bulk ε F t - w t)
      Real.sqrt (∫ x in Metric.ball (0:Vel) R,
        ‖v x‖ ^ 2 + ∑ i, ∑ j, (spatialDerivative i v x j) ^ 2))
      (𝓝[<] T) (𝓝 0) :=
  h.quotient.h1_integral hT R

/-- Part (iv) in the integral formula with the nine weak derivatives
of the rescaled quotient error. -/
theorem RoughBoundedDensity.quotient_integral (h : RoughBoundedDensity ε T w dw F)
    (hT : 0 < T) (R : ℝ) :
    Tendsto (fun t => Real.sqrt (∫ x in Metric.ball (0:Vel) R,
      ‖rescale (ell T t) (bulk ε F t - w t) x‖ ^ 2 +
        ∑ i, ∑ j, ((error T (bulk ε F) w dw t).2 i x j) ^ 2))
      (𝓝[<] T) (𝓝 0) := by
  simpa only [error_value] using h.quotient.h1_integral hT R

/-- The classes of the quotient error for a smooth target converge
strongly in H¹ on every ball. -/
theorem BoundedDensity.quotient_graph (h : BoundedDensity ε T w F) (hT : 0 < T) (R : ℝ) :
    ∃ g : ℝ → H1 R, Tendsto g (𝓝[<] T) (𝓝 0) ∧ ∀ t ∈ Ico 0 T,
      let v := rescale (ell T t) (bulk ε F t - w t)
      (g t).val.fst =ᵐ[ballMeasure R] v ∧
      ∀ i, (g t).val.snd i =ᵐ[ballMeasure R] spatialDerivative i v :=
  h.quotient.h1_graph hT R

/-- The classes of the quotient error for a weak target converge
strongly in H¹ on every ball. -/
theorem RoughBoundedDensity.quotient_graph (h : RoughBoundedDensity ε T w dw F)
    (hT : 0 < T) (R : ℝ) :
    ∃ g : ℝ → H1 R, Tendsto g (𝓝[<] T) (𝓝 0) ∧ ∀ t ∈ Ico 0 T,
      (g t).val.fst =ᵐ[ballMeasure R] rescale (ell T t) (bulk ε F t - w t) ∧
      ∀ i, (g t).val.snd i =ᵐ[ballMeasure R] (error T (bulk ε F) w dw t).2 i := by
  simpa only [error_value] using h.quotient.h1_graph hT R

end BoltzmannBlowup.Fluid
