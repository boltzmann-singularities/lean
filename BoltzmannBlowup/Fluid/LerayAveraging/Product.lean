module

public import BoltzmannBlowup.Fluid.LerayAveraging.Strong
public import BoltzmannBlowup.Fluid.LerayAveraging.Quadratic

/-!
# Convergence of the convective flux

For the last limit in the momentum equation of Remark 4
(`sec:conclude`), the product of any two velocity components
converges in L¹ on each bounded space-time box.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Averaging LerayFlight

variable {e : ℕ → ℝ} {F : ℕ → Gas} {h : Gas} {q : Rate} {C U R : ℝ} {p : ℕ → Scalar}

/-- The quadratic products of the macroscopic velocities converge strongly
enough to pass to the limit against all bounded local tests. -/
theorem Convergence.velocity_product (hc : Convergence e F h q) (hF : Family e F C)
    (ha : Acoustic e p (fun n => velocity (fluct (e n) (F n))))
    (hU : 0 < U) (hR : 0 < R) (i j : Fin 3) :
    (∀ n, Integrable (fun z => fieldComponent (velocity (fluct (e n) (F n))) i z *
        fieldComponent (velocity (fluct (e n) (F n))) j z -
        fieldComponent (velocity h) i z * fieldComponent (velocity h) j z) (box U R)) ∧
    Tendsto (fun n => ∫ z, |fieldComponent (velocity (fluct (e n) (F n))) i z *
        fieldComponent (velocity (fluct (e n) (F n))) j z -
        fieldComponent (velocity h) i z * fieldComponent (velocity h) j z|
        ∂box U R) atTop (𝓝 0) :=
  (LerayAveraging.velocity_data hc hF hU).product ha (ha.gradientControl hU) hR i j

end BoltzmannBlowup.Fluid.LerayEntropy
