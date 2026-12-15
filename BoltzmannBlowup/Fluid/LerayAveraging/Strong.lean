module

public import BoltzmannBlowup.Fluid.LerayAveraging.Compact
public import BoltzmannBlowup.Fluid.LerayFlight.Dispersion

/-!
# Strong local convergence of the velocity

In Remark 4 of `sec:conclude`, the static momentum and pressure
balances give the dispersive bound on all annular gradient tests.
Together with the spatial and weak compactness of the velocity this
implies strong convergence on every bounded space-time box.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid

open Averaging LerayFlight

variable {e : ℕ → ℝ} {p : ℕ → Scalar} {U R : ℝ}

/-- The annular dispersion theorem supplies all gradient estimates used
in the compactness argument. -/
theorem LerayFlight.Acoustic.gradientControl {u : ℕ → Field}
    (ha : Acoustic e p u) (hU : 0 < U) : LerayAveraging.GradientControl U u :=
  fun y _ _ _ hf => ha.gradient hU y hf.smooth hf.pos hf.order hf.support

namespace LerayEntropy

variable {F : ℕ → Gas} {h : Gas} {q : Rate} {C : ℝ}

/-- Strong local L² convergence of the velocities of the square-root fluctuations. -/
theorem Convergence.velocity_strong (hc : Convergence e F h q) (hF : Family e F C)
    (ha : Acoustic e p (fun n => velocity (fluct (e n) (F n))))
    (hU : 0 < U) (hR : 0 < R) (j : Fin 3) :
    (∀ n, Integrable (fun z => (fieldComponent (velocity (fluct (e n) (F n))) j z -
        fieldComponent (velocity h) j z) ^ 2) (box U R)) ∧
    Tendsto (fun n => ∫ z, (fieldComponent (velocity (fluct (e n) (F n))) j z -
        fieldComponent (velocity h) j z) ^ 2 ∂box U R) atTop (𝓝 0) :=
  (LerayAveraging.velocity_data hc hF hU).strong ha (ha.gradientControl hU) hR j

end LerayEntropy

end BoltzmannBlowup.Fluid
