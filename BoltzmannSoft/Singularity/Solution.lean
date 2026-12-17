module

public import BoltzmannSoft.Singularity.Density
public import BoltzmannSoft.Spatial.Solution

/-!
# The pointwise singularity of the mild fixed point

Section 2.5, `eq:loss` (1.3). The zero characteristic gives an exact
equivalent for the time derivative. Both pointwise limits, divergence
of the density, and nonintegrability of the focusing slice hold for
every fixed point of the small-data construction.

Main declarations `IsMildFixedPoint.origin_trace_asymptotic`, `IsMildFixedPoint.breakdown` and
`IsMildFixedPoint.density_diverges`.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology

namespace BoltzmannSoft.IsMildFixedPoint

variable {k : Kernel} {f : Gas} {d : ℝ} (hf : IsMildFixedPoint k d f)
  (hd : 0 < d) (hs : d ≤ SmallData.threshold k)

include hf hd hs

/-- The time derivative has the exact asymptotic in the last display of §2.5. -/
theorem origin_trace_asymptotic :
    Tendsto (fun τ : ℝ => deriv (fun s => f s 0 0) (1 - τ) /
      (-(4 * Real.pi * d * f 1 0 0 / (1 - 9 / 10)) * centralCoefficient k *
        Real.log (τ⁻¹) ^ (1 - 9 / 10 : ℝ))) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
  origin_trace_asymptotic_of_profile hd (hf.continuousAtFocus hd hs)
    (hf.pos hd (by norm_num) 0 0) (hf.characteristicEquation hd hs)
    (hf.uniform_frequency_profile hd hs) hf.negligibleLocalGain

/-- Both one-sided limits in Theorem 1, equation (1.3). -/
theorem breakdown : PointwiseBreakdown k f :=
  breakdown_of_profile hd (hf.continuousAtFocus hd hs) (hf.pos hd (by norm_num) 0 0)
    (hf.characteristicEquation hd hs) (hf.uniform_frequency_profile hd hs) hf.negligibleLocalGain

/-- The central density tends to infinity along the same one-sided limit. -/
theorem density_diverges : Tendsto (fun t => density f t 0) (𝓝[<] 1) atTop :=
  hf.1.density_of_frequency (by positivity) (hf.breakdown hd hs).1

/-- On the terminal slice itself, the central frequency and density
integrands both fail to be integrable. -/
theorem nonintegrable_at_focus :
    ¬ Integrable (fun w => speed k w * f 1 0 w) ∧ ¬ Integrable (f 1 0) :=
  nonintegrable_at_focus_of_lower (mul_pos barrier_factor_pos hd) (hf.terminal_lower hd hs)

end BoltzmannSoft.IsMildFixedPoint
