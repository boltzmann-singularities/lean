module

public import BoltzmannBlowup.Schwartz.ComparisonGain
public import BoltzmannBlowup.Schwartz.Continuation

/-!
# Critical velocity norm criterion

The last paragraph of Remark 3 (`rem:schwartz`) invokes a propagation
criterion for solutions remaining Schwartz on compact time intervals.
Here the gain estimate and the comparison on characteristics prove it
directly for the kernels of (1.1). The pointwise and essential suprema
agree on each time slice. The contrapositive gives the obstruction in
terms of the time integral of the critical weighted norm.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup

variable {k : Kernel} {f : Gas}

/-- For a rapidly decreasing classical solution on compact intervals
before time one, an integrable critical supremum propagates every
polynomial weight and rules out frequency divergence. -/
theorem continuation_criterion (hf : ClassicalBeforeFocus k f)
    (hB : (∫⁻ t in Ico (0 : ℝ) 1, velocityPeak (degree k) (f t)) < ⊤) :
    (∀ p : ℝ, (⨆ t : Ico (0 : ℝ) 1, velocityPeak p (f t)) < ⊤) ∧
      ¬ Tendsto (frequency k f) (𝓝[<] (1 : ℝ)) atTop :=
  continuation_of_gain (continuation_gain k) hf hB

/-- To obtain the first limit in (1.3) from such a solution, the critical
weighted supremum must have divergent time integral. -/
theorem critical_integral_of_frequency (hf : ClassicalBeforeFocus k f)
    (h : Tendsto (frequency k f) (𝓝[<] (1 : ℝ)) atTop) :
    (∫⁻ t in Ico (0 : ℝ) 1, velocityPeak (degree k) (f t)) = ⊤ := by
  by_contra hne
  exact (continuation_criterion hf (lt_top_iff_ne_top.mpr hne)).2 h

/-- The same obstruction with the essential supremum in phase space
as used by the manuscript. -/
theorem critical_norm_integral_of_frequency (hf : ClassicalBeforeFocus k f)
    (h : Tendsto (frequency k f) (𝓝[<] (1 : ℝ)) atTop) :
    (∫⁻ t in Ico (0 : ℝ) 1, velocitySup (degree k) (f t)) = ⊤ ∧
    ¬ IntegrableOn (fun t => (velocitySup (degree k) (f t)).toReal) (Ico (0 : ℝ) 1) :=
  critical_divergence_of_gain (continuation_gain k) hf h

end BoltzmannBlowup
