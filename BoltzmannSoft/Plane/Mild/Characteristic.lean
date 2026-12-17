module

public import BoltzmannSoft.Plane.Mild.Equation
public import BoltzmannSoft.Plane.Comparison.Data

/-!
# The constructed representative is mild on every characteristic

The solution of (2.4), `eq:map`, satisfies (1.1), `eq:be`, on every
free line. The velocity integrals are required only at almost every
time so the singular time slice does not obstruct continuation.

Main declarations `IsMildFixedPoint.characteristic_global` and
`IsMildFixedPoint.characteristic`.

This is the two-dimensional case of Remark 4, at the end of §2.6.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannSoft.Plane

/-- The chosen representative satisfies the mild equation on every free
line throughout the continuation interval and its subintervals. -/
theorem IsMildFixedPoint.characteristic_global {k : Kernel} {d : ℝ} {f : Gas}
    (hf : IsMildFixedPoint k d f) (T : ℝ) (z : Vel × Vel) (hT : inTime k T) :
    MildCharacteristic k d T f z := by
  refine ⟨?_, hf.gain_integrable_on T z.1 z.2,
    hf.loss_integrable_on T z.1 z.2,
    fun t ht => hf.equation_initial_global ht.1 z.1 z.2 (hT.mono ht.2)⟩
  filter_upwards [ae_restrict_of_ae (volume.ae_ne (1 : ℝ))] with s hs
  exact ⟨hf.1.gain_integrable hs _ _, hf.1.loss_integrable hs _ _⟩

/-- The chosen representative satisfies the mild equation on every free
line throughout the continuation interval and its subintervals. -/
theorem IsMildFixedPoint.characteristic {k : Kernel} {d : ℝ} {f : Gas}
    (hf : IsMildFixedPoint k d f) {T : ℝ} (hT : T ≤ 2) (z : Vel × Vel) :
    MildCharacteristic k d T f z :=
  hf.characteristic_global T z ((inTime_two k).mono hT)

end BoltzmannSoft.Plane
