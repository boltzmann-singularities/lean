module

public import BoltzmannBlowup.Mild.Equation
public import BoltzmannBlowup.Comparison.Data

/-!
# The constructed representative is mild on every characteristic

For `eq:boltzmann` (1.1) and the continuation clause of Theorem 1,
`IsMildFixedPoint.characteristic` verifies all time and velocity
integrability obligations in the definition used for comparison in §2.4.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup

/-- The chosen representative satisfies the mild equation on every free
line throughout the continuation interval and its subintervals. -/
theorem IsMildFixedPoint.characteristic_global {k : Kernel} {d : ℝ} {f : Gas}
    (hf : IsMildFixedPoint k d f) (T : ℝ) (z : Vel × Vel) :
    MildCharacteristic k d T f z := by
  refine ⟨?_, hf.gain_integrable_on T z.1 z.2,
    hf.loss_integrable_on T z.1 z.2,
    fun t ht => hf.equation_initial_global ht.1 z.1 z.2⟩
  filter_upwards [ae_restrict_of_ae (volume.ae_ne (1 : ℝ))] with s hs
  exact ⟨hf.1.gain_integrable s _ _, hf.1.loss_integrable hs _ _⟩

/-- The chosen representative satisfies the mild equation on every free
line throughout the continuation interval and its subintervals. -/
theorem IsMildFixedPoint.characteristic {k : Kernel} {d : ℝ} {f : Gas}
    (hf : IsMildFixedPoint k d f) {T : ℝ} (_hT : T ≤ 2) (z : Vel × Vel) :
    MildCharacteristic k d T f z :=
  hf.characteristic_global T z

end BoltzmannBlowup
