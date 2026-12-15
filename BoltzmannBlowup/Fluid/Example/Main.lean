module

public import BoltzmannBlowup.Fluid.Example.SelfSimilar
public import BoltzmannBlowup.Fluid.Example.Zero
public import BoltzmannBlowup.Fluid.Example.Swirl

/-!
# An unconditional choice of the two fields

Remark 2 separates the smooth trajectory of `eq:NS` from the profile
of `eq:profile`. The choice `ns_zero` and `swirl_profile` meets the
two hypotheses at any prescribed positive terminal time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Example

/-- A concrete self-similar profile with nonvanishing gradient. -/
theorem swirl_profile {T : ℝ} (hT : 0 < T) : Profile T (selfSimilar T swirl) :=
  selfSimilar_profile hT swirl_smooth swirl_compact swirl_div swirl_ne

/-- This profile differs from the zero fluid trajectory at every earlier time. -/
theorem swirl_nonzero {t T : ℝ} (ht : t < T) : selfSimilar T swirl t ≠ 0 := by
  have hm := memX_of_compact swirl_smooth swirl_compact
  have hp := gradient_pos hm swirl_ne
  intro he
  have h := selfSimilar_rate hm ht
  rw [he] at h
  have hz : gradNorm 0 = 0 :=
    le_antisymm ((gradNorm_le_xNorm _).trans_eq xNorm_zero) (gradNorm_nonneg _)
  rw [hz,mul_zero] at h
  exact hp.ne h

end BoltzmannBlowup.Fluid.Example
