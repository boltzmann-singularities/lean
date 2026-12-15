module

public import BoltzmannBlowup.Fluid.UniformMoment.Density
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Identification with the spatial L∞ norm

The local phase derivative estimates give a continuous representative of
the absolute derivative density before the focus. Its pointwise supremum
therefore agrees with its essential supremum. `Density.integrated_norm`
gives the time integral appearing after `eq:control` in Section 5.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.UniformMoment

open Moments BoltzmannBlowup.Fluid.Regular

variable {ε T C t : ℝ} {F : Gas}

namespace Density

/-- The pointwise spatial supremum agrees with the real L∞ norm. -/
theorem norm (h : Density T C F) (hc : Classical.Regularity ε T F)
    (i : Fin 3) (ht : t ∈ Ico 0 T) :
    MemLp (derivativeMass F i t) ∞ volume ∧
    lpNorm (derivativeMass F i t) ∞ volume = supremum T F i t := by
  have hf : Continuous (derivativeMass F i t) :=
    (continuous_mass hc i).comp_continuous
      (continuous_const.prodMk continuous_id) (fun x => ⟨ht, mem_univ x⟩)
  have hsup : 0 ≤ supremum T F i t :=
    (derivativeMass_nonneg _ _ _ 0).trans (h.bound i t ht 0).1
  have he : eLpNorm (derivativeMass F i t) ∞ volume = ENNReal.ofReal (supremum T F i t) := by
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable, eLpNormEssSup, ← iSup_eq_essSup]
    · have h₁ : (⨆ x, ‖derivativeMass F i t x‖ₑ) ≤ ENNReal.ofReal (supremum T F i t) := by
        refine iSup_le fun x => ?_
        rw [Real.eNorm_of_nonneg (derivativeMass_nonneg ..)]
        exact ENNReal.ofReal_le_ofReal (h.bound i t ht x).1
      refine le_antisymm h₁ (ENNReal.ofReal_le_of_le_toReal ?_)
      rw [supremum, indicator_of_mem ht]
      refine ciSup_le fun x => ?_
      rw [← ENNReal.ofReal_le_iff_le_toReal (h₁.trans_lt ENNReal.ofReal_lt_top).ne,
        ← Real.eNorm_of_nonneg (derivativeMass_nonneg ..)]
      exact le_iSup (fun y => ‖derivativeMass F i t y‖ₑ) x
    · intro x a ha
      exact ((isOpen_lt continuous_const hf.eNorm).measure_pos volume ⟨x,ha⟩).ne'
  refine ⟨he.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  rw [← toReal_eLpNorm, he, ENNReal.toReal_ofReal hsup]

/-- The zero extension of the spatial L∞ norm is Borel measurable
and integrable up to the focus with a common integral bound. -/
theorem integrated_norm (h : Density T C F) (hc : Classical.Regularity ε T F) (i : Fin 3) :
    Measurable ((Ico 0 T).indicator (fun t => lpNorm (derivativeMass F i t) ∞ volume)) ∧
    IntegrableOn (fun t => lpNorm (derivativeMass F i t) ∞ volume) (Ico 0 T) ∧
    (∫ t in Ico 0 T, lpNorm (derivativeMass F i t) ∞ volume) ≤ C := by
  have he : (Ico 0 T).indicator (fun t => lpNorm (derivativeMass F i t) ∞ volume) =
      supremum T F i := by
    funext t
    by_cases ht : t ∈ Ico 0 T
    · rw [indicator_of_mem ht, (h.norm hc i ht).2]
    · rw [indicator_of_notMem ht, supremum, indicator_of_notMem ht]
  rw [← integrable_indicator_iff measurableSet_Ico, ← integral_indicator measurableSet_Ico, he]
  exact ⟨h.measurable i, h.integrable i, h.total i⟩

end Density

end BoltzmannBlowup.Fluid.UniformMoment
