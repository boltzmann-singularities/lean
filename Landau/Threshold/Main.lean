module

public import Landau.Threshold.Velocity

/-!
# The exponent two

Remark `rem:threshold`. The essential spatial supremum is taken with
respect to Lebesgue measure. The homogeneous Sobolev hypothesis uses
the Fourier transform in the spatial variable with kernel exp(−2πi x·ξ).
The result includes the extended nonnegative integral so an infinite
essential supremum cannot be hidden by conversion to a real number.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real FourierTransform
open scoped ENNReal

namespace Landau.Threshold

/-- The integral in the remark, as an extended nonnegative real number. -/
def freeTail (F : Phase → ℝ) : ℝ≥0∞ :=
  ∫⁻ v in exterior 1, ENNReal.ofReal (‖v‖⁻¹) * sectionSup F v

variable {σ : ℝ} {F : Phase → ℝ}

/-- The integral agrees with the Bochner formulation, with finite spatial
essential supremum for almost every exterior velocity. -/
theorem freeTail_eq (hσ : 2 < σ) (he : Integrable (energyDensity F))
    (hs : Integrable (sobolevDensity σ F)) :
    freeTail F = ENNReal.ofReal (∫ v in exterior 1, weightedSection F v) := by
  obtain ⟨hp, hi, _⟩ := scaled_integral hσ zero_lt_one he hs
  rw [ofReal_integral_eq_lintegral_ofReal hi.integrable (ae_of_all _ (weightedSection_nonneg F))]
  refine lintegral_congr_ae ?_
  filter_upwards [hp] with v hv
  rw [weightedSection, ENNReal.ofReal_mul (inv_nonneg.mpr (norm_nonneg _)),
    ENNReal.ofReal_toReal hv.ne]

/-- Finite absolute energy suffices even for signed functions. -/
theorem freeTail_lt_top (hσ : 2 < σ) (he : Integrable (energyDensity F))
    (hs : Integrable (sobolevDensity σ F)) : freeTail F < ⊤ := by
  rw [freeTail_eq hσ he hs]
  exact ENNReal.ofReal_lt_top

/-- Quantitative form of the remark for nonnegative data. -/
theorem freeTail_bound (hσ : 2 < σ) (hf : 0 ≤ᵐ[volume] F)
    (he : Integrable (energyDensity F)) (hs : Integrable (sobolevDensity σ F)) :
    freeTail F ≤ ENNReal.ofReal ((lowFactor + highFactor σ) *
      (∫ q : Phase, ‖q.2‖ ^ 2 * F q) ^ (1 - alpha σ) *
      (velocityFactor σ * seminorm σ F) ^ alpha σ) := by
  rw [freeTail_eq hσ he hs, ← energy_eq hf]
  exact ENNReal.ofReal_le_ofReal (integral_bound hσ he hs)

end Landau.Threshold

namespace Landau
open Threshold

/-- **Remark (The exponent two).** For nonnegative data with finite kinetic
energy in L²_v Ḣ^σ_x, σ > 2, the large-velocity part of the free Coulomb
coefficient is finite. The conclusion uses the essential supremum of the
original spatial sections, with no continuity assumption on the given data. -/
theorem exponent_two {σ : ℝ} (hσ : 2 < σ) {F : Phase → ℝ} (hf : 0 ≤ᵐ[volume] F)
    (he : Integrable (fun q : Phase => ‖q.2‖ ^ 2 * F q))
    (hs : Integrable (fun p : Phase =>
      (‖p.1‖ ^ σ * ‖𝓕 (fun x : Vel => (F (x, p.2) : ℂ)) p.1‖) ^ 2)) :
    (∫⁻ v in {v : Vel | 1 < ‖v‖},
      ENNReal.ofReal (‖v‖⁻¹) * essSup (fun x : Vel => ‖F (x, v)‖ₑ) volume) < ⊤ :=
  (freeTail_bound hσ hf he hs).trans_lt ENNReal.ofReal_lt_top

end Landau
