module

public import BoltzmannBlowup.Fluid.Pressure.Basic
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Plancherel for the integral transform

To estimate the pressure of `eq:NS` for `sec:regular` we use explicit integral
representatives of Fourier transforms. The integral and Hilbert space
transforms agree on L¹ ∩ L² by testing against smooth compactly supported
functions and using the compatibility with tempered distributions.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Pressure

open scoped FourierTransform

variable {f : Vel → ℂ}

/-- The standard integral transform of an L¹ function is continuous. -/
theorem fourier_cont (h : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ h

/-- The two transforms agree almost everywhere on L¹ ∩ L². -/
theorem fourier_ae (hi : Integrable f) (hf : MemLp f 2 volume) :
    (𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure Vel)) =ᵐ[volume] 𝓕 f := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) (fourier_cont hi).locallyIntegrable
  intro g hg hgc
  let G := (hgc.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  have hgsmul (z : ℂ) (x : Vel) : g x • z = G x • z := Complex.real_smul
  simp_rw [hgsmul]
  rw [← Lp.toTemperedDistribution_apply, ← Lp.fourier_toTemperedDistribution_eq,
    TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
  calc
    _ = ∫ x, 𝓕 G x • f x := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx]
    _ = _ := by
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ Vel)
        Real.continuous_fourierChar continuous_inner G.integrable hi

/-- Plancherel's theorem for the integral transform. -/
theorem fourier_l2 (hi : Integrable f) (hf : MemLp f 2 volume) :
    MemLp (𝓕 f) 2 volume ∧
      (eLpNorm (𝓕 f) 2 volume).toReal = (eLpNorm f 2 volume).toReal := by
  have h := fourier_ae hi hf
  refine ⟨(Lp.memLp _).ae_eq h, ?_⟩
  rw [← eLpNorm_congr_ae h, ← Lp.norm_def, Lp.norm_fourier_eq, Lp.norm_toLp]

/-- Plancherel's theorem for the inverse transform. -/
theorem inverse_l2 (hi : Integrable f) (hf : MemLp f 2 volume) :
    MemLp (𝓕⁻ f) 2 volume ∧
      (eLpNorm (𝓕⁻ f) 2 volume).toReal = (eLpNorm f 2 volume).toReal := by
  obtain ⟨hm, he⟩ := fourier_l2 hi hf
  have hn := Measure.measurePreserving_neg (volume : Measure Vel)
  rw [show 𝓕⁻ f = (𝓕 f) ∘ Neg.neg from funext (Real.fourierInv_eq_fourier_neg f)]
  exact ⟨hm.comp_measurePreserving hn,
    (congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hm.aestronglyMeasurable hn)).trans he⟩

end BoltzmannBlowup.Fluid.Pressure
