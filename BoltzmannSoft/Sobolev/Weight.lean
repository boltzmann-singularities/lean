module

public import BoltzmannSoft.Conventions
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Cauchy–Schwarz for the spatial estimate in Theorem 1

Section 2.6. In the proof of `eq:sob` (1.4), the inverse Fourier multipliers grow
like the η-th power of the Japanese bracket. The gap s − η > 3/2 gives
a square integrable factor. This includes ordinary Fourier integrability
of every slice to which the estimate is applied.

Main declaration `weighted_frequency_bound`.

Adapted from the focusing branch of boltzmann-singularities/lean.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace BoltzmannSoft

/-- The norm of the square integrable factor in the Cauchy–Schwarz estimate. -/
def spatialEmbeddingConstant (s η : ℝ) : ℝ :=
  Real.sqrt (∫ ξ : Vel, (1 + ‖ξ‖ ^ 2) ^ (η - s))

/-- The exact L¹ estimate needed for Fourier inversion of the differences. -/
theorem weighted_frequency_bound {s η : ℝ} (hη : 0 ≤ η) (hgap : η < s - 3 / 2)
    {F : Vel → ℂ} (hm : Measurable F)
    (hi : Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ s * ‖F ξ‖ ^ 2)) :
    Integrable F ∧ Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ (η / 2) * ‖F ξ‖) ∧
      (∫ ξ, (1 + ‖ξ‖ ^ 2) ^ (η / 2) * ‖F ξ‖) ≤
        spatialEmbeddingConstant s η *
        Real.sqrt (∫ ξ, (1 + ‖ξ‖ ^ 2) ^ s * ‖F ξ‖ ^ 2) := by
  let U := fun ξ : Vel => (1 + ‖ξ‖ ^ 2) ^ ((η - s) / 2)
  let V := fun ξ : Vel => (1 + ‖ξ‖ ^ 2) ^ (s / 2) * ‖F ξ‖
  have hmU : Measurable U := by unfold U; fun_prop
  have hmV : Measurable V := by unfold V; fun_prop
  have hsquare (a : ℝ) (ξ : Vel) :
      ((1 + ‖ξ‖ ^ 2) ^ (a / 2)) ^ 2 = (1 + ‖ξ‖ ^ 2) ^ a := by
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ 1 + ‖ξ‖ ^ 2)]
    norm_num
  have hu (ξ : Vel) : U ξ ^ 2 = (1 + ‖ξ‖ ^ 2) ^ (η - s) := hsquare _ _
  have hv (ξ : Vel) : V ξ ^ 2 = (1 + ‖ξ‖ ^ 2) ^ s * ‖F ξ‖ ^ 2 := by
    unfold V
    rw [mul_pow, hsquare]
  have huv (ξ : Vel) : U ξ * V ξ = (1 + ‖ξ‖ ^ 2) ^ (η / 2) * ‖F ξ‖ := by
    unfold U V
    rw [← mul_assoc, ← Real.rpow_add (by positivity : 0 < 1 + ‖ξ‖ ^ 2),
      show (η - s) / 2 + s / 2 = η / 2 by ring]
  have hU : MemLp U 2 := by
    apply (memLp_two_iff_integrable_sq hmU.aestronglyMeasurable).mpr
    have hdim : (Module.finrank ℝ Vel : ℝ) < 2 * (s - η) := by
      rw [show Module.finrank ℝ Vel = 3 by simp [Vel]]
      norm_num
      linarith
    simp only [hu, show η - s = -(2 * (s - η)) / 2 by ring]
    exact integrable_rpow_neg_one_add_norm_sq hdim
  have hV : MemLp V 2 := by
    apply (memLp_two_iff_integrable_sq hmV.aestronglyMeasurable).mpr
    simpa only [hv] using hi
  have hUV : Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ (η / 2) * ‖F ξ‖) := by
    exact (hU.integrable_mul hV).congr (Eventually.of_forall huv)
  refine ⟨hUV.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_), hUV, ?_⟩
  · exact le_mul_of_one_le_left (norm_nonneg _)
      (Real.one_le_rpow (le_add_of_nonneg_right (sq_nonneg _)) (by positivity))
  · have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (f := U) (g := V) (μ := volume) (Eventually.of_forall fun ξ => by
        change 0 ≤ U ξ; unfold U; positivity)
      (Eventually.of_forall fun ξ => by change 0 ≤ V ξ; unfold V; positivity)
      (by simpa only [ENNReal.ofReal_ofNat] using hU)
      (by simpa only [ENNReal.ofReal_ofNat] using hV)
    simpa only [huv, Real.rpow_ofNat, hu, hv, spatialEmbeddingConstant, Real.sqrt_eq_rpow] using h

end BoltzmannSoft
