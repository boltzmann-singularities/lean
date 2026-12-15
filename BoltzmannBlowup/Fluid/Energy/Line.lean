module

public import BoltzmannBlowup.Fluid.Energy.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FinCases

/-!
# Pointwise control by integration along three coordinate lines

The embedding in §2, `sec:regular`, will follow by iterating the estimate
`line_lintegral`. The use of extended integrals avoids any decay conditions
along exceptional lines. The identity `three_axes` combines the three
one-dimensional integrations into a spatial integral.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoltzmannBlowup.Fluid.Energy

/-- The square at zero is controlled by the whole-line integral of any
continuous majorant of the squares of a function and its derivative. -/
theorem line_lintegral {f f' F : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt f (f' t) t) (hc : Continuous F)
    (h₀ : ∀ t, f t ^ 2 ≤ F t) (h₁ : ∀ t, f' t ^ 2 ≤ F t) :
    ENNReal.ofReal (f 0 ^ 2) ≤ ENNReal.ofReal 3 * ∫⁻ t, ENNReal.ofReal (F t) := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  let g := fun t => (t - 1) * f t ^ 2
  let g' := fun t => f t ^ 2 + (t - 1) * (2 * f t * f' t)
  have hg (t : ℝ) : HasDerivAt g (g' t) t := by
    simpa [g, g'] using! ((hasDerivAt_id' t).sub_const 1).mul ((hd t).fun_pow 2)
  have hi : IntegrableOn (fun t => 3 * F t) (Icc 0 1) := by
    exact (continuous_const.mul hc).integrableOn_Icc
  have h : g 1 - g 0 ≤ ∫ t in (0 : ℝ)..1, 3 * F t := by
    refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le zero_le_one
      (show Continuous g by unfold g; fun_prop).continuousOn
      (fun t _ => (hg t).hasDerivWithinAt) hi ?_
    intro t ht
    have ht' : (t - 1) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    dsimp [g']
    nlinarith only [h₀ t, h₁ t, sq_nonneg (f t - (t - 1) * f' t),
      mul_le_mul_of_nonneg_right ht' (sq_nonneg (f' t))]
  simp only [g, sub_self, zero_mul, zero_sub, neg_mul, one_mul, neg_neg,
    intervalIntegral.integral_of_le zero_le_one] at h
  apply (ENNReal.ofReal_le_ofReal h).trans
  rw [ofReal_integral_eq_lintegral_ofReal (hi.mono_set Ioc_subset_Icc_self)
    (ae_of_all _ fun t => mul_nonneg (by norm_num) ((sq_nonneg _).trans (h₀ t)))]
  simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
  rw [lintegral_const_mul _ hc.measurable.ennreal_ofReal]
  exact mul_le_mul_right (lintegral_mono' Measure.restrict_le_self le_rfl) _

private theorem coordinates_preserving :
    MeasurePreserving (fun x : Vel => (x 0, x 1, x 2)) volume volume := by
  have h₁ := PiLp.volume_preserving_ofLp (Fin 3)
  have h₂ := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h₃ := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (volume_preserving_finTwoArrow ℝ)
  exact h₃.comp (h₂.comp h₁)

private theorem coordinate_sum (x : Vel) :
    x 0 • axis 0 + x 1 • axis 1 + x 2 • axis 2 = x := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [axis, EuclideanSpace.single]

/-- Successive Lebesgue integrations in the three axial coordinates
give precisely the spatial integral, independently of the base point. -/
theorem three_axes {F : Vel → ℝ≥0∞} (hF : Measurable F) (x : Vel) :
    (∫⁻ t : ℝ, ∫⁻ u : ℝ, ∫⁻ w : ℝ, F (x + t • axis 0 + u • axis 1 + w • axis 2)) =
    ∫⁻ y, F y := by
  let G := fun p : ℝ × ℝ × ℝ => F (x + p.1 • axis 0 + p.2.1 • axis 1 + p.2.2 • axis 2)
  have hG : Measurable G := hF.comp (by fun_prop)
  calc
    _ = ∫⁻ p : ℝ × ℝ × ℝ, G p := by
      rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), lintegral_prod _ hG.aemeasurable]
      refine lintegral_congr fun t => ?_
      exact (lintegral_prod (μ := volume) (ν := volume) (fun p : ℝ × ℝ => G (t, p))
        (hG.comp (by fun_prop)).aemeasurable).symm
    _ = ∫⁻ y : Vel, G (y 0, y 1, y 2) := (coordinates_preserving.lintegral_comp hG).symm
    _ = ∫⁻ y, F (x + y) := by
      refine lintegral_congr fun y => ?_
      dsimp [G]
      rw [add_assoc x, add_assoc x, coordinate_sum]
    _ = ∫⁻ y, F y := (measurePreserving_add_left volume x).lintegral_comp hF

end BoltzmannBlowup.Fluid.Energy
