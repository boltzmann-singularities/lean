module

public import BoltzmannBlowup.Fluid.FocusTrace.Endpoint
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Continuous transport derivatives through the bounded-density focus

For the positive choice of d in `th:main` the absolute first moment
is infinite at the focus, while the signed collision operator remains
jointly continuous. Consequently every free characteristic carries a
continuously differentiable restriction of the solution, even at T.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannBlowup.Fluid.FocusTrace

open Mild Gain

variable {ε T U B c δ a : ℝ} {G : ℝ → Gas} {F H : Gas}

/-- No exceptional time is needed in the transport equation. -/
structure Through (ε U : ℝ) (F : Gas) : Prop where
  /-- Joint continuity of the true signed source on the closed slab. -/
  source : Joint (Icc 0 U) (signed ε F)
  /-- The characteristic derivative agrees with the source throughout. -/
  derivative : ∀ t ∈ Icc 0 U, ∀ y v,
    HasDerivWithinAt (fun s => F s (freeX ε s y v) v)
      ((ε ^ 2)⁻¹ * Q (F t (freeX ε t y v)) (F t (freeX ε t y v)) v) (Icc 0 U) t

/-- All free lines are continuously differentiable through the trace. -/
theorem Through.line (h : Through ε U F) (hU : 0 < U) (y v : Vel) :
    ContDiffOn ℝ 1 (fun s => F s (freeX ε s y v) v) (Icc 0 U) := by
  have hu := uniqueDiffOn_Icc hU
  rw [contDiffOn_one_iff_derivWithin hu]
  exact ⟨fun t ht => (h.derivative t ht y v).differentiableWithinAt,
    (h.source.line ε y v).congr fun t ht => (h.derivative t ht y v).derivWithin (hu t ht)⟩

/-- In particular there is a classical partial time derivative at zero
velocity, including at each interior point of the focusing slice. -/
theorem Through.zero (h : Through ε U F) {t : ℝ} (ht : t ∈ Ioo 0 U) (x : Vel) :
    HasDerivAt (fun s => F s x 0) ((ε ^ 2)⁻¹ * Q (F t x) (F t x) 0) t := by
  simpa only [freeX,smul_zero,add_zero] using
    (h.derivative t (Ioo_subset_Icc_self ht) x 0).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- The improved estimate on A in `eq:control` supplies a common
integrable polynomial decay rate for the full solution. -/
theorem polynomial_bound (hG : Regular.RegularFamily ε U G) (ha : a ∈ Regular.parameters ε)
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hF : Perturbation ε T U B c δ true (G a) H F) :
    ∃ D > (0:ℝ), ∀ t ∈ Icc 0 U, ∀ x v, |F t x v| ≤ D * bracket v ^ (-(3+1/512:ℝ)) := by
  obtain ⟨A,hA,hh⟩ := hG.velocity 0 8
  refine ⟨δ*(2*B)+A+1,by positivity,fun t ht x v => ?_⟩
  have hg := hh a ha t ht (x,v)
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at hg
  have h₁ : |G a t x v| ≤ A * bracket v ^ (-(8:ℝ)) := power_eight hg
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left
    (decay_mono (by norm_num : (3:ℝ)+1/512 ≤ 8) v) hA)
  have h₃ := bounded_difference hB hδ hF ht x v
  unfold differenceTail at h₃
  rw [abs_of_pos (hF.positive _ ht _ _)]
  linarith only [(abs_le.mp h₂).2,(abs_le.mp h₃).2,
    Real.rpow_nonneg (bracket_pos v).le (-(3+1/512:ℝ))]

/-- Every bounded-density perturbation has a continuous signed source and
a derivative along every characteristic throughout the solution slab. -/
theorem through (hG : Regular.RegularFamily ε U G) (ha : a ∈ Regular.parameters ε)
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hF : Perturbation ε T U B c δ true (G a) H F) :
    Through ε U F := by
  obtain ⟨D,hD,hb⟩ := polynomial_bound hG ha hB hδ hF
  have htime : regularTimes (-1) U = Icc 0 U := by
    ext s
    exact ⟨fun hs => hs.1,fun hs => ⟨hs,by linarith only [hs.1]⟩⟩
  have ht : LocalTail (-1) U (3+1/512) F := by
    intro p _
    refine ⟨D,hD,?_⟩
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact hb q.1 hq.1.1 q.2.1
  have hj := hF.toSolution.weighted.joint
  have hg := ht.gain ht (by norm_num) hj hj
  have hm := ht.density (by norm_num) hj
  rw [htime] at hg hm
  have hs : Joint (Icc 0 U) (signed ε F) := by
    rw [signed_eq]
    exact ContinuousOn.const_mul (ContinuousOn.sub hg (ContinuousOn.mul hj hm)) _
  refine ⟨hs,fun t ht y v => ?_⟩
  have hc := hs.line ε y v
  rw [← htime] at hc
  have hd := primitive_deriv hc (hF.integrable y v) (show t ∈ regularTimes (-1) U by rwa [htime])
  exact (hd.const_add (F 0 y v)).congr (fun s hs => hF.mild s hs y v) (hF.mild t ht y v)

end BoltzmannBlowup.Fluid.FocusTrace
