module

public import BoltzmannBlowup.Fluid.Space.Compact
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-!
# Sobolev inequality in the space of profiles

In `eq:net` and `eq:free` it suffices to estimate the homogeneous
first derivative norm. We pass the three-dimensional Sobolev inequality
from compactly supported smooth functions to the space X.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff NNReal

namespace BoltzmannBlowup.Fluid

/-- Expansion in the standard basis of ℝ³. -/
theorem sum_axis (x : Vel) : ∑ i, x i • axis i = x := by
  simpa only [EuclideanSpace.basisFun_apply, axis, EuclideanSpace.basisFun_repr]
    using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x

/-- Bound the operator norm by the sum of the three column norms. -/
theorem norm_le_sum_axis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Vel →L[ℝ] E) : ‖A‖ ≤ ∑ i, ‖A (axis i)‖ := by
  apply A.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro x
  calc
    _ = ‖∑ i, x i • A (axis i)‖ := by
      have h := congrArg A (sum_axis x)
      rw [map_sum] at h
      simp only [map_smul] at h
      rw [h]
    _ ≤ ∑ i, ‖x i • A (axis i)‖ := norm_sum_le _ _
    _ ≤ _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) (norm_nonneg _)

/-- L² control of the full spatial derivative by the gradient seminorm. -/
theorem eLpNorm_fderiv_le {u : Vel → Vel} (hu : MemX u) :
    eLpNorm (fderiv ℝ u) 2 volume ≤
      ∑ i, eLpNorm (spatialDerivative i u) 2 volume := by
  let g := fun (i : Fin 3) (x : Vel) => ‖spatialDerivative i u x‖
  have hb : eLpNorm (fderiv ℝ u) 2 volume ≤ eLpNorm (∑ i, g i) 2 volume := by
    refine eLpNorm_mono (hu.1.continuous_fderiv (by simp)).aestronglyMeasurable fun x => ?_
    rw [Finset.sum_apply, Real.norm_eq_abs]
    exact (norm_le_sum_axis (fderiv ℝ u x)).trans (le_abs_self _)
  refine (hb.trans (eLpNorm_sum_le (by norm_num))).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun i _ => eLpNorm_norm _ (hu.2.2 i).aestronglyMeasurable

/-- Real-valued version of the bound needed for the Sobolev inequality. -/
theorem fderiv_norm_le_gradNorm {u : Vel → Vel} (hu : MemX u) :
    (eLpNorm (fderiv ℝ u) 2 volume).toReal ≤ gradNorm u := by
  have hf (i : Fin 3) (_ : i ∈ Finset.univ) :=
    (hu.2.2 i).eLpNorm_ne_top
  unfold gradNorm
  rw [← ENNReal.toReal_sum hf]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hf) (eLpNorm_fderiv_le hu)

/-- The Sobolev estimate for compactly supported smooth fields. -/
theorem sobolev_compact_X : ∃ C > (0 : ℝ), ∀ u : Vel → Vel,
    MemX u → HasCompactSupport u → xNorm u ≤ C * gradNorm u := by
  let c := SNormLESNormFDerivOfEqConst Vel (volume : Measure Vel) 2
  refine ⟨(c : ℝ) + 1, by positivity, fun u hu hc => ?_⟩
  have hs : eLpNorm u 6 volume ≤ (c : ℝ≥0∞) * eLpNorm (fderiv ℝ u) 2 volume := by
    have h := eLpNorm_le_eLpNorm_fderiv_of_eq volume (hu.1.of_le (by simp)) hc
      (p := (2 : ℝ≥0)) (p' := (6 : ℝ≥0)) (by norm_num)
      (by simp [Vel]) (by norm_num [Vel])
    norm_num at h
    exact h
  have hfin : eLpNorm (fderiv ℝ u) 2 volume ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.sum_ne_top.mpr (fun i _ => (hu.2.2 i).eLpNorm_ne_top)) (eLpNorm_fderiv_le hu)
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) hs
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at h
  rw [add_mul, one_mul]
  exact add_le_add_left
    (h.trans (mul_le_mul_of_nonneg_left (fderiv_norm_le_gradNorm hu) c.coe_nonneg)) _

/-- The Sobolev inequality for every smooth representative of X. -/
theorem sobolev_X : ∃ C > (0 : ℝ), ∀ u : Vel → Vel, MemX u →
    xNorm u ≤ C * ∑ i, (eLpNorm (spatialDerivative i u) 2 volume).toReal := by
  obtain ⟨C,hC,hb⟩ := sobolev_compact_X
  refine ⟨C,hC,fun u hu => ?_⟩
  change xNorm u ≤ C * gradNorm u
  by_contra! h
  let δ := (xNorm u - C * gradNorm u) / (2 * (C + 1))
  have hδ : 0 < δ := div_pos (sub_pos.mpr h) (by positivity)
  obtain ⟨g,hg,hgc,he⟩ := exists_compact_X u hu δ hδ
  have hx := (abs_le.mp ((xNorm_sub_bound hg hu).trans he)).1
  have hd := (abs_le.mp ((gradNorm_sub_bound hg hu).trans he)).2
  have hδ' : δ * (2 * (C+1)) = xNorm u - C * gradNorm u :=
    div_mul_cancel₀ _ (by positivity)
  nlinarith only [hx, hb g hg hgc, hδ', hδ, mul_pos hC hδ,
    mul_le_mul_of_nonneg_left hd hC.le]

end BoltzmannBlowup.Fluid
