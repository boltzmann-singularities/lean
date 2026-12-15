module

public import BoltzmannBlowup.Fluid.Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Linear operations and estimates in X

We use the sum norm in `eq:profile` and `eq:match`. All estimates on
real-valued norms include finiteness hypotheses for the inputs.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

variable {u v w : Vel → Vel}

/-- Differentiability of every smooth representative. -/
theorem MemX.differentiable (hu : MemX u) : Differentiable ℝ u :=
  hu.1.differentiable (by simp)

/-- Spatial derivative of a sum. -/
theorem spatialDerivative_add (i : Fin 3) (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
    spatialDerivative i (u + v) = spatialDerivative i u + spatialDerivative i v := by
  funext x
  rw [spatialDerivative, fderiv_add (hu x) (hv x)]
  rfl

/-- Spatial derivative of the negative field. -/
theorem spatialDerivative_neg (i : Fin 3) (u : Vel → Vel) :
    spatialDerivative i (-u) = -spatialDerivative i u := by
  funext x
  rw [spatialDerivative, fderiv_neg]
  rfl

/-- Spatial derivative of a difference. -/
theorem spatialDerivative_sub (i : Fin 3) (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
    spatialDerivative i (u - v) = spatialDerivative i u - spatialDerivative i v := by
  rw [sub_eq_add_neg, spatialDerivative_add i hu hv.neg, spatialDerivative_neg, sub_eq_add_neg]

/-- Multiplication by a real scalar commutes with taking the spatial derivative. -/
theorem spatialDerivative_smul (i : Fin 3) (a : ℝ) (hu : Differentiable ℝ u) :
    spatialDerivative i (a • u) = a • spatialDerivative i u := by
  funext x
  rw [spatialDerivative, fderiv_const_smul (hu x)]
  rfl

/-- The zero field lies in X. -/
theorem memX_zero : MemX 0 := by
  refine ⟨contDiff_const, MemLp.zero, fun i => ?_⟩
  rw [show spatialDerivative i 0 = 0 by funext x; simp [spatialDerivative]]
  exact MemLp.zero

/-- Addition preserves X. -/
theorem MemX.add (hu : MemX u) (hv : MemX v) : MemX (u + v) := by
  refine ⟨hu.1.add hv.1, hu.2.1.add hv.2.1, fun i => ?_⟩
  rw [spatialDerivative_add i hu.differentiable hv.differentiable]
  exact (hu.2.2 i).add (hv.2.2 i)

/-- Negation preserves X. -/
theorem MemX.neg (hu : MemX u) : MemX (-u) := by
  refine ⟨hu.1.neg, hu.2.1.neg, fun i => ?_⟩
  rw [spatialDerivative_neg]
  exact (hu.2.2 i).neg

/-- Subtraction preserves X. -/
theorem MemX.sub (hu : MemX u) (hv : MemX v) : MemX (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg

/-- Multiplication by constants preserves X. -/
theorem MemX.smul (hu : MemX u) (a : ℝ) : MemX (a • u) := by
  refine ⟨contDiff_const.smul hu.1, hu.2.1.const_smul a, fun i => ?_⟩
  rw [spatialDerivative_smul i a hu.differentiable]
  exact (hu.2.2 i).const_smul a

/-- Nonnegativity of the gradient seminorm. -/
theorem gradNorm_nonneg (u : Vel → Vel) : 0 ≤ gradNorm u :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

/-- Nonnegativity of the sum norm. -/
theorem xNorm_nonneg (u : Vel → Vel) : 0 ≤ xNorm u :=
  add_nonneg ENNReal.toReal_nonneg (gradNorm_nonneg _)

/-- The gradient seminorm is bounded by the X norm. -/
theorem gradNorm_le_xNorm (u : Vel → Vel) : gradNorm u ≤ xNorm u :=
  le_add_of_nonneg_left ENNReal.toReal_nonneg

/-- Triangle inequality for the real value of a finite Lᵖ norm. -/
theorem real_eLpNorm_add_le {p : ℝ≥0∞} (hp : 1 ≤ p) {E : Type*}
    [NormedAddCommGroup E] {f g : Vel → E} (hf : MemLp f p volume) (hg : MemLp g p volume) :
    (eLpNorm (f + g) p volume).toReal ≤
      (eLpNorm f p volume).toReal + (eLpNorm g p volume).toReal := by
  rw [← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩) (eLpNorm_add_le hp)

/-- The gradient seminorm is subadditive. -/
theorem gradNorm_add_le (hu : MemX u) (hv : MemX v) :
    gradNorm (u + v) ≤ gradNorm u + gradNorm v := by
  unfold gradNorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [spatialDerivative_add i hu.differentiable hv.differentiable]
  exact real_eLpNorm_add_le (by norm_num) (hu.2.2 i) (hv.2.2 i)

/-- Triangle inequality in X. -/
theorem xNorm_add_le (hu : MemX u) (hv : MemX v) :
    xNorm (u + v) ≤ xNorm u + xNorm v := by
  have h := add_le_add (real_eLpNorm_add_le (by norm_num) hu.2.1 hv.2.1)
    (gradNorm_add_le hu hv)
  rw [add_add_add_comm] at h
  exact h

/-- Distance form of the triangle inequality in X. -/
theorem xNorm_triangle (hu : MemX u) (hv : MemX v) (hw : MemX w) :
    xNorm (u - w) ≤ xNorm (u - v) + xNorm (v - w) := by
  simpa only [sub_add_sub_cancel] using xNorm_add_le (hu.sub hv) (hv.sub hw)

/-- The norm is even. -/
theorem xNorm_neg (u : Vel → Vel) : xNorm (-u) = xNorm u := by
  simp only [xNorm, spatialDerivative_neg, eLpNorm_neg]

/-- Symmetry of distance. -/
theorem xNorm_sub_comm (u v : Vel → Vel) : xNorm (u - v) = xNorm (v - u) := by
  rw [← xNorm_neg, neg_sub]

/-- Estimate for the difference of two fields in X. -/
theorem xNorm_sub_le (hu : MemX u) (hv : MemX v) :
    xNorm (u - v) ≤ xNorm u + xNorm v := by
  simpa only [← sub_eq_add_neg, xNorm_neg] using xNorm_add_le hu hv.neg

/-- Homogeneity of the X norm. -/
theorem xNorm_smul (c : ℝ) (hu : MemX u) : xNorm (c • u) = |c| * xNorm u := by
  simp only [xNorm, spatialDerivative_smul _ c hu.differentiable, eLpNorm_const_smul,
    ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs, mul_add, Finset.mul_sum]

/-- The zero field has zero norm. -/
theorem xNorm_zero : xNorm 0 = 0 := by
  simpa using xNorm_smul 0 memX_zero

/-- The gradient seminorm is Lipschitz with respect to the full norm. -/
theorem gradNorm_sub_bound (hu : MemX u) (hv : MemX v) :
    |gradNorm u - gradNorm v| ≤ xNorm (u - v) := by
  have h₁ := gradNorm_add_le (hu.sub hv) hv
  have h₂ := gradNorm_add_le (hv.sub hu) hu
  rw [sub_add_cancel] at h₁ h₂
  rw [abs_sub_le_iff]
  exact ⟨(sub_le_iff_le_add.mpr h₁).trans (gradNorm_le_xNorm _),
    (sub_le_iff_le_add.mpr h₂).trans ((gradNorm_le_xNorm _).trans_eq (xNorm_sub_comm _ _))⟩

/-- The norm is Lipschitz for the distance on the smooth representatives. -/
theorem xNorm_sub_bound {v w : Vel → Vel} (hv : MemX v) (hw : MemX w) :
    |xNorm v - xNorm w| ≤ xNorm (v - w) := by
  rw [abs_sub_le_iff]
  constructor
  · simpa only [sub_add_cancel] using sub_le_iff_le_add.mpr (xNorm_add_le (hv.sub hw) hw)
  · rw [xNorm_sub_comm]
    simpa only [sub_add_cancel] using sub_le_iff_le_add.mpr (xNorm_add_le (hw.sub hv) hv)

end BoltzmannBlowup.Fluid
