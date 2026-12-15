module

public import BoltzmannBlowup.Fluid.Rough.Translation
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Mollification of weakly differentiable fields

For the approximation in Remark 2 after `th:main`, convolution
with the smooth kernel gives a classical field. The kernel itself
is an admissible test, so the derivative is the convolution of the
weak gradient. Zero divergence is preserved pointwise.

The main declarations for `eq:profile` are
`moll_deriv`, `moll_mem` and `moll_div`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Rough

variable {A : Data} {a : ℝ}

/-- Vector multiplication by a real scalar in convolution order. -/
private def mult : Vel →L[ℝ] ℝ →L[ℝ] Vel :=
  (ContinuousLinearMap.lsmul ℝ ℝ).flip

/-- Representation of a spatial average as a convolution in the order
which puts the derivative on the kernel. -/
theorem moll_right (ha : 0 < a) (f : Vel → Vel) (x : Vel) :
    moll a f x = ∫ y, scaled a (x - y) • f y := by
  rw [moll_scaled ha, ← integral_sub_left_eq_self (fun y => scaled a y • f (x-y)) volume x]
  simp only [sub_sub_cancel]

private theorem as_convolution (ha : 0 < a) (f : Vel → Vel) :
    moll a f = convolution f (scaled a) mult volume :=
  funext (moll_right ha f)

/-- Positive translation scales produce a smooth spatial field. -/
theorem moll_smooth (ha : 0 < a) (hm : FiniteX A) :
    ContDiff ℝ ∞ (moll a A.1) := by
  rw [as_convolution ha]
  exact (scaled_compact ha).contDiff_convolution_right mult
    (hm.value.locallyIntegrable (by norm_num)) (scaled_smooth a)

private theorem deriv_kernel (ha : 0 < a) (hm : FiniteX A) (x : Vel) (i : Idx) :
    spatialDerivative i (moll a A.1) x =
      ∫ y, fderiv ℝ (scaled a) (x - y) (axis i) • A.1 y := by
  have hl := hm.value.locallyIntegrable (by norm_num)
  have hd := (scaled_compact ha).hasFDerivAt_convolution_right mult hl
    ((scaled_smooth a).of_le (by simp)) x
  have hi := ((scaled_compact ha).fderiv ℝ).convolutionExists_right
    (mult.precompR Vel) hl ((scaled_smooth a).continuous_fderiv (by simp)) x
  rw [spatialDerivative, as_convolution ha, hd.fderiv, convolution_def,
    ContinuousLinearMap.integral_apply hi.integrable]
  rfl

private theorem reflected_deriv {g : Vel → ℝ} (hg : ContDiff ℝ ∞ g) (x y : Vel) (i : Idx) :
    fderiv ℝ (fun z => g (x - z)) y (axis i) = - fderiv ℝ g (x - y) (axis i) := by
  change fderiv ℝ (g ∘ fun z : Vel => x - z) y (axis i) = _
  rw [fderiv_comp y (f := fun z : Vel => x - z) (g := g)
    (hg.differentiable (by simp) (x-y)) (by fun_prop)]
  rw [fderiv_fun_sub (differentiableAt_const x) (g := fun z : Vel => z) (by fun_prop)]
  simp

/-- Convolution transfers the weak gradient into the pointwise derivative. -/
theorem moll_deriv (ha : 0 < a) (hm : FiniteX A) (hw : Weak A) (i : Idx) :
    spatialDerivative i (moll a A.1) = moll a (A.2 i) := by
  funext x
  have hs : ContDiff ℝ ∞ (fun y => scaled a (x-y)) :=
    (scaled_smooth a).comp (by fun_prop)
  have hc : HasCompactSupport (fun y => scaled a (x-y)) :=
    (scaled_compact ha).comp_homeomorph (Homeomorph.subLeft x)
  have he := (hw i _ hs hc).2.2
  simp only [reflected_deriv (scaled_smooth a), neg_smul, integral_neg, neg_neg] at he
  rw [deriv_kernel ha hm, moll_right ha]
  exact he.symm

/-- The spatial average of a finite weak pair is a smooth member of X. -/
theorem moll_mem (ha : 0 < a) (hm : FiniteX A) (hw : Weak A) : MemX (moll a A.1) := by
  refine ⟨moll_smooth ha hm, (moll_bound (by norm_num) (by norm_num) hm.value a).2.1,
    fun i => ?_⟩
  rw [moll_deriv ha hm hw]
  exact (moll_bound (by norm_num) (by norm_num) (hm.column i) a).2.1

/-- Pointwise solenoidality of the mollified field. -/
theorem moll_div (ha : 0 < a) (hm : FiniteX A) (hw : Weak A) (hd : DivFree A) :
    solenoidal (moll a A.1) := by
  intro x
  let φ := fun y => scaled a (x-y)
  have hs : ContDiff ℝ ∞ φ := (scaled_smooth a).comp (by fun_prop)
  have hc : HasCompactSupport φ := (scaled_compact ha).comp_homeomorph (Homeomorph.subLeft x)
  have hi (i : Idx) := (hw i φ hs hc).1
  have he (i : Idx) : spatialDerivative i (moll a A.1) x i = ∫ y, φ y * A.2 i y i := by
    rw [moll_deriv ha hm hw, moll_right ha]
    exact ((EuclideanSpace.proj i).integral_comp_comm (hi i)).symm
  have hj (i : Idx) (_ : i ∈ Finset.univ) : Integrable (fun y => φ y * A.2 i y i) :=
    (EuclideanSpace.proj i : Vel →L[ℝ] ℝ).integrable_comp (hi i)
  simp_rw [he]
  rw [← integral_finsetSum _ hj]
  apply integral_eq_zero_of_ae
  filter_upwards [hd] with y hy
  rw [← Finset.mul_sum, hy, mul_zero, Pi.zero_apply]

end BoltzmannBlowup.Fluid.Rough
