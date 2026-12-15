module

public import BoltzmannBlowup.Fluid.Space
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# An explicit compactly supported solenoidal field

To make the unconditional application in Remark 2 and `eq:profile`
nonvacuous, we multiply an infinitesimal rotation in the first two
coordinates by a smooth function of the squared distance from the
origin. The radial and angular contributions to the divergence vanish
separately.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Example

/-- Cutoff applied to the squared radius. -/
def radial : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩

/-- Generator of rotations in the first coordinate plane. -/
def spin : Vel →L[ℝ] Vel :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight (axis 1) -
    (EuclideanSpace.proj (1 : Fin 3)).smulRight (axis 0)

/-- The two tangential components of the rotation field. -/
theorem spin_eq (x : Vel) : spin x = x 0 • axis 1 - x 1 • axis 0 := rfl

/-- A smooth, compactly supported swirl. -/
def swirl (x : Vel) : Vel := radial (‖x‖^2) • spin x

/-- The radial argument is globally smooth, including at the origin. -/
theorem swirl_smooth : ContDiff ℝ ∞ swirl := by
  have hr : ContDiff ℝ ∞ (fun x : Vel => radial (‖x‖^2)) :=
    radial.contDiff.comp (contDiff_id.norm_sq ℝ)
  exact hr.smul spin.contDiff

/-- The support is contained in the closed ball of radius two. -/
theorem swirl_compact : HasCompactSupport swirl := by
  refine HasCompactSupport.intro (isCompact_closedBall (0:Vel) 2) ?_
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right,not_le] at hx
  have h : radial (‖x‖^2) = 0 := by
    apply radial.zero_of_le_dist
    rw [dist_zero_right,Real.norm_of_nonneg (sq_nonneg _)]
    change 2 ≤ ‖x‖^2
    nlinarith
  rw [swirl,h,zero_smul]

private theorem coord_axis (i j : Fin 3) : axis i j = if j = i then 1 else 0 := by
  simp [axis,EuclideanSpace.single,PiLp.single_apply,eq_comm]

private theorem spin_diagonal (i : Fin 3) : spin (axis i) i = 0 := by
  fin_cases i <;> norm_num [spin_eq,PiLp.sub_apply,PiLp.smul_apply,coord_axis]

private theorem spin_orthogonal (x : Vel) : ∑ i, x i * spin x i = 0 := by
  norm_num [Fin.sum_univ_succ,spin_eq,PiLp.sub_apply,PiLp.smul_apply,coord_axis]
  ring!

private theorem axis_inner (x : Vel) (i : Fin 3) : ⟪x,axis i⟫ = x i := by
  simp [axis,EuclideanSpace.inner_single_right]

private theorem swirl_diagonal (x : Vel) (i : Fin 3) :
    spatialDerivative i swirl x i = (2 * deriv (radial : ℝ → ℝ) (‖x‖^2)) * (x i * spin x i) := by
  have hr : ContDiff ℝ ∞ (radial : ℝ → ℝ) := radial.contDiff
  have h := (hr.differentiable (by simp) (‖x‖^2)).hasDerivAt.comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have he : swirl = ((radial : ℝ → ℝ) ∘ (fun y : Vel => ‖y‖^2)) • (spin : Vel → Vel) := rfl
  rw [spatialDerivative,he,(h.smul (spin.hasFDerivAt)).fderiv]
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,PiLp.add_apply,PiLp.smul_apply,spin_diagonal,
    smul_eq_mul,mul_zero,zero_add,innerSL_apply_apply,axis_inner]
  ring

/-- Incompressibility follows from tangency to spheres and zero trace. -/
theorem swirl_div : solenoidal swirl := by
  intro x
  simp only [swirl_diagonal,← Finset.mul_sum,spin_orthogonal,mul_zero]

/-- The field coincides with the rotation generator at the first basis vector. -/
theorem swirl_axis : swirl (axis 0) = axis 1 := by
  have h : radial 1 = 1 := radial.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_one]
    exact le_rfl)
  have ha : ‖axis 0‖ = 1 := by simp [axis]
  rw [swirl,ha,one_pow,h,one_smul,spin_eq,coord_axis,coord_axis]
  norm_num

/-- In particular this is a nonzero field. -/
theorem swirl_ne : swirl ≠ 0 := by
  intro h
  have hu := congrArg norm (h ▸ swirl_axis : (0 : Vel → Vel) (axis 0) = axis 1)
  simp [axis] at hu

end BoltzmannBlowup.Fluid.Example
