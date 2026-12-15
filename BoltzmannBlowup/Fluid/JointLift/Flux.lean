module

public import BoltzmannBlowup.Fluid.JointLift.Symbol

/-!
# A compact flux on every velocity plane

For §3, `eq:lift`, write the transverse integrand as the divergence
of a compactly supported velocity flux. The derivative of the
frequency-dependent data cancels because their contraction with k
is identically zero.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap Metric
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Fluid.JointLift

open Lift

namespace Plane

/-- A transverse triple on a fixed frequency line. -/
structure Trace (k : Vel) (K : ℝ) where
  /-- The three functions of the time frequency. -/
  val : Fin 3 → ℝ → ℂ
  /-- Smoothness along the line. -/
  smooth : ∀ i, ContDiff ℝ ∞ (val i)
  /-- A uniform slab enclosing the support. -/
  central : ∀ i ξ, val i ξ ≠ 0 → |ξ| ≤ K * ‖k‖
  /-- Pointwise transversality, preserved by the oscillatory factors. -/
  transverse : ∀ ξ, ∑ i, (k i : ℂ) * val i ξ = 0

namespace Trace

variable {k : Vel} {K : ℝ} (f : Trace k K)

/-- The differentiated trace is again transverse. -/
theorem axial_cancel (ξ : ℝ) : ∑ i, k i • deriv (f.val i) ξ = 0 := by
  have he : (fun x : ℝ => ∑ i, (k i : ℂ) * f.val i x) = fun _ => 0 := funext f.transverse
  have hd (i : Fin 3) := ((f.smooth i).differentiable (by simp) ξ).hasDerivAt.const_mul
    (k i : ℂ)
  have h := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hd i).deriv
  rw [he,deriv_const] at h
  simpa only [Complex.real_smul] using h.symm

/-- The projected transverse expression in the spatial Fourier transform. -/
def density (z : Vel) := ∑ i, factor (normal k) (K⁻¹ • z) i • f.val i ⟪k,z⟫

/-- The compact velocity primitive for one component of the trace. -/
def flux (i : Fin 3) (z : Vel) :=
  primitive (normal k) (K⁻¹ • z) • f.val i ⟪k,z⟫

/-- Smoothness of the velocity primitive. -/
theorem flux_smooth (i : Fin 3) : ContDiff ℝ ∞ (f.flux i) := by
  have h₁ : ContDiff ℝ ∞ (fun z : Vel => primitive (normal k) (K⁻¹ • z)) :=
    (primitive_smooth (normal k)).comp (show ContDiff ℝ ∞ (fun z : Vel => K⁻¹ • z) by fun_prop)
  have h₂ : ContDiff ℝ ∞ (fun z : Vel => f.val i ⟪k,z⟫) :=
    (f.smooth i).comp (innerSL ℝ k).contDiff
  exact h₁.smul h₂

/-- The axial frequency slab bounds the normal component of z/K. -/
theorem axial_bound (hK : 0 < K) (hk : k ≠ 0) {i : Fin 3} {z : Vel}
    (hf : f.val i ⟪k,z⟫ ≠ 0) : |⟪normal k,K⁻¹ • z⟫| ≤ 1 := by
  have hp := norm_pos_iff.mpr hk
  rw [normal,real_inner_smul_left,real_inner_smul_right,abs_mul,abs_mul,
    abs_of_pos (inv_pos.mpr hp),abs_of_pos (inv_pos.mpr hK)]
  field_simp
  simpa [mul_comm] using f.central i _ hf

/-- The transverse and axial restrictions together give compact support
in the full velocity variable. -/
theorem flux_compact (hK : 0 < K) (hk : k ≠ 0) (i : Fin 3) :
    HasCompactSupport (f.flux i) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Vel) (3*K))
  intro z hz
  have hf : f.val i ⟪k,z⟫ ≠ 0 := fun h => hz (by simp [flux,h])
  have hp : primitive (normal k) (K⁻¹ • z) ≠ 0 := fun h => hz (by simp [flux,h])
  have h := f.axial_bound hK hk hf
  have ha : ⟪normal k,K⁻¹ • z⟫^2 ≤ 1 := by
    nlinarith [sq_abs ⟪normal k,K⁻¹ • z⟫,abs_nonneg ⟪normal k,K⁻¹ • z⟫]
  have hr : ‖K⁻¹ • z‖ ≤ 3 := by
    nlinarith [radius (normal_unit hk) (K⁻¹ • z),(window_region hp).2]
  rw [mem_closedBall,dist_zero_right]
  rwa [norm_smul_of_nonneg (inv_nonneg.mpr hK.le),← div_eq_inv_mul,div_le_iff₀ hK] at hr

/-- Derivative of the component primitive with the two product-rule terms. -/
theorem flux_deriv (hk : k ≠ 0) (i : Fin 3) (z : Vel) :
    fderiv ℝ (f.flux i) z (axis i) =
      primitive (normal k) (K⁻¹ • z) • (k i • deriv (f.val i) ⟪k,z⟫) -
      K⁻¹ • (factor (normal k) (K⁻¹ • z) i • f.val i ⟪k,z⟫) := by
  have hd := (((primitive_smooth (normal k)).differentiable
    (by simp)) (K⁻¹ • z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul K⁻¹)
  have hg := ((f.smooth i).differentiable (by simp) ⟪k,z⟫).hasDerivAt.hasFDerivAt.comp z
    (innerSL ℝ k).hasFDerivAt
  have he := (hd.smul hg).fderiv
  change fderiv ℝ (f.flux i) z = _ at he
  rw [he]
  simp only [smul_apply,add_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.id_apply,Function.comp_apply,innerSL_apply_apply,
    map_smul,primitive_deriv (normal_unit hk)]
  simp [factor,axis,EuclideanSpace.inner_single_right,sub_eq_add_neg,neg_mul,real_inner_smul_right]
  ring

/-- Transversality leaves only the derivative of the plane primitive. -/
theorem divergence (hk : k ≠ 0) (z : Vel) :
    (∑ i, fderiv ℝ (f.flux i) z (axis i)) = -(K⁻¹ • f.density z) := by
  simp only [f.flux_deriv hk,Finset.sum_sub_distrib,← Finset.smul_sum,f.axial_cancel,
    smul_zero,zero_sub,density]

end Trace
end Plane

end BoltzmannBlowup.Fluid.JointLift
