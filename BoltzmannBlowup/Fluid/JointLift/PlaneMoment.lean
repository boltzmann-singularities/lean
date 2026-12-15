module

public import BoltzmannBlowup.Fluid.JointLift.Flux

/-!
# Zeroth and first moments on a single plane

Section §3, `eq:lift`. Testing the compact velocity divergence
against a constant gives zero. Testing against a coordinate gives
the plane integral of the corresponding component, with one extra K
from differentiating the scaled velocity.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap Metric
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Fluid.JointLift

open Lift

namespace Plane.Trace

variable {k : Vel} {K : ℝ} (f : Trace k K)

private theorem flux_int (hK : 0 < K) (hk : k ≠ 0) (i : Fin 3) :
    Integrable (f.flux i) :=
  (f.flux_smooth i).continuous.integrable_of_hasCompactSupport (f.flux_compact hK hk i)

private theorem test_int (hK : 0 < K) (hk : k ≠ 0) {φ : Vel → ℂ}
    (hφ : Continuous φ) (i : Fin 3) :
    Integrable (fun z => φ z * fderiv ℝ (f.flux i) z (axis i)) :=
  (hφ.mul (((f.flux_smooth i).fderiv_right (m := ∞) (by simp)).continuous.clm_apply
    continuous_const)).integrable_of_hasCompactSupport
      ((((f.flux_compact hK hk i).fderiv ℝ).comp_left
        (g := fun D : Vel →L[ℝ] ℂ => D (axis i)) rfl).mul_left)

private theorem test_flux (hK : 0 < K) (hk : k ≠ 0) {φ : Vel → ℂ}
    (hφ : Differentiable ℝ φ) {d : Fin 3 → ℂ}
    (hd : ∀ z i, fderiv ℝ φ z (axis i) = d i) (i : Fin 3) :
    (∫ z, φ z * fderiv ℝ (f.flux i) z (axis i)) =
      -(d i * ((K^2 / ‖k‖) • ∫ ξ, f.val i ξ)) := by
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := φ) (g := f.flux i) (v := axis i)
    (by simp_rw [hd]; exact (f.flux_int hK hk i).const_mul _)
    (f.test_int hK hk hφ.continuous i)
    ((hφ.continuous.mul (f.flux_smooth i).continuous).integrable_of_hasCompactSupport
      (f.flux_compact hK hk i).mul_left) (fun z _ => hφ z)
    (fun z _ => (f.flux_smooth i).differentiable (by simp) z)
  simp_rw [hd,integral_const_mul] at he
  rw [he,← scaled_integral hk hK]
  rfl

/-- Velocity integration of one frequency mode against any affine observable. -/
theorem test (hK : 0 < K) (hk : k ≠ 0) {φ : Vel → ℂ}
    (hφ : Differentiable ℝ φ) {d : Fin 3 → ℂ}
    (hd : ∀ z i, fderiv ℝ φ z (axis i) = d i) :
    (∫ z, f.density z * φ z) = K • ∑ i, d i * ((K^2 / ‖k‖) • ∫ ξ, f.val i ξ) := by
  have he (z : Vel) :
      f.density z * φ z = -(K • ∑ i, φ z * fderiv ℝ (f.flux i) z (axis i)) := by
    rw [← Finset.mul_sum,f.divergence hk,mul_neg,mul_smul_comm,smul_neg,
      smul_inv_smul₀ hK.ne',neg_neg,mul_comm]
  simp_rw [he]
  rw [integral_neg,integral_smul,integral_finsetSum _
    (fun i _ => f.test_int hK hk hφ.continuous i)]
  simp_rw [f.test_flux hK hk hφ hd,Finset.sum_neg_distrib,smul_neg,neg_neg]

/-- Cancellation of the zeroth moment for one nonzero frequency. -/
theorem mass (hK : 0 < K) (hk : k ≠ 0) : (∫ z, f.density z) = 0 := by
  simpa using f.test hK hk (φ := fun _ => 1) (differentiable_const 1) (d := fun _ => 0)
    (fun _ _ => by simp)

/-- The current of a single frequency, before multiplication by K⁻³. -/
theorem current (hK : 0 < K) (hk : k ≠ 0) (j : Fin 3) :
    (∫ z, f.density z * (z j : ℂ)) = K • ((K^2 / ‖k‖) • ∫ ξ, f.val j ξ) := by
  let L := Complex.ofRealCLM.comp (EuclideanSpace.proj j : Vel →L[ℝ] ℝ)
  have hd (z : Vel) (i : Fin 3) :
      fderiv ℝ L z (axis i) = if j = i then 1 else 0 := by
    rw [L.hasFDerivAt.fderiv]
    simp [L,axis,apply_ite Complex.ofReal]
  simpa [L] using f.test hK hk L.differentiable hd

end Plane.Trace

end BoltzmannBlowup.Fluid.JointLift
