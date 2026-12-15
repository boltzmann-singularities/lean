module

public import BoltzmannBlowup.Fluid.JointLift.PartialDecay
public import BoltzmannBlowup.Fluid.JointLift.Decay

/-!
# Partial inversion and the free transport restriction

The profile in §3, `eq:lift`, depends on the velocity. Restricting
the symbol to the moving plane after partial inversion gives the
oscillatory integral for the lift. Compact support justifies Fubini
with every continuous velocity observable.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap Metric
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Fluid.JointLift

open Lift

namespace Partial.Symbol

variable (a : Symbol ℂ)

/-- The joint frequency support remains compact on every velocity slice. -/
theorem slice_compact (w : Vel) : HasCompactSupport (fun p => a.val (p,w)) := by
  apply HasCompactSupport.of_support_subset_isCompact (a.compact.isCompact.image continuous_fst)
  exact fun p hp => ⟨(p,w),subset_closure hp,rfl⟩

/-- Each fixed scaled velocity gives a compact joint spectral mode. -/
def modeAt (w : Vel) : Mode :=
  (a.slice_compact w).toSchwartzMap (a.smooth.comp (contDiff_id.prodMk contDiff_const))

/-- The partial inverse is the joint inverse of its corresponding slice. -/
theorem schwartz_apply (q : Space) (w : Vel) :
    a.schwartz (q,w) = inverse (a.modeAt w) q := by
  rw [inverse_apply]
  rfl

/-- The real part of the partial inverse, grouped by time and phase. -/
def physical : Amplitude :=
  compCLMOfContinuousLinearEquiv ℝ (ContinuousLinearEquiv.prodAssoc ℝ ℝ Vel Vel).symm
    (realPart a.schwartz)

/-- Evaluation of the physical amplitude. -/
theorem physical_apply (t : ℝ) (x w : Vel) :
    a.physical (t,x,w) = (inverse (a.modeAt w) (t,x)).re :=
  congrArg Complex.re (a.schwartz_apply _ _)

/-- The velocity support of the symbol controls that of its partial inverse. -/
theorem physical_shell (h : ∀ p w, a.val (p,w) ≠ 0 → 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 3) :
    Shell a.physical := by
  rintro t ⟨x,w⟩ hn
  by_contra hc
  have he (p : Space) : a.modeAt w p = 0 := by
    by_contra he
    exact hc (h p w he)
  apply hn
  simp only [physical_apply,inverse_apply,he,mul_zero,integral_zero,Complex.zero_re]

/-- Evaluation at temporal frequency k·z and scaled velocity z/K. -/
def sample (K : ℝ) (k z : Vel) := a.val ((⟪k,z⟫,k),K⁻¹ • z)

/-- The integrand of the spatial inverse along the transported point. -/
def oscillation (K s : ℝ) (y k z : Vel) :=
  wave ⟪k,y⟫ * (wave (s * ⟪k,z⟫) * a.sample K k z)

/-- Spatial synthesis along every transported line. -/
theorem transported (K s : ℝ) (y z : Vel) :
    average a.physical K (y + s • z,z) =
      (K⁻¹)^3 * (∫ k : Vel, a.oscillation K s y k z).re := by
  let g := a.modeAt (K⁻¹ • z)
  have hc : HasCompactSupport g := a.slice_compact _
  have he := congrArg Complex.reCLM (ray_integral hc s y z)
  rw [← Complex.reCLM.integral_comp_comm (ray_integrable g s y z)] at he
  simp only [sub_smul,← add_sub_assoc] at he
  simp only [average,term,shear_apply,physical_apply]
  exact congrArg ((K⁻¹)^3 * ·) he

/-- The joint frequency-velocity formula is absolutely integrable against
any continuous velocity observable. -/
theorem oscillation_int {K : ℝ} (hK : 0 < K) (s : ℝ) (y : Vel)
    {φ : Vel → ℝ} (hφ : Continuous φ) :
    Integrable (fun p : Phase => a.oscillation K s y p.1 p.2 * (φ p.2 : ℂ))
      (volume.prod volume) := by
  have hs : Continuous (fun p : Phase => a.sample K p.1 p.2) :=
    a.smooth.continuous.comp (by fun_prop)
  have hc : Continuous (fun p : Phase => a.oscillation K s y p.1 p.2 * (φ p.2 : ℂ)) := by
    unfold oscillation
    fun_prop
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (a.compact.isCompact.image
    (show Continuous (fun p : Base => (p.1.2,K • p.2)) by fun_prop))
  rintro ⟨k,z⟩ h
  refine ⟨((⟪k,z⟫,k),K⁻¹ • z),subset_closure ?_,by simp [smul_inv_smul₀ hK.ne']⟩
  intro hz
  exact h (by simp [oscillation,sample,hz])

/-- An arbitrary scalar observable of the free transport can be taken
inside spatial Fourier synthesis. -/
theorem moment {K : ℝ} (hK : 0 < K) (s : ℝ) (y : Vel)
    {φ : Vel → ℝ} (hφ : Continuous φ) :
    (∫ z, average a.physical K (y + s • z,z) * φ z) =
      (K⁻¹)^3 * (∫ k, ∫ z, a.oscillation K s y k z * (φ z : ℂ)).re := by
  let F := fun k z => a.oscillation K s y k z * (φ z : ℂ)
  have hi : Integrable (Function.uncurry F) (volume.prod volume) :=
    a.oscillation_int hK s y hφ
  have he := congrArg Complex.reCLM (integral_integral_swap (f := F) hi)
  rw [← Complex.reCLM.integral_comp_comm (φ := fun z => ∫ k, F k z) hi.integral_prod_right] at he
  simp only [F,integral_mul_const,Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero] at he
  simp_rw [transported,mul_assoc]
  rw [integral_const_mul,he]

end Partial.Symbol

end BoltzmannBlowup.Fluid.JointLift
