module

public import BoltzmannBlowup.Fluid.JointLift.Decay
public import BoltzmannBlowup.Fluid.JointLift.Spectrum
public import BoltzmannBlowup.Fluid.ExactData.Product

/-!
# Mass cancellation and recovery of the joint current

For §3, `eq:lift`, differentiation in the velocity of the radial
primitive moves to the observable by integration by parts. At each
time the divergence term vanishes. The remaining two integrals recover
the full space-time field by the joint frequency calculation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap Metric
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Fluid.JointLift

open Lift

/-- Unit-shell amplitude with the weighted joint inverse as coefficient. -/
def kernel (g : Modes) : Amplitude :=
  -∑ i, compCLMOfContinuousLinearEquiv ℝ (ContinuousLinearEquiv.prodAssoc ℝ ℝ Vel Vel).symm
    (Thermal.ExactData.separated (realPart (inverse (g i))) (cutoffDeriv i))

/-- At a fixed physical time this is exactly the spatial integration-by-parts amplitude. -/
theorem kernel_apply (g : Modes) (t : ℝ) (p : Phase) :
    kernel g (t,p) = amplitude (components g t) p := by
  rw [kernel,amplitude,neg_apply,neg_apply,sum_apply,sum_apply]
  rfl

/-- Velocity support of the joint amplitude is independent of time. -/
theorem kernel_shell (g : Modes) : Shell (kernel g) := by
  intro t p
  rw [kernel_apply]
  exact amplitude_shell _ _

variable {K : ℝ}

private theorem observable_int (H : Amplitude) (hH : Shell H)
    (hK : 0 < K) (s : ℝ) (y : Vel) {a : Vel → ℝ} (ha : Continuous a) :
    Integrable (fun p : Space =>
      H (p.1,y + (s-p.1) • p.2,K⁻¹ • p.2) * a p.2) (volume.prod volume) := by
  obtain ⟨b,hb,he⟩ := time_envelope H
  let B := closedBall (0:Vel) (3*K)
  have hi : Integrable (B.indicator (fun z => ‖a z‖)) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (ha.norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  refine (hb.mul_prod hi).mono' (by fun_prop) (.of_forall fun ⟨t,z⟩ => ?_)
  rw [norm_mul]
  by_cases hz : z ∈ B
  · rw [indicator_of_mem hz]
    exact mul_le_mul_of_nonneg_right (he t _) (norm_nonneg _)
  · have hz₀ : H (t,y + (s - t) • z,K⁻¹ • z) = 0 := by
      by_contra hn
      have h := (hH t _ hn).2
      simp only [norm_smul_of_nonneg (inv_nonneg.mpr hK.le),← div_eq_inv_mul,div_le_iff₀ hK] at h
      exact hz (by simpa [B,mem_closedBall] using h)
    simp [indicator_of_notMem hz,hz₀]

/-- Interchange the velocity observable and the integral in time. -/
theorem averaged (g : Modes) (hK : 0 < K) (s : ℝ) (y : Vel)
    {a : Vel → ℝ} (ha : Continuous a) :
    (∫ z, average (kernel g) K (y + s • z,z) * a z) =
      (K⁻¹)^3 * ∫ t : ℝ, ∫ z : Vel,
        amplitude (components g t) (y + (s-t) • z,K⁻¹ • z) * a z := by
  have h := integral_integral_swap (f := fun (t : ℝ) z =>
    kernel g (t,y + (s-t) • z,K⁻¹ • z) * a z) (observable_int _ (kernel_shell g) hK s y ha)
  simp_rw [kernel_apply] at h
  rw [h]
  simp_rw [average,term,shear_apply,kernel_apply,← integral_const_mul,← integral_mul_const]
  simp only [sub_smul,← add_sub_assoc,mul_assoc]

/-- The integrated zeroth moment vanishes at every space-time point. -/
theorem mass_eq {g : Modes} (hg : Transverse g) (hK : 0 < K) (s : ℝ) (y : Vel) :
    (∫ z : Vel, average (kernel g) K (y + s • z,z)) = 0 := by
  have he (t : ℝ) := amplitude_mass (components g t) (hg.incompressible t) hK (s-t) y
  simpa only [mul_one,he,integral_zero,mul_zero] using
    averaged g hK s y (a := fun _ => 1) continuous_const

private theorem radial_swap (f : 𝓢(Space,ℝ)) (hK : 0 < K) (s : ℝ) (y : Vel) :
    (∫ t : ℝ, ∫ z : Vel, cutoff (K⁻¹ • z) * f (t,y + (s-t) • z)) =
      ∫ z : Vel, cutoff (K⁻¹ • z) * ∫ t : ℝ, f (t,y + (s-t) • z) := by
  obtain ⟨b,hb,he⟩ := time_envelope f
  have hm := cutoff_smooth.continuous
  have hc : Integrable (fun z : Vel => cutoff (K⁻¹ • z)) :=
    (hm.comp (show Continuous (fun z : Vel => K⁻¹ • z) by fun_prop)).integrable_of_hasCompactSupport
      (cutoff_compact_scaled hK)
  simp_rw [← integral_const_mul]
  refine integral_integral_swap ((hb.mul_prod hc.norm).mono' (by fun_prop)
    (.of_forall fun ⟨t,z⟩ => ?_))
  dsimp only [Function.uncurry]
  rw [norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (he t _) (norm_nonneg _)

/-- Each coordinate of the transported current is a radial average of the
time integral on a free line. -/
theorem current_component {g : Modes} (hg : Transverse g) (hK : 1 ≤ K)
    (s : ℝ) (y : Vel) (i : Fin 3) :
    (∫ z : Vel, average (kernel g) K (y + s • z,z) • z) i =
      (K⁻¹)^2 * ∫ z : Vel, cutoff (K⁻¹ • z) *
        ∫ t : ℝ, realPart (inverse (g i)) (t,y + (s-t) • z) := by
  have hp := zero_lt_one.trans_le hK
  have hs := (average_smooth (kernel g) hK).continuous
  have hi := observable_integrable hs
    (fun y z => average_support _ (kernel_shell g) hp (y,z)) s y continuous_id
  simp only [id_eq] at hi
  let a : Vel →L[ℝ] ℝ := EuclideanSpace.proj i
  change a (∫ z : Vel, average (kernel g) K (y + s • z,z) • z) = _
  rw [← a.integral_comp_comm hi]
  simp only [map_smul,smul_eq_mul]
  rw [averaged g hp s y a.continuous]
  have he (t : ℝ) :=
    amplitude_current (components g t) (hg.incompressible t) hp (s-t) y i
  change (K⁻¹)^3 * (∫ t : ℝ, ∫ z : Vel,
    amplitude (components g t) (y + (s-t) • z,K⁻¹ • z) * z i) = _
  simp_rw [he]
  rw [integral_const_mul,← radial_swap _ hp]
  change (K⁻¹)^3 * (K * (∫ t : ℝ, ∫ z : Vel,
    cutoff (K⁻¹ • z) * realPart (inverse (g i)) (t,y + (s-t) • z))) = _
  field_simp

/-- Every space-time point has exactly the prescribed velocity moment
at every shell scale above the spectral threshold. -/
theorem Spectrum.current (u : Spectrum) (hK : u.threshold ≤ K) (s : ℝ) (y : Vel) :
    (∫ z : Vel, average (kernel u.weighted) K (y + s • z,z) • z) = field u.modes s y := by
  have hk := u.one_le.trans hK
  apply PiLp.ext
  intro i
  rw [current_component u.weighted_transverse hk,field_apply]
  exact recover_real (zero_lt_one.trans_le hk) (u.central hK i) (u.weighted_compact i)
    (fun ξ k => u.weighted_apply i (ξ,k)) s y

end BoltzmannBlowup.Fluid.JointLift
