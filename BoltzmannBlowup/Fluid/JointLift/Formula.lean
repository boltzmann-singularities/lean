module

public import BoltzmannBlowup.Fluid.JointLift.Reality

/-!
# The unnormalised Fourier formula for the plane packet

The normalised time and space frequencies of the formal construction
are multiplied by 2π to recover the convention of `eq:lift` in §3.
The factor 1/(2π) remaining in (3.1) comes from the spatial multiplier
and the fourth inverse power of K from the transverse coordinate.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap Metric
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Fluid.JointLift

open Lift

/-- Joint transform with unnormalised forward phase, as in the manuscript. -/
def paperTransform (U : Field) (i : Fin 3) (p : Space) : ℂ :=
  ∫ q : Space, Complex.exp ((-phase q p : ℝ) * Complex.I) * coordinate U i q

/-- Conversion of the two conventions by a dilation in all four frequencies. -/
theorem spectrum_eq_paper (U : Field) (i : Fin 3) :
    spectrum U i = paperTransform U i ∘ (fun p : Space => (2*π) • p) := by
  funext p
  refine integral_congr_ae (.of_forall fun q => ?_)
  dsimp only [wave]
  rw [Real.fourierChar_apply]
  have h : 2 * π * -phase q p = -phase q ((2*π) • p) := by
    simp only [phase,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,real_inner_smul_right]
    ring
  rw [h]

/-- Forward transform in the spatial variable only, with the negative unnormalised phase. -/
def spatialTransform (A : Phase → ℝ) (k z : Vel) : ℂ :=
  ∫ y : Vel, Complex.exp ((-⟪y,k⟫ : ℝ) * Complex.I) * (A (y,z) : ℂ)

/-- Conversion to the spatial transform with normalised phase. -/
theorem spatialTransform_eq (A : Phase → ℝ) (k z : Vel) :
    spatialTransform A k z =
      ∫ y : Vel, wave (-⟪y,(2*π)⁻¹ • k⟫) * (A (y,z) : ℂ) := by
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only [wave]
  rw [Real.fourierChar_apply,real_inner_smul_right,
    show 2*π * -((2*π)⁻¹ * ⟪y,k⟫) = -⟪y,k⟫ by field_simp]

open Plane

/-- The expression on the right of (3.1), extended by zero at k=0. -/
def planeFormula (U : Field) (K : ℝ) (k z : Vel) : ℂ :=
  (‖k‖ / (2*π*K^4)) •
    ((∑ i, paperTransform U i (⟪k,z⟫,k) * ((project (normal k) z i : ℝ) : ℂ)) *
      (Plane.profile (‖project (normal k) z‖ / K) : ℂ))

private theorem normal_scaled (k : Vel) : normal ((2*π)⁻¹ • k) = normal k := by
  rw [normal,norm_smul_of_nonneg (by positivity : 0 ≤ (2*π)⁻¹),smul_smul,normal]
  congr 1
  rw [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel₀ (by positivity : 2*π ≠ 0),mul_one]

private theorem spectrum_scaled (U : Field) (i : Fin 3) (k z : Vel) :
    spectrum U i (⟪(2*π)⁻¹ • k,z⟫,(2*π)⁻¹ • k) = paperTransform U i (⟪k,z⟫,k) := by
  rw [spectrum_eq_paper,Function.comp_apply,real_inner_smul_left,
    show ((2*π)⁻¹ * ⟪k,z⟫,(2*π)⁻¹ • k) = (2*π)⁻¹ • (⟪k,z⟫,k) from rfl,
    smul_inv_smul₀ (by positivity : 2*π ≠ 0)]

namespace Spectrum

variable (u : Spectrum) {U : Field} {K : ℝ}

/-- The transverse formula at every frequency and velocity, with all
constants in the unnormalised convention of the manuscript. -/
theorem planePacket_formula (hu : ∀ i, spectrum U i = u.modes i)
    (hK : u.threshold ≤ K) (k z : Vel) :
    spatialTransform (u.planePacket.A K) k z = planeFormula U K k z := by
  have hp := zero_lt_one.trans_le (u.one_le.trans hK)
  rw [spatialTransform_eq,u.planePacket_forward hu hK,u.sample_eq hK,planeFormula,
    Finset.sum_mul,Finset.smul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [factor,normal_scaled,u.weighted_apply,← hu i,spectrum_scaled]
  dsimp only
  rw [norm_smul_of_nonneg (by positivity : 0 ≤ (2*π)⁻¹),map_smul,
    norm_smul_of_nonneg (by positivity : 0 ≤ K⁻¹),← div_eq_inv_mul,PiLp.smul_apply,smul_eq_mul]
  simp only [Complex.real_smul]
  push_cast
  ring

/-- Absolute convergence of the spatial forward transform at every fixed velocity. -/
theorem planePacket_integrable (hu : ∀ i, spectrum U i = u.modes i)
    (hK : u.threshold ≤ K) (k z : Vel) :
    Integrable (fun y : Vel => Complex.exp ((-⟪y,k⟫ : ℝ) * Complex.I) *
      (u.planePacket.A K (y,z) : ℂ)) := by
  have hi : Integrable (fun y => (u.planePacket.A K (y,z) : ℂ)) := by
    simp_rw [u.planePacket_inverse hu hK]
    exact ((𝓕⁻ (u.spatialMode K z) : 𝓢(Vel,ℂ)).integrable (μ := volume)).smul ((K⁻¹)^3)
  have he : Continuous (fun y : Vel => Complex.exp ((-⟪y,k⟫ : ℝ) * Complex.I)) := by fun_prop
  refine hi.norm.mono' (he.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (.of_forall fun y => ?_)
  simp [Complex.norm_exp]

end Spectrum

end BoltzmannBlowup.Fluid.JointLift
