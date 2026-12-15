module

public import BoltzmannBlowup.Fluid.JointLift.PlanePacket
public import BoltzmannBlowup.Fluid.JointLift.Physical

/-!
# Reality of the plane inverse

Conjugate symmetry of the joint transform of a real field passes
to the sampled symbol in `eq:lift`. Thus the spatial inverse was
already real before taking the real part. Its full complex transform
can be recovered by spatial Fourier inversion.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap Metric
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Fluid.JointLift

open Lift

open scoped ComplexConjugate
open Plane

/-- Conjugation reverses our Fourier character. -/
theorem wave_neg (r : ℝ) : wave (-r) = conj (wave r) := by
  simp only [wave,AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]

/-- Joint conjugate symmetry of the Fourier spectrum of every real field. -/
theorem spectrum_neg (U : Field) (i : Fin 3) (p : Space) :
    spectrum U i (-p) = conj (spectrum U i p) := by
  simp only [spectrum,transform,← integral_conj]
  refine integral_congr_ae (.of_forall fun q => ?_)
  have hp : phase q (-p) = -phase q p := by
    simp [phase]
    ring
  dsimp only
  rw [hp,wave_neg (-phase q p),map_mul,coordinate,Complex.conj_ofReal]

/-- Reversing k leaves the transverse projection unchanged. -/
theorem Plane.project_neg (k z : Vel) :
    project (normal (-k)) z = project (normal k) z := by
  have h : normal (-k) = -normal k := by simp [normal]
  rw [h,project_apply,project_apply,inner_neg_left,neg_smul,smul_neg,neg_neg]

/-- Spatial synthesis is real when the frequency slice has conjugate symmetry. -/
theorem spatial_real (f : 𝓢(Vel,ℂ)) (hf : ∀ k, f (-k) = conj (f k)) (y : Vel) :
    ((𝓕⁻ f y).re : ℂ) = 𝓕⁻ f y := by
  apply Complex.conj_eq_iff_re.mp
  rw [fourierInv_coe,Real.fourierInv_eq,← integral_conj]
  simp only [Circle.smul_def,smul_eq_mul]
  change (∫ k : Vel, conj (wave ⟪k,y⟫ * f k)) = ∫ k : Vel, wave ⟪k,y⟫ * f k
  rw [← integral_neg_eq_self (fun k : Vel => wave ⟪k,y⟫ * f k) volume]
  simp only [hf,inner_neg_left,wave_neg,map_mul]

namespace Spectrum

variable (u : Spectrum) {K : ℝ}

/-- Each fixed z gives a compact spatial mode. -/
theorem sample_compact (K : ℝ) (z : Vel) :
    HasCompactSupport (fun k => u.symbol.sample K k z) := by
  apply HasCompactSupport.of_support_subset_isCompact (u.region_compact.image continuous_snd)
  exact fun k hk => ⟨(⟪k,z⟫,k),(u.extended_support hk).1,rfl⟩

/-- Spatial Fourier data before multiplication by K⁻³. -/
def spatialMode (K : ℝ) (z : Vel) : 𝓢(Vel,ℂ) :=
  (u.sample_compact K z).toSchwartzMap (u.symbol.smooth.comp
    ((((innerSL ℝ).flip z).contDiff.prodMk contDiff_id).prodMk contDiff_const))

/-- Evaluation of the spatial mode on its frequency plane. -/
theorem spatialMode_apply (K : ℝ) (z k : Vel) :
    u.spatialMode K z k = u.symbol.sample K k z := rfl

/-- Joint conjugate symmetry descends to every spatial mode. -/
theorem spatialMode_neg {U : Field} (hu : ∀ i, spectrum U i = u.modes i)
    (hK : u.threshold ≤ K) (z k : Vel) :
    u.spatialMode K z (-k) = conj (u.spatialMode K z k) := by
  have hf (i : Fin 3) : u.weighted i (⟪-k,z⟫,-k) = conj (u.weighted i (⟪k,z⟫,k)) := by
    have he : (⟪-k,z⟫,-k) = -(⟪k,z⟫,k) := by simp
    rw [he,u.weighted_apply,u.weighted_apply,← hu i,spectrum_neg]
    simp [Complex.real_smul]
  simp only [spatialMode_apply,u.sample_eq hK,factor,project_neg,hf,map_sum,
    Complex.real_smul,map_mul,Complex.conj_ofReal]

/-- For the joint spectrum of a real field the complex spatial inverse
agrees with the scaled velocity packet pointwise. -/
theorem planePacket_inverse {U : Field} (hu : ∀ i, spectrum U i = u.modes i)
    (hK : u.threshold ≤ K) (y z : Vel) :
    (u.planePacket.A K (y,z) : ℂ) = (K⁻¹)^3 • 𝓕⁻ (u.spatialMode K z) y := by
  have hr : u.planePacket.A K (y,z) = (K⁻¹)^3 * (𝓕⁻ (u.spatialMode K z) y).re := by
    rw [u.planePacket_integral hK,fourierInv_coe,Real.fourierInv_eq]
    simp only [Circle.smul_def,smul_eq_mul,u.spatialMode_apply,u.sample_eq hK,wave]
  rw [hr,Complex.ofReal_mul,spatial_real _ (u.spatialMode_neg hu hK z),Complex.real_smul]

/-- Fourier restriction identity with the normalised negative character. -/
theorem planePacket_forward {U : Field} (hu : ∀ i, spectrum U i = u.modes i)
    (hK : u.threshold ≤ K) (k z : Vel) :
    (∫ y, wave (-⟪y,k⟫) * (u.planePacket.A K (y,z) : ℂ)) =
      (K⁻¹)^3 • u.symbol.sample K k z := by
  have he : 𝓕 (𝓕⁻ (u.spatialMode K z) : 𝓢(Vel,ℂ)) = u.spatialMode K z :=
    FourierTransform.fourier_fourierInv_eq _
  have hf := congrArg (fun f : 𝓢(Vel,ℂ) => f k) he
  simp only [fourier_coe,Real.fourier_eq,Circle.smul_def,smul_eq_mul,u.spatialMode_apply] at hf
  simp_rw [u.planePacket_inverse hu hK,mul_smul_comm,integral_smul,wave]
  exact congrArg ((K⁻¹)^3 • ·) hf

end Spectrum

end BoltzmannBlowup.Fluid.JointLift
