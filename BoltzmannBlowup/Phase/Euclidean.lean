module

public import BoltzmannBlowup.Phase.Fourier

/-!
# Phase Fourier integrals on Euclidean six-space

The order of integration in §2.1 and Remark 2 (`eq:sobolev`, (1.4)) agrees
with the single Mathlib Fourier integral in the Hilbert product. The lemmas
`phaseFourier_eq_fourier` and `phase_energy_iff` allow the two descriptions
of H^s to be interchanged with the actual product Lebesgue measure.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real
open scoped FourierTransform RealInnerProductSpace

namespace BoltzmannBlowup

/-- Phase space with the Euclidean norm and inner product. -/
abbrev EuclideanPhase := WithLp 2 (Vel × Vel)

/-- The iterated Fourier integral is the ordinary Euclidean Fourier integral
on the Hilbert product. -/
theorem phaseFourier_eq_fourier {f : Vel × Vel → ℂ} (hm : Measurable f)
    (hi : Integrable f (volume.prod volume)) (p : Vel × Vel) :
    phaseFourier f p = 𝓕 (fun z : EuclideanPhase => f (WithLp.ofLp z)) (WithLp.toLp 2 p) := by
  let H := fun z : Vel × Vel => fourierChar (-⟪z.2, p.2⟫) •
    (fourierChar (-⟪z.1, p.1⟫) • f z)
  have hmH : Measurable H := by
    unfold H
    simp only [Circle.smul_def, smul_eq_mul, fourierChar_apply]
    fun_prop
  have hiH : Integrable H (volume.prod volume) := by
    refine hi.norm.mono' hmH.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    simp only [H, Circle.norm_smul, le_refl]
  calc
    _ = ∫ z, H z ∂volume.prod volume := by
      rw [integral_prod_symm _ hiH]
      simp only [phaseFourier, spatialTransform, Real.fourier_eq, H, Circle.smul_def,
        smul_eq_mul, integral_const_mul]
    _ = ∫ z : EuclideanPhase, H (WithLp.ofLp z) :=
      ((WithLp.volume_preserving_symm_measurableEquiv_toLp_prod Vel Vel).integral_comp' H).symm
    _ = _ := by
      rw [Real.fourier_eq]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [H, WithLp.prod_inner_apply, smul_smul, ← AddChar.map_add_eq_mul]
      rw [neg_add_rev]

/-- Equality of the squared phase weights in product and Hilbert coordinates. -/
theorem phaseWeight_eq_euclidean (s : ℝ) (z : EuclideanPhase) :
    phaseWeight s (WithLp.ofLp z) = (1 + ‖z‖ ^ 2) ^ s := by
  rw [WithLp.prod_norm_sq_eq_of_L2, ← add_assoc]
  rfl

/-- The phase H^s energy is integrable in the product coordinates exactly
when it is integrable on Euclidean six-space. -/
theorem phase_energy_iff {f : Vel × Vel → ℂ} (hm : Measurable f)
    (hi : Integrable f (volume.prod volume)) (s : ℝ) :
    Integrable (fun p => phaseWeight s p * ‖phaseFourier f p‖ ^ 2) (volume.prod volume) ↔
      Integrable (fun z : EuclideanPhase =>
        (1 + ‖z‖ ^ 2) ^ s * ‖𝓕 (fun w : EuclideanPhase => f (WithLp.ofLp w)) z‖ ^ 2) := by
  constructor
  · intro h
    refine ((WithLp.volume_preserving_ofLp Vel Vel).integrable_comp_of_integrable h).congr
      (Eventually.of_forall fun z => ?_)
    simp only [Function.comp_apply, phaseWeight_eq_euclidean, phaseFourier_eq_fourier hm hi,
      WithLp.toLp_ofLp]
  · intro h
    refine ((WithLp.volume_preserving_toLp Vel Vel).integrable_comp_of_integrable h).congr
      (Eventually.of_forall fun p => ?_)
    simp only [Function.comp_apply, ← phaseWeight_eq_euclidean, phaseFourier_eq_fourier hm hi]

/-- The identity of the phase H^s energies also holds as an integral equality. -/
theorem phase_energy_eq {f : Vel × Vel → ℂ} (hm : Measurable f)
    (hi : Integrable f (volume.prod volume)) (s : ℝ) :
    (∫ p, phaseWeight s p * ‖phaseFourier f p‖ ^ 2 ∂volume.prod volume) =
      ∫ z : EuclideanPhase, (1 + ‖z‖ ^ 2) ^ s *
        ‖𝓕 (fun w : EuclideanPhase => f (WithLp.ofLp w)) z‖ ^ 2 := by
  have he := (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod Vel Vel).integral_comp'
    (fun p => phaseWeight s p * ‖phaseFourier f p‖ ^ 2)
  refine he.symm.trans (integral_congr_ae (Eventually.of_forall fun z => ?_))
  change phaseWeight s (WithLp.ofLp z) * ‖phaseFourier f (WithLp.ofLp z)‖ ^ 2 = _
  rw [phaseWeight_eq_euclidean, phaseFourier_eq_fourier hm hi, WithLp.toLp_ofLp]

end BoltzmannBlowup
