module

public import BoltzmannBlowup.Phase.Fourier
public import Mathlib.MeasureTheory.Group.Prod

/-!
# Returning from y = x + v to the original coordinates

A shear in the spatial variable produces the opposite shear in the
velocity frequency. The bound below combines separate spatial and
velocity Sobolev estimates without rounding the fractional order.

§§2.1 and 2.5, Theorem 1 (`theo:main`). Main declarations `phase_shear_integrable`,
`phase_fourier_shear` and `phase_shear_sobolev`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real
open scoped FourierTransform RealInnerProductSpace

namespace BoltzmannBlowup

/-- Pullback by (x,v) ↦ (x+v,v). -/
def phaseShear {E : Type*} (f : Vel × Vel → E) (z : Vel × Vel) : E :=
  f (z.1 + z.2, z.2)

/-- Physical shear preserves integrability. -/
theorem phase_shear_integrable {E : Type*} [NormedAddCommGroup E]
    {f : Vel × Vel → E} (hf : Integrable f (volume.prod volume)) :
    Integrable (phaseShear f) (volume.prod volume) :=
  ((measurePreserving_prod_add_right volume volume).integrable_comp_of_integrable hf.swap).swap

/-- Exact identity for the Fourier transform of the sheared function. -/
theorem phase_fourier_shear (f : Vel × Vel → ℂ) (ξ η : Vel) :
    phaseFourier (phaseShear f) (ξ, η) = phaseFourier f (ξ, η - ξ) := by
  have he (v : Vel) : spatialTransform (phaseShear f) (ξ, v) =
      fourierChar ⟪v, ξ⟫ • spatialTransform f (ξ, v) := by
    exact congrFun (VectorFourier.fourierIntegral_comp_add_right fourierChar volume
      (innerₗ Vel) (fun x => f (x, v)) v) ξ
  rw [phaseFourier, phaseFourier, Real.fourier_eq, Real.fourier_eq]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  change fourierChar (-⟪v, η⟫) • spatialTransform (phaseShear f) (ξ, v) =
    fourierChar (-⟪v, η - ξ⟫) • spatialTransform f (ξ, v)
  rw [he, smul_smul, ← AddChar.map_add_eq_mul, inner_sub_right,
    show -⟪v, η⟫ + ⟪v, ξ⟫ = -(⟪v, η⟫ - ⟪v, ξ⟫) by ring]

private theorem phase_weight_bound {s : ℝ} (hs : 0 ≤ s) (ξ η : Vel) :
    phaseWeight s (ξ, η) ≤ 5 ^ s * ((1 + ‖ξ‖ ^ 2) ^ s + (1 + ‖η - ξ‖ ^ 2) ^ s) := by
  have hu : ‖η‖ ≤ ‖η - ξ‖ + ‖ξ‖ := by simpa using norm_add_le (η - ξ) ξ
  have hq := pow_le_pow_left₀ (norm_nonneg η) hu 2
  have ht := sq_nonneg (‖η - ξ‖ - ‖ξ‖)
  unfold phaseWeight
  rcases le_total (‖η - ξ‖ ^ 2) (‖ξ‖ ^ 2) with h | h
  · have h₁ : 1 + ‖ξ‖ ^ 2 + ‖η‖ ^ 2 ≤ 5 * (1 + ‖ξ‖ ^ 2) := by nlinarith only [h, hq, ht]
    refine (Real.rpow_le_rpow (by positivity) h₁ hs).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have h₁ : 1 + ‖ξ‖ ^ 2 + ‖η‖ ^ 2 ≤ 5 * (1 + ‖η - ξ‖ ^ 2) := by nlinarith only [h, hq, ht]
    refine (Real.rpow_le_rpow (by positivity) h₁ hs).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

/-- The partial norms control the weighted Fourier integral of the
unsheared density, at precisely the same order s. -/
theorem phase_shear_sobolev {f : Vel × Vel → ℂ} (hm : Measurable f)
    (hf : Integrable f (volume.prod volume)) {s : ℝ} (hs : 0 ≤ s)
    (hx : Integrable (fun z => (1 + ‖z.1‖ ^ 2) ^ s * ‖spatialTransform f z‖ ^ 2)
      (volume.prod volume))
    (hv : Integrable (fun z => (1 + ‖z.1‖ ^ 2) ^ s * ‖spatialTransform (f ∘ Prod.swap) z‖ ^ 2)
      (volume.prod volume)) :
    Integrable (fun z => phaseWeight s z * ‖phaseFourier (phaseShear f) z‖ ^ 2)
      (volume.prod volume) := by
  have h₁ := spatial_to_phase hm hf s hx
  have h₂ := (spatial_to_phase (hm.comp measurable_swap) hf.swap s hv).swap
  have hi := (measurePreserving_prod_sub volume volume).integrable_comp_of_integrable
    ((h₁.add h₂).const_mul (5 ^ s))
  have hm' : Measurable (phaseShear f) := by unfold phaseShear; fun_prop
  have ht := phase_fourier_measurable hm'
  have hmeas : Measurable (fun z => phaseWeight s z * ‖phaseFourier (phaseShear f) z‖ ^ 2) := by
    unfold phaseWeight
    fun_prop
  refine hi.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rcases z with ⟨ξ, η⟩
  change ‖phaseWeight s (ξ, η) * ‖phaseFourier (phaseShear f) (ξ, η)‖ ^ 2‖ ≤
    5 ^ s * ((1 + ‖ξ‖ ^ 2) ^ s * ‖phaseFourier f (ξ, η - ξ)‖ ^ 2 +
      (1 + ‖η - ξ‖ ^ 2) ^ s * ‖phaseFourier (f ∘ Prod.swap) (η - ξ, ξ)‖ ^ 2)
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold phaseWeight; positivity),
    phase_fourier_shear, ← phase_fourier_swap hm hf, ← add_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (phase_weight_bound hs ξ η) (sq_nonneg _)

end BoltzmannBlowup
