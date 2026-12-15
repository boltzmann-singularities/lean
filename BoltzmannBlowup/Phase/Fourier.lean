module

public import BoltzmannBlowup.Phase.Plancherel
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fourier transforms on phase space

Write points of Euclidean six-space as pairs of Euclidean three-vectors.
The Fourier transform uses the ordinary product Lebesgue measure and
Mathlib's convention with 2π. Fubini allows either order of transformation.

§§2.1 and 2.5, Theorem 1 (`theo:main`). Main declarations `spatial_transform_integrable`,
`phase_fourier_swap` and `spatial_to_phase`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real
open scoped FourierTransform RealInnerProductSpace

namespace BoltzmannBlowup

/-- Partial spatial Fourier transform. Positions are the first component. -/
def spatialTransform (f : Vel × Vel → ℂ) (p : Vel × Vel) : ℂ :=
  𝓕 (fun x => f (x, p.2)) p.1

/-- The Fourier transform on phase space, by spatial and then velocity transforms. -/
def phaseFourier (f : Vel × Vel → ℂ) (p : Vel × Vel) : ℂ :=
  𝓕 (fun v => spatialTransform f (p.1, v)) p.2

/-- Squared Fourier weight for the inhomogeneous H^s norm on phase space. -/
def phaseWeight (s : ℝ) (p : Vel × Vel) : ℝ :=
  (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ^ s

/-- Inhomogeneous H^s membership on the class of integrable real phase
densities. L¹ is required so that the classical pointwise Fourier integral
represents the transform. -/
def IntegrablePhaseSobolev (s : ℝ) (g : Vel × Vel → ℝ) : Prop :=
  Integrable g (volume.prod volume) ∧ MemLp g 2 (volume.prod volume) ∧
  Integrable (fun p => phaseWeight s p * ‖phaseFourier (fun z => (g z : ℂ)) p‖ ^ 2)
    (volume.prod volume)

/-- Joint measurability of the partial spatial Fourier transform. -/
theorem spatialTransform_measurable {f : Vel × Vel → ℂ} (hf : Measurable f) :
    Measurable (spatialTransform f) := by
  have hm : Measurable (fun z : (Vel × Vel) × Vel =>
      fourierChar (-⟪z.2, z.1.1⟫) • f (z.2, z.1.2)) := by
    simp only [Circle.smul_def, smul_eq_mul, fourierChar_apply]
    fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- Joint measurability in both frequency variables. -/
theorem phase_fourier_measurable {f : Vel × Vel → ℂ} (hf : Measurable f) :
    Measurable (phaseFourier f) := by
  have hs := spatialTransform_measurable hf
  have hm : Measurable (fun z : (Vel × Vel) × Vel =>
      fourierChar (-⟪z.2, z.1.2⟫) • spatialTransform f (z.1.1, z.2)) := by
    simp only [Circle.smul_def, smul_eq_mul, fourierChar_apply]
    fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- The partially transformed function remains integrable in the other variable. -/
theorem spatial_transform_integrable {f : Vel × Vel → ℂ} (hm : Measurable f)
    (hf : Integrable f (volume.prod volume)) (ξ : Vel) :
    Integrable (fun v => spatialTransform f (ξ, v)) := by
  have h : Measurable (fun v => spatialTransform f (ξ, v)) :=
    (spatialTransform_measurable hm).comp (measurable_const.prodMk measurable_id)
  exact hf.integral_norm_prod_right.mono' h.aestronglyMeasurable
    (Eventually.of_forall fun v => Real.norm_fourier_le_integral_norm (fun x => f (x, v)) ξ)

/-- Integrability of f permits interchanging the two partial transforms. -/
theorem phase_fourier_swap {f : Vel × Vel → ℂ} (hm : Measurable f)
    (hf : Integrable f (volume.prod volume)) (ξ η : Vel) :
    phaseFourier f (ξ, η) = phaseFourier (f ∘ Prod.swap) (η, ξ) := by
  let H := fun z : Vel × Vel => fourierChar (-⟪z.2, η⟫) • (fourierChar (-⟪z.1, ξ⟫) • f z)
  have hmH : Measurable H := by
    unfold H
    simp only [Circle.smul_def, smul_eq_mul, fourierChar_apply]
    fun_prop
  have hi : Integrable H (volume.prod volume) := by
    refine hf.norm.mono' hmH.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    simp only [H, Circle.norm_smul, le_refl]
  calc
    _ = ∫ z, H z ∂volume.prod volume := by
      rw [integral_prod_symm _ hi]
      simp only [phaseFourier, spatialTransform, Real.fourier_eq, H, Circle.smul_def,
        smul_eq_mul, integral_const_mul]
    _ = _ := by
      rw [integral_prod _ hi]
      have he (x v : Vel) : H (x, v) =
          fourierChar (-⟪x, ξ⟫) • (fourierChar (-⟪v, η⟫) • f (x, v)) := by
        simp only [H, Circle.smul_def, smul_eq_mul]
        exact mul_left_comm _ _ _
      simp only [he, phaseFourier, spatialTransform, Real.fourier_eq, Function.comp_apply,
        Prod.swap_prod_mk, Circle.smul_def, smul_eq_mul, integral_const_mul]

/-- The weighted partial Fourier integral controls the corresponding
part of the joint Fourier integral, by Plancherel on almost every slice. -/
theorem spatial_to_phase {f : Vel × Vel → ℂ} (hm : Measurable f)
    (hf : Integrable f (volume.prod volume)) (s : ℝ)
    (hs : Integrable (fun z => (1 + ‖z.1‖ ^ 2) ^ s * ‖spatialTransform f z‖ ^ 2)
      (volume.prod volume)) :
    Integrable (fun z => (1 + ‖z.1‖ ^ 2) ^ s * ‖phaseFourier f z‖ ^ 2)
      (volume.prod volume) := by
  have hm' := phase_fourier_measurable hm
  have hw : Measurable (fun z : Vel × Vel => (1 + ‖z.1‖ ^ 2) ^ s * ‖phaseFourier f z‖ ^ 2) := by
    fun_prop
  have hP : ∀ᵐ ξ : Vel ∂volume, Integrable (fun η : Vel => ‖phaseFourier f (ξ, η)‖ ^ 2) ∧
      (∫ η : Vel, ‖phaseFourier f (ξ, η)‖ ^ 2) =
        ∫ v : Vel, ‖spatialTransform f (ξ, v)‖ ^ 2 := by
    filter_upwards [hs.prod_right_ae] with ξ hξ
    apply slice_plancherel (spatial_transform_integrable hm hf ξ)
    have hpos : 0 < (1 + ‖ξ‖ ^ 2) ^ s := by positivity
    refine (hξ.const_mul (((1 + ‖ξ‖ ^ 2) ^ s)⁻¹)).congr (Eventually.of_forall fun v => ?_)
    exact inv_mul_cancel_left₀ hpos.ne' _
  refine (integrable_prod_iff hw.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [hP] with ξ hξ
    exact hξ.1.const_mul ((1 + ‖ξ‖ ^ 2) ^ s)
  · refine hs.integral_norm_prod_left.congr ?_
    filter_upwards [hP] with ξ hξ
    have hk (r : ℝ) : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ s * r ^ 2 := by positivity
    simp only [Real.norm_eq_abs, abs_of_nonneg (hk _), integral_const_mul, hξ.2]

end BoltzmannBlowup
