module

public import Landau.Sobolev.Plancherel
public import Landau.Sobolev.Phase
public import Landau.Threshold.Endpoint

/-!
# Spatial Fourier sections of an isotropic Sobolev field

For the threshold in Remark 2 (`rem:threshold`), the spatial homogeneous
seminorm uses the spatial frequency ξ and the physical velocity v. We
factor the full transform into the spatial transform followed by a
transform in velocity. Plancherel in velocity then compares the mixed
seminorm with the full isotropic norm, with no decay assumptions on
individual sections beyond those supplied by Fubini.
-/

@[expose] public section
noncomputable section

open MeasureTheory FourierTransform
open scoped Real SchwartzMap

namespace Landau.Sobolev
open Threshold

variable {F : Phase → ℝ}

/-- The spatial Fourier transform, viewed as a velocity section at
each fixed spatial frequency. -/
def sectionHat (F : Phase → ℝ) (ξ v : Vel) : ℂ := 𝓕 (spatial F v) ξ

/-- The full transform in the Euclidean model on phase frequencies. -/
def phaseHat (F : Phase → ℝ) (q : Phase) : ℂ :=
  𝓕 (complexLift F) (WithLp.toLp 2 q)

/-- Integrability in the Euclidean model of phase space. -/
theorem integrable_lift (hf : Integrable F) : Integrable (complexLift F) :=
  phase_measurePreserving.integrable_comp_of_integrable hf.ofReal

/-- Fubini factors the full Fourier integral into the two partial integrals. -/
theorem phaseHat_eq (hf : Integrable F) (ξ η : Vel) :
    phaseHat F (ξ,η) = 𝓕 (sectionHat F ξ) η := by
  let p : HilbertPhase := WithLp.toLp 2 (ξ,η)
  let H := fun z : HilbertPhase => 𝐞 (-inner ℝ z p) • complexLift F z
  have hi : Integrable H := (Real.fourierIntegral_convergent_iff p).mpr (integrable_lift hf)
  have hi' := (WithLp.volume_preserving_toLp Vel Vel).integrable_comp_of_integrable hi
  change (∫ z, H z) = _
  rw [← (WithLp.volume_preserving_toLp Vel Vel).integral_comp
    (MeasurableEquiv.toLp 2 Phase).measurableEmbedding H]
  change (∫ z : Vel × Vel, (H ∘ WithLp.toLp 2) z ∂volume.prod volume) = _
  rw [integral_prod_symm _ hi', Real.fourier_eq]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only [sectionHat]
  rw [Real.fourier_eq, Circle.smul_def, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change 𝐞 (-inner ℝ (WithLp.toLp 2 (x,v)) p) • (F (x,v) : ℂ) = _
  rw [WithLp.prod_inner_apply]
  change 𝐞 (-(inner ℝ x ξ + inner ℝ v η)) • (F (x,v) : ℂ) =
    (𝐞 (-inner ℝ v η) : ℂ) • (𝐞 (-inner ℝ x ξ) • (F (x,v) : ℂ))
  rw [neg_add_rev, Real.fourierChar.map_add_eq_mul, mul_smul]
  rfl

/-- For each ξ, integrability of the velocity section follows from the
integrable spatial mass. -/
theorem integrable_sectionHat (hc : Continuous F) (hf : Integrable F) (ξ : Vel) :
    Integrable (sectionHat F ξ) := by
  have hm : Measurable (fun v : Vel => 𝓕 (spatial F v) ξ) := by
    simp_rw [Real.fourier_eq']
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    apply Continuous.stronglyMeasurable
    unfold Function.uncurry spatial
    fun_prop
  change Integrable (fun v : Vel => 𝓕 (spatial F v) ξ)
  refine hf.integral_norm_prod_right.mono' hm.aestronglyMeasurable ?_
  refine ae_of_all _ fun v => (Real.norm_fourier_le_integral_norm (spatial F v) ξ).trans_eq ?_
  exact integral_congr_ae (ae_of_all _ fun x => Complex.norm_real (F (x,v)))

/-- Partial spatial Plancherel gives square integrability in velocity at
almost every spatial frequency. -/
theorem sectionHat_memLp (hc : Continuous F) (hf : Integrable F)
    (h₂ : Integrable (fun z => F z ^ 2)) : ∀ᵐ ξ, MemLp (sectionHat F ξ) 2 := by
  let G := fun z : Phase => ‖sectionHat F z.1 z.2‖ ^ 2
  have hm : Measurable G := (measurable_spatial_transform hc).norm.pow_const (2 : ℕ)
  have hi : Integrable G := by
    have h (v : Vel) (h₁ : Integrable (fun x => F (x,v)))
        (hv : Integrable (fun x => F (x,v) ^ 2)) :
        Integrable (fun ξ => G (ξ,v)) ∧
          (∫ ξ, ‖G (ξ,v)‖) = ∫ x, F (x,v) ^ 2 := by
      have h' : Integrable (spatial F v) := h₁.ofReal
      have hv' : MemLp (spatial F v) 2 := by
        rw [memLp_two_iff_integrable_sq_norm h'.aestronglyMeasurable]
        simpa only [spatial, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hv
      have hh := integral_fourier_sq h' hv'
      refine ⟨hh.1, ?_⟩
      simpa only [G, sectionHat, spatial, Real.norm_of_nonneg (sq_nonneg _),
        Complex.norm_real, Real.norm_eq_abs, sq_abs] using hh.2
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [hf.prod_left_ae, h₂.prod_left_ae] with v h₁ hv
      exact (h v h₁ hv).1
    refine h₂.integral_prod_right.congr ?_
    filter_upwards [hf.prod_left_ae, h₂.prod_left_ae] with v h₁ hv
    exact (h v h₁ hv).2.symm
  filter_upwards [hi.prod_right_ae] with ξ hξ
  exact (memLp_two_iff_integrable_sq_norm (integrable_sectionHat hc hf ξ).aestronglyMeasurable).mpr hξ

end Landau.Sobolev
