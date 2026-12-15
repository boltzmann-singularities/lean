module

public import BoltzmannBlowup.Fluid.Lift.Separated

/-!
# Joint Fourier coordinates on the time-space product

In §3, `sec:inverse` and `eq:lift`, one compact frequency support
controls both time and space. The canonical Euclidean norm on the
product gives the Fourier inversion theorem. The equivalence back
to the product preserves Lebesgue measure and the Schwartz class.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap Metric
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Fluid.JointLift

open Lift

/-- Physical and frequency space, with the ordinary product measure. -/
abbrev Space := ℝ × Vel

/-- Scalar complex Schwartz modes in four variables. -/
abbrev Mode := 𝓢(Space, ℂ)

/-- Euclidean coordinates for joint Fourier inversion. -/
def coordinates : WithLp 2 Space ≃L[ℝ] Space :=
  WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Vel

/-- Pairing of the two time coordinates and the two spatial coordinates. -/
def phase (p q : Space) : ℝ := p.1 * q.1 + ⟪p.2,q.2⟫

/-- The four-dimensional phase is the Euclidean inner product. -/
theorem phase_eq (p q : Space) :
    ⟪coordinates.symm p,coordinates.symm q⟫ = phase p q := by
  rw [WithLp.prod_inner_apply,Real.inner_apply]
  rfl

/-- Joint forward transform with Mathlib's negative character. -/
def transform (f : Space → ℂ) (q : Space) : ℂ :=
  ∫ p : Space, wave (-phase p q) * f p

/-- Euclidean Fourier form of the joint transform. -/
theorem transform_eq (f : Space → ℂ) (q : Space) :
    transform f q = 𝓕 (f ∘ coordinates) (coordinates.symm q) := by
  rw [Real.fourier_eq, ← (WithLp.volume_preserving_toLp ℝ Vel).integral_comp
    (MeasurableEquiv.toLp 2 Space).measurableEmbedding]
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only
  rw [← phase_eq, Circle.smul_def, smul_eq_mul]
  rfl

/-- Joint inverse transform of a Schwartz mode. -/
def inverse (g : Mode) : Mode :=
  compCLMOfContinuousLinearEquiv ℂ coordinates.symm
    (𝓕⁻ (compCLMOfContinuousLinearEquiv ℂ coordinates g))

/-- Integral representation on the ordinary time-space product. -/
theorem inverse_apply (g : Mode) (q : Space) :
    inverse g q = ∫ p : Space, wave (phase p q) * g p := by
  rw [inverse,compCLMOfContinuousLinearEquiv_apply,Function.comp_apply,
    fourierInv_coe,Real.fourierInv_eq, ← (WithLp.volume_preserving_toLp ℝ Vel).integral_comp
    (MeasurableEquiv.toLp 2 Space).measurableEmbedding]
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only
  rw [← phase_eq, Circle.smul_def, smul_eq_mul]
  rfl

/-- The spectrum of the joint inverse is the original function, pointwise. -/
theorem transform_inverse (g : Mode) : transform (inverse g) = g := by
  funext q
  let G := compCLMOfContinuousLinearEquiv ℂ coordinates g
  rw [transform_eq]
  change 𝓕 (⇑(𝓕⁻ G : 𝓢(WithLp 2 Space, ℂ))) (coordinates.symm q) = _
  rw [← fourier_coe,FourierTransform.fourier_fourierInv_eq]
  rfl

/-- A continuous integrable field with Schwartz transform equals its inverse pointwise. -/
theorem inverse_transform {f : Space → ℂ} (hc : Continuous f) (hi : Integrable f)
    {g : Mode} (hg : transform f = g) : ⇑(inverse g) = f := by
  let G := compCLMOfContinuousLinearEquiv ℂ coordinates g
  have he : 𝓕 (f ∘ coordinates) = ⇑G := by
    funext b
    have h := congrFun hg (coordinates b)
    rwa [transform_eq,coordinates.symm_apply_apply] at h
  have hj : Integrable (f ∘ coordinates) :=
    (WithLp.volume_preserving_ofLp ℝ Vel).integrable_comp_of_integrable hi
  have hk := (hc.comp coordinates.continuous).fourierInv_fourier_eq hj
    (show Integrable (𝓕 (f ∘ coordinates)) by rw [he]; exact G.integrable)
  rw [he,← fourierInv_coe] at hk
  exact funext fun q => congrFun hk (coordinates.symm q)

/-- Restriction to one time gives a spatial Schwartz map. -/
def slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : 𝓢(Space,E)) (t : ℝ) : 𝓢(Vel,E) :=
  compCLM ℝ (g := fun x : Vel => (t,x))
    (show Function.HasTemperateGrowth (fun x : Vel => (t,x)) from by
      have h := (Function.HasTemperateGrowth.const (E := Vel) (t,(0:Vel))).add
        (ContinuousLinearMap.inr ℝ ℝ Vel).hasTemperateGrowth
      convert h using 1
      funext x
      simp)
    ⟨1,1,fun x => by
      rw [pow_one,one_mul]
      exact (norm_snd_le (t,x)).trans (le_add_of_nonneg_left zero_le_one)⟩ f

/-- Evaluation of a time slice. -/
theorem slice_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : 𝓢(Space,E)) (t : ℝ) (x : Vel) : slice f t x = f (t,x) := rfl

attribute [simp] slice_apply

end BoltzmannBlowup.Fluid.JointLift
