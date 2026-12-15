module

public import BoltzmannBlowup.Fluid.JointLift.Spectrum

/-!
# Solenoidality of a prescribed real field in joint frequency

For §3, `sec:inverse`, we start with an actual real field whose joint
transform belongs to Schwartz space. Inversion supplies all its
regularity. We transfer the divergence constraint to the spatial
transform on each time slice, then to the full transform by Fubini.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap Metric
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Fluid.JointLift

open Lift

/-- The complexification of one space-time coordinate of a real velocity field. -/
def coordinate (U : Field) (i : Fin 3) (q : Space) : ℂ := U q.1 q.2 i

/-- Joint Fourier transform in the convention of Mathlib. -/
def spectrum (U : Field) (i : Fin 3) := transform (coordinate U i)

variable {g : Modes} {U : Field}

/-- Inverting the spectrum of a continuous integrable real field recovers
its complexified coordinates without taking real parts. -/
theorem inverse_coordinate (hc : Continuous (Function.uncurry U))
    (hi : Integrable (Function.uncurry U)) (h : ∀ i, spectrum U i = g i) (i : Fin 3) :
    ⇑(inverse (g i)) = coordinate U i := by
  let L := Complex.ofRealCLM.comp (EuclideanSpace.proj i : Vel →L[ℝ] ℝ)
  exact inverse_transform (L.continuous.comp hc) (L.integrable_comp hi) (h i)

/-- Recovery of the vector-valued physical field. -/
theorem field_eq (h : ∀ i, ⇑(inverse (g i)) = coordinate U i) : field g = U := by
  funext t x
  apply PiLp.ext
  intro i
  rw [field_apply,h i]
  rfl

private theorem direction_complexify (i : Fin 3) (f : 𝓢(Vel,ℝ)) (x : Vel) :
    direction i (complexify f) x = (fderiv ℝ f x (axis i) : ℂ) := by
  have he := Complex.ofRealCLM.hasFDerivAt.comp x (f.hasFDerivAt x)
  change fderiv ℝ (Complex.ofRealCLM ∘ f) x (axis i) = _
  rw [he.fderiv]
  rfl

private theorem mixed_transverse (h : ∀ i, ⇑(inverse (g i)) = coordinate U i)
    (hs : ∀ t, solenoidal (U t)) (t : ℝ) (k : Vel) :
    contraction (fun i => mixed (inverse (g i)) t) k = 0 := by
  have hd : Incompressible (components g t) := by
    intro x
    have hu := hs t x
    rw [← field_eq h] at hu
    simp_rw [field,spatialDerivative_component (asVector _).differentiable,asVector_apply] at hu
    exact hu
  have he (i : Fin 3) : slice (inverse (g i)) t = complexify (components g t i) := by
    apply SchwartzMap.ext
    intro x
    simp only [components,complexify_apply,realPart_apply,slice_apply,h i,coordinate,
      Complex.ofReal_re]
  have hz : divergence (fun i => slice (inverse (g i)) t) = 0 := by
    apply SchwartzMap.ext
    intro x
    simp only [divergence,sum_apply,he,direction_complexify,← Complex.ofReal_sum,hd x,
      Complex.ofReal_zero,zero_apply]
  have hf := divergence_fourier (fun i => slice (inverse (g i)) t) k
  rw [hz,FourierTransform.fourier_zero,zero_apply] at hf
  exact (mul_eq_zero.mp hf.symm).resolve_left
    (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero)

private theorem time_integral (f : Mode) (ξ : ℝ) (k : Vel) :
    (∫ t : ℝ, wave (-(t*ξ)) * mixed (inverse f) t k) = f (ξ,k) := by
  have he := time_transform (inverse f) ξ k
  rw [transform_inverse,Real.fourier_real_eq] at he
  simpa only [Circle.smul_def,smul_eq_mul,wave] using he

/-- A spatially solenoidal real field gives a joint transverse spectrum. -/
theorem transverse_of_solenoidal (h : ∀ i, ⇑(inverse (g i)) = coordinate U i)
    (hs : ∀ t, solenoidal (U t)) : Transverse g := by
  rintro ⟨ξ,k⟩
  have hi (i : Fin 3) : Integrable (fun t : ℝ =>
      (k i : ℂ) * (wave (-(t*ξ)) * mixed (inverse (g i)) t k)) := by
    apply Integrable.const_mul
    have hm := mixed_integrable (inverse (g i)) k
    refine hm.norm.mono' ((show Continuous (fun t : ℝ => wave (-(t*ξ))) by
      fun_prop).aestronglyMeasurable.mul hm.aestronglyMeasurable) (.of_forall fun t => ?_)
    simp only [norm_mul,wave_norm,one_mul,le_refl]
  dsimp only
  simp_rw [← time_integral _ ξ k,← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  have hz (t : ℝ) :
      (∑ i, (k i : ℂ) * (wave (-(t*ξ)) * mixed (inverse (g i)) t k)) = 0 := by
    simp only [mul_left_comm (k _ : ℂ) (wave _),← Finset.mul_sum]
    exact mul_eq_zero_of_right _ (mixed_transverse h hs t k)
  simp_rw [hz,integral_zero]

end BoltzmannBlowup.Fluid.JointLift
