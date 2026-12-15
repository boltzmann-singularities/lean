module

public import BoltzmannBlowup.Fluid.Lift.Transform
public import BoltzmannBlowup.Fluid.Space.Sobolev

/-!
# Divergence on the Fourier side

Section §3, `sec:inverse`, `eq:lift` and `eq:net`. Coordinates are
complex-valued scalar Schwartz maps. The lemmas `direction_fourier` and
`divergence_fourier` implement the differential constraints, and
`reconstruct_incompressible` takes real parts after Fourier inversion.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Fluid.Lift

/-- Three complex components, in either the spatial or the frequency variable. -/
abbrev Triple := Fin 3 → 𝓢(Vel, ℂ)

/-- The directional derivative along a coordinate unit vector as a Schwartz function. -/
def direction {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 3) (f : 𝓢(Vel,E)) : 𝓢(Vel,E) :=
  LineDeriv.lineDerivOp (axis i) f

/-- Evaluation of a coordinate derivative. -/
theorem direction_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 3) (f : 𝓢(Vel,E)) (x : Vel) :
    direction i f x = fderiv ℝ f x (axis i) := rfl

/-- Fourier representation of a spatial coordinate derivative. -/
theorem direction_fourier (i : Fin 3) (f : 𝓢(Vel,ℂ)) (k : Vel) :
    𝓕 (direction i f) k = (2 * π * Complex.I) * ((k i : ℂ) * 𝓕 f k) := by
  have h : (fun x : Vel => ⟪x,axis i⟫).HasTemperateGrowth :=
    ((innerSL ℝ).flip (axis i)).hasTemperateGrowth
  have he : ⟪k,axis i⟫ = k i := by simp [axis, EuclideanSpace.inner_single_right]
  simp only [direction, fourier_lineDerivOp_eq, smul_apply, smulLeftCLM_apply h,
    he, smul_eq_mul, Complex.real_smul]

/-- Frequency-space contraction without conjugation. -/
def contraction (u : Triple) (k : Vel) : ℂ := ∑ i, (k i : ℂ) * u i k

/-- Spatial divergence of three complex-valued component functions. -/
def divergence (f : Triple) : 𝓢(Vel,ℂ) := ∑ i, direction i (f i)

/-- Fourier transform of the divergence. -/
theorem divergence_fourier (f : Triple) (k : Vel) :
    𝓕 (divergence f) k = (2 * π * Complex.I) * contraction (fun i => 𝓕 (f i)) k := by
  rw [divergence, FourierTransform.fourier_sum, sum_apply]
  simp_rw [direction_fourier, contraction, Finset.mul_sum]

/-- Real part of each spatial component after Fourier inversion. -/
def reconstruct (u : Triple) : Coordinates := fun i => realPart (𝓕⁻ (u i))

/-- A real coordinate derivative is the real part of its complex analogue. -/
theorem direction_realPart (i : Fin 3) (f : 𝓢(Vel,ℂ)) (x : Vel) :
    direction i (realPart f) x = (direction i f x).re := by
  have he := Complex.reCLM.hasFDerivAt.comp x (f.hasFDerivAt x)
  change fderiv ℝ (Complex.reCLM ∘ f) x (axis i) = _
  rw [he.fderiv]
  rfl

/-- Vanishing Fourier contraction implies solenoidality after real reconstruction. -/
theorem reconstruct_incompressible {u : Triple} (hu : ∀ k, contraction u k = 0) :
    Incompressible (reconstruct u) := by
  let f : Triple := fun i => 𝓕⁻ (u i)
  have hf : (fun i => 𝓕 (f i)) = u := by
    funext i
    exact FourierTransform.fourier_fourierInv_eq _
  have hd : 𝓕 (divergence f) = 0 := by
    apply SchwartzMap.ext
    intro k
    rw [divergence_fourier, hf, hu, mul_zero]
    rfl
  have hz : divergence f = 0 := by
    have h := congrArg (fun F : 𝓢(Vel,ℂ) => 𝓕⁻ F) hd
    simpa only [FourierTransform.fourierInv_fourier_eq, FourierTransform.fourierInv_zero] using h
  intro x
  have h := congrArg (fun F : 𝓢(Vel,ℂ) => Complex.reCLM (F x)) hz
  simp only [divergence, sum_apply, map_sum, zero_apply, map_zero] at h
  change (∑ i, direction i (realPart (f i)) x) = 0
  simp_rw [direction_realPart]
  exact h

/-- The vector-valued spatial field with prescribed scalar components. -/
def asVector (f : Coordinates) : 𝓢(Vel, Vel) :=
  ∑ i, postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (axis i)) (f i)

/-- Reconstruction in the coordinate basis. -/
theorem asVector_apply (f : Coordinates) (x : Vel) (j : Fin 3) :
    asVector f x j = f j x := by
  change (EuclideanSpace.proj j : Vel →L[ℝ] ℝ) (asVector f x) = _
  rw [asVector, sum_apply, map_sum]
  simp only [postcompCLM_apply, ContinuousLinearMap.toSpanSingleton_apply, map_smul]
  have he (i : Fin 3) : (EuclideanSpace.proj j : Vel →L[ℝ] ℝ) (axis i) =
      if j = i then 1 else 0 := by simp [axis]
  simp [he]

/-- Recover the spatial vector field from its three spectral coordinates. -/
def synthesis (u : Triple) : 𝓢(Vel,Vel) := asVector (reconstruct u)

/-- Formula for each synthesised coordinate. -/
theorem synthesis_apply (u : Triple) (x : Vel) (j : Fin 3) :
    synthesis u x j = ((𝓕⁻ (u j)) x).re := asVector_apply _ _ _

/-- Every vector-valued Schwartz field belongs to X. -/
theorem schwartz_memX (f : 𝓢(Vel,Vel)) : MemX f :=
  ⟨f.smooth ⊤, f.memLp 6 volume, fun i => by
    have he : spatialDerivative i f = ⇑(direction i f) := funext fun _ => rfl
    rw [he]
    exact (direction i f).memLp 2 volume⟩

/-- The coordinate of a derivative equals the derivative of that coordinate. -/
theorem spatialDerivative_component {f : Vel → Vel} (hf : Differentiable ℝ f)
    (i j : Fin 3) (x : Vel) :
    spatialDerivative i f x j = fderiv ℝ (fun y => f y j) x (axis i) := by
  let L := (EuclideanSpace.proj j : Vel →L[ℝ] ℝ)
  change L (fderiv ℝ f x (axis i)) = fderiv ℝ (L ∘ f) x (axis i)
  rw [(L.hasFDerivAt.comp x (hf x).hasFDerivAt).fderiv]
  rfl

/-- Synthesis yields a solenoidal field whenever the frequency contraction vanishes. -/
theorem solenoidal_synthesis {u : Triple} (hu : ∀ k, contraction u k = 0) :
    solenoidal (synthesis u) := by
  intro x
  simp_rw [spatialDerivative_component (synthesis u).differentiable, synthesis, asVector_apply]
  exact reconstruct_incompressible hu x

end BoltzmannBlowup.Fluid.Lift
