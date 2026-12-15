module

public import BoltzmannBlowup.Fluid.JointLift.Packet
public import BoltzmannBlowup.Fluid.JointLift.Formula
public import BoltzmannBlowup.Fluid.JointLift.Axial

/-!
# The joint right inverse for prescribed real fields

Section §3, `sec:inverse`, `eq:lift` and `eq:liftdecay`.
The theorem `joint_lift` gives the packet and the unnormalised
spatial transform identity (3.1) for every real, spatially
solenoidal field with smooth compact joint transform away from
k = 0. Continuity and integrability of the field suffice for
pointwise inversion. For Schwartz data `joint_lift_schwartz`
requires only the spectral support and divergence conditions.
The two packet bounds give the printed longitudinal weight through
`Plane.decay` and `Plane.joint_decay` without changing their constants.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap Metric
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Fluid.JointLift

open Lift

/-- The joint spectral assumptions in the unnormalised convention yield
compact transverse data with the desired real synthesis. -/
theorem spectrum_of_paper_transform (U : Field)
    (hu : Continuous (Function.uncurry U)) (hi : Integrable (Function.uncurry U))
    (hd : ∀ t, solenoidal (U t)) (hs : ∀ i, ContDiff ℝ ∞ (paperTransform U i))
    (hc : ∀ i, HasCompactSupport (paperTransform U i))
    (ha : ∀ i p, p ∈ tsupport (paperTransform U i) → p.2 ≠ 0) :
    ∃ u : Spectrum, (∀ i, spectrum U i = u.modes i) ∧ u.planePacket.U = U := by
  have hl : ContDiff ℝ ∞ (fun p : Space => (2*π) • p) := by fun_prop
  have hs' (i : Fin 3) : ContDiff ℝ ∞ (spectrum U i) := by
    rw [spectrum_eq_paper]
    exact (hs i).comp hl
  have hc' (i : Fin 3) : HasCompactSupport (spectrum U i) := by
    rw [spectrum_eq_paper]
    exact (hc i).comp_smul (by positivity : 2*π ≠ 0)
  have ha' (i : Fin 3) (p : Space) (hp : p ∈ tsupport (spectrum U i)) : p.2 ≠ 0 := by
    intro hz
    rw [spectrum_eq_paper] at hp
    exact ha i _ (tsupport_comp_subset_preimage _ hl.continuous hp)
      (by simp only [Prod.smul_snd,hz,smul_zero])
  let g : Modes := fun i => (hc' i).toSchwartzMap (hs' i)
  have he : ∀ i, ⇑(inverse (g i)) = coordinate U i :=
    inverse_coordinate hu hi (fun _ => rfl)
  let u : Spectrum := ⟨g,hc',ha',transverse_of_solenoidal he hd⟩
  exact ⟨u,fun _ => rfl,field_eq he⟩

/-- The spatial transform is absolutely convergent and has the literal
transverse profile of (3.1) on every admissible velocity scale. -/
def PlaneIdentity (P : Lift.Packet) (U : Field) : Prop :=
  ∀ K ≥ P.K₀, ∀ k z,
    Integrable (fun y : Vel => Complex.exp ((-⟪y,k⟫ : ℝ) * Complex.I) *
      (P.A K (y,z) : ℂ)) ∧
    spatialTransform (P.A K) k z = planeFormula U K k z

/-- Exact right inverse for general joint data, with the unnormalised
Fourier formula of §3 and the complete estimates of a packet. -/
theorem joint_lift (U : Field)
    (hu : Continuous (Function.uncurry U)) (hi : Integrable (Function.uncurry U))
    (hd : ∀ t, solenoidal (U t)) (hs : ∀ i, ContDiff ℝ ∞ (paperTransform U i))
    (hc : ∀ i, HasCompactSupport (paperTransform U i))
    (ha : ∀ i p, p ∈ tsupport (paperTransform U i) → p.2 ≠ 0) :
    ∃ P : Lift.Packet, P.U = U ∧ PlaneIdentity P U := by
  obtain ⟨u,hg,he⟩ := spectrum_of_paper_transform U hu hi hd hs hc ha
  exact ⟨u.planePacket,he,fun _ hK k z =>
    ⟨u.planePacket_integrable hg hK k z,u.planePacket_formula hg hK k z⟩⟩

/-- Smoothness of the joint transform follows automatically for a
Schwartz field. -/
theorem smooth_paper_schwartz (f : 𝓢(Space,Vel)) (i : Fin 3) :
    ContDiff ℝ ∞ (paperTransform (Function.curry f) i) := by
  let L := Complex.ofRealCLM.comp (EuclideanSpace.proj i : Vel →L[ℝ] ℝ)
  let F : 𝓢(WithLp 2 Space,ℂ) := compCLMOfContinuousLinearEquiv ℂ coordinates (postcompCLM L f)
  have he : paperTransform (Function.curry f) i =
      ⇑(𝓕 F : 𝓢(WithLp 2 Space,ℂ)) ∘ (fun p => coordinates.symm ((2*π)⁻¹ • p)) := by
    funext p
    have hz := congrFun (spectrum_eq_paper (Function.curry f) i) ((2*π)⁻¹ • p)
    rw [Function.comp_apply,smul_inv_smul₀ (by positivity : 2*π ≠ 0),spectrum,transform_eq] at hz
    rw [← hz,Function.comp_apply,fourier_coe]
    rfl
  rw [he]
  have hl : ContDiff ℝ ∞ (fun p : Space => coordinates.symm ((2*π)⁻¹ • p)) := by fun_prop
  exact ((𝓕 F : 𝓢(WithLp 2 Space,ℂ)).smooth ⊤).comp hl

/-- The transverse formula and right inverse for a real Schwartz field
with joint Fourier support compact and disjoint from the time axis. -/
theorem joint_lift_schwartz (f : 𝓢(Space,Vel))
    (hd : ∀ t, solenoidal (Function.curry f t))
    (hc : ∀ i, HasCompactSupport (paperTransform (Function.curry f) i))
    (ha : ∀ i p, p ∈ tsupport (paperTransform (Function.curry f) i) → p.2 ≠ 0) :
    ∃ P : Lift.Packet, P.U = Function.curry f ∧ PlaneIdentity P (Function.curry f) :=
  joint_lift (Function.curry f) f.continuous
    (by rw [Function.uncurry_curry,Measure.volume_eq_prod ℝ Vel]; exact f.integrable)
    hd (smooth_paper_schwartz f) hc ha

/-- A real field with smooth compact joint transform away from the
time-frequency axis has a packet realising it at every point. -/
theorem packet_of_transform (U : Field)
    (hu : Continuous (Function.uncurry U)) (hi : Integrable (Function.uncurry U))
    (hd : ∀ t, solenoidal (U t)) (hs : ∀ i, ContDiff ℝ ∞ (spectrum U i))
    (hc : ∀ i, HasCompactSupport (spectrum U i))
    (ha : ∀ i p, p ∈ tsupport (spectrum U i) → p.2 ≠ 0) :
    ∃ P : Lift.Packet, P.U = U := by
  let g : Modes := fun i => (hc i).toSchwartzMap (hs i)
  have he : ∀ i, ⇑(inverse (g i)) = coordinate U i :=
    inverse_coordinate hu hi (fun _ => rfl)
  let u : Spectrum := ⟨g,hc,ha,transverse_of_solenoidal he hd⟩
  exact ⟨u.packet,field_eq he⟩

/-- The right inverse with exactly the unnormalised forward convention
of §3. Smoothness, shell support, zero density, exact current and both
families of derivative bounds hold for all sufficiently large scales. -/
theorem packet_of_paper_transform (U : Field)
    (hu : Continuous (Function.uncurry U)) (hi : Integrable (Function.uncurry U))
    (hd : ∀ t, solenoidal (U t)) (hs : ∀ i, ContDiff ℝ ∞ (paperTransform U i))
    (hc : ∀ i, HasCompactSupport (paperTransform U i))
    (ha : ∀ i p, p ∈ tsupport (paperTransform U i) → p.2 ≠ 0) :
    ∃ P : Lift.Packet, P.U = U := by
  obtain ⟨P,hP,_⟩ := joint_lift U hu hi hd hs hc ha
  exact ⟨P,hP⟩

/-- In particular the theorem applies to every real Schwartz field with
compact band-limited joint transform avoiding zero spatial frequency. -/
theorem packet_of_schwartz (f : 𝓢(Space,Vel))
    (hd : ∀ t, solenoidal (Function.curry f t))
    (hc : ∀ i, HasCompactSupport (paperTransform (Function.curry f) i))
    (ha : ∀ i p, p ∈ tsupport (paperTransform (Function.curry f) i) → p.2 ≠ 0) :
    ∃ P : Lift.Packet, P.U = Function.curry f := by
  obtain ⟨P,hP,_⟩ := joint_lift_schwartz f hd hc ha
  exact ⟨P,hP⟩

end BoltzmannBlowup.Fluid.JointLift
