module

public import BoltzmannSoft.Angular.Cosine
public import BoltzmannSoft.Angular.Symmetry
public import BoltzmannSoft.Plane.Angular.Representative

/-!
# The original angular law in dimension two

Remark 4, the planar version of §1.1, `eq:be` (1.1). The map
`collision_cosine_quasiMeasurePreserving` allows replacement of a
density by its Borel representative from `angular_representative`.
A measure-preserving reversal of σ then shows that symmetrisation
does not affect the nonlinear gain. Theorems `rawGain_eq_gain` and
`rawGainFactor_integrable_iff` use the original density and allow
arbitrary velocity slices.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped RealInnerProductSpace

namespace BoltzmannSoft.Plane

/-- The product collision measure ignores any null set of cosines for
a single axis, since all unit axes give the same projected law. -/
theorem collision_cosine_quasiMeasurePreserving (e : Dir) (v : Vel) :
    QuasiMeasurePreserving
      (fun z : CollisionSpace => ⟪‖v - z.1‖⁻¹ • (v - z.1), z.2.val⟫)
      collisionMeasure (scattering.map (axialCosine e)) := by
  refine Isotropy.collision_cosine_quasiMeasurePreserving (ν := scattering) ?_ v
  intro x hx
  let e' : Dir := ⟨x, by rw [Metric.mem_sphere, dist_zero_right, hx]⟩
  rw [axialCosine_map e e']
  exact Measure.AbsolutelyContinuous.rfl

/-- The nonlinear gain integrand for the supplied density b. -/
def rawGainFactor (γ : ℝ) (b : ℝ → ℝ) (g : Vel → ℝ) (v : Vel) (z : CollisionSpace) : ℝ :=
  ‖v - z.1‖ ^ γ * b ⟪‖v - z.1‖⁻¹ • (v - z.1), z.2.val⟫ *
    (g (postV v z.1 z.2.val) * g (postW v z.1 z.2.val))

/-- Planar nonlinear gain for the supplied density, before averaging
over antipodal scattering directions. -/
def rawGain (γ : ℝ) (b : ℝ → ℝ) (f : Gas) (t : ℝ) (x v : Vel) : ℝ :=
  ∫ z, rawGainFactor γ b (f t x) v z ∂collisionMeasure

/-- The scattering integral depends only on the projected Lebesgue class. -/
theorem rawGainFactor_congr {e : Dir} {b b' : ℝ → ℝ}
    (hb : b =ᵐ[scattering.map (axialCosine e)] b') (γ : ℝ) (g : Vel → ℝ) (v : Vel) :
    rawGainFactor γ b g v =ᵐ[collisionMeasure] rawGainFactor γ b' g v := by
  filter_upwards [(collision_cosine_quasiMeasurePreserving e v).ae_eq_comp hb] with z hz
  dsimp only [Function.comp_apply] at hz
  unfold rawGainFactor
  rw [hz]

private def flipScattering : CollisionSpace ≃ᵐ CollisionSpace :=
  (MeasurableEquiv.refl Vel).prodCongr (rotateDirEquiv (LinearIsometryEquiv.neg ℝ))

private theorem flip_preserving :
    MeasurePreserving flipScattering collisionMeasure collisionMeasure :=
  (MeasurePreserving.id volume).prod (rotateDir_preserving (LinearIsometryEquiv.neg ℝ))

private theorem raw_average (k : Kernel) (g : Vel → ℝ) (v : Vel) :
    (Integrable (rawGainFactor k.γ k.angular.density g v) collisionMeasure ↔
      Integrable (gainTerm k g g v) collisionMeasure) ∧
    (∫ z, rawGainFactor k.γ k.angular.density g v z ∂collisionMeasure) =
      ∫ z, gainTerm k g g v z ∂collisionMeasure := by
  refine AngularSymmetry.integral_average flip_preserving ?_ ?_
  · intro z
    have h₁ : postV v z.1 (-z.2.val) = postW v z.1 z.2.val := by
      simp only [postV, postW, smul_neg, sub_eq_add_neg]
    have h₂ : postW v z.1 (-z.2.val) = postV v z.1 z.2.val := by
      rw [postV, postW, smul_neg, sub_neg_eq_add]
    unfold gainTerm rawGainFactor collisionWeight angularWeight Kernel.b
    rw [show (flipScattering z).1 = z.1 from rfl,
      show (flipScattering z).2.val = -z.2.val from rfl, inner_neg_right, h₁, h₂]
    ring
  · have hm : Measurable (fun z : CollisionSpace => ⟪‖v - z.1‖⁻¹ • (v - z.1), z.2.val⟫) :=
      by fun_prop
    exact AngularSymmetry.integrable_of_even k.angular.measurable k.angular.nonneg hm
      (fun z => ‖v - z.1‖ ^ k.γ)
      (fun z => g (postV v z.1 z.2.val) * g (postW v z.1 z.2.val))

/-- The raw planar nonlinear gain is absolutely integrable exactly
when the symmetrised one is. -/
theorem rawGainFactor_integrable_iff (k : Kernel) {e : Dir} {b : ℝ → ℝ}
    (hb : b =ᵐ[scattering.map (axialCosine e)] k.angular.density) (g : Vel → ℝ) (v : Vel) :
    Integrable (rawGainFactor k.γ b g v) collisionMeasure ↔
      Integrable (gainTerm k g g v) collisionMeasure :=
  (integrable_congr (rawGainFactor_congr hb k.γ g v)).trans (raw_average k g v).1

/-- Equality of the two planar nonlinear gains. -/
theorem rawGain_eq_gain (k : Kernel) {e : Dir} {b : ℝ → ℝ}
    (hb : b =ᵐ[scattering.map (axialCosine e)] k.angular.density) (f : Gas)
    (t : ℝ) (x v : Vel) :
    rawGain k.γ b f t x v = gain k f f t x v :=
  (integral_congr_ae (rawGainFactor_congr hb k.γ (f t x) v)).trans (raw_average k (f t x) v).2

end BoltzmannSoft.Plane
