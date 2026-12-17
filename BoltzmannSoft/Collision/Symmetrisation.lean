module

public import BoltzmannSoft.Angular.Normalisation
public import BoltzmannSoft.Angular.Rotation
public import BoltzmannSoft.Angular.Symmetry

/-!
# Even part of the angular law

In §1.1, after `eq:be` (1.1), the angular density is replaced by its
even part. The antipodal map interchanges the two outgoing velocities.
`rawGainTerm_integrable_iff` proves that symmetrisation also preserves
absolute integrability. The reverse implication uses a bounded measurable
ratio of the two angular weights. Consequently `rawGain_eq_gain` works
for arbitrary velocity slices, including signed ones.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped RealInnerProductSpace

namespace BoltzmannSoft

/-- The original angular weight of (1.1), before taking the even part. -/
def rawAngularWeight (k : Kernel) (u : Vel) (σ : Dir) : ℝ :=
  k.angular.density ⟪‖u‖⁻¹ • u, σ.val⟫

/-- The full collision weight with the original angular density. -/
def rawCollisionWeight (k : Kernel) (u : Vel) (σ : Dir) : ℝ :=
  ‖u‖ ^ k.γ * rawAngularWeight k u σ

/-- The original gain integrand of (1.1). -/
def rawGainTerm (k : Kernel) (g h : Vel → ℝ) (v : Vel) (z : CollisionSpace) : ℝ :=
  rawCollisionWeight k (v - z.1) z.2 * (g (postV v z.1 z.2.val) * h (postW v z.1 z.2.val))

/-- The bilinear gain constructed from the original angular density. -/
def rawGain (k : Kernel) (f g : Gas) (t : ℝ) (x v : Vel) : ℝ :=
  ∫ z, rawGainTerm k (f t x) (g t x) v z ∂collisionMeasure

/-- The original law has the required angular mass for each nonzero relative velocity. -/
theorem integral_rawAngularWeight (k : Kernel) {u : Vel} (hu : u ≠ 0) :
    (∫ σ, rawAngularWeight k u σ ∂scattering) = 1 := by
  unfold rawAngularWeight
  rw [integral_scattering_inner (relative_direction_norm hu) k.angular.measurable
    k.angular.nonneg, k.angular.integral]
  norm_num

/-- The original loss kernel also integrates to exactly the relative speed factor. -/
theorem integral_rawCollisionWeight (k : Kernel) (u : Vel) :
    (∫ σ, rawCollisionWeight k u σ ∂scattering) = ‖u‖ ^ k.γ := by
  unfold rawCollisionWeight
  rw [integral_const_mul]
  by_cases hu : u = 0
  · rw [hu, norm_zero, Real.zero_rpow k.neg.ne, zero_mul]
  rw [integral_rawAngularWeight k hu, mul_one]

/-- Reversal of the scattering direction, with the incoming velocity fixed. -/
def flipScattering : CollisionSpace ≃ᵐ CollisionSpace :=
  (MeasurableEquiv.refl Vel).prodCongr (rotateDirEquiv (LinearIsometryEquiv.neg ℝ))

/-- The antipodal substitution preserves the measure in the gain. -/
theorem flipScattering_preserving :
    MeasurePreserving flipScattering collisionMeasure collisionMeasure :=
  (MeasurePreserving.id volume).prod (rotateDir_preserving (LinearIsometryEquiv.neg ℝ))

/-- The even angular weight amounts to averaging over the two orderings
of the pair of outgoing velocities. -/
theorem gainTerm_eq_raw_average (k : Kernel) (g h : Vel → ℝ) (v : Vel) (z : CollisionSpace) :
    gainTerm k g h v z =
      (rawGainTerm k g h v z + rawGainTerm k h g v (flipScattering z)) / 2 := by
  have h₁ : postV v z.1 (-z.2.val) = postW v z.1 z.2.val := by
    simp only [postV,postW,smul_neg,sub_eq_add_neg]
  have h₂ : postW v z.1 (-z.2.val) = postV v z.1 z.2.val := by
    rw [postV,postW,smul_neg,sub_neg_eq_add]
  unfold gainTerm rawGainTerm rawCollisionWeight rawAngularWeight
    collisionWeight angularWeight Kernel.b
  rw [show (flipScattering z).1 = z.1 from rfl, show (flipScattering z).2.val = -z.2.val from rfl,
    inner_neg_right,h₁,h₂]
  ring

/-- Raw integrability follows from integrability of the symmetrised
integrand even when the two factors are distinct or have arbitrary signs. -/
theorem rawGainTerm_integrable_of_even (k : Kernel) (g h : Vel → ℝ) (v : Vel)
    (hi : Integrable (gainTerm k g h v) collisionMeasure) :
    Integrable (rawGainTerm k g h v) collisionMeasure := by
  have hm : Measurable (fun z : CollisionSpace => ⟪‖v - z.1‖⁻¹ • (v - z.1), z.2.val⟫) :=
    by fun_prop
  exact AngularSymmetry.integrable_of_even k.angular.measurable k.angular.nonneg hm
    (fun z => ‖v - z.1‖ ^ k.γ)
    (fun z => g (postV v z.1 z.2.val) * h (postW v z.1 z.2.val)) hi

private theorem raw_average (k : Kernel) (g : Vel → ℝ) (v : Vel) :
    (Integrable (rawGainTerm k g g v) collisionMeasure ↔
      Integrable (gainTerm k g g v) collisionMeasure) ∧
    (∫ z, rawGainTerm k g g v z ∂collisionMeasure) =
      ∫ z, gainTerm k g g v z ∂collisionMeasure :=
  AngularSymmetry.integral_average flipScattering_preserving
    (gainTerm_eq_raw_average k g g v) (rawGainTerm_integrable_of_even k g g v)

/-- Absolute integrability is equivalent for the two formulations of
the nonlinear gain in (1.1). -/
theorem rawGainTerm_integrable_iff (k : Kernel) (g : Vel → ℝ) (v : Vel) :
    Integrable (rawGainTerm k g g v) collisionMeasure ↔
      Integrable (gainTerm k g g v) collisionMeasure :=
  (raw_average k g v).1

/-- Taking the even part of the angular kernel does not change the
nonlinear gain term of (1.1). -/
theorem rawGain_eq_gain (k : Kernel) (f : Gas) (t : ℝ) (x v : Vel) :
    rawGain k f f t x v = gain k f f t x v :=
  (raw_average k (f t x) v).2

end BoltzmannSoft
