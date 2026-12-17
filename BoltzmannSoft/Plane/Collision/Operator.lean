module

public import BoltzmannSoft.Plane.Collision.Geometry
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Cutoff collision operator on two-dimensional velocity space

Section 1.1, `eq:be` (1.1). The gain `gain` integrates the bilinear
`gainTerm` with respect to Lebesgue measure in the partner velocity and
normalised surface area in the scattering direction. The angular density
is in `collisionWeight`. In `loss` the normalised angular integral is
already evaluated. Statements about the equation require integrability
separately to exclude the default value of a Bochner integral.

This is the two-dimensional case of Remark 4, at the end of §2.6.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace BoltzmannSoft.Plane

/-- Product measure in the gain operator. -/
def collisionMeasure : Measure CollisionSpace :=
  (volume : Measure Vel).prod scattering

/-- Product integration is available for the collision measure. -/
instance collision_sfinite : SFinite collisionMeasure := by
  unfold collisionMeasure
  infer_instance

/-- Angular part of the cross section, with relative velocity u = v − w. -/
def angularWeight (k : Kernel) (u : Vel) (σ : Dir) : ℝ :=
  k.b (inner ℝ (‖u‖⁻¹ • u) σ.val)

/-- The full cross section for the even representative. -/
def collisionWeight (k : Kernel) (u : Vel) (σ : Dir) : ℝ :=
  ‖u‖ ^ k.γ * angularWeight k u σ

/-- Nonnegativity of the angular part. -/
theorem angularWeight_nonneg (k : Kernel) (u : Vel) (σ : Dir) : 0 ≤ angularWeight k u σ :=
  k.b_nonneg _

/-- Nonnegativity of the cross section. -/
theorem collisionWeight_nonneg (k : Kernel) (u : Vel) (σ : Dir) : 0 ≤ collisionWeight k u σ :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (angularWeight_nonneg k u σ)

/-- Joint measurability of the angular density. -/
theorem measurable_angularWeight (k : Kernel) :
    Measurable (fun z : CollisionSpace => angularWeight k z.1 z.2) := by
  apply k.b_measurable.comp (f := fun z : CollisionSpace => inner ℝ (‖z.1‖⁻¹ • z.1) z.2.val)
  fun_prop

/-- Joint measurability of the cross section. -/
theorem measurable_collisionWeight (k : Kernel) :
    Measurable (fun z : CollisionSpace => collisionWeight k z.1 z.2) :=
  ((speed_measurable k).comp measurable_fst).mul (measurable_angularWeight k)

/-- The bilinear gain integrand. -/
def gainTerm (k : Kernel) (g h : Vel → ℝ) (v : Vel) (z : CollisionSpace) : ℝ :=
  collisionWeight k (v - z.1) z.2 * (g (postV v z.1 z.2.val) * h (postW v z.1 z.2.val))

/-- Bilinear gain in (1.1). -/
def gain (k : Kernel) (f g : Gas) (t : ℝ) (x v : Vel) : ℝ :=
  ∫ z, gainTerm k (f t x) (g t x) v z ∂collisionMeasure

/-- Collision frequency ν in (1.1). -/
def loss (k : Kernel) (f : Gas) (t : ℝ) (x v : Vel) : ℝ :=
  ∫ w : Vel, ‖v - w‖ ^ k.γ * f t x w

/-- At the origin the frequency is the moment in (1.3). -/
theorem loss_origin (k : Kernel) (f : Gas) (t : ℝ) :
    loss k f t 0 0 = frequency k f t := by
  simp only [loss, frequency, speed, zero_sub, norm_neg]

/-- The gain preserves nonnegativity of both velocity slices. -/
theorem gain_nonneg (k : Kernel) {f g : Gas} {t : ℝ} {x : Vel} (v : Vel)
    (hf : ∀ u, 0 ≤ f t x u) (hg : ∀ u, 0 ≤ g t x u) :
    0 ≤ gain k f g t x v :=
  integral_nonneg fun _ => mul_nonneg (collisionWeight_nonneg k _ _)
    (mul_nonneg (hf _) (hg _))

/-- Joint continuity at the focusing time, including its continuation side. -/
def ContinuousAtFocus (f : Gas) : Prop :=
  ∀ x w : Vel, ContinuousAt (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) (1, x, w)

end BoltzmannSoft.Plane
