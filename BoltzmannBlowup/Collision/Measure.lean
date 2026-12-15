module

public import BoltzmannBlowup.Collision.Geometry
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The collision measure in (1.1)

The measure in `eq:BE` is Lebesgue measure in the partner velocity
times the normalised sphere measure in the outgoing direction.
`Conservation.Polar` proves that the second factor has mass one.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup

/-- Partner velocity and outgoing relative direction. -/
abbrev CollisionSpace := Vel × Metric.sphere (0 : Vel) 1

/-- Lebesgue measure in w and normalised surface area in σ. -/
def collisionMeasure : Measure CollisionSpace :=
  (volume : Measure Vel).prod
    ((ENNReal.ofReal (4 * Real.pi))⁻¹ • (volume : Measure Vel).toSphere)

/-- The angular measure used in the collision operator in (1.1). -/
def scattering : Measure (Metric.sphere (0 : Vel) 1) :=
  (ENNReal.ofReal (4 * Real.pi))⁻¹ • (volume : Measure Vel).toSphere

/-- The normalised angular measure has finite mass. -/
instance scattering_finite : IsFiniteMeasure scattering := by
  constructor
  unfold scattering
  rw [smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr
    (ENNReal.ofReal_pos.mpr (by positivity))) (measure_lt_top _ _)

/-- The partner and angle product measure is s-finite, as needed for Fubini. -/
instance collision_sfinite : SFinite collisionMeasure := by
  change SFinite ((volume : Measure Vel).prod scattering)
  infer_instance

end BoltzmannBlowup
