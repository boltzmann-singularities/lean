module

public import BoltzmannBlowup.Fluid.Averaging.Translation
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Density of the paired-flight kernel

For the velocity averaging argument in Remark 4 (`sec:conclude`),
pair two independent flights with a common velocity. At almost every
pair of times the difference d is nonzero. The change of velocity
v ↦ d v then preserves null sets. This proves absolute continuity of
the displacement kernel without needing a bound near d = 0.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Averaging

/-- The time integration interval in the local averaging operator. -/
abbrev times (h : ℝ) : Measure ℝ := volume.restrict (Icc 0 h)

/-- Velocity and two independent flight parameters. -/
abbrev Pair := Vel × ℝ × ℝ

/-- Integration in the velocity ball and the two flight parameters. -/
abbrev pairs (h R : ℝ) : Measure Pair := (BV R).prod ((times h).prod (times h))

/-- Space-time displacement without scaling the time coordinate. -/
def displacement (p : Pair) : ST :=
  (p.2.1 - p.2.2, (p.2.1 - p.2.2) • p.1)

/-- Continuity of the displacement as a function of the two flight parameters. -/
theorem displacement_continuous : Continuous displacement := by unfold displacement; fun_prop

/-- Finite space-time measure of the paired displacements. -/
def kernel (h R : ℝ) : Measure ST := (pairs h R).map displacement

/-- Uniformly restricted velocity integration uses a finite measure. -/
theorem finite_velocity (R : ℝ) : IsFiniteMeasure (BV R) :=
  isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne

attribute [scoped instance] finite_velocity

/-- Finite volume of the paired integration domain gives a finite kernel. -/
instance kernel_finite (h R : ℝ) : IsFiniteMeasure (kernel h R) := by
  unfold kernel
  infer_instance

/-- Pairing two flights produces an absolutely continuous displacement kernel. -/
theorem kernel_ac (h R : ℝ) : kernel h R ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hz => ?_
  rw [Measure.volume_eq_prod, Measure.measure_prod_null hs] at hz
  rw [kernel, Measure.map_apply displacement_continuous.measurable hs, pairs,
    ← Measure.prod_swap (μ := (times h).prod (times h)) (ν := BV R),
    Measure.map_apply measurable_swap (displacement_continuous.measurable hs)]
  refine Measure.measure_prod_null_of_ae_null
    (measurable_swap (displacement_continuous.measurable hs)) ?_
  suffices hgood : ∀ᵐ t ∂(times h).prod (times h), t.1 - t.2 ≠ 0 ∧
      volume (Prod.mk (t.1 - t.2) ⁻¹' s) = 0 by
    filter_upwards [hgood] with t ht
    change BV R ((fun v => (t.1 - t.2) • v) ⁻¹' (Prod.mk (t.1 - t.2) ⁻¹' s)) = 0
    apply Measure.absolutelyContinuous_restrict
    rw [Measure.addHaar_preimage_smul volume ht.1, ht.2, mul_zero]
  have hgood : ∀ᵐ t ∂(volume : Measure ℝ).prod volume, t.1 - t.2 ≠ 0 ∧
      volume (Prod.mk (t.1 - t.2) ⁻¹' s) = 0 := by
    have ht : ∀ᵐ d : ℝ ∂volume, d ≠ 0 ∧ volume (Prod.mk d ⁻¹' s) = 0 := by
      have hd : ∀ᵐ d : ℝ ∂volume, d ≠ 0 := by simp [ae_iff]
      exact hd.and hz
    exact measurePreserving_sub_prod volume volume |>.quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_fst.ae ht)
  rw [times, Measure.prod_restrict]
  exact ae_restrict_of_ae hgood

/-- Scale the time coordinate of a displacement by a Knudsen number. -/
def scale (e : ℝ) (z : ST) : ST := (e * z.1, z.2)

/-- The space-time displacement of one flight. -/
def travel (e s : ℝ) (v : Vel) : ST := (e * s, s • v)

/-- Subtracting two flight vectors produces the scaled paired displacement. -/
theorem travel_sub (e : ℝ) (p : Pair) :
    travel e p.2.1 p.1 - travel e p.2.2 p.1 = scale e (displacement p) := by
  simp [travel, scale, displacement, sub_smul, mul_sub]

end BoltzmannBlowup.Fluid.Averaging
