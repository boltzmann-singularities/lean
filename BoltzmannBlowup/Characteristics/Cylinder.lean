module

public import BoltzmannBlowup.Collision.OriginFrame
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic.Ring

/-!
# Volume of the cylinder enclosing the angular ellipsoid

For the reduction in (2.4), the axis is the direction of v + w.
The formula also holds for any choice of axis when this sum vanishes.

§2.2, `eq:angular` (2.4). Main declaration `cylinder_volume`.
-/

@[expose] public section

open MeasureTheory Set Metric

namespace BoltzmannBlowup

/-- A cylinder of half-length A and radius B has volume 2π A B². -/
theorem cylinder_volume (e : Metric.sphere (0 : Vel) 1) {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    volume {x : Vel | ‖inner ℝ e.val x‖ < A ∧ ‖x - (inner ℝ e.val x) • e.val‖ < B} =
      ENNReal.ofReal (2 * Real.pi * A * B ^ 2) := by
  obtain ⟨f, hf, h⟩ := exists_frame e
  let D := ball (0 : EuclideanSpace ℝ (Fin 2)) B
  let I := ball (0 : ℝ) A
  have hpre :
      {x : Vel | ‖inner ℝ e.val x‖ < A ∧ ‖x - (inner ℝ e.val x) • e.val‖ < B} =
        f ⁻¹' (I ×ˢ D) := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, mem_prod, I, D, mem_ball, dist_zero_right,
      (h x).1, (h x).2]
  rw [hpre, hf.measure_preimage (measurableSet_ball.prod measurableSet_ball).nullMeasurableSet]
  change ((volume : Measure ℝ).prod volume) (I ×ˢ D) = _
  unfold I D
  rw [Measure.prod_prod, Real.volume_ball, EuclideanSpace.volume_ball_fin_two,
    ← ENNReal.ofReal_pow hb.le, ← ENNReal.ofReal_mul (sq_nonneg B),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * A)]
  congr 1
  ring

end BoltzmannBlowup
